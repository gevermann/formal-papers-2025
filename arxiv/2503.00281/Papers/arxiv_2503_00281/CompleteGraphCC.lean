module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqi Zhou, Zhongyi Zhang, Jiong Guo, "An
   FPT Constant-Factor Approximation Algorithm for Correlation Clustering", arXiv:2503.00281,
   https://arxiv.org/abs/2503.00281. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2503_00281.Defs
public import Papers.arxiv_2503_00281.CleanClusterAlg

import Papers.arxiv_2503_00281.ClusteringOps
import Papers.arxiv_2503_00281.Lemma1And3
import Papers.arxiv_2503_00281.Lemma2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Unconstrained Complete-Graph Correlation Clustering (`arXiv:2503.00281`)

This module implements a deterministic Bansal–Blum–Chawla style polynomial-time constant-factor
approximation algorithm (`bbcClusterTime`, factor `17162`, time `O((|V| + 1)^5)`) for complete-graph
correlation clustering by iteratively extracting `13δ`-clean clusters using `cleanClusterTime`
at `δ = 1 / 65`.

## Main definitions

* `Papers.arxiv_2503_00281.bbcClusterTime`: deterministic `17162`-approximation for complete-graph
  correlation clustering running in `O((|V| + 1)^5)` time.

## Main results

* `Papers.arxiv_2503_00281.bbcClusterTime_approx`: `G.mistakes (bbcClusterTime G).ret ≤
  17162 * G.optMistakes`.
* `Papers.arxiv_2503_00281.bbcClusterTime_time_le`: `(bbcClusterTime G).time ≤
  5 * (Fintype.card V + 1) ^ 5`.
-/

public section

namespace Papers.arxiv_2503_00281

open Cslib.Algorithms.Lean

section SubtypeHelpers

variable {V : Type*}

/-- Lift a subset of `{v : V // v ∈ U}` back to `Finset V`. -/
private def liftSub {U : Finset V} (S : Finset {v : V // v ∈ U}) : Finset V :=
  S.map (Function.Embedding.subtype (· ∈ U))

private theorem mem_liftSub {U : Finset V} {S : Finset {v : V // v ∈ U}} {v : V} :
    v ∈ liftSub S ↔ ∃ hv : v ∈ U, ⟨v, hv⟩ ∈ S := by
  simp [liftSub]

private theorem liftSub_subset {U : Finset V} (S : Finset {v : V // v ∈ U}) :
    liftSub S ⊆ U := fun _ hv => (mem_liftSub.mp hv).1

private theorem card_liftSub {U : Finset V} (S : Finset {v : V // v ∈ U}) :
    (liftSub S).card = S.card :=
  Finset.card_map _

/-- An induced subgraph of a complete signed graph is complete. -/
theorem SignedGraph.isComplete_induceFinset (G : SignedGraph V) (hG : G.IsComplete)
    (U : Finset V) : (G.induceFinset U).IsComplete := by
  rw [SignedGraph.isComplete_iff]
  intro u v huv
  exact (G.isComplete_iff.mp hG) u.1 v.1 (fun h => huv (Subtype.ext h))

end SubtypeHelpers

section BBCAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Scan a list of vertices in `U` for a seed `x` whose `cleanClusterTime (G.induceFinset U) ∅ x`
produces a non-fallback cluster (`2 ≤ C'(x).card`). -/
private def findCleanClusterAux (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (U : Finset V) :
    List {v : V // v ∈ U} → TimeM ℕ (Option (Finset {v : V // v ∈ U}))
  | [] => pure none
  | x :: xs => do
    let res ← cleanClusterTime (G.induceFinset U) ∅ x
    TimeM.tick 1
    if 2 ≤ res.1.card then
      pure (some res.2)
    else
      findCleanClusterAux G U xs

private theorem findCleanClusterAux_time_le (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (U : Finset V) :
    ∀ xs : List {v : V // v ∈ U},
      (findCleanClusterAux G U xs).time ≤ xs.length * (3 * (Fintype.card V + 1) ^ 3 + 1) := by
  intro xs
  induction xs with
  | nil => simp [findCleanClusterAux]
  | cons x xs ih =>
    simp only [findCleanClusterAux, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have hcl := cleanClusterTime_time_le (G.induceFinset U) ∅ x
    have hcard : Fintype.card {v : V // v ∈ U} ≤ Fintype.card V := by
      rw [Fintype.card_coe]
      exact Finset.card_le_univ U
    have hpow : (Fintype.card {v : V // v ∈ U} + 1) ^ 3 ≤ (Fintype.card V + 1) ^ 3 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hcard 1) 3
    have hcl' : (cleanClusterTime (G.induceFinset U) ∅ x).time ≤ 3 * (Fintype.card V + 1) ^ 3 :=
      hcl.trans (Nat.mul_le_mul_left 3 hpow)
    split_ifs
    · simp only [TimeM.time_pure, add_zero]
      have h1 : 1 ≤ xs.length + 1 := Nat.succ_pos _
      calc (cleanClusterTime (G.induceFinset U) ∅ x).time + 1
          ≤ 1 * (3 * (Fintype.card V + 1) ^ 3 + 1) := by omega
        _ ≤ (xs.length + 1) * (3 * (Fintype.card V + 1) ^ 3 + 1) := Nat.mul_le_mul_right _ h1
    · calc (cleanClusterTime (G.induceFinset U) ∅ x).time +
            (1 + (findCleanClusterAux G U xs).time)
          ≤ 3 * (Fintype.card V + 1) ^ 3 +
            (1 + xs.length * (3 * (Fintype.card V + 1) ^ 3 + 1)) := by omega
        _ = (xs.length + 1) * (3 * (Fintype.card V + 1) ^ 3 + 1) := by ring

omit [Fintype V] in
private theorem findCleanClusterAux_spec (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (U : Finset V) :
    ∀ xs : List {v : V // v ∈ U},
      match (findCleanClusterAux G U xs).ret with
      | some C => ∃ x ∈ xs,
          2 ≤ (cleanClusterTime (G.induceFinset U) ∅ x).ret.1.card ∧
          C = (cleanClusterTime (G.induceFinset U) ∅ x).ret.2
      | none => ∀ x ∈ xs, (cleanClusterTime (G.induceFinset U) ∅ x).ret.1.card < 2 := by
  intro xs
  induction xs with
  | nil => simp [findCleanClusterAux]
  | cons x xs ih =>
    simp only [findCleanClusterAux, TimeM.ret_bind]
    by_cases h : 2 ≤ (cleanClusterTime (G.induceFinset U) ∅ x).ret.1.card
    · simp only [h, ↓reduceIte, TimeM.ret_pure]
      exact ⟨x, List.mem_cons_self, h, rfl⟩
    · simp only [h, ↓reduceIte]
      cases hres : (findCleanClusterAux G U xs).ret with
      | none =>
        rw [hres] at ih
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact ih y hy'
      | some C =>
        rw [hres] at ih
        obtain ⟨y, hy, h2, hC⟩ := ih
        exact ⟨y, List.mem_cons_of_mem x hy, h2, hC⟩

/-- Main extraction loop of the Bansal–Blum–Chawla complete-graph algorithm on `U ⊆ V`, returning
a `Finset (Finset V)` partitioning `U`. -/
private def bbcLoopTime (G : SignedGraph V) [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj] :
    ℕ → Finset V → TimeM ℕ (Finset (Finset V))
  | 0, U => pure (U.image (fun v => ({v} : Finset V)))
  | fuel + 1, U => do
    TimeM.tick ((Fintype.card V + 1) ^ 2)
    if U.card ≤ 1 then
      pure (U.image (fun v => ({v} : Finset V)))
    else
      let optC ← findCleanClusterAux G U (U.attach.sort (· ≤ ·))
      match optC with
      | some C_sub =>
        let C := liftSub C_sub
        let rest ← bbcLoopTime G fuel (U \ C)
        pure (insert C rest)
      | none =>
        pure (U.image (fun v => ({v} : Finset V)))

private theorem bbcLoopTime_time_le (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] :
    ∀ (fuel : ℕ) (U : Finset V),
      (bbcLoopTime G fuel U).time ≤ fuel * (4 * (Fintype.card V + 1) ^ 4) := by
  intro fuel
  induction fuel with
  | zero => intro U; simp [bbcLoopTime]
  | succ k ih =>
    intro U
    simp only [bbcLoopTime, TimeM.time_bind, TimeM.time_tick]
    set n := Fintype.card V
    have hpow24 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
    have hstep : (n + 1) ^ 2 + U.card * (3 * (n + 1) ^ 3 + 1) ≤ 4 * (n + 1) ^ 4 := by
      have hU : U.card ≤ n := Finset.card_le_univ U
      have h1 : U.card * (3 * (n + 1) ^ 3 + 1) ≤ n * (3 * (n + 1) ^ 3 + 1) :=
        Nat.mul_le_mul_right _ hU
      have hpow13 : n + 1 ≤ (n + 1) ^ 3 :=
        Nat.le_self_pow (by norm_num) (n + 1)
      have h2 : n * (3 * (n + 1) ^ 3 + 1) ≤ 3 * (n + 1) ^ 4 := by
        calc n * (3 * (n + 1) ^ 3 + 1)
            ≤ n * (3 * (n + 1) ^ 3) + (n + 1) := by nlinarith
          _ ≤ n * (3 * (n + 1) ^ 3) + (n + 1) ^ 3 := by omega
          _ ≤ (n + 1) * (3 * (n + 1) ^ 3) := by nlinarith
          _ = 3 * (n + 1) ^ 4 := by ring
      omega
    by_cases hU1 : U.card ≤ 1
    · simp only [hU1, ↓reduceIte, TimeM.time_pure, add_zero]
      calc (n + 1) ^ 2 ≤ 1 * (4 * (n + 1) ^ 4) := by omega
        _ ≤ (k + 1) * (4 * (n + 1) ^ 4) := Nat.mul_le_mul_right _ (Nat.succ_pos k)
    · simp only [hU1, ↓reduceIte, TimeM.time_bind]
      have hfind : (findCleanClusterAux G U (U.attach.sort (· ≤ ·))).time ≤
          U.card * (3 * (n + 1) ^ 3 + 1) := by
        have := findCleanClusterAux_time_le G U (U.attach.sort (· ≤ ·))
        rw [Finset.length_sort, Finset.card_attach] at this
        exact this
      cases hopt : (findCleanClusterAux G U (U.attach.sort (· ≤ ·))).ret with
      | none =>
        simp only [TimeM.time_pure, add_zero]
        calc (n + 1) ^ 2 + (findCleanClusterAux G U (U.attach.sort (· ≤ ·))).time
            ≤ 1 * (4 * (n + 1) ^ 4) := by omega
          _ ≤ (k + 1) * (4 * (n + 1) ^ 4) := Nat.mul_le_mul_right _ (Nat.succ_pos k)
      | some C_sub =>
        simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
        have hrec : (bbcLoopTime G k (U \ liftSub C_sub)).time ≤ k * (4 * (n + 1) ^ 4) :=
          ih (U \ liftSub C_sub)
        calc (n + 1) ^ 2 + ((findCleanClusterAux G U (U.attach.sort (· ≤ ·))).time +
              (bbcLoopTime G k (U \ liftSub C_sub)).time)
            ≤ 4 * (n + 1) ^ 4 + k * (4 * (n + 1) ^ 4) := by omega
          _ = (k + 1) * (4 * (n + 1) ^ 4) := by ring

/-- Unconditional partition validity of `bbcLoopTime G fuel U` for every signed graph `G`. -/
private theorem bbcLoopTime_isPartition (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] :
    ∀ (fuel : ℕ) (U : Finset V), U.card ≤ fuel →
      let parts := (bbcLoopTime G fuel U).ret
      (∀ P ∈ parts, P ⊆ U) ∧
      (∀ v ∈ U, ∃! P, P ∈ parts ∧ v ∈ P) ∧
      (∅ ∉ parts) := by
  intro fuel
  have hsingle : ∀ U : Finset V,
      let parts := U.image (fun v => ({v} : Finset V))
      (∀ P ∈ parts, P ⊆ U) ∧
      (∀ v ∈ U, ∃! P, P ∈ parts ∧ v ∈ P) ∧
      (∅ ∉ parts) := by
    intro U
    refine ⟨?_, ?_, ?_⟩
    · intro P hP; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hP
      exact Finset.singleton_subset_iff.mpr hv
    · intro v hv
      refine ⟨{v}, ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩, Finset.mem_singleton_self v⟩, ?_⟩
      rintro P ⟨hP, hvP⟩
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hP
      exact congrArg singleton (Finset.mem_singleton.mp hvP).symm
    · intro hemp; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hemp
      exact Finset.singleton_ne_empty v hv
  induction fuel with
  | zero =>
    intro U _
    simpa [bbcLoopTime] using hsingle U
  | succ k ih =>
    intro U hU
    simp only [bbcLoopTime, TimeM.ret_bind]
    by_cases hU1 : U.card ≤ 1
    · simp only [hU1, ↓reduceIte, TimeM.ret_pure]
      exact hsingle U
    · simp only [hU1, ↓reduceIte, TimeM.ret_bind]
      have hfind := findCleanClusterAux_spec G U (U.attach.sort (· ≤ ·))
      cases hopt : (findCleanClusterAux G U (U.attach.sort (· ≤ ·))).ret with
      | none =>
        simp only [TimeM.ret_pure]
        exact hsingle U
      | some C_sub =>
        rw [hopt] at hfind
        obtain ⟨x, _, hx2, hC_sub_eq⟩ := hfind
        obtain ⟨_, _, _, hC_add⟩ := cleanClusterTime_nonfallback (G.induceFinset U) hx2
        let C := liftSub C_sub
        have hCU : C ⊆ U := liftSub_subset C_sub
        have hC_card2 : 2 ≤ C.card := by
          rw [card_liftSub, hC_sub_eq, hC_add]
          exact hx2.trans (Finset.card_le_card Finset.subset_union_left)
        have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
        have hrem_card : (U \ C).card ≤ k := by
          have h1 := Finset.card_sdiff_add_card_eq_card hCU
          omega
        obtain ⟨hrec_sub, hrec_uniq, hrec_nemp⟩ := ih (U \ C) hrem_card
        simp only [TimeM.ret_bind, TimeM.ret_pure]
        set rest := (bbcLoopTime G k (U \ C)).ret
        refine ⟨?_, ?_, ?_⟩
        · intro P hP
          rcases Finset.mem_insert.mp hP with rfl | hP'
          · exact hCU
          · exact (hrec_sub P hP').trans Finset.sdiff_subset
        · intro v hv
          by_cases hvC : v ∈ C
          · refine ⟨C, ⟨Finset.mem_insert_self C rest, hvC⟩, ?_⟩
            rintro P ⟨hP, hvP⟩
            rcases Finset.mem_insert.mp hP with rfl | hP'
            · rfl
            · exact absurd hvC (Finset.mem_sdiff.mp (hrec_sub P hP' hvP)).2
          · have hvR : v ∈ U \ C := Finset.mem_sdiff.mpr ⟨hv, hvC⟩
            obtain ⟨P, ⟨hP, hvP⟩, hPuniq⟩ := hrec_uniq v hvR
            refine ⟨P, ⟨Finset.mem_insert_of_mem hP, hvP⟩, ?_⟩
            rintro Q ⟨hQ, hvQ⟩
            rcases Finset.mem_insert.mp hQ with rfl | hQ'
            · exact absurd hvQ hvC
            · exact hPuniq Q ⟨hQ', hvQ⟩
        · intro hemp
          rcases Finset.mem_insert.mp hemp with hCe | hre
          · exact hCne.ne_empty hCe.symm
          · exact hrec_nemp hre

/-- Cleanliness and separation invariants of `bbcLoopTime G fuel U` on a complete graph `G`. -/
private theorem bbcLoopTime_invariants (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (hG : G.IsComplete) :
    ∀ (fuel : ℕ) (U : Finset V), U.card ≤ fuel →
      let parts := (bbcLoopTime G fuel U).ret
      (∀ P ∈ parts, 2 ≤ P.card →
        (G.induceFinset P).IsDeltaClean (13 * deltaParam) ∅ Finset.univ) ∧
      (∀ 𝒪' : Clustering V,
        (∀ D ∈ 𝒪'.parts, 2 ≤ D.card → G.IsDeltaClean deltaParam ∅ D) →
        (∀ D ∈ 𝒪'.parts, 2 ≤ D.card → D ⊆ U ∨ Disjoint D U) →
        ∀ u ∈ U, ∀ v ∈ U,
          (∃ P ∈ parts, u ∈ P ∧ v ∉ P) → 𝒪'.part u ≠ 𝒪'.part v) := by
  intro fuel
  have hsingle_clean : ∀ U : Finset V,
      ∀ P ∈ U.image (fun v => ({v} : Finset V)), 2 ≤ P.card →
        (G.induceFinset P).IsDeltaClean (13 * deltaParam) ∅ Finset.univ := by
    intro U P hP h2
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hP
    simp at h2
  -- Helper: `13δ`-cleanliness restricts from `G[U]` to `G[liftSub C_sub]`.
  have hclean_restrict : ∀ (U : Finset V) (C_sub : Finset {v : V // v ∈ U}),
      (G.induceFinset U).IsDeltaClean (13 * deltaParam) ∅ C_sub →
      (G.induceFinset (liftSub C_sub)).IsDeltaClean (13 * deltaParam) ∅ Finset.univ := by
    intro U C_sub hcl
    have hvg := ((G.induceFinset U).isDeltaClean_of_subset (Finset.empty_subset C_sub) hcl).1
    rw [(G.induceFinset (liftSub C_sub)).isDeltaClean_iff]
    refine Or.inl ⟨Finset.disjoint_empty_right _, ?_⟩
    intro ⟨v, hv⟩ _
    obtain ⟨hvU, hvC⟩ := mem_liftSub.mp hv
    have hg := hvg ⟨v, hvU⟩ (by simp [hvC])
    refine ⟨?_, ?_⟩
    · have hcard : ((G.induceFinset (liftSub C_sub)).negNeighbors ⟨v, hv⟩ ∩ Finset.univ).card ≤
          ((G.induceFinset U).negNeighbors ⟨v, hvU⟩ ∩ C_sub).card := by
        refine Finset.card_le_card_of_injOn (fun w => ⟨w.1, (mem_liftSub.mp w.2).1⟩) ?_ ?_
        · intro w hw
          simp only [Finset.mem_coe, Finset.mem_inter, SignedGraph.mem_negNeighbors,
            Finset.mem_univ, and_true] at hw ⊢
          exact ⟨hw, (mem_liftSub.mp w.2).2⟩
        · intro w₁ _ w₂ _ heq
          have hval : w₁.1 = w₂.1 := congrArg (fun x : {z : V // z ∈ U} => x.1) heq
          exact Subtype.ext hval
      have hcardR : (((G.induceFinset (liftSub C_sub)).negNeighbors ⟨v, hv⟩ ∩
          Finset.univ).card : ℝ) ≤ (((G.induceFinset U).negNeighbors ⟨v, hvU⟩ ∩ C_sub).card : ℝ) :=
        by exact_mod_cast hcard
      have huniv : (Finset.univ : Finset {x : V // x ∈ liftSub C_sub}).card = C_sub.card := by
        rw [Finset.card_univ, Fintype.card_coe, card_liftSub]
      rw [huniv]
      exact hcardR.trans hg.neg_le
    · have hemp : (G.induceFinset (liftSub C_sub)).posNeighbors ⟨v, hv⟩ \ Finset.univ = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)
      rw [hemp, Finset.card_empty, Nat.cast_zero, deltaParam_eq]
      positivity
  -- Helper: if `𝒪'` is `δ`-clean on `G` and respects `U`, its restriction is `δ`-clean on `G[U]`.
  have hclean_sub : ∀ (U : Finset V) (𝒪' : Clustering V),
      (∀ D ∈ 𝒪'.parts, 2 ≤ D.card → G.IsDeltaClean deltaParam ∅ D) →
      (∀ D ∈ 𝒪'.parts, 2 ≤ D.card → D ⊆ U ∨ Disjoint D U) →
      ∀ P ∈ (restrictClustering 𝒪' U).parts, 2 ≤ P.card →
        (G.induceFinset U).IsDeltaClean deltaParam ∅ P := by
    intro U 𝒪' h𝒪'_clean hU_inv P hP hP2
    obtain ⟨x, hxP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    have hPe : P = (restrictClustering 𝒪' U).part x :=
      ((restrictClustering 𝒪' U).part_eq_of_mem hP hxP).symm
    let D := 𝒪'.part x.1
    have hD_mem : D ∈ 𝒪'.parts := 𝒪'.part_mem.mpr (Finset.mem_univ x.1)
    have hP_sub_D : liftSub P ⊆ D := by
      intro z hz
      obtain ⟨hzU, hzP⟩ := mem_liftSub.mp hz
      have hsame : (restrictClustering 𝒪' U).part ⟨z, hzU⟩ = (restrictClustering 𝒪' U).part x :=
        ((restrictClustering 𝒪' U).part_eq_of_mem hP hzP).trans hPe
      have hpart_eq : 𝒪'.part z = 𝒪'.part x.1 :=
        (restrictClustering_part_eq_iff 𝒪' U ⟨z, hzU⟩ x).mp hsame
      change z ∈ 𝒪'.part x.1
      rw [← hpart_eq]
      exact 𝒪'.mem_part (Finset.mem_univ z)
    have hD2 : 2 ≤ D.card := by
      have := Finset.card_le_card hP_sub_D
      rw [card_liftSub] at this
      omega
    have hDU : D ⊆ U := by
      rcases hU_inv D hD_mem hD2 with hsub | hdisj
      · exact hsub
      · exfalso; exact Finset.disjoint_left.mp hdisj (𝒪'.mem_part (Finset.mem_univ x.1)) x.2
    have hlift_eq : liftSub P = D := by
      apply Finset.Subset.antisymm hP_sub_D
      intro z hzD
      refine mem_liftSub.mpr ⟨hDU hzD, ?_⟩
      have hpart_eq : 𝒪'.part z = 𝒪'.part x.1 :=
        (𝒪'.mem_part_iff_part_eq_part (Finset.mem_univ z) (Finset.mem_univ x.1)).mp hzD
      have hsame := (restrictClustering_part_eq_iff 𝒪' U ⟨z, hDU hzD⟩ x).mpr hpart_eq
      rw [hPe, ← hsame]
      exact (restrictClustering 𝒪' U).mem_part (Finset.mem_univ (⟨z, hDU hzD⟩ : {w // w ∈ U}))
    have hP_card : P.card = D.card := by rw [← card_liftSub, hlift_eq]
    have hvg := (G.isDeltaClean_of_subset (Finset.empty_subset D) (h𝒪'_clean D hD_mem hD2)).1
    rw [(G.induceFinset U).isDeltaClean_iff]
    refine Or.inl ⟨Finset.disjoint_empty_right _, ?_⟩
    intro y hyP
    have hyD : y.1 ∈ D := hP_sub_D (mem_liftSub.mpr ⟨y.2, hyP⟩)
    have hgy := hvg y.1 (by simp [hyD])
    refine ⟨?_, ?_⟩
    · rw [hP_card]
      have hcard :
          ((G.induceFinset U).negNeighbors y ∩ P).card ≤ (G.negNeighbors y.1 ∩ D).card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
        intro w hw
        simp only [Finset.mem_coe, Finset.mem_inter, SignedGraph.mem_negNeighbors] at hw ⊢
        exact ⟨hw.1, hP_sub_D (mem_liftSub.mpr ⟨w.2, hw.2⟩)⟩
      exact (show (((G.induceFinset U).negNeighbors y ∩ P).card : ℝ) ≤
        ((G.negNeighbors y.1 ∩ D).card : ℝ) by exact_mod_cast hcard).trans hgy.neg_le
    · rw [hP_card]
      have hcard :
          ((G.induceFinset U).posNeighbors y \ P).card ≤ (G.posNeighbors y.1 \ D).card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
        intro w hw
        simp only [Finset.mem_coe, Finset.mem_sdiff, SignedGraph.mem_posNeighbors] at hw ⊢
        refine ⟨hw.1, fun hwD => hw.2 ?_⟩
        obtain ⟨_, hwP⟩ := mem_liftSub.mp (hlift_eq ▸ hwD)
        exact hwP
      exact (show (((G.induceFinset U).posNeighbors y \ P).card : ℝ) ≤
        ((G.posNeighbors y.1 \ D).card : ℝ) by exact_mod_cast hcard).trans hgy.pos_le
  induction fuel with
  | zero =>
    intro U hU
    have hUe : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hU)
    subst hUe
    simp only [bbcLoopTime, TimeM.ret_pure]
    exact ⟨hsingle_clean ∅, fun _ _ _ u hu => absurd hu (Finset.notMem_empty u)⟩
  | succ k ih =>
    intro U hU
    simp only [bbcLoopTime, TimeM.ret_bind]
    by_cases hU1 : U.card ≤ 1
    · simp only [hU1, ↓reduceIte, TimeM.ret_pure]
      refine ⟨hsingle_clean U, ?_⟩
      intro _ _ _ u hu v hv ⟨P, _, huP, hvP⟩
      exact absurd (Finset.card_le_one.mp hU1 u hu v hv ▸ huP) hvP
    · simp only [hU1, ↓reduceIte, TimeM.ret_bind]
      have hfind := findCleanClusterAux_spec G U (U.attach.sort (· ≤ ·))
      cases hopt : (findCleanClusterAux G U (U.attach.sort (· ≤ ·))).ret with
      | none =>
        rw [hopt] at hfind
        simp only [TimeM.ret_pure]
        refine ⟨hsingle_clean U, ?_⟩
        intro 𝒪' h𝒪'_clean hU_inv u hu v hv ⟨P, _, huP, hvP⟩
        have huv : u ≠ v := fun h => hvP (h ▸ huP)
        intro hsame
        have hP_sub : 2 ≤ ((restrictClustering 𝒪' U).part ⟨u, hu⟩).card := by
          have hv_in : (⟨v, hv⟩ : {w // w ∈ U}) ∈ (restrictClustering 𝒪' U).part ⟨u, hu⟩ := by
            have h1 := (restrictClustering_part_eq_iff 𝒪' U ⟨v, hv⟩ ⟨u, hu⟩).mpr hsame.symm
            rw [← h1]
            exact (restrictClustering 𝒪' U).mem_part (Finset.mem_univ (⟨v, hv⟩ : {w // w ∈ U}))
          have hu_in : (⟨u, hu⟩ : {w // w ∈ U}) ∈ (restrictClustering 𝒪' U).part ⟨u, hu⟩ :=
            (restrictClustering 𝒪' U).mem_part (Finset.mem_univ (⟨u, hu⟩ : {w // w ∈ U}))
          have hsub : ({⟨u, hu⟩, ⟨v, hv⟩} : Finset {w // w ∈ U}) ⊆
              (restrictClustering 𝒪' U).part ⟨u, hu⟩ := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hu_in
            · exact (Finset.mem_singleton.mp hz') ▸ hv_in
          calc 2 = ({⟨u, hu⟩, ⟨v, hv⟩} : Finset {w // w ∈ U}).card :=
              (Finset.card_pair (fun h => huv (congrArg Subtype.val h))).symm
            _ ≤ ((restrictClustering 𝒪' U).part ⟨u, hu⟩).card := Finset.card_le_card hsub
        have hspec := cleanCluster_empty_spec_of_part (G.induceFinset U)
          (G.isComplete_induceFinset hG U) (hclean_sub U 𝒪' h𝒪'_clean hU_inv)
          ((restrictClustering 𝒪' U).part_mem.mpr (Finset.mem_univ (⟨u, hu⟩ : {w // w ∈ U})))
          hP_sub ((restrictClustering 𝒪' U).mem_part (Finset.mem_univ (⟨u, hu⟩ : {w // w ∈ U})))
        have h2le : 2 ≤ (cleanClusterTime (G.induceFinset U) ∅ ⟨u, hu⟩).ret.1.card := by
          by_contra hlt
          have h1 : (cleanClusterTime (G.induceFinset U) ∅ ⟨u, hu⟩).ret.1.card = 1 := by
            have hpos : 1 ≤ (cleanClusterTime (G.induceFinset U) ∅ ⟨u, hu⟩).ret.1.card :=
              Finset.card_pos.mpr ⟨⟨u, hu⟩, hspec.1⟩
            omega
          obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp h1
          have hC'eq : (cleanClusterTime (G.induceFinset U) ∅ ⟨u, hu⟩).ret.1 = {⟨u, hu⟩} := by
            have : (⟨u, hu⟩ : {z // z ∈ U}) ∈ ({w₀} : Finset {z // z ∈ U}) := hw₀ ▸ hspec.1
            have heq : (⟨u, hu⟩ : {z // z ∈ U}) = w₀ := Finset.mem_singleton.mp this
            rw [hw₀, heq]
          have hgC' := ((G.induceFinset U).isDeltaClean_of_subset (Finset.empty_subset _)
            hspec.2.1).1 ⟨u, hu⟩ (by simp [hspec.1])
          have hpos0 : ((G.induceFinset U).posNeighbors ⟨u, hu⟩ \ {⟨u, hu⟩}).card = 0 := by
            have hle := hgC'.pos_le
            rw [hC'eq, Finset.card_singleton, Nat.cast_one, deltaParam_eq] at hle
            have hlt1 : (((G.induceFinset U).posNeighbors ⟨u, hu⟩ \ {⟨u, hu⟩}).card : ℝ) < 1 := by
              linarith
            have hltN : ((G.induceFinset U).posNeighbors ⟨u, hu⟩ \ {⟨u, hu⟩}).card < 1 := by
              exact_mod_cast hlt1
            omega
          have hDclean := hclean_sub U 𝒪' h𝒪'_clean hU_inv _
            ((restrictClustering 𝒪' U).part_mem.mpr (Finset.mem_univ (⟨u, hu⟩ : {w // w ∈ U})))
            hP_sub
          have hgD := ((G.induceFinset U).isDeltaClean_of_subset (Finset.empty_subset _) hDclean).1
            ⟨u, hu⟩ (Finset.mem_sdiff.mpr
              ⟨(restrictClustering 𝒪' U).mem_part (Finset.mem_univ (⟨u, hu⟩ : {w // w ∈ U})),
                Finset.notMem_empty _⟩)
          have hsub_neg : ((restrictClustering 𝒪' U).part ⟨u, hu⟩).erase ⟨u, hu⟩ ⊆
              (G.induceFinset U).negNeighbors ⟨u, hu⟩ ∩ (restrictClustering 𝒪' U).part ⟨u, hu⟩ := by
            intro w hw
            have hwu : w ≠ ⟨u, hu⟩ := (Finset.mem_erase.mp hw).1
            have hwD : w ∈ (restrictClustering 𝒪' U).part ⟨u, hu⟩ := (Finset.mem_erase.mp hw).2
            rcases ((G.induceFinset U).isComplete_iff.mp (G.isComplete_induceFinset hG U))
                ⟨u, hu⟩ w hwu.symm with hp | hn
            · exfalso
              have hmem : w ∈ (G.induceFinset U).posNeighbors ⟨u, hu⟩ \ {⟨u, hu⟩} :=
                Finset.mem_sdiff.mpr ⟨((G.induceFinset U).mem_posNeighbors).mpr hp,
                  by simpa using hwu⟩
              have hpos_c := Finset.card_pos.mpr ⟨w, hmem⟩
              omega
            · exact Finset.mem_inter.mpr ⟨((G.induceFinset U).mem_negNeighbors).mpr hn, hwD⟩
          have hneg_ge : ((restrictClustering 𝒪' U).part ⟨u, hu⟩).card - 1 ≤
              ((G.induceFinset U).negNeighbors ⟨u, hu⟩ ∩
                (restrictClustering 𝒪' U).part ⟨u, hu⟩).card := by
            rw [← Finset.card_erase_of_mem
              ((restrictClustering 𝒪' U).mem_part (Finset.mem_univ (⟨u, hu⟩ : {w // w ∈ U})))]
            exact Finset.card_le_card hsub_neg
          have hneg_le := hgD.neg_le
          have hD2R : (2 : ℝ) ≤ (((restrictClustering 𝒪' U).part ⟨u, hu⟩).card : ℝ) := by
            exact_mod_cast hP_sub
          have hgeR : (((restrictClustering 𝒪' U).part ⟨u, hu⟩).card : ℝ) - 1 ≤
              (((G.induceFinset U).negNeighbors ⟨u, hu⟩ ∩
                (restrictClustering 𝒪' U).part ⟨u, hu⟩).card : ℝ) := by
            have h1' : 1 ≤ ((restrictClustering 𝒪' U).part ⟨u, hu⟩).card := by omega
            have h2' : ((((restrictClustering 𝒪' U).part ⟨u, hu⟩).card - 1 : ℕ) : ℝ) ≤
                (((G.induceFinset U).negNeighbors ⟨u, hu⟩ ∩
                  (restrictClustering 𝒪' U).part ⟨u, hu⟩).card : ℝ) := by
              exact_mod_cast hneg_ge
            rw [Nat.cast_sub h1', Nat.cast_one] at h2'
            exact h2'
          rw [deltaParam_eq] at hneg_le
          linarith
        have hlt := hfind ⟨u, hu⟩ (by simp [Finset.mem_sort])
        omega
      | some C_sub =>
        rw [hopt] at hfind
        obtain ⟨x, _, hx2, hC_sub_eq⟩ := hfind
        obtain ⟨_, _, hC'_clean, hC_add⟩ := cleanClusterTime_nonfallback (G.induceFinset U) hx2
        have hC_sub_13 : (G.induceFinset U).IsDeltaClean (13 * deltaParam) ∅ C_sub := by
          rw [hC_sub_eq, hC_add]
          exact cleanCluster_isThirteenDeltaClean (G.induceFinset U) (Finset.empty_subset _)
            (Finset.card_pos.mp (by omega)) hC'_clean (by simp [deltaParam_eq])
        let C := liftSub C_sub
        have hCU : C ⊆ U := liftSub_subset C_sub
        have hC_card2 : 2 ≤ C.card := by
          rw [card_liftSub, hC_sub_eq, hC_add]
          exact hx2.trans (Finset.card_le_card Finset.subset_union_left)
        have hrem_card : (U \ C).card ≤ k := by
          have h1 := Finset.card_sdiff_add_card_eq_card hCU
          omega
        obtain ⟨hrec_clean, hrec_sep⟩ := ih (U \ C) hrem_card
        have hrec_sub := (bbcLoopTime_isPartition G k (U \ C) hrem_card).1
        simp only [TimeM.ret_bind, TimeM.ret_pure]
        refine ⟨?_, ?_⟩
        · intro P hP hP2
          rcases Finset.mem_insert.mp hP with rfl | hP'
          · exact hclean_restrict U C_sub hC_sub_13
          · exact hrec_clean P hP' hP2
        · intro 𝒪' h𝒪'_clean hU_inv u hu v hv ⟨P, hP, huP, hvP⟩
          have hcases := cleanCluster_empty_cases (G.induceFinset U)
            (G.isComplete_induceFinset hG U) (hclean_sub U 𝒪' h𝒪'_clean hU_inv)
            (Finset.card_pos.mp (by omega)) hC'_clean
          rw [← hC_add, ← hC_sub_eq] at hcases
          have hC_no_split : ∀ a ∈ U, ∀ b ∈ U, a ∈ C → b ∉ C → 𝒪'.part a ≠ 𝒪'.part b := by
            intro a ha b hb haC hbC hsame
            have hD_sub : (restrictClustering 𝒪' U).part ⟨a, ha⟩ ∈
                (restrictClustering 𝒪' U).parts :=
              (restrictClustering 𝒪' U).part_mem.mpr (Finset.mem_univ (⟨a, ha⟩ : {w // w ∈ U}))
            have ha_in : (⟨a, ha⟩ : {w // w ∈ U}) ∈ (restrictClustering 𝒪' U).part ⟨a, ha⟩ :=
              (restrictClustering 𝒪' U).mem_part (Finset.mem_univ (⟨a, ha⟩ : {w // w ∈ U}))
            have hb_in : (⟨b, hb⟩ : {w // w ∈ U}) ∈ (restrictClustering 𝒪' U).part ⟨a, ha⟩ := by
              have h1 := (restrictClustering_part_eq_iff 𝒪' U ⟨b, hb⟩ ⟨a, ha⟩).mpr hsame.symm
              rw [← h1]
              exact (restrictClustering 𝒪' U).mem_part (Finset.mem_univ (⟨b, hb⟩ : {w // w ∈ U}))
            have hab : a ≠ b := fun h => hbC (h ▸ haC)
            have hcard2 : 2 ≤ ((restrictClustering 𝒪' U).part ⟨a, ha⟩).card := by
              have hsub : ({⟨a, ha⟩, ⟨b, hb⟩} : Finset {w // w ∈ U}) ⊆
                  (restrictClustering 𝒪' U).part ⟨a, ha⟩ := by
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact ha_in
                · exact (Finset.mem_singleton.mp hz') ▸ hb_in
              calc 2 = ({⟨a, ha⟩, ⟨b, hb⟩} : Finset {w // w ∈ U}).card :=
                  (Finset.card_pair (fun h => hab (congrArg Subtype.val h))).symm
                _ ≤ ((restrictClustering 𝒪' U).part ⟨a, ha⟩).card := Finset.card_le_card hsub
            have ha_sub : ⟨a, ha⟩ ∈ C_sub := (mem_liftSub.mp haC).2
            rcases hcases with hall_single | ⟨D, _, _, hD_sub_C, hD_disj⟩
            · have := hall_single ⟨a, ha⟩ ha_sub
              omega
            · by_cases heq : (restrictClustering 𝒪' U).part ⟨a, ha⟩ = D
              · exact hbC (mem_liftSub.mpr ⟨hb, hD_sub_C (heq ▸ hb_in)⟩)
              · exact Finset.disjoint_left.mp (hD_disj _ hD_sub heq hcard2) ha_sub ha_in
          have hrem_inv : ∀ D ∈ 𝒪'.parts, 2 ≤ D.card → D ⊆ U \ C ∨ Disjoint D (U \ C) := by
            intro D hD_mem hD2
            rcases hU_inv D hD_mem hD2 with hDU | hdisj
            · by_cases hhit : (D ∩ C).Nonempty
              · right
                rw [Finset.disjoint_left]
                intro w hwD hwUC
                obtain ⟨a, ha⟩ := hhit
                have haD := (Finset.mem_inter.mp ha).1
                have haC := (Finset.mem_inter.mp ha).2
                have hwU := (Finset.mem_sdiff.mp hwUC).1
                have hwC := (Finset.mem_sdiff.mp hwUC).2
                have hsame : 𝒪'.part a = 𝒪'.part w :=
                  (𝒪'.part_eq_of_mem hD_mem haD).trans (𝒪'.part_eq_of_mem hD_mem hwD).symm
                exact hC_no_split a (hDU haD) w hwU haC hwC hsame
              · left
                intro w hwD
                exact Finset.mem_sdiff.mpr
                  ⟨hDU hwD, fun hwC => hhit ⟨w, Finset.mem_inter.mpr ⟨hwD, hwC⟩⟩⟩
            · right
              exact Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj
          rcases Finset.mem_insert.mp hP with rfl | hP'
          · exact hC_no_split u hu v hv huP hvP
          · have huR : u ∈ U \ C := hrec_sub P hP' huP
            by_cases hvC : v ∈ C
            · exact (hC_no_split v hv u hu hvC (Finset.mem_sdiff.mp huR).2).symm
            · exact hrec_sep 𝒪' h𝒪'_clean hrem_inv u huR v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩)
                ⟨P, hP', huP, hvP⟩

/-- **Bansal–Blum–Chawla style complete-graph correlation clustering algorithm** inside `TimeM ℕ`
(using `cleanClusterTime` at `δ = 1 / 65`). -/
def bbcClusterTime (G : SignedGraph V) [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj] :
    TimeM ℕ (Clustering V) := do
  let res := bbcLoopTime G (Fintype.card V) Finset.univ
  TimeM.tick (res.time + 1)
  have hpart := bbcLoopTime_isPartition G (Fintype.card V) Finset.univ (by simp)
  pure (Finpartition.ofExistsUnique res.ret hpart.1 hpart.2.1 hpart.2.2)

theorem bbcClusterTime_time_le (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] :
    (bbcClusterTime G).time ≤ 5 * (Fintype.card V + 1) ^ 5 := by
  simp only [bbcClusterTime, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  set n := Fintype.card V
  have hloop : (bbcLoopTime G n Finset.univ).time ≤ n * (4 * (n + 1) ^ 4) :=
    bbcLoopTime_time_le G n Finset.univ
  have h1 : n * (4 * (n + 1) ^ 4) ≤ 4 * (n + 1) ^ 5 := by
    calc n * (4 * (n + 1) ^ 4)
        ≤ (n + 1) * (4 * (n + 1) ^ 4) := Nat.mul_le_mul_right _ (Nat.le_succ n)
      _ = 4 * (n + 1) ^ 5 := by ring
  have h2 : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow 5 (n + 1) (Nat.succ_pos n)
  omega

/-- **Approximation guarantee of `bbcClusterTime`**: on any complete signed graph `G`,
`G.mistakes (bbcClusterTime G).ret ≤ 17162 * G.optMistakes`. -/
theorem bbcClusterTime_approx (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (hG : G.IsComplete) :
    G.mistakes (bbcClusterTime G).ret ≤ 17162 * G.optMistakes := by
  obtain ⟨hclean_parts, hsep⟩ := bbcLoopTime_invariants G hG (Fintype.card V) Finset.univ (by simp)
  set 𝒞 := (bbcClusterTime G).ret
  have h𝒞_parts : 𝒞.parts = (bbcLoopTime G (Fintype.card V) Finset.univ).ret := by
    simp [𝒞, bbcClusterTime]
  obtain ⟨𝒪, 𝒪', _, h𝒪_opt, _, h𝒪'_clean, _, _, h𝒪'_bound⟩ :=
    exists_deltaClean_clustering_sharp G ∅ (δ := deltaParam) (by norm_num [deltaParam_eq])
  -- 1. `G.posMistakes 𝒞 ≤ G.posMistakes 𝒪'`.
  have hpos_le : G.posMistakes 𝒞 ≤ G.posMistakes 𝒪' := by
    rw [G.posMistakes_eq_card_filter 𝒞, G.posMistakes_eq_card_filter 𝒪']
    refine Finset.card_le_card fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
        decide_eq_true_eq] at he ⊢
      refine ⟨he.1, ?_⟩
      have hP_mem : 𝒞.part u ∈ (bbcLoopTime G (Fintype.card V) Finset.univ).ret :=
        h𝒞_parts ▸ 𝒞.part_mem.mpr (Finset.mem_univ u)
      have huP : u ∈ 𝒞.part u := 𝒞.mem_part (Finset.mem_univ u)
      have hvP : v ∉ 𝒞.part u := fun h => he.2
        ((𝒞.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u)).mp h).symm
      exact hsep 𝒪' (fun D hD hD2 => h𝒪'_clean D hD hD2 (by simp [𝒪'.nonempty_of_mem_parts hD]))
        (fun D _ _ => Or.inl (Finset.subset_univ D))
        u (Finset.mem_univ u) v (Finset.mem_univ v) ⟨𝒞.part u, hP_mem, huP, hvP⟩
  -- 2. `G.negMistakes 𝒞 ≤ G.mistakes 𝒪`.
  have hneg_le : G.negMistakes 𝒞 ≤ G.mistakes 𝒪 := by
    have hsplit : G.negMistakes 𝒞 = ∑ P ∈ 𝒞.parts, (G.negEdgesWithin P).card := by
      rw [G.negMistakes_eq_card_filter 𝒞]
      have hcov : (G.neg.edgeFinset.filter fun e =>
          Sym2.lift ⟨fun u v => decide (𝒞.part u = 𝒞.part v),
            fun _ _ => by simp [eq_comm]⟩ e = true) =
          𝒞.parts.biUnion (fun P => G.negEdgesWithin P) := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
            decide_eq_true_eq, Finset.mem_biUnion, SignedGraph.mem_negEdgesWithin]
          constructor
          · rintro ⟨hadj, heq⟩
            refine ⟨𝒞.part u, 𝒞.part_mem.mpr (Finset.mem_univ u), hadj, fun w hw => ?_⟩
            rcases Sym2.mem_iff.mp hw with hwu | hwv
            · rw [hwu]; exact 𝒞.mem_part (Finset.mem_univ u)
            · rw [hwv, heq]; exact 𝒞.mem_part (Finset.mem_univ v)
          · rintro ⟨P, hP, hadj, hmem⟩
            have huP := hmem u (Sym2.mem_mk_left u v)
            have hvP := hmem v (Sym2.mem_mk_right u v)
            exact ⟨hadj, (𝒞.part_eq_of_mem hP huP).trans (𝒞.part_eq_of_mem hP hvP).symm⟩
      rw [hcov, Finset.card_biUnion]
      intro P₁ hP₁ P₂ hP₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he₁ he₂
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SignedGraph.mem_negEdgesWithin] at he₁ he₂
        exact Finset.disjoint_left.mp (𝒞.disjoint hP₁ hP₂ hne)
          (he₁.2 u (Sym2.mem_mk_left u v)) (he₂.2 u (Sym2.mem_mk_left u v))
    rw [hsplit, ← Finset.sum_attach 𝒞.parts (fun P => (G.negEdgesWithin P).card)]
    calc ∑ P ∈ 𝒞.parts.attach, (G.negEdgesWithin P.1).card
        ≤ ∑ P ∈ 𝒞.parts.attach, (G.induceFinset P.1).mistakes (restrictClustering 𝒪 P.1) := by
          refine Finset.sum_le_sum fun ⟨P, hP⟩ _ => ?_
          by_cases hP2 : 2 ≤ P.card
          · have hcl : (G.induceFinset P).IsDeltaClean (13 * deltaParam) ∅ Finset.univ :=
              hclean_parts P (h𝒞_parts ▸ hP) hP2
            have hle := card_negEdgesWithin_good_le_mistakes_of_clean (G.induceFinset P)
              ((G.induceFinset P).isGoodComplete_empty_of_isComplete
                (G.isComplete_induceFinset hG P))
              (Finset.empty_subset Finset.univ) hcl (by norm_num [deltaParam_eq])
              (by
                simp only [Finset.card_empty, Nat.cast_zero, zero_add, deltaParam_eq]
                have hnn : (0 : ℝ) ≤ ((Finset.univ : Finset {x // x ∈ P}).card : ℝ) :=
                  Nat.cast_nonneg _
                linarith)
              (restrictClustering 𝒪 P)
            have heq_neg : (G.negEdgesWithin P).card =
                ((G.induceFinset P).negEdgesWithin (Finset.univ \ ∅)).card := by
              simp only [Finset.sdiff_empty]
              refine (Finset.card_bij (fun e _ => Sym2.map (fun x : {x // x ∈ P} => x.1) e)
                ?_ ?_ ?_).symm
              · intro e he
                induction e using Sym2.ind with
                | _ u v =>
                  simp only [SignedGraph.mem_negEdgesWithin, SimpleGraph.mem_edgeFinset] at he ⊢
                  refine ⟨he.1, fun w hw => ?_⟩
                  rcases Sym2.mem_iff.mp hw with hwu | hwv
                  · exact hwu ▸ u.2
                  · exact hwv ▸ v.2
              · intro e₁ _ e₂ _ heq
                induction e₁ using Sym2.ind with
                | _ u₁ v₁ =>
                  induction e₂ using Sym2.ind with
                  | _ u₂ v₂ =>
                    change s(u₁.1, v₁.1) = s(u₂.1, v₂.1) at heq
                    rw [Sym2.eq_iff] at heq ⊢
                    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
                    · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
              · intro e he
                induction e using Sym2.ind with
                | _ u v =>
                  simp only [SignedGraph.mem_negEdgesWithin, SimpleGraph.mem_edgeFinset] at he
                  have hu := he.2 u (Sym2.mem_mk_left u v)
                  have hv := he.2 v (Sym2.mem_mk_right u v)
                  refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
                  simp only [SignedGraph.mem_negEdgesWithin, SimpleGraph.mem_edgeFinset]
                  exact ⟨he.1, fun _ _ => Finset.mem_univ _⟩
            rw [heq_neg]
            exact hle
          · have h0 : (G.negEdgesWithin P).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro e he
              induction e using Sym2.ind with
              | _ u v =>
                simp only [SignedGraph.mem_negEdgesWithin, SimpleGraph.mem_edgeFinset] at he
                have huv : u = v := Finset.card_le_one.mp (by omega)
                  u (he.2 u (Sym2.mem_mk_left u v)) v (he.2 v (Sym2.mem_mk_right u v))
                exact he.1.ne huv
            rw [h0]
            exact Nat.zero_le _
      _ ≤ G.mistakes 𝒪 := G.sum_mistakes_restrictClustering_le 𝒞 𝒪
  have hopt_eq : G.optMistakesRespecting ∅ = G.optMistakes := by
    obtain ⟨𝒪₁, _, h1⟩ := G.exists_optClusteringRespecting ∅
    obtain ⟨𝒪₂, h2⟩ := G.exists_optClustering
    have hle1 : G.optMistakes ≤ G.optMistakesRespecting ∅ := h1 ▸ G.optMistakes_le 𝒪₁
    have hle2 : G.optMistakesRespecting ∅ ≤ G.optMistakes :=
      h2 ▸ G.optMistakesRespecting_le (isRespecting_empty 𝒪₂)
    omega
  have h𝒪'_le : G.mistakes 𝒪' ≤ 17161 * G.optMistakes := by
    rw [hopt_eq, deltaParam_eq] at h𝒪'_bound
    have hR : (G.mistakes 𝒪' : ℝ) ≤ (17161 : ℝ) * (G.optMistakes : ℝ) := by linarith
    exact_mod_cast hR
  have hpos_le' : G.posMistakes 𝒞 ≤ G.mistakes 𝒪' := by
    rw [G.mistakes_eq_add 𝒪']; omega
  rw [h𝒪_opt, hopt_eq] at hneg_le
  rw [G.mistakes_eq_add 𝒞]
  omega

end BBCAlgorithm

end Papers.arxiv_2503_00281
