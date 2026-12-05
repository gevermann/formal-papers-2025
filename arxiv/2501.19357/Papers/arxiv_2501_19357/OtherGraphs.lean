module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bonnie Jacob, "Well-failed graphs",
   arXiv:2501.19357, https://arxiv.org/abs/2501.19357v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Families
public import Papers.arxiv_2501_19357.Basic

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Well-Failed Cycles, Closed-Neighborhood Reduction, Complete, Bipartite, and Petersen Graphs

Formalization of Section 4 (*Other well-failed graphs*, lines 500–577) of Bonnie C. Jacob,
*Well-failed graphs* (`arXiv:2501.19357v1`), under standard Lean axioms:

- **Proposition 4.1 (`isWellFailed_cycleGraph_iff`)**: for $n \ge 3$, `cycleGraph n` is well-failed
  if and only if $n \le 5$ or $n = 7$ (equivalently $n \in \{3, 4, 5, 7\}$).
- **Observation 4.2 (`IsFort.not_isMinimalFort_of_closedNeighborSet_subset`)**: if a fort $W$
  contains the closed neighborhood $N[v]$ of a vertex $v$ with $|N(v)| \ge 2$, then
  $W \setminus \{v\}$ is still a fort, so $W$ is not a minimal fort.
- **Proposition 4.3 (`isWellFailed_top`, `isWellFailed_completeBipartiteGraph`,
  `isWellFailed_petersenGraph`)**: every finite nonempty complete graph, every finite complete
  bipartite graph with nonempty parts, and the Petersen graph (`SimpleGraph.petersenGraph`) are
  well-failed.
- **Benchmark witnesses**: `isWellFailed_cycleGraph_{three,four,five,seven}`,
  `not_isWellFailed_cycleGraph_{six,eight}`, and
  `not_isMinimalFort_cycleGraph_four_closedNeighborSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_19357

open SimpleGraph

/-! ### 1. Well-Failed Cycle Graphs (Proposition 4.1) -/

section CycleGraphs

private lemma fin_val_add_one_cycle {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hkn : i.val + 1 = n := by omega
    rw [hkn, Nat.mod_self]

private lemma cycleGraph_adj_of_val_succ {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (hv : v.val = if u.val + 1 < n then u.val + 1 else 0) : (cycleGraph n).Adj u v := by
  have : NeZero n := ⟨by omega⟩
  have heq : u + 1 = v := by
    apply Fin.ext; rw [fin_val_add_one_cycle (by omega) u]; exact hv.symm
  exact heq ▸ TauCeti.cycleGraph_adj_add_one hn u

private lemma cycleGraph_adj_zero_of_one_or_last {n : ℕ} [NeZero n] (hn : 3 ≤ n) {v : Fin n}
    (hv : v.val = 1 ∨ v.val + 1 = n) : (cycleGraph n).Adj v 0 := by
  rcases hv with hv1 | hlast
  · exact (cycleGraph_adj_of_val_succ hn
      (by simp only [Fin.val_zero, Nat.zero_add]; split_ifs <;> omega)).symm
  · exact cycleGraph_adj_of_val_succ hn (by simp only [Fin.val_zero]; split_ifs <;> omega)

/-- On `cycleGraph n` (`3 ≤ n`), failed zero forcing sets coincide with independent sets. -/
theorem isFailedZeroForcingSet_cycleGraph_iff_isIndepSet {n : ℕ} (hn : 3 ≤ n) (S : Set (Fin n)) :
    (cycleGraph n).IsFailedZeroForcingSet S ↔ (cycleGraph n).IsIndepSet S := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun hS u hu v hv huv hadj ↦ hS ((isZeroForcingSet_cycleGraph_pair_of_adj hn hadj).mono
      (Set.pair_subset hu hv)), fun hind ↦ ?_⟩
  have hne : S ≠ Set.univ := fun huniv ↦ hind (huniv ▸ Set.mem_univ (0 : Fin n))
    (huniv ▸ Set.mem_univ (1 : Fin n))
    (fun h ↦ by have hv := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv)
    (TauCeti.cycleGraph_adj_add_one hn 0)
  have hst : (cycleGraph n).IsStalledZeroForcingSet S :=
    ((cycleGraph n).isStalledZeroForcingSet_iff_two_uncolored_neighbors S).mpr fun u hu ↦ by
      have hadj1 : (cycleGraph n).Adj u (u + 1) := TauCeti.cycleGraph_adj_add_one hn u
      have hadj2 : (cycleGraph n).Adj u (u - 1) :=
        (sub_add_cancel u 1 ▸ TauCeti.cycleGraph_adj_add_one hn (u - 1)).symm
      have hne_nb : u - 1 ≠ u + 1 := fun heq ↦ by
        have hv := congrArg Fin.val (congrArg (· + 1) heq)
        rw [sub_add_cancel, fin_val_add_one_cycle (by omega) (u + 1),
          fin_val_add_one_cycle (by omega) u] at hv
        split_ifs at hv <;> omega
      exact Or.inr ⟨u - 1, u + 1, hne_nb,
        fun hmem ↦ hind hu hmem ((cycleGraph n).ne_of_adj hadj2) hadj2,
        fun hmem ↦ hind hu hmem ((cycleGraph n).ne_of_adj hadj1) hadj1, hadj2, hadj1⟩
  exact hst.isFailedZeroForcingSet_of_ne_univ hne

/-- On `cycleGraph n` (`3 ≤ n`), maximal failed zero forcing sets are precisely maximal
independent sets. -/
theorem isMaximalFailedZeroForcingSet_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) (S : Set (Fin n)) :
    (cycleGraph n).IsMaximalFailedZeroForcingSet S ↔
      (cycleGraph n).IsIndepSet S ∧ ∀ v ∉ S, ∃ u ∈ S, (cycleGraph n).Adj v u := by
  rw [isMaximalFailedZeroForcingSet_iff_insert, isFailedZeroForcingSet_cycleGraph_iff_isIndepSet hn]
  refine and_congr_right fun hind ↦ forall₂_congr fun v _ ↦ ?_
  rw [← not_iff_not, ← isFailedZeroForcingSet_iff,
    isFailedZeroForcingSet_cycleGraph_iff_isIndepSet hn, not_exists]
  simp only [not_and]
  refine ⟨fun hind' u hu hadj ↦ hind' (Set.mem_insert v S) (Set.mem_insert_of_mem v hu)
      ((cycleGraph n).ne_of_adj hadj) hadj, fun hno x hx y hy hxy hadj ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hx with rfl | hxS <;>
    rcases Set.mem_insert_iff.mp hy with rfl | hyS
  · exact hxy rfl
  · exact hno y hyS hadj
  · exact hno x hxS hadj.symm
  · exact hind hxS hyS hxy hadj

private lemma not_cycleGraph_adj_add_two {n : ℕ} [NeZero n] (hn : 4 ≤ n) (v : Fin n) :
    ¬ (cycleGraph n).Adj v (v + 1 + 1) := by
  intro hadj
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h1 | h2
  · have hv := congrArg Fin.val h1
    rw [fin_val_add_one_cycle (by omega) (v + 1), fin_val_add_one_cycle (by omega) v] at hv
    split_ifs at hv <;> omega
  · have hv := congrArg Fin.val h2
    rw [fin_val_add_one_cycle (by omega) (v + 1 + 1),
      fin_val_add_one_cycle (by omega) (v + 1), fin_val_add_one_cycle (by omega) v] at hv
    split_ifs at hv <;> omega

private lemma cycleGraph_seven_exists_third_indep :
    ∀ u v : Fin 7, u ≠ v → ¬ (cycleGraph 7).Adj u v →
      ∃ w : Fin 7, w ≠ u ∧ w ≠ v ∧ ¬ (cycleGraph 7).Adj u w ∧ ¬ (cycleGraph 7).Adj v w := by
  decide

private lemma isWellFailed_cycleGraph_of_le_five_or_seven {n : ℕ} (hn : 3 ≤ n)
    (hcase : n ≤ 5 ∨ n = 7) : IsWellFailed (cycleGraph n) := by
  intro S hS
  refine isMaximumFailedZeroForcingSet_iff_ncard_eq.mpr ⟨hS.1, le_antisymm
    hS.1.ncard_le_failedZeroForcingNumber ?_⟩
  rw [failedZeroForcingNumber_cycleGraph hn]
  have hnot_le1 : ∀ {m : ℕ} (hm : 4 ≤ m) {T : Set (Fin m)},
      (cycleGraph m).IsMaximalFailedZeroForcingSet T → T.ncard ≤ 1 → False := by
    intro m hm T hT hT1
    have : NeZero m := ⟨by omega⟩
    have hTm := (isMaximalFailedZeroForcingSet_cycleGraph_iff (by omega) T).mp hT
    rcases (by omega : T.ncard = 0 ∨ T.ncard = 1) with h0 | h1
    · obtain rfl : T = ∅ := (Set.ncard_eq_zero (Set.toFinite T)).mp h0
      obtain ⟨u, hu, _⟩ := hTm.2 0 (by simp); simp at hu
    · obtain ⟨w, rfl⟩ := Set.ncard_eq_one.mp h1
      obtain ⟨u, hu, hadj⟩ := hTm.2 (w + 1 + 1) (by
        simp only [Set.mem_singleton_iff]; intro heq
        have hv := congrArg Fin.val heq
        rw [fin_val_add_one_cycle (by omega) (w + 1), fin_val_add_one_cycle (by omega) w] at hv
        split_ifs at hv <;> omega)
      rw [Set.mem_singleton_iff] at hu; subst u; exact not_cycleGraph_adj_add_two hm w hadj.symm
  rcases (by omega : n = 3 ∨ (n = 4 ∨ n = 5) ∨ n = 7) with rfl | (rfl | rfl) | rfl
  · by_contra hlt
    obtain rfl : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp (by omega)
    obtain ⟨u, hu, _⟩ := ((isMaximalFailedZeroForcingSet_cycleGraph_iff (by omega) ∅).mp hS).2
      0 (by simp); simp at hu
  · by_contra hlt; exact hnot_le1 (by omega) hS (by omega)
  · by_contra hlt; exact hnot_le1 (by omega) hS (by omega)
  · by_contra hlt
    by_cases hle1 : S.ncard ≤ 1
    · exact hnot_le1 (by omega) hS hle1
    · obtain ⟨u, v, huv, rfl⟩ := Set.ncard_eq_two.mp (by omega : S.ncard = 2)
      have hmaxl := (isMaximalFailedZeroForcingSet_cycleGraph_iff (by omega) ({u, v} : Set _)).mp hS
      obtain ⟨w, hwu, hwv, hnau, hnav⟩ := cycleGraph_seven_exists_third_indep u v huv
        fun hadj ↦ hmaxl.1 (by simp) (by simp) huv hadj
      obtain ⟨z, hz, hadj⟩ := hmaxl.2 w (by simp [hwu, hwv])
      rcases hz with rfl | rfl
      · exact hnau hadj.symm
      · exact hnav hadj.symm

private lemma not_isWellFailed_cycleGraph_of_six_or_eight_le {n : ℕ} (hn : n = 6 ∨ 8 ≤ n) :
    ¬ IsWellFailed (cycleGraph n) := by
  have : NeZero n := ⟨by omega⟩
  have hn6 : 6 ≤ n := by omega
  let S : Set (Fin n) := {i : Fin n | i.val % 2 = 0 ∧ i.val + 1 < n}
  let S' : Set (Fin n) := insert ⟨3, by omega⟩ (S \ {⟨2, by omega⟩, ⟨4, by omega⟩})
  have hS_indep : (cycleGraph n).IsIndepSet S := by
    intro a ha b hb _ hadj
    obtain ⟨ha1, ha2⟩ : a.val % 2 = 0 ∧ a.val + 1 < n := ha
    obtain ⟨hb1, hb2⟩ : b.val % 2 = 0 ∧ b.val + 1 < n := hb
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · rw [fin_val_add_one_cycle (by omega) a] at hb1 hb2; split_ifs at hb1 hb2; omega
    · rw [fin_val_add_one_cycle (by omega) b] at ha1 ha2; split_ifs at ha1 ha2; omega
  have hS_maxl : (cycleGraph n).IsMaximalFailedZeroForcingSet S := by
    refine (isMaximalFailedZeroForcingSet_cycleGraph_iff (by omega) S).mpr ⟨hS_indep, fun v hv ↦ ?_⟩
    simp only [S, Set.mem_ofPred_eq, not_and] at hv
    by_cases hodd : v.val % 2 = 1
    · exact ⟨⟨v.val - 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩,
        (cycleGraph_adj_of_val_succ (by omega) (by dsimp; split_ifs <;> omega)).symm⟩
    · exact ⟨0, ⟨by simp, by simp; omega⟩, cycleGraph_adj_zero_of_one_or_last (by omega)
        (Or.inr (by have := v.isLt; omega))⟩
  have hmemS' : ∀ x : Fin n,
      x ∈ S' ↔ x.val = 3 ∨ (x.val % 2 = 0 ∧ x.val ≠ 2 ∧ x.val ≠ 4 ∧ x.val + 1 < n) := by
    intro x; simp only [S', S, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, Fin.ext_iff]; omega
  have hS'_indep : (cycleGraph n).IsIndepSet S' := by
    intro a ha b hb _ hadj; rw [hmemS'] at ha hb
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · simp only [fin_val_add_one_cycle (by omega) a] at hb; split_ifs at hb <;> omega
    · simp only [fin_val_add_one_cycle (by omega) b] at ha; split_ifs at ha <;> omega
  have hS'_maxl : (cycleGraph n).IsMaximalFailedZeroForcingSet S' := by
    refine (isMaximalFailedZeroForcingSet_cycleGraph_iff (by omega) S').mpr
      ⟨hS'_indep, fun v hv ↦ ?_⟩
    have hvnot := mt (hmemS' v).mpr hv
    by_cases hv24 : v.val = 2 ∨ v.val = 4
    · refine ⟨⟨3, by omega⟩, (hmemS' ⟨3, by omega⟩).mpr (Or.inl rfl), ?_⟩
      rcases hv24 with hv2 | hv4
      · exact cycleGraph_adj_of_val_succ (by omega) (by dsimp; split_ifs <;> omega)
      · exact (cycleGraph_adj_of_val_succ (by omega) (by dsimp; split_ifs <;> omega)).symm
    · by_cases hv58 : v.val = 5 ∧ 8 ≤ n
      · exact ⟨⟨6, by omega⟩, (hmemS' ⟨6, by omega⟩).mpr (Or.inr (by dsimp; omega)),
          cycleGraph_adj_of_val_succ (by omega) (by dsimp; split_ifs <;> omega)⟩
      · by_cases hvodd : v.val % 2 = 1 ∧ v.val ≠ 5
        · exact ⟨⟨v.val - 1, by omega⟩,
            (hmemS' ⟨v.val - 1, by omega⟩).mpr (Or.inr (by dsimp; omega)),
            (cycleGraph_adj_of_val_succ (by omega) (by dsimp; split_ifs <;> omega)).symm⟩
        · exact ⟨0, (hmemS' 0).mpr (Or.inr (by simp; omega)), cycleGraph_adj_zero_of_one_or_last
            (by omega) (by have := v.isLt; omega)⟩
  have hS_pos : 3 ≤ S.ncard := by
    let f : Fin 3 → Fin n := fun k ↦ ⟨2 * k.val, by omega⟩
    have hle := Set.ncard_le_ncard (Set.range_subset_iff.mpr fun k ↦
      (⟨by dsimp [f]; omega, by dsimp [f]; omega⟩ : f k ∈ S)) (Set.toFinite S)
    rwa [Set.ncard_range_of_injective (fun a b hab ↦
      Fin.ext (by have := congrArg Fin.val hab; dsimp [f] at this; omega)), Nat.card_fin] at hle
  have hS'_lt : S'.ncard < S.ncard := by
    have hdiff := Set.ncard_sdiff (Set.pair_subset (by dsimp [S]; omega)
      (by dsimp [S]; omega) : ({⟨2, by omega⟩, ⟨4, by omega⟩} : Set (Fin n)) ⊆ S)
    rw [Set.ncard_pair (by simp [Fin.ext_iff])] at hdiff
    rw [Set.ncard_insert_of_notMem (fun h ↦ by have := h.1.1; dsimp at this; omega)
      (Set.toFinite _), hdiff]; omega
  exact fun hwf ↦ by
    have heq := (isWellFailed_iff_forall_isMaximalFailedZeroForcingSet_ncard_eq.mp hwf)
      S' S hS'_maxl hS_maxl
    omega

/-- **Classification of well-failed cycle graphs (Proposition 4.1)**: for `3 ≤ n`, `cycleGraph n`
is well-failed if and only if `n ≤ 5 ∨ n = 7`. -/
theorem isWellFailed_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) :
    IsWellFailed (cycleGraph n) ↔ n ≤ 5 ∨ n = 7 :=
  ⟨fun hwf ↦ by_contra fun hnot ↦ not_isWellFailed_cycleGraph_of_six_or_eight_le (by omega) hwf,
    isWellFailed_cycleGraph_of_le_five_or_seven hn⟩

/-- Set-membership form of Proposition 4.1: for `3 ≤ n`, `cycleGraph n` is well-failed if and
only if `n ∈ ({3, 4, 5, 7} : Set ℕ)`. -/
theorem isWellFailed_cycleGraph_iff_mem {n : ℕ} (hn : 3 ≤ n) :
    IsWellFailed (cycleGraph n) ↔ n ∈ ({3, 4, 5, 7} : Set ℕ) := by
  rw [isWellFailed_cycleGraph_iff hn]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- Isomorphism-invariant classification of well-failed cycle graphs: any graph `G` isomorphic to
`cycleGraph n` (`3 ≤ n`) is well-failed if and only if `n ≤ 5 ∨ n = 7`. -/
theorem isWellFailed_iff_of_iso_cycleGraph {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (e : G ≃g cycleGraph n) (hn : 3 ≤ n) :
    IsWellFailed G ↔ n ≤ 5 ∨ n = 7 :=
  (isWellFailed_iff_of_iso e).trans (isWellFailed_cycleGraph_iff hn)

end CycleGraphs

/-! ### 2. Closed-Neighborhood Non-Minimality Criterion (Observation 4.2) -/

section ClosedNeighborhood

variable {V : Type*}

/-- **Observation 4.2 (`obs:closedneighborhoodnotfort`)**: if `W` is a fort of `G` containing the
closed neighborhood `insert v (G.neighborSet v)` of a vertex `v` with nontrivial open neighborhood
`(G.neighborSet v).Nontrivial`, then `W \ {v}` is still a fort, so `W` is not a minimal fort. -/
theorem IsFort.not_isMinimalFort_of_closedNeighborSet_subset {G : SimpleGraph V} {W : Set V}
    (hW : IsFort G W) {v : V} (hsub : insert v (G.neighborSet v) ⊆ W)
    (hnv : (G.neighborSet v).Nontrivial) : ¬ IsMinimalFort G W := by
  intro hmin
  have hvW : v ∈ W := hsub (Set.mem_insert v _)
  have hfort_sdiff : IsFort G (W \ {v}) := by
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := hnv
    have hw₁_mem : w₁ ∈ W \ {v} := ⟨hsub (Set.mem_insert_of_mem v hw₁), (G.ne_of_adj hw₁).symm⟩
    have hw₂_mem : w₂ ∈ W \ {v} := ⟨hsub (Set.mem_insert_of_mem v hw₂), (G.ne_of_adj hw₂).symm⟩
    refine ⟨⟨w₁, hw₁_mem⟩, fun x hx ↦ ?_⟩
    by_cases hxv : x = v
    · subst hxv; rintro ⟨_, ⟨_, _⟩, huniq⟩
      exact hne ((huniq w₁ ⟨hw₁, hw₁_mem⟩).trans (huniq w₂ ⟨hw₂, hw₂_mem⟩).symm)
    · have hxW : x ∉ W := fun hmem ↦ hx ⟨hmem, hxv⟩
      have hx_not_adj : ¬ G.Adj x v := fun hadj ↦ hxW (hsub (Set.mem_insert_of_mem v hadj.symm))
      rintro ⟨w, ⟨haxw, hw_sdiff⟩, huniq⟩
      exact hW.2 x hxW ⟨w, ⟨haxw, hw_sdiff.1⟩, fun z ⟨haxz, hzW⟩ ↦
        huniq z ⟨haxz, ⟨hzW, fun hzv ↦ hx_not_adj (hzv ▸ haxz)⟩⟩⟩
  exact hmin.2 (W \ {v}) (Set.sdiff_singleton_ssubset.mpr hvW) hfort_sdiff

/-- Cardinality version of Observation 4.2: if `W` is a fort of `G`,
`insert v (G.neighborSet v) ⊆ W`, and `2 ≤ (G.neighborSet v).ncard`, then `W` is not a minimal
fort. -/
theorem IsFort.not_isMinimalFort_of_closedNeighborSet_subset_of_two_le_ncard {G : SimpleGraph V}
    {W : Set V} (hW : IsFort G W) {v : V} (hsub : insert v (G.neighborSet v) ⊆ W)
    (hcard : 2 ≤ (G.neighborSet v).ncard) : ¬ IsMinimalFort G W := by
  obtain ⟨w₁, w₂, hw₁, hw₂, hne⟩ :=
    (Set.one_lt_ncard_iff (Set.finite_of_ncard_pos (by omega : 0 < (G.neighborSet v).ncard))).mp
      (by omega : 1 < (G.neighborSet v).ncard)
  exact hW.not_isMinimalFort_of_closedNeighborSet_subset hsub ⟨w₁, hw₁, w₂, hw₂, hne⟩

end ClosedNeighborhood

/-! ### 3. Complete, Complete Bipartite, and Petersen Graphs (Proposition 4.3) -/

section Proposition43

variable {V W : Type*}

private lemma isFort_top_pair {u v : V} (huv : u ≠ v) :
    IsFort (⊤ : SimpleGraph V) ({u, v} : Set V) := by
  refine ⟨⟨u, by simp⟩, fun x hx ⟨_, ⟨_, _⟩, huniq⟩ ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  exact huv ((huniq u ⟨hx.1, by simp⟩).trans (huniq v ⟨hx.2, by simp⟩).symm)

private lemma not_isFort_top_of_ncard_le_one [Finite V] [Nontrivial V] {A : Set V}
    (hfort : IsFort (⊤ : SimpleGraph V) A) (h1 : A.ncard ≤ 1) : False := by
  rcases (by omega : A.ncard = 0 ∨ A.ncard = 1) with h0 | h1'
  · obtain rfl : A = ∅ := (Set.ncard_eq_zero (Set.toFinite A)).mp h0; exact not_isFort_empty _ hfort
  · obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp h1'; obtain ⟨x, hxa⟩ := exists_ne a
    exact hfort.2 x (by simp [hxa]) ⟨a, ⟨hxa, rfl⟩, fun _ ⟨_, hw⟩ ↦ hw⟩

/-- On any finite nontrivial complete graph `⊤ : SimpleGraph V`, minimal forts are precisely
`2`-element subsets. -/
theorem isMinimalFort_top_iff [Finite V] [Nontrivial V] {U : Set V} :
    IsMinimalFort (⊤ : SimpleGraph V) U ↔ U.ncard = 2 := by
  refine ⟨fun hmin ↦ ?_, fun hcard ↦ ?_⟩
  · by_contra hne2
    by_cases hle1 : U.ncard ≤ 1
    · exact not_isFort_top_of_ncard_le_one hmin.1 hle1
    · obtain ⟨u, v, hu, hv, huv⟩ :=
        (Set.one_lt_ncard_iff (Set.toFinite U)).mp (by omega : 1 < U.ncard)
      exact hmin.2 {u, v} ((Set.pair_subset hu hv).ssubset_of_ne fun heq ↦ by
        rw [← heq, Set.ncard_pair huv] at hne2; exact hne2 rfl) (isFort_top_pair huv)
  · obtain ⟨u, v, huv, rfl⟩ := Set.ncard_eq_two.mp hcard
    refine ⟨isFort_top_pair huv, fun A hA hfort ↦ not_isFort_top_of_ncard_le_one hfort ?_⟩
    have hAlt := Set.ncard_lt_ncard hA (Set.toFinite _)
    rw [Set.ncard_pair huv] at hAlt; omega

/-- **Proposition 4.3(1)**: every finite complete graph is well-failed. -/
theorem isWellFailed_top [Finite V] : IsWellFailed (⊤ : SimpleGraph V) := by
  rw [isWellFailed_iff_forall_isMinimalFort_ncard_eq]
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · intro W₁ W₂ h₁ h₂
    have e₁ : W₁ = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ let ⟨y, hy⟩ := h₁.nonempty; Subsingleton.elim x y ▸ hy
    have e₂ : W₂ = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ let ⟨y, hy⟩ := h₂.nonempty; Subsingleton.elim x y ▸ hy
    rw [e₁, e₂]
  · intro W₁ W₂ h₁ h₂; rw [isMinimalFort_top_iff.mp h₁, isMinimalFort_top_iff.mp h₂]

private lemma isFort_completeBipartiteGraph_pair_inl {v₁ v₂ : V} (hv : v₁ ≠ v₂) :
    IsFort (completeBipartiteGraph V W) ({Sum.inl v₁, Sum.inl v₂} : Set (V ⊕ W)) := by
  refine ⟨⟨Sum.inl v₁, by simp⟩, fun x _ ⟨_, ⟨hxz, hz⟩, huniq⟩ ↦ ?_⟩
  rcases x with v | w
  · rcases hz with rfl | rfl <;> simp at hxz
  · exact hv (Sum.inl.inj ((huniq (Sum.inl v₁) ⟨by simp, by simp⟩).trans
      (huniq (Sum.inl v₂) ⟨by simp, by simp⟩).symm))

private lemma isFort_completeBipartiteGraph_pair_inr {w₁ w₂ : W} (hw : w₁ ≠ w₂) :
    IsFort (completeBipartiteGraph V W) ({Sum.inr w₁, Sum.inr w₂} : Set (V ⊕ W)) := by
  refine ⟨⟨Sum.inr w₁, by simp⟩, fun x _ ⟨_, ⟨hxz, hz⟩, huniq⟩ ↦ ?_⟩
  rcases x with v | w
  · exact hw (Sum.inr.inj ((huniq (Sum.inr w₁) ⟨by simp, by simp⟩).trans
      (huniq (Sum.inr w₂) ⟨by simp, by simp⟩).symm))
  · rcases hz with rfl | rfl <;> simp at hxz

private lemma exists_same_side_pair_of_three_le_ncard [Finite V] [Finite W]
    {U : Set (V ⊕ W)} (h3 : 3 ≤ U.ncard) :
    (∃ v₁ v₂, v₁ ≠ v₂ ∧ Sum.inl v₁ ∈ U ∧ Sum.inl v₂ ∈ U) ∨
      (∃ w₁ w₂, w₁ ≠ w₂ ∧ Sum.inr w₁ ∈ U ∧ Sum.inr w₂ ∈ U) := by
  obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (Set.toFinite U)).mp (by omega : 1 < U.ncard)
  have hsub_ne : U ≠ {a, b} := fun heq ↦ by rw [heq, Set.ncard_pair hab] at h3; omega
  obtain ⟨c, hc, hc_not⟩ :=
    Set.exists_of_ssubset ((Set.pair_subset ha hb).ssubset_of_ne hsub_ne.symm)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc_not
  rcases a with va | wa <;> rcases b with vb | wb <;> rcases c with vc | wc
  · exact Or.inl ⟨va, vb, fun h ↦ hab (congrArg Sum.inl h), ha, hb⟩
  · exact Or.inl ⟨va, vb, fun h ↦ hab (congrArg Sum.inl h), ha, hb⟩
  · exact Or.inl ⟨va, vc, fun h ↦ hc_not.1 (congrArg Sum.inl h.symm), ha, hc⟩
  · exact Or.inr ⟨wb, wc, fun h ↦ hc_not.2 (congrArg Sum.inr h.symm), hb, hc⟩
  · exact Or.inl ⟨vb, vc, fun h ↦ hc_not.2 (congrArg Sum.inl h.symm), hb, hc⟩
  · exact Or.inr ⟨wa, wc, fun h ↦ hc_not.1 (congrArg Sum.inr h.symm), ha, hc⟩
  · exact Or.inr ⟨wa, wb, fun h ↦ hab (congrArg Sum.inr h), ha, hb⟩
  · exact Or.inr ⟨wa, wb, fun h ↦ hab (congrArg Sum.inr h), ha, hb⟩

/-- Every minimal fort of a finite complete bipartite graph `completeBipartiteGraph V W` with
nonempty parts has cardinality `2`. -/
theorem IsMinimalFort.ncard_eq_two_of_completeBipartiteGraph [Finite V] [Finite W]
    [Nonempty V] [Nonempty W] {U : Set (V ⊕ W)}
    (hmin : IsMinimalFort (completeBipartiteGraph V W) U) : U.ncard = 2 := by
  by_contra hne2
  rcases (by omega : U.ncard = 0 ∨ U.ncard = 1 ∨ 3 ≤ U.ncard) with h0 | h1 | h3
  · obtain rfl : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp h0
    exact not_isFort_empty _ hmin.1
  · obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp h1; rcases x with v | w
    · obtain ⟨w₀⟩ := ‹Nonempty W›
      exact hmin.1.2 (Sum.inr w₀) (by simp) ⟨Sum.inl v, ⟨by simp, rfl⟩, fun _ ⟨_, hz⟩ ↦ hz⟩
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      exact hmin.1.2 (Sum.inl v₀) (by simp) ⟨Sum.inr w, ⟨by simp, rfl⟩, fun _ ⟨_, hz⟩ ↦ hz⟩
  · rcases exists_same_side_pair_of_three_le_ncard h3 with
      ⟨v₁, v₂, hv, hv₁, hv₂⟩ | ⟨w₁, w₂, hw, hw₁, hw₂⟩
    · exact hmin.2 _ ((Set.pair_subset hv₁ hv₂).ssubset_of_ne fun heq ↦ by
        rw [← heq, Set.ncard_pair (fun h ↦ hv (Sum.inl.inj h))] at h3; omega)
        (isFort_completeBipartiteGraph_pair_inl hv)
    · exact hmin.2 _ ((Set.pair_subset hw₁ hw₂).ssubset_of_ne fun heq ↦ by
        rw [← heq, Set.ncard_pair (fun h ↦ hw (Sum.inr.inj h))] at h3; omega)
        (isFort_completeBipartiteGraph_pair_inr hw)

/-- **Proposition 4.3(2)**: every finite complete bipartite graph with nonempty parts is
well-failed. -/
theorem isWellFailed_completeBipartiteGraph [Finite V] [Finite W] [Nonempty V] [Nonempty W] :
    IsWellFailed (completeBipartiteGraph V W) := by
  rw [isWellFailed_iff_forall_isMinimalFort_ncard_eq]
  intro U₁ U₂ h₁ h₂
  rw [h₁.ncard_eq_two_of_completeBipartiteGraph, h₂.ncard_eq_two_of_completeBipartiteGraph]

private def petersenOuterInnerSwap : petersenGraph ≃g petersenGraph where
  toFun x := (2 * x.1, !x.2)
  invFun x := (3 * x.1, !x.2)
  left_inv := fun ⟨i, b⟩ ↦ by fin_cases i <;> cases b <;> decide
  right_inv := fun ⟨i, b⟩ ↦ by fin_cases i <;> cases b <;> decide
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨i, b₁⟩; rcases y with ⟨j, b₂⟩
    fin_cases i <;> fin_cases j <;> cases b₁ <;> cases b₂ <;> decide

private def petersenRot (k : Fin 5) : petersenGraph ≃g petersenGraph where
  toFun x := (x.1 + k, x.2)
  invFun x := (x.1 - k, x.2)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨i, b₁⟩; rcases y with ⟨j, b₂⟩
    fin_cases k <;> fin_cases i <;> fin_cases j <;> cases b₁ <;> cases b₂ <;> decide

private def petersenReflectTwo : petersenGraph ≃g petersenGraph where
  toFun x := (2 - x.1, x.2)
  invFun x := (2 - x.1, x.2)
  left_inv := fun ⟨i, b⟩ ↦ by fin_cases i <;> cases b <;> decide
  right_inv := fun ⟨i, b⟩ ↦ by fin_cases i <;> cases b <;> decide
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨i, b₁⟩; rcases y with ⟨j, b₂⟩
    fin_cases i <;> fin_cases j <;> cases b₁ <;> cases b₂ <;> decide

private abbrev PetFinsetFort (F : Finset (Fin 5 × Bool)) : Prop :=
  F.Nonempty ∧ ∀ v ∈ Finset.univ \ F,
    ¬ ∃ w ∈ F, petersenGraph.Adj v w ∧ ∀ w' ∈ F, petersenGraph.Adj v w' → w' = w

private lemma isFort_petersenGraph_of_finset (F : Finset (Fin 5 × Bool)) (hF : PetFinsetFort F) :
    IsFort petersenGraph (F : Set (Fin 5 × Bool)) :=
  ⟨hF.1, fun v hv ⟨w, ⟨hadj, hwF⟩, huniq⟩ ↦ hF.2 v
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
    ⟨w, hwF, hadj, fun w' hw'F hadj' ↦ huniq w' ⟨hadj', hw'F⟩⟩⟩

private lemma petersenGraph_zf_step {B : Finset (Fin 5 × Bool)} (u v : Fin 5 × Bool)
    (hu : u ∈ B) (hv : v ∉ B) (hadj : petersenGraph.Adj u v)
    (huniq : ∀ w : Fin 5 × Bool, petersenGraph.Adj u w → w ∉ B → w = v)
    (h : petersenGraph.IsZeroForcingSet
      ((insert v B : Finset (Fin 5 × Bool)) : Set (Fin 5 × Bool))) :
    petersenGraph.IsZeroForcingSet (B : Set (Fin 5 × Bool)) := by
  rw [Finset.coe_insert] at h
  exact (isZeroForcingSet_insert_iff_of_zeroForces
    ⟨Finset.mem_coe.mpr hu, by simpa using hv, hadj,
      fun w hw hwB ↦ huniq w hw (by simpa using hwB)⟩).mp h

private lemma petersenGraph_zf_five (F : Finset (Fin 5 × Bool))
    (u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ u₅ v₅ : Fin 5 × Bool)
    (h₁ : u₁ ∈ F ∧ v₁ ∉ F ∧ petersenGraph.Adj u₁ v₁ ∧
      ∀ w, petersenGraph.Adj u₁ w → w ∉ F → w = v₁ := by decide)
    (h₂ : let F₁ := insert v₁ F; u₂ ∈ F₁ ∧ v₂ ∉ F₁ ∧ petersenGraph.Adj u₂ v₂ ∧
      ∀ w, petersenGraph.Adj u₂ w → w ∉ F₁ → w = v₂ := by decide)
    (h₃ : let F₂ := insert v₂ (insert v₁ F); u₃ ∈ F₂ ∧ v₃ ∉ F₂ ∧ petersenGraph.Adj u₃ v₃ ∧
      ∀ w, petersenGraph.Adj u₃ w → w ∉ F₂ → w = v₃ := by decide)
    (h₄ : let F₃ := insert v₃ (insert v₂ (insert v₁ F)); u₄ ∈ F₃ ∧ v₄ ∉ F₃ ∧
      petersenGraph.Adj u₄ v₄ ∧ ∀ w, petersenGraph.Adj u₄ w → w ∉ F₃ → w = v₄ := by decide)
    (h₅ : let F₄ := insert v₄ (insert v₃ (insert v₂ (insert v₁ F))); u₅ ∈ F₄ ∧ v₅ ∉ F₄ ∧
      petersenGraph.Adj u₅ v₅ ∧ ∀ w, petersenGraph.Adj u₅ w → w ∉ F₄ → w = v₅ := by decide)
    (huniv : insert v₅ (insert v₄ (insert v₃ (insert v₂ (insert v₁ F)))) =
      Finset.univ := by decide) :
    petersenGraph.IsZeroForcingSet (F : Set (Fin 5 × Bool)) := by
  apply petersenGraph_zf_step u₁ v₁ h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2
  apply petersenGraph_zf_step u₂ v₂ h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2
  apply petersenGraph_zf_step u₃ v₃ h₃.1 h₃.2.1 h₃.2.2.1 h₃.2.2.2
  apply petersenGraph_zf_step u₄ v₄ h₄.1 h₄.2.1 h₄.2.2.1 h₄.2.2.2
  apply petersenGraph_zf_step u₅ v₅ h₅.1 h₅.2.1 h₅.2.2.1 h₅.2.2.2
  rw [Finset.coe_eq_univ.mpr huniv]; exact petersenGraph.isZeroForcingSet_univ

private lemma petersenGraph_zf_set0 : petersenGraph.IsZeroForcingSet
    (({(0, true), (1, true), (2, true), (3, true), (4, false)} : Finset (Fin 5 × Bool)) : Set _) :=
  petersenGraph_zf_five _ (0, true) (0, false) (3, true) (3, false) (4, false) (4, true)
    (1, true) (1, false) (2, true) (2, false)

private lemma petersenGraph_zf_set1 : petersenGraph.IsZeroForcingSet
    (({(2, false), (4, false), (0, true), (2, true), (3, true)} : Finset (Fin 5 × Bool)) : Set _) :=
  petersenGraph_zf_five _ (0, true) (0, false) (2, true) (4, true) (4, false) (3, false)
    (3, true) (1, true) (2, false) (1, false)

private lemma petersenGraph_zf_set2 : petersenGraph.IsZeroForcingSet
    (({(2, false), (4, false), (2, true), (3, true), (4, true)} : Finset (Fin 5 × Bool)) : Set _) :=
  petersenGraph_zf_five _ (2, true) (0, true) (4, true) (1, true) (0, true) (0, false)
    (4, false) (3, false) (2, false) (1, false)

private lemma petersenGraph_zf_set3 : petersenGraph.IsZeroForcingSet
    (({(2, false), (4, false), (1, true), (3, true), (4, true)} : Finset (Fin 5 × Bool)) : Set _) :=
  petersenGraph_zf_five _ (1, true) (1, false) (4, true) (2, true) (2, true) (0, true)
    (0, true) (0, false) (4, false) (3, false)

private lemma petersenGraph_not_inner_of_outer_adj {W : Set (Fin 5 × Bool)}
    (hmin : IsMinimalFort petersenGraph W) (i : Fin 5) (hi : (i, false) ∈ W)
    (hadj_out : ∀ j : Fin 5, j = i + 1 ∨ i = j + 1 → (j, false) ∈ W) : (i, true) ∉ W := by
  intro hit
  have heq : ((petersenGraph.neighborFinset (i, false) : Finset (Fin 5 × Bool)) :
      Set (Fin 5 × Bool)) = petersenGraph.neighborSet (i, false) := by ext x; simp
  have hcard3 : (petersenGraph.neighborSet (i, false)).ncard = 3 := by
    rw [← heq, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
    exact isRegularOfDegree_petersenGraph (i, false)
  refine hmin.1.not_isMinimalFort_of_closedNeighborSet_subset_of_two_le_ncard
    (v := (i, false)) (fun z hz ↦ ?_) (by omega) hmin
  rcases hz with rfl | hadj
  · exact hi
  · rcases z with ⟨j, b⟩; rw [mem_neighborSet, petersenGraph_adj] at hadj; dsimp at hadj
    cases b with
    | true => exact hadj ▸ hit
    | false => exact hadj_out j hadj

private lemma petersenGraph_not_four_subset {W : Set (Fin 5 × Bool)}
    (hmin : IsMinimalFort petersenGraph W) (h5 : 5 ≤ W.ncard)
    {a b c d : Fin 5 × Bool} (hcard : ({a, b, c, d} : Finset (Fin 5 × Bool)).card = 4)
    (hfort : IsFort petersenGraph
      (({a, b, c, d} : Finset (Fin 5 × Bool)) : Set (Fin 5 × Bool)))
    (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) : d ∉ W := fun hd ↦
  hmin.2 (({a, b, c, d} : Finset (Fin 5 × Bool)) : Set (Fin 5 × Bool))
    (ssubset_of_subset_of_ne (fun z hz ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption) fun heq ↦ by
        rw [← heq, Set.ncard_coe_finset, hcard] at h5; omega) hfort

private lemma petersenGraph_contra_of_zf5 {W : Set (Fin 5 × Bool)}
    (hmin : IsMinimalFort petersenGraph W) {a b c d e : Fin 5 × Bool}
    (hzf : petersenGraph.IsZeroForcingSet
      (({a, b, c, d, e} : Finset (Fin 5 × Bool)) : Set (Fin 5 × Bool)))
    (ha : a ∉ W) (hb : b ∉ W) (hc : c ∉ W) (hd : d ∉ W) (he : e ∉ W) : False :=
  (isFort_iff_isProperStalledZeroForcingSet_compl.mp hmin.1).isFailedZeroForcingSet
    (hzf.mono fun z hz ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [ha, hb, hc, hd, he])

private lemma petersenGraph_h012_not_u0 {W : Set (Fin 5 × Bool)}
    (hmin : IsMinimalFort petersenGraph W) (h5 : 5 ≤ W.ncard)
    (hout : ∀ i : Fin 5, (i, false) ∈ W ↔ i = 0 ∨ i = 1 ∨ i = 2) : (0, true) ∉ W := by
  intro hu0
  have hu3_not : (3, true) ∉ W := petersenGraph_not_four_subset hmin h5 (by decide)
    (isFort_petersenGraph_of_finset _ (by decide))
    ((hout 1).mpr (by decide)) ((hout 2).mpr (by decide)) hu0
  have hadj3 : ∀ j : Fin 5, j = 3 + 1 ∨ 3 = j + 1 → j = 2 ∨ j = 4 := by decide
  refine hmin.1.2 (3, false) (by simp [hout])
    ⟨(2, false), ⟨by decide, (hout 2).mpr (by decide)⟩, fun ⟨j, b⟩ ⟨hadj, hzW⟩ ↦ ?_⟩
  rw [petersenGraph_adj] at hadj; dsimp at hadj
  cases b with
  | true => exact absurd (hadj ▸ hzW) hu3_not
  | false =>
    rcases hadj3 j hadj with rfl | rfl
    · rfl
    · exact absurd ((hout 4).mp hzW) (by decide)

private lemma finset_fin5_card_three_rot :
    ∀ S : Finset (Fin 5), S.card = 3 → ∃ k : Fin 5,
      (∀ i : Fin 5, i + k ∈ S ↔ i ∈ ({0, 1, 2} : Finset (Fin 5))) ∨
      (∀ i : Fin 5, i + k ∈ S ↔ i ∈ ({0, 1, 3} : Finset (Fin 5))) := by decide

private lemma fin5_rot_four_ne : ∀ k j i : Fin 5, j ≠ k → j + (4 - k) = i → i ≠ 4 := by decide
private lemma fin5_rot_four_sub_ne : ∀ k i : Fin 5, i ≠ 4 → i - (4 - k) ≠ k := by decide
private lemma fin5_adj_one_ne_four : ∀ j : Fin 5, j = 1 + 1 ∨ 1 = j + 1 → j ≠ 4 := by decide
private lemma fin5_adj_two_ne_four : ∀ j : Fin 5, j = 2 + 1 ∨ 2 = j + 1 → j ≠ 4 := by decide
private lemma fin5_adj_one_mem012 :
    ∀ j : Fin 5, j = 1 + 1 ∨ 1 = j + 1 → j = 0 ∨ j = 1 ∨ j = 2 := by decide

private lemma petersenGraph_no_minimalFort_five_le_of_three_le_outer
    {W : Set (Fin 5 × Bool)} (hmin : IsMinimalFort petersenGraph W) (h5 : 5 ≤ W.ncard)
    (houter : 3 ≤ ({x : Fin 5 × Bool | x.2 = false} ∩ W).ncard) : False := by
  let A : Set (Fin 5) := {i : Fin 5 | (i, false) ∈ W}
  have hAcard : A.ncard = ({x : Fin 5 × Bool | x.2 = false} ∩ W).ncard :=
    Set.ncard_congr (fun i _ ↦ (i, false)) (fun _ hi ↦ ⟨rfl, hi⟩)
      (fun _ _ _ _ hij ↦ (Prod.mk.inj hij).1)
      (fun ⟨i, b⟩ ⟨hb, hxW⟩ ↦ ⟨i, by dsimp at hb; subst hb; exact hxW,
        by dsimp at hb; subst hb; rfl⟩)
  have hA_le : A.ncard ≤ 5 :=
    (Set.ncard_le_ncard (Set.subset_univ A) (Set.toFinite _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_fin])
  rcases (by omega : A.ncard = 5 ∨ A.ncard = 4 ∨ A.ncard = 3) with hA5 | hA4 | hA3
  · have hAeq : A = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ A)
      (by rw [Set.ncard_univ, Nat.card_fin]; omega) (Set.toFinite _)
    have hall_out : ∀ i : Fin 5, (i, false) ∈ W := fun i ↦ (hAeq ▸ Set.mem_univ i : i ∈ A)
    have hno_in : ∀ i : Fin 5, (i, true) ∉ W := fun i ↦
      petersenGraph_not_inner_of_outer_adj hmin i (hall_out i) fun j _ ↦ hall_out j
    refine hmin.1.2 (0, true) (hno_in 0)
      ⟨(0, false), ⟨by decide, hall_out 0⟩, fun ⟨j, b⟩ ⟨hadj, hzW⟩ ↦ ?_⟩
    cases b with
    | true => exact (hno_in j hzW).elim
    | false => rw [petersenGraph_adj] at hadj; dsimp at hadj; exact Prod.ext hadj.symm rfl
  · obtain ⟨k, hk_eq⟩ := Set.ncard_eq_one.mp (by
      have hsum := Set.ncard_add_ncard_compl A; rw [Nat.card_fin] at hsum; omega : Aᶜ.ncard = 1)
    let W' := petersenRot (4 - k) '' W
    have hmin' : IsMinimalFort petersenGraph W' :=
      (isMinimalFort_image_iff_of_iso (petersenRot (4 - k)) W).mpr hmin
    have h5' : 5 ≤ W'.ncard := by
      rwa [Set.ncard_image_of_injective W (petersenRot (4 - k)).injective]
    have hout' : ∀ i : Fin 5, (i, false) ∈ W' ↔ i ≠ 4 := fun i ↦ by
      refine ⟨fun ⟨⟨j, b⟩, hxW, hxe⟩ ↦ ?_, fun hi4 ↦ ?_⟩
      · have hb : b = false := congrArg Prod.snd hxe; subst hb
        exact fin5_rot_four_ne k j i
          (fun h ↦ (hk_eq ▸ Set.mem_singleton_iff.mpr h : j ∈ Aᶜ) hxW) (congrArg Prod.fst hxe)
      · exact ⟨(i - (4 - k), false), (Set.notMem_compl_iff (s := A)).mp (by
          rw [hk_eq, Set.mem_singleton_iff]; exact fin5_rot_four_sub_ne k i hi4),
          by simp [petersenRot]⟩
    exact petersenGraph_contra_of_zf5 hmin' petersenGraph_zf_set0
      (petersenGraph_not_four_subset hmin' h5' (by decide)
        (isFort_petersenGraph_of_finset _ (by decide))
        ((hout' 0).mpr (by decide)) ((hout' 2).mpr (by decide)) ((hout' 3).mpr (by decide)))
      (petersenGraph_not_inner_of_outer_adj hmin' 1 ((hout' 1).mpr (by decide))
        fun j hj ↦ (hout' j).mpr (fin5_adj_one_ne_four j hj))
      (petersenGraph_not_inner_of_outer_adj hmin' 2 ((hout' 2).mpr (by decide))
        fun j hj ↦ (hout' j).mpr (fin5_adj_two_ne_four j hj))
      (petersenGraph_not_four_subset hmin' h5' (by decide)
        (isFort_petersenGraph_of_finset _ (by decide))
        ((hout' 0).mpr (by decide)) ((hout' 1).mpr (by decide)) ((hout' 3).mpr (by decide)))
      (by simp [hout'])
  · have hAfin : A.Finite := Set.toFinite A
    obtain ⟨k, hcase3⟩ := finset_fin5_card_three_rot hAfin.toFinset
      (by rw [← Set.ncard_eq_toFinset_card A hAfin]; exact hA3)
    let W' := petersenRot (-k) '' W
    have hmin' : IsMinimalFort petersenGraph W' :=
      (isMinimalFort_image_iff_of_iso (petersenRot (-k)) W).mpr hmin
    have h5' : 5 ≤ W'.ncard := by
      rwa [Set.ncard_image_of_injective W (petersenRot (-k)).injective]
    have hout_iff : ∀ i : Fin 5, (i, false) ∈ W' ↔ i + k ∈ hAfin.toFinset := fun i ↦ by
      refine ⟨fun ⟨⟨j, b⟩, hxW, hxe⟩ ↦ ?_, fun hiA ↦ ?_⟩
      · have hb : b = false := congrArg Prod.snd hxe; subst hb
        exact (hAfin.mem_toFinset).mpr ((eq_add_of_add_neg_eq (congrArg Prod.fst hxe)) ▸ hxW)
      · exact ⟨(i + k, false), (hAfin.mem_toFinset).mp hiA, by simp [petersenRot]⟩
    rcases hcase3 with h012 | h013
    · have hout012 : ∀ i : Fin 5, (i, false) ∈ W' ↔ i = 0 ∨ i = 1 ∨ i = 2 := fun i ↦ by
        rw [hout_iff, h012]; simp
      have hu1_not : (1, true) ∉ W' := petersenGraph_not_inner_of_outer_adj hmin' 1
        ((hout012 1).mpr (by decide)) fun j hj ↦ (hout012 j).mpr (fin5_adj_one_mem012 j hj)
      have hno_u0 : (0, true) ∉ W' := petersenGraph_h012_not_u0 hmin' h5' hout012
      have hno_u2 : (2, true) ∉ W' := fun hu2 ↦ by
        let W'' := petersenReflectTwo '' W'
        have hout012'' : ∀ i : Fin 5, (i, false) ∈ W'' ↔ i = 0 ∨ i = 1 ∨ i = 2 := fun i ↦ by
          refine ⟨fun ⟨⟨j, b⟩, hxW, hxe⟩ ↦ ?_, fun hi ↦ ?_⟩
          · have hb : b = false := congrArg Prod.snd hxe; subst hb
            have hji : 2 - j = i := congrArg Prod.fst hxe
            rcases (hout012 j).mp hxW with rfl | rfl | rfl <;> subst hji <;> decide
          · rcases hi with rfl | rfl | rfl
            · exact ⟨(2, false), (hout012 2).mpr (by decide), by decide⟩
            · exact ⟨(1, false), (hout012 1).mpr (by decide), by decide⟩
            · exact ⟨(0, false), (hout012 0).mpr (by decide), by decide⟩
        exact petersenGraph_h012_not_u0 ((isMinimalFort_image_iff_of_iso petersenReflectTwo W').mpr
          hmin') (by rwa [Set.ncard_image_of_injective W' petersenReflectTwo.injective])
          hout012'' ⟨(2, true), hu2, by decide⟩
      have hsub5 : W' ⊆
          (({(0, false), (1, false), (2, false), (3, true), (4, true)} : Finset (Fin 5 × Bool)) :
            Set (Fin 5 × Bool)) := fun ⟨j, b⟩ hz ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        cases b with
        | false => rcases (hout012 j).mp hz with rfl | rfl | rfl <;> simp
        | true =>
          fin_cases j
          · exact (hno_u0 hz).elim
          · exact (hu1_not hz).elim
          · exact (hno_u2 hz).elim
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      have heq5 : W' =
          (({(0, false), (1, false), (2, false), (3, true), (4, true)} : Finset (Fin 5 × Bool)) :
            Set (Fin 5 × Bool)) :=
        Set.eq_of_subset_of_ncard_le hsub5
          (by rw [Set.ncard_coe_finset, (by decide :
            ({(0, false), (1, false), (2, false), (3, true), (4, true)} :
              Finset (Fin 5 × Bool)).card = 5)]; exact h5') (Set.toFinite _)
      exact petersenGraph_not_four_subset hmin' h5' (by decide)
        (isFort_petersenGraph_of_finset _ (by decide))
        (by rw [heq5]; simp : (0, false) ∈ W') (by rw [heq5]; simp : (2, false) ∈ W')
        (by rw [heq5]; simp : (3, true) ∈ W') (by rw [heq5]; simp : (4, true) ∈ W')
    · have hout013 : ∀ i : Fin 5, (i, false) ∈ W' ↔ i = 0 ∨ i = 1 ∨ i = 3 := fun i ↦ by
        rw [hout_iff, h013]; simp
      have hu3_not : (3, true) ∉ W' := petersenGraph_not_four_subset hmin' h5' (by decide)
        (isFort_petersenGraph_of_finset _ (by decide))
        ((hout013 0).mpr (by decide)) ((hout013 1).mpr (by decide)) ((hout013 3).mpr (by decide))
      by_cases hu2 : (2, true) ∈ W'
      · exact petersenGraph_contra_of_zf5 hmin' petersenGraph_zf_set3
          (by simp [hout013]) (by simp [hout013])
          (fun hu1 ↦ petersenGraph_not_four_subset hmin' h5' (by decide)
            (isFort_petersenGraph_of_finset _ (by decide))
            ((hout013 0).mpr (by decide)) ((hout013 3).mpr (by decide)) hu1 hu2)
          hu3_not (petersenGraph_not_four_subset hmin' h5' (by decide)
            (isFort_petersenGraph_of_finset _ (by decide))
            ((hout013 0).mpr (by decide)) ((hout013 1).mpr (by decide)) hu2)
      · by_cases hu0 : (0, true) ∈ W'
        · exact petersenGraph_contra_of_zf5 hmin' petersenGraph_zf_set2
            (by simp [hout013]) (by simp [hout013]) hu2 hu3_not
            (petersenGraph_not_four_subset hmin' h5' (by decide)
              (isFort_petersenGraph_of_finset _ (by decide))
              ((hout013 1).mpr (by decide)) ((hout013 3).mpr (by decide)) hu0)
        · exact petersenGraph_contra_of_zf5 hmin' petersenGraph_zf_set1
            (by simp [hout013]) (by simp [hout013]) hu0 hu2 hu3_not

/-- **Proposition 4.3(3)**: the Petersen graph `SimpleGraph.petersenGraph` is well-failed (every
minimal fort has cardinality `4`). -/
theorem isWellFailed_petersenGraph : IsWellFailed petersenGraph := by
  rw [isWellFailed_iff_forall_isMinimalFort_ncard_eq]
  have hall4 : ∀ W : Set (Fin 5 × Bool), IsMinimalFort petersenGraph W → W.ncard = 4 := by
    intro W hmin
    have hfail : petersenGraph.IsFailedZeroForcingSet Wᶜ :=
      (isFort_iff_isProperStalledZeroForcingSet_compl.mp hmin.1).isFailedZeroForcingSet
    have hle6 : Wᶜ.ncard ≤ 6 :=
      failedZeroForcingNumber_petersenGraph ▸ hfail.ncard_le_failedZeroForcingNumber
    have hsum := Set.ncard_add_ncard_compl W
    rw [(by rw [Nat.card_eq_fintype_card]; decide : Nat.card (Fin 5 × Bool) = 10)] at hsum
    by_contra hne4
    have h5 : 5 ≤ W.ncard := by omega
    let X : Set (Fin 5 × Bool) := {x | x.2 = false}
    let U : Set (Fin 5 × Bool) := {x | x.2 = true}
    have hpart : (X ∩ W).ncard + (U ∩ W).ncard = W.ncard := by
      have hXU : X ∪ U = Set.univ := by ext x; cases x.2 <;> simp [X, U]
      have hdisj : Disjoint X U :=
        Set.disjoint_left.mpr fun x hxX hxU ↦ by dsimp [X, U] at hxX hxU; simp [hxX] at hxU
      rw [← Set.ncard_union_eq (hdisj.mono Set.inter_subset_left Set.inter_subset_left)
        (Set.toFinite _) (Set.toFinite _), ← Set.union_inter_distrib_right, hXU, Set.univ_inter]
    by_cases hX3 : 3 ≤ (X ∩ W).ncard
    · exact petersenGraph_no_minimalFort_five_le_of_three_le_outer hmin h5 hX3
    · have hU3 : 3 ≤ (U ∩ W).ncard := by omega
      let W' := petersenOuterInnerSwap '' W
      have hsub : petersenOuterInnerSwap '' (U ∩ W) ⊆ X ∩ W' := by
        rintro _ ⟨x, ⟨hxU, hxW⟩, rfl⟩
        exact ⟨by dsimp [X, U, petersenOuterInnerSwap] at hxU ⊢; simp [hxU], ⟨x, hxW, rfl⟩⟩
      exact petersenGraph_no_minimalFort_five_le_of_three_le_outer
        ((isMinimalFort_image_iff_of_iso petersenOuterInnerSwap W).mpr hmin)
        (by rwa [Set.ncard_image_of_injective W petersenOuterInnerSwap.injective])
        (by have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [Set.ncard_image_of_injective _ petersenOuterInnerSwap.injective] at hle
            exact hU3.trans hle)
  intro W₁ W₂ h₁ h₂
  rw [hall4 W₁ h₁, hall4 W₂ h₂]

end Proposition43

/-! ### 4. Benchmark Witnesses -/

section Witnesses

/-- Positive witness for Proposition 4.1: `cycleGraph 3` is well-failed. -/
theorem isWellFailed_cycleGraph_three : IsWellFailed (cycleGraph 3) :=
  (isWellFailed_cycleGraph_iff (by omega)).mpr (Or.inl (by omega))
/-- Positive witness for Proposition 4.1: `cycleGraph 4` is well-failed. -/
theorem isWellFailed_cycleGraph_four : IsWellFailed (cycleGraph 4) :=
  (isWellFailed_cycleGraph_iff (by omega)).mpr (Or.inl (by omega))
/-- Positive witness for Proposition 4.1: `cycleGraph 5` is well-failed. -/
theorem isWellFailed_cycleGraph_five : IsWellFailed (cycleGraph 5) :=
  (isWellFailed_cycleGraph_iff (by omega)).mpr (Or.inl (by omega))
/-- Negative witness for Proposition 4.1: `cycleGraph 6` is not well-failed. -/
theorem not_isWellFailed_cycleGraph_six : ¬ IsWellFailed (cycleGraph 6) :=
  (isWellFailed_cycleGraph_iff (by omega)).not.mpr (by omega)
/-- Positive witness for Proposition 4.1: `cycleGraph 7` is well-failed. -/
theorem isWellFailed_cycleGraph_seven : IsWellFailed (cycleGraph 7) :=
  (isWellFailed_cycleGraph_iff (by omega)).mpr (Or.inr rfl)
/-- Negative witness for Proposition 4.1: `cycleGraph 8` is not well-failed. -/
theorem not_isWellFailed_cycleGraph_eight : ¬ IsWellFailed (cycleGraph 8) :=
  (isWellFailed_cycleGraph_iff (by omega)).not.mpr (by omega)

/-- Benchmark witness for Observation 4.2: the closed neighborhood of `0` in `cycleGraph 4` is a
fort (`{0, 1, 3}`) that is not a minimal fort. -/
theorem not_isMinimalFort_cycleGraph_four_closedNeighborSet :
    ¬ IsMinimalFort (cycleGraph 4) (insert (0 : Fin 4) ((cycleGraph 4).neighborSet 0)) := by
  have h1 : (cycleGraph 4).Adj 0 1 := TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 4) 0
  have h3 : (cycleGraph 4).Adj 0 3 := (TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 4) 3).symm
  have h21 : (cycleGraph 4).Adj 2 1 := (TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 4) 1).symm
  have h23 : (cycleGraph 4).Adj 2 3 := TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 4) 2
  have h0_mem : (0 : Fin 4) ∈ insert (0 : Fin 4) ((cycleGraph 4).neighborSet 0) :=
    Set.mem_insert 0 _
  have hfort : IsFort (cycleGraph 4) (insert (0 : Fin 4) ((cycleGraph 4).neighborSet 0)) := by
    refine ⟨⟨(0 : Fin 4), h0_mem⟩, fun v hv ⟨_, ⟨_, _⟩, huniq⟩ ↦ ?_⟩
    fin_cases v
    · exact hv h0_mem
    · exact hv (Set.mem_insert_of_mem 0 h1)
    · exact (by decide : (1 : Fin 4) ≠ 3)
        ((huniq 1 ⟨h21, Set.mem_insert_of_mem 0 h1⟩).trans
          (huniq 3 ⟨h23, Set.mem_insert_of_mem 0 h3⟩).symm)
    · exact hv (Set.mem_insert_of_mem 0 h3)
  exact hfort.not_isMinimalFort_of_closedNeighborSet_subset Set.Subset.rfl
    ⟨1, h1, 3, h3, (by decide : (1 : Fin 4) ≠ 3)⟩

end Witnesses

end Papers.arxiv_2501_19357
