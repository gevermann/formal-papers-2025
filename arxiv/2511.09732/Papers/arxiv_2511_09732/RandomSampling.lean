module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrin E. Ruth, Maria K. Cameron, "Theory
   and algorithms for clusters of cycles in graphs for material networks", arXiv:2511.09732,
   https://arxiv.org/abs/2511.09732v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Papers.arxiv_2511_09732.ShortLoopInterchangeability

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MCMC Uniform Random Sampling of Minimum Cycle Bases

This module formalizes Section 5.1 of Perrin E. Ruth and Maria K. Cameron,
*Theory and algorithms for clusters of cycles in graphs for material networks*
(`arXiv:2511.09732v1`).

## Main declarations

* `polyhedronEqFaces`, `polyhedronOfCycle_swap_eq`, `polyhedronEqFaces_swap_eq`,
  `expand_swap_eq_of_notMem`, `expand_swap_update`: equal-length polyhedron faces, swap invariance
  (`L2859`, `L2933`), and the `ZMod 2` basis-expansion row update (`eq:2939`, `alg:rand_MCB`).
* `MCBState`, `relevantCyclesFinset`, `basicMCBChain`, `basicMCBChain_apply_swap`,
  `isPrimitive_basicMCBChain`, `basicMCBChain_symm`, `uniformMCBDist`,
  `isReversibleMeasure_basicMCBChain`, `tendsto_maxTvDist_basicMCBChain`: basic MCB Markov chain,
  ergodicity (`Proposition` at `L2819`), symmetry (`eq:2854`), and TV convergence to uniform.
* `IsSliTransversal`, `exists_isSliTransversal`, `sliRep`, `RepMCBState`, `mcbToRepMCB`,
  `card_fiber_mcbToRepMCB`, `sliProductWeight`, `sliProductDist`, `efficientMCBChain`,
  `isReversibleMeasure_efficientMCBChain`, `isPrimitive_efficientMCBChain`,
  `tendsto_maxTvDist_efficientMCBChain`, `sliResampleKernel`, `marginal_sliProductDist_eq_uniform`,
  `tendsto_twoStage_tvDistVec_uniform`: efficient `sli`-transversal MCMC (`alg:rand_MCB`,
  `eq:rand_stat_dist`, `eq:rand_det_bal`, `eq:rand_trans_prob`) and two-stage uniform resampling.

## Formalization Notes

* In Eq. (`L2854`) and `\label{eq:rand_trans_prob}` (`L2929`), the denominator writes
  `|\mathcal{P}|` and `\sum_{C' \in \mathcal{P}} 1 / |\mathcal{S}(C')|`, whereas Step 3 (`L2812`)
  and Algorithm 4 line 4 (`L2868`) restrict swaps to `{C ∈ \mathcal{P} : |C| = |C'|}`
  (`polyhedronEqFaces`); here the denominator sums over `polyhedronEqFaces M C'`.
-/

public section

namespace Papers.arxiv_2511_09732

open SimpleGraph Finset Filter ProbabilityTheory
open scoped BigOperators Matrix Topology

/-! ### 1. Polyhedron Swap Symmetry and Basis-Expansion Update -/

section PolyhedronSwapAndUpdate

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

private lemma zmod2_add_self_rs {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h := add_smul (1 : ZMod 2) (1 : ZMod 2) x
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11, zero_smul, one_smul] at h; exact h.symm

/-- Equal-length faces `{C ∈ polyhedronOfCycle M C' | cycleLength C = cycleLength C'}`. -/
@[expose] noncomputable def polyhedronEqFaces (M : Finset G.cycleSpace) (C' : G.cycleSpace) :
    Finset G.cycleSpace := (polyhedronOfCycle M C').filter fun C ↦ cycleLength C = cycleLength C'
lemma polyhedronEqFaces_def (M : Finset G.cycleSpace) (C' : G.cycleSpace) :
    polyhedronEqFaces M C' =
      (polyhedronOfCycle M C').filter (fun C ↦ cycleLength C = cycleLength C') := rfl
@[simp] lemma mem_polyhedronEqFaces_iff {M : Finset G.cycleSpace} {C' C : G.cycleSpace} :
    C ∈ polyhedronEqFaces M C' ↔ C ∈ polyhedronOfCycle M C' ∧ cycleLength C = cycleLength C' :=
  Finset.mem_filter
/-- The generator `C'` always belongs to `polyhedronEqFaces M C'`. -/
theorem mem_polyhedronEqFaces_self (M : Finset G.cycleSpace) (C' : G.cycleSpace) :
    C' ∈ polyhedronEqFaces M C' :=
  mem_polyhedronEqFaces_iff.mpr ⟨mem_polyhedronOfCycle_self M C', rfl⟩
lemma polyhedronEqFaces_nonempty (M : Finset G.cycleSpace) (C' : G.cycleSpace) :
    (polyhedronEqFaces M C').Nonempty := ⟨C', mem_polyhedronEqFaces_self M C'⟩
lemma polyhedronEqFaces_card_pos (M : Finset G.cycleSpace) (C' : G.cycleSpace) :
    0 < (polyhedronEqFaces M C').card := (polyhedronEqFaces_nonempty M C').card_pos

lemma mem_expand_of_mem_polyhedronEqFaces_of_ne {M : Finset G.cycleSpace} {C' C : G.cycleSpace}
    (hC : C ∈ polyhedronEqFaces M C') (hCne : C ≠ C') : C ∈ expand M C' := by
  have hmem := (mem_polyhedronEqFaces_iff.mp hC).1
  rw [polyhedronOfCycle_def, Finset.mem_insert] at hmem; exact hmem.resolve_left hCne
lemma mem_of_mem_polyhedronEqFaces_of_ne {M : Finset G.cycleSpace} (hB : IsCycleBasis G M)
    {C' C : G.cycleSpace} (hC : C ∈ polyhedronEqFaces M C') (hCne : C ≠ C') : C ∈ M :=
  expand_subset hB C' (mem_expand_of_mem_polyhedronEqFaces_of_ne hC hCne)

/-- Replacing any `C ≠ C'` in `polyhedronEqFaces M C'` by `C'` in an MCB `M` yields an MCB. -/
theorem isMCB_insert_erase_of_mem_polyhedronEqFaces [Finite V] {M : Finset G.cycleSpace}
    (hM : IsMCB G M) {C' C : G.cycleSpace} (hC : C ∈ polyhedronEqFaces M C') (hCne : C ≠ C') :
    IsMCB G (insert C' (M.erase C)) :=
  (relevant_mcb_test hM C').2.2 C
    (mem_expand_of_mem_polyhedronEqFaces_of_ne hC hCne) (mem_polyhedronEqFaces_iff.mp hC).2

/-- Conversely, if `C₁ ∈ M` is exchanged for `C₂` between MCBs, `C₁ ∈ polyhedronEqFaces M C₂`. -/
theorem mem_polyhedronEqFaces_of_isMCB_insert_erase [Finite V] {M : Finset G.cycleSpace}
    (hM : IsMCB G M) {C₁ C₂ : G.cycleSpace} (hC₁ : C₁ ∈ M)
    (hMCB' : IsMCB G (insert C₂ (M.erase C₁))) : C₁ ∈ polyhedronEqFaces M C₂ := by
  by_cases hne : C₁ = C₂
  · exact hne ▸ mem_polyhedronEqFaces_self M C₁
  · have hC₁rel : C₁ ∈ RelevantCycles G := mem_relevantCycles_iff.mpr ⟨M, hM, hC₁⟩
    have hC₂rel : C₂ ∈ RelevantCycles G :=
      mem_relevantCycles_iff.mpr ⟨insert C₂ (M.erase C₁), hMCB', Finset.mem_insert_self _ _⟩
    have hpi := (polyhedronInterchangeable_def C₂ C₁).mpr ⟨hC₂rel, hC₁rel, M, hM, hC₁, hMCB'⟩
    have hC₁_exp : C₁ ∈ expand M C₂ := by
      by_contra hnot
      have hB' : IsCycleBasis G (insert C₂ (M.erase C₁)) := hMCB'.1
      have hC₂_not_exp : C₂ ∉ expand M C₂ := fun hmem ↦ by
        let _ : Fintype V := Fintype.ofFinite V
        have hcard : (insert C₂ (M.erase C₁)).card = M.card := by
          rw [hMCB'.1.card_eq_cyclomaticNumber, hM.1.card_eq_cyclomaticNumber]
        have hC₂er := Finset.mem_erase.mpr ⟨Ne.symm hne, expand_subset hM.1 C₂ hmem⟩
        rw [Finset.insert_eq_of_mem hC₂er, Finset.card_erase_of_mem hC₁] at hcard
        have hpos : 0 < M.card := Finset.card_pos.mpr ⟨C₁, hC₁⟩; omega
      have hsub : expand M C₂ ⊆ insert C₂ (M.erase C₁) := fun x hx ↦ Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun heq ↦ hnot (heq ▸ hx), expand_subset hM.1 C₂ hx⟩)
      have hexp' := expand_eq_of_subset_sum_eq hB' hsub (sum_expand hM.1 C₂)
      rw [expand_mem hB' (Finset.mem_insert_self _ _)] at hexp'
      exact hC₂_not_exp (hexp' ▸ Finset.mem_singleton_self C₂)
    exact mem_polyhedronEqFaces_iff.mpr
      ⟨by rw [polyhedronOfCycle_def]; exact Finset.mem_insert_of_mem hC₁_exp, hpi.length_eq.symm⟩

/-- Expansion of the outgoing cycle `C` in the swapped basis `M' = insert C' (M.erase C)`. -/
theorem expand_swap_self [Finite V] {M : Finset G.cycleSpace} (hB : IsCycleBasis G M)
    {C' C : G.cycleSpace} (hC : C ∈ expand M C') :
    expand (insert C' (M.erase C)) C = insert C' ((expand M C').erase C) := by
  let S := (expand M C').erase C
  have hC'_not : C' ∉ S := fun hmem ↦ by
    rcases Finset.mem_erase.mp hmem with ⟨hne, hC'exp⟩
    rw [expand_mem hB (expand_subset hB C' hC'exp), Finset.mem_singleton] at hC; exact hne hC.symm
  refine expand_eq_of_subset_sum_eq (basisExchange hB hC) (Finset.insert_subset_iff.mpr
    ⟨Finset.mem_insert_self _ _, fun x hx ↦ ?_⟩) ?_
  · rcases Finset.mem_erase.mp hx with ⟨hxne, hxexp⟩
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxne, expand_subset hB C' hxexp⟩)
  · rw [Finset.sum_insert hC'_not]
    have hsum := (Finset.add_sum_erase (expand M C') (fun x ↦ x) hC).trans (sum_expand hB C')
    change C' + ∑ x ∈ S, x = C; rw [← hsum, add_assoc, zmod2_add_self_rs, add_zero]

/-- **Polyhedron swap invariance (`L2859`, `L2933`)**: swapping `C` for `C'` preserves the
polyhedron. -/
theorem polyhedronOfCycle_swap_eq [Finite V] {M : Finset G.cycleSpace} (hB : IsCycleBasis G M)
    {C' C : G.cycleSpace} (hC : C ∈ expand M C') :
    polyhedronOfCycle (insert C' (M.erase C)) C = polyhedronOfCycle M C' := by
  rw [polyhedronOfCycle_def, polyhedronOfCycle_def, expand_swap_self hB hC,
    Finset.insert_comm, Finset.insert_erase hC]

/-- **Equal-length polyhedron swap invariance (`L2859`, `L2933`)**. -/
theorem polyhedronEqFaces_swap_eq [Finite V] {M : Finset G.cycleSpace} (hB : IsCycleBasis G M)
    {C' C : G.cycleSpace} (hC : C ∈ expand M C') (hlen : cycleLength C = cycleLength C') :
    polyhedronEqFaces (insert C' (M.erase C)) C = polyhedronEqFaces M C' := by
  rw [polyhedronEqFaces_def, polyhedronEqFaces_def, polyhedronOfCycle_swap_eq hB hC, hlen]

/-- If `C ∉ expand M C_i`, swapping `C` for `C'` leaves `expand M C_i` unchanged (`L2937`). -/
theorem expand_swap_eq_of_notMem [Finite V] {M : Finset G.cycleSpace} (hB : IsCycleBasis G M)
    {C' C C_i : G.cycleSpace} (hC : C ∈ expand M C') (hCi : C ∉ expand M C_i) :
    expand (insert C' (M.erase C)) C_i = expand M C_i :=
  expand_eq_of_subset_sum_eq (basisExchange hB hC)
    (fun _ hx ↦ Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨fun heq ↦ hCi (heq ▸ hx), expand_subset hB C_i hx⟩))
    (sum_expand hB C_i)

/-- **Basis-expansion row update (`eq:2939`, `alg:rand_MCB` line 11)**. -/
theorem expand_swap_update [Finite V] {M : Finset G.cycleSpace} (hB : IsCycleBasis G M)
    {C' C C_i : G.cycleSpace} (hC : C ∈ expand M C') (hCi : C ∈ expand M C_i) :
    expand (insert C' (M.erase C)) C_i =
      symmDiff ((expand M C_i).erase C) (expand (insert C' (M.erase C)) C) := by
  have hB' : IsCycleBasis G (insert C' (M.erase C)) := basisExchange hB hC
  refine expand_eq_of_subset_sum_eq hB' (fun x hx ↦ ?_) ?_
  · rcases Finset.mem_symmDiff.mp hx with ⟨h1, _⟩ | ⟨h2, _⟩
    · rcases Finset.mem_erase.mp h1 with ⟨hne, hxexp⟩
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, expand_subset hB C_i hxexp⟩)
    · exact expand_subset hB' C h2
  · rw [sum_symmDiff_zmod2, sum_expand hB' C, add_comm,
      Finset.add_sum_erase (expand M C_i) (fun x ↦ x) hCi, sum_expand hB C_i]

end PolyhedronSwapAndUpdate

/-! ### 2. Combinatorial and Markov-Chain Helpers -/

section ChainHelpers

private lemma insert_erase_sdiff_self {α : Type*} [DecidableEq α] {M : Finset α} {c' c : α}
    (hc' : c' ∉ M) : insert c' (M.erase c) \ M = {c'} := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right fun ⟨_, hm⟩ ↦ h2 hm, fun hx ↦ ⟨Or.inl hx, hx ▸ hc'⟩⟩
private lemma self_sdiff_insert_erase {α : Type*} [DecidableEq α] {M : Finset α} {c' c : α}
    (hc' : c' ∉ M) (hc : c ∈ M) : M \ insert c' (M.erase c) = {c} := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  refine ⟨fun ⟨hxM, hnot⟩ ↦ by by_contra hne; exact hnot (Or.inr ⟨hne, hxM⟩), fun hx ↦ ?_⟩
  subst hx; exact ⟨hc, fun h ↦ h.elim (fun hcc' ↦ hc' (hcc' ▸ hc)) (fun ⟨hne, _⟩ ↦ hne rfl)⟩
private lemma swap_pair_unique {α : Type*} [DecidableEq α] {M : Finset α}
    {c₁' c₁ c₂' c₂ : α} (hc₁' : c₁' ∉ M) (hc₁ : c₁ ∈ M) (hc₂' : c₂' ∉ M) (hc₂ : c₂ ∈ M)
    (heq : insert c₁' (M.erase c₁) = insert c₂' (M.erase c₂)) : c₁' = c₂' ∧ c₁ = c₂ := by
  have h1 : ({c₁'} : Finset α) = {c₂'} := by
    rw [← insert_erase_sdiff_self (c := c₁) hc₁', heq, insert_erase_sdiff_self hc₂']
  have h2 : ({c₁} : Finset α) = {c₂} := by
    rw [← self_sdiff_insert_erase hc₁' hc₁, heq, self_sdiff_insert_erase hc₂' hc₂]
  exact ⟨Finset.singleton_injective h1, Finset.singleton_injective h2⟩

private lemma double_sum_polyhedron_swap_eq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {U M M' : Finset G.cycleSpace}
    (hB : IsCycleBasis G M) {C' C : G.cycleSpace}
    (hC' : C' ∈ U \ M) (hC : C ∈ polyhedronEqFaces M C') (hCne : C ≠ C')
    (hM' : M' = insert C' (M.erase C)) (w : G.cycleSpace → G.cycleSpace → ℝ) :
    (∑ D' ∈ U \ M, ∑ D ∈ (polyhedronEqFaces M D').filter
        (fun D ↦ (if D = D' then M else insert D' (M.erase D)) = M'), w D' D) = w C' C := by
  have hC'not : C' ∉ M := (Finset.mem_sdiff.mp hC').2
  have hCM : C ∈ M := mem_of_mem_polyhedronEqFaces_of_ne hB hC hCne
  have hMne : M' ≠ M := fun heq ↦ hC'not (by rw [← heq, hM']; exact Finset.mem_insert_self _ _)
  refine (Finset.sum_eq_single C' ?_ (fun hnot ↦ absurd hC' hnot)).trans
    (Finset.sum_eq_single C ?_
      (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨hC, by simp [hCne, hM']⟩) hnot))
  · intro D' hD' hD'C'
    refine Finset.sum_eq_zero fun D hD ↦ ?_
    rcases Finset.mem_filter.mp hD with ⟨hDP, hDeq⟩
    by_cases hDD' : D = D'
    · simp only [hDD', ↓reduceIte] at hDeq; exact absurd hDeq.symm hMne
    · simp only [hDD', ↓reduceIte] at hDeq
      have hDM : D ∈ M := mem_of_mem_polyhedronEqFaces_of_ne hB hDP hDD'
      exact absurd
        (swap_pair_unique (Finset.mem_sdiff.mp hD').2 hDM hC'not hCM (hDeq.trans hM')).1 hD'C'
  · intro D hD hDC
    rcases Finset.mem_filter.mp hD with ⟨hDP, hDeq⟩
    by_cases hDC' : D = C'
    · simp only [hDC', ↓reduceIte] at hDeq; exact absurd hDeq.symm hMne
    · simp only [hDC', ↓reduceIte] at hDeq
      have hDM : D ∈ M := mem_of_mem_polyhedronEqFaces_of_ne hB hDP hDC'
      exact absurd (swap_pair_unique hC'not hDM hC'not hCM (hDeq.trans hM')).2 hDC

private lemma double_sum_polyhedron_eq_zero_of_no_swap {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {U M M' : Finset G.cycleSpace} (hne : M' ≠ M)
    (hno : ¬ ∃ C' ∈ U \ M, ∃ C ∈ polyhedronEqFaces M C', C ≠ C' ∧ M' = insert C' (M.erase C))
    (w : G.cycleSpace → G.cycleSpace → ℝ) :
    (∑ C' ∈ U \ M, ∑ C ∈ (polyhedronEqFaces M C').filter
        (fun C ↦ (if C = C' then M else insert C' (M.erase C)) = M'), w C' C) = 0 := by
  refine Finset.sum_eq_zero fun C' hC' ↦ Finset.sum_eq_zero fun C hC ↦ ?_
  rcases Finset.mem_filter.mp hC with ⟨hCP, hCeq⟩
  by_cases hCC' : C = C'
  · simp only [hCC', ↓reduceIte] at hCeq; exact absurd hCeq.symm hne
  · simp only [hCC', ↓reduceIte] at hCeq; exact absurd ⟨C', hC', C, hCP, hCC', hCeq.symm⟩ hno

private lemma reverse_polyhedron_swap {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {U M M' : Finset G.cycleSpace}
    (hB : IsCycleBasis G M) {C' C : G.cycleSpace}
    (hC' : C' ∈ U \ M) (hCU : C ∈ U) (hC : C ∈ polyhedronEqFaces M C') (hCne : C ≠ C')
    (hM' : M' = insert C' (M.erase C)) :
    C ∈ U \ M' ∧ C' ∈ polyhedronEqFaces M' C ∧
      M = insert C (M'.erase C') ∧ polyhedronEqFaces M' C = polyhedronEqFaces M C' := by
  have hC'not : C' ∉ M := (Finset.mem_sdiff.mp hC').2
  have hCM : C ∈ M := mem_of_mem_polyhedronEqFaces_of_ne hB hC hCne
  have hCnotM' : C ∉ M' := fun hmem ↦ by
    have hmem' : C ∈ M \ M' := by
      rw [hM', self_sdiff_insert_erase hC'not hCM]; exact Finset.mem_singleton_self C
    exact (Finset.mem_sdiff.mp hmem').2 hmem
  have hM_rev : M = insert C (M'.erase C') := by
    rw [hM', Finset.erase_insert (fun h ↦ hC'not (Finset.mem_of_mem_erase h)),
      Finset.insert_erase hCM]
  have hP_eq : polyhedronEqFaces M' C = polyhedronEqFaces M C' := by
    rw [hM']
    exact polyhedronEqFaces_swap_eq hB
      (mem_expand_of_mem_polyhedronEqFaces_of_ne hC hCne) (mem_polyhedronEqFaces_iff.mp hC).2
  exact ⟨Finset.mem_sdiff.mpr ⟨hCU, hCnotM'⟩,
    hP_eq.symm ▸ mem_polyhedronEqFaces_self M C', hM_rev, hP_eq⟩

private lemma sum_state_double_filter_eq {S α : Type*} [Fintype S]
    [DecidableEq α] {val : S → Finset α} (hval : Function.Injective val)
    (U : Finset α) (W : α → Finset α) (nextSet : α → α → Finset α) (w : α → α → ℝ)
    (hstep : ∀ u ∈ U, ∀ v ∈ W u, ∃ s' : S, val s' = nextSet u v) :
    (∑ s' : S, ∑ u ∈ U, ∑ v ∈ (W u).filter (fun v ↦ nextSet u v = val s'), w u v) =
      ∑ u ∈ U, ∑ v ∈ W u, w u v := by
  classical
  have h1 : (∑ s' : S, ∑ u ∈ U, ∑ v ∈ (W u).filter (fun v ↦ nextSet u v = val s'), w u v) =
      ∑ u ∈ U, ∑ v ∈ W u, ∑ s' : S, if nextSet u v = val s' then w u v else 0 := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [h1]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  obtain ⟨s₀, hs₀⟩ := hstep u hu v hv
  have heq : ∀ s' : S, (nextSet u v = val s') ↔ s' = s₀ := fun s' ↦
    ⟨fun h ↦ hval (hs₀.trans h).symm, fun h ↦ h ▸ hs₀.symm⟩
  simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma isAperiodic_of_diag_pos {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hnn : ∀ x y, 0 ≤ P x y) (hdiag : ∀ x, 0 < P x x) : P.IsAperiodic := by
  rw [Matrix.isAperiodic_iff]; intro x
  have hall : ∀ k : ℕ, 0 < (P ^ k) x x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      exact Matrix.pow_apply_add_pos_of_pos hnn ih (by simpa only [pow_one] using hdiag x)
  exact ⟨0, fun k _ ↦ hall k⟩

private lemma hasAccess_of_mcb_step {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {S : Type*} [Fintype S] [DecidableEq S]
    {val : S → Finset G.cycleSpace} (hval : Function.Injective val)
    (hmcb : ∀ s : S, IsMCB G (val s))
    (P : Matrix S S ℝ) (hnn : ∀ s₁ s₂, 0 ≤ P s₁ s₂) (hdiag : ∀ s, 0 < P s s)
    (hswap : ∀ (s₁ s₂ : S) (C₁ C₂ : G.cycleSpace), C₁ ∈ val s₁ \ val s₂ →
      C₂ ∈ val s₂ \ val s₁ → IsMCB G (insert C₂ ((val s₁).erase C₁)) →
      ∃ s₁' : S, val s₁' = insert C₂ ((val s₁).erase C₁) ∧ 0 < P s₁ s₁') :
    ∀ n : ℕ, ∀ s₁ s₂ : S, (val s₂ \ val s₁).card ≤ n → Matrix.HasAccess P s₁ s₂
  | 0, s₁, s₂, hcard => by
    let _ : Fintype V := Fintype.ofFinite V
    have hsub : val s₂ ⊆ val s₁ :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard))
    have heq : s₁ = s₂ := hval (Finset.eq_of_subset_of_card_le hsub
      (by rw [(hmcb s₁).1.card_eq_cyclomaticNumber, (hmcb s₂).1.card_eq_cyclomaticNumber])).symm
    exact heq ▸ Matrix.hasAccess_of_pos (hdiag s₁)
  | n + 1, s₁, s₂, hcard => by
    by_cases hEq : s₁ = s₂
    · exact hEq ▸ Matrix.hasAccess_of_pos (hdiag s₁)
    · obtain ⟨C₁, hC₁sdiff, C₂, hC₂sdiff, hMCB'⟩ :=
        exists_mcb_exchange_mem_sdiff (hmcb s₁) (hmcb s₂) (fun h ↦ hEq (hval h))
      obtain ⟨s₁', hs₁', hpos⟩ := hswap s₁ s₂ C₁ C₂ hC₁sdiff hC₂sdiff hMCB'
      have hC₁not : C₁ ∉ val s₂ := (Finset.mem_sdiff.mp hC₁sdiff).2
      have hsdiff_sub : val s₂ \ val s₁' ⊆ (val s₂ \ val s₁).erase C₂ := fun x hx ↦ by
        rw [hs₁'] at hx; rcases Finset.mem_sdiff.mp hx with ⟨hx₂, hxnot'⟩
        exact Finset.mem_erase.mpr ⟨fun heq ↦ hxnot' (heq ▸ Finset.mem_insert_self _ _),
          Finset.mem_sdiff.mpr ⟨hx₂, fun hx₁ ↦ hxnot' (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨fun heq ↦ hC₁not (heq ▸ hx₂), hx₁⟩))⟩⟩
      have hcard' : (val s₂ \ val s₁').card ≤ n := by
        have hle := Finset.card_le_card hsdiff_sub
        have her := Finset.card_erase_of_mem hC₂sdiff
        have hcpos : 0 < (val s₂ \ val s₁).card := Finset.card_pos.mpr ⟨C₂, hC₂sdiff⟩; omega
      exact (Matrix.hasAccess_of_pos hpos).trans hnn (hasAccess_of_mcb_step hval hmcb P hnn hdiag
        hswap n s₁' s₂ hcard')

private lemma eq_of_isStationaryMeasure_of_isPrimitive {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    {π₁ π₂ : S → ℝ} (hπ₁_prob : IsProbDist π₁) (hπ₁_stat : IsStationaryMeasure P π₁)
    (hπ₂_prob : IsProbDist π₂) (hπ₂_stat : IsStationaryMeasure P π₂) : π₁ = π₂ := by
  have hle : ∀ t : ℕ, tvDistVec π₁ π₂ ≤ P.maxTvDist π₂ t := fun t ↦ by
    have hpow : π₁ ᵥ* P ^ t = π₁ := (isStationaryMeasure_iff _ _).mp (hπ₁_stat.pow t)
    simpa only [hpow] using Matrix.tvDistVec_vecMul_pow_le_maxTvDist P π₂ t hπ₁_prob
  have hlim : Tendsto (fun _ : ℕ ↦ tvDistVec π₁ π₂) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ tvDistVec_nonneg π₁ π₂) hle
      (hPrim.tendsto_maxTvDist hP hπ₂_stat hπ₂_prob)
  exact tvDistVec_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds hlim)

end ChainHelpers

/-! ### 3. State Space of MCBs and the Basic MCMC Algorithm (Section 5.1.1) -/

section MCBStateDef

variable {V : Type*} [DecidableEq V]

/-- The finite state space of all minimum cycle bases (MCBs) of `G` (Section 5.1.1). -/
@[expose] def MCBState (G : SimpleGraph V) [Fintype G.edgeSet] : Type _ :=
  {M : Finset G.cycleSpace // IsMCB G M}
@[ext] theorem MCBState.ext {G : SimpleGraph V} [Fintype G.edgeSet] {M₁ M₂ : MCBState G}
    (h : M₁.1 = M₂.1) : M₁ = M₂ := Subtype.ext h
/-- Decidable equality on `MCBState G`. -/
instance instDecidableEqMCBState (G : SimpleGraph V) [Fintype G.edgeSet] :
    DecidableEq (MCBState G) := Subtype.instDecidableEq
/-- Nonemptiness of `MCBState G` (`exists_isMCB`). -/
instance instNonemptyMCBState [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    Nonempty (MCBState G) :=
  let ⟨M, hM⟩ := exists_isMCB G; ⟨⟨M, hM⟩⟩

end MCBStateDef

section BasicMCBChain

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finiteness of `MCBState G`. -/
noncomputable instance instFintypeMCBState (G : SimpleGraph V) [Fintype G.edgeSet] :
    Fintype (MCBState G) := Fintype.ofFinite {M : Finset G.cycleSpace // IsMCB G M}
lemma card_mcbState_pos (G : SimpleGraph V) [Fintype G.edgeSet] :
    0 < Fintype.card (MCBState G) := Fintype.card_pos

/-- Finite set of all relevant cycles of `G` (`\mathrm{RelCyc}` in Section 5.1.1). -/
@[expose] noncomputable def relevantCyclesFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    Finset G.cycleSpace := Finset.univ.filter (· ∈ RelevantCycles G)
lemma relevantCyclesFinset_def (G : SimpleGraph V) [Fintype G.edgeSet] :
    relevantCyclesFinset G = Finset.univ.filter (· ∈ RelevantCycles G) := rfl
lemma relevantCyclesFinset_eq_relevantCycles (G : SimpleGraph V) [Fintype G.edgeSet] :
    relevantCyclesFinset G = RelevantCycles G := by ext C; simp [relevantCyclesFinset_def]
@[simp] lemma mem_relevantCyclesFinset_iff {G : SimpleGraph V} [Fintype G.edgeSet]
    {C : G.cycleSpace} :
    C ∈ relevantCyclesFinset G ↔ ∃ M : Finset G.cycleSpace, IsMCB G M ∧ C ∈ M := by
  simp [relevantCyclesFinset_def]
lemma mem_relevantCyclesFinset_iff_mem_relevantCycles {G : SimpleGraph V} [Fintype G.edgeSet]
    {C : G.cycleSpace} : C ∈ relevantCyclesFinset G ↔ C ∈ RelevantCycles G := by
  rw [relevantCyclesFinset_eq_relevantCycles]

/-- Every MCB state is a subset of `relevantCyclesFinset G`. -/
theorem mcbState_subset_relevantCyclesFinset {G : SimpleGraph V} [Fintype G.edgeSet]
    (M : MCBState G) : M.1 ⊆ relevantCyclesFinset G :=
  fun _ hC ↦ mem_relevantCyclesFinset_iff.mpr ⟨M.1, M.2, hC⟩

/-- For every `M : MCBState G`, `|relevantCyclesFinset G \ M| = |relevantCyclesFinset G| - ν(G)`. -/
theorem card_relevantCyclesFinset_sdiff_mcbState {G : SimpleGraph V} [Fintype G.edgeSet]
    (M : MCBState G) :
    (relevantCyclesFinset G \ M.1).card = (relevantCyclesFinset G).card - G.cyclomaticNumber := by
  rw [Finset.card_sdiff_of_subset (mcbState_subset_relevantCyclesFinset M),
    M.2.1.card_eq_cyclomaticNumber]

/-- If `relevantCyclesFinset G \ M = ∅`, then `M` is the unique MCB of `G`. -/
theorem subsingleton_mcbState_of_sdiff_eq_empty {G : SimpleGraph V} [Fintype G.edgeSet]
    {M : MCBState G} (hemp : relevantCyclesFinset G \ M.1 = ∅) : Subsingleton (MCBState G) := by
  have hsubM : relevantCyclesFinset G ⊆ M.1 := Finset.sdiff_eq_empty_iff_subset.mp hemp
  have hall : ∀ M' : MCBState G, M' = M := fun M' ↦ MCBState.ext <|
    Finset.eq_of_subset_of_card_le ((mcbState_subset_relevantCyclesFinset M').trans hsubM)
      (by rw [M'.2.1.card_eq_cyclomaticNumber, M.2.1.card_eq_cyclomaticNumber])
  exact ⟨fun M₁ M₂ ↦ (hall M₁).trans (hall M₂).symm⟩

private lemma sdiff_ne_empty_of_mcbState_ne {G : SimpleGraph V} [Fintype G.edgeSet]
    {M M' : MCBState G} (hne : M' ≠ M) : relevantCyclesFinset G \ M.1 ≠ ∅ := fun hemp ↦
  have := subsingleton_mcbState_of_sdiff_eq_empty hemp; hne (Subsingleton.elim M' M)

/-- Transition matrix of the basic polyhedron-exchange Markov chain on `MCBState G` (`L2809`). -/
@[expose] noncomputable def basicMCBChain (G : SimpleGraph V) [Fintype G.edgeSet] :
    Matrix (MCBState G) (MCBState G) ℝ :=
  Matrix.of fun M M' ↦
    if relevantCyclesFinset G \ M.1 = ∅ then if M' = M then 1 else 0
    else ∑ C' ∈ relevantCyclesFinset G \ M.1,
      ∑ _C ∈ (polyhedronEqFaces M.1 C').filter
          (fun C ↦ (if C = C' then M.1 else insert C' (M.1.erase C)) = M'.1),
        (1 / ((relevantCyclesFinset G \ M.1).card : ℝ)) *
          (1 / ((polyhedronEqFaces M.1 C').card : ℝ))
lemma basicMCBChain_apply {G : SimpleGraph V} [Fintype G.edgeSet] (M M' : MCBState G) :
    basicMCBChain G M M' =
      if relevantCyclesFinset G \ M.1 = ∅ then if M' = M then 1 else 0
      else ∑ C' ∈ relevantCyclesFinset G \ M.1,
        ∑ _C ∈ (polyhedronEqFaces M.1 C').filter
            (fun C ↦ (if C = C' then M.1 else insert C' (M.1.erase C)) = M'.1),
          (1 / ((relevantCyclesFinset G \ M.1).card : ℝ)) *
            (1 / ((polyhedronEqFaces M.1 C').card : ℝ)) := rfl

/-- **Explicit off-diagonal transition probability (`eq:2854`, `L2854`)**. -/
theorem basicMCBChain_apply_swap {G : SimpleGraph V} [Fintype G.edgeSet] {M M' : MCBState G}
    {C' C : G.cycleSpace} (hC' : C' ∈ relevantCyclesFinset G \ M.1)
    (hC : C ∈ polyhedronEqFaces M.1 C') (hCne : C ≠ C') (hM' : M'.1 = insert C' (M.1.erase C)) :
    basicMCBChain G M M' = (1 / ((relevantCyclesFinset G \ M.1).card : ℝ)) *
      (1 / ((polyhedronEqFaces M.1 C').card : ℝ)) := by
  have hne : relevantCyclesFinset G \ M.1 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨C', hC'⟩
  rw [basicMCBChain_apply]; simp only [hne, ↓reduceIte]
  exact double_sum_polyhedron_swap_eq M.2.1 hC' hC hCne hM' _
/-- `basicMCBChain G` is a row-stochastic matrix. -/
theorem isStochasticMatrix_basicMCBChain (G : SimpleGraph V) [Fintype G.edgeSet] :
    IsStochasticMatrix (basicMCBChain G) := by
  rw [isStochasticMatrix_iff]; refine ⟨fun M M' ↦ ?_, fun M ↦ ?_⟩
  · rw [basicMCBChain_apply]
    split_ifs <;> [norm_num; norm_num;
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity]
  · simp_rw [basicMCBChain_apply]
    by_cases hemp : relevantCyclesFinset G \ M.1 = ∅
    · simp only [hemp, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [hemp, ↓reduceIte]
      have hstep : ∀ C' ∈ relevantCyclesFinset G \ M.1, ∀ C ∈ polyhedronEqFaces M.1 C',
          ∃ M' : MCBState G, M'.1 = if C = C' then M.1 else insert C' (M.1.erase C) :=
        fun C' _ C hC ↦ by
          by_cases hCC' : C = C'
          · exact ⟨M, by simp [hCC']⟩
          · exact ⟨⟨insert C' (M.1.erase C),
              isMCB_insert_erase_of_mem_polyhedronEqFaces M.2 hC hCC'⟩, by simp [hCC']⟩
      rw [sum_state_double_filter_eq (fun _ _ ↦ MCBState.ext) (relevantCyclesFinset G \ M.1)
        (polyhedronEqFaces M.1) (fun C' C ↦ if C = C' then M.1 else insert C' (M.1.erase C)) _
        hstep]
      have hposS : (0 : ℝ) < ((relevantCyclesFinset G \ M.1).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp).card_pos
      have hinner : ∀ C' ∈ relevantCyclesFinset G \ M.1,
          (∑ _C ∈ polyhedronEqFaces M.1 C', (1 / ((relevantCyclesFinset G \ M.1).card : ℝ)) *
            (1 / ((polyhedronEqFaces M.1 C').card : ℝ))) =
            1 / ((relevantCyclesFinset G \ M.1).card : ℝ) := fun C' _ ↦ by
        have hposP : (0 : ℝ) < ((polyhedronEqFaces M.1 C').card : ℝ) :=
          Nat.cast_pos.mpr (polyhedronEqFaces_card_pos M.1 C')
        rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hposP.ne']
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]; field_simp [hposS.ne']
/-- Every state of `basicMCBChain G` has strictly positive holding probability (`L2823`). -/
theorem basicMCBChain_diag_pos {G : SimpleGraph V} [Fintype G.edgeSet] (M : MCBState G) :
    0 < basicMCBChain G M M := by
  rw [basicMCBChain_apply]
  by_cases hemp : relevantCyclesFinset G \ M.1 = ∅
  · simp only [hemp, ↓reduceIte, zero_lt_one]
  · simp only [hemp, ↓reduceIte]
    obtain ⟨C'₀, hC'₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    refine Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ⟨C'₀, hC'₀,
      Finset.sum_pos' (fun _ _ ↦ by positivity)
        ⟨C'₀, Finset.mem_filter.mpr ⟨mem_polyhedronEqFaces_self M.1 C'₀, by simp⟩, ?_⟩⟩
    have h1 : 0 < (relevantCyclesFinset G \ M.1).card := Finset.card_pos.mpr ⟨C'₀, hC'₀⟩
    have h2 : 0 < (polyhedronEqFaces M.1 C'₀).card := polyhedronEqFaces_card_pos M.1 C'₀; positivity
/-- The basic MCB Markov chain is aperiodic (`L2823`). -/
theorem isAperiodic_basicMCBChain (G : SimpleGraph V) [Fintype G.edgeSet] :
    (basicMCBChain G).IsAperiodic :=
  isAperiodic_of_diag_pos (isStochasticMatrix_basicMCBChain G).nonneg basicMCBChain_diag_pos
/-- The basic MCB Markov chain is irreducible (`L2825`, via `Lem:DICE_Irreducible`). -/
theorem isIrreducible_basicMCBChain (G : SimpleGraph V) [Fintype G.edgeSet] :
    (basicMCBChain G).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_forall_hasAccess (isStochasticMatrix_basicMCBChain G).nonneg]
  intro M₁ M₂
  refine hasAccess_of_mcb_step (fun _ _ ↦ MCBState.ext) (fun M ↦ M.2) (basicMCBChain G)
    (isStochasticMatrix_basicMCBChain G).nonneg basicMCBChain_diag_pos ?_
    (M₂.1 \ M₁.1).card M₁ M₂ le_rfl
  intro s₁ s₂ C₁ C₂ hC₁sdiff hC₂sdiff hMCB'
  have hC₁M₁ : C₁ ∈ s₁.1 := (Finset.mem_sdiff.mp hC₁sdiff).1
  have hC₂notM₁ : C₂ ∉ s₁.1 := (Finset.mem_sdiff.mp hC₂sdiff).2
  have hC₂rel : C₂ ∈ relevantCyclesFinset G \ s₁.1 := Finset.mem_sdiff.mpr
    ⟨mcbState_subset_relevantCyclesFinset s₂ (Finset.mem_sdiff.mp hC₂sdiff).1, hC₂notM₁⟩
  have hC₁face := mem_polyhedronEqFaces_of_isMCB_insert_erase s₁.2 hC₁M₁ hMCB'
  have hC₁ne : C₁ ≠ C₂ := fun h ↦ hC₂notM₁ (h ▸ hC₁M₁)
  let s₁' : MCBState G := ⟨insert C₂ (s₁.1.erase C₁), hMCB'⟩
  have hpos : 0 < basicMCBChain G s₁ s₁' := by
    rw [basicMCBChain_apply_swap hC₂rel hC₁face hC₁ne rfl]
    have h1 : 0 < (relevantCyclesFinset G \ s₁.1).card := Finset.card_pos.mpr ⟨C₂, hC₂rel⟩
    have h2 : 0 < (polyhedronEqFaces s₁.1 C₂).card := polyhedronEqFaces_card_pos s₁.1 C₂; positivity
  exact ⟨s₁', rfl, hpos⟩
/-- **Ergodicity of the basic MCB Markov chain (Section 5.1.1 Proposition, `L2819`)**. -/
theorem isPrimitive_basicMCBChain (G : SimpleGraph V) [Fintype G.edgeSet] :
    (basicMCBChain G).IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic (basicMCBChain G)).mpr
    ⟨isIrreducible_basicMCBChain G, isAperiodic_basicMCBChain G⟩
private lemma exists_basic_swap_symm {G : SimpleGraph V} [Fintype G.edgeSet] {M M' : MCBState G}
    (hex : ∃ C' ∈ relevantCyclesFinset G \ M.1, ∃ C ∈ polyhedronEqFaces M.1 C',
      C ≠ C' ∧ M'.1 = insert C' (M.1.erase C)) :
    basicMCBChain G M M' = basicMCBChain G M' M := by
  obtain ⟨C', hC', C, hC, hCne, hM'⟩ := hex
  have hCM : C ∈ M.1 := mem_of_mem_polyhedronEqFaces_of_ne M.2.1 hC hCne
  obtain ⟨hCsdiff, hC'face, hM_rev, hP_eq⟩ :=
    reverse_polyhedron_swap M.2.1 hC' (mcbState_subset_relevantCyclesFinset M hCM) hC hCne hM'
  rw [basicMCBChain_apply_swap hC' hC hCne hM',
    basicMCBChain_apply_swap hCsdiff hC'face hCne.symm hM_rev, hP_eq,
    card_relevantCyclesFinset_sdiff_mcbState M, card_relevantCyclesFinset_sdiff_mcbState M']
private lemma basicMCBChain_eq_zero_of_no_swap {G : SimpleGraph V} [Fintype G.edgeSet]
    {M M' : MCBState G} (hne : M' ≠ M)
    (hno : ¬ ∃ C' ∈ relevantCyclesFinset G \ M.1, ∃ C ∈ polyhedronEqFaces M.1 C',
      C ≠ C' ∧ M'.1 = insert C' (M.1.erase C)) : basicMCBChain G M M' = 0 := by
  rw [basicMCBChain_apply]; simp only [sdiff_ne_empty_of_mcbState_ne hne, ↓reduceIte]
  exact double_sum_polyhedron_eq_zero_of_no_swap (fun h ↦ hne (MCBState.ext h)) hno _
/-- **Transition symmetry (`eq:2854`, `L2854`)**: `basicMCBChain G` is symmetric. -/
theorem basicMCBChain_symm (G : SimpleGraph V) [Fintype G.edgeSet] :
    (basicMCBChain G).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro M M'
  by_cases hEq : M = M'
  · subst hEq; rfl
  · by_cases hex : ∃ C' ∈ relevantCyclesFinset G \ M'.1, ∃ C ∈ polyhedronEqFaces M'.1 C',
        C ≠ C' ∧ M.1 = insert C' (M'.1.erase C)
    · exact exists_basic_swap_symm hex
    · by_cases hex' : ∃ C' ∈ relevantCyclesFinset G \ M.1, ∃ C ∈ polyhedronEqFaces M.1 C',
          C ≠ C' ∧ M'.1 = insert C' (M.1.erase C)
      · exact (exists_basic_swap_symm hex').symm
      · rw [basicMCBChain_eq_zero_of_no_swap hEq hex,
          basicMCBChain_eq_zero_of_no_swap (Ne.symm hEq) hex']

/-- The uniform probability distribution on `MCBState G` (`L2852`). -/
@[expose] noncomputable def uniformMCBDist (G : SimpleGraph V) [Fintype G.edgeSet] :
    MCBState G → ℝ := fun _ ↦ 1 / (Fintype.card (MCBState G) : ℝ)
lemma uniformMCBDist_def (G : SimpleGraph V) [Fintype G.edgeSet] :
    uniformMCBDist G = fun _ ↦ 1 / (Fintype.card (MCBState G) : ℝ) := rfl
@[simp] lemma uniformMCBDist_apply {G : SimpleGraph V} [Fintype G.edgeSet] (M : MCBState G) :
    uniformMCBDist G M = 1 / (Fintype.card (MCBState G) : ℝ) := rfl
/-- `uniformMCBDist G` is a valid probability distribution on `MCBState G`. -/
theorem isProbDist_uniformMCBDist (G : SimpleGraph V) [Fintype G.edgeSet] :
    IsProbDist (uniformMCBDist G) := by
  rw [isProbDist_iff]; refine ⟨fun _ ↦ by rw [uniformMCBDist_apply]; positivity, ?_⟩
  simp only [uniformMCBDist_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [(Nat.cast_pos.mpr (card_mcbState_pos G)).ne']
/-- `uniformMCBDist G` satisfies detailed balance for `basicMCBChain G` (`eq:2854`). -/
theorem isReversibleMeasure_basicMCBChain (G : SimpleGraph V) [Fintype G.edgeSet] :
    IsReversibleMeasure (basicMCBChain G) (uniformMCBDist G) := fun M M' ↦ by
  simp only [uniformMCBDist_apply]; exact congrArg _ ((basicMCBChain_symm G).apply M' M)
/-- `uniformMCBDist G` is a stationary distribution of `basicMCBChain G` (`L2852`). -/
theorem isStationaryMeasure_basicMCBChain (G : SimpleGraph V) [Fintype G.edgeSet] :
    IsStationaryMeasure (basicMCBChain G) (uniformMCBDist G) :=
  (isReversibleMeasure_basicMCBChain G).isStationaryMeasure (isStochasticMatrix_basicMCBChain G)
/-- `uniformMCBDist G` is the unique stationary probability distribution of `basicMCBChain G`. -/
theorem eq_uniformMCBDist_of_isStationaryMeasure {G : SimpleGraph V} [Fintype G.edgeSet]
    {π : MCBState G → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure (basicMCBChain G) π) : π = uniformMCBDist G :=
  eq_of_isStationaryMeasure_of_isPrimitive (isStochasticMatrix_basicMCBChain G)
    (isPrimitive_basicMCBChain G) hπ_prob hπ_stat
    (isProbDist_uniformMCBDist G) (isStationaryMeasure_basicMCBChain G)
/-- **Total-variation convergence of `basicMCBChain G` to `uniformMCBDist G` (`L2852`)**. -/
theorem tendsto_maxTvDist_basicMCBChain (G : SimpleGraph V) [Fintype G.edgeSet] :
    Tendsto ((basicMCBChain G).maxTvDist (uniformMCBDist G)) atTop (𝓝 0) :=
  (isPrimitive_basicMCBChain G).tendsto_maxTvDist (isStochasticMatrix_basicMCBChain G)
    (isStationaryMeasure_basicMCBChain G) (isProbDist_uniformMCBDist G)

end BasicMCBChain

/-! ### 4. Efficient `sli`-Class MCMC Algorithm and Two-Stage Uniform Resampling (Section 5.1.2) -/

section EfficientSliDefs
variable {V : Type*} [Finite V] [DecidableEq V]

private lemma mem_sliClass_self {G : SimpleGraph V} [Fintype G.edgeSet] {C : G.cycleSpace}
    (hC : C ∈ RelevantCycles G) : C ∈ sliClass G C :=
  mem_sliClass_iff.mpr ⟨hC, shortLoopInterchangeable_refl hC⟩
private lemma sliClass_card_pos {G : SimpleGraph V} [Fintype G.edgeSet] {C : G.cycleSpace}
    (hC : C ∈ RelevantCycles G) : 0 < (sliClass G C).card :=
  Finset.card_pos.mpr ⟨C, mem_sliClass_self hC⟩
private lemma sliClass_eq_iff {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ : G.cycleSpace} (hC₂ : C₂ ∈ RelevantCycles G) :
    sliClass G C₁ = sliClass G C₂ ↔ ShortLoopInterchangeable G C₁ C₂ := by
  refine ⟨fun heq ↦ (mem_sliClass_iff.mp (heq ▸ mem_sliClass_self hC₂)).2, fun h12 ↦ ?_⟩
  ext x; simp only [mem_sliClass_iff]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, shortLoopInterchangeable_trans (shortLoopInterchangeable_symm h12) h⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, shortLoopInterchangeable_trans h12 h⟩⟩

/-- Unnormalized `sli`-class product weight `∏_{C ∈ M} |sliClass G C|` (`eq:rand_stat_dist`). -/
@[expose] noncomputable def sliProductWeight (G : SimpleGraph V) [Fintype G.edgeSet]
    (M : Finset G.cycleSpace) : ℝ := ∏ C ∈ M, ((sliClass G C).card : ℝ)
lemma sliProductWeight_def (G : SimpleGraph V) [Fintype G.edgeSet] (M : Finset G.cycleSpace) :
    sliProductWeight G M = ∏ C ∈ M, ((sliClass G C).card : ℝ) := rfl

end EfficientSliDefs

section EfficientSliTransversal
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Predicate asserting that `Rset` is a transversal of the `sli` classes of `RelevantCycles G`. -/
def IsSliTransversal (G : SimpleGraph V) [Fintype G.edgeSet] (Rset : Finset G.cycleSpace) : Prop :=
  Rset ⊆ relevantCyclesFinset G ∧
    ∀ C ∈ RelevantCycles G, ∃! r : G.cycleSpace, r ∈ Rset ∧ r ∈ sliClass G C
lemma isSliTransversal_def (G : SimpleGraph V) [Fintype G.edgeSet] (Rset : Finset G.cycleSpace) :
    IsSliTransversal G Rset ↔ Rset ⊆ relevantCyclesFinset G ∧
      ∀ C ∈ RelevantCycles G, ∃! r : G.cycleSpace, r ∈ Rset ∧ r ∈ sliClass G C := Iff.rfl

/-- Every finite graph `G` admits an `sli`-class transversal `Rset`. -/
theorem exists_isSliTransversal (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ Rset : Finset G.cycleSpace, IsSliTransversal G Rset := by
  classical
  let classes : Finset (Finset G.cycleSpace) := (RelevantCycles G).image (sliClass G)
  have hne : ∀ S ∈ classes, S.Nonempty := fun S hS ↦ by
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hS; exact ⟨C, mem_sliClass_self hC⟩
  let pick : ↥classes → G.cycleSpace := fun S ↦ (hne S.1 S.2).choose
  have hpick_mem : ∀ S : ↥classes, pick S ∈ S.1 := fun S ↦ (hne S.1 S.2).choose_spec
  refine ⟨Finset.univ.image pick, fun r hr ↦ ?_, fun C hC ↦ ?_⟩
  · obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨C, _, hSC⟩ := Finset.mem_image.mp S.2
    exact mem_relevantCyclesFinset_iff_mem_relevantCycles.mpr
      (mem_sliClass_iff.mp (hSC ▸ hpick_mem S)).1
  · let S₀ : ↥classes := ⟨sliClass G C, Finset.mem_image.mpr ⟨C, hC, rfl⟩⟩
    refine ⟨pick S₀, ⟨Finset.mem_image.mpr ⟨S₀, Finset.mem_univ _, rfl⟩, hpick_mem S₀⟩, ?_⟩
    rintro r ⟨hrR, hrC⟩
    obtain ⟨S₁, _, rfl⟩ := Finset.mem_image.mp hrR
    obtain ⟨C₁, _, hS₁⟩ := Finset.mem_image.mp S₁.2
    have hEqS : S₁ = S₀ := Subtype.ext <| hS₁.symm.trans <| (sliClass_eq_iff hC).mpr
      (shortLoopInterchangeable_trans (mem_sliClass_iff.mp (hS₁ ▸ hpick_mem S₁)).2
        (shortLoopInterchangeable_symm (mem_sliClass_iff.mp hrC).2))
    rw [hEqS]

end EfficientSliTransversal

section EfficientSliChain
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {Rset : Finset G.cycleSpace}

/-- The unique `sli`-class representative of `C` in `Rset` when `C ∈ RelevantCycles G`. -/
noncomputable def sliRep (hR : IsSliTransversal G Rset) (C : G.cycleSpace) : G.cycleSpace := by
  classical exact if hC : C ∈ RelevantCycles G then (hR.2 C hC).choose else C
lemma sliRep_mem_rset (hR : IsSliTransversal G Rset) {C : G.cycleSpace}
    (hC : C ∈ RelevantCycles G) : sliRep hR C ∈ Rset := by
  classical dsimp only [sliRep]; simp only [hC, ↓reduceDIte]; exact (hR.2 C hC).choose_spec.1.1
lemma sliRep_mem_sliClass (hR : IsSliTransversal G Rset) {C : G.cycleSpace}
    (hC : C ∈ RelevantCycles G) : sliRep hR C ∈ sliClass G C := by
  classical dsimp only [sliRep]; simp only [hC, ↓reduceDIte]; exact (hR.2 C hC).choose_spec.1.2
theorem shortLoopInterchangeable_sliRep (hR : IsSliTransversal G Rset) {C : G.cycleSpace}
    (hC : C ∈ RelevantCycles G) : ShortLoopInterchangeable G C (sliRep hR C) :=
  (mem_sliClass_iff.mp (sliRep_mem_sliClass hR hC)).2
lemma sliRep_eq_of_mem_rset (hR : IsSliTransversal G Rset) {C r : G.cycleSpace}
    (hC : C ∈ RelevantCycles G) (hr : r ∈ Rset) (hs : r ∈ sliClass G C) : sliRep hR C = r := by
  classical dsimp only [sliRep]; simp only [hC, ↓reduceDIte]
  exact ((hR.2 C hC).choose_spec.2 r ⟨hr, hs⟩).symm
theorem sliRep_eq_self_of_mem_rset (hR : IsSliTransversal G Rset) {r : G.cycleSpace}
    (hr : r ∈ Rset) : sliRep hR r = r := by
  have hrel : r ∈ RelevantCycles G := mem_relevantCyclesFinset_iff_mem_relevantCycles.mp (hR.1 hr)
  exact sliRep_eq_of_mem_rset hR hrel hr (mem_sliClass_self hrel)

end EfficientSliChain

section EfficientSliImage
variable {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

private lemma isMCB_image_of_forall_sli_aux {A : Finset G.cycleSpace} :
    ∀ {N : Finset G.cycleSpace}, IsMCB G N → A ⊆ N →
      ∀ {g : G.cycleSpace → G.cycleSpace}, (∀ x ∈ N \ A, g x = x) →
        (∀ x ∈ A, ShortLoopInterchangeable G x (g x)) → IsMCB G (N.image g) := by
  induction A using Finset.induction_on with
  | empty =>
    intro N hN _ g hfix _
    have himg : N.image g = N := (Finset.image_congr fun x hx ↦
      hfix x (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hx, Finset.notMem_empty x⟩)).trans
      Finset.image_id
    rwa [himg]
  | @insert c A hcnotA ih =>
    intro N hN hAN g hfix hsli
    have hcN : c ∈ N := hAN (Finset.mem_insert_self c A)
    have hsubA : A ⊆ N := (Finset.subset_insert c A).trans hAN
    have hsliA : ∀ x ∈ A, ShortLoopInterchangeable G x (g x) :=
      fun x hx ↦ hsli x (Finset.mem_insert_of_mem hx)
    by_cases hgc : g c = c
    · refine ih hN hsubA (fun x hx ↦ ?_) hsliA
      rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxnotA⟩
      by_cases hxc : x = c
      · exact hxc ▸ hgc
      · exact hfix x (Finset.mem_sdiff.mpr ⟨hxN, fun h ↦ (Finset.mem_insert.mp h).elim hxc hxnotA⟩)
    · have hgc_sli : ShortLoopInterchangeable G c (g c) := hsli c (Finset.mem_insert_self c A)
      have hgc_notN : g c ∉ N := fun hmem ↦ hgc <|
        Finset.card_le_one.mp (card_inter_sliClass_le_one hN c) (g c)
          (Finset.mem_inter.mpr ⟨hmem, mem_sliClass_iff.mpr ⟨hgc_sli.relevant_right, hgc_sli⟩⟩)
          c (Finset.mem_inter.mpr ⟨hcN, mem_sliClass_self hgc_sli.relevant_left⟩)
      let N' := insert (g c) (N.erase c)
      let g' : G.cycleSpace → G.cycleSpace := fun x ↦ if x = g c then g c else g x
      have hAN' : A ⊆ N' := fun x hx ↦ Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun heq ↦ hcnotA (heq ▸ hx), hsubA hx⟩)
      have hfix' : ∀ x ∈ N' \ A, g' x = x := fun x hx ↦ by
        rcases Finset.mem_sdiff.mp hx with ⟨hxN', hxnotA⟩
        rcases Finset.mem_insert.mp hxN' with rfl | hxEr
        · simp [g']
        · rcases Finset.mem_erase.mp hxEr with ⟨hxnec, hxN⟩
          have hxnegc : x ≠ g c := fun heq ↦ hgc_notN (heq ▸ hxN)
          simp only [g', hxnegc, ↓reduceIte]
          exact hfix x (Finset.mem_sdiff.mpr
            ⟨hxN, fun h ↦ (Finset.mem_insert.mp h).elim hxnec hxnotA⟩)
      have hsli' : ∀ x ∈ A, ShortLoopInterchangeable G x (g' x) := fun x hx ↦ by
        have hxnegc : x ≠ g c := fun heq ↦ hgc_notN (heq ▸ hsubA hx)
        simp only [g', hxnegc, ↓reduceIte]; exact hsliA x hx
      have hMCB_img := ih (hgc_sli.mcb_exchange hN hcN) hAN' hfix' hsli'
      have her_eq : (N.erase c).image g' = (N.erase c).image g := Finset.image_congr fun x hx ↦ by
        have hxnegc : x ≠ g c :=
          fun heq ↦ hgc_notN (heq ▸ Finset.mem_of_mem_erase (Finset.mem_coe.mp hx))
        simp [g', hxnegc]
      have himg_eq : N'.image g' = N.image g := by
        rw [Finset.image_insert, her_eq]; simp only [g', ↓reduceIte]
        rw [← Finset.image_insert, Finset.insert_erase hcN]
      rwa [himg_eq] at hMCB_img

/-- Replacing every cycle of an MCB `M` by an `sli`-interchangeable cycle yields an MCB. -/
theorem isMCB_image_of_forall_sli {M : Finset G.cycleSpace} (hM : IsMCB G M)
    {g : G.cycleSpace → G.cycleSpace} (hg : ∀ C ∈ M, ShortLoopInterchangeable G C (g C)) :
    IsMCB G (M.image g) :=
  isMCB_image_of_forall_sli_aux hM Subset.rfl (fun _ hx ↦ by simp at hx) hg

theorem sliProductWeight_pos_of_isMCB {M : Finset G.cycleSpace} (hM : IsMCB G M) :
    0 < sliProductWeight G M :=
  Finset.prod_pos fun _ hCM ↦
    Nat.cast_pos.mpr (sliClass_card_pos (mem_relevantCycles_iff.mpr ⟨M, hM, hCM⟩))

end EfficientSliImage

section EfficientSliRepChain
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {Rset : Finset G.cycleSpace}

/-- State space of representative MCBs contained in `Rset` (Section 5.1.2, `alg:rand_MCB`). -/
@[expose] def RepMCBState (_hR : IsSliTransversal G Rset) : Type _ :=
  {M : Finset G.cycleSpace // M ⊆ Rset ∧ IsMCB G M}
@[ext] theorem RepMCBState.ext {hR : IsSliTransversal G Rset} {M₁ M₂ : RepMCBState hR}
    (h : M₁.1 = M₂.1) : M₁ = M₂ := Subtype.ext h
/-- Decidable equality on `RepMCBState hR`. -/
instance instDecidableEqRepMCBState (hR : IsSliTransversal G Rset) :
    DecidableEq (RepMCBState hR) := Subtype.instDecidableEq
/-- Finiteness of `RepMCBState hR`. -/
noncomputable instance instFintypeRepMCBState (hR : IsSliTransversal G Rset) :
    Fintype (RepMCBState hR) := Fintype.ofFinite {M : Finset G.cycleSpace // M ⊆ Rset ∧ IsMCB G M}

/-- Canonical projection mapping `M : MCBState G` to `M.image (sliRep hR)` in `RepMCBState hR`. -/
@[expose] noncomputable def mcbToRepMCB (hR : IsSliTransversal G Rset) (M : MCBState G) :
    RepMCBState hR :=
  ⟨M.1.image (sliRep hR),
    fun _ hr ↦ by
      obtain ⟨C, hCM, rfl⟩ := Finset.mem_image.mp hr
      exact sliRep_mem_rset hR (mem_relevantCycles_iff.mpr ⟨M.1, M.2, hCM⟩),
    isMCB_image_of_forall_sli M.2 fun C hCM ↦
      shortLoopInterchangeable_sliRep hR (mem_relevantCycles_iff.mpr ⟨M.1, M.2, hCM⟩)⟩
@[simp] lemma mcbToRepMCB_val (hR : IsSliTransversal G Rset) (M : MCBState G) :
    (mcbToRepMCB hR M).1 = M.1.image (sliRep hR) := rfl
/-- Nonemptiness of `RepMCBState hR` (`mcbToRepMCB` applied to any MCB of `G`). -/
instance instNonemptyRepMCBState (hR : IsSliTransversal G Rset) : Nonempty (RepMCBState hR) :=
  let ⟨M₀⟩ := instNonemptyMCBState G; ⟨mcbToRepMCB hR M₀⟩

private lemma existsUnique_mem_inter_sliClass (hR : IsSliTransversal G Rset)
    {M : MCBState G} {M_rep : RepMCBState hR} (hM : mcbToRepMCB hR M = M_rep)
    {C : G.cycleSpace} (hC : C ∈ M_rep.1) :
    ∃! x : G.cycleSpace, x ∈ M.1 ∧ x ∈ sliClass G C := by
  have hC_img : C ∈ M.1.image (sliRep hR) := by rw [← mcbToRepMCB_val, hM]; exact hC
  obtain ⟨x₀, hx₀M, hx₀rep⟩ := Finset.mem_image.mp hC_img
  have hx₀rel : x₀ ∈ RelevantCycles G := mem_relevantCycles_iff.mpr ⟨M.1, M.2, hx₀M⟩
  have hx₀class : x₀ ∈ sliClass G C := mem_sliClass_iff.mpr ⟨hx₀rel,
    hx₀rep ▸ shortLoopInterchangeable_symm (shortLoopInterchangeable_sliRep hR hx₀rel)⟩
  refine ⟨x₀, ⟨hx₀M, hx₀class⟩, fun y ⟨hyM, hyclass⟩ ↦ ?_⟩
  exact Finset.card_le_one.mp (card_inter_sliClass_le_one M.2 C)
    y (Finset.mem_inter.mpr ⟨hyM, hyclass⟩) x₀ (Finset.mem_inter.mpr ⟨hx₀M, hx₀class⟩)

/-- **Fiber-product counting of MCBs (`L2908`)**: the fiber of `mcbToRepMCB hR` over `M_rep` has
cardinality `∏ C ∈ M_rep.1, (sliClass G C).card`. -/
theorem card_fiber_mcbToRepMCB (hR : IsSliTransversal G Rset) (M_rep : RepMCBState hR) :
    (Finset.univ.filter (fun M : MCBState G ↦ mcbToRepMCB hR M = M_rep)).card =
      ∏ C ∈ M_rep.1, (sliClass G C).card := by
  classical
  have hbij : (Finset.univ.filter (fun M : MCBState G ↦ mcbToRepMCB hR M = M_rep)).card =
      (M_rep.1.pi fun C ↦ sliClass G C).card := by
    refine Finset.card_bij
      (fun M hM C hC ↦
        (existsUnique_mem_inter_sliClass hR (Finset.mem_filter.mp hM).2 hC).choose)
      (fun M hM ↦ Finset.mem_pi.mpr fun C hC ↦
        (existsUnique_mem_inter_sliClass hR (Finset.mem_filter.mp hM).2 hC).choose_spec.1.2)
      ?_ ?_
    · intro M₁ hM₁ M₂ hM₂ hfeq
      apply MCBState.ext
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
        (by rw [M₁.2.1.card_eq_cyclomaticNumber, M₂.2.1.card_eq_cyclomaticNumber])
      have hxrel : x ∈ RelevantCycles G := mem_relevantCycles_iff.mpr ⟨M₁.1, M₁.2, hx⟩
      let C := sliRep hR x
      have hC : C ∈ M_rep.1 := by
        rw [← (Finset.mem_filter.mp hM₁).2, mcbToRepMCB_val]; exact Finset.mem_image_of_mem _ hx
      have hx_sli : x ∈ sliClass G C := mem_sliClass_iff.mpr
        ⟨hxrel, shortLoopInterchangeable_symm (shortLoopInterchangeable_sliRep hR hxrel)⟩
      rw [(existsUnique_mem_inter_sliClass hR (Finset.mem_filter.mp hM₁).2 hC).choose_spec.2
        x ⟨hx, hx_sli⟩, congrFun (congrFun hfeq C) hC]
      exact (existsUnique_mem_inter_sliClass hR (Finset.mem_filter.mp hM₂).2 hC).choose_spec.1.1
    · intro f hf; rw [Finset.mem_pi] at hf
      let g : G.cycleSpace → G.cycleSpace := fun C ↦ if hC : C ∈ M_rep.1 then f C hC else C
      have hg_sli : ∀ C ∈ M_rep.1, ShortLoopInterchangeable G C (g C) := fun C hC ↦ by
        simp only [g, hC, ↓reduceDIte]; exact (mem_sliClass_iff.mp (hf C hC)).2
      let Mf : MCBState G := ⟨M_rep.1.image g, isMCB_image_of_forall_sli M_rep.2.2 hg_sli⟩
      have hMf_rep : mcbToRepMCB hR Mf = M_rep := by
        apply RepMCBState.ext
        rw [mcbToRepMCB_val]; change (M_rep.1.image g).image (sliRep hR) = M_rep.1
        rw [Finset.image_image]
        refine (Finset.image_congr fun C hC ↦ ?_).trans Finset.image_id
        have hCM : C ∈ M_rep.1 := Finset.mem_coe.mp hC
        simp only [Function.comp_apply, g, hCM, ↓reduceDIte, id_eq]
        have hfrel : f C hCM ∈ RelevantCycles G := (mem_sliClass_iff.mp (hf C hCM)).1
        have hCR : C ∈ Rset := M_rep.2.1 hCM
        exact sliRep_eq_of_mem_rset hR hfrel hCR (mem_sliClass_iff.mpr
          ⟨mem_relevantCyclesFinset_iff_mem_relevantCycles.mp (hR.1 hCR),
            shortLoopInterchangeable_symm (mem_sliClass_iff.mp (hf C hCM)).2⟩)
      refine ⟨Mf, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMf_rep⟩,
        funext fun C ↦ funext fun hC ↦ ?_⟩
      have hfg : f C hC = g C := by simp [g, hC]
      exact ((existsUnique_mem_inter_sliClass hR hMf_rep hC).choose_spec.2
        (f C hC) ⟨hfg ▸ Finset.mem_image_of_mem g hC, hf C hC⟩).symm
  rw [hbij, Finset.card_pi]

/-- The sum of `sliProductWeight G M.1` over `RepMCBState hR` equals `|MCBState G|` (`L2908`). -/
theorem sum_sliProductWeight_eq_card_mcbState (hR : IsSliTransversal G Rset) :
    (∑ M : RepMCBState hR, sliProductWeight G M.1) = (Fintype.card (MCBState G) : ℝ) := by
  have hpart : Fintype.card (MCBState G) =
      ∑ M_rep : RepMCBState hR, ∏ C ∈ M_rep.1, (sliClass G C).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := mcbToRepMCB hR) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun M_rep _ ↦ card_fiber_mcbToRepMCB hR M_rep
  rw [hpart, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [sliProductWeight_def, Nat.cast_prod]

/-- Normalized product stationary distribution `π_M = (∏_{C ∈ M} |S(C)|) / |MCBState G|`
(`eq:rand_stat_dist`, `L2912`). -/
@[expose] noncomputable def sliProductDist (hR : IsSliTransversal G Rset) (M : RepMCBState hR) :
    ℝ := sliProductWeight G M.1 / (Fintype.card (MCBState G) : ℝ)
lemma sliProductDist_def (hR : IsSliTransversal G Rset) :
    sliProductDist hR = fun M ↦ sliProductWeight G M.1 / (Fintype.card (MCBState G) : ℝ) := rfl
@[simp] lemma sliProductDist_apply (hR : IsSliTransversal G Rset) (M : RepMCBState hR) :
    sliProductDist hR M = sliProductWeight G M.1 / (Fintype.card (MCBState G) : ℝ) := rfl
theorem sliProductDist_pos (hR : IsSliTransversal G Rset) (M : RepMCBState hR) :
    0 < sliProductDist hR M :=
  div_pos (sliProductWeight_pos_of_isMCB M.2.2) (Nat.cast_pos.mpr (card_mcbState_pos G))

/-- `sliProductDist hR` is a probability distribution on `RepMCBState hR`. -/
theorem isProbDist_sliProductDist (hR : IsSliTransversal G Rset) :
    IsProbDist (sliProductDist hR) := by
  rw [isProbDist_iff]
  refine ⟨fun M ↦ (sliProductDist_pos hR M).le, ?_⟩
  simp only [sliProductDist_apply, ← Finset.sum_div, sum_sliProductWeight_eq_card_mcbState hR]
  exact div_self (Nat.cast_pos.mpr (card_mcbState_pos G)).ne'

/-- For every `M : RepMCBState hR`, `|Rset \ M| = |Rset| - ν(G)`
(`\dim(\mathrm{coker}(\bm{R}))` in `eq:rand_trans_prob`, `L2932`). -/
theorem card_rset_sdiff_repMCBState {hR : IsSliTransversal G Rset} (M : RepMCBState hR) :
    (Rset \ M.1).card = Rset.card - G.cyclomaticNumber := by
  rw [Finset.card_sdiff_of_subset M.2.1, M.2.2.1.card_eq_cyclomaticNumber]

/-- If `Rset \ M = ∅`, then `RepMCBState hR` is a subsingleton. -/
theorem subsingleton_repMCBState_of_sdiff_eq_empty {hR : IsSliTransversal G Rset}
    {M : RepMCBState hR} (hemp : Rset \ M.1 = ∅) : Subsingleton (RepMCBState hR) := by
  have hsubM : Rset ⊆ M.1 := Finset.sdiff_eq_empty_iff_subset.mp hemp
  have hall : ∀ M' : RepMCBState hR, M' = M := fun M' ↦ RepMCBState.ext <|
    Finset.eq_of_subset_of_card_le (M'.2.1.trans hsubM)
      (by rw [M'.2.2.1.card_eq_cyclomaticNumber, M.2.2.1.card_eq_cyclomaticNumber])
  exact ⟨fun M₁ M₂ ↦ (hall M₁).trans (hall M₂).symm⟩

private lemma rset_sdiff_ne_empty_of_ne {hR : IsSliTransversal G Rset}
    {M M' : RepMCBState hR} (hne : M' ≠ M) : Rset \ M.1 ≠ ∅ := fun hemp ↦
  have := subsingleton_repMCBState_of_sdiff_eq_empty hemp; hne (Subsingleton.elim M' M)
private lemma polyhedronEqFaces_subset_rset {hR : IsSliTransversal G Rset}
    (M : RepMCBState hR) {C' : G.cycleSpace} (hC' : C' ∈ Rset) :
    polyhedronEqFaces M.1 C' ⊆ Rset := fun D hD ↦ by
  have hmem := (mem_polyhedronEqFaces_iff.mp hD).1
  rw [polyhedronOfCycle_def, Finset.mem_insert] at hmem
  exact hmem.elim (fun h ↦ h ▸ hC') (fun hDexp ↦ M.2.1 (expand_subset M.2.2.1 C' hDexp))
private lemma sum_inv_sliClass_pos (hR : IsSliTransversal G Rset)
    (M : RepMCBState hR) {C' : G.cycleSpace} (hC' : C' ∈ Rset) :
    0 < ∑ D ∈ polyhedronEqFaces M.1 C', (1 / ((sliClass G D).card : ℝ)) := by
  refine Finset.sum_pos (fun D hD ↦ ?_) (polyhedronEqFaces_nonempty M.1 C')
  have hpos : 0 < (sliClass G D).card := sliClass_card_pos
    (mem_relevantCyclesFinset_iff_mem_relevantCycles.mp
      (hR.1 (polyhedronEqFaces_subset_rset M hC' hD)))
  positivity

/-- Transition matrix of the efficient `sli`-transversal MCB Markov chain
(`alg:rand_MCB` lines 2–6, `eq:rand_trans_prob`, `L2929`). -/
@[expose] noncomputable def efficientMCBChain (hR : IsSliTransversal G Rset) :
    Matrix (RepMCBState hR) (RepMCBState hR) ℝ :=
  Matrix.of fun M M' ↦
    if Rset \ M.1 = ∅ then if M' = M then 1 else 0
    else ∑ C' ∈ Rset \ M.1,
      ∑ C ∈ (polyhedronEqFaces M.1 C').filter
          (fun C ↦ (if C = C' then M.1 else insert C' (M.1.erase C)) = M'.1),
        (1 / ((Rset.card - G.cyclomaticNumber : ℕ) : ℝ)) *
          ((1 / ((sliClass G C).card : ℝ)) /
            (∑ D ∈ polyhedronEqFaces M.1 C', (1 / ((sliClass G D).card : ℝ))))
lemma efficientMCBChain_apply (hR : IsSliTransversal G Rset) (M M' : RepMCBState hR) :
    efficientMCBChain hR M M' =
      if Rset \ M.1 = ∅ then if M' = M then 1 else 0
      else ∑ C' ∈ Rset \ M.1,
        ∑ C ∈ (polyhedronEqFaces M.1 C').filter
            (fun C ↦ (if C = C' then M.1 else insert C' (M.1.erase C)) = M'.1),
          (1 / ((Rset.card - G.cyclomaticNumber : ℕ) : ℝ)) *
            ((1 / ((sliClass G C).card : ℝ)) /
              (∑ D ∈ polyhedronEqFaces M.1 C', (1 / ((sliClass G D).card : ℝ)))) := rfl

/-- **Explicit off-diagonal transition probability (`eq:rand_trans_prob`, `L2929`)**. -/
theorem efficientMCBChain_apply_swap (hR : IsSliTransversal G Rset) {M M' : RepMCBState hR}
    {C' C : G.cycleSpace} (hC' : C' ∈ Rset \ M.1) (hC : C ∈ polyhedronEqFaces M.1 C')
    (hCne : C ≠ C') (hM' : M'.1 = insert C' (M.1.erase C)) :
    efficientMCBChain hR M M' = (1 / ((Rset.card - G.cyclomaticNumber : ℕ) : ℝ)) *
      ((1 / ((sliClass G C).card : ℝ)) /
        (∑ D ∈ polyhedronEqFaces M.1 C', (1 / ((sliClass G D).card : ℝ)))) := by
  have hne : Rset \ M.1 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨C', hC'⟩
  rw [efficientMCBChain_apply]; simp only [hne, ↓reduceIte]
  exact double_sum_polyhedron_swap_eq M.2.2.1 hC' hC hCne hM' _

/-- **Forward/backward transition probability ratio (`L2924`)**. -/
theorem efficientMCBChain_div_symm (hR : IsSliTransversal G Rset) {M M' : RepMCBState hR}
    {C' C : G.cycleSpace} (hC' : C' ∈ Rset \ M.1) (hC : C ∈ polyhedronEqFaces M.1 C')
    (hCne : C ≠ C') (hM' : M'.1 = insert C' (M.1.erase C)) :
    efficientMCBChain hR M M' / efficientMCBChain hR M' M =
      ((sliClass G C').card : ℝ) / ((sliClass G C).card : ℝ) := by
  have hC'R : C' ∈ Rset := (Finset.mem_sdiff.mp hC').1
  have hCM : C ∈ M.1 := mem_of_mem_polyhedronEqFaces_of_ne M.2.2.1 hC hCne
  obtain ⟨hCsdiff, hC'face, hM_rev, hP_eq⟩ :=
    reverse_polyhedron_swap M.2.2.1 hC' (M.2.1 hCM) hC hCne hM'
  rw [efficientMCBChain_apply_swap hR hC' hC hCne hM',
    efficientMCBChain_apply_swap hR hCsdiff hC'face hCne.symm hM_rev, hP_eq]
  have hcoker_pos : 0 < Rset.card - G.cyclomaticNumber := by
    rw [← card_rset_sdiff_repMCBState M]; exact Finset.card_pos.mpr ⟨C', hC'⟩
  have hc_ne : ((Rset.card - G.cyclomaticNumber : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hcoker_pos).ne'
  have hZ_ne := (sum_inv_sliClass_pos hR M hC'R).ne'
  have hSC_ne : ((sliClass G C).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (sliClass_card_pos
    (mem_relevantCyclesFinset_iff_mem_relevantCycles.mp (hR.1 (M.2.1 hCM))))).ne'
  have hSC'_ne : ((sliClass G C').card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (sliClass_card_pos
    (mem_relevantCyclesFinset_iff_mem_relevantCycles.mp (hR.1 hC'R)))).ne'
  field_simp [hc_ne, hZ_ne, hSC_ne, hSC'_ne]

/-- `efficientMCBChain hR` is a row-stochastic matrix. -/
theorem isStochasticMatrix_efficientMCBChain (hR : IsSliTransversal G Rset) :
    IsStochasticMatrix (efficientMCBChain hR) := by
  rw [isStochasticMatrix_iff]; refine ⟨fun M M' ↦ ?_, fun M ↦ ?_⟩
  · rw [efficientMCBChain_apply]
    split_ifs <;> [norm_num; norm_num;
      refine Finset.sum_nonneg fun C' _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_]
    have hZ_nn : 0 ≤ ∑ D ∈ polyhedronEqFaces M.1 C', (1 / ((sliClass G D).card : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  · simp_rw [efficientMCBChain_apply]
    by_cases hemp : Rset \ M.1 = ∅
    · simp only [hemp, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [hemp, ↓reduceIte]
      have hstep : ∀ C' ∈ Rset \ M.1, ∀ C ∈ polyhedronEqFaces M.1 C',
          ∃ M' : RepMCBState hR, M'.1 = if C = C' then M.1 else insert C' (M.1.erase C) :=
        fun C' hC' C hC ↦ by
          by_cases hCC' : C = C'
          · exact ⟨M, by simp [hCC']⟩
          · exact ⟨⟨insert C' (M.1.erase C), Finset.insert_subset_iff.mpr
              ⟨(Finset.mem_sdiff.mp hC').1, (Finset.erase_subset C M.1).trans M.2.1⟩,
              isMCB_insert_erase_of_mem_polyhedronEqFaces M.2.2 hC hCC'⟩, by simp [hCC']⟩
      rw [sum_state_double_filter_eq (fun _ _ ↦ RepMCBState.ext) (Rset \ M.1)
        (polyhedronEqFaces M.1) (fun C' C ↦ if C = C' then M.1 else insert C' (M.1.erase C)) _
        hstep]
      have hinner : ∀ C' ∈ Rset \ M.1,
          (∑ C ∈ polyhedronEqFaces M.1 C', (1 / ((Rset.card - G.cyclomaticNumber : ℕ) : ℝ)) *
            ((1 / ((sliClass G C).card : ℝ)) /
              (∑ D ∈ polyhedronEqFaces M.1 C', (1 / ((sliClass G D).card : ℝ))))) =
            1 / ((Rset.card - G.cyclomaticNumber : ℕ) : ℝ) := fun C' hC' ↦ by
        rw [← Finset.mul_sum, ← Finset.sum_div,
          div_self (sum_inv_sliClass_pos hR M (Finset.mem_sdiff.mp hC').1).ne', mul_one]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
        card_rset_sdiff_repMCBState M]
      have hcoker_pos : 0 < Rset.card - G.cyclomaticNumber := by
        rw [← card_rset_sdiff_repMCBState M]
        exact (Finset.nonempty_iff_ne_empty.mpr hemp).card_pos
      field_simp [(Nat.cast_pos.mpr hcoker_pos).ne']

private lemma efficientMCBChain_eq_zero_of_no_swap (hR : IsSliTransversal G Rset)
    {M M' : RepMCBState hR} (hne : M' ≠ M)
    (hno : ¬ ∃ C' ∈ Rset \ M.1, ∃ C ∈ polyhedronEqFaces M.1 C',
      C ≠ C' ∧ M'.1 = insert C' (M.1.erase C)) : efficientMCBChain hR M M' = 0 := by
  rw [efficientMCBChain_apply]; simp only [rset_sdiff_ne_empty_of_ne hne, ↓reduceIte]
  exact double_sum_polyhedron_eq_zero_of_no_swap (fun h ↦ hne (RepMCBState.ext h)) hno _
private lemma detailed_balance_of_swap (hR : IsSliTransversal G Rset) {M M' : RepMCBState hR}
    (hex : ∃ C' ∈ Rset \ M.1, ∃ C ∈ polyhedronEqFaces M.1 C',
      C ≠ C' ∧ M'.1 = insert C' (M.1.erase C)) :
    sliProductDist hR M * efficientMCBChain hR M M' =
      sliProductDist hR M' * efficientMCBChain hR M' M := by
  obtain ⟨C', hC', C, hC, hCne, hM'⟩ := hex
  have hC'R : C' ∈ Rset := (Finset.mem_sdiff.mp hC').1
  have hC'not : C' ∉ M.1 := (Finset.mem_sdiff.mp hC').2
  have hCM : C ∈ M.1 := mem_of_mem_polyhedronEqFaces_of_ne M.2.2.1 hC hCne
  obtain ⟨hCsdiff, hC'face, hM_rev, hP_eq⟩ :=
    reverse_polyhedron_swap M.2.2.1 hC' (M.2.1 hCM) hC hCne hM'
  have hwM : sliProductWeight G M.1 =
      ((sliClass G C).card : ℝ) * ∏ x ∈ M.1.erase C, ((sliClass G x).card : ℝ) :=
    (Finset.mul_prod_erase M.1 (fun x ↦ ((sliClass G x).card : ℝ)) hCM).symm
  have hwM' : sliProductWeight G M'.1 =
      ((sliClass G C').card : ℝ) * ∏ x ∈ M.1.erase C, ((sliClass G x).card : ℝ) := by
    rw [sliProductWeight_def, hM',
      Finset.prod_insert (fun h ↦ hC'not (Finset.mem_of_mem_erase h))]
  have hSC_ne : ((sliClass G C).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (sliClass_card_pos
    (mem_relevantCyclesFinset_iff_mem_relevantCycles.mp (hR.1 (M.2.1 hCM))))).ne'
  have hSC'_ne : ((sliClass G C').card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (sliClass_card_pos
    (mem_relevantCyclesFinset_iff_mem_relevantCycles.mp (hR.1 hC'R)))).ne'
  have cancel (a : ℝ) (ha : a ≠ 0) (p n c z : ℝ) :
      a * p / n * (c * (1 / a / z)) = p / n * (c / z) := by
    calc a * p / n * (c * (1 / a / z)) = (a * (1 / a)) * (p / n * (c / z)) := by ring
      _ = p / n * (c / z) := by rw [mul_one_div_cancel ha, one_mul]
  simp only [sliProductDist_apply]
  rw [hwM, hwM', efficientMCBChain_apply_swap hR hC' hC hCne hM',
    efficientMCBChain_apply_swap hR hCsdiff hC'face hCne.symm hM_rev, hP_eq,
    cancel _ hSC_ne, cancel _ hSC'_ne]

/-- **Detailed balance (`eq:rand_det_bal`, `L2920`)**. -/
theorem isReversibleMeasure_efficientMCBChain (hR : IsSliTransversal G Rset) :
    IsReversibleMeasure (efficientMCBChain hR) (sliProductDist hR) := fun M M' ↦ by
  by_cases hEq : M = M'
  · subst hEq; rfl
  · by_cases hex : ∃ C' ∈ Rset \ M.1, ∃ C ∈ polyhedronEqFaces M.1 C',
        C ≠ C' ∧ M'.1 = insert C' (M.1.erase C)
    · exact detailed_balance_of_swap hR hex
    · by_cases hex' : ∃ C' ∈ Rset \ M'.1, ∃ C ∈ polyhedronEqFaces M'.1 C',
          C ≠ C' ∧ M.1 = insert C' (M'.1.erase C)
      · exact (detailed_balance_of_swap hR hex').symm
      · rw [efficientMCBChain_eq_zero_of_no_swap hR (Ne.symm hEq) hex,
          efficientMCBChain_eq_zero_of_no_swap hR hEq hex', mul_zero, mul_zero]
/-- `sliProductDist hR` is a stationary distribution of `efficientMCBChain hR`. -/
theorem isStationaryMeasure_efficientMCBChain (hR : IsSliTransversal G Rset) :
    IsStationaryMeasure (efficientMCBChain hR) (sliProductDist hR) :=
  (isReversibleMeasure_efficientMCBChain hR).isStationaryMeasure
    (isStochasticMatrix_efficientMCBChain hR)

/-- Every state of `efficientMCBChain hR` has strictly positive holding probability. -/
theorem efficientMCBChain_diag_pos (hR : IsSliTransversal G Rset) (M : RepMCBState hR) :
    0 < efficientMCBChain hR M M := by
  rw [efficientMCBChain_apply]
  by_cases hemp : Rset \ M.1 = ∅
  · simp only [hemp, ↓reduceIte, zero_lt_one]
  · simp only [hemp, ↓reduceIte]
    obtain ⟨C'₀, hC'₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hC'₀R : C'₀ ∈ Rset := (Finset.mem_sdiff.mp hC'₀).1
    refine Finset.sum_pos' (fun C' _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      have hZ_nn : 0 ≤ ∑ D ∈ polyhedronEqFaces M.1 C', (1 / ((sliClass G D).card : ℝ)) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      positivity) ⟨C'₀, hC'₀, Finset.sum_pos' (fun _ _ ↦ by
        have hZ_nn : 0 ≤ ∑ D ∈ polyhedronEqFaces M.1 C'₀, (1 / ((sliClass G D).card : ℝ)) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        positivity) ⟨C'₀, Finset.mem_filter.mpr ⟨mem_polyhedronEqFaces_self M.1 C'₀, by simp⟩, ?_⟩⟩
    have hcoker_pos : 0 < Rset.card - G.cyclomaticNumber := by
      rw [← card_rset_sdiff_repMCBState M]; exact Finset.card_pos.mpr ⟨C'₀, hC'₀⟩
    have hSC'₀ : 0 < (sliClass G C'₀).card := sliClass_card_pos
      (mem_relevantCyclesFinset_iff_mem_relevantCycles.mp (hR.1 hC'₀R))
    have hZ_pos := sum_inv_sliClass_pos hR M hC'₀R; positivity

/-- `efficientMCBChain hR` is aperiodic. -/
theorem isAperiodic_efficientMCBChain (hR : IsSliTransversal G Rset) :
    (efficientMCBChain hR).IsAperiodic :=
  isAperiodic_of_diag_pos (isStochasticMatrix_efficientMCBChain hR).nonneg
    (efficientMCBChain_diag_pos hR)
/-- `efficientMCBChain hR` is irreducible on `RepMCBState hR`. -/
theorem isIrreducible_efficientMCBChain (hR : IsSliTransversal G Rset) :
    (efficientMCBChain hR).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_forall_hasAccess (isStochasticMatrix_efficientMCBChain hR).nonneg]
  intro M₁ M₂
  refine hasAccess_of_mcb_step (fun _ _ ↦ RepMCBState.ext) (fun M ↦ M.2.2) (efficientMCBChain hR)
    (isStochasticMatrix_efficientMCBChain hR).nonneg (efficientMCBChain_diag_pos hR) ?_
    (M₂.1 \ M₁.1).card M₁ M₂ le_rfl
  intro s₁ s₂ C₁ C₂ hC₁sdiff hC₂sdiff hMCB'
  have hC₁M₁ : C₁ ∈ s₁.1 := (Finset.mem_sdiff.mp hC₁sdiff).1
  have hC₂notM₁ : C₂ ∉ s₁.1 := (Finset.mem_sdiff.mp hC₂sdiff).2
  have hC₂R : C₂ ∈ Rset := s₂.2.1 (Finset.mem_sdiff.mp hC₂sdiff).1
  have hsubR : insert C₂ (s₁.1.erase C₁) ⊆ Rset :=
    Finset.insert_subset_iff.mpr ⟨hC₂R, (Finset.erase_subset C₁ s₁.1).trans s₁.2.1⟩
  have hC₂sdiffR : C₂ ∈ Rset \ s₁.1 := Finset.mem_sdiff.mpr ⟨hC₂R, hC₂notM₁⟩
  have hC₁face := mem_polyhedronEqFaces_of_isMCB_insert_erase s₁.2.2 hC₁M₁ hMCB'
  have hC₁ne : C₁ ≠ C₂ := fun h ↦ hC₂notM₁ (h ▸ hC₁M₁)
  let s₁' : RepMCBState hR := ⟨insert C₂ (s₁.1.erase C₁), hsubR, hMCB'⟩
  have hpos : 0 < efficientMCBChain hR s₁ s₁' := by
    rw [efficientMCBChain_apply_swap hR hC₂sdiffR hC₁face hC₁ne rfl]
    have hcoker_pos : 0 < Rset.card - G.cyclomaticNumber := by
      rw [← card_rset_sdiff_repMCBState s₁]; exact Finset.card_pos.mpr ⟨C₂, hC₂sdiffR⟩
    have hSC₁ : 0 < (sliClass G C₁).card := sliClass_card_pos
      (mem_relevantCyclesFinset_iff_mem_relevantCycles.mp (hR.1 (s₁.2.1 hC₁M₁)))
    have hZ_pos := sum_inv_sliClass_pos hR s₁ hC₂R; positivity
  exact ⟨s₁', rfl, hpos⟩
/-- **Ergodicity of the efficient `sli`-transversal MCB Markov chain (Section 5.1.2)**. -/
theorem isPrimitive_efficientMCBChain (hR : IsSliTransversal G Rset) :
    (efficientMCBChain hR).IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic (efficientMCBChain hR)).mpr
    ⟨isIrreducible_efficientMCBChain hR, isAperiodic_efficientMCBChain hR⟩
/-- `sliProductDist hR` is the unique stationary probability distribution of
`efficientMCBChain hR`. -/
theorem eq_sliProductDist_of_isStationaryMeasure (hR : IsSliTransversal G Rset)
    {π : RepMCBState hR → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure (efficientMCBChain hR) π) : π = sliProductDist hR :=
  eq_of_isStationaryMeasure_of_isPrimitive (isStochasticMatrix_efficientMCBChain hR)
    (isPrimitive_efficientMCBChain hR) hπ_prob hπ_stat
    (isProbDist_sliProductDist hR) (isStationaryMeasure_efficientMCBChain hR)
/-- **Total-variation convergence of `efficientMCBChain hR` to `sliProductDist hR`**. -/
theorem tendsto_maxTvDist_efficientMCBChain (hR : IsSliTransversal G Rset) :
    Tendsto ((efficientMCBChain hR).maxTvDist (sliProductDist hR)) atTop (𝓝 0) :=
  (isPrimitive_efficientMCBChain hR).tendsto_maxTvDist (isStochasticMatrix_efficientMCBChain hR)
    (isStationaryMeasure_efficientMCBChain hR) (isProbDist_sliProductDist hR)

/-- Stage-2 independent `sli`-class uniform resampling kernel (`alg:rand_MCB` lines 16–18). -/
@[expose] noncomputable def sliResampleKernel (hR : IsSliTransversal G Rset)
    (M_rep : RepMCBState hR) (M : MCBState G) : ℝ :=
  if mcbToRepMCB hR M = M_rep then 1 / sliProductWeight G M_rep.1 else 0
lemma sliResampleKernel_def (hR : IsSliTransversal G Rset) : sliResampleKernel hR = fun M_rep M ↦
    if mcbToRepMCB hR M = M_rep then 1 / sliProductWeight G M_rep.1 else 0 := rfl
@[simp] lemma sliResampleKernel_apply (hR : IsSliTransversal G Rset)
    (M_rep : RepMCBState hR) (M : MCBState G) :
    sliResampleKernel hR M_rep M =
      if mcbToRepMCB hR M = M_rep then 1 / sliProductWeight G M_rep.1 else 0 := rfl
/-- Each row of `sliResampleKernel hR` is a probability distribution on `MCBState G`. -/
theorem isProbDist_sliResampleKernel (hR : IsSliTransversal G Rset) (M_rep : RepMCBState hR) :
    IsProbDist (sliResampleKernel hR M_rep) := by
  have hw_pos : 0 < sliProductWeight G M_rep.1 := sliProductWeight_pos_of_isMCB M_rep.2.2
  rw [isProbDist_iff]
  refine ⟨fun M ↦ by rw [sliResampleKernel_apply]; split_ifs <;> [positivity; norm_num], ?_⟩
  simp_rw [sliResampleKernel_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card_fiber_mcbToRepMCB hR M_rep, Nat.cast_prod, ← sliProductWeight_def]
  field_simp [hw_pos.ne']
/-- `sliResampleKernel hR` is a rectangular row-stochastic Markov kernel. -/
theorem isStochasticMatrix_sliResampleKernel (hR : IsSliTransversal G Rset) :
    IsStochasticMatrix (sliResampleKernel hR) :=
  (isStochasticMatrix_iff _).mpr ⟨fun M_rep M ↦ (isProbDist_sliResampleKernel hR M_rep).nonneg M,
    fun M_rep ↦ (isProbDist_sliResampleKernel hR M_rep).sum_eq_one⟩
private lemma sum_mul_sliResampleKernel (hR : IsSliTransversal G Rset)
    (μ : RepMCBState hR → ℝ) (M : MCBState G) :
    (∑ M_rep : RepMCBState hR, μ M_rep * sliResampleKernel hR M_rep M) =
      μ (mcbToRepMCB hR M) * (1 / sliProductWeight G (mcbToRepMCB hR M).1) := by
  rw [Finset.sum_eq_single (mcbToRepMCB hR M)]
  · simp [sliResampleKernel_apply]
  · intro _ _ hne; simp [sliResampleKernel_apply, Ne.symm hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot
/-- **Exact uniformity at stationarity (`alg:rand_MCB`, `L2909–2915`, `L2958`)**. -/
theorem marginal_sliProductDist_eq_uniform (hR : IsSliTransversal G Rset) (M : MCBState G) :
    (∑ M_rep : RepMCBState hR, sliProductDist hR M_rep * sliResampleKernel hR M_rep M) =
      uniformMCBDist G M := by
  rw [sum_mul_sliResampleKernel, sliProductDist_apply, uniformMCBDist_apply]
  have hw_ne := (sliProductWeight_pos_of_isMCB (mcbToRepMCB hR M).2.2).ne'
  have hc_ne : (Fintype.card (MCBState G) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_mcbState_pos G)).ne'
  field_simp [hw_ne, hc_ne]

/-- Total-variation isometry of `sliResampleKernel hR`. -/
theorem tvDistVec_sliResampleKernel_eq (hR : IsSliTransversal G Rset) (μ : RepMCBState hR → ℝ) :
    tvDistVec (fun M ↦ ∑ M_rep : RepMCBState hR, μ M_rep * sliResampleKernel hR M_rep M)
      (uniformMCBDist G) = tvDistVec μ (sliProductDist hR) := by
  have hpoint : ∀ M : MCBState G,
      |(∑ M_rep : RepMCBState hR, μ M_rep * sliResampleKernel hR M_rep M) - uniformMCBDist G M| =
        |μ (mcbToRepMCB hR M) - sliProductDist hR (mcbToRepMCB hR M)| *
          (1 / sliProductWeight G (mcbToRepMCB hR M).1) := fun M ↦ by
    have hinv_nn : 0 ≤ 1 / sliProductWeight G (mcbToRepMCB hR M).1 :=
      one_div_nonneg.mpr (sliProductWeight_pos_of_isMCB (mcbToRepMCB hR M).2.2).le
    rw [← marginal_sliProductDist_eq_uniform hR M, sum_mul_sliResampleKernel,
      sum_mul_sliResampleKernel, ← sub_mul, abs_mul, abs_of_nonneg hinv_nn]
  rw [tvDistVec_apply, tvDistVec_apply]; congr 1; simp_rw [hpoint]
  rw [← Finset.sum_fiberwise_of_maps_to (g := mcbToRepMCB hR) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun M_rep _ ↦ ?_
  have hcongr : (∑ x ∈ Finset.univ.filter (fun x : MCBState G ↦ mcbToRepMCB hR x = M_rep),
      |μ (mcbToRepMCB hR x) - sliProductDist hR (mcbToRepMCB hR x)| *
        (1 / sliProductWeight G (mcbToRepMCB hR x).1)) =
      ∑ _x ∈ Finset.univ.filter (fun x : MCBState G ↦ mcbToRepMCB hR x = M_rep),
        |μ M_rep - sliProductDist hR M_rep| * (1 / sliProductWeight G M_rep.1) :=
    Finset.sum_congr rfl fun _ hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_fiber_mcbToRepMCB hR M_rep, Nat.cast_prod,
    ← sliProductWeight_def]
  field_simp [(sliProductWeight_pos_of_isMCB M_rep.2.2).ne']

/-- **Two-stage uniform MCB sampling theorem (`alg:rand_MCB`, Section 5.1.2)**. -/
theorem tendsto_twoStage_tvDistVec_uniform (hR : IsSliTransversal G Rset)
    {ν : RepMCBState hR → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun t : ℕ ↦ tvDistVec (fun M : MCBState G ↦ ∑ M_rep : RepMCBState hR,
        (ν ᵥ* (efficientMCBChain hR) ^ t) M_rep * sliResampleKernel hR M_rep M)
      (uniformMCBDist G)) atTop (𝓝 0) := by
  simp_rw [tvDistVec_sliResampleKernel_eq hR]
  exact squeeze_zero (fun _ ↦ tvDistVec_nonneg _ _)
    (fun t ↦ Matrix.tvDistVec_vecMul_pow_le_maxTvDist
      (efficientMCBChain hR) (sliProductDist hR) t hν)
    (tendsto_maxTvDist_efficientMCBChain hR)

end EfficientSliRepChain

end Papers.arxiv_2511_09732
