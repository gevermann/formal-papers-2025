module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav De, "On Robust Popular Matchings
   with Tie-Bounded Preferences and Stable Matchings with Two-Sided Ties", arXiv:2510.25209,
   https://arxiv.org/abs/2510.25209. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25209.Defs

import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.DeferredAcceptance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 8: Stable Matchings with Two-Sided Ties and Approximate Popularity

This module formalizes Section 8 (`sec:stable-mat-2-sided-tie`, `main.tex:542-740`) of Koustav De
(`arXiv:2510.25209`):

## Verified Positive Results

- **Step 1 Extended Graph Construction & Step 3 Restriction (`main.tex:558-580`)**:
  `IsTieBreakingA`, `extendedInstance`, `restrictExtendedMatching`.
- **Theorem `thm:ret-algo-stbl-mat-2-tie` (`main.tex:595-614`)**: `extended_stable_restrict_stable`
  proves that stripping dummy edges from any stable matching `M₀` of the extended graph `G₀` yields
  a stable matching `M` of the original two-sided weak-preference instance `I`.
- **Existence of stable matchings**: `exists_isStable_weak` derives existence of a stable matching
  for every finite two-sided weak-preference instance via
  `Cslib.Algorithms.Lean.StableMatching.IncompleteInstance.exists_isStable`.
- **Edge Vote Labels (`main.tex:618-625`) & Lemma (`main.tex:627-629`)**: `weakEdgeVoteA`,
  `weakEdgeVoteB`, and `no_pos_pos_edge_of_stable` (no non-matching edge is labeled `(+1, +1)` for
  a stable matching).

## Refutation of the Unpopularity-Factor Bound (`main.tex:695-697`)

Theorem (`main.tex:695`) claims that Algorithm 3 (`algo:stbl-mat-2-tie`) returns a stable matching
`M` with unpopularity factor `u(M) ≤ k` whenever all ties have length `≤ k`. This claim is
irreparably false even when `k = 2` and all jobs `B` have strictly ordered preferences:

- `algo3_unpopularity_infinite_counterexample`: on `K_{2,2}` with `k = 2` and strict job
  preferences, a valid Step-1 tie-breaking yields a proposer-optimal stable matching `M₀` of `G₀`
  whose restriction `M` has `u(M) = ⊤` (`φ(N, M) = 2`, `φ(M, N) = 0`).
- `algo3_unpopularity_unbounded`: for every `m ≥ 3`, an `m × m` instance with `k = 2` and strict
  job preferences together with a valid Step-1 tie-breaking whose extended graph `G₀` has a
  **unique** stable matching `M₀` — so every sound Step-2 stable-matching subroutine must output
  the same matching `M` — yet `(m : ENNReal) ≤ u(M)`.
- `algo3_unpopularity_gt_k_unique_counterexample`: the `m = 3, k = 2` specialization certifying
  `¬ I.unpopularityFactor M ≤ 2`.

## Main definitions

- `IsTieBreakingA`, `extendedInstance`, `restrictExtendedMatching`
- `weakEdgeVoteA`, `weakEdgeVoteB`

## Main results

- `extended_stable_restrict_stable` (`thm:ret-algo-stbl-mat-2-tie`, `main.tex:595`)
- `exists_isStable_weak`
- `no_pos_pos_edge_of_stable` (Lemma `main.tex:627`)
- `algo3_unpopularity_infinite_counterexample`, `algo3_unpopularity_unbounded`,
  `algo3_unpopularity_gt_k_unique_counterexample` (refutations of Theorem `main.tex:695`)
- `twoSidedTies_standing_nonvacuity`
-/

public section

namespace Papers.arxiv_2510_25209

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.StableMatching

namespace TwoSidedWeakInstance

variable {A B : Type*}

/-! ### 1. Step 1 Extended Graph Construction & Theorem `thm:ret-algo-stbl-mat-2-tie` -/

/-- A function `breakA : A → B → ℕ` is a valid Step-1 tie-breaking (`main.tex:562-566`) of
`I : TwoSidedWeakInstance A B` if it strictly orders each applicant's neighbors while respecting
all strict preferences of `I`. -/
def IsTieBreakingA (I : TwoSidedWeakInstance A B) (breakA : A → B → ℕ) : Prop :=
  ∀ a b₁ b₂, I.adj (a, b₁) = true → I.adj (a, b₂) = true →
    (I.rankA a b₁ < I.rankA a b₂ → breakA a b₁ < breakA a b₂) ∧
    (breakA a b₁ = breakA a b₂ → b₁ = b₂)

/-- Characterization of `IsTieBreakingA`. -/
theorem isTieBreakingA_iff {I : TwoSidedWeakInstance A B} {breakA : A → B → ℕ} :
    I.IsTieBreakingA breakA ↔
      ∀ a b₁ b₂, I.adj (a, b₁) = true → I.adj (a, b₂) = true →
        (I.rankA a b₁ < I.rankA a b₂ → breakA a b₁ < breakA a b₂) ∧
        (breakA a b₁ = breakA a b₂ → b₁ = b₂) :=
  Iff.rfl

/-- Step-1 extended graph `G₀ = (A₀ ∪ B₀, E₀)` (`main.tex:558-567`), with `A₀ = A ⊕ B` (real agents
and dummy agents `d'(b)`), `B₀ = B ⊕ A` (real jobs and dummy jobs `d(a)`), tie-breaking `breakA`
on `A`, and dummy vertices ranked strictly last by their real counterparts. -/
def extendedInstance [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (I : TwoSidedWeakInstance A B) (breakA : A → B → ℕ) :
    TwoSidedWeakInstance (A ⊕ B) (B ⊕ A) :=
  let maxA : ℕ := (Finset.univ.sum fun a : A => Finset.univ.sum fun b : B => breakA a b) + 1
  let maxB : ℕ := (Finset.univ.sum fun b : B => Finset.univ.sum fun a : A => I.rankB b a) + 1
  { adj := fun e =>
      match e.1, e.2 with
      | Sum.inl a, Sum.inl b => I.adj (a, b)
      | Sum.inl a, Sum.inr a' => decide (a = a')
      | Sum.inr b', Sum.inl b => decide (b' = b)
      | Sum.inr _, Sum.inr _ => false
    rankA := fun u v =>
      match u, v with
      | Sum.inl a, Sum.inl b => breakA a b
      | Sum.inl _, Sum.inr _ => maxA
      | Sum.inr _, _ => 0
    rankB := fun v u =>
      match v, u with
      | Sum.inl b, Sum.inl a => I.rankB b a
      | Sum.inl _, Sum.inr _ => maxB
      | Sum.inr _, _ => 0 }

/-- Step-3 restriction (`main.tex:578`): strip all edges incident to dummy vertices from a matching
`M₀` of `G₀`. -/
def restrictExtendedMatching [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M₀ : Finset ((A ⊕ B) × (B ⊕ A))) : Finset (A × B) :=
  (Finset.univ.product Finset.univ).filter fun e : A × B => (Sum.inl e.1, Sum.inl e.2) ∈ M₀

/-- Membership characterization of `restrictExtendedMatching`. -/
theorem mem_restrictExtendedMatching [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {M₀ : Finset ((A ⊕ B) × (B ⊕ A))} {a : A} {b : B} :
    (a, b) ∈ restrictExtendedMatching M₀ ↔ (Sum.inl a, Sum.inl b) ∈ M₀ := by
  simp [restrictExtendedMatching]

/-- **Theorem `thm:ret-algo-stbl-mat-2-tie` (`main.tex:595-614`)**:
for any two-sided weak-preference instance `I`, any valid Step-1 tie-breaking `breakA`, and any
stable matching `M₀` of the extended graph `extendedInstance I breakA`, the Step-3 restricted
matching `restrictExtendedMatching M₀` is stable in `I`. -/
theorem extended_stable_restrict_stable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {I : TwoSidedWeakInstance A B} {breakA : A → B → ℕ}
    (hbrk : I.IsTieBreakingA breakA) {M₀ : Finset ((A ⊕ B) × (B ⊕ A))}
    (hstab₀ : (I.extendedInstance breakA).IsStable M₀) :
    I.IsStable (restrictExtendedMatching M₀) := by
  obtain ⟨hM₀, hnoBlock₀⟩ := (I.extendedInstance breakA).isStable_iff.mp hstab₀
  let M := restrictExtendedMatching M₀
  have hM : IsMatching I.adj M := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      exact hM₀.1 (Sum.inl e.1, Sum.inl e.2) (mem_restrictExtendedMatching.mp he)
    · intro u v₁ v₂ h1 h2
      exact Sum.inl.inj (hM₀.2.1 (Sum.inl u) (Sum.inl v₁) (Sum.inl v₂)
        (mem_restrictExtendedMatching.mp h1) (mem_restrictExtendedMatching.mp h2))
    · intro u₁ u₂ v h1 h2
      exact Sum.inl.inj (hM₀.2.2 (Sum.inl u₁) (Sum.inl u₂) (Sum.inl v)
        (mem_restrictExtendedMatching.mp h1) (mem_restrictExtendedMatching.mp h2))
  rw [I.isStable_iff]
  refine ⟨hM, fun a b hblk => ?_⟩
  obtain ⟨habAdj, habNot, hPrefA, hPrefB⟩ := I.blocks_iff.mp hblk
  refine hnoBlock₀ (Sum.inl a) (Sum.inl b) ?_
  rw [(I.extendedInstance breakA).blocks_iff]
  refine ⟨habAdj, fun h => habNot (mem_restrictExtendedMatching.mpr h), ?_, ?_⟩
  · intro v hvMem
    have hvAdj := hM₀.1 (Sum.inl a, v) hvMem
    cases v with
    | inl b' =>
      exact (hbrk a b b' habAdj hvAdj).1 (hPrefA b' (mem_restrictExtendedMatching.mpr hvMem))
    | inr a' =>
      dsimp only [extendedInstance]
      have h1 : breakA a b ≤ Finset.univ.sum fun b' : B => breakA a b' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      have h2 : (Finset.univ.sum fun b' : B => breakA a b') ≤
          Finset.univ.sum fun x : A => Finset.univ.sum fun b' : B => breakA x b' :=
        Finset.single_le_sum (f := fun x : A => Finset.univ.sum fun b' : B => breakA x b')
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      omega
  · intro u huMem
    cases u with
    | inl a' =>
      exact hPrefB a' (mem_restrictExtendedMatching.mpr huMem)
    | inr b' =>
      dsimp only [extendedInstance]
      have h1 : I.rankB b a ≤ Finset.univ.sum fun a' : A => I.rankB b a' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      have h2 : (Finset.univ.sum fun a' : A => I.rankB b a') ≤
          Finset.univ.sum fun y : B => Finset.univ.sum fun a' : A => I.rankB y a' :=
        Finset.single_le_sum (f := fun y : B => Finset.univ.sum fun a' : A => I.rankB y a')
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      omega

private lemma mergeSort_idxOf_lt {α : Type*} [DecidableEq α] (L : List α) (key : α → ℕ)
    (x y : α) (hx : x ∈ L) (hy : y ∈ L) (hlt : key x < key y) :
    (L.mergeSort fun u v => decide (key u ≤ key v)).idxOf x <
      (L.mergeSort fun u v => decide (key u ≤ key v)).idxOf y := by
  let S := L.mergeSort fun u v => decide (key u ≤ key v)
  change S.idxOf x < S.idxOf y
  have hperm : S.Perm L := List.mergeSort_perm L _
  have hpair : S.Pairwise (fun u v => decide (key u ≤ key v) = true) :=
    List.pairwise_mergeSort (le := fun u v => decide (key u ≤ key v))
      (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b => (Bool.or_eq_true _ _).mpr
        ((le_total (key a) (key b)).imp decide_eq_true decide_eq_true)) L
  have hxS : x ∈ S := hperm.mem_iff.mpr hx
  have hyS : y ∈ S := hperm.mem_iff.mpr hy
  have hix : S.idxOf x < S.length := List.idxOf_lt_length_of_mem hxS
  have hiy : S.idxOf y < S.length := List.idxOf_lt_length_of_mem hyS
  by_contra hge
  have hle : S.idxOf y ≤ S.idxOf x := by omega
  rcases eq_or_lt_of_le hle with heq | hltIdx
  · have hgx : S[S.idxOf x]'hix = x := List.getElem_idxOf hix
    have hgy : S[S.idxOf y]'hiy = y := List.getElem_idxOf hiy
    have hxy : x = y := by rw [← hgx, ← hgy]; congr 1; exact heq.symm
    subst hxy; omega
  · have hrel := List.pairwise_iff_getElem.mp hpair (S.idxOf y) (S.idxOf x) hiy hix hltIdx
    rw [List.getElem_idxOf hiy, List.getElem_idxOf hix, decide_eq_true_eq] at hrel
    omega

/-- Existence of a stable matching for every finite two-sided weak-preference instance, derived by
breaking ties strictly and invoking
`Cslib.Algorithms.Lean.StableMatching.IncompleteInstance.exists_isStable`. -/
theorem exists_isStable_weak [Finite A] [Finite B] (I : TwoSidedWeakInstance A B) :
    ∃ M, I.IsStable M := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let eB : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let m := Fintype.card A
  let n := Fintype.card B
  let keyA (p : Fin m) (r : Fin n) : ℕ := I.rankA (eA.symm p) (eB.symm r) * (n + 1) + r.val
  let keyB (r : Fin n) (p : Fin m) : ℕ := I.rankB (eB.symm r) (eA.symm p) * (m + 1) + p.val
  let propL (p : Fin m) : List (Fin n) :=
    ((List.finRange n).filter fun r => I.adj (eA.symm p, eB.symm r)).mergeSort
      (fun r₁ r₂ => decide (keyA p r₁ ≤ keyA p r₂))
  let recvL (r : Fin n) : List (Fin m) :=
    ((List.finRange m).filter fun p => I.adj (eA.symm p, eB.symm r)).mergeSort
      (fun p₁ p₂ => decide (keyB r p₁ ≤ keyB r p₂))
  let inst : IncompleteInstance m n := ⟨propL, recvL⟩
  obtain ⟨μ, hμStab⟩ := inst.exists_isStable
  let M : Finset (A × B) :=
    (Finset.univ.product Finset.univ).filter fun e : A × B => μ (eA e.1) = some (eB e.2)
  have hmemProp : ∀ p r, r ∈ propL p ↔ I.adj (eA.symm p, eB.symm r) = true := by
    intro p r
    simp [propL, List.mem_mergeSort]
  have hmemRecv : ∀ r p, p ∈ recvL r ↔ I.adj (eA.symm p, eB.symm r) = true := by
    intro r p
    simp [recvL, List.mem_mergeSort]
  have hM : IsMatching I.adj M := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      have hμe : μ (eA e.1) = some (eB e.2) := (Finset.mem_filter.mp he).2
      have hir := hμStab.1 (eA e.1) (eB e.2) hμe
      simpa [inst, hmemProp] using hir.1
    · intro u v₁ v₂ h1 h2
      have h := ((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2
      exact eB.injective (Option.some.inj h)
    · intro u₁ u₂ v h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      have hs1 : μ.symm (eB v) = some (eA u₁) := μ.eq_some_iff.mpr h1'
      have hs2 : μ.symm (eB v) = some (eA u₂) := μ.eq_some_iff.mpr h2'
      exact eA.injective (Option.some.inj (hs1.symm.trans hs2))
  refine ⟨M, I.isStable_iff.mpr ⟨hM, fun a b hblk => ?_⟩⟩
  obtain ⟨habAdj, _, hPrefA, hPrefB⟩ := I.blocks_iff.mp hblk
  let p := eA a
  let r := eB b
  have hpMem : r ∈ inst.propPref p := by simpa [inst, hmemProp, p, r] using habAdj
  have hrMem : p ∈ inst.recvPref r := by simpa [inst, hmemRecv, p, r] using habAdj
  refine hμStab.2 p r ⟨?_, ?_⟩
  · cases hμp : μ p with
    | none =>
      simp only [IncompleteInstance.propRank]
      exact List.idxOf_lt_length_of_mem hpMem
    | some r' =>
      have hmem : (a, eB.symm r') ∈ M := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by simpa [p] using hμp⟩
      have hlt : I.rankA a b < I.rankA a (eB.symm r') := hPrefA (eB.symm r') hmem
      have hr'Mem : r' ∈ inst.propPref p := (hμStab.1 p r' hμp).1
      have hkeyLt : keyA p r < keyA p r' := by
        dsimp only [keyA, p, r]; simp only [Equiv.symm_apply_apply]
        have := r.isLt; have := r'.isLt; nlinarith
      have hrL : r ∈ (List.finRange n).filter fun x => I.adj (eA.symm p, eB.symm x) :=
        List.mem_mergeSort.mp hpMem
      have hr'L : r' ∈ (List.finRange n).filter fun x => I.adj (eA.symm p, eB.symm x) :=
        List.mem_mergeSort.mp hr'Mem
      simp only [IncompleteInstance.propRank, inst, propL]
      exact mergeSort_idxOf_lt _ (keyA p) r r' hrL hr'L hkeyLt
  · cases hμr : μ.symm r with
    | none =>
      simp only [IncompleteInstance.recvRank]
      exact List.idxOf_lt_length_of_mem hrMem
    | some p' =>
      have hμp' : μ p' = some r := μ.eq_some_iff.mp hμr
      have hmem : (eA.symm p', b) ∈ M := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by simpa [r] using hμp'⟩
      have hlt : I.rankB b a < I.rankB b (eA.symm p') := hPrefB (eA.symm p') hmem
      have hp'Mem : p' ∈ inst.recvPref r := (hμStab.1 p' r hμp').2
      have hkeyLt : keyB r p < keyB r p' := by
        dsimp only [keyB, p, r]; simp only [Equiv.symm_apply_apply]
        have := p.isLt; have := p'.isLt; nlinarith
      have hpL : p ∈ (List.finRange m).filter fun x => I.adj (eA.symm x, eB.symm r) :=
        List.mem_mergeSort.mp hrMem
      have hp'L : p' ∈ (List.finRange m).filter fun x => I.adj (eA.symm x, eB.symm r) :=
        List.mem_mergeSort.mp hp'Mem
      simp only [IncompleteInstance.recvRank, inst, recvL]
      exact mergeSort_idxOf_lt _ (keyB r) p p' hpL hp'L hkeyLt

/-! ### 2. Edge Vote Labels & No-(+1, +1) Lemma (`main.tex:618-633`) -/

/-- Agent `a`'s vote `vote_a(b, M)` for edge `(a, b)` relative to matching `M` (`main.tex:621`):
`+1` if `a` prefers `b` to `M(a)` (or is unmatched), `-1` if `a` prefers `M(a)` to `b`, `0` if
indifferent. -/
noncomputable def weakEdgeVoteA (I : TwoSidedWeakInstance A B) (M : Finset (A × B))
    (a : A) (b : B) : ℤ :=
  match partnerA M a with
  | none => 1
  | some b₀ =>
    if I.rankA a b < I.rankA a b₀ then 1
    else if I.rankA a b₀ < I.rankA a b then -1
    else 0

/-- Job `b`'s vote `vote_b(a, M)` for edge `(a, b)` relative to matching `M` (`main.tex:622`). -/
noncomputable def weakEdgeVoteB (I : TwoSidedWeakInstance A B) (M : Finset (A × B))
    (a : A) (b : B) : ℤ :=
  match partnerB M b with
  | none => 1
  | some a₀ =>
    if I.rankB b a < I.rankB b a₀ then 1
    else if I.rankB b a₀ < I.rankB b a then -1
    else 0

/-- **Lemma (`main.tex:627-629`)**: for any stable matching `M` of `I`, no edge `(a, b) ∈ E \ M`
has label `(+1, +1)`. -/
theorem no_pos_pos_edge_of_stable {I : TwoSidedWeakInstance A B} {M : Finset (A × B)}
    (hstab : I.IsStable M) {a : A} {b : B} (hadj : I.adj (a, b) = true) :
    ¬ (I.weakEdgeVoteA M a b = 1 ∧ I.weakEdgeVoteB M a b = 1) := by
  rintro ⟨hvA, hvB⟩
  obtain ⟨hM, hnoBlk⟩ := I.isStable_iff.mp hstab
  have habNot : (a, b) ∉ M := by
    intro hab
    have hMa : partnerA M a = some b := (partnerA_eq_some_iff hM).mpr hab
    simp [weakEdgeVoteA, hMa] at hvA
  refine hnoBlk a b (I.blocks_iff.mpr ⟨hadj, habNot, ?_, ?_⟩)
  · intro b₀ hb₀
    have hMa : partnerA M a = some b₀ := (partnerA_eq_some_iff hM).mpr hb₀
    simp only [weakEdgeVoteA, hMa] at hvA
    by_contra hnot
    simp only [hnot, ite_false] at hvA
    split_ifs at hvA; omega
  · intro a₀ ha₀
    have hMb : partnerB M b = some a₀ := (partnerB_eq_some_iff hM).mpr ha₀
    simp only [weakEdgeVoteB, hMb] at hvB
    by_contra hnot
    simp only [hnot, ite_false] at hvB
    split_ifs at hvB; omega

/-! ### 3. Case-2 Refutations of Theorem `main.tex:695` (`u(M) ≤ k` for Algorithm 3) -/

/-- **Counterexample 1 to Theorem `main.tex:695` (infinite unpopularity factor for `k = 2`)**:
on `K_{2,2}` where both applicants tie `{0, 1}` (tie length `2 ≤ 2`) and jobs have strict
preferences `b₀ : a₁ ≻ a₀`, `b₁ : a₀ ≻ a₁`, the Step-1 tie-breaking `a₀ : b₀ ≻ b₁`,
`a₁ : b₁ ≻ b₀` admits the proposer-optimal stable matching `M₀ = {(inl 0, inl 0), (inl 1, inl 1)}`
of `G₀`, whose Step-3 restriction `M = {(0, 0), (1, 1)}` is stable in `I` yet has
`u(M) = ⊤` (since `N = {(0, 1), (1, 0)}` achieves `φ(N, M) = 2` and `φ(M, N) = 0`). -/
theorem algo3_unpopularity_infinite_counterexample :
    ∃ (I : TwoSidedWeakInstance (Fin 2) (Fin 2)) (breakA : Fin 2 → Fin 2 → ℕ)
      (M₀ : Finset ((Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2))),
      I.HasTieBound 2 ∧
      I.IsTieBreakingA breakA ∧
      (I.extendedInstance breakA).IsStable M₀ ∧
      let M := restrictExtendedMatching M₀
      I.IsStable M ∧
      I.unpopularityFactor M = ⊤ ∧
      ¬ I.unpopularityFactor M ≤ 2 := by
  let I : TwoSidedWeakInstance (Fin 2) (Fin 2) :=
    { adj := fun _ => true
      rankA := fun _ _ => 0
      rankB := fun b a => if a.val = b.val then 1 else 0 }
  let breakA : Fin 2 → Fin 2 → ℕ := fun a b => if a.val = b.val then 0 else 1
  let M₀ : Finset ((Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) :=
    {(Sum.inl 0, Sum.inl 0), (Sum.inl 1, Sum.inl 1)}
  have htie : I.HasTieBound 2 := by
    rw [I.hasTieBound_iff]
    refine ⟨fun a r => ?_, fun b r => ?_⟩
    · have hle : (Finset.univ.filter fun x : Fin 2 => I.adj (a, x) = true ∧ I.rankA a x = r).card ≤
          Fintype.card (Fin 2) := Finset.card_le_univ _
      simpa using hle
    · have hle : (Finset.univ.filter fun x : Fin 2 => I.adj (x, b) = true ∧ I.rankB b x = r).card ≤
          Fintype.card (Fin 2) := Finset.card_le_univ _
      simpa using hle
  have hbrk : I.IsTieBreakingA breakA := by
    rw [I.isTieBreakingA_iff]
    intro a b₁ b₂ _ _
    fin_cases a <;> fin_cases b₁ <;> fin_cases b₂ <;> simp [I, breakA]
  have hM₀ : IsMatching (I.extendedInstance breakA).adj M₀ := by decide
  have hstab₀ : (I.extendedInstance breakA).IsStable M₀ := by
    rw [(I.extendedInstance breakA).isStable_iff]
    refine ⟨hM₀, fun u v hblk => ?_⟩
    obtain ⟨huvAdj, _, hPrefU, hPrefV⟩ := (I.extendedInstance breakA).blocks_iff.mp hblk
    cases u with
    | inl a =>
      have haa : (Sum.inl a, Sum.inl a) ∈ M₀ := by fin_cases a <;> decide
      have hlt := hPrefU (Sum.inl a) haa
      cases v with
      | inl b =>
        fin_cases a <;> fin_cases b <;> simp [extendedInstance, breakA] at hlt
      | inr a' =>
        have : breakA a a = 0 := by fin_cases a <;> rfl
        dsimp only [extendedInstance] at hlt
        omega
    | inr b' =>
      cases v with
      | inl b =>
        have hbEq : b' = b := of_decide_eq_true huvAdj
        subst hbEq
        have hbb : (Sum.inl b', Sum.inl b') ∈ M₀ := by fin_cases b' <;> decide
        have hlt := hPrefV (Sum.inl b') hbb
        dsimp only [extendedInstance] at hlt
        have h1 : I.rankB b' b' ≤ Finset.univ.sum fun a : Fin 2 => I.rankB b' a :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b')
        have h2 : (Finset.univ.sum fun a : Fin 2 => I.rankB b' a) ≤
            Finset.univ.sum fun y : Fin 2 => Finset.univ.sum fun a : Fin 2 => I.rankB y a :=
          Finset.single_le_sum (f := fun y : Fin 2 => Finset.univ.sum fun a : Fin 2 => I.rankB y a)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ b')
        omega
      | inr _ => simp [extendedInstance] at huvAdj
  have hstabM : I.IsStable (restrictExtendedMatching M₀) :=
    extended_stable_restrict_stable hbrk hstab₀
  have hMeq : restrictExtendedMatching M₀ = ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [mem_restrictExtendedMatching, M₀]
  let N : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}
  have hN : IsMatching I.adj N := by decide
  have hM : IsMatching I.adj (restrictExtendedMatching M₀) := (I.isStable_iff.mp hstabM).1
  have hM' : IsMatching I.adj ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) := hMeq ▸ hM
  have hNA0 : partnerA N 0 = some 1 := (partnerA_eq_some_iff hN).mpr (by decide)
  have hNA1 : partnerA N 1 = some 0 := (partnerA_eq_some_iff hN).mpr (by decide)
  have hNB0 : partnerB N 0 = some 1 := (partnerB_eq_some_iff hN).mpr (by decide)
  have hNB1 : partnerB N 1 = some 0 := (partnerB_eq_some_iff hN).mpr (by decide)
  have hMA0 : partnerA ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) 0 = some 0 :=
    (partnerA_eq_some_iff hM').mpr (by decide)
  have hMA1 : partnerA ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) 1 = some 1 :=
    (partnerA_eq_some_iff hM').mpr (by decide)
  have hMB0 : partnerB ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) 0 = some 0 :=
    (partnerB_eq_some_iff hM').mpr (by decide)
  have hMB1 : partnerB ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) 1 = some 1 :=
    (partnerB_eq_some_iff hM').mpr (by decide)
  have hphiNM : I.phi N (restrictExtendedMatching M₀) = 2 := by
    rw [hMeq, I.phi_eq_card_filter]
    have hA0 : I.voteA N {(0, 0), (1, 1)} 0 = 0 := by rw [I.voteA_some_some hNA0 hMA0]; decide
    have hA1 : I.voteA N {(0, 0), (1, 1)} 1 = 0 := by rw [I.voteA_some_some hNA1 hMA1]; decide
    have hB0 : I.voteB N {(0, 0), (1, 1)} 0 = 1 := by rw [I.voteB_some_some hNB0 hMB0]; decide
    have hB1 : I.voteB N {(0, 0), (1, 1)} 1 = 1 := by rw [I.voteB_some_some hNB1 hMB1]; decide
    have hFA : (Finset.univ.filter fun a : Fin 2 => I.voteA N {(0, 0), (1, 1)} a = 1) = ∅ := by
      ext a; fin_cases a <;> simp [hA0, hA1]
    have hFB : (Finset.univ.filter fun b : Fin 2 => I.voteB N {(0, 0), (1, 1)} b = 1) =
        Finset.univ := by
      ext b; fin_cases b <;> simp [hB0, hB1]
    rw [hFA, hFB]; decide
  have hphiMN : I.phi (restrictExtendedMatching M₀) N = 0 := by
    rw [hMeq, I.phi_eq_card_filter]
    have hA0 : I.voteA {(0, 0), (1, 1)} N 0 = 0 := by rw [I.voteA_some_some hMA0 hNA0]; decide
    have hA1 : I.voteA {(0, 0), (1, 1)} N 1 = 0 := by rw [I.voteA_some_some hMA1 hNA1]; decide
    have hB0 : I.voteB {(0, 0), (1, 1)} N 0 = -1 := by rw [I.voteB_some_some hMB0 hNB0]; decide
    have hB1 : I.voteB {(0, 0), (1, 1)} N 1 = -1 := by rw [I.voteB_some_some hMB1 hNB1]; decide
    have hFA : (Finset.univ.filter fun a : Fin 2 => I.voteA {(0, 0), (1, 1)} N a = 1) = ∅ := by
      ext a; fin_cases a <;> simp [hA0, hA1]
    have hFB : (Finset.univ.filter fun b : Fin 2 => I.voteB {(0, 0), (1, 1)} N b = 1) = ∅ := by
      ext b; fin_cases b <;> simp [hB0, hB1]
    rw [hFA, hFB]; decide
  have hratioTop : I.unpopularityRatio (restrictExtendedMatching M₀) N = ⊤ :=
    I.unpopularityRatio_eq_top_of_phi_zero_pos hphiMN (by omega)
  have htop : I.unpopularityFactor (restrictExtendedMatching M₀) = ⊤ :=
    top_unique (hratioTop ▸ I.unpopularityRatio_le_unpopularityFactor hN)
  refine ⟨I, breakA, M₀, htie, hbrk, hstab₀, hstabM, htop, ?_⟩
  rw [htop]
  exact fun h => ENNReal.ofNat_ne_top (top_unique h)

/-- **Counterexample 2 to Theorem `main.tex:695` (unbounded unpopularity factor `≥ m` for fixed
`k = 2` with a UNIQUE stable matching of `G₀`)**:
for every `m ≥ 3`, there is an `m × m` instance `I` with tie-bound `k = 2` (and strict preferences
on `B`) and a valid Step-1 tie-breaking `breakA` such that `extendedInstance I breakA` admits a
**unique** stable matching `M₀`, and for **every** stable matching `M₀` of `extendedInstance I
breakA`, its Step-3 restriction `M` satisfies `(m : ENNReal) ≤ I.unpopularityFactor M`. -/
theorem algo3_unpopularity_unbounded (m : ℕ) (hm : 3 ≤ m) :
    ∃ (I : TwoSidedWeakInstance (Fin m) (Fin m)) (breakA : Fin m → Fin m → ℕ),
      I.HasTieBound 2 ∧
      I.IsTieBreakingA breakA ∧
      (∃ M₀, (I.extendedInstance breakA).IsStable M₀) ∧
      (∀ M₀, (I.extendedInstance breakA).IsStable M₀ →
        (m : ENNReal) ≤ I.unpopularityFactor (restrictExtendedMatching M₀)) := by
  classical
  let adjI : Fin m × Fin m → Bool := fun e =>
    if e.1.val + 1 < m then decide (e.2.val = e.1.val ∨ e.2.val = e.1.val + 1)
    else decide (e.2.val = 0)
  let rankBI : Fin m → Fin m → ℕ := fun b a =>
    if b.val = 0 then (if a.val = 0 then 0 else 1)
    else if a.val + 1 = b.val then 0 else 1
  let I : TwoSidedWeakInstance (Fin m) (Fin m) :=
    { adj := adjI
      rankA := fun _ _ => 0
      rankB := rankBI }
  let breakA : Fin m → Fin m → ℕ := fun a b => if b.val = a.val then 0 else 1
  -- 1. Tie bound `k = 2`.
  have htie : I.HasTieBound 2 := by
    rw [I.hasTieBound_iff]
    refine ⟨fun a r => ?_, fun b r => ?_⟩
    · by_cases ha : a.val + 1 < m
      · have hsub : (Finset.univ.filter fun b : Fin m => I.adj (a, b) = true ∧ I.rankA a b = r) ⊆
            ({a, ⟨a.val + 1, ha⟩} : Finset (Fin m)) := by
          intro b hb
          have hadj := (Finset.mem_filter.mp hb).2.1
          simp only [I, adjI, ha, ↓reduceIte, decide_eq_true_eq] at hadj
          rcases hadj with h1 | h2
          · exact Finset.mem_insert_self a _ |> fun h => (Fin.ext h1).symm ▸ h
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h2))
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · have hsub : (Finset.univ.filter fun b : Fin m => I.adj (a, b) = true ∧ I.rankA a b = r) ⊆
            ({⟨0, by omega⟩} : Finset (Fin m)) := by
          intro b hb
          have hadj := (Finset.mem_filter.mp hb).2.1
          simp only [I, adjI, ha, ↓reduceIte, decide_eq_true_eq] at hadj
          exact Finset.mem_singleton.mpr (Fin.ext hadj)
        exact (Finset.card_le_card hsub).trans (by simp)
    · -- Every job `b` has strict preferences over its neighbors (at most 1 neighbor per rank `r`).
      have hcard1 : (Finset.univ.filter fun a : Fin m => I.adj (a, b) = true ∧ I.rankB b a = r).card
          ≤ 1 := by
        refine Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ => ?_
        obtain ⟨hadj1, hr1⟩ := (Finset.mem_filter.mp ha₁).2
        obtain ⟨hadj2, hr2⟩ := (Finset.mem_filter.mp ha₂).2
        have hreq : rankBI b a₁ = rankBI b a₂ := hr1.trans hr2.symm
        by_cases hb0 : b.val = 0
        · simp only [I, adjI] at hadj1 hadj2
          have h1 : a₁.val = 0 ∨ a₁.val = m - 1 := by
            split_ifs at hadj1 with h
            · simp only [decide_eq_true_eq] at hadj1; omega
            · omega
          have h2 : a₂.val = 0 ∨ a₂.val = m - 1 := by
            split_ifs at hadj2 with h
            · simp only [decide_eq_true_eq] at hadj2; omega
            · omega
          simp only [rankBI, hb0, ↓reduceIte] at hreq
          apply Fin.ext
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · omega
          · simp [h1, h2, show m - 1 ≠ 0 by omega] at hreq
          · simp [h1, h2, show m - 1 ≠ 0 by omega] at hreq
          · omega
        · simp only [I, adjI] at hadj1 hadj2
          have h1 : a₁.val = b.val ∨ a₁.val + 1 = b.val := by
            split_ifs at hadj1 with h
            · simp only [decide_eq_true_eq] at hadj1; omega
            · simp only [decide_eq_true_eq] at hadj1; omega
          have h2 : a₂.val = b.val ∨ a₂.val + 1 = b.val := by
            split_ifs at hadj2 with h
            · simp only [decide_eq_true_eq] at hadj2; omega
            · simp only [decide_eq_true_eq] at hadj2; omega
          simp only [rankBI, hb0, ↓reduceIte] at hreq
          apply Fin.ext
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · omega
          · have hc1 : ¬ (a₁.val + 1 = b.val) := by omega
            simp [hc1, h2] at hreq
          · have hc2 : ¬ (a₂.val + 1 = b.val) := by omega
            simp [h1, hc2] at hreq
          · omega
      omega
  -- 2. Valid Step-1 tie-breaking `breakA`.
  have hbrk : I.IsTieBreakingA breakA := by
    rw [I.isTieBreakingA_iff]
    intro a b₁ b₂ h1 h2
    refine ⟨fun hlt => by simp [I] at hlt, fun heq => ?_⟩
    simp only [I, adjI] at h1 h2
    by_cases ha : a.val + 1 < m
    · simp only [ha, ↓reduceIte, decide_eq_true_eq] at h1 h2
      dsimp only [breakA] at heq
      apply Fin.ext
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · omega
      · have hc : ¬ (b₂.val = a.val) := by omega
        simp [h1, hc] at heq
      · have hc : ¬ (b₁.val = a.val) := by omega
        simp [h2, hc] at heq
      · omega
    · simp only [ha, ↓reduceIte, decide_eq_true_eq] at h1 h2
      exact Fin.ext (h1.trans h2.symm)
  -- 3. Existence of a stable matching of `extendedInstance I breakA`.
  have hex₀ : ∃ M₀, (I.extendedInstance breakA).IsStable M₀ :=
    exists_isStable_weak (I.extendedInstance breakA)
  -- 4. EVERY stable matching `M₀` of `extendedInstance I breakA` restricts to `{(i, i) : i < m-1}`!
  refine ⟨I, breakA, htie, hbrk, hex₀, fun M₀ hstab₀ => ?_⟩
  let G₀ := I.extendedInstance breakA
  obtain ⟨hM₀, hnoBlk₀⟩ := G₀.isStable_iff.mp hstab₀
  have hdiag : ∀ i (hi : i + 1 < m),
      (Sum.inl ⟨i, by omega⟩, Sum.inl ⟨i, by omega⟩) ∈ M₀ := by
    intro i
    induction i with
    | zero =>
      intro hi
      by_contra hnot
      refine hnoBlk₀ (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩) ?_
      rw [G₀.blocks_iff]
      refine ⟨by simp [G₀, extendedInstance, I, adjI, hi], hnot, ?_, ?_⟩
      · intro v hvMem
        cases v with
        | inl b =>
          have hne : b.val ≠ 0 := fun hb0 =>
            hnot ((Fin.ext hb0 : b = ⟨0, by omega⟩) ▸ hvMem)
          simp [G₀, extendedInstance, breakA, hne]
        | inr a' =>
          dsimp only [G₀, extendedInstance]
          have h0 : breakA ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by simp [breakA]
          rw [h0]; omega
      · intro u huMem
        cases u with
        | inl a =>
          have hne : a.val ≠ 0 := fun ha0 =>
            hnot ((Fin.ext ha0 : a = ⟨0, by omega⟩) ▸ huMem)
          simp [G₀, extendedInstance, I, rankBI, hne]
        | inr b' =>
          dsimp only [G₀, extendedInstance]
          have h0 : I.rankB ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by simp [I, rankBI]
          rw [h0]; omega
    | succ k ih =>
      intro hi
      have hprev := ih (by omega)
      by_contra hnot
      refine hnoBlk₀ (Sum.inl ⟨k + 1, by omega⟩) (Sum.inl ⟨k + 1, by omega⟩) ?_
      rw [G₀.blocks_iff]
      refine ⟨by simp [G₀, extendedInstance, I, adjI, hi], hnot, ?_, ?_⟩
      · intro v hvMem
        cases v with
        | inl b =>
          have hne : b.val ≠ k + 1 := fun hb =>
            hnot ((Fin.ext hb : b = ⟨k + 1, by omega⟩) ▸ hvMem)
          simp [G₀, extendedInstance, breakA, hne]
        | inr a' =>
          dsimp only [G₀, extendedInstance]
          have h0 : breakA ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩ = 0 := by simp [breakA]
          rw [h0]; omega
      · intro u huMem
        have huAdj := hM₀.1 (u, Sum.inl ⟨k + 1, by omega⟩) huMem
        cases u with
        | inl a =>
          simp only [G₀, extendedInstance, I, adjI] at huAdj
          have haVal : a.val = k ∨ a.val = k + 1 := by
            by_cases h : a.val + 1 < m
            · simp only [h, ↓reduceIte, decide_eq_true_eq] at huAdj; omega
            · simp only [h, ↓reduceIte, decide_eq_true_eq] at huAdj; omega
          rcases haVal with hak | hak1
          · have haEq : a = ⟨k, by omega⟩ := Fin.ext hak
            have hEqV := hM₀.2.1 (Sum.inl ⟨k, by omega⟩) (Sum.inl ⟨k, by omega⟩)
              (Sum.inl ⟨k + 1, by omega⟩) hprev (haEq ▸ huMem)
            have h01 := congrArg Fin.val (Sum.inl.inj hEqV)
            dsimp only at h01; omega
          · exact absurd ((Fin.ext hak1 : a = ⟨k + 1, by omega⟩) ▸ huMem) hnot
        | inr b' =>
          dsimp only [G₀, extendedInstance]
          have h1 : I.rankB ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩ ≤
              Finset.univ.sum fun a : Fin m => I.rankB ⟨k + 1, by omega⟩ a :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          have h2 : (Finset.univ.sum fun a : Fin m => I.rankB ⟨k + 1, by omega⟩ a) ≤
              Finset.univ.sum fun y : Fin m => Finset.univ.sum fun a : Fin m => I.rankB y a :=
            Finset.single_le_sum
              (f := fun y : Fin m => Finset.univ.sum fun a : Fin m => I.rankB y a)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          omega
  let M := restrictExtendedMatching M₀
  have hstabM : I.IsStable M := extended_stable_restrict_stable hbrk hstab₀
  have hM : IsMatching I.adj M := (I.isStable_iff.mp hstabM).1
  have hMeq : ∀ a b : Fin m, (a, b) ∈ M ↔ a.val + 1 < m ∧ b = a := by
    intro a b
    constructor
    · intro hab
      have hab₀ := mem_restrictExtendedMatching.mp hab
      by_cases ha : a.val + 1 < m
      · have hdd := hdiag a.val ha
        have hbEq : Sum.inl b = Sum.inl a := hM₀.2.1 (Sum.inl a) (Sum.inl b) (Sum.inl a) hab₀ hdd
        exact ⟨ha, Sum.inl.inj hbEq⟩
      · have hadj := hM.1 (a, b) hab
        simp only [I, adjI, ha, ↓reduceIte, decide_eq_true_eq] at hadj
        have hb0 : b = ⟨0, by omega⟩ := Fin.ext hadj
        have h00 := hdiag 0 (by omega)
        have haEq : Sum.inl a = Sum.inl ⟨0, by omega⟩ :=
          hM₀.2.2 (Sum.inl a) (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩) (hb0 ▸ hab₀) h00
        have ha0 := congrArg Fin.val (Sum.inl.inj haEq)
        dsimp only at ha0; omega
    · rintro ⟨ha, rfl⟩
      exact mem_restrictExtendedMatching.mpr (hdiag b.val ha)
  -- Define competing matching `N = {(m-1, 0)} ∪ {(i, i+1) : i < m-1}`.
  let N : Finset (Fin m × Fin m) :=
    Finset.univ.image fun a : Fin m =>
      if h : a.val + 1 < m then (a, ⟨a.val + 1, h⟩) else (a, ⟨0, by omega⟩)
  have hmemN : ∀ a b : Fin m, (a, b) ∈ N ↔
      (if h : a.val + 1 < m then b = ⟨a.val + 1, h⟩ else b = ⟨0, by omega⟩) := by
    intro a b
    simp only [N, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a', heq⟩
      split_ifs at heq with h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; simp [h]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; simp [h]
    · intro hb
      refine ⟨a, ?_⟩
      split_ifs at hb with h
      · subst hb; simp [h]
      · subst hb; simp [h]
  have hN : IsMatching I.adj N := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ he
      have hb := (hmemN a b).mp he
      simp only [I, adjI]
      split_ifs at hb with h
      · subst hb; simp [h]
      · subst hb; simp [h]
    · intro u v₁ v₂ h1 h2
      have hb1 := (hmemN u v₁).mp h1
      have hb2 := (hmemN u v₂).mp h2
      split_ifs at hb1 hb2 with h <;> exact hb1.trans hb2.symm
    · intro u₁ u₂ v h1 h2
      have hb1 := (hmemN u₁ v).mp h1
      have hb2 := (hmemN u₂ v).mp h2
      apply Fin.ext
      split_ifs at hb1 hb2 with h1' h2'
      · have := congrArg Fin.val (hb1.symm.trans hb2); dsimp only at this; omega
      · have := congrArg Fin.val (hb1.symm.trans hb2); dsimp only at this; omega
      · have := congrArg Fin.val (hb1.symm.trans hb2); dsimp only at this; omega
      · omega
  -- Compute `I.phi N M = m` and `I.phi M N = 1`!
  have hvoteA_NM : ∀ a : Fin m, I.voteA N M a = if a.val + 1 < m then 0 else 1 := by
    intro a
    by_cases ha : a.val + 1 < m
    · have hMa : partnerA M a = some a := (partnerA_eq_some_iff hM).mpr ((hMeq a a).mpr ⟨ha, rfl⟩)
      have hNa : partnerA N a = some ⟨a.val + 1, ha⟩ :=
        (partnerA_eq_some_iff hN).mpr ((hmemN a _).mpr (by simp [ha]))
      rw [I.voteA_some_some hNa hMa]
      simp [I, ha]
    · have hMa : partnerA M a = none := partnerA_eq_none_iff.mpr fun b hb => ha ((hMeq a b).mp hb).1
      have hNa : partnerA N a = some ⟨0, by omega⟩ :=
        (partnerA_eq_some_iff hN).mpr ((hmemN a _).mpr (by simp [ha]))
      rw [I.voteA_some_none hNa hMa]
      simp [ha]
  have hvoteB_NM : ∀ b : Fin m, I.voteB N M b = if b.val = 0 then -1 else 1 := by
    intro b
    by_cases hb0 : b.val = 0
    · have hMb : partnerB M b = some b :=
        (partnerB_eq_some_iff hM).mpr ((hMeq b b).mpr ⟨by omega, rfl⟩)
      have hNb : partnerB N b = some ⟨m - 1, by omega⟩ :=
        (partnerB_eq_some_iff hN).mpr ((hmemN ⟨m - 1, by omega⟩ b).mpr (by
          have : ¬ (m - 1 + 1 < m) := by omega
          simp only [this, ↓reduceDIte]
          exact Fin.ext hb0))
      rw [I.voteB_some_some hNb hMb]
      simp [I, rankBI, hb0, show m - 1 ≠ 0 by omega]
    · have hNb : partnerB N b = some ⟨b.val - 1, by omega⟩ :=
        (partnerB_eq_some_iff hN).mpr ((hmemN ⟨b.val - 1, by omega⟩ b).mpr (by
          have hlt : b.val - 1 + 1 < m := by omega
          simp only [hlt, ↓reduceDIte]
          exact Fin.ext (by dsimp only; omega)))
      by_cases hbLast : b.val + 1 < m
      · have hMb : partnerB M b = some b :=
          (partnerB_eq_some_iff hM).mpr ((hMeq b b).mpr ⟨hbLast, rfl⟩)
        rw [I.voteB_some_some hNb hMb]
        have h1 : b.val - 1 + 1 = b.val := by omega
        simp [I, rankBI, hb0, h1]
      · have hMb : partnerB M b = none := partnerB_eq_none_iff.mpr fun a ha => by
          obtain ⟨haLt, rfl⟩ := (hMeq a b).mp ha
          exact hbLast haLt
        rw [I.voteB_some_none hNb hMb]
        simp [hb0]
  have hphiNM : I.phi N M = m := by
    rw [I.phi_eq_card_filter]
    have hFA : (Finset.univ.filter fun a : Fin m => I.voteA N M a = 1) =
        ({⟨m - 1, by omega⟩} : Finset (Fin m)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvoteA_NM, Finset.mem_singleton]
      by_cases ha : a.val + 1 < m
      · simp only [ha, ↓reduceIte, zero_ne_one, false_iff]
        intro hEq; have := congrArg Fin.val hEq; dsimp only at this; omega
      · simp only [ha, ↓reduceIte, true_iff]
        exact Fin.ext (by dsimp only; omega)
    have hFB : (Finset.univ.filter fun b : Fin m => I.voteB N M b = 1) =
        Finset.univ.erase ⟨0, by omega⟩ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvoteB_NM, Finset.mem_erase,
        and_true]
      by_cases hb0 : b.val = 0
      · simp [hb0, Fin.ext_iff]
      · simp [hb0, Fin.ext_iff]
    rw [hFA, hFB, Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hphiMN : I.phi M N = 1 := by
    rw [I.phi_eq_card_filter]
    have hFA : (Finset.univ.filter fun a : Fin m => I.voteA M N a = 1) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [I.voteA_swap M N a, hvoteA_NM a]
      by_cases ha : a.val + 1 < m <;> simp [ha]
    have hFB : (Finset.univ.filter fun b : Fin m => I.voteB M N b = 1) =
        ({⟨0, by omega⟩} : Finset (Fin m)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [I.voteB_swap M N b, hvoteB_NM b]
      by_cases hb0 : b.val = 0
      · simp [hb0, Fin.ext_iff]
      · simp [hb0, Fin.ext_iff]
    rw [hFA, hFB]
    simp
  have hratio : I.unpopularityRatio M N = (m : ENNReal) := by
    rw [I.unpopularityRatio_of_pos (by omega), hphiNM, hphiMN, Nat.cast_one,
      ENNReal.div_eq_inv_mul, inv_one, one_mul]
  exact hratio ▸ I.unpopularityRatio_le_unpopularityFactor hN

/-- **Counterexample 3 to Theorem `main.tex:695` (`m = 3, k = 2`, finite unpopularity factor
`≥ 3 > 2` with a UNIQUE stable matching of `G₀`)**. -/
theorem algo3_unpopularity_gt_k_unique_counterexample :
    ∃ (I : TwoSidedWeakInstance (Fin 3) (Fin 3)) (breakA : Fin 3 → Fin 3 → ℕ),
      I.HasTieBound 2 ∧
      I.IsTieBreakingA breakA ∧
      (∃ M₀, (I.extendedInstance breakA).IsStable M₀) ∧
      (∀ M₀, (I.extendedInstance breakA).IsStable M₀ →
        ¬ I.unpopularityFactor (restrictExtendedMatching M₀) ≤ 2) := by
  obtain ⟨I, breakA, htie, hbrk, hex₀, hall⟩ := algo3_unpopularity_unbounded 3 le_rfl
  refine ⟨I, breakA, htie, hbrk, hex₀, fun M₀ hstab₀ hle => ?_⟩
  have hge := hall M₀ hstab₀
  have h32 : ((3 : ℕ) : ENNReal) ≤ (2 : ℕ) := by simpa using hge.trans hle
  rw [Nat.cast_le] at h32
  omega

/-- Non-vacuity witness for Section 8: a non-degenerate `2 × 2` two-sided tie-bounded instance
(`k = 2`) with a valid Step-1 tie-breaking and a stable matching of `G₀` restricting to a nonempty
stable matching of `I`. -/
theorem twoSidedTies_standing_nonvacuity :
    ∃ (I : TwoSidedWeakInstance (Fin 2) (Fin 2)) (breakA : Fin 2 → Fin 2 → ℕ)
      (M₀ : Finset ((Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2))),
      I.HasTieBound 2 ∧
      I.IsTieBreakingA breakA ∧
      (I.extendedInstance breakA).IsStable M₀ ∧
      I.IsStable (restrictExtendedMatching M₀) ∧
      (restrictExtendedMatching M₀).Nonempty := by
  obtain ⟨I, breakA, M₀, htie, hbrk, hstab₀, hstabM, htop, _⟩ :=
    algo3_unpopularity_infinite_counterexample
  refine ⟨I, breakA, M₀, htie, hbrk, hstab₀, hstabM, ?_⟩
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have h1 : ∀ N, IsMatching I.adj N → N.card = 0 := by
    intro N hN
    by_contra hpos
    have hne : N.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
    obtain ⟨⟨a, b⟩, hab⟩ := hne
    have hblk : I.Blocks ∅ a b := I.blocks_iff.mpr
      ⟨hN.1 (a, b) hab, Finset.notMem_empty _,
       fun _ h => absurd h (Finset.notMem_empty _),
       fun _ h => absurd h (Finset.notMem_empty _)⟩
    exact (I.isStable_iff.mp (hempty ▸ hstabM)).2 a b hblk
  have hle1 : I.unpopularityFactor (restrictExtendedMatching M₀) ≤ 1 := by
    rw [I.unpopularityFactor_le_iff]
    intro N hN
    have hNempty : N = ∅ := Finset.card_eq_zero.mp (h1 N hN)
    rw [hempty, hNempty, ← Nat.cast_one (R := ENNReal), I.unpopularityRatio_le_nat_iff le_rfl]
    simp
  rw [htop] at hle1
  exact ENNReal.one_ne_top (top_unique hle1)

end TwoSidedWeakInstance

end Papers.arxiv_2510_25209
