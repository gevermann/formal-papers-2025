module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Fedor V. Fomin, Petr A.
   Golovach, Laure Morelle, "Fault-Tolerant Matroid Bases", arXiv:2506.22010,
   https://arxiv.org/abs/2506.22010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22010.ImportantSet

import Mathlib.Combinatorics.Matroid.Loop
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fault-Tolerant Matroid Bases: FPT Algorithm by Rank and `k`

Formalization of Theorem 1 (`thm:fpt`) of Matthias Bentert, Fedor V. Fomin, Petr A. Golovach,
and Laure Morelle, *Fault-Tolerant Matroid Bases* (`arXiv:2506.22010`), in `Cslib`'s
independence-oracle query model (`Cslib.Query.IndepQuery`, `Cslib.FreeM`).

## Main definitions

- `isFTBCandidateAlg`: independence-oracle verifier testing whether a candidate subset `B` is
  `k`-fault-tolerant spanning.
- `findFirstM`: monadic linear search returning the first candidate passing a test.
- `ftbFPTAlg`: the complete FPT algorithm for `Fault-Tolerant Basis` parameterized by `k` and
  rank `r` (Theorem 1).

## Main results

- `eval_isFTBCandidateAlg_iff`, `countQueries_isFTBCandidateAlg_le`: correctness and query bound
  for the candidate verifier.
- `ftbFPTAlg_spec` (`thm:fpt`, correctness): `ftbFPTAlg` returns a `k`-fault-tolerant basis if
  one exists and `none` otherwise.
- `countQueries_ftbFPTAlg_le` and `countQueries_ftbFPTAlg_asymptotic` (`thm:fpt`, complexity):
  explicit `(n + 1) * (2 * (k + 1) * r) ^ (7 * (k + 1) * r ^ 4)` and asymptotic
  `(k * r) ^ (42 * k * r ^ 4) * (n + 1)` oracle query bounds.
-/

public section

open Set Cslib Cslib.Query Cslib.Algorithms.Lean.Matroid
open scoped Matroid

namespace Papers.arxiv_2506_22010

section FPTAlgorithm

variable {α : Type}

/-- Test whether a candidate list `B` is `k`-fault-tolerant spanning of rank `r` using the
independence oracle. -/
def isFTBCandidateAlg [DecidableEq α] (r k : ℕ) (B : List α) : FreeM (IndepQuery α) Bool :=
  allM (fun F ↦ do
    let G ← matroidGreedySelect (B.filter (· ∉ F))
    pure (decide (G.card = r))) (subsetsUpTo k B)

/-- Evaluation correctness of `isFTBCandidateAlg`. -/
theorem eval_isFTBCandidateAlg_iff [DecidableEq α] {M : Matroid α} [M.Finite]
    {oracle : {ι : Type} → IndepQuery α ι → ι} (horacle : IndepQuery.ImplementsMatroid oracle M)
    {B : List α} (hBnd : B.Nodup) (hBE : (B.toFinset : Set α) ⊆ M.E) (k : ℕ) :
    (isFTBCandidateAlg M.rank k B).eval oracle = true ↔
      IsFaultTolerantSpanning M k (B.toFinset : Set α) := by
  rw [isFTBCandidateAlg, eval_allM_eq_true_iff, isFaultTolerantSpanning_iff_rk]
  simp only [hBE, true_and]
  constructor
  · intro h F hFB hFk
    have hBfin : (B.toFinset : Set α).Finite := Finset.finite_toSet _
    have hFfin : F.Finite := hBfin.subset hFB
    have hFsub : hFfin.toFinset ⊆ B.toFinset := fun x hx ↦
      Finset.mem_coe.mp (hFB (hFfin.mem_toFinset.mp hx))
    have hFcard : hFfin.toFinset.card ≤ k := by
      have := hFk
      rw [← hFfin.cast_ncard_eq, Nat.cast_le] at this
      rwa [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    obtain ⟨Flist, hFmem, hFEq⟩ := exists_mem_subsetsUpTo_of_subset hBnd hFsub hFcard
    have htrue := h Flist hFmem
    simp only [FreeM.eval_bind, FreeM.eval_pure, decide_eq_true_eq] at htrue
    have hbasis := eval_matroidGreedySelect_isBasis' horacle (B.filter (· ∉ Flist))
    have hset_eq : {x | x ∈ B.filter (· ∉ Flist)} = (B.toFinset : Set α) \ F := by
      ext x
      simp only [mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, mem_sdiff, Finset.mem_coe,
        List.mem_toFinset]
      refine and_congr_right fun _ ↦ ?_
      have hxF : x ∈ Flist ↔ x ∈ F := by
        rw [← List.mem_toFinset, hFEq, hFfin.mem_toFinset]
      simp [hxF]
    rw [hset_eq] at hbasis
    rw [hbasis.rk_eq_ncard, Set.ncard_coe_finset, htrue]
  · intro h Flist hFmem
    simp only [FreeM.eval_bind, FreeM.eval_pure, decide_eq_true_eq]
    obtain ⟨hFlen, hFsub⟩ := mem_subsetsUpTo_props hFmem
    have hFsubB : (Flist.toFinset : Set α) ⊆ (B.toFinset : Set α) := fun x hx ↦
      List.mem_toFinset.mpr (hFsub.subset (List.mem_toFinset.mp hx))
    have hFcard : (Flist.toFinset : Set α).encard ≤ k := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact Nat.cast_le.mpr ((List.toFinset_card_le Flist).trans hFlen)
    have hrk := h (Flist.toFinset : Set α) hFsubB hFcard
    have hbasis := eval_matroidGreedySelect_isBasis' horacle (B.filter (· ∉ Flist))
    have hset_eq : {x | x ∈ B.filter (· ∉ Flist)} =
        (B.toFinset : Set α) \ (Flist.toFinset : Set α) := by
      ext x
      simp only [mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, mem_sdiff, Finset.mem_coe,
        List.mem_toFinset]
    rw [hset_eq] at hbasis
    have hcard_eq : ((matroidGreedySelect (B.filter (· ∉ Flist))).eval oracle).card =
        M.rk ((B.toFinset : Set α) \ (Flist.toFinset : Set α)) := by
      rw [← Set.ncard_coe_finset, ← hbasis.rk_eq_ncard]
    exact hcard_eq.trans hrk

/-- Query-count bound for `isFTBCandidateAlg`. -/
theorem countQueries_isFTBCandidateAlg_le [DecidableEq α]
    (oracle : {ι : Type} → IndepQuery α ι → ι) (r k : ℕ) (B : List α) :
    (isFTBCandidateAlg r k B).countQueries oracle ≤
      (k + 1) * (B.length + 1) ^ k * B.length := by
  have h1 := countQueries_allM_le oracle
    (fun F ↦ do let G ← matroidGreedySelect (B.filter (· ∉ F)); pure (decide (G.card = r)))
    B.length (subsetsUpTo k B)
    (fun F _ ↦ by
      simp only [FreeM.countQueries_bind, countQueries_matroidGreedySelect,
        FreeM.countQueries_pure, Nat.add_zero]
      exact List.length_filter_le _ _)
  exact h1.trans (Nat.mul_le_mul_right B.length (length_subsetsUpTo_le k B))

/-- Search a list of candidate lists for the first one passing `p`. -/
def findFirstM {β : Type} (p : β → FreeM (IndepQuery α) Bool) :
    List β → FreeM (IndepQuery α) (Option β)
  | [] => pure none
  | x :: xs => do
    if ← p x then pure (some x) else findFirstM p xs

/-- Evaluation semantics of `findFirstM`. -/
private theorem eval_findFirstM_spec {β : Type} (oracle : {ι : Type} → IndepQuery α ι → ι)
    (p : β → FreeM (IndepQuery α) Bool) (xs : List β) :
    match (findFirstM p xs).eval oracle with
    | none => ∀ x ∈ xs, (p x).eval oracle = false
    | some y => y ∈ xs ∧ (p y).eval oracle = true ∧
        ∀ x ∈ xs, (p x).eval oracle = true →
          ∃ i j : ℕ, xs[i]? = some y ∧ xs[j]? = some x ∧ i ≤ j := by
  induction xs with
  | nil => simp [findFirstM]
  | cons a xs ih =>
    simp only [findFirstM, FreeM.eval_bind]
    cases ha : (p a).eval oracle with
    | true =>
      simp only [↓reduceIte, FreeM.eval_pure]
      refine ⟨by simp, ha, fun x hx _ ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨0, 0, rfl, rfl, le_rfl⟩
      · obtain ⟨j, hjlt, hj⟩ := List.getElem_of_mem hx'
        exact ⟨0, j + 1, rfl, by simp [hjlt, hj], Nat.zero_le _⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hrec : (findFirstM p xs).eval oracle with
      | none =>
        rw [hrec] at ih
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact ih x hx'
      | some y =>
        rw [hrec] at ih
        obtain ⟨hyxs, hpy, hmin⟩ := ih
        refine ⟨List.mem_cons_of_mem a hyxs, hpy, fun x hx hpx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd hpx (by simp [ha])
        · obtain ⟨i, j, hi, hj, hij⟩ := hmin x hx' hpx
          exact ⟨i + 1, j + 1, by simpa using hi, by simpa using hj, Nat.succ_le_succ hij⟩

/-- Query-count bound for `findFirstM`. -/
private theorem countQueries_findFirstM_le {β : Type} (oracle : {ι : Type} → IndepQuery α ι → ι)
    (p : β → FreeM (IndepQuery α) Bool) (B : ℕ) (xs : List β)
    (hp : ∀ x ∈ xs, (p x).countQueries oracle ≤ B) :
    (findFirstM p xs).countQueries oracle ≤ xs.length * B := by
  induction xs with
  | nil => simp [findFirstM]
  | cons x xs ih =>
    simp only [findFirstM, FreeM.countQueries_bind, List.length_cons, Nat.succ_mul]
    have h1 := hp x (by simp)
    have h2 := ih fun y hy ↦ hp y (by simp [hy])
    cases (p x).eval oracle <;> simp <;> omega

/-- Complete FPT algorithm for `Fault-Tolerant Basis` parameterized by `k` and rank `r`
(Theorem 1 / `thm:fpt`):
1. Delete loops using `es.length` queries.
2. Compute a basis `X` via `matroidGreedySelect` to determine `r = M.rank`.
3. If `r = 0`, return `some ∅`.
4. Otherwise compute the bounded core set `W` via `importantRec`, enumerate candidate subsets
   `B ⊆ W` of size `0, 1, ..., (k + 1) * r` in nondecreasing cardinality order, and return the
   first `k`-fault-tolerant spanning candidate (or `none` if none exists). -/
def ftbFPTAlg [DecidableEq α] (es : List α) (k : ℕ) : FreeM (IndepQuery α) (Option (Finset α)) := do
  let es' ← filterM (fun e ↦ IndepQuery.ask {e}) es
  let X ← matroidGreedySelect es'
  let Xlist := es'.filter (· ∈ X)
  match Xlist.length with
  | 0 => pure (some ∅)
  | m + 1 =>
    let r := m + 1
    let W ← importantRec es' r k m Xlist
    let Wlist := es'.filter (· ∈ W)
    let candidates := subsetsUpTo ((k + 1) * r) Wlist
    let found ← findFirstM (isFTBCandidateAlg r k) candidates
    pure (found.map List.toFinset)

/-- Private helper: independence in `M.removeLoops` coincides with independence in `M`. -/
private theorem removeLoops_indep_iff' {M : Matroid α} {I : Set α} :
    M.removeLoops.Indep I ↔ M.Indep I := by
  rw [Matroid.removeLoops, Matroid.restrict_indep_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun x hx ↦ h.isNonloop_of_mem hx⟩⟩

/-- Private helper: `M.removeLoops` has the same `eRank` as `M`. -/
private theorem removeLoops_eRank_eq' {M : Matroid α} : M.removeLoops.eRank = M.eRank := by
  have hnl : {e | M.IsNonloop e} = M.E \ M.loops := by
    ext e
    simp only [mem_ofPred_eq, mem_sdiff]
    exact ⟨fun h ↦ ⟨h.mem_ground, h.not_isLoop⟩,
      fun ⟨heE, hnloop⟩ ↦ (M.isLoop_or_isNonloop e heE).resolve_left hnloop⟩
  rw [Matroid.eRank_def, Matroid.removeLoops, Matroid.restrict_eRk_eq', Matroid.restrict_ground_eq,
    Set.inter_self, hnl, M.eRk_eq_eRk_sdiff_eRk_le_zero _ (by simp), M.eRk_ground]

/-- **Theorem 1 (`thm:fpt`, Correctness)**: For any finite matroid `M` on nodup ground list `es`,
any independence oracle implementing `M`, and any `k : ℕ`:
- if `(ftbFPTAlg es k).eval oracle = some B`, then `IsFaultTolerantBasis M k B`;
- if `(ftbFPTAlg es k).eval oracle = none`, then `¬ HasFaultTolerantBasis M k`. -/
theorem ftbFPTAlg_spec [DecidableEq α] {M : Matroid α} [M.Finite]
    {oracle : {ι : Type} → IndepQuery α ι → ι} (horacle : IndepQuery.ImplementsMatroid oracle M)
    {es : List α} (hEnd : es.Nodup) (hE : es.toFinset = M.E) (k : ℕ) :
    match (ftbFPTAlg es k).eval oracle with
    | some B => IsFaultTolerantBasis M k (B : Set α)
    | none => ¬ HasFaultTolerantBasis M k := by
  have : M.removeLoops.Finite := ⟨M.ground_finite.subset fun e he ↦ by
    rw [Matroid.removeLoops_ground_eq] at he; exact he.mem_ground⟩
  simp only [ftbFPTAlg, FreeM.eval_bind]
  let es' := (filterM (fun e ↦ IndepQuery.ask {e}) es).eval oracle
  have hes'_eq : es' = es.filter (fun e ↦ oracle (.indep {e})) := by
    simpa [es'] using eval_filterM oracle (fun e ↦ IndepQuery.ask {e}) es
  have hes'_nd : es'.Nodup := hes'_eq ▸ hEnd.filter _
  have hes'_ground : es'.toFinset = M.removeLoops.E := by
    ext e
    rw [hes'_eq, Finset.mem_coe, List.mem_toFinset, List.mem_filter, Matroid.removeLoops_ground_eq]
    simp only [mem_ofPred_eq]
    have hor : oracle (.indep {e}) = true ↔ M.Indep ({e} : Set α) := by
      simpa using horacle {e}
    rw [hor, Matroid.indep_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦
      ⟨List.mem_toFinset.mp (Finset.mem_coe.mp (hE.symm ▸ h.mem_ground)), h⟩⟩
  have horacle' : IndepQuery.ImplementsMatroid oracle M.removeLoops := by
    intro S
    rw [horacle S, removeLoops_indep_iff']
  have hloopless' : ∀ e ∈ M.removeLoops.E, M.removeLoops.Indep {e} := by
    intro e he
    rw [removeLoops_indep_iff', Matroid.indep_singleton]
    rwa [Matroid.removeLoops_ground_eq] at he
  have hrank_eq : M.removeLoops.rank = M.rank := by
    rw [Matroid.rank_def, Matroid.rank_def, removeLoops_eRank_eq']
  have hbase' : M.removeLoops.IsBasis'
      (((matroidGreedySelect es').eval oracle : Finset α) : Set α) M.removeLoops.E := by
    have h := eval_matroidGreedySelect_isBasis' horacle' es'
    have hset : {x | x ∈ es'} = M.removeLoops.E := by
      rw [← hes'_ground]; ext x; simp
    rwa [hset] at h
  have hbase : M.removeLoops.IsBase (((matroidGreedySelect es').eval oracle : Finset α) : Set α)
    := by
    rwa [Matroid.isBasis'_iff_isBasis Subset.rfl, Matroid.isBasis_ground_iff] at hbase'
  let X := (matroidGreedySelect es').eval oracle
  let Xlist := es'.filter (· ∈ X)
  have hXlist_nd : Xlist.Nodup := hes'_nd.filter _
  have hXlist_eq : Xlist.toFinset = X := by
    ext e
    simp only [Xlist, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun he ↦
      ⟨List.mem_toFinset.mp (Finset.mem_coe.mp (hes'_ground.symm ▸ hbase.subset_ground he)), he⟩⟩
  have hXlist_len : Xlist.length = M.removeLoops.rank := by
    rw [← List.toFinset_card_of_nodup hXlist_nd, hXlist_eq, ← Set.ncard_coe_finset]
    exact hbase.ncard_eq_rank
  cases hlen : Xlist.length with
  | zero =>
    simp only [FreeM.eval_pure]
    have hr0 : M.eRank = 0 := by
      rw [← M.cast_rank_eq, ← hrank_eq, ← hXlist_len, hlen]
      rfl
    simpa using isFaultTolerantBasis_empty_of_eRank_zero (k := k) hr0
  | succ m =>
    have hr_eq : m + 1 = M.removeLoops.rank := hlen.symm.trans hXlist_len
    have hr1 : 1 ≤ M.removeLoops.rank := by omega
    simp only [FreeM.eval_bind, FreeM.eval_pure]
    rw [hr_eq]
    let W := (importantRec es' M.removeLoops.rank k m Xlist).eval oracle
    have hspec := eval_importantRec_spec horacle' hloopless' hes'_nd hes'_ground hr1 k m Xlist
      hr_eq.le hXlist_nd hlen (hXlist_eq.symm ▸ hbase.indep)
    obtain ⟨hWcl, _, hWrep⟩ := hspec
    have hWsubE : (W : Set α) ⊆ M.removeLoops.E :=
      hWcl.trans (M.removeLoops.closure_subset_ground _)
    let Wlist := es'.filter (· ∈ W)
    have hWlist_nd : Wlist.Nodup := hes'_nd.filter _
    have hWlist_eq : Wlist.toFinset = W := by
      ext e
      simp only [Wlist, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h ↦ h.2, fun he ↦
        ⟨List.mem_toFinset.mp (Finset.mem_coe.mp (hes'_ground.symm ▸ hWsubE he)), he⟩⟩
    let cands := subsetsUpTo ((k + 1) * M.removeLoops.rank) Wlist
    have hfind := eval_findFirstM_spec oracle (isFTBCandidateAlg M.removeLoops.rank k) cands
    have hW_has_ftb : ∀ B, IsFaultTolerantBasis M.removeLoops k B →
        ∃ Blist ∈ cands, (isFTBCandidateAlg M.removeLoops.rank k Blist).eval oracle = true ∧
          Blist.toFinset.card = B.ncard := by
      intro B hB
      obtain ⟨B', hB'ftb, _, hB'in⟩ := hWrep B hB
      have hclX : M.removeLoops.closure (Xlist.toFinset : Set α) = M.removeLoops.E := by
        rw [hXlist_eq]; exact hbase.closure_eq
      rw [hclX, Set.inter_eq_left.mpr hB'ftb.subset_ground] at hB'in
      have hB'fin : B'.Finite := M.removeLoops.ground_finite.subset hB'ftb.subset_ground
      have hB'subW : hB'fin.toFinset ⊆ Wlist.toFinset := by
        rw [hWlist_eq]
        intro z hz
        exact Finset.mem_coe.mp (hB'in (hB'fin.mem_toFinset.mp hz))
      have hB'bounds := faultTolerantBasis_card_bounds hr1 hB'ftb
      have hB'fcard : hB'fin.toFinset.card ≤ (k + 1) * M.removeLoops.rank := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        exact hB'bounds.2
      obtain ⟨Blist, hBlist_mem, hBlist_eq⟩ :=
        exists_mem_subsetsUpTo_of_subset hWlist_nd hB'subW hB'fcard
      have hBlist_nd : Blist.Nodup := hWlist_nd.sublist (mem_subsetsUpTo_props hBlist_mem).2
      have hBlist_subE : (Blist.toFinset : Set α) ⊆ M.removeLoops.E := by
        rw [hBlist_eq, Set.Finite.coe_toFinset]; exact hB'ftb.subset_ground
      have hBlist_ok : (isFTBCandidateAlg M.removeLoops.rank k Blist).eval oracle = true := by
        rw [eval_isFTBCandidateAlg_iff horacle' hBlist_nd hBlist_subE k, hBlist_eq,
          Set.Finite.coe_toFinset]
        exact hB'ftb.spanning
      have hcard_eq : Blist.toFinset.card = B.ncard := by
        have hBfin : B.Finite := M.removeLoops.ground_finite.subset hB.subset_ground
        have hEq := hB'ftb.encard_eq hB
        rw [← hB'fin.cast_ncard_eq, ← hBfin.cast_ncard_eq] at hEq
        have hnc := Nat.cast_injective hEq
        rw [hBlist_eq, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hnc]
      exact ⟨Blist, hBlist_mem, hBlist_ok, hcard_eq⟩
    cases hres : (findFirstM (isFTBCandidateAlg M.removeLoops.rank k) cands).eval oracle with
    | none =>
      rw [hres] at hfind
      simp only [Option.map_none]
      rw [hasFaultTolerantBasis_iff]
      rintro ⟨B, hB⟩
      have hB' : IsFaultTolerantBasis M.removeLoops k B :=
        isFaultTolerantBasis_removeLoops_iff.mpr hB
      obtain ⟨Blist, hmem, hok, _⟩ := hW_has_ftb B hB'
      exact Bool.false_ne_true ((hfind Blist hmem).symm.trans hok)
    | some Blist =>
      rw [hres] at hfind
      simp only [Option.map_some]
      obtain ⟨hBmem, hBok, hBfirst⟩ := hfind
      have hBnd : Blist.Nodup := hWlist_nd.sublist (mem_subsetsUpTo_props hBmem).2
      have hBsubW : Blist.toFinset ⊆ W := by
        rw [← hWlist_eq]
        intro z hz
        exact List.mem_toFinset.mpr
          ((mem_subsetsUpTo_props hBmem).2.subset (List.mem_toFinset.mp hz))
      have hBsubE : (Blist.toFinset : Set α) ⊆ M.removeLoops.E :=
        (Finset.coe_subset.mpr hBsubW).trans hWsubE
      have hBsp : IsFaultTolerantSpanning M.removeLoops k (Blist.toFinset : Set α) :=
        (eval_isFTBCandidateAlg_iff horacle' hBnd hBsubE k).mp hBok
      rw [← isFaultTolerantBasis_removeLoops_iff]
      refine isFaultTolerantBasis_iff.mpr ⟨hBsp, fun B' hB'sp ↦ ?_⟩
      obtain ⟨B₀, hB₀ftb⟩ :=
        hasFaultTolerantBasis_iff.mp (hasFaultTolerantBasis_iff_exists_spanning.mpr ⟨B', hB'sp⟩)
      obtain ⟨B₀list, hB₀mem, hB₀ok, hB₀card⟩ := hW_has_ftb B₀ hB₀ftb
      obtain ⟨i, j, hi, hj, hij⟩ := hBfirst B₀list hB₀mem hB₀ok
      have hlen_le : Blist.length ≤ B₀list.length := subsetsUpTo_length_mono hi hj hij
      have hB₀nd : B₀list.Nodup := hWlist_nd.sublist (mem_subsetsUpTo_props hB₀mem).2
      have hcard_le : (Blist.toFinset : Set α).encard ≤ B₀.encard := by
        have hB₀fin : B₀.Finite := M.removeLoops.ground_finite.subset hB₀ftb.subset_ground
        rw [Set.encard_coe_eq_coe_finsetCard, ← hB₀fin.cast_ncard_eq, Nat.cast_le,
          List.toFinset_card_of_nodup hBnd, ← hB₀card, List.toFinset_card_of_nodup hB₀nd]
        exact hlen_le
      exact hcard_le.trans ((isFaultTolerantBasis_iff.mp hB₀ftb).2 B' hB'sp)

/-- **Theorem 1 (`thm:fpt`, Query Complexity Bound)**: On an `n`-element matroid `M` of rank at
most `r` (`1 ≤ r`), `ftbFPTAlg` makes at most `(n + 1) * (2 * (k + 1) * r) ^ (7 * (k + 1) * r ^ 4)`
independence oracle queries. -/
theorem countQueries_ftbFPTAlg_le [DecidableEq α] {M : Matroid α} [M.Finite]
    {oracle : {ι : Type} → IndepQuery α ι → ι} (horacle : IndepQuery.ImplementsMatroid oracle M)
    {es : List α} (hEnd : es.Nodup) (hE : es.toFinset = M.E) {r : ℕ} (hr1 : 1 ≤ r)
    (hMr : M.rank ≤ r) (k : ℕ) :
    (ftbFPTAlg es k).countQueries oracle ≤
      (es.length + 1) * (2 * (k + 1) * r) ^ (7 * (k + 1) * r ^ 4) := by
  have : M.removeLoops.Finite := ⟨M.ground_finite.subset fun e he ↦ by
    rw [Matroid.removeLoops_ground_eq] at he; exact he.mem_ground⟩
  let B := 2 * (k + 1) * r
  have hB_ge2 : 2 ≤ B := by
    have : 1 ≤ (k + 1) * r := Nat.mul_le_mul (Nat.succ_pos k) hr1
    dsimp only [B]; nlinarith
  simp only [ftbFPTAlg, FreeM.countQueries_bind]
  have hq1 : (filterM (fun e ↦ IndepQuery.ask {e}) es).countQueries oracle ≤ es.length := by
    simpa using countQueries_filterM_le oracle (fun e ↦ IndepQuery.ask {e}) 1 (fun _ ↦ by simp) es
  let es' := (filterM (fun e ↦ IndepQuery.ask {e}) es).eval oracle
  have hes'_eq : es' = es.filter (fun e ↦ oracle (.indep {e})) := by
    simpa [es'] using eval_filterM oracle (fun e ↦ IndepQuery.ask {e}) es
  have hes'_len : es'.length ≤ es.length := hes'_eq ▸ List.length_filter_le _ _
  have hes'_nd : es'.Nodup := hes'_eq ▸ hEnd.filter _
  have hes'_ground : es'.toFinset = M.removeLoops.E := by
    ext e
    rw [hes'_eq, Finset.mem_coe, List.mem_toFinset, List.mem_filter, Matroid.removeLoops_ground_eq]
    simp only [mem_ofPred_eq]
    have hor : oracle (.indep {e}) = true ↔ M.Indep ({e} : Set α) := by simpa using horacle {e}
    rw [hor, Matroid.indep_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦
      ⟨List.mem_toFinset.mp (Finset.mem_coe.mp (hE.symm ▸ h.mem_ground)), h⟩⟩
  have horacle' : IndepQuery.ImplementsMatroid oracle M.removeLoops := by
    intro S; rw [horacle S, removeLoops_indep_iff']
  have hloopless' : ∀ e ∈ M.removeLoops.E, M.removeLoops.Indep {e} := by
    intro e he
    rw [removeLoops_indep_iff', Matroid.indep_singleton]
    rwa [Matroid.removeLoops_ground_eq] at he
  have hrank_eq : M.removeLoops.rank = M.rank := by
    rw [Matroid.rank_def, Matroid.rank_def, removeLoops_eRank_eq']
  have hbase' : M.removeLoops.IsBasis'
      (((matroidGreedySelect es').eval oracle : Finset α) : Set α) M.removeLoops.E := by
    have h := eval_matroidGreedySelect_isBasis' horacle' es'
    have hset : {x | x ∈ es'} = M.removeLoops.E := by rw [← hes'_ground]; ext x; simp
    rwa [hset] at h
  have hbase : M.removeLoops.IsBase (((matroidGreedySelect es').eval oracle : Finset α) : Set α)
    := by
    rwa [Matroid.isBasis'_iff_isBasis Subset.rfl, Matroid.isBasis_ground_iff] at hbase'
  let X := (matroidGreedySelect es').eval oracle
  let Xlist := es'.filter (· ∈ X)
  have hXlist_nd : Xlist.Nodup := hes'_nd.filter _
  have hXlist_eq : Xlist.toFinset = X := by
    ext e
    simp only [Xlist, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun he ↦
      ⟨List.mem_toFinset.mp (Finset.mem_coe.mp (hes'_ground.symm ▸ hbase.subset_ground he)), he⟩⟩
  have hXlist_len : Xlist.length = M.removeLoops.rank := by
    rw [← List.toFinset_card_of_nodup hXlist_nd, hXlist_eq, ← Set.ncard_coe_finset]
    exact hbase.ncard_eq_rank
  have hq2 : (matroidGreedySelect es').countQueries oracle ≤ es.length := by
    rw [countQueries_matroidGreedySelect]; exact hes'_len
  cases hlen : Xlist.length with
  | zero =>
    simp only [FreeM.countQueries_pure, Nat.add_zero]
    have hpow_ge : 2 ≤ B ^ (7 * (k + 1) * r ^ 4) := by
      calc 2 ≤ B := hB_ge2
        _ = B ^ 1 := (pow_one B).symm
        _ ≤ B ^ (7 * (k + 1) * r ^ 4) :=
          Nat.pow_le_pow_right (by omega) (by
            have : 1 ≤ r ^ 4 := Nat.pow_pos hr1
            have : 1 ≤ (k + 1) * r ^ 4 := Nat.mul_le_mul (Nat.succ_pos k) this
            nlinarith)
    dsimp only [B] at hpow_ge
    nlinarith
  | succ m =>
    have hr0_eq : m + 1 = M.removeLoops.rank := hlen.symm.trans hXlist_len
    have hr0_le : m + 1 ≤ r := by omega
    have hr0_pos : 1 ≤ M.removeLoops.rank := by omega
    simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, Nat.add_zero]
    let r₀ := m + 1
    have hq4 : (importantRec es' r₀ k m Xlist).countQueries oracle ≤
        (es.length + 1) * B ^ (2 * r ^ 3) := by
      have h1 := countQueries_importantRec_le oracle es' (k := k) (Nat.succ_pos m) m Xlist
      have hbase_le : 2 * r₀ * ((k + 1) * r₀) ^ r₀ ≤ B ^ (2 * r) := by
        have h2r : 2 * r₀ ≤ B := by
          dsimp only [B, r₀]
          have : m + 1 ≤ (k + 1) * r := by
            calc m + 1 ≤ 1 * r := by omega
              _ ≤ (k + 1) * r := Nat.mul_le_mul_right r (Nat.succ_pos k)
          nlinarith
        have hkr : (k + 1) * r₀ ≤ B := by
          dsimp only [B, r₀]
          have : (k + 1) * (m + 1) ≤ (k + 1) * r := Nat.mul_le_mul_left _ hr0_le
          nlinarith
        calc 2 * r₀ * ((k + 1) * r₀) ^ r₀
            ≤ B * B ^ r₀ := Nat.mul_le_mul h2r (Nat.pow_le_pow_left hkr _)
          _ = B ^ (r₀ + 1) := by rw [← pow_succ']
          _ ≤ B ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by omega)
      calc (importantRec es' r₀ k m Xlist).countQueries oracle
          ≤ (es'.length + 1) * (2 * r₀ * ((k + 1) * r₀) ^ r₀) ^ (r₀ ^ 2) := h1
        _ ≤ (es.length + 1) * (B ^ (2 * r)) ^ (r ^ 2) :=
          Nat.mul_le_mul (Nat.add_le_add_right hes'_len 1)
            ((Nat.pow_le_pow_left hbase_le _).trans
              (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (Nat.pow_le_pow_left hr0_le 2)))
        _ = (es.length + 1) * B ^ (2 * r ^ 3) := by
          rw [← pow_mul]
          congr 2
          ring
    let W := (importantRec es' r₀ k m Xlist).eval oracle
    have hWspec := eval_importantRec_spec horacle' hloopless' hes'_nd hes'_ground hr0_pos k m Xlist
      hr0_eq.le hXlist_nd hlen (hXlist_eq.symm ▸ hbase.indep)
    have hWcard : W.card ≤ r ^ (r ^ 2) * ((k + 1) * r) ^ (r ^ 3) := by
      have h1 := hWspec.2.1
      rw [← hr0_eq] at h1
      have hpow : r₀ * r₀ ^ 2 = r₀ ^ 3 := by ring
      rw [hpow] at h1
      have hkr_pos : 1 ≤ (k + 1) * r := Nat.mul_le_mul (Nat.succ_pos k) hr1
      calc W.card ≤ r₀ ^ (r₀ ^ 2) * ((k + 1) * r₀) ^ (r₀ ^ 3) := h1
        _ ≤ r ^ (r ^ 2) * ((k + 1) * r) ^ (r ^ 3) := by
          refine Nat.mul_le_mul ?_ ?_
          · exact (Nat.pow_le_pow_left hr0_le _).trans
              (Nat.pow_le_pow_right hr1 (Nat.pow_le_pow_left hr0_le 2))
          · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hr0_le) _).trans
              (Nat.pow_le_pow_right hkr_pos (Nat.pow_le_pow_left hr0_le 3))
    let Wlist := es'.filter (· ∈ W)
    have hWlist_len : Wlist.length ≤ W.card := by
      rw [← List.toFinset_card_of_nodup (hes'_nd.filter _)]
      exact Finset.card_le_card fun e he ↦
        of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp he)).2
    have hW_plus_one : Wlist.length + 1 ≤ B ^ (2 * r ^ 3) := by
      have hr3_ge_r2 : r ^ 2 ≤ r ^ 3 := Nat.pow_le_pow_right hr1 (by omega)
      have hrB : r ≤ B := by
        dsimp only [B]
        have : 1 * r ≤ (k + 1) * r := Nat.mul_le_mul_right r (Nat.succ_pos k)
        nlinarith
      have hWle : Wlist.length ≤ r ^ (r ^ 2) * ((k + 1) * r) ^ (r ^ 3) := hWlist_len.trans hWcard
      have hprod : r ^ (r ^ 2) * ((k + 1) * r) ^ (r ^ 3) + 1 ≤
          2 * (r ^ (r ^ 2) * ((k + 1) * r) ^ (r ^ 3)) := by
        have hpos : 1 ≤ r ^ (r ^ 2) * ((k + 1) * r) ^ (r ^ 3) :=
          Nat.mul_pos (Nat.pow_pos hr1) (Nat.pow_pos (Nat.mul_le_mul (Nat.succ_pos k) hr1))
        omega
      have h2kr : 2 * ((k + 1) * r) ^ (r ^ 3) ≤ B ^ (r ^ 3) := by
        have : 2 * ((k + 1) * r) ^ (r ^ 3) ≤ 2 ^ (r ^ 3) * ((k + 1) * r) ^ (r ^ 3) :=
          Nat.mul_le_mul_right _ (by
            calc 2 = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ (r ^ 3) := Nat.pow_le_pow_right (by omega) (Nat.pow_pos hr1))
        simpa [B, mul_pow, mul_assoc] using this
      calc Wlist.length + 1
          ≤ r ^ (r ^ 2) * ((k + 1) * r) ^ (r ^ 3) + 1 := Nat.add_le_add_right hWle 1
        _ ≤ 2 * (r ^ (r ^ 2) * ((k + 1) * r) ^ (r ^ 3)) := hprod
        _ = r ^ (r ^ 2) * (2 * ((k + 1) * r) ^ (r ^ 3)) := by ring
        _ ≤ B ^ (r ^ 3) * B ^ (r ^ 3) :=
          Nat.mul_le_mul
            ((Nat.pow_le_pow_left hrB _).trans (Nat.pow_le_pow_right (by omega) hr3_ge_r2))
            h2kr
        _ = B ^ (2 * r ^ 3) := by rw [← pow_add, two_mul]
    let cands := subsetsUpTo ((k + 1) * r₀) Wlist
    have hkr_le_B : (k + 1) * r₀ + 1 ≤ B := by
      have : (k + 1) * r₀ ≤ (k + 1) * r := Nat.mul_le_mul_left _ hr0_le
      have : 1 ≤ (k + 1) * r := Nat.mul_le_mul (Nat.succ_pos k) hr1
      dsimp only [B]; nlinarith
    have hper_cand : ∀ C ∈ cands, (isFTBCandidateAlg r₀ k C).countQueries oracle ≤
        B ^ (k + 2) := by
      intro C hC
      have hClen : C.length ≤ (k + 1) * r₀ := (mem_subsetsUpTo_props hC).1
      have hC1 : C.length + 1 ≤ B := (Nat.add_le_add_right hClen 1).trans hkr_le_B
      have hC0 : C.length ≤ B := hClen.trans (Nat.le_of_succ_le hkr_le_B)
      have hk1 : k + 1 ≤ B := by
        have : k + 1 ≤ (k + 1) * r := Nat.le_mul_of_pos_right _ hr1
        dsimp only [B]; nlinarith
      calc (isFTBCandidateAlg r₀ k C).countQueries oracle
          ≤ (k + 1) * (C.length + 1) ^ k * C.length :=
            countQueries_isFTBCandidateAlg_le oracle r₀ k C
        _ ≤ B * B ^ k * B :=
          Nat.mul_le_mul (Nat.mul_le_mul hk1 (Nat.pow_le_pow_left hC1 k)) hC0
        _ = B ^ (k + 2) := by rw [← pow_succ', ← pow_succ]
    have hcands_len : cands.length ≤ B * B ^ (2 * (k + 1) * r ^ 4) := by
      have h1 := length_subsetsUpTo_le ((k + 1) * r₀) Wlist
      have hkr_le : (k + 1) * r₀ ≤ (k + 1) * r := Nat.mul_le_mul_left _ hr0_le
      calc cands.length
          ≤ ((k + 1) * r₀ + 1) * (Wlist.length + 1) ^ ((k + 1) * r₀) := h1
        _ ≤ B * (B ^ (2 * r ^ 3)) ^ ((k + 1) * r) :=
          Nat.mul_le_mul hkr_le_B
            ((Nat.pow_le_pow_left hW_plus_one _).trans
              (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hkr_le))
        _ = B * B ^ (2 * (k + 1) * r ^ 4) := by
          rw [← pow_mul]
          congr 2
          ring
    have hq5 : (findFirstM (isFTBCandidateAlg r₀ k) cands).countQueries oracle ≤
        B ^ (5 * (k + 1) * r ^ 4) := by
      have h1 := countQueries_findFirstM_le oracle (isFTBCandidateAlg r₀ k) (B ^ (k + 2)) cands
        hper_cand
      have hexp : 1 + 2 * (k + 1) * r ^ 4 + (k + 2) ≤ 5 * (k + 1) * r ^ 4 := by
        have hr4 : 1 ≤ r ^ 4 := Nat.pow_pos hr1
        have hkr4 : k + 1 ≤ (k + 1) * r ^ 4 := Nat.le_mul_of_pos_right _ hr4
        have h1kr4 : 1 ≤ (k + 1) * r ^ 4 := Nat.mul_le_mul (Nat.succ_pos k) hr4
        nlinarith
      calc (findFirstM (isFTBCandidateAlg r₀ k) cands).countQueries oracle
          ≤ cands.length * B ^ (k + 2) := h1
        _ ≤ (B * B ^ (2 * (k + 1) * r ^ 4)) * B ^ (k + 2) := Nat.mul_le_mul_right _ hcands_len
        _ = B ^ (1 + 2 * (k + 1) * r ^ 4 + (k + 2)) := by
          rw [← pow_succ', ← pow_add]
          congr 1
          ring
        _ ≤ B ^ (5 * (k + 1) * r ^ 4) := Nat.pow_le_pow_right (by omega) hexp
    have h2r3_le : 2 * r ^ 3 ≤ 5 * (k + 1) * r ^ 4 := by
      have hr3_le_r4 : r ^ 3 ≤ r ^ 4 := Nat.pow_le_pow_right hr1 (by omega)
      have hkr : r ^ 4 ≤ (k + 1) * r ^ 4 := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
      calc 2 * r ^ 3 ≤ 2 * ((k + 1) * r ^ 4) := Nat.mul_le_mul_left 2 (hr3_le_r4.trans hkr)
        _ ≤ 5 * ((k + 1) * r ^ 4) := Nat.mul_le_mul_right _ (by omega)
        _ = 5 * (k + 1) * r ^ 4 := by ring
    have h5_plus2 : 5 * (k + 1) * r ^ 4 + 2 ≤ 7 * (k + 1) * r ^ 4 := by
      have h1 : 1 ≤ (k + 1) * r ^ 4 := Nat.mul_le_mul (Nat.succ_pos k) (Nat.pow_pos hr1)
      have h2 : 5 * (k + 1) * r ^ 4 + 2 * 1 ≤ 5 * (k + 1) * r ^ 4 + 2 * ((k + 1) * r ^ 4) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 h1) _
      calc 5 * (k + 1) * r ^ 4 + 2 ≤ 5 * (k + 1) * r ^ 4 + 2 * ((k + 1) * r ^ 4) := h2
        _ = 7 * (k + 1) * r ^ 4 := by ring
    have hB5_pos : 1 ≤ B ^ (5 * (k + 1) * r ^ 4) := Nat.pow_pos (by omega)
    have hpow_le : B ^ (2 * r ^ 3) ≤ B ^ (5 * (k + 1) * r ^ 4) :=
      Nat.pow_le_pow_right (by omega) h2r3_le
    have hsum_step : es.length + (es.length + ((es.length + 1) * B ^ (2 * r ^ 3) +
        B ^ (5 * (k + 1) * r ^ 4))) ≤ (es.length + 1) * (4 * B ^ (5 * (k + 1) * r ^ 4)) := by
      have h1 : es.length ≤ (es.length + 1) * B ^ (5 * (k + 1) * r ^ 4) := by
        calc es.length ≤ es.length + 1 := Nat.le_succ _
          _ = (es.length + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (es.length + 1) * B ^ (5 * (k + 1) * r ^ 4) := Nat.mul_le_mul_left _ hB5_pos
      have h2 : (es.length + 1) * B ^ (2 * r ^ 3) ≤ (es.length + 1) * B ^ (5 * (k + 1) * r ^ 4) :=
        Nat.mul_le_mul_left _ hpow_le
      have h3 : B ^ (5 * (k + 1) * r ^ 4) ≤ (es.length + 1) * B ^ (5 * (k + 1) * r ^ 4) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have h4 : (es.length + 1) * (4 * B ^ (5 * (k + 1) * r ^ 4)) =
          (es.length + 1) * B ^ (5 * (k + 1) * r ^ 4) +
          ((es.length + 1) * B ^ (5 * (k + 1) * r ^ 4) +
            ((es.length + 1) * B ^ (5 * (k + 1) * r ^ 4) +
              (es.length + 1) * B ^ (5 * (k + 1) * r ^ 4))) := by ring
      rw [h4]
      exact Nat.add_le_add h1 (Nat.add_le_add h1 (Nat.add_le_add h2 h3))
    have h4_le_B2 : 4 ≤ B ^ 2 := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ B ^ 2 := Nat.pow_le_pow_left hB_ge2 2
    calc (filterM (fun e ↦ IndepQuery.ask {e}) es).countQueries oracle +
          ((matroidGreedySelect es').countQueries oracle +
            ((importantRec es' r₀ k m Xlist).countQueries oracle +
              (findFirstM (isFTBCandidateAlg r₀ k) cands).countQueries oracle))
        ≤ es.length + (es.length + ((es.length + 1) * B ^ (2 * r ^ 3) +
            B ^ (5 * (k + 1) * r ^ 4))) :=
          Nat.add_le_add hq1 (Nat.add_le_add hq2 (Nat.add_le_add hq4 hq5))
      _ ≤ (es.length + 1) * (4 * B ^ (5 * (k + 1) * r ^ 4)) := hsum_step
      _ ≤ (es.length + 1) * (B ^ 2 * B ^ (5 * (k + 1) * r ^ 4)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4_le_B2)
      _ = (es.length + 1) * B ^ (5 * (k + 1) * r ^ 4 + 2) := by
          rw [← pow_add, Nat.add_comm 2]
      _ ≤ (es.length + 1) * B ^ (7 * (k + 1) * r ^ 4) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h5_plus2)

/-- Asymptotic form of Theorem 1 (`thm:fpt`): for `1 ≤ k` and `2 ≤ r`, `ftbFPTAlg` makes at most
`(k * r) ^ (42 * k * r ^ 4) * (n + 1)` independence oracle queries. -/
theorem countQueries_ftbFPTAlg_asymptotic [DecidableEq α] {M : Matroid α} [M.Finite]
    {oracle : {ι : Type} → IndepQuery α ι → ι} (horacle : IndepQuery.ImplementsMatroid oracle M)
    {es : List α} (hEnd : es.Nodup) (hE : es.toFinset = M.E) {r k : ℕ}
    (hk : 1 ≤ k) (hr2 : 2 ≤ r) (hMr : M.rank ≤ r) :
    (ftbFPTAlg es k).countQueries oracle ≤
      (k * r) ^ (42 * k * r ^ 4) * (es.length + 1) := by
  have h1 := countQueries_ftbFPTAlg_le horacle hEnd hE (by omega) hMr k
  have hkr2 : 2 ≤ k * r := by
    calc 2 = 1 * 2 := rfl
      _ ≤ k * r := Nat.mul_le_mul hk hr2
  have hbase : 2 * (k + 1) * r ≤ (k * r) ^ 3 := by
    have hk1 : k + 1 ≤ 2 * k := by omega
    have h4 : 4 ≤ (k * r) ^ 2 := by nlinarith
    calc 2 * (k + 1) * r ≤ 2 * (2 * k) * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 hk1)
      _ = 4 * (k * r) := by ring
      _ ≤ (k * r) ^ 2 * (k * r) := Nat.mul_le_mul_right _ h4
      _ = (k * r) ^ 3 := by ring
  have hexp : 3 * (7 * (k + 1) * r ^ 4) ≤ 42 * k * r ^ 4 := by
    have hk1 : k + 1 ≤ 2 * k := by omega
    calc 3 * (7 * (k + 1) * r ^ 4) = 21 * (k + 1) * r ^ 4 := by ring
      _ ≤ 21 * (2 * k) * r ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 21 hk1)
      _ = 42 * k * r ^ 4 := by ring
  rw [Nat.mul_comm ((k * r) ^ _)]
  refine h1.trans (Nat.mul_le_mul_left _ ?_)
  calc (2 * (k + 1) * r) ^ (7 * (k + 1) * r ^ 4)
      ≤ ((k * r) ^ 3) ^ (7 * (k + 1) * r ^ 4) := Nat.pow_le_pow_left hbase _
    _ = (k * r) ^ (3 * (7 * (k + 1) * r ^ 4)) := by rw [← pow_mul]
    _ ≤ (k * r) ^ (42 * k * r ^ 4) := Nat.pow_le_pow_right (by omega) hexp

end FPTAlgorithm

end Papers.arxiv_2506_22010
