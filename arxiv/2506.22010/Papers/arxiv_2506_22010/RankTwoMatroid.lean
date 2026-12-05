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

public import Papers.arxiv_2506_22010.PartitionMatroid

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Combinatorics.Matroid.Loop
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Rank-at-Most-Two Matroids: Quadratic Weighted Fault-Tolerant Basis Algorithm

Formalization of Corollary 1 (`cor:poly-rank`) of Matthias Bentert, Fedor V. Fomin, Petr A.
Golovach, and Laure Morelle, *Fault-Tolerant Matroid Bases* (`arXiv:2506.22010`).

## Main definitions

- `findCollinearRep`, `partitionCollinearAlg`: independence-oracle partitioning of nonloops into
  collinearity classes.
- `rankLeTwoWFTBAlg`: complete independence-oracle algorithm solving
  `Weighted Fault-Tolerant Basis` on matroids of rank at most two.

## Main results

- `rankLeTwoWFTBAlg_spec` (`cor:poly-rank`, correctness & optimality): returns a minimum-weight
  `k`-fault-tolerant basis if one exists and `none` otherwise.
- `countQueries_rankLeTwoWFTBAlg_le` and `rankLeTwoWFTBAlg_hostTime_le` (`cor:poly-rank`,
  complexity): at most `n^2 + n` independence oracle queries and `2 * n^2 + n` host-side steps.
-/

public section

open Set Function Cslib Cslib.Query Cslib.Algorithms.Lean
open scoped Matroid

namespace Papers.arxiv_2506_22010

section RankAtMostTwo

variable {α : Type}

/-- Search `reps` for a collinear representative `r` of `e` (i.e., `¬ M.Indep {r, e}`). -/
def findCollinearRep [DecidableEq α] (e : α) : List α → FreeM (IndepQuery α) (Option α)
  | [] => pure none
  | r :: rs => do
    if ← IndepQuery.ask {r, e} then findCollinearRep e rs else pure (some r)

/-- Evaluation semantics of `findCollinearRep`. -/
private theorem eval_findCollinearRep [DecidableEq α]
    (oracle : {ι : Type} → IndepQuery α ι → ι) (e : α) (reps : List α) :
    match (findCollinearRep e reps).eval oracle with
    | none => ∀ r ∈ reps, oracle (.indep {r, e}) = true
    | some r => r ∈ reps ∧ oracle (.indep {r, e}) = false := by
  induction reps with
  | nil => simp [findCollinearRep]
  | cons r rs ih =>
    simp only [findCollinearRep, FreeM.eval_bind]
    split_ifs with hr
    · rw [IndepQuery.eval_ask] at hr
      cases hrec : (findCollinearRep e rs).eval oracle with
      | none =>
        rw [hrec] at ih
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hr
        · exact ih x hx'
      | some r' =>
        rw [hrec] at ih
        exact ⟨List.mem_cons_of_mem r ih.1, ih.2⟩
    · rw [IndepQuery.eval_ask] at hr
      have hrf : oracle (.indep {r, e}) = false := Bool.eq_false_iff.mpr hr
      simp only [FreeM.eval_pure]
      exact ⟨by simp, hrf⟩

/-- Query-count bound for `findCollinearRep`. -/
private theorem countQueries_findCollinearRep_le [DecidableEq α]
    (oracle : {ι : Type} → IndepQuery α ι → ι) (e : α) (reps : List α) :
    (findCollinearRep e reps).countQueries oracle ≤ reps.length := by
  induction reps with
  | nil => simp [findCollinearRep]
  | cons r rs ih =>
    simp only [findCollinearRep, FreeM.countQueries_bind, List.length_cons]
    have h1 : (IndepQuery.ask ({r, e} : Finset α)).countQueries oracle = 1 := by simp
    rw [h1]
    split_ifs
    · omega
    · simp only [FreeM.countQueries_pure]; omega

/-- Partition a loopless list `es'` into collinearity classes, returning `(reps, part)` where
`reps` contains one representative per class and `part e` is the representative collinear
with `e`. -/
def partitionCollinearAlg [DecidableEq α] (es' : List α) :
    FreeM (IndepQuery α) (List α × (α → α)) :=
  es'.foldlM (fun st e ↦ do
    match ← findCollinearRep e st.1 with
    | some r => pure (st.1, fun x ↦ if x = e then r else st.2 x)
    | none => pure (e :: st.1, fun x ↦ if x = e then e else st.2 x)) ([], id)

/-- **Corollary 1 (`cor:poly-rank`) Algorithm**: Solve `Weighted Fault-Tolerant Basis` on any
matroid `M` of rank at most `2` given by an independence oracle `IndepQuery α` on ground list `es`
with weights `w : α → ℕ`. -/
def rankLeTwoWFTBAlg [DecidableEq α] (w : α → ℕ) (k : ℕ) (es : List α) :
    FreeM (IndepQuery α) (Option (Finset α)) := do
  let es' ← filterM (fun e ↦ IndepQuery.ask {e}) es
  let (reps, part) ← partitionCollinearAlg es'
  pure (partitionMinWeightAlg part w (min reps.length 2) k es').ret

/-- Helper: collinearity on nonloops of a matroid is characterized by `¬ M.Indep {x, y}` when
`x ≠ y` (and holds trivially when `x = y`). -/
private theorem mem_closure_singleton_iff_not_indep_pair {M : Matroid α} {x y : α}
    (hx : M.IsNonloop x) (hy : M.IsNonloop y) :
    y ∈ M.closure {x} ↔ x = y ∨ ¬ M.Indep {x, y} := by
  by_cases hxy : x = y
  · subst hxy
    simp [M.mem_closure_self x hx.mem_ground]
  · simp only [hxy, false_or]
    have hny : y ∉ ({x} : Set α) := fun h ↦ hxy (Set.mem_singleton_iff.mp h).symm
    have hindx : M.Indep {x} := hx.indep
    have hpair : insert y {x} = ({x, y} : Set α) := Set.pair_comm y x
    rw [← hpair, hindx.insert_indep_iff_of_notMem hny]
    simp [hy.mem_ground]

/-- Helper: collinearity on nonloops is symmetric (`y ∈ M.closure {x} ↔ x ∈ M.closure {y}`). -/
private theorem mem_closure_singleton_symm {M : Matroid α} {x y : α}
    (hx : M.IsNonloop x) (hy : M.IsNonloop y) :
    y ∈ M.closure {x} ↔ x ∈ M.closure {y} := by
  rw [mem_closure_singleton_iff_not_indep_pair hx hy,
    mem_closure_singleton_iff_not_indep_pair hy hx, Set.pair_comm x y, eq_comm]

/-- Helper: `partitionCollinearAlg` invariants on a loopless list `es'`. -/
private theorem eval_partitionCollinearAlg_spec [DecidableEq α] {M : Matroid α}
    {oracle : {ι : Type} → IndepQuery α ι → ι} (horacle : IndepQuery.ImplementsMatroid oracle M)
    {es' : List α} (hEnd : es'.Nodup) (hnl : ∀ e ∈ es', M.IsNonloop e) :
    let res := (partitionCollinearAlg es').eval oracle
    res.1.Nodup ∧
      (∀ r ∈ res.1, r ∈ es') ∧
      (∀ r₁ ∈ res.1, ∀ r₂ ∈ res.1, r₁ ≠ r₂ → M.Indep {r₁, r₂}) ∧
      (∀ e ∈ es', res.2 e ∈ res.1 ∧ e ∈ M.closure {res.2 e}) ∧
      (∀ e ∈ es', ∀ e' ∈ es', res.2 e = res.2 e' ↔ e' ∈ M.closure {e}) := by
  have hinv : ∀ (L seen : List α) (reps : List α) (part : α → α),
      (L ++ seen).Nodup →
      (∀ e ∈ L, M.IsNonloop e) →
      (∀ e ∈ seen, M.IsNonloop e) →
      reps.Nodup →
      (∀ r ∈ reps, r ∈ seen) →
      (∀ r₁ ∈ reps, ∀ r₂ ∈ reps, r₁ ≠ r₂ → M.Indep {r₁, r₂}) →
      (∀ e ∈ seen, part e ∈ reps ∧ e ∈ M.closure {part e}) →
      let res := (L.foldlM (fun (st : List α × (α → α)) e ↦ do
        match ← findCollinearRep e st.1 with
        | some r => pure (st.1, fun x ↦ if x = e then r else st.2 x)
        | none => pure (e :: st.1, fun x ↦ if x = e then e else st.2 x)) (reps, part)).eval oracle
      res.1.Nodup ∧
        (∀ r ∈ res.1, r ∈ L ++ seen) ∧
        (∀ r₁ ∈ res.1, ∀ r₂ ∈ res.1, r₁ ≠ r₂ → M.Indep {r₁, r₂}) ∧
        (∀ e ∈ L ++ seen, res.2 e ∈ res.1 ∧ e ∈ M.closure {res.2 e}) := by
    intro L
    induction L with
    | nil =>
      intro seen reps part _ _ _ hrnd hrsub hrind hseen
      exact ⟨hrnd, hrsub, hrind, hseen⟩
    | cons e rest ih =>
      intro seen reps part hnd hLnl hsnl hrnd hrsub hrind hseen
      have hnd' : (rest ++ e :: seen).Nodup := List.perm_middle.nodup_iff.mpr hnd
      have he_not_seen : e ∉ seen := by
        rw [List.cons_append, List.nodup_cons] at hnd
        exact fun h ↦ hnd.1 (List.mem_append_right rest h)
      have he_not_reps : e ∉ reps := fun h ↦ he_not_seen (hrsub e h)
      have henl : M.IsNonloop e := hLnl e (by simp)
      have hfind := eval_findCollinearRep oracle e reps
      simp only [List.foldlM_cons, FreeM.eval_bind]
      cases hres : (findCollinearRep e reps).eval oracle with
      | some r =>
        rw [hres] at hfind
        simp only [FreeM.eval_pure]
        have hr_seen : r ∈ seen := hrsub r hfind.1
        have hrnl : M.IsNonloop r := hsnl r hr_seen
        have hnot_ind : ¬ M.Indep ({r, e} : Set α) := by
          intro hind
          have htrue : oracle (.indep {r, e}) = true :=
            (horacle {r, e}).mpr (by simpa [Finset.coe_insert, Finset.coe_singleton] using hind)
          exact Bool.false_ne_true (hfind.2.symm.trans htrue)
        have he_cl_r : e ∈ M.closure {r} :=
          (mem_closure_singleton_iff_not_indep_pair hrnl henl).mpr (Or.inr hnot_ind)
        have hih := ih (e :: seen) reps (fun x ↦ if x = e then r else part x) hnd'
          (fun x hx ↦ hLnl x (by simp [hx]))
          (fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ henl) (hsnl x))
          hrnd (fun x hx ↦ List.mem_cons_of_mem e (hrsub x hx)) hrind
          (fun x hx ↦ by
            rcases List.mem_cons.mp hx with rfl | hx'
            · simp [hfind.1, he_cl_r]
            · have hxe : x ≠ e := fun h ↦ he_not_seen (h ▸ hx')
              simp [hxe, hseen x hx'])
        refine ⟨hih.1, fun x hx ↦ List.perm_middle.mem_iff.mp (hih.2.1 x hx),
          hih.2.2.1, fun x hx ↦ hih.2.2.2 x (List.perm_middle.mem_iff.mpr hx)⟩
      | none =>
        rw [hres] at hfind
        simp only [FreeM.eval_pure]
        have hind_all : ∀ r ∈ reps, M.Indep ({r, e} : Set α) := fun r hr ↦ by
          have := (horacle {r, e}).mp (hfind r hr)
          simpa [Finset.coe_insert, Finset.coe_singleton] using this
        have hih := ih (e :: seen) (e :: reps) (fun x ↦ if x = e then e else part x) hnd'
          (fun x hx ↦ hLnl x (by simp [hx]))
          (fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ henl) (hsnl x))
          (List.nodup_cons.mpr ⟨he_not_reps, hrnd⟩)
          (fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ List.mem_cons_self)
            (fun hx' ↦ List.mem_cons_of_mem e (hrsub x hx')))
          (fun r₁ hr₁ r₂ hr₂ hne ↦ by
            rcases List.mem_cons.mp hr₁ with rfl | hr₁' <;>
            rcases List.mem_cons.mp hr₂ with rfl | hr₂'
            · exact absurd rfl hne
            · rw [Set.pair_comm]; exact hind_all r₂ hr₂'
            · exact hind_all r₁ hr₁'
            · exact hrind r₁ hr₁' r₂ hr₂' hne)
          (fun x hx ↦ by
            rcases List.mem_cons.mp hx with rfl | hx'
            · simp [M.mem_closure_self x henl.mem_ground]
            · have hxe : x ≠ e := fun h ↦ he_not_seen (h ▸ hx')
              simp only [hxe, ↓reduceIte]
              exact ⟨List.mem_cons_of_mem e (hseen x hx').1, (hseen x hx').2⟩)
        refine ⟨hih.1, fun x hx ↦ List.perm_middle.mem_iff.mp (hih.2.1 x hx),
          hih.2.2.1, fun x hx ↦ hih.2.2.2 x (List.perm_middle.mem_iff.mpr hx)⟩
  have hbase := hinv es' [] [] id (by simpa using hEnd) hnl (by simp) List.nodup_nil (by simp)
    (by simp) (by simp)
  simp only [List.append_nil] at hbase
  obtain ⟨hrnd, hrsub, hrind, hpart⟩ := hbase
  refine ⟨hrnd, hrsub, hrind, hpart, fun e he e' he' ↦ ?_⟩
  let part := ((partitionCollinearAlg es').eval oracle).2
  have h1 := hpart e he
  have h2 := hpart e' he'
  have hnl_e : M.IsNonloop e := hnl e he
  have hnl_e' : M.IsNonloop e' := hnl e' he'
  have hnl_pe : M.IsNonloop (part e) := hnl _ (hrsub _ h1.1)
  have hnl_pe' : M.IsNonloop (part e') := hnl _ (hrsub _ h2.1)
  have hcl_eq_of_mem : ∀ {a b : α}, M.IsNonloop a → M.IsNonloop b →
      b ∈ M.closure {a} → M.closure {b} = M.closure {a} := by
    intro a b ha hb hba
    refine le_antisymm ?_ ?_
    · exact (M.closure_subset_closure (Set.singleton_subset_iff.mpr hba)).trans_eq
        (M.closure_closure _)
    · have hab := (mem_closure_singleton_symm ha hb).mp hba
      exact (M.closure_subset_closure (Set.singleton_subset_iff.mpr hab)).trans_eq
        (M.closure_closure _)
  constructor
  · intro heq
    change part e = part e' at heq
    have hcl_e : M.closure {e} = M.closure {part e} := hcl_eq_of_mem hnl_pe hnl_e h1.2
    rw [hcl_e, heq]
    exact h2.2
  · intro he'_cl_e
    by_contra hne
    have hind : M.Indep ({part e, part e'} : Set α) := hrind (part e) h1.1 (part e') h2.1 hne
    have hcl_e : M.closure {e} = M.closure {part e} := hcl_eq_of_mem hnl_pe hnl_e h1.2
    have he'_cl_pe : e' ∈ M.closure {part e} := hcl_e ▸ he'_cl_e
    have hcl_pe' : M.closure {part e'} = M.closure {part e} :=
      (hcl_eq_of_mem hnl_pe' hnl_e' h2.2).symm.trans (hcl_eq_of_mem hnl_pe hnl_e' he'_cl_pe)
    have hpe'_in : part e' ∈ M.closure {part e} :=
      hcl_pe' ▸ M.mem_closure_self (part e') hnl_pe'.mem_ground
    have hnot_ind :=
      ((mem_closure_singleton_iff_not_indep_pair hnl_pe hnl_pe').mp hpe'_in).resolve_left hne
    exact hnot_ind hind

/-- Query-count bound for `partitionCollinearAlg`: at most `es'.length ^ 2` queries. -/
private theorem countQueries_partitionCollinearAlg_le [DecidableEq α]
    (oracle : {ι : Type} → IndepQuery α ι → ι) (es' : List α) :
    (partitionCollinearAlg es').countQueries oracle ≤ es'.length ^ 2 := by
  have hinv : ∀ (L : List α) (reps : List α) (part : α → α),
      (L.foldlM (fun (st : List α × (α → α)) e ↦ do
        match ← findCollinearRep e st.1 with
        | some r => pure (st.1, fun x ↦ if x = e then r else st.2 x)
        | none => pure (e :: st.1, fun x ↦ if x = e then e else st.2 x))
          (reps, part)).countQueries oracle ≤ L.length * (reps.length + L.length) := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons e rest ih =>
      intro reps part
      simp only [List.foldlM_cons, FreeM.countQueries_bind, List.length_cons]
      have hq1 := countQueries_findCollinearRep_le oracle e reps
      cases hres : (findCollinearRep e reps).eval oracle with
      | some r =>
        rw [FreeM.eval_bind, hres, FreeM.eval_pure]
        simp only [FreeM.countQueries_pure, Nat.add_zero]
        have hq2 := ih reps (fun x ↦ if x = e then r else part x)
        nlinarith
      | none =>
        rw [FreeM.eval_bind, hres, FreeM.eval_pure]
        simp only [FreeM.countQueries_pure, Nat.add_zero]
        have hq2 := ih (e :: reps) (fun x ↦ if x = e then e else part x)
        simp only [List.length_cons] at hq2
        nlinarith
  have h := hinv es' [] id
  simpa [partitionCollinearAlg, pow_two] using h

/-- **Corollary 1 (`cor:poly-rank`, Query Complexity Bound)**: `rankLeTwoWFTBAlg` makes at most
`es.length ^ 2 + es.length` (i.e. `O(n^2)`) independence oracle queries. -/
theorem countQueries_rankLeTwoWFTBAlg_le [DecidableEq α]
    (oracle : {ι : Type} → IndepQuery α ι → ι) (w : α → ℕ) (k : ℕ) (es : List α) :
    (rankLeTwoWFTBAlg w k es).countQueries oracle ≤ es.length ^ 2 + es.length := by
  simp only [rankLeTwoWFTBAlg, FreeM.countQueries_bind, FreeM.countQueries_pure, Nat.add_zero]
  have hq1 : (filterM (fun e ↦ IndepQuery.ask {e}) es).countQueries oracle ≤ es.length := by
    simpa using countQueries_filterM_le oracle (fun e ↦ IndepQuery.ask {e}) 1 (fun _ ↦ by simp) es
  let es' := (filterM (fun e ↦ IndepQuery.ask {e}) es).eval oracle
  have hes'_len : es'.length ≤ es.length := by
    rw [show es' = es.filter (fun e ↦ oracle (.indep {e})) by
      simpa [es'] using eval_filterM oracle (fun e ↦ IndepQuery.ask {e}) es]
    exact List.length_filter_le _ _
  have hq2 : (partitionCollinearAlg es').countQueries oracle ≤ es.length ^ 2 :=
    (countQueries_partitionCollinearAlg_le oracle es').trans (Nat.pow_le_pow_left hes'_len 2)
  dsimp only [es'] at hq2
  omega

/-- **Corollary 1 (`cor:poly-rank`, Correctness & Optimality)**: For any finite matroid `M` of
rank at most `2` on nodup ground list `es`, any independence oracle implementing `M`, any weights
`w : α → ℕ`, and any `k : ℕ`:
- if `(rankLeTwoWFTBAlg w k es).eval oracle = some B`, then `IsWeightedFaultTolerantBasis M w k B`;
- if `(rankLeTwoWFTBAlg w k es).eval oracle = none`, then `M` has no `k`-fault-tolerant basis. -/
theorem rankLeTwoWFTBAlg_spec [DecidableEq α] {M : Matroid α} [M.Finite]
    {oracle : {ι : Type} → IndepQuery α ι → ι} (horacle : IndepQuery.ImplementsMatroid oracle M)
    {es : List α} (hEnd : es.Nodup) (hE : es.toFinset = M.E) (hr2 : M.rank ≤ 2)
    (w : α → ℕ) (k : ℕ) :
    match (rankLeTwoWFTBAlg w k es).eval oracle with
    | some B => IsWeightedFaultTolerantBasis M w k B
    | none => ¬ HasFaultTolerantBasis M k := by
  have : M.removeLoops.Finite := ⟨M.ground_finite.subset fun e he ↦ by
    rw [Matroid.removeLoops_ground_eq] at he; exact he.mem_ground⟩
  have hnl_eq : {e | M.IsNonloop e} = M.E \ M.loops := by
    ext e
    simp only [mem_ofPred_eq, mem_sdiff]
    exact ⟨fun h ↦ ⟨h.mem_ground, h.not_isLoop⟩,
      fun ⟨heE, hnloop⟩ ↦ (M.isLoop_or_isNonloop e heE).resolve_left hnloop⟩
  have heRk_rm : ∀ T, M.removeLoops.eRk T = M.eRk T := fun T ↦ by
    rw [Matroid.removeLoops, Matroid.restrict_eRk_eq', hnl_eq]
    have hEq : T ∩ (M.E \ M.loops) = (T ∩ M.E) \ M.loops := by ext x; simp; tauto
    rw [hEq, M.eRk_eq_eRk_sdiff_eRk_le_zero _ (by simp), M.eRk_inter_ground]
  have heRank_rm : M.removeLoops.eRank = M.eRank := by
    rw [Matroid.eRank_def, heRk_rm, Matroid.removeLoops_ground_eq, hnl_eq,
      M.eRk_eq_eRk_sdiff_eRk_le_zero _ (by simp), M.eRk_ground]
  have hrank_rm : M.removeLoops.rank = M.rank := by
    rw [Matroid.rank_def, Matroid.rank_def, heRank_rm]
  simp only [rankLeTwoWFTBAlg, FreeM.eval_bind, FreeM.eval_pure]
  let es' := (filterM (fun e ↦ IndepQuery.ask {e}) es).eval oracle
  have hes'_eq : es' = es.filter (fun e ↦ oracle (.indep {e})) := by
    simpa [es'] using eval_filterM oracle (fun e ↦ IndepQuery.ask {e}) es
  have hes'_nd : es'.Nodup := hes'_eq ▸ hEnd.filter _
  have hes'_ground : (es'.toFinset : Set α) = M.removeLoops.E := by
    ext e
    rw [hes'_eq, Finset.mem_coe, List.mem_toFinset, List.mem_filter, Matroid.removeLoops_ground_eq]
    simp only [mem_ofPred_eq]
    have hor : oracle (.indep {e}) = true ↔ M.Indep ({e} : Set α) := by simpa using horacle {e}
    rw [hor, Matroid.indep_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦
      ⟨List.mem_toFinset.mp (Finset.mem_coe.mp (hE.symm ▸ h.mem_ground)), h⟩⟩
  have hnl_es' : ∀ e ∈ es', M.IsNonloop e := fun e he ↦ by
    have : e ∈ M.removeLoops.E := hes'_ground ▸ Finset.mem_coe.mpr (List.mem_toFinset.mpr he)
    rwa [Matroid.removeLoops_ground_eq] at this
  let pc := (partitionCollinearAlg es').eval oracle
  have hpc := eval_partitionCollinearAlg_spec horacle hes'_nd hnl_es'
  obtain ⟨hrnd, hrsub, hrind, hpart, hpart_iff⟩ := hpc
  change pc.1.Nodup at hrnd
  change ∀ r ∈ pc.1, r ∈ es' at hrsub
  change ∀ r₁ ∈ pc.1, ∀ r₂ ∈ pc.1, r₁ ≠ r₂ → M.Indep {r₁, r₂} at hrind
  change ∀ e ∈ es', pc.2 e ∈ pc.1 ∧ e ∈ M.closure {pc.2 e} at hpart
  let E' : Set α := (es'.toFinset : Set α)
  let ι := Option {r // r ∈ pc.1}
  have : Finite ι := inferInstance
  let partSub : α → ι := fun e ↦
    if h : pc.2 e ∈ pc.1 then some ⟨pc.2 e, h⟩ else none
  have hpartSub_congr : ∀ x ∈ es', ∀ y ∈ es', pc.2 x = pc.2 y ↔ partSub x = partSub y := by
    intro x hx y hy
    have h1 : pc.2 x ∈ pc.1 := (hpart x hx).1
    have h2 : pc.2 y ∈ pc.1 := (hpart y hy).1
    simp only [partSub, h1, h2, ↓reduceDIte]
    exact ⟨fun h ↦ by simp [h], fun h ↦ by simpa using congrArg (Option.map Subtype.val) h⟩
  have halg_eq : (partitionMinWeightAlg pc.2 w (min pc.1.length 2) k es').ret =
      (partitionMinWeightAlg partSub w (min pc.1.length 2) k es').ret :=
    partitionMinWeightAlg_ret_congr w (min pc.1.length 2) k es' hpartSub_congr
  rw [halg_eq]
  let P := fiberPartition E' partSub
  let hP := fiberPartition_pairwise_disjoint E' partSub
  let hcov := fiberPartition_cover E' partSub
  let M' := Matroid.partitionMatroid E' P (fun _ ↦ 1) hP
  let r_eff := min pc.1.length 2
  have hr_eff_eq : M.rank = r_eff := by
    dsimp only [r_eff]
    cases hreps : pc.1 with
    | nil =>
      simp only [List.length_nil, Nat.zero_min]
      have hemp : M.removeLoops.E = ∅ := by
        rw [← hes'_ground]
        ext e
        simp only [Finset.mem_coe, List.mem_toFinset, mem_empty_iff_false, iff_false]
        intro he
        have := (hpart e he).1
        simp [hreps] at this
      have he0 : M.removeLoops.eRank = 0 := by rw [Matroid.eRank_def, hemp, Matroid.eRk_empty]
      rw [← hrank_rm, Matroid.rank_def, he0]; rfl
    | cons r₀ tl =>
      cases htl : tl with
      | nil =>
        simp only [List.length_cons, List.length_nil]
        have hr₀_mem : r₀ ∈ es' := hrsub r₀ (by simp [hreps])
        have hr₀_nl : M.IsNonloop r₀ := hnl_es' r₀ hr₀_mem
        have hge1 : 1 ≤ M.rank := by
          rw [← Nat.cast_le (α := ℕ∞), M.cast_rank_eq, Nat.cast_one]
          calc (1 : ℕ∞) = ({r₀} : Set α).encard := by simp
            _ = M.eRk {r₀} := hr₀_nl.indep.eRk_eq_encard.symm
            _ ≤ M.eRank := M.eRk_le_eRank _
        have hle1 : M.rank ≤ 1 := by
          rw [← hrank_rm, ← Nat.cast_le (α := ℕ∞), M.removeLoops.cast_rank_eq, Nat.cast_one]
          have hsub_cl : M.removeLoops.E ⊆ M.closure {r₀} := by
            intro e he
            have he' : e ∈ es' := List.mem_toFinset.mp (Finset.mem_coe.mp (hes'_ground.symm ▸ he))
            have hpe := hpart e he'
            have hpe_eq : pc.2 e = r₀ := by simpa [hreps, htl] using hpe.1
            exact hpe_eq ▸ hpe.2
          calc M.removeLoops.eRank = M.eRk M.removeLoops.E := by rw [Matroid.eRank_def, heRk_rm]
            _ ≤ M.eRk (M.closure {r₀}) := M.eRk_mono hsub_cl
            _ = M.eRk {r₀} := M.eRk_closure_eq _
            _ = 1 := hr₀_nl.indep.eRk_eq_encard.trans (by simp)
        omega
      | cons r₁ rest =>
        simp only [List.length_cons]
        have hnd' : (r₀ :: r₁ :: rest).Nodup := by rwa [hreps, htl] at hrnd
        have hne : r₀ ≠ r₁ := fun h ↦ (List.nodup_cons.mp hnd').1 (h ▸ List.mem_cons_self)
        have hind : M.Indep ({r₀, r₁} : Set α) :=
          hrind r₀ (by simp [hreps]) r₁ (by simp [hreps, htl]) hne
        have hge2 : 2 ≤ M.rank := by
          rw [← Nat.cast_le (α := ℕ∞), M.cast_rank_eq]
          calc (2 : ℕ∞) = ({r₀, r₁} : Set α).encard := (Set.encard_pair hne).symm
            _ = M.eRk {r₀, r₁} := hind.eRk_eq_encard.symm
            _ ≤ M.eRank := M.eRk_le_eRank _
        omega
  have heRk_iff : ∀ Y : Set α, Y ⊆ E' → (M.eRk Y = M.eRank ↔ (r_eff : ℕ∞) ≤ M'.eRk Y) := by
    intro Y hYE'
    have hM_eRank : M.eRank = (r_eff : ℕ∞) := by rw [← M.cast_rank_eq, hr_eff_eq]
    rw [hM_eRank]
    have hM_le : M.eRk Y ≤ (r_eff : ℕ∞) := hM_eRank ▸ M.eRk_le_eRank Y
    have hge_iff : M.eRk Y = (r_eff : ℕ∞) ↔ (r_eff : ℕ∞) ≤ M.eRk Y :=
      ⟨le_of_eq ∘ Eq.symm, fun h ↦ le_antisymm hM_le h⟩
    rw [hge_iff]
    classical
    cases nonempty_fintype ι
    rw [← M'.cast_rk_eq (M'.isRkFinite_set Y), Nat.cast_le,
      partitionMatroid_one_rk_eq hP hcov hYE']
    have hncY : {i : ι | (Y ∩ P i).Nonempty}.ncard =
        (Finset.univ.filter fun i : ι ↦ (Y ∩ P i).Nonempty).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext i; simp
    rw [hncY]
    have hr_eff_le2 : r_eff ≤ 2 := Nat.min_le_right _ _
    interval_cases r_eff
    · simp
    · simp only [Nat.cast_one]
      have h1 : (1 : ℕ∞) ≤ M.eRk Y ↔ Y.Nonempty := by
        constructor
        · intro h
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty.mp hemp, M.eRk_empty] at h
          exact absurd h (by decide)
        · rintro ⟨x, hx⟩
          have hxnl : M.IsNonloop x := hnl_es' x (List.mem_toFinset.mp (hYE' hx))
          calc (1 : ℕ∞) = M.eRk {x} := (hxnl.indep.eRk_eq_encard.trans (by simp)).symm
            _ ≤ M.eRk Y := M.eRk_mono (Set.singleton_subset_iff.mpr hx)
      have h2 : 1 ≤ (Finset.univ.filter fun i : ι ↦ (Y ∩ P i).Nonempty).card ↔ Y.Nonempty := by
        rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero, Finset.filter_nonempty_iff]
        constructor
        · rintro ⟨i, _, x, hxY, _⟩; exact ⟨x, hxY⟩
        · rintro ⟨x, hxY⟩
          exact ⟨partSub x, Finset.mem_univ _, x, hxY,
            mem_fiberPartition_iff.mpr ⟨hYE' hxY, rfl⟩⟩
      exact h1.trans h2.symm
    · have h1 : ((2 : ℕ) : ℕ∞) ≤ M.eRk Y ↔
          ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y ∧ M.Indep ({x, y} : Set α) := by
        constructor
        · intro h
          obtain ⟨I, hIY⟩ := M.exists_isBasis' Y
          have hIcard : ((2 : ℕ) : ℕ∞) ≤ I.encard := by
            rwa [← hIY.indep.eRk_eq_encard, hIY.eRk_eq_eRk]
          obtain ⟨J, hJI, hJcard⟩ := Set.exists_subset_encard_eq hIcard
          obtain ⟨x, y, hxy, rfl⟩ := Set.encard_eq_two.mp hJcard
          exact ⟨x, hIY.subset (hJI (by simp)), y, hIY.subset (hJI (by simp)), hxy,
            hIY.indep.subset hJI⟩
        · rintro ⟨x, hxY, y, hyY, hne, hind⟩
          calc ((2 : ℕ) : ℕ∞) = ({x, y} : Set α).encard := (Set.encard_pair hne).symm
            _ = M.eRk {x, y} := hind.eRk_eq_encard.symm
            _ ≤ M.eRk Y := M.eRk_mono (Set.pair_subset hxY hyY)
      have h2 : (∃ x ∈ Y, ∃ y ∈ Y, x ≠ y ∧ M.Indep ({x, y} : Set α)) ↔
          (∃ x ∈ Y, ∃ y ∈ Y, partSub x ≠ partSub y) := by
        refine exists_congr fun x ↦ and_congr_right fun hxY ↦
          exists_congr fun y ↦ and_congr_right fun hyY ↦ ?_
        have hx' : x ∈ es' := List.mem_toFinset.mp (hYE' hxY)
        have hy' : y ∈ es' := List.mem_toFinset.mp (hYE' hyY)
        have hps : (partSub x ≠ partSub y) ↔ ¬ pc.2 x = pc.2 y :=
          not_congr (hpartSub_congr x hx' y hy').symm
        rw [hps, hpart_iff x hx' y hy',
          mem_closure_singleton_iff_not_indep_pair (hnl_es' x hx') (hnl_es' y hy')]
        tauto
      have h3 : (∃ x ∈ Y, ∃ y ∈ Y, partSub x ≠ partSub y) ↔
          2 ≤ (Finset.univ.filter fun i : ι ↦ (Y ∩ P i).Nonempty).card := by
        rw [Nat.succ_le_iff, Finset.one_lt_card_iff]
        constructor
        · rintro ⟨x, hxY, y, hyY, hne⟩
          exact ⟨partSub x, partSub y,
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, x, hxY, mem_fiberPartition_iff.mpr ⟨hYE' hxY, rfl⟩⟩,
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, y, hyY, mem_fiberPartition_iff.mpr ⟨hYE' hyY, rfl⟩⟩,
            hne⟩
        · rintro ⟨i, j, hi, hj, hij⟩
          obtain ⟨x, hxY, hxP⟩ := (Finset.mem_filter.mp hi).2
          obtain ⟨y, hyY, hyP⟩ := (Finset.mem_filter.mp hj).2
          rw [mem_fiberPartition_iff] at hxP hyP
          exact ⟨x, hxY, y, hyY, by rwa [hxP.2, hyP.2]⟩
      exact h1.trans (h2.trans h3)
  have hspan_iff : ∀ B : Set α,
      IsFaultTolerantSpanning M.removeLoops k B ↔ IsRankAtLeastFaultTolerant M' r_eff k B := by
    intro B
    rw [isFaultTolerantSpanning_iff, isRankAtLeastFaultTolerant_iff,
      Matroid.partitionMatroid_ground]
    dsimp only [E']
    rw [hes'_ground]
    refine and_congr_right fun hBE' ↦ forall₂_congr fun F hFB ↦ imp_congr_right fun _ ↦ ?_
    rw [heRk_rm, heRank_rm]
    have hBE'' : B ⊆ E' := by dsimp only [E']; rwa [hes'_ground]
    exact heRk_iff (B \ F) (sdiff_subset.trans hBE'')
  have hspec := partitionMinWeightAlg_spec partSub w r_eff k es'
  change match (partitionMinWeightAlg partSub w r_eff k es').ret with
    | some B => IsWeightedFaultTolerantBasis M w k B
    | none => ¬ HasFaultTolerantBasis M k
  cases hres : (partitionMinWeightAlg partSub w r_eff k es').ret with
  | none =>
    dsimp only
    rw [hres] at hspec
    rw [hasFaultTolerantBasis_iff]
    rintro ⟨B, hB⟩
    have hB' : IsFaultTolerantBasis M.removeLoops k B :=
      isFaultTolerantBasis_removeLoops_iff.mpr hB
    exact hspec B ((hspan_iff B).mp hB'.spanning)
  | some B =>
    dsimp only
    rw [hres] at hspec
    obtain ⟨hBft, hBmin⟩ := isMinWeightRankAtLeastFaultTolerant_iff.mp hspec
    have hBsp_rm : IsFaultTolerantSpanning M.removeLoops k (B : Set α) := (hspan_iff B).mpr hBft
    have hBsp : IsFaultTolerantSpanning M k (B : Set α) := by
      rw [isFaultTolerantSpanning_iff] at hBsp_rm ⊢
      refine ⟨hBsp_rm.1.trans (by rw [Matroid.removeLoops_ground_eq]; exact fun _ h ↦ h.mem_ground),
        fun F hFB hFk ↦ ?_⟩
      simpa [heRk_rm, heRank_rm] using hBsp_rm.2 F hFB hFk
    rw [isWeightedFaultTolerantBasis_iff]
    refine ⟨hBsp, fun B' hB'sp ↦ ?_⟩
    have hdiff_sp : IsFaultTolerantSpanning M.removeLoops k ((B' : Set α) \ M.loops) := by
      have h1 := hB'sp.diff_loops
      rw [isFaultTolerantSpanning_iff] at h1 ⊢
      refine ⟨?_, fun F hF hFk ↦ by simpa [heRk_rm, heRank_rm] using h1.2 F hF hFk⟩
      rw [Matroid.removeLoops_ground_eq, hnl_eq]
      exact sdiff_subset_sdiff_left (isFaultTolerantSpanning_iff.mp hB'sp).1
    have hdiff_fin : ((B' : Set α) \ M.loops).Finite := (Finset.finite_toSet B').subset sdiff_subset
    have hle_diff : ∑ e ∈ B, w e ≤ ∑ e ∈ hdiff_fin.toFinset, w e :=
      hBmin hdiff_fin.toFinset ((hspan_iff _).mp (by rwa [hdiff_fin.coe_toFinset]))
    have hsub_B' : hdiff_fin.toFinset ⊆ B' := fun e he ↦
      Finset.mem_coe.mp (sdiff_subset (hdiff_fin.mem_toFinset.mp he))
    exact hle_diff.trans (Finset.sum_le_sum_of_subset hsub_B')

/-- **Corollary 1 (`cor:poly-rank`, Host Time Bound)**: After the `O(n^2)` oracle preprocessing
phase in `rankLeTwoWFTBAlg`, the call to `partitionMinWeightAlg` runs in time at most
`2 * es.length ^ 2 + es.length`. -/
theorem rankLeTwoWFTBAlg_hostTime_le [DecidableEq α]
    (oracle : {ι : Type} → IndepQuery α ι → ι) (w : α → ℕ) (k : ℕ) (es : List α) :
    let es' := (filterM (fun e ↦ IndepQuery.ask {e}) es).eval oracle
    let pc := (partitionCollinearAlg es').eval oracle
    (partitionMinWeightAlg pc.2 w (min pc.1.length 2) k es').time ≤
      2 * es.length ^ 2 + es.length := by
  let es' := (filterM (fun e ↦ IndepQuery.ask {e}) es).eval oracle
  have hes'_len : es'.length ≤ es.length := by
    rw [show es' = es.filter (fun e ↦ oracle (.indep {e})) by
      simpa [es'] using eval_filterM oracle (fun e ↦ IndepQuery.ask {e}) es]
    exact List.length_filter_le _ _
  have h1 := partitionMinWeightAlg_time_le ((partitionCollinearAlg es').eval oracle).2 w
    (min ((partitionCollinearAlg es').eval oracle).1.length 2) k es'
  have h2 : es'.length ^ 2 ≤ es.length ^ 2 := Nat.pow_le_pow_left hes'_len 2
  nlinarith

end RankAtMostTwo

end Papers.arxiv_2506_22010
