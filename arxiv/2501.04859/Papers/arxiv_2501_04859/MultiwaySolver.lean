/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, "ETH-Tight FPT Algorithm
   for Makespan Minimization on Uniform Machines", arXiv:2501.04859,
   https://arxiv.org/abs/2501.04859. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_04859/README.md.
-/

public import Papers.arxiv_2501_04859.Defs
public import Papers.arxiv_2501_04859.ModIP
public import Papers.arxiv_2501_04859.ConfigILP
public import Papers.arxiv_2501_04859.ConfigILPSolver
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Natural-Encoding Multiway Partitioning Solver (`main.tex:545-596`)

This module lifts the high-multiplicity configuration ILP solver `solveRawHMPartitionPad` back to
the natural-encoding `MultiwayPartitionInstance` via `rawDistinctSizes` and `rawAssignFromMatrix`.

## Main definitions

* `Papers.arxiv_2501_04859.rawDistinctSizes`, `Papers.arxiv_2501_04859.rawAssignFromMatrix`,
  `Papers.arxiv_2501_04859.solveRawMultiwayPad`.

## Main results

* `Papers.arxiv_2501_04859.solveRawMultiwayPad_spec`: exact soundness and completeness of
  `solveRawMultiwayPad` on any `MultiwayPartitionInstance`.
-/

public section

namespace Papers.arxiv_2501_04859

private theorem list_getD_eq_getElem {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length)
    (d : α) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-! ### 5. Natural-Encoding Multiway Partitioning Solver (`main.tex:545-596`) -/

/-- Extract the deduplicated list of distinct values from `ps : List ℕ` (preserving first
occurrence, expressed via a simple fold for Turing-machine polynomial-time certification). -/
@[expose]
def rawDistinctSizes (ps : List ℕ) : List ℕ :=
  ps.foldl (fun acc v => if acc.contains v then acc else acc ++ [v]) []

/-- Expand a multiplicity matrix `mat` (`m × d`) for distinct sizes `ds` into an explicit job
assignment `σ : List ℕ` (length `ps.length`, assigning each job `j` to a machine `< m`). -/
@[expose]
def rawAssignFromMatrix (ps ds : List ℕ) (mat : List (List ℕ)) : List ℕ :=
  (List.range ps.length).map fun j =>
    let pj := ps.getD j 0
    let k := ds.idxOf pj
    let rank := ((ps.take j).filter fun v => v == pj).length
    let machs := (List.range mat.length).flatMap fun i =>
      List.replicate (min ps.length ((mat.getD i []).getD k 0)) i
    machs.getD rank 0

/-- **Padded Natural-Encoding Multiway Partitioning Solver (`main.tex:545-596`)**:
groups jobs by distinct processing time, invokes `solveRawHMPartitionPad`, and expands the
resulting multiplicity matrix into an explicit job-to-machine assignment. -/
@[expose]
def solveRawMultiwayPad (raw : RawMultiwayInput) (pad : ℕ) : Option (List ℕ) :=
  let ps := raw.1
  let Ts := raw.2
  let ds := rawDistinctSizes ps
  let mults := ds.map fun v => ps.count v
  match solveRawHMPartitionPad ds mults Ts pad with
  | none => none
  | some mat => some (rawAssignFromMatrix ps ds mat)

/-- `rawDistinctSizes ps` is duplicate-free and contains the exact same elements as `ps`. -/
theorem rawDistinctSizes_spec (ps : List ℕ) :
    (rawDistinctSizes ps).Nodup ∧ ∀ v : ℕ, v ∈ rawDistinctSizes ps ↔ v ∈ ps := by
  have hgen : ∀ (l acc : List ℕ), acc.Nodup →
      let r := l.foldl (fun a v => if a.contains v then a else a ++ [v]) acc
      r.Nodup ∧ ∀ v : ℕ, v ∈ r ↔ v ∈ acc ∨ v ∈ l := by
    intro l
    induction l with
    | nil => intro acc hnd; exact ⟨hnd, fun v => by simp⟩
    | cons x rest ih =>
      intro acc hnd
      simp only [List.foldl_cons]
      by_cases hx : x ∈ acc
      · have hcont : acc.contains x = true := by simp [hx]
        simp only [hcont, ↓reduceIte]
        obtain ⟨h1, h2⟩ := ih acc hnd
        refine ⟨h1, fun v => ?_⟩
        rw [h2 v]
        simp only [List.mem_cons]
        exact ⟨fun h => h.elim Or.inl (fun hr => Or.inr (Or.inr hr)),
          fun h => h.elim Or.inl (fun h2 => h2.elim (fun heq => Or.inl (heq ▸ hx)) Or.inr)⟩
      · have hcont : acc.contains x = false := by simp [hx]
        simp only [hcont, Bool.false_eq_true, ↓reduceIte]
        have hnd' : (acc ++ [x]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hnd, List.nodup_singleton x, fun a ha b hb heq => by
            subst heq; exact hx ((List.mem_singleton.mp hb) ▸ ha)⟩
        obtain ⟨h1, h2⟩ := ih (acc ++ [x]) hnd'
        refine ⟨h1, fun v => ?_⟩
        rw [h2 v]
        simp only [List.mem_append, List.mem_cons]
        tauto
  obtain ⟨h1, h2⟩ := hgen ps [] List.nodup_nil
  simp only [List.not_mem_nil, false_or] at h2
  exact ⟨h1, h2⟩

/-- **Correctness of `solveRawMultiwayPad` (`main.tex:545-596`)**:
Whenever `pad` satisfies the configuration and ILP bounds of `I`, `solveRawMultiwayPad I.toRaw pad`
returns `some σL` with `σL.length = I.n`, `(∀ j, σL.getD j.val 0 < I.m)`, and
`I.IsFeasiblePartition (fun j => ⟨σL.getD j.val 0, ...⟩)` iff `I.IsFeasible`. -/
theorem solveRawMultiwayPad_spec (I : MultiwayPartitionInstance) {pad : ℕ}
    (hpad_cfg : (I.pMax ^ 4) ^ I.numDistinct ≤ pad)
    (hpad_W : (8 * (I.numDistinct + 1) * I.pMax ^ 4 *
        (I.pMax ^ 4 + I.pMax + I.numDistinct + 1) + 1) ^ (I.numDistinct + 1) ≤ pad)
    (hpad_T : I.m + 2 * (I.numDistinct + 1) * I.m * I.pMax ^ 4 ≤ pad) :
    match solveRawMultiwayPad I.toRaw pad with
    | some σL =>
      σL.length = I.n ∧
      ∃ hlt : ∀ j : Fin I.n, σL.getD j.val 0 < I.m,
        I.IsFeasiblePartition (fun j => ⟨σL.getD j.val 0, hlt j⟩)
    | none => ¬ I.IsFeasible := by
  let psL := List.ofFn I.p
  let ds := rawDistinctSizes psL
  obtain ⟨hds_nd, hds_mem⟩ := rawDistinctSizes_spec psL
  have hds_toFinset : ds.toFinset = I.distinctSizes := by
    ext v
    rw [List.mem_toFinset, hds_mem, I.mem_distinctSizes]
    simp [psL, List.mem_ofFn]
  have hds_len : ds.length = I.numDistinct := by
    rw [← I.card_distinctSizes, ← hds_toFinset, List.toFinset_card_of_nodup hds_nd]
  let pHM : Fin ds.length → ℕ := fun k => ds[k.val]
  let multHM : Fin ds.length → ℕ := fun k => psL.count (pHM k)
  have hpHM_pos : ∀ k : Fin ds.length, 0 < pHM k := fun k => by
    have hmem : pHM k ∈ psL := (hds_mem _).mp (List.getElem_mem k.isLt)
    rcases List.mem_ofFn.mp hmem with ⟨j, hj⟩
    rw [← hj]; exact I.hp j
  have hpHM_inj : Function.Injective pHM := fun k₁ k₂ heq =>
    Fin.ext ((List.Nodup.getElem_inj_iff hds_nd).mp heq)
  have hcount_eq_card : ∀ k : Fin ds.length,
      multHM k = (Finset.univ.filter fun j : Fin I.n => I.p j = pHM k).card := by
    intro k
    dsimp only [multHM, psL]
    have hgen : ∀ {n : ℕ} (f : Fin n → ℕ) (v : ℕ),
        (List.ofFn f).count v = (Finset.univ.filter fun j : Fin n => f j = v).card := by
      intro n
      induction n with
      | zero => intro f v; simp
      | succ n ih =>
        intro f v
        rw [List.ofFn_succ, List.count_cons, Fin.card_filter_univ_succ]
        by_cases h0 : f 0 = v
        · simp [h0, ih (fun j => f j.succ) v, Nat.add_comm]
        · simp [h0, ih (fun j => f j.succ) v]
    exact hgen I.p (pHM k)
  have hsum_hm : ∑ k : Fin ds.length, multHM k * pHM k = ∑ i : Fin I.m, I.T i := by
    rw [← I.hsum]
    have hfib : ∑ j : Fin I.n, I.p j =
        ∑ k : Fin ds.length, ∑ j : Fin I.n with I.p j = pHM k, I.p j := by
      let typeJ : Fin I.n → Fin ds.length := fun j =>
        ⟨ds.idxOf (I.p j), List.idxOf_lt_length_iff.mpr
          ((hds_mem _).mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
      rw [← Finset.sum_fiberwise Finset.univ typeJ I.p]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, typeJ]
      constructor
      · intro hidx
        have hget : ds[ds.idxOf (I.p j)]'(List.idxOf_lt_length_iff.mpr
            ((hds_mem _).mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))) = I.p j :=
          List.getElem_idxOf _
        simpa [pHM, hidx] using hget.symm
      · intro hpeq
        have hlt := List.idxOf_lt_length_iff.mpr ((hds_mem _).mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))
        have h1 : ds[ds.idxOf (I.p j)]'hlt = ds[k.val]'k.isLt := by
          rw [List.getElem_idxOf hlt]; exact hpeq
        exact (List.Nodup.getElem_inj_iff hds_nd).mp h1
    rw [hfib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hconst : ∑ j : Fin I.n with I.p j = pHM k, I.p j =
        ∑ _j : Fin I.n with I.p _j = pHM k, pHM k :=
      Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
    rw [hconst, Finset.sum_const, smul_eq_mul, ← hcount_eq_card k]
  let hmI : HMPartitionInstance :=
    { d := ds.length
      m := I.m
      p := pHM
      mult := multHM
      T := I.T
      hd := hds_len ▸ I.numDistinct_pos
      hm := I.hm
      hp := hpHM_pos
      hinj := hpHM_inj
      hsum := hsum_hm }
  have hhm_pMax : hmI.pMax ≤ I.pMax := by
    rw [hmI.pMax_eq]
    refine Finset.sup_le fun k _ => ?_
    have hmem : pHM k ∈ psL := (hds_mem _).mp (List.getElem_mem k.isLt)
    rcases List.mem_ofFn.mp hmem with ⟨j, hj⟩
    change pHM k ≤ I.pMax
    rw [← hj]; exact I.le_pMax j
  have hofFn_p : List.ofFn hmI.p = ds := by
    refine List.ext_getElem (by simp [hmI]) fun k h1 h2 => by simp [hmI, pHM]
  have hofFn_mult : List.ofFn hmI.mult = ds.map fun v => psL.count v := by
    refine List.ext_getElem (by simp [hmI]) fun k h1 h2 => by simp [hmI, multHM, pHM]
  have hp4 : hmI.pMax ^ 4 ≤ I.pMax ^ 4 := Nat.pow_le_pow_left hhm_pMax 4
  have hhm_d : hmI.d = I.numDistinct := hds_len
  have hhm_m : hmI.m = I.m := rfl
  have hhm_spec := solveRawHMPartitionPad_spec hmI (pad := pad)
    (by
      rw [hhm_d]
      exact (Nat.pow_le_pow_left hp4 _).trans hpad_cfg)
    (by
      rw [hhm_d]
      have hbase : 8 * (I.numDistinct + 1) * hmI.pMax ^ 4 *
            (hmI.pMax ^ 4 + hmI.pMax + I.numDistinct + 1) + 1 ≤
          8 * (I.numDistinct + 1) * I.pMax ^ 4 *
            (I.pMax ^ 4 + I.pMax + I.numDistinct + 1) + 1 :=
        Nat.add_le_add_right
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp4) (by omega)) 1
      exact (Nat.pow_le_pow_left hbase _).trans hpad_W)
    (by
      rw [hhm_d, hhm_m]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hp4) I.m).trans hpad_T)
  rw [hofFn_p, hofFn_mult] at hhm_spec
  unfold solveRawMultiwayPad
  rw [I.toRaw_eq]
  dsimp only
  change match
      (match solveRawHMPartitionPad ds (ds.map fun v => psL.count v) (List.ofFn I.T) pad with
      | none => none
      | some mat => some (rawAssignFromMatrix psL ds mat)) with
    | some σL => σL.length = I.n ∧
        ∃ hlt : ∀ j : Fin I.n, σL.getD j.val 0 < I.m,
          I.IsFeasiblePartition (fun j => ⟨σL.getD j.val 0, hlt j⟩)
    | none => ¬ I.IsFeasible
  cases hsol : solveRawHMPartitionPad ds (ds.map fun v => psL.count v) (List.ofFn I.T) pad with
  | none =>
    rw [hsol] at hhm_spec
    dsimp only
    intro hfeas
    obtain ⟨σ, hσ⟩ := I.isFeasible_iff.mp hfeas
    have hσ_load := (I.isFeasiblePartition_iff σ).mp hσ
    let x : Fin I.m → Fin ds.length → ℕ := fun i k =>
      (Finset.univ.filter fun j : Fin I.n => σ j = i ∧ I.p j = pHM k).card
    have hx_feas : hmI.IsFeasibleMatrix x := (hmI.isFeasibleMatrix_iff x).mpr ⟨?_, ?_⟩
    · exact hhm_spec x hx_feas
    · intro k
      dsimp only [hmI, x]
      rw [hcount_eq_card k, ← Finset.card_biUnion]
      · congr 1; ext j; simp
      · intro i₁ _ i₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro j h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    · intro i
      dsimp only [hmI]
      rw [matLoad_eq, ← hσ_load i, I.load_eq_sum σ i]
      let typeJ : Fin I.n → Fin ds.length := fun j =>
        ⟨ds.idxOf (I.p j), List.idxOf_lt_length_iff.mpr
          ((hds_mem _).mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
      rw [← Finset.sum_fiberwise (Finset.univ.filter fun j => σ j = i) typeJ I.p]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hfilt : (Finset.univ.filter fun j => σ j = i).filter (fun j => typeJ j = k) =
          Finset.univ.filter fun j : Fin I.n => σ j = i ∧ I.p j = pHM k := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, typeJ]
        refine and_congr_right fun _ => ⟨fun hidx => ?_, fun hpeq => ?_⟩
        · have hlt := List.idxOf_lt_length_iff.mpr ((hds_mem _).mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))
          have hget : ds[ds.idxOf (I.p j)]'hlt = I.p j := List.getElem_idxOf hlt
          simpa [pHM, hidx] using hget.symm
        · have hlt := List.idxOf_lt_length_iff.mpr ((hds_mem _).mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))
          exact (List.Nodup.getElem_inj_iff hds_nd).mp
            (by rw [List.getElem_idxOf hlt]; exact hpeq)
      rw [hfilt]
      have hconst : ∑ j ∈ Finset.univ.filter fun j : Fin I.n => σ j = i ∧ I.p j = pHM k, I.p j =
          ∑ _j ∈ Finset.univ.filter fun j : Fin I.n => σ j = i ∧ I.p j = pHM k, pHM k :=
        Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2.2
      rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  | some mat =>
    rw [hsol] at hhm_spec
    dsimp only
    obtain ⟨hmat_len, _, hmat_feas⟩ := hhm_spec
    obtain ⟨hmat_col, hmat_load⟩ := (hmI.isFeasibleMatrix_iff _).mp hmat_feas
    dsimp only [hmI] at hmat_len hmat_col hmat_load
    let σL := rawAssignFromMatrix psL ds mat
    have hσL_len : σL.length = I.n := by simp [σL, rawAssignFromMatrix, psL]
    -- Each `machsOf k` has length `multHM k`, with machine `i` appearing `mat[i][k]` times
    let machsOf : Fin ds.length → List ℕ := fun k =>
      (List.range mat.length).flatMap fun i =>
        List.replicate (min I.n ((mat.getD i []).getD k.val 0)) i
    have hmat_le_n : ∀ (i : Fin I.m) (k : Fin ds.length),
        (mat.getD i.val []).getD k.val 0 ≤ I.n := by
      intro i k
      have h1 : (mat.getD i.val []).getD k.val 0 ≤ multHM k := by
        rw [← hmat_col k]
        exact Finset.single_le_sum (f := fun i' : Fin I.m => (mat.getD i'.val []).getD k.val 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [hcount_eq_card k] at h1
      exact h1.trans ((Finset.card_filter_le _ _).trans (by simp))
    have hmachs_len : ∀ k : Fin ds.length, (machsOf k).length = multHM k := by
      intro k
      dsimp only [machsOf]
      rw [List.length_flatMap, hmat_len]
      simp only [List.length_replicate]
      rw [← hmat_col k]
      have hmap : ((List.range I.m).map fun i => min I.n ((mat.getD i []).getD k.val 0)) =
          List.ofFn fun i : Fin I.m => (mat.getD i.val []).getD k.val 0 := by
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        have hi : i < I.m := by simpa using h2
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        exact Nat.min_eq_right (hmat_le_n ⟨i, hi⟩ k)
      rw [hmap, List.sum_ofFn]
    have hmachs_count : ∀ (k : Fin ds.length) (i : Fin I.m),
        (machsOf k).count i.val = (mat.getD i.val []).getD k.val 0 := by
      intro k i
      dsimp only [machsOf]
      rw [hmat_len]
      have hgen : ∀ (l : List ℕ), l.Nodup → i.val ∈ l →
          (l.flatMap fun i' => List.replicate (min I.n ((mat.getD i' []).getD k.val 0)) i').count
            i.val = min I.n ((mat.getD i.val []).getD k.val 0) := by
        intro l hnd hi_mem
        induction l with
        | nil => simp at hi_mem
        | cons a rest ih =>
          rw [List.nodup_cons] at hnd
          rw [List.flatMap_cons, List.count_append]
          by_cases ha : a = i.val
          · subst ha
            have h0 : (rest.flatMap fun i' =>
                List.replicate (min I.n ((mat.getD i' []).getD k.val 0)) i').count i.val = 0 := by
              rw [List.count_eq_zero]
              intro hm
              rcases List.mem_flatMap.mp hm with ⟨b, hb, hrep⟩
              exact hnd.1 ((List.mem_replicate.mp hrep).2 ▸ hb)
            rw [h0, add_zero, List.count_replicate_self]
          · have h0 :
                (List.replicate (min I.n ((mat.getD a []).getD k.val 0)) a).count i.val = 0 := by
              rw [List.count_eq_zero]; intro hm; exact ha (List.mem_replicate.mp hm).2.symm
            rw [h0, zero_add]
            exact ih hnd.2 (List.mem_of_ne_of_mem (Ne.symm ha) hi_mem)
      rw [hgen (List.range I.m) List.nodup_range (List.mem_range.mpr i.isLt),
        Nat.min_eq_right (hmat_le_n i k)]
    have hmachs_lt : ∀ (k : Fin ds.length) (x : ℕ), x ∈ machsOf k → x < I.m := by
      intro k x hx
      rcases List.mem_flatMap.mp hx with ⟨i, hi, hrep⟩
      rw [(List.mem_replicate.mp hrep).2]
      rw [hmat_len] at hi
      exact List.mem_range.mp hi
    let typeJ : Fin I.n → Fin ds.length := fun j =>
      ⟨ds.idxOf (I.p j), List.idxOf_lt_length_iff.mpr
        ((hds_mem _).mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
    have hp_typeJ : ∀ j : Fin I.n, pHM (typeJ j) = I.p j := fun j =>
      List.getElem_idxOf (typeJ j).isLt
    let rankJ : Fin I.n → ℕ := fun j =>
      ((psL.take j.val).filter fun v => v == I.p j).length
    have hrankJ_eq : ∀ j : Fin I.n,
        rankJ j =
          (Finset.univ.filter fun j' : Fin I.n => j'.val < j.val ∧ I.p j' = I.p j).card := by
      intro j
      dsimp only [rankJ]
      have htake : psL.take j.val = List.ofFn fun s : Fin j.val => I.p ⟨s.val, by omega⟩ := by
        refine List.ext_getElem (by simp [psL]) fun s h1 h2 => by
          simp [psL]
      rw [htake, filter_length_ofFn]
      refine Finset.card_bij (fun s _ => (⟨s.val, by omega⟩ : Fin I.n)) ?_ ?_ ?_
      · intro s hs
        have hp : I.p ⟨s.val, by omega⟩ = I.p j := by simpa using (Finset.mem_filter.mp hs).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt, hp⟩
      · intro s₁ _ s₂ _ h; exact Fin.ext (congrArg (Fin.val (n := I.n)) h)
      · intro j' hj'
        obtain ⟨hlt, hpeq⟩ := (Finset.mem_filter.mp hj').2
        exact ⟨⟨j'.val, hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpeq]⟩, Fin.ext rfl⟩
    have hrankJ_lt : ∀ j : Fin I.n, rankJ j < multHM (typeJ j) := by
      intro j
      rw [hrankJ_eq j, hcount_eq_card (typeJ j), hp_typeJ j]
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun j' hj' =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj').2.2⟩,
        fun heq => ?_⟩
      have hmem : j ∈ Finset.univ.filter fun j' : Fin I.n => I.p j' = I.p j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rw [← heq] at hmem
      exact (lt_irrefl j.val) (Finset.mem_filter.mp hmem).2.1
    have hσL_get : ∀ j : Fin I.n,
        σL.getD j.val 0 = (machsOf (typeJ j))[rankJ j]'(by rw [hmachs_len]; exact hrankJ_lt j) := by
      intro j
      dsimp only [σL, rawAssignFromMatrix]
      rw [list_getD_eq_getElem _ (by simp [psL, j.isLt]) 0]
      simp only [List.length_ofFn, List.getElem_map, List.getElem_range, psL]
      rw [list_getD_eq_getElem (List.ofFn I.p) (by simp [j.isLt]) 0]
      simp only [List.getElem_ofFn, Fin.eta]
      have hlt : rankJ j < (machsOf (typeJ j)).length := by
        rw [hmachs_len]; exact hrankJ_lt j
      exact list_getD_eq_getElem (machsOf (typeJ j)) hlt 0
    have hlt_m : ∀ j : Fin I.n, σL.getD j.val 0 < I.m := fun j => by
      rw [hσL_get j]; exact hmachs_lt (typeJ j) _ (List.getElem_mem _)
    refine ⟨hσL_len, hlt_m, (I.isFeasiblePartition_iff _).mpr fun i => ?_⟩
    rw [I.load_eq_sum _ i, ← hmat_load i, matLoad_eq]
    rw [← Finset.sum_fiberwise (Finset.univ.filter fun j : Fin I.n =>
      (⟨σL.getD j.val 0, hlt_m j⟩ : Fin I.m) = i) typeJ I.p]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hconst : ∑ j ∈ (Finset.univ.filter fun j : Fin I.n =>
          (⟨σL.getD j.val 0, hlt_m j⟩ : Fin I.m) = i).filter (fun j => typeJ j = k), I.p j =
        ((Finset.univ.filter fun j : Fin I.n =>
          (⟨σL.getD j.val 0, hlt_m j⟩ : Fin I.m) = i).filter (fun j => typeJ j = k)).card *
          pHM k := by
      have h1 : ∀ j ∈ (Finset.univ.filter fun j : Fin I.n =>
            (⟨σL.getD j.val 0, hlt_m j⟩ : Fin I.m) = i).filter (fun j => typeJ j = k),
          I.p j = pHM k := fun j hj => by
        rw [← hp_typeJ j, (Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    rw [hconst, mul_comm]
    congr 1
    -- Biject `{j | typeJ j = k ∧ σL[j] = i}` with `{r : Fin (multHM k) | machsOf k [r] = i}`
    rw [← hmachs_count k i]
    have hcount_machs :
        (machsOf k).count i.val =
          (Finset.univ.filter fun r : Fin (multHM k) =>
            (machsOf k)[r.val]'(by rw [hmachs_len]; exact r.isLt) = i.val).card := by
      have hof : machsOf k = List.ofFn fun r : Fin (multHM k) =>
          (machsOf k)[r.val]'(by rw [hmachs_len]; exact r.isLt) := by
        refine List.ext_getElem (by simp [hmachs_len]) fun r h1 h2 => by simp
      conv_lhs => rw [hof]
      have hgen : ∀ {n : ℕ} (f : Fin n → ℕ) (v : ℕ),
          (List.ofFn f).count v = (Finset.univ.filter fun r : Fin n => f r = v).card := by
        intro n; induction n with
        | zero => intro f v; simp
        | succ n ih =>
          intro f v; rw [List.ofFn_succ, List.count_cons, Fin.card_filter_univ_succ]
          by_cases h0 : f 0 = v <;> simp [h0, ih (fun r => f r.succ) v, Nat.add_comm]
      exact hgen _ i.val
    rw [hcount_machs]
    -- Show `rankJ` bijects `{j | typeJ j = k}` with `Fin (multHM k)` preserving `machsOf k`
    refine Finset.card_bij
      (fun j hj => (⟨rankJ j, by
        have htk : typeJ j = k := (Finset.mem_filter.mp hj).2
        rw [← htk]; exact hrankJ_lt j⟩ : Fin (multHM k))) ?_ ?_ ?_
    · intro j hj
      have hσi : σL.getD j.val 0 = i.val :=
        congrArg Fin.val (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have htk : typeJ j = k := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hget := hσL_get j
      rw [hσi] at hget
      cases htk
      exact hget.symm
    · intro j₁ hj₁ j₂ hj₂ heq
      have htk1 : typeJ j₁ = k := (Finset.mem_filter.mp hj₁).2
      have htk2 : typeJ j₂ = k := (Finset.mem_filter.mp hj₂).2
      have hp12 : I.p j₁ = I.p j₂ := by rw [← hp_typeJ j₁, ← hp_typeJ j₂, htk1, htk2]
      have hr_eq : rankJ j₁ = rankJ j₂ := congrArg Fin.val heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hss :
            (Finset.univ.filter fun j' : Fin I.n => j'.val < j₁.val ∧ I.p j' = I.p j₁) ⊂
            (Finset.univ.filter fun j' : Fin I.n => j'.val < j₂.val ∧ I.p j' = I.p j₂) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun j' hj' => ?_, fun h => ?_⟩
          · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj').2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_trans h1 hlt, h2.trans hp12⟩
          · have hm : j₁ ∈ Finset.univ.filter fun j' : Fin I.n =>
                j'.val < j₂.val ∧ I.p j' = I.p j₂ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hp12⟩
            rw [← h] at hm; exact (lt_irrefl j₁.val) (Finset.mem_filter.mp hm).2.1
        have hlt_c := Finset.card_lt_card hss
        rw [← hrankJ_eq j₁, ← hrankJ_eq j₂] at hlt_c; omega
      · have hss :
            (Finset.univ.filter fun j' : Fin I.n => j'.val < j₂.val ∧ I.p j' = I.p j₂) ⊂
            (Finset.univ.filter fun j' : Fin I.n => j'.val < j₁.val ∧ I.p j' = I.p j₁) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun j' hj' => ?_, fun h => ?_⟩
          · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj').2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_trans h1 hgt, h2.trans hp12.symm⟩
          · have hm : j₂ ∈ Finset.univ.filter fun j' : Fin I.n =>
                j'.val < j₁.val ∧ I.p j' = I.p j₁ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hp12.symm⟩
            rw [← h] at hm; exact (lt_irrefl j₂.val) (Finset.mem_filter.mp hm).2.1
        have hlt_c := Finset.card_lt_card hss
        rw [← hrankJ_eq j₁, ← hrankJ_eq j₂] at hlt_c; omega
    · intro r hr
      have hmach_i : (machsOf k)[r.val]'(by rw [hmachs_len]; exact r.isLt) = i.val :=
        (Finset.mem_filter.mp hr).2
      let fib := Finset.univ.filter fun j : Fin I.n => typeJ j = k
      have hfib_card : fib.card = multHM k := by
        dsimp only [fib]
        rw [hcount_eq_card k]
        exact congrArg Finset.card (by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => by rw [← hp_typeJ j, h], fun h => hpHM_inj ((hp_typeJ j).trans h)⟩)
      let g : Fin I.n → Fin (multHM k) := fun j =>
        if h : typeJ j = k then ⟨rankJ j, by rw [← h]; exact hrankJ_lt j⟩ else r
      have hinj : Set.InjOn g fib := by
        intro j₁ hj₁ j₂ hj₂ heq
        have htk1 : typeJ j₁ = k := (Finset.mem_filter.mp hj₁).2
        have htk2 : typeJ j₂ = k := (Finset.mem_filter.mp hj₂).2
        have hp12 : I.p j₁ = I.p j₂ := by rw [← hp_typeJ j₁, ← hp_typeJ j₂, htk1, htk2]
        have hr_eq : rankJ j₁ = rankJ j₂ := by
          have := congrArg Fin.val heq; simpa [g, htk1, htk2] using this
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hss :
              (Finset.univ.filter fun j' : Fin I.n => j'.val < j₁.val ∧ I.p j' = I.p j₁) ⊂
              (Finset.univ.filter fun j' : Fin I.n => j'.val < j₂.val ∧ I.p j' = I.p j₂) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun j' hj' => ?_, fun h => ?_⟩
            · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj').2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_trans h1 hlt, h2.trans hp12⟩
            · have hm : j₁ ∈ Finset.univ.filter fun j' : Fin I.n =>
                  j'.val < j₂.val ∧ I.p j' = I.p j₂ :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hp12⟩
              rw [← h] at hm; exact (lt_irrefl j₁.val) (Finset.mem_filter.mp hm).2.1
          have hlt_c := Finset.card_lt_card hss
          rw [← hrankJ_eq j₁, ← hrankJ_eq j₂] at hlt_c; omega
        · have hss :
              (Finset.univ.filter fun j' : Fin I.n => j'.val < j₂.val ∧ I.p j' = I.p j₂) ⊂
              (Finset.univ.filter fun j' : Fin I.n => j'.val < j₁.val ∧ I.p j' = I.p j₁) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun j' hj' => ?_, fun h => ?_⟩
            · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj').2
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Nat.lt_trans h1 hgt, h2.trans hp12.symm⟩
            · have hm : j₂ ∈ Finset.univ.filter fun j' : Fin I.n =>
                  j'.val < j₁.val ∧ I.p j' = I.p j₁ :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hp12.symm⟩
              rw [← h] at hm; exact (lt_irrefl j₂.val) (Finset.mem_filter.mp hm).2.1
          have hlt_c := Finset.card_lt_card hss
          rw [← hrankJ_eq j₁, ← hrankJ_eq j₂] at hlt_c; omega
      have himg : fib.image g = Finset.univ :=
        Finset.eq_univ_of_card _
          (by rw [Finset.card_image_of_injOn hinj, hfib_card, Fintype.card_fin])
      rcases Finset.mem_image.mp (by rw [himg]; exact Finset.mem_univ r) with ⟨j, hj_fib, hgj⟩
      have htk : typeJ j = k := (Finset.mem_filter.mp hj_fib).2
      have hrj : rankJ j = r.val := by
        have := congrArg Fin.val hgj; simpa [g, htk] using this
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩, htk⟩,
        Fin.ext hrj⟩
      have hget := hσL_get j
      simp only [hget]
      cases htk
      simpa [hrj] using hmach_i

/-- **Correctness of `rawAssignFromMatrix`**: expanding any `m × d` multiplicity matrix `mat` whose
column sums match the job multiplicities of `p : Fin n → ℕ` produces an assignment `σL` of length
`n` into `Fin m` with identical per-machine integer processing-time loads. -/
theorem rawAssignFromMatrix_spec {n m : ℕ} (p : Fin n → ℕ) (mat : List (List ℕ))
    (hmat_len : mat.length = m)
    (hmat_col : ∀ k : Fin (rawDistinctSizes (List.ofFn p)).length,
      ∑ i : Fin m, (mat.getD i.val []).getD k.val 0 =
        (List.ofFn p).count (rawDistinctSizes (List.ofFn p))[k.val]) :
    let psL := List.ofFn p
    let ds := rawDistinctSizes psL
    let σL := rawAssignFromMatrix psL ds mat
    σL.length = n ∧
    ∃ hlt : ∀ j : Fin n, σL.getD j.val 0 < m,
      ∀ i : Fin m,
        (∑ j : Fin n with (⟨σL.getD j.val 0, hlt j⟩ : Fin m) = i, p j) =
          ∑ k : Fin ds.length, ds[k.val] * (mat.getD i.val []).getD k.val 0 := by
  intro psL ds σL
  obtain ⟨hds_nd, hds_mem⟩ := rawDistinctSizes_spec psL
  let pHM : Fin ds.length → ℕ := fun k => ds[k.val]
  let multHM : Fin ds.length → ℕ := fun k => psL.count (pHM k)
  have hpHM_inj : Function.Injective pHM := by
    intro k₁ k₂ h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hds_nd).mp h)
  have hcount_eq_card : ∀ k : Fin ds.length,
      multHM k = (Finset.univ.filter fun j : Fin n => p j = pHM k).card := by
    intro k
    dsimp only [multHM, psL]
    have hgen : ∀ {r : ℕ} (f : Fin r → ℕ) (v : ℕ),
        (List.ofFn f).count v = (Finset.univ.filter fun j : Fin r => f j = v).card := by
      intro r
      induction r with
      | zero => intro f v; simp
      | succ r ih =>
        intro f v
        rw [List.ofFn_succ, List.count_cons, Fin.card_filter_univ_succ]
        by_cases h0 : f 0 = v <;> simp [h0, ih (fun j => f j.succ) v, Nat.add_comm]
    exact hgen p (pHM k)
  have hσL_len : σL.length = n := by simp [σL, rawAssignFromMatrix, psL]
  let machsOf : Fin ds.length → List ℕ := fun k =>
    (List.range mat.length).flatMap fun i =>
      List.replicate (min n ((mat.getD i []).getD k.val 0)) i
  have hmat_le_n : ∀ (i : Fin m) (k : Fin ds.length),
      (mat.getD i.val []).getD k.val 0 ≤ n := by
    intro i k
    have h1 : (mat.getD i.val []).getD k.val 0 ≤ multHM k := by
      have hcol : ∑ i' : Fin m, (mat.getD i'.val []).getD k.val 0 = multHM k := hmat_col k
      rw [← hcol]
      exact Finset.single_le_sum (f := fun i' : Fin m => (mat.getD i'.val []).getD k.val 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [hcount_eq_card k] at h1
    exact h1.trans ((Finset.card_filter_le _ _).trans (by simp))
  have hmachs_len : ∀ k : Fin ds.length, (machsOf k).length = multHM k := by
    intro k
    dsimp only [machsOf]
    rw [List.length_flatMap, hmat_len]
    simp only [List.length_replicate]
    have hcol : ∑ i' : Fin m, (mat.getD i'.val []).getD k.val 0 = multHM k := hmat_col k
    rw [← hcol]
    have hmap : ((List.range m).map fun i => min n ((mat.getD i []).getD k.val 0)) =
        List.ofFn fun i : Fin m => (mat.getD i.val []).getD k.val 0 := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      have hi : i < m := by simpa using h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact Nat.min_eq_right (hmat_le_n ⟨i, hi⟩ k)
    rw [hmap, List.sum_ofFn]
  have hmachs_count : ∀ (k : Fin ds.length) (i : Fin m),
      (machsOf k).count i.val = (mat.getD i.val []).getD k.val 0 := by
    intro k i
    dsimp only [machsOf]
    rw [hmat_len]
    have hgen : ∀ (l : List ℕ), l.Nodup → i.val ∈ l →
        (l.flatMap fun i' => List.replicate (min n ((mat.getD i' []).getD k.val 0)) i').count
          i.val = min n ((mat.getD i.val []).getD k.val 0) := by
      intro l hnd hi_mem
      induction l with
      | nil => simp at hi_mem
      | cons a rest ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.count_append]
        by_cases ha : a = i.val
        · subst ha
          have h0 : (rest.flatMap fun i' =>
              List.replicate (min n ((mat.getD i' []).getD k.val 0)) i').count i.val = 0 := by
            rw [List.count_eq_zero]
            intro hm
            rcases List.mem_flatMap.mp hm with ⟨b, hb, hrep⟩
            exact hnd.1 ((List.mem_replicate.mp hrep).2 ▸ hb)
          rw [h0, add_zero, List.count_replicate_self]
        · have h0 :
              (List.replicate (min n ((mat.getD a []).getD k.val 0)) a).count i.val = 0 := by
            rw [List.count_eq_zero]; intro hm; exact ha (List.mem_replicate.mp hm).2.symm
          rw [h0, zero_add]
          exact ih hnd.2 (List.mem_of_ne_of_mem (Ne.symm ha) hi_mem)
    rw [hgen (List.range m) List.nodup_range (List.mem_range.mpr i.isLt),
      Nat.min_eq_right (hmat_le_n i k)]
  have hmachs_lt : ∀ (k : Fin ds.length) (x : ℕ), x ∈ machsOf k → x < m := by
    intro k x hx
    rcases List.mem_flatMap.mp hx with ⟨i, hi, hrep⟩
    rw [(List.mem_replicate.mp hrep).2]
    rw [hmat_len] at hi
    exact List.mem_range.mp hi
  let typeJ : Fin n → Fin ds.length := fun j =>
    ⟨ds.idxOf (p j), List.idxOf_lt_length_iff.mpr
      ((hds_mem _).mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
  have hp_typeJ : ∀ j : Fin n, pHM (typeJ j) = p j := fun j =>
    List.getElem_idxOf (typeJ j).isLt
  let rankJ : Fin n → ℕ := fun j =>
    ((psL.take j.val).filter fun v => v == p j).length
  have hrankJ_eq : ∀ j : Fin n,
      rankJ j =
        (Finset.univ.filter fun j' : Fin n => j'.val < j.val ∧ p j' = p j).card := by
    intro j
    dsimp only [rankJ]
    have htake : psL.take j.val = List.ofFn fun s : Fin j.val => p ⟨s.val, by omega⟩ := by
      refine List.ext_getElem (by simp [psL]) fun s h1 h2 => by simp [psL]
    rw [htake, filter_length_ofFn]
    refine Finset.card_bij (fun s _ => (⟨s.val, by omega⟩ : Fin n)) ?_ ?_ ?_
    · intro s hs
      have hp : p ⟨s.val, by omega⟩ = p j := by simpa using (Finset.mem_filter.mp hs).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt, hp⟩
    · intro s₁ _ s₂ _ h; exact Fin.ext (congrArg (Fin.val (n := n)) h)
    · intro j' hj'
      obtain ⟨hlt, hpeq⟩ := (Finset.mem_filter.mp hj').2
      exact ⟨⟨j'.val, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpeq]⟩, Fin.ext rfl⟩
  have hrankJ_lt : ∀ j : Fin n, rankJ j < multHM (typeJ j) := by
    intro j
    rw [hrankJ_eq j, hcount_eq_card (typeJ j), hp_typeJ j]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun j' hj' =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj').2.2⟩,
      fun heq => ?_⟩
    have hmem : j ∈ Finset.univ.filter fun j' : Fin n => p j' = p j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [← heq] at hmem
    exact (lt_irrefl j.val) (Finset.mem_filter.mp hmem).2.1
  have hrankJ_inj : ∀ j₁ j₂ : Fin n, p j₁ = p j₂ → rankJ j₁ = rankJ j₂ → j₁ = j₂ := by
    intro j₁ j₂ hp12 hr_eq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hss :
          (Finset.univ.filter fun j' : Fin n => j'.val < j₁.val ∧ p j' = p j₁) ⊂
          (Finset.univ.filter fun j' : Fin n => j'.val < j₂.val ∧ p j' = p j₂) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun j' hj' => ?_, fun h => ?_⟩
        · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj').2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_trans h1 hlt, h2.trans hp12⟩
        · have hm : j₁ ∈ Finset.univ.filter fun j' : Fin n =>
              j'.val < j₂.val ∧ p j' = p j₂ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hp12⟩
          rw [← h] at hm; exact (lt_irrefl j₁.val) (Finset.mem_filter.mp hm).2.1
      have hlt_c := Finset.card_lt_card hss
      rw [← hrankJ_eq j₁, ← hrankJ_eq j₂] at hlt_c; omega
    · have hss :
          (Finset.univ.filter fun j' : Fin n => j'.val < j₂.val ∧ p j' = p j₂) ⊂
          (Finset.univ.filter fun j' : Fin n => j'.val < j₁.val ∧ p j' = p j₁) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun j' hj' => ?_, fun h => ?_⟩
        · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj').2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Nat.lt_trans h1 hgt, h2.trans hp12.symm⟩
        · have hm : j₂ ∈ Finset.univ.filter fun j' : Fin n =>
              j'.val < j₁.val ∧ p j' = p j₁ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hp12.symm⟩
          rw [← h] at hm; exact (lt_irrefl j₂.val) (Finset.mem_filter.mp hm).2.1
      have hlt_c := Finset.card_lt_card hss
      rw [← hrankJ_eq j₁, ← hrankJ_eq j₂] at hlt_c; omega
  have hσL_get : ∀ j : Fin n,
      σL.getD j.val 0 = (machsOf (typeJ j))[rankJ j]'(by rw [hmachs_len]; exact hrankJ_lt j) := by
    intro j
    dsimp only [σL, rawAssignFromMatrix]
    rw [list_getD_eq_getElem _ (by simp [psL, j.isLt]) 0]
    simp only [List.length_ofFn, List.getElem_map, List.getElem_range, psL]
    rw [list_getD_eq_getElem (List.ofFn p) (by simp [j.isLt]) 0]
    simp only [List.getElem_ofFn, Fin.eta]
    have hlt : rankJ j < (machsOf (typeJ j)).length := by
      rw [hmachs_len]; exact hrankJ_lt j
    exact list_getD_eq_getElem (machsOf (typeJ j)) hlt 0
  have hlt_m : ∀ j : Fin n, σL.getD j.val 0 < m := fun j => by
    rw [hσL_get j]; exact hmachs_lt (typeJ j) _ (List.getElem_mem _)
  refine ⟨hσL_len, hlt_m, fun i => ?_⟩
  rw [← Finset.sum_fiberwise (Finset.univ.filter fun j : Fin n =>
    (⟨σL.getD j.val 0, hlt_m j⟩ : Fin m) = i) typeJ p]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∑ j ∈ (Finset.univ.filter fun j : Fin n =>
        (⟨σL.getD j.val 0, hlt_m j⟩ : Fin m) = i).filter (fun j => typeJ j = k), p j =
      ((Finset.univ.filter fun j : Fin n =>
        (⟨σL.getD j.val 0, hlt_m j⟩ : Fin m) = i).filter (fun j => typeJ j = k)).card *
        pHM k := by
    have h1 : ∀ j ∈ (Finset.univ.filter fun j : Fin n =>
          (⟨σL.getD j.val 0, hlt_m j⟩ : Fin m) = i).filter (fun j => typeJ j = k),
        p j = pHM k := fun j hj => by
      rw [← hp_typeJ j, (Finset.mem_filter.mp hj).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
  rw [hconst, mul_comm]
  congr 1
  rw [← hmachs_count k i]
  have hcount_machs :
      (machsOf k).count i.val =
        (Finset.univ.filter fun r : Fin (multHM k) =>
          (machsOf k)[r.val]'(by rw [hmachs_len]; exact r.isLt) = i.val).card := by
    have hof : machsOf k = List.ofFn fun r : Fin (multHM k) =>
        (machsOf k)[r.val]'(by rw [hmachs_len]; exact r.isLt) := by
      refine List.ext_getElem (by simp [hmachs_len]) fun r h1 h2 => by simp
    conv_lhs => rw [hof]
    have hgen : ∀ {r : ℕ} (f : Fin r → ℕ) (v : ℕ),
        (List.ofFn f).count v = (Finset.univ.filter fun q : Fin r => f q = v).card := by
      intro r; induction r with
      | zero => intro f v; simp
      | succ r ih =>
        intro f v; rw [List.ofFn_succ, List.count_cons, Fin.card_filter_univ_succ]
        by_cases h0 : f 0 = v <;> simp [h0, ih (fun q => f q.succ) v, Nat.add_comm]
    exact hgen _ i.val
  rw [hcount_machs]
  refine Finset.card_bij
    (fun j hj => (⟨rankJ j, by
      have htk : typeJ j = k := (Finset.mem_filter.mp hj).2
      rw [← htk]; exact hrankJ_lt j⟩ : Fin (multHM k))) ?_ ?_ ?_
  · intro j hj
    have hσi : σL.getD j.val 0 = i.val :=
      congrArg Fin.val (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have htk : typeJ j = k := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hget := hσL_get j
    rw [hσi] at hget
    cases htk
    exact hget.symm
  · intro j₁ hj₁ j₂ hj₂ heq
    have htk1 : typeJ j₁ = k := (Finset.mem_filter.mp hj₁).2
    have htk2 : typeJ j₂ = k := (Finset.mem_filter.mp hj₂).2
    have hp12 : p j₁ = p j₂ := by rw [← hp_typeJ j₁, ← hp_typeJ j₂, htk1, htk2]
    exact hrankJ_inj j₁ j₂ hp12 (congrArg Fin.val heq)
  · intro r hr
    have hmach_i : (machsOf k)[r.val]'(by rw [hmachs_len]; exact r.isLt) = i.val :=
      (Finset.mem_filter.mp hr).2
    let fib := Finset.univ.filter fun j : Fin n => typeJ j = k
    have hfib_card : fib.card = multHM k := by
      dsimp only [fib]
      rw [hcount_eq_card k]
      exact congrArg Finset.card (by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => by rw [← hp_typeJ j, h], fun h => hpHM_inj ((hp_typeJ j).trans h)⟩)
    let g : Fin n → Fin (multHM k) := fun j =>
      if h : typeJ j = k then ⟨rankJ j, by rw [← h]; exact hrankJ_lt j⟩ else r
    have hinj : Set.InjOn g fib := by
      intro j₁ hj₁ j₂ hj₂ heq
      have htk1 : typeJ j₁ = k := (Finset.mem_filter.mp hj₁).2
      have htk2 : typeJ j₂ = k := (Finset.mem_filter.mp hj₂).2
      have hp12 : p j₁ = p j₂ := by rw [← hp_typeJ j₁, ← hp_typeJ j₂, htk1, htk2]
      have hr_eq : rankJ j₁ = rankJ j₂ := by
        have := congrArg Fin.val heq; simpa [g, htk1, htk2] using this
      exact hrankJ_inj j₁ j₂ hp12 hr_eq
    have himg : fib.image g = Finset.univ :=
      Finset.eq_univ_of_card _
        (by rw [Finset.card_image_of_injOn hinj, hfib_card, Fintype.card_fin])
    rcases Finset.mem_image.mp (by rw [himg]; exact Finset.mem_univ r) with ⟨j, hj_fib, hgj⟩
    have htk : typeJ j = k := (Finset.mem_filter.mp hj_fib).2
    have hrj : rankJ j = r.val := by
      have := congrArg Fin.val hgj; simpa [g, htk] using this
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩, htk⟩,
      Fin.ext hrj⟩
    have hget := hσL_get j
    simp only [hget]
    cases htk
    simpa [hrj] using hmach_i

theorem rawAssignFromMatrix_eq_map (ps ds : List ℕ) (mat : List (List ℕ)) :
    rawAssignFromMatrix ps ds mat =
      (List.range ps.length).map fun j =>
        let pj := ps.getD j 0
        let k := ds.idxOf pj
        let rank := ((ps.take j).filter fun v => v == pj).length
        let machs := (List.range mat.length).flatMap fun i =>
          List.replicate (min ps.length ((mat.getD i []).getD k 0)) i
        machs.getD rank 0 := by rfl

theorem solveRawMultiwayPad_eq_map (raw : RawMultiwayInput) (pad : ℕ) :
    let ds := rawDistinctSizes raw.1
    solveRawMultiwayPad raw pad =
      (solveRawHMPartitionPad ds (ds.map fun v => raw.1.count v) raw.2 pad).map
        (rawAssignFromMatrix raw.1 ds) := by
  unfold solveRawMultiwayPad
  dsimp only
  cases solveRawHMPartitionPad (rawDistinctSizes raw.1)
    ((rawDistinctSizes raw.1).map fun v => raw.1.count v) raw.2 pad <;> rfl

end Papers.arxiv_2501_04859
