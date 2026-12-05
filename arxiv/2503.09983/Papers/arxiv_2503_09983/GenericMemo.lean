module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. M. Buchinskiy, M. V. Kotov, A. V.
   Treier, "On tropical knapsack-type problems", arXiv:2503.09983,
   https://arxiv.org/abs/2503.09983, DOI: https://doi.org/10.1142/S021819672650027X. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09983.GenericDensity
public import Papers.arxiv_2503_09983.GenericSolver
public import Papers.arxiv_2503_09983.TropicalDP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncated Memoization Closure and Generic Dynamic Programming for Max-Times Problems

This module formalizes the truncated memoization dictionary construction and bit-packed dynamic
programming algorithms for the subset sum problem $\mathbf{SSP}(\mathcal{M}_{\max,\times}^k)$ and
the knapsack problem $\mathbf{KP}(\mathcal{M}_{\max,\times}^k)$ over positive integer tropical
matrices from Buchinskiy, Kotov, and Treier, *On tropical knapsack-type problems*
(`arXiv:2503.09983`), under standard Lean axioms.

## Main declarations

- **Bit-slice and chunk deduplication primitives**:
  `sliceBits`, `dedupChunks`, `FitsWidth`, `packInstMat`.
- **Phase 1 truncated right-factor closure**:
  `closureQuery`, `closureStep`, `buildGenericTable`, `length_closureStep_le`,
  `exists_closed_table_of_buildGenericTable_ok`,
  `buildGenericTable_headD_eq_false_of_notMem_badGenericSet`.
- **Phase 2 bit-packed dynamic programming**:
  `mulMaxTimesBitsEq`, `genericSeedStep`, `genericRelaxStep`, `evalGenericDP`,
  `evalGenericDP_false_eq_solveSSPMaxTimes`, `evalGenericDP_true_eq_solveKPMaxTimes`.
- **Top-level generic decision procedures**:
  `genericSolveSSPMaxTimes`, `genericSolveKPMaxTimes`,
  `genericSolveSSPMaxTimes_sound`, `genericSolveKPMaxTimes_sound`,
  `genericSolveSSPMaxTimes_ne_none_of_notMem_badGenericSet`,
  `genericSolveKPMaxTimes_ne_none_of_notMem_badGenericSet`.

## Source correspondence

- Section 5, Theorem 3 (`\label{Th3}`, lines 895–919): modification of Algorithms 1 and 2
  halting with ``don't know'' (`none`) when the memoization
  dictionary exceeds $m^{k^2 + 3}$, and returning exact Boolean answers outside the negligible set
  $R = \bigcup_m R_{m, m^{k^2 + 2}}$ (`badGenericSet k`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_09983

open Computability Turing

private lemma add_mul_div_of_lt {i j k : ℕ} (hj : j < k) : (i * k + j) / k = i := by
  have hk : 0 < k := Nat.zero_lt_of_lt hj
  rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hj, zero_add]

private lemma add_mul_mod_of_lt {i j k : ℕ} (hj : j < k) : (i * k + j) % k = j := by
  rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-! ### Bit-Slice, Deduplication, and Bit-Width Closure Helpers -/

/-- Extracts a contiguous `len`-bit slice starting at bit offset `off` from `buf`, padding
out-of-bounds positions with `false`. -/
def sliceBits (buf : List Bool) (off len : ℕ) : List Bool :=
  (List.range len).map fun j ↦ buf.getD (off + j) false

/-- Unfolding lemma for `sliceBits`. -/
lemma sliceBits_def (buf : List Bool) (off len : ℕ) :
    sliceBits buf off len = (List.range len).map fun j ↦ buf.getD (off + j) false := by rfl

/-- `sliceBits buf off len` always has exact length `len`. -/
@[simp, grind =]
lemma length_sliceBits (buf : List Bool) (off len : ℕ) :
    (sliceBits buf off len).length = len := by simp [sliceBits]

private lemma length_flatten_of_uniform {α : Type*} (chunks : List (List α)) (L : ℕ)
    (hc : ∀ c ∈ chunks, c.length = L) :
    chunks.flatten.length = chunks.length * L := by
  induction chunks with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [hc c List.mem_cons_self, ih fun x hx ↦ hc x (List.mem_cons_of_mem _ hx),
      Nat.add_one_mul, Nat.add_comm]

private lemma sliceBits_flatten (chunks : List (List Bool)) (L : ℕ)
    (hc : ∀ c ∈ chunks, c.length = L) {idx : ℕ} (hidx : idx < chunks.length) :
    sliceBits chunks.flatten (idx * L) L = chunks[idx] := by
  induction chunks generalizing idx with
  | nil => simp at hidx
  | cons c cs ih =>
    have hclen : c.length = L := hc c List.mem_cons_self
    cases idx with
    | zero =>
      apply List.ext_getElem (by simp [hclen])
      intro j hj1 _
      simp only [length_sliceBits] at hj1
      simp only [sliceBits, List.getElem_map, List.getElem_range, Nat.zero_mul, Nat.zero_add,
        List.flatten_cons]
      rw [List.getD_eq_getElem _ false (by rw [List.length_append, hclen]; omega),
        List.getElem_append_left (by omega)]
      rfl
    | succ idx' =>
      have hidx' : idx' < cs.length := by simpa using hidx
      have heq : sliceBits (c :: cs).flatten ((idx' + 1) * L) L =
          sliceBits cs.flatten (idx' * L) L := by
        simp only [sliceBits, List.flatten_cons]
        refine List.map_congr_left fun j _ ↦ ?_
        have hoff : (idx' + 1) * L + j = c.length + (idx' * L + j) := by
          rw [hclen, Nat.add_one_mul]; omega
        rw [hoff, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      rw [heq, ih (fun x hx ↦ hc x (List.mem_cons_of_mem _ hx)) hidx']
      rfl

/-- Deduplicates consecutive length-`L` chunks of `raw` (`raw.length / L` chunks), retaining the
first occurrence of each distinct chunk. -/
def dedupChunks (L : ℕ) (raw : List Bool) : List Bool :=
  let cnt := raw.length / L
  (List.range cnt).flatMap fun q ↦
    if (List.range q).any (fun q' ↦ decide (sliceBits raw (q' * L) L = sliceBits raw (q * L) L))
    then []
    else sliceBits raw (q * L) L

/-- Unfolding lemma for `dedupChunks`. -/
lemma dedupChunks_def (L : ℕ) (raw : List Bool) :
    dedupChunks L raw =
      let cnt := raw.length / L
      (List.range cnt).flatMap fun q ↦
        if (List.range q).any
            (fun q' ↦ decide (sliceBits raw (q' * L) L = sliceBits raw (q * L) L))
        then []
        else sliceBits raw (q * L) L := by rfl

private lemma exists_length_dedupChunks_mul (L : ℕ) (raw : List Bool) :
    ∃ c : ℕ, (dedupChunks L raw).length = c * L := by
  have hgen : ∀ (xs : List ℕ) (f : ℕ → List Bool),
      (∀ q ∈ xs, ∃ c : ℕ, (f q).length = c * L) →
      ∃ C : ℕ, (xs.flatMap f).length = C * L := by
    intro xs f hf
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons x xs ih =>
      obtain ⟨c₁, hc₁⟩ := hf x List.mem_cons_self
      obtain ⟨c₂, hc₂⟩ := ih fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)
      exact ⟨c₁ + c₂, by simp only [List.flatMap_cons, List.length_append, hc₁, hc₂]; ring⟩
  refine hgen (List.range (raw.length / L)) _ fun q _ ↦ ?_
  split_ifs <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]

private def dedupStep {α : Type*} [DecidableEq α] (acc : List α) (x : α) : List α :=
  if x ∈ acc then acc else acc ++ [x]

private def dedupFirst {α : Type*} [DecidableEq α] (xs : List α) : List α :=
  xs.foldl dedupStep []

private lemma mem_foldl_dedupStep {α : Type*} [DecidableEq α] (xs acc : List α) (y : α) :
    y ∈ xs.foldl dedupStep acc ↔ y ∈ acc ∨ y ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    dsimp only [List.foldl_cons, dedupStep]
    split_ifs with hx
    · rw [ih, List.mem_cons]
      exact ⟨fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inr),
        fun h ↦ h.elim Or.inl fun h2 ↦ h2.elim (fun hyx ↦ Or.inl (hyx ▸ hx)) Or.inr⟩
    · rw [ih, List.mem_append, List.mem_singleton, List.mem_cons, or_assoc]

private lemma mem_dedupFirst {α : Type*} [DecidableEq α] {xs : List α} {y : α} :
    y ∈ dedupFirst xs ↔ y ∈ xs := by
  simpa [dedupFirst] using mem_foldl_dedupStep xs [] y

private lemma nodup_foldl_dedupStep {α : Type*} [DecidableEq α] (xs : List α) {acc : List α}
    (hacc : acc.Nodup) : (xs.foldl dedupStep acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    dsimp only [List.foldl_cons, dedupStep]
    split_ifs with hx
    · exact ih hacc
    · apply ih
      rw [List.nodup_append]
      exact ⟨hacc, List.nodup_singleton x,
        fun a ha b hb hab ↦ hx (by subst hab; exact List.mem_singleton.mp hb ▸ ha)⟩

private lemma nodup_dedupFirst {α : Type*} [DecidableEq α] (xs : List α) :
    (dedupFirst xs).Nodup :=
  nodup_foldl_dedupStep xs List.nodup_nil

private lemma dedupFirst_of_nodup {α : Type*} [DecidableEq α] {cs : List α} (hnd : cs.Nodup) :
    dedupFirst cs = cs := by
  induction cs using List.reverseRecOn with
  | nil => rfl
  | append_singleton cs x ih =>
    rw [List.nodup_append] at hnd
    have hx : x ∉ cs := fun hm ↦ hnd.2.2 x hm x (List.mem_singleton_self x) rfl
    simp only [dedupFirst, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [show cs.foldl dedupStep [] = cs from ih hnd.1, dedupStep, ite_eq_right hx]

private lemma prefix_foldl_dedupStep {α : Type*} [DecidableEq α] (xs acc : List α) :
    acc <+: xs.foldl dedupStep acc := by
  induction xs generalizing acc with
  | nil => exact List.prefix_refl acc
  | cons x xs ih =>
    dsimp only [List.foldl_cons, dedupStep]
    split_ifs
    · exact ih acc
    · exact (List.prefix_append acc [x]).trans (ih (acc ++ [x]))

private lemma prefix_dedupFirst_append {α : Type*} [DecidableEq α] {cs : List α}
    (hnd : cs.Nodup) (more : List α) :
    cs <+: dedupFirst (cs ++ more) := by
  rw [dedupFirst, List.foldl_append, show cs.foldl dedupStep [] = dedupFirst cs from rfl,
    dedupFirst_of_nodup hnd]
  exact prefix_foldl_dedupStep more cs

private lemma dedupFirst_map_of_injOn {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Set α} {f : α → β} (hf : Set.InjOn f S) {xs : List α} (hxs : ∀ x ∈ xs, x ∈ S) :
    dedupFirst (xs.map f) = (dedupFirst xs).map f := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    have hxs₀ : ∀ y ∈ xs, y ∈ S := fun y hy ↦ hxs y (List.mem_append_left _ hy)
    have hxS : x ∈ S := hxs x (List.mem_append_right _ (List.mem_singleton_self x))
    have ih' : (xs.map f).foldl dedupStep [] = (xs.foldl dedupStep []).map f := ih hxs₀
    simp only [dedupFirst, List.map_append, List.map_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    rw [ih']
    have hmem_iff : f x ∈ (xs.foldl dedupStep []).map f ↔ x ∈ xs.foldl dedupStep [] :=
      ⟨fun hm ↦ by
        rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩
        exact hf (hxs₀ y ((mem_dedupFirst (xs := xs)).mp hy)) hxS hyx ▸ hy,
       List.mem_map_of_mem⟩
    dsimp only [dedupStep]
    by_cases hx : x ∈ xs.foldl dedupStep []
    · rw [ite_eq_left (hmem_iff.mpr hx), ite_eq_left hx]
    · rw [ite_eq_right (mt hmem_iff.mp hx), ite_eq_right hx, List.map_append, List.map_singleton]

private lemma dedupChunks_flatten_eq {L : ℕ} (hL : 0 < L) (chunks : List (List Bool))
    (hc : ∀ c ∈ chunks, c.length = L) :
    dedupChunks L chunks.flatten = (dedupFirst chunks).flatten := by
  induction chunks using List.reverseRecOn with
  | nil => simp [dedupChunks, dedupFirst]
  | append_singleton cs c ih =>
    have hcs : ∀ u ∈ cs, u.length = L := fun u hu ↦ hc u (List.mem_append_left _ hu)
    have hcnt : (cs ++ [c]).flatten.length / L = cs.length + 1 := by
      rw [length_flatten_of_uniform (cs ++ [c]) L hc, Nat.mul_div_cancel _ hL,
        List.length_append, List.length_singleton]
    have hcnt₀ : cs.flatten.length / L = cs.length := by
      rw [length_flatten_of_uniform cs L hcs, Nat.mul_div_cancel _ hL]
    dsimp only [dedupChunks]
    rw [hcnt, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hslice_lt : ∀ q (hq : q < cs.length),
        sliceBits (cs ++ [c]).flatten (q * L) L = cs[q] := fun q hq ↦ by
      have hq' : q < (cs ++ [c]).length := by simp; omega
      rw [sliceBits_flatten (cs ++ [c]) L hc hq', List.getElem_append_left hq]
    have hslice_last : sliceBits (cs ++ [c]).flatten (cs.length * L) L = c := by
      have hq' : cs.length < (cs ++ [c]).length := by simp
      rw [sliceBits_flatten (cs ++ [c]) L hc hq', List.getElem_append_right le_rfl]; simp
    have hprefix_eq : ((List.range cs.length).flatMap fun q ↦
        if (List.range q).any (fun q' ↦
            decide (sliceBits (cs ++ [c]).flatten (q' * L) L =
              sliceBits (cs ++ [c]).flatten (q * L) L))
        then []
        else sliceBits (cs ++ [c]).flatten (q * L) L) = dedupChunks L cs.flatten := by
      dsimp only [dedupChunks]
      rw [hcnt₀]
      refine List.flatMap_congr fun q hq ↦ ?_
      have hq_lt : q < cs.length := List.mem_range.mp hq
      rw [hslice_lt q hq_lt, sliceBits_flatten cs L hcs hq_lt]
      have hany : ((List.range q).any fun q' ↦
          decide (sliceBits (cs ++ [c]).flatten (q' * L) L = cs[q])) =
          ((List.range q).any fun q' ↦ decide (sliceBits cs.flatten (q' * L) L = cs[q])) := by
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        refine exists_congr fun q' ↦ and_congr_right fun hq' ↦ ?_
        have hq'_lt : q' < cs.length := (List.mem_range.mp hq').trans hq_lt
        rw [hslice_lt q' hq'_lt, sliceBits_flatten cs L hcs hq'_lt]
      rw [hany]
    rw [hprefix_eq, ih hcs, hslice_last]
    have hany_last : ((List.range cs.length).any fun q' ↦
        decide (sliceBits (cs ++ [c]).flatten (q' * L) L = c)) = decide (c ∈ cs) := by
      rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
      refine ⟨fun ⟨q', hq', heq⟩ ↦ ?_, fun hmem ↦ ?_⟩
      · have hq'_lt : q' < cs.length := List.mem_range.mp hq'
        rw [hslice_lt q' hq'_lt, decide_eq_true_eq] at heq
        exact heq ▸ List.getElem_mem hq'_lt
      · obtain ⟨q', hq'_lt, hget⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨q', List.mem_range.mpr hq'_lt, by rw [hslice_lt q' hq'_lt, decide_eq_true_eq, hget]⟩
    rw [hany_last]
    simp only [dedupFirst, List.foldl_append, List.foldl_cons, List.foldl_nil, dedupStep]
    have hmem_df : c ∈ cs.foldl dedupStep [] ↔ c ∈ cs := mem_dedupFirst
    by_cases hmem : c ∈ cs
    · have hdf : c ∈ cs.foldl dedupStep [] := hmem_df.mpr hmem
      simp [hmem, hdf]
    · have hdf : c ∉ cs.foldl dedupStep [] := mt hmem_df.mp hmem
      simp [hmem, hdf, List.flatten_append]

/-- Predicate asserting that every entry of `M : MaxTimesMat k` has binary encoding length at most
`W`. -/
def FitsWidth {k : ℕ} (W : ℕ) (M : MaxTimesMat k) : Prop :=
  ∀ i j : Fin k, (encodeBinaryNat (M i j : ℕ)).length ≤ W

/-- Unfolding lemma for `FitsWidth`. -/
lemma fitsWidth_def {k : ℕ} (W : ℕ) (M : MaxTimesMat k) :
    FitsWidth W M = ∀ i j : Fin k, (encodeBinaryNat (M i j : ℕ)).length ≤ W := by rfl

/-- Every matrix whose binary size is at most `W` satisfies `FitsWidth W`. -/
lemma fitsWidth_of_size2MatMaxTimes_le {k : ℕ} [NeZero k] {W : ℕ} {M : MaxTimesMat k}
    (h : size2MatMaxTimes M ≤ W) : FitsWidth W M := by
  intro i j
  rw [length_encodeBinaryNat_eq_size2Nat]
  have hs1 : size2Nat (M i j : ℕ) ≤ ∑ c : Fin k, size2Nat (M i c : ℕ) :=
    Finset.single_le_sum (f := fun c ↦ size2Nat (M i c : ℕ))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hs2 : (∑ c : Fin k, size2Nat (M i c : ℕ)) ≤
      ∑ r : Fin k, ∑ c : Fin k, size2Nat (M r c : ℕ) :=
    Finset.single_le_sum (f := fun r ↦ ∑ c : Fin k, size2Nat (M r c : ℕ))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hk2 : 1 ≤ k ^ 2 := by have hk := NeZero.pos k; nlinarith
  rw [size2MatMaxTimes_def] at h; omega

/-- The target matrix `I.target` fits in `size2InstMaxTimes I` bits per entry. -/
lemma fitsWidth_target {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k)) :
    FitsWidth (size2InstMaxTimes I) I.target := by
  apply fitsWidth_of_size2MatMaxTimes_le; rw [size2InstMaxTimes_def]; omega

/-- Every weight matrix `Wmat ∈ I.weights` fits in `size2InstMaxTimes I` bits per entry. -/
lemma fitsWidth_weight_of_mem {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k))
    {Wmat : MaxTimesMat k} (hW : Wmat ∈ I.weights) :
    FitsWidth (size2InstMaxTimes I) Wmat := by
  apply fitsWidth_of_size2MatMaxTimes_le
  have hle : size2MatMaxTimes Wmat ≤ (I.weights.map size2MatMaxTimes).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨Wmat, hW, rfl⟩)
  rw [size2InstMaxTimes_def]; omega

/-- Right-factor bit-width closure: if `mulMaxTimes A X = Y` and `FitsWidth W Y`, then
`FitsWidth W X`. -/
lemma fitsWidth_of_mulMaxTimes {k : ℕ} [NeZero k] {W : ℕ} {A X Y : MaxTimesMat k}
    (hY : FitsWidth W Y) (hmul : mulMaxTimes A X = Y) :
    FitsWidth W X := by
  intro i j
  have hle : (X i j : ℕ) ≤ (Y i j : ℕ) := by
    have h1 : (A i i : ℕ) * (X i j : ℕ) ≤ (mulMaxTimes A X i j : ℕ) := by
      rw [coe_mulMaxTimes_apply]
      exact Finset.le_sup' (fun l : Fin k ↦ (A i l : ℕ) * (X l j : ℕ)) (Finset.mem_univ i)
    have h2 : 1 ≤ (A i i : ℕ) := (A i i).2
    rw [hmul] at h1; nlinarith
  rw [length_encodeBinaryNat_eq_size2Nat]
  exact (size2Nat_mono hle).trans (by rw [← length_encodeBinaryNat_eq_size2Nat]; exact hY i j)

/-- Packs the `idx`-th matrix of `I.weights ++ [I.target]` (defaulting to `I.target`) into
`k ^ 2 * W` bits via `matPackMaxTimes W`. -/
def packInstMat {k : ℕ} (I : TropInst (MaxTimesMat k)) (W idx : ℕ) : List Bool :=
  matPackMaxTimes W ((I.weights ++ [I.target]).getD idx I.target)

/-- Unfolding lemma for `packInstMat`. -/
lemma packInstMat_def {k : ℕ} (I : TropInst (MaxTimesMat k)) (W idx : ℕ) :
    packInstMat I W idx = matPackMaxTimes W ((I.weights ++ [I.target]).getD idx I.target) := by
  rfl

/-- `packInstMat I W r` packs `I.weights[r]` when `r < I.weights.length`. -/
lemma packInstMat_weight {k : ℕ} (I : TropInst (MaxTimesMat k)) (W : ℕ) {r : ℕ}
    (hr : r < I.weights.length) :
    packInstMat I W r = matPackMaxTimes W (I.weights[r]'hr) := by
  rw [packInstMat_def, List.getD_eq_getElem _ I.target (by simp; omega),
    List.getElem_append_left hr]

/-- `packInstMat I W I.weights.length` packs `I.target`. -/
lemma packInstMat_target {k : ℕ} (I : TropInst (MaxTimesMat k)) (W : ℕ) :
    packInstMat I W I.weights.length = matPackMaxTimes W I.target := by
  rw [packInstMat_def, List.getD_eq_getElem _ I.target (by simp),
    List.getElem_append_right le_rfl]; simp

/-! ### Phase 1: Truncated Right-Factor Closure (`buildGenericTable`) -/

/-- Bounded linear-system query for pair index `p` (`idx = p / n`, `r = p % n`) on packed
dictionary buffer `buf`. -/
def closureQuery (k : ℕ) [NeZero k] (I : TropInst (MaxTimesMat k)) (buf : List Bool) (p : ℕ) :
    List Bool :=
  let m := (encodeBinMaxTimesInst k I).length
  let n := I.weights.length
  let L := k ^ 2 * m
  let cap := m ^ (k ^ 2 + 2)
  linSolPackBits k ((m, cap), (packInstMat I m (p % n), sliceBits buf ((p / n) * L) L))

/-- Unfolding lemma for `closureQuery`. -/
lemma closureQuery_def (k : ℕ) [NeZero k] (I : TropInst (MaxTimesMat k)) (buf : List Bool)
    (p : ℕ) :
    closureQuery k I buf p =
      let m := (encodeBinMaxTimesInst k I).length
      let n := I.weights.length
      let L := k ^ 2 * m
      let cap := m ^ (k ^ 2 + 2)
      linSolPackBits k
        ((m, cap), (packInstMat I m (p % n), sliceBits buf ((p / n) * L) L)) := by rfl

/-- Single bounded closure step on state `st : List Bool`, where `st.headD true` is the overflow
flag and `st.tail` concatenates distinct packed matrices of bit-length `k ^ 2 * m`. -/
def closureStep (k : ℕ) [NeZero k] (q : (TropInst (MaxTimesMat k) × ℕ) × List Bool) : List Bool :=
  let I := q.1.1
  let st := q.2
  if st.headD true then [true]
  else
    let m := (encodeBinMaxTimesInst k I).length
    let n := I.weights.length
    let L := k ^ 2 * m
    let D := m ^ (k ^ 2 + 3)
    let buf := st.tail
    let K := buf.length / L
    if (List.range (K * n)).any (fun p ↦ (closureQuery k I buf p).headD true) then [true]
    else
      let gen := (List.range (K * n)).flatMap fun p ↦ (closureQuery k I buf p).tail
      let dedup := dedupChunks L (buf ++ gen)
      if D < dedup.length / L then [true]
      else false :: dedup

/-- Unfolding lemma for `closureStep`. -/
lemma closureStep_def (k : ℕ) [NeZero k] (q : (TropInst (MaxTimesMat k) × ℕ) × List Bool) :
    closureStep k q =
      let I := q.1.1
      let st := q.2
      if st.headD true then [true]
      else
        let m := (encodeBinMaxTimesInst k I).length
        let n := I.weights.length
        let L := k ^ 2 * m
        let D := m ^ (k ^ 2 + 3)
        let buf := st.tail
        let K := buf.length / L
        if (List.range (K * n)).any (fun p ↦ (closureQuery k I buf p).headD true) then [true]
        else
          let gen := (List.range (K * n)).flatMap fun p ↦ (closureQuery k I buf p).tail
          let dedup := dedupChunks L (buf ++ gen)
          if D < dedup.length / L then [true]
          else false :: dedup := by rfl

private lemma chunkWidth_pos (k : ℕ) [NeZero k] (I : TropInst (MaxTimesMat k)) :
    0 < k ^ 2 * (encodeBinMaxTimesInst k I).length := by
  have hk2 : 1 ≤ k ^ 2 := by have hk := NeZero.pos k; nlinarith
  have hm : 1 ≤ (encodeBinMaxTimesInst k I).length := by
    rw [length_encodeBinMaxTimesInst]
    have hle := two_mul_sq_sub_one_le_size2InstMaxTimes I; omega
  exact Nat.mul_pos (by omega) (by omega)

/-- Unconditional polynomial state-length bound on `closureStep k q`: the output bit list has
length at most `1 + k ^ 2 * m ^ (k ^ 2 + 4)` where `m = (encodeBinMaxTimesInst k q.1.1).length`. -/
lemma length_closureStep_le (k : ℕ) [NeZero k] (q : (TropInst (MaxTimesMat k) × ℕ) × List Bool) :
    (closureStep k q).length ≤
      1 + k ^ 2 * (encodeBinMaxTimesInst k q.1.1).length ^ (k ^ 2 + 4) := by
  dsimp only [closureStep]
  split_ifs with h1 h2 h3
  · simp
  · simp
  · simp
  · set m := (encodeBinMaxTimesInst k q.1.1).length
    set L := k ^ 2 * m
    have hL : 0 < L := chunkWidth_pos k q.1.1
    set raw := q.2.tail ++
      (List.range (q.2.tail.length / L * q.1.1.weights.length)).flatMap
        fun p ↦ (closureQuery k q.1.1 q.2.tail p).tail
    have hleD : (dedupChunks L raw).length / L ≤ m ^ (k ^ 2 + 3) := Nat.not_lt.mp h3
    obtain ⟨c, hc⟩ := exists_length_dedupChunks_mul L raw
    have hcD : c ≤ m ^ (k ^ 2 + 3) := by
      rw [hc, Nat.mul_div_cancel _ hL] at hleD; exact hleD
    have hmul : c * L ≤ k ^ 2 * m ^ (k ^ 2 + 4) := by
      calc c * L ≤ m ^ (k ^ 2 + 3) * L := Nat.mul_le_mul_right L hcD
        _ = m ^ (k ^ 2 + 3) * (k ^ 2 * m) := rfl
        _ = k ^ 2 * m ^ (k ^ 2 + 4) := by
            rw [show k ^ 2 + 4 = (k ^ 2 + 3) + 1 by omega, pow_succ]; ring
    rw [List.length_cons, hc]; omega

/-- Builds the truncated right-factor dictionary for `I : TropInst (MaxTimesMat k)` by iterating
`closureStep k` for `m ^ (k ^ 2 + 3)` steps starting from `false :: matPackMaxTimes m I.target`. -/
def buildGenericTable (k : ℕ) [NeZero k] (I : TropInst (MaxTimesMat k)) : List Bool :=
  let m := (encodeBinMaxTimesInst k I).length
  iterUnary (closureStep k)
    (fun J ↦
      let mJ := (encodeBinMaxTimesInst k J).length
      false :: packInstMat J mJ J.weights.length)
    I (m ^ (k ^ 2 + 3))

/-- Unfolding lemma for `buildGenericTable`. -/
lemma buildGenericTable_def (k : ℕ) [NeZero k] (I : TropInst (MaxTimesMat k)) :
    buildGenericTable k I =
      let m := (encodeBinMaxTimesInst k I).length
      iterUnary (closureStep k)
        (fun J ↦
          let mJ := (encodeBinMaxTimesInst k J).length
          false :: packInstMat J mJ J.weights.length)
        I (m ^ (k ^ 2 + 3)) := by rfl

private def genStepMats {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k))
    (ms : List (MaxTimesMat k)) : List (MaxTimesMat k) :=
  let n := I.weights.length
  (List.range (ms.length * n)).flatMap fun p ↦
    let Wmat := I.weights.getD (p % n) I.target
    let Ymat := ms.getD (p / n) I.target
    (List.range (linSolCountMaxTimes Wmat Ymat)).map (decodeGlobalMaxTimes Wmat Ymat)

private def nextClosureMats {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k))
    (ms : List (MaxTimesMat k)) : List (MaxTimesMat k) :=
  dedupFirst (ms ++ genStepMats I ms)

private def closureSeq {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k)) :
    ℕ → List (MaxTimesMat k)
  | 0 => [I.target]
  | t + 1 => nextClosureMats I (closureSeq I t)

private lemma mem_genStepMats_iff {k : ℕ} [NeZero k] {I : TropInst (MaxTimesMat k)}
    {ms : List (MaxTimesMat k)} {X : MaxTimesMat k} :
    X ∈ genStepMats I ms ↔
      ∃ Wmat ∈ I.weights, ∃ Ymat ∈ ms, mulMaxTimes Wmat X = Ymat := by
  dsimp only [genStepMats]; rw [List.mem_flatMap]; constructor
  · rintro ⟨p, hp_mem, hX⟩
    have hp : p < ms.length * I.weights.length := List.mem_range.mp hp_mem
    have hn : 0 < I.weights.length := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hp
    have hidx : p / I.weights.length < ms.length := by
      rw [Nat.mul_comm] at hp; exact Nat.div_lt_of_lt_mul hp
    have hr : p % I.weights.length < I.weights.length := Nat.mod_lt p hn
    rcases List.mem_map.mp hX with ⟨g, hg_mem, rfl⟩
    have hsol := (decodeGlobalMaxTimes_bijOn (I.weights.getD (p % I.weights.length) I.target)
      (ms.getD (p / I.weights.length) I.target)).1 (List.mem_range.mp hg_mem)
    have hW_mem : I.weights.getD (p % I.weights.length) I.target ∈ I.weights := by
      rw [List.getD_eq_getElem _ I.target hr]; exact List.getElem_mem hr
    have hY_mem : ms.getD (p / I.weights.length) I.target ∈ ms := by
      rw [List.getD_eq_getElem _ I.target hidx]; exact List.getElem_mem hidx
    exact ⟨_, hW_mem, _, hY_mem, mem_linSolMaxTimes_iff.mp hsol⟩
  · rintro ⟨Wmat, hW, Ymat, hY, hmul⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hW
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hY
    have hp : idx * I.weights.length + r < ms.length * I.weights.length := by
      have h1 := Nat.mul_le_mul_right I.weights.length (show idx + 1 ≤ ms.length by omega)
      rw [Nat.add_one_mul] at h1; omega
    obtain ⟨g, hg_lt, hg_eq⟩ := (decodeGlobalMaxTimes_bijOn (I.weights[r]'hr) (ms[idx]'hidx)).2.2
      (mem_linSolMaxTimes_iff.mpr hmul)
    refine ⟨idx * I.weights.length + r, List.mem_range.mpr hp, ?_⟩
    rw [add_mul_div_of_lt hr, add_mul_mod_of_lt hr, List.getD_eq_getElem _ I.target hr,
      List.getD_eq_getElem _ I.target hidx, List.mem_map]
    exact ⟨g, List.mem_range.mpr hg_lt, hg_eq⟩

private lemma fitsWidth_nextClosureMats {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k))
    {ms : List (MaxTimesMat k)} (hms : ∀ M ∈ ms, FitsWidth (size2InstMaxTimes I) M) :
    ∀ M ∈ nextClosureMats I ms, FitsWidth (size2InstMaxTimes I) M := by
  intro M hM; rw [nextClosureMats, mem_dedupFirst, List.mem_append] at hM
  rcases hM with hM | hM
  · exact hms M hM
  · obtain ⟨_, _, Ymat, hY, hmul⟩ := mem_genStepMats_iff.mp hM
    exact fitsWidth_of_mulMaxTimes (hms Ymat hY) hmul

private lemma closureStep_of_packed {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k)) (t : ℕ)
    {ms : List (MaxTimesMat k)} (hms_fit : ∀ M ∈ ms, FitsWidth (size2InstMaxTimes I) M) :
    let m := (encodeBinMaxTimesInst k I).length
    let cap := m ^ (k ^ 2 + 2)
    let D := m ^ (k ^ 2 + 3)
    let st := false :: (ms.map (matPackMaxTimes m)).flatten
    ((∀ Wmat ∈ I.weights, ∀ Ymat ∈ ms, (linSolMaxTimes Wmat Ymat).ncard ≤ cap) ∧
        (nextClosureMats I ms).length ≤ D →
      closureStep k ((I, t), st) =
        false :: ((nextClosureMats I ms).map (matPackMaxTimes m)).flatten) ∧
    (¬ ((∀ Wmat ∈ I.weights, ∀ Ymat ∈ ms, (linSolMaxTimes Wmat Ymat).ncard ≤ cap) ∧
        (nextClosureMats I ms).length ≤ D) →
      closureStep k ((I, t), st) = [true]) := by
  intro m cap D st
  have hm_eq : m = size2InstMaxTimes I := length_encodeBinMaxTimesInst k I
  let L := k ^ 2 * m
  have hL : 0 < L := chunkWidth_pos k I
  let chunks := ms.map (matPackMaxTimes m)
  have hchunks_len : ∀ c ∈ chunks, c.length = L := by
    intro c hc; rcases List.mem_map.mp hc with ⟨M, _, rfl⟩; exact matPackMaxTimes_length m M
  have hK : chunks.flatten.length / (k ^ 2 * (encodeBinMaxTimesInst k I).length) = ms.length := by
    change chunks.flatten.length / L = ms.length
    rw [length_flatten_of_uniform chunks L hchunks_len, Nat.mul_div_cancel _ hL, List.length_map]
  have hstep_red : closureStep k ((I, t), st) =
      if (List.range (ms.length * I.weights.length)).any
          (fun p ↦ (closureQuery k I chunks.flatten p).headD true) then [true]
      else
        let gen := (List.range (ms.length * I.weights.length)).flatMap
          fun p ↦ (closureQuery k I chunks.flatten p).tail
        let dedup := dedupChunks L (chunks.flatten ++ gen)
        if D < dedup.length / L then [true] else false :: dedup := by
    have hraw : closureStep k ((I, t), st) =
        if (List.range ((chunks.flatten.length / (k ^ 2 * (encodeBinMaxTimesInst k I).length)) *
            I.weights.length)).any
            (fun p ↦ (closureQuery k I chunks.flatten p).headD true) then [true]
        else
          let gen := (List.range ((chunks.flatten.length /
              (k ^ 2 * (encodeBinMaxTimesInst k I).length)) * I.weights.length)).flatMap
            fun p ↦ (closureQuery k I chunks.flatten p).tail
          let dedup := dedupChunks (k ^ 2 * (encodeBinMaxTimesInst k I).length)
            (chunks.flatten ++ gen)
          if (encodeBinMaxTimesInst k I).length ^ (k ^ 2 + 3) <
              dedup.length / (k ^ 2 * (encodeBinMaxTimesInst k I).length) then [true]
          else false :: dedup := rfl
    rw [hraw, hK]
  have hquery_spec : ∀ p (hp : p < ms.length * I.weights.length),
      let Wmat := I.weights.getD (p % I.weights.length) I.target
      let Ymat := ms.getD (p / I.weights.length) I.target
      Wmat ∈ I.weights ∧ Ymat ∈ ms ∧
      (cap < (linSolMaxTimes Wmat Ymat).ncard → closureQuery k I chunks.flatten p = [true]) ∧
      ((linSolMaxTimes Wmat Ymat).ncard ≤ cap → closureQuery k I chunks.flatten p =
        false :: ((List.range (linSolCountMaxTimes Wmat Ymat)).flatMap fun g ↦
          matPackMaxTimes m (decodeGlobalMaxTimes Wmat Ymat g))) := by
    intro p hp
    have hn : 0 < I.weights.length := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hp
    have hidx : p / I.weights.length < ms.length := by
      rw [Nat.mul_comm] at hp; exact Nat.div_lt_of_lt_mul hp
    have hr : p % I.weights.length < I.weights.length := Nat.mod_lt p hn
    let Wmat := I.weights.getD (p % I.weights.length) I.target
    let Ymat := ms.getD (p / I.weights.length) I.target
    have hW_eq : Wmat = I.weights[p % I.weights.length]'hr := List.getD_eq_getElem _ I.target hr
    have hY_eq : Ymat = ms[p / I.weights.length]'hidx := List.getD_eq_getElem _ I.target hidx
    have hW_mem : Wmat ∈ I.weights := hW_eq ▸ List.getElem_mem hr
    have hY_mem : Ymat ∈ ms := hY_eq ▸ List.getElem_mem hidx
    have hpackW : packInstMat I m (p % I.weights.length) = matPackMaxTimes m Wmat := by
      rw [packInstMat_weight I m hr, hW_eq]
    have hsliceY : sliceBits chunks.flatten ((p / I.weights.length) * L) L =
        matPackMaxTimes m Ymat := by
      have hidx_c : p / I.weights.length < chunks.length := by rw [List.length_map]; exact hidx
      rw [sliceBits_flatten chunks L hchunks_len hidx_c, List.getElem_map, hY_eq]
    dsimp only [closureQuery]; rw [hpackW, hsliceY]
    have hspec := linSolPackBits_spec m cap Wmat Ymat
      (hm_eq ▸ fitsWidth_weight_of_mem I hW_mem) (hm_eq ▸ hms_fit Ymat hY_mem)
    exact ⟨hW_mem, hY_mem, hspec.1, fun hle ↦ by
      rw [linSolCountMaxTimes_eq_ncard]; exact hspec.2 hle⟩
  have hbody : (∀ Wmat ∈ I.weights, ∀ Ymat ∈ ms, (linSolMaxTimes Wmat Ymat).ncard ≤ cap) →
      closureStep k ((I, t), st) =
        if D < (nextClosureMats I ms).length then [true]
        else false :: ((nextClosureMats I ms).map (matPackMaxTimes m)).flatten := by
    intro hall_cap
    rw [hstep_red]
    have hany_false : ((List.range (ms.length * I.weights.length)).any fun p ↦
        (closureQuery k I chunks.flatten p).headD true) = false := by
      rw [List.any_eq_false]
      intro p hp_mem
      obtain ⟨hW_mem, hY_mem, _, hok_q⟩ := hquery_spec p (List.mem_range.mp hp_mem)
      rw [hok_q (hall_cap _ hW_mem _ hY_mem), List.headD_cons]; decide
    rw [hany_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hfl : ∀ (xs : List ℕ) (f : ℕ → List (List Bool)),
        (xs.flatMap f).flatten = xs.flatMap fun x ↦ (f x).flatten := by
      intro xs f
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [List.flatMap_cons, List.flatten_append, ih]
    have hfm : ∀ (xs : List ℕ) (g : ℕ → List Bool), xs.flatMap g = (xs.map g).flatten := by
      intro xs g; induction xs with | nil => rfl | cons _ _ ih => simp [List.flatMap_cons, ih]
    have hgen_eq : ((List.range (ms.length * I.weights.length)).flatMap fun p ↦
        (closureQuery k I chunks.flatten p).tail) =
        ((genStepMats I ms).map (matPackMaxTimes m)).flatten := by
      dsimp only [genStepMats]
      rw [List.map_flatMap, hfl]
      refine List.flatMap_congr fun p hp_mem ↦ ?_
      obtain ⟨hW_mem, hY_mem, _, hok_q⟩ := hquery_spec p (List.mem_range.mp hp_mem)
      rw [hok_q (hall_cap _ hW_mem _ hY_mem), List.tail_cons, List.map_map, hfm]
      rfl
    rw [hgen_eq, ← List.flatten_append, ← List.map_append]
    let allMats := ms ++ genStepMats I ms
    have hall_fit : ∀ M ∈ allMats, M ∈ {A : MaxTimesMat k |
        ∀ i j : Fin k, (encodeBinaryNat (A i j : ℕ)).length ≤ m} := by
      intro M hM
      rw [Set.mem_ofPred_eq, hm_eq]
      rcases List.mem_append.mp hM with hM | hM
      · exact hms_fit M hM
      · obtain ⟨_, _, Ymat, hY, hmul⟩ := mem_genStepMats_iff.mp hM
        exact fitsWidth_of_mulMaxTimes (hms_fit Ymat hY) hmul
    have hall_chunks_len : ∀ c ∈ allMats.map (matPackMaxTimes m), c.length = L := by
      intro c hc; rcases List.mem_map.mp hc with ⟨M, _, rfl⟩; exact matPackMaxTimes_length m M
    have hdedup : dedupChunks L (allMats.map (matPackMaxTimes m)).flatten =
        ((nextClosureMats I ms).map (matPackMaxTimes m)).flatten := by
      rw [dedupChunks_flatten_eq hL _ hall_chunks_len,
        dedupFirst_map_of_injOn (matPackMaxTimes_injOn m) hall_fit]; rfl
    rw [hdedup]
    have hnext_len : ∀ c ∈ (nextClosureMats I ms).map (matPackMaxTimes m), c.length = L := by
      intro c hc; rcases List.mem_map.mp hc with ⟨M, _, rfl⟩; exact matPackMaxTimes_length m M
    have hdiv_next : ((nextClosureMats I ms).map (matPackMaxTimes m)).flatten.length / L =
        (nextClosureMats I ms).length := by
      rw [length_flatten_of_uniform _ L hnext_len, Nat.mul_div_cancel _ hL, List.length_map]
    rw [hdiv_next]
  constructor
  · rintro ⟨hall_cap, hD⟩
    rw [hbody hall_cap, ite_eq_right (Nat.not_lt.mpr hD)]
  · intro hnot
    by_cases hall_cap : ∀ Wmat ∈ I.weights, ∀ Ymat ∈ ms, (linSolMaxTimes Wmat Ymat).ncard ≤ cap
    · have hD : D < (nextClosureMats I ms).length :=
        Nat.lt_of_not_le fun hle ↦ hnot ⟨hall_cap, hle⟩
      rw [hbody hall_cap, ite_eq_left hD]
    · push Not at hall_cap
      rcases hall_cap with ⟨Wmat, hW, Ymat, hY, hgt⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hW
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hY
      have hp : idx * I.weights.length + r < ms.length * I.weights.length := by
        have h1 : (idx + 1) * I.weights.length ≤ ms.length * I.weights.length :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_one_mul] at h1; omega
      have hdiv : (idx * I.weights.length + r) / I.weights.length = idx := add_mul_div_of_lt hr
      have hmod : (idx * I.weights.length + r) % I.weights.length = r := add_mul_mod_of_lt hr
      rw [hstep_red]
      have hany_true : ((List.range (ms.length * I.weights.length)).any fun p ↦
          (closureQuery k I chunks.flatten p).headD true) = true := by
        rw [List.any_eq_true]
        refine ⟨idx * I.weights.length + r, List.mem_range.mpr hp, ?_⟩
        have hq := (hquery_spec (idx * I.weights.length + r) hp).2.2.1
          (by rwa [hmod, hdiv, List.getD_eq_getElem _ I.target hr,
            List.getD_eq_getElem _ I.target hidx])
        rw [hq, List.headD_cons]
      rw [ite_eq_left hany_true]

/-- Soundness of Phase 1 on arbitrary instances: whenever `(buildGenericTable k I).headD true` is
`false`, `(buildGenericTable k I).tail` decodes to a duplicate-free list `cs` of matrices starting
at `I.target`, fitting in `m` bits per entry, of length at most `m ^ (k ^ 2 + 3)`, and closed
under one-sided linear preimages `linSolMaxTimes Wmat ·` for every `Wmat ∈ I.weights`. -/
theorem exists_closed_table_of_buildGenericTable_ok {k : ℕ} [NeZero k]
    {I : TropInst (MaxTimesMat k)} (hok : (buildGenericTable k I).headD true = false) :
    let m := (encodeBinMaxTimesInst k I).length
    ∃ cs : List (MaxTimesMat k),
      (buildGenericTable k I).tail = (cs.map (matPackMaxTimes m)).flatten ∧
      cs.Nodup ∧
      cs ≠ [] ∧
      cs[0]? = some I.target ∧
      cs.length ≤ m ^ (k ^ 2 + 3) ∧
      (∀ M ∈ cs, FitsWidth m M) ∧
      (∀ Wmat ∈ I.weights, ∀ Ymat ∈ cs, ∀ X : MaxTimesMat k,
        mulMaxTimes Wmat X = Ymat → X ∈ cs) := by
  set m := (encodeBinMaxTimesInst k I).length
  have hm_eq : m = size2InstMaxTimes I := length_encodeBinMaxTimesInst k I
  set D := m ^ (k ^ 2 + 3)
  let initFn : TropInst (MaxTimesMat k) → List Bool := fun J ↦
    let mJ := (encodeBinMaxTimesInst k J).length
    false :: packInstMat J mJ J.weights.length
  have hhead_mono : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ →
      (iterUnary (closureStep k) initFn I t₁).headD true = true →
      (iterUnary (closureStep k) initFn I t₂).headD true = true := by
    intro t₁ t₂ hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => exact id
    | succ d ih =>
      intro h1
      rw [Nat.add_succ, iterUnary_succ]
      have hd := ih (by omega) h1
      dsimp only [closureStep]
      rw [ite_eq_left hd, List.headD_cons]
  have hno_err : ∀ t ≤ D, (iterUnary (closureStep k) initFn I t).headD true = false := by
    intro t ht
    cases h : (iterUnary (closureStep k) initFn I t).headD true
    · rfl
    · exfalso
      have hD := hhead_mono ht h
      rw [show iterUnary (closureStep k) initFn I D = buildGenericTable k I from rfl] at hD
      rw [hok] at hD; cases hD
  have hinv : ∀ t ≤ D,
      iterUnary (closureStep k) initFn I t =
        false :: ((closureSeq I t).map (matPackMaxTimes m)).flatten ∧
      (closureSeq I t).Nodup ∧
      (closureSeq I t)[0]? = some I.target ∧
      (closureSeq I t).length ≤ D ∧
      (∀ M ∈ closureSeq I t, FitsWidth (size2InstMaxTimes I) M) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hm_pos : 1 ≤ m := by
        have hk2 : 1 ≤ k ^ 2 := by have hk := NeZero.pos k; nlinarith
        rw [hm_eq]; have := two_mul_sq_sub_one_le_size2InstMaxTimes I; omega
      have hD_pos : 1 ≤ D := Nat.one_le_pow _ _ hm_pos
      have hinit : iterUnary (closureStep k) initFn I 0 =
          false :: ([I.target].map (matPackMaxTimes m)).flatten := by
        rw [iterUnary_zero]; dsimp only [initFn]
        rw [packInstMat_target, List.map_singleton, List.flatten_singleton]
      refine ⟨hinit, List.nodup_singleton _, rfl, by simpa [closureSeq] using hD_pos, ?_⟩
      intro M hM; rw [closureSeq, List.mem_singleton] at hM; exact hM ▸ fitsWidth_target I
    | succ t ih =>
      intro ht1
      obtain ⟨hst, hnd, h0, _, hfit⟩ := ih (Nat.le_of_succ_le ht1)
      have hstep := closureStep_of_packed I t hfit
      have hcond : (∀ Wmat ∈ I.weights, ∀ Ymat ∈ closureSeq I t,
            (linSolMaxTimes Wmat Ymat).ncard ≤ m ^ (k ^ 2 + 2)) ∧
          (nextClosureMats I (closureSeq I t)).length ≤ D := by
        by_contra hbad
        have herr := hstep.2 hbad
        have hok_t1 := hno_err (t + 1) ht1
        rw [iterUnary_succ, hst, herr, List.headD_cons] at hok_t1; cases hok_t1
      have hpref : closureSeq I t <+: closureSeq I (t + 1) := prefix_dedupFirst_append hnd _
      have h0' : (closureSeq I (t + 1))[0]? = some I.target := by
        obtain ⟨_, h_app⟩ := hpref
        rw [← h_app]
        cases hseq : closureSeq I t with
        | nil => rw [hseq] at h0; simp at h0
        | cons x xs => rw [hseq, List.getElem?_cons_zero, Option.some.injEq] at h0; simp [h0]
      exact ⟨by rw [iterUnary_succ, hst, hstep.1 hcond]; rfl, nodup_dedupFirst _, h0',
        hcond.2, fitsWidth_nextClosureMats I hfit⟩
  have hex_ltD : ∃ t < D, closureSeq I (t + 1) = closureSeq I t := by
    by_contra hall_ne
    push Not at hall_ne
    have hgrow : ∀ t ≤ D, t + 1 ≤ (closureSeq I t).length := by
      intro t
      induction t with
      | zero => intro _; simp [closureSeq]
      | succ t ih =>
        intro ht1
        have h1 := ih (Nat.le_of_succ_le ht1)
        obtain ⟨tl, htl⟩ := prefix_dedupFirst_append (hinv t (Nat.le_of_succ_le ht1)).2.1
          (genStepMats I (closureSeq I t))
        have htl_ne : tl ≠ [] := by
          intro hnil; rw [hnil, List.append_nil] at htl
          exact hall_ne t (Nat.lt_of_succ_le ht1) htl.symm
        have htl_pos : 1 ≤ tl.length := List.length_pos_of_ne_nil htl_ne
        have hlen := congrArg List.length htl
        rw [List.length_append] at hlen; change _ = (closureSeq I (t + 1)).length at hlen
        omega
    have h1 := hgrow D le_rfl
    have h2 := (hinv D le_rfl).2.2.2.1
    omega
  obtain ⟨t₀, ht₀, hfix₀⟩ := hex_ltD
  have hfix_ge : ∀ d : ℕ, closureSeq I (t₀ + d) = closureSeq I t₀ := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih => rw [Nat.add_succ, closureSeq, ih, ← closureSeq, hfix₀]
  have hseqD_eq : closureSeq I D = closureSeq I t₀ := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht₀.le
    rw [hd, hfix_ge d]
  have hfixD : nextClosureMats I (closureSeq I D) = closureSeq I D := by
    rw [hseqD_eq, ← closureSeq, hfix₀]
  obtain ⟨hstD, hndD, h0D, hlenD, hfitD⟩ := hinv D le_rfl
  refine ⟨closureSeq I D, ?_, hndD, ?_, h0D, hlenD,
    fun M hM ↦ by rw [hm_eq]; exact hfitD M hM, ?_⟩
  · rw [show buildGenericTable k I = iterUnary (closureStep k) initFn I D from rfl, hstD,
      List.tail_cons]
  · intro hnil; rw [hnil] at h0D; simp at h0D
  · intro Wmat hW Ymat hY X hmul
    have hgen : X ∈ genStepMats I (closureSeq I D) :=
      mem_genStepMats_iff.mpr ⟨Wmat, hW, Ymat, hY, hmul⟩
    have hmem : X ∈ nextClosureMats I (closureSeq I D) := by
      rw [nextClosureMats, mem_dedupFirst, List.mem_append]; exact Or.inr hgen
    rwa [hfixD] at hmem

/-- Completeness of Phase 1 outside `badGenericSet k`: for every `I ∉ badGenericSet k`, neither the
per-call linear-system cap `m ^ (k ^ 2 + 2)` nor the dictionary cap `m ^ (k ^ 2 + 3)` overflows, so
`(buildGenericTable k I).headD true = false`. -/
theorem buildGenericTable_headD_eq_false_of_notMem_badGenericSet {k : ℕ} [NeZero k]
    {I : TropInst (MaxTimesMat k)} (hI : I ∉ badGenericSet k) :
    (buildGenericTable k I).headD true = false := by
  set m := (encodeBinMaxTimesInst k I).length
  have hm_eq : m = size2InstMaxTimes I := length_encodeBinMaxTimesInst k I
  set D := m ^ (k ^ 2 + 3)
  let initFn : TropInst (MaxTimesMat k) → List Bool := fun J ↦
    let mJ := (encodeBinMaxTimesInst k J).length
    false :: packInstMat J mJ J.weights.length
  have hinv : ∀ t ≤ D,
      iterUnary (closureStep k) initFn I t =
        false :: ((closureSeq I t).map (matPackMaxTimes m)).flatten ∧
      (closureSeq I t).Nodup ∧
      (∀ M ∈ closureSeq I t, FitsWidth (size2InstMaxTimes I) M) ∧
      (∀ M ∈ closureSeq I t,
        M = I.target ∨ ∃ P : MaxTimesMat k, mulMaxTimes P M = I.target) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hinit : iterUnary (closureStep k) initFn I 0 =
          false :: ([I.target].map (matPackMaxTimes m)).flatten := by
        rw [iterUnary_zero]; dsimp only [initFn]
        rw [packInstMat_target, List.map_singleton, List.flatten_singleton]
      refine ⟨hinit, List.nodup_singleton _, ?_, ?_⟩
      · intro M hM; rw [closureSeq, List.mem_singleton] at hM; exact hM ▸ fitsWidth_target I
      · intro M hM; rw [closureSeq, List.mem_singleton] at hM; exact Or.inl hM
    | succ t ih =>
      intro ht1
      obtain ⟨hst, hnd, hfit, hrf⟩ := ih (Nat.le_of_succ_le ht1)
      have hrf_next : ∀ M ∈ nextClosureMats I (closureSeq I t),
          M = I.target ∨ ∃ P : MaxTimesMat k, mulMaxTimes P M = I.target := by
        intro M hM
        rw [nextClosureMats, mem_dedupFirst, List.mem_append] at hM
        rcases hM with hM | hM
        · exact hrf M hM
        · obtain ⟨Wmat, _, Ymat, hY, hmul⟩ := mem_genStepMats_iff.mp hM
          rcases hrf Ymat hY with rfl | ⟨P, hPY⟩
          · exact Or.inr ⟨Wmat, hmul⟩
          · exact Or.inr ⟨mulMaxTimes P Wmat, by rw [mulMaxTimes_assoc, hmul, hPY]⟩
      have hall_cap : ∀ Wmat ∈ I.weights, ∀ Ymat ∈ closureSeq I t,
          (linSolMaxTimes Wmat Ymat).ncard ≤ m ^ (k ^ 2 + 2) := by
        intro Wmat _ Ymat hY; rw [hm_eq]
        exact ncard_linSolMaxTimes_le_of_notMem_badGenericSet hI (hrf Ymat hY) Wmat
      have hD_bound : (nextClosureMats I (closureSeq I t)).length ≤ D := by
        cases hw : I.weights with
        | nil =>
          have hseq0 : ∀ s : ℕ, closureSeq I s = [I.target] := by
            intro s
            induction s with
            | zero => rfl
            | succ s ihs =>
              rw [closureSeq, ihs, nextClosureMats]
              have hg0 : genStepMats I [I.target] = [] := by simp [genStepMats, hw]
              rw [hg0, List.append_nil, dedupFirst_of_nodup (List.nodup_singleton _)]
          have hg_nil : genStepMats I (closureSeq I t) = [] := by simp [genStepMats, hw]
          rw [nextClosureMats, hg_nil, List.append_nil, dedupFirst_of_nodup hnd,
            hseq0 t, List.length_singleton]
          have hm_pos : 1 ≤ m := by
            have hk2 : 1 ≤ k ^ 2 := by have hk := NeZero.pos k; nlinarith
            rw [hm_eq]; have := two_mul_sq_sub_one_le_size2InstMaxTimes I; omega
          exact Nat.one_le_pow _ _ hm_pos
        | cons W₀ ws =>
          have hm_ge2 : 2 ≤ m := by
            rw [hm_eq, size2InstMaxTimes_def, hw]
            have hC := two_mul_sq_sub_one_le_size2MatMaxTimes I.target
            have hk2 : 1 ≤ k ^ 2 := by have hk := NeZero.pos k; nlinarith
            simp only [List.length_cons]; omega
          let nxt := nextClosureMats I (closureSeq I t)
          have hnd_nxt : nxt.Nodup := nodup_dedupFirst _
          let RF : Set (MaxTimesMat k) :=
            {Y : MaxTimesMat k | ∃ P : MaxTimesMat k, mulMaxTimes P Y = I.target}
          have hfin_ins : (insert I.target RF).Finite :=
            (finite_rightFactorsMaxTimes I.target).insert I.target
          have hsub : (nxt.toFinset : Set (MaxTimesMat k)) ⊆ insert I.target RF := by
            intro M hM
            rw [Finset.mem_coe, List.mem_toFinset] at hM
            rcases hrf_next M hM with rfl | hP
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ hP
          have hcard_eq : nxt.length = (nxt.toFinset : Set (MaxTimesMat k)).ncard := by
            rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd_nxt]
          have hle1 : nxt.length ≤ 1 + RF.ncard := by
            rw [hcard_eq]
            exact (Set.ncard_le_ncard hsub hfin_ins).trans
              ((Set.ncard_insert_le I.target RF).trans (by omega))
          have hle2 : RF.ncard ≤ m ^ (k ^ 2 + 2) := by
            rw [hm_eq]; exact ncard_rightFactorsMaxTimes_le_of_notMem_badGenericSet hI
          calc nxt.length ≤ 1 + m ^ (k ^ 2 + 2) := by omega
            _ ≤ 2 * m ^ (k ^ 2 + 2) := by
                have hp : 1 ≤ m ^ (k ^ 2 + 2) := Nat.one_le_pow _ _ (by omega)
                omega
            _ ≤ m * m ^ (k ^ 2 + 2) := Nat.mul_le_mul_right _ hm_ge2
            _ = D := (pow_succ' m (k ^ 2 + 2)).symm
      have hstep := (closureStep_of_packed I t hfit).1 ⟨hall_cap, hD_bound⟩
      exact ⟨by rw [iterUnary_succ, hst, hstep]; rfl, nodup_dedupFirst _,
        fitsWidth_nextClosureMats I hfit, hrf_next⟩
  rw [show buildGenericTable k I = iterUnary (closureStep k) initFn I D from rfl,
    (hinv D le_rfl).1, List.headD_cons]

/-! ### Phase 2: Bit-Packed Dynamic Programming (`evalGenericDP`) -/

/-- Tests whether `mulMaxTimes A B = C` directly on `W`-bit-packed matrix bit lists `sA, sB, sC`
using `cellReader`. -/
def mulMaxTimesBitsEq (k : ℕ) (W : ℕ) (sA sB sC : List Bool) : Bool :=
  let a := cellReader (k := k) W sA
  let b := cellReader (k := k) W sB
  let c := cellReader (k := k) W sC
  (List.finRange k).all fun i ↦
    (List.finRange k).all fun j ↦
      decide ((List.finRange k).foldl (fun acc l ↦ max acc (a i l * b l j)) 0 = c i j)

/-- Unfolding lemma for `mulMaxTimesBitsEq`. -/
lemma mulMaxTimesBitsEq_def (k : ℕ) (W : ℕ) (sA sB sC : List Bool) :
    mulMaxTimesBitsEq k W sA sB sC =
      let a := cellReader (k := k) W sA
      let b := cellReader (k := k) W sB
      let c := cellReader (k := k) W sC
      (List.finRange k).all fun i ↦
        (List.finRange k).all fun j ↦
          decide ((List.finRange k).foldl (fun acc l ↦ max acc (a i l * b l j)) 0 = c i j) := by
  rfl

private lemma foldl_max_finRange_eq_sup' {k : ℕ} [NeZero k] (f : Fin k → ℕ) :
    (List.finRange k).foldl (fun acc l ↦ max acc (f l)) 0 =
      Finset.univ.sup' Finset.univ_nonempty f := by
  have hle : ∀ (ls : List (Fin k)) (init : ℕ),
      init ≤ Finset.univ.sup' Finset.univ_nonempty f →
      ls.foldl (fun acc l ↦ max acc (f l)) init ≤ Finset.univ.sup' Finset.univ_nonempty f := by
    intro ls
    induction ls with
    | nil => exact fun _ h ↦ h
    | cons x xs ih =>
      exact fun init hinit ↦ ih _ (max_le hinit (Finset.le_sup' f (Finset.mem_univ x)))
  have hge : ∀ (ls : List (Fin k)) (init : ℕ) (l : Fin k), l ∈ ls →
      f l ≤ ls.foldl (fun acc x ↦ max acc (f x)) init := by
    intro ls
    induction ls with
    | nil => intro _ _ h; simp at h
    | cons x xs ih =>
      intro init l hl; dsimp only [List.foldl_cons]
      rcases List.mem_cons.mp hl with rfl | hmem
      · have hmono : ∀ (ys : List (Fin k)) (u : ℕ),
            u ≤ ys.foldl (fun acc y ↦ max acc (f y)) u := by
          intro ys
          induction ys with
          | nil => exact fun _ ↦ le_rfl
          | cons y ys ihy => exact fun u ↦ (le_max_left u (f y)).trans (ihy _)
        exact (le_max_right init (f l)).trans (hmono xs _)
      · exact ih _ l hmem
  apply le_antisymm (hle _ 0 (Nat.zero_le _))
  exact Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ hge _ 0 l (List.mem_finRange l)

/-- Exactness of `mulMaxTimesBitsEq` on packed matrices fitting in `W` bits per entry. -/
lemma mulMaxTimesBitsEq_matPackMaxTimes {k : ℕ} [NeZero k] (W : ℕ) (A B C : MaxTimesMat k)
    (hA : FitsWidth W A) (hB : FitsWidth W B) (hC : FitsWidth W C) :
    mulMaxTimesBitsEq k W (matPackMaxTimes W A) (matPackMaxTimes W B) (matPackMaxTimes W C) =
      decide (mulMaxTimes A B = C) := by
  dsimp only [mulMaxTimesBitsEq]
  rw [cellReader_matPackMaxTimes W A hA, cellReader_matPackMaxTimes W B hB,
    cellReader_matPackMaxTimes W C hC, Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  constructor
  · intro hall; ext i j; apply PNat.eq
    rw [coe_mulMaxTimes_apply, ← foldl_max_finRange_eq_sup']; exact hall i j
  · intro hEq i j
    rw [foldl_max_finRange_eq_sup', ← coe_mulMaxTimes_apply, hEq]

/-- Single bit-packed subset-sum DP transition step over the `K = buf.length / (k ^ 2 * m)` packed
dictionary matrices in `buf`. -/
def genericSeedStep (k : ℕ)
    (p : ((TropInst (MaxTimesMat k) × List Bool) × ℕ) × List Bool) : List Bool :=
  let I := p.1.1.1
  let buf := p.1.1.2
  let s := p.1.2
  let row := p.2
  let m := (encodeBinMaxTimesInst k I).length
  let L := k ^ 2 * m
  let K := buf.length / L
  let sW := packInstMat I m (I.weights.length - 1 - s)
  (List.range K).map fun idx ↦
    let sY := sliceBits buf (idx * L) L
    decide (sW = sY) || row.getD idx false ||
      (List.range K).any fun idx' ↦
        mulMaxTimesBitsEq k m sW (sliceBits buf (idx' * L) L) sY && row.getD idx' false

/-- Unfolding lemma for `genericSeedStep`. -/
lemma genericSeedStep_def (k : ℕ)
    (p : ((TropInst (MaxTimesMat k) × List Bool) × ℕ) × List Bool) :
    genericSeedStep k p =
      let I := p.1.1.1
      let buf := p.1.1.2
      let s := p.1.2
      let row := p.2
      let m := (encodeBinMaxTimesInst k I).length
      let L := k ^ 2 * m
      let K := buf.length / L
      let sW := packInstMat I m (I.weights.length - 1 - s)
      (List.range K).map fun idx ↦
        let sY := sliceBits buf (idx * L) L
        decide (sW = sY) || row.getD idx false ||
          (List.range K).any fun idx' ↦
            mulMaxTimesBitsEq k m sW (sliceBits buf (idx' * L) L) sY &&
              row.getD idx' false := by rfl

/-- Single bit-packed unbounded-knapsack DP relaxation step over the `K = buf.length / (k ^ 2 * m)`
packed dictionary matrices in `buf`. -/
def genericRelaxStep (k : ℕ)
    (q : ((((TropInst (MaxTimesMat k) × List Bool) × ℕ) × List Bool) × ℕ) × List Bool) :
    List Bool :=
  let I := q.1.1.1.1.1
  let buf := q.1.1.1.1.2
  let s := q.1.1.1.2
  let row := q.2
  let m := (encodeBinMaxTimesInst k I).length
  let L := k ^ 2 * m
  let K := buf.length / L
  let sW := packInstMat I m (I.weights.length - 1 - s)
  (List.range K).map fun idx ↦
    let sY := sliceBits buf (idx * L) L
    row.getD idx false ||
      (List.range K).any fun idx' ↦
        let sX := sliceBits buf (idx' * L) L
        mulMaxTimesBitsEq k m sW sX sY && !(decide (sX = sY)) && row.getD idx' false

/-- Unfolding lemma for `genericRelaxStep`. -/
lemma genericRelaxStep_def (k : ℕ)
    (q : ((((TropInst (MaxTimesMat k) × List Bool) × ℕ) × List Bool) × ℕ) × List Bool) :
    genericRelaxStep k q =
      let I := q.1.1.1.1.1
      let buf := q.1.1.1.1.2
      let s := q.1.1.1.2
      let row := q.2
      let m := (encodeBinMaxTimesInst k I).length
      let L := k ^ 2 * m
      let K := buf.length / L
      let sW := packInstMat I m (I.weights.length - 1 - s)
      (List.range K).map fun idx ↦
        let sY := sliceBits buf (idx * L) L
        row.getD idx false ||
          (List.range K).any fun idx' ↦
            let sX := sliceBits buf (idx' * L) L
            mulMaxTimesBitsEq k m sW sX sY && !(decide (sX = sY)) &&
              row.getD idx' false := by rfl

/-- Evaluates the bit-packed bottom-up dynamic program for `sspMaxTimes k` (`allowRep = false`) or
`kpMaxTimes k` (`allowRep = true`) over a packed right-factor dictionary `x.2`. -/
def evalGenericDP (k : ℕ) (allowRep : Bool)
    (x : TropInst (MaxTimesMat k) × List Bool) : Bool :=
  let outerStep : ((TropInst (MaxTimesMat k) × List Bool) × ℕ) × List Bool → List Bool :=
    fun p ↦
      let m := (encodeBinMaxTimesInst k p.1.1.1).length
      let K := p.1.1.2.length / (k ^ 2 * m)
      let R := if allowRep then K else 0
      iterUnary (genericRelaxStep k) (genericSeedStep k) p R
  (iterUnary outerStep
    (fun y ↦
      let m := (encodeBinMaxTimesInst k y.1).length
      List.replicate (y.2.length / (k ^ 2 * m)) false)
    x x.1.weights.length).getD 0 false

/-- Unfolding lemma for `evalGenericDP`. -/
lemma evalGenericDP_def (k : ℕ) (allowRep : Bool)
    (x : TropInst (MaxTimesMat k) × List Bool) :
    evalGenericDP k allowRep x =
      let outerStep : ((TropInst (MaxTimesMat k) × List Bool) × ℕ) × List Bool → List Bool :=
        fun p ↦
          let m := (encodeBinMaxTimesInst k p.1.1.1).length
          let K := p.1.1.2.length / (k ^ 2 * m)
          let R := if allowRep then K else 0
          iterUnary (genericRelaxStep k) (genericSeedStep k) p R
      (iterUnary outerStep
        (fun y ↦
          let m := (encodeBinMaxTimesInst k y.1).length
          List.replicate (y.2.length / (k ^ 2 * m)) false)
        x x.1.weights.length).getD 0 false := by rfl

private lemma length_filter_le_of_imp {α : Type*} (l : List α) (p q : α → Bool)
    (himp : ∀ z ∈ l, p z = true → q z = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have iha := ih fun z hz ↦ himp z (List.mem_cons_of_mem _ hz)
    cases hpa : p a
    · cases hqa : q a <;> simp [hpa, hqa] <;> omega
    · have hqa : q a = true := himp a List.mem_cons_self hpa
      simp [hpa, hqa, iha]

private lemma length_filter_lt_of_imp {α : Type*} (l : List α) (p q : α → Bool)
    (himp : ∀ z ∈ l, p z = true → q z = true)
    {x : α} (hx : x ∈ l) (hpx : p x = false) (hqx : q x = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      have hle := length_filter_le_of_imp as p q fun z hz ↦ himp z (List.mem_cons_of_mem _ hz)
      simp [hpx, hqx]; omega
    · have hx_as : x ∈ as := by
        rcases List.mem_cons.mp hx with rfl | hm <;> [exact absurd rfl hax; exact hm]
      have hlt := ih (fun z hz ↦ himp z (List.mem_cons_of_mem _ hz)) hx_as
      cases hpa : p a
      · cases hqa : q a <;> simp [hpa, hqa] <;> omega
      · have hqa : q a = true := himp a List.mem_cons_self hpa
        simp [hpa, hqa, hlt]

private lemma getD_map_range_bool (K : ℕ) (f : ℕ → Bool) {idx : ℕ} (hidx : idx < K) :
    ((List.range K).map f).getD idx false = f idx := by
  rw [List.getD_eq_getElem _ false (by simp [hidx]), List.getElem_map, List.getElem_range]

private theorem evalGenericDP_eq_of_closed_table {k : ℕ} [NeZero k] (allowRep : Bool)
    (solve : TropInst (MaxTimesMat k) → Bool)
    (hnil : ∀ C : MaxTimesMat k, solve ⟨[], C⟩ = false)
    (hcons : ∀ (W : MaxTimesMat k) (ws : List (MaxTimesMat k)) (C : MaxTimesMat k),
      solve ⟨W :: ws, C⟩ = true ↔
        W = C ∨ solve ⟨ws, C⟩ = true ∨ ∃ X : MaxTimesMat k, mulMaxTimes W X = C ∧
          (solve ⟨ws, X⟩ = true ∨ (allowRep = true ∧ X ≠ C ∧ solve ⟨W :: ws, X⟩ = true)))
    (I : TropInst (MaxTimesMat k)) (cs : List (MaxTimesMat k))
    (hcs_ne : cs ≠ [])
    (hcs0 : cs[0]? = some I.target)
    (hcs_fit : ∀ M ∈ cs, FitsWidth (encodeBinMaxTimesInst k I).length M)
    (hcs_closed : ∀ Wmat ∈ I.weights, ∀ Ymat ∈ cs, ∀ X : MaxTimesMat k,
      mulMaxTimes Wmat X = Ymat → X ∈ cs) :
    evalGenericDP k allowRep
        (I, (cs.map (matPackMaxTimes (encodeBinMaxTimesInst k I).length)).flatten) =
      solve I := by
  let m := (encodeBinMaxTimesInst k I).length
  have hm_eq : m = size2InstMaxTimes I := length_encodeBinMaxTimesInst k I
  let L := k ^ 2 * m
  have hL : 0 < L := chunkWidth_pos k I
  let buf := (cs.map (matPackMaxTimes m)).flatten
  have hchunks_len : ∀ c ∈ cs.map (matPackMaxTimes m), c.length = L := by
    intro c hc; rcases List.mem_map.mp hc with ⟨M, _, rfl⟩; exact matPackMaxTimes_length m M
  have hK : buf.length / L = cs.length := by
    rw [length_flatten_of_uniform _ L hchunks_len, Nat.mul_div_cancel _ hL, List.length_map]
  have hslice : ∀ idx (hidx : idx < cs.length),
      sliceBits buf (idx * L) L = matPackMaxTimes m (cs[idx]'hidx) := by
    intro idx hidx
    have hidx' : idx < (cs.map (matPackMaxTimes m)).length := by rw [List.length_map]; exact hidx
    rw [sliceBits_flatten _ L hchunks_len hidx', List.getElem_map]
  have hinj_pack : ∀ {A B : MaxTimesMat k}, FitsWidth m A → FitsWidth m B →
      (matPackMaxTimes m A = matPackMaxTimes m B ↔ A = B) :=
    fun hA hB ↦ ⟨fun h ↦ matPackMaxTimes_injOn m hA hB h, fun h ↦ h ▸ rfl⟩
  let rk : MaxTimesMat k → ℕ := fun Y ↦
    (cs.filter fun Z ↦ decide (entrySumMaxTimes Z < entrySumMaxTimes Y)).length
  have hrk_le : ∀ Y : MaxTimesMat k, rk Y ≤ cs.length := fun _ ↦ List.length_filter_le _ _
  have hrk_lt : ∀ {W X Y : MaxTimesMat k}, X ∈ cs → mulMaxTimes W X = Y → X ≠ Y → rk X < rk Y := by
    intro W X Y hX hmul hne
    have hlt_sum : entrySumMaxTimes X < entrySumMaxTimes Y :=
      entrySumMaxTimes_lt_of_mul_eq hmul hne
    refine length_filter_lt_of_imp cs
      (fun Z ↦ decide (entrySumMaxTimes Z < entrySumMaxTimes X))
      (fun Z ↦ decide (entrySumMaxTimes Z < entrySumMaxTimes Y))
      (fun Z _ hZ ↦ ?_) hX (by simp) (decide_eq_true hlt_sum)
    rw [decide_eq_true_eq] at hZ ⊢; exact hZ.trans hlt_sum
  let outerStep : ((TropInst (MaxTimesMat k) × List Bool) × ℕ) × List Bool → List Bool :=
    fun p ↦
      let mP := (encodeBinMaxTimesInst k p.1.1.1).length
      let KP := p.1.1.2.length / (k ^ 2 * mP)
      let RP := if allowRep then KP else 0
      iterUnary (genericRelaxStep k) (genericSeedStep k) p RP
  let initFn : TropInst (MaxTimesMat k) × List Bool → List Bool := fun y ↦
    let mY := (encodeBinMaxTimesInst k y.1).length
    List.replicate (y.2.length / (k ^ 2 * mY)) false
  have hinv : ∀ s ≤ I.weights.length, ∀ idx (hidx : idx < cs.length),
      (iterUnary outerStep initFn (I, buf) s).getD idx false =
        solve ⟨I.weights.drop (I.weights.length - s), cs[idx]'hidx⟩ := by
    intro s
    induction s with
    | zero =>
      intro _ idx hidx
      rw [iterUnary_zero]; dsimp only [initFn]
      rw [show buf.length / (k ^ 2 * (encodeBinMaxTimesInst k I).length) = cs.length from hK,
        List.getD_eq_getElem _ false (by simp [hidx]), List.getElem_replicate,
        Nat.sub_zero, List.drop_length, hnil]
    | succ s ih =>
      intro hs idx hidx
      let prev := iterUnary outerStep initFn (I, buf) s
      have ih_val := ih (by omega)
      have hr_lt : I.weights.length - 1 - s < I.weights.length := by omega
      let W := I.weights[I.weights.length - 1 - s]'hr_lt
      have hW_mem : W ∈ I.weights := List.getElem_mem hr_lt
      have hW_fit : FitsWidth m W := hm_eq ▸ fitsWidth_weight_of_mem I hW_mem
      let ws' := I.weights.drop (I.weights.length - s)
      have hdrop : I.weights.drop (I.weights.length - (s + 1)) = W :: ws' := by
        dsimp only [W, ws']
        rw [show I.weights.length - (s + 1) = I.weights.length - 1 - s by omega,
          show I.weights.length - s = (I.weights.length - 1 - s) + 1 by omega]
        exact List.drop_eq_getElem_cons hr_lt
      have hpackW : packInstMat I m (I.weights.length - 1 - s) = matPackMaxTimes m W :=
        packInstMat_weight I m hr_lt
      let rowAt (t : ℕ) :=
        iterUnary (genericRelaxStep k) (genericSeedStep k) (((I, buf), s), prev) t
      have hrow0 : ∀ i (hi : i < cs.length), (rowAt 0).getD i false = true ↔
          W = cs[i]'hi ∨ solve ⟨ws', cs[i]'hi⟩ = true ∨
            ∃ X : MaxTimesMat k, mulMaxTimes W X = cs[i]'hi ∧ solve ⟨ws', X⟩ = true := by
        intro i hi
        dsimp only [rowAt]; rw [iterUnary_zero]; dsimp only [genericSeedStep]
        rw [show buf.length / (k ^ 2 * (encodeBinMaxTimesInst k I).length) = cs.length from hK,
          getD_map_range_bool cs.length _ hi, hpackW, hslice i hi, ih_val i hi]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
          List.mem_range, or_assoc]
        rw [hinj_pack hW_fit (hcs_fit _ (List.getElem_mem hi))]
        refine Iff.or Iff.rfl (Iff.or Iff.rfl ⟨?_, ?_⟩)
        · rintro ⟨i', hi', hmul, hval⟩
          rw [hslice i' hi', mulMaxTimesBitsEq_matPackMaxTimes m W (cs[i']'hi') (cs[i]'hi)
            hW_fit (hcs_fit _ (List.getElem_mem hi')) (hcs_fit _ (List.getElem_mem hi)),
            decide_eq_true_eq] at hmul
          rw [ih_val i' hi'] at hval
          exact ⟨cs[i']'hi', hmul, hval⟩
        · rintro ⟨X, hmul, hval⟩
          obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.mp
            (hcs_closed W hW_mem (cs[i]'hi) (List.getElem_mem hi) X hmul)
          refine ⟨i', hi', ?_, by rw [ih_val i' hi']; exact hval⟩
          rw [hslice i' hi', mulMaxTimesBitsEq_matPackMaxTimes m W (cs[i']'hi') (cs[i]'hi)
            hW_fit (hcs_fit _ (List.getElem_mem hi')) (hcs_fit _ (List.getElem_mem hi)),
            decide_eq_true_eq]
          exact hmul
      have hrow_mono : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → ∀ i (hi : i < cs.length),
          (rowAt t₁).getD i false = true → (rowAt t₂).getD i false = true := by
        intro t₁ t₂ hle; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        induction d with
        | zero => intro _ _ h; exact h
        | succ d ihd =>
          intro i hi h; dsimp only [rowAt]; rw [Nat.add_succ, iterUnary_succ]
          dsimp only [genericRelaxStep]
          rw [show buf.length / (k ^ 2 * (encodeBinMaxTimesInst k I).length) = cs.length from hK,
            getD_map_range_bool cs.length _ hi]
          exact Bool.or_eq_true _ _ |>.mpr (Or.inl (ihd (by omega) i hi h))
      have hsound : ∀ (t : ℕ), (allowRep = false → t = 0) → ∀ i (hi : i < cs.length),
          (rowAt t).getD i false = true → solve ⟨W :: ws', cs[i]'hi⟩ = true := by
        intro t
        induction t with
        | zero =>
          intro _ i hi h0; rw [hrow0 i hi] at h0; rw [hcons]
          rcases h0 with hW | hprev | ⟨X, hmul, hX⟩
          · exact Or.inl hW
          · exact Or.inr (Or.inl hprev)
          · exact Or.inr (Or.inr ⟨X, hmul, Or.inl hX⟩)
        | succ t iht =>
          intro hrep i hi ht1
          have har : allowRep = true := by
            cases allowRep; exacts [absurd (hrep rfl) (by omega), rfl]
          dsimp only [rowAt] at ht1; rw [iterUnary_succ] at ht1
          dsimp only [genericRelaxStep] at ht1
          rw [show buf.length / (k ^ 2 * (encodeBinMaxTimesInst k I).length) = cs.length from hK,
            getD_map_range_bool cs.length _ hi, hpackW, hslice i hi] at ht1
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            List.any_eq_true, List.mem_range] at ht1
          rcases ht1 with ht | ⟨i', hi', ⟨hmul, hne⟩, hprev'⟩
          · exact iht (fun h ↦ absurd h (by simp [har])) i hi ht
          · rw [hslice i' hi', mulMaxTimesBitsEq_matPackMaxTimes m W (cs[i']'hi') (cs[i]'hi)
              hW_fit (hcs_fit _ (List.getElem_mem hi')) (hcs_fit _ (List.getElem_mem hi)),
              decide_eq_true_eq] at hmul
            rw [hslice i' hi', hinj_pack (hcs_fit _ (List.getElem_mem hi'))
              (hcs_fit _ (List.getElem_mem hi))] at hne
            exact (hcons W ws' (cs[i]'hi)).mpr (Or.inr (Or.inr
              ⟨cs[i']'hi', hmul, Or.inr ⟨har, hne,
                iht (fun h ↦ absurd h (by simp [har])) i' hi' hprev'⟩⟩))
      have hcomp : ∀ (t i : ℕ) (hi : i < cs.length), (allowRep = true → rk (cs[i]'hi) ≤ t) →
          solve ⟨W :: ws', cs[i]'hi⟩ = true → (rowAt t).getD i false = true := by
        intro t
        induction t with
        | zero =>
          intro i hi hm0 hsol; rw [hcons] at hsol; rw [hrow0 i hi]
          rcases hsol with hW | hskip | ⟨X, hmul, hX | ⟨har, hne, _⟩⟩
          · exact Or.inl hW
          · exact Or.inr (Or.inl hskip)
          · exact Or.inr (Or.inr ⟨X, hmul, hX⟩)
          · exfalso
            have hX_mem := hcs_closed W hW_mem (cs[i]'hi) (List.getElem_mem hi) X hmul
            have hlt := hrk_lt hX_mem hmul hne; have h0 := hm0 har; omega
        | succ t iht =>
          intro i hi hmt hsol; rw [hcons] at hsol
          rcases hsol with hW | hskip | ⟨X, hmul, hX | ⟨har, hne, hsame⟩⟩
          · exact hrow_mono (Nat.zero_le _) i hi ((hrow0 i hi).mpr (Or.inl hW))
          · exact hrow_mono (Nat.zero_le _) i hi ((hrow0 i hi).mpr (Or.inr (Or.inl hskip)))
          · exact hrow_mono (Nat.zero_le _) i hi ((hrow0 i hi).mpr (Or.inr (Or.inr ⟨X, hmul, hX⟩)))
          · have hX_mem := hcs_closed W hW_mem (cs[i]'hi) (List.getElem_mem hi) X hmul
            obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.mp hX_mem
            have hrk_i' : rk (cs[i']'hi') ≤ t := by
              have hlt := hrk_lt hX_mem hmul hne; have hle := hmt har; omega
            have hrec := iht i' hi' (fun _ ↦ hrk_i') hsame
            dsimp only [rowAt]; rw [iterUnary_succ]; dsimp only [genericRelaxStep]
            rw [show buf.length / (k ^ 2 * (encodeBinMaxTimesInst k I).length) = cs.length from hK,
              getD_map_range_bool cs.length _ hi, hpackW, hslice i hi]
            simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not, List.any_eq_true, List.mem_range]
            refine Or.inr ⟨i', hi', ⟨?_, ?_⟩, hrec⟩
            · rw [hslice i' hi', mulMaxTimesBitsEq_matPackMaxTimes m W (cs[i']'hi') (cs[i]'hi)
                hW_fit (hcs_fit _ (List.getElem_mem hi')) (hcs_fit _ (List.getElem_mem hi)),
                decide_eq_true_eq]
              exact hmul
            · rw [hslice i' hi', hinj_pack (hcs_fit _ (List.getElem_mem hi'))
                (hcs_fit _ (List.getElem_mem hi))]
              exact hne
      let R := if allowRep then cs.length else 0
      have hstep_eq : iterUnary outerStep initFn (I, buf) (s + 1) = rowAt R := by
        rw [iterUnary_succ]; dsimp only [outerStep, rowAt]
        rw [show buf.length / (k ^ 2 * (encodeBinMaxTimesInst k I).length) = cs.length from hK]
      rw [hstep_eq, hdrop]
      exact Bool.eq_iff_iff.mpr
        ⟨hsound R (fun h ↦ by simp [R, h]) idx hidx,
          hcomp R idx hidx (fun har ↦ by simp only [R, har, ↓reduceIte]; exact hrk_le _)⟩
  have h0_lt : 0 < cs.length := List.length_pos_of_ne_nil hcs_ne
  have hcs0_get : cs[0]'h0_lt = I.target := by
    rw [List.getElem?_eq_getElem h0_lt, Option.some.injEq] at hcs0; exact hcs0
  have hres := hinv I.weights.length le_rfl 0 h0_lt
  rw [Nat.sub_self, List.drop_zero, hcs0_get] at hres
  exact hres

/-- Whenever `(buildGenericTable k I).headD true = false`, `evalGenericDP k false` on
`(I, (buildGenericTable k I).tail)` agrees with `solveSSPMaxTimes I`. -/
theorem evalGenericDP_false_eq_solveSSPMaxTimes {k : ℕ} [NeZero k] {I : TropInst (MaxTimesMat k)}
    (hok : (buildGenericTable k I).headD true = false) :
    evalGenericDP k false (I, (buildGenericTable k I).tail) = solveSSPMaxTimes I := by
  obtain ⟨cs, htail, _, hne, h0, _, hfit, hclosed⟩ :=
    exists_closed_table_of_buildGenericTable_ok hok
  rw [htail]
  refine evalGenericDP_eq_of_closed_table false solveSSPMaxTimes solveSSPMaxTimes_nil
    (fun W ws C ↦ ?_) I cs hne h0 hfit hclosed
  rw [solveSSPMaxTimes_cons_iff]; simp

/-- Whenever `(buildGenericTable k I).headD true = false`, `evalGenericDP k true` on
`(I, (buildGenericTable k I).tail)` agrees with `solveKPMaxTimes I`. -/
theorem evalGenericDP_true_eq_solveKPMaxTimes {k : ℕ} [NeZero k] {I : TropInst (MaxTimesMat k)}
    (hok : (buildGenericTable k I).headD true = false) :
    evalGenericDP k true (I, (buildGenericTable k I).tail) = solveKPMaxTimes I := by
  obtain ⟨cs, htail, _, hne, h0, _, hfit, hclosed⟩ :=
    exists_closed_table_of_buildGenericTable_ok hok
  rw [htail]
  refine evalGenericDP_eq_of_closed_table true solveKPMaxTimes solveKPMaxTimes_nil
    (fun W ws C ↦ ?_) I cs hne h0 hfit hclosed
  rw [solveKPMaxTimes_cons_iff]; simp

/-! ### Top-Level Generic Decision Algorithms -/

/-- Truncated memoized generic decision procedure for `sspMaxTimes k`, returning `none` if the
dictionary cap overflows and `some b` otherwise. -/
def genericSolveSSPMaxTimes (k : ℕ) [NeZero k] (I : TropInst (MaxTimesMat k)) : Option Bool :=
  let st := buildGenericTable k I
  if st.headD true then none
  else some (evalGenericDP k false (I, st.tail))

/-- Unfolding lemma for `genericSolveSSPMaxTimes`. -/
lemma genericSolveSSPMaxTimes_def (k : ℕ) [NeZero k] (I : TropInst (MaxTimesMat k)) :
    genericSolveSSPMaxTimes k I =
      let st := buildGenericTable k I
      if st.headD true then none
      else some (evalGenericDP k false (I, st.tail)) := by rfl

/-- Truncated memoized generic decision procedure for `kpMaxTimes k`, returning `none` if the
dictionary cap overflows and `some b` otherwise. -/
def genericSolveKPMaxTimes (k : ℕ) [NeZero k] (I : TropInst (MaxTimesMat k)) : Option Bool :=
  let st := buildGenericTable k I
  if st.headD true then none
  else some (evalGenericDP k true (I, st.tail))

/-- Unfolding lemma for `genericSolveKPMaxTimes`. -/
lemma genericSolveKPMaxTimes_def (k : ℕ) [NeZero k] (I : TropInst (MaxTimesMat k)) :
    genericSolveKPMaxTimes k I =
      let st := buildGenericTable k I
      if st.headD true then none
      else some (evalGenericDP k true (I, st.tail)) := by rfl

/-- Zero-error soundness of `genericSolveSSPMaxTimes k`: whenever it returns `some b`, `b = true`
holds if and only if `I ∈ sspMaxTimes k`. -/
theorem genericSolveSSPMaxTimes_sound (k : ℕ) [NeZero k] (I : TropInst (MaxTimesMat k)) (b : Bool)
    (h : genericSolveSSPMaxTimes k I = some b) :
    b = true ↔ I ∈ sspMaxTimes k := by
  dsimp only [genericSolveSSPMaxTimes] at h
  cases hok : (buildGenericTable k I).headD true
  · rw [hok] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    rw [← h, evalGenericDP_false_eq_solveSSPMaxTimes hok]
    exact solveSSPMaxTimes_eq_true_iff I
  · rw [hok] at h; simp at h

/-- Zero-error soundness of `genericSolveKPMaxTimes k`: whenever it returns `some b`, `b = true`
holds if and only if `I ∈ kpMaxTimes k`. -/
theorem genericSolveKPMaxTimes_sound (k : ℕ) [NeZero k] (I : TropInst (MaxTimesMat k)) (b : Bool)
    (h : genericSolveKPMaxTimes k I = some b) :
    b = true ↔ I ∈ kpMaxTimes k := by
  dsimp only [genericSolveKPMaxTimes] at h
  cases hok : (buildGenericTable k I).headD true
  · rw [hok] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    rw [← h, evalGenericDP_true_eq_solveKPMaxTimes hok]
    exact solveKPMaxTimes_eq_true_iff I
  · rw [hok] at h; simp at h

/-- Outside `badGenericSet k`, `genericSolveSSPMaxTimes k I` never returns `none`. -/
theorem genericSolveSSPMaxTimes_ne_none_of_notMem_badGenericSet {k : ℕ} [NeZero k]
    {I : TropInst (MaxTimesMat k)} (hI : I ∉ badGenericSet k) :
    genericSolveSSPMaxTimes k I ≠ none := by
  dsimp only [genericSolveSSPMaxTimes]
  rw [buildGenericTable_headD_eq_false_of_notMem_badGenericSet hI]
  simp

/-- Outside `badGenericSet k`, `genericSolveKPMaxTimes k I` never returns `none`. -/
theorem genericSolveKPMaxTimes_ne_none_of_notMem_badGenericSet {k : ℕ} [NeZero k]
    {I : TropInst (MaxTimesMat k)} (hI : I ∉ badGenericSet k) :
    genericSolveKPMaxTimes k I ≠ none := by
  dsimp only [genericSolveKPMaxTimes]
  rw [buildGenericTable_headD_eq_false_of_notMem_badGenericSet hI]
  simp

end Papers.arxiv_2503_09983
