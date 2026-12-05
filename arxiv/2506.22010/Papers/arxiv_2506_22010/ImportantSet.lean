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

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.Query.Matroid.Greedy
public import CslibFrontier.Algorithms.Lean.Query.Matroid.IndepQuery
public import Papers.arxiv_2506_22010.UniformReplacement

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Combinatorics.Matroid.Loop
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fault-Tolerant Matroid Bases: Bounded Core Set Algorithm

Formalization of Claim 1 (`cl:main`) and Lemma 2 (`lem:important`) of Matthias Bentert,
Fedor V. Fomin, Petr A. Golovach, and Laure Morelle, *Fault-Tolerant Matroid Bases*
(`arXiv:2506.22010`), in `Cslib`'s independence-oracle query model
(`Cslib.Query.IndepQuery`, `Cslib.FreeM`).

## Main definitions

- `subsetsOfSize`, `subsetsUpTo`: computable list enumeration of fixed-size and bounded-size
  sublists.
- `allM`, `filterM`, `closureAlg`: independence-oracle combinators and closure computation.
- `uniformThreshold`, `extendUniformStep`, `buildUniformAlg`: greedy construction of an
  `h`-uniform subset inside a flat up to the Lemma 1 threshold.
- `importantRec`: the recursive branching procedure `Important(M, X)` of Lemma 2.
- `importantAlg`: top-level wrapper computing the bounded core set `W` of Lemma 2.

## Main results

- `eval_importantRec_spec` (`cl:main`): correctness invariant of `importantRec` and
  size bound `|Y| ≤ h ^ (h ^ 2) * ((k + 1) * r) ^ (r * h ^ 2)`.
- `countQueries_importantRec_le`: oracle query bound for `importantRec`.
- `importantAlg_spec` and `countQueries_importantAlg_le` (`lem:important`): bounded core set
  correctness, size bound `r ^ (r ^ 2) * ((k + 1) * r) ^ (r ^ 3)`, and oracle query bound
  `((k + 1) * r) ^ (O(r ^ 3)) * (n + 1)` matching the proof of Lemma 2 (lines 676--680) and its
  invocation in Theorem 1 (line 693).
-/

public section

open Set Cslib Cslib.Query Cslib.Algorithms.Lean.Matroid
open scoped Matroid

namespace Papers.arxiv_2506_22010

section CombinatorialLists

/-- Computable enumeration of all sublists of `xs` having length `m`. -/
def subsetsOfSize {α : Type*} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | m + 1, a :: xs => (subsetsOfSize m xs).map (a :: ·) ++ subsetsOfSize (m + 1) xs

/-- Computable enumeration of all sublists of `xs` having length at most `m`. -/
def subsetsUpTo {α : Type*} (m : ℕ) (xs : List α) : List (List α) :=
  (List.range (m + 1)).flatMap fun j ↦ subsetsOfSize j xs

/-- The number of `m`-sublists of `xs` equals `xs.length.choose m`. -/
theorem length_subsetsOfSize {α : Type*} (m : ℕ) (xs : List α) :
    (subsetsOfSize m xs).length = xs.length.choose m := by
  induction xs generalizing m with
  | nil => cases m <;> simp [subsetsOfSize]
  | cons a xs ih =>
    cases m with
    | zero => simp [subsetsOfSize]
    | succ m =>
      simp [subsetsOfSize, ih m, ih (m + 1), Nat.choose_succ_succ]

/-- Every list in `subsetsOfSize m xs` has length `m` and is a sublist of `xs`. -/
theorem mem_subsetsOfSize_props {α : Type*} {m : ℕ} {xs s : List α}
    (hs : s ∈ subsetsOfSize m xs) : s.length = m ∧ s.Sublist xs := by
  induction xs generalizing m s with
  | nil =>
    cases m with
    | zero =>
      simp only [subsetsOfSize, List.mem_singleton] at hs
      subst hs
      exact ⟨rfl, List.Sublist.slnil⟩
    | succ m => simp [subsetsOfSize] at hs
  | cons a xs ih =>
    cases m with
    | zero =>
      simp only [subsetsOfSize, List.mem_singleton] at hs
      subst hs
      exact ⟨rfl, List.nil_sublist _⟩
    | succ m =>
      simp only [subsetsOfSize, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨t, ht, rfl⟩ | hs
      · obtain ⟨hlen, hsub⟩ := ih ht
        exact ⟨by simp [hlen], List.Sublist.cons_cons a hsub⟩
      · obtain ⟨hlen, hsub⟩ := ih hs
        exact ⟨hlen, List.Sublist.cons a hsub⟩

/-- If `xs` is duplicate-free and `S ⊆ xs.toFinset` has cardinality `m`, then some sublist
`s ∈ subsetsOfSize m xs` has `s.toFinset = S`. -/
theorem exists_mem_subsetsOfSize_of_subset {α : Type*} [DecidableEq α] {m : ℕ} {xs : List α}
    (hnd : xs.Nodup) {S : Finset α} (hS : S ⊆ xs.toFinset) (hScard : S.card = m) :
    ∃ s ∈ subsetsOfSize m xs, s.toFinset = S := by
  induction xs generalizing m S with
  | nil =>
    have hSe : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hSe
    have hm : m = 0 := by simpa using hScard.symm
    subst hm
    exact ⟨[], by simp [subsetsOfSize], rfl⟩
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨ha_not, hnd_xs⟩ := hnd
    by_cases haS : a ∈ S
    · have hm_pos : 0 < m := hScard ▸ Finset.card_pos.mpr ⟨a, haS⟩
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm_pos)
      let S' : Finset α := S.erase a
      have hS'sub : S' ⊆ xs.toFinset := by
        intro x hx
        have hx' := Finset.mem_erase.mp hx
        have hmem := hS hx'.2
        simp only [List.toFinset_cons, Finset.mem_insert] at hmem
        exact hmem.resolve_left hx'.1
      have hS'card : S'.card = m' := by
        dsimp only [S']
        have := Finset.card_erase_add_one haS
        omega
      obtain ⟨t, ht, htEq⟩ := ih hnd_xs hS'sub hS'card
      refine ⟨a :: t, ?_, ?_⟩
      · simp only [subsetsOfSize, List.mem_append, List.mem_map]
        exact Or.inl ⟨t, ht, rfl⟩
      · rw [List.toFinset_cons, htEq, Finset.insert_erase haS]
    · have hSsub : S ⊆ xs.toFinset := by
        intro x hx
        have hmem := hS hx
        simp only [List.toFinset_cons, Finset.mem_insert] at hmem
        exact hmem.resolve_left fun hxa ↦ haS (hxa ▸ hx)
      obtain ⟨t, ht, htEq⟩ := ih hnd_xs hSsub hScard
      cases m with
      | zero =>
        have hSe : S = ∅ := Finset.card_eq_zero.mp hScard
        subst hSe
        exact ⟨[], by simp [subsetsOfSize], rfl⟩
      | succ m' =>
        refine ⟨t, ?_, htEq⟩
        simp only [subsetsOfSize, List.mem_append]
        exact Or.inr ht

/-- Every sublist in `subsetsUpTo m xs` has length at most `m` and is a sublist of `xs`. -/
theorem mem_subsetsUpTo_props {α : Type*} {m : ℕ} {xs s : List α}
    (hs : s ∈ subsetsUpTo m xs) : s.length ≤ m ∧ s.Sublist xs := by
  simp only [subsetsUpTo, List.mem_flatMap, List.mem_range] at hs
  obtain ⟨j, hj, hmem⟩ := hs
  obtain ⟨hlen, hsub⟩ := mem_subsetsOfSize_props hmem
  exact ⟨by omega, hsub⟩

/-- If `xs` is duplicate-free and `S ⊆ xs.toFinset` has cardinality at most `m`, then some sublist
`s ∈ subsetsUpTo m xs` has `s.toFinset = S`. -/
theorem exists_mem_subsetsUpTo_of_subset {α : Type*} [DecidableEq α] {m : ℕ} {xs : List α}
    (hnd : xs.Nodup) {S : Finset α} (hS : S ⊆ xs.toFinset) (hScard : S.card ≤ m) :
    ∃ s ∈ subsetsUpTo m xs, s.toFinset = S := by
  obtain ⟨s, hs, hsEq⟩ := exists_mem_subsetsOfSize_of_subset hnd hS rfl
  refine ⟨s, ?_, hsEq⟩
  simp only [subsetsUpTo, List.mem_flatMap, List.mem_range]
  exact ⟨S.card, Nat.lt_succ_of_le hScard, hs⟩

/-- Elementary binomial upper bound `n.choose m ≤ n ^ m`. -/
private theorem choose_le_pow_aux (n m : ℕ) : n.choose m ≤ n ^ m := by
  induction n generalizing m with
  | zero => cases m <;> simp
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.choose_succ_succ]
      calc n.choose m + n.choose (m + 1)
          ≤ n ^ m + n ^ (m + 1) := Nat.add_le_add (ih m) (ih (m + 1))
        _ = n ^ m * (n + 1) := by rw [pow_succ, Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ ≤ (n + 1) ^ m * (n + 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ n) m)
        _ = (n + 1) ^ (m + 1) := by rw [pow_succ]

/-- Upper bound on the length of `subsetsUpTo m xs`. -/
theorem length_subsetsUpTo_le {α : Type*} (m : ℕ) (xs : List α) :
    (subsetsUpTo m xs).length ≤ (m + 1) * (xs.length + 1) ^ m := by
  simp only [subsetsUpTo, List.length_flatMap]
  have hgen : ∀ l : List ℕ,
      (∀ j ∈ l, (subsetsOfSize j xs).length ≤ (xs.length + 1) ^ m) →
      (l.map fun j ↦ (subsetsOfSize j xs).length).sum ≤
        l.length * (xs.length + 1) ^ m := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hle
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hle a (by simp)
      have h2 := ih fun j hj ↦ hle j (by simp [hj])
      omega
  have hle : ∀ j ∈ List.range (m + 1), (subsetsOfSize j xs).length ≤ (xs.length + 1) ^ m := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
    rw [length_subsetsOfSize]
    calc xs.length.choose j ≤ xs.length ^ j := choose_le_pow_aux xs.length j
      _ ≤ (xs.length + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ _) j
      _ ≤ (xs.length + 1) ^ m := Nat.pow_le_pow_right (Nat.succ_pos _) hjm
  simpa [List.length_range] using hgen (List.range (m + 1)) hle

/-- Ordering of `subsetsUpTo m xs` is nondecreasing in list length. -/
theorem subsetsUpTo_length_mono {α : Type*} {m : ℕ} {xs : List α} {i j : ℕ} {a b : List α}
    (hi : (subsetsUpTo m xs)[i]? = some a) (hj : (subsetsUpTo m xs)[j]? = some b)
    (hij : i ≤ j) : a.length ≤ b.length := by
  have hgen : ∀ (l : List ℕ), l.Pairwise (· ≤ ·) →
      ∀ (i j : ℕ) (a b : List α),
      (l.flatMap (fun d ↦ subsetsOfSize d xs))[i]? = some a →
      (l.flatMap (fun d ↦ subsetsOfSize d xs))[j]? = some b →
      i ≤ j → a.length ≤ b.length := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ hi; simp at hi
    | cons d rest ih =>
      intro hpw i j a b hi hj hij
      rw [List.pairwise_cons] at hpw
      simp only [List.flatMap_cons] at hi hj
      let L₁ := subsetsOfSize d xs
      by_cases hi1 : i < L₁.length
      · have ha : a ∈ L₁ := List.mem_of_getElem? (by rwa [List.getElem?_append_left hi1] at hi)
        have halen : a.length = d := (mem_subsetsOfSize_props ha).1
        by_cases hj1 : j < L₁.length
        · have hb : b ∈ L₁ :=
            List.mem_of_getElem? (by rwa [List.getElem?_append_left hj1] at hj)
          have hblen : b.length = d := (mem_subsetsOfSize_props hb).1
          omega
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hj1)] at hj
          have hb : b ∈ rest.flatMap (fun d' ↦ subsetsOfSize d' xs) := List.mem_of_getElem? hj
          rw [List.mem_flatMap] at hb
          obtain ⟨d', hd', hbd'⟩ := hb
          have hblen : b.length = d' := (mem_subsetsOfSize_props hbd').1
          have hdd' : d ≤ d' := hpw.1 d' hd'
          omega
      · have hj1 : ¬ j < L₁.length := by omega
        rw [List.getElem?_append_right (Nat.le_of_not_lt hi1)] at hi
        rw [List.getElem?_append_right (Nat.le_of_not_lt hj1)] at hj
        exact ih hpw.2 (i - L₁.length) (j - L₁.length) a b hi hj (by omega)
  exact hgen (List.range (m + 1)) (List.pairwise_lt_range.imp fun h ↦ h.le) i j a b hi hj hij

end CombinatorialLists

section QueryHelpers

variable {α : Type}

/-- General query-count bound for `List.foldlM` when every step makes at most `B` queries. -/
private theorem countQueries_foldlM_le {β : Type} (oracle : {ι : Type} → IndepQuery α ι → ι)
    (f : β → α → FreeM (IndepQuery α) β) (B : ℕ)
    (hf : ∀ b a, (f b a).countQueries oracle ≤ B) (init : β) (xs : List α) :
    (xs.foldlM f init).countQueries oracle ≤ xs.length * B := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldlM_cons, FreeM.countQueries_bind, List.length_cons, Nat.succ_mul]
    have h1 := hf init a
    have h2 := ih ((f init a).eval oracle)
    omega

/-- Monadic universal check over a list `xs` in `FreeM (IndepQuery α)`. -/
def allM {β : Type} (p : β → FreeM (IndepQuery α) Bool) : List β → FreeM (IndepQuery α) Bool
  | [] => pure true
  | x :: xs => do
    if ← p x then allM p xs else pure false

/-- Evaluation semantics of `allM`. -/
theorem eval_allM_eq_true_iff {β : Type} (oracle : {ι : Type} → IndepQuery α ι → ι)
    (p : β → FreeM (IndepQuery α) Bool) (xs : List β) :
    (allM p xs).eval oracle = true ↔ ∀ x ∈ xs, (p x).eval oracle = true := by
  induction xs with
  | nil => simp [allM]
  | cons x xs ih =>
    simp only [allM, FreeM.eval_bind, List.mem_cons, forall_eq_or_imp]
    cases hpx : (p x).eval oracle with
    | false => simp
    | true => simpa using ih

/-- Query-count bound for `allM`. -/
theorem countQueries_allM_le {β : Type} (oracle : {ι : Type} → IndepQuery α ι → ι)
    (p : β → FreeM (IndepQuery α) Bool) (B : ℕ) (xs : List β)
    (hp : ∀ x ∈ xs, (p x).countQueries oracle ≤ B) :
    (allM p xs).countQueries oracle ≤ xs.length * B := by
  induction xs with
  | nil => simp [allM]
  | cons x xs ih =>
    simp only [allM, FreeM.countQueries_bind, List.length_cons, Nat.succ_mul]
    have h1 := hp x (by simp)
    have h2 := ih fun y hy ↦ hp y (by simp [hy])
    cases (p x).eval oracle <;> simp <;> omega

/-- Filter a list `xs` using an independence-oracle predicate `p`. -/
def filterM (p : α → FreeM (IndepQuery α) Bool) : List α → FreeM (IndepQuery α) (List α)
  | [] => pure []
  | x :: xs => do
    let b ← p x
    let rest ← filterM p xs
    pure (if b then x :: rest else rest)

/-- Evaluation of `filterM` equals `List.filter` with the evaluated predicate. -/
theorem eval_filterM (oracle : {ι : Type} → IndepQuery α ι → ι)
    (p : α → FreeM (IndepQuery α) Bool) (xs : List α) :
    (filterM p xs).eval oracle = xs.filter (fun x ↦ (p x).eval oracle) := by
  induction xs with
  | nil => simp [filterM]
  | cons x xs ih =>
    simp only [filterM, FreeM.eval_bind, FreeM.eval_pure, ih, List.filter_cons]

/-- Query-count bound for `filterM`. -/
theorem countQueries_filterM_le (oracle : {ι : Type} → IndepQuery α ι → ι)
    (p : α → FreeM (IndepQuery α) Bool) (B : ℕ) (hp : ∀ x, (p x).countQueries oracle ≤ B)
    (xs : List α) : (filterM p xs).countQueries oracle ≤ xs.length * B := by
  induction xs with
  | nil => simp [filterM]
  | cons x xs ih =>
    simp only [filterM, FreeM.countQueries_bind, FreeM.countQueries_pure, Nat.add_zero,
      List.length_cons, Nat.succ_mul]
    have h1 := hp x
    omega

/-- Compute the closure of an independent set `X` inside ground list `es` using at most
`es.length` independence queries. -/
def closureAlg [DecidableEq α] (es : List α) (X : Finset α) : FreeM (IndepQuery α) (List α) :=
  filterM (fun e ↦ if e ∈ X then pure true else do
    let ind ← IndepQuery.ask (insert e X)
    pure (!ind)) es

/-- Evaluation correctness of `closureAlg`: for an independent set `X ⊆ M.E`, `closureAlg es X`
returns exactly the elements of `es` lying in `M.closure X`. -/
theorem eval_closureAlg_mem_iff [DecidableEq α] {M : Matroid α}
    {oracle : {ι : Type} → IndepQuery α ι → ι}
    (horacle : IndepQuery.ImplementsMatroid oracle M) {es : List α} (hE : es.toFinset = M.E)
    {X : Finset α} (hXind : M.Indep (X : Set α)) (e : α) :
    e ∈ (closureAlg es X).eval oracle ↔ e ∈ es ∧ e ∈ M.closure (X : Set α) := by
  rw [closureAlg, eval_filterM, List.mem_filter]
  refine and_congr_right fun he ↦ ?_
  have heE : e ∈ M.E := by
    rw [← hE]
    exact List.mem_toFinset.mpr he
  by_cases heX : e ∈ X
  · simp only [heX, ↓reduceIte, FreeM.eval_pure, true_iff]
    exact M.subset_closure (X : Set α) hXind.subset_ground heX
  · simp only [heX, ↓reduceIte, FreeM.eval_bind, IndepQuery.eval_ask, FreeM.eval_pure,
      Bool.not_eq_true']
    rw [← Bool.not_eq_true, ← not_iff_not, not_not]
    have hind_iff : oracle (.indep (insert e X)) = true ↔ M.Indep (insert e (X : Set α)) := by
      simpa [Finset.coe_insert] using horacle (insert e X)
    rw [hind_iff, hXind.insert_indep_iff_of_notMem heX, Set.mem_sdiff]
    simp [heE]

/-- `closureAlg` returns a sublist of `es` (hence preserves `Nodup` and length bound). -/
theorem eval_closureAlg_sublist [DecidableEq α] (oracle : {ι : Type} → IndepQuery α ι → ι)
    (es : List α) (X : Finset α) : ((closureAlg es X).eval oracle).Sublist es := by
  rw [closureAlg, eval_filterM]
  exact List.filter_sublist

/-- Query-count bound for `closureAlg`. -/
theorem countQueries_closureAlg_le [DecidableEq α] (oracle : {ι : Type} → IndepQuery α ι → ι)
    (es : List α) (X : Finset α) : (closureAlg es X).countQueries oracle ≤ es.length := by
  have h := countQueries_filterM_le oracle
    (fun e ↦ if e ∈ X then pure true else do let ind ← IndepQuery.ask (insert e X); pure (!ind))
    1 (fun e ↦ by
      by_cases heX : e ∈ X
      · simp [heX]
      · simp [heX]) es
  simpa [closureAlg] using h

end QueryHelpers

section ImportantAlgorithm

variable {α : Type}

/-- Threshold `(h - 1) * ((k + 1) * r) ^ (r - 1) + (k + 1) * r` from Lemma 1 / Lemma 2. -/
def uniformThreshold (r k h : ℕ) : ℕ :=
  (h - 1) * ((k + 1) * r) ^ (r - 1) + (k + 1) * r

/-- Arithmetic bound `uniformThreshold r k h ≤ h * ((k + 1) * r) ^ r` for `1 ≤ h` and `1 ≤ r`. -/
theorem uniformThreshold_le {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) (k : ℕ) :
    uniformThreshold r k h ≤ h * ((k + 1) * r) ^ r := by
  have hB : 1 ≤ (k + 1) * r := by
    calc 1 = 1 * 1 := rfl
      _ ≤ (k + 1) * r := Nat.mul_le_mul (Nat.succ_pos k) hr
  have hp1 : ((k + 1) * r) ^ (r - 1) ≤ ((k + 1) * r) ^ r :=
    Nat.pow_le_pow_right hB (Nat.sub_le r 1)
  have hp2 : (k + 1) * r ≤ ((k + 1) * r) ^ r := by
    calc (k + 1) * r = ((k + 1) * r) ^ 1 := (pow_one _).symm
      _ ≤ ((k + 1) * r) ^ r := Nat.pow_le_pow_right hB hr
  calc uniformThreshold r k h
      ≤ (h - 1) * ((k + 1) * r) ^ r + ((k + 1) * r) ^ r :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hp1) hp2
    _ = ((h - 1) + 1) * ((k + 1) * r) ^ r := by ring
    _ = h * ((k + 1) * r) ^ r := by rw [Nat.sub_add_cancel hh]

/-- Single greedy step extending an `h`-uniform list `Z` with candidate `x` up to size `limit`. -/
def extendUniformStep [DecidableEq α] (h limit : ℕ) (Z : List α) (x : α) :
    FreeM (IndepQuery α) (List α) :=
  if Z.length < limit ∧ x ∉ Z then do
    let ok ← allM (fun S ↦ IndepQuery.ask (insert x S.toFinset)) (subsetsOfSize (h - 1) Z)
    pure (if ok then x :: Z else Z)
  else
    pure Z

/-- Greedy construction of an `h`-uniform subset `Z ⊆ clList` containing `X` that either reaches
size `limit` or is inclusion-maximal in `clList`. -/
def buildUniformAlg [DecidableEq α] (h limit : ℕ) (clList X : List α) :
    FreeM (IndepQuery α) (List α) :=
  clList.foldlM (extendUniformStep h limit) X

/-- Invariant of `extendUniformStep` on arbitrary oracles: length is bounded by
`max Z.length limit` and `Z` grows monotonically while preserving `Nodup`. -/
private theorem extendUniformStep_props [DecidableEq α]
    (oracle : {ι : Type} → IndepQuery α ι → ι) (h limit : ℕ) (Z : List α) (x : α) :
    let Z' := (extendUniformStep h limit Z x).eval oracle
    Z ⊆ Z' ∧ Z'.length ≤ max Z.length limit ∧ (Z.Nodup → Z'.Nodup) ∧
      (∀ z ∈ Z', z = x ∨ z ∈ Z) := by
  dsimp only [extendUniformStep]
  split_ifs with hcond
  · simp only [FreeM.eval_bind, FreeM.eval_pure]
    cases (allM (fun S ↦ IndepQuery.ask (insert x S.toFinset))
        (subsetsOfSize (h - 1) Z)).eval oracle with
    | false => exact ⟨List.Subset.refl _, le_max_left _ _, id, fun _ hz ↦ Or.inr hz⟩
    | true =>
      refine ⟨List.subset_cons_self _ _, ?_, fun hnd ↦ List.nodup_cons.mpr ⟨hcond.2, hnd⟩, ?_⟩
      · exact le_max_of_le_right hcond.1
      · intro z hz
        exact List.mem_cons.mp hz
  · simp only [FreeM.eval_pure]
    exact ⟨List.Subset.refl _, le_max_left _ _, id, fun _ hz ↦ Or.inr hz⟩

/-- Query-count bound for `extendUniformStep`. -/
private theorem countQueries_extendUniformStep_le [DecidableEq α]
    (oracle : {ι : Type} → IndepQuery α ι → ι) (h limit : ℕ) (Z : List α) (x : α) :
    (extendUniformStep h limit Z x).countQueries oracle ≤ limit ^ (h - 1) := by
  dsimp only [extendUniformStep]
  split_ifs with hcond
  · simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, Nat.add_zero]
    have hq := countQueries_allM_le oracle (fun S ↦ IndepQuery.ask (insert x S.toFinset)) 1
      (subsetsOfSize (h - 1) Z) (fun S _ ↦ by simp)
    rw [Nat.mul_one, length_subsetsOfSize] at hq
    exact hq.trans ((choose_le_pow_aux _ _).trans (Nat.pow_le_pow_left hcond.1.le _))
  · simp

/-- Query-count bound for `buildUniformAlg`. -/
theorem countQueries_buildUniformAlg_le [DecidableEq α]
    (oracle : {ι : Type} → IndepQuery α ι → ι) (h limit : ℕ) (clList X : List α) :
    (buildUniformAlg h limit clList X).countQueries oracle ≤ clList.length * limit ^ (h - 1) :=
  countQueries_foldlM_le oracle (extendUniformStep h limit) (limit ^ (h - 1))
    (fun Z x ↦ countQueries_extendUniformStep_le oracle h limit Z x) X clList

/-- Correctness of `buildUniformAlg`: given `X` independent of size `h ≥ 2` inside `M.closure X`
and `clList` enumerating `M.closure X`, `Z = (buildUniformAlg h limit clList X).eval oracle` is
a nodup `h`-uniform subset of `M.closure X` containing `X` with `Z.length ≤ limit`,
and if `Z.length < limit`, then every `x ∈ clList \ Z` belongs to `M.closure S` for some
`(h - 1)`-sublist `S` of `Z`. -/
private theorem eval_buildUniformAlg_spec [DecidableEq α] {M : Matroid α}
    {oracle : {ι : Type} → IndepQuery α ι → ι} (horacle : IndepQuery.ImplementsMatroid oracle M)
    {h limit : ℕ} (hh : 2 ≤ h) {clList X : List α} (hXnd : X.Nodup) (hXlen : X.length = h)
    (hXind : M.Indep (X.toFinset : Set α)) (hXlim : h ≤ limit)
    (hcl_sub : ∀ x ∈ clList, x ∈ M.closure (X.toFinset : Set α)) :
    let Z := (buildUniformAlg h limit clList X).eval oracle
    Z.Nodup ∧ X ⊆ Z ∧ Z.length ≤ limit ∧
      IsUniformSet M h (Z.toFinset : Set α) ∧
      (Z.toFinset : Set α) ⊆ M.closure (X.toFinset : Set α) ∧
      (Z.length < limit → ∀ x ∈ clList, x ∉ Z →
        ∃ S ∈ subsetsOfSize (h - 1) Z, x ∈ M.closure (S.toFinset : Set α)) := by
  have hinv : ∀ (L Z₀ : List α),
      (∀ x ∈ L, x ∈ M.closure (X.toFinset : Set α)) →
      Z₀.Nodup → X ⊆ Z₀ → Z₀.length ≤ limit →
      IsUniformSet M h (Z₀.toFinset : Set α) →
      (Z₀.toFinset : Set α) ⊆ M.closure (X.toFinset : Set α) →
      let Z := (L.foldlM (extendUniformStep h limit) Z₀).eval oracle
      Z.Nodup ∧ Z₀ ⊆ Z ∧ Z.length ≤ limit ∧
        IsUniformSet M h (Z.toFinset : Set α) ∧
        (Z.toFinset : Set α) ⊆ M.closure (X.toFinset : Set α) ∧
        (Z.length < limit → ∀ x ∈ L, x ∉ Z →
          ∃ S ∈ subsetsOfSize (h - 1) Z, x ∈ M.closure (S.toFinset : Set α)) := by
    intro L
    induction L with
    | nil =>
      intro Z₀ _ hnd _ hle hunif hsub
      exact ⟨hnd, List.Subset.refl _, hle, hunif, hsub, fun _ _ hx ↦ by simp at hx⟩
    | cons a rest ih =>
      intro Z₀ hLsub hnd hXZ₀ hle hunif hsub
      simp only [List.foldlM_cons, FreeM.eval_bind]
      let Z₁ := (extendUniformStep h limit Z₀ a).eval oracle
      have hstep := extendUniformStep_props oracle h limit Z₀ a
      have ha_cl : a ∈ M.closure (X.toFinset : Set α) := hLsub a (by simp)
      have haE : a ∈ M.E := M.closure_subset_ground _ ha_cl
      have hZ₁_nd : Z₁.Nodup := hstep.2.2.1 hnd
      have hZ₀Z₁ : Z₀ ⊆ Z₁ := hstep.1
      have hZ₁_le : Z₁.length ≤ limit := hstep.2.1.trans (max_le hle le_rfl)
      have hZ₁_sub : (Z₁.toFinset : Set α) ⊆ M.closure (X.toFinset : Set α) := by
        intro z hz
        rw [Finset.mem_coe, List.mem_toFinset] at hz
        rcases hstep.2.2.2 z hz with rfl | hz₀
        · exact ha_cl
        · exact hsub (List.mem_toFinset.mpr hz₀)
      have hZ₁_unif : IsUniformSet M h (Z₁.toFinset : Set α) := by
        dsimp only [Z₁, extendUniformStep]
        split_ifs with hcond
        · simp only [FreeM.eval_bind, FreeM.eval_pure]
          cases hok : (allM (fun S ↦ IndepQuery.ask (insert a S.toFinset))
              (subsetsOfSize (h - 1) Z₀)).eval oracle with
          | false => exact hunif
          | true =>
            simp only [↓reduceIte]
            have hall := (eval_allM_eq_true_iff oracle _ _).mp hok
            have hXcard : (X.toFinset : Set α).encard = h := by
              rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hXnd, hXlen]
            have hXrk : M.eRk (X.toFinset : Set α) = h := hXind.eRk_eq_encard.trans hXcard
            have hZ₁_rk : M.eRk ((a :: Z₀).toFinset : Set α) = h := by
              refine le_antisymm ?_ ?_
              · calc M.eRk ((a :: Z₀).toFinset : Set α)
                    ≤ M.eRk (M.closure (X.toFinset : Set α)) := M.eRk_mono (by
                      intro z hz
                      rw [Finset.mem_coe, List.mem_toFinset] at hz
                      rcases List.mem_cons.mp hz with rfl | hz₀
                      · exact ha_cl
                      · exact hsub (List.mem_toFinset.mpr hz₀))
                  _ = M.eRk (X.toFinset : Set α) := M.eRk_closure_eq _
                  _ = h := hXrk
              · rw [← (isUniformSet_iff.mp hunif).2.2.1]
                exact M.eRk_mono (fun z hz ↦ by
                  rw [Finset.mem_coe, List.mem_toFinset] at hz ⊢
                  exact List.mem_cons_of_mem a hz)
            rw [isUniformSet_iff]
            refine ⟨by omega, fun z hz ↦ M.closure_subset_ground _ (by
              rw [Finset.mem_coe, List.mem_toFinset] at hz
              rcases List.mem_cons.mp hz with rfl | hz₀
              · exact ha_cl
              · exact hsub (List.mem_toFinset.mpr hz₀)), hZ₁_rk, fun Y hYsub hYcard ↦ ?_⟩
            by_cases haY : a ∈ Y
            · let Y' : Set α := Y \ {a}
              have hYfin : Y.Finite := Set.finite_of_encard_eq_coe hYcard
              have hY'fin : Y'.Finite := hYfin.subset sdiff_subset
              have hY'card : Y'.encard = (h - 1 : ℕ) := by
                have hnot : a ∉ Y' := fun h' ↦ h'.2 rfl
                have h1 : Y'.encard + 1 = Y.encard := by
                  rw [← Set.encard_insert_of_notMem hnot,
                    Set.insert_sdiff_singleton, Set.insert_eq_of_mem haY]
                rw [hYcard] at h1
                have h2 : ((Y'.ncard + 1 : ℕ) : ℕ∞) = (h : ℕ∞) := by
                  simpa [hY'fin.cast_ncard_eq] using h1
                have h3 : Y'.ncard + 1 = h := Nat.cast_injective h2
                rw [← hY'fin.cast_ncard_eq]
                exact congrArg Nat.cast (by omega)
              have hY'subZ₀ : hY'fin.toFinset ⊆ Z₀.toFinset := by
                intro z hz
                have hz' := hY'fin.mem_toFinset.mp hz
                have hmem := hYsub hz'.1
                rw [Finset.mem_coe, List.toFinset_cons, Finset.mem_insert] at hmem
                exact hmem.resolve_left hz'.2
              have hY'fcard : hY'fin.toFinset.card = h - 1 := by
                have := hY'card
                rw [← hY'fin.cast_ncard_eq] at this
                have hnc := Nat.cast_injective this
                rwa [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
              obtain ⟨S, hSmem, hSEq⟩ :=
                exists_mem_subsetsOfSize_of_subset hnd hY'subZ₀ hY'fcard
              have hStrue := hall S hSmem
              simp only [IndepQuery.eval_ask] at hStrue
              have hSind : M.Indep ((insert a S.toFinset : Finset α) : Set α) :=
                (horacle (insert a S.toFinset)).mp hStrue
              have hY_eq : Y = ((insert a S.toFinset : Finset α) : Set α) := by
                rw [Finset.coe_insert, hSEq, Set.Finite.coe_toFinset]
                exact (Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem haY)).symm
              rw [hY_eq]
              exact hSind.eRk_eq_encard.trans (hY_eq ▸ hYcard)
            · have hYsubZ₀ : Y ⊆ (Z₀.toFinset : Set α) := by
                intro z hz
                have hmem := hYsub hz
                rw [Finset.mem_coe, List.toFinset_cons, Finset.mem_insert] at hmem
                exact hmem.resolve_left fun hza ↦ haY (hza ▸ hz)
              exact (isUniformSet_iff.mp hunif).2.2.2 Y hYsubZ₀ hYcard
        · exact hunif
      let Z := (rest.foldlM (extendUniformStep h limit) Z₁).eval oracle
      obtain ⟨hZnd, hZ₁Z, hZle, hZunif, hZsub, hZmax⟩ :=
        ih Z₁ (fun x hx ↦ hLsub x (by simp [hx])) hZ₁_nd (List.Subset.trans hXZ₀ hZ₀Z₁)
          hZ₁_le hZ₁_unif hZ₁_sub
      refine ⟨hZnd, List.Subset.trans hZ₀Z₁ hZ₁Z, hZle, hZunif, hZsub, fun hZlt y hyL hyZ ↦ ?_⟩
      rcases List.mem_cons.mp hyL with rfl | hyrest
      · have haZ₀ : y ∉ Z₀ := fun ha₀ ↦ hyZ (hZ₁Z (hZ₀Z₁ ha₀))
        have hZ₀lt : Z₀.length < limit := by
          have hcard_le : Z₀.toFinset.card ≤ Z.toFinset.card :=
            Finset.card_le_card fun z hz ↦
              List.mem_toFinset.mpr (hZ₁Z (hZ₀Z₁ (List.mem_toFinset.mp hz)))
          rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hZnd] at hcard_le
          have hZ₀_le_Z : Z₀.length ≤ Z.length := hcard_le
          have hZlt' : Z.length < limit := hZlt
          omega
        have hcond : Z₀.length < limit ∧ y ∉ Z₀ := ⟨hZ₀lt, haZ₀⟩
        have hok_false : (allM (fun S ↦ IndepQuery.ask (insert y S.toFinset))
            (subsetsOfSize (h - 1) Z₀)).eval oracle = false := by
          by_contra hne
          have htrue : (allM (fun S ↦ IndepQuery.ask (insert y S.toFinset))
              (subsetsOfSize (h - 1) Z₀)).eval oracle = true :=
            Bool.eq_true_of_not_eq_false hne
          have hyZ₁ : y ∈ Z₁ := by
            dsimp only [Z₁, extendUniformStep]
            rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), FreeM.eval_bind, htrue,
              ite_eq_left_of_eq_true _ _ (eq_true rfl), FreeM.eval_pure]
            exact List.mem_cons_self
          exact hyZ (hZ₁Z hyZ₁)
        have hnotall : ¬ ∀ S ∈ subsetsOfSize (h - 1) Z₀,
            (IndepQuery.ask (insert y S.toFinset)).eval oracle = true := by
          rw [← eval_allM_eq_true_iff]
          simp [hok_false]
        push Not at hnotall
        obtain ⟨S, hSmem, hSfalse⟩ := hnotall
        simp only [IndepQuery.eval_ask] at hSfalse
        have hnot_ind : ¬ M.Indep (insert y (S.toFinset : Set α)) := by
          intro hind
          have htrue :=
            (horacle (insert y S.toFinset)).mpr (by simpa [Finset.coe_insert] using hind)
          exact hSfalse htrue
        obtain ⟨hSlen, hSsub⟩ := mem_subsetsOfSize_props hSmem
        have hSnd : S.Nodup := hnd.sublist hSsub
        have hScard : (S.toFinset : Set α).encard = (h - 1 : ℕ) := by
          rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hSnd, hSlen]
        have hZ₀card : (h : ℕ∞) ≤ (Z₀.toFinset : Set α).encard := by
          rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hnd]
          have hcard_le : X.toFinset.card ≤ Z₀.toFinset.card :=
            Finset.card_le_card fun z hz ↦ List.mem_toFinset.mpr (hXZ₀ (List.mem_toFinset.mp hz))
          rw [List.toFinset_card_of_nodup hXnd, List.toFinset_card_of_nodup hnd, hXlen] at hcard_le
          exact Nat.cast_le.mpr hcard_le
        have hSsubZ₀ : (S.toFinset : Set α) ⊆ (Z₀.toFinset : Set α) := fun z hz ↦
          List.mem_toFinset.mpr (hSsub.subset (List.mem_toFinset.mp hz))
        have hSind : M.Indep (S.toFinset : Set α) :=
          hunif.indep_of_encard_le hZ₀card hSsubZ₀
            (by rw [hScard]; exact Nat.cast_le.mpr (by omega))
        have hyS : y ∉ S.toFinset := fun ha ↦ haZ₀ (hSsub.subset (List.mem_toFinset.mp ha))
        have hy_clS : y ∈ M.closure (S.toFinset : Set α) := by
          by_contra hnotcl
          exact hnot_ind ((hSind.insert_indep_iff_of_notMem hyS).mpr ⟨haE, hnotcl⟩)
        have hSsubZ : S.toFinset ⊆ Z.toFinset := fun z hz ↦
          List.mem_toFinset.mpr (hZ₁Z (hZ₀Z₁ (hSsub.subset (List.mem_toFinset.mp hz))))
        have hSfcard : S.toFinset.card = h - 1 := by
          rw [List.toFinset_card_of_nodup hSnd, hSlen]
        obtain ⟨S', hS'mem, hS'Eq⟩ := exists_mem_subsetsOfSize_of_subset hZnd hSsubZ hSfcard
        exact ⟨S', hS'mem, hS'Eq ▸ hy_clS⟩
      · exact hZmax hZlt y hyrest hyZ
  have hXcard : (X.toFinset : Set α).encard = h := by
    rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hXnd, hXlen]
  have hXunif : IsUniformSet M h (X.toFinset : Set α) := by
    rw [isUniformSet_iff]
    refine ⟨by omega, hXind.subset_ground, hXind.eRk_eq_encard.trans hXcard,
      fun Y hYX hYcard ↦ ?_⟩
    exact (hXind.subset hYX).eRk_eq_encard.trans hYcard
  exact hinv clList X hcl_sub hXnd (List.Subset.refl X) (hXlen ▸ hXlim) hXunif
    (M.subset_closure _ hXind.subset_ground)

/-- Recursive core-set construction `Important(M, X)` of Lemma 2, parameterized by `hMinusOne =
|X| - 1` for structural termination on `ℕ`. -/
def importantRec [DecidableEq α] (es : List α) (r k : ℕ) :
    (hMinusOne : ℕ) → List α → FreeM (IndepQuery α) (Finset α)
  | 0, X => do
    let clList ← closureAlg es X.toFinset
    pure (clList.take ((k + 1) * r)).toFinset
  | m + 1, X => do
    let h := m + 2
    let limit := uniformThreshold r k h
    let clList ← closureAlg es X.toFinset
    if clList.length ≤ limit then
      pure clList.toFinset
    else
      let Z ← buildUniformAlg h limit clList X
      if limit ≤ Z.length then
        pure Z.toFinset
      else
        let subs := subsetsOfSize (m + 1) Z
        subs.foldlM (fun acc S ↦ do
          let YS ← importantRec es r k m S
          pure (acc ∪ YS)) ∅

/-- Auxiliary sequential replacement lemma used in Claim 1 (`cl:main`) to combine replacements
across a list of subsets `S_1, ..., S_ℓ` covering `M.closure X`. -/
private theorem fold_replacements {M : Matroid α} {k : ℕ}
    {P : List (Set α × Set α)}
    (hstep : ∀ p ∈ P, ∀ B, IsFaultTolerantBasis M k B →
      ∃ B', IsFaultTolerantBasis M k B' ∧ B \ p.1 = B' \ p.1 ∧ B' ∩ p.1 ⊆ p.2)
    (B : Set α) (hB : IsFaultTolerantBasis M k B) :
    ∃ B', IsFaultTolerantBasis M k B' ∧
      B \ (⋃ p ∈ P, p.1) = B' \ (⋃ p ∈ P, p.1) ∧
      B' ∩ (⋃ p ∈ P, p.1) ⊆ (⋃ p ∈ P, p.2) := by
  induction P generalizing B with
  | nil =>
    exact ⟨B, hB, by simp, by simp⟩
  | cons hd tl ih =>
    obtain ⟨B₁, hB₁, hB₁out, hB₁in⟩ := hstep hd (by simp) B hB
    obtain ⟨B₂, hB₂, hB₂out, hB₂in⟩ :=
      ih (fun p hp ↦ hstep p (by simp [hp])) B₁ hB₁
    refine ⟨B₂, hB₂, ?_, ?_⟩
    · ext z
      have h1 : z ∈ B \ hd.1 ↔ z ∈ B₁ \ hd.1 := by rw [hB₁out]
      have h2 : z ∈ B₁ \ (⋃ p ∈ tl, p.1) ↔ z ∈ B₂ \ (⋃ p ∈ tl, p.1) := by rw [hB₂out]
      simp only [mem_sdiff, mem_iUnion₂, exists_prop] at h1 h2 ⊢
      constructor
      · rintro ⟨hzB, hzn⟩
        have hznhd : z ∉ hd.1 := fun hz ↦ hzn ⟨hd, List.mem_cons_self, hz⟩
        have hzntl : ¬ ∃ p ∈ tl, z ∈ p.1 := fun ⟨p, hp, hz⟩ ↦
          hzn ⟨p, List.mem_cons_of_mem hd hp, hz⟩
        have hzB₁ : z ∈ B₁ := (h1.mp ⟨hzB, hznhd⟩).1
        exact ⟨(h2.mp ⟨hzB₁, hzntl⟩).1, hzn⟩
      · rintro ⟨hzB₂, hzn⟩
        have hznhd : z ∉ hd.1 := fun hz ↦ hzn ⟨hd, List.mem_cons_self, hz⟩
        have hzntl : ¬ ∃ p ∈ tl, z ∈ p.1 := fun ⟨p, hp, hz⟩ ↦
          hzn ⟨p, List.mem_cons_of_mem hd hp, hz⟩
        have hzB₁ : z ∈ B₁ := (h2.mpr ⟨hzB₂, hzntl⟩).1
        exact ⟨(h1.mpr ⟨hzB₁, hznhd⟩).1, hzn⟩
    · intro z ⟨hzB₂, hzU⟩
      simp only [mem_iUnion₂, exists_prop] at hzU ⊢
      by_cases hztl : ∃ p ∈ tl, z ∈ p.1
      · have hmem : z ∈ ⋃ p ∈ tl, p.1 := by simpa only [mem_iUnion₂, exists_prop] using hztl
        have hres := hB₂in ⟨hzB₂, hmem⟩
        simp only [mem_iUnion₂, exists_prop] at hres
        obtain ⟨p, hp, hzp⟩ := hres
        exact ⟨p, List.mem_cons_of_mem hd hp, hzp⟩
      · obtain ⟨p, hp, hzp⟩ := hzU
        rcases List.mem_cons.mp hp with rfl | hptl
        · have hzB₁ : z ∈ B₁ := by
            have h2 : z ∈ B₁ \ (⋃ q ∈ tl, q.1) ↔ z ∈ B₂ \ (⋃ q ∈ tl, q.1) := by rw [hB₂out]
            simp only [mem_sdiff, mem_iUnion₂, exists_prop] at h2
            exact (h2.mpr ⟨hzB₂, hztl⟩).1
          exact ⟨p, List.mem_cons_self, hB₁in ⟨hzB₁, hzp⟩⟩
        · exact absurd ⟨p, hptl, hzp⟩ hztl

/-- Helper lemma: foldlM union over `subs` evaluates to the Finset biUnion of recursive calls. -/
private theorem eval_foldlM_union [DecidableEq α] {β : Type} [DecidableEq β]
    (oracle : {ι : Type} → IndepQuery α ι → ι)
    (f : β → FreeM (IndepQuery α) (Finset α)) (init : Finset α) (subs : List β) :
    (subs.foldlM (fun acc S ↦ do let YS ← f S; pure (acc ∪ YS)) init).eval oracle =
      init ∪ subs.toFinset.biUnion (fun S ↦ (f S).eval oracle) := by
  induction subs generalizing init with
  | nil => simp
  | cons S rest ih =>
    simp only [List.foldlM_cons, FreeM.eval_bind, FreeM.eval_pure, ih, List.toFinset_cons,
      Finset.biUnion_insert, Finset.union_assoc]

/-- Helper lemma: query count of foldlM union over `subs`. -/
private theorem countQueries_foldlM_union_le [DecidableEq α] {β : Type}
    (oracle : {ι : Type} → IndepQuery α ι → ι)
    (f : β → FreeM (IndepQuery α) (Finset α)) (B : ℕ) (subs : List β)
    (hf : ∀ S ∈ subs, (f S).countQueries oracle ≤ B) (init : Finset α) :
    (subs.foldlM (fun acc S ↦ do let YS ← f S; pure (acc ∪ YS)) init).countQueries oracle ≤
      subs.length * B := by
  induction subs generalizing init with
  | nil => simp
  | cons S rest ih =>
    simp only [List.foldlM_cons, FreeM.countQueries_bind, FreeM.countQueries_pure,
      FreeM.eval_bind, FreeM.eval_pure, Nat.add_zero, List.length_cons, Nat.succ_mul]
    have h1 := hf S (by simp)
    have h2 := ih (fun T hT ↦ hf T (by simp [hT])) (init ∪ (f S).eval oracle)
    omega

/-- **Claim 1 (`cl:main`) + Size Bound**: For a finite loopless matroid `M` of rank `r ≥ 1`,
an oracle implementing `M`, and a nodup independent list `X` of length `h = m + 1 ≤ r`,
`Y = (importantRec es r k m X).eval oracle` satisfies:
1. `Y ⊆ M.closure X`,
2. `Y.card ≤ h ^ (h ^ 2) * ((k + 1) * r) ^ (r * h ^ 2)`, and
3. for every `k`-fault-tolerant basis `B` of `M`, there is a `k`-fault-tolerant basis `B'` with
   `B \ M.closure X = B' \ M.closure X` and `B' ∩ M.closure X ⊆ Y`. -/
theorem eval_importantRec_spec [DecidableEq α] {M : Matroid α} [M.Finite]
    {oracle : {ι : Type} → IndepQuery α ι → ι} (horacle : IndepQuery.ImplementsMatroid oracle M)
    (hloopless : ∀ e ∈ M.E, M.Indep {e}) {es : List α} (hEnd : es.Nodup) (hE : es.toFinset = M.E)
    (hr : 1 ≤ M.rank) (k : ℕ) :
    ∀ (m : ℕ) (X : List α), m + 1 ≤ M.rank → X.Nodup → X.length = m + 1 →
      M.Indep (X.toFinset : Set α) →
      let Y := (importantRec es M.rank k m X).eval oracle
      (Y : Set α) ⊆ M.closure (X.toFinset : Set α) ∧
        Y.card ≤ (m + 1) ^ ((m + 1) ^ 2) * ((k + 1) * M.rank) ^ (M.rank * (m + 1) ^ 2) ∧
        ∀ B, IsFaultTolerantBasis M k B →
          ∃ B', IsFaultTolerantBasis M k B' ∧
            B \ M.closure (X.toFinset : Set α) = B' \ M.closure (X.toFinset : Set α) ∧
            B' ∩ M.closure (X.toFinset : Set α) ⊆ (Y : Set α) := by
  intro m
  induction m with
  | zero =>
    intro X _ hXnd hXlen hXind
    simp only [importantRec, FreeM.eval_bind, FreeM.eval_pure]
    let clList := (closureAlg es X.toFinset).eval oracle
    have hcl_mem : ∀ e, e ∈ clList ↔ e ∈ es ∧ e ∈ M.closure (X.toFinset : Set α) :=
      eval_closureAlg_mem_iff horacle hE hXind
    have hcl_nd : clList.Nodup := hEnd.sublist (eval_closureAlg_sublist oracle es X.toFinset)
    have htake_sub : ((clList.take ((k + 1) * M.rank)).toFinset : Set α) ⊆
        M.closure (X.toFinset : Set α) := by
      intro e he
      rw [Finset.mem_coe, List.mem_toFinset] at he
      exact (hcl_mem e).mp (List.mem_of_mem_take he) |>.2
    have htake_card : (clList.take ((k + 1) * M.rank)).toFinset.card ≤
        1 ^ (1 ^ 2) * ((k + 1) * M.rank) ^ (M.rank * 1 ^ 2) := by
      have h1 : (clList.take ((k + 1) * M.rank)).toFinset.card ≤ (k + 1) * M.rank :=
        (List.toFinset_card_le _).trans (List.length_take_le _ _)
      have hB : 1 ≤ (k + 1) * M.rank := by
        calc 1 = 1 * 1 := rfl
          _ ≤ (k + 1) * M.rank := Nat.mul_le_mul (Nat.succ_pos k) hr
      have h2 : (k + 1) * M.rank ≤ ((k + 1) * M.rank) ^ M.rank := by
        calc (k + 1) * M.rank = ((k + 1) * M.rank) ^ 1 := (pow_one _).symm
          _ ≤ ((k + 1) * M.rank) ^ M.rank := Nat.pow_le_pow_right hB hr
      simpa using h1.trans h2
    refine ⟨htake_sub, htake_card, fun B hB ↦ ?_⟩
    by_cases hlt : clList.length < (k + 1) * M.rank
    · have htake_eq : clList.take ((k + 1) * M.rank) = clList := List.take_of_length_le hlt.le
      refine ⟨B, hB, rfl, fun z ⟨hzB, hzcl⟩ ↦ ?_⟩
      rw [htake_eq, Finset.mem_coe, List.mem_toFinset]
      have hzE : z ∈ es := List.mem_toFinset.mp (Finset.mem_coe.mp (hE.symm ▸ hB.subset_ground hzB))
      exact (hcl_mem z).mpr ⟨hzE, hzcl⟩
    · push Not at hlt
      let Y := (clList.take ((k + 1) * M.rank)).toFinset
      have hYnd : (clList.take ((k + 1) * M.rank)).Nodup := hcl_nd.take
      have hYcard : (Y : Set α).ncard = (k + 1) * M.rank := by
        rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hYnd,
          List.length_take_of_le hlt]
      have hYpos : 1 ≤ (Y : Set α).ncard := by
        rw [hYcard]
        calc 1 = 1 * 1 := rfl
          _ ≤ (k + 1) * M.rank := Nat.mul_le_mul (Nat.succ_pos k) hr
      have hXrk : M.eRk (X.toFinset : Set α) = 1 := by
        rw [hXind.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard,
          List.toFinset_card_of_nodup hXnd, hXlen]
        rfl
      have hYunif : IsUniformSet M 1 (Y : Set α) := by
        rw [isUniformSet_iff]
        have hYE : (Y : Set α) ⊆ M.E := htake_sub.trans (M.closure_subset_ground _)
        have hYne : (Y : Set α).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
        obtain ⟨y₀, hy₀⟩ := hYne
        have hYrk : M.eRk (Y : Set α) = 1 := by
          refine le_antisymm ?_ ?_
          · calc M.eRk (Y : Set α) ≤ M.eRk (M.closure (X.toFinset : Set α)) :=
                  M.eRk_mono htake_sub
              _ = M.eRk (X.toFinset : Set α) := M.eRk_closure_eq _
              _ = 1 := hXrk
          · have h1 : M.eRk {y₀} = 1 := (hloopless y₀ (hYE hy₀)).eRk_eq_encard.trans (by simp)
            rw [← h1]
            exact M.eRk_mono (Set.singleton_subset_iff.mpr hy₀)
        refine ⟨Nat.one_pos, hYE, hYrk, fun Z hZY hZcard ↦ ?_⟩
        obtain ⟨z, rfl⟩ := Set.encard_eq_one.mp hZcard
        exact (hloopless z (hYE (hZY rfl))).eRk_eq_encard.trans (by simp)
      have hclY : M.closure (Y : Set α) = M.closure (X.toFinset : Set α) := by
        have hYrk : M.eRk (Y : Set α) = 1 := (isUniformSet_iff.mp hYunif).2.2.1
        have hcl_eq := (M.isRkFinite_set (Y : Set α)).closure_eq_closure_of_subset_of_eRk_ge_eRk
          htake_sub (by rw [M.eRk_closure_eq, hXrk, hYrk])
        exact hcl_eq.trans (M.closure_closure _)
      obtain ⟨B', hB'ftb, hB'out, hB'in⟩ :=
        exists_faultTolerantBasis_subset_of_isUniformSet hr hr hYunif
          (by simp [hYcard]) hB
      exact ⟨B', hB'ftb, hclY ▸ hB'out, hclY ▸ hB'in⟩
  | succ m ih =>
    intro X hhr hXnd hXlen hXind
    simp only [importantRec, FreeM.eval_bind]
    let h := m + 2
    let limit := uniformThreshold M.rank k h
    let clList := (closureAlg es X.toFinset).eval oracle
    have hcl_mem : ∀ e, e ∈ clList ↔ e ∈ es ∧ e ∈ M.closure (X.toFinset : Set α) :=
      eval_closureAlg_mem_iff horacle hE hXind
    have hcl_nd : clList.Nodup := hEnd.sublist (eval_closureAlg_sublist oracle es X.toFinset)
    have hcl_sub : ∀ e ∈ clList, e ∈ M.closure (X.toFinset : Set α) := fun e he ↦
      (hcl_mem e).mp he |>.2
    have hB_pos : 1 ≤ (k + 1) * M.rank := by
      calc 1 = 1 * 1 := rfl
        _ ≤ (k + 1) * M.rank := Nat.mul_le_mul (Nat.succ_pos k) hr
    have hlim_le : limit ≤ h * ((k + 1) * M.rank) ^ M.rank :=
      uniformThreshold_le hr (by omega) k
    have hlim_le_bound : limit ≤ h ^ (h ^ 2) * ((k + 1) * M.rank) ^ (M.rank * h ^ 2) := by
      calc limit ≤ h * ((k + 1) * M.rank) ^ M.rank := hlim_le
        _ ≤ h ^ (h ^ 2) * ((k + 1) * M.rank) ^ (M.rank * h ^ 2) := by
          refine Nat.mul_le_mul ?_ ?_
          · calc h = h ^ 1 := (pow_one h).symm
              _ ≤ h ^ (h ^ 2) := Nat.pow_le_pow_right (by omega) (by dsimp only [h]; nlinarith)
          · exact Nat.pow_le_pow_right hB_pos
              (Nat.le_mul_of_pos_right M.rank (by dsimp only [h]; nlinarith))
    split_ifs with hcl_small
    · simp only [FreeM.eval_pure]
      refine ⟨fun e he ↦ hcl_sub e (List.mem_toFinset.mp he),
        (List.toFinset_card_le clList).trans (hcl_small.trans hlim_le_bound),
        fun B hB ↦ ⟨B, hB, rfl, fun z ⟨hzB, hzcl⟩ ↦ ?_⟩⟩
      rw [Finset.mem_coe, List.mem_toFinset]
      exact (hcl_mem z).mpr
        ⟨List.mem_toFinset.mp (Finset.mem_coe.mp (hE.symm ▸ hB.subset_ground hzB)), hzcl⟩
    · simp only [FreeM.eval_bind]
      have hh_le_lim : h ≤ limit := by
        have h1 : h ≤ (k + 1) * M.rank := by
          calc h ≤ M.rank := hhr
            _ = 1 * M.rank := (Nat.one_mul _).symm
            _ ≤ (k + 1) * M.rank := Nat.mul_le_mul_right M.rank (Nat.succ_pos k)
        dsimp only [limit, uniformThreshold]
        omega
      let Z := (buildUniformAlg h limit clList X).eval oracle
      have hZspec := eval_buildUniformAlg_spec horacle (by omega) hXnd hXlen hXind hh_le_lim hcl_sub
      obtain ⟨hZnd, hXZ, hZle, hZunif, hZsub, hZmax⟩ := hZspec
      split_ifs with hZbig
      · simp only [FreeM.eval_pure]
        have hZcard_eq : (Z.toFinset : Set α).ncard = limit := by
          rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hZnd]
          exact le_antisymm hZle hZbig
        have hclZ : M.closure (Z.toFinset : Set α) = M.closure (X.toFinset : Set α) := by
          have hXrk : M.eRk (X.toFinset : Set α) = h := by
            rw [hXind.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard,
              List.toFinset_card_of_nodup hXnd, hXlen]
          have hZrk : M.eRk (Z.toFinset : Set α) = h := (isUniformSet_iff.mp hZunif).2.2.1
          exact ((M.isRkFinite_set _).closure_eq_closure_of_subset_of_eRk_ge_eRk hZsub
            (by rw [M.eRk_closure_eq, hXrk, hZrk])).trans (M.closure_closure _)
        refine ⟨hZsub, (List.toFinset_card_le Z).trans (hZle.trans hlim_le_bound), fun B hB ↦ ?_⟩
        obtain ⟨B', hB'ftb, hB'out, hB'in⟩ :=
          exists_faultTolerantBasis_subset_of_isUniformSet hr hhr hZunif (hZcard_eq.ge) hB
        exact ⟨B', hB'ftb, hclZ ▸ hB'out, hclZ ▸ hB'in⟩
      · have hZlt : Z.length < limit := Nat.lt_of_not_ge hZbig
        let subs := subsetsOfSize (m + 1) Z
        rw [eval_foldlM_union, Finset.empty_union]
        have hS_valid : ∀ S ∈ subs,
            S.Nodup ∧ S.length = m + 1 ∧ M.Indep (S.toFinset : Set α) ∧
              (S.toFinset : Set α) ⊆ M.closure (X.toFinset : Set α) := by
          intro S hS
          obtain ⟨hSlen, hSsub⟩ := mem_subsetsOfSize_props hS
          have hSnd : S.Nodup := hZnd.sublist hSsub
          have hSsubZ : (S.toFinset : Set α) ⊆ (Z.toFinset : Set α) := fun z hz ↦
            List.mem_toFinset.mpr (hSsub.subset (List.mem_toFinset.mp hz))
          have hZcard_ge : (h : ℕ∞) ≤ (Z.toFinset : Set α).encard := by
            rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hZnd]
            have hcard_le : X.toFinset.card ≤ Z.toFinset.card :=
              Finset.card_le_card fun z hz ↦ List.mem_toFinset.mpr (hXZ (List.mem_toFinset.mp hz))
            rw [List.toFinset_card_of_nodup hXnd, List.toFinset_card_of_nodup hZnd,
              hXlen] at hcard_le
            exact Nat.cast_le.mpr hcard_le
          have hScard_le : (S.toFinset : Set α).encard ≤ h := by
            rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hSnd, hSlen]
            exact Nat.cast_le.mpr (by omega)
          exact ⟨hSnd, hSlen, hZunif.indep_of_encard_le hZcard_ge hSsubZ hScard_le,
            hSsubZ.trans hZsub⟩
        have hih_S : ∀ S ∈ subs,
            let YS := (importantRec es M.rank k m S).eval oracle
            (YS : Set α) ⊆ M.closure (S.toFinset : Set α) ∧
              YS.card ≤ (m + 1) ^ ((m + 1) ^ 2) * ((k + 1) * M.rank) ^ (M.rank * (m + 1) ^ 2) ∧
              ∀ B, IsFaultTolerantBasis M k B →
                ∃ B', IsFaultTolerantBasis M k B' ∧
                  B \ M.closure (S.toFinset : Set α) = B' \ M.closure (S.toFinset : Set α) ∧
                  B' ∩ M.closure (S.toFinset : Set α) ⊆ (YS : Set α) := fun S hS ↦ by
          obtain ⟨hSnd, hSlen, hSind, _⟩ := hS_valid S hS
          exact ih S (by omega) hSnd hSlen hSind
        have hY_sub_cl : ((subs.toFinset.biUnion fun S ↦
            (importantRec es M.rank k m S).eval oracle : Finset α) : Set α) ⊆
            M.closure (X.toFinset : Set α) := by
          intro z hz
          rw [Finset.mem_coe, Finset.mem_biUnion] at hz
          obtain ⟨S, hS, hzYS⟩ := hz
          have hS' : S ∈ subs := List.mem_toFinset.mp hS
          have hz_clS := (hih_S S hS').1 hzYS
          have hS_clX := (hS_valid S hS').2.2.2
          exact ((M.closure_subset_closure hS_clX).trans_eq (M.closure_closure _)) hz_clS
        have hY_card : (subs.toFinset.biUnion fun S ↦
            (importantRec es M.rank k m S).eval oracle).card ≤
            h ^ (h ^ 2) * ((k + 1) * M.rank) ^ (M.rank * h ^ 2) := by
          let Nprev := (m + 1) ^ ((m + 1) ^ 2) * ((k + 1) * M.rank) ^ (M.rank * (m + 1) ^ 2)
          have hsubs_card : subs.toFinset.card ≤ (h * ((k + 1) * M.rank) ^ M.rank) ^ h := by
            calc subs.toFinset.card ≤ subs.length := List.toFinset_card_le subs
              _ = Z.length.choose (m + 1) := length_subsetsOfSize (m + 1) Z
              _ ≤ Z.length ^ (m + 1) := choose_le_pow_aux Z.length (m + 1)
              _ ≤ limit ^ (m + 1) := Nat.pow_le_pow_left hZle _
              _ ≤ (h * ((k + 1) * M.rank) ^ M.rank) ^ (m + 1) := Nat.pow_le_pow_left hlim_le _
              _ ≤ (h * ((k + 1) * M.rank) ^ M.rank) ^ h :=
                Nat.pow_le_pow_right (Nat.mul_pos (by omega) (Nat.pow_pos hB_pos)) (by omega)
          have h1 : (subs.toFinset.biUnion fun S ↦
              (importantRec es M.rank k m S).eval oracle).card ≤ subs.toFinset.card * Nprev := by
            calc (subs.toFinset.biUnion fun S ↦
                  (importantRec es M.rank k m S).eval oracle).card
                ≤ ∑ S ∈ subs.toFinset, ((importantRec es M.rank k m S).eval oracle).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _S ∈ subs.toFinset, Nprev :=
                  Finset.sum_le_sum fun S hS ↦ (hih_S S (List.mem_toFinset.mp hS)).2.1
              _ = subs.toFinset.card * Nprev := by simp
          have hexp : h + (m + 1) ^ 2 ≤ h ^ 2 := by
            dsimp only [h]; nlinarith
          have hmul_bound : (h * ((k + 1) * M.rank) ^ M.rank) ^ h * Nprev ≤
              h ^ (h ^ 2) * ((k + 1) * M.rank) ^ (M.rank * h ^ 2) := by
            dsimp only [Nprev]
            rw [mul_pow, ← pow_mul]
            have hmp : (m + 1) ^ ((m + 1) ^ 2) ≤ h ^ ((m + 1) ^ 2) :=
              Nat.pow_le_pow_left (by omega) _
            calc h ^ h * ((k + 1) * M.rank) ^ (M.rank * h) *
                  ((m + 1) ^ ((m + 1) ^ 2) * ((k + 1) * M.rank) ^ (M.rank * (m + 1) ^ 2))
                ≤ h ^ h * ((k + 1) * M.rank) ^ (M.rank * h) *
                  (h ^ ((m + 1) ^ 2) * ((k + 1) * M.rank) ^ (M.rank * (m + 1) ^ 2)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmp)
              _ = (h ^ h * h ^ ((m + 1) ^ 2)) *
                  (((k + 1) * M.rank) ^ (M.rank * h) *
                    ((k + 1) * M.rank) ^ (M.rank * (m + 1) ^ 2)) := by ring
              _ = h ^ (h + (m + 1) ^ 2) *
                  ((k + 1) * M.rank) ^ (M.rank * (h + (m + 1) ^ 2)) := by
                  rw [← pow_add, ← pow_add, ← Nat.mul_add]
              _ ≤ h ^ (h ^ 2) * ((k + 1) * M.rank) ^ (M.rank * h ^ 2) :=
                  Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hexp)
                    (Nat.pow_le_pow_right hB_pos (Nat.mul_le_mul_left M.rank hexp))
          exact h1.trans ((Nat.mul_le_mul_right Nprev hsubs_card).trans hmul_bound)
        have hcover : (⋃ S ∈ subs, M.closure (S.toFinset : Set α)) =
            M.closure (X.toFinset : Set α) := by
          refine le_antisymm ?_ ?_
          · intro z hz
            obtain ⟨S, hS, hzS⟩ := mem_iUnion₂.mp hz
            exact ((M.closure_subset_closure (hS_valid S hS).2.2.2).trans_eq
              (M.closure_closure _)) hzS
          · intro z hzclX
            by_cases hzZ : z ∈ Z
            · have hZcard : m + 1 ≤ Z.toFinset.card := by
                have hcard_le : X.toFinset.card ≤ Z.toFinset.card :=
                  Finset.card_le_card fun w hw ↦
                    List.mem_toFinset.mpr (hXZ (List.mem_toFinset.mp hw))
                rw [List.toFinset_card_of_nodup hXnd, hXlen] at hcard_le
                omega
              have hZerase : m ≤ (Z.toFinset.erase z).card := by
                rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hzZ)]
                omega
              obtain ⟨T₀, hT₀sub, hT₀card⟩ := Finset.exists_subset_card_eq hZerase
              let T : Finset α := insert z T₀
              have hzT₀ : z ∉ T₀ := fun h ↦ (Finset.mem_erase.mp (hT₀sub h)).1 rfl
              have hTZ : T ⊆ Z.toFinset := Finset.insert_subset (List.mem_toFinset.mpr hzZ)
                (hT₀sub.trans (Finset.erase_subset z _))
              have hTcard : T.card = m + 1 := by
                rw [Finset.card_insert_of_notMem hzT₀, hT₀card]
              obtain ⟨S, hSmem, hSEq⟩ := exists_mem_subsetsOfSize_of_subset hZnd hTZ hTcard
              refine mem_iUnion₂.mpr ⟨S, hSmem, ?_⟩
              have hzS : z ∈ (S.toFinset : Set α) := by
                rw [hSEq]; exact Finset.mem_coe.mpr (Finset.mem_insert_self z T₀)
              exact M.subset_closure _ (hS_valid S hSmem).2.2.1.subset_ground hzS
            · have hzclList : z ∈ clList := (hcl_mem z).mpr
                ⟨List.mem_toFinset.mp
                  (Finset.mem_coe.mp (hE.symm ▸ M.closure_subset_ground _ hzclX)), hzclX⟩
              obtain ⟨S, hSmem, hzclS⟩ := hZmax hZlt z hzclList hzZ
              exact mem_iUnion₂.mpr ⟨S, hSmem, hzclS⟩
        refine ⟨hY_sub_cl, hY_card, fun B hB ↦ ?_⟩
        let pairs : List (Set α × Set α) :=
          subs.map fun S ↦
            (M.closure (S.toFinset : Set α),
              (((importantRec es M.rank k m S).eval oracle : Finset α) : Set α))
        have hstep_pairs : ∀ p ∈ pairs, ∀ B₀, IsFaultTolerantBasis M k B₀ →
            ∃ B', IsFaultTolerantBasis M k B' ∧ B₀ \ p.1 = B' \ p.1 ∧ B' ∩ p.1 ⊆ p.2 := by
          intro p hp B₀ hB₀
          simp only [pairs, List.mem_map] at hp
          obtain ⟨S, hS, rfl⟩ := hp
          exact (hih_S S hS).2.2 B₀ hB₀
        obtain ⟨B', hB'ftb, hB'out, hB'in⟩ := fold_replacements hstep_pairs B hB
        have hU1 : (⋃ p ∈ pairs, p.1) = M.closure (X.toFinset : Set α) := by
          rw [← hcover]
          ext z
          simp only [pairs, mem_iUnion₂, exists_prop, List.mem_map]
          constructor
          · rintro ⟨_, ⟨S, hS, rfl⟩, hz⟩; exact ⟨S, hS, hz⟩
          · rintro ⟨S, hS, hz⟩; exact ⟨_, ⟨S, hS, rfl⟩, hz⟩
        have hU2 : (⋃ p ∈ pairs, p.2) =
            ((subs.toFinset.biUnion fun S ↦
              (importantRec es M.rank k m S).eval oracle : Finset α) : Set α) := by
          ext z
          simp only [pairs, mem_iUnion₂, exists_prop, List.mem_map, Finset.mem_coe,
            Finset.mem_biUnion, List.mem_toFinset]
          constructor
          · rintro ⟨_, ⟨S, hS, rfl⟩, hz⟩; exact ⟨S, hS, hz⟩
          · rintro ⟨S, hS, hz⟩; exact ⟨_, ⟨S, hS, rfl⟩, hz⟩
        exact ⟨B', hB'ftb, hU1 ▸ hB'out, hU1 ▸ hU2 ▸ hB'in⟩

/-- Query-count bound for `importantRec` (works for any oracle, matching lines 676--680):
at most `(es.length + 1) * (2 * h * ((k + 1) * r) ^ r) ^ (h ^ 2)` queries, where `h = m + 1`. -/
theorem countQueries_importantRec_le [DecidableEq α] (oracle : {ι : Type} → IndepQuery α ι → ι)
    (es : List α) {r k : ℕ} (hr : 1 ≤ r) :
    ∀ (m : ℕ) (X : List α),
      (importantRec es r k m X).countQueries oracle ≤
        (es.length + 1) * (2 * (m + 1) * ((k + 1) * r) ^ r) ^ ((m + 1) ^ 2) := by
  have hB_pos : 1 ≤ (k + 1) * r := by
    calc 1 = 1 * 1 := rfl
      _ ≤ (k + 1) * r := Nat.mul_le_mul (Nat.succ_pos k) hr
  intro m
  induction m with
  | zero =>
    intro X
    simp only [importantRec, FreeM.countQueries_bind, FreeM.countQueries_pure, Nat.add_zero]
    have h1 := countQueries_closureAlg_le oracle es X.toFinset
    have h2 : 1 ≤ (2 * (0 + 1) * ((k + 1) * r) ^ r) ^ ((0 + 1) ^ 2) :=
      Nat.pow_pos (Nat.mul_pos (by omega) (Nat.pow_pos hB_pos))
    calc (closureAlg es X.toFinset).countQueries oracle
        ≤ es.length := h1
      _ ≤ (es.length + 1) * 1 := by omega
      _ ≤ (es.length + 1) * (2 * (0 + 1) * ((k + 1) * r) ^ r) ^ ((0 + 1) ^ 2) :=
        Nat.mul_le_mul_left _ h2
  | succ m ih =>
    intro X
    let h := m + 2
    let limit := uniformThreshold r k h
    let A := 2 * h * ((k + 1) * r) ^ r
    have hA_ge2 : 2 ≤ A := by
      have h1 : 1 ≤ h * ((k + 1) * r) ^ r := Nat.mul_pos (by omega) (Nat.pow_pos hB_pos)
      dsimp only [A]
      nlinarith
    have hlim_le : limit ≤ h * ((k + 1) * r) ^ r := uniformThreshold_le hr (by omega) k
    have hlim_le_A : limit ≤ A := hlim_le.trans (by dsimp only [A]; nlinarith)
    simp only [importantRec, FreeM.countQueries_bind]
    have hcl_q := countQueries_closureAlg_le oracle es X.toFinset
    let clList := (closureAlg es X.toFinset).eval oracle
    have hcl_len : clList.length ≤ es.length :=
      (eval_closureAlg_sublist oracle es X.toFinset).length_le
    split_ifs with hsmall
    · simp only [FreeM.countQueries_pure, Nat.add_zero]
      have hA_pow : 1 ≤ A ^ (h ^ 2) := Nat.pow_pos (by omega)
      calc (closureAlg es X.toFinset).countQueries oracle ≤ es.length := hcl_q
        _ ≤ (es.length + 1) * 1 := by omega
        _ ≤ (es.length + 1) * A ^ (h ^ 2) := Nat.mul_le_mul_left _ hA_pow
    · simp only [FreeM.countQueries_bind]
      have hbuild_q := countQueries_buildUniformAlg_le oracle h limit clList X
      have hbuild_q' : (buildUniformAlg h limit clList X).countQueries oracle ≤
          es.length * A ^ (m + 1) := by
        calc (buildUniformAlg h limit clList X).countQueries oracle
            ≤ clList.length * limit ^ (h - 1) := hbuild_q
          _ ≤ es.length * A ^ (m + 1) :=
            Nat.mul_le_mul hcl_len (Nat.pow_le_pow_left hlim_le_A (m + 1))
      split_ifs with hbig
      · simp only [FreeM.countQueries_pure, Nat.add_zero]
        have hexp : m + 2 ≤ h ^ 2 := by dsimp only [h]; nlinarith
        calc (closureAlg es X.toFinset).countQueries oracle +
              (buildUniformAlg h limit clList X).countQueries oracle
            ≤ es.length + es.length * A ^ (m + 1) := Nat.add_le_add hcl_q hbuild_q'
          _ ≤ (es.length + 1) * (1 + A ^ (m + 1)) := by nlinarith
          _ ≤ (es.length + 1) * (2 * A ^ (m + 1)) := by
              refine Nat.mul_le_mul_left _ ?_
              have : 1 ≤ A ^ (m + 1) := Nat.pow_pos (by omega)
              omega
          _ ≤ (es.length + 1) * (A * A ^ (m + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA_ge2)
          _ = (es.length + 1) * A ^ (m + 2) := by rw [← pow_succ']
          _ ≤ (es.length + 1) * A ^ (h ^ 2) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp)
      · let Z := (buildUniformAlg h limit clList X).eval oracle
        have hZlt : Z.length < limit := Nat.lt_of_not_ge hbig
        let subs := subsetsOfSize (m + 1) Z
        have hsubs_len : subs.length ≤ A ^ (m + 1) := by
          calc subs.length = Z.length.choose (m + 1) := length_subsetsOfSize (m + 1) Z
            _ ≤ Z.length ^ (m + 1) := choose_le_pow_aux _ _
            _ ≤ limit ^ (m + 1) := Nat.pow_le_pow_left hZlt.le _
            _ ≤ A ^ (m + 1) := Nat.pow_le_pow_left hlim_le_A _
        have hprev_A : 2 * (m + 1) * ((k + 1) * r) ^ r ≤ A := by
          dsimp only [A, h]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_succ _))
        have hrec_q : (subs.foldlM (fun acc S ↦ do
              let YS ← importantRec es r k m S
              pure (acc ∪ YS)) ∅).countQueries oracle ≤
            A ^ (m + 1) * ((es.length + 1) * A ^ ((m + 1) ^ 2)) := by
          have h1 := countQueries_foldlM_union_le oracle (importantRec es r k m)
            ((es.length + 1) * A ^ ((m + 1) ^ 2)) subs
            (fun S _ ↦ (ih S).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprev_A _))) ∅
          exact h1.trans (Nat.mul_le_mul_right _ hsubs_len)
        have hexp : (m + 1) + 1 + (m + 1) ^ 2 ≤ h ^ 2 := by
          dsimp only [h]; nlinarith
        have hAm_pos : 1 ≤ A ^ (m + 1) := Nat.pow_pos (by omega)
        have hApow_ge2 : 2 ≤ A ^ ((m + 1) ^ 2) := by
          calc 2 ≤ A := hA_ge2
            _ = A ^ 1 := (pow_one A).symm
            _ ≤ A ^ ((m + 1) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
        calc (closureAlg es X.toFinset).countQueries oracle +
              ((buildUniformAlg h limit clList X).countQueries oracle +
                (subs.foldlM (fun acc S ↦ do
                  let YS ← importantRec es r k m S
                  pure (acc ∪ YS)) ∅).countQueries oracle)
            ≤ es.length + (es.length * A ^ (m + 1) +
                A ^ (m + 1) * ((es.length + 1) * A ^ ((m + 1) ^ 2))) :=
              Nat.add_le_add hcl_q (Nat.add_le_add hbuild_q' hrec_q)
          _ ≤ (es.length + 1) * A ^ (m + 1) * (2 + A ^ ((m + 1) ^ 2)) := by
              nlinarith
          _ ≤ (es.length + 1) * A ^ (m + 1) * (2 * A ^ ((m + 1) ^ 2)) := by
              refine Nat.mul_le_mul_left _ (by omega)
          _ ≤ (es.length + 1) * A ^ (m + 1) * (A * A ^ ((m + 1) ^ 2)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA_ge2)
          _ = (es.length + 1) * A ^ ((m + 1) + 1 + (m + 1) ^ 2) := by
              rw [mul_assoc, ← pow_succ', ← pow_add]
              congr 2
              ring
          _ ≤ (es.length + 1) * A ^ (h ^ 2) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp)

/-- Top-level algorithm of Lemma 2 (`lem:important`): compute an arbitrary basis `X` of `M` via
`matroidGreedySelect` and invoke `importantRec`. -/
def importantAlg [DecidableEq α] (es : List α) (k : ℕ) : FreeM (IndepQuery α) (Finset α) := do
  let X ← matroidGreedySelect es
  let Xlist := es.filter (· ∈ X)
  match Xlist.length with
  | 0 => pure ∅
  | m + 1 => importantRec es (m + 1) k m Xlist

/-- **Lemma 2 (`lem:important`)**: Given a finite loopless matroid `M` of rank `r ≥ 1` on `es`
with an independence oracle and `k ≥ 0`, `importantAlg es k` outputs a core set `W ⊆ M.E` of size
at most `r ^ (r ^ 2) * ((k + 1) * r) ^ (r ^ 3)` such that `M` has a `k`-fault-tolerant basis if
and only if `M` has a `k`-fault-tolerant basis contained in `W`. -/
theorem importantAlg_spec [DecidableEq α] {M : Matroid α} [M.Finite]
    {oracle : {ι : Type} → IndepQuery α ι → ι} (horacle : IndepQuery.ImplementsMatroid oracle M)
    (hloopless : ∀ e ∈ M.E, M.Indep {e}) {es : List α} (hEnd : es.Nodup) (hE : es.toFinset = M.E)
    (hr : 1 ≤ M.rank) (k : ℕ) :
    let W := (importantAlg es k).eval oracle
    (W : Set α) ⊆ M.E ∧
      W.card ≤ M.rank ^ (M.rank ^ 2) * ((k + 1) * M.rank) ^ (M.rank ^ 3) ∧
      (HasFaultTolerantBasis M k ↔
        ∃ B : Finset α, B ⊆ W ∧ IsFaultTolerantBasis M k (B : Set α)) := by
  have hbase' : M.IsBasis' (((matroidGreedySelect es).eval oracle : Finset α) : Set α) M.E := by
    have h := eval_matroidGreedySelect_isBasis' horacle es
    have hset : {x | x ∈ es} = M.E := by
      rw [← hE]; ext x; simp
    rwa [hset] at h
  have hbase : M.IsBase (((matroidGreedySelect es).eval oracle : Finset α) : Set α) := by
    rwa [Matroid.isBasis'_iff_isBasis Subset.rfl, Matroid.isBasis_ground_iff] at hbase'
  let X := (matroidGreedySelect es).eval oracle
  let Xlist := es.filter (· ∈ X)
  have hXlist_nd : Xlist.Nodup := hEnd.filter _
  have hXlist_eq : Xlist.toFinset = X := by
    ext e
    simp only [Xlist, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h ↦ h.2, fun he ↦ ⟨?_, he⟩⟩
    have heE : e ∈ M.E := hbase.subset_ground he
    rw [← hE] at heE
    exact List.mem_toFinset.mp heE
  have hXlist_len : Xlist.length = M.rank := by
    rw [← List.toFinset_card_of_nodup hXlist_nd, hXlist_eq, ← Set.ncard_coe_finset]
    exact hbase.ncard_eq_rank
  obtain ⟨m, hm⟩ : ∃ m, Xlist.length = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hmr : m + 1 = M.rank := hm.symm.trans hXlist_len
  simp only [importantAlg, FreeM.eval_bind]
  change let W : Finset α := (match Xlist.length with
      | 0 => pure (∅ : Finset α)
      | n + 1 => importantRec es (n + 1) k n Xlist).eval oracle
    (W : Set α) ⊆ M.E ∧
      W.card ≤ M.rank ^ (M.rank ^ 2) * ((k + 1) * M.rank) ^ (M.rank ^ 3) ∧
      (HasFaultTolerantBasis M k ↔
        ∃ B : Finset α, B ⊆ W ∧ IsFaultTolerantBasis M k (B : Set α))
  rw [hm]
  dsimp only
  have hspec := eval_importantRec_spec horacle hloopless hEnd hE hr k m Xlist hmr.le hXlist_nd hm
    (hXlist_eq.symm ▸ hbase.indep)
  rw [hmr]
  obtain ⟨hWcl, hWcard, hWrep⟩ := hspec
  have hclX : M.closure (Xlist.toFinset : Set α) = M.E := by
    rw [hXlist_eq]
    exact hbase.closure_eq
  refine ⟨hWcl.trans (M.closure_subset_ground _), ?_, ?_⟩
  · have hpow : M.rank * M.rank ^ 2 = M.rank ^ 3 := by ring
    simpa [hmr, hpow] using hWcard
  · rw [hasFaultTolerantBasis_iff]
    constructor
    · rintro ⟨B, hB⟩
      obtain ⟨B', hB'ftb, _, hB'in⟩ := hWrep B hB
      rw [hclX, Set.inter_eq_left.mpr hB'ftb.subset_ground] at hB'in
      have hB'fin : B'.Finite := M.ground_finite.subset hB'ftb.subset_ground
      refine ⟨hB'fin.toFinset, ?_, ?_⟩
      · intro z hz
        exact Finset.mem_coe.mp (hB'in (hB'fin.mem_toFinset.mp hz))
      · rwa [Set.Finite.coe_toFinset]
    · rintro ⟨B, _, hB⟩
      exact ⟨B, hB⟩

/-- Query-count bound for `importantAlg` (matching Lemma 2's proof lines 676--680 and Theorem 1
line 693): `((k + 1) * r) ^ (O(r ^ 3)) * (n + 1)`. -/
theorem countQueries_importantAlg_le [DecidableEq α] {M : Matroid α}
    {oracle : {ι : Type} → IndepQuery α ι → ι} (horacle : IndepQuery.ImplementsMatroid oracle M)
    {es : List α} (hEnd : es.Nodup) (hE : es.toFinset = M.E) (hr : 1 ≤ M.rank) (k : ℕ) :
    (importantAlg es k).countQueries oracle ≤
      es.length + (es.length + 1) * (2 * M.rank * ((k + 1) * M.rank) ^ M.rank) ^ (M.rank ^ 2) := by
  have hbase' : M.IsBasis' (((matroidGreedySelect es).eval oracle : Finset α) : Set α) M.E := by
    have h := eval_matroidGreedySelect_isBasis' horacle es
    have hset : {x | x ∈ es} = M.E := by rw [← hE]; ext x; simp
    rwa [hset] at h
  have hbase : M.IsBase (((matroidGreedySelect es).eval oracle : Finset α) : Set α) := by
    rwa [Matroid.isBasis'_iff_isBasis Subset.rfl, Matroid.isBasis_ground_iff] at hbase'
  let X := (matroidGreedySelect es).eval oracle
  let Xlist := es.filter (· ∈ X)
  have hXlist_nd : Xlist.Nodup := hEnd.filter _
  have hXlist_eq : Xlist.toFinset = X := by
    ext e
    simp only [Xlist, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun he ↦
      ⟨List.mem_toFinset.mp (Finset.mem_coe.mp (hE.symm ▸ hbase.subset_ground he)), he⟩⟩
  have hXlist_len : Xlist.length = M.rank := by
    rw [← List.toFinset_card_of_nodup hXlist_nd, hXlist_eq, ← Set.ncard_coe_finset]
    exact hbase.ncard_eq_rank
  obtain ⟨m, hm⟩ : ∃ m, Xlist.length = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hmr : m + 1 = M.rank := hm.symm.trans hXlist_len
  simp only [importantAlg, FreeM.countQueries_bind, countQueries_matroidGreedySelect]
  change es.length + (match Xlist.length with
      | 0 => pure (∅ : Finset α)
      | n + 1 => importantRec es (n + 1) k n Xlist).countQueries oracle ≤ _
  rw [hm]
  dsimp only
  rw [hmr]
  have hq := countQueries_importantRec_le oracle es (k := k) hr m Xlist
  rw [hmr] at hq
  exact Nat.add_le_add_left hq es.length

end ImportantAlgorithm

end Papers.arxiv_2506_22010
