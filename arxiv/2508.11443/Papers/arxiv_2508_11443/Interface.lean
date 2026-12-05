module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Henrich Due, Martin Elsman, Troels
   Henriksen, "Towards Efficient Hash Maps in Functional Array Languages", arXiv:2508.11443,
   https://arxiv.org/abs/2508.11443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Papers.arxiv_2508_11443.Sortless
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort

/-!
# Functional Array Map, Key, and Slice Interfaces (`arXiv:2508.11443`, Section 3)

Formalizes the abstract module interfaces and parameterized implementations from Section 3
(`main.tex:674-1098`) of Due, Elsman, and Henriksen (*Towards Efficient Hash Maps in Functional
Array Languages*, `arXiv:2508.11443`):

* Irregularly sized keys via explicit contexts and array slices (`main.tex:694-755`,
  `fig:slice-module`).
* The `map` module type (`fig:map-module-type`, `main.tex:792-814`) and `key` module type
  (`fig:key-module-type`, `main.tex:857-885`).
* The sorted-array binary-search implementation `mk_arraymap` (`fig:mkarraymap`,
  `main.tex:989-1023`), built on `Cslib.Algorithms.Lean.lowerBound`, together with a formal
  demonstration of the swapped-context bug (`main.tex:975-988`).
* The two-level hash-map implementation `mk_hashmap` (`fig:mkhashmap`, `main.tex:1034-1061`),
  built on `make1Sortless` from Section 2.5, and its exact cross-context observational equivalence
  with `mk_arraymap` (`main.tex:1032`).
* Concrete module instantiations `u8Key`, `i32Key`, `strKey`, `i32ArrayMap`, `i32HashMap`, and
  `stringHashMap` (`fig:map-modules`, `main.tex:870-878, 1086-1098`).

## Main definitions

* `Papers.arxiv_2508_11443.KeyInterface`, `KeyInterface.equiv`, `KeyInterface.IsValid`:
  context-aware key specification with total preorder and cross-context hash invariance.
* `Papers.arxiv_2508_11443.MapInterface`: size-indexed map module signature.
* `Papers.arxiv_2508_11443.Slice`, `Papers.arxiv_2508_11443.mkSliceKey`: offset-length array
  slices and context-carrying sequence key functor.
* `Papers.arxiv_2508_11443.ArrayMap`, `Papers.arxiv_2508_11443.mkArrayMap`: sorted-array map
  using `Cslib.Algorithms.Lean.lowerBound`.
* `Papers.arxiv_2508_11443.HashMap`, `Papers.arxiv_2508_11443.mkHashMap`: two-level hash map
  backed by `make1Sortless`.
* `Papers.arxiv_2508_11443.u8Key`, `i32Key`, `strKey`, `i32ArrayMap`, `i32HashMap`,
  `stringHashMap`: concrete module instantiations (`fig:map-modules`).

## Main results

* `Papers.arxiv_2508_11443.mkSliceKey_isValid`: `mkSliceKey` preserves `KeyInterface.IsValid`
  and identifies slices with identical element sequences across distinct offsets and contexts.
* `Papers.arxiv_2508_11443.arrayMapLookup_fromArrayNodup_eq_some_iff`: exact cross-context
  lookup correctness for `mkArrayMap`.
* `Papers.arxiv_2508_11443.arrayMapLookup_query_bound`: `O(log n)` comparison bound via
  `Cslib.Query.countQueries_lowerBoundQ_le`.
* `Papers.arxiv_2508_11443.arrayMapLookupSwapped_eq_of_unit` and
  `Papers.arxiv_2508_11443.arrayMapLookupSwapped_fails_on_strKey`: formalizes the context-swap
  bug (`main.tex:975-988`) as invisible on unit-context keys yet broken on slices.
* `Papers.arxiv_2508_11443.hashMapLookup_fromArrayNodup_eq_some_iff`: exact cross-context
  lookup correctness for `mkHashMap`.
* `Papers.arxiv_2508_11443.hashMap_lookup_eq_arrayMap_lookup` and
  `Papers.arxiv_2508_11443.hashMap_fromArray_lookup_eq_arrayMap_fromArray_lookup`: complete
  observational equivalence of `mkHashMap` and `mkArrayMap` across arbitrary query contexts
  (`main.tex:1032`).
-/

public section

namespace Papers.arxiv_2508_11443

open Cslib.Algorithms.Lean Cslib.Query

/-! ### Section 3.3: The Key Interface (`fig:key-module-type`, `main.tex:857-885`) -/

/-- The `key` module type (`fig:key-module-type`, `main.tex:860-868`), with refined abstract types
`Ctx`, `Key`, and `UInt` as parameters. -/
structure KeyInterface (Ctx : Type*) (Key : Type*) (UInt : Type*) where
  /-- Coercion from hash word `UInt` to natural-number bucket indices. -/
  toNat : UInt → ℕ
  /-- Number of hash constants `m` (`main.tex:865`). -/
  m : ℕ
  /-- Context-aware hash function `hash : ctx → [m]uint → key → uint` (`main.tex:866`). -/
  hash : Ctx → (Fin m → UInt) → Key → UInt
  /-- Cross-context comparison `(<=) : (ctx, key) → (ctx, key) → bool` (`main.tex:867`). -/
  le : (Ctx × Key) → (Ctx × Key) → Bool

/-- Logical key equivalence induced by the total preorder `K.le`:
`(ctx₁, k₁) ≡ (ctx₂, k₂)` iff `(ctx₁, k₁) ≤ (ctx₂, k₂)` and `(ctx₂, k₂) ≤ (ctx₁, k₁)`. -/
def KeyInterface.equiv {Ctx Key UInt : Type*} (K : KeyInterface Ctx Key UInt)
    (p q : Ctx × Key) : Bool :=
  K.le p q && K.le q p

/-- Natural-number hash value `K.toNat (K.hash ctx s k)` used to index two-level buckets. -/
def KeyInterface.hashNat {Ctx Key UInt : Type*} (K : KeyInterface Ctx Key UInt)
    (ctx : Ctx) (s : Fin K.m → UInt) (k : Key) : ℕ :=
  K.toNat (K.hash ctx s k)

/-- Validity invariants for a `KeyInterface`: `K.le` is a total preorder on `Ctx × Key` and
`K.hash` respects logical key equivalence across contexts (`main.tex:680-682, 734-737, 846-849`). -/
structure KeyInterface.IsValid {Ctx Key UInt : Type*} (K : KeyInterface Ctx Key UInt) : Prop where
  /-- Reflexivity of `K.le`. -/
  le_refl : ∀ p, K.le p p = true
  /-- Transitivity of `K.le`. -/
  le_trans : ∀ p q r, K.le p q = true → K.le q r = true → K.le p r = true
  /-- Totality of `K.le`. -/
  le_total : ∀ p q, K.le p q = true ∨ K.le q p = true
  /-- Hash congruence: logically equivalent `(ctx, key)` pairs produce equal hashes for every
  constant vector `s`. -/
  hash_congr : ∀ s p q, K.equiv p q = true → K.hash p.1 s p.2 = K.hash q.1 s q.2

/-- Equation lemma characterizing `KeyInterface.equiv p q = true`. -/
theorem KeyInterface.equiv_eq_true_iff {Ctx Key UInt : Type*} (K : KeyInterface Ctx Key UInt)
    (p q : Ctx × Key) :
    K.equiv p q = true ↔ K.le p q = true ∧ K.le q p = true := by
  simp [KeyInterface.equiv]

/-- Reflexivity of `K.equiv` for a valid key interface. -/
theorem KeyInterface.IsValid.equiv_refl {Ctx Key UInt : Type*} {K : KeyInterface Ctx Key UInt}
    (hK : K.IsValid) (p : Ctx × Key) : K.equiv p p = true := by
  rw [KeyInterface.equiv_eq_true_iff]
  exact ⟨hK.le_refl p, hK.le_refl p⟩

/-- Symmetry of `K.equiv`. -/
theorem KeyInterface.equiv_symm {Ctx Key UInt : Type*} (K : KeyInterface Ctx Key UInt)
    {p q : Ctx × Key} (h : K.equiv p q = true) : K.equiv q p = true := by
  rw [KeyInterface.equiv_eq_true_iff] at h ⊢
  exact ⟨h.2, h.1⟩

/-- Transitivity of `K.equiv` for a valid key interface. -/
theorem KeyInterface.IsValid.equiv_trans {Ctx Key UInt : Type*} {K : KeyInterface Ctx Key UInt}
    (hK : K.IsValid) {p q r : Ctx × Key}
    (hpq : K.equiv p q = true) (hqr : K.equiv q r = true) : K.equiv p r = true := by
  rw [KeyInterface.equiv_eq_true_iff] at hpq hqr ⊢
  exact ⟨hK.le_trans p q r hpq.1 hqr.1, hK.le_trans r q p hqr.2 hpq.2⟩

/-- Cross-context invariance of `K.hashNat` under `K.equiv`. -/
theorem KeyInterface.IsValid.hashNat_congr {Ctx Key UInt : Type*} {K : KeyInterface Ctx Key UInt}
    (hK : K.IsValid) (s : Fin K.m → UInt) {p q : Ctx × Key} (h : K.equiv p q = true) :
    K.hashNat p.1 s p.2 = K.hashNat q.1 s q.2 := by
  unfold KeyInterface.hashNat
  exact congrArg K.toNat (hK.hash_congr s p q h)

/-- Pairwise logical distinctness of a key list under context `ctx`: no two positions hold
`K.equiv`-equivalent keys (`main.tex:787-788`). -/
def PairwiseNonEquiv {Ctx Key UInt : Type*} (K : KeyInterface Ctx Key UInt) (ctx : Ctx)
    (keys : List Key) : Prop :=
  keys.Pairwise fun a b ↦ K.equiv (ctx, a) (ctx, b) = false

/-- Every pairwise non-equivalent key list is structurally duplicate-free. -/
theorem PairwiseNonEquiv.nodup {Ctx Key UInt : Type*} {K : KeyInterface Ctx Key UInt}
    (hK : K.IsValid) {ctx : Ctx} {keys : List Key} (h : PairwiseNonEquiv K ctx keys) :
    keys.Nodup := by
  refine h.imp ?_
  intro a b hab heq
  subst heq
  have hr := hK.equiv_refl (ctx, a)
  rw [hab] at hr
  exact Bool.false_ne_true hr

/-- Distinct positions in a `PairwiseNonEquiv` list cannot hold equivalent keys. -/
theorem PairwiseNonEquiv.eq_of_equiv_getElem {Ctx Key UInt : Type*} {K : KeyInterface Ctx Key UInt}
    {ctx : Ctx} {keys : List Key} (h : PairwiseNonEquiv K ctx keys)
    {i j : ℕ} (hi : i < keys.length) (hj : j < keys.length)
    (heq : K.equiv (ctx, keys[i]) (ctx, keys[j]) = true) : i = j := by
  rw [PairwiseNonEquiv, List.pairwise_iff_getElem] at h
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hf := h i j hi hj hlt
    rw [heq] at hf
    exact absurd hf (by decide)
  · rfl
  · have hf := h j i hj hi hgt
    have hs := K.equiv_symm heq
    rw [hs] at hf
    exact absurd hf (by decide)

/-- Permutation invariance of `PairwiseNonEquiv`. -/
theorem PairwiseNonEquiv.perm {Ctx Key UInt : Type*} {K : KeyInterface Ctx Key UInt}
    {ctx : Ctx} {l₁ l₂ : List Key}
    (hp : l₁.Perm l₂) (h : PairwiseNonEquiv K ctx l₁) : PairwiseNonEquiv K ctx l₂ := by
  unfold PairwiseNonEquiv at h ⊢
  refine (List.Perm.pairwise_iff ?_ hp).mp h
  intro a b hab
  cases hba : K.equiv (ctx, b) (ctx, a) with
  | false => rfl
  | true =>
    have h1 := K.equiv_symm hba
    rw [hab] at h1
    exact absurd h1 (by decide)

/-! ### Section 3.2: The Map Interface (`fig:map-module-type`, `main.tex:792-814`) -/

/-- The `map` module type (`fig:map-module-type`, `main.tex:794-807`), parameterized by the
refined context and key types `Ctx` and `Key`, and carrying a size-indexed map family `Map n V`. -/
structure MapInterface.{u, v, w, r} (Ctx : Type u) (Key : Type v) where
  /-- Size-indexed map type `map [n] 'v` (`main.tex:797`). -/
  Map : ℕ → Type w → Type r
  /-- Construct a map from an arbitrary key-value list, deduplicating equivalent keys
  (`main.tex:799-800`). -/
  fromArray : {V : Type w} → Ctx → List (Key × V) → Σ n : ℕ, Map n V
  /-- Construct a map from a key-value list with pairwise non-equivalent keys
  (`main.tex:802-803`). -/
  fromArrayNodup : {V : Type w} → Ctx → (kvs : List (Key × V)) → Map kvs.length V
  /-- Look up a key under a caller-supplied context (`main.tex:805-806`). -/
  lookup : {n : ℕ} → {V : Type w} → Ctx → Key → Map n V → Option V

/-! ### Section 3.3.1: Array Slices as Keys (`fig:slice-module`, `main.tex:887-941`) -/

/-- An array slice `slice a = {i, n}` (`fig:slice-module`, `main.tex:922`) with phantom element
type `α`, offset `offset`, and length `len`. -/
@[ext]
structure Slice (α : Type*) where
  /-- Starting index `i` into the context array. -/
  offset : ℕ
  /-- Number of elements `n` in the slice. -/
  len : ℕ

/-- Decompose a slice into `(i, n)` (`unmk` at `main.tex:924`). -/
def Slice.unmk {α : Type*} (s : Slice α) : ℕ × ℕ :=
  (s.offset, s.len)

/-- Extract the subarray `xs[i : i + n]` represented by slice `s` (`get` at `main.tex:925`). -/
def Slice.get {α : Type*} (s : Slice α) (xs : List α) : List α :=
  (xs.drop s.offset).take s.len

/-- Equation lemma for `Slice.get`. -/
theorem Slice.get_eq {α : Type*} (s : Slice α) (xs : List α) :
    s.get xs = (xs.drop s.offset).take s.len := by rfl

/-- `Slice.unmk` recovers `(offset, len)`. -/
theorem Slice.unmk_mk {α : Type*} (i n : ℕ) : (Slice.mk (α := α) i n).unmk = (i, n) := by rfl

/-- Lexicographic total preorder on lists induced by a Boolean element preorder `leE`. -/
def listLexLe {α : Type*} (leE : α → α → Bool) : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if leE a b then
      if leE b a then listLexLe leE as bs else true
    else
      false

private theorem listLexLe_refl {α : Type*} {leE : α → α → Bool}
    (hrefl : ∀ a, leE a a = true) : ∀ xs : List α, listLexLe leE xs xs = true
  | [] => rfl
  | a :: as => by
    simp [listLexLe, hrefl a, listLexLe_refl hrefl as]

private theorem listLexLe_trans {α : Type*} {leE : α → α → Bool}
    (htrans : ∀ a b c, leE a b = true → leE b c = true → leE a c = true) :
    ∀ xs ys zs : List α,
      listLexLe leE xs ys = true → listLexLe leE ys zs = true → listLexLe leE xs zs = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, hxy, _ => by simp [listLexLe] at hxy
  | _ :: _, _ :: _, [], _, hyz => by simp [listLexLe] at hyz
  | a :: as, b :: bs, c :: cs, hxy, hyz => by
    unfold listLexLe at hxy hyz ⊢
    cases hab : leE a b with
    | false => simp [hab] at hxy
    | true =>
      cases hbc : leE b c with
      | false => simp [hbc] at hyz
      | true =>
        simp only [hab, ite_true] at hxy
        simp only [hbc, ite_true] at hyz
        have hac : leE a c = true := htrans a b c hab hbc
        simp only [hac, ite_true]
        cases hca : leE c a with
        | false => rfl
        | true =>
          have hba : leE b a = true := htrans b c a hbc hca
          have hcb : leE c b = true := htrans c a b hca hab
          simp only [hba, ite_true] at hxy
          simp only [hcb, ite_true] at hyz
          exact listLexLe_trans htrans as bs cs hxy hyz

private theorem listLexLe_total {α : Type*} {leE : α → α → Bool}
    (htotal : ∀ a b, leE a b = true ∨ leE b a = true) :
    ∀ xs ys : List α, listLexLe leE xs ys = true ∨ listLexLe leE ys xs = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | a :: as, b :: bs => by
    unfold listLexLe
    rcases htotal a b with hab | hba
    · simp only [hab, ite_true]
      cases hba' : leE b a with
      | false => exact Or.inl rfl
      | true =>
        simp only [ite_true]
        exact listLexLe_total htotal as bs
    · cases hab' : leE a b with
      | false => simp [hba]
      | true =>
        simp only [hba, ite_true]
        exact listLexLe_total htotal as bs

private theorem listLexLe_equiv_iff_forall₂ {α : Type*} {leE : α → α → Bool} :
    ∀ xs ys : List α,
      (listLexLe leE xs ys = true ∧ listLexLe leE ys xs = true) ↔
        List.Forall₂ (fun a b ↦ leE a b = true ∧ leE b a = true) xs ys
  | [], [] => by simp [listLexLe]
  | [], _ :: _ => by simp [listLexLe]
  | _ :: _, [] => by simp [listLexLe]
  | a :: as, b :: bs => by
    unfold listLexLe
    constructor
    · rintro ⟨h1, h2⟩
      cases hab : leE a b with
      | false => simp [hab] at h1
      | true =>
        cases hba : leE b a with
        | false => simp [hba] at h2
        | true =>
          simp only [hab, hba, ite_true] at h1 h2
          exact List.Forall₂.cons ⟨hab, hba⟩ ((listLexLe_equiv_iff_forall₂ as bs).mp ⟨h1, h2⟩)
    · intro h
      cases h with
      | cons hab hrest =>
        have hr := (listLexLe_equiv_iff_forall₂ as bs).mpr hrest
        simp [hab.1, hab.2, hr.1, hr.2]

/-- Parameterized module `mk_slice_key` (`fig:slice-module`, `main.tex:928-934`): lifts a
unit-context `UInt64`-hashing element key interface `E` to slices `Slice α` with context `List α`,
lexicographic comparison, and polynomial rolling hash over element hashes. -/
def mkSliceKey {α : Type*} (E : KeyInterface Unit α UInt64) :
    KeyInterface (List α) (Slice α) UInt64 where
  toNat := UInt64.toNat
  m := E.m + 1
  hash := fun ctx cs s ↦
    let elemHashes := (s.get ctx).map fun e ↦ E.hash () (fun j ↦ cs j.succ) e
    elemHashes.foldl (fun acc h ↦ acc * cs 0 + h + 1) (cs 0)
  le := fun p q ↦ listLexLe (fun a b ↦ E.le ((), a) ((), b)) (p.2.get p.1) (q.2.get q.1)

/-- Characterization of logical equivalence under `mkSliceKey`: two slices `(ctx₁, s₁)` and
`(ctx₂, s₂)` are equivalent iff their extracted element sequences are pointwise `E.equiv`. -/
theorem mkSliceKey_equiv_iff {α : Type*} (E : KeyInterface Unit α UInt64)
    (p q : List α × Slice α) :
    (mkSliceKey E).equiv p q = true ↔
      List.Forall₂ (fun a b ↦ E.equiv ((), a) ((), b) = true) (p.2.get p.1) (q.2.get q.1) := by
  rw [KeyInterface.equiv_eq_true_iff]
  change (listLexLe (fun a b ↦ E.le ((), a) ((), b)) (p.2.get p.1) (q.2.get q.1) = true ∧
      listLexLe (fun a b ↦ E.le ((), a) ((), b)) (q.2.get q.1) (p.2.get p.1) = true) ↔ _
  rw [listLexLe_equiv_iff_forall₂]
  simp [KeyInterface.equiv_eq_true_iff]

/-- Validity preservation of `mkSliceKey`: if `E` is a valid unit-context key interface, then
`mkSliceKey E` is a valid slice key interface whose hash agrees across distinct offsets and
contexts whenever the extracted sequences are elementwise equivalent (`main.tex:734-737`). -/
theorem mkSliceKey_isValid {α : Type*} {E : KeyInterface Unit α UInt64} (hE : E.IsValid) :
    (mkSliceKey E).IsValid where
  le_refl p := listLexLe_refl (fun a ↦ hE.le_refl ((), a)) (p.2.get p.1)
  le_trans p q r := listLexLe_trans
    (fun a b c hab hbc ↦ hE.le_trans ((), a) ((), b) ((), c) hab hbc)
    (p.2.get p.1) (q.2.get q.1) (r.2.get r.1)
  le_total p q := listLexLe_total (fun a b ↦ hE.le_total ((), a) ((), b))
    (p.2.get p.1) (q.2.get q.1)
  hash_congr cs p q hpq := by
    have hf2 := (mkSliceKey_equiv_iff E p q).mp hpq
    have hmap_gen : ∀ xs ys : List α,
        List.Forall₂ (fun a b ↦ E.equiv ((), a) ((), b) = true) xs ys →
        xs.map (fun e ↦ E.hash () (fun j ↦ cs j.succ) e) =
          ys.map (fun e ↦ E.hash () (fun j ↦ cs j.succ) e) := by
      intro xs ys h
      induction h with
      | nil => rfl
      | cons hab _ ih =>
        simp only [List.map_cons, ih]
        congr 1
        exact hE.hash_congr (fun j ↦ cs j.succ) ((), _) ((), _) hab
    have hmap := hmap_gen _ _ hf2
    change ((p.2.get p.1).map (fun e ↦ E.hash () (fun j ↦ cs j.succ) e)).foldl _ _ =
      ((q.2.get q.1).map (fun e ↦ E.hash () (fun j ↦ cs j.succ) e)).foldl _ _
    rw [hmap]

/-! ### Sorting & Deduplication Helpers for Map Construction -/

/-- Merge-sort a key-value list by key under context `ctx` (`main.tex:952, 959-960`). -/
def sortKVs {Ctx Key UInt V : Type*} (K : KeyInterface Ctx Key UInt) (ctx : Ctx)
    (kvs : List (Key × V)) : List (Key × V) :=
  kvs.mergeSort fun a b ↦ K.le (ctx, a.1) (ctx, b.1)

/-- Deduplicate adjacent `K.equiv`-equivalent keys in a sorted key-value list, retaining the
first entry of each equivalence class (`main.tex:786-787, 952`). -/
def dedupSortedKVs {Ctx Key UInt V : Type*} (K : KeyInterface Ctx Key UInt) (ctx : Ctx) :
    List (Key × V) → List (Key × V)
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if K.equiv (ctx, x.1) (ctx, y.1) then
      dedupSortedKVs K ctx (x :: rest)
    else
      x :: dedupSortedKVs K ctx (y :: rest)

private theorem sortKVs_perm {Ctx Key UInt V : Type*} (K : KeyInterface Ctx Key UInt) (ctx : Ctx)
    (kvs : List (Key × V)) : (sortKVs K ctx kvs).Perm kvs :=
  List.mergeSort_perm kvs _

private theorem sortKVs_length {Ctx Key UInt V : Type*} (K : KeyInterface Ctx Key UInt)
    (ctx : Ctx) (kvs : List (Key × V)) : (sortKVs K ctx kvs).length = kvs.length :=
  (sortKVs_perm K ctx kvs).length_eq

private theorem sortKVs_pairwise {Ctx Key UInt V : Type*} {K : KeyInterface Ctx Key UInt}
    (hK : K.IsValid) (ctx : Ctx) (kvs : List (Key × V)) :
    (sortKVs K ctx kvs).Pairwise fun a b ↦ K.le (ctx, a.1) (ctx, b.1) = true := by
  exact List.pairwise_mergeSort
    (le := fun a b : Key × V ↦ K.le (ctx, a.1) (ctx, b.1))
    (fun a b c hab hbc ↦ hK.le_trans (ctx, a.1) (ctx, b.1) (ctx, c.1) hab hbc)
    (fun a b ↦ by simpa using hK.le_total (ctx, a.1) (ctx, b.1))
    kvs

private theorem dedupSortedKVs_sublist {Ctx Key UInt V : Type*} (K : KeyInterface Ctx Key UInt)
    (ctx : Ctx) : ∀ l : List (Key × V), (dedupSortedKVs K ctx l).Sublist l
  | [] => by simp [dedupSortedKVs]
  | [x] => by simp [dedupSortedKVs]
  | x :: y :: rest => by
    unfold dedupSortedKVs
    split
    · have ih := dedupSortedKVs_sublist K ctx (x :: rest)
      exact ih.trans (List.Sublist.cons_cons x (List.Sublist.cons y (List.Sublist.refl rest)))
    · exact List.Sublist.cons_cons x (dedupSortedKVs_sublist K ctx (y :: rest))

private theorem dedupSortedKVs_pairwise_le {Ctx Key UInt V : Type*} {K : KeyInterface Ctx Key UInt}
    (ctx : Ctx) {l : List (Key × V)}
    (hl : l.Pairwise fun a b ↦ K.le (ctx, a.1) (ctx, b.1) = true) :
    (dedupSortedKVs K ctx l).Pairwise fun a b ↦ K.le (ctx, a.1) (ctx, b.1) = true :=
  hl.sublist (dedupSortedKVs_sublist K ctx l)

private theorem dedupSortedKVs_pairwiseNonEquiv {Ctx Key UInt V : Type*}
    {K : KeyInterface Ctx Key UInt} (hK : K.IsValid) (ctx : Ctx) :
    ∀ l : List (Key × V),
      l.Pairwise (fun a b ↦ K.le (ctx, a.1) (ctx, b.1) = true) →
      PairwiseNonEquiv K ctx ((dedupSortedKVs K ctx l).map Prod.fst)
  | [], _ => by simp [dedupSortedKVs, PairwiseNonEquiv]
  | [x], _ => by simp [dedupSortedKVs, PairwiseNonEquiv]
  | x :: y :: rest, hl => by
    unfold dedupSortedKVs
    have hxy : K.le (ctx, x.1) (ctx, y.1) = true := (List.pairwise_cons.mp hl).1 y (by simp)
    have hrest_x : ∀ z ∈ rest, K.le (ctx, x.1) (ctx, z.1) = true :=
      fun z hz ↦ (List.pairwise_cons.mp hl).1 z (List.mem_cons_of_mem y hz)
    have hyr : (y :: rest).Pairwise fun a b ↦ K.le (ctx, a.1) (ctx, b.1) = true :=
      (List.pairwise_cons.mp hl).2
    have hxr : (x :: rest).Pairwise fun a b ↦ K.le (ctx, a.1) (ctx, b.1) = true :=
      List.pairwise_cons.mpr ⟨hrest_x, (List.pairwise_cons.mp hyr).2⟩
    cases heq : K.equiv (ctx, x.1) (ctx, y.1) with
    | true =>
      simp only [ite_true]
      exact dedupSortedKVs_pairwiseNonEquiv hK ctx (x :: rest) hxr
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.map_cons]
      unfold PairwiseNonEquiv
      rw [List.pairwise_cons]
      refine ⟨?_, dedupSortedKVs_pairwiseNonEquiv hK ctx (y :: rest) hyr⟩
      intro k hk
      rw [List.mem_map] at hk
      obtain ⟨z, hz, rfl⟩ := hk
      have hz_in : z ∈ y :: rest := (dedupSortedKVs_sublist K ctx (y :: rest)).subset hz
      have hyz : K.le (ctx, y.1) (ctx, z.1) = true := by
        rcases List.mem_cons.mp hz_in with rfl | hzr
        · exact hK.le_refl _
        · exact (List.pairwise_cons.mp hyr).1 z hzr
      cases hxz : K.equiv (ctx, x.1) (ctx, z.1) with
      | false => rfl
      | true =>
        have hzx : K.le (ctx, z.1) (ctx, x.1) = true :=
          ((KeyInterface.equiv_eq_true_iff K _ _).mp hxz).2
        have hyx : K.le (ctx, y.1) (ctx, x.1) = true :=
          hK.le_trans (ctx, y.1) (ctx, z.1) (ctx, x.1) hyz hzx
        have hxy_eq : K.equiv (ctx, x.1) (ctx, y.1) = true :=
          (KeyInterface.equiv_eq_true_iff K _ _).mpr ⟨hxy, hyx⟩
        rw [heq] at hxy_eq
        exact absurd hxy_eq Bool.false_ne_true

private theorem dedupSortedKVs_exists_equiv {Ctx Key UInt V : Type*}
    {K : KeyInterface Ctx Key UInt} (hK : K.IsValid) (ctx : Ctx) (qctx : Ctx) (needle : Key) :
    ∀ l : List (Key × V),
      (∃ p ∈ dedupSortedKVs K ctx l, K.equiv (ctx, p.1) (qctx, needle) = true) ↔
        (∃ p ∈ l, K.equiv (ctx, p.1) (qctx, needle) = true)
  | [] => by simp [dedupSortedKVs]
  | [x] => by simp [dedupSortedKVs]
  | x :: y :: rest => by
    unfold dedupSortedKVs
    cases heq : K.equiv (ctx, x.1) (ctx, y.1) with
    | true =>
      simp only [ite_true]
      rw [dedupSortedKVs_exists_equiv hK ctx qctx needle (x :: rest)]
      constructor
      · rintro ⟨p, hp, hpe⟩
        rcases List.mem_cons.mp hp with rfl | hpr
        · exact ⟨p, by simp, hpe⟩
        · exact ⟨p, List.mem_cons_of_mem x (List.mem_cons_of_mem y hpr), hpe⟩
      · rintro ⟨p, hp, hpe⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨p, by simp, hpe⟩
        · rcases List.mem_cons.mp hp' with rfl | hpr
          · exact ⟨x, by simp, hK.equiv_trans heq hpe⟩
          · exact ⟨p, List.mem_cons_of_mem x hpr, hpe⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      constructor
      · rintro ⟨p, hp, hpe⟩
        rcases List.mem_cons.mp hp with rfl | hpd
        · exact ⟨p, by simp, hpe⟩
        · obtain ⟨q, hq, hqe⟩ :=
            (dedupSortedKVs_exists_equiv hK ctx qctx needle (y :: rest)).mp ⟨p, hpd, hpe⟩
          exact ⟨q, List.mem_cons_of_mem x hq, hqe⟩
      · rintro ⟨p, hp, hpe⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨p, by simp, hpe⟩
        · obtain ⟨q, hq, hqe⟩ :=
            (dedupSortedKVs_exists_equiv hK ctx qctx needle (y :: rest)).mpr ⟨p, hp', hpe⟩
          exact ⟨q, List.mem_cons_of_mem x hq, hqe⟩

/-! ### Section 3.4: Sorted-Array Binary Search Map (`fig:mkarraymap`, `main.tex:943-1023`) -/

/-- Sorted-array map representation (`fig:mkarraymap`, `main.tex:997-1001`). -/
structure ArrayMap (Ctx : Type*) (Key : Type*) (n : ℕ) (V : Type*) where
  /-- Context `ctx` shared by all stored keys (`main.tex:753-755`). -/
  ctx : Ctx
  /-- Sorted array of `n` stored keys. -/
  keys : List Key
  /-- Parallel array of `n` associated values. -/
  vals : List V
  /-- Length invariant for `keys`. -/
  keys_length : keys.length = n
  /-- Length invariant for `vals`. -/
  vals_length : vals.length = n

/-- Binary-search predicate on `m.keys` for `Cslib.Algorithms.Lean.lowerBound`:
holds at index `i` iff `(m.ctx, m.keys[i]) < (qctx, needle)` strictly (equivalently
`¬ ((qctx, needle) ≤ (m.ctx, m.keys[i]))`). -/
def arrayMapProbe {Ctx Key UInt V : Type*} {n : ℕ} (K : KeyInterface Ctx Key UInt)
    (qctx : Ctx) (needle : Key) (m : ArrayMap Ctx Key n V) (i : ℕ) : Bool :=
  if h : i < m.keys.length then !(K.le (qctx, needle) (m.ctx, m.keys[i])) else false

/-- Binary-search index lookup (`lookup_index` in `fig:mkarraymap`, `main.tex:1003-1008`)
implemented via `Cslib.Algorithms.Lean.lowerBound`. Returns `some idx` when `m.keys[idx]` is
`K.equiv` to `(qctx, needle)` and `none` otherwise. -/
def arrayMapLookupIndex {Ctx Key UInt V : Type*} {n : ℕ} (K : KeyInterface Ctx Key UInt)
    (qctx : Ctx) (needle : Key) (m : ArrayMap Ctx Key n V) : Option (Fin m.keys.length) :=
  let idx := lowerBound (arrayMapProbe K qctx needle m) 0 m.keys.length
  if h : idx < m.keys.length then
    if K.equiv (m.ctx, m.keys[idx]) (qctx, needle) then some ⟨idx, h⟩ else none
  else
    none

/-- Cross-context lookup in an `ArrayMap` (`lookup` in `fig:mkarraymap`, `main.tex:1010-1014`). -/
def arrayMapLookup {Ctx Key UInt V : Type*} {n : ℕ} (K : KeyInterface Ctx Key UInt)
    (qctx : Ctx) (needle : Key) (m : ArrayMap Ctx Key n V) : Option V :=
  match arrayMapLookupIndex K qctx needle m with
  | none => none
  | some i =>
    some (m.vals[i.1]'(by
      have h1 := m.keys_length; have h2 := m.vals_length; have h3 := i.2; omega))

/-- Construct an `ArrayMap` from a duplicate-free key-value list by merge-sorting keys under
`mctx` (`main.tex:952, 959-960`). -/
def arrayMapFromArrayNodup {Ctx Key UInt V : Type*} (K : KeyInterface Ctx Key UInt)
    (mctx : Ctx) (kvs : List (Key × V)) : ArrayMap Ctx Key kvs.length V :=
  let sorted := sortKVs K mctx kvs
  { ctx := mctx
    keys := sorted.map Prod.fst
    vals := sorted.map Prod.snd
    keys_length := by simp [sorted, sortKVs_length]
    vals_length := by simp [sorted, sortKVs_length] }

/-- Construct an `ArrayMap` from an arbitrary key-value list by sorting and deduplicating
equivalent keys under `mctx` (`main.tex:786-787, 952`). -/
def arrayMapFromArray {Ctx Key UInt V : Type*} (K : KeyInterface Ctx Key UInt)
    (mctx : Ctx) (kvs : List (Key × V)) : Σ n : ℕ, ArrayMap Ctx Key n V :=
  let dedup := dedupSortedKVs K mctx (sortKVs K mctx kvs)
  ⟨dedup.length,
    { ctx := mctx
      keys := dedup.map Prod.fst
      vals := dedup.map Prod.snd
      keys_length := by simp
      vals_length := by simp }⟩

/-- The `mk_arraymap` parameterized module (`fig:mkarraymap`, `main.tex:991-1017`). -/
def mkArrayMap.{u, v, w, u'} {Ctx : Type u} {Key : Type v} {UInt : Type u'}
    (K : KeyInterface Ctx Key UInt) : MapInterface.{u, v, w, max u v w} Ctx Key where
  Map := ArrayMap Ctx Key
  fromArray := fun ctx kvs ↦ arrayMapFromArray K ctx kvs
  fromArrayNodup := fun ctx kvs ↦ arrayMapFromArrayNodup K ctx kvs
  lookup := fun ctx k m ↦ arrayMapLookup K ctx k m

/-- Exact correctness of `arrayMapLookupIndex` on any sorted, pairwise non-equivalent
`ArrayMap`. -/
theorem arrayMapLookupIndex_spec {Ctx Key UInt V : Type*} {n : ℕ}
    {K : KeyInterface Ctx Key UInt} (hK : K.IsValid) {m : ArrayMap Ctx Key n V}
    (hsorted : m.keys.Pairwise fun a b ↦ K.le (m.ctx, a) (m.ctx, b) = true)
    (hnd : PairwiseNonEquiv K m.ctx m.keys)
    (qctx : Ctx) (needle : Key) :
    (∀ i, arrayMapLookupIndex K qctx needle m = some i ↔
      K.equiv (m.ctx, m.keys[i.1]) (qctx, needle) = true) ∧
    (arrayMapLookupIndex K qctx needle m = none ↔
      ∀ (j : ℕ) (hj : j < m.keys.length), K.equiv (m.ctx, m.keys[j]) (qctx, needle) = false) := by
  have hmono : ∀ a b, 0 ≤ a → a ≤ b → b < m.keys.length →
      arrayMapProbe K qctx needle m b = true → arrayMapProbe K qctx needle m a = true := by
    intro a b _ hab hb htb
    have ha : a < m.keys.length := lt_of_le_of_lt hab hb
    unfold arrayMapProbe at htb ⊢
    simp only [hb, ↓reduceDIte] at htb
    simp only [ha, ↓reduceDIte]
    have hnotb : K.le (qctx, needle) (m.ctx, m.keys[b]) = false := by
      simpa [Bool.not_eq_true'] using htb
    have hle_ab : K.le (m.ctx, m.keys[a]) (m.ctx, m.keys[b]) = true := by
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact hK.le_refl _
      · exact (List.pairwise_iff_getElem.mp hsorted) a b ha hb hlt
    cases hqa : K.le (qctx, needle) (m.ctx, m.keys[a]) with
    | false => rfl
    | true =>
      have hqb := hK.le_trans (qctx, needle) (m.ctx, m.keys[a]) (m.ctx, m.keys[b]) hqa hle_ab
      rw [hnotb] at hqb
      exact absurd hqb Bool.false_ne_true
  obtain ⟨_, hhi, hlt_true, hge_false⟩ :=
    lowerBound_spec (arrayMapProbe K qctx needle m) hmono
  set idx := lowerBound (arrayMapProbe K qctx needle m) 0 m.keys.length
  have hsome_iff : ∀ i : Fin m.keys.length,
      arrayMapLookupIndex K qctx needle m = some i ↔
        K.equiv (m.ctx, m.keys[i.1]) (qctx, needle) = true := by
    intro i
    unfold arrayMapLookupIndex
    dsimp only
    constructor
    · intro hs
      split_ifs at hs with hlt heq
      simp only [Option.some.injEq] at hs
      subst hs
      exact heq
    · intro hi_eq
      have hle_qi : K.le (qctx, needle) (m.ctx, m.keys[i.1]) = true :=
        ((KeyInterface.equiv_eq_true_iff K _ _).mp hi_eq).2
      have hidx_le_i : idx ≤ i.1 := by
        by_contra hgt
        push Not at hgt
        have hti := hlt_true i.1 (Nat.zero_le _) hgt
        unfold arrayMapProbe at hti
        simp only [i.2, ↓reduceDIte, hle_qi] at hti
        exact absurd hti (by simp)
      have hidx_lt : idx < m.keys.length := lt_of_le_of_lt hidx_le_i i.2
      have hle_idx_i : K.le (m.ctx, m.keys[idx]) (m.ctx, m.keys[i.1]) = true := by
        rcases Nat.eq_or_lt_of_le hidx_le_i with heq | hlt
        · simp [heq, hK.le_refl]
        · exact (List.pairwise_iff_getElem.mp hsorted) idx i.1 hidx_lt i.2 hlt
      have hle_idx_q : K.le (m.ctx, m.keys[idx]) (qctx, needle) = true :=
        hK.le_trans _ _ _ hle_idx_i ((KeyInterface.equiv_eq_true_iff K _ _).mp hi_eq).1
      have hti_false := hge_false idx (le_refl _) hidx_lt
      unfold arrayMapProbe at hti_false
      simp only [hidx_lt, ↓reduceDIte] at hti_false
      have hle_q_idx : K.le (qctx, needle) (m.ctx, m.keys[idx]) = true := by
        simpa [Bool.not_eq_false'] using hti_false
      have hidx_eq : K.equiv (m.ctx, m.keys[idx]) (qctx, needle) = true :=
        (KeyInterface.equiv_eq_true_iff K _ _).mpr ⟨hle_idx_q, hle_q_idx⟩
      have hsame_idx : idx = i.1 :=
        hnd.eq_of_equiv_getElem hidx_lt i.2 (hK.equiv_trans hidx_eq (K.equiv_symm hi_eq))
      split_ifs with hlt'
      · congr 1
        exact Fin.ext hsame_idx
      · exact absurd hidx_lt hlt'
  refine ⟨hsome_iff, ?_⟩
  constructor
  · intro hnone j hj
    cases heq : K.equiv (m.ctx, m.keys[j]) (qctx, needle) with
    | false => rfl
    | true =>
      have hs := (hsome_iff ⟨j, hj⟩).mpr heq
      rw [hnone] at hs
      exact absurd hs (by simp)
  · intro hall
    cases hres : arrayMapLookupIndex K qctx needle m with
    | none => rfl
    | some i =>
      have hi := (hsome_iff i).mp hres
      have hf := hall i.1 i.2
      rw [hi] at hf
      exact absurd hf (by decide)

/-- **Cross-context lookup correctness for `mk_arraymap` (`from_array_nodup`)**:
for any valid `KeyInterface`, pairwise non-equivalent `kvs` under `mctx`, and arbitrary query
context `qctx` and needle `needle`, `arrayMapLookup` returns `some v` iff some `(k', v) ∈ kvs`
satisfies `(mctx, k') ≡ (qctx, needle)`. -/
theorem arrayMapLookup_fromArrayNodup_eq_some_iff {Ctx Key UInt V : Type*}
    {K : KeyInterface Ctx Key UInt} (hK : K.IsValid)
    {mctx : Ctx} {kvs : List (Key × V)} (hnd : PairwiseNonEquiv K mctx (kvs.map Prod.fst))
    (qctx : Ctx) (needle : Key) (v : V) :
    arrayMapLookup K qctx needle (arrayMapFromArrayNodup K mctx kvs) = some v ↔
      ∃ k', (k', v) ∈ kvs ∧ K.equiv (mctx, k') (qctx, needle) = true := by
  set m := arrayMapFromArrayNodup K mctx kvs
  have hperm : (sortKVs K mctx kvs).Perm kvs := sortKVs_perm K mctx kvs
  have hsorted_kv : (sortKVs K mctx kvs).Pairwise fun a b ↦ K.le (mctx, a.1) (mctx, b.1) = true :=
    sortKVs_pairwise hK mctx kvs
  have hsorted : m.keys.Pairwise fun a b ↦ K.le (m.ctx, a) (m.ctx, b) = true := by
    simpa [m, arrayMapFromArrayNodup, List.pairwise_map] using hsorted_kv
  have hnd_m : PairwiseNonEquiv K m.ctx m.keys :=
    hnd.perm (hperm.symm.map Prod.fst)
  obtain ⟨hsome, _⟩ := arrayMapLookupIndex_spec hK hsorted hnd_m qctx needle
  unfold arrayMapLookup
  constructor
  · intro hlook
    cases hres : arrayMapLookupIndex K qctx needle m with
    | none => simp [hres] at hlook
    | some i =>
      simp only [hres, Option.some.injEq] at hlook
      have hi_eq := (hsome i).mp hres
      have hi_lt : i.1 < (sortKVs K mctx kvs).length := by
        simpa [m, arrayMapFromArrayNodup] using i.2
      have hmem_sort : (sortKVs K mctx kvs)[i.1]'hi_lt ∈ sortKVs K mctx kvs :=
        List.getElem_mem hi_lt
      have hpair : ((sortKVs K mctx kvs)[i.1]'hi_lt).2 = v := by
        simpa [m, arrayMapFromArrayNodup] using hlook
      refine ⟨((sortKVs K mctx kvs)[i.1]'hi_lt).1, ?_, ?_⟩
      · have hpair_eq : (((sortKVs K mctx kvs)[i.1]'hi_lt).1, v) =
            (sortKVs K mctx kvs)[i.1]'hi_lt := by
          ext <;> simp [hpair]
        rw [hpair_eq]
        exact hperm.subset hmem_sort
      · simpa [m, arrayMapFromArrayNodup] using hi_eq
  · rintro ⟨k', hmem, heq⟩
    have hmem_sort : (k', v) ∈ sortKVs K mctx kvs := hperm.symm.subset hmem
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem_sort
    have hj_keys : j < m.keys.length := by simpa [m, arrayMapFromArrayNodup] using hj
    have hkey_j : m.keys[j]'hj_keys = k' := by
      simp [m, arrayMapFromArrayNodup, hj_eq]
    have hval_j :
        m.vals[j]'(by have h1 := m.keys_length; have h2 := m.vals_length; omega) = v := by
      simp [m, arrayMapFromArrayNodup, hj_eq]
    have hres : arrayMapLookupIndex K qctx needle m = some ⟨j, hj_keys⟩ := by
      refine (hsome ⟨j, hj_keys⟩).mpr ?_
      change K.equiv (mctx, m.keys[j]'hj_keys) (qctx, needle) = true
      rw [hkey_j]
      exact heq
    simp [hres, hval_j]

/-- **Cross-context non-membership correctness for `mk_arraymap` (`from_array_nodup`)**. -/
theorem arrayMapLookup_fromArrayNodup_eq_none_iff {Ctx Key UInt V : Type*}
    {K : KeyInterface Ctx Key UInt} (hK : K.IsValid)
    {mctx : Ctx} {kvs : List (Key × V)} (hnd : PairwiseNonEquiv K mctx (kvs.map Prod.fst))
    (qctx : Ctx) (needle : Key) :
    arrayMapLookup K qctx needle (arrayMapFromArrayNodup K mctx kvs) = none ↔
      ∀ p ∈ kvs, K.equiv (mctx, p.1) (qctx, needle) = false := by
  constructor
  · intro hnone p hp
    cases heq : K.equiv (mctx, p.1) (qctx, needle) with
    | false => rfl
    | true =>
      have hs := (arrayMapLookup_fromArrayNodup_eq_some_iff hK hnd qctx needle p.2).mpr
        ⟨p.1, hp, heq⟩
      rw [hnone] at hs
      exact absurd hs (by simp)
  · intro hall
    cases hres : arrayMapLookup K qctx needle (arrayMapFromArrayNodup K mctx kvs) with
    | none => rfl
    | some v =>
      obtain ⟨k', hmem, heq⟩ :=
        (arrayMapLookup_fromArrayNodup_eq_some_iff hK hnd qctx needle v).mp hres
      have hf := hall (k', v) hmem
      rw [heq] at hf
      exact absurd hf (by decide)

/-- **Cross-context correctness for `mk_arraymap` (`from_array` with deduplication)**:
looking up `(qctx, needle)` succeeds iff `kvs` contains some entry with a logically equivalent
key, and any returned value comes from such an entry in `kvs`. -/
theorem arrayMapLookup_fromArray_spec {Ctx Key UInt V : Type*}
    {K : KeyInterface Ctx Key UInt} (hK : K.IsValid)
    (mctx : Ctx) (kvs : List (Key × V)) (qctx : Ctx) (needle : Key) :
    ((arrayMapLookup K qctx needle (arrayMapFromArray K mctx kvs).2).isSome ↔
      ∃ p ∈ kvs, K.equiv (mctx, p.1) (qctx, needle) = true) ∧
    (∀ v, arrayMapLookup K qctx needle (arrayMapFromArray K mctx kvs).2 = some v →
      ∃ k', (k', v) ∈ kvs ∧ K.equiv (mctx, k') (qctx, needle) = true) := by
  set sorted := sortKVs K mctx kvs
  set dedup := dedupSortedKVs K mctx sorted
  set m := (arrayMapFromArray K mctx kvs).2
  have hsorted_s : sorted.Pairwise fun a b ↦ K.le (mctx, a.1) (mctx, b.1) = true :=
    sortKVs_pairwise hK mctx kvs
  have hsorted_d : dedup.Pairwise fun a b ↦ K.le (mctx, a.1) (mctx, b.1) = true :=
    dedupSortedKVs_pairwise_le mctx hsorted_s
  have hnd_d : PairwiseNonEquiv K mctx (dedup.map Prod.fst) :=
    dedupSortedKVs_pairwiseNonEquiv hK mctx sorted hsorted_s
  have hsorted_m : m.keys.Pairwise fun a b ↦ K.le (m.ctx, a) (m.ctx, b) = true := by
    simpa [m, arrayMapFromArray, dedup, sorted, List.pairwise_map] using hsorted_d
  have hnd_m : PairwiseNonEquiv K m.ctx m.keys := by
    simpa [m, arrayMapFromArray, dedup, sorted] using hnd_d
  obtain ⟨hsome, hnone⟩ := arrayMapLookupIndex_spec hK hsorted_m hnd_m qctx needle
  have hsub : dedup.Sublist sorted := dedupSortedKVs_sublist K mctx sorted
  have hperm : sorted.Perm kvs := sortKVs_perm K mctx kvs
  have hex_dedup : (∃ p ∈ dedup, K.equiv (mctx, p.1) (qctx, needle) = true) ↔
      (∃ p ∈ kvs, K.equiv (mctx, p.1) (qctx, needle) = true) := by
    rw [dedupSortedKVs_exists_equiv hK mctx qctx needle sorted]
    exact ⟨fun ⟨p, hp, he⟩ ↦ ⟨p, hperm.subset hp, he⟩,
      fun ⟨p, hp, he⟩ ↦ ⟨p, hperm.symm.subset hp, he⟩⟩
  constructor
  · rw [← hex_dedup]
    unfold arrayMapLookup
    constructor
    · intro his
      cases hres : arrayMapLookupIndex K qctx needle m with
      | none => simp [hres] at his
      | some i =>
        have hi := (hsome i).mp hres
        have hi_lt : i.1 < dedup.length := by simpa [m, arrayMapFromArray, dedup, sorted] using i.2
        refine ⟨dedup[i.1]'hi_lt, List.getElem_mem hi_lt, ?_⟩
        simpa [m, arrayMapFromArray, dedup, sorted] using hi
    · rintro ⟨p, hp, heq⟩
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hp
      have hj_k : j < m.keys.length := by simpa [m, arrayMapFromArray, dedup, sorted] using hj
      have hres : arrayMapLookupIndex K qctx needle m = some ⟨j, hj_k⟩ :=
        (hsome ⟨j, hj_k⟩).mpr (by simpa [m, arrayMapFromArray, dedup, sorted, hj_eq] using heq)
      simp [hres]
  · intro v hlook
    unfold arrayMapLookup at hlook
    cases hres : arrayMapLookupIndex K qctx needle m with
    | none => simp [hres] at hlook
    | some i =>
      simp only [hres, Option.some.injEq] at hlook
      have hi := (hsome i).mp hres
      have hi_lt : i.1 < dedup.length := by simpa [m, arrayMapFromArray, dedup, sorted] using i.2
      have hval : (dedup[i.1]'hi_lt).2 = v := by
        simpa [m, arrayMapFromArray, dedup, sorted] using hlook
      have hmem_kvs : dedup[i.1]'hi_lt ∈ kvs := hperm.subset (hsub.subset (List.getElem_mem hi_lt))
      refine ⟨(dedup[i.1]'hi_lt).1, ?_, ?_⟩
      · have hp : ((dedup[i.1]'hi_lt).1, v) = dedup[i.1]'hi_lt := by ext <;> simp [hval]
        rw [hp]
        exact hmem_kvs
      · simpa [m, arrayMapFromArray, dedup, sorted] using hi

/-- **Query complexity of `arrayMapLookupIndex`**: the underlying `Cslib.Query.lowerBoundQ`
bisection evaluates the comparison probe at most `⌊log₂ n⌋ + 1` times (`O(log n)`). -/
theorem arrayMapLookup_query_bound {Ctx Key UInt V : Type*} {n : ℕ}
    (K : KeyInterface Ctx Key UInt) (qctx : Ctx) (needle : Key) (m : ArrayMap Ctx Key n V) :
    (lowerBoundQ 0 m.keys.length).eval (ProbeQuery.oracleOf (arrayMapProbe K qctx needle m)) =
      lowerBound (arrayMapProbe K qctx needle m) 0 m.keys.length ∧
    (lowerBoundQ 0 m.keys.length).countQueries
      (ProbeQuery.oracleOf (arrayMapProbe K qctx needle m)) ≤ Nat.log 2 n + 1 := by
  refine ⟨?_, ?_⟩
  · simp [eval_lowerBoundQ, ProbeQuery.oracleOf_probe]
  · have h := countQueries_lowerBoundQ_le
      (ProbeQuery.oracleOf (arrayMapProbe K qctx needle m)) 0 m.keys.length
    simpa [m.keys_length] using h

/-! #### Swapped-Context Bug (`main.tex:975-988`) -/

/-- Buggy probe obtained by swapping `m.ctx` and `qctx` (`main.tex:975-988`): pairs stored keys
with the caller's `qctx` and the needle with `m.ctx`. -/
def arrayMapProbeSwapped {Ctx Key UInt V : Type*} {n : ℕ} (K : KeyInterface Ctx Key UInt)
    (qctx : Ctx) (needle : Key) (m : ArrayMap Ctx Key n V) (i : ℕ) : Bool :=
  if h : i < m.keys.length then !(K.le (m.ctx, needle) (qctx, m.keys[i])) else false

/-- Buggy `ArrayMap` lookup obtained by swapping `m.ctx` and `qctx` (`main.tex:975-988`). -/
def arrayMapLookupSwapped {Ctx Key UInt V : Type*} {n : ℕ} (K : KeyInterface Ctx Key UInt)
    (qctx : Ctx) (needle : Key) (m : ArrayMap Ctx Key n V) : Option V :=
  let idx := lowerBound (arrayMapProbeSwapped K qctx needle m) 0 m.keys.length
  if h : idx < m.keys.length then
    if K.equiv (qctx, m.keys[idx]) (m.ctx, needle) then m.vals[idx]? else none
  else
    none

/-- **Invisibility on unit-context keys (`main.tex:985-987`)**: when `Ctx = Unit` (e.g., `i32Key`
or `u8Key`), swapping `m.ctx` and `qctx` produces the exact same lookup results. -/
theorem arrayMapLookupSwapped_eq_of_unit {Key UInt V : Type*} {n : ℕ}
    (K : KeyInterface Unit Key UInt) (qctx : Unit) (needle : Key) (m : ArrayMap Unit Key n V) :
    arrayMapLookupSwapped K qctx needle m = arrayMapLookup K qctx needle m := by
  have hmctx : m.ctx = () := Subsingleton.elim _ _
  have hqctx : qctx = () := Subsingleton.elim _ _
  have hprobe : arrayMapProbeSwapped K qctx needle m = arrayMapProbe K qctx needle m := by
    funext i
    unfold arrayMapProbeSwapped arrayMapProbe
    simp [hmctx, hqctx]
  unfold arrayMapLookupSwapped arrayMapLookup arrayMapLookupIndex
  simp only [hprobe, hmctx, hqctx]
  split_ifs with hlt heq
  · exact List.getElem?_eq_getElem (by have h1 := m.keys_length; have h2 := m.vals_length; omega)
  · rfl
  · rfl

/-! ### Section 3.4: Two-Level Hash Map (`fig:mkhashmap`, `main.tex:1025-1061`) -/

/-- Deterministic seed schedule standing in for the RNG state `rng` (`fig:mkhashmap`,
`main.tex:1048, 1057`). -/
structure SeedSchedule (Seed : Type*) where
  /-- Level-1 hash seed `const`. -/
  levelOne : Seed
  /-- Default filler seed for empty buckets. -/
  defaultSeed : Seed
  /-- Level-2 seed schedule `(bucketIdx, round) ↦ seed`. -/
  levelTwo : ℕ → ℕ → Seed
  /-- Round fuel budget for `make1Sortless`. -/
  fuel : ℕ

/-- Two-level hash map representation (`fig:mkhashmap`, `main.tex:1039-1049`): stores the map's
shared context `ctx`, original `keyValues`, precomputed level-1 `shape` and `offsets`, flat
`lookupIndices` into `keyValues`, and level-1/level-2 hash constants. -/
structure HashMap (Ctx : Type*) (Key : Type*) (UInt : Type*) (m : ℕ) (n : ℕ) (V : Type*) where
  /-- Context `ctx` shared by all stored keys. -/
  ctx : Ctx
  /-- Stored key-value pairs `key_values : [n](K.key, v)`. -/
  keyValues : List (Key × V)
  /-- Length invariant `keyValues.length = n`. -/
  keyValues_length : keyValues.length = n
  /-- Squared bucket sizes `shape`. -/
  shape : List ℕ
  /-- Bucket block start offsets `offsets = presum shape`. -/
  offsets : List ℕ
  /-- Flat table of size `f = sum shape` mapping each occupied slot `h kᵢ` to index `i < n` into
  `keyValues` (and unused slots to `0`). -/
  lookupIndices : List ℕ
  /-- Level-1 hash constants `level_one_consts : [K.m]uint`. -/
  levelOneConst : Fin m → UInt
  /-- Level-2 hash constants `level_two_consts : [n][K.m]uint`. -/
  levelTwoConsts : List (Fin m → UInt)
  /-- Whether `make1Sortless` succeeded (always `true` when `n = 0`). -/
  buildSucceeded : Bool

/-- Construct a `HashMap` from a duplicate-free key-value list using `make1Sortless` from
Section 2.5 (`fig:mkhashmap`, `main.tex:1036-1052`). -/
def hashMapFromArrayNodup {Ctx Key UInt V : Type*} (K : KeyInterface Ctx Key UInt)
    (rng : SeedSchedule (Fin K.m → UInt)) (mctx : Ctx) (kvs : List (Key × V)) :
    HashMap Ctx Key UInt K.m kvs.length V :=
  let keys := kvs.map Prod.fst
  let hash := K.hashNat mctx
  match make1Sortless hash rng.levelOne rng.defaultSeed rng.levelTwo rng.fuel keys with
  | none =>
    { ctx := mctx
      keyValues := kvs
      keyValues_length := rfl
      shape := []
      offsets := []
      lookupIndices := []
      levelOneConst := rng.levelOne
      levelTwoConsts := []
      buildSucceeded := kvs.isEmpty }
  | some hc =>
    let sh := levelOneShape hash hc.const keys
    let off := levelOneOffsets hash hc.const keys
    let s := tableSize hash hc.const keys
    let idxs := keys.map (twoLevelHash hash keys hc)
    let flat := scatter (List.replicate s 0) idxs (List.range kvs.length)
    { ctx := mctx
      keyValues := kvs
      keyValues_length := rfl
      shape := sh
      offsets := off
      lookupIndices := flat
      levelOneConst := hc.const
      levelTwoConsts := hc.consts
      buildSucceeded := true }

/-- Construct a `HashMap` from an arbitrary key-value list by first sorting and deduplicating
equivalent keys under `mctx`, then building the two-level table via `hashMapFromArrayNodup`. -/
def hashMapFromArray {Ctx Key UInt V : Type*} (K : KeyInterface Ctx Key UInt)
    (rng : SeedSchedule (Fin K.m → UInt)) (mctx : Ctx) (kvs : List (Key × V)) :
    Σ n : ℕ, HashMap Ctx Key UInt K.m n V :=
  let dedup := dedupSortedKVs K mctx (sortKVs K mctx kvs)
  ⟨dedup.length, hashMapFromArrayNodup K rng mctx dedup⟩

/-- Cross-context two-level hash map lookup (`fig:mkhashmap`, `main.tex:753-755, 1036-1052`):
hashes `(qctx, needle)` under the caller's context `qctx`, clamps the flat table index to
`[0, f - 1]`, fetches the candidate `(k', v')` from `m.keyValues`, and compares
`(m.ctx, k')` against `(qctx, needle)` using `K.equiv`. -/
def hashMapLookupWithCtx {Ctx Key UInt V : Type*} {n : ℕ} (K : KeyInterface Ctx Key UInt)
    (qctx : Ctx) (needle : Key) (m : HashMap Ctx Key UInt K.m n V) : Option V :=
  if !m.buildSucceeded || m.keyValues.isEmpty || m.lookupIndices.isEmpty then
    none
  else
    let g := K.hashNat qctx m.levelOneConst needle % n
    let slot := m.offsets.getD g 0 +
      K.hashNat qctx (m.levelTwoConsts.getD g m.levelOneConst) needle % m.shape.getD g 0
    let idx := min (m.lookupIndices.length - 1) slot
    let pos := m.lookupIndices.getD idx 0
    match m.keyValues[pos]? with
    | none => none
    | some (k', v') =>
      if K.equiv (m.ctx, k') (qctx, needle) then some v' else none

/-- The `mk_hashmap` parameterized module (`fig:mkhashmap`, `main.tex:1036-1052`). -/
def mkHashMap.{u, v, w, u'} {Ctx : Type u} {Key : Type v} {UInt : Type u'}
    (K : KeyInterface Ctx Key UInt) (rng : SeedSchedule (Fin K.m → UInt)) :
    MapInterface.{u, v, w, max u v u' w} Ctx Key where
  Map := HashMap Ctx Key UInt K.m
  fromArray := fun ctx kvs ↦ hashMapFromArray K rng ctx kvs
  fromArrayNodup := fun ctx kvs ↦ hashMapFromArrayNodup K rng ctx kvs
  lookup := fun ctx k m ↦ hashMapLookupWithCtx K ctx k m

/-- **Cross-context lookup correctness for `mk_hashmap` (`from_array_nodup`)**:
for any valid `KeyInterface`, pairwise non-equivalent `kvs` under `mctx`, and any seed schedule
`rng` for which `make1Sortless` produces a construction `hc`, `hashMapLookupWithCtx` returns
`some v` iff some `(k', v) ∈ kvs` satisfies `(mctx, k') ≡ (qctx, needle)` under arbitrary query
context `qctx`. -/
theorem hashMapLookup_fromArrayNodup_eq_some_iff {Ctx Key UInt V : Type*}
    {K : KeyInterface Ctx Key UInt} (hK : K.IsValid)
    (rng : SeedSchedule (Fin K.m → UInt)) {mctx : Ctx} {kvs : List (Key × V)}
    (hnd : PairwiseNonEquiv K mctx (kvs.map Prod.fst))
    {hc : HashConstruction (Fin K.m → UInt)}
    (hbuild : make1Sortless (K.hashNat mctx) rng.levelOne rng.defaultSeed rng.levelTwo rng.fuel
      (kvs.map Prod.fst) = some hc)
    (qctx : Ctx) (needle : Key) (v : V) :
    hashMapLookupWithCtx K qctx needle (hashMapFromArrayNodup K rng mctx kvs) = some v ↔
      ∃ k', (k', v) ∈ kvs ∧ K.equiv (mctx, k') (qctx, needle) = true := by
  classical
  cases kvs with
  | nil =>
    unfold hashMapFromArrayNodup hashMapLookupWithCtx
    simp only [List.map_nil] at hbuild ⊢
    rw [hbuild]
    simp
  | cons kv0 rest =>
    set kvs := kv0 :: rest
    set keys := kvs.map Prod.fst
    set hash := K.hashNat mctx
    have hne : keys ≠ [] := by simp [keys, kvs]
    have hnd_k : keys.Nodup := hnd.nodup hK
    have hcf : IsCollisionFree hash keys hc :=
      (make1Sortless_isCollisionFree hash rng.levelOne rng.defaultSeed rng.levelTwo rng.fuel
        hne hbuild).2
    have hwf : IsWellFormed hash keys hc := isWellFormed_of_nonempty hash hc
    have hinj := (isCollisionFree_iff_injOn hash keys hc).mp hcf
    have hid_nodup : (keys.map (twoLevelHash hash keys hc)).Nodup :=
      hnd_k.map_on fun x hx y hy hxy ↦ hinj hx hy hxy
    have hs_pos : 0 < tableSize hash hc.const keys := tableSize_pos_of_nonempty hash hc.const hne
    set s := tableSize hash hc.const keys
    set sh := levelOneShape hash hc.const keys
    set off := levelOneOffsets hash hc.const keys
    set idxs := keys.map (twoLevelHash hash keys hc)
    set flat := scatter (List.replicate s 0) idxs (List.range kvs.length)
    have hflat_len : flat.length = s := by simp [flat]
    have hm_eq : hashMapFromArrayNodup K rng mctx kvs =
        { ctx := mctx
          keyValues := kvs
          keyValues_length := rfl
          shape := sh
          offsets := off
          lookupIndices := flat
          levelOneConst := hc.const
          levelTwoConsts := hc.consts
          buildSucceeded := true } := by
      unfold hashMapFromArrayNodup
      dsimp only
      change (match make1Sortless hash rng.levelOne rng.defaultSeed rng.levelTwo rng.fuel keys with
        | none => _ | some hc => _) = _
      rw [hbuild]
    have hslot_eq : ∀ k', K.equiv (mctx, k') (qctx, needle) = true →
        let g := K.hashNat qctx hc.const needle % kvs.length
        off.getD g 0 +
          K.hashNat qctx (hc.consts.getD g hc.const) needle % sh.getD g 0 =
        twoLevelHash hash keys hc k' := by
      intro k' heq
      have h1 : K.hashNat qctx hc.const needle = hash hc.const k' :=
        (hK.hashNat_congr hc.const heq).symm
      have hg : K.hashNat qctx hc.const needle % kvs.length =
          levelOneHash hash keys.length hc.const k' := by
        simp [levelOneHash_eq_mod, h1, keys]
      have hglt : levelOneHash hash keys.length hc.const k' < keys.length :=
        levelOneHash_lt hash (by simp [keys, kvs]) hc.const k'
      have h2 : K.hashNat qctx (hc.consts.getD (K.hashNat qctx hc.const needle % kvs.length)
          hc.const) needle =
          hash (hc.consts.getD (levelOneHash hash keys.length hc.const k') hc.const) k' := by
        rw [hg]
        exact (hK.hashNat_congr _ heq).symm
      rw [twoLevelHash_eq_of_ne_nil hash hne hc k']
      dsimp only
      rw [h2, hg]
      have hg_off : levelOneHash hash keys.length hc.const k' < off.length := by
        simpa [off] using hglt
      have hg_sh : levelOneHash hash keys.length hc.const k' < sh.length := by
        simpa [sh] using hglt
      rw [List.getD_eq_getElem?_getD (l := off), List.getElem?_eq_getElem hg_off, Option.getD_some,
        List.getD_eq_getElem?_getD (l := sh), List.getElem?_eq_getElem hg_sh, Option.getD_some]
    set g := K.hashNat qctx hc.const needle % kvs.length
    set slot := off.getD g 0 + K.hashNat qctx (hc.consts.getD g hc.const) needle % sh.getD g 0
    set idx := min (flat.length - 1) slot
    have hidx_lt : idx < flat.length := by omega
    have hpos_lt : flat.getD idx 0 < kvs.length := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
      have hmem := mem_scatter (List.getElem_mem hidx_lt)
      rcases hmem with hrep | hran
      · rw [List.mem_replicate] at hrep
        simp [hrep.2, kvs]
      · exact List.mem_range.mp hran
    have hlook_eq : hashMapLookupWithCtx K qctx needle (hashMapFromArrayNodup K rng mctx kvs) =
        let p := kvs[flat.getD idx 0]'hpos_lt
        if K.equiv (mctx, p.1) (qctx, needle) then some p.2 else none := by
      rw [hm_eq]
      unfold hashMapLookupWithCtx
      have hne_kv : kvs.isEmpty = false := by simp [kvs]
      have hne_flat : flat.isEmpty = false := by
        cases hf : flat with
        | nil => simp [hf] at hflat_len; omega
        | cons _ _ => rfl
      simp only [Bool.not_true, hne_kv, hne_flat, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      change (match kvs[flat.getD idx 0]? with
        | none => none
        | some (k', v') => if K.equiv (mctx, k') (qctx, needle) then some v' else none) = _
      rw [List.getElem?_eq_getElem hpos_lt]
    rw [hlook_eq]
    constructor
    · intro h
      dsimp only at h
      split_ifs at h with heq
      simp only [Option.some.injEq] at h
      refine ⟨(kvs[flat.getD idx 0]'hpos_lt).1, ?_, heq⟩
      have hp : ((kvs[flat.getD idx 0]'hpos_lt).1, v) = kvs[flat.getD idx 0]'hpos_lt :=
        Prod.ext rfl h.symm
      rw [hp]
      exact List.getElem_mem hpos_lt
    · rintro ⟨k', hmem, heq⟩
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
      have hk'_mem : k' ∈ keys := List.mem_map.mpr ⟨(k', v), hmem, rfl⟩
      have hslot_val : slot = twoLevelHash hash keys hc k' := hslot_eq k' heq
      have hslot_lt : slot < s := by rw [hslot_val]; exact hwf.lt hk'_mem
      have hidx_eq : idx = slot := by
        simp only [idx, hflat_len]
        exact Nat.min_eq_right (Nat.le_sub_one_of_lt hslot_lt)
      have hj_idxs : j < idxs.length := by simp [idxs, keys, hj]
      have hidxs_j : idxs[j]'hj_idxs = slot := by
        simp [idxs, keys, hslot_val, hj_eq]
      have hsc := scatter_getElem_of_nodup (List.replicate s 0) idxs (List.range kvs.length)
        (by simp [idxs, keys]) hid_nodup hj_idxs (by simpa [hidxs_j] using hslot_lt)
      have hflat_slot : flat.getD idx 0 = j := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
        have hsc' : flat[slot]'(by omega) = (List.range kvs.length)[j]'(by simpa using hj) := by
          simpa [flat, hidxs_j] using hsc
        simpa [hidx_eq, List.getElem_range] using hsc'
      dsimp only
      have hkv_eq : kvs[flat.getD idx 0]'hpos_lt = (k', v) := by
        have h1 : kvs[flat.getD idx 0]'hpos_lt = kvs[j]'hj := by congr 1
        exact h1.trans hj_eq
      rw [hkv_eq]
      simp [heq]

/-- **Observational equivalence of `mk_hashmap` and `mk_arraymap` (`from_array_nodup`,
`main.tex:1032`)**: for every valid `KeyInterface`, pairwise non-equivalent `kvs`, and successful
sortless construction, `mkHashMap.lookup` and `mkArrayMap.lookup` return the exact same `Option V`
for every query context `qctx` and needle `needle`. -/
theorem hashMap_lookup_eq_arrayMap_lookup {Ctx Key UInt V : Type*}
    {K : KeyInterface Ctx Key UInt} (hK : K.IsValid)
    (rng : SeedSchedule (Fin K.m → UInt)) {mctx : Ctx} {kvs : List (Key × V)}
    (hnd : PairwiseNonEquiv K mctx (kvs.map Prod.fst))
    {hc : HashConstruction (Fin K.m → UInt)}
    (hbuild : make1Sortless (K.hashNat mctx) rng.levelOne rng.defaultSeed rng.levelTwo rng.fuel
      (kvs.map Prod.fst) = some hc)
    (qctx : Ctx) (needle : Key) :
    hashMapLookupWithCtx K qctx needle (hashMapFromArrayNodup K rng mctx kvs) =
      arrayMapLookup K qctx needle (arrayMapFromArrayNodup K mctx kvs) := by
  cases h : arrayMapLookup K qctx needle (arrayMapFromArrayNodup K mctx kvs) with
  | some v =>
    exact (hashMapLookup_fromArrayNodup_eq_some_iff hK rng hnd hbuild qctx needle v).mpr
      ((arrayMapLookup_fromArrayNodup_eq_some_iff hK hnd qctx needle v).mp h)
  | none =>
    cases hh : hashMapLookupWithCtx K qctx needle (hashMapFromArrayNodup K rng mctx kvs) with
    | none => rfl
    | some v =>
      have hex := (hashMapLookup_fromArrayNodup_eq_some_iff hK rng hnd hbuild qctx needle v).mp hh
      have hs := (arrayMapLookup_fromArrayNodup_eq_some_iff hK hnd qctx needle v).mpr hex
      rw [h] at hs
      exact absurd hs (by simp)

/-- **Observational equivalence of `mk_hashmap` and `mk_arraymap` (`from_array` with
deduplication, `main.tex:1032`)**: even on inputs with duplicate equivalent keys, `fromArray` on
both modules produces identical lookup results for every query `(qctx, needle)`. -/
theorem hashMap_fromArray_lookup_eq_arrayMap_fromArray_lookup {Ctx Key UInt V : Type*}
    {K : KeyInterface Ctx Key UInt} (hK : K.IsValid)
    (rng : SeedSchedule (Fin K.m → UInt)) (mctx : Ctx) (kvs : List (Key × V))
    {hc : HashConstruction (Fin K.m → UInt)}
    (hbuild : make1Sortless (K.hashNat mctx) rng.levelOne rng.defaultSeed rng.levelTwo rng.fuel
      ((dedupSortedKVs K mctx (sortKVs K mctx kvs)).map Prod.fst) = some hc)
    (qctx : Ctx) (needle : Key) :
    hashMapLookupWithCtx K qctx needle (hashMapFromArray K rng mctx kvs).2 =
      arrayMapLookup K qctx needle (arrayMapFromArray K mctx kvs).2 := by
  set dedup := dedupSortedKVs K mctx (sortKVs K mctx kvs)
  have hsorted_s := sortKVs_pairwise hK mctx kvs
  have hnd_d : PairwiseNonEquiv K mctx (dedup.map Prod.fst) :=
    dedupSortedKVs_pairwiseNonEquiv hK mctx (sortKVs K mctx kvs) hsorted_s
  have hsorted_d := dedupSortedKVs_pairwise_le mctx hsorted_s
  have hhm := hashMapLookup_fromArrayNodup_eq_some_iff hK rng hnd_d hbuild qctx needle
  have hsorted_m : (arrayMapFromArray K mctx kvs).2.keys.Pairwise
      (fun a b ↦ K.le ((arrayMapFromArray K mctx kvs).2.ctx, a)
        ((arrayMapFromArray K mctx kvs).2.ctx, b) = true) := by
    simpa [arrayMapFromArray, dedup, List.pairwise_map] using hsorted_d
  have hnd_m : PairwiseNonEquiv K (arrayMapFromArray K mctx kvs).2.ctx
      (arrayMapFromArray K mctx kvs).2.keys := by
    simpa [arrayMapFromArray, dedup] using hnd_d
  obtain ⟨hsome, _⟩ := arrayMapLookupIndex_spec hK hsorted_m hnd_m qctx needle
  have ham_eq : ∀ v, arrayMapLookup K qctx needle (arrayMapFromArray K mctx kvs).2 = some v ↔
      ∃ k', (k', v) ∈ dedup ∧ K.equiv (mctx, k') (qctx, needle) = true := by
    intro v
    unfold arrayMapLookup
    constructor
    · intro h
      cases hres : arrayMapLookupIndex K qctx needle (arrayMapFromArray K mctx kvs).2 with
      | none => simp [hres] at h
      | some i =>
        simp only [hres, Option.some.injEq] at h
        have hi := (hsome i).mp hres
        have hi_lt : i.1 < dedup.length := by simpa [arrayMapFromArray, dedup] using i.2
        have hval : (dedup[i.1]'hi_lt).2 = v := by simpa [arrayMapFromArray, dedup] using h
        refine ⟨(dedup[i.1]'hi_lt).1, ?_, by simpa [arrayMapFromArray, dedup] using hi⟩
        have hp : ((dedup[i.1]'hi_lt).1, v) = dedup[i.1]'hi_lt := by ext <;> simp [hval]
        rw [hp]
        exact List.getElem_mem hi_lt
    · rintro ⟨k', hmem, heq⟩
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
      have hj_k : j < (arrayMapFromArray K mctx kvs).2.keys.length := by
        simpa [arrayMapFromArray, dedup] using hj
      have hres := (hsome ⟨j, hj_k⟩).mpr (by simpa [arrayMapFromArray, dedup, hj_eq] using heq)
      rw [hres]
      simp [arrayMapFromArray, dedup, hj_eq]
  cases ha : arrayMapLookup K qctx needle (arrayMapFromArray K mctx kvs).2 with
  | some v =>
    exact (hhm v).mpr ((ham_eq v).mp ha)
  | none =>
    cases hh : hashMapLookupWithCtx K qctx needle (hashMapFromArray K rng mctx kvs).2 with
    | none => rfl
    | some v =>
      have hs := (ham_eq v).mpr ((hhm v).mp hh)
      rw [ha] at hs
      exact absurd hs (by simp)

/-! ### Section 3.3–3.4: Concrete Modules (`fig:key-module-type`, `fig:map-modules`) -/

/-- Concrete `u8key` module (`fig:key-module-type`, `main.tex:870-873`): unit context, `UInt8`
keys, `UInt64` multiply-add hashes, and standard unsigned byte ordering. -/
def u8Key : KeyInterface Unit UInt8 UInt64 where
  toNat := UInt64.toNat
  m := 2
  hash := fun _ c x ↦ c 0 * x.toUInt64 + c 1
  le := fun p q ↦ decide (p.2 ≤ q.2)

/-- `u8Key` satisfies all `KeyInterface.IsValid` invariants. -/
theorem u8Key_isValid : u8Key.IsValid where
  le_refl p := by simp [u8Key]
  le_trans p q r hpq hqr := by
    simp only [u8Key, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hpq hqr ⊢
    omega
  le_total p q := by
    simp only [u8Key, decide_eq_true_eq, UInt8.le_iff_toNat_le]
    omega
  hash_congr s p q hpq := by
    rw [KeyInterface.equiv_eq_true_iff] at hpq
    simp only [u8Key, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hpq
    have hEq : p.2 = q.2 := UInt8.toNat_inj.mp (by omega)
    simp [u8Key, hEq]

/-- Concrete `i32key` module (`fig:key-module-type`, `main.tex:875-878`): unit context, `Int32`
keys, `UInt64` multiply-add hashes, and standard signed 32-bit ordering. -/
def i32Key : KeyInterface Unit Int32 UInt64 where
  toNat := UInt64.toNat
  m := 2
  hash := fun _ c x ↦ c 0 * UInt64.ofNat x.toBitVec.toNat + c 1
  le := fun p q ↦ decide (p.2 ≤ q.2)

/-- `i32Key` satisfies all `KeyInterface.IsValid` invariants. -/
theorem i32Key_isValid : i32Key.IsValid where
  le_refl p := by simp [i32Key]
  le_trans p q r hpq hqr := by
    simp only [i32Key, decide_eq_true_eq, Int32.le_iff_toInt_le] at hpq hqr ⊢
    omega
  le_total p q := by
    simp only [i32Key, decide_eq_true_eq, Int32.le_iff_toInt_le]
    omega
  hash_congr s p q hpq := by
    rw [KeyInterface.equiv_eq_true_iff] at hpq
    simp only [i32Key, decide_eq_true_eq, Int32.le_iff_toInt_le] at hpq
    have hEq : p.2 = q.2 := Int32.toInt_inj.mp (by omega)
    simp [i32Key, hEq]

/-- Concrete `strkey = mk_slice_key u8key` module (`fig:map-modules`, `main.tex:1091`). -/
def strKey : KeyInterface (List UInt8) (Slice UInt8) UInt64 :=
  mkSliceKey u8Key

/-- `strKey` satisfies all `KeyInterface.IsValid` invariants. -/
theorem strKey_isValid : strKey.IsValid :=
  mkSliceKey_isValid u8Key_isValid

/-- Two byte slices are logically equivalent under `strKey` iff they extract the exact same byte
sequence (`main.tex:734-737`: the context is not a string pool). -/
theorem strKey_equiv_iff (p q : List UInt8 × Slice UInt8) :
    strKey.equiv p q = true ↔ p.2.get p.1 = q.2.get q.1 := by
  rw [strKey, mkSliceKey_equiv_iff]
  have hiff : ∀ a b : UInt8, u8Key.equiv ((), a) ((), b) = true ↔ a = b := by
    intro a b
    rw [KeyInterface.equiv_eq_true_iff]
    simp only [u8Key, decide_eq_true_eq, UInt8.le_iff_toNat_le]
    constructor
    · intro ⟨h1, h2⟩; exact UInt8.toNat_inj.mp (by omega)
    · intro h; subst h; omega
  simp [hiff]

/-- Concrete `i32arraymap = mk_arraymap i32key` (`fig:map-modules`, `main.tex:1089`). -/
def i32ArrayMap : MapInterface Unit Int32 :=
  mkArrayMap i32Key

/-- Concrete `i32hashmap = mk_hashmap i32key` (`fig:map-modules`, `main.tex:1090`). -/
def i32HashMap (rng : SeedSchedule (Fin i32Key.m → UInt64)) : MapInterface Unit Int32 :=
  mkHashMap i32Key rng

/-- Concrete `stringhashmap = mk_hashmap strkey` (`fig:map-modules`, `main.tex:1092`). -/
def stringHashMap (rng : SeedSchedule (Fin strKey.m → UInt64)) :
    MapInterface (List UInt8) (Slice UInt8) :=
  mkHashMap strKey rng

/-! ### Concrete Cross-Context Witnesses & Swapped-Context Counterexample -/

/-- **Swapped-context runtime failure on slices (`main.tex:975-988`)**: on `strKey`, there exist a
map context `mctx`, a single-entry map `m`, and a query `(qctx, needle)` matching the stored slice
under a different context where `arrayMapLookup` returns `some 42` while `arrayMapLookupSwapped`
erroneously returns `none`. -/
theorem arrayMapLookupSwapped_fails_on_strKey :
    ∃ (mctx qctx : List UInt8) (k needle : Slice UInt8)
      (m : ArrayMap (List UInt8) (Slice UInt8) 1 ℕ),
      m = arrayMapFromArrayNodup strKey mctx [(k, 42)] ∧
      arrayMapLookup strKey qctx needle m = some 42 ∧
      arrayMapLookupSwapped strKey qctx needle m = none := by
  let mctx : List UInt8 := [1, 2, 3, 4]
  let qctx : List UInt8 := [2, 3, 9, 9]
  let k : Slice UInt8 := ⟨1, 2⟩
  let needle : Slice UInt8 := ⟨0, 2⟩
  let m := arrayMapFromArrayNodup strKey mctx [(k, 42)]
  refine ⟨mctx, qctx, k, needle, m, rfl, ?_, ?_⟩
  · have hnd : PairwiseNonEquiv strKey mctx ([(k, 42)].map Prod.fst) := by
      simp [PairwiseNonEquiv]
    refine (arrayMapLookup_fromArrayNodup_eq_some_iff strKey_isValid hnd qctx needle 42).mpr ?_
    refine ⟨k, by simp, ?_⟩
    rw [strKey_equiv_iff]
    simp [Slice.get, mctx, qctx, k, needle]
  · have hkeys : m.keys = [k] := by simp [m, arrayMapFromArrayNodup, sortKVs]
    have hctx : m.ctx = mctx := rfl
    have hprobe0 : arrayMapProbeSwapped strKey qctx needle m 0 = false := by
      unfold arrayMapProbeSwapped
      simp [hkeys, hctx, strKey, mkSliceKey, u8Key, listLexLe, Slice.get, mctx, qctx, k, needle]
    have hlb : lowerBound (arrayMapProbeSwapped strKey qctx needle m) 0 m.keys.length = 0 := by
      rw [hkeys]
      simp [lowerBound, hprobe0]
    have hneq : strKey.equiv (qctx, k) (mctx, needle) = false := by
      cases h : strKey.equiv (qctx, k) (mctx, needle) with
      | false => rfl
      | true =>
        have he := (strKey_equiv_iff (qctx, k) (mctx, needle)).mp h
        simp [Slice.get, mctx, qctx, k, needle] at he
    unfold arrayMapLookupSwapped
    dsimp only
    simp only [hlb]
    simp [hkeys, hctx, hneq]

/-- **Joint non-vacuity witness for Section 3 (`stringHashMap` & `mkArrayMap strKey`)**:
constructs a 2-entry `stringHashMap` over slices `[10, 20]` (at offset 1) and `[30, 42]` (at
offset 3) inside haystack context `[0, 10, 20, 30, 42]`, which collide at Level 1 (`33 % 2 = 1`,
`75 % 2 = 1`) and separate at Level 2 (`33 % 4 = 1`, `75 % 4 = 3`), confirms cross-context lookup
of `[10, 20]` at offset 0 in an unrelated needle context `[10, 20, 99]` returns `some 7` in both
`stringHashMap` and `mkArrayMap strKey`, and confirms lookup of absent slice `[20, 99]` returns
`none`. -/
theorem interface_nonvacuity_witness :
    ∃ (rng : SeedSchedule (Fin strKey.m → UInt64))
      (mctx qctx : List UInt8)
      (kvs : List (Slice UInt8 × ℕ))
      (hc : HashConstruction (Fin strKey.m → UInt64))
      (needleHit needleMiss : Slice UInt8),
      kvs.length = 2 ∧
      mctx ≠ qctx ∧
      PairwiseNonEquiv strKey mctx (kvs.map Prod.fst) ∧
      make1Sortless (strKey.hashNat mctx) rng.levelOne rng.defaultSeed rng.levelTwo rng.fuel
        (kvs.map Prod.fst) = some hc ∧
      (stringHashMap rng).lookup qctx needleHit
        ((stringHashMap rng).fromArrayNodup mctx kvs) = some 7 ∧
      (mkArrayMap strKey).lookup qctx needleHit
        ((mkArrayMap strKey).fromArrayNodup mctx kvs) = some 7 ∧
      (stringHashMap rng).lookup qctx needleMiss
        ((stringHashMap rng).fromArrayNodup mctx kvs) = none := by
  let seed : Fin strKey.m → UInt64 := fun i ↦
    match i.1 with
    | 0 => 1
    | 1 => 1
    | _ => 0
  let rng : SeedSchedule (Fin strKey.m → UInt64) :=
    { levelOne := seed
      defaultSeed := seed
      levelTwo := fun _ _ ↦ seed
      fuel := 4 }
  let mctx : List UInt8 := [0, 10, 20, 30, 42]
  let qctx : List UInt8 := [10, 20, 99]
  let s1 : Slice UInt8 := ⟨1, 2⟩
  let s2 : Slice UInt8 := ⟨3, 2⟩
  let kvs : List (Slice UInt8 × ℕ) := [(s1, 7), (s2, 11)]
  let needleHit : Slice UInt8 := ⟨0, 2⟩
  let needleMiss : Slice UInt8 := ⟨1, 2⟩
  have h1 : strKey.hashNat mctx seed s1 = 33 := by
    simp [KeyInterface.hashNat, strKey, mkSliceKey, u8Key, Slice.get, mctx, s1, seed]
  have h2 : strKey.hashNat mctx seed s2 = 75 := by
    simp [KeyInterface.hashNat, strKey, mkSliceKey, u8Key, Slice.get, mctx, s2, seed]
  have hnd : PairwiseNonEquiv strKey mctx (kvs.map Prod.fst) := by
    simp only [PairwiseNonEquiv, kvs, List.map_cons, List.map_nil, List.pairwise_cons,
      List.mem_singleton, forall_eq, List.Pairwise.nil, and_true, List.not_mem_nil,
      IsEmpty.forall_iff]
    cases h : strKey.equiv (mctx, s1) (mctx, s2) with
    | false => exact ⟨rfl, fun _ ↦ trivial⟩
    | true =>
      have he := (strKey_equiv_iff _ _).mp h
      simp [Slice.get, mctx, s1, s2] at he
  have hbuild_isSome : (make1Sortless (strKey.hashNat mctx) rng.levelOne rng.defaultSeed
      rng.levelTwo rng.fuel (kvs.map Prod.fst)).isSome := by
    rw [make1Sortless_eq_make1Flat]
    set keys := kvs.map Prod.fst
    set hs := keys.map (levelOneHash (strKey.hashNat mctx) keys.length seed)
    set bksAll := groupby keys.length hs keys
    set bks := ((List.range keys.length).zip bksAll).filter fun p ↦ !p.2.isEmpty
    obtain ⟨hflat_eq, hishape_eq, hnd_bks, hne_bks⟩ :=
      make1Flat_bks_decomp (strKey.hashNat mctx) seed (keys := keys) (by simp [keys, kvs])
    have hhs_eq : hs = [1, 1] := by
      simp [hs, keys, kvs, levelOneHash_eq_mod, h1, h2]
    have hbk0 : bksAll[0]'(by simp [bksAll, keys, kvs]) = [] := by
      rw [groupby_getElem (hj := by simp [keys, kvs]), hhs_eq]
      simp [keys, kvs]
    have hbk1 : bksAll[1]'(by simp [bksAll, keys, kvs]) = [s1, s2] := by
      rw [groupby_getElem (hj := by simp [keys, kvs]), hhs_eq]
      simp [keys, kvs]
    have hall : ∀ p ∈ bks, (make2FuelFrom (strKey.hashNat mctx) (rng.levelTwo p.1) 0 rng.fuel
        p.2).isSome := by
      intro p hp
      have hmem_zip := (List.mem_filter.mp hp).1
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem_zip
      have hi2 : i < 2 := by simpa [bksAll, keys, kvs] using hi
      have hp_eq : p = (i, bksAll[i]'(by simpa [bksAll, keys, kvs] using hi2)) := by
        simpa [List.getElem_zip] using hget.symm
      rw [hp_eq]
      have hne_p : bksAll[i]'(by simpa [bksAll, keys, kvs] using hi2) ≠ [] := by
        simpa [hp_eq] using hne_bks p hp
      have hi_cases : i = 0 ∨ i = 1 := by omega
      rcases hi_cases with rfl | rfl
      · exact absurd hbk0 hne_p
      · rw [hbk1, make2FuelFrom_succ]
        have hnc : hasCollision (levelTwoHashes (strKey.hashNat mctx) seed [s1, s2]) = false := by
          rw [hasCollision_eq_false_iff_nodup]
          · rw [levelTwoHashes_eq_map]
            simp [h1, h2]
          · intro v hv
            rw [levelTwoHashes_eq_map, List.mem_map] at hv
            obtain ⟨x, _, rfl⟩ := hv
            rw [levelTwoHashes_length]
            exact Nat.mod_lt _ (by decide)
        simp [rng, hnc]
    have haux_some :=
      (segMake2AuxFlat_spec (strKey.hashNat mctx) seed rng.levelTwo 0 rng.fuel bks
        hnd_bks hne_bks).2 hall
    obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp haux_some
    rw [make1Flat_eq_map]
    have hsh_len : (hist keys.length hs (List.replicate keys.length 1)).length = keys.length :=
      hist_length _ _ _
    rw [hsh_len] at hishape_eq
    rw [hflat_eq, hishape_eq]
    change (Option.map (fun consts ↦ (⟨seed, consts⟩ : HashConstruction _))
      (Option.map (fun res ↦ scatter (List.replicate keys.length seed) res.unzip.1 res.unzip.2)
        (segMake2AuxFlat (strKey.hashNat mctx) seed rng.levelTwo 0 rng.fuel
          (bks.map fun p ↦ (p.1, p.2.length)) (bks.map Prod.snd).flatten))).isSome = true
    rw [hres]
    rfl
  obtain ⟨hc, hbuild⟩ := Option.isSome_iff_exists.mp hbuild_isSome
  refine ⟨rng, mctx, qctx, kvs, hc, needleHit, needleMiss,
    rfl, by decide, hnd, hbuild, ?_, ?_, ?_⟩
  · change hashMapLookupWithCtx strKey qctx needleHit
      (hashMapFromArrayNodup strKey rng mctx kvs) = some 7
    refine (hashMapLookup_fromArrayNodup_eq_some_iff strKey_isValid rng hnd hbuild
      qctx needleHit 7).mpr ⟨s1, by simp [kvs], ?_⟩
    rw [strKey_equiv_iff]
    simp [Slice.get, mctx, qctx, s1, needleHit]
  · change arrayMapLookup strKey qctx needleHit
      (arrayMapFromArrayNodup strKey mctx kvs) = some 7
    refine (arrayMapLookup_fromArrayNodup_eq_some_iff strKey_isValid hnd qctx needleHit 7).mpr
      ⟨s1, by simp [kvs], ?_⟩
    rw [strKey_equiv_iff]
    simp [Slice.get, mctx, qctx, s1, needleHit]
  · change hashMapLookupWithCtx strKey qctx needleMiss
      (hashMapFromArrayNodup strKey rng mctx kvs) = none
    rw [hashMap_lookup_eq_arrayMap_lookup strKey_isValid rng hnd hbuild qctx needleMiss]
    refine (arrayMapLookup_fromArrayNodup_eq_none_iff strKey_isValid hnd qctx needleMiss).mpr ?_
    intro p hp
    simp only [kvs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · cases h : strKey.equiv (mctx, s1) (qctx, needleMiss) with
      | false => rfl
      | true =>
        have he := (strKey_equiv_iff _ _).mp h
        simp [Slice.get, mctx, qctx, s1, needleMiss] at he
    · cases h : strKey.equiv (mctx, s2) (qctx, needleMiss) with
      | false => rfl
      | true =>
        have he := (strKey_equiv_iff _ _).mp h
        simp [Slice.get, mctx, qctx, s2, needleMiss] at he

end Papers.arxiv_2508_11443
