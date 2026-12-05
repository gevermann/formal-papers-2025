module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hagit Attiya, Constantin Enea, Enrique
   Román-Calvo, "Arbitration-Free Consistency is Available (and Vice Versa)", arXiv:2510.21304,
   https://arxiv.org/abs/2510.21304. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Basic

/-!
# Order Layers and Maximally-Layered Subsets

This module formalizes the order-theoretic layer definitions from Section 7 of Attiya, Enea, and
Román-Calvo, *Arbitration-Free Consistency is Available (and Vice Versa)* (`arXiv:2510.21304`).

## Main definitions

- `IsStrictChain`: a nonempty list of elements in `A` forming a strict chain under `R`.
- `layer`: the layer of an element `a ∈ A` under a strict partial order `R` on a finite set `A`,
  defined as the maximum length of a strict `R`-chain in `A` starting at `a` (maximal elements have
  layer `1`, strict predecessors of maximal elements have layer `2`, etc.).
- `topLayers`: the `k`-maximally layered subset `{ a ∈ A | (layer A R a : ℕ∞) ≤ k }` for any
  `k : ℕ∞` (`k = ⊤` yields all of `A`).

## Main results

- `topLayers_subset_eq`: for any finite strict partial order `(B, R)` and `A ⊆ B` containing
  `topLayers B R k`, `topLayers A R k = topLayers B R k` (combinatorial core of Lemma 7.11 and
  Step 2 of Lemma 8.2).
- `topLayers_insert_eq_of_gt`: when `R` is a strict total order on finite `B`, adding elements
  each exceeded by at least `k` elements of `A` does not alter `topLayers` (combinatorial core of
  Step 6 of Lemma 8.2).
- `layer_eq_one_of_maximal`: maximal elements have layer `1` and belong to `topLayers A R k` for
  all `k ≥ 1` (used in Step 4 of Lemma 8.2 and `.wr` edges).
- `card_topLayers_of_total`: cardinality and membership bounds for `topLayers` under a strict total
  order (used in Step 5 of Lemma 8.2).
-/

public section

namespace Papers.arxiv_2510_21304

universe u

variable {α : Type u}

/-- A strict `R`-chain inside `A` starting at `a` is a list `l` whose head is `a`, all of whose
elements lie in `A`, and whose consecutive pairs satisfy `R`. -/
def IsStrictChain (A : Set α) (R : α → α → Prop) (a : α) (l : List α) : Prop :=
  l.head? = some a ∧ (∀ x ∈ l, x ∈ A) ∧ l.IsChain R

/-- Strict chains under an irreflexive transitive relation have no duplicate elements. -/
theorem IsStrictChain.nodup {A : Set α} {R : α → α → Prop} {a : α} {l : List α}
    (hIrrefl : ∀ x ∈ A, ¬ R x x)
    (hTrans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, R x y → R y z → R x z)
    (hl : IsStrictChain A R a l) : l.Nodup := by
  rcases hl with ⟨_, hmem, hch⟩
  have hrel : ∀ (m : List α), (∀ z ∈ m, z ∈ A) → m.IsChain R → m.Pairwise R := by
    intro m
    induction m with
    | nil => intro _ _; exact List.Pairwise.nil
    | cons x xs ih =>
      intro hm hc
      cases xs with
      | nil => exact List.pairwise_singleton R x
      | cons y ys =>
        have hxA : x ∈ A := hm x (by simp)
        have hmem_tail : ∀ z ∈ y :: ys, z ∈ A := fun z hz ↦ hm z (List.mem_cons_of_mem x hz)
        have hch_xy : R x y := (List.isChain_cons_cons.mp hc).1
        have hch_tail : (y :: ys).IsChain R := (List.isChain_cons_cons.mp hc).2
        have hpw_tail : (y :: ys).Pairwise R := ih hmem_tail hch_tail
        refine List.Pairwise.cons ?_ hpw_tail
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hzys
        · exact hch_xy
        · have hyz : R y z := (List.pairwise_cons.mp hpw_tail).1 z hzys
          exact hTrans x hxA y (hmem_tail y (by simp)) z (hmem_tail z hz) hch_xy hyz
  exact (hrel l hmem hch).imp_of_mem
    (fun {x y} hx _ hxy heq ↦ by subst heq; exact hIrrefl x (hmem x hx) hxy)

/-- Every strict `R`-chain in a finite set `A` has length at most `hA.toFinset.card`. -/
theorem IsStrictChain.length_le_card {A : Set α} (hA : A.Finite) {R : α → α → Prop} {a : α}
    {l : List α} (hIrrefl : ∀ x ∈ A, ¬ R x x)
    (hTrans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, R x y → R y z → R x z)
    (hl : IsStrictChain A R a l) : l.length ≤ hA.toFinset.card := by
  classical
  have hnodup := hl.nodup hIrrefl hTrans
  have hsub : l.toFinset ⊆ hA.toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset]
    exact hl.2.1 x (List.mem_toFinset.mp hx)
  calc
    l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ hA.toFinset.card := Finset.card_le_card hsub

/-- The singleton list `[a]` is a strict `R`-chain starting at `a` whenever `a ∈ A`. -/
theorem isStrictChain_singleton {A : Set α} {R : α → α → Prop} {a : α} (ha : a ∈ A) :
    IsStrictChain A R a [a] := by
  refine ⟨rfl, ?_, List.isChain_singleton a⟩
  intro x hx
  simp only [List.mem_singleton] at hx
  exact hx ▸ ha

/-- The layer of `a` in `(A, R)`: the maximum length of a strict `R`-chain in `A` starting at `a`
(or `0` if `a ∉ A` or the set of lengths is unbounded). -/
noncomputable def layer (A : Set α) (R : α → α → Prop) (a : α) : ℕ :=
  sSup { n : ℕ | ∃ l : List α, IsStrictChain A R a l ∧ l.length = n }

/-- The set of lengths of strict `R`-chains in a finite strict partial order `(A, R)` is
bounded above. -/
theorem chainLengths_bddAbove {A : Set α} (hA : A.Finite) {R : α → α → Prop} (a : α)
    (hIrrefl : ∀ x ∈ A, ¬ R x x)
    (hTrans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, R x y → R y z → R x z) :
    BddAbove { n : ℕ | ∃ l : List α, IsStrictChain A R a l ∧ l.length = n } := by
  refine ⟨hA.toFinset.card, ?_⟩
  rintro n ⟨l, hl, rfl⟩
  exact hl.length_le_card hA hIrrefl hTrans

/-- Any strict `R`-chain in finite `(A, R)` starting at `a` has length at most `layer A R a`. -/
theorem IsStrictChain.length_le_layer {A : Set α} (hA : A.Finite) {R : α → α → Prop} {a : α}
    {l : List α} (hIrrefl : ∀ x ∈ A, ¬ R x x)
    (hTrans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, R x y → R y z → R x z)
    (hl : IsStrictChain A R a l) : l.length ≤ layer A R a :=
  le_csSup (chainLengths_bddAbove hA a hIrrefl hTrans) ⟨l, hl, rfl⟩

/-- Every `a ∈ A` in a finite strict partial order has `1 ≤ layer A R a`. -/
theorem one_le_layer {A : Set α} (hA : A.Finite) {R : α → α → Prop} {a : α}
    (hIrrefl : ∀ x ∈ A, ¬ R x x)
    (hTrans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, R x y → R y z → R x z)
    (ha : a ∈ A) : 1 ≤ layer A R a :=
  (isStrictChain_singleton ha).length_le_layer hA hIrrefl hTrans

/-- In a finite strict partial order `(A, R)`, every `a ∈ A` admits a longest strict `R`-chain of
length `layer A R a`. -/
theorem exists_max_chain {A : Set α} (hA : A.Finite) {R : α → α → Prop} {a : α}
    (hIrrefl : ∀ x ∈ A, ¬ R x x)
    (hTrans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, R x y → R y z → R x z)
    (ha : a ∈ A) : ∃ l : List α, IsStrictChain A R a l ∧ l.length = layer A R a := by
  have hne : { n : ℕ | ∃ l : List α, IsStrictChain A R a l ∧ l.length = n }.Nonempty :=
    ⟨1, [a], isStrictChain_singleton ha, rfl⟩
  exact Nat.sSup_mem hne (chainLengths_bddAbove hA a hIrrefl hTrans)

/-- Monotonicity of `layer` with respect to set inclusion: `A ⊆ B` implies
`layer A R a ≤ layer B R a`. -/
theorem layer_mono {A B : Set α} (hB : B.Finite) {R : α → α → Prop} {a : α}
    (hIrrefl : ∀ x ∈ B, ¬ R x x)
    (hTrans : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, R x y → R y z → R x z)
    (hAB : A ⊆ B) (ha : a ∈ A) : layer A R a ≤ layer B R a := by
  have hA := hB.subset hAB
  obtain ⟨l, hl, hlen⟩ := exists_max_chain hA
    (fun x hx ↦ hIrrefl x (hAB hx))
    (fun x hx y hy z hz ↦ hTrans x (hAB hx) y (hAB hy) z (hAB hz)) ha
  rw [← hlen]
  have hlB : IsStrictChain B R a l := ⟨hl.1, fun x hx ↦ hAB (hl.2.1 x hx), hl.2.2⟩
  exact hlB.length_le_layer hB hIrrefl hTrans

/-- If `a` is maximal in `(A, R)`, then `layer A R a = 1`. -/
theorem layer_eq_one_of_maximal {A : Set α} (hA : A.Finite) {R : α → α → Prop} {a : α}
    (hIrrefl : ∀ x ∈ A, ¬ R x x)
    (hTrans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, R x y → R y z → R x z)
    (ha : a ∈ A) (hmax : ∀ b ∈ A, ¬ R a b) : layer A R a = 1 := by
  apply le_antisymm
  · obtain ⟨l, hl, hlen⟩ := exists_max_chain hA hIrrefl hTrans ha
    rw [← hlen]
    cases l with
    | nil => simp [IsStrictChain] at hl
    | cons x xs =>
      have hx : x = a := Option.some.inj hl.1
      subst hx
      cases xs with
      | nil => simp
      | cons y ys =>
        have hxy : R x y := (List.isChain_cons_cons.mp hl.2.2).1
        have hyA : y ∈ A := hl.2.1 y (by simp)
        exact (hmax y hyA hxy).elim
  · exact one_le_layer hA hIrrefl hTrans ha

/-- Strict monotonicity of `layer` along `R`: if `R a b` for `a, b ∈ A`, then
`layer A R b + 1 ≤ layer A R a`. -/
theorem layer_lt_of_rel {A : Set α} (hA : A.Finite) {R : α → α → Prop} {a b : α}
    (hIrrefl : ∀ x ∈ A, ¬ R x x)
    (hTrans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, R x y → R y z → R x z)
    (ha : a ∈ A) (hb : b ∈ A) (hab : R a b) : layer A R b + 1 ≤ layer A R a := by
  obtain ⟨l, hl, hlen⟩ := exists_max_chain hA hIrrefl hTrans hb
  cases l with
  | nil => simp [IsStrictChain] at hl
  | cons x xs =>
    have hx : x = b := Option.some.inj hl.1
    subst hx
    have hcons : IsStrictChain A R a (a :: x :: xs) := by
      refine ⟨rfl, ?_, List.isChain_cons_cons.mpr ⟨hab, hl.2.2⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact ha
      · exact hl.2.1 z hzt
    have hle := hcons.length_le_layer hA hIrrefl hTrans
    simp only [List.length_cons] at hle hlen
    omega

/-- The `k`-maximally layered subset of `(A, R)` for `k : ℕ∞`: all elements of `A` of layer at
most `k`. When `k = ⊤`, this equals `A`; when `k = 0`, it is empty (on finite strict orders). -/
def topLayers (A : Set α) (R : α → α → Prop) (k : ℕ∞) : Set α :=
  { a ∈ A | (layer A R a : ℕ∞) ≤ k }

/-- Characterization of membership in `topLayers`. -/
theorem mem_topLayers_iff {A : Set α} {R : α → α → Prop} {k : ℕ∞} {a : α} :
    a ∈ topLayers A R k ↔ a ∈ A ∧ (layer A R a : ℕ∞) ≤ k := by rfl

/-- `topLayers A R k` is always a subset of `A`. -/
theorem topLayers_subset (A : Set α) (R : α → α → Prop) (k : ℕ∞) :
    topLayers A R k ⊆ A := fun _ h ↦ h.1

/-- Two relations that agree on `A` induce identical `topLayers A _ k`. -/
theorem topLayers_congr {A : Set α} {R₁ R₂ : α → α → Prop}
    (hR : ∀ a ∈ A, ∀ b ∈ A, R₁ a b ↔ R₂ a b) (k : ℕ∞) :
    topLayers A R₁ k = topLayers A R₂ k := by
  have hchain : ∀ a l', IsStrictChain A R₁ a l' ↔ IsStrictChain A R₂ a l' := by
    intro a l'
    have hch : ∀ m : List α, (∀ z ∈ m, z ∈ A) → (m.IsChain R₁ ↔ m.IsChain R₂) := by
      intro m hm
      rw [List.isChain_iff_getElem, List.isChain_iff_getElem]
      constructor <;> intro h idx hidx
      · exact (hR _ (hm _ (List.getElem_mem _)) _ (hm _ (List.getElem_mem _))).mp (h idx hidx)
      · exact (hR _ (hm _ (List.getElem_mem _)) _ (hm _ (List.getElem_mem _))).mpr (h idx hidx)
    constructor <;> rintro ⟨h1, h2, h3⟩
    · exact ⟨h1, h2, (hch l' h2).mp h3⟩
    · exact ⟨h1, h2, (hch l' h2).mpr h3⟩
  have hlayer : ∀ a, layer A R₁ a = layer A R₂ a := by
    intro a
    unfold layer
    congr 1
    ext n
    simp only [Set.mem_ofPred_eq, hchain]
  ext a
  simp only [topLayers, Set.mem_ofPred_eq, hlayer]

/-- For `k = ⊤`, `topLayers A R ⊤ = A`. -/
@[simp]
theorem topLayers_top (A : Set α) (R : α → α → Prop) :
    topLayers A R ⊤ = A := by
  ext a
  simp [topLayers]

/-- For `k = 0` on a finite strict partial order, `topLayers A R 0 = ∅`. -/
theorem topLayers_zero {A : Set α} (hA : A.Finite) {R : α → α → Prop}
    (hIrrefl : ∀ x ∈ A, ¬ R x x)
    (hTrans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, R x y → R y z → R x z) :
    topLayers A R 0 = ∅ := by
  ext a
  simp only [topLayers, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro ha hle
  have h1 := one_le_layer hA hIrrefl hTrans ha
  have h0 : layer A R a = 0 := by
    have : layer A R a ≤ 0 := by exact_mod_cast hle
    omega
  omega

/-- Every maximal element of `(A, R)` belongs to `topLayers A R k` whenever `1 ≤ k`. -/
theorem mem_topLayers_of_maximal {A : Set α} (hA : A.Finite) {R : α → α → Prop} {a : α} {k : ℕ∞}
    (hIrrefl : ∀ x ∈ A, ¬ R x x)
    (hTrans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, R x y → R y z → R x z)
    (ha : a ∈ A) (hmax : ∀ b ∈ A, ¬ R a b) (hk : 1 ≤ k) : a ∈ topLayers A R k := by
  refine ⟨ha, ?_⟩
  rw [layer_eq_one_of_maximal hA hIrrefl hTrans ha hmax]
  simpa using hk

/-- Every nonempty finite strict partial order `(A, R)` has a maximal element. -/
theorem exists_maximal_of_finite {A : Set α} (hA : A.Finite) {R : α → α → Prop}
    (hIrrefl : ∀ x ∈ A, ¬ R x x)
    (hTrans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, R x y → R y z → R x z)
    (hne : A.Nonempty) : ∃ m ∈ A, ∀ b ∈ A, ¬ R m b := by
  classical
  have hne' : hA.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, (Set.Finite.mem_toFinset hA).mpr ha⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image hA.toFinset (layer A R) hne'
  have hmA : m ∈ A := (Set.Finite.mem_toFinset hA).mp hm
  refine ⟨m, hmA, ?_⟩
  intro b hb hmb
  have hlt := layer_lt_of_rel hA hIrrefl hTrans hmA hb hmb
  have hle := hmin b ((Set.Finite.mem_toFinset hA).mpr hb)
  omega

/-- `topLayers A R k` is nonempty whenever `A` is nonempty and `1 ≤ k`. -/
theorem topLayers_nonempty {A : Set α} (hA : A.Finite) {R : α → α → Prop} {k : ℕ∞}
    (hIrrefl : ∀ x ∈ A, ¬ R x x)
    (hTrans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, R x y → R y z → R x z)
    (hne : A.Nonempty) (hk : 1 ≤ k) : (topLayers A R k).Nonempty := by
  obtain ⟨m, hmA, hmax⟩ := exists_maximal_of_finite hA hIrrefl hTrans hne
  exact ⟨m, mem_topLayers_of_maximal hA hIrrefl hTrans hmA hmax hk⟩

/-- `topLayers` is upward-closed under `R`. -/
theorem topLayers_upward_closed {A : Set α} (hA : A.Finite) {R : α → α → Prop} {k : ℕ∞}
    (hIrrefl : ∀ x ∈ A, ¬ R x x)
    (hTrans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, R x y → R y z → R x z)
    {a b : α} (ha : a ∈ topLayers A R k) (hb : b ∈ A) (hab : R a b) :
    b ∈ topLayers A R k := by
  refine ⟨hb, ?_⟩
  have hlt := layer_lt_of_rel hA hIrrefl hTrans ha.1 hb hab
  have hle : (layer A R b : ℕ∞) ≤ (layer A R a : ℕ∞) := by
    exact_mod_cast (show layer A R b ≤ layer A R a by omega)
  exact hle.trans ha.2

/-- Helper: in any strict `R`-chain `l`, every element at index `i` relates via `R` to every
element at index `j > i`. -/
private theorem isChain_rel_of_lt {A : Set α} {R : α → α → Prop} {l : List α}
    (hmem : ∀ x ∈ l, x ∈ A)
    (hTrans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, R x y → R y z → R x z)
    (hch : l.IsChain R) {i j : ℕ} (hij : i < j) (hj : j < l.length) :
    R (l[i]'(Nat.lt_trans hij hj)) (l[j]'hj) := by
  have hstep := List.isChain_iff_getElem.mp hch
  induction j generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases hik : i = k
    · subst hik
      exact hstep i hj
    · have hik' : i < k := by omega
      have hk : k < l.length := by omega
      have h₁ := ih hik' hk
      have h₂ := hstep k hj
      exact hTrans _ (hmem _ (List.getElem_mem _)) _ (hmem _ (List.getElem_mem _))
        _ (hmem _ (List.getElem_mem _)) h₁ h₂

/-- Helper: joining a prefix of a strict `R`-chain with another strict `R`-chain starting at the
splice point yields a strict `R`-chain. -/
private theorem isChain_take_append {R : α → α → Prop} {l l' : List α} {j : ℕ}
    (hj : j < l.length) (hch : l.IsChain R) (hch' : l'.IsChain R)
    (hhead : l'.head? = some (l[j]'hj)) :
    (l.take j ++ l').IsChain R := by
  cases l' with
  | nil => simp at hhead
  | cons b bs =>
    have hb : b = l[j]'hj := Option.some.inj hhead
    subst hb
    induction j generalizing l with
    | zero => simpa using hch'
    | succ k ih =>
      cases l with
      | nil => simp at hj
      | cons x xs =>
        cases k with
        | zero =>
          cases xs with
          | nil => simp at hj
          | cons y ys =>
            simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
            have hxy : R x y := (List.isChain_cons_cons.mp hch).1
            simpa using List.isChain_cons_cons.mpr ⟨hxy, hch'⟩
        | succ m =>
          cases xs with
          | nil => simp at hj
          | cons y ys =>
            simp only [List.take_succ_cons, List.cons_append]
            have hxy : R x y := (List.isChain_cons_cons.mp hch).1
            have hch_xs : (y :: ys).IsChain R := (List.isChain_cons_cons.mp hch).2
            have hrec := ih (l := y :: ys) (by simpa using hj) hch_xs hch' rfl
            simpa [List.take_succ_cons, List.cons_append] using
              List.isChain_cons_cons.mpr ⟨hxy, hrec⟩

/-- **Core combinatorial engine (Lemma 7.11 and Step 2 of Lemma 8.2)**:
If `A ⊆ B` in a finite strict partial order `(B, R)` and `topLayers B R k ⊆ A`, then
`topLayers A R k = topLayers B R k`. -/
theorem topLayers_subset_eq {A B : Set α} (hB : B.Finite) {R : α → α → Prop}
    (hIrrefl : ∀ x ∈ B, ¬ R x x)
    (hTrans : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, R x y → R y z → R x z)
    (k : ℕ∞) (hAB : A ⊆ B) (hTop : topLayers B R k ⊆ A) :
    topLayers A R k = topLayers B R k := by
  cases k with
  | top =>
    have hBA : B ⊆ A := by simpa [topLayers_top] using hTop
    have hEq : A = B := Set.Subset.antisymm hAB hBA
    subst hEq
    simp
  | coe n =>
    have hA := hB.subset hAB
    have hIrreflA : ∀ x ∈ A, ¬ R x x := fun x hx ↦ hIrrefl x (hAB hx)
    have hTransA : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, R x y → R y z → R x z :=
      fun x hx y hy z hz ↦ hTrans x (hAB hx) y (hAB hy) z (hAB hz)
    ext a
    constructor
    · rintro ⟨haA, hla⟩
      have hla' : layer A R a ≤ n := by exact_mod_cast hla
      refine ⟨hAB haA, ?_⟩
      by_contra hgt
      have hgt' : n < layer B R a := by
        have : ¬ layer B R a ≤ n := by exact_mod_cast hgt
        omega
      obtain ⟨l, hl, hlen⟩ := exists_max_chain hB hIrrefl hTrans (hAB haA)
      -- Consider the suffix of `l` of length `n`, starting at index `s = l.length - n ≥ 1`.
      set s := l.length - n with hs_def
      have hs_pos : 1 ≤ s := by omega
      have hs_le : s ≤ l.length := Nat.sub_le _ _
      -- Every element at index `j ≥ s` in `l` has layer in `B` at most `l.length - j ≤ n`.
      have hdrop_mem : ∀ x ∈ l.drop s, x ∈ A := by
        intro x hx
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
        have hlen_drop : (l.drop s).length = l.length - s := List.length_drop
        have hj : s + idx < l.length := by omega
        have hget : (l.drop s)[idx]'hidx = l[s + idx]'hj := List.getElem_drop
        rw [hget]
        apply hTop
        refine ⟨hl.2.1 _ (List.getElem_mem hj), ?_⟩
        suffices hlay : layer B R (l[s + idx]'hj) ≤ n by exact_mod_cast hlay
        obtain ⟨l', hl', hlen'⟩ := exists_max_chain hB hIrrefl hTrans
          (hl.2.1 _ (List.getElem_mem hj))
        have hjoin_ch : (l.take (s + idx) ++ l').IsChain R :=
          isChain_take_append hj hl.2.2 hl'.2.2 hl'.1
        have hjoin_head : (l.take (s + idx) ++ l').head? = some a := by
          have hne : l.take (s + idx) ≠ [] := by
            intro hnil
            have : (l.take (s + idx)).length = 0 := by rw [hnil]; rfl
            rw [List.length_take] at this
            omega
          rw [List.head?_append_of_ne_nil _ hne]
          cases l with
          | nil => simp at hj
          | cons y ys =>
            have hs_ne : s + idx ≠ 0 := by omega
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hs_ne
            rw [hm, List.take_succ_cons]
            exact hl.1
        have hjoin_mem : ∀ z ∈ l.take (s + idx) ++ l', z ∈ B := by
          intro z hz
          rcases List.mem_append.mp hz with hz1 | hz2
          · exact hl.2.1 z (List.mem_of_mem_take hz1)
          · exact hl'.2.1 z hz2
        have hjoin : IsStrictChain B R a (l.take (s + idx) ++ l') :=
          ⟨hjoin_head, hjoin_mem, hjoin_ch⟩
        have hle := hjoin.length_le_layer hB hIrrefl hTrans
        rw [List.length_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj), hlen',
          ← hlen] at hle
        omega
      -- Now `a :: l.drop s` is a strict `R`-chain in `A` starting at `a` of length `n + 1`.
      have hchainA : IsStrictChain A R a (a :: l.drop s) := by
        refine ⟨rfl, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact haA
          · exact hdrop_mem x hx'
        · cases hdrop : l.drop s with
          | nil => exact List.isChain_singleton a
          | cons y ys =>
            have hdrop_ch : (y :: ys).IsChain R := by
              rw [← hdrop]
              exact hl.2.2.drop s
            refine List.isChain_cons_cons.mpr ⟨?_, hdrop_ch⟩
            have hs_lt : s < l.length := by
              have : (l.drop s).length = (y :: ys).length := by rw [hdrop]
              simp only [List.length_drop, List.length_cons] at this
              omega
            have hl0 : l[0]'(by omega) = a := by
              cases l with
              | nil => simp at hs_lt
              | cons z zs =>
                simpa using Option.some.inj hl.1
            have hy : y = l[s]'hs_lt := by
              have h0 : (l.drop s)[0]'(by rw [hdrop]; simp) = y := by simp [hdrop]
              simp only [List.getElem_drop, Nat.add_zero] at h0
              exact h0.symm
            rw [← hl0, hy]
            exact isChain_rel_of_lt hl.2.1 hTrans hl.2.2 (by omega) hs_lt
      have hleA := hchainA.length_le_layer hA hIrreflA hTransA
      rw [List.length_cons, List.length_drop] at hleA
      omega
    · intro hb
      refine ⟨hTop hb, ?_⟩
      have hmono := layer_mono hB hIrrefl hTrans hAB (hTop hb)
      exact le_trans (by exact_mod_cast hmono) hb.2

/-- Helper: any finite set `S` totally ordered by an irreflexive transitive relation `R` can be
sorted into a strict `R`-chain of length `S.card`. -/
private theorem exists_chain_of_finset_total {B : Set α} {R : α → α → Prop}
    (hIrrefl : ∀ x ∈ B, ¬ R x x)
    (hTrans : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, R x y → R y z → R x z)
    (hTotal : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → R x y ∨ R y x)
    (S : Finset α) (hSB : (S : Set α) ⊆ B) :
    ∃ l : List α, l.length = S.card ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧ l.IsChain R := by
  classical
  induction hcard : S.card generalizing S with
  | zero =>
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    exact ⟨[], rfl, by simp, List.isChain_nil⟩
  | succ m ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSfin : (S : Set α).Finite := S.finite_toSet
    have hIrreflS : ∀ x ∈ (S : Set α), ¬ R x x := fun x hx ↦ hIrrefl x (hSB hx)
    have hTransS : ∀ x ∈ (S : Set α), ∀ y ∈ (S : Set α), ∀ z ∈ (S : Set α),
        R x y → R y z → R x z :=
      fun x hx y hy z hz ↦ hTrans x (hSB hx) y (hSB hy) z (hSB hz)
    -- Find an `R`-minimal element `a ∈ S` (maximal under the reversed relation `fun x y ↦ R y x`).
    obtain ⟨a, haS, hmin⟩ := exists_maximal_of_finite hSfin
      (R := fun x y ↦ R y x) hIrreflS
      (fun x hx y hy z hz h₁ h₂ ↦ hTransS z hz y hy x hx h₂ h₁)
      (by rwa [Finset.coe_nonempty])
    have haS' : a ∈ S := haS
    set S' := S.erase a
    have hS'card : S'.card = m := by
      rw [Finset.card_erase_of_mem haS', hcard]
      omega
    have hS'B : (S' : Set α) ⊆ B := fun x hx ↦ hSB (Finset.erase_subset a S hx)
    obtain ⟨l, hlen, hmem, hch⟩ := ih S' hS'B hS'card
    refine ⟨a :: l, by simp [hlen], ?_, ?_⟩
    · intro x
      rw [List.mem_cons, hmem, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, hx⟩)
        · exact haS'
        · exact hx
      · intro hx
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr ⟨hxa, hx⟩
    · cases l with
      | nil => exact List.isChain_singleton a
      | cons b bs =>
        refine List.isChain_cons_cons.mpr ⟨?_, hch⟩
        have hbS' : b ∈ S' := (hmem b).mp (by simp)
        have hbne : a ≠ b := (Finset.mem_erase.mp hbS').1.symm
        have hbS : b ∈ (S : Set α) := Finset.erase_subset a S hbS'
        rcases hTotal a (hSB haS) b (hSB hbS) hbne with hab | hba
        · exact hab
        · exact (hmin b hbS hba).elim

/-- In a finite strict total order `(B, R)`, if `a ∈ B` has `S ⊆ B` strictly above it (`∀ s ∈ S,
R a s`), then `S.card + 1 ≤ layer B R a`. -/
theorem card_add_one_le_layer_of_total {B : Set α} (hB : B.Finite) {R : α → α → Prop}
    (hIrrefl : ∀ x ∈ B, ¬ R x x)
    (hTrans : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, R x y → R y z → R x z)
    (hTotal : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → R x y ∨ R y x)
    {a : α} (ha : a ∈ B) (S : Finset α) (hSB : (S : Set α) ⊆ B) (hgt : ∀ s ∈ S, R a s) :
    S.card + 1 ≤ layer B R a := by
  obtain ⟨l, hlen, hmem, hch⟩ := exists_chain_of_finset_total hIrrefl hTrans hTotal S hSB
  have hchain : IsStrictChain B R a (a :: l) := by
    refine ⟨rfl, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact hSB ((hmem x).mp hx')
    · cases l with
      | nil => exact List.isChain_singleton a
      | cons b bs =>
        exact List.isChain_cons_cons.mpr ⟨hgt b ((hmem b).mp (by simp)), hch⟩
  have hle := hchain.length_le_layer hB hIrrefl hTrans
  rw [List.length_cons, hlen] at hle
  exact hle

/-- **Core combinatorial engine for Step 6 of Lemma 8.2 (`layer_bound_implies_vacuous`)**:
In a finite strict total order `(B, R)`, if `A ⊆ B` and every element `x ∈ B \ A` has a finite set
`S ⊆ A` of elements strictly greater than `x` in `R` with `(k : ℕ∞) ≤ S.card`, then
`topLayers B R k = topLayers A R k`. -/
theorem topLayers_insert_eq_of_gt {A B : Set α} (hB : B.Finite) {R : α → α → Prop}
    (hIrrefl : ∀ x ∈ B, ¬ R x x)
    (hTrans : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, R x y → R y z → R x z)
    (hTotal : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → R x y ∨ R y x)
    (k : ℕ∞) (hAB : A ⊆ B)
    (hExceed : ∀ x ∈ B, x ∉ A →
      ∃ S : Finset α, (S : Set α) ⊆ A ∧ (∀ s ∈ S, R x s) ∧ k ≤ (S.card : ℕ∞)) :
    topLayers B R k = topLayers A R k := by
  symm
  apply topLayers_subset_eq hB hIrrefl hTrans k hAB
  intro x ⟨hxB, hlay⟩
  by_contra hxA
  obtain ⟨S, hSA, hgt, hkS⟩ := hExceed x hxB hxA
  have hle := card_add_one_le_layer_of_total hB hIrrefl hTrans hTotal hxB S (hSA.trans hAB) hgt
  cases k with
  | top =>
    exact absurd hkS (not_le_of_gt (ENat.natCast_lt_top S.card))
  | coe n =>
    have hnS : n ≤ S.card := by exact_mod_cast hkS
    have hxn : layer B R x ≤ n := by exact_mod_cast hlay
    omega

/-- In a finite strict total order `(B, R)`, if `x ∈ B` does not belong to `topLayers B R n` (for
finite `n : ℕ`), then `(topLayers B R n).ncard = n`. -/
theorem ncard_topLayers_eq_of_not_mem {B : Set α} (hB : B.Finite) {R : α → α → Prop}
    (hIrrefl : ∀ x ∈ B, ¬ R x x)
    (hTrans : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, R x y → R y z → R x z)
    (hTotal : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → R x y ∨ R y x)
    {n : ℕ} {x : α} (hxB : x ∈ B) (hxNot : x ∉ topLayers B R n) :
    (topLayers B R n).ncard = n := by
  classical
  obtain ⟨l, hlen, hmem, hch⟩ := exists_chain_of_finset_total hIrrefl hTrans hTotal hB.toFinset
    (by intro y hy; exact (Set.Finite.mem_toFinset hB).mp hy)
  have hmemB : ∀ y, y ∈ l ↔ y ∈ B := fun y ↦ (hmem y).trans (Set.Finite.mem_toFinset hB)
  have hnodup : l.Nodup := by
    have hpw : l.Pairwise R := by
      cases l with
      | nil => exact List.Pairwise.nil
      | cons z zs =>
        have hl' : IsStrictChain B R z (z :: zs) :=
          ⟨rfl, fun y hy ↦ (hmemB y).mp hy, hch⟩
        have hnd := hl'.nodup hIrrefl hTrans
        exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
          isChain_rel_of_lt (fun y hy ↦ (hmemB y).mp hy) hTrans hch hij hj
    exact hpw.imp_of_mem fun {u v} hu _ huv heq ↦ by
      subst heq; exact hIrrefl u ((hmemB u).mp hu) huv
  -- For any `l[i]`, `layer B R l[i] = l.length - i`.
  have hlayer_idx : ∀ (i : ℕ) (hi : i < l.length), layer B R (l[i]'hi) = l.length - i := by
    intro i hi
    apply le_antisymm
    · obtain ⟨c, hc, hclen⟩ :=
        exists_max_chain hB hIrrefl hTrans ((hmemB _).mp (List.getElem_mem hi))
      rw [← hclen]
      have hc_nd := hc.nodup hIrrefl hTrans
      have hc_sub : c.toFinset ⊆ (l.drop i).toFinset := by
        intro y hy
        rw [List.mem_toFinset] at hy ⊢
        have hyB := hc.2.1 y hy
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hmemB y).mpr hyB)
        have hij : i ≤ j := by
          by_contra hlt
          have hji : j < i := by omega
          have hrel_ji : R (l[j]'hj) (l[i]'hi) :=
            isChain_rel_of_lt (fun z hz ↦ (hmemB z).mp hz) hTrans hch hji hi
          obtain ⟨k, hk, hck⟩ := List.mem_iff_getElem.mp hy
          cases k with
          | zero =>
            have h0 : c[0]'hk = l[i]'hi := by
              cases c with
              | nil => simp at hk
              | cons u us => simpa using Option.some.inj hc.1
            rw [h0] at hck
            exact hIrrefl _ ((hmemB _).mp (List.getElem_mem hi)) (hck ▸ hrel_ji)
          | succ m =>
            have h0 : c[0]'(by omega) = l[i]'hi := by
              cases c with
              | nil => simp at hk
              | cons u us => simpa using Option.some.inj hc.1
            have hrel_ij : R (l[i]'hi) (l[j]'hj) := by
              rw [← h0, ← hck]
              exact isChain_rel_of_lt hc.2.1 hTrans hc.2.2 (by omega) hk
            exact hIrrefl _ ((hmemB _).mp (List.getElem_mem hi))
              (hTrans _ ((hmemB _).mp (List.getElem_mem hi))
                _ ((hmemB _).mp (List.getElem_mem hj))
                _ ((hmemB _).mp (List.getElem_mem hi)) hrel_ij hrel_ji)
        have hdrop : l[j]'hj = (l.drop i)[j - i]'(by rw [List.length_drop]; omega) := by
          rw [List.getElem_drop]
          congr 1
          omega
        rw [hdrop]
        exact List.getElem_mem _
      calc
        c.length = c.toFinset.card := (List.toFinset_card_of_nodup hc_nd).symm
        _ ≤ (l.drop i).toFinset.card := Finset.card_le_card hc_sub
        _ = (l.drop i).length := List.toFinset_card_of_nodup hnodup.drop
        _ = l.length - i := List.length_drop
    · have hdrop_ch : IsStrictChain B R (l[i]'hi) (l.drop i) := by
        refine ⟨?_, fun y hy ↦ (hmemB y).mp (List.mem_of_mem_drop hy), hch.drop i⟩
        rw [List.head?_drop, List.getElem?_eq_getElem hi]
      have hle := hdrop_ch.length_le_layer hB hIrrefl hTrans
      rwa [List.length_drop] at hle
  -- Since `x ∉ topLayers B R n`, `n < l.length`.
  have hn_lt : n < l.length := by
    obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp ((hmemB x).mpr hxB)
    have hgt : ¬ (layer B R (l[ix]'hix) : ℕ∞) ≤ (n : ℕ∞) := fun h ↦ hxNot ⟨hxB, h⟩
    have hgt' : n < layer B R (l[ix]'hix) := by
      have : ¬ layer B R (l[ix]'hix) ≤ n := by exact_mod_cast hgt
      omega
    rw [hlayer_idx ix hix] at hgt'
    omega
  -- Show `topLayers B R n = (l.drop (l.length - n)).toFinset`.
  have htop_eq : topLayers B R n = ((l.drop (l.length - n)).toFinset : Set α) := by
    ext y
    simp only [topLayers, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨hyB, hylay⟩
      have hylay' : layer B R y ≤ n := by exact_mod_cast hylay
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hmemB y).mpr hyB)
      rw [hlayer_idx j hj] at hylay'
      have hge : l.length - n ≤ j := by omega
      have hdrop : l[j]'hj = (l.drop (l.length - n))[j - (l.length - n)]'(by
          rw [List.length_drop]; omega) := by
        rw [List.getElem_drop]
        congr 1
        omega
      rw [hdrop]
      exact List.getElem_mem _
    · intro hy
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
      have hk' : l.length - n + k < l.length := by
        rw [List.length_drop] at hk; omega
      have hget : (l.drop (l.length - n))[k]'hk = l[l.length - n + k]'hk' := List.getElem_drop
      rw [hget]
      refine ⟨(hmemB _).mp (List.getElem_mem hk'), ?_⟩
      rw [hlayer_idx (l.length - n + k) hk']
      exact_mod_cast (show l.length - (l.length - n + k) ≤ n by omega)
  rw [htop_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup.drop, List.length_drop]
  omega

/-- **Step 5 cardinality lemma**: In a finite strict total order `(B, R)`, if `x ∈ B` is NOT in
`topLayers B R k` and `topLayers B R k ⊆ T` for a finite set `T`, then `k ≤ T.ncard` (in particular
`k ≠ ⊤`!). -/
theorem layerBound_le_ncard_of_not_mem {B T : Set α} (hB : B.Finite) (hT : T.Finite)
    {R : α → α → Prop}
    (hIrrefl : ∀ x ∈ B, ¬ R x x)
    (hTrans : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, R x y → R y z → R x z)
    (hTotal : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → R x y ∨ R y x)
    {k : ℕ∞} {x : α} (hxB : x ∈ B) (hxNot : x ∉ topLayers B R k)
    (hSub : topLayers B R k ⊆ T) : k ≤ (T.ncard : ℕ∞) := by
  cases k with
  | top =>
    rw [topLayers_top] at hxNot
    exact (hxNot hxB).elim
  | coe n =>
    have hcard := ncard_topLayers_eq_of_not_mem hB hIrrefl hTrans hTotal hxB hxNot
    have hle : (topLayers B R n).ncard ≤ T.ncard := Set.ncard_le_ncard hSub hT
    rw [hcard] at hle
    exact_mod_cast hle

end Papers.arxiv_2510_21304
