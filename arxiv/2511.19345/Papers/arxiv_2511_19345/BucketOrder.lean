module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Aledo, Concepción Domínguez, Juan
   de Dios Jaime-Alcántara, Mercedes Landete, "An optimization-based approach to ranking
   aggregation with weak order outputs", arXiv:2511.19345, https://arxiv.org/abs/2511.19345.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2511_19345.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Quotient
import Mathlib.Order.Antisymmetrization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bucket Orders and Equivalences with Weak Orders

This module formalizes ordered bucket partitions (`BucketOrder n`) on `Fin n` from `Sec:OBOP`,
bridges them to unordered finite partitions (`Finpartition`) and positive integer compositions
(`Composition n`), and proves their exact mutual inverse correspondence with feasible binary
precedence-or-tie matrices (`IsWeakOrderFeasible`) via `Antisymmetrization`.

## Main declarations

* `Papers.arxiv_2511_19345.BucketOrder`: ordered partitions `(B₁, …, B_p)` of `Fin n` into
  nonempty, pairwise disjoint finite sets covering `Finset.univ`.
* `Papers.arxiv_2511_19345.BucketOrder.bucketIdx`,
  `Papers.arxiv_2511_19345.BucketOrder.ofSurjective`: computable bucket-index projection and
  constructor from surjective maps `Fin n → Fin p`.
* `Papers.arxiv_2511_19345.BucketOrder.toFinpartition`,
  `Papers.arxiv_2511_19345.BucketOrder.toComposition`: bridges to `Finpartition` and
  `Composition n`.
* `Papers.arxiv_2511_19345.BucketOrder.toWeakOrderMatrix`,
  `Papers.arxiv_2511_19345.BucketOrder.ofWeakOrderFeasible`: canonical bijection between bucket
  orders and off-diagonal equivalence classes of feasible weak-order matrices.

## Source correspondence

* `arXiv:2511.19345`, `main.tex` §2 (`\label{sec:IPF}`, L321–351) and §3 (`\label{Sec:OBOP}`,
  L366–371).

## Formalization Notes

None in the sections covered by this module.
-/

namespace Papers.arxiv_2511_19345

open scoped BigOperators Finset

public section

/-- A bucket order on `Fin n` is an ordered partition `(B₁, …, B_p)` of `Fin n` into `numBuckets`
nonempty, pairwise disjoint finite sets whose union is `Finset.univ`. -/
structure BucketOrder (n : ℕ) where
  /-- Number `p` of nonempty buckets in the ordered partition. -/
  numBuckets : ℕ
  /-- Ordered family of buckets `B_u ⊆ Fin n`. -/
  buckets : Fin numBuckets → Finset (Fin n)
  /-- Every bucket is nonempty. -/
  nonempty_bucket : ∀ u : Fin numBuckets, (buckets u).Nonempty
  /-- Distinct buckets are disjoint. -/
  pairwise_disjoint : Pairwise fun u v ↦ Disjoint (buckets u) (buckets v)
  /-- The union of all buckets covers `Fin n`. -/
  biUnion_buckets : Finset.univ.biUnion buckets = Finset.univ

/-- Extensionality for `BucketOrder`: two bucket orders are equal iff they have the same number of
buckets and identical buckets at each position. -/
@[ext]
theorem BucketOrder.ext {n : ℕ} {B₁ B₂ : BucketOrder n}
    (hnum : B₁.numBuckets = B₂.numBuckets)
    (hb : ∀ (u : ℕ) (hu₁ : u < B₁.numBuckets) (hu₂ : u < B₂.numBuckets),
      B₁.buckets ⟨u, hu₁⟩ = B₂.buckets ⟨u, hu₂⟩) : B₁ = B₂ := by
  cases B₁ with
  | mk p₁ b₁ hne₁ hdisj₁ hcov₁ =>
    cases B₂ with
    | mk p₂ b₂ hne₂ hdisj₂ hcov₂ =>
      simp only at hnum
      subst hnum
      congr
      funext u
      exact hb u.1 u.2 u.2

/-- Every item `r : Fin n` belongs to a unique bucket of `B`. -/
theorem BucketOrder.existsUnique_mem_buckets {n : ℕ} (B : BucketOrder n) (r : Fin n) :
    ∃! u : Fin B.numBuckets, r ∈ B.buckets u := by
  have hmem : r ∈ Finset.univ.biUnion B.buckets := by
    rw [B.biUnion_buckets]; exact Finset.mem_univ r
  rcases Finset.mem_biUnion.1 hmem with ⟨u, _, hru⟩
  refine ⟨u, hru, fun v hrv ↦ ?_⟩
  by_contra huv
  exact Finset.disjoint_left.1 (B.pairwise_disjoint huv) hrv hru

private lemma filter_buckets_nonempty {n : ℕ} (B : BucketOrder n) (r : Fin n) :
    (Finset.univ.filter fun u : Fin B.numBuckets ↦ r ∈ B.buckets u).Nonempty := by
  rcases B.existsUnique_mem_buckets r with ⟨u, hu, _⟩
  exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩⟩

/-- Computable bucket index of item `r` in a bucket order `B`. -/
def BucketOrder.bucketIdx {n : ℕ} (B : BucketOrder n) (r : Fin n) : Fin B.numBuckets :=
  (Finset.univ.filter fun u : Fin B.numBuckets ↦ r ∈ B.buckets u).min'
    (filter_buckets_nonempty B r)

theorem BucketOrder.mem_buckets_bucketIdx {n : ℕ} (B : BucketOrder n) (r : Fin n) :
    r ∈ B.buckets (B.bucketIdx r) := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun u : Fin B.numBuckets ↦ r ∈ B.buckets u)
    (filter_buckets_nonempty B r)
  exact (Finset.mem_filter.1 hmem).2

@[simp]
theorem BucketOrder.mem_buckets_iff_bucketIdx_eq {n : ℕ} (B : BucketOrder n) (r : Fin n)
    (u : Fin B.numBuckets) : r ∈ B.buckets u ↔ B.bucketIdx r = u := by
  constructor
  · intro hru
    exact (B.existsUnique_mem_buckets r).unique (B.mem_buckets_bucketIdx r) hru
  · rintro rfl
    exact B.mem_buckets_bucketIdx r

theorem BucketOrder.buckets_eq_filter {n : ℕ} (B : BucketOrder n) (u : Fin B.numBuckets) :
    B.buckets u = Finset.univ.filter fun r : Fin n ↦ B.bucketIdx r = u := by
  ext r
  simp

/-- The bucket-index assignment of a bucket order is surjective onto `Fin B.numBuckets`. -/
theorem BucketOrder.bucketIdx_surjective {n : ℕ} (B : BucketOrder n) :
    Function.Surjective B.bucketIdx := by
  intro u
  rcases B.nonempty_bucket u with ⟨r, hru⟩
  exact ⟨r, (B.mem_buckets_iff_bucketIdx_eq r u).1 hru⟩

/-- The sum of bucket cardinalities equals `n`. -/
theorem BucketOrder.sum_card_buckets {n : ℕ} (B : BucketOrder n) :
    ∑ u : Fin B.numBuckets, #(B.buckets u) = n := by
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin B.numBuckets))) B.buckets :=
    fun u _ v _ huv ↦ B.pairwise_disjoint huv
  have hcard := Finset.card_biUnion hdisj
  rw [B.biUnion_buckets, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.symm

/-- On at least one item (`0 < n`), every bucket order has at least one bucket (`1 ≤ p`). -/
theorem BucketOrder.one_le_numBuckets {n : ℕ} [NeZero n] (B : BucketOrder n) :
    1 ≤ B.numBuckets := by
  rcases B.existsUnique_mem_buckets ⟨0, NeZero.pos n⟩ with ⟨u, _, _⟩
  have hu := u.2
  omega

/-- Every bucket order on `Fin n` has at most `n` buckets (`p ≤ n`). -/
theorem BucketOrder.numBuckets_le {n : ℕ} (B : BucketOrder n) : B.numBuckets ≤ n := by
  calc
    B.numBuckets = ∑ _u : Fin B.numBuckets, 1 := by simp
    _ ≤ ∑ u : Fin B.numBuckets, #(B.buckets u) :=
      Finset.sum_le_sum fun u _ ↦ Finset.card_pos.2 (B.nonempty_bucket u)
    _ = n := B.sum_card_buckets

/-- Construct a `BucketOrder n` from any surjective bucket-index map `idx : Fin n → Fin p`. -/
@[expose]
def BucketOrder.ofSurjective {n p : ℕ} (idx : Fin n → Fin p)
    (hsurj : Function.Surjective idx) : BucketOrder n where
  numBuckets := p
  buckets u := Finset.univ.filter fun r : Fin n ↦ idx r = u
  nonempty_bucket u := by
    rcases hsurj u with ⟨r, hr⟩
    exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, hr⟩⟩
  pairwise_disjoint u v huv := by
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hru hrv
    have h1 := (Finset.mem_filter.1 hru).2
    have h2 := (Finset.mem_filter.1 hrv).2
    exact huv (h1.symm.trans h2)
  biUnion_buckets := by
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    exact ⟨idx r, rfl⟩

@[simp]
theorem BucketOrder.numBuckets_ofSurjective {n p : ℕ} (idx : Fin n → Fin p)
    (hsurj : Function.Surjective idx) :
    (BucketOrder.ofSurjective idx hsurj).numBuckets = p := by rfl

@[simp]
theorem BucketOrder.buckets_ofSurjective {n p : ℕ} (idx : Fin n → Fin p)
    (hsurj : Function.Surjective idx) (u : Fin p) :
    (BucketOrder.ofSurjective idx hsurj).buckets u =
      Finset.univ.filter fun r : Fin n ↦ idx r = u := by rfl

@[simp]
theorem BucketOrder.bucketIdx_ofSurjective {n p : ℕ} (idx : Fin n → Fin p)
    (hsurj : Function.Surjective idx) (r : Fin n) :
    (BucketOrder.ofSurjective idx hsurj).bucketIdx r = idx r :=
  ((BucketOrder.ofSurjective idx hsurj).mem_buckets_iff_bucketIdx_eq r (idx r)).1
    (by simp [BucketOrder.ofSurjective])

@[simp]
theorem BucketOrder.ofSurjective_bucketIdx {n : ℕ} (B : BucketOrder n) :
    BucketOrder.ofSurjective B.bucketIdx B.bucketIdx_surjective = B := by
  refine BucketOrder.ext rfl fun u hu₁ hu₂ ↦ ?_
  have heq : (⟨u, hu₁⟩ : Fin B.numBuckets) = ⟨u, hu₂⟩ := rfl
  dsimp [BucketOrder.ofSurjective]
  rw [heq, B.buckets_eq_filter]

/-- Underlying unordered `Finpartition` of `Finset.univ : Finset (Fin n)` induced by forgetting
the linear order of the buckets. -/
def BucketOrder.toFinpartition {n : ℕ} (B : BucketOrder n) :
    Finpartition (Finset.univ : Finset (Fin n)) where
  parts := Finset.univ.image B.buckets
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro s hs t ht hst
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hs) with ⟨u, _, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 ht) with ⟨v, _, rfl⟩
    have huv : u ≠ v := fun h ↦ hst (congrArg B.buckets h)
    exact B.pairwise_disjoint huv
  sup_parts := by
    rw [Finset.sup_image, Function.id_comp, ← B.biUnion_buckets]
    ext r
    simp
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨u, hu⟩
    exact (B.nonempty_bucket u).ne_empty hu

@[simp]
theorem BucketOrder.card_parts_toFinpartition {n : ℕ} (B : BucketOrder n) :
    #B.toFinpartition.parts = B.numBuckets := by
  have hinj : Function.Injective B.buckets := by
    intro u v huv
    by_contra hne
    rcases B.nonempty_bucket u with ⟨r, hru⟩
    have hrv : r ∈ B.buckets v := huv ▸ hru
    exact Finset.disjoint_left.1 (B.pairwise_disjoint hne) hru hrv
  change #(Finset.univ.image B.buckets) = B.numBuckets
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Underlying `Composition n` recording the ordered sequence of positive bucket cardinalities
`(|B₁|, …, |B_p|)` summing to `n`. -/
def BucketOrder.toComposition {n : ℕ} (B : BucketOrder n) : Composition n where
  blocks := List.ofFn fun u : Fin B.numBuckets ↦ #(B.buckets u)
  blocks_pos := by
    intro i hi
    rcases List.mem_ofFn.1 hi with ⟨u, rfl⟩
    exact Finset.card_pos.2 (B.nonempty_bucket u)
  blocks_sum := by
    rw [List.sum_ofFn]
    exact B.sum_card_buckets

@[simp]
theorem BucketOrder.blocks_toComposition {n : ℕ} (B : BucketOrder n) :
    B.toComposition.blocks = List.ofFn fun u : Fin B.numBuckets ↦ #(B.buckets u) := by rfl

@[simp]
theorem BucketOrder.length_toComposition {n : ℕ} (B : BucketOrder n) :
    B.toComposition.length = B.numBuckets := by
  change (List.ofFn fun u : Fin B.numBuckets ↦ #(B.buckets u)).length = B.numBuckets
  simp

/-- Canonical binary precedence-or-tie matrix `x` associated with a bucket order `B`, setting
`x r s = 1` iff `B.bucketIdx r ≤ B.bucketIdx s`. -/
def BucketOrder.toWeakOrderMatrix {n : ℕ} (B : BucketOrder n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r s ↦ if B.bucketIdx r ≤ B.bucketIdx s then 1 else 0

@[simp]
theorem BucketOrder.toWeakOrderMatrix_apply {n : ℕ} (B : BucketOrder n) (r s : Fin n) :
    B.toWeakOrderMatrix r s = if B.bucketIdx r ≤ B.bucketIdx s then 1 else 0 := by rfl

/-- The precedence-or-tie matrix of any bucket order is feasible for model `mod:empates`. -/
theorem BucketOrder.isWeakOrderFeasible_toWeakOrderMatrix {n : ℕ} (B : BucketOrder n) :
    IsWeakOrderFeasible B.toWeakOrderMatrix := by
  rw [isWeakOrderFeasible_iff, hasWeakOrderComparability_iff, hasWeakOrderTransitivity_iff,
    hasOffDiagBinary_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro r s _
    simp only [toWeakOrderMatrix_apply]
    rcases le_total (B.bucketIdx r) (B.bucketIdx s) with h | h <;>
      · simp only [h, ↓reduceIte]
        split_ifs <;> norm_num
  · intro r s t _ _ _
    simp only [toWeakOrderMatrix_apply]
    split_ifs with hrs hst hrt <;> norm_num
    exact absurd (le_trans hrs hst) hrt
  · intro r s _
    simp only [toWeakOrderMatrix_apply]
    split_ifs <;> simp

theorem BucketOrder.weakOrderRel_toWeakOrderMatrix {n : ℕ} (B : BucketOrder n) (r s : Fin n) :
    weakOrderRel B.toWeakOrderMatrix r s ↔ B.bucketIdx r ≤ B.bucketIdx s := by
  simp only [weakOrderRel_iff, toWeakOrderMatrix_apply]
  split_ifs with h
  · simp [h]
  · constructor
    · rintro (rfl | h1)
      · exact absurd le_rfl h
      · norm_num at h1
    · intro hle
      exact absurd hle h

private structure WeakOrderItem {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (_hx : IsWeakOrderFeasible x) where
  val : Fin n

private def weakOrderItemEquiv {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsWeakOrderFeasible x) : WeakOrderItem hx ≃ Fin n where
  toFun a := a.val
  invFun r := ⟨r⟩
  left_inv a := by cases a; rfl
  right_inv _ := rfl

private instance instFintypeWeakOrderItem {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsWeakOrderFeasible x) : Fintype (WeakOrderItem hx) :=
  Fintype.ofEquiv (Fin n) (weakOrderItemEquiv hx).symm

private instance instPreorderWeakOrderItem {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsWeakOrderFeasible x) : Preorder (WeakOrderItem hx) where
  le a b := weakOrderRel x a.val b.val
  lt a b := weakOrderRel x a.val b.val ∧ ¬ weakOrderRel x b.val a.val
  le_refl a := (hx.isPreorder_weakOrderRel).refl a.val
  le_trans a b c := (hx.isPreorder_weakOrderRel).trans a.val b.val c.val
  lt_iff_le_not_ge _ _ := Iff.rfl

private instance instTotalWeakOrderItem {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsWeakOrderFeasible x) : @Std.Total (WeakOrderItem hx) (· ≤ ·) :=
  ⟨fun a b ↦ hx.total_weakOrderRel.total a.val b.val⟩

private noncomputable instance instFintypeAntisymmWeakOrderItem {n : ℕ}
    {x : Matrix (Fin n) (Fin n) ℝ} (hx : IsWeakOrderFeasible x) :
    Fintype (Antisymmetrization (WeakOrderItem hx) (· ≤ ·)) := by
  classical
  exact Quotient.fintype (AntisymmRel.setoid (WeakOrderItem hx) (· ≤ ·))

private noncomputable def weakOrderAntisymmIso {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsWeakOrderFeasible x) :
    Fin (Fintype.card (Antisymmetrization (WeakOrderItem hx) (· ≤ ·))) ≃o
      Antisymmetrization (WeakOrderItem hx) (· ≤ ·) := by
  classical
  exact Fintype.orderIsoFinOfCardEq _ rfl

private noncomputable def weakOrderIdx {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsWeakOrderFeasible x) (r : Fin n) :
    Fin (Fintype.card (Antisymmetrization (WeakOrderItem hx) (· ≤ ·))) :=
  (weakOrderAntisymmIso hx).symm (toAntisymmetrization (· ≤ ·) (⟨r⟩ : WeakOrderItem hx))

private lemma weakOrderIdx_surjective {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsWeakOrderFeasible x) : Function.Surjective (weakOrderIdx hx) := by
  intro u
  rcases Quotient.exists_rep (weakOrderAntisymmIso hx u) with ⟨a, ha_eq⟩
  refine ⟨a.val, ?_⟩
  unfold weakOrderIdx
  have ha : (⟨a.val⟩ : WeakOrderItem hx) = a := by cases a; rfl
  rw [ha]
  have hmk : toAntisymmetrization (· ≤ ·) a = weakOrderAntisymmIso hx u := ha_eq
  rw [hmk, (weakOrderAntisymmIso hx).symm_apply_apply]

/-- Reconstruct the canonical `BucketOrder n` induced by any feasible weak-order matrix `x`,
via the linear order on `Antisymmetrization` equivalence classes of `weakOrderRel x`. -/
noncomputable def BucketOrder.ofWeakOrderFeasible {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsWeakOrderFeasible x) : BucketOrder n :=
  BucketOrder.ofSurjective (weakOrderIdx hx) (weakOrderIdx_surjective hx)

theorem BucketOrder.bucketIdx_ofWeakOrderFeasible_le_iff {n : ℕ}
    {x : Matrix (Fin n) (Fin n) ℝ} (hx : IsWeakOrderFeasible x) (r s : Fin n) :
    (BucketOrder.ofWeakOrderFeasible hx).bucketIdx r ≤
      (BucketOrder.ofWeakOrderFeasible hx).bucketIdx s ↔ weakOrderRel x r s := by
  have hr := BucketOrder.bucketIdx_ofSurjective (weakOrderIdx hx) (weakOrderIdx_surjective hx) r
  have hs := BucketOrder.bucketIdx_ofSurjective (weakOrderIdx hx) (weakOrderIdx_surjective hx) s
  have hle : (BucketOrder.ofWeakOrderFeasible hx).bucketIdx r ≤
      (BucketOrder.ofWeakOrderFeasible hx).bucketIdx s ↔ weakOrderIdx hx r ≤ weakOrderIdx hx s := by
    change (BucketOrder.ofSurjective (weakOrderIdx hx) (weakOrderIdx_surjective hx)).bucketIdx r ≤
      (BucketOrder.ofSurjective (weakOrderIdx hx) (weakOrderIdx_surjective hx)).bucketIdx s ↔ _
    rw [hr, hs]
    exact Iff.rfl
  exact hle.trans ((OrderIso.le_iff_le (weakOrderAntisymmIso hx).symm).trans
    toAntisymmetrization_le_toAntisymmetrization_iff)

theorem BucketOrder.bucketIdx_ofWeakOrderFeasible_eq_iff {n : ℕ}
    {x : Matrix (Fin n) (Fin n) ℝ} (hx : IsWeakOrderFeasible x) (r s : Fin n) :
    (BucketOrder.ofWeakOrderFeasible hx).bucketIdx r =
      (BucketOrder.ofWeakOrderFeasible hx).bucketIdx s ↔
        weakOrderRel x r s ∧ weakOrderRel x s r := by
  rw [le_antisymm_iff, bucketIdx_ofWeakOrderFeasible_le_iff, bucketIdx_ofWeakOrderFeasible_le_iff]

theorem BucketOrder.bucketIdx_ofWeakOrderFeasible_lt_iff {n : ℕ}
    {x : Matrix (Fin n) (Fin n) ℝ} (hx : IsWeakOrderFeasible x) (r s : Fin n) :
    (BucketOrder.ofWeakOrderFeasible hx).bucketIdx r <
      (BucketOrder.ofWeakOrderFeasible hx).bucketIdx s ↔
        weakOrderRel x r s ∧ ¬ weakOrderRel x s r := by
  rw [lt_iff_le_not_ge, bucketIdx_ofWeakOrderFeasible_le_iff, bucketIdx_ofWeakOrderFeasible_le_iff]

theorem BucketOrder.toWeakOrderMatrix_ofWeakOrderFeasible_apply_of_ne {n : ℕ}
    {x : Matrix (Fin n) (Fin n) ℝ} (hx : IsWeakOrderFeasible x) {r s : Fin n} (hrs : r ≠ s) :
    (BucketOrder.ofWeakOrderFeasible hx).toWeakOrderMatrix r s = x r s := by
  rw [toWeakOrderMatrix_apply]
  have hiff : (BucketOrder.ofWeakOrderFeasible hx).bucketIdx r ≤
      (BucketOrder.ofWeakOrderFeasible hx).bucketIdx s ↔ x r s = 1 :=
    (bucketIdx_ofWeakOrderFeasible_le_iff hx r s).trans (weakOrderRel_of_ne_iff hrs)
  rcases hasOffDiagBinary_iff.1 hx.binary r s hrs with h0 | h1
  · have hnle : ¬ (BucketOrder.ofWeakOrderFeasible hx).bucketIdx r ≤
        (BucketOrder.ofWeakOrderFeasible hx).bucketIdx s := by
      rw [hiff, h0]; norm_num
    simp [hnle, h0]
  · have hle : (BucketOrder.ofWeakOrderFeasible hx).bucketIdx r ≤
        (BucketOrder.ofWeakOrderFeasible hx).bucketIdx s := hiff.2 h1
    simp [hle, h1]

private lemma strictMono_fin_add_le {p : ℕ} {f : Fin p → Fin p} (hf : StrictMono f)
    (a b : ℕ) (hb : a + b < p) :
    (f ⟨a, by omega⟩ : ℕ) + b ≤ (f ⟨a + b, hb⟩ : ℕ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have ih' := ih (by omega)
    have hstep : (f ⟨a + b, by omega⟩ : ℕ) < (f ⟨a + (b + 1), hb⟩ : ℕ) :=
      hf (show (⟨a + b, by omega⟩ : Fin p) < ⟨a + (b + 1), hb⟩ by simp [Fin.lt_def])
    omega

private lemma strictMono_fin_eq_id {p : ℕ} {f : Fin p → Fin p} (hf : StrictMono f)
    (u : Fin p) : f u = u := by
  ext
  have hlo := strictMono_fin_add_le hf 0 u.1 (by simp [u.2])
  have hu0 : (⟨0 + u.1, by simp [u.2]⟩ : Fin p) = u := by ext; simp
  rw [hu0] at hlo
  have hhi := strictMono_fin_add_le hf u.1 (p - 1 - u.1) (by omega)
  have hup : (⟨u.1, by omega⟩ : Fin p) = u := by ext; rfl
  rw [hup] at hhi
  have hlt : (f ⟨u.1 + (p - 1 - u.1), by omega⟩ : ℕ) < p := (f _).2
  omega

/-- Two bucket orders inducing equivalent bucket-index preorders are identical. -/
theorem BucketOrder.eq_of_bucketIdx_le_iff {n : ℕ} {B₁ B₂ : BucketOrder n}
    (hiff : ∀ r s : Fin n, B₁.bucketIdx r ≤ B₁.bucketIdx s ↔ B₂.bucketIdx r ≤ B₂.bucketIdx s) :
    B₁ = B₂ := by
  have heq_rel : ∀ r s : Fin n, B₁.bucketIdx r = B₁.bucketIdx s ↔
      B₂.bucketIdx r = B₂.bucketIdx s := by
    intro r s
    rw [le_antisymm_iff, le_antisymm_iff, hiff, hiff]
  have hcard : B₁.numBuckets = B₂.numBuckets := by
    rw [← B₁.card_parts_toFinpartition, ← B₂.card_parts_toFinpartition]
    congr 1
    ext S
    simp only [BucketOrder.toFinpartition, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u₁, rfl⟩
      rcases B₁.bucketIdx_surjective u₁ with ⟨r, rfl⟩
      refine ⟨B₂.bucketIdx r, ?_⟩
      ext s; simp [B₁.buckets_eq_filter, B₂.buckets_eq_filter, heq_rel s r]
    · rintro ⟨u₂, rfl⟩
      rcases B₂.bucketIdx_surjective u₂ with ⟨r, rfl⟩
      refine ⟨B₁.bucketIdx r, ?_⟩
      ext s; simp [B₁.buckets_eq_filter, B₂.buckets_eq_filter, heq_rel s r]
  let fFun : Fin B₁.numBuckets → Fin B₁.numBuckets := fun u₁ ↦
    Fin.cast hcard.symm (B₂.bucketIdx (B₁.nonempty_bucket u₁).choose)
  have hf_spec : ∀ r : Fin n, fFun (B₁.bucketIdx r) = Fin.cast hcard.symm (B₂.bucketIdx r) := by
    intro r
    have hmem := (B₁.nonempty_bucket (B₁.bucketIdx r)).choose_spec
    have heq1 : B₁.bucketIdx (B₁.nonempty_bucket (B₁.bucketIdx r)).choose = B₁.bucketIdx r :=
      (B₁.mem_buckets_iff_bucketIdx_eq _ _).1 hmem
    exact congrArg (Fin.cast hcard.symm) ((heq_rel _ _).1 heq1)
  have hf_mono : StrictMono fFun := by
    intro u₁ u₂ hu
    rcases B₁.bucketIdx_surjective u₁ with ⟨r₁, rfl⟩
    rcases B₁.bucketIdx_surjective u₂ with ⟨r₂, rfl⟩
    rw [hf_spec, hf_spec, Fin.lt_def, Fin.val_cast, Fin.val_cast, ← Fin.lt_def,
      lt_iff_le_not_ge, ← hiff, ← hiff, ← lt_iff_le_not_ge]
    exact hu
  have hval : ∀ r : Fin n, (B₁.bucketIdx r : ℕ) = (B₂.bucketIdx r : ℕ) := by
    intro r
    have hid := strictMono_fin_eq_id hf_mono (B₁.bucketIdx r)
    rw [hf_spec] at hid
    have hcoe := congrArg Fin.val hid
    simpa using hcoe.symm
  refine BucketOrder.ext hcard fun u hu₁ hu₂ ↦ ?_
  ext r
  rw [B₁.mem_buckets_iff_bucketIdx_eq, B₂.mem_buckets_iff_bucketIdx_eq,
    Fin.ext_iff, Fin.ext_iff, hval r]

@[simp]
theorem BucketOrder.ofWeakOrderFeasible_toWeakOrderMatrix {n : ℕ} (B : BucketOrder n) :
    BucketOrder.ofWeakOrderFeasible B.isWeakOrderFeasible_toWeakOrderMatrix = B := by
  apply BucketOrder.eq_of_bucketIdx_le_iff
  intro r s
  rw [bucketIdx_ofWeakOrderFeasible_le_iff, B.weakOrderRel_toWeakOrderMatrix]

/-- Two feasible weak-order matrices that agree off the diagonal induce equal bucket orders. -/
theorem BucketOrder.ofWeakOrderFeasible_congr {n : ℕ} {x₁ x₂ : Matrix (Fin n) (Fin n) ℝ}
    (hx₁ : IsWeakOrderFeasible x₁) (hx₂ : IsWeakOrderFeasible x₂)
    (hoff : ∀ r s : Fin n, r ≠ s → x₁ r s = x₂ r s) :
    BucketOrder.ofWeakOrderFeasible hx₁ = BucketOrder.ofWeakOrderFeasible hx₂ := by
  apply BucketOrder.eq_of_bucketIdx_le_iff
  intro r s
  rw [bucketIdx_ofWeakOrderFeasible_le_iff, bucketIdx_ofWeakOrderFeasible_le_iff]
  by_cases hrs : r = s
  · simp [hrs]
  · simp [hrs, hoff r s hrs]

/-- A bucket order represents a linear order (`IsLinearOrderFeasible B.toWeakOrderMatrix`) if and
only if it has `n` singleton buckets (`B.numBuckets = n`). -/
theorem BucketOrder.isLinearOrderFeasible_toWeakOrderMatrix_iff {n : ℕ} (B : BucketOrder n) :
    IsLinearOrderFeasible B.toWeakOrderMatrix ↔ B.numBuckets = n := by
  constructor
  · intro hlin
    have hlin' := (isLinearOrderFeasible_iff.1 hlin).1
    have hinj : Function.Injective B.bucketIdx := by
      intro r s hrs
      by_contra hne
      rcases lt_trichotomy r s with hlt | heq | hgt
      · have hsum := hlin' r s hlt
        simp [hrs] at hsum
      · exact hne heq
      · have hsum := hlin' s r hgt
        simp [hrs] at hsum
    have hle : n ≤ B.numBuckets := by
      simpa using Fintype.card_le_of_injective B.bucketIdx hinj
    exact le_antisymm B.numBuckets_le hle
  · intro hnum
    have hwo := B.isWeakOrderFeasible_toWeakOrderMatrix
    rw [isLinearOrderFeasible_iff]
    refine ⟨?_, hwo.transitivity, hwo.binary⟩
    have hcard_eq : Fintype.card (Fin n) = Fintype.card (Fin B.numBuckets) := by
      simp [hnum]
    have hinj : Function.Injective B.bucketIdx :=
      (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard_eq)).2
        B.bucketIdx_surjective
    intro r s hlt
    simp only [toWeakOrderMatrix_apply]
    rcases lt_trichotomy (B.bucketIdx r) (B.bucketIdx s) with hblt | hbeq | hbgt
    · have hnle : ¬ B.bucketIdx s ≤ B.bucketIdx r := not_le.2 hblt
      simp [hblt.le, hnle]
    · exact absurd (hinj hbeq) hlt.ne
    · have hnle : ¬ B.bucketIdx r ≤ B.bucketIdx s := not_le.2 hbgt
      simp [hbgt.le, hnle]

end

end Papers.arxiv_2511_19345
