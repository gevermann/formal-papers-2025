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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Papers.arxiv_2511_19345.FixedBuckets
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tail-Collapsed Upper-`k` and Fairness-Constrained Weak-Order Aggregation

This module formalizes the Tail-Collapsed Upper-`k` weak-order model, its exact correspondence
with bucket orders whose final bucket has cardinality `n - k`, optimality transfer from OBOP to
TCU-`k` OBOP, cumulative prefix group-fairness constraints and parameter consistency, their exact
integer linearization, the full `n`-bucket fairness assignment formulation, explicit count,
prescribed-size, and tail variants, and Fair OBOP canonical partitions and cost comparison.

## Main declarations

* `IsTCUFeasible`, `BucketOrder.lastBucket`, `BucketOrder.tailIndicator`,
  `BucketOrder.HasTailSize`, `isTCUFeasible_iff_exists_bucketOrder`, `IsTCUOBOPOptimal`,
  `IsOBOPOptimal.isTCUOBOPOptimal_lastBucket`.
* `prefixTotal`, `prefixGroupCount`, `HasIntegerPrefixFairness`, `BucketOrder.HasPrefixFairness`,
  `HasLinearizedFairness`, `hasIntegerPrefixFairness_iff_hasLinearizedFairness`,
  `exists_irreducible_hasLinearizedFairness`.
* `IsFairnessModelFeasible`, `BucketOrder.paddedAssignmentMatrix`,
  `isFairnessModelFeasible_iff_exists_bucketOrder`, `IsFairOBOPOptimal`, `globalPropBounds`,
  `indexThresholdPartition`, `residueModThreePartition`, `fairOBOP_eq_obop_iff`,
  `isPrescribedSizeFairFeasible_iff_exists_bucketOrder`.

## Source correspondence

* `arXiv:2511.19345`, `main.tex` §4.2 (`\label{Sec:TCU}`,
  `\label{eq:ultimo_bucket_7}`–`\label{eq:naturaleza_z_7}`, L673–712) and §5.2.3 (L1660–1731).
* `arXiv:2511.19345`, `main.tex` §4.3 (`\label{sec:fairness}`,
  L836–841, Lemma 1 `\label{lem:linearization}`, `\label{eq:linearized_fairness_lower}`–
  `\label{eq:linearized_fairness_upper}`, L925–969) & §5.2.4 (L2116–2205).

## Formalization Notes

None in the sections covered by this module.
-/

namespace Papers.arxiv_2511_19345

open scoped BigOperators Finset

public section

/-! ### Tail-Collapsed Upper-`k` weak-order formulation -/

/-- Feasibility predicate for the Tail-Collapsed Upper-`k` IP model, coupling a precedence-or-tie
matrix `x` with binary last-bucket indicator variables `z`. -/
def IsTCUFeasible {n : ℕ} (k : ℕ) (x : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : Prop :=
  HasWeakOrderComparability x ∧ HasWeakOrderTransitivity x ∧
    (∑ r : Fin n, z r = (n : ℝ) - (k : ℝ)) ∧ (∀ r s : Fin n, r ≠ s → x r s + z r ≤ 1 + z s) ∧
    (∀ r s : Fin n, r ≠ s → z s ≤ x r s) ∧ HasOffDiagBinary x ∧ (∀ r : Fin n, z r = 0 ∨ z r = 1)
@[simp] theorem isTCUFeasible_iff {n k : ℕ} {x : Matrix (Fin n) (Fin n) ℝ} {z : Fin n → ℝ} :
    IsTCUFeasible k x z ↔ HasWeakOrderComparability x ∧ HasWeakOrderTransitivity x ∧
      (∑ r : Fin n, z r = (n : ℝ) - (k : ℝ)) ∧ (∀ r s : Fin n, r ≠ s → x r s + z r ≤ 1 + z s) ∧
      (∀ r s : Fin n, r ≠ s → z s ≤ x r s) ∧ HasOffDiagBinary x ∧
      (∀ r : Fin n, z r = 0 ∨ z r = 1) := by rfl

/-- Every feasible `(x, z)` of the Tail-Collapsed Upper-`k` model has weak-order feasible `x`. -/
theorem IsTCUFeasible.isWeakOrderFeasible {n k : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin n → ℝ} (h : IsTCUFeasible k x z) : IsWeakOrderFeasible x :=
  isWeakOrderFeasible_iff.2 ⟨h.1, h.2.1, h.2.2.2.2.2.1⟩

/-- The final bucket `B_p` of a bucket order `B` with `0 < B.numBuckets`. -/
def BucketOrder.lastBucket {n : ℕ} (B : BucketOrder n) (hpos : 0 < B.numBuckets) :
    Finset (Fin n) := B.buckets ⟨B.numBuckets - 1, Nat.sub_lt hpos zero_lt_one⟩
theorem BucketOrder.lastBucket_def {n : ℕ} (B : BucketOrder n) (hpos : 0 < B.numBuckets) :
    B.lastBucket hpos = B.buckets ⟨B.numBuckets - 1, Nat.sub_lt hpos zero_lt_one⟩ := by rfl
@[simp] theorem BucketOrder.mem_lastBucket_iff {n : ℕ} (B : BucketOrder n)
    (hpos : 0 < B.numBuckets) (r : Fin n) :
    r ∈ B.lastBucket hpos ↔ (B.bucketIdx r : ℕ) + 1 = B.numBuckets := by
  rw [lastBucket_def, B.mem_buckets_iff_bucketIdx_eq, Fin.ext_iff]; dsimp; omega

/-- Binary `{0, 1}` indicator vector of the final bucket of `B`. -/
def BucketOrder.tailIndicator {n : ℕ} (B : BucketOrder n) (r : Fin n) : ℝ :=
  if (B.bucketIdx r : ℕ) + 1 = B.numBuckets then 1 else 0
@[simp] theorem BucketOrder.tailIndicator_apply {n : ℕ} (B : BucketOrder n) (r : Fin n) :
    B.tailIndicator r = if (B.bucketIdx r : ℕ) + 1 = B.numBuckets then 1 else 0 := by rfl

/-- Predicate that `B` has a nonempty final bucket of cardinality `n - k`. -/
def BucketOrder.HasTailSize {n : ℕ} (k : ℕ) (B : BucketOrder n) : Prop :=
  ∃ hpos : 0 < B.numBuckets,
    #(B.buckets ⟨B.numBuckets - 1, Nat.sub_lt hpos zero_lt_one⟩) = n - k
@[simp] theorem BucketOrder.hasTailSize_iff {n k : ℕ} {B : BucketOrder n} :
    B.HasTailSize k ↔ ∃ hpos : 0 < B.numBuckets, #(B.lastBucket hpos) = n - k := by rfl

/-- When `1 ≤ k` and `k < n`, any bucket order with tail size `n - k` has at least two buckets. -/
theorem BucketOrder.two_le_numBuckets_of_hasTailSize {n k : ℕ} {B : BucketOrder n}
    (hk_pos : 1 ≤ k) (hk_lt : k < n) (hB : B.HasTailSize k) : 2 ≤ B.numBuckets := by
  rcases hB with ⟨hpos, hcard⟩; by_contra hlt; have hp1 : B.numBuckets = 1 := by omega
  have huniv : #(B.buckets ⟨B.numBuckets - 1, Nat.sub_lt hpos zero_lt_one⟩) = n := by
    have hsum := B.sum_card_buckets; rcases B with ⟨p, buckets, _, _, _⟩
    dsimp at hp1 hpos hcard hsum ⊢; subst hp1; simpa using hsum
  omega

/-- Every bucket order `B` with `B.HasTailSize k` (`k ≤ n`) yields a feasible pair
`(B.toWeakOrderMatrix, B.tailIndicator)` for the Tail-Collapsed Upper-`k` model. -/
theorem BucketOrder.isTCUFeasible_toWeakOrderMatrix {n k : ℕ} {B : BucketOrder n}
    (hk : k ≤ n) (hB : B.HasTailSize k) :
    IsTCUFeasible k B.toWeakOrderMatrix B.tailIndicator := by
  rcases BucketOrder.hasTailSize_iff.1 hB with ⟨hpos, hcard⟩
  have hwo := isWeakOrderFeasible_iff.1 B.isWeakOrderFeasible_toWeakOrderMatrix
  refine ⟨hwo.1, hwo.2.1, ?_, ?_, ?_, hwo.2.2, fun r ↦ by
    rw [tailIndicator_apply]; split_ifs <;> simp⟩
  · have hf : (Finset.univ.filter fun r : Fin n ↦ (B.bucketIdx r : ℕ) + 1 = B.numBuckets) =
        B.lastBucket hpos := by ext r; simp
    simp only [tailIndicator_apply]; rw [Finset.sum_boole, hf, hcard, Nat.cast_sub hk]
  · intro r s _; rw [B.toWeakOrderMatrix_apply, tailIndicator_apply, tailIndicator_apply]
    have hr := (B.bucketIdx r).2; have hs := (B.bucketIdx s).2; split_ifs with hrs <;> norm_num
    have hle : (B.bucketIdx r : ℕ) ≤ (B.bucketIdx s : ℕ) := hrs; omega
  · intro r s _; rw [B.toWeakOrderMatrix_apply, tailIndicator_apply]
    have hr := (B.bucketIdx r).2; split_ifs with hzs hrs <;> norm_num
    have hnle : ¬ (B.bucketIdx r : ℕ) ≤ (B.bucketIdx s : ℕ) := hrs; omega

private lemma isTCUFeasible_congr_offDiag {n k : ℕ} {x₁ x₂ : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin n → ℝ} (hoff : ∀ r s : Fin n, r ≠ s → x₁ r s = x₂ r s)
    (h : IsTCUFeasible k x₂ z) : IsTCUFeasible k x₁ z := by
  rw [isTCUFeasible_iff] at h ⊢
  refine ⟨hasWeakOrderComparability_iff.2 fun r s hrs ↦ ?_,
    hasWeakOrderTransitivity_iff.2 fun r s t hrs hst htr ↦ ?_, h.2.2.1,
    fun r s hrs ↦ by rw [hoff r s hrs]; exact h.2.2.2.1 r s hrs,
    fun r s hrs ↦ by rw [hoff r s hrs]; exact h.2.2.2.2.1 r s hrs,
    hasOffDiagBinary_iff.2 fun r s hrs ↦ by
      rw [hoff r s hrs]; exact hasOffDiagBinary_iff.1 h.2.2.2.2.2.1 r s hrs, h.2.2.2.2.2.2⟩
  · rw [hoff r s (ne_of_lt hrs), hoff s r (ne_of_gt hrs)]
    exact hasWeakOrderComparability_iff.1 h.1 r s hrs
  · rw [hoff r s hrs, hoff s t hst, hoff r t (Ne.symm htr)]
    exact hasWeakOrderTransitivity_iff.1 h.2.1 r s t hrs hst htr

/-- Exact characterization of the Tail-Collapsed Upper-`k` feasible region for `k < n`: `(x, z)`
is feasible iff `x` agrees off the diagonal with `B.toWeakOrderMatrix` for a bucket order `B`
whose last bucket has cardinality `n - k`, and `z = B.tailIndicator`. -/
theorem isTCUFeasible_iff_exists_bucketOrder {n k : ℕ} (hk : k < n)
    {x : Matrix (Fin n) (Fin n) ℝ} {z : Fin n → ℝ} :
    IsTCUFeasible k x z ↔ ∃ B : BucketOrder n, B.HasTailSize k ∧
      (∀ r s : Fin n, r ≠ s → x r s = B.toWeakOrderMatrix r s) ∧ z = B.tailIndicator := by
  refine ⟨fun h ↦ ?_, fun ⟨B, hB, hx_eq, hzeq⟩ ↦ hzeq ▸
    isTCUFeasible_congr_offDiag hx_eq (B.isTCUFeasible_toWeakOrderMatrix hk.le hB)⟩
  have hwo := h.isWeakOrderFeasible
  let B := BucketOrder.ofWeakOrderFeasible hwo
  let S : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ z r = 1
  have hz_ite : ∀ r : Fin n, z r = if r ∈ S then 1 else 0 := fun r ↦
    (h.2.2.2.2.2.2 r).elim (fun h0 ↦ by simp [S, h0]) (fun h1 ↦ by simp [S, h1])
  have hcardS : #S = n - k := Nat.cast_injective (R := ℝ) (by
    have hs := h.2.2.1; simp_rw [hz_ite] at hs
    rw [Finset.sum_boole, ← Nat.cast_sub hk.le] at hs; simpa using hs)
  rcases Finset.card_pos.1 (show 0 < #S by omega) with ⟨s₀, hs₀⟩
  have hs₀_z : z s₀ = 1 := (Finset.mem_filter.1 hs₀).2
  have hpos : 0 < B.numBuckets := Nat.zero_lt_of_lt (B.bucketIdx s₀).2
  have hx1_of_z : ∀ a b : Fin n, a ≠ b → z b = 1 → x a b = 1 := fun a b hab hzb ↦ by
    have hle := h.2.2.2.2.1 a b hab
    exact (hasOffDiagBinary_iff.1 h.2.2.2.2.2.1 a b hab).resolve_left (by linarith)
  have hle_s₀ : ∀ r : Fin n, B.bucketIdx r ≤ B.bucketIdx s₀ := fun r ↦
    if hrs : r = s₀ then hrs ▸ le_rfl else
      (BucketOrder.bucketIdx_ofWeakOrderFeasible_le_iff hwo r s₀).2
        ((weakOrderRel_of_ne_iff hrs).2 (hx1_of_z r s₀ hrs hs₀_z))
  have heq_s₀ : ∀ r : Fin n, B.bucketIdx r = B.bucketIdx s₀ ↔ z r = 1 := fun r ↦ by
    by_cases hrs : r = s₀
    · subst hrs; simp [hs₀_z]
    · rw [BucketOrder.bucketIdx_ofWeakOrderFeasible_eq_iff hwo r s₀, weakOrderRel_of_ne_iff hrs,
        weakOrderRel_of_ne_iff (Ne.symm hrs)]
      refine ⟨fun ⟨_, hsr1⟩ ↦ (h.2.2.2.2.2.2 r).resolve_left fun hz0 ↦ ?_,
        fun hzr ↦ ⟨hx1_of_z r s₀ hrs hs₀_z, hx1_of_z s₀ r (Ne.symm hrs) hzr⟩⟩
      linarith [h.2.2.2.1 s₀ r (Ne.symm hrs)]
  have hs₀_last : B.bucketIdx s₀ = ⟨B.numBuckets - 1, Nat.sub_lt hpos zero_lt_one⟩ := by
    rcases B.bucketIdx_surjective ⟨B.numBuckets - 1, Nat.sub_lt hpos zero_lt_one⟩ with ⟨rL, hrL⟩
    have hle : (⟨B.numBuckets - 1, Nat.sub_lt hpos zero_lt_one⟩ : Fin B.numBuckets) ≤
        B.bucketIdx s₀ := hrL ▸ hle_s₀ rL
    have hge : B.numBuckets - 1 ≤ (B.bucketIdx s₀ : ℕ) := hle
    exact Fin.ext (by have := (B.bucketIdx s₀).2; dsimp; omega)
  have hlast_eq_S : B.lastBucket hpos = S := by
    ext r; simp only [BucketOrder.lastBucket_def, B.mem_buckets_iff_bucketIdx_eq, ← hs₀_last,
      heq_s₀, S, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨B, BucketOrder.hasTailSize_iff.2 ⟨hpos, by rw [hlast_eq_S, hcardS]⟩,
    fun r s hrs ↦ (BucketOrder.toWeakOrderMatrix_ofWeakOrderFeasible_apply_of_ne hwo hrs).symm,
    funext fun r ↦ by
      rw [hz_ite r, B.tailIndicator_apply]; simp only [← B.mem_lastBucket_iff hpos, hlast_eq_S]⟩

/-- Optimality predicate for the Tail-Collapsed Upper-`k` Optimal Bucket Order Problem. -/
def IsTCUOBOPOptimal {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (B : BucketOrder n) : Prop :=
  B.HasTailSize k ∧ ∀ B' : BucketOrder n, B'.HasTailSize k →
    obopDist B.bucketMatrix C ≤ obopDist B'.bucketMatrix C
@[simp] theorem isTCUOBOPOptimal_iff {n k : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {B : BucketOrder n} : IsTCUOBOPOptimal C k B ↔ B.HasTailSize k ∧
      ∀ B' : BucketOrder n, B'.HasTailSize k →
        obopDist B.bucketMatrix C ≤ obopDist B'.bucketMatrix C := by rfl

/-- If `B` is globally optimal for the unconstrained OBOP with `hpos : 0 < B.numBuckets`, then for
`k = n - #(B.lastBucket hpos)`, `B` solves the TCU-`k` OBOP optimally and attains the global
minimum TCU-`k'` OBOP distance across all `k'`, with `k` admissible iff `2 ≤ B.numBuckets`. -/
theorem IsOBOPOptimal.isTCUOBOPOptimal_lastBucket {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {B : BucketOrder n} (hopt : IsOBOPOptimal C B) (hpos : 0 < B.numBuckets) :
    let k := n - #(B.lastBucket hpos)
    IsTCUOBOPOptimal C k B ∧
      (∀ k' : ℕ, ∀ B' : BucketOrder n, B'.HasTailSize k' →
        obopDist B.bucketMatrix C ≤ obopDist B'.bucketMatrix C) ∧
      ((1 ≤ k ∧ k < n) ↔ 2 ≤ B.numBuckets) := by
  dsimp only
  have hlast_pos : 1 ≤ #(B.lastBucket hpos) :=
    Finset.card_pos.2 (B.nonempty_bucket ⟨B.numBuckets - 1, Nat.sub_lt hpos zero_lt_one⟩)
  have hlast_le : #(B.lastBucket hpos) ≤ n := by simpa using (B.lastBucket hpos).card_le_univ
  have htail : B.HasTailSize (n - #(B.lastBucket hpos)) :=
    BucketOrder.hasTailSize_iff.2 ⟨hpos, by omega⟩
  refine ⟨⟨htail, fun B' _ ↦ isOBOPOptimal_iff.1 hopt B'⟩,
    fun _ B' _ ↦ isOBOPOptimal_iff.1 hopt B',
    ⟨fun ⟨hk1, hk2⟩ ↦ B.two_le_numBuckets_of_hasTailSize hk1 hk2 htail, fun hp2 ↦ ?_⟩⟩
  rcases B.nonempty_bucket ⟨0, hpos⟩ with ⟨r₀, hr₀⟩
  have hr₀_idx : (B.bucketIdx r₀ : ℕ) = 0 :=
    congrArg Fin.val ((B.mem_buckets_iff_bucketIdx_eq r₀ ⟨0, hpos⟩).1 hr₀)
  have hnot_mem : r₀ ∉ B.lastBucket hpos := by rw [B.mem_lastBucket_iff hpos, hr₀_idx]; omega
  have hssub : B.lastBucket hpos ⊂ Finset.univ :=
    ⟨Finset.subset_univ _, fun h ↦ hnot_mem (h (Finset.mem_univ r₀))⟩
  have hlt_n : #(B.lastBucket hpos) < n := by simpa using Finset.card_lt_card hssub
  omega

/-! ### Cumulative prefix fairness and parameter consistency -/

/-- Total number of items assigned to the first `ℓ` buckets `{0, …, ℓ}` under `y`. -/
def prefixTotal {n m : ℕ} (y : Matrix (Fin n) (Fin m) ℤ) (ℓ : Fin m) : ℤ :=
  ∑ r : Fin n, ∑ u ∈ Finset.univ.filter (· ≤ ℓ), y r u
theorem prefixTotal_def {n m : ℕ} (y : Matrix (Fin n) (Fin m) ℤ) (ℓ : Fin m) :
    prefixTotal y ℓ = ∑ r : Fin n, ∑ u ∈ Finset.univ.filter (· ≤ ℓ), y r u := by rfl

/-- Number of items from group `G` assigned to the first `ℓ` buckets `{0, …, ℓ}` under `y`. -/
def prefixGroupCount {n m : ℕ} (G : Finset (Fin n)) (y : Matrix (Fin n) (Fin m) ℤ) (ℓ : Fin m) :
    ℤ := ∑ s ∈ G, ∑ u ∈ Finset.univ.filter (· ≤ ℓ), y s u
theorem prefixGroupCount_def {n m : ℕ} (G : Finset (Fin n)) (y : Matrix (Fin n) (Fin m) ℤ)
    (ℓ : Fin m) :
    prefixGroupCount G y ℓ = ∑ s ∈ G, ∑ u ∈ Finset.univ.filter (· ≤ ℓ), y s u := by rfl

/-- Rounded cumulative proportional fairness constraints on an integer assignment matrix `y`. -/
def HasIntegerPrefixFairness {n g m : ℕ} (G : Fin g → Finset (Fin n))
    (lam mu : Fin g → Fin m → ℝ) (y : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  ∀ i : Fin g, ∀ ℓ : Fin m, ⌊lam i ℓ * (prefixTotal y ℓ : ℝ)⌋ ≤ prefixGroupCount (G i) y ℓ ∧
    prefixGroupCount (G i) y ℓ ≤ ⌈mu i ℓ * (prefixTotal y ℓ : ℝ)⌉
@[simp] theorem hasIntegerPrefixFairness_iff {n g m : ℕ} {G : Fin g → Finset (Fin n)}
    {lam mu : Fin g → Fin m → ℝ} {y : Matrix (Fin n) (Fin m) ℤ} :
    HasIntegerPrefixFairness G lam mu y ↔ ∀ i : Fin g, ∀ ℓ : Fin m,
      ⌊lam i ℓ * (prefixTotal y ℓ : ℝ)⌋ ≤ prefixGroupCount (G i) y ℓ ∧
        prefixGroupCount (G i) y ℓ ≤ ⌈mu i ℓ * (prefixTotal y ℓ : ℝ)⌉ := by rfl

/-- Items belonging to the cumulative prefix of buckets `u` with `(u : ℕ) ≤ (ℓ : ℕ)` in `B`. -/
def BucketOrder.prefixItems {n : ℕ} (B : BucketOrder n) (ℓ : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun r : Fin n ↦ (B.bucketIdx r : ℕ) ≤ (ℓ : ℕ)
theorem BucketOrder.prefixItems_def {n : ℕ} (B : BucketOrder n) (ℓ : Fin n) :
    B.prefixItems ℓ = Finset.univ.filter fun r : Fin n ↦ (B.bucketIdx r : ℕ) ≤ (ℓ : ℕ) := by rfl

/-- `B.prefixItems ℓ` equals the union of buckets `B.buckets u` over `(u : ℕ) ≤ (ℓ : ℕ)`. -/
theorem BucketOrder.prefixItems_eq_biUnion {n : ℕ} (B : BucketOrder n) (ℓ : Fin n) :
    B.prefixItems ℓ =
      (Finset.univ.filter fun u : Fin B.numBuckets ↦ (u : ℕ) ≤ (ℓ : ℕ)).biUnion B.buckets := by
  ext r; simp only [prefixItems_def, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_biUnion, B.mem_buckets_iff_bucketIdx_eq]
  exact ⟨fun h ↦ ⟨B.bucketIdx r, h, rfl⟩, fun ⟨_, hu, hru⟩ ↦ hru ▸ hu⟩

/-- Cumulative prefix fairness predicate formulated directly on a bucket order `B`. -/
def BucketOrder.HasPrefixFairness {n g : ℕ} (G : Fin g → Finset (Fin n))
    (lam mu : Fin g → Fin n → ℝ) (B : BucketOrder n) : Prop := ∀ i : Fin g, ∀ ℓ : Fin n,
  ⌊lam i ℓ * (#(B.prefixItems ℓ) : ℝ)⌋ ≤ (#(B.prefixItems ℓ ∩ G i) : ℤ) ∧
    (#(B.prefixItems ℓ ∩ G i) : ℤ) ≤ ⌈mu i ℓ * (#(B.prefixItems ℓ) : ℝ)⌉
@[simp] theorem BucketOrder.hasPrefixFairness_iff {n g : ℕ} {G : Fin g → Finset (Fin n)}
    {lam mu : Fin g → Fin n → ℝ} {B : BucketOrder n} :
    B.HasPrefixFairness G lam mu ↔ ∀ i : Fin g, ∀ ℓ : Fin n,
      ⌊lam i ℓ * (#(B.prefixItems ℓ) : ℝ)⌋ ≤ (#(B.prefixItems ℓ ∩ G i) : ℤ) ∧
        (#(B.prefixItems ℓ ∩ G i) : ℤ) ≤ ⌈mu i ℓ * (#(B.prefixItems ℓ) : ℝ)⌉ := by rfl

/-- Default parameter values `λ_{iℓ} = 0` and `μ_{iℓ} = 1` hold on any nonnegative matrix `y`. -/
theorem default_prefix_fairness_nonbinding {n m : ℕ} (G : Finset (Fin n))
    {y : Matrix (Fin n) (Fin m) ℤ} (hy : ∀ r u, 0 ≤ y r u) (ℓ : Fin m) :
    ⌊(0 : ℝ) * (prefixTotal y ℓ : ℝ)⌋ ≤ prefixGroupCount G y ℓ ∧
      prefixGroupCount G y ℓ ≤ ⌈(1 : ℝ) * (prefixTotal y ℓ : ℝ)⌉ := by
  have hsub : ∀ r : Fin n, 0 ≤ ∑ u ∈ Finset.univ.filter (· ≤ ℓ), y r u :=
    fun r ↦ Finset.sum_nonneg fun u _ ↦ hy r u
  have hle : prefixGroupCount G y ℓ ≤ prefixTotal y ℓ := by
    rw [prefixGroupCount_def, prefixTotal_def]; exact Finset.sum_le_univ_sum_of_nonneg hsub
  simpa using ⟨Finset.sum_nonneg fun s _ ↦ hsub s, hle⟩

/-- When `(G i)` partitions `Finset.univ`, the group prefix counts sum to `prefixTotal y ℓ`. -/
theorem sum_prefixGroupCount_eq_prefixTotal {n g m : ℕ} {G : Fin g → Finset (Fin n)}
    (hdisj : Pairwise fun i j ↦ Disjoint (G i) (G j))
    (hcov : Finset.univ.biUnion G = Finset.univ) (y : Matrix (Fin n) (Fin m) ℤ) (ℓ : Fin m) :
    ∑ i : Fin g, prefixGroupCount (G i) y ℓ = prefixTotal y ℓ := by
  simp only [prefixGroupCount_def, prefixTotal_def]
  rw [← Finset.sum_biUnion (fun _ _ _ _ h ↦ hdisj h), hcov]

/-- Parameter consistency over prefixes: if `∑_i λ_{iℓ} ≤ 1`, `1 ≤ ∑_i μ_{iℓ}`, and `0 ≤ T`,
then the rounded lower and upper bounds are sum-consistent with prefix total `T`, and at `T = n`
(`0 < n`) compatibility `λ_{iℓ} ≤ |G_i| / n ≤ μ_{iℓ}` yields the rounded bounds on `|G_i|`. -/
theorem prefix_fairness_parameter_consistency {n g m : ℕ} (G : Fin g → Finset (Fin n))
    {lam mu : Fin g → Fin m → ℝ} {ℓ : Fin m} {T : ℤ} (hT : 0 ≤ T)
    (hlam_sum : ∑ i : Fin g, lam i ℓ ≤ 1) (hmu_sum : 1 ≤ ∑ i : Fin g, mu i ℓ) :
    (∑ i : Fin g, ⌊lam i ℓ * (T : ℝ)⌋ ≤ T ∧ T ≤ ∑ i : Fin g, ⌈mu i ℓ * (T : ℝ)⌉) ∧
      (∀ i : Fin g, 0 < n → lam i ℓ ≤ (#(G i) : ℝ) / (n : ℝ) →
        (#(G i) : ℝ) / (n : ℝ) ≤ mu i ℓ →
          ⌊lam i ℓ * (n : ℝ)⌋ ≤ (#(G i) : ℤ) ∧ (#(G i) : ℤ) ≤ ⌈mu i ℓ * (n : ℝ)⌉) := by
  have hT_real : (0 : ℝ) ≤ (T : ℝ) := Int.cast_nonneg hT
  refine ⟨⟨Int.cast_le (R := ℝ).1 ?_, Int.cast_le (R := ℝ).1 ?_⟩, fun i hn hli hmi ↦ ?_⟩
  · push_cast; exact le_trans (Finset.sum_le_sum fun _ _ ↦ Int.floor_le _)
      (by rw [← Finset.sum_mul]; linarith [mul_le_mul_of_nonneg_right hlam_sum hT_real])
  · push_cast; exact le_trans
      (by rw [← Finset.sum_mul]; linarith [mul_le_mul_of_nonneg_right hmu_sum hT_real])
      (Finset.sum_le_sum fun _ _ ↦ Int.le_ceil _)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have h1 : lam i ℓ * (n : ℝ) ≤ (#(G i) : ℝ) := (le_div_iff₀ hn_pos).1 hli
    have h2 : (#(G i) : ℝ) ≤ mu i ℓ * (n : ℝ) := (div_le_iff₀ hn_pos).1 hmi
    exact ⟨Int.floor_le_iff.2 (by push_cast; linarith),
      Int.le_ceil_iff.2 (by push_cast; linarith)⟩

/-! ### Exact integer linearization of floor and ceiling fairness bounds -/

/-- Linearized integer cumulative prefix fairness bounds for `(eta, rho)` and `(kappa, tau)`. -/
def HasLinearizedFairness {n g m : ℕ} (G : Fin g → Finset (Fin n))
    (eta rho kappa tau : Fin g → Fin m → ℤ) (y : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  (∀ i : Fin g, ∀ ℓ : Fin m,
    eta i ℓ * prefixTotal y ℓ ≤ rho i ℓ * prefixGroupCount (G i) y ℓ + (rho i ℓ - 1)) ∧
    (∀ i : Fin g, ∀ ℓ : Fin m,
      tau i ℓ * prefixGroupCount (G i) y ℓ - (tau i ℓ - 1) ≤ kappa i ℓ * prefixTotal y ℓ)
@[simp] theorem hasLinearizedFairness_iff {n g m : ℕ} {G : Fin g → Finset (Fin n)}
    {eta rho kappa tau : Fin g → Fin m → ℤ} {y : Matrix (Fin n) (Fin m) ℤ} :
    HasLinearizedFairness G eta rho kappa tau y ↔
      (∀ i : Fin g, ∀ ℓ : Fin m,
        eta i ℓ * prefixTotal y ℓ ≤ rho i ℓ * prefixGroupCount (G i) y ℓ + (rho i ℓ - 1)) ∧
        (∀ i : Fin g, ∀ ℓ : Fin m,
          tau i ℓ * prefixGroupCount (G i) y ℓ - (tau i ℓ - 1) ≤
            kappa i ℓ * prefixTotal y ℓ) := by rfl

private lemma floor_frac_mul_le_iff {eta rho T S : ℤ} (hrho : 0 < rho) :
    ⌊((eta : ℝ) / (rho : ℝ)) * (T : ℝ)⌋ ≤ S ↔ eta * T ≤ rho * S + (rho - 1) := by
  rw [Int.floor_le_iff, div_mul_eq_mul_div, div_lt_iff₀ (Int.cast_pos.2 hrho)]
  have hc : ((eta : ℝ) * (T : ℝ) < ((S : ℝ) + 1) * (rho : ℝ)) ↔ eta * T < (S + 1) * rho := by
    exact_mod_cast Iff.rfl
  rw [hc, show (S + 1) * rho = rho * S + rho by ring]; omega

private lemma le_ceil_frac_mul_iff {kappa tau T S : ℤ} (htau : 0 < tau) :
    S ≤ ⌈((kappa : ℝ) / (tau : ℝ)) * (T : ℝ)⌉ ↔ tau * S - (tau - 1) ≤ kappa * T := by
  rw [Int.le_ceil_iff, div_mul_eq_mul_div, lt_div_iff₀ (Int.cast_pos.2 htau)]
  have hc : (((S : ℝ) - 1) * (tau : ℝ) < (kappa : ℝ) * (T : ℝ)) ↔
      (S - 1) * tau < kappa * T := by exact_mod_cast Iff.rfl
  rw [hc, show (S - 1) * tau = tau * S - tau by ring]; omega

/-- Over integer assignment matrices `y`, the floor/ceiling cumulative fairness constraints with
`λ_{iℓ} = η_{iℓ} / ρ_{iℓ}` and `μ_{iℓ} = κ_{iℓ} / τ_{iℓ}` (`ρ_{iℓ}, τ_{iℓ} > 0`) are equivalent
to `HasLinearizedFairness`. -/
theorem hasIntegerPrefixFairness_iff_hasLinearizedFairness {n g m : ℕ}
    (G : Fin g → Finset (Fin n)) (lam mu : Fin g → Fin m → ℝ)
    (eta rho kappa tau : Fin g → Fin m → ℤ)
    (hlam : ∀ i ℓ, lam i ℓ = (eta i ℓ : ℝ) / (rho i ℓ : ℝ))
    (hmu : ∀ i ℓ, mu i ℓ = (kappa i ℓ : ℝ) / (tau i ℓ : ℝ))
    (hrho : ∀ i ℓ, 0 < rho i ℓ) (htau : ∀ i ℓ, 0 < tau i ℓ) (y : Matrix (Fin n) (Fin m) ℤ) :
    HasIntegerPrefixFairness G lam mu y ↔ HasLinearizedFairness G eta rho kappa tau y := by
  rw [hasIntegerPrefixFairness_iff, hasLinearizedFairness_iff]
  refine ⟨fun h ↦ ⟨fun i ℓ ↦ ?_, fun i ℓ ↦ ?_⟩, fun ⟨hlo, hhi⟩ i ℓ ↦ ?_⟩
  · have h1 := (h i ℓ).1; rw [hlam i ℓ] at h1; exact (floor_frac_mul_le_iff (hrho i ℓ)).1 h1
  · have h2 := (h i ℓ).2; rw [hmu i ℓ] at h2; exact (le_ceil_frac_mul_iff (htau i ℓ)).1 h2
  · rw [hlam i ℓ, hmu i ℓ]; exact ⟨(floor_frac_mul_le_iff (hrho i ℓ)).2 (hlo i ℓ),
      (le_ceil_frac_mul_iff (htau i ℓ)).2 (hhi i ℓ)⟩

/-- Every matrix of rational proportion bounds `(qLam, qMu)` admits canonical irreducible integer
fractions (`IsCoprime` with positive denominators) realizing `HasLinearizedFairness`. -/
theorem exists_irreducible_hasLinearizedFairness {n g m : ℕ}
    (G : Fin g → Finset (Fin n)) (qLam qMu : Fin g → Fin m → ℚ) :
    ∃ eta rho kappa tau : Fin g → Fin m → ℤ,
      (∀ i ℓ, 0 < rho i ℓ ∧ IsCoprime (eta i ℓ) (rho i ℓ) ∧
        (qLam i ℓ : ℝ) = (eta i ℓ : ℝ) / (rho i ℓ : ℝ)) ∧
      (∀ i ℓ, 0 < tau i ℓ ∧ IsCoprime (kappa i ℓ) (tau i ℓ) ∧
        (qMu i ℓ : ℝ) = (kappa i ℓ : ℝ) / (tau i ℓ : ℝ)) ∧
      ∀ y : Matrix (Fin n) (Fin m) ℤ,
        HasIntegerPrefixFairness G (fun i ℓ ↦ (qLam i ℓ : ℝ)) (fun i ℓ ↦ (qMu i ℓ : ℝ)) y ↔
          HasLinearizedFairness G eta rho kappa tau y :=
  ⟨fun i ℓ ↦ (qLam i ℓ).num, fun i ℓ ↦ ((qLam i ℓ).den : ℤ),
    fun i ℓ ↦ (qMu i ℓ).num, fun i ℓ ↦ ((qMu i ℓ).den : ℤ),
    fun i ℓ ↦ ⟨Nat.cast_pos.2 (qLam i ℓ).pos, Rat.isCoprime_num_den _, by simp [Rat.cast_def]⟩,
    fun i ℓ ↦ ⟨Nat.cast_pos.2 (qMu i ℓ).pos, Rat.isCoprime_num_den _, by simp [Rat.cast_def]⟩,
    fun y ↦ hasIntegerPrefixFairness_iff_hasLinearizedFairness G _ _ _ _ _ _
      (fun _ _ ↦ by simp [Rat.cast_def]) (fun _ _ ↦ by simp [Rat.cast_def])
      (fun i ℓ ↦ Nat.cast_pos.2 (qLam i ℓ).pos) (fun i ℓ ↦ Nat.cast_pos.2 (qMu i ℓ).pos) y⟩

/-! ### Full `n`-bucket fairness-constrained model and exact bucket-order correspondence -/

/-- Feasibility predicate of the `n`-bucket fairness-constrained weak-order IP model with empty
buckets placed at the end. -/
def IsFairnessModelFeasible {n g : ℕ} (G : Fin g → Finset (Fin n))
    (eta rho kappa tau : Fin g → Fin n → ℤ) (x : Matrix (Fin n) (Fin n) ℝ)
    (y : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ r : Fin n, ∑ u : Fin n, y r u = 1) ∧
    (∀ r u : Fin n, u.1 + 1 < n →
      (∑ v ∈ Finset.univ.filter (u < ·), y r v) ≤ ∑ s : Fin n, y s u) ∧
    (∀ r s u : Fin n, r < s → (y r u : ℝ) + (y s u : ℝ) ≤ x r s + x s r) ∧
    (∀ r s u : Fin n, r ≠ s → u.1 + 1 < n → x s r +
      (∑ v ∈ Finset.univ.filter (· ≤ u), (y r v : ℝ)) +
        (∑ v ∈ Finset.univ.filter (u < ·), (y s v : ℝ)) ≤ 2) ∧
    HasLinearizedFairness G eta rho kappa tau y ∧
    HasOffDiagBinary x ∧ (∀ r u : Fin n, y r u = 0 ∨ y r u = 1)
@[simp] theorem isFairnessModelFeasible_iff {n g : ℕ} {G : Fin g → Finset (Fin n)}
    {eta rho kappa tau : Fin g → Fin n → ℤ} {x : Matrix (Fin n) (Fin n) ℝ}
    {y : Matrix (Fin n) (Fin n) ℤ} :
    IsFairnessModelFeasible G eta rho kappa tau x y ↔ (∀ r : Fin n, ∑ u : Fin n, y r u = 1) ∧
      (∀ r u : Fin n, u.1 + 1 < n →
        (∑ v ∈ Finset.univ.filter (u < ·), y r v) ≤ ∑ s : Fin n, y s u) ∧
      (∀ r s u : Fin n, r < s → (y r u : ℝ) + (y s u : ℝ) ≤ x r s + x s r) ∧
      (∀ r s u : Fin n, r ≠ s → u.1 + 1 < n → x s r +
        (∑ v ∈ Finset.univ.filter (· ≤ u), (y r v : ℝ)) +
          (∑ v ∈ Finset.univ.filter (u < ·), (y s v : ℝ)) ≤ 2) ∧
      HasLinearizedFairness G eta rho kappa tau y ∧
      HasOffDiagBinary x ∧ (∀ r u : Fin n, y r u = 0 ∨ y r u = 1) := by rfl

/-- Canonical `n × n` binary assignment matrix of `B`, placing nonempty buckets in
`{0, …, B.numBuckets - 1}` and empty buckets at `{B.numBuckets, …, n - 1}`. -/
def BucketOrder.paddedAssignmentMatrix {n : ℕ} (B : BucketOrder n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun r u ↦ if (B.bucketIdx r : ℕ) = (u : ℕ) then 1 else 0
@[simp] theorem BucketOrder.paddedAssignmentMatrix_apply {n : ℕ} (B : BucketOrder n)
    (r u : Fin n) : B.paddedAssignmentMatrix r u =
      if (B.bucketIdx r : ℕ) = (u : ℕ) then 1 else 0 := by rfl

private lemma sum_padded_eq_ite {n : ℕ} (B : BucketOrder n) (r : Fin n) (S : Finset (Fin n)) :
    (∑ u ∈ S, B.paddedAssignmentMatrix r u) =
      if (⟨(B.bucketIdx r).1, lt_of_lt_of_le (B.bucketIdx r).2 B.numBuckets_le⟩ : Fin n) ∈ S
      then 1 else 0 := by
  let u₀ : Fin n := ⟨(B.bucketIdx r).1, lt_of_lt_of_le (B.bucketIdx r).2 B.numBuckets_le⟩
  have heq : ∀ u : Fin n, ((B.bucketIdx r : ℕ) = (u : ℕ)) ↔ u = u₀ :=
    fun u ↦ ⟨fun h ↦ Fin.ext h.symm, fun h ↦ congrArg Fin.val h.symm⟩
  simp_rw [BucketOrder.paddedAssignmentMatrix_apply, heq]; exact Finset.sum_ite_eq' S u₀ fun _ ↦ 1

private lemma row_prefix_padded_val {n : ℕ} (B : BucketOrder n) (r ℓ : Fin n) :
    (∑ u ∈ Finset.univ.filter (· ≤ ℓ), B.paddedAssignmentMatrix r u) =
      if (B.bucketIdx r : ℕ) ≤ ℓ.1 then 1 else 0 := by rw [sum_padded_eq_ite]; simp; rfl

private lemma row_suffix_padded {n : ℕ} (B : BucketOrder n) (r ℓ : Fin n) :
    (∑ u ∈ Finset.univ.filter (ℓ < ·), B.paddedAssignmentMatrix r u) =
      if ℓ.1 < (B.bucketIdx r : ℕ) then 1 else 0 := by rw [sum_padded_eq_ite]; simp; rfl

@[simp] theorem BucketOrder.prefixTotal_paddedAssignmentMatrix {n : ℕ} (B : BucketOrder n)
    (ℓ : Fin n) : prefixTotal B.paddedAssignmentMatrix ℓ = (#(B.prefixItems ℓ) : ℤ) := by
  rw [prefixTotal_def]; simp_rw [row_prefix_padded_val]; rw [Finset.sum_boole, prefixItems_def]

@[simp] theorem BucketOrder.prefixGroupCount_paddedAssignmentMatrix {n : ℕ} (B : BucketOrder n)
    (G : Finset (Fin n)) (ℓ : Fin n) :
    prefixGroupCount G B.paddedAssignmentMatrix ℓ = (#(B.prefixItems ℓ ∩ G) : ℤ) := by
  have hiff : ∀ s : Fin n, ((B.bucketIdx s : ℕ) ≤ ℓ.1) ↔ s ∈ B.prefixItems ℓ :=
    fun s ↦ by simp [prefixItems_def]
  rw [prefixGroupCount_def]; simp_rw [row_prefix_padded_val, hiff]
  rw [Finset.sum_boole, Finset.inter_comm]; rfl

private lemma existsUnique_col_eq_one {n : ℕ} {y : Matrix (Fin n) (Fin n) ℤ}
    (hsum : ∀ r : Fin n, ∑ u : Fin n, y r u = 1)
    (hbin : ∀ r u : Fin n, y r u = 0 ∨ y r u = 1) (r : Fin n) : ∃! u : Fin n, y r u = 1 := by
  have hex : ∃ u : Fin n, y r u = 1 := by
    by_contra hall; push Not at hall
    have hs := hsum r; simp [fun u ↦ (hbin r u).resolve_right (hall u)] at hs
  rcases hex with ⟨u, hu⟩; refine ⟨u, hu, fun v hv ↦ ?_⟩; by_contra hvu
  have hnonneg : ∀ w : Fin n, 0 ≤ y r w := fun w ↦ by rcases hbin r w with h0 | h1 <;> omega
  have h1 : y r v ≤ ∑ w ∈ Finset.univ.erase u, y r w :=
    Finset.single_le_sum (fun w _ ↦ hnonneg w) (Finset.mem_erase.2 ⟨hvu, Finset.mem_univ v⟩)
  have h2 := Finset.add_sum_erase Finset.univ (fun w ↦ y r w) (Finset.mem_univ u)
  have hs := hsum r; omega

private lemma downward_closed_fin_mem_iff_lt_card {n : ℕ} {I : Finset (Fin n)}
    (hdown : ∀ w ∈ I, ∀ u : Fin n, u < w → u ∈ I) (u : Fin n) : u ∈ I ↔ u.1 < #I := by
  if hne : I.Nonempty then
    let m := I.max' hne
    have hI_eq : I = Finset.univ.filter (· ≤ m) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hv ↦ I.le_max' v hv, fun hle ↦ (lt_or_eq_of_le hle).elim
        (hdown m (I.max'_mem hne) v) fun h ↦ h ▸ I.max'_mem hne⟩
    have hcard : #I = m.1 + 1 := by
      let emb : Fin (m.1 + 1) ↪ Fin n :=
        ⟨fun i ↦ ⟨i.1, by omega⟩, fun i j hij ↦ Fin.ext (by simpa using congrArg Fin.val hij)⟩
      have himg : Finset.univ.map emb = I := by
        rw [hI_eq]; ext v; simp only [Finset.mem_map, Finset.mem_univ, true_and,
          Finset.mem_filter]
        exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi]; change i.1 ≤ m.1; omega,
          fun hv ↦ ⟨⟨v.1, by have : v.1 ≤ m.1 := hv; omega⟩, Fin.ext rfl⟩⟩
      rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [hcard, hI_eq, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
    change u.1 ≤ m.1 ↔ u.1 < m.1 + 1; omega
  else rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

/-- Exact correspondence for the `n`-bucket fairness model: under `λ_{iℓ} = η_{iℓ} / ρ_{iℓ}` and
`μ_{iℓ} = κ_{iℓ} / τ_{iℓ}` (`ρ_{iℓ}, τ_{iℓ} > 0`), `(x, y)` is feasible iff there exists a bucket
order `B` satisfying `B.HasPrefixFairness G lam mu` such that `x` agrees off the diagonal with
`B.toWeakOrderMatrix` and `y = B.paddedAssignmentMatrix`. -/
theorem isFairnessModelFeasible_iff_exists_bucketOrder {n g : ℕ}
    (G : Fin g → Finset (Fin n)) (lam mu : Fin g → Fin n → ℝ)
    (eta rho kappa tau : Fin g → Fin n → ℤ)
    (hlam : ∀ i ℓ, lam i ℓ = (eta i ℓ : ℝ) / (rho i ℓ : ℝ))
    (hmu : ∀ i ℓ, mu i ℓ = (kappa i ℓ : ℝ) / (tau i ℓ : ℝ))
    (hrho : ∀ i ℓ, 0 < rho i ℓ) (htau : ∀ i ℓ, 0 < tau i ℓ)
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin n) (Fin n) ℤ} :
    IsFairnessModelFeasible G eta rho kappa tau x y ↔ ∃ B : BucketOrder n,
      B.HasPrefixFairness G lam mu ∧ (∀ r s : Fin n, r ≠ s → x r s = B.toWeakOrderMatrix r s) ∧
        y = B.paddedAssignmentMatrix := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hrow, hord_ne, htie, hord_x, hlin, hxbin, hybin⟩
    let pos : Fin n → Fin n := fun r ↦ (existsUnique_col_eq_one hrow hybin r).choose
    have hpos_spec : ∀ r u : Fin n, y r u = if u = pos r then 1 else 0 := fun r u ↦ by
      have hu := (existsUnique_col_eq_one hrow hybin r).choose_spec
      have hu1 : y r (pos r) = 1 := hu.1
      exact if heq : u = pos r then by simp [heq, hu1] else
        by simp [heq, (hybin r u).resolve_right fun h1 ↦ heq (hu.2 u h1)]
    have hsum_pos : ∀ r (S : Finset (Fin n)), (∑ v ∈ S, y r v) = if pos r ∈ S then 1 else 0 :=
      fun r S ↦ by simp_rw [hpos_spec r]; exact Finset.sum_ite_eq' S (pos r) fun _ ↦ 1
    let I : Finset (Fin n) := Finset.univ.image pos
    have hdown : ∀ w ∈ I, ∀ u : Fin n, u < w → u ∈ I := by
      intro w hw u huw; rcases Finset.mem_image.1 hw with ⟨r, _, rfl⟩
      have hu_lt : u.1 + 1 < n := by
        have hw_lt := (pos r).2; have hlt_val : u.1 < (pos r).1 := huw; omega
      have hge : 1 ≤ ∑ s : Fin n, y s u := by simpa [hsum_pos, huw] using hord_ne r u hu_lt
      have hex : ∃ s : Fin n, y s u = 1 := by
        by_contra hall; push Not at hall
        have h0 : ∑ s : Fin n, y s u = 0 :=
          Finset.sum_eq_zero fun s _ ↦ (hybin s u).resolve_right (hall s)
        omega
      rcases hex with ⟨s, hsu⟩; have hsp := hpos_spec s u; split_ifs at hsp with heq
      · exact Finset.mem_image.2 ⟨s, Finset.mem_univ s, heq.symm⟩
      · omega
    let p := #I
    have hp_le : p ≤ n := by simpa [p] using I.card_le_univ
    let idx : Fin n → Fin p := fun r ↦ ⟨(pos r).1,
      (downward_closed_fin_mem_iff_lt_card hdown (pos r)).1
        (Finset.mem_image.2 ⟨r, Finset.mem_univ r, rfl⟩)⟩
    have hidx_surj : Function.Surjective idx := fun u ↦ by
      rcases Finset.mem_image.1 ((downward_closed_fin_mem_iff_lt_card hdown
        ⟨u.1, lt_of_lt_of_le u.2 hp_le⟩).2 u.2) with ⟨r, _, hr⟩
      exact ⟨r, Fin.ext (by simpa [idx] using congrArg Fin.val hr)⟩
    let B := BucketOrder.ofSurjective idx hidx_surj
    have hB_idx : ∀ r : Fin n, (B.bucketIdx r : ℕ) = (pos r).1 := fun r ↦ by
      rw [BucketOrder.bucketIdx_ofSurjective]
    have hy_eq : y = B.paddedAssignmentMatrix := by
      ext r u; rw [hpos_spec r u, B.paddedAssignmentMatrix_apply, hB_idx r]
      exact if heq : u = pos r then heq ▸ by simp else
        by simp [heq, show (pos r : ℕ) ≠ (u : ℕ) from fun hv ↦ heq (Fin.ext hv.symm)]
    have htie_ne : ∀ a b u : Fin n, a ≠ b → (y a u : ℝ) + (y b u : ℝ) ≤ x a b + x b a :=
      fun a b u hab ↦
        (lt_or_gt_of_ne hab).elim (htie a b u) fun hgt ↦ by linarith [htie b a u hgt]
    have hcomp_ne : ∀ a b : Fin n, a ≠ b → 1 ≤ x a b + x b a := fun a b hab ↦ by
      have hya : (y a (pos a) : ℝ) = 1 := by simp [hpos_spec]
      have hyb : (0 : ℝ) ≤ (y b (pos a) : ℝ) :=
        (hybin b (pos a)).elim (fun h0 ↦ by simp [h0]) (fun h1 ↦ by simp [h1])
      linarith [htie_ne a b (pos a) hab]
    have hzero_of_lt : ∀ a b : Fin n, a ≠ b → pos a < pos b → x b a = 0 := fun a b hab hlt ↦ by
      have hu_lt : (pos a).1 + 1 < n := by
        have hb_lt := (pos b).2; have hlt_val : (pos a).1 < (pos b).1 := hlt; omega
      have hord := hord_x a b (pos a) hab hu_lt
      have hsa : (∑ v ∈ Finset.univ.filter (· ≤ pos a), (y a v : ℝ)) = 1 := by
        exact_mod_cast (by rw [hsum_pos]; simp : ∑ v ∈ Finset.univ.filter (· ≤ pos a), y a v = 1)
      have hsb : (∑ v ∈ Finset.univ.filter (pos a < ·), (y b v : ℝ)) = 1 := by
        exact_mod_cast (by
          rw [hsum_pos]; simp [hlt] : ∑ v ∈ Finset.univ.filter (pos a < ·), y b v = 1)
      exact (hasOffDiagBinary_iff.1 hxbin b a (Ne.symm hab)).resolve_right (by linarith)
    have hx_eq : ∀ r s : Fin n, r ≠ s → x r s = B.toWeakOrderMatrix r s := fun r s hrs ↦ by
      have hle_iff : B.bucketIdx r ≤ B.bucketIdx s ↔ pos r ≤ pos s := by
        change (B.bucketIdx r : ℕ) ≤ (B.bucketIdx s : ℕ) ↔ (pos r : ℕ) ≤ (pos s : ℕ)
        rw [hB_idx r, hB_idx s]
      rw [B.toWeakOrderMatrix_apply]
      rcases lt_trichotomy (pos r) (pos s) with hlt | heq | hgt
      · have hxsr0 := hzero_of_lt r s hrs hlt; have hc := hcomp_ne r s hrs
        simp [hle_iff.2 hlt.le, (hasOffDiagBinary_iff.1 hxbin r s hrs).resolve_left (by linarith)]
      · have hyr : (y r (pos r) : ℝ) = 1 := by simp [hpos_spec]
        have hys : (y s (pos r) : ℝ) = 1 := by simp [hpos_spec, heq]
        have h2 := htie_ne r s (pos r) hrs; have hs_le := hxbin.le_one (Ne.symm hrs)
        simp [hle_iff.2 heq.le, (hasOffDiagBinary_iff.1 hxbin r s hrs).resolve_left (by linarith)]
      · have hnle : ¬ B.bucketIdx r ≤ B.bucketIdx s := by rw [hle_iff]; exact not_le.2 hgt
        simp [hnle, hzero_of_lt s r (Ne.symm hrs) hgt]
    have hfair_int : HasIntegerPrefixFairness G lam mu B.paddedAssignmentMatrix := hy_eq ▸
      (hasIntegerPrefixFairness_iff_hasLinearizedFairness G lam mu eta rho kappa tau
        hlam hmu hrho htau y).2 hlin
    refine ⟨B, BucketOrder.hasPrefixFairness_iff.2 fun i ℓ ↦ ?_, hx_eq, hy_eq⟩
    simpa using hasIntegerPrefixFairness_iff.1 hfair_int i ℓ
  · rintro ⟨B, hB_fair, hx_eq, rfl⟩
    have hybin_B : ∀ r u : Fin n,
        B.paddedAssignmentMatrix r u = 0 ∨ B.paddedAssignmentMatrix r u = 1 := fun r u ↦ by
      rw [B.paddedAssignmentMatrix_apply]; split_ifs <;> simp
    have hnonneg_B : ∀ r u : Fin n, 0 ≤ B.paddedAssignmentMatrix r u := fun r u ↦ by
      rcases hybin_B r u with h0 | h1 <;> omega
    refine ⟨fun r ↦ by rw [sum_padded_eq_ite]; simp, ?_, ?_, ?_, ?_, ?_, hybin_B⟩
    · intro r u _; rw [row_suffix_padded]; split_ifs with hlt
      · have hlt_p : u.1 < B.numBuckets := lt_trans hlt (B.bucketIdx r).2
        rcases B.nonempty_bucket ⟨u.1, hlt_p⟩ with ⟨s₀, hs₀⟩
        have hs₀1 : B.paddedAssignmentMatrix s₀ u = 1 := by
          simp [congrArg Fin.val ((B.mem_buckets_iff_bucketIdx_eq s₀ ⟨u.1, hlt_p⟩).1 hs₀)]
        rw [← hs₀1]; exact Finset.single_le_sum (fun s _ ↦ hnonneg_B s u) (Finset.mem_univ s₀)
      · exact Finset.sum_nonneg fun s _ ↦ hnonneg_B s u
    · intro r s u hrs
      have hcomp := hasWeakOrderComparability_iff.1
        B.isWeakOrderFeasible_toWeakOrderMatrix.comparability r s hrs
      rw [B.toWeakOrderMatrix_apply, B.toWeakOrderMatrix_apply] at hcomp
      rw [hx_eq r s (ne_of_lt hrs), hx_eq s r (ne_of_gt hrs), B.paddedAssignmentMatrix_apply,
        B.paddedAssignmentMatrix_apply]
      by_cases hru : (B.bucketIdx r : ℕ) = u.1 <;> by_cases hsu : (B.bucketIdx s : ℕ) = u.1
      · simp [Fin.ext (hru.trans hsu.symm), hsu]
      · simp [hru, hsu]; linarith
      · simp [hru, hsu]; linarith
      · simp [hru, hsu]; linarith
    · intro r s u hrs _; rw [hx_eq s r (Ne.symm hrs), B.toWeakOrderMatrix_apply]
      have hp1 : (∑ v ∈ Finset.univ.filter (· ≤ u), (B.paddedAssignmentMatrix r v : ℝ)) =
          if (B.bucketIdx r : ℕ) ≤ u.1 then 1 else 0 := by
        exact_mod_cast row_prefix_padded_val B r u
      have hp2 : (∑ v ∈ Finset.univ.filter (u < ·), (B.paddedAssignmentMatrix s v : ℝ)) =
          if u.1 < (B.bucketIdx s : ℕ) then 1 else 0 := by exact_mod_cast row_suffix_padded B s u
      rw [hp1, hp2]; split_ifs with hsr <;> norm_num
      have hle : (B.bucketIdx s : ℕ) ≤ (B.bucketIdx r : ℕ) := hsr; omega
    · refine (hasIntegerPrefixFairness_iff_hasLinearizedFairness G lam mu eta rho kappa tau
        hlam hmu hrho htau B.paddedAssignmentMatrix).1 ?_
      exact hasIntegerPrefixFairness_iff.2 fun i ℓ ↦ by
        simpa using BucketOrder.hasPrefixFairness_iff.1 hB_fair i ℓ
    · exact hasOffDiagBinary_iff.2 fun r s hrs ↦ hx_eq r s hrs ▸
        hasOffDiagBinary_iff.1 B.isWeakOrderFeasible_toWeakOrderMatrix.binary r s hrs

/-! ### Fair OBOP, structural count variants, and canonical group partitions -/

/-- Explicit per-bucket group cardinality bounds `L_{iu} ≤ ∑_{r ∈ G_i} y_{ru} ≤ U_{iu}`. -/
def HasBucketGroupBounds {n g m : ℕ} (G : Fin g → Finset (Fin n))
    (L U : Fin g → Fin m → ℤ) (y : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  ∀ i : Fin g, ∀ u : Fin m, L i u ≤ (∑ r ∈ G i, y r u) ∧ (∑ r ∈ G i, y r u) ≤ U i u
@[simp] theorem hasBucketGroupBounds_iff {n g m : ℕ} {G : Fin g → Finset (Fin n)}
    {L U : Fin g → Fin m → ℤ} {y : Matrix (Fin n) (Fin m) ℤ} :
    HasBucketGroupBounds G L U y ↔
      ∀ i : Fin g, ∀ u : Fin m, L i u ≤ (∑ r ∈ G i, y r u) ∧ (∑ r ∈ G i, y r u) ≤ U i u := by rfl

/-- Explicit cumulative prefix group bounds `L_{iℓ} ≤ ∑_{r ∈ G_i} ∑_{u ≤ ℓ} y_{ru} ≤ U_{iℓ}`. -/
def HasPrefixGroupBounds {n g m : ℕ} (G : Fin g → Finset (Fin n))
    (L U : Fin g → Fin m → ℤ) (y : Matrix (Fin n) (Fin m) ℤ) : Prop := ∀ i : Fin g, ∀ ℓ : Fin m,
  L i ℓ ≤ prefixGroupCount (G i) y ℓ ∧ prefixGroupCount (G i) y ℓ ≤ U i ℓ
@[simp] theorem hasPrefixGroupBounds_iff {n g m : ℕ} {G : Fin g → Finset (Fin n)}
    {L U : Fin g → Fin m → ℤ} {y : Matrix (Fin n) (Fin m) ℤ} :
    HasPrefixGroupBounds G L U y ↔ ∀ i : Fin g, ∀ ℓ : Fin m,
      L i ℓ ≤ prefixGroupCount (G i) y ℓ ∧ prefixGroupCount (G i) y ℓ ≤ U i ℓ := by rfl

/-- Summing per-bucket bounds `HasBucketGroupBounds` over `u ≤ ℓ` gives `HasPrefixGroupBounds`. -/
theorem HasBucketGroupBounds.hasPrefixGroupBounds {n g m : ℕ} {G : Fin g → Finset (Fin n)}
    {L U : Fin g → Fin m → ℤ} {y : Matrix (Fin n) (Fin m) ℤ}
    (h : HasBucketGroupBounds G L U y) :
    HasPrefixGroupBounds G (fun i ℓ ↦ ∑ u ∈ Finset.univ.filter (· ≤ ℓ), L i u)
      (fun i ℓ ↦ ∑ u ∈ Finset.univ.filter (· ≤ ℓ), U i u) y := by
  rw [hasPrefixGroupBounds_iff]; intro i ℓ
  rw [prefixGroupCount_def, Finset.sum_comm (f := fun s u ↦ y s u)]
  exact ⟨Finset.sum_le_sum fun u _ ↦ (h i u).1, Finset.sum_le_sum fun u _ ↦ (h i u).2⟩

/-- Under prescribed bucket sizes `∑_r y_{ru} = q_u`, each cumulative prefix total equals
`∑_{u ≤ ℓ} q_u`, reducing `HasIntegerPrefixFairness` directly to `HasPrefixGroupBounds`. -/
theorem prefixTotal_and_fairness_of_prescribed_sizes {n g m : ℕ}
    (G : Fin g → Finset (Fin n)) (lam mu : Fin g → Fin m → ℝ)
    {y : Matrix (Fin n) (Fin m) ℤ} {q : Fin m → ℤ} (hq : ∀ u : Fin m, ∑ r : Fin n, y r u = q u) :
    (∀ ℓ : Fin m, prefixTotal y ℓ = ∑ u ∈ Finset.univ.filter (· ≤ ℓ), q u) ∧
      (HasIntegerPrefixFairness G lam mu y ↔ HasPrefixGroupBounds G
        (fun i ℓ ↦ ⌊lam i ℓ * ((∑ u ∈ Finset.univ.filter (· ≤ ℓ), q u : ℤ) : ℝ)⌋)
        (fun i ℓ ↦ ⌈mu i ℓ * ((∑ u ∈ Finset.univ.filter (· ≤ ℓ), q u : ℤ) : ℝ)⌉) y) := by
  have htot : ∀ ℓ : Fin m, prefixTotal y ℓ = ∑ u ∈ Finset.univ.filter (· ≤ ℓ), q u := fun ℓ ↦ by
    rw [prefixTotal_def, Finset.sum_comm (f := fun r u ↦ y r u)]
    exact Finset.sum_congr rfl fun u _ ↦ hq u
  exact ⟨htot, by simp only [hasIntegerPrefixFairness_iff, hasPrefixGroupBounds_iff, htot]⟩

/-- Group-fairness bounds `L_i ≤ ∑_{r ∈ G_i} z_r ≤ U_i` on the collapsed tail of TCU-`k`. -/
def HasTCUTailFairness {n g : ℕ} (G : Fin g → Finset (Fin n)) (L U : Fin g → ℝ)
    (z : Fin n → ℝ) : Prop := ∀ i : Fin g, L i ≤ (∑ r ∈ G i, z r) ∧ (∑ r ∈ G i, z r) ≤ U i
@[simp] theorem hasTCUTailFairness_iff {n g : ℕ} {G : Fin g → Finset (Fin n)} {L U : Fin g → ℝ}
    {z : Fin n → ℝ} : HasTCUTailFairness G L U z ↔
      ∀ i : Fin g, L i ≤ (∑ r ∈ G i, z r) ∧ (∑ r ∈ G i, z r) ≤ U i := by rfl

/-- On `B.tailIndicator`, `HasTCUTailFairness` bounds `#(B.lastBucket hpos ∩ G i)`. -/
theorem BucketOrder.hasTCUTailFairness_tailIndicator_iff {n g : ℕ} (B : BucketOrder n)
    (hpos : 0 < B.numBuckets) (G : Fin g → Finset (Fin n)) (L U : Fin g → ℝ) :
    HasTCUTailFairness G L U B.tailIndicator ↔ ∀ i : Fin g,
      L i ≤ (#(B.lastBucket hpos ∩ G i) : ℝ) ∧ (#(B.lastBucket hpos ∩ G i) : ℝ) ≤ U i := by
  rw [hasTCUTailFairness_iff]; refine forall_congr' fun i ↦ ?_
  have hsum : (∑ r ∈ G i, B.tailIndicator r) = (#(B.lastBucket hpos ∩ G i) : ℝ) := by
    simp only [tailIndicator_apply, ← B.mem_lastBucket_iff hpos]
    rw [Finset.sum_boole, Finset.inter_comm]; rfl
  rw [hsum]

/-- Global-proportion fairness parameter `λ_{iℓ} = μ_{iℓ} = |G_i| / n`. -/
noncomputable def globalPropBounds {n g m : ℕ} (G : Fin g → Finset (Fin n)) :
    Fin g → Fin m → ℝ := fun i _ ↦ (#(G i) : ℝ) / (n : ℝ)
@[simp] theorem globalPropBounds_apply {n g m : ℕ} (G : Fin g → Finset (Fin n)) (i : Fin g)
    (ℓ : Fin m) : globalPropBounds G i ℓ = (#(G i) : ℝ) / (n : ℝ) := by rfl

/-- For `0 < n`, the single-bucket weak order (`B.numBuckets = 1`) satisfies `HasPrefixFairness`
under `globalPropBounds G` for every family of groups `G`. -/
theorem exists_hasPrefixFairness_globalPropBounds {n g : ℕ} (hn : 0 < n)
    (G : Fin g → Finset (Fin n)) : ∃ B : BucketOrder n,
      B.numBuckets = 1 ∧ B.HasPrefixFairness G (globalPropBounds G) (globalPropBounds G) := by
  have hsurj : Function.Surjective (fun _ : Fin n ↦ (0 : Fin 1)) :=
    fun u ↦ ⟨⟨0, hn⟩, Subsingleton.elim _ u⟩
  let B := BucketOrder.ofSurjective (fun _ : Fin n ↦ (0 : Fin 1)) hsurj
  refine ⟨B, rfl, BucketOrder.hasPrefixFairness_iff.2 fun i ℓ ↦ ?_⟩
  have hpref : B.prefixItems ℓ = Finset.univ := by ext r; simp [BucketOrder.prefixItems_def, B]
  rw [hpref, Finset.univ_inter, Finset.card_univ, Fintype.card_fin, globalPropBounds_apply,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')]
  have hfl : ⌊(#(G i) : ℝ)⌋ = (#(G i) : ℤ) := by exact_mod_cast Int.floor_intCast (#(G i) : ℤ)
  have hcl : ⌈(#(G i) : ℝ)⌉ = (#(G i) : ℤ) := by exact_mod_cast Int.ceil_intCast (#(G i) : ℤ)
  rw [hfl, hcl]; exact ⟨le_rfl, le_rfl⟩

/-- Index-threshold two-group partition separating items with 1-based index `r + 1 ≤ 0.8 n` from
items with `r + 1 > 0.8 n`. -/
def indexThresholdPartition (n : ℕ) : Fin 2 → Finset (Fin n)
  | 0 => Finset.univ.filter fun r : Fin n ↦ 5 * (r.1 + 1) ≤ 4 * n
  | 1 => Finset.univ.filter fun r : Fin n ↦ 4 * n < 5 * (r.1 + 1)

/-- The index-threshold partition forms a pairwise disjoint cover of `Finset.univ` matching the
`0.8 n` real threshold on 1-based item indices. -/
theorem indexThresholdPartition_isPartition (n : ℕ) :
    (∀ r : Fin n, r ∈ indexThresholdPartition n 0 ↔ ((r.1 + 1 : ℕ) : ℝ) ≤ (0.8 : ℝ) * (n : ℝ)) ∧
      Pairwise (fun i j ↦ Disjoint (indexThresholdPartition n i) (indexThresholdPartition n j)) ∧
      Finset.univ.biUnion (indexThresholdPartition n) = Finset.univ := by
  refine ⟨fun r ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · simp only [indexThresholdPartition, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Nat.cast_le (α := ℝ)]; push_cast; constructor <;> intro h <;> linarith
  · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · dsimp [indexThresholdPartition]; rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    · dsimp [indexThresholdPartition]; rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
  · ext r; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact if h : 5 * (r.1 + 1) ≤ 4 * n then ⟨0, by simp [indexThresholdPartition, h]⟩ else
      ⟨1, by simp [indexThresholdPartition]; omega⟩

/-- Residue-class three-group partition grouping items by their 1-based index `(r + 1) mod 3`. -/
def residueModThreePartition (n : ℕ) (i : Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun r : Fin n ↦ (r.1 + 1) % 3 = i.1

/-- The modulo-`3` residue-class groups form a pairwise disjoint cover of `Finset.univ`. -/
theorem residueModThreePartition_isPartition (n : ℕ) :
    Pairwise (fun i j ↦ Disjoint (residueModThreePartition n i) (residueModThreePartition n j)) ∧
      Finset.univ.biUnion (residueModThreePartition n) = Finset.univ := by
  refine ⟨fun i j hij ↦ ?_, Finset.ext fun r ↦ ?_⟩
  · dsimp [residueModThreePartition]; rw [Finset.disjoint_filter]
    exact fun _ _ hi hj ↦ hij (Fin.ext (hi.symm.trans hj))
  · simp only [Finset.mem_biUnion, Finset.mem_univ, residueModThreePartition, Finset.mem_filter,
      true_and, iff_true]
    exact ⟨⟨(r.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩, rfl⟩

/-- Optimality predicate for the Fair Optimal Bucket Order Problem under `(lam, mu)`. -/
def IsFairOBOPOptimal {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (G : Fin g → Finset (Fin n)) (lam mu : Fin g → Fin n → ℝ) (B : BucketOrder n) : Prop :=
  B.HasPrefixFairness G lam mu ∧
    ∀ B' : BucketOrder n, B'.HasPrefixFairness G lam mu →
      obopDist B.bucketMatrix C ≤ obopDist B'.bucketMatrix C
@[simp] theorem isFairOBOPOptimal_iff {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {G : Fin g → Finset (Fin n)} {lam mu : Fin g → Fin n → ℝ} {B : BucketOrder n} :
    IsFairOBOPOptimal C G lam mu B ↔ B.HasPrefixFairness G lam mu ∧
      ∀ B' : BucketOrder n, B'.HasPrefixFairness G lam mu →
        obopDist B.bucketMatrix C ≤ obopDist B'.bucketMatrix C := by rfl

/-- Fair OBOP cost comparison: any Fair OBOP optimum `B_fair` has objective value at least that of
any unconstrained OBOP optimum `B_std`, with equality if and only if some unconstrained OBOP
optimum already satisfies `HasPrefixFairness G lam mu`. -/
theorem fairOBOP_eq_obop_iff {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {G : Fin g → Finset (Fin n)} {lam mu : Fin g → Fin n → ℝ}
    {B_std B_fair : BucketOrder n}
    (hstd : IsOBOPOptimal C B_std) (hfair : IsFairOBOPOptimal C G lam mu B_fair) :
    obopDist B_std.bucketMatrix C ≤ obopDist B_fair.bucketMatrix C ∧
      (obopDist B_fair.bucketMatrix C = obopDist B_std.bucketMatrix C ↔
        ∃ B₀ : BucketOrder n, IsOBOPOptimal C B₀ ∧ B₀.HasPrefixFairness G lam mu) := by
  refine ⟨isOBOPOptimal_iff.1 hstd B_fair, ⟨fun heq ↦ ?_, fun ⟨B₀, hB₀_opt, hB₀_fair⟩ ↦ ?_⟩⟩
  · refine ⟨B_fair, isOBOPOptimal_iff.2 fun B' ↦ ?_, hfair.1⟩
    rw [heq]; exact isOBOPOptimal_iff.1 hstd B'
  · linarith [isOBOPOptimal_iff.1 hstd B_fair, hfair.2 B₀ hB₀_fair,
      isOBOPOptimal_iff.1 hB₀_opt B_std]

/-- Any optimal solution `(x, z, d)` of the TCU-`k` OBOP MILP (`k < n`) induces a TCU-`k` OBOP
optimal bucket order `B` with `obopMILPObj d = D(B, C)`. -/
theorem IsTCUFeasible.isTCUOBOPOptimal_of_milp {n k : ℕ} (hk : k < n)
    {C x d : Matrix (Fin n) (Fin n) ℝ} {z : Fin n → ℝ}
    (hC : IsPairOrderMatrix C) (hfeas : IsTCUFeasible k x z) (hd : HasOBOPDevBounds C x d)
    (hmin : ∀ (x' d' : Matrix (Fin n) (Fin n) ℝ) (z' : Fin n → ℝ),
      IsTCUFeasible k x' z' → HasOBOPDevBounds C x' d' → obopMILPObj d ≤ obopMILPObj d') :
    IsTCUOBOPOptimal C k (BucketOrder.ofWeakOrderFeasible hfeas.isWeakOrderFeasible) ∧
      obopMILPObj d =
        obopDist (BucketOrder.ofWeakOrderFeasible hfeas.isWeakOrderFeasible).bucketMatrix C := by
  have hlo := obopDist_le_obopMILPObj hC (isOBOPMILPFeasible_iff.2 ⟨hfeas.isWeakOrderFeasible, hd⟩)
  rcases (isTCUFeasible_iff_exists_bucketOrder hk).1 hfeas with ⟨B₀, hB₀_tail, hx₀, _⟩
  have hBeq : BucketOrder.ofWeakOrderFeasible hfeas.isWeakOrderFeasible = B₀ :=
    (BucketOrder.ofWeakOrderFeasible_congr hfeas.isWeakOrderFeasible
      B₀.isWeakOrderFeasible_toWeakOrderMatrix hx₀).trans B₀.ofWeakOrderFeasible_toWeakOrderMatrix
  have htail : (BucketOrder.ofWeakOrderFeasible hfeas.isWeakOrderFeasible).HasTailSize k :=
    hBeq ▸ hB₀_tail
  have hub : ∀ B' : BucketOrder n, B'.HasTailSize k → obopMILPObj d ≤ obopDist B'.bucketMatrix C :=
    fun B' hB' ↦ by
      have hhi := hmin B'.toWeakOrderMatrix (tightOBOPDev C B'.toWeakOrderMatrix) B'.tailIndicator
        (B'.isTCUFeasible_toWeakOrderMatrix hk.le hB')
        (hasOBOPDevBounds_tightOBOPDev C B'.toWeakOrderMatrix)
      rwa [B'.obopMILPObj_tightOBOPDev_toWeakOrderMatrix hC] at hhi
  exact ⟨⟨htail, fun B' hB' ↦ le_trans hlo (hub B' hB')⟩, le_antisymm (hub _ htail) hlo⟩

/-- Any optimal solution `(x, y, d)` of the Fair OBOP MILP induces a Fair OBOP optimal bucket order
`B` with `obopMILPObj d = D(B, C)`. -/
theorem IsFairnessModelFeasible.isFairOBOPOptimal_of_milp {n g : ℕ}
    (G : Fin g → Finset (Fin n)) (lam mu : Fin g → Fin n → ℝ)
    (eta rho kappa tau : Fin g → Fin n → ℤ)
    (hlam : ∀ i ℓ, lam i ℓ = (eta i ℓ : ℝ) / (rho i ℓ : ℝ))
    (hmu : ∀ i ℓ, mu i ℓ = (kappa i ℓ : ℝ) / (tau i ℓ : ℝ))
    (hrho : ∀ i ℓ, 0 < rho i ℓ) (htau : ∀ i ℓ, 0 < tau i ℓ)
    {C x d : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin n) (Fin n) ℤ}
    (hC : IsPairOrderMatrix C) (hfeas : IsFairnessModelFeasible G eta rho kappa tau x y)
    (hd : HasOBOPDevBounds C x d)
    (hmin : ∀ (x' d' : Matrix (Fin n) (Fin n) ℝ) (y' : Matrix (Fin n) (Fin n) ℤ),
      IsFairnessModelFeasible G eta rho kappa tau x' y' → HasOBOPDevBounds C x' d' →
        obopMILPObj d ≤ obopMILPObj d') :
    ∃ B : BucketOrder n,
      IsFairOBOPOptimal C G lam mu B ∧
        (∀ r s : Fin n, r ≠ s → x r s = B.toWeakOrderMatrix r s) ∧
        y = B.paddedAssignmentMatrix ∧
        obopMILPObj d = obopDist B.bucketMatrix C := by
  classical
  rcases (isFairnessModelFeasible_iff_exists_bucketOrder G lam mu eta rho kappa tau
    hlam hmu hrho htau).1 hfeas with ⟨B₀, hB₀_fair, hx₀, hy₀⟩
  have hx₀_feas : IsWeakOrderFeasible x :=
    isWeakOrderFeasible_iff.2
      ⟨hasWeakOrderComparability_iff.2 fun r s hrs ↦ by
        rw [hx₀ r s hrs.ne, hx₀ s r hrs.ne']
        exact hasWeakOrderComparability_iff.1
          B₀.isWeakOrderFeasible_toWeakOrderMatrix.comparability r s hrs,
       hasWeakOrderTransitivity_iff.2 fun r s t hrs hst htr ↦ by
        rw [hx₀ r s hrs, hx₀ s t hst, hx₀ r t htr.symm]
        exact hasWeakOrderTransitivity_iff.1
          B₀.isWeakOrderFeasible_toWeakOrderMatrix.transitivity r s t hrs hst htr,
       hfeas.2.2.2.2.2.1⟩
  have hlo : obopDist B₀.bucketMatrix C ≤ obopMILPObj d := by
    have hlo0 := obopDist_le_obopMILPObj hC (isOBOPMILPFeasible_iff.2 ⟨hx₀_feas, hd⟩)
    have hBeq : BucketOrder.ofWeakOrderFeasible hx₀_feas = B₀ :=
      (BucketOrder.ofWeakOrderFeasible_congr hx₀_feas
        B₀.isWeakOrderFeasible_toWeakOrderMatrix hx₀).trans
        B₀.ofWeakOrderFeasible_toWeakOrderMatrix
    rwa [hBeq] at hlo0
  have hub : ∀ B' : BucketOrder n, B'.HasPrefixFairness G lam mu →
      obopMILPObj d ≤ obopDist B'.bucketMatrix C := fun B' hB' ↦ by
    have hfeas' : IsFairnessModelFeasible G eta rho kappa tau
        B'.toWeakOrderMatrix B'.paddedAssignmentMatrix :=
      (isFairnessModelFeasible_iff_exists_bucketOrder G lam mu eta rho kappa tau
        hlam hmu hrho htau).2 ⟨B', hB', fun _ _ _ ↦ rfl, rfl⟩
    have hhi := hmin B'.toWeakOrderMatrix (tightOBOPDev C B'.toWeakOrderMatrix)
      B'.paddedAssignmentMatrix hfeas' (hasOBOPDevBounds_tightOBOPDev C B'.toWeakOrderMatrix)
    rwa [B'.obopMILPObj_tightOBOPDev_toWeakOrderMatrix hC] at hhi
  refine ⟨B₀, ⟨hB₀_fair, fun B' hB' ↦ le_trans hlo (hub B' hB')⟩, hx₀, hy₀,
    le_antisymm (hub B₀ hB₀_fair) hlo⟩

/-- Combined fixed-`p` assignment + linearized cumulative fairness feasibility (`main.tex:958`),
dropping empty-at-end ordering and imposing `1 ≤ ∑ r, y_{ru}` for `u ∈ Fin p`. -/
def IsPBucketFairFeasible {n g p : ℕ} (G : Fin g → Finset (Fin n))
    (eta rho kappa tau : Fin g → Fin p → ℤ) (x : Matrix (Fin n) (Fin n) ℝ)
    (y : Matrix (Fin n) (Fin p) ℤ) : Prop :=
  IsPBucketAssignFeasible x (Matrix.of fun r u ↦ (y r u : ℝ)) ∧
    HasLinearizedFairness G eta rho kappa tau y
@[simp] theorem isPBucketFairFeasible_iff {n g p : ℕ} {G : Fin g → Finset (Fin n)}
    {eta rho kappa tau : Fin g → Fin p → ℤ} {x : Matrix (Fin n) (Fin n) ℝ}
    {y : Matrix (Fin n) (Fin p) ℤ} :
    IsPBucketFairFeasible G eta rho kappa tau x y ↔
      IsPBucketAssignFeasible x (Matrix.of fun r u ↦ (y r u : ℝ)) ∧
        HasLinearizedFairness G eta rho kappa tau y := by rfl

/-- Exact correspondence for the fixed-`p` + fairness variant (`main.tex:958`): `(x, y)` is
feasible iff `x` and `y` arise from a `p`-bucket order satisfying `HasIntegerPrefixFairness` on
`p` buckets. -/
theorem isPBucketFairFeasible_iff_exists_bucketOrder {n g p : ℕ}
    (G : Fin g → Finset (Fin n)) (lam mu : Fin g → Fin p → ℝ)
    (eta rho kappa tau : Fin g → Fin p → ℤ)
    (hlam : ∀ i ℓ, lam i ℓ = (eta i ℓ : ℝ) / (rho i ℓ : ℝ))
    (hmu : ∀ i ℓ, mu i ℓ = (kappa i ℓ : ℝ) / (tau i ℓ : ℝ))
    (hrho : ∀ i ℓ, 0 < rho i ℓ) (htau : ∀ i ℓ, 0 < tau i ℓ)
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin n) (Fin p) ℤ} :
    IsPBucketFairFeasible G eta rho kappa tau x y ↔
      ∃ B : BucketOrder n, ∃ hnum : B.numBuckets = p,
        (∀ r s : Fin n, r ≠ s → x r s = B.toWeakOrderMatrix r s) ∧
        (∀ r u, y r u = if Fin.cast hnum (B.bucketIdx r) = u then 1 else 0) ∧
        HasIntegerPrefixFairness G lam mu y := by
  rw [isPBucketFairFeasible_iff, ← hasIntegerPrefixFairness_iff_hasLinearizedFairness
    G lam mu eta rho kappa tau hlam hmu hrho htau]
  constructor
  · rintro ⟨hp, hfair⟩
    have hspec := hp.ofWeakOrderFeasible_spec
    have hbin_y := (isPBucketAssignFeasible_iff.1 hp).2.2.2.2.2
    let B := BucketOrder.ofWeakOrderFeasible hp.isWeakOrderFeasible
    refine ⟨B, hspec.1, hspec.2.2, fun r u ↦ ?_, hfair⟩
    have hreal : (y r u : ℝ) = if Fin.cast hspec.1 (B.bucketIdx r) = u then 1 else 0 := by
      rcases hbin_y r u with hy0 | hy1
      · simp only [Matrix.of_apply] at hy0
        rw [hy0, ite_eq_right_iff.2 fun heq ↦ by
          have := (hspec.2.1 r u).2 (congrArg Fin.val heq)
          simp only [Matrix.of_apply] at this; linarith]
      · simp only [Matrix.of_apply] at hy1
        rw [hy1, ite_eq_left_iff.2 fun hne ↦ by
          exact absurd (Fin.ext ((hspec.2.1 r u).1 hy1)) hne]
    split_ifs with heq <;> simp only [heq, ↓reduceIte] at hreal
    · exact_mod_cast hreal
    · exact_mod_cast hreal
  · rintro ⟨B, hnum, hx_eq, hy_eq, hfair⟩
    refine ⟨?_, hfair⟩
    have hB := isPBucketAssignFeasible_iff.1 (B.isPBucketAssignFeasible_toAssignMatrixCast hnum)
    have hy_mat : (Matrix.of fun r u ↦ (y r u : ℝ)) = B.toAssignMatrixCast hnum := by
      ext r u; simp [hy_eq r u, BucketOrder.toAssignMatrixCast_apply]
    rw [hy_mat, isPBucketAssignFeasible_iff]
    refine ⟨hB.1, hB.2.1, fun r s u hrs ↦ ?_, fun r s u hrs hu ↦ ?_,
      hasOffDiagBinary_iff.2 fun r s hrs ↦ hx_eq r s hrs ▸
        hasOffDiagBinary_iff.1 B.isWeakOrderFeasible_toWeakOrderMatrix.binary r s hrs,
      hB.2.2.2.2.2⟩
    · rw [hx_eq r s hrs.ne, hx_eq s r hrs.ne']; exact hB.2.2.1 r s u hrs
    · rw [hx_eq s r hrs.symm]; exact hB.2.2.2.1 r s u hrs hu

/-- Combined prescribed-size assignment + cumulative fairness feasibility (`main.tex:959-963`),
which `prefixTotal_and_fairness_of_prescribed_sizes` reduces to fixed cumulative prefix bounds
on `∑_{u ≤ ℓ} q_u`. -/
def IsPrescribedSizeFairFeasible {n g p : ℕ} (G : Fin g → Finset (Fin n)) (q : Fin p → ℕ)
    (eta rho kappa tau : Fin g → Fin p → ℤ) (x : Matrix (Fin n) (Fin n) ℝ)
    (y : Matrix (Fin n) (Fin p) ℤ) : Prop :=
  IsPrescribedSizeAssignFeasible q x (Matrix.of fun r u ↦ (y r u : ℝ)) ∧
    HasLinearizedFairness G eta rho kappa tau y

/-- Exact bucket-order characterization of combined prescribed-size + cumulative fairness
feasibility (`main.tex:959-963`) when `∀ u, 1 ≤ q u`. -/
theorem isPrescribedSizeFairFeasible_iff_exists_bucketOrder {n g p : ℕ}
    (G : Fin g → Finset (Fin n)) (q : Fin p → ℕ) (hq : ∀ u : Fin p, 1 ≤ q u)
    (lam mu : Fin g → Fin p → ℝ) (eta rho kappa tau : Fin g → Fin p → ℤ)
    (hlam : ∀ i ℓ, lam i ℓ = (eta i ℓ : ℝ) / (rho i ℓ : ℝ))
    (hmu : ∀ i ℓ, mu i ℓ = (kappa i ℓ : ℝ) / (tau i ℓ : ℝ))
    (hrho : ∀ i ℓ, 0 < rho i ℓ) (htau : ∀ i ℓ, 0 < tau i ℓ)
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin n) (Fin p) ℤ} :
    IsPrescribedSizeFairFeasible G q eta rho kappa tau x y ↔
      ∃ B : BucketOrder n, ∃ hnum : B.numBuckets = p,
        (∀ u : Fin B.numBuckets, #(B.buckets u) = q (Fin.cast hnum u)) ∧
        (∀ r s : Fin n, r ≠ s → x r s = B.toWeakOrderMatrix r s) ∧
        (∀ r u, y r u = if Fin.cast hnum (B.bucketIdx r) = u then 1 else 0) ∧
        HasPrefixGroupBounds G
          (fun i ℓ ↦ ⌊lam i ℓ * ((∑ u ∈ Finset.univ.filter (· ≤ ℓ), (q u : ℤ) : ℤ) : ℝ)⌋)
          (fun i ℓ ↦ ⌈mu i ℓ * ((∑ u ∈ Finset.univ.filter (· ≤ ℓ), (q u : ℤ) : ℤ) : ℝ)⌉) y := by
  constructor
  · rintro ⟨hpresc, hlin⟩
    rcases (isPBucketFairFeasible_iff_exists_bucketOrder G lam mu eta rho kappa tau
      hlam hmu hrho htau).1 ⟨hpresc.isPBucketAssignFeasible hq, hlin⟩ with
      ⟨B, hnum, hx_eq, hy_eq, hfair_int⟩
    have hBeq : BucketOrder.ofWeakOrderFeasible hpresc.isWeakOrderFeasible = B :=
      (BucketOrder.ofWeakOrderFeasible_congr hpresc.isWeakOrderFeasible
        B.isWeakOrderFeasible_toWeakOrderMatrix hx_eq).trans B.ofWeakOrderFeasible_toWeakOrderMatrix
    have hcomp := hpresc.blocks_toComposition hq
    rw [hBeq] at hcomp
    rcases (B.blocks_toComposition_eq_ofFn_iff q).1 hcomp with ⟨_, hcard⟩
    have hq_col : ∀ u : Fin p, ∑ r : Fin n, y r u = (q u : ℤ) := fun u ↦ by
      have hcol := (isPrescribedSizeAssignFeasible_iff.1 hpresc).2.1 u
      simp only [Matrix.of_apply] at hcol
      exact_mod_cast hcol
    exact ⟨B, hnum, hcard, hx_eq, hy_eq,
      ((prefixTotal_and_fairness_of_prescribed_sizes G lam mu hq_col).2).1 hfair_int⟩
  · rintro ⟨B, hnum, hcard, hx_eq, hy_eq, hbounds⟩
    subst hnum
    have hq_col : ∀ u : Fin B.numBuckets, ∑ r : Fin n, y r u = (q u : ℤ) := fun u ↦ by
      simp_rw [hy_eq, Fin.cast_refl, id_eq]
      rw [Finset.sum_boole, ← B.buckets_eq_filter u, hcard u]
      rfl
    have hfair_int := ((prefixTotal_and_fairness_of_prescribed_sizes G lam mu hq_col).2).2 hbounds
    have hpb := (isPBucketFairFeasible_iff_exists_bucketOrder G lam mu eta rho kappa tau
      hlam hmu hrho htau).2 ⟨B, rfl, hx_eq, hy_eq, hfair_int⟩
    have hpb1 := isPBucketAssignFeasible_iff.1 hpb.1
    exact ⟨isPrescribedSizeAssignFeasible_iff.2 ⟨hpb1.1,
      fun u ↦ by simp only [Matrix.of_apply]; exact_mod_cast hq_col u, hpb1.2.2⟩, hpb.2⟩

/-- Combined TCU-`k` + collapsed-tail group-fairness feasibility (`main.tex:965-967`). -/
def IsTCUFairFeasible {n g : ℕ} (k : ℕ) (G : Fin g → Finset (Fin n)) (L U : Fin g → ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : Prop :=
  IsTCUFeasible k x z ∧ HasTCUTailFairness G L U z

/-- Exact bucket-order characterization of combined TCU-`k` + tail-fairness feasibility for
`k < n`. -/
theorem isTCUFairFeasible_iff_exists_bucketOrder {n g k : ℕ} (hk : k < n)
    (G : Fin g → Finset (Fin n)) (L U : Fin g → ℝ)
    {x : Matrix (Fin n) (Fin n) ℝ} {z : Fin n → ℝ} :
    IsTCUFairFeasible k G L U x z ↔ ∃ B : BucketOrder n, ∃ hpos : 0 < B.numBuckets,
      #(B.lastBucket hpos) = n - k ∧
      (∀ i : Fin g, L i ≤ (#(B.lastBucket hpos ∩ G i) : ℝ) ∧
        (#(B.lastBucket hpos ∩ G i) : ℝ) ≤ U i) ∧
      (∀ r s : Fin n, r ≠ s → x r s = B.toWeakOrderMatrix r s) ∧ z = B.tailIndicator := by
  unfold IsTCUFairFeasible
  rw [isTCUFeasible_iff_exists_bucketOrder hk]
  constructor
  · rintro ⟨⟨B, ⟨hpos, hcard⟩, hx_eq, hzeq⟩, htail⟩
    refine ⟨B, hpos, hcard, ?_, hx_eq, hzeq⟩
    rwa [hzeq, B.hasTCUTailFairness_tailIndicator_iff hpos] at htail
  · rintro ⟨B, hpos, hcard, hbounds, hx_eq, hzeq⟩
    refine ⟨⟨B, ⟨hpos, hcard⟩, hx_eq, hzeq⟩, ?_⟩
    rwa [hzeq, B.hasTCUTailFairness_tailIndicator_iff hpos]

end

end Papers.arxiv_2511_19345
