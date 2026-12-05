module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilai Liu, Yuxuan Tian, Xiangyuan Wang,
   Yuhan Wu, Wenhao Wu, Tong Yang, Gaogang Xie, "ResidualSketch: Enhancing Layer Efficiency and
   Error Reduction in Hierarchical Heavy Hitter Detection with ResNet Innovations",
   arXiv:2505.12445, https://arxiv.org/abs/2505.12445. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.CountMin.Basic
public import CslibFrontier.Probability.PMF.Coin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2505_12445.PMFExpect

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Level Residual Block (CocoSketch without Circular Dependency Removal)

This module formalizes the single-level Residual Block data structure and insertion algorithm
(Section 3.1, `main.tex:430-450` and Algorithm 1 lines `476-495`), the single-level
unbiasedness analysis of Theorem 1 (Section 4.3, `main.tex:628-637`), and the incremental
variance analysis of Section 4.4 (`main.tex:644-646`) of `arXiv:2505.12445`.

## Main definitions

* `Papers.arxiv_2505_12445.Bucket`, `Papers.arxiv_2505_12445.Block`: key-value buckets
  arranged in `g` hashed arrays of `b` buckets each (`B_i[j][m]`).
* `Papers.arxiv_2505_12445.blockSubsetEst`, `Papers.arxiv_2505_12445.blockPointEst`:
  bucket-scan subset/prefix and point-query estimators.
* `Papers.arxiv_2505_12445.replaceProb`: emulated PPS replacement probability
  `P_f = v_f / (B_min.v + v_f)`.
* `Papers.arxiv_2505_12445.blockInsertStep`, `Papers.arxiv_2505_12445.runBlock`:
  single-step randomized insertion (Cases 1, 2, 3) and stream execution.

## Main results

* `Papers.arxiv_2505_12445.case3_expected_increase_old_key`,
  `Papers.arxiv_2505_12445.case3_expected_increase_new_key`: exact expected-increase identities
  from the proof of Theorem 1 (`main.tex:630, 634`).
* `Papers.arxiv_2505_12445.blockInsertStep_subsetEst_expect`,
  `Papers.arxiv_2505_12445.runBlock_subsetEst_unbiased`,
  `Papers.arxiv_2505_12445.runBlock_pointEst_unbiased`: exact unbiasedness for arbitrary
  subset/prefix and point queries across arbitrary streams.
* `Papers.arxiv_2505_12445.blockInsertStep_total_var_increment`: exact single-step total
  variance increment `2 · v_f · B_min.v` (Section 4.4, `main.tex:645`).
* `Papers.arxiv_2505_12445.variance_increment_mono`: monotonicity of incremental variance
  in `B_min.v`.
* `Papers.arxiv_2505_12445.runBlock_subsetEst_var_eq_sum`: exact cumulative variance
  decomposition over a stream via the law of total variance.
-/

public section

namespace Papers.arxiv_2505_12445

open Cslib.DataStructure.CountMin
open Cslib.Probability.PMF
open scoped unitInterval

/-- A key-value bucket storing an optional flow key and its nonnegative counter (`main.tex:430`).
An empty bucket has `key = none` and `val = 0`. -/
@[ext]
public structure Bucket (K : Type*) where
  /-- Stored flow key (`none` if the bucket is vacant). -/
  key : Option K
  /-- Stored attribute value (counter). -/
  val : ℕ

/-- The empty bucket `(none, 0)`. -/
@[expose]
public def Bucket.empty {K : Type*} : Bucket K := ⟨none, 0⟩

@[simp]
public theorem Bucket.empty_key {K : Type*} : (Bucket.empty : Bucket K).key = none := rfl

@[simp]
public theorem Bucket.empty_val {K : Type*} : (Bucket.empty : Bucket K).val = 0 := rfl

/-- A single-level Residual Block consisting of `g` hashed arrays, each with `b` buckets
(`B_i[j][m]` for `1 ≤ j ≤ g`, `1 ≤ m ≤ b_i`, `main.tex:430`). -/
@[ext]
public structure Block (K : Type*) (g b : ℕ) where
  /-- Bucket table indexed by hash array `j : Fin g` and slot `m : Fin b`. -/
  table : Fin g → Fin b → Bucket K

/-- An initialized empty Residual Block with all buckets vacant (`none, 0`). -/
@[expose]
public def Block.empty {K : Type*} {g b : ℕ} : Block K g b :=
  ⟨fun _ _ => Bucket.empty⟩

@[simp]
public theorem Block.empty_table {K : Type*} {g b : ℕ} (j : Fin g) (m : Fin b) :
    (Block.empty : Block K g b).table j m = Bucket.empty := rfl

/-- Update a single bucket `(j₀, m₀)` in a `Block`. -/
@[expose]
public def Block.set {K : Type*} {g b : ℕ} (B : Block K g b) (j₀ : Fin g) (m₀ : Fin b)
    (bkt : Bucket K) : Block K g b :=
  ⟨fun j m => if j = j₀ ∧ m = m₀ then bkt else B.table j m⟩

public theorem Block.table_set {K : Type*} {g b : ℕ} (B : Block K g b) (j₀ j : Fin g)
    (m₀ m : Fin b) (bkt : Bucket K) :
    (B.set j₀ m₀ bkt).table j m = if j = j₀ ∧ m = m₀ then bkt else B.table j m := rfl

@[simp]
public theorem Block.set_self {K : Type*} {g b : ℕ} (B : Block K g b) (j₀ : Fin g) (m₀ : Fin b)
    (bkt : Bucket K) : (B.set j₀ m₀ bkt).table j₀ m₀ = bkt := by
  simp [Block.set]

public theorem Block.set_ne {K : Type*} {g b : ℕ} (B : Block K g b) {j₀ j : Fin g}
    {m₀ m : Fin b} (h : ¬ (j = j₀ ∧ m = m₀)) (bkt : Bucket K) :
    (B.set j₀ m₀ bkt).table j m = B.table j m := by
  simp [Block.set, h]

/-- Well-formedness invariant: every vacant bucket (`key = none`) has zero value. -/
public def Block.WellFormed {K : Type*} {g b : ℕ} (B : Block K g b) : Prop :=
  ∀ j m, (B.table j m).key = none → (B.table j m).val = 0

/-- Key-uniqueness and hash-placement invariant: every stored key `k` resides at its own hashed
slot `(j, h j k)` and appears in at most one bucket across all `g` arrays. -/
public def Block.UniqueKeys {K : Type*} {g b : ℕ} (h : Fin g → K → Fin b)
    (B : Block K g b) : Prop :=
  (∀ j m k, (B.table j m).key = some k → h j k = m) ∧
  (∀ j₁ m₁ j₂ m₂ k, (B.table j₁ m₁).key = some k → (B.table j₂ m₂).key = some k →
    j₁ = j₂ ∧ m₁ = m₂)

/-- Empty blocks are well-formed. -/
public theorem Block.wellFormed_empty {K : Type*} {g b : ℕ} :
    (Block.empty : Block K g b).WellFormed :=
  fun _ _ _ => rfl

/-- Empty blocks satisfy `UniqueKeys`. -/
public theorem Block.uniqueKeys_empty {K : Type*} {g b : ℕ} (h : Fin g → K → Fin b) :
    (Block.empty : Block K g b).UniqueKeys h :=
  ⟨fun _ _ _ hk => by simp [Block.empty, Bucket.empty] at hk,
   fun _ _ _ _ _ hk _ => by simp [Block.empty, Bucket.empty] at hk⟩

/-- Contribution of a single bucket to a subset query `P : K → Prop`. -/
@[expose]
public def bucketContrib {K : Type*} (bkt : Bucket K) (P : K → Prop) [DecidablePred P] : ℕ :=
  match bkt.key with
  | some k => if P k then bkt.val else 0
  | none => 0

@[simp]
public theorem bucketContrib_empty {K : Type*} (P : K → Prop) [DecidablePred P] :
    bucketContrib (Bucket.empty : Bucket K) P = 0 := rfl

@[simp]
public theorem bucketContrib_none {K : Type*} (v : ℕ) (P : K → Prop) [DecidablePred P] :
    bucketContrib ⟨none, v⟩ P = 0 := rfl

@[simp]
public theorem bucketContrib_some {K : Type*} (k : K) (v : ℕ) (P : K → Prop) [DecidablePred P] :
    bucketContrib ⟨some k, v⟩ P = if P k then v else 0 := rfl

/-- Subset / APK query estimator over a Residual Block (`main.tex:514`): sum of counter values
over all buckets whose stored key satisfies `P`. -/
@[expose]
public def blockSubsetEst {K : Type*} {g b : ℕ} (B : Block K g b) (P : K → Prop)
    [DecidablePred P] : ℕ :=
  ∑ j : Fin g, ∑ m : Fin b, bucketContrib (B.table j m) P

/-- Point-query estimator `V̂(x)` over a Residual Block. -/
@[expose]
public def blockPointEst {K : Type*} {g b : ℕ} [DecidableEq K] (B : Block K g b) (x : K) : ℕ :=
  blockSubsetEst B (· = x)

/-- Subset estimator on a `1 × 1` Residual Block reduces to its sole bucket. -/
public theorem blockSubsetEst_one_one {K : Type*} (B : Block K 1 1) (P : K → Prop)
    [DecidablePred P] :
    blockSubsetEst B P = bucketContrib (B.table 0 0) P := by
  simp [blockSubsetEst]

/-- Subset estimator on a `1 × 2` Residual Block reduces to the sum of its two buckets. -/
public theorem blockSubsetEst_one_two {K : Type*} (B : Block K 1 2) (P : K → Prop)
    [DecidablePred P] :
    blockSubsetEst B P = bucketContrib (B.table 0 0) P + bucketContrib (B.table 0 1) P := by
  simp [blockSubsetEst, Fin.sum_univ_two]

/-- Point-query estimator on a `1 × 1` Residual Block reduces to its sole bucket. -/
public theorem blockPointEst_one_one {K : Type*} [DecidableEq K] (B : Block K 1 1) (x : K) :
    blockPointEst B x = bucketContrib (B.table 0 0) (· = x) :=
  blockSubsetEst_one_one B (· = x)

/-- Total counter mass stored across all buckets of a Residual Block. -/
@[expose]
public def blockTotalVal {K : Type*} {g b : ℕ} (B : Block K g b) : ℕ :=
  ∑ j : Fin g, ∑ m : Fin b, (B.table j m).val

/-- True subset frequency `∑_{(f, v) ∈ s, P f} v` of a predicate `P` in stream `s`. -/
@[expose]
public def subsetFreq {K : Type*} (s : List (K × ℕ)) (P : K → Prop) [DecidablePred P] : ℕ :=
  match s with
  | [] => 0
  | u :: rest => (if P u.1 then u.2 else 0) + subsetFreq rest P

@[simp]
public theorem subsetFreq_nil {K : Type*} (P : K → Prop) [DecidablePred P] :
    subsetFreq ([] : List (K × ℕ)) P = 0 := rfl

@[simp]
public theorem subsetFreq_cons {K : Type*} (u : K × ℕ) (s : List (K × ℕ))
    (P : K → Prop) [DecidablePred P] :
    subsetFreq (u :: s) P = (if P u.1 then u.2 else 0) + subsetFreq s P := rfl

/-- Point subset frequency coincides with `Cslib.DataStructure.CountMin.frequency`. -/
public theorem subsetFreq_eq_frequency {K : Type*} [DecidableEq K]
    (s : List (K × ℕ)) (x : K) :
    subsetFreq s (· = x) = frequency s x := by
  induction s with
  | nil => rfl
  | cons u s ih => simp [frequency_cons, ih]

/-- Empty block has subset estimate `0`. -/
@[simp]
public theorem blockSubsetEst_empty {K : Type*} {g b : ℕ} (P : K → Prop) [DecidablePred P] :
    blockSubsetEst (Block.empty : Block K g b) P = 0 := by
  simp [blockSubsetEst, Block.empty, Bucket.empty, bucketContrib]

/-- Empty block has total value `0`. -/
@[simp]
public theorem blockTotalVal_empty {K : Type*} {g b : ℕ} :
    blockTotalVal (Block.empty : Block K g b) = 0 := by
  simp [blockTotalVal, Block.empty, Bucket.empty]

/-- Effect of updating a single bucket `(j₀, m₀)` on `blockSubsetEst` in `ℝ`. -/
public theorem blockSubsetEst_set_real {K : Type*} {g b : ℕ} (B : Block K g b)
    (j₀ : Fin g) (m₀ : Fin b) (bkt : Bucket K) (P : K → Prop) [DecidablePred P] :
    (blockSubsetEst (B.set j₀ m₀ bkt) P : ℝ) =
      (blockSubsetEst B P : ℝ) - (bucketContrib (B.table j₀ m₀) P : ℝ) +
        (bucketContrib bkt P : ℝ) := by
  have hnat :
      blockSubsetEst (B.set j₀ m₀ bkt) P + bucketContrib (B.table j₀ m₀) P =
        blockSubsetEst B P + bucketContrib bkt P := by
    unfold blockSubsetEst
    have hsplit : ∀ (f : Fin g → Fin b → ℕ),
        (∑ j : Fin g, ∑ m : Fin b, f j m) =
          f j₀ m₀ +
            ((∑ m ∈ Finset.univ.erase m₀, f j₀ m) +
              ∑ j ∈ Finset.univ.erase j₀, ∑ m : Fin b, f j m) := by
      intro f
      rw [← Finset.add_sum_erase Finset.univ (fun j => ∑ m : Fin b, f j m) (Finset.mem_univ j₀)]
      rw [← Finset.add_sum_erase Finset.univ (fun m => f j₀ m) (Finset.mem_univ m₀)]
      omega
    rw [hsplit (fun j m => bucketContrib ((B.set j₀ m₀ bkt).table j m) P),
        hsplit (fun j m => bucketContrib (B.table j m) P)]
    have hrow : ∑ m ∈ Finset.univ.erase m₀, bucketContrib ((B.set j₀ m₀ bkt).table j₀ m) P =
        ∑ m ∈ Finset.univ.erase m₀, bucketContrib (B.table j₀ m) P := by
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
      rw [Block.set_ne B (by intro h; exact hne h.2)]
    have hother : ∑ j ∈ Finset.univ.erase j₀, ∑ m : Fin b,
          bucketContrib ((B.set j₀ m₀ bkt).table j m) P =
        ∑ j ∈ Finset.univ.erase j₀, ∑ m : Fin b, bucketContrib (B.table j m) P := by
      refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun m _ => ?_))
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      rw [Block.set_ne B (by intro h; exact hne h.1)]
    rw [Block.set_self, hrow, hother]
    omega
  have hreal : ((blockSubsetEst (B.set j₀ m₀ bkt) P + bucketContrib (B.table j₀ m₀) P : ℕ) : ℝ) =
      ((blockSubsetEst B P + bucketContrib bkt P : ℕ) : ℝ) :=
    congrArg Nat.cast hnat
  push_cast at hreal
  linarith

/-- Effect of updating a single bucket `(j₀, m₀)` on `blockTotalVal`. -/
public theorem blockTotalVal_set_add {K : Type*} {g b : ℕ} (B : Block K g b)
    (j₀ : Fin g) (m₀ : Fin b) (k : Option K) (v : ℕ) :
    blockTotalVal (B.set j₀ m₀ ⟨k, (B.table j₀ m₀).val + v⟩) = blockTotalVal B + v := by
  unfold blockTotalVal
  have hsplit : ∀ (f : Fin g → Fin b → ℕ),
      (∑ j : Fin g, ∑ m : Fin b, f j m) =
        f j₀ m₀ +
          ((∑ m ∈ Finset.univ.erase m₀, f j₀ m) +
            ∑ j ∈ Finset.univ.erase j₀, ∑ m : Fin b, f j m) := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ (fun j => ∑ m : Fin b, f j m) (Finset.mem_univ j₀)]
    rw [← Finset.add_sum_erase Finset.univ (fun m => f j₀ m) (Finset.mem_univ m₀)]
    omega
  rw [hsplit (fun j m => ((B.set j₀ m₀ ⟨k, (B.table j₀ m₀).val + v⟩).table j m).val),
      hsplit (fun j m => (B.table j m).val)]
  have hrow : ∑ m ∈ Finset.univ.erase m₀,
        ((B.set j₀ m₀ ⟨k, (B.table j₀ m₀).val + v⟩).table j₀ m).val =
      ∑ m ∈ Finset.univ.erase m₀, (B.table j₀ m).val := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
    rw [Block.set_ne B (by intro h; exact hne h.2)]
  have hother : ∑ j ∈ Finset.univ.erase j₀, ∑ m : Fin b,
        ((B.set j₀ m₀ ⟨k, (B.table j₀ m₀).val + v⟩).table j m).val =
      ∑ j ∈ Finset.univ.erase j₀, ∑ m : Fin b, (B.table j m).val := by
    refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun m _ => ?_))
    have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    rw [Block.set_ne B (by intro h; exact hne h.1)]
  rw [Block.set_self, hrow, hother]
  dsimp only
  omega

/-- First matching hash-array index `j` where `B[j][h j f].key = some f`
(Algorithm 1, `main.tex:478-479`). -/
@[expose]
public def findMatchRow {K : Type*} {g b : ℕ} [DecidableEq K]
    (h : Fin g → K → Fin b) (B : Block K g b) (f : K) : Option (Fin g) :=
  (List.finRange g).find? (fun j => decide ((B.table j (h j f)).key = some f))

/-- If `findMatchRow` returns `some j`, then bucket `(j, h j f)` holds key `some f`. -/
public theorem findMatchRow_eq_some {K : Type*} {g b : ℕ} [DecidableEq K]
    {h : Fin g → K → Fin b} {B : Block K g b} {f : K} {j : Fin g}
    (hj : findMatchRow h B f = some j) :
    (B.table j (h j f)).key = some f := by
  have hpred := List.find?_some hj
  exact of_decide_eq_true hpred

/-- If `findMatchRow` returns `none`, then no hashed bucket `(j, h j f)` holds key `some f`. -/
public theorem findMatchRow_eq_none {K : Type*} {g b : ℕ} [DecidableEq K]
    {h : Fin g → K → Fin b} {B : Block K g b} {f : K}
    (hnone : findMatchRow h B f = none) (j : Fin g) :
    (B.table j (h j f)).key ≠ some f := by
  have hpred := List.find?_eq_none.mp hnone j (List.mem_finRange j)
  intro heq
  exact hpred (decide_eq_true heq)

/-- For a single hash array (`g = 1`), `findMatchRow` returns `some 0` when bucket `(0, h 0 f)`
stores `some f`. -/
public theorem findMatchRow_one_eq_some {K : Type*} {b : ℕ} [DecidableEq K]
    (h : Fin 1 → K → Fin b) (B : Block K 1 b) (f : K)
    (heq : (B.table 0 (h 0 f)).key = some f) :
    findMatchRow h B f = some 0 := by
  simp [findMatchRow, List.finRange, heq]

/-- For a single hash array (`g = 1`), `findMatchRow` returns `none` when bucket `(0, h 0 f)`
does not store `some f`. -/
public theorem findMatchRow_one_eq_none {K : Type*} {b : ℕ} [DecidableEq K]
    (h : Fin 1 → K → Fin b) (B : Block K 1 b) (f : K)
    (hne : (B.table 0 (h 0 f)).key ≠ some f) :
    findMatchRow h B f = none := by
  simp [findMatchRow, List.finRange, hne]

private def minRowAux {g : ℕ} (val : Fin g → ℕ) : List (Fin g) → Fin g → Fin g
  | [], best => best
  | j :: rest, best =>
    if val j < val best then minRowAux val rest j else minRowAux val rest best

private lemma minRowAux_le {g : ℕ} (val : Fin g → ℕ) (xs : List (Fin g)) (best : Fin g) :
    val (minRowAux val xs best) ≤ val best ∧
      ∀ j ∈ xs, val (minRowAux val xs best) ≤ val j := by
  induction xs generalizing best with
  | nil => simp [minRowAux]
  | cons x rest ih =>
    simp only [minRowAux]
    split_ifs with hlt
    · rcases ih x with ⟨hle, hall⟩
      refine ⟨le_trans hle (Nat.le_of_lt hlt), fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hmem
      · exact hle
      · exact hall j hmem
    · rcases ih best with ⟨hle, hall⟩
      refine ⟨hle, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hmem
      · exact le_trans hle (Nat.le_of_not_lt hlt)
      · exact hall j hmem

/-- Hash-array index `MinPos` minimizing `B[j][h j f].val` over `j : Fin g`
(Algorithm 1, `main.tex:486-488`). -/
public def minBucketRow {K : Type*} {g b : ℕ} [NeZero g]
    (h : Fin g → K → Fin b) (B : Block K g b) (f : K) : Fin g :=
  minRowAux (fun j => (B.table j (h j f)).val) (List.finRange g)
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne g)⟩

/-- `minBucketRow` achieves the minimum bucket value across all `g` hashed buckets for `f`. -/
public theorem minBucketRow_le {K : Type*} {g b : ℕ} [NeZero g]
    (h : Fin g → K → Fin b) (B : Block K g b) (f : K) (j : Fin g) :
    (B.table (minBucketRow h B f) (h (minBucketRow h B f) f)).val ≤ (B.table j (h j f)).val := by
  unfold minBucketRow
  exact (minRowAux_le (fun i => (B.table i (h i f)).val) (List.finRange g)
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne g)⟩).2 j (List.mem_finRange j)

/-- Emulated PPS replacement probability `P_f = v_f / (v_old + v_f) ∈ [0, 1]`
(`main.tex:450, 628`). -/
@[expose]
public noncomputable def replaceProb (vOld vNew : ℕ) (hpos : 0 < vOld + vNew) : I :=
  ⟨(vNew : ℝ) / ((vOld + vNew : ℕ) : ℝ),
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
     (div_le_one (Nat.cast_pos.mpr hpos)).mpr (by
       exact_mod_cast Nat.le_add_left vNew vOld)⟩⟩

@[simp]
public theorem replaceProb_coe (vOld vNew : ℕ) (hpos : 0 < vOld + vNew) :
    (replaceProb vOld vNew hpos : ℝ) = (vNew : ℝ) / ((vOld + vNew : ℕ) : ℝ) := rfl

/-- Exact expected-increase identity for the evicted/retained bucket key in Case 3
(Theorem 1 proof, `main.tex:630`):
`P_f · 0 + (1 - P_f) · (B_min.v + v_f) - B_min.v = 0`. -/
public theorem case3_expected_increase_old_key (vOld vNew : ℕ) (hpos : 0 < vOld + vNew) :
    let p : ℝ := replaceProb vOld vNew hpos
    p * 0 + (1 - p) * ((vOld : ℝ) + (vNew : ℝ)) - (vOld : ℝ) = 0 := by
  have hden : ((vOld : ℝ) + (vNew : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < ((vOld + vNew : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
    push_cast at this
    linarith
  dsimp only
  rw [replaceProb_coe]
  push_cast
  field_simp [hden]
  ring

/-- Exact expected-increase identity for the incoming key `f_p` in Case 3
(Theorem 1 proof, `main.tex:634`):
`P_f · (B_min.v + v_f) + (1 - P_f) · 0 - 0 = v_f`. -/
public theorem case3_expected_increase_new_key (vOld vNew : ℕ) (hpos : 0 < vOld + vNew) :
    let p : ℝ := replaceProb vOld vNew hpos
    p * ((vOld : ℝ) + (vNew : ℝ)) + (1 - p) * 0 - 0 = (vNew : ℝ) := by
  have hden : ((vOld : ℝ) + (vNew : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < ((vOld + vNew : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
    push_cast at this
    linarith
  dsimp only
  rw [replaceProb_coe]
  push_cast
  field_simp [hden]
  ring

/-- Single-level Residual Block (CocoSketch) insertion kernel (`main.tex:444-450, 476-495`):
- Case 1 (match found at `j`): deterministically increment `B[j][h j f].val` by `v`.
- Case 2/3 (no match): locate `jMin = minBucketRow h B f`, increment value by `v`, and
  replace the key with `some f` with probability `P_f = v / (B_min.val + v)` (which is `1`
  whenever `B_min` is vacant, subsuming Case 2). -/
public noncomputable def blockInsertStep {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (B : Block K g b) (u : K × ℕ) : PMF (Block K g b) :=
  if hv : u.2 = 0 then
    PMF.pure B
  else
    match findMatchRow h B u.1 with
    | some j =>
      let m := h j u.1
      PMF.pure (B.set j m ⟨some u.1, (B.table j m).val + u.2⟩)
    | none =>
      let jMin := minBucketRow h B u.1
      let mMin := h jMin u.1
      let old := B.table jMin mMin
      let p := replaceProb old.val u.2 (by omega)
      (coin p).map (fun rep =>
        B.set jMin mMin ⟨if rep then some u.1 else old.key, old.val + u.2⟩)

/-- Semantic API for `blockInsertStep` in Case 1 (matching key found at row `j`). -/
public theorem blockInsertStep_of_findMatch_some {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (B : Block K g b) (u : K × ℕ) (hv : u.2 ≠ 0) {j : Fin g}
    (hfind : findMatchRow h B u.1 = some j) :
    blockInsertStep h B u =
      PMF.pure (B.set j (h j u.1) ⟨some u.1, (B.table j (h j u.1)).val + u.2⟩) := by
  unfold blockInsertStep
  simp [hv, hfind]

/-- Semantic API for `blockInsertStep` in Case 2/3 (no matching key found). -/
public theorem blockInsertStep_of_findMatch_none {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (B : Block K g b) (u : K × ℕ) (hv : u.2 ≠ 0)
    (hfind : findMatchRow h B u.1 = none) :
    let jMin := minBucketRow h B u.1
    let mMin := h jMin u.1
    let old := B.table jMin mMin
    blockInsertStep h B u =
      (coin (replaceProb old.val u.2 (by omega))).map (fun rep =>
        B.set jMin mMin ⟨if rep then some u.1 else old.key, old.val + u.2⟩) := by
  unfold blockInsertStep
  simp [hv, hfind]

/-- Finite-support preservation for a single insertion step. -/
public theorem finite_support_blockInsertStep {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (B : Block K g b) (u : K × ℕ) :
    (blockInsertStep h B u).support.Finite := by
  unfold blockInsertStep
  split_ifs
  · exact finite_support_pure B
  · cases findMatchRow h B u.1 with
    | some j => exact finite_support_pure _
    | none => exact finite_support_map (finite_support_coin _) _

/-- `blockInsertStep` preserves `Block.WellFormed` on its entire support. -/
public theorem blockInsertStep_wellFormed {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) {B B' : Block K g b} (hWF : B.WellFormed) (u : K × ℕ)
    (hmem : B' ∈ (blockInsertStep h B u).support) :
    B'.WellFormed := by
  unfold blockInsertStep at hmem
  split_ifs at hmem with hv
  · rw [PMF.mem_support_pure_iff] at hmem
    subst hmem
    exact hWF
  · cases hfind : findMatchRow h B u.1 with
    | some j =>
      simp only [hfind, PMF.mem_support_pure_iff] at hmem
      subst hmem
      intro j' m' hkey
      by_cases hjm : j' = j ∧ m' = h j u.1
      · rcases hjm with ⟨rfl, rfl⟩
        simp at hkey
      · rw [Block.set_ne B hjm] at hkey ⊢
        exact hWF j' m' hkey
    | none =>
      simp only [hfind, PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨rep, hrep, rfl⟩
      intro j' m' hkey
      set jMin := minBucketRow h B u.1
      set mMin := h jMin u.1
      by_cases hjm : j' = jMin ∧ m' = mMin
      · rcases hjm with ⟨rfl, rfl⟩
        simp only [Block.set_self] at hkey ⊢
        cases rep with
        | true => simp at hkey
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hkey
          have hval0 : (B.table jMin mMin).val = 0 := hWF jMin mMin hkey
          have hprob : (coin (replaceProb (B.table jMin mMin).val u.2 (by omega)) false) ≠ 0 :=
            (PMF.mem_support_iff _ _).mp hrep
          rw [Cslib.Probability.PMF.coin_apply] at hprob
          simp only [Bool.false_eq_true, ↓reduceIte, replaceProb_coe, hval0, zero_add] at hprob
          have hu : (u.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv
          rw [div_self hu, sub_self, ENNReal.ofReal_zero] at hprob
          exact absurd rfl hprob
      · rw [Block.set_ne B hjm] at hkey ⊢
        exact hWF j' m' hkey

/-- `blockInsertStep` preserves `Block.UniqueKeys` on its entire support. -/
public theorem blockInsertStep_uniqueKeys {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) {B B' : Block K g b} (hU : B.UniqueKeys h) (u : K × ℕ)
    (hmem : B' ∈ (blockInsertStep h B u).support) :
    B'.UniqueKeys h := by
  unfold blockInsertStep at hmem
  split_ifs at hmem with hv
  · rw [PMF.mem_support_pure_iff] at hmem
    subst hmem
    exact hU
  · cases hfind : findMatchRow h B u.1 with
    | some j =>
      simp only [hfind, PMF.mem_support_pure_iff] at hmem
      subst hmem
      have hmatch := findMatchRow_eq_some hfind
      constructor
      · intro j' m' k hk
        by_cases hjm : j' = j ∧ m' = h j u.1
        · rcases hjm with ⟨rfl, rfl⟩
          simp only [Block.set_self, Option.some.injEq] at hk
          subst hk
          rfl
        · rw [Block.set_ne B hjm] at hk
          exact hU.1 j' m' k hk
      · intro j₁ m₁ j₂ m₂ k hk₁ hk₂
        have heq_key : ∀ j' m', ((B.set j (h j u.1)
            ⟨some u.1, (B.table j (h j u.1)).val + u.2⟩).table j' m').key =
            (B.table j' m').key := by
          intro j' m'
          by_cases hjm : j' = j ∧ m' = h j u.1
          · rcases hjm with ⟨rfl, rfl⟩
            simp [hmatch]
          · rw [Block.set_ne B hjm]
        rw [heq_key] at hk₁ hk₂
        exact hU.2 j₁ m₁ j₂ m₂ k hk₁ hk₂
    | none =>
      simp only [hfind, PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨rep, _, rfl⟩
      set jMin := minBucketRow h B u.1
      set mMin := h jMin u.1
      have hnone := findMatchRow_eq_none hfind
      constructor
      · intro j' m' k hk
        by_cases hjm : j' = jMin ∧ m' = mMin
        · rcases hjm with ⟨rfl, rfl⟩
          simp only [Block.set_self] at hk
          cases rep with
          | true =>
            simp only [↓reduceIte, Option.some.injEq] at hk
            subst hk
            rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hk
            exact hU.1 jMin mMin k hk
        · rw [Block.set_ne B hjm] at hk
          exact hU.1 j' m' k hk
      · intro j₁ m₁ j₂ m₂ k hk₁ hk₂
        cases rep with
        | true =>
          have hnot_old : ∀ j' m', (B.table j' m').key ≠ some u.1 := by
            intro j' m' hkey
            have hm' := hU.1 j' m' u.1 hkey
            subst hm'
            exact hnone j' hkey
          by_cases h1 : j₁ = jMin ∧ m₁ = mMin <;> by_cases h2 : j₂ = jMin ∧ m₂ = mMin
          · exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
          · rcases h1 with ⟨rfl, rfl⟩
            simp only [Block.set_self, ↓reduceIte, Option.some.injEq] at hk₁
            subst hk₁
            rw [Block.set_ne B h2] at hk₂
            exact absurd hk₂ (hnot_old j₂ m₂)
          · rcases h2 with ⟨rfl, rfl⟩
            simp only [Block.set_self, ↓reduceIte, Option.some.injEq] at hk₂
            subst hk₂
            rw [Block.set_ne B h1] at hk₁
            exact absurd hk₁ (hnot_old j₁ m₁)
          · rw [Block.set_ne B h1] at hk₁
            rw [Block.set_ne B h2] at hk₂
            exact hU.2 j₁ m₁ j₂ m₂ k hk₁ hk₂
        | false =>
          have heq_key : ∀ j' m', ((B.set jMin mMin
              ⟨if false then some u.1 else (B.table jMin mMin).key,
                (B.table jMin mMin).val + u.2⟩).table j' m').key = (B.table j' m').key := by
            intro j' m'
            by_cases hjm : j' = jMin ∧ m' = mMin
            · rcases hjm with ⟨rfl, rfl⟩
              simp
            · rw [Block.set_ne B hjm]
          rw [heq_key] at hk₁ hk₂
          exact hU.2 j₁ m₁ j₂ m₂ k hk₁ hk₂

/-- Total bucket-value conservation for a single insertion step:
every reachable next state has `blockTotalVal B' = blockTotalVal B + u.2`. -/
public theorem blockInsertStep_totalVal {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) {B B' : Block K g b} (u : K × ℕ)
    (hmem : B' ∈ (blockInsertStep h B u).support) :
    blockTotalVal B' = blockTotalVal B + u.2 := by
  unfold blockInsertStep at hmem
  split_ifs at hmem with hv
  · rw [PMF.mem_support_pure_iff] at hmem
    subst hmem
    omega
  · cases hfind : findMatchRow h B u.1 with
    | some j =>
      simp only [hfind, PMF.mem_support_pure_iff] at hmem
      subst hmem
      exact blockTotalVal_set_add B j (h j u.1) (some u.1) u.2
    | none =>
      simp only [hfind, PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨rep, _, rfl⟩
      exact blockTotalVal_set_add B (minBucketRow h B u.1) (h (minBucketRow h B u.1) u.1) _ u.2

/-- Single-step unbiasedness of a Residual Block for ANY subset/prefix/point query `P`
(Theorem 1 core step, `main.tex:628-637`). -/
public theorem blockInsertStep_subsetEst_expect {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (B : Block K g b)
    (u : K × ℕ) (P : K → Prop) [DecidablePred P] :
    pmfExpect (blockInsertStep h B u) (fun B' => (blockSubsetEst B' P : ℝ)) =
      (blockSubsetEst B P : ℝ) + if P u.1 then (u.2 : ℝ) else 0 := by
  unfold blockInsertStep
  by_cases hv : u.2 = 0
  · simp [hv]
  · simp only [hv, ↓reduceDIte]
    cases hfind : findMatchRow h B u.1 with
    | some j =>
      simp only [pmfExpect_pure]
      have hmatch := findMatchRow_eq_some hfind
      rw [blockSubsetEst_set_real]
      unfold bucketContrib
      rw [hmatch]
      by_cases hPu : P u.1 <;> simp [hPu]; ring
    | none =>
      dsimp only
      set jMin := minBucketRow h B u.1
      set mMin := h jMin u.1
      set old := B.table jMin mMin
      have hpos : 0 < old.val + u.2 := by omega
      have hden : ((old.val : ℝ) + (u.2 : ℝ)) ≠ 0 := by
        have : (0 : ℝ) < ((old.val + u.2 : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
        push_cast at this
        linarith
      have hfun : (fun rep : Bool =>
          B.set jMin mMin ⟨if rep then some u.1 else old.key, old.val + u.2⟩) =
          (fun rep : Bool =>
            if rep then B.set jMin mMin ⟨some u.1, old.val + u.2⟩
            else B.set jMin mMin ⟨old.key, old.val + u.2⟩) := by
        funext rep; cases rep <;> rfl
      rw [hfun, pmfExpect_coin_ite]
      rw [blockSubsetEst_set_real, blockSubsetEst_set_real, replaceProb_coe]
      unfold bucketContrib
      cases hkey : old.key with
      | none =>
        by_cases hPu : P u.1 <;>
          simp only [hPu, ↓reduceIte] <;> push_cast <;> field_simp [hden] <;> ring
      | some k =>
        by_cases hPu : P u.1 <;> by_cases hPk : P k <;>
          simp only [hPu, hPk, ↓reduceIte] <;> push_cast <;> field_simp [hden] <;> ring

/-- Single-step variance of ANY subset/prefix/point query `P` under a Residual Block insertion
(Section 4.4, `main.tex:644-646`):
- Case 1 (match found): variance increment is `0`.
- Case 2/3 (no match, minimum bucket `B_min`): variance increment is `v_f · B_min.v` when
  `P u.1` disagrees with `P` on `B_min.key`, and `0` otherwise. -/
public theorem blockInsertStep_subsetEst_var {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (B : Block K g b)
    (u : K × ℕ) (P : K → Prop) [DecidablePred P] :
    pmfVar (blockInsertStep h B u) (fun B' => (blockSubsetEst B' P : ℝ)) =
      match findMatchRow h B u.1 with
      | some _ => 0
      | none =>
        let old := B.table (minBucketRow h B u.1) (h (minBucketRow h B u.1) u.1)
        let oldInP : Bool := match old.key with | some k => decide (P k) | none => false
        if decide (P u.1) = oldInP then 0 else (u.2 : ℝ) * (old.val : ℝ) := by
  unfold blockInsertStep
  by_cases hv : u.2 = 0
  · simp only [hv, ↓reduceDIte, pmfVar_pure]
    cases findMatchRow h B u.1 <;> simp
  · simp only [hv, ↓reduceDIte]
    cases hfind : findMatchRow h B u.1 with
    | some j =>
      simp [pmfVar_pure]
    | none =>
      dsimp only
      set jMin := minBucketRow h B u.1
      set mMin := h jMin u.1
      set old := B.table jMin mMin
      have hpos : 0 < old.val + u.2 := by omega
      have hden : ((old.val : ℝ) + (u.2 : ℝ)) ≠ 0 := by
        have : (0 : ℝ) < ((old.val + u.2 : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
        push_cast at this
        linarith
      have hfun : (fun rep : Bool =>
          B.set jMin mMin ⟨if rep then some u.1 else old.key, old.val + u.2⟩) =
          (fun rep : Bool =>
            if rep then B.set jMin mMin ⟨some u.1, old.val + u.2⟩
            else B.set jMin mMin ⟨old.key, old.val + u.2⟩) := by
        funext rep; cases rep <;> rfl
      rw [hfun, pmfVar_coin_ite]
      rw [blockSubsetEst_set_real, blockSubsetEst_set_real, replaceProb_coe]
      unfold bucketContrib
      cases hkey : old.key with
      | none =>
        by_cases hPu : P u.1 <;>
          simp only [hPu, ↓reduceIte, decide_true, decide_false, Bool.true_eq_false]
        · push_cast; field_simp [hden]; ring
        · ring
      | some k =>
        by_cases hPu : P u.1 <;> by_cases hPk : P k <;>
          simp only [hPu, hPk, ↓reduceIte, decide_true, decide_false, Bool.true_eq_false,
            Bool.false_eq_true]
        · ring
        · push_cast; field_simp [hden]; ring
        · push_cast; field_simp [hden]; ring
        · ring

/-- Single-step point-query variance for the incoming key `u.1` in Case 2/3 equals `v_f · B_min.v`.
-/
public theorem blockInsertStep_pointEst_var_new {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (B : Block K g b)
    (u : K × ℕ) (hnone : findMatchRow h B u.1 = none) :
    pmfVar (blockInsertStep h B u) (fun B' => (blockPointEst B' u.1 : ℝ)) =
      (u.2 : ℝ) * ((B.table (minBucketRow h B u.1) (h (minBucketRow h B u.1) u.1)).val : ℝ) := by
  unfold blockPointEst
  rw [blockInsertStep_subsetEst_var h B u (· = u.1), hnone]
  dsimp only
  have hne := findMatchRow_eq_none hnone (minBucketRow h B u.1)
  cases hkey : (B.table (minBucketRow h B u.1) (h (minBucketRow h B u.1) u.1)).key with
  | none =>
    simp
  | some k =>
    have hku : k ≠ u.1 := fun heq => hne (by rw [hkey, heq])
    simp [hku]

/-- Single-step point-query variance for the incumbent key `k` in `B_min` equals `v_f · B_min.v`. -/
public theorem blockInsertStep_pointEst_var_old {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (B : Block K g b)
    (u : K × ℕ) (hnone : findMatchRow h B u.1 = none) {k : K}
    (hkey : (B.table (minBucketRow h B u.1) (h (minBucketRow h B u.1) u.1)).key = some k) :
    pmfVar (blockInsertStep h B u) (fun B' => (blockPointEst B' k : ℝ)) =
      (u.2 : ℝ) * ((B.table (minBucketRow h B u.1) (h (minBucketRow h B u.1) u.1)).val : ℝ) := by
  unfold blockPointEst
  rw [blockInsertStep_subsetEst_var h B u (· = k), hnone]
  dsimp only
  have hne := findMatchRow_eq_none hnone (minBucketRow h B u.1)
  have huk : u.1 ≠ k := fun heq => hne (by rw [hkey, heq])
  rw [hkey]
  simp [huk]

/-- Single-step point-query variance for any unaffected key `x ∉ {u.1, B_min.key}` is `0`. -/
public theorem blockInsertStep_pointEst_var_other {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (B : Block K g b)
    (u : K × ℕ) (hnone : findMatchRow h B u.1 = none) {x : K}
    (hx1 : x ≠ u.1)
    (hx2 : (B.table (minBucketRow h B u.1) (h (minBucketRow h B u.1) u.1)).key ≠ some x) :
    pmfVar (blockInsertStep h B u) (fun B' => (blockPointEst B' x : ℝ)) = 0 := by
  unfold blockPointEst
  rw [blockInsertStep_subsetEst_var h B u (· = x), hnone]
  dsimp only
  cases hkey : (B.table (minBucketRow h B u.1) (h (minBucketRow h B u.1) u.1)).key with
  | none =>
    simp [hx1.symm]
  | some k =>
    have hkx : k ≠ x := fun heq => hx2 (by rw [hkey, heq])
    simp [hx1.symm, hkx]

/-- Section 4.4 Total Incremental Variance Formula (`main.tex:645`):
each Case 2/3 substitution of `(f_p, v_{f_p})` into `B_min` produces a total incremental variance
across all keys equal to `2 · v_{f_p} · B_min.v` (and `0` in Case 1 when `f_p` already matches). -/
public theorem blockInsertStep_total_var_increment {K : Type*} {g b : ℕ} [NeZero g]
    [Fintype K] [DecidableEq K]
    (h : Fin g → K → Fin b) {B : Block K g b} (hWF : B.WellFormed) (u : K × ℕ) :
    ∑ x : K, pmfVar (blockInsertStep h B u) (fun B' => (blockPointEst B' x : ℝ)) =
      match findMatchRow h B u.1 with
      | some _ => 0
      | none =>
        2 * (u.2 : ℝ) *
          ((B.table (minBucketRow h B u.1) (h (minBucketRow h B u.1) u.1)).val : ℝ) := by
  cases hfind : findMatchRow h B u.1 with
  | some j =>
    apply Finset.sum_eq_zero
    intro x _
    unfold blockPointEst
    rw [blockInsertStep_subsetEst_var h B u (· = x), hfind]
  | none =>
    set jMin := minBucketRow h B u.1
    set mMin := h jMin u.1
    cases hkey : (B.table jMin mMin).key with
    | none =>
      have hval0 : (B.table jMin mMin).val = 0 := hWF jMin mMin hkey
      simp only [hval0, Nat.cast_zero, mul_zero]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hxu : x = u.1
      · subst hxu
        rw [blockInsertStep_pointEst_var_new h B u hfind]
        simp [jMin, mMin, hval0]
      · exact blockInsertStep_pointEst_var_other h B u hfind hxu (by simp [jMin, mMin, hkey])
    | some k =>
      have hne := findMatchRow_eq_none hfind jMin
      have huk : u.1 ≠ k := fun heq => hne (by rw [hkey, heq])
      have hpair : ∑ x : K, pmfVar (blockInsertStep h B u) (fun B' => (blockPointEst B' x : ℝ)) =
          pmfVar (blockInsertStep h B u) (fun B' => (blockPointEst B' u.1 : ℝ)) +
          pmfVar (blockInsertStep h B u) (fun B' => (blockPointEst B' k : ℝ)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u.1)]
        have hkmem : k ∈ Finset.univ.erase u.1 := Finset.mem_erase.mpr ⟨huk.symm, Finset.mem_univ k⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase u.1) _ hkmem]
        have hrest : ∑ x ∈ (Finset.univ.erase u.1).erase k,
            pmfVar (blockInsertStep h B u) (fun B' => (blockPointEst B' x : ℝ)) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
          have hxu : x ≠ u.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          exact blockInsertStep_pointEst_var_other h B u hfind hxu
            (by simp [jMin, mMin, hkey, hxk.symm])
        rw [hrest, add_zero]
      rw [hpair, blockInsertStep_pointEst_var_new h B u hfind,
          blockInsertStep_pointEst_var_old h B u hfind hkey]
      ring

/-- Monotonicity of the Section 4.4 incremental variance `2 · v_f · B_min.v` in `B_min.v`
(`main.tex:645`): reducing `B_min.v` reduces the variance increment. -/
public theorem variance_increment_mono (v vMin₁ vMin₂ : ℕ) (hle : vMin₁ ≤ vMin₂) :
    2 * (v : ℝ) * (vMin₁ : ℝ) ≤ 2 * (v : ℝ) * (vMin₂ : ℝ) := by
  have h1 : (vMin₁ : ℝ) ≤ (vMin₂ : ℝ) := Nat.cast_le.mpr hle
  have hv : (0 : ℝ) ≤ 2 * (v : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left h1 hv

/-- Stream execution of a single-level Residual Block starting from distribution `μ`. -/
public noncomputable def runBlockFrom {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (μ : PMF (Block K g b)) : List (K × ℕ) → PMF (Block K g b)
  | [] => μ
  | u :: s => runBlockFrom h (μ.bind (fun B => blockInsertStep h B u)) s

/-- Stream execution of a single-level Residual Block initialized empty (`main.tex:430-450`). -/
public noncomputable def runBlock {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (s : List (K × ℕ)) : PMF (Block K g b) :=
  runBlockFrom h (PMF.pure Block.empty) s

/-- Finite-support invariant for `runBlockFrom`. -/
public theorem finite_support_runBlockFrom {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (s : List (K × ℕ)) {μ : PMF (Block K g b)}
    (hμ : μ.support.Finite) :
    (runBlockFrom h μ s).support.Finite := by
  induction s generalizing μ with
  | nil => exact hμ
  | cons u s ih =>
    exact ih (finite_support_bind hμ (fun B _ => finite_support_blockInsertStep h B u))

/-- Finite-support invariant for `runBlock`. -/
public theorem finite_support_runBlock {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (s : List (K × ℕ)) :
    (runBlock h s).support.Finite :=
  finite_support_runBlockFrom h s (finite_support_pure Block.empty)

/-- Well-formedness invariant for `runBlockFrom`. -/
public theorem runBlockFrom_wellFormed {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (s : List (K × ℕ)) {μ : PMF (Block K g b)}
    (hWF : ∀ B ∈ μ.support, B.WellFormed) :
    ∀ B ∈ (runBlockFrom h μ s).support, B.WellFormed := by
  induction s generalizing μ with
  | nil => exact hWF
  | cons u s ih =>
    apply ih
    intro B' hmem
    rw [PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨B, hB, hstep⟩
    exact blockInsertStep_wellFormed h (hWF B hB) u hstep

/-- Every state in the support of `runBlock h s` is well-formed. -/
public theorem runBlock_wellFormed {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (s : List (K × ℕ)) :
    ∀ B ∈ (runBlock h s).support, B.WellFormed :=
  runBlockFrom_wellFormed h s (fun B hB => by
    rw [PMF.mem_support_pure_iff] at hB
    subst hB
    exact Block.wellFormed_empty)

/-- Every state in the support of `runBlock h s` satisfies `UniqueKeys`. -/
public theorem runBlock_uniqueKeys {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (s : List (K × ℕ)) :
    ∀ B ∈ (runBlock h s).support, B.UniqueKeys h := by
  have hgen : ∀ (μ : PMF (Block K g b)),
      (∀ B ∈ μ.support, B.UniqueKeys h) →
      ∀ B ∈ (runBlockFrom h μ s).support, B.UniqueKeys h := by
    induction s with
    | nil => intro μ hU; exact hU
    | cons u s ih =>
      intro μ hU
      apply ih
      intro B' hmem
      rw [PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨B, hB, hstep⟩
      exact blockInsertStep_uniqueKeys h (hU B hB) u hstep
  exact hgen (PMF.pure Block.empty) (fun B hB => by
    rw [PMF.mem_support_pure_iff] at hB
    subst hB
    exact Block.uniqueKeys_empty h)

/-- Deterministic mass conservation: every state in the support of `runBlock h s` has
`blockTotalVal B = mass s`. -/
public theorem runBlock_totalVal {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (s : List (K × ℕ)) :
    ∀ B ∈ (runBlock h s).support, blockTotalVal B = mass s := by
  have hgen : ∀ (μ : PMF (Block K g b)) (m₀ : ℕ),
      (∀ B ∈ μ.support, blockTotalVal B = m₀) →
      ∀ B ∈ (runBlockFrom h μ s).support, blockTotalVal B = m₀ + mass s := by
    induction s with
    | nil =>
      intro μ m₀ htot B hB
      simpa [runBlockFrom] using htot B hB
    | cons u s ih =>
      intro μ m₀ htot
      have hstep : ∀ B' ∈ (μ.bind (fun B => blockInsertStep h B u)).support,
          blockTotalVal B' = m₀ + u.2 := by
        intro B' hmem
        rw [PMF.mem_support_bind_iff] at hmem
        rcases hmem with ⟨B, hB, hs⟩
        rw [blockInsertStep_totalVal h u hs, htot B hB]
      intro B hB
      have := ih _ (m₀ + u.2) hstep B hB
      simp only [mass_cons]
      omega
  intro B hB
  have := hgen (PMF.pure Block.empty) 0 (fun B' hB' => by
    rw [PMF.mem_support_pure_iff] at hB'
    subst hB'
    simp) B hB
  omega

/-- Full-stream unbiasedness of a single-level Residual Block from an arbitrary
finite-support initial distribution `μ`. -/
public theorem runBlockFrom_subsetEst_expect {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (s : List (K × ℕ)) {μ : PMF (Block K g b)}
    (hμ : μ.support.Finite)
    (P : K → Prop) [DecidablePred P] :
    pmfExpect (runBlockFrom h μ s) (fun B => (blockSubsetEst B P : ℝ)) =
      pmfExpect μ (fun B => (blockSubsetEst B P : ℝ)) + (subsetFreq s P : ℝ) := by
  induction s generalizing μ with
  | nil => simp [runBlockFrom]
  | cons u s ih =>
    let μ' := μ.bind (fun B => blockInsertStep h B u)
    have hμ' : μ'.support.Finite :=
      finite_support_bind hμ (fun B _ => finite_support_blockInsertStep h B u)
    change pmfExpect (runBlockFrom h μ' s) (fun B => (blockSubsetEst B P : ℝ)) = _
    rw [ih hμ']
    have hstep : pmfExpect μ' (fun B => (blockSubsetEst B P : ℝ)) =
        pmfExpect μ (fun B => (blockSubsetEst B P : ℝ)) +
          (if P u.1 then (u.2 : ℝ) else 0) := by
      rw [pmfExpect_bind hμ (fun B _ => finite_support_blockInsertStep h B u)]
      rw [pmfExpect_congr hμ (fun B _ => blockInsertStep_subsetEst_expect h B u P)]
      rw [pmfExpect_add hμ, pmfExpect_const hμ]
    rw [hstep]
    simp only [subsetFreq_cons]
    split_ifs <;> push_cast <;> ring

/-- Full-stream unbiasedness of a single-level Residual Block for ANY subset/prefix query `P`
(Theorem 1 without residual connections, `main.tex:628-637`). -/
public theorem runBlock_subsetEst_unbiased {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (s : List (K × ℕ)) (P : K → Prop) [DecidablePred P] :
    pmfExpect (runBlock h s) (fun B => (blockSubsetEst B P : ℝ)) = (subsetFreq s P : ℝ) := by
  unfold runBlock
  rw [runBlockFrom_subsetEst_expect h s (finite_support_pure Block.empty)]
  simp

/-- Full-stream point-query unbiasedness of a single-level Residual Block:
`𝔼[V̂(x)] = frequency s x`. -/
public theorem runBlock_pointEst_unbiased {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (s : List (K × ℕ)) (x : K) :
    pmfExpect (runBlock h s) (fun B => (blockPointEst B x : ℝ)) = (frequency s x : ℝ) := by
  unfold blockPointEst
  rw [runBlock_subsetEst_unbiased, subsetFreq_eq_frequency]

/-- Cumulative expected sum of single-step subset-query variance increments along a stream. -/
public noncomputable def streamSubsetVarIncrements {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (μ : PMF (Block K g b)) (P : K → Prop) [DecidablePred P] :
    List (K × ℕ) → ℝ
  | [] => 0
  | u :: s =>
    pmfExpect μ (fun B => pmfVar (blockInsertStep h B u) (fun B' => (blockSubsetEst B' P : ℝ))) +
      streamSubsetVarIncrements h (μ.bind (fun B => blockInsertStep h B u)) P s

/-- Exact law-of-total-variance decomposition across a stream: the variance of `blockSubsetEst`
after processing stream `s` equals the sum of expected single-step variance increments
(Section 4.4, `main.tex:644-646`). -/
public theorem runBlockFrom_subsetEst_var_eq_sum {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (s : List (K × ℕ)) {μ : PMF (Block K g b)}
    (hμ : μ.support.Finite)
    (P : K → Prop) [DecidablePred P] :
    pmfVar (runBlockFrom h μ s) (fun B => (blockSubsetEst B P : ℝ)) =
      pmfVar μ (fun B => (blockSubsetEst B P : ℝ)) +
        streamSubsetVarIncrements h μ P s := by
  induction s generalizing μ with
  | nil => simp [runBlockFrom, streamSubsetVarIncrements]
  | cons u s ih =>
    let μ' := μ.bind (fun B => blockInsertStep h B u)
    have hμ' : μ'.support.Finite :=
      finite_support_bind hμ (fun B _ => finite_support_blockInsertStep h B u)
    change pmfVar (runBlockFrom h μ' s) (fun B => (blockSubsetEst B P : ℝ)) = _
    rw [ih hμ']
    have hvar : pmfVar μ' (fun B => (blockSubsetEst B P : ℝ)) =
        pmfVar μ (fun B => (blockSubsetEst B P : ℝ)) +
          pmfExpect μ (fun B =>
            pmfVar (blockInsertStep h B u) (fun B' => (blockSubsetEst B' P : ℝ))) :=
      pmfVar_bind_of_const_drift hμ (fun B _ => finite_support_blockInsertStep h B u)
        (fun B => (blockSubsetEst B P : ℝ))
        (if P u.1 then (u.2 : ℝ) else 0)
        (fun B _ => blockInsertStep_subsetEst_expect h B u P)
    rw [hvar, streamSubsetVarIncrements]
    ring

/-- Full-stream variance of `blockSubsetEst` from empty initialization equals the sum of expected
single-step variance increments. -/
public theorem runBlock_subsetEst_var_eq_sum {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (s : List (K × ℕ)) (P : K → Prop) [DecidablePred P] :
    pmfVar (runBlock h s) (fun B => (blockSubsetEst B P : ℝ)) =
      streamSubsetVarIncrements h (PMF.pure Block.empty) P s := by
  unfold runBlock
  rw [runBlockFrom_subsetEst_var_eq_sum h s (finite_support_pure Block.empty)]
  simp

end Papers.arxiv_2505_12445
