module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Elena Schmitz, Jens Zentgraf, Sven
   Rahmann, "Blocked Bloom Filters with Choices", arXiv:2501.18977,
   https://arxiv.org/abs/2501.18977, DOI: https://doi.org/10.4230/LIPIcs.SEA.2025.25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.DataStructure.ApproximateMembership.Spec
public import Papers.arxiv_2501_18977.Defs

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

/-!
# Blocked Bloom Filters with Choices: Correctness, Parallelization & Hash Properties

Operational correctness of Standard Bloom, Blocked Bloom, and BlowChoc filters (monotonicity,
zero false negatives, single-block update locality, `c = 1` equivalence, integration with
`Cslib.DataStructure.ApproximateMembership`), thread-partitioned parallel sub-array commutativity
and equivalence, and bijectivity/uniformity of the linear, shift, and XOR-shift hash functions
from *Blocked Bloom Filters with Choices* (`arXiv:2501.18977`, Sections 1–3).

## Main results

* `totalBitsAfter_eq_card_add_newBitsCount`, `newBitsCount_eq_totalBitsAfter_sub`: exact
  block-cardinality identities `j = |F'| + a` and `a = j - |F'|` (`main.tex:330,616`).
* `bloomContains_foldl_of_mem`, `blowChocContains_foldl_of_mem`: zero false negatives for
  standard Bloom and BlowChoc filters (`main.tex:96,197-198,274,290`).
* `blowChocInsert_locality`, `totalSetBits_blowChocInsert_eq`,
  `blowChocInsert_one_eq_blockedBloomInsert`: single-block update locality, exact bit growth, and
  exact `c = 1` equivalence with Blocked Bloom filters (`main.tex:275,323,367`).
* `blowChocRun_noFalseNegatives`: `Cslib.DataStructure.ApproximateMembership.NoFalseNegatives`
  for arbitrary insert/query workloads without capacity caps (`main.tex:125-126,469`).
* `parallelBlowChocInsert_comm_of_ne_subarray`, `parallelBlowChocInsert_flatten`: lock-free
  disjoint-subarray commutativity and exact flattening equivalence (`main.tex:382-389`).
* `mulModPow2_bijective`, `pow2Hash_uniform_pushforward`, `xorShiftMix_involutive`,
  `xorShiftMix_bijective`, `evenHashMix_bijective`: bijectivity and exact power-of-two uniformity
  of the Section 3.4 hash functions (`main.tex:393-397`).
-/

public section

namespace Papers.arxiv_2501_18977

open Cslib.DataStructure
open Cslib.DataStructure.ApproximateMembership

/-! ### Block insertion cardinality identities (`main.tex:330,616`) -/

/-- Exact identity `|F' ∪ F(x)| = |F'| + |F(x) \ F'|` (`j = |F'| + a`, `main.tex:330,616`). -/
theorem totalBitsAfter_eq_card_add_newBitsCount {B : ℕ} (block bits : Finset (Fin B)) :
    totalBitsAfter block bits = block.card + newBitsCount block bits := by
  rw [totalBitsAfter_eq, newBitsCount_eq]
  have hdisj : Disjoint block (bits \ block) := disjoint_sdiff_self_right
  have hunion : block ∪ bits = block ∪ (bits \ block) := (Finset.union_sdiff_self_eq_union).symm
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Exact identity `a = |F(x) \ F'| = |F' ∪ F(x)| - |F'| = j - |F'|` (`main.tex:330,616`). -/
theorem newBitsCount_eq_totalBitsAfter_sub {B : ℕ} (block bits : Finset (Fin B)) :
    newBitsCount block bits = totalBitsAfter block bits - block.card := by
  rw [totalBitsAfter_eq_card_add_newBitsCount, Nat.add_sub_cancel_left]

/-- The number of newly set bits is at most `|F(x)|`. -/
theorem newBitsCount_le_card {B : ℕ} (block bits : Finset (Fin B)) :
    newBitsCount block bits ≤ bits.card := by
  rw [newBitsCount_eq]
  exact Finset.card_le_card Finset.sdiff_subset

/-- Zero new bits need to be set iff every bit of `F(x)` is already present in `block`. -/
theorem newBitsCount_eq_zero_iff {B : ℕ} (block bits : Finset (Fin B)) :
    newBitsCount block bits = 0 ↔ bits ⊆ block := by
  rw [newBitsCount_eq, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]

/-- Insertion never decreases the number of set bits in a block, and keeps it within `B`. -/
theorem card_le_totalBitsAfter_le {B : ℕ} (block bits : Finset (Fin B)) :
    block.card ≤ totalBitsAfter block bits ∧ totalBitsAfter block bits ≤ B := by
  rw [totalBitsAfter_eq]
  refine ⟨Finset.card_le_card Finset.subset_union_left, ?_⟩
  simpa using Finset.card_le_univ (block ∪ bits)

/-! ### Standard Bloom filter correctness (Section 2.1, `main.tex:196-198`) -/

/-- Inserting a key into a standard Bloom filter never clears any previously set bit. -/
theorem bloomInsert_bits_subset {U : Type*} {m k : ℕ} (cfg : BloomConfig U m k)
    (st : BloomState m) (x : U) : st.bits ⊆ (bloomInsert cfg st x).bits := by
  rw [bloomInsert_bits]
  exact Finset.subset_union_left

/-- Standard Bloom filter membership queries are monotone in the set of `1`-bits. -/
theorem bloomContains_mono {U : Type*} {m k : ℕ} (cfg : BloomConfig U m k)
    {st₁ st₂ : BloomState m} (hsub : st₁.bits ⊆ st₂.bits) {x : U}
    (hx : bloomContains cfg st₁ x = true) : bloomContains cfg st₂ x = true := by
  rw [bloomContains_eq_true_iff] at hx ⊢
  exact hx.trans hsub

/-- Immediately after inserting `x` into a standard Bloom filter, querying `x` returns `true`. -/
theorem bloomContains_insert_self {U : Type*} {m k : ℕ} (cfg : BloomConfig U m k)
    (st : BloomState m) (x : U) : bloomContains cfg (bloomInsert cfg st x) x = true := by
  rw [bloomContains_eq_true_iff, bloomInsert_bits]
  exact Finset.subset_union_right

/-- Zero false negatives for standard Bloom filters over arbitrary insertion sequences
(Section 1, `main.tex:96`; Section 2.1, `main.tex:197-198`). -/
theorem bloomContains_foldl_of_mem {U : Type*} {m k : ℕ} (cfg : BloomConfig U m k)
    (st : BloomState m) (xs : List U) {x : U} (hx : x ∈ xs) :
    bloomContains cfg (xs.foldl (bloomInsert cfg) st) x = true := by
  induction xs generalizing st with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hsub : (bloomInsert cfg st x).bits ⊆ (ys.foldl (bloomInsert cfg)
          (bloomInsert cfg st x)).bits := by
        clear ih hx
        generalize bloomInsert cfg st x = s
        induction ys generalizing s with
        | nil => exact Finset.Subset.rfl
        | cons z zs ihz =>
          exact (bloomInsert_bits_subset cfg s z).trans (ihz (bloomInsert cfg s z))
      exact bloomContains_mono cfg hsub (bloomContains_insert_self cfg st x)
    · exact ih (bloomInsert cfg st y) hmem

/-! ### BlowChoc filter correctness, locality & `c = 1` equivalence (Sections 3.1, 3.2, 3.4) -/

/-- Inserting into a BlowChoc filter never clears any bit in any block (`main.tex:275`). -/
theorem blowChocInsert_blocks_subset {U : Type*} {M B c : ℕ} (cfg : BlowChocConfig U M B c)
    (cost : ℕ → ℕ → ℝ) (hc : 0 < c) (st : BlowChocState M B) (x : U) (b : Fin M) :
    st.blocks b ⊆ (blowChocInsert cfg cost hc st x).blocks b := by
  cases h : blowChocContains cfg st x with
  | true =>
    rw [blowChocInsert_of_contains cfg cost hc st x h]
  | false =>
    rw [blowChocInsert_of_not_contains cfg cost hc st x h]
    dsimp only
    by_cases hb : b = cfg.blockHash (chooseMinCostBlock cfg cost hc st x) x
    · subst hb
      simp [Function.update_self]
    · simp [Function.update_of_ne hb]

/-- BlowChoc membership queries are monotone with respect to pointwise block inclusion. -/
theorem blowChocContains_mono {U : Type*} {M B c : ℕ} (cfg : BlowChocConfig U M B c)
    {st₁ st₂ : BlowChocState M B} (hsub : ∀ b, st₁.blocks b ⊆ st₂.blocks b) {x : U}
    (hx : blowChocContains cfg st₁ x = true) : blowChocContains cfg st₂ x = true := by
  rw [blowChocContains_eq_true_iff] at hx ⊢
  obtain ⟨r, hr⟩ := hx
  exact ⟨r, hr.trans (hsub _)⟩

/-- Immediately after inserting `x` into a BlowChoc filter, querying `x` returns `true`
(Section 3.1, `main.tex:273-274,290`). -/
theorem blowChocContains_insert_self {U : Type*} {M B c : ℕ} (cfg : BlowChocConfig U M B c)
    (cost : ℕ → ℕ → ℝ) (hc : 0 < c) (st : BlowChocState M B) (x : U) :
    blowChocContains cfg (blowChocInsert cfg cost hc st x) x = true := by
  cases h : blowChocContains cfg st x with
  | true =>
    rw [blowChocInsert_of_contains cfg cost hc st x h]
    exact h
  | false =>
    rw [blowChocInsert_of_not_contains cfg cost hc st x h, blowChocContains_eq_true_iff]
    refine ⟨chooseMinCostBlock cfg cost hc st x, ?_⟩
    simp [Function.update_self]

/-- Zero false negatives for BlowChoc filters across arbitrary online insertion sequences
(Section 1, `main.tex:96,125`; Section 3.1, `main.tex:273-275`). -/
theorem blowChocContains_foldl_of_mem {U : Type*} {M B c : ℕ} (cfg : BlowChocConfig U M B c)
    (cost : ℕ → ℕ → ℝ) (hc : 0 < c) (st : BlowChocState M B) (xs : List U) {x : U}
    (hx : x ∈ xs) :
    blowChocContains cfg (xs.foldl (blowChocInsert cfg cost hc) st) x = true := by
  induction xs generalizing st with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hsub : ∀ b, (blowChocInsert cfg cost hc st x).blocks b ⊆
          (ys.foldl (blowChocInsert cfg cost hc) (blowChocInsert cfg cost hc st x)).blocks b := by
        clear ih hx
        generalize blowChocInsert cfg cost hc st x = s
        induction ys generalizing s with
        | nil => intro _; exact Finset.Subset.rfl
        | cons z zs ihz =>
          intro b
          exact (blowChocInsert_blocks_subset cfg cost hc s z b).trans
            (ihz (blowChocInsert cfg cost hc s z) b)
      exact blowChocContains_mono cfg hsub (blowChocContains_insert_self cfg cost hc st x)
    · exact ih (blowChocInsert cfg cost hc st y) hmem

/-- Single-block update locality: inserting `x` modifies at most the single chosen block
`h_{r*}(x)` and never relocates data in other blocks (`main.tex:275,290`). -/
theorem blowChocInsert_locality {U : Type*} {M B c : ℕ} (cfg : BlowChocConfig U M B c)
    (cost : ℕ → ℕ → ℝ) (hc : 0 < c) (st : BlowChocState M B) (x : U) {b : Fin M}
    (hb : b ≠ cfg.blockHash (chooseMinCostBlock cfg cost hc st x) x) :
    (blowChocInsert cfg cost hc st x).blocks b = st.blocks b := by
  cases h : blowChocContains cfg st x with
  | true =>
    rw [blowChocInsert_of_contains cfg cost hc st x h]
  | false =>
    rw [blowChocInsert_of_not_contains cfg cost hc st x h]
    simp [Function.update_of_ne hb]

/-- Exact total bit growth on a single BlowChoc insertion: `0` if `x` is already contained, and
`newBitsCount` of the minimum-cost block otherwise. -/
theorem totalSetBits_blowChocInsert_eq {U : Type*} {M B c : ℕ} (cfg : BlowChocConfig U M B c)
    (cost : ℕ → ℕ → ℝ) (hc : 0 < c) (st : BlowChocState M B) (x : U) :
    totalSetBits (blowChocInsert cfg cost hc st x) =
      if blowChocContains cfg st x then
        totalSetBits st
      else
        totalSetBits st +
          newBitsCount (st.blocks (cfg.blockHash (chooseMinCostBlock cfg cost hc st x) x))
            (cfg.bitSet x) := by
  cases h : blowChocContains cfg st x with
  | true =>
    simp [blowChocInsert_of_contains cfg cost hc st x h]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [blowChocInsert_of_not_contains cfg cost hc st x h, totalSetBits_eq_sum, totalSetBits_eq_sum]
    set bStar := cfg.blockHash (chooseMinCostBlock cfg cost hc st x) x
    have hsplit₁ := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin M)))
      (f := fun b => (Function.update st.blocks bStar (st.blocks bStar ∪ cfg.bitSet x) b).card)
      (Finset.mem_univ bStar)
    have hsplit₂ := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin M)))
      (f := fun b => (st.blocks b).card) (Finset.mem_univ bStar)
    have hrest :
        ∑ b ∈ Finset.univ.erase bStar,
          (Function.update st.blocks bStar (st.blocks bStar ∪ cfg.bitSet x) b).card =
        ∑ b ∈ Finset.univ.erase bStar, (st.blocks b).card := by
      refine Finset.sum_congr rfl fun b hb => ?_
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
    dsimp only
    rw [← hsplit₁, ← hsplit₂, Function.update_self, hrest]
    have hcard : (st.blocks bStar ∪ cfg.bitSet x).card =
        (st.blocks bStar).card + newBitsCount (st.blocks bStar) (cfg.bitSet x) := by
      simpa [totalBitsAfter_eq] using
        totalBitsAfter_eq_card_add_newBitsCount (st.blocks bStar) (cfg.bitSet x)
    omega

/-- Each BlowChoc insertion increases the total number of `1`-bits across all blocks by at most
`|F(x)|`. -/
theorem totalSetBits_blowChocInsert_le {U : Type*} {M B c : ℕ} (cfg : BlowChocConfig U M B c)
    (cost : ℕ → ℕ → ℝ) (hc : 0 < c) (st : BlowChocState M B) (x : U) :
    totalSetBits (blowChocInsert cfg cost hc st x) ≤ totalSetBits st + (cfg.bitSet x).card := by
  rw [totalSetBits_blowChocInsert_eq]
  split_ifs
  · exact Nat.le_add_right _ _
  · exact Nat.add_le_add_left (newBitsCount_le_card _ _) _

/-- Equivalence of `c = 1` BlowChoc insertion with Blocked Bloom filter insertion, independently
of the cost function (Section 3.4, `main.tex:367`). -/
theorem blowChocInsert_one_eq_blockedBloomInsert {U : Type*} {M B : ℕ}
    (cfg : BlowChocConfig U M B 1) (cost : ℕ → ℕ → ℝ) (st : BlowChocState M B) (x : U) :
    blowChocInsert cfg cost Nat.one_pos st x =
      blockedBloomInsert (cfg.blockHash 0) cfg.bitSet st x := by
  cases h : blowChocContains cfg st x with
  | true =>
    rw [blowChocInsert_of_contains cfg cost Nat.one_pos st x h]
    rw [blowChocContains_eq_true_iff] at h
    obtain ⟨r, hr⟩ := h
    rw [Fin.eq_zero r] at hr
    ext b
    rw [blockedBloomInsert_blocks]
    by_cases hb : b = cfg.blockHash 0 x
    · subst hb
      simp [Function.update_self, Finset.union_eq_left.mpr hr]
    · simp [Function.update_of_ne hb]
  | false =>
    rw [blowChocInsert_of_not_contains cfg cost Nat.one_pos st x h]
    have hmin : chooseMinCostBlock cfg cost Nat.one_pos st x = 0 :=
      Fin.eq_zero _
    ext b
    simp [blockedBloomInsert_blocks, hmin]

/-- Equivalence of `c = 1` BlowChoc query with Blocked Bloom filter query (`main.tex:367`). -/
theorem blowChocContains_one_eq_blockedBloomContains {U : Type*} {M B : ℕ}
    (cfg : BlowChocConfig U M B 1) (st : BlowChocState M B) (x : U) :
    blowChocContains cfg st x = blockedBloomContains (cfg.blockHash 0) cfg.bitSet st x := by
  apply Bool.eq_iff_iff.mpr
  rw [blowChocContains_eq_true_iff, blockedBloomContains_eq_true_iff]
  exact ⟨fun ⟨r, hr⟩ => by rwa [Fin.eq_zero r] at hr, fun h => ⟨0, h⟩⟩

/-- When `M = 1` and `bitSet` matches `bloomBitSet`, Blocked Bloom (and hence `c = 1` BlowChoc)
reduces identically to the standard Bloom filter. -/
theorem blockedBloom_one_block_eq_bloom {U : Type*} {m k : ℕ} (bcfg : BloomConfig U m k)
    (st : BloomState m) (x : U) :
    (blockedBloomInsert (fun _ : U => (0 : Fin 1)) (bloomBitSet bcfg) ⟨fun _ => st.bits⟩ x).blocks
        0 = (bloomInsert bcfg st x).bits ∧
      blockedBloomContains (fun _ : U => (0 : Fin 1)) (bloomBitSet bcfg) ⟨fun _ => st.bits⟩ x =
        bloomContains bcfg st x := by
  refine ⟨by simp [blockedBloomInsert_blocks, bloomInsert_bits], ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [blockedBloomContains_eq_true_iff, bloomContains_eq_true_iff]

/-! ### Integration with `Cslib.DataStructure.ApproximateMembership` (Sections 1, 4.1) -/

/-- Predicate asserting that an operation sequence over `ApproximateMembership.Op` consists solely
of online insertions and membership queries (no deletions), matching the Bloom filter family
semantics (Section 1, `main.tex:94-95,125-126`). -/
def InsertQueryOnly {U : ℕ} (ops : List (Op U)) : Prop :=
  ∀ o ∈ ops, ∀ u : Fin U, o ≠ .delete u

/-- Single deterministic BlowChoc step on an `ApproximateMembership.Op U` (treating `.delete` as
a no-op outside `InsertQueryOnly`). -/
noncomputable def blowChocStep {U M B c : ℕ} (cfg : BlowChocConfig (Fin U) M B c)
    (cost : ℕ → ℕ → ℝ) (hc : 0 < c) (st : BlowChocState M B) :
    (o : Op U) → BlowChocState M B × Result o
  | .insert u => (blowChocInsert cfg cost hc st u, PUnit.unit)
  | .delete _ => (st, PUnit.unit)
  | .query u => (st, blowChocContains cfg st u)

/-- Transcript produced by running a BlowChoc filter on an operation sequence `ops` from `st`. -/
noncomputable def blowChocRun {U M B c : ℕ} (cfg : BlowChocConfig (Fin U) M B c)
    (cost : ℕ → ℕ → ℝ) (hc : 0 < c) :
    BlowChocState M B → List (Op U) → List (Label U)
  | _, [] => []
  | st, o :: rest =>
    let p := blowChocStep cfg cost hc st o
    ⟨o, p.2⟩ :: blowChocRun cfg cost hc p.1 rest

/-- Every transcript produced by `blowChocRun` matches the input operation sequence `ops`. -/
theorem blowChocRun_transcriptMatches {U M B c : ℕ} (cfg : BlowChocConfig (Fin U) M B c)
    (cost : ℕ → ℕ → ℝ) (hc : 0 < c) (st : BlowChocState M B) (ops : List (Op U)) :
    TranscriptMatches ops (blowChocRun cfg cost hc st ops) := by
  induction ops generalizing st with
  | nil => exact transcriptMatches_nil_right
  | cons o rest ih =>
    rw [blowChocRun, transcriptMatches_cons]
    exact ih (blowChocStep cfg cost hc st o).1

private theorem blowChocRun_noFalseNegatives_from {U M B c : ℕ}
    (cfg : BlowChocConfig (Fin U) M B c) (cost : ℕ → ℕ → ℝ) (hc : 0 < c)
    (S : Finset (Fin U)) (st : BlowChocState M B) (ops : List (Op U))
    (hnd : InsertQueryOnly ops)
    (hinv : ∀ u ∈ S, blowChocContains cfg st u = true) :
    ∀ idx < ops.length, ∀ u : Fin U,
      ops[idx]? = some (.query u) →
      u ∈ activeSetFrom S (ops.take idx) →
      (blowChocRun cfg cost hc st ops)[idx]? = some ⟨.query u, true⟩ := by
  induction ops generalizing S st with
  | nil =>
    intro idx hidx
    simp at hidx
  | cons o rest ih =>
    intro idx hidx u hop hu
    have hnd_rest : InsertQueryOnly rest := fun o' ho' => hnd o' (List.mem_cons_of_mem o ho')
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hop
      subst hop
      simp only [List.take_zero, activeSetFrom_nil] at hu
      simp only [blowChocRun, blowChocStep, List.getElem?_cons_zero, Option.some.injEq,
        Sigma.mk.injEq, heq_eq_eq, true_and]
      exact hinv u hu
    | succ idx' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hidx
      simp only [List.getElem?_cons_succ] at hop
      simp only [List.take_succ_cons, activeSetFrom_cons] at hu
      simp only [blowChocRun, List.getElem?_cons_succ]
      refine ih (stepSet S o) (blowChocStep cfg cost hc st o).1 hnd_rest ?_ idx' hidx u hop hu
      cases o with
      | insert v =>
        intro w hw
        rw [stepSet_insert, Finset.mem_insert] at hw
        rcases hw with rfl | hwS
        · exact blowChocContains_insert_self cfg cost hc st w
        · exact blowChocContains_mono cfg (blowChocInsert_blocks_subset cfg cost hc st v)
            (hinv w hwS)
      | delete v =>
        exact absurd rfl (hnd (.delete v) List.mem_cons_self v)
      | query v =>
        intro w hw
        rw [stepSet_query] at hw
        exact hinv w hw

/-- BlowChoc satisfies `Cslib.DataStructure.ApproximateMembership.NoFalseNegatives` for every
insert/query operation sequence, even without any capacity limit `#S ≤ n` — formalizing smooth
overloading without false negatives (Section 1, `main.tex:125-126`; Section 4.1, `main.tex:469`). -/
theorem blowChocRun_noFalseNegatives {U M B c : ℕ} (cfg : BlowChocConfig (Fin U) M B c)
    (cost : ℕ → ℕ → ℝ) (hc : 0 < c) (ops : List (Op U)) (hnd : InsertQueryOnly ops) :
    NoFalseNegatives ops (blowChocRun cfg cost hc (blowChocEmpty M B) ops) :=
  blowChocRun_noFalseNegatives_from cfg cost hc ∅ (blowChocEmpty M B) ops hnd
    (fun _ hu => (Finset.notMem_empty _ hu).elim)

/-! ### Parallel sub-array partitioning (Section 3.4, `main.tex:382-389`) -/

/-- Inserting key `x` into a parallel BlowChoc filter leaves every other sub-array `t ≠ h₀(x)`
completely untouched (lock-free thread ownership; Section 3.4, `main.tex:385-387`). -/
theorem parallelBlowChocInsert_other_subarray {U : Type*} {T M' B c : ℕ}
    (cfg : ParallelBlowChocConfig U T M' B c) (cost : ℕ → ℕ → ℝ) (hc : 0 < c)
    (st : ParallelBlowChocState T M' B) (x : U) {t : Fin T} (ht : t ≠ cfg.subarrayHash x) :
    (parallelBlowChocInsert cfg cost hc st x).subarrays t = st.subarrays t := by
  rw [parallelBlowChocInsert_subarrays, Function.update_of_ne ht]

/-- Lock-free commutativity across inserter threads: insertions of keys `x` and `y` assigned to
distinct sub-arrays (`h₀(x) ≠ h₀(y)`) commute identically (Section 3.4, `main.tex:385-387`). -/
theorem parallelBlowChocInsert_comm_of_ne_subarray {U : Type*} {T M' B c : ℕ}
    (cfg : ParallelBlowChocConfig U T M' B c) (cost : ℕ → ℕ → ℝ) (hc : 0 < c)
    (st : ParallelBlowChocState T M' B) {x y : U}
    (hxy : cfg.subarrayHash x ≠ cfg.subarrayHash y) :
    parallelBlowChocInsert cfg cost hc (parallelBlowChocInsert cfg cost hc st x) y =
      parallelBlowChocInsert cfg cost hc (parallelBlowChocInsert cfg cost hc st y) x := by
  ext t b
  rw [parallelBlowChocInsert_subarrays, parallelBlowChocInsert_subarrays]
  by_cases hty : t = cfg.subarrayHash y
  · subst hty
    rw [Function.update_self, Function.update_of_ne hxy.symm, parallelBlowChocInsert_subarrays,
      parallelBlowChocInsert_subarrays, Function.update_of_ne hxy.symm, Function.update_self]
  · by_cases htx : t = cfg.subarrayHash x
    · subst htx
      rw [Function.update_of_ne hty, Function.update_self, parallelBlowChocInsert_subarrays,
        parallelBlowChocInsert_subarrays, Function.update_self, Function.update_of_ne hxy]
    · rw [Function.update_of_ne hty, Function.update_of_ne htx, parallelBlowChocInsert_subarrays,
        parallelBlowChocInsert_subarrays, Function.update_of_ne htx, Function.update_of_ne hty]

/-- Flatten a `T`-sub-array parallel BlowChoc configuration into a single BlowChoc configuration
over `T * M'` blocks via `finProdFinEquiv` (Section 3.4, `main.tex:383-386`). -/
def flattenParallelConfig {U : Type*} {T M' B c : ℕ}
    (cfg : ParallelBlowChocConfig U T M' B c) : BlowChocConfig U (T * M') B c where
  blockHash r x := finProdFinEquiv (cfg.subarrayHash x, cfg.blockHash r x)
  bitSet := cfg.bitSet

/-- Flatten a `T`-sub-array parallel BlowChoc state into a single `BlowChocState (T * M') B`. -/
def flattenParallelState {T M' B : ℕ} (st : ParallelBlowChocState T M' B) :
    BlowChocState (T * M') B where
  blocks b := (st.subarrays (finProdFinEquiv.symm b).1).blocks (finProdFinEquiv.symm b).2

/-- Querying a parallel BlowChoc filter gives the exact same result as querying its flattened
`(T * M')`-block BlowChoc representation. -/
theorem parallelBlowChocContains_flatten {U : Type*} {T M' B c : ℕ}
    (cfg : ParallelBlowChocConfig U T M' B c) (st : ParallelBlowChocState T M' B) (x : U) :
    blowChocContains (flattenParallelConfig cfg) (flattenParallelState st) x =
      parallelBlowChocContains cfg st x := by
  apply Bool.eq_iff_iff.mpr
  rw [parallelBlowChocContains_eq, blowChocContains_eq_true_iff, blowChocContains_eq_true_iff]
  simp only [flattenParallelConfig, flattenParallelState, Equiv.symm_apply_apply,
    ParallelBlowChocConfig.subarrayConfig_blockHash, ParallelBlowChocConfig.subarrayConfig_bitSet]

/-- Inserting into a parallel BlowChoc filter commutes identically with flattening to a single
`(T * M')`-block BlowChoc filter. -/
theorem parallelBlowChocInsert_flatten {U : Type*} {T M' B c : ℕ}
    (cfg : ParallelBlowChocConfig U T M' B c) (cost : ℕ → ℕ → ℝ) (hc : 0 < c)
    (st : ParallelBlowChocState T M' B) (x : U) :
    flattenParallelState (parallelBlowChocInsert cfg cost hc st x) =
      blowChocInsert (flattenParallelConfig cfg) cost hc (flattenParallelState st) x := by
  have hcont :
      blowChocContains (flattenParallelConfig cfg) (flattenParallelState st) x =
        blowChocContains cfg.subarrayConfig (st.subarrays (cfg.subarrayHash x)) x :=
    (parallelBlowChocContains_flatten cfg st x).trans (parallelBlowChocContains_eq cfg st x)
  cases h : blowChocContains cfg.subarrayConfig (st.subarrays (cfg.subarrayHash x)) x with
  | true =>
    have h' : blowChocContains (flattenParallelConfig cfg) (flattenParallelState st) x = true :=
      hcont.trans h
    rw [blowChocInsert_of_contains _ _ _ _ _ h']
    ext b
    simp only [flattenParallelState, parallelBlowChocInsert_subarrays]
    by_cases ht : (finProdFinEquiv.symm b).1 = cfg.subarrayHash x
    · rw [ht, Function.update_self, blowChocInsert_of_contains _ _ _ _ _ h]
    · rw [Function.update_of_ne ht]
  | false =>
    have h' : blowChocContains (flattenParallelConfig cfg) (flattenParallelState st) x = false :=
      hcont.trans h
    have hchoice :
        chooseMinCostBlock (flattenParallelConfig cfg) cost hc (flattenParallelState st) x =
          chooseMinCostBlock cfg.subarrayConfig cost hc
            (st.subarrays (cfg.subarrayHash x)) x := by
      refine chooseMinCostBlock_congr _ _ cost hc _ _ x (by simp [flattenParallelConfig])
        fun r => ?_
      simp only [flattenParallelConfig, flattenParallelState, Equiv.symm_apply_apply,
        ParallelBlowChocConfig.subarrayConfig_blockHash]
    rw [blowChocInsert_of_not_contains _ _ _ _ _ h']
    apply BlowChocState.ext
    funext b
    set tb := finProdFinEquiv.symm b
    have hb_eq : b = finProdFinEquiv tb := (finProdFinEquiv.apply_symm_apply b).symm
    set rStar := chooseMinCostBlock cfg.subarrayConfig cost hc
      (st.subarrays (cfg.subarrayHash x)) x
    have hflat_target :
        (flattenParallelConfig cfg).blockHash
            (chooseMinCostBlock (flattenParallelConfig cfg) cost hc (flattenParallelState st) x)
            x = finProdFinEquiv (cfg.subarrayHash x, cfg.blockHash rStar x) := by
      rw [hchoice]
      rfl
    change ((parallelBlowChocInsert cfg cost hc st x).subarrays tb.1).blocks tb.2 =
      Function.update (flattenParallelState st).blocks
        ((flattenParallelConfig cfg).blockHash
          (chooseMinCostBlock (flattenParallelConfig cfg) cost hc (flattenParallelState st) x) x)
        ((flattenParallelState st).blocks
            ((flattenParallelConfig cfg).blockHash
              (chooseMinCostBlock (flattenParallelConfig cfg) cost hc (flattenParallelState st) x)
              x) ∪ (flattenParallelConfig cfg).bitSet x)
        b
    rw [hflat_target, parallelBlowChocInsert_subarrays]
    by_cases ht : tb.1 = cfg.subarrayHash x
    · rw [ht, Function.update_self, blowChocInsert_of_not_contains _ _ _ _ _ h]
      simp only [ParallelBlowChocConfig.subarrayConfig_blockHash,
        ParallelBlowChocConfig.subarrayConfig_bitSet]
      by_cases hm : tb.2 = cfg.blockHash rStar x
      · have hbeq : b = finProdFinEquiv (cfg.subarrayHash x, cfg.blockHash rStar x) := by
          rw [hb_eq, ← ht, ← hm]
        rw [hm, hbeq, Function.update_self, Function.update_self]
        simp only [flattenParallelState, flattenParallelConfig, Equiv.symm_apply_apply]
        rfl
      · have hbne : b ≠ finProdFinEquiv (cfg.subarrayHash x, cfg.blockHash rStar x) := by
          intro heq
          apply hm
          have hpair := congrArg finProdFinEquiv.symm heq
          simp only [Equiv.symm_apply_apply] at hpair
          exact congrArg Prod.snd hpair
        rw [Function.update_of_ne hm, Function.update_of_ne hbne]
        simp only [flattenParallelState, ← ht]
        rfl
    · have hbne : b ≠ finProdFinEquiv (cfg.subarrayHash x, cfg.blockHash rStar x) := by
        intro heq
        apply ht
        have hpair := congrArg finProdFinEquiv.symm heq
        simp only [Equiv.symm_apply_apply] at hpair
        exact congrArg Prod.fst hpair
      rw [Function.update_of_ne ht, Function.update_of_ne hbne]
      rfl

/-! ### Multiplicative, shift & XOR-shift hash properties (Section 3.4, `main.tex:393-397`) -/

/-- Multiplication modulo `2^u` on `u`-bit unsigned integers (`Fin (2 ^ u)`). -/
def mulModPow2 (u a : ℕ) (x : Fin (2 ^ u)) : Fin (2 ^ u) :=
  ⟨(a * x.val) % 2 ^ u, Nat.mod_lt _ (Nat.two_pow_pos u)⟩

/-- For any odd multiplier `a`, `x ↦ (a * x) mod 2^u` is a bijection on `u`-bit unsigned integers
(Section 3.4, `main.tex:393-394`). -/
theorem mulModPow2_bijective (u a : ℕ) (ha : a % 2 = 1) :
    Function.Bijective (mulModPow2 u a) := by
  refine Finite.injective_iff_bijective.mp ?_
  intro x y hxy
  have hcop : Nat.Coprime (2 ^ u) a := by
    refine Nat.Coprime.pow_left u ?_
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hmod : a * x.val ≡ a * y.val [MOD 2 ^ u] := by
    simpa [mulModPow2, Nat.ModEq] using congrArg Fin.val hxy
  have hxy_mod : x.val ≡ y.val [MOD 2 ^ u] := hmod.cancel_left_of_coprime hcop
  apply Fin.ext
  simpa [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using hxy_mod

/-- The power-of-two shift hash of Section 3.4 (`main.tex:396`) viewed as a function
`Fin (2 ^ u) → Fin (2 ^ r)`. -/
def pow2HashFin (u r a : ℕ) (x : Fin (2 ^ u)) : Fin (2 ^ r) :=
  ⟨pow2Hash u r a x.val, by rw [pow2Hash_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos r)⟩

/-- Exact uniformity of the power-of-two shift hash (Section 3.4, `main.tex:396`): for any odd
multiplier `a` and `r ≤ u`, pushing forward the uniform distribution on `u`-bit keys yields the
exact uniform distribution on `Fin (2 ^ r)`. -/
theorem pow2Hash_uniform_pushforward (u r a : ℕ) (hr : r ≤ u) (ha : a % 2 = 1) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ u))).map (pow2HashFin u r a) =
      Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ r)) := by
  let shiftDiv : Fin (2 ^ u) → Fin (2 ^ r) :=
    fun y => ⟨(y.val >>> (u - r)) % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos r)⟩
  have hcomp : pow2HashFin u r a = shiftDiv ∘ mulModPow2 u a := by
    funext x
    apply Fin.ext
    simp [pow2HashFin, pow2Hash_eq, shiftDiv, mulModPow2]
  have hbij := mulModPow2_bijective u a ha
  have hpush :
      (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ u))).map (pow2HashFin u r a) =
        (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ u))).map shiftDiv := by
    rw [hcomp, ← PMF.map_comp]
    have hmul : (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ u))).map (mulModPow2 u a) =
        Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ u)) :=
      Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hbij)
    rw [hmul]
  rw [hpush]
  ext z
  rw [Cslib.Probability.PMF.uniformOfFintype_map_apply,
    Cslib.Probability.PMF.uniformOfFintype_apply]
  have hshift_eq : ∀ y : Fin (2 ^ u), shiftDiv y = z ↔ y.val / 2 ^ (u - r) = z.val := by
    intro y
    have hydiv : y.val / 2 ^ (u - r) < 2 ^ r := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (u - r)), ← pow_add, Nat.add_sub_of_le hr]
      exact y.isLt
    simp only [shiftDiv, Fin.ext_iff, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hydiv]
  have hfiber_card :
      Nat.card {y : Fin (2 ^ u) // shiftDiv y = z} = 2 ^ (u - r) := by
    let e : Fin (2 ^ (u - r)) ≃ {y : Fin (2 ^ u) // shiftDiv y = z} :=
      { toFun := fun rem =>
          ⟨⟨z.val * 2 ^ (u - r) + rem.val, by
            have hz1 : z.val + 1 ≤ 2 ^ r := z.isLt
            calc z.val * 2 ^ (u - r) + rem.val
                < z.val * 2 ^ (u - r) + 2 ^ (u - r) := Nat.add_lt_add_left rem.isLt _
              _ = (z.val + 1) * 2 ^ (u - r) := by ring
              _ ≤ 2 ^ r * 2 ^ (u - r) := Nat.mul_le_mul_right _ hz1
              _ = 2 ^ u := by rw [← pow_add, Nat.add_sub_of_le hr]⟩,
            (hshift_eq _).mpr (by
              dsimp only
              rw [Nat.mul_comm z.val, Nat.mul_add_div (Nat.two_pow_pos _),
                Nat.div_eq_of_lt rem.isLt, Nat.add_zero])⟩
        invFun := fun y => ⟨y.1.val % 2 ^ (u - r), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
        left_inv := fun rem => by
          apply Fin.ext
          dsimp only
          rw [Nat.mul_add_mod_of_lt rem.isLt]
        right_inv := fun y => by
          apply Subtype.ext
          apply Fin.ext
          dsimp only
          have hdiv := (hshift_eq y.1).mp y.2
          rw [← hdiv, Nat.mul_comm, Nat.div_add_mod] }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hfiber_card]
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ENNReal) ^ u = (2 : ENNReal) ^ (u - r) * (2 : ENNReal) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  rw [div_eq_mul_inv, hpow,
    ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by simp))),
    ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by simp)), one_mul]

/-- The XOR-shift mixer `y ↦ y ⊕ (y >>> q)` preserves the `u`-bit range `[2^u]`. -/
theorem xorShiftMix_lt_pow_two {u q y : ℕ} (hy : y < 2 ^ u) : xorShiftMix q y < 2 ^ u := by
  rw [xorShiftMix_eq]
  have hshift : y >>> q < 2 ^ u := by
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self y _) hy
  exact Nat.xor_lt_two_pow hy hshift

/-- When `u ≤ 2 * q` (in particular for `u = 64` and `q = ⌊64 / 2⌋ = 32` as in Section 3.4,
`main.tex:397`), `xorShiftMix q` is an involution on `u`-bit integers. -/
theorem xorShiftMix_involutive {u q y : ℕ} (hy : y < 2 ^ u) (hq : u ≤ 2 * q) :
    xorShiftMix q (xorShiftMix q y) = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [xorShiftMix_eq, Nat.testBit_xor, Nat.testBit_shiftRight]
  have hzero : y.testBit (i + q + q) = false := by
    apply Nat.testBit_lt_two_pow
    exact lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega))
  rw [show q + (q + i) = i + q + q by omega, hzero]
  cases y.testBit i <;> cases y.testBit (q + i) <;> rfl

/-- The XOR-shift mixer viewed as an endomorphism of `Fin (2 ^ u)`. -/
def xorShiftMixFin (u q : ℕ) (y : Fin (2 ^ u)) : Fin (2 ^ u) :=
  ⟨xorShiftMix q y.val, xorShiftMix_lt_pow_two y.isLt⟩

/-- For every bit width `u` and positive shift `q > 0`, `xorShiftMix q` is a bijection on
`Fin (2 ^ u)` (Section 3.4, `main.tex:397`). -/
theorem xorShiftMix_bijective (u q : ℕ) (hq : 0 < q) :
    Function.Bijective (xorShiftMixFin u q) := by
  refine Finite.injective_iff_bijective.mp ?_
  intro x y hxy
  have hval : xorShiftMix q x.val = xorShiftMix q y.val := congrArg Fin.val hxy
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  have haux : ∀ d i, u ≤ i + d → x.val.testBit i = y.val.testBit i := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hid
      by_cases hi : u ≤ i
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hi)),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by omega) hi))]
      · have hbit := congrArg (fun n => Nat.testBit n i) hval
        simp only [xorShiftMix_eq, Nat.testBit_xor, Nat.testBit_shiftRight] at hbit
        have hhi : x.val.testBit (q + i) = y.val.testBit (q + i) := by
          by_cases hq' : d ≤ q
          · have hqi : u ≤ q + i := by omega
            have hxpow := lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hqi)
            have hypow := lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by omega) hqi)
            rw [Nat.testBit_lt_two_pow hxpow, Nat.testBit_lt_two_pow hypow]
          · exact ih (d - q) (by omega) (q + i) (by omega)
        rw [hhi] at hbit
        cases hx : x.val.testBit i <;> cases hy : y.val.testBit i <;> simp_all
  intro i
  exact haux u i (by omega)

/-- The pre-modulo mixing stage `x ↦ (a * x mod 2^u) ⊕ ((a * x mod 2^u) >>> ⌊u / 2⌋)` of the
even-modulus hash function in Section 3.4 (`main.tex:397`) is a bijection on `u`-bit keys
whenever `u ≥ 2` and `a` is odd. -/
theorem evenHashMix_bijective (u a : ℕ) (hu : 2 ≤ u) (ha : a % 2 = 1) :
    Function.Bijective (fun x : Fin (2 ^ u) => xorShiftMixFin u (u / 2) (mulModPow2 u a x)) :=
  (xorShiftMix_bijective u (u / 2) (by omega)).comp (mulModPow2_bijective u a ha)

end Papers.arxiv_2501_18977
