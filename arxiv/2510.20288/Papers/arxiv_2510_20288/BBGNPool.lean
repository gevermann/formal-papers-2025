module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Li, Ellen Vitercik, Mingwei Yang,
   "Smoothed Analysis of Online Metric Matching with a Single Sample: Beyond Metric Distortion",
   arXiv:2510.20288, https://arxiv.org/abs/2510.20288. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Harmonic.Defs

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BBGN Single-Node Uniform Pool Invariant (`arXiv:2510.20288`, Section 4)

Formalizes the single-node server pool `(P, B)` used by the Bansal–Buchbinder–Gupta–Naor (BBGN)
algorithm on an HST:

1. `bbgnPoolStep`: processes a child operation (`shrink s` or `overflow`) on `(P, B)`.
2. `bbgnPoolStep_uniform_marginal`: proves that if `B` is uniformly distributed over
   `P.powersetCard b`, then the updated borrowed set `B'` remains uniformly distributed over
   `(op.nextPool P).powersetCard (op.nextCard P b)`.
3. `bbgnPoolStep_expected_event`: computes the exact single-step expected event count (`1` on
   non-saturated `overflow`, `0` on saturated `overflow`, and `b / |P|` on `shrink s`).
4. `bbgnPoolEvents_le` and `one_add_harmonic_le_logb_four_mul`: proves the `(1 + H_{|P|}) * K`
   and `log_2(4 |P|) * K` harmonic bounds on entries plus evictions.

## Main definitions

* `Papers.arxiv_2510_20288.PoolOp`, `PoolOp.ValidAt`, `PoolOp.nextPool`, `PoolOp.nextCard`.
* `Papers.arxiv_2510_20288.uniformPowersetCard`, `bbgnPoolStep`, `bbgnPoolEvents`.

## Main results

* `Papers.arxiv_2510_20288.bbgnPoolStep_uniform_marginal`: exact uniformity preservation.
* `Papers.arxiv_2510_20288.bbgnPoolStep_expected_event`: exact single-step event expectation.
* `Papers.arxiv_2510_20288.bbgnPoolEvents_le`: harmonic bound on entries + evictions.
* `Papers.arxiv_2510_20288.one_add_harmonic_le_logb_four_mul`: `1 + H_k ≤ log_2(4k)` for `k ≥ 1`.
-/

public section

namespace Papers.arxiv_2510_20288

open scoped BigOperators ENNReal NNReal
open Cslib.Probability.PMF

section UniformPoolInvariant

private lemma pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  ext b
  rw [PMF.map_apply, tsum_eq_single a]
  · simp [PMF.pure_apply]
  · intro x hx; simp [PMF.pure_apply, hx]

/-- Elementary harmonic-to-log bound (`1 + H_k ≤ log_2(4k)`) for every `k ≥ 1`. -/
theorem one_add_harmonic_le_logb_four_mul {k : ℕ} (hk : 1 ≤ k) :
    1 + (harmonic k : ℝ) ≤ Real.logb 2 (4 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hharm : (harmonic k : ℝ) ≤ 1 + Real.log (k : ℝ) := harmonic_le_one_add_log k
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_one : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hlog_le_logb : Real.log (k : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    rw [Real.logb]
    exact (le_div_iff₀ hlog2_pos).2 (mul_le_of_le_one_right hlog_nonneg hlog2_le_one)
  have hlogb_four : Real.logb 2 (4 * (k : ℝ)) = 2 + Real.logb 2 (k : ℝ) := by
    rw [Real.logb_mul (by norm_num) (ne_of_gt hk_pos)]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    ring
  linarith

/-- Operations arriving at an internal BBGN node from its children:
either a child consumes a server `s` from its exported pool (`shrink s`), or a child overflows
(`overflow`). -/
inductive PoolOp (α : Type*) where
  | shrink (s : α)
  | overflow
  deriving DecidableEq

/-- Indicator testing whether a `PoolOp` is an overflow. -/
def PoolOp.isOverflow {α : Type*} : PoolOp α → Bool
  | .shrink _ => false
  | .overflow => true

/-- Single-step validity predicate for applying `op` to pool `P`. -/
@[expose] def PoolOp.ValidAt {α : Type*} (P : Finset α) : PoolOp α → Prop
  | .shrink s => s ∈ P
  | .overflow => True

/-- Deterministic update of the underlying pool `P` after applying `op`. -/
def PoolOp.nextPool {α : Type*} [DecidableEq α] (P : Finset α) : PoolOp α → Finset α
  | .shrink s => P.erase s
  | .overflow => P

lemma PoolOp.nextPool_shrink {α : Type*} [DecidableEq α] (P : Finset α) (s : α) :
    PoolOp.nextPool P (.shrink s) = P.erase s := by rfl

lemma PoolOp.nextPool_overflow {α : Type*} [DecidableEq α] (P : Finset α) :
    PoolOp.nextPool P .overflow = P := by rfl

/-- Next borrowed-set cardinality `b'` after applying `op` to `(P, b)`. -/
def PoolOp.nextCard {α : Type*} (P : Finset α) (b : ℕ) : PoolOp α → ℕ
  | .shrink _ => min b (P.card - 1)
  | .overflow => min (b + 1) P.card

lemma PoolOp.nextCard_shrink {α : Type*} (P : Finset α) (b : ℕ) (s : α) :
    PoolOp.nextCard P b (.shrink s) = min b (P.card - 1) := by rfl

lemma PoolOp.nextCard_overflow {α : Type*} (P : Finset α) (b : ℕ) :
    PoolOp.nextCard P b .overflow = min (b + 1) P.card := by rfl

lemma PoolOp.nextCard_le {α : Type*} [DecidableEq α] {P : Finset α} {b : ℕ}
    {op : PoolOp α} (hop : op.ValidAt P) :
    op.nextCard P b ≤ (op.nextPool P).card := by
  cases op with
  | shrink s =>
    simp only [PoolOp.nextCard, PoolOp.nextPool, Finset.card_erase_of_mem hop]
    exact min_le_right _ _
  | overflow =>
    simp only [PoolOp.nextCard, PoolOp.nextPool]
    exact min_le_right _ _

/-- Validity of a sequence of pool operations starting from pool `P`: every `shrink s` removes
an element currently in the pool. -/
def ValidPoolOps {α : Type*} [DecidableEq α] : Finset α → List (PoolOp α) → Prop
  | _, [] => True
  | P, .shrink s :: rest => s ∈ P ∧ ValidPoolOps (P.erase s) rest
  | P, .overflow :: rest => ValidPoolOps P rest

lemma validPoolOps_nil {α : Type*} [DecidableEq α] (P : Finset α) : ValidPoolOps P [] := trivial

lemma validPoolOps_cons_shrink {α : Type*} [DecidableEq α] (P : Finset α) (s : α)
    (rest : List (PoolOp α)) :
    ValidPoolOps P (.shrink s :: rest) ↔ s ∈ P ∧ ValidPoolOps (P.erase s) rest := by rfl

lemma validPoolOps_cons_overflow {α : Type*} [DecidableEq α] (P : Finset α)
    (rest : List (PoolOp α)) :
    ValidPoolOps P (.overflow :: rest) ↔ ValidPoolOps P rest := by rfl

/-- Uniform distribution over all `b`-element subsets of `P` (`b ≤ P.card`). -/
noncomputable def uniformPowersetCard {α : Type*}
    (P : Finset α) (b : ℕ) (hb : b ≤ P.card) : PMF (Finset α) :=
  uniformOfFinset (P.powersetCard b) (Finset.powersetCard_nonempty.2 hb)

lemma uniformPowersetCard_apply {α : Type*} [DecidableEq α]
    (P : Finset α) (b : ℕ) (hb : b ≤ P.card) (B : Finset α) :
    uniformPowersetCard P b hb B =
      if B ∈ P.powersetCard b then ((P.card.choose b : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  simp [uniformPowersetCard, uniformOfFinset_apply, Finset.card_powersetCard]

/-- Single-node BBGN pool step `(P, B) ↦ (B', out, event)` on operation `op`. -/
noncomputable def bbgnPoolStep {α : Type*} [DecidableEq α]
    (P B : Finset α) : PoolOp α → PMF (Finset α × Option α × Bool)
  | .shrink s =>
    if s ∈ B then
      if hne : (P \ B).Nonempty then
        (uniformOfFinset (P \ B) hne).map fun s' ↦ (insert s' (B.erase s), some s', true)
      else
        PMF.pure (B.erase s, none, true)
    else
      PMF.pure (B, some s, false)
  | .overflow =>
    if hne : (P \ B).Nonempty then
      (uniformOfFinset (P \ B) hne).map fun s' ↦ (insert s' B, some s', true)
    else
      PMF.pure (B, none, false)

lemma bbgnPoolStep_shrink_notMem {α : Type*} [DecidableEq α]
    (P B : Finset α) {s : α} (hs : s ∉ B) :
    bbgnPoolStep P B (.shrink s) = PMF.pure (B, some s, false) := by
  simp [bbgnPoolStep, hs]

lemma bbgnPoolStep_shrink_mem_nonempty {α : Type*} [DecidableEq α]
    (P B : Finset α) {s : α} (hs : s ∈ B) (hne : (P \ B).Nonempty) :
    bbgnPoolStep P B (.shrink s) =
      (uniformOfFinset (P \ B) hne).map fun s' ↦ (insert s' (B.erase s), some s', true) := by
  simp [bbgnPoolStep, hs, hne]

lemma bbgnPoolStep_shrink_mem_empty {α : Type*} [DecidableEq α]
    (P B : Finset α) {s : α} (hs : s ∈ B) (he : P \ B = ∅) :
    bbgnPoolStep P B (.shrink s) = PMF.pure (B.erase s, none, true) := by
  have hne : ¬ (P \ B).Nonempty := Finset.not_nonempty_iff_eq_empty.2 he
  simp [bbgnPoolStep, hs, hne]

lemma bbgnPoolStep_overflow_nonempty {α : Type*} [DecidableEq α]
    (P B : Finset α) (hne : (P \ B).Nonempty) :
    bbgnPoolStep P B .overflow =
      (uniformOfFinset (P \ B) hne).map fun s' ↦ (insert s' B, some s', true) := by
  simp [bbgnPoolStep, hne]

lemma bbgnPoolStep_overflow_empty {α : Type*} [DecidableEq α]
    (P B : Finset α) (he : P \ B = ∅) :
    bbgnPoolStep P B .overflow = PMF.pure (B, none, false) := by
  have hne : ¬ (P \ B).Nonempty := Finset.not_nonempty_iff_eq_empty.2 he
  simp [bbgnPoolStep, hne]

/-- Support invariants of `bbgnPoolStep`: preserves `B' ⊆ P'`, tracks the exported pool `P \ B`
exactly, and records when the emitted server changed (`ev = false` on `shrink s` implies
`out = some s`). -/
lemma bbgnPoolStep_support_props {α : Type*} [DecidableEq α]
    {P B : Finset α} (hBP : B ⊆ P) {op : PoolOp α} (hop : op.ValidAt P)
    {B' : Finset α} {out : Option α} {ev : Bool}
    (hsupp : (B', out, ev) ∈ (bbgnPoolStep P B op).support) :
    B' ⊆ op.nextPool P ∧
    (match out with
      | some s' => s' ∈ P \ B ∧ op.nextPool P \ B' = (P \ B).erase s'
      | none => P \ B = ∅ ∧ op.nextPool P \ B' = ∅) ∧
    (ev = false → match op with
      | .shrink s => out = some s
      | .overflow => out = none) := by
  cases op with
  | shrink s =>
    by_cases hsB : s ∈ B
    · by_cases hne : (P \ B).Nonempty
      · rw [bbgnPoolStep_shrink_mem_nonempty P B hsB hne, PMF.mem_support_map_iff] at hsupp
        rcases hsupp with ⟨s', hs', heq⟩
        rw [mem_support_uniformOfFinset_iff] at hs'
        cases heq
        have hs'_P : s' ∈ P := (Finset.mem_sdiff.1 hs').1
        have hs'_nB : s' ∉ B := (Finset.mem_sdiff.1 hs').2
        have hs'_ne : s' ≠ s := fun h ↦ hs'_nB (h ▸ hsB)
        refine ⟨?_, ⟨hs', ?_⟩, by simp⟩
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · exact Finset.mem_erase.2 ⟨hs'_ne, hs'_P⟩
          · exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx').1, hBP (Finset.mem_erase.1 hx').2⟩
        · ext x
          simp only [PoolOp.nextPool, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
            not_or, not_and]
          constructor
          · rintro ⟨⟨hxs, hxP⟩, hxs', hxB⟩
            exact ⟨hxs', hxP, fun hxB' ↦ hxB hxs hxB'⟩
          · rintro ⟨hxs', hxP, hxB⟩
            refine ⟨⟨fun h ↦ hxB (h ▸ hsB), hxP⟩, hxs', fun _ hxB' ↦ hxB hxB'⟩
      · have he : P \ B = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
        rw [bbgnPoolStep_shrink_mem_empty P B hsB he, PMF.mem_support_pure_iff] at hsupp
        cases hsupp
        have hBP_eq : B = P := Finset.Subset.antisymm hBP (Finset.sdiff_eq_empty_iff_subset.1 he)
        subst hBP_eq
        exact ⟨Finset.Subset.rfl, ⟨he, by simp [PoolOp.nextPool]⟩, by simp⟩
    · rw [bbgnPoolStep_shrink_notMem P B hsB, PMF.mem_support_pure_iff] at hsupp
      cases hsupp
      refine ⟨?_, ⟨Finset.mem_sdiff.2 ⟨hop, hsB⟩, ?_⟩, fun _ ↦ rfl⟩
      · intro x hx; exact Finset.mem_erase.2 ⟨fun h ↦ hsB (h ▸ hx), hBP hx⟩
      · ext x; simp [PoolOp.nextPool, Finset.mem_sdiff, Finset.mem_erase]; tauto
  | overflow =>
    by_cases hne : (P \ B).Nonempty
    · rw [bbgnPoolStep_overflow_nonempty P B hne, PMF.mem_support_map_iff] at hsupp
      rcases hsupp with ⟨s', hs', heq⟩
      rw [mem_support_uniformOfFinset_iff] at hs'
      cases heq
      refine ⟨Finset.insert_subset (Finset.mem_sdiff.1 hs').1 hBP, ⟨hs', ?_⟩, by simp⟩
      ext x; simp [PoolOp.nextPool, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
    · have he : P \ B = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      rw [bbgnPoolStep_overflow_empty P B he, PMF.mem_support_pure_iff] at hsupp
      cases hsupp
      exact ⟨hBP, ⟨he, he⟩, fun _ ↦ rfl⟩

/-- Equivariance of `bbgnPoolStep` under any permutation `τ : Equiv.Perm α`. -/
lemma bbgnPoolStep_map_equiv {α : Type*} [DecidableEq α] (τ : Equiv.Perm α)
    (P B : Finset α) (op : PoolOp α) :
    bbgnPoolStep (P.map τ.toEmbedding) (B.map τ.toEmbedding)
        (match op with | .shrink s => .shrink (τ s) | .overflow => .overflow) =
      (bbgnPoolStep P B op).map
        (fun x ↦ (x.1.map τ.toEmbedding, x.2.1.map τ, x.2.2)) := by
  have hsdiff : P.map τ.toEmbedding \ B.map τ.toEmbedding = (P \ B).map τ.toEmbedding := by
    ext y; simp [Finset.mem_sdiff]
  cases op with
  | shrink s =>
    have hmem : τ s ∈ B.map τ.toEmbedding ↔ s ∈ B := by simp
    by_cases hsB : s ∈ B
    · have hsB' : τ s ∈ B.map τ.toEmbedding := hmem.2 hsB
      by_cases hne : (P \ B).Nonempty
      · have hne' : (P.map τ.toEmbedding \ B.map τ.toEmbedding).Nonempty := by
          rw [hsdiff]; exact Finset.Nonempty.map (f := τ.toEmbedding) hne
        rw [bbgnPoolStep_shrink_mem_nonempty _ _ hsB' hne',
          bbgnPoolStep_shrink_mem_nonempty _ _ hsB hne, PMF.map_comp]
        ext y
        simp only [PMF.map_apply, uniformOfFinset_apply, Function.comp_apply]
        have hcard : (P.map τ.toEmbedding \ B.map τ.toEmbedding).card = (P \ B).card := by
          rw [hsdiff, Finset.card_map]
        rw [hcard, ← Equiv.tsum_eq τ]
        refine tsum_congr fun s' ↦ ?_
        have hmem_s' : τ s' ∈ P.map τ.toEmbedding \ B.map τ.toEmbedding ↔ s' ∈ P \ B := by
          rw [hsdiff]; simp
        have hpair : (insert (τ s') ((B.map τ.toEmbedding).erase (τ s)), some (τ s'), true) =
            ((insert s' (B.erase s)).map τ.toEmbedding, (some s').map τ, true) := by
          refine Prod.ext ?_ rfl
          ext z; simp [Finset.mem_insert, Finset.mem_erase]
        simp [hmem_s', hpair]
      · have he : P \ B = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
        have he' : P.map τ.toEmbedding \ B.map τ.toEmbedding = ∅ := by rw [hsdiff, he]; simp
        rw [bbgnPoolStep_shrink_mem_empty _ _ hsB' he',
          bbgnPoolStep_shrink_mem_empty _ _ hsB he, pmf_map_pure]
        congr 1
        refine Prod.ext ?_ rfl
        ext z; simp [Finset.mem_erase]
    · have hsB' : τ s ∉ B.map τ.toEmbedding := by rwa [hmem]
      rw [bbgnPoolStep_shrink_notMem _ _ hsB', bbgnPoolStep_shrink_notMem _ _ hsB, pmf_map_pure]
      rfl
  | overflow =>
    by_cases hne : (P \ B).Nonempty
    · have hne' : (P.map τ.toEmbedding \ B.map τ.toEmbedding).Nonempty := by
        rw [hsdiff]; exact Finset.Nonempty.map (f := τ.toEmbedding) hne
      rw [bbgnPoolStep_overflow_nonempty _ _ hne', bbgnPoolStep_overflow_nonempty _ _ hne,
        PMF.map_comp]
      ext y
      simp only [PMF.map_apply, uniformOfFinset_apply, Function.comp_apply]
      have hcard : (P.map τ.toEmbedding \ B.map τ.toEmbedding).card = (P \ B).card := by
        rw [hsdiff, Finset.card_map]
      rw [hcard, ← Equiv.tsum_eq τ]
      refine tsum_congr fun s' ↦ ?_
      have hmem_s' : τ s' ∈ P.map τ.toEmbedding \ B.map τ.toEmbedding ↔ s' ∈ P \ B := by
        rw [hsdiff]; simp
      have hpair : (insert (τ s') (B.map τ.toEmbedding), some (τ s'), true) =
          ((insert s' B).map τ.toEmbedding, (some s').map τ, true) := by
        refine Prod.ext ?_ rfl
        ext z; simp [Finset.mem_insert]
      simp [hmem_s', hpair]
    · have he : P \ B = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      have he' : P.map τ.toEmbedding \ B.map τ.toEmbedding = ∅ := by rw [hsdiff, he]; simp
      rw [bbgnPoolStep_overflow_empty _ _ he', bbgnPoolStep_overflow_empty _ _ he, pmf_map_pure]
      rfl

/-- **Uniform Pool Step Invariant**: if `B` is uniformly distributed on `P.powersetCard b`, then
after applying `bbgnPoolStep P B op`, the updated borrowed set `B'` is uniformly distributed on
`(op.nextPool P).powersetCard (op.nextCard P b)`. -/
theorem bbgnPoolStep_uniform_marginal {α : Type*} [DecidableEq α] [Finite α]
    (P : Finset α) (b : ℕ) (hb : b ≤ P.card) (op : PoolOp α) (hop : op.ValidAt P) :
    ((uniformPowersetCard P b hb).bind fun B ↦ (bbgnPoolStep P B op).map Prod.fst) =
      uniformPowersetCard (op.nextPool P) (op.nextCard P b) (op.nextCard_le hop) := by
  cases nonempty_fintype α
  ext B'
  rw [PMF.bind_apply, tsum_fintype]
  cases op with
  | overflow =>
    simp only [PoolOp.nextPool, PoolOp.nextCard]
    by_cases hlt : b < P.card
    · have hmin : min (b + 1) P.card = b + 1 := min_eq_left hlt
      simp only [uniformPowersetCard_apply, hmin]
      have hterm : ∀ B : Finset α,
          (if B ∈ P.powersetCard b then ((P.card.choose b : ℕ) : ℝ≥0∞)⁻¹ else 0) *
            ((bbgnPoolStep P B .overflow).map Prod.fst B') =
          if B ∈ P.powersetCard b ∧ B ⊆ B' ∧ B' ⊆ P ∧ B'.card = b + 1 then
            ((P.card.choose b : ℕ) : ℝ≥0∞)⁻¹ * ((P.card - b : ℕ) : ℝ≥0∞)⁻¹
          else 0 := by
        intro B
        by_cases hB : B ∈ P.powersetCard b
        · obtain ⟨hBP, hBcard⟩ := Finset.mem_powersetCard.1 hB
          have hsdiff_card : (P \ B).card = P.card - b := by
            rw [Finset.card_sdiff_of_subset hBP, hBcard]
          have hne : (P \ B).Nonempty := Finset.card_pos.1 (by omega)
          rw [bbgnPoolStep_overflow_nonempty P B hne, PMF.map_comp, PMF.map_apply, tsum_fintype]
          simp only [hB, ↓reduceIte, true_and, Function.comp_apply, uniformOfFinset_apply,
            hsdiff_card]
          by_cases hcond : B ⊆ B' ∧ B' ⊆ P ∧ B'.card = b + 1
          · obtain ⟨hBB', hB'P, hB'card⟩ := hcond
            have hdiff_card : (B' \ B).card = 1 := by
              rw [Finset.card_sdiff_of_subset hBB', hB'card, hBcard]; omega
            obtain ⟨s', hs'eq⟩ := Finset.card_eq_one.1 hdiff_card
            have hs'_in : s' ∈ P \ B := by
              have hmem : s' ∈ B' \ B := by rw [hs'eq]; exact Finset.mem_singleton_self s'
              exact Finset.mem_sdiff.2
                ⟨hB'P (Finset.mem_sdiff.1 hmem).1, (Finset.mem_sdiff.1 hmem).2⟩
            have hB'_eq : B' = insert s' B := by
              ext x
              by_cases hxB : x ∈ B
              · simp [hxB, hBB' hxB]
              · simp only [Finset.mem_insert, hxB, or_false]
                have : x ∈ B' \ B ↔ x = s' := by rw [hs'eq, Finset.mem_singleton]
                simpa [Finset.mem_sdiff, hxB] using this
            rw [Finset.sum_eq_single s']
            · simp [← hB'_eq, hs'_in, hBB', hB'P, hB'card]
            · intro x _ hxs'
              have hne_ins : B' ≠ insert x B := by
                intro heq
                have hx_in : x ∈ B' \ B := by
                  by_cases hxB : x ∈ B
                  · exfalso
                    have h1 : (insert x B).card = b := by rw [Finset.insert_eq_of_mem hxB, hBcard]
                    have h2 : B'.card = (insert x B).card := congrArg Finset.card heq
                    omega
                  · rw [Finset.mem_sdiff]; exact ⟨heq ▸ Finset.mem_insert_self x B, hxB⟩
                rw [hs'eq, Finset.mem_singleton] at hx_in
                exact hxs' hx_in
              simp [hne_ins]
            · intro h; exact absurd (Finset.mem_univ s') h
          · simp only [hcond, ↓reduceIte]
            have hzero : ∑ x : α,
                (if B' = insert x B then
                  if x ∈ P \ B then ((P.card - b : ℕ) : ℝ≥0∞)⁻¹ else 0 else 0) = 0 := by
              refine Finset.sum_eq_zero fun x _ ↦ ?_
              split_ifs with heq hx
              · exfalso; apply hcond
                refine ⟨heq ▸ Finset.subset_insert x B,
                  heq ▸ Finset.insert_subset (Finset.mem_sdiff.1 hx).1 hBP, ?_⟩
                rw [heq, Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hx).2, hBcard]
              · rfl
              · rfl
            rw [hzero, mul_zero]
        · simp [hB]
      simp_rw [hterm]
      by_cases hB' : B' ∈ P.powersetCard (b + 1)
      · obtain ⟨hB'P, hB'card⟩ := Finset.mem_powersetCard.1 hB'
        simp only [hB', ↓reduceIte]
        have hpred : ∀ B : Finset α,
            (B ∈ P.powersetCard b ∧ B ⊆ B' ∧ B' ⊆ P ∧ B'.card = b + 1) ↔
              B ∈ B'.powersetCard b := by
          intro B
          simp only [Finset.mem_powersetCard, hB'P, hB'card, and_true]
          exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨⟨h2.trans hB'P, h1⟩, h2⟩⟩
        simp_rw [hpred]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_powersetCard,
          hB'card, nsmul_eq_mul, Nat.choose_succ_self_right]
        have hch_pos : (0 : ℕ) < P.card.choose b := Nat.choose_pos hb
        have hch1_pos : (0 : ℕ) < P.card.choose (b + 1) := Nat.choose_pos hlt
        have hsub_pos : (0 : ℕ) < P.card - b := by omega
        have hnat : P.card.choose (b + 1) * (b + 1) = P.card.choose b * (P.card - b) :=
          Nat.choose_succ_right_eq P.card b
        have h1 : ((P.card.choose b : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hch_pos)
        have h3 : ((P.card.choose (b + 1) : ℕ) : ℝ≥0∞) ≠ 0 :=
          Nat.cast_ne_zero.2 (ne_of_gt hch1_pos)
        rw [← ENNReal.mul_inv (Or.inl h1) (Or.inl (ENNReal.natCast_ne_top _)),
          ← Nat.cast_mul, ← hnat, Nat.cast_mul,
          ENNReal.mul_inv (Or.inl h3) (Or.inl (ENNReal.natCast_ne_top _)),
          ← mul_assoc, mul_comm ((b + 1 : ℕ) : ℝ≥0∞), mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (Nat.succ_ne_zero b))
            (ENNReal.natCast_ne_top _), mul_one]
      · simp only [hB', ↓reduceIte]
        refine Finset.sum_eq_zero fun B _ ↦ ?_
        split_ifs with h
        · exfalso; exact hB' (Finset.mem_powersetCard.2 ⟨h.2.2.1, h.2.2.2⟩)
        · rfl
    · have hbeq : b = P.card := by omega
      rcases hbeq with rfl
      have hmin : min (P.card + 1) P.card = P.card := min_eq_right (Nat.le_succ _)
      simp only [uniformPowersetCard_apply, hmin]
      rw [Finset.sum_eq_single P]
      · have hP_mem : P ∈ P.powersetCard P.card :=
          Finset.mem_powersetCard.2 ⟨Finset.Subset.rfl, rfl⟩
        rw [bbgnPoolStep_overflow_empty P P (Finset.sdiff_self P), pmf_map_pure, PMF.pure_apply]
        simp only [hP_mem, ↓reduceIte, Nat.choose_self, Nat.cast_one, inv_one, one_mul]
        by_cases hB' : B' = P
        · subst hB'; simp
        · simp [hB']
      · intro B _ hBP
        simp [hBP]
      · intro h; exact absurd (Finset.mem_univ P) h
  | shrink s =>
    have hPpos : 1 ≤ P.card := Finset.card_pos.2 ⟨s, hop⟩
    have hcard_er : (P.erase s).card = P.card - 1 := Finset.card_erase_of_mem hop
    simp only [PoolOp.nextPool, PoolOp.nextCard]
    by_cases hlt : b < P.card
    · have hmin : min b (P.card - 1) = b := min_eq_left (by omega)
      simp only [uniformPowersetCard_apply, hmin, hcard_er]
      by_cases hB' : B' ∈ (P.erase s).powersetCard b
      · obtain ⟨hB'P', hB'card⟩ := Finset.mem_powersetCard.1 hB'
        have hB'P : B' ⊆ P := hB'P'.trans (Finset.erase_subset s P)
        have hs_not_B' : s ∉ B' := fun h ↦ (Finset.mem_erase.1 (hB'P' h)).1 rfl
        simp only [hB', ↓reduceIte]
        have hterm : ∀ B : Finset α,
            (if B ∈ P.powersetCard b then ((P.card.choose b : ℕ) : ℝ≥0∞)⁻¹ else 0) *
              ((bbgnPoolStep P B (.shrink s)).map Prod.fst B') =
            (if B = B' then ((P.card.choose b : ℕ) : ℝ≥0∞)⁻¹ else 0) +
            (if ∃ s' ∈ B', B = insert s (B'.erase s') then
              ((P.card.choose b : ℕ) : ℝ≥0∞)⁻¹ * ((P.card - b : ℕ) : ℝ≥0∞)⁻¹ else 0) := by
          intro B
          by_cases hB : B ∈ P.powersetCard b
          · obtain ⟨hBP, hBcard⟩ := Finset.mem_powersetCard.1 hB
            by_cases hsB : s ∈ B
            · have hne_BB' : B ≠ B' := fun h ↦ hs_not_B' (h ▸ hsB)
              have hsdiff_card : (P \ B).card = P.card - b := by
                rw [Finset.card_sdiff_of_subset hBP, hBcard]
              have hne : (P \ B).Nonempty := Finset.card_pos.1 (by omega)
              rw [bbgnPoolStep_shrink_mem_nonempty P B hsB hne, PMF.map_comp, PMF.map_apply,
                tsum_fintype]
              simp only [hB, hne_BB', ↓reduceIte, zero_add, Function.comp_apply,
                uniformOfFinset_apply, hsdiff_card]
              by_cases hex : ∃ s' ∈ B', B = insert s (B'.erase s')
              · rcases hex with ⟨s', hs'B', hBeq⟩
                have hs'_ne_s : s' ≠ s := fun h ↦ hs_not_B' (h ▸ hs'B')
                have hs'_nB : s' ∉ B := by
                  rw [hBeq, Finset.mem_insert, Finset.mem_erase]
                  simp [hs'_ne_s]
                have hs'_in_sdiff : s' ∈ P \ B := Finset.mem_sdiff.2 ⟨hB'P hs'B', hs'_nB⟩
                have hins_eq : insert s' (B.erase s) = B' := by
                  rw [hBeq, Finset.erase_insert (by simp [Finset.mem_erase, hs_not_B'])]
                  exact Finset.insert_erase hs'B'
                simp only [show ∃ s' ∈ B', B = insert s (B'.erase s') from ⟨s', hs'B', hBeq⟩,
                  ↓reduceIte]
                congr 1
                rw [Finset.sum_eq_single s']
                · simp [hins_eq, hs'_in_sdiff]
                · intro x _ hxs'
                  have hne_ins : B' ≠ insert x (B.erase s) := by
                    intro heq
                    have hx_in : x ∈ B' := heq ▸ Finset.mem_insert_self x _
                    have hx_nB : x ∉ B.erase s := by
                      intro hx_er
                      have hx_card : (insert x (B.erase s)).card = b - 1 := by
                        rw [Finset.insert_eq_of_mem hx_er, Finset.card_erase_of_mem hsB, hBcard]
                      rw [← heq, hB'card] at hx_card
                      have hbpos : 1 ≤ b := by
                        rw [← hB'card]; exact Finset.card_pos.2 ⟨s', hs'B'⟩
                      omega
                    have hx_eq : x = s' := by
                      by_contra hne'
                      apply hx_nB
                      rw [hBeq, Finset.erase_insert (by simp [Finset.mem_erase, hs_not_B'])]
                      exact Finset.mem_erase.2 ⟨hne', hx_in⟩
                    exact hxs' hx_eq
                  simp [hne_ins]
                · intro h; exact absurd (Finset.mem_univ s') h
              · simp only [hex, ↓reduceIte]
                have hzero : ∑ x : α,
                    (if B' = insert x (B.erase s) then
                      if x ∈ P \ B then ((P.card - b : ℕ) : ℝ≥0∞)⁻¹ else 0 else 0) = 0 := by
                  refine Finset.sum_eq_zero fun x _ ↦ ?_
                  split_ifs with heq hx
                  · exfalso; apply hex
                    have hx_in : x ∈ B' := heq ▸ Finset.mem_insert_self x _
                    refine ⟨x, hx_in, ?_⟩
                    have hx_nB : x ∉ B := (Finset.mem_sdiff.1 hx).2
                    have hx_ner : x ∉ B.erase s := fun h ↦ hx_nB (Finset.mem_of_mem_erase h)
                    rw [heq, Finset.erase_insert hx_ner, Finset.insert_erase hsB]
                  · rfl
                  · rfl
                rw [hzero, mul_zero]
            · rw [bbgnPoolStep_shrink_notMem P B hsB, pmf_map_pure, PMF.pure_apply]
              have hno_ex : ¬ ∃ s' ∈ B', B = insert s (B'.erase s') := by
                rintro ⟨s', _, rfl⟩; exact hsB (Finset.mem_insert_self s _)
              simp only [hB, hno_ex, ↓reduceIte, add_zero]
              by_cases heq : B' = B
              · subst heq; simp
              · simp [heq, Ne.symm heq]
          · have hne_BB' : B ≠ B' := fun h ↦ hB (h ▸ Finset.mem_powersetCard.2 ⟨hB'P, hB'card⟩)
            have hno_ex : ¬ ∃ s' ∈ B', B = insert s (B'.erase s') := by
              rintro ⟨s', hs'B', rfl⟩
              apply hB
              refine Finset.mem_powersetCard.2 ⟨Finset.insert_subset hop
                ((Finset.erase_subset s' B').trans hB'P), ?_⟩
              have hs_ner : s ∉ B'.erase s' := fun h ↦ hs_not_B' (Finset.mem_of_mem_erase h)
              rw [Finset.card_insert_of_notMem hs_ner, Finset.card_erase_of_mem hs'B', hB'card]
              have hbpos : 1 ≤ b := by rw [← hB'card]; exact Finset.card_pos.2 ⟨s', hs'B'⟩
              omega
            simp [hB, hne_BB', hno_ex]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        have hsum1 : ∑ B : Finset α,
            (if B = B' then ((P.card.choose b : ℕ) : ℝ≥0∞)⁻¹ else 0) =
            ((P.card.choose b : ℕ) : ℝ≥0∞)⁻¹ := by
          simp
        have hsum2 : ∑ B : Finset α,
            (if ∃ s' ∈ B', B = insert s (B'.erase s') then
              ((P.card.choose b : ℕ) : ℝ≥0∞)⁻¹ * ((P.card - b : ℕ) : ℝ≥0∞)⁻¹ else 0) =
            (b : ℝ≥0∞) * (((P.card.choose b : ℕ) : ℝ≥0∞)⁻¹ * ((P.card - b : ℕ) : ℝ≥0∞)⁻¹) := by
          let Simg : Finset (Finset α) := B'.image fun s' ↦ insert s (B'.erase s')
          have hmem_img : ∀ B : Finset α, (∃ s' ∈ B', B = insert s (B'.erase s')) ↔ B ∈ Simg := by
            intro B; simp only [Simg, Finset.mem_image]
            exact ⟨fun ⟨x, h1, h2⟩ ↦ ⟨x, h1, h2.symm⟩, fun ⟨x, h1, h2⟩ ↦ ⟨x, h1, h2.symm⟩⟩
          simp_rw [hmem_img]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hinj : Set.InjOn (fun s' ↦ insert s (B'.erase s')) (B' : Set α) := by
            intro x hx y hy heq
            dsimp only at heq
            by_contra hxy
            have hx_in : x ∈ insert s (B'.erase y) :=
              Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxy, hx⟩)
            rw [← heq, Finset.mem_insert, Finset.mem_erase] at hx_in
            rcases hx_in with rfl | ⟨hneq, _⟩
            · exact hs_not_B' hx
            · exact hneq rfl
          rw [Finset.card_image_of_injOn hinj, hB'card]
        rw [hsum1, hsum2]
        have hch_pos : (0 : ℕ) < P.card.choose b := Nat.choose_pos hb
        have hch'_pos : (0 : ℕ) < (P.card - 1).choose b := Nat.choose_pos (by omega)
        have hsub_pos : (0 : ℕ) < P.card - b := by omega
        have h1 : ((P.card.choose b : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hch_pos)
        have h2 : ((P.card - b : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hsub_pos)
        have h3 : (((P.card - 1).choose b : ℕ) : ℝ≥0∞) ≠ 0 :=
          Nat.cast_ne_zero.2 (ne_of_gt hch'_pos)
        have hnat : (P.card - 1).choose b * P.card = P.card.choose b * (P.card - b) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hPpos
          rw [hm, Nat.add_sub_cancel]
          have h1' := Nat.add_one_mul_choose_eq m b
          have h2' := Nat.choose_succ_right_eq (m + 1) b
          linarith
        have hadd : ((P.card.choose b : ℕ) : ℝ≥0∞)⁻¹ +
            (b : ℝ≥0∞) * (((P.card.choose b : ℕ) : ℝ≥0∞)⁻¹ * ((P.card - b : ℕ) : ℝ≥0∞)⁻¹) =
            (P.card : ℝ≥0∞) *
              (((P.card.choose b : ℕ) : ℝ≥0∞)⁻¹ * ((P.card - b : ℕ) : ℝ≥0∞)⁻¹) := by
          have hPeq : (P.card : ℝ≥0∞) = ((P.card - b : ℕ) : ℝ≥0∞) + (b : ℝ≥0∞) := by
            exact_mod_cast (Nat.sub_add_cancel hb).symm
          rw [hPeq, add_mul]
          congr 1
          rw [mul_comm ((P.card.choose b : ℕ) : ℝ≥0∞)⁻¹, ← mul_assoc,
            ENNReal.mul_inv_cancel h2 (ENNReal.natCast_ne_top _), one_mul]
        rw [hadd, ← ENNReal.mul_inv (Or.inl h1) (Or.inl (ENNReal.natCast_ne_top _)),
          ← Nat.cast_mul, ← hnat, Nat.cast_mul,
          ENNReal.mul_inv (Or.inl h3) (Or.inl (ENNReal.natCast_ne_top _)),
          ← mul_assoc, mul_comm (P.card : ℝ≥0∞), mul_assoc,
          ENNReal.mul_inv_cancel
            (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hPpos))
            (ENNReal.natCast_ne_top _), mul_one]
      · simp only [hB', ↓reduceIte]
        refine Finset.sum_eq_zero fun B _ ↦ ?_
        by_cases hB : B ∈ P.powersetCard b
        · obtain ⟨hBP, hBcard⟩ := Finset.mem_powersetCard.1 hB
          simp only [hB, ↓reduceIte]
          suffices hzero : (bbgnPoolStep P B (.shrink s)).map Prod.fst B' = 0 by
            rw [hzero, mul_zero]
          by_contra hne0
          have hsupp : B' ∈ ((bbgnPoolStep P B (.shrink s)).map Prod.fst).support :=
            (PMF.mem_support_iff _ _).2 hne0
          rw [PMF.mem_support_map_iff] at hsupp
          rcases hsupp with ⟨⟨B'', out, ev⟩, hsupp', rfl⟩
          have hsub := (bbgnPoolStep_support_props hBP hop hsupp').1
          apply hB'
          refine Finset.mem_powersetCard.2 ⟨hsub, ?_⟩
          by_cases hsB : s ∈ B
          · have hne : (P \ B).Nonempty := Finset.card_pos.1 (by
              rw [Finset.card_sdiff_of_subset hBP, hBcard]; omega)
            rw [bbgnPoolStep_shrink_mem_nonempty P B hsB hne, PMF.mem_support_map_iff] at hsupp'
            rcases hsupp' with ⟨s', hs', heq⟩
            rw [mem_support_uniformOfFinset_iff] at hs'
            have hB'' : B'' = insert s' (B.erase s) := (Prod.mk.inj heq).1.symm
            rw [hB'', Finset.card_insert_of_notMem
              (fun h ↦ (Finset.mem_sdiff.1 hs').2 (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem hsB, hBcard]
            have hbpos : 1 ≤ b := by rw [← hBcard]; exact Finset.card_pos.2 ⟨s, hsB⟩
            omega
          · rw [bbgnPoolStep_shrink_notMem P B hsB, PMF.mem_support_pure_iff] at hsupp'
            have hB'' : B'' = B := (Prod.mk.inj hsupp').1
            rw [hB'', hBcard]
        · simp [hB]
    · have hbeq : b = P.card := by omega
      rcases hbeq with rfl
      have hmin : min P.card (P.card - 1) = P.card - 1 := min_eq_right (Nat.sub_le _ _)
      simp only [uniformPowersetCard_apply, hmin, hcard_er]
      rw [Finset.sum_eq_single P]
      · have hP_mem : P ∈ P.powersetCard P.card :=
          Finset.mem_powersetCard.2 ⟨Finset.Subset.rfl, rfl⟩
        rw [bbgnPoolStep_shrink_mem_empty P P hop (Finset.sdiff_self P), pmf_map_pure,
          PMF.pure_apply]
        simp only [hP_mem, ↓reduceIte, Nat.choose_self, Nat.cast_one, inv_one, one_mul]
        by_cases hB' : B' = P.erase s
        · subst hB'
          have hmem' : P.erase s ∈ (P.erase s).powersetCard (P.card - 1) :=
            Finset.mem_powersetCard.2 ⟨Finset.Subset.rfl, hcard_er⟩
          simp [hmem']
        · have hnot : B' ∉ (P.erase s).powersetCard (P.card - 1) := by
            intro hmem
            obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 hmem
            exact hB' (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_er, hcard]))
          simp [hB', hnot]
      · intro B _ hBP
        simp [hBP]
      · intro h; exact absurd (Finset.mem_univ P) h

/-- Exact single-step expected event probability when `B ~ uniformPowersetCard P b hb`. -/
theorem bbgnPoolStep_expected_event {α : Type*} [DecidableEq α] [Fintype α]
    (P : Finset α) (b : ℕ) (hb : b ≤ P.card) (op : PoolOp α) (hop : op.ValidAt P) :
    ∑ B : Finset α, (uniformPowersetCard P b hb B).toReal *
        ∑ x : Finset α × Option α × Bool,
          (bbgnPoolStep P B op x).toReal * (if x.2.2 then (1 : ℝ) else 0) =
      match op with
      | .overflow => if b < P.card then 1 else 0
      | .shrink _ => (b : ℝ) / (P.card : ℝ) := by
  have hsum_unif : ∑ B : Finset α, (uniformPowersetCard P b hb B).toReal = 1 := by
    have h := (uniformPowersetCard P b hb).tsum_coe
    rw [tsum_fintype] at h
    have hto := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_sum (fun B _ ↦ PMF.apply_ne_top _ B), ENNReal.toReal_one] at hto
    exact hto
  cases op with
  | overflow =>
    by_cases hlt : b < P.card
    · simp only [hlt, ↓reduceIte]
      have hinner : ∀ B : Finset α, B ∈ P.powersetCard b →
          ∑ x : Finset α × Option α × Bool,
            (bbgnPoolStep P B .overflow x).toReal * (if x.2.2 then (1 : ℝ) else 0) = 1 := by
        intro B hB
        obtain ⟨hBP, hBcard⟩ := Finset.mem_powersetCard.1 hB
        have hne : (P \ B).Nonempty := Finset.card_pos.1 (by
          rw [Finset.card_sdiff_of_subset hBP, hBcard]; omega)
        rw [bbgnPoolStep_overflow_nonempty P B hne, sum_map_mul]
        simp only [↓reduceIte, mul_one]
        have h := (uniformOfFinset (P \ B) hne).tsum_coe
        rw [tsum_fintype] at h
        have hto := congrArg ENNReal.toReal h
        rw [ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top _ x), ENNReal.toReal_one] at hto
        exact hto
      calc
        ∑ B : Finset α, (uniformPowersetCard P b hb B).toReal *
            ∑ x : Finset α × Option α × Bool,
              (bbgnPoolStep P B .overflow x).toReal * (if x.2.2 then (1 : ℝ) else 0)
          = ∑ B : Finset α, (uniformPowersetCard P b hb B).toReal := by
            refine Finset.sum_congr rfl fun B _ ↦ ?_
            by_cases hB : B ∈ P.powersetCard b
            · rw [hinner B hB, mul_one]
            · simp [uniformPowersetCard_apply, hB]
        _ = 1 := hsum_unif
    · simp only [hlt, ↓reduceIte]
      refine Finset.sum_eq_zero fun B _ ↦ ?_
      by_cases hB : B ∈ P.powersetCard b
      · obtain ⟨hBP, hBcard⟩ := Finset.mem_powersetCard.1 hB
        have hBeq : B = P := Finset.eq_of_subset_of_card_le hBP (by omega)
        rw [hBeq, bbgnPoolStep_overflow_empty P P (Finset.sdiff_self P)]
        have : ∑ x : Finset α × Option α × Bool,
            (PMF.pure (P, none, false) x).toReal * (if x.2.2 then (1 : ℝ) else 0) = 0 := by
          rw [Finset.sum_eq_single (P, none, false)]
          · simp
          · intro x _ hne; simp [PMF.pure_apply, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [this, mul_zero]
      · simp [uniformPowersetCard_apply, hB]
  | shrink s =>
    have hinner : ∀ B : Finset α,
        ∑ x : Finset α × Option α × Bool,
          (bbgnPoolStep P B (.shrink s) x).toReal * (if x.2.2 then (1 : ℝ) else 0) =
        if s ∈ B then 1 else 0 := by
      intro B
      by_cases hsB : s ∈ B
      · simp only [hsB, ↓reduceIte]
        by_cases hne : (P \ B).Nonempty
        · rw [bbgnPoolStep_shrink_mem_nonempty P B hsB hne, sum_map_mul]
          simp only [↓reduceIte, mul_one]
          have h := (uniformOfFinset (P \ B) hne).tsum_coe
          rw [tsum_fintype] at h
          have hto := congrArg ENNReal.toReal h
          rw [ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top _ x), ENNReal.toReal_one] at hto
          exact hto
        · rw [bbgnPoolStep_shrink_mem_empty P B hsB (Finset.not_nonempty_iff_eq_empty.1 hne)]
          rw [Finset.sum_eq_single (B.erase s, none, true)]
          · simp
          · intro x _ hne'; simp [PMF.pure_apply, hne']
          · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hsB, ↓reduceIte]
        rw [bbgnPoolStep_shrink_notMem P B hsB]
        rw [Finset.sum_eq_single (B, some s, false)]
        · simp
        · intro x _ hne'; simp [PMF.pure_apply, hne']
        · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    have hsplit : ∑ B : Finset α,
        (uniformPowersetCard P b hb B).toReal * (if s ∈ B then (1 : ℝ) else 0) =
        ((P.powersetCard b).filter (s ∈ ·)).card / (P.card.choose b : ℝ) := by
      simp only [uniformPowersetCard_apply]
      have hterm : ∀ B : Finset α,
          (if B ∈ P.powersetCard b then ((P.card.choose b : ℕ) : ℝ≥0∞)⁻¹ else 0).toReal *
            (if s ∈ B then (1 : ℝ) else 0) =
          if B ∈ (P.powersetCard b).filter (s ∈ ·) then ((P.card.choose b : ℝ))⁻¹ else 0 := by
        intro B
        by_cases h1 : B ∈ P.powersetCard b <;> by_cases h2 : s ∈ B <;>
          simp [h1, h2, ENNReal.toReal_inv]
      simp_rw [hterm]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hsplit]
    have hPpos : 1 ≤ P.card := Finset.card_pos.2 ⟨s, hop⟩
    have hch_pos : (0 : ℝ) < (P.card.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hb
    have hP_pos' : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hPpos
    rw [div_eq_div_iff (ne_of_gt hch_pos) (ne_of_gt hP_pos')]
    cases b with
    | zero =>
      have hfilt : (P.powersetCard 0).filter (s ∈ ·) = ∅ := by
        ext B; simp only [Finset.mem_filter, Finset.powersetCard_zero, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro rfl; exact Finset.notMem_empty s
      rw [hfilt]
      simp
    | succ k =>
      have hbij : ((P.powersetCard (k + 1)).filter (s ∈ ·)).card =
          ((P.erase s).powersetCard k).card := by
        refine Finset.card_bij (fun B _ ↦ B.erase s) ?_ ?_ ?_
        · intro B hB
          obtain ⟨hBmem, hsB⟩ := Finset.mem_filter.1 hB
          obtain ⟨hBP, hBcard⟩ := Finset.mem_powersetCard.1 hBmem
          exact Finset.mem_powersetCard.2
            ⟨Finset.erase_subset_erase s hBP,
              by rw [Finset.card_erase_of_mem hsB, hBcard]; omega⟩
        · intro B₁ hB₁ B₂ hB₂ heq
          have hs1 := (Finset.mem_filter.1 hB₁).2
          have hs2 := (Finset.mem_filter.1 hB₂).2
          rw [← Finset.insert_erase hs1, ← Finset.insert_erase hs2, heq]
        · intro C hC
          obtain ⟨hCP, hCcard⟩ := Finset.mem_powersetCard.1 hC
          have hs_nC : s ∉ C := fun h ↦ (Finset.mem_erase.1 (hCP h)).1 rfl
          refine ⟨insert s C, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2
            ⟨Finset.insert_subset hop (hCP.trans (Finset.erase_subset s P)),
              by rw [Finset.card_insert_of_notMem hs_nC, hCcard]⟩, Finset.mem_insert_self s C⟩,
            Finset.erase_insert hs_nC⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hop]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hPpos
      rw [hm, Nat.add_sub_cancel]
      have hnat : m.choose k * (m + 1) = (m + 1).choose (k + 1) * (k + 1) := by
        have h1 := Nat.add_one_mul_choose_eq m k
        linarith
      have hreal : ((m.choose k * (m + 1) : ℕ) : ℝ) =
          (((m + 1).choose (k + 1) * (k + 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      push_cast at hreal ⊢
      linarith

/-- Expected total number of events (entries + evictions) when running `bbgnPoolStep` on `ops`
starting from pool `P` and borrowed set `B`. -/
noncomputable def bbgnPoolEvents {α : Type*} [DecidableEq α] [Fintype α]
    (P B : Finset α) : List (PoolOp α) → ℝ
  | [] => 0
  | op :: rest =>
    ∑ x : Finset α × Option α × Bool,
      (bbgnPoolStep P B op x).toReal *
        ((if x.2.2 then (1 : ℝ) else 0) + bbgnPoolEvents (op.nextPool P) x.1 rest)

lemma bbgnPoolEvents_nil {α : Type*} [DecidableEq α] [Fintype α] (P B : Finset α) :
    bbgnPoolEvents P B [] = 0 := by rfl

lemma bbgnPoolEvents_cons {α : Type*} [DecidableEq α] [Fintype α] (P B : Finset α)
    (op : PoolOp α) (rest : List (PoolOp α)) :
    bbgnPoolEvents P B (op :: rest) =
      ∑ x : Finset α × Option α × Bool,
        (bbgnPoolStep P B op x).toReal *
          ((if x.2.2 then (1 : ℝ) else 0) + bbgnPoolEvents (op.nextPool P) x.1 rest) := by rfl

/-- Exact `0` expected events on an empty initial pool. -/
lemma bbgnPoolEvents_empty {α : Type*} [DecidableEq α] [Fintype α]
    (ops : List (PoolOp α)) (hval : ValidPoolOps (∅ : Finset α) ops) :
    bbgnPoolEvents (∅ : Finset α) (∅ : Finset α) ops = 0 := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | shrink s =>
      rw [validPoolOps_cons_shrink] at hval
      exact absurd hval.1 (Finset.notMem_empty s)
    | overflow =>
      rw [validPoolOps_cons_overflow] at hval
      rw [bbgnPoolEvents_cons, bbgnPoolStep_overflow_empty ∅ ∅ (by simp)]
      rw [Finset.sum_eq_single (∅, none, false)]
      · simp [PoolOp.nextPool, ih hval]
      · intro x _ hne; simp [PMF.pure_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h

private lemma harmonic_cast_nonneg (k : ℕ) : (0 : ℝ) ≤ (harmonic k : ℝ) := by
  exact_mod_cast (by
    rw [harmonic]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity : (0 : ℚ) ≤ harmonic k)

/-- Inductive harmonic bound on `bbgnPoolEvents` averaged over `B ~ uniformPowersetCard P b hb`. -/
private lemma bbgnPoolEvents_uniform_le {α : Type*} [DecidableEq α] [Fintype α] :
    ∀ (ops : List (PoolOp α)) (P : Finset α) (b : ℕ) (hb : b ≤ P.card),
      ValidPoolOps P ops →
      ∑ B : Finset α, (uniformPowersetCard P b hb B).toReal * bbgnPoolEvents P B ops ≤
        if P.card = 0 then 0
        else (ops.countP PoolOp.isOverflow : ℝ) +
          ((b + ops.countP PoolOp.isOverflow : ℕ) : ℝ) * (harmonic P.card : ℝ) := by
  intro ops
  induction ops with
  | nil =>
    intro P b hb _
    simp only [bbgnPoolEvents_nil, mul_zero, Finset.sum_const_zero, List.countP_nil]
    split_ifs
    · exact le_rfl
    · exact add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (harmonic_cast_nonneg P.card))
  | cons op rest ih =>
    intro P b hb hval
    have hop : op.ValidAt P := by
      cases op with
      | shrink s => exact ((validPoolOps_cons_shrink P s rest).1 hval).1
      | overflow => trivial
    have hval_rest : ValidPoolOps (op.nextPool P) rest := by
      cases op with
      | shrink s => exact ((validPoolOps_cons_shrink P s rest).1 hval).2
      | overflow => exact (validPoolOps_cons_overflow P rest).1 hval
    have hstep_decomp :
        ∑ B : Finset α, (uniformPowersetCard P b hb B).toReal *
            bbgnPoolEvents P B (op :: rest) =
        (∑ B : Finset α, (uniformPowersetCard P b hb B).toReal *
            ∑ x : Finset α × Option α × Bool,
              (bbgnPoolStep P B op x).toReal * (if x.2.2 then (1 : ℝ) else 0)) +
        ∑ B' : Finset α,
          (uniformPowersetCard (op.nextPool P) (op.nextCard P b) (op.nextCard_le hop) B').toReal *
            bbgnPoolEvents (op.nextPool P) B' rest := by
      have h1 : ∀ B : Finset α,
          bbgnPoolEvents P B (op :: rest) =
            (∑ x : Finset α × Option α × Bool,
              (bbgnPoolStep P B op x).toReal * (if x.2.2 then (1 : ℝ) else 0)) +
            ∑ B' : Finset α,
              ((bbgnPoolStep P B op).map Prod.fst B').toReal *
                bbgnPoolEvents (op.nextPool P) B' rest := by
        intro B
        rw [bbgnPoolEvents_cons]
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        congr 1
        exact (sum_map_mul (bbgnPoolStep P B op) Prod.fst
          (fun B' ↦ bbgnPoolEvents (op.nextPool P) B' rest)).symm
      simp_rw [h1, mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [← bbgnPoolStep_uniform_marginal P b hb op hop, sum_bind_mul]
    rw [hstep_decomp, bbgnPoolStep_expected_event P b hb op hop]
    have hih := ih (op.nextPool P) (op.nextCard P b) (op.nextCard_le hop) hval_rest
    refine (add_le_add le_rfl hih).trans ?_
    cases op with
    | overflow =>
      have hK : ((PoolOp.overflow :: rest).countP PoolOp.isOverflow) =
          1 + rest.countP PoolOp.isOverflow := by
        rw [List.countP_cons]; simp [PoolOp.isOverflow]; omega
      simp only [PoolOp.nextPool, PoolOp.nextCard]
      by_cases hP0 : P.card = 0
      · simp [hP0]
      · simp only [hP0, ↓reduceIte, hK]
        by_cases hlt : b < P.card
        · have hmin : min (b + 1) P.card = b + 1 := min_eq_left hlt
          simp only [hlt, ↓reduceIte, hmin]
          have hcast : ((b + 1 + rest.countP PoolOp.isOverflow : ℕ) : ℝ) =
              ((b + (1 + rest.countP PoolOp.isOverflow) : ℕ) : ℝ) := by
            congr 1; omega
          rw [hcast]
          push_cast
          linarith
        · simp only [hlt, ↓reduceIte]
          have hle : min (b + 1) P.card ≤ b + 1 := min_le_left _ _
          have hmono : ((min (b + 1) P.card + rest.countP PoolOp.isOverflow : ℕ) : ℝ) ≤
              ((b + (1 + rest.countP PoolOp.isOverflow) : ℕ) : ℝ) := by
            exact_mod_cast (by omega :
              min (b + 1) P.card + rest.countP PoolOp.isOverflow ≤
                b + (1 + rest.countP PoolOp.isOverflow))
          have hmul := mul_le_mul_of_nonneg_right hmono (harmonic_cast_nonneg P.card)
          push_cast at hmul ⊢
          linarith
    | shrink s =>
      have hPpos : 1 ≤ P.card := Finset.card_pos.2 ⟨s, hop⟩
      have hPne : P.card ≠ 0 := by omega
      have hK : ((PoolOp.shrink s :: rest).countP PoolOp.isOverflow) =
          rest.countP PoolOp.isOverflow := by
        simp [PoolOp.isOverflow]
      simp only [PoolOp.nextPool, PoolOp.nextCard, Finset.card_erase_of_mem hop, hPne, ↓reduceIte,
        hK]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hPpos
      have hcard_er : P.card - 1 = m := by omega
      rw [hcard_er, hm]
      have hH_succ : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + ((m + 1 : ℕ) : ℝ)⁻¹ := by
        rw [harmonic_succ]
        push_cast
        ring
      have hb_le : (b : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
          ((b + rest.countP PoolOp.isOverflow : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹ := by
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.le_add_right b (rest.countP PoolOp.isOverflow)
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte, add_zero]
        have hK_nn : (0 : ℝ) ≤ (rest.countP PoolOp.isOverflow : ℝ) := by positivity
        rw [hH_succ]
        simp only [harmonic_zero, Rat.cast_zero, zero_add]
        linarith
      · simp only [hm0, ↓reduceIte]
        have hmin_le : ((min b m + rest.countP PoolOp.isOverflow : ℕ) : ℝ) ≤
            ((b + rest.countP PoolOp.isOverflow : ℕ) : ℝ) := by
          exact_mod_cast (by have := min_le_left b m; omega :
            min b m + rest.countP PoolOp.isOverflow ≤ b + rest.countP PoolOp.isOverflow)
        have hmul := mul_le_mul_of_nonneg_right hmin_le (harmonic_cast_nonneg m)
        rw [hH_succ, mul_add]
        linarith

/-- **BBGN Uniform Pool Harmonic Bound**: starting from `B = ∅`, for any valid operation sequence
`ops` on initial pool `P` with `K = ops.countP PoolOp.isOverflow` overflows, the expected total
number of entries + evictions is `0` if `P = ∅`, and at most `(1 + H_{|P|}) * K` otherwise. -/
theorem bbgnPoolEvents_le {α : Type*} [DecidableEq α] [Fintype α]
    (P : Finset α) (ops : List (PoolOp α)) (hval : ValidPoolOps P ops) :
    bbgnPoolEvents P ∅ ops ≤
      if P.card = 0 then 0
      else (1 + (harmonic P.card : ℝ)) * (ops.countP PoolOp.isOverflow : ℝ) := by
  have h := bbgnPoolEvents_uniform_le ops P 0 (Nat.zero_le _) hval
  have hleft : ∑ B : Finset α,
      (uniformPowersetCard P 0 (Nat.zero_le _) B).toReal * bbgnPoolEvents P B ops =
      bbgnPoolEvents P ∅ ops := by
    rw [Finset.sum_eq_single (∅ : Finset α)]
    · simp [uniformPowersetCard_apply, Finset.powersetCard_zero]
    · intro B _ hBne
      simp [uniformPowersetCard_apply, Finset.powersetCard_zero, hBne]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hleft] at h
  refine h.trans (le_of_eq ?_)
  split_ifs
  · rfl
  · simp only [zero_add]
    ring

end UniformPoolInvariant

end Papers.arxiv_2510_20288
