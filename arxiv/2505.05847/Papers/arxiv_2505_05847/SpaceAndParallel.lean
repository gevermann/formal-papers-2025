module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Elena Schmitz, Jens Zentgraf, Sven
   Rahmann, "Smaller and More Flexible Cuckoo Filters", arXiv:2505.05847,
   https://arxiv.org/abs/2505.05847. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05847.Correctness
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space Overhead Analysis, Parallel Subfilters, Concentration, and Witnesses

This module formalizes the space-overhead comparisons, parallel subfilter architecture, Binomial
load-variation concentration bounds, and concrete non-vacuity witnesses for Schmitz, Zentgraf, and
Rahmann, *Smaller and More Flexible Cuckoo Filters* (`arXiv:2505.05847`, Abstract, Section 1,
Section 3.2, Section 4.4, Section 5.2, and Section 6).

## Main definitions

- `Papers.arxiv_2505_05847.overheadFactor`: memory overhead factor
  $C(k) = (1 / r) (1 + \mathrm{extra} / k)$ (`main.tex:136-137`, `main.tex:147`, `main.tex:438`).
- `Papers.arxiv_2505_05847.ParallelHashScheme`, `ParallelWindowedTable`: $F$-way parallel
  subfilter architecture (`main.tex:568-585`).
- `Papers.arxiv_2505_05847.subfilterLoad`: number of keys routed to subfilter `i` under a key
  assignment `Fin n → Fin F` (`main.tex:587-590`).

## Main results

- `Papers.arxiv_2505_05847.overheadFactor_eq_total_bits_div`,
  `overheadFactor_strictAnti_k`, `overheadFactor_strictAnti_load`: algebraic identity and
  monotonicity of filter space overhead (`main.tex:136-137`, `main.tex:233`, `main.tex:691`).
- `Papers.arxiv_2505_05847.windowed_vs_bucketed_crossover_102`: exact crossover theorem
  $1.06 (1 + 2/k) < 1.05 (1 + 3/k) \iff k \le 102$ (`main.tex:823-824`), plus concrete
  comparisons against standard Cuckoo and Bloom filters (`main.tex:102-108`, `main.tex:157-159`,
  `main.tex:443`).
- `Papers.arxiv_2505_05847.ParallelWindowedTable.insertWalk_no_false_negatives` and
  `ParallelWindowedTable.fpr_le`: zero false negatives and uneven-load FPR invariance across $F$
  independent subfilters (`main.tex:571-585`).
- `Papers.arxiv_2505_05847.binomial_subfilter_worked_example`, `subfilterLoad_overload_le`,
  `all_subfilters_overload_le`, `all_subfilters_overload_tendsto_zero`: Binomial load variation
  (`F = 10, n = 10^8, σ = 3000`) and exponentially decaying Hoeffding overload bound via
  `Cslib.Probability.PMF.pi_sum_ge_mean_add` (`main.tex:587-590`).
- `Papers.arxiv_2505_05847.witness_bucketed_non_pow2`,
  `witness_windowed_non_pow2_eviction`, `witness_parallel_windowed`: concrete unconditional
  non-degenerate witnesses exercising non-power-of-two tables and genuine eviction walks.
-/

namespace Papers.arxiv_2505_05847

open Cslib.Probability.PMF

public section

/-! ### Space Overhead Formula, Monotonicity, and Crossover Thresholds (§1, §3.2, §5.2, §6) -/

/-- Space overhead factor `C(k) = (1 / r) * (1 + extra / k)` for a fingerprint filter with load
`r`, target FPR `2^{-k}`, and `k + extra` bits per slot (`main.tex:136-137`, `main.tex:147`,
`main.tex:438`). -/
@[expose] noncomputable def overheadFactor (r : ℝ) (extra k : ℕ) : ℝ :=
  (1 / r) * (1 + (extra : ℝ) / (k : ℝ))

/-- Dividing total memory `s * (k + extra)` bits by optimal space `n * k` bits (with `n = r * s`)
equals `overheadFactor r extra k` (`main.tex:136-137`, `main.tex:195`, `main.tex:674`). -/
theorem overheadFactor_eq_total_bits_div {r s : ℝ} {extra k : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hk : 1 ≤ k) :
    (s * ((k : ℝ) + (extra : ℝ))) / ((r * s) * (k : ℝ)) = overheadFactor r extra k := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold overheadFactor
  field_simp [hr.ne', hs.ne', hk0]

/-- For fixed positive load `r` and `extra ≥ 1`, the space overhead factor strictly decreases as
`k` increases (i.e., for smaller FPRs `2^{-k}`) (`main.tex:233`, `main.tex:691`). -/
theorem overheadFactor_strictAnti_k {r : ℝ} {extra k₁ k₂ : ℕ}
    (hr : 0 < r) (hextra : 1 ≤ extra) (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) :
    overheadFactor r extra k₂ < overheadFactor r extra k₁ := by
  unfold overheadFactor
  have h1 : (0 : ℝ) < 1 / r := one_div_pos.mpr hr
  have he : (0 : ℝ) < extra := Nat.cast_pos.mpr (by omega)
  have hk1 : (0 : ℝ) < k₁ := Nat.cast_pos.mpr (by omega)
  have hk12 : (k₁ : ℝ) < k₂ := Nat.cast_lt.mpr hlt
  have hdiv : (extra : ℝ) / (k₂ : ℝ) < (extra : ℝ) / (k₁ : ℝ) :=
    div_lt_div_of_pos_left he hk1 hk12
  exact mul_lt_mul_of_pos_left (by linarith) h1

/-- At fixed `k ≥ 1` and `extra`, higher load `r₁ < r₂` yields strictly smaller overhead
(`main.tex:194-198`, `main.tex:692-695`). -/
theorem overheadFactor_strictAnti_load {r₁ r₂ : ℝ} {extra k : ℕ}
    (hr₁ : 0 < r₁) (hlt : r₁ < r₂) (hk : 1 ≤ k) :
    overheadFactor r₂ extra k < overheadFactor r₁ extra k := by
  unfold overheadFactor
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hfac : (0 : ℝ) < 1 + (extra : ℝ) / (k : ℝ) := by positivity
  have hinv : 1 / r₂ < 1 / r₁ := one_div_lt_one_div_of_lt hr₁ hlt
  exact mul_lt_mul_of_pos_right hinv hfac

/-- General crossover criterion between a `2`-extra-bit filter at load `r₁` and a `3`-extra-bit
filter at higher load `r₂ > r₁`: `(1/r₁)(1 + 2/k) < (1/r₂)(1 + 3/k)` iff
`k * (r₂ - r₁) < 3 * r₁ - 2 * r₂` (`main.tex:443`, `main.tex:694`, `main.tex:824`). -/
theorem overheadFactor_two_lt_three_iff {r₁ r₂ : ℝ} {k : ℕ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hk : 1 ≤ k) :
    overheadFactor r₁ 2 k < overheadFactor r₂ 3 k ↔
      (k : ℝ) * (r₂ - r₁) < 3 * r₁ - 2 * r₂ := by
  unfold overheadFactor
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hden : (0 : ℝ) < r₁ * r₂ * (k : ℝ) := by positivity
  have h1 : (1 / r₁) * (1 + (2 : ℝ) / (k : ℝ)) = (r₂ * ((k : ℝ) + 2)) / (r₁ * r₂ * (k : ℝ)) := by
    field_simp [hr₁.ne', hr₂.ne', hkpos.ne']
  have h2 : (1 / r₂) * (1 + (3 : ℝ) / (k : ℝ)) = (r₁ * ((k : ℝ) + 3)) / (r₁ * r₂ * (k : ℝ)) := by
    field_simp [hr₁.ne', hr₂.ne', hkpos.ne']
  push_cast
  rw [h1, h2, div_lt_div_iff_of_pos_right hden]
  constructor <;> intro h <;> linarith

/-- Exact improvement range (`main.tex:823-824`): switching from $(2, 4)$ bucketed Cuckoo filters
with overhead `1.05 * (1 + 3 / k)` to $(2, 2)$ windowed Cuckoo filters with overhead
`1.06 * (1 + 2 / k)` strictly reduces space for all positive integers `k` if and only if
`k ≤ 102`. -/
theorem windowed_vs_bucketed_crossover_102 {k : ℕ} (hk : 1 ≤ k) :
    (1.06 : ℝ) * (1 + 2 / (k : ℝ)) < (1.05 : ℝ) * (1 + 3 / (k : ℝ)) ↔ k ≤ 102 := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hiff :
      (1.06 : ℝ) * (1 + 2 / (k : ℝ)) < (1.05 : ℝ) * (1 + 3 / (k : ℝ)) ↔ (k : ℝ) < 103 := by
    rw [show (1.06 : ℝ) * (1 + 2 / (k : ℝ)) = (1.06 * (k : ℝ) + 2.12) / (k : ℝ) by
      field_simp [hkpos.ne']; ring]
    rw [show (1.05 : ℝ) * (1 + 3 / (k : ℝ)) = (1.05 * (k : ℝ) + 3.15) / (k : ℝ) by
      field_simp [hkpos.ne']; ring]
    rw [div_lt_div_iff_of_pos_right hkpos]
    constructor <;> intro h <;> linarith
  rw [hiff]
  constructor
  · intro h
    have hnat : k < 103 := by exact_mod_cast h
    omega
  · intro h
    have hnat : k < 103 := by omega
    exact_mod_cast hnat

/-- Exact concrete overhead evaluations from the Abstract, Table 1, Section 3.2, and Section 6
(`main.tex:102-108`, `main.tex:157-159`, `main.tex:176`, `main.tex:443`):
- at `k = 10`: standard Cuckoo `1.365`, windowed `(2,2)` `1.272`, worst-case power-of-2 `2.73`,
  both beating Bloom filter `1 / ln 2 ∈ (1.442, 1.443)`;
- at `k = 8` (Table 1): improved Cuckoo `1.32125`, worst-case standard Cuckoo `2.8875`. -/
theorem overhead_concrete_values :
    (1.05 : ℝ) * (1 + 3 / 10) = 1.365 ∧
      (1.06 : ℝ) * (1 + 2 / 10) = 1.272 ∧
      (2.1 : ℝ) * (1 + 3 / 10) = 2.73 ∧
      (1.057 : ℝ) * (1 + 2 / 8) = 1.32125 ∧
      2 * (1.050 : ℝ) * (1 + 3 / 8) = 2.8875 ∧
      (1.442 : ℝ) < 1 / Real.log 2 ∧
      1 / Real.log 2 < (1.443 : ℝ) ∧
      (1.272 : ℝ) < 1 / Real.log 2 ∧
      (1.365 : ℝ) < 1 / Real.log 2 := by
  have hlog_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog_pos : 0 < Real.log 2 := by linarith
  have hbloom_lo : (1.442 : ℝ) < 1 / Real.log 2 := by
    rw [lt_div_iff₀ hlog_pos]
    linarith
  have hbloom_hi : 1 / Real.log 2 < (1.443 : ℝ) := by
    rw [div_lt_iff₀ hlog_pos]
    linarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hbloom_lo, hbloom_hi, by linarith, by linarith⟩

/-- Comparison between $(2, 2)$ buckets and $(2, 4)$ windows at 98% of their Walzer load
thresholds (`main.tex:273-274`, `main.tex:609`, `main.tex:694`): for all `k ≥ 8`, $(2, 4)$ windows
have strictly lower overhead than $(2, 2)$ buckets. -/
theorem windows4_beats_buckets2_for_k_ge_8 {k : ℕ} (hk : 8 ≤ k) :
    overheadFactor (0.98 * 0.9989515932) 3 k < overheadFactor (0.98 * 0.8970118682) 2 k := by
  have hr1 : (0 : ℝ) < 0.98 * 0.8970118682 := by norm_num
  have hr2 : (0 : ℝ) < 0.98 * 0.9989515932 := by norm_num
  have hk1 : 1 ≤ k := by omega
  have hkr : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  unfold overheadFactor
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hden : (0 : ℝ) < (0.98 * 0.8970118682) * (0.98 * 0.9989515932) * (k : ℝ) := by positivity
  push_cast
  rw [show (1 / (0.98 * 0.9989515932 : ℝ)) * (1 + (3 : ℝ) / (k : ℝ)) =
      ((0.98 * 0.8970118682 : ℝ) * ((k : ℝ) + 3)) /
        ((0.98 * 0.8970118682 : ℝ) * (0.98 * 0.9989515932 : ℝ) * (k : ℝ)) by
      field_simp [hr1.ne', hr2.ne', hkpos.ne']]
  rw [show (1 / (0.98 * 0.8970118682 : ℝ)) * (1 + (2 : ℝ) / (k : ℝ)) =
      ((0.98 * 0.9989515932 : ℝ) * ((k : ℝ) + 2)) /
        ((0.98 * 0.8970118682 : ℝ) * (0.98 * 0.9989515932 : ℝ) * (k : ℝ)) by
      field_simp [hr1.ne', hr2.ne', hkpos.ne']]
  rw [div_lt_div_iff_of_pos_right hden]
  linarith

/-! ### Parallelization via `F` Independent Subfilters (§4.4) -/

/-- Ceiling division `⌈W / F⌉` giving the number of windows per subfilter (`main.tex:572`). -/
@[expose] def subfilterWindowCount (W F : ℕ) : ℕ := (W + F - 1) / F

/-- Total window count across `F` subfilters satisfies `W ≤ F * ⌈W / F⌉ < W + F`
(`main.tex:572`). -/
theorem subfilterWindowCount_bounds {W F : ℕ} (hF : 1 ≤ F) :
    W ≤ F * subfilterWindowCount W F ∧ F * subfilterWindowCount W F < W + F := by
  unfold subfilterWindowCount
  have hdm := Nat.div_add_mod (W + F - 1) F
  have hmod : (W + F - 1) % F < F := Nat.mod_lt _ (by omega)
  omega

/-- Hash configuration for `F` independent parallel windowed subfilters (`main.tex:571-575`). -/
@[ext] structure ParallelHashScheme (U : Type*) (F W_sub : ℕ) (Fp : Type*) where
  /-- Subfilter selection hash `f_sub : U → [F]`. -/
  sub : U → Fin F
  /-- Per-subfilter windowed hash scheme. -/
  inner : Fin F → WindowedHashScheme U W_sub Fp

/-- Parallel Cuckoo filter partitioned into `F` independent windowed subfilters
(`main.tex:571-585`). -/
@[ext] structure ParallelWindowedTable (F W_sub l : ℕ) (Fp : Type*) where
  /-- Independent subfilters indexed by `Fin F`. -/
  subfilters : Fin F → WindowedTable W_sub l Fp

namespace ParallelWindowedTable

/-- Empty parallel windowed Cuckoo filter. -/
def empty (F W_sub l : ℕ) (Fp : Type*) : ParallelWindowedTable F W_sub l Fp :=
  ⟨fun _ ↦ WindowedTable.empty W_sub l Fp⟩

/-- Placement validity holds across every subfilter. -/
def ValidPlacement {F W_sub l : ℕ} {Fp : Type*} (T : ParallelWindowedTable F W_sub l Fp) : Prop :=
  ∀ i : Fin F, (T.subfilters i).ValidPlacement

/-- Query key `x` by routing to subfilter `h.sub x` (`main.tex:574-575`, `main.tex:584`). -/
def query {U Fp : Type*} {F W_sub l : ℕ} [DecidableEq Fp]
    (T : ParallelWindowedTable F W_sub l Fp) (h : ParallelHashScheme U F W_sub Fp) (x : U) : Bool :=
  (T.subfilters (h.sub x)).query (h.inner (h.sub x)) x

/-- Total occupied slots summed across all `F` independent subfilters. -/
def totalOccupiedCount {F W_sub l : ℕ} {Fp : Type*} (T : ParallelWindowedTable F W_sub l Fp) : ℕ :=
  ∑ i : Fin F, (T.subfilters i).occupiedCount

/-- Insert key `x` solely into subfilter `h.sub x`, leaving all other subfilters unmodified
(`main.tex:574-582`). -/
def insertWalk {U Fp : Type*} {F W_sub l : ℕ}
    (T : ParallelWindowedTable F W_sub l Fp) (h : ParallelHashScheme U F W_sub Fp)
    (pick : ℕ → Bool × Fin l) (maxSteps : ℕ) (x : U) :
    Option (ParallelWindowedTable F W_sub l Fp) :=
  match (T.subfilters (h.sub x)).insertWalk (h.inner (h.sub x)) pick maxSteps x with
  | none => none
  | some sub' => some ⟨fun i ↦ if i = h.sub x then sub' else T.subfilters i⟩

/-- Empty parallel filter satisfies `ValidPlacement`. -/
theorem validPlacement_empty (F W_sub l : ℕ) (Fp : Type*) :
    (empty F W_sub l Fp).ValidPlacement :=
  fun _ ↦ WindowedTable.validPlacement_empty W_sub l Fp

/-- Zero false negatives for parallel subfilter insertion: inserting `x` updates only subfilter
`h.sub x`, preserves `ValidPlacement` on all subfilters, makes `x` query `true`, preserves all
previously positive queries across all subfilters, and increments `totalOccupiedCount` by `1`
(`main.tex:571-585`). -/
theorem insertWalk_no_false_negatives {U Fp : Type*} {F W_sub l : ℕ} [DecidableEq Fp]
    {T T' : ParallelWindowedTable F W_sub l Fp} {h : ParallelHashScheme U F W_sub Fp}
    {pick : ℕ → Bool × Fin l} {maxSteps : ℕ} {x : U}
    (hvp : T.ValidPlacement)
    (hins : T.insertWalk h pick maxSteps x = some T') :
    T'.ValidPlacement ∧
      T'.query h x = true ∧
      (∀ y, T.query h y = true → T'.query h y = true) ∧
      T'.totalOccupiedCount = T.totalOccupiedCount + 1 := by
  unfold insertWalk at hins
  cases hstep : (T.subfilters (h.sub x)).insertWalk (h.inner (h.sub x)) pick maxSteps x with
  | none => simp [hstep] at hins
  | some sub' =>
    simp only [hstep, Option.some.injEq] at hins
    subst hins
    have ⟨hvp', hx', hpres, hcnt⟩ :=
      WindowedTable.insertWalk_no_false_negatives (hvp (h.sub x)) hstep
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = h.sub x
      · subst hi; simpa using hvp'
      · simpa [hi] using hvp i
    · simp [query, hx']
    · intro y hy
      by_cases hy_sub : h.sub y = h.sub x
      · unfold query at hy ⊢
        simp only [hy_sub, ↓reduceIte]
        rw [hy_sub] at hy
        exact hpres y hy
      · unfold query at hy ⊢
        simp only [hy_sub, ↓reduceIte]
        exact hy
    · unfold totalOccupiedCount
      have hsum :
          ∑ i : Fin F, (if i = h.sub x then sub' else T.subfilters i).occupiedCount =
          ∑ i : Fin F, ((T.subfilters i).occupiedCount + if i = h.sub x then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i = h.sub x
        · subst hi; simp [hcnt]
        · simp [hi]
      rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp

/-- Parallel uneven-load FPR invariance (`main.tex:571-586`): averaging over uniform subfilter
choice `s : Fin F`, first window `w₁ : Fin W_sub`, and fingerprint `f : Fp`, the parallel FPR is
bounded by `totalOccupiedCount / (F * W_sub * |Fp|)` regardless of how unevenly keys are
distributed across the `F` subfilters. -/
theorem fpr_le {F W_sub l : ℕ} {Fp : Type*} [Fintype Fp] [Nonempty Fp] [DecidableEq Fp]
    [NeZero F] [NeZero W_sub]
    (T : ParallelWindowedTable F W_sub l Fp) (offset : Fin F → Fp → ℕ) :
    ((uniformOfFintype (Fin F × Fin W_sub × Fp)).toOuterMeasure
      { q | (T.subfilters q.1).queryRaw q.2.1
          (addMod q.2.1 (offset q.1 q.2.2)) q.2.2 = true }).toReal
      ≤ (T.totalOccupiedCount : ℝ) / ((F : ℝ) * (W_sub : ℝ) * (Fintype.card Fp : ℝ)) := by
  classical
  have : Nonempty (Fin F) := ⟨⟨0, NeZero.pos F⟩⟩
  have : Nonempty (Fin W_sub) := ⟨⟨0, NeZero.pos W_sub⟩⟩
  rw [toOuterMeasure_uniformOfFintype_toReal]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hF : (0 : ℝ) < F := Nat.cast_pos.mpr (NeZero.pos F)
  have hW : (0 : ℝ) < W_sub := Nat.cast_pos.mpr (NeZero.pos W_sub)
  have hFp : (0 : ℝ) < Fintype.card Fp := Nat.cast_pos.mpr Fintype.card_pos
  have hpart :
      (Finset.univ.filter fun q : Fin F × Fin W_sub × Fp ↦
        (T.subfilters q.1).queryRaw q.2.1 (addMod q.2.1 (offset q.1 q.2.2)) q.2.2 = true).card =
      ∑ i : Fin F, (Finset.univ.filter fun p : Fin W_sub × Fp ↦
        (T.subfilters i).queryRaw p.1 (addMod p.1 (offset i p.2)) p.2 = true).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun q _ ↦ ⟨q.1, q.2⟩) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      exact hq
    · intro q₁ _ q₂ _ heq
      rcases q₁ with ⟨i₁, p₁⟩
      rcases q₂ with ⟨i₂, p₂⟩
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      exact Prod.ext heq.1 heq.2
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
      refine ⟨(s.1, s.2), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hs
  have hper_sub : ∀ i : Fin F,
      ((Finset.univ.filter fun p : Fin W_sub × Fp ↦
        (T.subfilters i).queryRaw p.1 (addMod p.1 (offset i p.2)) p.2 = true).card : ℝ) ≤
        ((T.subfilters i).occupiedCount : ℝ) := by
    intro i
    have hfpr := windowedTable_fpr_le (T.subfilters i) (offset i)
    rw [toOuterMeasure_uniformOfFintype_toReal] at hfpr
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Set.mem_ofPred_eq] at hfpr
    have hden : (0 : ℝ) < (W_sub : ℝ) * (Fintype.card Fp : ℝ) := by positivity
    exact (div_le_div_iff_of_pos_right hden).mp hfpr
  have hsum_le :
      ((Finset.univ.filter fun q : Fin F × Fin W_sub × Fp ↦
        q ∈ { q | (T.subfilters q.1).queryRaw q.2.1 (addMod q.2.1 (offset q.1 q.2.2)) q.2.2 =
          true }).card : ℝ) ≤ (T.totalOccupiedCount : ℝ) := by
    simp only [Set.mem_ofPred_eq, hpart, totalOccupiedCount, Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ ↦ hper_sub i
  have hden_all : (0 : ℝ) < (F : ℝ) * ((W_sub : ℝ) * (Fintype.card Fp : ℝ)) := by positivity
  calc ((Finset.univ.filter fun q : Fin F × Fin W_sub × Fp ↦
          q ∈ { q | (T.subfilters q.1).queryRaw q.2.1 (addMod q.2.1 (offset q.1 q.2.2)) q.2.2 =
            true }).card : ℝ) / ((F : ℝ) * ((W_sub : ℝ) * (Fintype.card Fp : ℝ)))
      ≤ (T.totalOccupiedCount : ℝ) / ((F : ℝ) * ((W_sub : ℝ) * (Fintype.card Fp : ℝ))) :=
        div_le_div_of_nonneg_right hsum_le hden_all.le
    _ = (T.totalOccupiedCount : ℝ) / ((F : ℝ) * (W_sub : ℝ) * (Fintype.card Fp : ℝ)) := by ring

end ParallelWindowedTable

/-! ### Binomial Subfilter Load Variation and Hoeffding Concentration (§4.4) -/

/-- Number of keys among `Fin n` routed to subfilter `i : Fin F` under assignment `assign`. -/
@[expose] def subfilterLoad {n F : ℕ} (i : Fin F) (assign : Fin n → Fin F) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ assign j = i).card

/-- Verification of the Binomial load-variation worked example (`main.tex:589`): for `F = 10`
subfilters and `n = 10^8` keys (`p = 1/10`), the expected keys per subfilter is `10^7`, the
standard deviation is `√(np(1 - p)) = 3000`, and a `6%` slot slack gives `600,000 = 200 σ`
additional slots per subfilter. -/
theorem binomial_subfilter_worked_example :
    let n : ℝ := 10 ^ 8
    let p : ℝ := 1 / 10
    n * p = 10 ^ 7 ∧
      Real.sqrt (n * p * (1 - p)) = 3000 ∧
      0.06 * (n * p) = 600000 ∧
      (600000 : ℝ) = 200 * Real.sqrt (n * p * (1 - p)) := by
  have hsqrt : Real.sqrt ((10 ^ 8 : ℝ) * (1 / 10) * (1 - 1 / 10)) = 3000 := by
    have hval : (10 ^ 8 : ℝ) * (1 / 10) * (1 - 1 / 10) = 3000 ^ 2 := by norm_num
    rw [hval, Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num, hsqrt, by norm_num, by linarith⟩

/-- Exponential upper-tail bound for a single subfilter's load under independent uniform routing
(`main.tex:587-590`), proved via `Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul`: for any
relative slack `δ ≥ 0`, the probability that subfilter `i` receives at least `(1 + δ) * (n / F)`
keys is at most `exp (-2 * δ² * n / F²)`. -/
theorem subfilterLoad_overload_le {n F : ℕ} [NeZero F] (i : Fin F) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((pi fun _ : Fin n ↦ uniformOfFintype (Fin F)).toOuterMeasure
      { assign | (1 + δ) * ((n : ℝ) / (F : ℝ)) ≤ (subfilterLoad i assign : ℝ) }).toReal ≤
      Real.exp (-2 * δ ^ 2 * (n : ℝ) / (F : ℝ) ^ 2) := by
  have : Nonempty (Fin F) := ⟨⟨0, NeZero.pos F⟩⟩
  have hFpos : (0 : ℝ) < (F : ℝ) := Nat.cast_pos.mpr (NeZero.pos F)
  let score : Fin n → Fin F → ℝ := fun _ a ↦ if a = i then 1 else 0
  have hscore : ∀ (j : Fin n) (a : Fin F),
      a ∈ (uniformOfFintype (Fin F)).support → score j a ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ a _
    dsimp only [score]
    split_ifs <;> simp
  have hγ : 0 ≤ δ / (F : ℝ) := div_nonneg hδ hFpos.le
  have hhoeff := pi_sum_ge_mean_add_card_mul (p := fun _ : Fin n ↦ uniformOfFintype (Fin F))
    score hscore hγ
  have hmean :
      (∑ j : Fin n, ∑ a : Fin F, ((uniformOfFintype (Fin F)) a).toReal * score j a) +
        (Fintype.card (Fin n) : ℝ) * (δ / (F : ℝ)) =
      (1 + δ) * ((n : ℝ) / (F : ℝ)) := by
    have hinner : ∀ j : Fin n,
        ∑ a : Fin F, ((uniformOfFintype (Fin F)) a).toReal * score j a = 1 / (F : ℝ) := by
      intro j
      dsimp only [score]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        one_div]
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hFpos.ne']
  have hsum_eq : ∀ assign : Fin n → Fin F,
      ∑ j : Fin n, score j (assign j) = (subfilterLoad i assign : ℝ) := by
    intro assign
    dsimp only [score, subfilterLoad]
    rw [Finset.sum_boole]
  have hexp :
      -2 * (Fintype.card (Fin n) : ℝ) * (δ / (F : ℝ)) ^ 2 =
        -2 * δ ^ 2 * (n : ℝ) / (F : ℝ) ^ 2 := by
    simp only [Fintype.card_fin]
    field_simp [hFpos.ne']
  have hevent :
      { assign : Fin n → Fin F | (1 + δ) * ((n : ℝ) / (F : ℝ)) ≤ (subfilterLoad i assign : ℝ) } =
      { outcome : Fin n → Fin F |
        (∑ j : Fin n, ∑ a : Fin F, ((uniformOfFintype (Fin F)) a).toReal * score j a) +
          (Fintype.card (Fin n) : ℝ) * (δ / (F : ℝ)) ≤ ∑ j : Fin n, score j (outcome j) } := by
    ext assign
    simp only [Set.mem_ofPred_eq, hmean, hsum_eq]
  rw [hevent, ← hexp]
  exact hhoeff

/-- Union bound across all `F` independent subfilters (`main.tex:587-590`): the probability that
ANY subfilter receives at least `(1 + δ) * (n / F)` keys is at most
`F * exp (-2 * δ² * n / F²)`. -/
theorem all_subfilters_overload_le {n F : ℕ} [NeZero F] {δ : ℝ} (hδ : 0 ≤ δ) :
    ((pi fun _ : Fin n ↦ uniformOfFintype (Fin F)).toOuterMeasure
      { assign | ∃ i : Fin F, (1 + δ) * ((n : ℝ) / (F : ℝ)) ≤ (subfilterLoad i assign : ℝ) }).toReal
      ≤ (F : ℝ) * Real.exp (-2 * δ ^ 2 * (n : ℝ) / (F : ℝ) ^ 2) := by
  have : Nonempty (Fin F) := ⟨⟨0, NeZero.pos F⟩⟩
  let μ := (pi fun _ : Fin n ↦ uniformOfFintype (Fin F)).toOuterMeasure
  let E : Fin F → Set (Fin n → Fin F) := fun i ↦
    { assign | (1 + δ) * ((n : ℝ) / (F : ℝ)) ≤ (subfilterLoad i assign : ℝ) }
  have hunion :
      { assign : Fin n → Fin F |
        ∃ i : Fin F, (1 + δ) * ((n : ℝ) / (F : ℝ)) ≤ (subfilterLoad i assign : ℝ) } =
      ⋃ i : Fin F, E i := by
    ext assign
    simp [E]
  have hle_enn : μ (⋃ i : Fin F, E i) ≤ ∑ i : Fin F, μ (E i) :=
    MeasureTheory.measure_iUnion_fintype_le μ E
  have hfin : ∀ i : Fin F, μ (E i) ≠ ⊤ := by
    intro i
    have hle1 : μ (E i) ≤ 1 := by
      calc μ (E i) ≤ μ Set.univ := μ.mono (Set.subset_univ _)
        _ = 1 := by
            simp only [μ, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  have hfin_sum : (∑ i : Fin F, μ (E i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ hfin i
  have htoReal : (μ (⋃ i : Fin F, E i)).toReal ≤ ∑ i : Fin F, (μ (E i)).toReal := by
    rw [← ENNReal.toReal_sum (fun i _ ↦ hfin i)]
    exact ENNReal.toReal_mono hfin_sum hle_enn
  calc ((pi fun _ : Fin n ↦ uniformOfFintype (Fin F)).toOuterMeasure
        { assign | ∃ i : Fin F,
          (1 + δ) * ((n : ℝ) / (F : ℝ)) ≤ (subfilterLoad i assign : ℝ) }).toReal
      = (μ (⋃ i : Fin F, E i)).toReal := by rw [hunion]
    _ ≤ ∑ i : Fin F, (μ (E i)).toReal := htoReal
    _ ≤ ∑ _i : Fin F, Real.exp (-2 * δ ^ 2 * (n : ℝ) / (F : ℝ) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ subfilterLoad_overload_le i hδ
    _ = (F : ℝ) * Real.exp (-2 * δ ^ 2 * (n : ℝ) / (F : ℝ) ^ 2) := by
        simp

/-- Asymptotic vanishing of parallelization overload (`main.tex:588-590`): for any fixed number of
subfilters `F ≥ 1` and any positive relative slack `δ > 0`, the upper bound
`F * exp (-2 * δ² * n / F²)` on the probability of any subfilter exceeding `(1 + δ) n / F` keys
converges to `0` as `n → ∞`. -/
theorem all_subfilters_overload_tendsto_zero {F : ℕ} (hF : 1 ≤ F) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (F : ℝ) * Real.exp (-2 * δ ^ 2 * (n : ℝ) / (F : ℝ) ^ 2))
      Filter.atTop (nhds 0) := by
  have hFpos : (0 : ℝ) < (F : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_neg : -(2 * δ ^ 2 / (F : ℝ) ^ 2) < 0 := by
    have hpos : 0 < 2 * δ ^ 2 / (F : ℝ) ^ 2 := by positivity
    linarith
  have hlin : Filter.Tendsto (fun n : ℕ ↦ -(2 * δ ^ 2 / (F : ℝ) ^ 2) * (n : ℝ))
      Filter.atTop Filter.atBot :=
    (Filter.Tendsto.const_mul_atTop_of_neg hc_neg tendsto_natCast_atTop_atTop)
  have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(2 * δ ^ 2 / (F : ℝ) ^ 2) * (n : ℝ)))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hmul : Filter.Tendsto
      (fun n : ℕ ↦ (F : ℝ) * Real.exp (-(2 * δ ^ 2 / (F : ℝ) ^ 2) * (n : ℝ)))
      Filter.atTop (nhds ((F : ℝ) * 0)) :=
    hexp.const_mul (F : ℝ)
  simp only [mul_zero] at hmul
  refine hmul.congr fun n ↦ ?_
  congr 2
  ring

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Concrete non-power-of-two (`B = 5`, `l = 2`, `F = Fin 32`) asymmetric bucketed Cuckoo filter
witness exercising a genuine Cuckoo eviction walk (both candidate buckets of key `4` are full
prior to insertion) and verifying distinct candidate buckets, zero false negatives, and exact
`occupiedCount`. -/
theorem witness_bucketed_non_pow2 :
    ∃ (h : BucketedHashScheme ℕ 5 (Fin 32)) (T₀ T₁ : BucketedTable 5 2 (Fin 32)),
      (¬ ∃ β : ℕ, 5 = 2 ^ β) ∧
      h.bucket₂ 4 ≠ h.bucket₁ 4 ∧
      T₀.findEmptyInBucket (h.bucket₁ 4) = none ∧
      T₀.findEmptyInBucket (h.bucket₂ 4) = none ∧
      T₀.insertWalk h (fun _ ↦ 0) false 2 4 = some T₁ ∧
      T₁.query h 4 = true ∧
      (∀ x ∈ ([0, 1, 2, 3] : List ℕ), T₁.query h x = true) ∧
      T₁.occupiedCount = 5 := by
  let h : BucketedHashScheme ℕ 5 (Fin 32) :=
    { fp := fun x ↦ ⟨(x + 1) % 32, Nat.mod_lt _ (by decide)⟩
      bucket₁ := fun x ↦
        match x with
        | 0 => 0
        | 1 => 0
        | 2 => 1
        | 3 => 1
        | _ => 0
      offset := fun f ↦
        match f.val with
        | 5 => 1
        | _ => 2
      offset_pos := fun f ↦ by
        rcases eq_or_ne f.val 5 with hf | hf <;> simp [hf]
      offset_lt := fun f ↦ by
        rcases eq_or_ne f.val 5 with hf | hf <;> simp [hf] }
  have hnotpow : ¬ ∃ β : ℕ, 5 = 2 ^ β := by
    rintro ⟨β, hβ⟩
    match β with
    | 0 | 1 | 2 => norm_num at hβ
    | β + 3 =>
      have hge : 8 ≤ 2 ^ (β + 3) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (β + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  let e0 : BucketEntry (Fin 32) := ⟨false, h.fp 0⟩
  let e1 : BucketEntry (Fin 32) := ⟨false, h.fp 1⟩
  let e2 : BucketEntry (Fin 32) := ⟨false, h.fp 2⟩
  let e3 : BucketEntry (Fin 32) := ⟨false, h.fp 3⟩
  let T₀ : BucketedTable 5 2 (Fin 32) :=
    (((BucketedTable.empty 5 2 (Fin 32)).setSlot 0 0 (some e0)).setSlot 0 1 (some e1)).setSlot
      1 0 (some e2) |>.setSlot 1 1 (some e3)
  have hcnt₀ : T₀.occupiedCount = 4 := by
    have h1 := (BucketedTable.empty 5 2 (Fin 32)).occupiedCount_setSlot_of_none
      (b := 0) (j := 0) (by simp) e0
    have h2 :=
      ((BucketedTable.empty 5 2 (Fin 32)).setSlot 0 0 (some e0)).occupiedCount_setSlot_of_none
      (b := 0) (j := 1) (by rw [BucketedTable.setSlot_of_ne _ (Or.inr (by decide))]; simp) e1
    have h3 := (((BucketedTable.empty 5 2 (Fin 32)).setSlot 0 0 (some e0)).setSlot 0 1
      (some e1)).occupiedCount_setSlot_of_none
      (b := 1) (j := 0)
      (by rw [BucketedTable.setSlot_of_ne _ (Or.inl (by decide)),
        BucketedTable.setSlot_of_ne _ (Or.inl (by decide))]; simp) e2
    have h4 := ((((BucketedTable.empty 5 2 (Fin 32)).setSlot 0 0 (some e0)).setSlot 0 1
      (some e1)).setSlot 1 0 (some e2)).occupiedCount_setSlot_of_none
      (b := 1) (j := 1)
      (by rw [BucketedTable.setSlot_of_ne _ (Or.inr (by decide)),
        BucketedTable.setSlot_of_ne _ (Or.inl (by decide)),
        BucketedTable.setSlot_of_ne _ (Or.inl (by decide))]; simp) e3
    simpa [T₀, BucketedTable.occupiedCount_empty] using
      h4.trans (by rw [h3, h2, h1, BucketedTable.occupiedCount_empty])
  have hslot00 : T₀.slots 0 0 = some e0 := by
    simp only [T₀]
    rw [BucketedTable.setSlot_of_ne _ (Or.inl (by decide)),
      BucketedTable.setSlot_of_ne _ (Or.inl (by decide)),
      BucketedTable.setSlot_of_ne _ (Or.inr (by decide)), BucketedTable.setSlot_same]
  have hslot01 : T₀.slots 0 1 = some e1 := by
    simp only [T₀]
    rw [BucketedTable.setSlot_of_ne _ (Or.inl (by decide)),
      BucketedTable.setSlot_of_ne _ (Or.inl (by decide)), BucketedTable.setSlot_same]
  have hslot10 : T₀.slots 1 0 = some e2 := by
    simp only [T₀]
    rw [BucketedTable.setSlot_of_ne _ (Or.inr (by decide)), BucketedTable.setSlot_same]
  have hslot11 : T₀.slots 1 1 = some e3 := by
    simp only [T₀, BucketedTable.setSlot_same]
  have hslot20 : T₀.slots 2 0 = none := by
    simp only [T₀]
    rw [BucketedTable.setSlot_of_ne _ (Or.inl (by decide)),
      BucketedTable.setSlot_of_ne _ (Or.inl (by decide)),
      BucketedTable.setSlot_of_ne _ (Or.inl (by decide)),
      BucketedTable.setSlot_of_ne _ (Or.inl (by decide)), BucketedTable.empty_slots]
  have hb1_4 : h.bucket₁ 4 = 0 := rfl
  have hb2_4 : h.bucket₂ 4 = 1 := by
    rw [BucketedHashScheme.bucket₂_eq]
    apply Fin.ext
    simp [h]
  have hfull1 : T₀.findEmptyInBucket (h.bucket₁ 4) = none := by
    rw [hb1_4, BucketedTable.findEmptyInBucket_eq_none_iff]
    intro j
    fin_cases j
    · simp [hslot00]
    · simp [hslot01]
  have hfull2 : T₀.findEmptyInBucket (h.bucket₂ 4) = none := by
    rw [hb2_4, BucketedTable.findEmptyInBucket_eq_none_iff]
    intro j
    fin_cases j
    · simp [hslot10]
    · simp [hslot11]
  have halt0 : h.altBucket 0 e0 = 2 := by
    rw [BucketedHashScheme.altBucket_eq]
    apply Fin.ext
    simp [h, e0]
  let Tmid := T₀.setSlot 0 0 (some ⟨false, h.fp 4⟩)
  have hmid20 : Tmid.slots 2 0 = none := by
    simp only [Tmid]
    rw [T₀.setSlot_of_ne (Or.inl (by decide))]
    exact hslot20
  cases hfind2 : Tmid.findEmptyInBucket 2 with
  | none =>
    exfalso
    exact (Tmid.findEmptyInBucket_eq_none_iff 2).mp hfind2 0 hmid20
  | some j2 =>
    let T₁ := Tmid.setSlot 2 j2 (some (BucketedHashScheme.flipEntry e0))
    have hins : T₀.insertWalk h (fun _ ↦ 0) false 2 4 = some T₁ := by
      rw [BucketedTable.insertWalk_eq, hfull1, hfull2]
      simp only [BucketedHashScheme.bucketOf_false]
      rw [BucketedTable.evictLoop_succ, hfull1, hb1_4]
      dsimp only
      rw [hslot00]
      dsimp only
      rw [halt0, BucketedTable.evictLoop_succ]
      simp only [Tmid] at hfind2 ⊢
      rw [hfind2]
    have ⟨hq4, hpres, hcnt1⟩ := BucketedTable.insertWalk_no_false_negatives hins
    have hq_prev : ∀ x ∈ ([0, 1, 2, 3] : List ℕ), T₀.query h x = true := by
      intro x hx
      rw [BucketedTable.query_eq_true_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨0, hslot00⟩
      · exact Or.inl ⟨1, hslot01⟩
      · exact Or.inl ⟨0, hslot10⟩
      · exact Or.inl ⟨1, hslot11⟩
    refine ⟨h, T₀, T₁, hnotpow, h.bucket₂_ne_bucket₁ 4, hfull1, hfull2, hins, hq4,
      fun x hx ↦ hpres x (hq_prev x hx), by omega⟩

/-- Concrete non-power-of-two (`W = 7`, `l = 2`, `s = 8` slots, `F = Fin 32`) linear windowed
Cuckoo filter witness that explicitly forces a genuine Cuckoo eviction walk (both candidate
windows of key `4` are completely full prior to inserting `4`) and verifies `ValidPlacement`,
zero false negatives across all inserted keys, and exact `occupiedCount`. -/
theorem witness_windowed_non_pow2_eviction :
    ∃ (h : WindowedHashScheme ℕ 7 (Fin 32)) (T₀ T₁ : WindowedTable 7 2 (Fin 32)),
      (¬ ∃ β : ℕ, 7 = 2 ^ β) ∧
      T₀.ValidPlacement ∧
      T₀.findEmptyInWindow (h.window₁ 4) = none ∧
      T₀.findEmptyInWindow (h.window₂ 4) = none ∧
      T₀.insertWalk h (fun _ ↦ (false, 0)) 2 4 = some T₁ ∧
      T₁.ValidPlacement ∧
      T₁.query h 4 = true ∧
      (∀ x ∈ ([0, 1, 2, 3] : List ℕ), T₁.query h x = true) ∧
      T₁.occupiedCount = 5 := by
  let h : WindowedHashScheme ℕ 7 (Fin 32) :=
    { fp := fun x ↦ ⟨(x + 1) % 32, Nat.mod_lt _ (by decide)⟩
      window₁ := fun x ↦
        match x with
        | 0 => 0
        | 1 => 0
        | 2 => 2
        | 3 => 2
        | _ => 0
      offset := fun f ↦
        match f.val with
        | 5 => 2
        | _ => 3
      offset_pos := fun f ↦ by
        rcases eq_or_ne f.val 5 with hf | hf <;> simp [hf]
      offset_lt := fun f ↦ by
        rcases eq_or_ne f.val 5 with hf | hf <;> simp [hf] }
  have hnotpow : ¬ ∃ β : ℕ, 7 = 2 ^ β := by
    rintro ⟨β, hβ⟩
    match β with
    | 0 | 1 | 2 => norm_num at hβ
    | β + 3 =>
      have hge : 8 ≤ 2 ^ (β + 3) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (β + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  let e0 : WindowEntry 2 (Fin 32) := ⟨false, 0, h.fp 0⟩
  let e1 : WindowEntry 2 (Fin 32) := ⟨false, 1, h.fp 1⟩
  let e2 : WindowEntry 2 (Fin 32) := ⟨false, 0, h.fp 2⟩
  let e3 : WindowEntry 2 (Fin 32) := ⟨false, 1, h.fp 3⟩
  let T₀ : WindowedTable 7 2 (Fin 32) :=
    ((((WindowedTable.empty 7 2 (Fin 32)).setSlot (windowSlot (0 : Fin 7) (0 : Fin 2))
        (some e0)).setSlot (windowSlot (0 : Fin 7) (1 : Fin 2)) (some e1)).setSlot
        (windowSlot (2 : Fin 7) (0 : Fin 2)) (some e2)).setSlot
        (windowSlot (2 : Fin 7) (1 : Fin 2)) (some e3)
  have hvp₀ : T₀.ValidPlacement :=
    WindowedTable.validPlacement_setSlot_windowSlot
      (WindowedTable.validPlacement_setSlot_windowSlot
        (WindowedTable.validPlacement_setSlot_windowSlot
          (WindowedTable.validPlacement_setSlot_windowSlot
            (WindowedTable.validPlacement_empty 7 2 (Fin 32)) 0 false 0 (h.fp 0))
          0 false 1 (h.fp 1))
        2 false 0 (h.fp 2))
      2 false 1 (h.fp 3)
  have hcnt₀ : T₀.occupiedCount = 4 := by
    have h1 := (WindowedTable.empty 7 2 (Fin 32)).occupiedCount_setSlot_of_none
      (i := windowSlot (0 : Fin 7) (0 : Fin 2)) (by simp) e0
    have h2 := ((WindowedTable.empty 7 2 (Fin 32)).setSlot (windowSlot (0 : Fin 7) (0 : Fin 2))
      (some e0)).occupiedCount_setSlot_of_none
      (i := windowSlot (0 : Fin 7) (1 : Fin 2))
      (by rw [WindowedTable.setSlot_of_ne _ (by decide)]; simp) e1
    have h3 := (((WindowedTable.empty 7 2 (Fin 32)).setSlot (windowSlot (0 : Fin 7) (0 : Fin 2))
      (some e0)).setSlot (windowSlot (0 : Fin 7) (1 : Fin 2))
      (some e1)).occupiedCount_setSlot_of_none
      (i := windowSlot (2 : Fin 7) (0 : Fin 2))
      (by rw [WindowedTable.setSlot_of_ne _ (by decide),
        WindowedTable.setSlot_of_ne _ (by decide)]; simp) e2
    have h4 := ((((WindowedTable.empty 7 2 (Fin 32)).setSlot (windowSlot (0 : Fin 7) (0 : Fin 2))
      (some e0)).setSlot (windowSlot (0 : Fin 7) (1 : Fin 2)) (some e1)).setSlot
      (windowSlot (2 : Fin 7) (0 : Fin 2)) (some e2)).occupiedCount_setSlot_of_none
      (i := windowSlot (2 : Fin 7) (1 : Fin 2))
      (by rw [WindowedTable.setSlot_of_ne _ (by decide),
        WindowedTable.setSlot_of_ne _ (by decide),
        WindowedTable.setSlot_of_ne _ (by decide)]; simp) e3
    simpa [T₀, WindowedTable.occupiedCount_empty] using
      h4.trans (by rw [h3, h2, h1, WindowedTable.occupiedCount_empty])
  have hs0 : T₀.slots (windowSlot (0 : Fin 7) (0 : Fin 2)) = some e0 := by
    simp only [T₀]
    rw [WindowedTable.setSlot_of_ne _ (by decide),
      WindowedTable.setSlot_of_ne _ (by decide),
      WindowedTable.setSlot_of_ne _ (by decide), WindowedTable.setSlot_same]
  have hs1 : T₀.slots (windowSlot (0 : Fin 7) (1 : Fin 2)) = some e1 := by
    simp only [T₀]
    rw [WindowedTable.setSlot_of_ne _ (by decide),
      WindowedTable.setSlot_of_ne _ (by decide), WindowedTable.setSlot_same]
  have hs2 : T₀.slots (windowSlot (2 : Fin 7) (0 : Fin 2)) = some e2 := by
    simp only [T₀]
    rw [WindowedTable.setSlot_of_ne _ (by decide), WindowedTable.setSlot_same]
  have hs3 : T₀.slots (windowSlot (2 : Fin 7) (1 : Fin 2)) = some e3 := by
    simp only [T₀, WindowedTable.setSlot_same]
  have hs4 : T₀.slots (windowSlot (3 : Fin 7) (1 : Fin 2)) = none := by
    simp only [T₀]
    rw [WindowedTable.setSlot_of_ne _ (by decide),
      WindowedTable.setSlot_of_ne _ (by decide),
      WindowedTable.setSlot_of_ne _ (by decide),
      WindowedTable.setSlot_of_ne _ (by decide), WindowedTable.empty_slots]
  have hw1_4 : h.window₁ 4 = 0 := rfl
  have hw2_4 : h.window₂ 4 = 2 := by
    rw [WindowedHashScheme.window₂_eq]
    apply Fin.ext
    simp [h]
  have hfull1 : T₀.findEmptyInWindow (h.window₁ 4) = none := by
    rw [hw1_4, WindowedTable.findEmptyInWindow_eq_none_iff]
    intro o
    fin_cases o
    · simp [hs0]
    · simp [hs1]
  have hfull2 : T₀.findEmptyInWindow (h.window₂ 4) = none := by
    rw [hw2_4, WindowedTable.findEmptyInWindow_eq_none_iff]
    intro o
    fin_cases o
    · simp [hs2]
    · simp [hs3]
  have halt4 : h.altWindow 0 false (h.fp 4) = 2 := by
    simpa [hw1_4, hw2_4] using h.altWindow_windowOf 4 false
  have halt0 : h.altWindow 0 false (h.fp 0) = 3 := by
    rw [WindowedHashScheme.altWindow_eq]
    apply Fin.ext
    simp [h]
  let Tmid := T₀.setSlot (windowSlot (0 : Fin 7) (0 : Fin 2)) (some ⟨false, 0, h.fp 4⟩)
  have hmid_full0 : Tmid.findEmptyInWindow 0 = none := by
    rw [WindowedTable.findEmptyInWindow_eq_none_iff]
    intro o
    fin_cases o
    · simp [Tmid]
    · simp only [Tmid]
      rw [T₀.setSlot_of_ne (by decide)]
      simp [hs1]
  have hmid_s4 : Tmid.slots (windowSlot (3 : Fin 7) (1 : Fin 2)) = none := by
    simp only [Tmid]
    rw [T₀.setSlot_of_ne (by decide)]
    exact hs4
  cases hfind3 : Tmid.findEmptyInWindow 3 with
  | none =>
    exfalso
    exact (Tmid.findEmptyInWindow_eq_none_iff 3).mp hfind3 1 hmid_s4
  | some o3 =>
    let T₁ := Tmid.setSlot (windowSlot (3 : Fin 7) o3) (some ⟨true, o3, h.fp 0⟩)
    have hins : T₀.insertWalk h (fun _ ↦ (false, 0)) 2 4 = some T₁ := by
      rw [WindowedTable.insertWalk_eq, hfull1, hfull2]
      rw [WindowedTable.evictLoop_succ]
      simp only [hw1_4, Bool.false_eq_true, ↓reduceIte]
      have hf0 : T₀.findEmptyInWindow 0 = none := by simpa [hw1_4] using hfull1
      have hf2 : T₀.findEmptyInWindow 2 = none := by simpa [hw2_4] using hfull2
      rw [hf0]
      dsimp only
      rw [halt4, hf2]
      dsimp only
      rw [hs0]
      dsimp only
      have hvalid0 : e0.offset.val ≤ (windowSlot (0 : Fin 7) (0 : Fin 2)).val ∧
          (windowSlot (0 : Fin 7) (0 : Fin 2)).val - e0.offset.val < 7 :=
        windowSlot_valid (0 : Fin 7) (0 : Fin 2)
      simp only [hvalid0, and_self, ↓reduceDIte]
      have hcw : WindowedTable.currentWindow hvalid0 = (0 : Fin 7) := by
        apply Fin.ext
        simp [e0]
      rw [hcw, WindowedTable.evictLoop_succ]
      dsimp only [e0]
      simp only [Tmid] at hmid_full0 hfind3 ⊢
      rw [hmid_full0]
      dsimp only
      rw [halt0, hfind3]
      rfl
    have ⟨hvp₁, hq4, hpres, hcnt1⟩ := WindowedTable.insertWalk_no_false_negatives hvp₀ hins
    have hq_prev : ∀ x ∈ ([0, 1, 2, 3] : List ℕ), T₀.query h x = true := by
      intro x hx
      rw [WindowedTable.query_eq_true_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨0, hs0⟩
      · exact Or.inl ⟨1, hs1⟩
      · exact Or.inl ⟨0, hs2⟩
      · exact Or.inl ⟨1, hs3⟩
    refine ⟨h, T₀, T₁, hnotpow, hvp₀, hfull1, hfull2, hins, hvp₁, hq4,
      fun x hx ↦ hpres x (hq_prev x hx), by omega⟩

/-- Concrete non-degenerate witness for a 3-subfilter parallel windowed Cuckoo filter
(`F = 3, W_sub = 5, l = 2, Fp = Fin 32`). -/
theorem witness_parallel_windowed :
    ∃ (h : ParallelHashScheme ℕ 3 5 (Fin 32)) (T₁ T₂ : ParallelWindowedTable 3 5 2 (Fin 32)),
      (ParallelWindowedTable.empty 3 5 2 (Fin 32)).insertWalk h (fun _ ↦ (false, 0)) 4 0 =
        some T₁ ∧
      T₁.insertWalk h (fun _ ↦ (false, 0)) 4 1 = some T₂ ∧
      T₂.ValidPlacement ∧
      T₂.query h 0 = true ∧
      T₂.query h 1 = true ∧
      T₂.totalOccupiedCount = 2 := by
  let innerH : WindowedHashScheme ℕ 5 (Fin 32) :=
    { fp := fun x ↦ ⟨(x + 1) % 32, Nat.mod_lt _ (by decide)⟩
      window₁ := fun x ↦ ⟨x % 5, Nat.mod_lt _ (by decide)⟩
      offset := fun f ↦ (f.val % 4) + 1
      offset_pos := fun _ ↦ by omega
      offset_lt := fun _ ↦ by omega }
  let h : ParallelHashScheme ℕ 3 5 (Fin 32) :=
    { sub := fun x ↦ ⟨x % 3, Nat.mod_lt _ (by decide)⟩
      inner := fun _ ↦ innerH }
  let T₀ := ParallelWindowedTable.empty 3 5 2 (Fin 32)
  have hsub0_empty : (WindowedTable.empty 5 2 (Fin 32)).findEmptyInWindow (innerH.window₁ 0) ≠
      none := by
    intro hnone
    exact ((WindowedTable.empty 5 2 (Fin 32)).findEmptyInWindow_eq_none_iff _).mp hnone 0 (by simp)
  cases hf0 : (WindowedTable.empty 5 2 (Fin 32)).findEmptyInWindow (innerH.window₁ 0) with
  | none => exact absurd hf0 hsub0_empty
  | some o0 =>
    let sub0' := (WindowedTable.empty 5 2 (Fin 32)).setSlot
      (windowSlot (innerH.window₁ 0) o0) (some ⟨false, o0, innerH.fp 0⟩)
    let T₁ : ParallelWindowedTable 3 5 2 (Fin 32) :=
      ⟨fun i ↦ if i = h.sub 0 then sub0' else WindowedTable.empty 5 2 (Fin 32)⟩
    have h1 : T₀.insertWalk h (fun _ ↦ (false, 0)) 4 0 = some T₁ := by
      unfold ParallelWindowedTable.insertWalk
      have hsub0 : T₀.subfilters (h.sub 0) = WindowedTable.empty 5 2 (Fin 32) := rfl
      have hin0 : h.inner (h.sub 0) = innerH := rfl
      have hstep : (T₀.subfilters (h.sub 0)).insertWalk (h.inner (h.sub 0))
          (fun _ ↦ (false, 0)) 4 0 = some sub0' := by
        rw [hsub0, hin0, WindowedTable.insertWalk_eq, hf0]
      rw [hstep]
      rfl
    have ⟨hvp₁, hq0, _, hcnt₁⟩ := ParallelWindowedTable.insertWalk_no_false_negatives
      (ParallelWindowedTable.validPlacement_empty 3 5 2 (Fin 32)) h1
    have hsub1_ne : h.sub 1 ≠ h.sub 0 := by decide
    have hT₁_sub1 : T₁.subfilters (h.sub 1) = WindowedTable.empty 5 2 (Fin 32) := by
      simp [T₁, hsub1_ne]
    have hsub1_empty : (WindowedTable.empty 5 2 (Fin 32)).findEmptyInWindow (innerH.window₁ 1) ≠
        none := by
      intro hnone
      exact ((WindowedTable.empty 5 2 (Fin 32)).findEmptyInWindow_eq_none_iff _).mp hnone 0
        (by simp)
    cases hf1 : (WindowedTable.empty 5 2 (Fin 32)).findEmptyInWindow (innerH.window₁ 1) with
    | none => exact absurd hf1 hsub1_empty
    | some o1 =>
      let sub1' := (WindowedTable.empty 5 2 (Fin 32)).setSlot
        (windowSlot (innerH.window₁ 1) o1) (some ⟨false, o1, innerH.fp 1⟩)
      let T₂ : ParallelWindowedTable 3 5 2 (Fin 32) :=
        ⟨fun i ↦ if i = h.sub 1 then sub1' else T₁.subfilters i⟩
      have h2 : T₁.insertWalk h (fun _ ↦ (false, 0)) 4 1 = some T₂ := by
        unfold ParallelWindowedTable.insertWalk
        have hin1 : h.inner (h.sub 1) = innerH := rfl
        have hstep : (T₁.subfilters (h.sub 1)).insertWalk (h.inner (h.sub 1))
            (fun _ ↦ (false, 0)) 4 1 = some sub1' := by
          rw [hT₁_sub1, hin1, WindowedTable.insertWalk_eq, hf1]
        rw [hstep]
      have ⟨hvp₂, hq1, hpres₂, hcnt₂⟩ := ParallelWindowedTable.insertWalk_no_false_negatives hvp₁ h2
      have hcnt₀ : T₀.totalOccupiedCount = 0 := by
        simp [T₀, ParallelWindowedTable.totalOccupiedCount, ParallelWindowedTable.empty]
      refine ⟨h, T₁, T₂, h1, h2, hvp₂, hpres₂ 0 hq0, hq1, ?_⟩
      rw [hcnt₂, hcnt₁, hcnt₀]

end

end Papers.arxiv_2505_05847
