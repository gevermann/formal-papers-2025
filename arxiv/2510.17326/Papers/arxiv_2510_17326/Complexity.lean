module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Yu, Jiabao Jin, Xiaoyao Zhong, Peng
   Cheng, Lei Chen, Zhitao Shen, Jingkuan Song, Hengtao Shen, Xuemin Lin, "Approximate Nearest
   Neighbor Search of Large Scale Vectors on Distributed Storage", arXiv:2510.17326,
   https://arxiv.org/abs/2510.17326. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Analysis for PAG Construction and Concurrent Index Construction

This module formalizes the complexity identities, asymptotic derivations, and refutation of
the asymptotic strictness claim in Section 4.1 (Equation (2) and Lemma 4.1, `main.tex:542-561`)
and Section 4.4 (Equations (3)–(4), `main.tex:866-884`) of
*Approximate Nearest Neighbor Search of Large Scale Vectors on Distributed Storage*
(`arXiv:2510.17326`).

## Main definitions

- `pagBuildWork`, `pagComplexity`, `diskAnnComplexity`: the two-stage PAG construction cost
  `p * n * log (p * n) + (1 - p) * n * log (p * n)`, simplified cost `n * log (p * n)`, and
  DiskANN baseline cost `n * log n` (`main.tex:545-556`).
- `diskAnnPartitionedWork`, `diskAnnPartitionedComplexity`: partitioned DiskANN build cost
  with `c` partitions and `θ` replicas (Equation (3), `main.tex:869-871`).
- `cicBuildWork`, `cicComplexity`, `cicParallelSpan`: total work and per-partition parallel
  span of Concurrent Index Construction (Equation (4), `main.tex:875-883`).

## Main results

- `pagBuildWork_eq_pagComplexity` and `pagBuild_isBigO`: exact algebraic simplification and
  Big-`O` derivation for Equation (2) (`main.tex:545-552`).
- `pagComplexity_lt_diskAnnComplexity` and `diskAnnComplexity_sub_pagComplexity`: pointwise
  strict inequality `n log(pn) < n log n` for `0 < p < 1`, `n > 0`, with linear difference
  `n log(1 / p)` (`main.tex:555`).
- `pagComplexity_isEquivalent_diskAnnComplexity`, `pagComplexity_isTheta_diskAnnComplexity`,
  `pagComplexity_bigO_class_eq`, `pagComplexity_not_isLittleO`, `pagComplexity_not_isLittleO_nat`,
  `lemma_4_1_pointwise_vs_asymptotic`, `lemma_4_1_disproof`:
  refutation of the strict asymptotic complexity claim in Lemma 4.1 (`main.tex:559-561`),
  showing that for every fixed sample rate `0 < p < 1`, `n log(pn) ~ n log n` and
  `O(n log(pn)) = O(n log n)`.
- `diskAnnPartitionedWork_eq`, `cicBuildWork_eq_cicComplexity`, `cicBuild_isBigO`,
  `cicParallelSpan_lt_native`: complexity identities and derivations for Equations (3)–(4).
-/

public section

namespace Papers.arxiv_2510_17326

open Filter Asymptotics

/-! ### PAG Construction Complexity & Lemma 4.1 (`main.tex:542-561`) -/

section PagComplexity

/-- Two-stage naive PAG construction cost `p n log(p n) + (1 - p) n log(p n)`
(Equation (2) LHS, `main.tex:546`). -/
noncomputable def pagBuildWork (p n : ℝ) : ℝ :=
  p * n * Real.log (p * n) + (1 - p) * n * Real.log (p * n)

/-- Simplified PAG construction cost `n log(p n)` (Equation (2) RHS, `main.tex:546`). -/
noncomputable def pagComplexity (p n : ℝ) : ℝ :=
  n * Real.log (p * n)

/-- Baseline DiskANN / native PG construction cost `n log n` (`main.tex:553`). -/
noncomputable def diskAnnComplexity (n : ℝ) : ℝ :=
  n * Real.log n

/-- Exact algebraic simplification in Equation (2) (`main.tex:546`):
`p n log(p n) + (1 - p) n log(p n) = n log(p n)`. -/
theorem pagBuildWork_eq_pagComplexity (p n : ℝ) :
    pagBuildWork p n = pagComplexity p n := by
  unfold pagBuildWork pagComplexity
  ring

/-- General Big-`O` derivation for Equation (2) (`main.tex:545-552`):
if PG construction on `m` points takes `O(m log m)` time and search on `m` points takes
`O(log m)` time, then naive PAG construction with fixed sample rate `p ∈ (0, 1)` takes
`O(n log(p n))` time. -/
theorem pagBuild_isBigO {p : ℝ} (hp0 : 0 < p) {Tpg Tsearch : ℝ → ℝ}
    (hPg : Tpg =O[atTop] fun m : ℝ ↦ m * Real.log m)
    (hSearch : Tsearch =O[atTop] Real.log) :
    (fun n : ℝ ↦ Tpg (p * n) + (1 - p) * n * Tsearch (p * n)) =O[atTop]
      pagComplexity p := by
  have hTend : Tendsto (fun n : ℝ ↦ p * n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hp0 tendsto_id
  have h1 : (fun n : ℝ ↦ Tpg (p * n)) =O[atTop] pagComplexity p := by
    have hc := hPg.comp_tendsto hTend
    have hmul : (fun n : ℝ ↦ p * n * Real.log (p * n)) =O[atTop] pagComplexity p := by
      have hconst := (isBigO_refl (pagComplexity p) atTop).const_mul_left p
      refine hconst.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
      unfold pagComplexity
      ring
    exact hc.trans hmul
  have h2 : (fun n : ℝ ↦ (1 - p) * n * Tsearch (p * n)) =O[atTop] pagComplexity p := by
    have hc := hSearch.comp_tendsto hTend
    have hmul : (fun n : ℝ ↦ (1 - p) * n * Tsearch (p * n)) =O[atTop]
        (fun n : ℝ ↦ (1 - p) * n * Real.log (p * n)) :=
      (isBigO_refl (fun n : ℝ ↦ (1 - p) * n) atTop).mul hc
    have hconst : (fun n : ℝ ↦ (1 - p) * n * Real.log (p * n)) =O[atTop] pagComplexity p := by
      have hbase := (isBigO_refl (pagComplexity p) atTop).const_mul_left (1 - p)
      refine hbase.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
      unfold pagComplexity
      ring
    exact hmul.trans hconst
  exact h1.add h2

/-- Pointwise strict inequality noted in `main.tex:555`:
for `0 < p < 1` and `0 < n`, `n log(p n) < n log n`. -/
theorem pagComplexity_lt_diskAnnComplexity {p n : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hn : 0 < n) :
    pagComplexity p n < diskAnnComplexity n := by
  unfold pagComplexity diskAnnComplexity
  have hlt : Real.log (p * n) < Real.log n :=
    Real.log_lt_log (mul_pos hp0 hn) (by nlinarith)
  exact mul_lt_mul_of_pos_left hlt hn

/-- Exact pointwise difference between `n log n` and `n log(p n)`:
the savings `n log(1 / p)` is linear in `n` (lower order than `n log n`). -/
theorem diskAnnComplexity_sub_pagComplexity {p n : ℝ} (hp0 : 0 < p) (hn : 0 < n) :
    diskAnnComplexity n - pagComplexity p n = n * Real.log (1 / p) := by
  unfold diskAnnComplexity pagComplexity
  rw [Real.log_mul hp0.ne' hn.ne', Real.log_div one_ne_zero hp0.ne', Real.log_one]
  ring

/-- Helper: `log(c * n) ~[atTop] log n` for every constant `c > 0`. -/
theorem log_const_mul_isEquivalent_log {c : ℝ} (hc : 0 < c) :
    (fun n : ℝ ↦ Real.log (c * n)) ~[atTop] Real.log := by
  rw [IsEquivalent]
  have hEq : (fun n : ℝ ↦ Real.log (c * n) - Real.log n) =ᶠ[atTop] fun _ ↦ Real.log c := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    rw [Real.log_mul hc.ne' hn.ne']
    ring
  exact (Real.isLittleO_const_log_atTop (c := Real.log c)).congr' hEq.symm EventuallyEq.rfl

/-- Asymptotic equivalence of PAG and DiskANN construction complexities:
for any fixed sample rate `p > 0`, `n log(p n) ~[atTop] n log n`. -/
theorem pagComplexity_isEquivalent_diskAnnComplexity {p : ℝ} (hp0 : 0 < p) :
    pagComplexity p ~[atTop] diskAnnComplexity := by
  unfold pagComplexity diskAnnComplexity
  exact IsEquivalent.refl.mul (log_const_mul_isEquivalent_log hp0)

/-- For every fixed sample rate `p > 0` (in particular `0 < p < 1`),
`n log(p n) = Θ(n log n)` as `n → ∞`. -/
theorem pagComplexity_isTheta_diskAnnComplexity {p : ℝ} (hp0 : 0 < p) :
    pagComplexity p =Θ[atTop] diskAnnComplexity :=
  (pagComplexity_isEquivalent_diskAnnComplexity hp0).isTheta

/-- The Big-`O` complexity classes `O(n log(p n))` and `O(n log n)` coincide for every fixed
sample rate `0 < p < 1`, refuting the strict asymptotic inclusion implied by Lemma 4.1
(`main.tex:559-561`). -/
theorem isBigO_pagComplexity_iff_diskAnnComplexity {p : ℝ} (hp0 : 0 < p) (f : ℝ → ℝ) :
    (f =O[atTop] pagComplexity p) ↔ (f =O[atTop] diskAnnComplexity) := by
  have hΘ := pagComplexity_isTheta_diskAnnComplexity hp0
  exact ⟨fun h ↦ h.trans hΘ.isBigO, fun h ↦ h.trans hΘ.symm.isBigO⟩

/-- Set-theoretic equality of Big-`O` classes `O(n log(p n)) = O(n log n)` for every fixed
sample rate `p > 0` (refuting strict Big-`O` inclusion in Lemma 4.1, `main.tex:559-561`). -/
theorem pagComplexity_bigO_class_eq {p : ℝ} (hp0 : 0 < p) :
    { f : ℝ → ℝ | f =O[atTop] pagComplexity p } =
      { f : ℝ → ℝ | f =O[atTop] diskAnnComplexity } := by
  ext f
  exact isBigO_pagComplexity_iff_diskAnnComplexity hp0 f

/-- Refutation of strict asymptotic dominance on `ℝ`: for every fixed sample rate `p > 0`,
`n log(p n)` is NOT `o(n log n)`. -/
theorem pagComplexity_not_isLittleO {p : ℝ} (hp0 : 0 < p) :
    ¬ (pagComplexity p =o[atTop] diskAnnComplexity) := by
  intro ho
  have hself : diskAnnComplexity =o[atTop] diskAnnComplexity :=
    (pagComplexity_isTheta_diskAnnComplexity hp0).symm.isBigO.trans_isLittleO ho
  have hbound := hself.bound (show (0 : ℝ) < 1 / 2 by norm_num)
  have hpos : ∀ᶠ n : ℝ in atTop, 0 < diskAnnComplexity n := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn
    exact mul_pos (by linarith) (Real.log_pos hn)
  obtain ⟨n, hn_bound, hn_pos⟩ := (hbound.and hpos).exists
  rw [Real.norm_of_nonneg hn_pos.le] at hn_bound
  linarith

/-- Refutation of strict asymptotic dominance on `ℕ`: for integer dataset sizes `n : ℕ` and
any fixed sample rate `p > 0`, `n log(p n)` is NOT `o(n log n)`. -/
theorem pagComplexity_not_isLittleO_nat {p : ℝ} (hp0 : 0 < p) :
    ¬ ((fun n : ℕ ↦ pagComplexity p (n : ℝ)) =o[atTop]
        (fun n : ℕ ↦ diskAnnComplexity (n : ℝ))) := by
  intro ho
  have hNatTheta : (fun n : ℕ ↦ pagComplexity p (n : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ diskAnnComplexity (n : ℝ)) :=
    (pagComplexity_isTheta_diskAnnComplexity hp0).comp_tendsto tendsto_natCast_atTop_atTop
  have hself : (fun n : ℕ ↦ diskAnnComplexity (n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ diskAnnComplexity (n : ℝ)) :=
    hNatTheta.symm.isBigO.trans_isLittleO ho
  have hbound := hself.bound (show (0 : ℝ) < 1 / 2 by norm_num)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < diskAnnComplexity (n : ℝ) := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact mul_pos (by linarith) (Real.log_pos hn1)
  obtain ⟨n, hn_bound, hn_pos⟩ := (hbound.and hpos).exists
  rw [Real.norm_of_nonneg hn_pos.le] at hn_bound
  linarith

/-- Exact contrast for Lemma 4.1 (`main.tex:555-561`) under all standing hypotheses `0 < p < 1`:
the pointwise inequality `n log(p n) < n log n` holds for all `n > 0`, yet asymptotically
`n log(p n)` is NOT `o(n log n)` and `O(n log(p n)) = O(n log n)`. -/
theorem lemma_4_1_pointwise_vs_asymptotic {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ n : ℝ, 0 < n → pagComplexity p n < diskAnnComplexity n) ∧
    ¬ (pagComplexity p =o[atTop] diskAnnComplexity) ∧
    { f : ℝ → ℝ | f =O[atTop] pagComplexity p } =
      { f : ℝ → ℝ | f =O[atTop] diskAnnComplexity } :=
  ⟨fun _ hn ↦ pagComplexity_lt_diskAnnComplexity hp0 hp1 hn,
    pagComplexity_not_isLittleO hp0,
    pagComplexity_bigO_class_eq hp0⟩

/-- Refutation of the asymptotic strictness claim of Lemma 4.1 (`main.tex:559-561`):
it is false that for every fixed sample rate `0 < p < 1`, `n log(p n)` is asymptotically
strictly lower than `n log n` (either via little-`o` or strict Big-`O` class inclusion). -/
theorem lemma_4_1_disproof :
    ¬ (∀ p : ℝ, 0 < p → p < 1 →
        (pagComplexity p =o[atTop] diskAnnComplexity) ∨
        { f : ℝ → ℝ | f =O[atTop] pagComplexity p } ⊂
          { f : ℝ → ℝ | f =O[atTop] diskAnnComplexity }) := by
  intro h
  have h15 := h (1 / 5) (by norm_num) (by norm_num)
  rcases h15 with ho | hss
  · exact pagComplexity_not_isLittleO (by norm_num) ho
  · exact hss.ne (pagComplexity_bigO_class_eq (by norm_num))

/-- Joint non-vacuity witness for the standing hypotheses of Lemma 4.1 (`main.tex:532, 559-561`),
instantiated at the paper's experimental sample rate `p = 1/5` (20%, `main.tex:1098`). -/
theorem lemma_4_1_standing_hypotheses_nonvacuous :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      (∀ n : ℝ, 0 < n → pagComplexity p n < diskAnnComplexity n) ∧
      ¬ (pagComplexity p =o[atTop] diskAnnComplexity) ∧
      { f : ℝ → ℝ | f =O[atTop] pagComplexity p } =
        { f : ℝ → ℝ | f =O[atTop] diskAnnComplexity } :=
  ⟨1 / 5, by norm_num, by norm_num, lemma_4_1_pointwise_vs_asymptotic (by norm_num) (by norm_num)⟩

end PagComplexity

/-! ### Partitioned DiskANN and CIC Complexity (Equations (3)–(4), `main.tex:866-884`) -/

section CicComplexity

/-- Partitioned DiskANN build work `c * ((θ n / c) lg(θ n / c))`
(Equation (3) LHS, `main.tex:870`). -/
noncomputable def diskAnnPartitionedWork (c θ n : ℝ) : ℝ :=
  c * ((θ * n / c) * Real.logb 2 (θ * n / c))

/-- Simplified partitioned DiskANN build complexity `θ n lg(θ n / c)`
(Equation (3) RHS, `main.tex:870`). -/
noncomputable def diskAnnPartitionedComplexity (c θ n : ℝ) : ℝ :=
  θ * n * Real.logb 2 (θ * n / c)

/-- Equation (3) (`main.tex:870`): exact simplification
`c * ((θ n / c) lg(θ n / c)) = θ n lg(θ n / c)` for `c ≠ 0`. -/
theorem diskAnnPartitionedWork_eq {c : ℝ} (hc : c ≠ 0) (θ n : ℝ) :
    diskAnnPartitionedWork c θ n = diskAnnPartitionedComplexity c θ n := by
  unfold diskAnnPartitionedWork diskAnnPartitionedComplexity
  field_simp [hc]

/-- Total two-stage CIC build work across `c` partitions
`c * ((n / c) lg(n / c)) + c * (c - 1) * ((n / c) lg(n / c))`
(Equation (4) LHS, `main.tex:882`). -/
noncomputable def cicBuildWork (c n : ℝ) : ℝ :=
  c * ((n / c) * Real.logb 2 (n / c)) + c * (c - 1) * ((n / c) * Real.logb 2 (n / c))

/-- Simplified total CIC build complexity `c n lg(n / c)`
(Equation (4) RHS, `main.tex:882`). -/
noncomputable def cicComplexity (c n : ℝ) : ℝ :=
  c * n * Real.logb 2 (n / c)

/-- Per-partition parallel span `n lg(n / c)` of CIC when `c` partitions execute concurrently. -/
noncomputable def cicParallelSpan (c n : ℝ) : ℝ :=
  n * Real.logb 2 (n / c)

/-- Equation (4) (`main.tex:882`): exact algebraic simplification
`c * ((n / c) lg(n / c)) + c * (c - 1) * ((n / c) lg(n / c)) = c n lg(n / c)` for `c ≠ 0`. -/
theorem cicBuildWork_eq_cicComplexity {c : ℝ} (hc : c ≠ 0) (n : ℝ) :
    cicBuildWork c n = cicComplexity c n := by
  unfold cicBuildWork cicComplexity
  field_simp [hc]
  ring

/-- Dividing total CIC work by `c` parallel partitions gives the parallel span `n lg(n / c)`. -/
theorem cicParallelSpan_eq_div {c : ℝ} (hc : c ≠ 0) (n : ℝ) :
    cicBuildWork c n / c = cicParallelSpan c n := by
  rw [cicBuildWork_eq_cicComplexity hc]
  unfold cicComplexity cicParallelSpan
  field_simp [hc]

/-- General Big-`O` derivation for Equation (4) (`main.tex:875-883`):
if PG construction on `m` vectors takes `O(m lg m)` and ANNS on `m` vectors takes `O(lg m)`,
then total CIC work over `c ≥ 1` partitions of size `n / c` is `O(c n lg(n / c))`. -/
theorem cicBuild_isBigO {c : ℝ} (hc : 0 < c) {Tpg Tanns : ℝ → ℝ}
    (hPg : Tpg =O[atTop] fun m : ℝ ↦ m * Real.logb 2 m)
    (hAnns : Tanns =O[atTop] Real.logb 2) :
    (fun n : ℝ ↦ c * Tpg (n / c) + c * (c - 1) * (n / c) * Tanns (n / c)) =O[atTop]
      cicComplexity c := by
  have hTend : Tendsto (fun n : ℝ ↦ n / c) atTop atTop :=
    Filter.Tendsto.atTop_div_const hc tendsto_id
  have h1 : (fun n : ℝ ↦ c * Tpg (n / c)) =O[atTop] cicComplexity c := by
    have hcomp := (hPg.comp_tendsto hTend).const_mul_left c
    have hscale : (fun n : ℝ ↦ n / c * Real.logb 2 (n / c)) =O[atTop] cicComplexity c := by
      have hbase := (isBigO_refl (cicComplexity c) atTop).const_mul_left (c ^ 2)⁻¹
      refine hbase.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
      unfold cicComplexity
      field_simp [hc.ne']
    exact hcomp.trans hscale
  have h2 : (fun n : ℝ ↦ c * (c - 1) * (n / c) * Tanns (n / c)) =O[atTop] cicComplexity c := by
    have hcomp := hAnns.comp_tendsto hTend
    have hmul : (fun n : ℝ ↦ c * (c - 1) * (n / c) * Tanns (n / c)) =O[atTop]
        (fun n : ℝ ↦ c * (c - 1) * (n / c) * Real.logb 2 (n / c)) :=
      (isBigO_refl (fun n : ℝ ↦ c * (c - 1) * (n / c)) atTop).mul hcomp
    have hscale : (fun n : ℝ ↦ c * (c - 1) * (n / c) * Real.logb 2 (n / c)) =O[atTop]
        cicComplexity c := by
      have hbase := (isBigO_refl (cicComplexity c) atTop).const_mul_left ((c - 1) / c)
      refine hbase.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
      unfold cicComplexity
      field_simp [hc.ne']
    exact hmul.trans hscale
  exact h1.add h2

/-- Pointwise parallel-span advantage of CIC: for `c > 1` partitions and `n > 0`,
`n lg(n / c) < n lg n`. -/
theorem cicParallelSpan_lt_native {c n : ℝ} (hc : 1 < c) (hn : 0 < n) :
    cicParallelSpan c n < n * Real.logb 2 n := by
  unfold cicParallelSpan
  have hc0 : 0 < c := by linarith
  have hdiv : n / c < n := div_lt_self hn hc
  have hlog : Real.logb 2 (n / c) < Real.logb 2 n :=
    Real.logb_lt_logb (by norm_num) (div_pos hn hc0) hdiv
  exact mul_lt_mul_of_pos_left hlog hn

/-- Asymptotic order of `n lg(a * n)` for any fixed `a > 0`:
`n lg(a * n) = Θ(n log n)`. -/
theorem mul_logb_const_mul_isTheta_diskAnnComplexity {a : ℝ} (ha : 0 < a) :
    (fun n : ℝ ↦ n * Real.logb 2 (a * n)) =Θ[atTop] diskAnnComplexity := by
  have hlog2 : (Real.log 2)⁻¹ ≠ 0 := inv_ne_zero (Real.log_pos (by norm_num)).ne'
  have hrewrite : (fun n : ℝ ↦ n * Real.logb 2 (a * n)) =
      fun n : ℝ ↦ (Real.log 2)⁻¹ * pagComplexity a n := by
    funext n
    unfold pagComplexity
    rw [Real.logb]
    ring
  rw [hrewrite]
  exact ((pagComplexity_isTheta_diskAnnComplexity ha).const_mul_left hlog2)

/-- For fixed `c > 0`, CIC total complexity `c n lg(n / c)` is asymptotically `Θ(n log n)`. -/
theorem cicComplexity_isTheta_diskAnnComplexity {c : ℝ} (hc : 0 < c) :
    cicComplexity c =Θ[atTop] diskAnnComplexity := by
  have hrewrite : cicComplexity c = fun n : ℝ ↦ c * (n * Real.logb 2 (c⁻¹ * n)) := by
    funext n
    unfold cicComplexity
    rw [inv_mul_eq_div]
    ring
  rw [hrewrite]
  exact (mul_logb_const_mul_isTheta_diskAnnComplexity (inv_pos.mpr hc)).const_mul_left hc.ne'

/-- For fixed `c > 0` and `θ > 0`, partitioned DiskANN complexity `θ n lg(θ n / c)` is
asymptotically `Θ(n log n)`. -/
theorem diskAnnPartitionedComplexity_isTheta_diskAnnComplexity {c θ : ℝ}
    (hc : 0 < c) (hθ : 0 < θ) :
    diskAnnPartitionedComplexity c θ =Θ[atTop] diskAnnComplexity := by
  have hrewrite : diskAnnPartitionedComplexity c θ =
      fun n : ℝ ↦ θ * (n * Real.logb 2 ((θ / c) * n)) := by
    funext n
    unfold diskAnnPartitionedComplexity
    rw [div_mul_eq_mul_div]
    ring
  rw [hrewrite]
  exact (mul_logb_const_mul_isTheta_diskAnnComplexity (div_pos hθ hc)).const_mul_left hθ.ne'

end CicComplexity

end Papers.arxiv_2510_17326

end
