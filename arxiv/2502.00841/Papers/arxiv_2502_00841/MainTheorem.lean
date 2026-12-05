module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Dimitris
   Fotakis, Panagiotis Patsilinakos, Michalis Xefteris, "Polynomial Time Learning-Augmented
   Algorithms for NP-hard Permutation Problems", arXiv:2502.00841,
   https://arxiv.org/abs/2502.00841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00841.Defs
public import Papers.arxiv_2502_00841.Examples
public import Papers.arxiv_2502_00841.DPDecomp
public import Papers.arxiv_2502_00841.DPLocal
public import Papers.arxiv_2502_00841.BravermanMosselPrep
public import Papers.arxiv_2502_00841.BravermanMosselBound
public import Papers.arxiv_2502_00841.QueryModel
public import Papers.arxiv_2502_00841.SubsamplingChain
public import Papers.arxiv_2502_00841.BravermanMosselAlgDefs
public import Papers.arxiv_2502_00841.BravermanMosselAlg
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Learning-Augmented Framework (Lemma 1 & Theorem 3)

This module proves **Lemma 1 (`lemma:polytime`)** and **Theorem 3 (`theo:main`)** of Bampis et
al., *Polynomial Time Learning-Augmented Algorithms for NP-hard Permutation Problems*
(`arXiv:2502.00841`):

1. **Relabeling preservation**: left-composition `τ ↦ f (π * τ)` by a warm-start ordering `π`
   preserves both the decomposition property (`Decomposition.relabel`) and `c`-locality
   (`CLocal.relabel`), and maps global optima bijectively.
2. **Lemma 1 (`lemma:polytime`)**: composing the Braverman–Mossel NSWR algorithm (`nswrAlgProg`,
   Theorem 1) with the logarithmic displacement bound (`nswr_max_displacement_bound`, Theorem 2)
   and any `k`-position-enhanced solver (`k = O(log n)`) yields an exact randomized algorithm
   making `O(n log n)` prediction queries and succeeding with probability at least `1 - n ^ (-α)`.
3. **Theorem 3 (`theo:main`)**: instantiating Lemma 1 with `dpDecompMin`/`dpDecompMax` (Lemma 2)
   and `dpLocalMin`/`dpLocalMax` (Lemma 3) solves every decomposable and every `c`-local
   permutation optimization problem exactly in polynomial time with high probability using
   `O(n log n)` queries, including all five worked examples from Section 3 (Maximum Acyclic
   Subgraph, Minimum Linear Arrangement, `1|prec|∑ C_j`, Open-Path & Cyclic TSP, and Keyword
   Auctions with Externalities).
4. **Non-degenerate intended-domain witnesses**: explicit `n = 4` joint witnesses on a finite
   product Bernoulli probability space with `ε = 1 / 4` and non-identity optimal ordering `σStar`.

## Main definitions

- `Papers.arxiv_2502_00841.Decomposition.relabel`: relabeling a decomposable objective by `π`.
- `Papers.arxiv_2502_00841.CLocal.relabel`: relabeling a `c`-local objective by `π`.
- `Papers.arxiv_2502_00841.warmStartRadius`: logarithmic position-enhancement radius.
- `Papers.arxiv_2502_00841.warmStartProg`: two-stage NSWR warm-start + enhanced solver program.
- `Papers.arxiv_2502_00841.decompSolveMinProg` / `decompSolveMaxProg`: Theorem 3 decomposable
  solvers.
- `Papers.arxiv_2502_00841.cLocalSolveMinProg` / `cLocalSolveMaxProg`: Theorem 3 `c`-local
  solvers.
- `Papers.arxiv_2502_00841.cyclicTspSolveProg`: Theorem 3 cyclic TSP solver.

## Main results

- `Papers.arxiv_2502_00841.lemma_polytime_min` / `lemma_polytime_max`: Lemma 1 (`lemma:polytime`).
- `Papers.arxiv_2502_00841.theo_main_decomp_min` / `theo_main_decomp_max`: Theorem 3 for
  decomposable problems.
- `Papers.arxiv_2502_00841.theo_main_cLocal_min` / `theo_main_cLocal_max`: Theorem 3 for
  `c`-local problems.
- `Papers.arxiv_2502_00841.theo_main_maxAcyclic`, `theo_main_minLinearArrangement`,
  `theo_main_completionTime`, `theo_main_openTsp`, `theo_main_cyclicTsp`,
  `theo_main_keywordAuction`: Theorem 3 instantiated on all five Section-3 examples.
-/

public section

namespace Papers.arxiv_2502_00841

open MeasureTheory ProbabilityTheory Finset

/-! ### Relabeling Preservation for Optimality, Decomposability, and `c`-Locality -/

/-- Left-multiplying a permutation by `π` maps `subperm` on `[0, n - 1]` elementwise by `π`. -/
theorem subperm_full_mul_left {n : ℕ} (π τ : Equiv.Perm (Fin n)) :
    subperm (π * τ) 0 (n - 1) = (subperm τ 0 (n - 1)).map π := by
  rw [subperm_full, subperm_full, List.map_map]
  rfl

/-- Left-multiplying a permutation by `π` maps `subperm` on `[i, j]` (`i ≤ j < n`) elementwise
by `π`. -/
theorem subperm_mul_left_of_le_lt {n : ℕ} (π τ : Equiv.Perm (Fin n)) {i j : ℕ}
    (hij : i ≤ j) (hjn : j < n) :
    subperm (π * τ) i j = (subperm τ i j).map π := by
  rw [subperm_eq_ofFn (π * τ) hij hjn, subperm_eq_ofFn τ hij hjn, List.map_ofFn]
  rfl

/-- Left-multiplying a permutation by `π` maps `leftSet` by `Finset.image π`. -/
theorem leftSet_mul_left {n : ℕ} (π τ : Equiv.Perm (Fin n)) (i : ℕ) :
    leftSet (π * τ) i = (leftSet τ i).image π := by
  ext x
  simp only [mem_leftSet, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨π.symm x, ?_, Equiv.apply_symm_apply π x⟩
    simpa only [Equiv.Perm.mul_def, Equiv.symm_trans_apply] using hx
  · rintro ⟨y, hy, rfl⟩
    simpa only [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_apply_apply] using hy

/-- Left-multiplying a permutation by `π` maps `rightSet` by `Finset.image π`. -/
theorem rightSet_mul_left {n : ℕ} (π τ : Equiv.Perm (Fin n)) (j : ℕ) :
    rightSet (π * τ) j = (rightSet τ j).image π := by
  ext x
  simp only [mem_rightSet, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨π.symm x, ?_, Equiv.apply_symm_apply π x⟩
    simpa only [Equiv.Perm.mul_def, Equiv.symm_trans_apply] using hx
  · rintro ⟨y, hy, rfl⟩
    simpa only [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_apply_apply] using hy

/-- Left-multiplying a permutation by `π` maps `midSet` by `Finset.image π`. -/
theorem midSet_mul_left {n : ℕ} (π τ : Equiv.Perm (Fin n)) (i j : ℕ) :
    midSet (π * τ) i j = (midSet τ i j).image π := by
  ext x
  simp only [mem_midSet, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨π.symm x, ?_, Equiv.apply_symm_apply π x⟩
    simpa only [Equiv.Perm.mul_def, Equiv.symm_trans_apply] using hx
  · rintro ⟨y, hy, rfl⟩
    simpa only [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_apply_apply] using hy

/-- Left-multiplying a permutation by `π` maps `localWindow` elementwise by `π`. -/
theorem localWindow_mul_left {n : ℕ} (c : ℕ) (π τ : Equiv.Perm (Fin n)) (r : Fin n) :
    localWindow c (π * τ) r = (localWindow c τ r).map π := by
  rw [localWindow_eq_subperm, localWindow_eq_subperm]
  exact subperm_mul_left_of_le_lt π τ (Nat.sub_le r.val c) r.isLt

/-- Relabeling a decomposable objective `f` by a warm-start ordering `π` yields a decomposition
of `τ ↦ f (π * τ)`. -/
def Decomposition.relabel {n : ℕ} {α : Type*} [AddCommMonoid α]
    {f : Equiv.Perm (Fin n) → α} (d : Decomposition f) (π : Equiv.Perm (Fin n)) :
    Decomposition (fun τ ↦ f (π * τ)) where
  g i j L R l := d.g i j (L.image π) (R.image π) (l.map π)
  h L R S₁ S₂ := d.h (L.image π) (R.image π) (S₁.image π) (S₂.image π)
  root_eq τ := by
    simpa only [Finset.image_empty, ← subperm_full_mul_left] using d.root_eq (π * τ)
  split_eq τ i s j his hsj hjn := by
    simp only [← leftSet_mul_left, ← rightSet_mul_left, ← midSet_mul_left]
    rw [← subperm_mul_left_of_le_lt π τ (by omega) hjn,
      ← subperm_mul_left_of_le_lt π τ (by omega) (by omega),
      ← subperm_mul_left_of_le_lt π τ (by omega) hjn]
    exact d.split_eq (π * τ) i s j his hsj hjn

/-- Relabeling a `c`-local objective `f` by a warm-start ordering `π` yields a `c`-local
representation of `τ ↦ f (π * τ)`. -/
def CLocal.relabel {n c : ℕ} {α : Type*} [AddCommMonoid α]
    {f : Equiv.Perm (Fin n) → α} (loc : CLocal c f) (π : Equiv.Perm (Fin n)) :
    CLocal c (fun τ ↦ f (π * τ)) where
  cost r w := loc.cost r (w.map π)
  sum_eq τ := by
    simpa only [← localWindow_mul_left] using loc.sum_eq (π * τ)

/-- `τ` minimizes `fun τ ↦ f (π * τ)` iff `π * τ` minimizes `f`. -/
theorem isOptimalMin_mul_left_iff {n : ℕ} {α : Type*} [LE α]
    {f : Equiv.Perm (Fin n) → α} {π τ : Equiv.Perm (Fin n)} :
    IsOptimalMin (fun σ ↦ f (π * σ)) τ ↔ IsOptimalMin f (π * τ) := by
  rw [isOptimalMin_iff, isOptimalMin_iff]
  constructor
  · intro h σ
    simpa only [mul_inv_cancel_left] using h (π⁻¹ * σ)
  · intro h σ
    exact h (π * σ)

/-- `τ` maximizes `fun τ ↦ f (π * τ)` iff `π * τ` maximizes `f`. -/
theorem isOptimalMax_mul_left_iff {n : ℕ} {α : Type*} [LE α]
    {f : Equiv.Perm (Fin n) → α} {π τ : Equiv.Perm (Fin n)} :
    IsOptimalMax (fun σ ↦ f (π * σ)) τ ↔ IsOptimalMax f (π * τ) := by
  rw [isOptimalMax_iff, isOptimalMax_iff]
  constructor
  · intro h σ
    simpa only [mul_inv_cancel_left] using h (π⁻¹ * σ)
  · intro h σ
    exact h (π * σ)

/-! ### Lemma 1 (`lemma:polytime`): Warm-Start Reduction via NSWR -/

/-- Position-enhancement radius `k = ⌈nswrDisplacementBound n (α + 1) ε⌉` calibrated for high
probability `1 - n ^ (-α)` in Lemma 1 (`lemma:polytime`). -/
noncomputable def warmStartRadius (n : ℕ) (α ε : ℝ) : ℕ :=
  Nat.ceil (nswrDisplacementBound n (α + 1) ε)

/-- Explicit formula for `warmStartRadius`. -/
theorem warmStartRadius_eq (n : ℕ) (α ε : ℝ) :
    warmStartRadius n α ε = Nat.ceil (nswrDisplacementBound n (α + 1) ε) := by rfl

/-- Logarithmic upper bound `warmStartRadius n α ε ≤ (⌈1280 (α + 2) ε⁻⁴⌉ + 1) * Nat.log 2 n`
for all `n ≥ 2`, `α > 0`, and `ε > 0`. -/
theorem warmStartRadius_le_mul_log {n : ℕ} (hn : 2 ≤ n) {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) :
    warmStartRadius n α ε ≤
      (Nat.ceil (1280 * (α + 2) * ε⁻¹ ^ 4) + 1) * Nat.log 2 n := by
  have hlog2_pos : 1 ≤ Nat.log 2 n := by
    have : 2 ^ 1 ≤ n := by omega
    exact Nat.le_log_of_pow_le (by omega) this
  have hlogn_le : Real.log (n : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) := by
    have hlt_pow : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_lt : Real.log (n : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := by
      have h1 := Real.log_le_log hn_pos hlt_pow.le
      rwa [Real.log_pow] at h1
    have hlog2_le_one : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h2 := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hnat_ge : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hlog2_pos
    have h1 : ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2_le_one (by positivity)
    push_cast at hlog_lt h1
    linarith
  have hbound : nswrDisplacementBound n (α + 1) ε ≤
      ((Nat.ceil (1280 * (α + 2) * ε⁻¹ ^ 4) + 1) * Nat.log 2 n : ℕ) := by
    rw [nswrDisplacementBound_eq]
    have hcoeff : 0 ≤ 640 * (α + 1 + 1) * ε⁻¹ ^ 4 := by positivity
    have hstep1 : 640 * (α + 1 + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) ≤
        1280 * (α + 2) * ε⁻¹ ^ 4 * (Nat.log 2 n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlogn_le hcoeff
      linarith
    have hceil : 1280 * (α + 2) * ε⁻¹ ^ 4 ≤ (Nat.ceil (1280 * (α + 2) * ε⁻¹ ^ 4) : ℝ) :=
      Nat.le_ceil _
    have hstep2 : 1280 * (α + 2) * ε⁻¹ ^ 4 * (Nat.log 2 n : ℝ) ≤
        (Nat.ceil (1280 * (α + 2) * ε⁻¹ ^ 4) : ℝ) * (Nat.log 2 n : ℝ) :=
      mul_le_mul_of_nonneg_right hceil (by positivity)
    have hstep3 : (Nat.ceil (1280 * (α + 2) * ε⁻¹ ^ 4) : ℝ) * (Nat.log 2 n : ℝ) ≤
        (((Nat.ceil (1280 * (α + 2) * ε⁻¹ ^ 4) + 1) * Nat.log 2 n : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact hstep1.trans (hstep2.trans hstep3)
  rw [warmStartRadius_eq]
  exact Nat.ceil_le.mpr hbound

/-- Two-stage adaptive query program for Lemma 1 (`lemma:polytime`):
1. Run `nswrAlgProg n (α + 1) ε c` to obtain an `s`-optimal warm-start permutation `π`.
2. Call a `k`-position-enhanced solver `solve π (warmStartRadius n α ε)` on the reindexed
   objective `τ ↦ f (π * τ)` and return `π * τ`. -/
noncomputable def warmStartProg (n : ℕ) (α ε : ℝ) (c : CoinSpace n (bmLevels n (α + 1)))
    (solve : Equiv.Perm (Fin n) → ℕ → Equiv.Perm (Fin n)) :
    QueryProg n (Equiv.Perm (Fin n)) :=
  (nswrAlgProg n (α + 1) ε c).map fun π ↦ π * solve π (warmStartRadius n α ε)

/-- Deterministic `O(n log n)` query bound for `warmStartProg`. -/
theorem warmStartProg_maxQueries_le {n : ℕ} (hn : 2 ≤ n) {α ε : ℝ} (hα : 0 < α)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (c : CoinSpace n (bmLevels n (α + 1)))
    (solve : Equiv.Perm (Fin n) → ℕ → Equiv.Perm (Fin n)) :
    ((warmStartProg n α ε c solve).maxQueries : ℝ) ≤
      9000000 * (α + 2) * ε⁻¹ ^ 4 * (n : ℝ) * Real.log (n : ℝ) := by
  unfold warmStartProg
  rw [QueryProg.maxQueries_map]
  have h := nswrAlgProg_maxQueries_le hn (α := α + 1) (by linarith) hε0 hε1 c
  have heq : α + 1 + 1 = α + 2 := by ring
  rwa [heq] at h

/-- Joint high-probability warm-start guarantee: except with probability `≤ n ^ (-α)` under
`μ.prod (coinMeasure n (bmLevels n (α + 1)))`, the NSWR output `π` satisfies
`IsKClose (warmStartRadius n α ε) (π.symm * σStar)`. -/
theorem warmStart_isKClose_fail_prob_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {α ε : ℝ} {q : Ω → QueryMatrix n}
    (hmodel : IsNoisyPredictionModel μ σStar ε q) (hα : 0 < α) :
    (μ.prod (coinMeasure n (bmLevels n (α + 1)))).real
      {p : Ω × CoinSpace n (bmLevels n (α + 1)) |
        ¬IsKClose (warmStartRadius n α ε)
          (((nswrAlgProg n (α + 1) ε p.2).run (q p.1)).symm * σStar)} ≤
      (n : ℝ) ^ (-α) := by
  have : IsProbabilityMeasure μ := hmodel.isProb
  have : IsProbabilityMeasure (coinMeasure n (bmLevels n (α + 1))) := coinMeasure_isProb _ _
  set K := bmLevels n (α + 1)
  let E₁ : Set (Ω × CoinSpace n K) :=
    {p | ¬IsSOptimal (q p.1) ((nswrAlgProg n (α + 1) ε p.2).run (q p.1))}
  let E₂₀ : Set Ω :=
    {ω | ∃ π : Equiv.Perm (Fin n), IsSOptimal (q ω) π ∧
      nswrDisplacementBound n (α + 1) ε < (posDisplacement σStar π : ℝ)}
  let E₂ : Set (Ω × CoinSpace n K) := E₂₀ ×ˢ Set.univ
  have hsub : {p : Ω × CoinSpace n K |
        ¬IsKClose (warmStartRadius n α ε)
          (((nswrAlgProg n (α + 1) ε p.2).run (q p.1)).symm * σStar)} ⊆ E₁ ∪ E₂ := by
    intro ⟨ω, c⟩ hbad
    by_contra hgood
    rw [Set.mem_union, not_or] at hgood
    obtain ⟨hopt, hdisp⟩ := hgood
    simp only [E₁, Set.mem_ofPred_eq, not_not] at hopt
    simp only [E₂, E₂₀, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq,
      not_exists, not_and, not_lt] at hdisp
    have hleR : (posDisplacement σStar ((nswrAlgProg n (α + 1) ε c).run (q ω)) : ℝ) ≤
        nswrDisplacementBound n (α + 1) ε := hdisp _ hopt
    have hle : posDisplacement σStar ((nswrAlgProg n (α + 1) ε c).run (q ω)) ≤
        warmStartRadius n α ε := by
      rw [warmStartRadius_eq]
      exact_mod_cast hleR.trans (Nat.le_ceil _)
    exact hbad (posDisplacement_le_iff_isKClose.mp hle)
  have hhalf : (n : ℝ) ^ (-(α + 1)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-α) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have heq : (n : ℝ) ^ (-(α + 1)) = (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-α) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ (by norm_num) hn2
  have hE₁ : (μ.prod (coinMeasure n K)).real E₁ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-α) :=
    (nswrAlgProg_fail_prob_le hn hmodel (by linarith : 0 < α + 1)).trans hhalf
  have hE₂ : (μ.prod (coinMeasure n K)).real E₂ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-α) := by
    rw [MeasureTheory.measureReal_prod_prod, probReal_univ, mul_one]
    exact (nswr_max_displacement_bound hmodel (by linarith : 0 < α + 1) hn).trans hhalf
  calc (μ.prod (coinMeasure n K)).real _
      ≤ (μ.prod (coinMeasure n K)).real (E₁ ∪ E₂) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (μ.prod (coinMeasure n K)).real E₁ + (μ.prod (coinMeasure n K)).real E₂ :=
        measureReal_union_le _ _
    _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-α) + (1 / 2 : ℝ) * (n : ℝ) ^ (-α) := add_le_add hE₁ hE₂
    _ = (n : ℝ) ^ (-α) := by ring

/-- **Lemma 1 (`lemma:polytime`, minimization)**: if a `k`-position-enhanced solver `solve` solves
every reindexed instance `τ ↦ f (π * τ)` whenever it is `k`-position enhanced, then
`warmStartProg n α ε c solve` uses at most `9000000 * (α + 2) * ε⁻⁴ * n * log n` (`O(n log n)`)
prediction queries and finds an exact global minimizer of `f` except with probability at most
`n ^ (-α)`. -/
theorem lemma_polytime_min {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 2 ≤ n)
    {β : Type*} [LE β] {f : Equiv.Perm (Fin n) → β}
    {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {α ε : ℝ} {q : Ω → QueryMatrix n}
    (hopt : IsOptimalMin f σStar)
    (hmodel : IsNoisyPredictionModel μ σStar ε q) (hα : 0 < α)
    (solve : Equiv.Perm (Fin n) → ℕ → Equiv.Perm (Fin n))
    (hsolve : ∀ (π : Equiv.Perm (Fin n)) (k : ℕ),
      IsKPositionEnhancedMin (fun τ ↦ f (π * τ)) k →
      IsOptimalMin (fun τ ↦ f (π * τ)) (solve π k)) :
    (∀ c : CoinSpace n (bmLevels n (α + 1)),
      ((warmStartProg n α ε c solve).maxQueries : ℝ) ≤
        9000000 * (α + 2) * ε⁻¹ ^ 4 * (n : ℝ) * Real.log (n : ℝ)) ∧
    (μ.prod (coinMeasure n (bmLevels n (α + 1)))).real
      {p : Ω × CoinSpace n (bmLevels n (α + 1)) |
        ¬IsOptimalMin f ((warmStartProg n α ε p.2 solve).run (q p.1))} ≤
      (n : ℝ) ^ (-α) := by
  have : IsProbabilityMeasure μ := hmodel.isProb
  have : IsProbabilityMeasure (coinMeasure n (bmLevels n (α + 1))) := coinMeasure_isProb _ _
  refine ⟨fun c ↦ warmStartProg_maxQueries_le hn hα hmodel.eps_pos hmodel.eps_lt_half c solve, ?_⟩
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (warmStart_isKClose_fail_prob_le hn hmodel hα)
  intro ⟨ω, c⟩ hbad hk
  apply hbad
  unfold warmStartProg
  rw [QueryProg.run_map]
  set π := (nswrAlgProg n (α + 1) ε c).run (q ω)
  have hpe : IsKPositionEnhancedMin (fun τ ↦ f (π * τ)) (warmStartRadius n α ε) := by
    rw [isKPositionEnhancedMin_iff]
    refine ⟨π.symm * σStar, ?_, hk⟩
    rw [isOptimalMin_mul_left_iff]
    have hmul : π * (π.symm * σStar) = σStar := by ext x; simp
    rwa [hmul]
  exact isOptimalMin_mul_left_iff.mp (hsolve π (warmStartRadius n α ε) hpe)

/-- **Lemma 1 (`lemma:polytime`, maximization)**: exact dual of `lemma_polytime_min` for
maximization objectives `IsOptimalMax f`. -/
theorem lemma_polytime_max {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 2 ≤ n)
    {β : Type*} [LE β] {f : Equiv.Perm (Fin n) → β}
    {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {α ε : ℝ} {q : Ω → QueryMatrix n}
    (hopt : IsOptimalMax f σStar)
    (hmodel : IsNoisyPredictionModel μ σStar ε q) (hα : 0 < α)
    (solve : Equiv.Perm (Fin n) → ℕ → Equiv.Perm (Fin n))
    (hsolve : ∀ (π : Equiv.Perm (Fin n)) (k : ℕ),
      IsKPositionEnhancedMax (fun τ ↦ f (π * τ)) k →
      IsOptimalMax (fun τ ↦ f (π * τ)) (solve π k)) :
    (∀ c : CoinSpace n (bmLevels n (α + 1)),
      ((warmStartProg n α ε c solve).maxQueries : ℝ) ≤
        9000000 * (α + 2) * ε⁻¹ ^ 4 * (n : ℝ) * Real.log (n : ℝ)) ∧
    (μ.prod (coinMeasure n (bmLevels n (α + 1)))).real
      {p : Ω × CoinSpace n (bmLevels n (α + 1)) |
        ¬IsOptimalMax f ((warmStartProg n α ε p.2 solve).run (q p.1))} ≤
      (n : ℝ) ^ (-α) := by
  have : IsProbabilityMeasure μ := hmodel.isProb
  have : IsProbabilityMeasure (coinMeasure n (bmLevels n (α + 1))) := coinMeasure_isProb _ _
  refine ⟨fun c ↦ warmStartProg_maxQueries_le hn hα hmodel.eps_pos hmodel.eps_lt_half c solve, ?_⟩
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (warmStart_isKClose_fail_prob_le hn hmodel hα)
  intro ⟨ω, c⟩ hbad hk
  apply hbad
  unfold warmStartProg
  rw [QueryProg.run_map]
  set π := (nswrAlgProg n (α + 1) ε c).run (q ω)
  have hpe : IsKPositionEnhancedMax (fun τ ↦ f (π * τ)) (warmStartRadius n α ε) := by
    rw [isKPositionEnhancedMax_iff]
    refine ⟨π.symm * σStar, ?_, hk⟩
    rw [isOptimalMax_mul_left_iff]
    have hmul : π * (π.symm * σStar) = σStar := by ext x; simp
    rwa [hmul]
  exact isOptimalMax_mul_left_iff.mp (hsolve π (warmStartRadius n α ε) hpe)

/-- **Polynomial total work composition for Lemma 1 (`lemma:polytime`)**: whenever the
`k`-position-enhanced solver runs in polynomial time `solveWork n k ≤ C_s * n ^ E_s` for
`k = O(log n)`, the total operation count `nswrAlgOps + solveWork` is bounded by `C * n ^ E` for
constants `C, E` independent of `n` and the coin flips `c`. -/
theorem lemma_polytime_total_work_poly {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (solveWork : ℕ → ℕ → ℕ)
    (hpoly : ∀ d : ℕ, ∃ (C_s E_s : ℕ), ∀ {n k : ℕ}, 2 ≤ n → k ≤ d * Nat.log 2 n →
      solveWork n k ≤ C_s * n ^ E_s) :
    ∃ (C_tot E_tot : ℕ), ∀ {n : ℕ}, 2 ≤ n → ∀ c : CoinSpace n (bmLevels n (α + 1)),
      nswrAlgOps n (α + 1) ε c + solveWork n (warmStartRadius n α ε) ≤ C_tot * n ^ E_tot := by
  let d : ℕ := Nat.ceil (1280 * (α + 2) * ε⁻¹ ^ 4) + 1
  obtain ⟨C_s, E_s, hS⟩ := hpoly d
  let E_bm : ℕ := Nat.ceil (4100000 * (α + 2) * ε⁻¹ ^ 4)
  refine ⟨C_s + 1, max E_bm E_s, fun {n} hn c ↦ ?_⟩
  have hbm_real := nswrAlgOps_le hn (α := α + 1) (by linarith) hε0 hε1 c
  have heq : α + 1 + 1 = α + 2 := by ring
  rw [heq] at hbm_real
  have hbm_nat : nswrAlgOps n (α + 1) ε c ≤ n ^ E_bm := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hpow_le : (n : ℝ) ^ (4100000 * (α + 2) * ε⁻¹ ^ 4) ≤ (n : ℝ) ^ (E_bm : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil _)
    have h1 : (nswrAlgOps n (α + 1) ε c : ℝ) ≤ ((n ^ E_bm : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      exact hbm_real.trans hpow_le
    exact_mod_cast h1
  have hdp_nat : solveWork n (warmStartRadius n α ε) ≤ C_s * n ^ E_s :=
    hS hn (warmStartRadius_le_mul_log hn hα hε0)
  have h1 : n ^ E_bm ≤ n ^ max E_bm E_s := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : n ^ E_s ≤ n ^ max E_bm E_s := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  calc nswrAlgOps n (α + 1) ε c + solveWork n (warmStartRadius n α ε)
      ≤ 1 * n ^ max E_bm E_s + C_s * n ^ max E_bm E_s := by
        have hmul := Nat.mul_le_mul_left C_s h2
        omega
    _ = (C_s + 1) * n ^ max E_bm E_s := by ring

/-! ### Theorem 3 (`theo:main`): Decomposable and `c`-Local Permutation Problems -/

/-- End-to-end learning-augmented query program for decomposable minimization problems. -/
noncomputable def decompSolveMinProg {n : ℕ} {β : Type*} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedAddMonoid β] {f : Equiv.Perm (Fin n) → β} (d : Decomposition f)
    (α ε : ℝ) (c : CoinSpace n (bmLevels n (α + 1))) :
    QueryProg n (Equiv.Perm (Fin n)) :=
  warmStartProg n α ε c fun π k ↦ dpDecompMin (d.relabel π) k

/-- End-to-end learning-augmented query program for decomposable maximization problems. -/
noncomputable def decompSolveMaxProg {n : ℕ} {β : Type*} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedAddMonoid β] {f : Equiv.Perm (Fin n) → β} (d : Decomposition f)
    (α ε : ℝ) (c : CoinSpace n (bmLevels n (α + 1))) :
    QueryProg n (Equiv.Perm (Fin n)) :=
  warmStartProg n α ε c fun π k ↦ dpDecompMax (d.relabel π) k

/-- Total operation count (NSWR warm-start ops + balanced binary-tree DP evaluations) for
decomposable problems. -/
noncomputable def decompTotalOps (n : ℕ) (α ε : ℝ) (c : CoinSpace n (bmLevels n (α + 1))) : ℕ :=
  nswrAlgOps n (α + 1) ε c + dpDecompWork n (warmStartRadius n α ε) 0 (n - 1)

/-- **Theorem 3 (`theo:main`, decomposable minimization)**: for every `α > 0` and `ε ∈ (0, 1/2)`,
there exist constants `C_q > 0` and `C_t, E_t : ℕ` (independent of `n`, the objective `f`, and
the optimal solution `σStar`) such that for every `n ≥ 2` and every decomposable minimization
problem `d : Decomposition f` with noisy prediction queries around an optimal ordering `σStar`:
1. `decompSolveMinProg d α ε c` makes at most `C_q * n * Real.log n` (`O(n log n)`) queries.
2. Total work `decompTotalOps n α ε c` is at most `C_t * n ^ E_t` (polynomial time).
3. Under `μ.prod (coinMeasure n (bmLevels n (α + 1)))`, it returns an exact global minimizer of
   `f` except with probability at most `n ^ (-α)`. -/
theorem theo_main_decomp_min {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (C_q : ℝ) (C_t E_t : ℕ), 0 < C_q ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}, 2 ≤ n →
        ∀ {β : Type*} [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
          {f : Equiv.Perm (Fin n) → β} (d : Decomposition f)
          {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {q : Ω → QueryMatrix n},
          IsOptimalMin f σStar → IsNoisyPredictionModel μ σStar ε q →
          (∀ c : CoinSpace n (bmLevels n (α + 1)),
            ((decompSolveMinProg d α ε c).maxQueries : ℝ) ≤ C_q * (n : ℝ) * Real.log (n : ℝ)) ∧
          (∀ c : CoinSpace n (bmLevels n (α + 1)),
            decompTotalOps n α ε c ≤ C_t * n ^ E_t) ∧
          (μ.prod (coinMeasure n (bmLevels n (α + 1)))).real
            {p : Ω × CoinSpace n (bmLevels n (α + 1)) |
              ¬IsOptimalMin f ((decompSolveMinProg d α ε p.2).run (q p.1))} ≤
            (n : ℝ) ^ (-α) := by
  obtain ⟨C_t, E_t, hwork⟩ := lemma_polytime_total_work_poly hα hε0 hε1
    (fun n k ↦ dpDecompWork n k 0 (n - 1))
    (fun r ↦ ⟨4, 8 * r + 1, fun {n k} hn hk ↦ dpDecompWork_root_poly_of_log (by omega) hk⟩)
  refine ⟨9000000 * (α + 2) * ε⁻¹ ^ 4, C_t, E_t, by positivity, ?_⟩
  intro Ω _ n hn β _ _ _ f d μ σStar q hopt hmodel
  obtain ⟨hq, hprob⟩ := lemma_polytime_min hn hopt hmodel hα
    (fun π k ↦ dpDecompMin (d.relabel π) k)
    (fun π k hpe ↦ dpDecompMin_optimal (d.relabel π) k hpe)
  exact ⟨hq, fun c ↦ hwork hn c, hprob⟩

/-- **Theorem 3 (`theo:main`, decomposable maximization)**: exact dual of `theo_main_decomp_min`
for maximization objectives `IsOptimalMax f`. -/
theorem theo_main_decomp_max {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (C_q : ℝ) (C_t E_t : ℕ), 0 < C_q ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}, 2 ≤ n →
        ∀ {β : Type*} [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
          {f : Equiv.Perm (Fin n) → β} (d : Decomposition f)
          {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {q : Ω → QueryMatrix n},
          IsOptimalMax f σStar → IsNoisyPredictionModel μ σStar ε q →
          (∀ c : CoinSpace n (bmLevels n (α + 1)),
            ((decompSolveMaxProg d α ε c).maxQueries : ℝ) ≤ C_q * (n : ℝ) * Real.log (n : ℝ)) ∧
          (∀ c : CoinSpace n (bmLevels n (α + 1)),
            decompTotalOps n α ε c ≤ C_t * n ^ E_t) ∧
          (μ.prod (coinMeasure n (bmLevels n (α + 1)))).real
            {p : Ω × CoinSpace n (bmLevels n (α + 1)) |
              ¬IsOptimalMax f ((decompSolveMaxProg d α ε p.2).run (q p.1))} ≤
            (n : ℝ) ^ (-α) := by
  obtain ⟨C_t, E_t, hwork⟩ := lemma_polytime_total_work_poly hα hε0 hε1
    (fun n k ↦ dpDecompWork n k 0 (n - 1))
    (fun r ↦ ⟨4, 8 * r + 1, fun {n k} hn hk ↦ dpDecompWork_root_poly_of_log (by omega) hk⟩)
  refine ⟨9000000 * (α + 2) * ε⁻¹ ^ 4, C_t, E_t, by positivity, ?_⟩
  intro Ω _ n hn β _ _ _ f d μ σStar q hopt hmodel
  obtain ⟨hq, hprob⟩ := lemma_polytime_max hn hopt hmodel hα
    (fun π k ↦ dpDecompMax (d.relabel π) k)
    (fun π k hpe ↦ dpDecompMax_optimal (d.relabel π) k hpe)
  exact ⟨hq, fun c ↦ hwork hn c, hprob⟩

/-- End-to-end learning-augmented query program for `c`-local minimization problems. -/
noncomputable def cLocalSolveMinProg {n c₀ : ℕ} {β : Type*} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedAddMonoid β] {f : Equiv.Perm (Fin n) → β} (loc : CLocal c₀ f)
    (α ε : ℝ) (c : CoinSpace n (bmLevels n (α + 1))) :
    QueryProg n (Equiv.Perm (Fin n)) :=
  warmStartProg n α ε c fun π k ↦ dpLocalMin (loc.relabel π) k

/-- End-to-end learning-augmented query program for `c`-local maximization problems. -/
noncomputable def cLocalSolveMaxProg {n c₀ : ℕ} {β : Type*} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedAddMonoid β] {f : Equiv.Perm (Fin n) → β} (loc : CLocal c₀ f)
    (α ε : ℝ) (c : CoinSpace n (bmLevels n (α + 1))) :
    QueryProg n (Equiv.Perm (Fin n)) :=
  warmStartProg n α ε c fun π k ↦ dpLocalMax (loc.relabel π) k

/-- Total operation count (NSWR warm-start ops + `c`-local DP transitions) for `c`-local
problems. -/
noncomputable def cLocalTotalOps (n c₀ : ℕ) (α ε : ℝ) (c : CoinSpace n (bmLevels n (α + 1))) : ℕ :=
  nswrAlgOps n (α + 1) ε c + dpLocalWork n (warmStartRadius n α ε) c₀

/-- **Theorem 3 (`theo:main`, `c`-local minimization)**: for every window size `c₀ : ℕ`, `α > 0`,
and `ε ∈ (0, 1/2)`, there exist constants `C_q > 0` and `C_t, E_t : ℕ` (independent of `n`, `f`,
and `σStar`) such that for every `n ≥ 2` and every `c₀`-local minimization problem
`loc : CLocal c₀ f`, `cLocalSolveMinProg loc α ε c` makes `O(n log n)` queries, executes at most
`C_t * n ^ E_t` operations, and returns an exact global minimizer except with probability at most
`n ^ (-α)`. -/
theorem theo_main_cLocal_min (c₀ : ℕ) {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (C_q : ℝ) (C_t E_t : ℕ), 0 < C_q ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}, 2 ≤ n →
        ∀ {β : Type*} [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
          {f : Equiv.Perm (Fin n) → β} (loc : CLocal c₀ f)
          {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {q : Ω → QueryMatrix n},
          IsOptimalMin f σStar → IsNoisyPredictionModel μ σStar ε q →
          (∀ c : CoinSpace n (bmLevels n (α + 1)),
            ((cLocalSolveMinProg loc α ε c).maxQueries : ℝ) ≤ C_q * (n : ℝ) * Real.log (n : ℝ)) ∧
          (∀ c : CoinSpace n (bmLevels n (α + 1)),
            cLocalTotalOps n c₀ α ε c ≤ C_t * n ^ E_t) ∧
          (μ.prod (coinMeasure n (bmLevels n (α + 1)))).real
            {p : Ω × CoinSpace n (bmLevels n (α + 1)) |
              ¬IsOptimalMin f ((cLocalSolveMinProg loc α ε p.2).run (q p.1))} ≤
            (n : ℝ) ^ (-α) := by
  obtain ⟨C_t, E_t, hwork⟩ := lemma_polytime_total_work_poly hα hε0 hε1
    (fun n k ↦ dpLocalWork n k c₀)
    (fun r ↦ ⟨(2 * r + 1) ^ (c₀ + 1), 2 * r + c₀ + 2,
      fun {n k} hn hk ↦ dpLocalWork_poly_of_log (by omega) hk⟩)
  refine ⟨9000000 * (α + 2) * ε⁻¹ ^ 4, C_t, E_t, by positivity, ?_⟩
  intro Ω _ n hn β _ _ _ f loc μ σStar q hopt hmodel
  obtain ⟨hq, hprob⟩ := lemma_polytime_min hn hopt hmodel hα
    (fun π k ↦ dpLocalMin (loc.relabel π) k)
    (fun π k hpe ↦ dpLocalMin_optimal (loc.relabel π) k hpe)
  exact ⟨hq, fun c ↦ hwork hn c, hprob⟩

/-- **Theorem 3 (`theo:main`, `c`-local maximization)**: exact dual of `theo_main_cLocal_min` for
maximization objectives `IsOptimalMax f`. -/
theorem theo_main_cLocal_max (c₀ : ℕ) {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (C_q : ℝ) (C_t E_t : ℕ), 0 < C_q ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}, 2 ≤ n →
        ∀ {β : Type*} [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
          {f : Equiv.Perm (Fin n) → β} (loc : CLocal c₀ f)
          {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {q : Ω → QueryMatrix n},
          IsOptimalMax f σStar → IsNoisyPredictionModel μ σStar ε q →
          (∀ c : CoinSpace n (bmLevels n (α + 1)),
            ((cLocalSolveMaxProg loc α ε c).maxQueries : ℝ) ≤ C_q * (n : ℝ) * Real.log (n : ℝ)) ∧
          (∀ c : CoinSpace n (bmLevels n (α + 1)),
            cLocalTotalOps n c₀ α ε c ≤ C_t * n ^ E_t) ∧
          (μ.prod (coinMeasure n (bmLevels n (α + 1)))).real
            {p : Ω × CoinSpace n (bmLevels n (α + 1)) |
              ¬IsOptimalMax f ((cLocalSolveMaxProg loc α ε p.2).run (q p.1))} ≤
            (n : ℝ) ^ (-α) := by
  obtain ⟨C_t, E_t, hwork⟩ := lemma_polytime_total_work_poly hα hε0 hε1
    (fun n k ↦ dpLocalWork n k c₀)
    (fun r ↦ ⟨(2 * r + 1) ^ (c₀ + 1), 2 * r + c₀ + 2,
      fun {n k} hn hk ↦ dpLocalWork_poly_of_log (by omega) hk⟩)
  refine ⟨9000000 * (α + 2) * ε⁻¹ ^ 4, C_t, E_t, by positivity, ?_⟩
  intro Ω _ n hn β _ _ _ f loc μ σStar q hopt hmodel
  obtain ⟨hq, hprob⟩ := lemma_polytime_max hn hopt hmodel hα
    (fun π k ↦ dpLocalMax (loc.relabel π) k)
    (fun π k hpe ↦ dpLocalMax_optimal (loc.relabel π) k hpe)
  exact ⟨hq, fun c ↦ hwork hn c, hprob⟩

/-! ### Instantiations for All Five Section-3 Examples -/

/-- **Theorem 3 applied to Maximum Acyclic Subgraph** (Section 3.1). -/
theorem theo_main_maxAcyclic {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (C_q : ℝ) (C_t E_t : ℕ), 0 < C_q ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}, 2 ≤ n →
        ∀ (arc : Fin n → Fin n → Prop) [DecidableRel arc]
          {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {q : Ω → QueryMatrix n},
          IsOptimalMax (maxAcyclicObj arc) σStar → IsNoisyPredictionModel μ σStar ε q →
          (∀ c : CoinSpace n (bmLevels n (α + 1)),
            ((decompSolveMaxProg (decomposition_maxAcyclic arc) α ε c).maxQueries : ℝ) ≤
              C_q * (n : ℝ) * Real.log (n : ℝ)) ∧
          (∀ c : CoinSpace n (bmLevels n (α + 1)),
            decompTotalOps n α ε c ≤ C_t * n ^ E_t) ∧
          (μ.prod (coinMeasure n (bmLevels n (α + 1)))).real
            {p : Ω × CoinSpace n (bmLevels n (α + 1)) |
              ¬IsOptimalMax (maxAcyclicObj arc)
                ((decompSolveMaxProg (decomposition_maxAcyclic arc) α ε p.2).run (q p.1))} ≤
            (n : ℝ) ^ (-α) := by
  obtain ⟨C_q, C_t, E_t, hCq, hmain⟩ := theo_main_decomp_max hα hε0 hε1
  refine ⟨C_q, C_t, E_t, hCq, ?_⟩
  intro Ω _ n hn arc _ μ σStar q hopt hmodel
  exact hmain hn (decomposition_maxAcyclic arc) hopt hmodel

/-- **Theorem 3 applied to Minimum Linear Arrangement** (Section 3.1). -/
theorem theo_main_minLinearArrangement {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (C_q : ℝ) (C_t E_t : ℕ), 0 < C_q ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}, 2 ≤ n →
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
          {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {q : Ω → QueryMatrix n},
          IsOptimalMin (minLinearArrangementObj G) σStar → IsNoisyPredictionModel μ σStar ε q →
          (∀ c : CoinSpace n (bmLevels n (α + 1)),
            ((decompSolveMinProg (decomposition_minLinearArrangement G) α ε c).maxQueries : ℝ) ≤
              C_q * (n : ℝ) * Real.log (n : ℝ)) ∧
          (∀ c : CoinSpace n (bmLevels n (α + 1)),
            decompTotalOps n α ε c ≤ C_t * n ^ E_t) ∧
          (μ.prod (coinMeasure n (bmLevels n (α + 1)))).real
            {p : Ω × CoinSpace n (bmLevels n (α + 1)) |
              ¬IsOptimalMin (minLinearArrangementObj G)
                ((decompSolveMinProg (decomposition_minLinearArrangement G) α ε p.2).run
                  (q p.1))} ≤
            (n : ℝ) ^ (-α) := by
  obtain ⟨C_q, C_t, E_t, hCq, hmain⟩ := theo_main_decomp_min hα hε0 hε1
  refine ⟨C_q, C_t, E_t, hCq, ?_⟩
  intro Ω _ n hn G _ μ σStar q hopt hmodel
  exact hmain hn (decomposition_minLinearArrangement G) hopt hmodel

/-- **Theorem 3 applied to `1|prec|∑ C_j`** (Section 3.1). -/
theorem theo_main_completionTime {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (C_q : ℝ) (C_t E_t : ℕ), 0 < C_q ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}, 2 ≤ n →
        ∀ (p : Fin n → ℕ) (prec : Fin n → Fin n → Prop) [DecidableRel prec]
          {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {q : Ω → QueryMatrix n},
          IsOptimalMin (completionTimeObj p prec) σStar → IsNoisyPredictionModel μ σStar ε q →
          (∀ c : CoinSpace n (bmLevels n (α + 1)),
            ((decompSolveMinProg (decomposition_completionTime p prec) α ε c).maxQueries : ℝ) ≤
              C_q * (n : ℝ) * Real.log (n : ℝ)) ∧
          (∀ c : CoinSpace n (bmLevels n (α + 1)),
            decompTotalOps n α ε c ≤ C_t * n ^ E_t) ∧
          (μ.prod (coinMeasure n (bmLevels n (α + 1)))).real
            {r : Ω × CoinSpace n (bmLevels n (α + 1)) |
              ¬IsOptimalMin (completionTimeObj p prec)
                ((decompSolveMinProg (decomposition_completionTime p prec) α ε r.2).run
                  (q r.1))} ≤
            (n : ℝ) ^ (-α) := by
  obtain ⟨C_q, C_t, E_t, hCq, hmain⟩ := theo_main_decomp_min hα hε0 hε1
  refine ⟨C_q, C_t, E_t, hCq, ?_⟩
  intro Ω _ n hn p prec _ μ σStar q hopt hmodel
  exact hmain hn (decomposition_completionTime p prec) hopt hmodel

/-- **Theorem 3 applied to Open-Path TSP** (Section 3.2). -/
theorem theo_main_openTsp {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (C_q : ℝ) (C_t E_t : ℕ), 0 < C_q ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}, 2 ≤ n →
        ∀ (d : Fin n → Fin n → ℕ)
          {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {q : Ω → QueryMatrix n},
          IsOptimalMin (openTspObj d) σStar → IsNoisyPredictionModel μ σStar ε q →
          (∀ c : CoinSpace n (bmLevels n (α + 1)),
            ((cLocalSolveMinProg (cLocalPosIndep_openTsp d).toCLocal α ε c).maxQueries : ℝ) ≤
              C_q * (n : ℝ) * Real.log (n : ℝ)) ∧
          (∀ c : CoinSpace n (bmLevels n (α + 1)),
            cLocalTotalOps n 1 α ε c ≤ C_t * n ^ E_t) ∧
          (μ.prod (coinMeasure n (bmLevels n (α + 1)))).real
            {p : Ω × CoinSpace n (bmLevels n (α + 1)) |
              ¬IsOptimalMin (openTspObj d)
                ((cLocalSolveMinProg (cLocalPosIndep_openTsp d).toCLocal α ε p.2).run
                  (q p.1))} ≤
            (n : ℝ) ^ (-α) := by
  obtain ⟨C_q, C_t, E_t, hCq, hmain⟩ := theo_main_cLocal_min 1 hα hε0 hε1
  refine ⟨C_q, C_t, E_t, hCq, ?_⟩
  intro Ω _ n hn d μ σStar q hopt hmodel
  exact hmain hn (cLocalPosIndep_openTsp d).toCLocal hopt hmodel

/-- End-to-end learning-augmented query program for Cyclic TSP (Section 3.2), combining NSWR
warm-start with the `min (k + 1) n` start-pinned `1`-local DPs `dpCyclicTspMin`. -/
noncomputable def cyclicTspSolveProg {n : ℕ} (hn : 0 < n) (d : Fin n → Fin n → ℕ)
    (α ε : ℝ) (c : CoinSpace n (bmLevels n (α + 1))) :
    QueryProg n (Equiv.Perm (Fin n)) :=
  warmStartProg n α ε c fun π k ↦ dpCyclicTspMin hn (fun u v ↦ d (π u) (π v)) k

/-- Total operation count for Cyclic TSP (`nswrAlgOps` plus `(k + 1)` runs of the `1`-local DP). -/
noncomputable def cyclicTspTotalOps (n : ℕ) (α ε : ℝ)
    (c : CoinSpace n (bmLevels n (α + 1))) : ℕ :=
  nswrAlgOps n (α + 1) ε c +
    (warmStartRadius n α ε + 1) * dpLocalWork n (warmStartRadius n α ε) 1

/-- **Theorem 3 applied to Cyclic TSP** (Section 3.2). -/
theorem theo_main_cyclicTsp {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (C_q : ℝ) (C_t E_t : ℕ), 0 < C_q ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 2 ≤ n) (d : Fin n → Fin n → ℕ)
        {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {q : Ω → QueryMatrix n},
        IsOptimalMin (cyclicTspObj d) σStar → IsNoisyPredictionModel μ σStar ε q →
        (∀ c : CoinSpace n (bmLevels n (α + 1)),
          ((cyclicTspSolveProg (by omega) d α ε c).maxQueries : ℝ) ≤
            C_q * (n : ℝ) * Real.log (n : ℝ)) ∧
        (∀ c : CoinSpace n (bmLevels n (α + 1)),
          cyclicTspTotalOps n α ε c ≤ C_t * n ^ E_t) ∧
        (μ.prod (coinMeasure n (bmLevels n (α + 1)))).real
          {p : Ω × CoinSpace n (bmLevels n (α + 1)) |
            ¬IsOptimalMin (cyclicTspObj d)
              ((cyclicTspSolveProg (by omega) d α ε p.2).run (q p.1))} ≤
          (n : ℝ) ^ (-α) := by
  obtain ⟨C_t, E_t, hwork⟩ := lemma_polytime_total_work_poly hα hε0 hε1
    (fun n k ↦ (k + 1) * dpLocalWork n k 1)
    (fun r ↦ ⟨(r + 1) * (2 * r + 1) ^ 2, 2 * r + 4, fun {n k} hn hk ↦ by
      have hlog : Nat.log 2 n ≤ n := le_of_lt (Nat.log_lt_self 2 (by omega))
      have hk1 : k + 1 ≤ (r + 1) * n := by
        have : k ≤ r * n := hk.trans (Nat.mul_le_mul_left r hlog)
        nlinarith
      have hdp := dpLocalWork_poly_of_log (c := 1) (by omega) hk
      calc (k + 1) * dpLocalWork n k 1
          ≤ ((r + 1) * n) * ((2 * r + 1) ^ (1 + 1) * n ^ (2 * r + 1 + 2)) :=
            Nat.mul_le_mul hk1 hdp
        _ = (r + 1) * (2 * r + 1) ^ 2 * (n * n ^ (2 * r + 3)) := by ring
        _ = (r + 1) * (2 * r + 1) ^ 2 * n ^ (2 * r + 4) := by rw [← pow_succ']⟩)
  refine ⟨9000000 * (α + 2) * ε⁻¹ ^ 4, C_t, E_t, by positivity, ?_⟩
  intro Ω _ n hn d μ σStar q hopt hmodel
  have hrelabel : ∀ π : Equiv.Perm (Fin n),
      (fun τ ↦ cyclicTspObj d (π * τ)) = cyclicTspObj (fun u v ↦ d (π u) (π v)) := by
    intro π; funext τ; rw [cyclicTspObj_eq, cyclicTspObj_eq]; rfl
  obtain ⟨hq, hprob⟩ := lemma_polytime_min hn hopt hmodel hα
    (fun π k ↦ dpCyclicTspMin (by omega) (fun u v ↦ d (π u) (π v)) k)
    (fun π k hpe ↦ by
      rw [hrelabel π] at hpe ⊢
      exact dpCyclicTspMin_optimal (by omega) (fun u v ↦ d (π u) (π v)) k hpe)
  exact ⟨hq, fun c ↦ hwork hn c, hprob⟩

/-- **Theorem 3 applied to Keyword Auctions with Externalities** (Section 3.2). -/
theorem theo_main_keywordAuction (c₀ : ℕ) {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (C_q : ℝ) (C_t E_t : ℕ), 0 < C_q ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}, 2 ≤ n →
        ∀ (inst : KeywordAuctionInstance n c₀)
          {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {q : Ω → QueryMatrix n},
          IsOptimalMax (keywordAuctionWelfareSlot inst) σStar →
          IsNoisyPredictionModel μ σStar ε q →
          (∀ c : CoinSpace n (bmLevels n (α + 1)),
            ((cLocalSolveMaxProg (cLocal_keywordAuction inst) α ε c).maxQueries : ℝ) ≤
              C_q * (n : ℝ) * Real.log (n : ℝ)) ∧
          (∀ c : CoinSpace n (bmLevels n (α + 1)),
            cLocalTotalOps n c₀ α ε c ≤ C_t * n ^ E_t) ∧
          (μ.prod (coinMeasure n (bmLevels n (α + 1)))).real
            {p : Ω × CoinSpace n (bmLevels n (α + 1)) |
              ¬IsOptimalMax (keywordAuctionWelfareSlot inst)
                ((cLocalSolveMaxProg (cLocal_keywordAuction inst) α ε p.2).run (q p.1))} ≤
            (n : ℝ) ^ (-α) := by
  obtain ⟨C_q, C_t, E_t, hCq, hmain⟩ := theo_main_cLocal_max c₀ hα hε0 hε1
  refine ⟨C_q, C_t, E_t, hCq, ?_⟩
  intro Ω _ n hn inst μ σStar q hopt hmodel
  exact hmain hn (cLocal_keywordAuction inst) hopt hmodel

/-! ### Unconditional Non-Degenerate Intended-Domain Witnesses -/

/-- Biased Bernoulli(`3/4`) coin measure on `Bool`. -/
private noncomputable def biasedCoinMeasure : Measure Bool :=
  (3 / 4 : ENNReal) • Measure.dirac true + (1 / 4 : ENNReal) • Measure.dirac false

/-- Product probability space of independent biased pairwise comparisons on `UpperPair n`. -/
private noncomputable def bernoulliPairMeasure (n : ℕ) : Measure (UpperPair n → Bool) :=
  Measure.pi fun _ : UpperPair n ↦ biasedCoinMeasure

/-- Query matrix generated from independent correctness bits `ω : UpperPair n → Bool` relative
to a hidden permutation `σStar`. -/
private def qOfBits {n : ℕ} (σStar : Equiv.Perm (Fin n)) (ω : UpperPair n → Bool) :
    QueryMatrix n where
  val i j :=
    if hij : i < j then
      if σStar.symm i < σStar.symm j then
        if ω ⟨(i, j), hij⟩ then 1 else -1
      else
        if ω ⟨(i, j), hij⟩ then -1 else 1
    else if hji : j < i then
      if σStar.symm j < σStar.symm i then
        if ω ⟨(j, i), hji⟩ then -1 else 1
      else
        if ω ⟨(j, i), hji⟩ then 1 else -1
    else 0
  antisymm i j := by
    by_cases hij : i < j
    · have hji : ¬j < i := not_lt.mpr hij.le
      simp only [hij, hji, ↓reduceDIte]
      split_ifs <;> decide
    · by_cases hji : j < i
      · simp only [hij, hji, ↓reduceDIte]
        split_ifs <;> decide
      · simp only [hij, hji, ↓reduceDIte]; decide
  pm_one i j hne := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · simp only [hij, ↓reduceDIte]
      split_ifs <;> simp
    · have hij : ¬i < j := not_lt.mpr hji.le
      simp only [hij, hji, ↓reduceDIte]
      split_ifs <;> simp

/-- `bernoulliPairMeasure n` with `qOfBits σStar` satisfies `IsNoisyPredictionModel` with
`ε = 1 / 4` (correctness probability `3 / 4`) for every `n : ℕ` and every `σStar`. -/
private theorem isNoisyPredictionModel_bernoulli (n : ℕ) (σStar : Equiv.Perm (Fin n)) :
    IsNoisyPredictionModel (bernoulliPairMeasure n) σStar (1 / 4 : ℝ) (qOfBits σStar) := by
  have hcoin_prob : IsProbabilityMeasure biasedCoinMeasure := by
    refine ⟨?_⟩
    unfold biasedCoinMeasure
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [show (3 / 4 : ENNReal) + 1 / 4 = (3 + 1 : ENNReal) / 4 by rw [ENNReal.add_div]]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have hpi : IsProbabilityMeasure (bernoulliPairMeasure n) := by
    unfold bernoulliPairMeasure; infer_instance
  refine
    { isProb := hpi
      eps_pos := by norm_num
      eps_lt_half := by norm_num
      measurable_entry := fun _ _ ↦ Measurable.of_discrete
      prob_correct := ?_
      indep := ?_ }
  · intro i j hij
    have hne : σStar i ≠ σStar j := fun h ↦ hij.ne (σStar.injective h)
    have hcoin : biasedCoinMeasure {true} = (3 / 4 : ENNReal) := by
      unfold biasedCoinMeasure
      simp [Measure.dirac_apply' _ (MeasurableSet.singleton true)]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let r : UpperPair n := ⟨(σStar i, σStar j), hlt⟩
      have hset : {ω : UpperPair n → Bool | (qOfBits σStar ω).val (σStar i) (σStar j) = 1} =
          (Function.eval r : (UpperPair n → Bool) → Bool) ⁻¹' ({true} : Set Bool) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Function.eval,
          qOfBits, hlt, ↓reduceDIte, Equiv.symm_apply_apply, hij, r]
        cases ω ⟨(σStar i, σStar j), hlt⟩ <;> simp
      rw [hset, Measure.real, bernoulliPairMeasure,
        (measurePreserving_eval (fun _ : UpperPair n ↦ biasedCoinMeasure) r).measure_preimage
          (MeasurableSet.singleton true).nullMeasurableSet, hcoin]
      norm_num
    · let r : UpperPair n := ⟨(σStar j, σStar i), hgt⟩
      have hnot : ¬σStar i < σStar j := not_lt.mpr hgt.le
      have hnot_ij : ¬j < i := not_lt.mpr hij.le
      have hset : {ω : UpperPair n → Bool | (qOfBits σStar ω).val (σStar i) (σStar j) = 1} =
          (Function.eval r : (UpperPair n → Bool) → Bool) ⁻¹' ({true} : Set Bool) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Function.eval,
          qOfBits, hnot, hgt, ↓reduceDIte, Equiv.symm_apply_apply, hnot_ij, r]
        cases ω ⟨(σStar j, σStar i), hgt⟩ <;> simp
      rw [hset, Measure.real, bernoulliPairMeasure,
        (measurePreserving_eval (fun _ : UpperPair n ↦ biasedCoinMeasure) r).measure_preimage
          (MeasurableSet.singleton true).nullMeasurableSet, hcoin]
      norm_num
  · have hfn :
        (fun (p : UpperPair n) (ω : UpperPair n → Bool) ↦ (qOfBits σStar ω).val p.1.1 p.1.2) =
        fun (p : UpperPair n) (ω : UpperPair n → Bool) ↦
          (if σStar.symm p.1.1 < σStar.symm p.1.2 then fun b : Bool ↦ if b then (1 : ℤ) else -1
            else fun b : Bool ↦ if b then (-1 : ℤ) else 1) (ω p) := by
      funext ⟨⟨a, b⟩, hab⟩ ω
      simp only [qOfBits, hab, ↓reduceDIte]
      split_ifs <;> simp [*]
    rw [hfn]
    exact ProbabilityTheory.iIndepFun_pi fun p ↦ (Measurable.of_discrete).aemeasurable

/-- **Unconditional non-degenerate joint witness (Theorem 1, Theorem 2, Lemma 1, Theorem 3 for
decomposable Maximum Acyclic Subgraph)**: on `n = 4` with non-identity optimal ordering
`σStar = Equiv.swap 0 2`, `ε = 1 / 4`, and an explicit transitive tournament oriented along `σStar`
(non-constant objective taking values `6` at `σStar` and `< 6` at `1`), all hypotheses of
`theorem_mainbraverman`, `theorem_log`, `lemma_polytime_max`, and `theo_main_maxAcyclic` hold
jointly. -/
theorem nondegenerate_joint_witness_maxAcyclic :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (σStar : Equiv.Perm (Fin 4))
      (arc : Fin 4 → Fin 4 → Prop) (_ : DecidableRel arc) (q : Ω → QueryMatrix 4),
      σStar ≠ 1 ∧
      maxAcyclicObj arc 1 < maxAcyclicObj arc σStar ∧
      IsOptimalMax (maxAcyclicObj arc) σStar ∧
      IsNoisyPredictionModel μ σStar (1 / 4 : ℝ) q := by
  let σStar : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let arc : Fin 4 → Fin 4 → Prop := fun u v ↦ σStar.symm u < σStar.symm v
  have hne : σStar ≠ 1 := by
    intro h
    have := congrArg (fun π : Equiv.Perm (Fin 4) ↦ π 0) h
    simp [σStar] at this
  have hval_star : maxAcyclicObj arc σStar = 6 := by
    rw [maxAcyclicObj_eq]; decide
  have hval_one : maxAcyclicObj arc 1 < 6 := by
    rw [maxAcyclicObj_eq]; decide
  have hopt : IsOptimalMax (maxAcyclicObj arc) σStar := by
    rw [isOptimalMax_iff]
    intro τ
    rw [hval_star, maxAcyclicObj_eq]
    calc (∑ i : Fin 4, ∑ j : Fin 4 with i < j, if arc (τ i) (τ j) then 1 else 0)
        ≤ ∑ i : Fin 4, ∑ _j : Fin 4 with i < _j, (1 : ℕ) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs <;> omega
      _ = 6 := by decide
  exact ⟨UpperPair 4 → Bool, inferInstance, bernoulliPairMeasure 4, σStar, arc, inferInstance,
    qOfBits σStar, hne, hval_star ▸ hval_one, hopt, isNoisyPredictionModel_bernoulli 4 σStar⟩

/-- **Unconditional non-degenerate joint witness (Theorem 3 for `c`-local Open-Path & Cyclic
TSP)**: on `n = 4` with non-identity optimal ordering `σStar = Equiv.swap 0 2`, `ε = 1 / 4`, and
an explicit distance matrix with path length `3` along `σStar` and strictly larger cost at `1`,
all hypotheses of `theo_main_openTsp`, `theo_main_cyclicTsp`, and `theo_main_cLocal_min` hold
jointly. -/
theorem nondegenerate_joint_witness_tsp :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (σStar : Equiv.Perm (Fin 4))
      (d : Fin 4 → Fin 4 → ℕ) (q : Ω → QueryMatrix 4),
      σStar ≠ 1 ∧
      openTspObj d σStar < openTspObj d 1 ∧
      IsOptimalMin (openTspObj d) σStar ∧
      IsOptimalMin (cyclicTspObj d) σStar ∧
      IsNoisyPredictionModel μ σStar (1 / 4 : ℝ) q := by
  let σStar : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let d : Fin 4 → Fin 4 → ℕ := fun u v ↦
    if (σStar.symm u).val + 1 = (σStar.symm v).val ∨
       ((σStar.symm u).val = 3 ∧ (σStar.symm v).val = 0) then 1 else 5
  have hne : σStar ≠ 1 := by
    intro h
    have := congrArg (fun π : Equiv.Perm (Fin 4) ↦ π 0) h
    simp [σStar] at this
  have hopen_star : openTspObj d σStar = 3 := by rw [openTspObj_eq]; decide
  have hopen_one : 3 < openTspObj d 1 := by rw [openTspObj_eq]; decide
  have hopt_open : IsOptimalMin (openTspObj d) σStar := by
    rw [isOptimalMin_iff]
    intro τ
    rw [hopen_star, openTspObj_eq]
    calc 3 = ∑ r : Fin 4, if 0 < r.val then (1 : ℕ) else 0 := by decide
      _ ≤ ∑ r : Fin 4, if h : 0 < r.val then d (τ ⟨r.val - 1, by omega⟩) (τ r) else 0 := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        split_ifs
        · dsimp only [d]; split_ifs <;> omega
        · omega
  have hcyc_star : cyclicTspObj d σStar = 4 := by rw [cyclicTspObj_eq]; decide
  have hopt_cyc : IsOptimalMin (cyclicTspObj d) σStar := by
    rw [isOptimalMin_iff]
    intro τ
    rw [hcyc_star, cyclicTspObj_eq]
    calc 4 = ∑ _i : Fin 4, (1 : ℕ) := by decide
      _ ≤ ∑ i : Fin 4, d (τ i) (τ ⟨(i.val + 1) % 4, Nat.mod_lt _ (Fin.pos i)⟩) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        dsimp only [d]; split_ifs <;> omega
  exact ⟨UpperPair 4 → Bool, inferInstance, bernoulliPairMeasure 4, σStar, d, qOfBits σStar,
    hne, hopen_star ▸ hopen_one, hopt_open, hopt_cyc, isNoisyPredictionModel_bernoulli 4 σStar⟩

end Papers.arxiv_2502_00841
