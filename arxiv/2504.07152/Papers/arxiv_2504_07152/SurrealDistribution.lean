module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Roughan, "Evolutionary Generation
   of Random Surreal Numbers for Benchmarking", arXiv:2504.07152 (v1),
   https://arxiv.org/abs/2504.07152, DOI: https://doi.org/10.1145/3712255.3726584. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07152.GenerationStep
public import Papers.arxiv_2504_07152.SplittingIntegers

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Inverse-Prevalence Weighting, the Surreal Distribution, and Global Generation Convergence

Section 4.3 of Matthew Roughan, *"Evolutionary Generation of Random Surreal Numbers for
Benchmarking"* (`arXiv:2504.07152v1`), together with the `n = 1` finite-clade counterexample and
the concrete benchmark-regime verification, formalized under standard Lean axioms.

## Main declarations

- `invPrevalenceWeight`, `mul_invPrevalenceWeight`, `pmfCDF_weightedGenPMF_invPrevalenceWeight`,
  `mem_support_cladeListGenPMF_initialClade_iff`: inverse-prevalence weights `w_i = f_i / g_i`.
- `geomTarget`, `surrealWeight`, `hasSum_surrealWeight`, `surrealPMF`, `toReal_surrealPMF_zero`,
  `toReal_surrealPMF_succ`, `pmfCDF_surrealPMF`: geometric target `f_k = α ^ k` and `Su(λ, α)`.
- `surrealGenStep`, `surrealGenStep_of_forall_mem_support`, `surrealGenStep_surrealPMF`,
  `mem_support_iterate_surrealGenStep`, `parity_breaking_surrealGenStep`,
  `tendsto_pmfCDF_iterate_surrealGenStep`, `tendsto_toReal_iterate_surrealGenStep`,
  `surrealGenStep_fixedPoint_iff`: absorption, reachability, aperiodicity, and global convergence.
- `singleCladeGenStep`, `singleCladeStationaryPMF`, `singleCladeGenStep_stationary_iff`,
  `singleCladeGenStep_stationary_one_ne_surrealPMF`: `n = 1` finite-clade kernel and counterexample.
- `tendsto_surrealPMF_div_geomTail`, `benchmarkRegime_nonvacuous`: geometric tail asymptotic and
  joint verification in the `g0Max = 1, n = 4000, λ = 7 / 2, α = 4 / 5` benchmark regime.

## Source correspondence

- Section 4.3 (`paper.tex`, lines 451–547): inverse-prevalence weighting `w_i = f_i / g_i`
  (lines 466–476), geometric target `f_k = α ^ k` (line 479), Theorem 2 (`Su(λ, α)` PMF and CDF,
  lines 484–532), and geometric tail asymptotic (lines 533–535); Sections 5–6 benchmark regime
  (lines 559–605). For notes on the population (`n → ∞`) operator `surrealGenStep` versus fixed
  finite clade sizes (including the `n = 1` counterexample `singleCladeGenStep`), see
  `README.md#formalization-notes`.
-/

public noncomputable section

open scoped ENNReal NNReal Topology
universe u

namespace Papers.arxiv_2504_07152

open SetTheory ProbabilityTheory MeasureTheory Filter

/-! ### 1. Inverse-prevalence weighting and bounded-support parent generation CDF -/

/-- Inverse-prevalence generation weight `w_i = 0` when `g_i = 0` and `w_i = f_i / g_i` when
`g_i > 0`, sampling each active generation in proportion to `f_i` independent of prevalence. -/
def invPrevalenceWeight (f : ℕ → ℝ≥0) (g : PMF ℕ) (i : ℕ) : ℝ≥0 :=
  if (g i).toReal = 0 then 0 else f i / ⟨(g i).toReal, ENNReal.toReal_nonneg⟩
theorem invPrevalenceWeight_def (f : ℕ → ℝ≥0) (g : PMF ℕ) (i : ℕ) : invPrevalenceWeight f g i =
    if (g i).toReal = 0 then 0 else f i / ⟨(g i).toReal, ENNReal.toReal_nonneg⟩ := by rfl
private theorem toReal_pmf_eq_zero_iff (g : PMF ℕ) (i : ℕ) : (g i).toReal = 0 ↔ i ∉ g.support := by
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left (g.apply_ne_top i), PMF.mem_support_iff, not_not]
/-- Outside `g.support`, `invPrevalenceWeight f g` vanishes. -/
theorem invPrevalenceWeight_of_notMem_support (f : ℕ → ℝ≥0) {g : PMF ℕ} {i : ℕ}
    (hi : i ∉ g.support) : invPrevalenceWeight f g i = 0 := by
  simp [invPrevalenceWeight_def, (toReal_pmf_eq_zero_iff g i).mpr hi]
@[simp, grind =] theorem coe_invPrevalenceWeight (f : ℕ → ℝ≥0) (g : PMF ℕ) (i : ℕ) :
    (invPrevalenceWeight f g i : ℝ) = (f i : ℝ) / (g i).toReal := by
  rw [invPrevalenceWeight_def]; by_cases h0 : (g i).toReal = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]; rfl
/-- `invPrevalenceWeight f g i` is strictly positive iff `i ∈ g.support` and `0 < f i`. -/
theorem invPrevalenceWeight_pos_iff {f : ℕ → ℝ≥0} {g : PMF ℕ} {i : ℕ} :
    0 < invPrevalenceWeight f g i ↔ i ∈ g.support ∧ 0 < f i := by
  rw [← NNReal.coe_pos, coe_invPrevalenceWeight]; by_cases hi : i ∈ g.support
  · have hpos := ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hi) (g.apply_ne_top i)
    refine ⟨fun h ↦ ⟨hi, NNReal.coe_pos.mp ?_⟩, fun ⟨_, hf⟩ ↦ div_pos (NNReal.coe_pos.mpr hf) hpos⟩
    have hmul := mul_pos h hpos; rwa [div_mul_cancel₀ _ hpos.ne'] at hmul
  · simp [hi, (toReal_pmf_eq_zero_iff g i).mpr hi]
/-- Real-valued cancellation `(g i).toReal * invPrevalenceWeight f g i = f i` on `g.support`. -/
theorem toReal_mul_invPrevalenceWeight (f : ℕ → ℝ≥0) (g : PMF ℕ) (i : ℕ) :
    (g i).toReal * (invPrevalenceWeight f g i : ℝ) = g.support.indicator (fun k ↦ (f k : ℝ)) i := by
  rw [coe_invPrevalenceWeight]; by_cases hi : i ∈ g.support
  · rw [Set.indicator_of_mem hi,
      mul_div_cancel₀ _ fun hr ↦ ((toReal_pmf_eq_zero_iff g i).mp hr) hi]
  · rw [Set.indicator_of_notMem hi, (toReal_pmf_eq_zero_iff g i).mpr hi, zero_mul]
/-- In `ℝ≥0∞`, `g i * invPrevalenceWeight f g i` equals `f i` on `g.support` and `0` outside. -/
theorem mul_invPrevalenceWeight (f : ℕ → ℝ≥0) (g : PMF ℕ) (i : ℕ) :
    g i * (invPrevalenceWeight f g i : ℝ≥0∞) = g.support.indicator (fun k ↦ (f k : ℝ≥0∞)) i := by
  have hnt : g.support.indicator (fun k ↦ (f k : ℝ≥0∞)) i ≠ ∞ := by
    by_cases hi : i ∈ g.support <;> simp [hi, Set.indicator_of_mem, Set.indicator_of_notMem]
  refine (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (g.apply_ne_top i) ENNReal.coe_ne_top) hnt).mp ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_mul_invPrevalenceWeight]
  by_cases hi : i ∈ g.support <;> simp [hi, Set.indicator_of_mem, Set.indicator_of_notMem]
/-- If `f` is summable over `ℕ`, `∑' i, g i * invPrevalenceWeight f g i ≠ ∞` for every `g`. -/
theorem tsum_mul_invPrevalenceWeight_ne_top {f : ℕ → ℝ≥0}
    (hf : Summable fun i : ℕ ↦ (f i : ℝ)) (g : PMF ℕ) :
    (∑' i : ℕ, g i * (invPrevalenceWeight f g i : ℝ≥0∞)) ≠ ∞ := by
  have htop : (∑' i : ℕ, (f i : ℝ≥0∞)) ≠ ∞ := by
    rw [ENNReal.tsum_coe_eq (NNReal.summable_coe.mp hf).hasSum]; exact ENNReal.coe_ne_top
  exact ne_top_of_le_ne_top htop (tsum_le_tsum fun i ↦
    mul_invPrevalenceWeight f g i ▸ Set.indicator_le_self _ _ i)
/-- If `g.support` is bounded above by `gMax`, `∑' i, g i * w_i` is finite for every `f`. -/
theorem tsum_mul_invPrevalenceWeight_ne_top_of_le {g : PMF ℕ} {gMax : ℕ}
    (hg : ∀ i ∈ g.support, i ≤ gMax) (f : ℕ → ℝ≥0) :
    (∑' i : ℕ, g i * (invPrevalenceWeight f g i : ℝ≥0∞)) ≠ ∞ := by
  rw [tsum_eq_sum (s := Finset.range (gMax + 1)) fun i hi ↦ by
    rw [mul_invPrevalenceWeight]; exact Set.indicator_of_notMem
      (fun his ↦ hi (Finset.mem_range.mpr (Nat.lt_succ_of_le (hg i his)))) _]
  exact ENNReal.sum_ne_top.mpr fun i _ ↦ ENNReal.mul_ne_top (g.apply_ne_top i) ENNReal.coe_ne_top
/-- If some active generation `i ∈ g.support` has `0 < f i`, `∑' i, g i * w_i ≠ 0`. -/
theorem tsum_mul_invPrevalenceWeight_ne_zero {f : ℕ → ℝ≥0} {g : PMF ℕ}
    (hf : ∃ i ∈ g.support, 0 < f i) :
    (∑' i : ℕ, g i * (invPrevalenceWeight f g i : ℝ≥0∞)) ≠ 0 := by
  obtain ⟨i, hi, hfi⟩ := hf
  refine ne_of_gt (lt_of_lt_of_le ?_ (le_tsum (fun j ↦ g j * (invPrevalenceWeight f g j : ℝ≥0∞)) i))
  rw [mul_invPrevalenceWeight, Set.indicator_of_mem hi]; exact ENNReal.coe_pos.mpr hfi
/-- When `g.support = {0, …, gMax}`, inverse-prevalence weighting gives cumulative parent
generation CDF `Z_k = (∑_{i = 0}^k f_i) / (∑_{i = 0}^{gMax} f_i)` for all `k ≤ gMax`. -/
theorem pmfCDF_weightedGenPMF_invPrevalenceWeight {f : ℕ → ℝ≥0} {g : PMF ℕ} {gMax : ℕ}
    (hg : ∀ i, i ∈ g.support ↔ i ≤ gMax)
    (hw0 : (∑' i : ℕ, g i * (invPrevalenceWeight f g i : ℝ≥0∞)) ≠ 0)
    (hwt : (∑' i : ℕ, g i * (invPrevalenceWeight f g i : ℝ≥0∞)) ≠ ∞)
    {k : ℕ} (hk : k ≤ gMax) :
    pmfCDF (weightedGenPMF g (invPrevalenceWeight f g) hw0 hwt) k =
      (∑ i ∈ Finset.range (k + 1), (f i : ℝ)) / (∑ i ∈ Finset.range (gMax + 1), (f i : ℝ)) := by
  rw [pmfCDF_weightedGenPMF]; simp_rw [toReal_mul_invPrevalenceWeight]; congr 1
  · exact Finset.sum_congr rfl fun i hi ↦
      Set.indicator_of_mem ((hg i).mpr (by have := Finset.mem_range.mp hi; omega)) _
  · rw [tsum_eq_sum (s := Finset.range (gMax + 1)) fun i hi ↦ Set.indicator_of_notMem
      (fun his ↦ hi (Finset.mem_range.mpr (Nat.lt_succ_of_le ((hg i).mp his)))) _]
    exact Finset.sum_congr rfl fun i hi ↦
      Set.indicator_of_mem ((hg i).mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) _
/-- The empirical generation support of `initialClade g0Max` is `{i : ℕ | i ≤ g0Max}`. -/
theorem mem_support_cladeListGenPMF_initialClade_iff (g0Max i : ℕ) :
    i ∈ (cladeListGenPMF (initialClade g0Max : List PGame.{u}) (initialClade_ne_nil g0Max)).support
      ↔ i ≤ g0Max := by
  rw [mem_support_cladeListGenPMF_iff]
  refine ⟨fun ⟨x, hx, hgx⟩ ↦ hgx ▸ generation_le_of_mem_initialClade hx, fun hi ↦ ?_⟩
  exact ⟨dali (i : Dyadic),
    mem_initialClade_iff.mpr ⟨(i : Dyadic), by rwa [Dyadic.surrealBirthday_natCast], rfl⟩,
    by rw [generation_dali, Dyadic.surrealBirthday_natCast]⟩

/-! ### 2. Geometric target `f_k = α ^ k` and the surreal distribution `Su(λ, α)` -/

/-- Geometric target generation profile `f_k = α ^ k`. -/
def geomTarget (alpha : ℝ≥0) (k : ℕ) : ℝ≥0 := alpha ^ k
theorem geomTarget_def (alpha : ℝ≥0) (k : ℕ) : geomTarget alpha k = alpha ^ k := by rfl
@[simp, grind =] theorem coe_geomTarget (alpha : ℝ≥0) (k : ℕ) :
    (geomTarget alpha k : ℝ) = (alpha : ℝ) ^ k := NNReal.coe_pow alpha k
/-- For `0 < alpha`, every generation weight `geomTarget alpha k` is strictly positive. -/
theorem geomTarget_pos {alpha : ℝ≥0} (halpha0 : 0 < alpha) (k : ℕ) : 0 < geomTarget alpha k :=
  pow_pos halpha0 k
/-- For `alpha < 1`, the geometric series `k ↦ (geomTarget alpha k : ℝ)` sums to `(1 - α)⁻¹`. -/
theorem hasSum_geomTarget {alpha : ℝ≥0} (halpha1 : alpha < 1) :
    HasSum (fun k : ℕ ↦ (geomTarget alpha k : ℝ)) (1 - (alpha : ℝ))⁻¹ := by
  simp_rw [coe_geomTarget]
  exact hasSum_geometric_of_lt_one alpha.coe_nonneg (by exact_mod_cast halpha1)
/-- Summability of `k ↦ (geomTarget alpha k : ℝ)` for `alpha < 1`. -/
theorem summable_geomTarget {alpha : ℝ≥0} (halpha1 : alpha < 1) :
    Summable fun k : ℕ ↦ (geomTarget alpha k : ℝ) := (hasSum_geomTarget halpha1).summable
/-- For `0 < alpha`, total inverse-prevalence weight under `geomTarget alpha` is nonzero. -/
theorem geomTarget_invPrevalence_ne_zero {alpha : ℝ≥0} (halpha0 : 0 < alpha) (g : PMF ℕ) :
    (∑' i : ℕ, g i * (invPrevalenceWeight (geomTarget alpha) g i : ℝ≥0∞)) ≠ 0 :=
  let ⟨i, hi⟩ := g.support_nonempty
  tsum_mul_invPrevalenceWeight_ne_zero ⟨i, hi, geomTarget_pos halpha0 i⟩
/-- For `alpha < 1`, total inverse-prevalence weight under `geomTarget alpha` is finite. -/
theorem geomTarget_invPrevalence_ne_top {alpha : ℝ≥0} (halpha1 : alpha < 1) (g : PMF ℕ) :
    (∑' i : ℕ, g i * (invPrevalenceWeight (geomTarget alpha) g i : ℝ≥0∞)) ≠ ∞ :=
  tsum_mul_invPrevalenceWeight_ne_top (summable_geomTarget halpha1) g
/-- Every nonempty clade `C` has a member with positive `geomTarget` weight when `0 < alpha`. -/
theorem exists_pos_invPrevalenceWeight_geomTarget {alpha : ℝ≥0} (halpha0 : 0 < alpha)
    {C : List PGame.{u}} (hC : C ≠ []) :
    ∃ x ∈ C, 0 < invPrevalenceWeight (geomTarget alpha) (cladeListGenPMF C hC) (generation x) :=
  ⟨C.head hC, List.head_mem hC, invPrevalenceWeight_pos_iff.mpr
    ⟨mem_support_cladeListGenPMF_iff.mpr ⟨C.head hC, List.head_mem hC, rfl⟩,
      geomTarget_pos halpha0 _⟩⟩
private theorem one_sub_mul_geom_sum (a : ℝ) :
    ∀ k : ℕ, (1 - a) * (∑ i ∈ Finset.range (k + 1), a ^ i) = 1 - a ^ (k + 1)
  | 0 => by simp
  | k + 1 => by rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum a k]; ring
/-- When every generation `i : ℕ` lies in `g.support` and `alpha < 1`, the weighted parent
generation CDF satisfies `Z_k = (1 - α) ∑_{i = 0}^k α ^ i` and `Z_k = 1 - α ^ (k + 1)`. -/
theorem pmfCDF_weightedGenPMF_geomTarget {alpha : ℝ≥0} (halpha1 : alpha < 1) {g : PMF ℕ}
    (hg : ∀ i : ℕ, i ∈ g.support)
    (hw0 : (∑' i : ℕ, g i * (invPrevalenceWeight (geomTarget alpha) g i : ℝ≥0∞)) ≠ 0)
    (hwt : (∑' i : ℕ, g i * (invPrevalenceWeight (geomTarget alpha) g i : ℝ≥0∞)) ≠ ∞) (k : ℕ) :
    pmfCDF (weightedGenPMF g (invPrevalenceWeight (geomTarget alpha) g) hw0 hwt) k =
        (1 - (alpha : ℝ)) * (∑ i ∈ Finset.range (k + 1), (alpha : ℝ) ^ i) ∧
      pmfCDF (weightedGenPMF g (invPrevalenceWeight (geomTarget alpha) g) hw0 hwt) k =
        1 - (alpha : ℝ) ^ (k + 1) := by
  have h1 : pmfCDF (weightedGenPMF g (invPrevalenceWeight (geomTarget alpha) g) hw0 hwt) k =
      (1 - (alpha : ℝ)) * (∑ i ∈ Finset.range (k + 1), (alpha : ℝ) ^ i) := by
    rw [pmfCDF_weightedGenPMF]
    have hterm : (fun i : ℕ ↦ (g i).toReal * (invPrevalenceWeight (geomTarget alpha) g i : ℝ)) =
        fun i : ℕ ↦ (alpha : ℝ) ^ i := funext fun i ↦ by
      rw [toReal_mul_invPrevalenceWeight, Set.indicator_of_mem (hg i), coe_geomTarget]
    simp_rw [hterm]
    rw [(hasSum_geometric_of_lt_one alpha.coe_nonneg (by exact_mod_cast halpha1)).tsum_eq,
      div_inv_eq_mul, mul_comm]
  exact ⟨h1, h1.trans (one_sub_mul_geom_sum (alpha : ℝ) k)⟩
/-- Point mass function `ℕ → ℝ≥0∞` of `Su(λ, α)`: `e ^ (-λ)` at `0` and
`e ^ (-λ α ^ (k + 1)) - e ^ (-λ α ^ k)` at `k + 1`. -/
def surrealWeight (lam alpha : ℝ≥0) : ℕ → ℝ≥0∞
  | 0 => ENNReal.ofReal (Real.exp (-(lam : ℝ)))
  | k + 1 => ENNReal.ofReal
      (Real.exp (-(lam : ℝ) * (alpha : ℝ) ^ (k + 1)) - Real.exp (-(lam : ℝ) * (alpha : ℝ) ^ k))
@[simp, grind =] theorem surrealWeight_zero (lam alpha : ℝ≥0) :
    surrealWeight lam alpha 0 = ENNReal.ofReal (Real.exp (-(lam : ℝ))) := by rfl
@[simp, grind =] theorem surrealWeight_succ (lam alpha : ℝ≥0) (k : ℕ) :
    surrealWeight lam alpha (k + 1) = ENNReal.ofReal (Real.exp (-(lam : ℝ) * (alpha : ℝ) ^ (k + 1))
      - Real.exp (-(lam : ℝ) * (alpha : ℝ) ^ k)) := by rfl
private theorem surreal_diff_nonneg (lam : ℝ≥0) {alpha : ℝ≥0} (halpha : alpha ≤ 1) (k : ℕ) : 0 ≤
    Real.exp (-(lam : ℝ) * (alpha : ℝ) ^ (k + 1)) - Real.exp (-(lam : ℝ) * (alpha : ℝ) ^ k) := by
  have hpow : (alpha : ℝ) ^ (k + 1) ≤ (alpha : ℝ) ^ k :=
    pow_le_pow_of_le_one alpha.coe_nonneg (by exact_mod_cast halpha) (Nat.le_succ k)
  have hl : (0 : ℝ) ≤ (lam : ℝ) := lam.coe_nonneg
  exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
private theorem sum_range_surrealWeight (lam : ℝ≥0) {alpha : ℝ≥0} (halpha : alpha ≤ 1) :
    ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), surrealWeight lam alpha i =
      ENNReal.ofReal (Real.exp (-(lam : ℝ) * (alpha : ℝ) ^ k))
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_range_surrealWeight lam halpha k, surrealWeight_succ,
      ← ENNReal.ofReal_add (Real.exp_nonneg _) (surreal_diff_nonneg lam halpha k), add_sub_cancel]
/-- Telescoping normalization `HasSum (surrealWeight lam alpha) 1` for `alpha < 1`. -/
theorem hasSum_surrealWeight (lam alpha : ℝ≥0) (halpha : alpha < 1) :
    HasSum (surrealWeight lam alpha) 1 := by
  rw [ENNReal.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
  simp_rw [sum_range_surrealWeight lam halpha.le]
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one alpha.coe_nonneg (by exact_mod_cast halpha)
  have hmul : Tendsto (fun k : ℕ ↦ -(lam : ℝ) * (alpha : ℝ) ^ k) atTop (𝓝 0) := by
    have h := hpow.const_mul (-(lam : ℝ)); rwa [mul_zero] at h
  have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-(lam : ℝ) * (alpha : ℝ) ^ k)) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hmul; rwa [Real.exp_zero] at h
  have hof := ENNReal.tendsto_ofReal hexp; rwa [ENNReal.ofReal_one] at hof
/-- The surreal distribution `Su(λ, α)` on `ℕ` for `lam : ℝ≥0` and `alpha < 1`. -/
def surrealPMF (lam alpha : ℝ≥0) (halpha : alpha < 1) : PMF ℕ :=
  ⟨surrealWeight lam alpha, hasSum_surrealWeight lam alpha halpha⟩
theorem surrealPMF_def (lam alpha : ℝ≥0) (halpha : alpha < 1) : surrealPMF lam alpha halpha =
    ⟨surrealWeight lam alpha, hasSum_surrealWeight lam alpha halpha⟩ := by rfl
@[simp, grind =] theorem surrealPMF_zero (lam alpha : ℝ≥0) (halpha : alpha < 1) :
    surrealPMF lam alpha halpha 0 = ENNReal.ofReal (Real.exp (-(lam : ℝ))) := by rfl
@[simp, grind =] theorem surrealPMF_succ (lam alpha : ℝ≥0) (halpha : alpha < 1) (k : ℕ) :
    surrealPMF lam alpha halpha (k + 1) = ENNReal.ofReal (Real.exp (-(lam : ℝ) *
      (alpha : ℝ) ^ (k + 1)) - Real.exp (-(lam : ℝ) * (alpha : ℝ) ^ k)) := by rfl
/-- Real-valued probability mass `e ^ (-λ)` of `surrealPMF` at generation `0`. -/
theorem toReal_surrealPMF_zero (lam alpha : ℝ≥0) (halpha : alpha < 1) :
    (surrealPMF lam alpha halpha 0).toReal = Real.exp (-(lam : ℝ)) := by
  rw [surrealPMF_zero, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
/-- Real-valued probability mass `e ^ (-λ α ^ (k + 1)) - e ^ (-λ α ^ k)` of `surrealPMF`. -/
theorem toReal_surrealPMF_succ (lam alpha : ℝ≥0) (halpha : alpha < 1) (k : ℕ) :
    (surrealPMF lam alpha halpha (k + 1)).toReal =
      Real.exp (-(lam : ℝ) * (alpha : ℝ) ^ (k + 1)) - Real.exp (-(lam : ℝ) * (alpha : ℝ) ^ k) := by
  rw [surrealPMF_succ, ENNReal.toReal_ofReal (surreal_diff_nonneg lam halpha.le k)]
/-- Closed-form CDF `Prob{g(x) ≤ k} = e ^ (-λ α ^ k)` of `surrealPMF`. -/
theorem pmfCDF_surrealPMF (lam alpha : ℝ≥0) (halpha : alpha < 1) (k : ℕ) :
    pmfCDF (surrealPMF lam alpha halpha) k = Real.exp (-(lam : ℝ) * (alpha : ℝ) ^ k) := by
  induction k with
  | zero => rw [pmfCDF_zero, toReal_surrealPMF_zero, pow_zero, mul_one]
  | succ m ih => rw [pmfCDF_succ, ih, toReal_surrealPMF_succ, add_sub_cancel]
/-- For `0 < lam` and `0 < alpha < 1`, `pmfCDF (surrealPMF lam alpha halpha1)` is `StrictMono`. -/
theorem strictMono_pmfCDF_surrealPMF {lam alpha : ℝ≥0} (hlam : 0 < lam) (halpha0 : 0 < alpha)
    (halpha1 : alpha < 1) : StrictMono (pmfCDF (surrealPMF lam alpha halpha1)) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [pmfCDF_surrealPMF, pmfCDF_surrealPMF, Real.exp_lt_exp]
  have hpow : (alpha : ℝ) ^ (k + 1) < (alpha : ℝ) ^ k := pow_lt_pow_right_of_lt_one₀
    (by exact_mod_cast halpha0) (by exact_mod_cast halpha1) (Nat.lt_succ_self k)
  have hl : (0 : ℝ) < (lam : ℝ) := NNReal.coe_pos.mpr hlam
  nlinarith
/-- For `0 < lam` and `0 < alpha < 1`, `surrealPMF` has full support `ℕ`. -/
theorem mem_support_surrealPMF {lam alpha : ℝ≥0} (hlam : 0 < lam) (halpha0 : 0 < alpha)
    (halpha1 : alpha < 1) (k : ℕ) : k ∈ (surrealPMF lam alpha halpha1).support := by
  cases k with
  | zero =>
    rw [PMF.mem_support_iff, surrealPMF_zero, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  | succ m =>
    have hlt := strictMono_pmfCDF_surrealPMF hlam halpha0 halpha1 (Nat.lt_succ_self m)
    rw [← sub_pos, pmfCDF_sub_pmfCDF] at hlt
    exact (PMF.mem_support_iff _ _).mpr fun h0 ↦ by simp [h0] at hlt

/-! ### 3. Stationarity, reachability, aperiodicity, and global convergence -/

/-- Population-level generation evolution operator under `Poisson(λ)` parent counts and
inverse-prevalence geometric weighting `w_i = α ^ i / g_i` for `0 < α < 1`. -/
def surrealGenStep (lam alpha : ℝ≥0) (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (g : PMF ℕ) :
    PMF ℕ := populationGenStepPMF lam g (invPrevalenceWeight (geomTarget alpha) g)
  (geomTarget_invPrevalence_ne_zero halpha0 g) (geomTarget_invPrevalence_ne_top halpha1 g)
theorem surrealGenStep_def (lam alpha : ℝ≥0) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (g : PMF ℕ) : surrealGenStep lam alpha halpha0 halpha1 g =
      populationGenStepPMF lam g (invPrevalenceWeight (geomTarget alpha) g)
        (geomTarget_invPrevalence_ne_zero halpha0 g)
        (geomTarget_invPrevalence_ne_top halpha1 g) := by rfl
/-- Pushing `numericOffspringPMF` under inverse-prevalence geometric weighting forward by
`generation` coincides with `surrealGenStep` on `cladeListGenPMF C hC`. -/
theorem map_generation_numericOffspringPMF_eq_surrealGenStep (lam : ℝ≥0) {alpha : ℝ≥0}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (Ds : (np : ℕ) → PMF (Fin (np + 1)))
    {C : List PGame.{u}} (hC : C ≠ []) (hCS : ∀ x ∈ C, PGame.IsShort x)
    (hw : ∃ x ∈ C, 0 < invPrevalenceWeight (geomTarget alpha) (cladeListGenPMF C hC)
      (generation x)) :
    (numericOffspringPMF (poissonParentPMF lam) Ds C
        (invPrevalenceWeight (geomTarget alpha) (cladeListGenPMF C hC)) hw).map generation =
      surrealGenStep lam alpha halpha0 halpha1 (cladeListGenPMF C hC) := by
  rw [map_generation_numericOffspringPMF_eq_populationGenStepPMF _ _ hC hCS, surrealGenStep_def]
/-- One-step exact absorption on full support: if every `k : ℕ` belongs to `g.support`, a single
application of `surrealGenStep` yields `surrealPMF lam alpha halpha1`. -/
theorem surrealGenStep_of_forall_mem_support (lam alpha : ℝ≥0) (halpha0 : 0 < alpha)
    (halpha1 : alpha < 1) {g : PMF ℕ} (hg : ∀ k : ℕ, k ∈ g.support) :
    surrealGenStep lam alpha halpha0 halpha1 g = surrealPMF lam alpha halpha1 := by
  refine pmf_eq_of_pmfCDF_eq fun k ↦ ?_
  rw [surrealGenStep_def, pmfCDF_surrealPMF]
  cases k with
  | zero => rw [pmfCDF_populationGenStepPMF_zero, pow_zero, mul_one]
  | succ m =>
    rw [pmfCDF_populationGenStepPMF_succ, (pmfCDF_weightedGenPMF_geomTarget halpha1 hg _ _ m).2]
    congr 1; ring
private theorem surrealGenStep_zero_left (alpha : ℝ≥0) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (g : PMF ℕ) : surrealGenStep 0 alpha halpha0 halpha1 g = surrealPMF 0 alpha halpha1 := by
  refine pmf_eq_of_pmfCDF_eq fun k ↦ ?_; rw [surrealGenStep_def, pmfCDF_surrealPMF]
  cases k <;> [rw [pmfCDF_populationGenStepPMF_zero]; rw [pmfCDF_populationGenStepPMF_succ]]
    <;> simp
/-- The surreal distribution `surrealPMF` is a stationary fixed point of `surrealGenStep`. -/
theorem surrealGenStep_surrealPMF (lam alpha : ℝ≥0) (halpha0 : 0 < alpha) (halpha1 : alpha < 1) :
    surrealGenStep lam alpha halpha0 halpha1 (surrealPMF lam alpha halpha1) =
      surrealPMF lam alpha halpha1 := by
  by_cases hlam0 : lam = 0
  · subst hlam0; exact surrealGenStep_zero_left alpha halpha0 halpha1 _
  · exact surrealGenStep_of_forall_mem_support lam alpha halpha0 halpha1
      (mem_support_surrealPMF (pos_iff_ne_zero.mpr hlam0) halpha0 halpha1)
/-- Generation `0` always lies in the support of `surrealGenStep` (via `n_p = 0` insertions). -/
theorem zero_mem_support_surrealGenStep (lam alpha : ℝ≥0) (halpha0 : 0 < alpha)
    (halpha1 : alpha < 1) (g : PMF ℕ) :
    0 ∈ (surrealGenStep lam alpha halpha0 halpha1 g).support := by
  rw [surrealGenStep_def]; exact zero_mem_support_populationGenStepPMF _ _ _ _ _
/-- For `0 < lam`, `k + 1` belongs to `(surrealGenStep lam alpha halpha0 halpha1 g).support` iff
`k ∈ g.support`. -/
theorem succ_mem_support_surrealGenStep_iff {lam alpha : ℝ≥0} (hlam : 0 < lam)
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (g : PMF ℕ) (k : ℕ) :
    k + 1 ∈ (surrealGenStep lam alpha halpha0 halpha1 g).support ↔ k ∈ g.support := by
  rw [surrealGenStep_def, mem_support_populationGenStepPMF_succ_iff hlam,
    mem_support_weightedGenPMF_iff, invPrevalenceWeight_pos_iff]
  exact ⟨fun h ↦ h.1, fun hk ↦ ⟨hk, hk, geomTarget_pos halpha0 k⟩⟩
/-- Reachability and absence of periodicity: for `0 < lam`, `0 < alpha < 1`, and any `g₀ : PMF ℕ`,
every generation `k < t` lies in `((surrealGenStep lam alpha halpha0 halpha1)^[t] g₀).support`. -/
theorem mem_support_iterate_surrealGenStep {lam alpha : ℝ≥0} (hlam : 0 < lam)
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (g₀ : PMF ℕ) :
    ∀ (t k : ℕ), k < t → k ∈ ((surrealGenStep lam alpha halpha0 halpha1)^[t] g₀).support
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | t + 1, 0, _ => by
    rw [Function.iterate_succ_apply']; exact zero_mem_support_surrealGenStep _ _ halpha0 halpha1 _
  | t + 1, k + 1, hk => by
    rw [Function.iterate_succ_apply', succ_mem_support_surrealGenStep_iff hlam halpha0 halpha1]
    exact mem_support_iterate_surrealGenStep hlam halpha0 halpha1 g₀ t k (Nat.lt_of_succ_lt_succ hk)
/-- If `g₀` is supported on odd generations, one `surrealGenStep` is supported on even generations,
while for `0 < lam` the two-step iterate contains both `0` and `1`, breaking parity periodicity. -/
theorem parity_breaking_surrealGenStep {lam alpha : ℝ≥0} (hlam : 0 < lam)
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) {g₀ : PMF ℕ} (hodd : ∀ k ∈ g₀.support, Odd k) :
    (∀ k ∈ (surrealGenStep lam alpha halpha0 halpha1 g₀).support, Even k) ∧
      0 ∈ ((surrealGenStep lam alpha halpha0 halpha1)^[2] g₀).support ∧
      1 ∈ ((surrealGenStep lam alpha halpha0 halpha1)^[2] g₀).support := by
  refine ⟨fun k hk ↦ ?_,
    mem_support_iterate_surrealGenStep hlam halpha0 halpha1 g₀ 2 0 (by decide),
    mem_support_iterate_surrealGenStep hlam halpha0 halpha1 g₀ 2 1 (by decide)⟩
  cases k with
  | zero => exact ⟨0, rfl⟩
  | succ m =>
    exact (hodd m ((succ_mem_support_surrealGenStep_iff hlam halpha0 halpha1 g₀ m).mp hk)).add_one
/-- Global CDF convergence: for any `lam : ℝ≥0`, `0 < alpha < 1`, initial generation distribution
`g₀ : PMF ℕ`, and `k : ℕ`, `pmfCDF (surrealGenStep^[t] g₀) k → e ^ (-λ α ^ k)` as `t → ∞`. -/
theorem tendsto_pmfCDF_iterate_surrealGenStep (lam alpha : ℝ≥0) (halpha0 : 0 < alpha)
    (halpha1 : alpha < 1) (g₀ : PMF ℕ) (k : ℕ) :
    Tendsto (fun t : ℕ ↦ pmfCDF ((surrealGenStep lam alpha halpha0 halpha1)^[t] g₀) k)
      atTop (𝓝 (Real.exp (-(lam : ℝ) * (alpha : ℝ) ^ k))) := by
  let F := surrealGenStep lam alpha halpha0 halpha1
  by_cases hlam0 : lam = 0
  · subst hlam0; rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun s ↦ ?_)
    dsimp only; symm; rw [Function.iterate_succ_apply', surrealGenStep_zero_left, pmfCDF_surrealPMF]
  · have hlam : 0 < lam := pos_iff_ne_zero.mpr hlam0
    rw [← tendsto_add_atTop_iff_nat 1]
    cases k with
    | zero =>
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun s ↦ ?_)
      dsimp only; symm; rw [Function.iterate_succ_apply', surrealGenStep_def,
        pmfCDF_populationGenStepPMF_zero, pow_zero, mul_one]
    | succ m =>
      let term : ℕ → ℕ → ℝ := fun s i ↦
        (((F^[s] g₀) i).toReal * (invPrevalenceWeight (geomTarget alpha) (F^[s] g₀) i : ℝ))
      let D : ℕ → ℝ := fun s ↦ ∑' i : ℕ, term s i
      have hterm_le : ∀ s i, term s i ≤ (alpha : ℝ) ^ i := fun s i ↦ by
        dsimp only [term]; rw [toReal_mul_invPrevalenceWeight]
        by_cases hi : i ∈ (F^[s] g₀).support
        · rw [Set.indicator_of_mem hi, coe_geomTarget]
        · rw [Set.indicator_of_notMem hi]; exact pow_nonneg alpha.coe_nonneg i
      have hterm_nn : ∀ s i, 0 ≤ term s i := fun s i ↦
        mul_nonneg ENNReal.toReal_nonneg (NNReal.coe_nonneg _)
      have hterm_eq : ∀ {s i}, i < s → term s i = (alpha : ℝ) ^ i := fun {s i} his ↦ by
        dsimp only [term]; rw [toReal_mul_invPrevalenceWeight,
          Set.indicator_of_mem (mem_support_iterate_surrealGenStep hlam halpha0 halpha1 g₀ s i his),
          coe_geomTarget]
      have hgeom := hasSum_geometric_of_lt_one alpha.coe_nonneg (by exact_mod_cast halpha1)
      have hD_lim : Tendsto D atTop (𝓝 (1 - (alpha : ℝ))⁻¹) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hgeom.tendsto_sum_nat tendsto_const_nhds
          (fun s ↦ ?_) (fun s ↦ ?_)
        · have hs_sum := Summable.of_nonneg_of_le (hterm_nn s) (hterm_le s) hgeom.summable
          exact (Finset.sum_congr rfl fun i hi ↦
            (hterm_eq (Finset.mem_range.mp hi)).symm).trans_le
            (hs_sum.sum_le_tsum (Finset.range s) fun i _ ↦ hterm_nn s i)
        · exact ((Summable.of_nonneg_of_le (hterm_nn s) (hterm_le s) hgeom.summable).tsum_le_tsum
            (hterm_le s) hgeom.summable).trans_eq hgeom.tsum_eq
      have hinv_ne : ((1 - (alpha : ℝ))⁻¹ : ℝ) ≠ 0 :=
        inv_ne_zero (sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast halpha1)))
      let S : ℝ := ∑ i ∈ Finset.range (m + 1), (alpha : ℝ) ^ i
      have hZ_lim : Tendsto (fun s : ℕ ↦
          pmfCDF (weightedGenPMF (F^[s] g₀) (invPrevalenceWeight (geomTarget alpha) (F^[s] g₀))
            (geomTarget_invPrevalence_ne_zero halpha0 (F^[s] g₀))
            (geomTarget_invPrevalence_ne_top halpha1 (F^[s] g₀))) m)
          atTop (𝓝 (1 - (alpha : ℝ) ^ (m + 1))) := by
        have heq : S / (1 - (alpha : ℝ))⁻¹ = 1 - (alpha : ℝ) ^ (m + 1) := by
          rw [div_inv_eq_mul, mul_comm]; exact one_sub_mul_geom_sum (alpha : ℝ) m
        refine (heq ▸ tendsto_const_nhds.div hD_lim hinv_ne).congr'
          (eventually_atTop.mpr ⟨m + 1, fun s hs ↦ ?_⟩)
        dsimp only; symm; rw [pmfCDF_weightedGenPMF]; congr 1
        exact Finset.sum_congr rfl fun i hi ↦ hterm_eq (lt_of_lt_of_le (Finset.mem_range.mp hi) hs)
      have harg : (lam : ℝ) * (1 - (alpha : ℝ) ^ (m + 1) - 1) =
          -(lam : ℝ) * (alpha : ℝ) ^ (m + 1) := by ring
      refine (harg ▸ (Real.continuous_exp.tendsto _).comp
        ((hZ_lim.sub tendsto_const_nhds).const_mul (lam : ℝ))).congr'
        (Eventually.of_forall fun s ↦ ?_)
      dsimp only [Function.comp_apply]; symm
      rw [Function.iterate_succ_apply', surrealGenStep_def, pmfCDF_populationGenStepPMF_succ]
/-- Global PMF convergence: for any `lam : ℝ≥0`, `0 < alpha < 1`, `g₀ : PMF ℕ`, and `k : ℕ`,
`((surrealGenStep^[t] g₀) k).toReal → (surrealPMF lam alpha halpha1 k).toReal` as `t → ∞`. -/
theorem tendsto_toReal_iterate_surrealGenStep (lam alpha : ℝ≥0) (halpha0 : 0 < alpha)
    (halpha1 : alpha < 1) (g₀ : PMF ℕ) (k : ℕ) :
    Tendsto (fun t : ℕ ↦ (((surrealGenStep lam alpha halpha0 halpha1)^[t] g₀) k).toReal)
      atTop (𝓝 ((surrealPMF lam alpha halpha1 k).toReal)) := by
  cases k with
  | zero =>
    simpa only [pmfCDF_zero, toReal_surrealPMF_zero, pow_zero, mul_one] using
      tendsto_pmfCDF_iterate_surrealGenStep lam alpha halpha0 halpha1 g₀ 0
  | succ m =>
    simpa only [pmfCDF_sub_pmfCDF, toReal_surrealPMF_succ] using
      (tendsto_pmfCDF_iterate_surrealGenStep lam alpha halpha0 halpha1 g₀ (m + 1)).sub
        (tendsto_pmfCDF_iterate_surrealGenStep lam alpha halpha0 halpha1 g₀ m)
/-- Uniqueness of the stationary generation distribution: `g` is a fixed point of `surrealGenStep`
if and only if `g = surrealPMF lam alpha halpha1`. -/
theorem surrealGenStep_fixedPoint_iff (lam alpha : ℝ≥0) (halpha0 : 0 < alpha)
    (halpha1 : alpha < 1) (g : PMF ℕ) :
    surrealGenStep lam alpha halpha0 halpha1 g = g ↔ g = surrealPMF lam alpha halpha1 := by
  refine ⟨fun hg ↦ ?_, fun h ↦ h ▸ surrealGenStep_surrealPMF lam alpha halpha0 halpha1⟩
  ext k; refine (ENNReal.toReal_eq_toReal_iff' (g.apply_ne_top k)
    ((surrealPMF lam alpha halpha1).apply_ne_top k)).mp ?_
  have hc : Tendsto (fun t : ℕ ↦ (((surrealGenStep lam alpha halpha0 halpha1)^[t] g) k).toReal)
      atTop (𝓝 (g k).toReal) := by simpa only [Function.iterate_fixed hg] using tendsto_const_nhds
  exact tendsto_nhds_unique hc (tendsto_toReal_iterate_surrealGenStep lam alpha halpha0 halpha1 g k)

/-! ### 4. Finite-population `n = 1` counterexample -/

/-- Empirical generation distribution of `[x]` equals `PMF.pure (generation x)`. -/
theorem cladeListGenPMF_singleton (x : PGame.{u}) :
    cladeListGenPMF [x] (List.cons_ne_nil x []) = PMF.pure (generation x) := by
  ext k; rw [cladeListGenPMF_apply, PMF.pure_apply]
  simp only [List.length_singleton, Nat.cast_one, inv_one, mul_one]
  by_cases hk : k = generation x
  · subst hk; simp
  · simp [hk, Ne.symm hk]
private theorem weightedGenPMF_pure (K : ℕ) (w : ℕ → ℝ≥0)
    (hw0 : (∑' i : ℕ, PMF.pure K i * (w i : ℝ≥0∞)) ≠ 0)
    (hwt : (∑' i : ℕ, PMF.pure K i * (w i : ℝ≥0∞)) ≠ ∞) :
    weightedGenPMF (PMF.pure K) w hw0 hwt = PMF.pure K := by
  have hsum : (∑' i : ℕ, PMF.pure K i * (w i : ℝ≥0∞)) = (w K : ℝ≥0∞) := by
    rw [tsum_eq_single K fun i hi ↦ by simp [PMF.pure_apply, hi]]; simp
  have hwK0 : (w K : ℝ≥0∞) ≠ 0 := hsum ▸ hw0
  ext k; rw [weightedGenPMF_apply, hsum, PMF.pure_apply]
  by_cases hk : k = K
  · subst hk; simp [ENNReal.mul_inv_cancel hwK0 ENNReal.coe_ne_top]
  · simp [hk]
private theorem weightedGenPMF_eq_pure_of_eq {g : PMF ℕ} {K : ℕ} (hg : g = PMF.pure K)
    (w : ℕ → ℝ≥0) (hw0 : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ 0)
    (hwt : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ ∞) :
    weightedGenPMF g w hw0 hwt = PMF.pure K := by subst hg; exact weightedGenPMF_pure K w hw0 hwt
/-- Exact `n = 1` finite-clade generation Markov kernel: from a singleton clade of generation `K`,
jumps to `0` with probability `e ^ (-λ)` and to `K + 1` with probability `1 - e ^ (-λ)`. -/
def singleCladeGenStep (lam : ℝ≥0) (K : ℕ) : PMF ℕ :=
  populationGenStepPMF lam (PMF.pure K) (Function.const ℕ 1)
    (by rw [tsum_eq_single K fun i hi ↦ by simp [PMF.pure_apply, hi]]; simp)
    (by rw [tsum_eq_single K fun i hi ↦ by simp [PMF.pure_apply, hi]]; simp)
theorem singleCladeGenStep_def (lam : ℝ≥0) (K : ℕ) : singleCladeGenStep lam K =
    populationGenStepPMF lam (PMF.pure K) (Function.const ℕ 1)
      (by rw [tsum_eq_single K fun i hi ↦ by simp [PMF.pure_apply, hi]]; simp)
      (by rw [tsum_eq_single K fun i hi ↦ by simp [PMF.pure_apply, hi]]; simp) := by rfl
/-- On `PMF.pure K`, `surrealGenStep` coincides with `singleCladeGenStep lam K` for all `alpha`. -/
theorem surrealGenStep_pure_eq_singleCladeGenStep (lam alpha : ℝ≥0) (halpha0 : 0 < alpha)
    (halpha1 : alpha < 1) (K : ℕ) :
    surrealGenStep lam alpha halpha0 halpha1 (PMF.pure K) = singleCladeGenStep lam K := by
  rw [surrealGenStep_def, singleCladeGenStep_def, populationGenStepPMF_def,
    populationGenStepPMF_def, weightedGenPMF_pure, weightedGenPMF_pure]
private theorem isShort_of_mem_singleton {x y : PGame.{u}} [PGame.IsShort x]
    (hy : y ∈ ([x] : List PGame.{u})) : PGame.IsShort y := by
  simp only [List.mem_singleton] at hy; subst hy; infer_instance
/-- Pushing `cladeStepPMF 1 (poissonParentPMF lam) Ds [x] w hw` forward by the clade member's
generation equals `singleCladeGenStep lam (generation x)` for any short `x` and positive weight. -/
theorem map_generation_cladeStepPMF_one_eq_singleCladeGenStep (lam : ℝ≥0)
    (Ds : (np : ℕ) → PMF (Fin (np + 1))) (x : PGame.{u}) [PGame.IsShort x] (w : ℕ → ℝ≥0)
    (hw : ∃ y ∈ ([x] : List PGame.{u}), 0 < w (generation y)) :
    (cladeStepPMF 1 (poissonParentPMF lam) Ds [x] w hw).map (fun C' ↦ generation (C' 0)) =
      singleCladeGenStep lam (generation x) := by
  have hev : ∀ p : PMF PGame.{u}, (iidVecPMF p 1).map (fun C' : Fin 1 → PGame.{u} ↦ C' 0) = p :=
    fun p ↦ by
      rw [iidVecPMF_succ, iidVecPMF_zero, PMF.map_bind]
      simp_rw [show ∀ y : PGame.{u}, (((PMF.pure Fin.elim0).map (Fin.cons y)).map
        fun C' : Fin 1 → PGame.{u} ↦ C' 0) = PMF.pure y from
        fun y ↦ by rw [PMF.pure_map, PMF.pure_map]; rfl]
      exact PMF.bind_pure p
  have hm : (cladeStepPMF 1 (poissonParentPMF lam) Ds [x] w hw).map (fun C' ↦ generation (C' 0)) =
      (offspringPMF (poissonParentPMF lam) Ds [x] w hw).map generation := by
    rw [cladeStepPMF_def,
      show (fun C' : Fin 1 → PGame.{u} ↦ generation (C' 0)) = generation ∘ fun C' ↦ C' 0 from rfl,
      ← PMF.map_comp, hev]
  rw [hm, map_generation_offspringPMF_eq_populationGenStepPMF _ _ (List.cons_ne_nil x [])
    (fun _ ↦ isShort_of_mem_singleton), singleCladeGenStep_def, populationGenStepPMF_def,
    populationGenStepPMF_def, weightedGenPMF_eq_pure_of_eq (cladeListGenPMF_singleton x),
    weightedGenPMF_pure]
/-- Pushing tie-safe `numericCladeStepPMF 1` on `[x]` forward by the clade member's generation
equals `singleCladeGenStep lam (generation x)` for any short `x` and positive weight. -/
theorem map_generation_numericCladeStepPMF_one_eq_singleCladeGenStep (lam : ℝ≥0)
    (Ds : (np : ℕ) → PMF (Fin (np + 1))) (x : PGame.{u}) [PGame.IsShort x] (w : ℕ → ℝ≥0)
    (hw : ∃ y ∈ ([x] : List PGame.{u}), 0 < w (generation y)) :
    (numericCladeStepPMF 1 (poissonParentPMF lam) Ds [x] w hw).map (fun C' ↦ generation (C' 0)) =
      singleCladeGenStep lam (generation x) := by
  have hm := congrArg (PMF.map (fun u : Fin 1 → ℕ ↦ u 0))
    (map_generation_comp_numericCladeStepPMF_eq 1 (poissonParentPMF lam) Ds
      (fun _ ↦ isShort_of_mem_singleton) w hw)
  simp only [PMF.map_comp] at hm
  exact hm.trans (map_generation_cladeStepPMF_one_eq_singleCladeGenStep lam Ds x w hw)
private theorem pmfCDF_pure (K j : ℕ) : pmfCDF (PMF.pure K) j = if K ≤ j then 1 else 0 := by
  rw [pmfCDF_def]; by_cases hKj : K ≤ j
  · simp only [hKj, ↓reduceIte]
    rw [Finset.sum_eq_single K (fun i _ hi ↦ by simp [PMF.pure_apply, hi])
      (fun hK ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hKj)) hK)]; simp
  · simp only [hKj, ↓reduceIte]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [PMF.pure_apply, show i ≠ K by have := Finset.mem_range.mp hi; omega]
private theorem pmfCDF_singleCladeGenStep (lam : ℝ≥0) (K m : ℕ) :
    pmfCDF (singleCladeGenStep lam K) m = if K < m then 1 else Real.exp (-(lam : ℝ)) := by
  rw [singleCladeGenStep_def]; cases m with
  | zero => rw [pmfCDF_populationGenStepPMF_zero]; simp
  | succ j =>
    rw [pmfCDF_populationGenStepPMF_succ, weightedGenPMF_pure, pmfCDF_pure]
    by_cases hKj : K ≤ j
    · simp [hKj, Nat.lt_succ_of_le hKj]
    · simp only [hKj, show ¬ K < j + 1 by omega, ↓reduceIte]; congr 1; ring
/-- Probability of resetting to generation `0` under `singleCladeGenStep` is `e ^ (-λ)`. -/
@[simp, grind =] theorem singleCladeGenStep_zero (lam : ℝ≥0) (K : ℕ) :
    singleCladeGenStep lam K 0 = ENNReal.ofReal (Real.exp (-(lam : ℝ))) := by
  rw [singleCladeGenStep_def, populationGenStepPMF_zero]
/-- Probability of advancing from `K` to `K + 1` under `singleCladeGenStep` is `1 - e ^ (-λ)`. -/
@[simp, grind =] theorem singleCladeGenStep_succ_self (lam : ℝ≥0) (K : ℕ) :
    singleCladeGenStep lam K (K + 1) = ENNReal.ofReal (1 - Real.exp (-(lam : ℝ))) := by
  have hle : Real.exp (-(lam : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [lam.coe_nonneg])
  refine (ENNReal.toReal_eq_toReal_iff' ((singleCladeGenStep lam K).apply_ne_top _)
    ENNReal.ofReal_ne_top).mp ?_
  rw [← pmfCDF_sub_pmfCDF, pmfCDF_singleCladeGenStep, pmfCDF_singleCladeGenStep]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
/-- `singleCladeGenStep lam K` assigns mass `0` to every generation `m ∉ {0, K + 1}`. -/
theorem singleCladeGenStep_of_ne (lam : ℝ≥0) {K m : ℕ} (hm0 : m ≠ 0) (hmK : m ≠ K + 1) :
    singleCladeGenStep lam K m = 0 := by
  cases m with
  | zero => exact absurd rfl hm0
  | succ j =>
    have hjK : j ≠ K := fun h ↦ hmK (congrArg Nat.succ h)
    have htr : (singleCladeGenStep lam K (j + 1)).toReal = 0 := by
      rw [← pmfCDF_sub_pmfCDF, pmfCDF_singleCladeGenStep, pmfCDF_singleCladeGenStep]
      rcases lt_trichotomy K j with hlt | rfl | hgt
      · simp [Nat.lt_succ_of_lt hlt, hlt]
      · exact absurd rfl hjK
      · simp [show ¬ K < j + 1 by omega, show ¬ K < j by omega]
    exact ((ENNReal.toReal_eq_zero_iff _).mp htr).resolve_right
      ((singleCladeGenStep lam K).apply_ne_top _)
/-- Normalization `HasSum = 1` for the geometric weights `e ^ (-λ) * (1 - e ^ (-λ)) ^ k`. -/
theorem hasSum_singleCladeStationaryWeight (lam : ℝ≥0) : HasSum (fun k : ℕ ↦
    ENNReal.ofReal (Real.exp (-(lam : ℝ)) * (1 - Real.exp (-(lam : ℝ))) ^ k)) 1 := by
  set p : ℝ := Real.exp (-(lam : ℝ)); have hp0 : 0 < p := Real.exp_pos _
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [lam.coe_nonneg]))
  have hreal : HasSum (fun k : ℕ ↦ p * (1 - p) ^ k) 1 := by
    have hg := (hasSum_geometric_of_lt_one h1p (by linarith)).mul_left p
    rwa [show 1 - (1 - p) = p by ring, mul_inv_cancel₀ hp0.ne'] at hg
  rw [ENNReal.hasSum_iff_tendsto_nat]
  simp_rw [show ∀ n : ℕ, (∑ i ∈ Finset.range n, ENNReal.ofReal (p * (1 - p) ^ i)) =
      ENNReal.ofReal (∑ i ∈ Finset.range n, p * (1 - p) ^ i) from fun n ↦
    (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg hp0.le (pow_nonneg h1p i)).symm]
  have hof := ENNReal.tendsto_ofReal hreal.tendsto_sum_nat; rwa [ENNReal.ofReal_one] at hof
/-- Stationary geometric distribution `Geom(e ^ (-λ))` of `singleCladeGenStep lam`. -/
def singleCladeStationaryPMF (lam : ℝ≥0) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (Real.exp (-(lam : ℝ)) * (1 - Real.exp (-(lam : ℝ))) ^ k),
    hasSum_singleCladeStationaryWeight lam⟩
theorem singleCladeStationaryPMF_def (lam : ℝ≥0) : singleCladeStationaryPMF lam =
    ⟨fun k ↦ ENNReal.ofReal (Real.exp (-(lam : ℝ)) * (1 - Real.exp (-(lam : ℝ))) ^ k),
      hasSum_singleCladeStationaryWeight lam⟩ := by rfl
@[simp, grind =] theorem singleCladeStationaryPMF_apply (lam : ℝ≥0) (k : ℕ) :
    singleCladeStationaryPMF lam k =
      ENNReal.ofReal (Real.exp (-(lam : ℝ)) * (1 - Real.exp (-(lam : ℝ))) ^ k) := by rfl
/-- Real-valued probability `e ^ (-λ) * (1 - e ^ (-λ)) ^ k` of `singleCladeStationaryPMF`. -/
theorem toReal_singleCladeStationaryPMF (lam : ℝ≥0) (k : ℕ) :
    (singleCladeStationaryPMF lam k).toReal =
      Real.exp (-(lam : ℝ)) * (1 - Real.exp (-(lam : ℝ))) ^ k := by
  rw [singleCladeStationaryPMF_apply, ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _)
    (pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [lam.coe_nonneg]))) k))]
/-- Unique stationarity theorem for the `n = 1` Markov kernel: `π.bind (singleCladeGenStep lam) = π`
if and only if `π = singleCladeStationaryPMF lam`. -/
theorem singleCladeGenStep_stationary_iff (lam : ℝ≥0) (π : PMF ℕ) :
    π.bind (singleCladeGenStep lam) = π ↔ π = singleCladeStationaryPMF lam := by
  have h1p : 0 ≤ 1 - Real.exp (-(lam : ℝ)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [lam.coe_nonneg]))
  have hbind0 : ∀ q : PMF ℕ, q.bind (singleCladeGenStep lam) 0 =
      ENNReal.ofReal (Real.exp (-(lam : ℝ))) := fun q ↦ by
    rw [PMF.bind_apply]; simp_rw [singleCladeGenStep_zero]
    rw [ENNReal.tsum_mul_right, q.tsum_coe, one_mul]
  have hbindS : ∀ (q : PMF ℕ) (k : ℕ), q.bind (singleCladeGenStep lam) (k + 1) =
      q k * ENNReal.ofReal (1 - Real.exp (-(lam : ℝ))) := fun q k ↦ by
    rw [PMF.bind_apply, tsum_eq_single k fun K hK ↦ ?_, singleCladeGenStep_succ_self]
    rw [singleCladeGenStep_of_ne lam (Nat.succ_ne_zero k) (by omega), mul_zero]
  refine ⟨fun hstat ↦ ?_, fun h ↦ ?_⟩
  · ext k; induction k with
    | zero => rw [← hstat, hbind0, singleCladeStationaryPMF_apply, pow_zero, mul_one]
    | succ m ih =>
      have hm := (congrArg (· (m + 1)) hstat).symm.trans (hbindS π m)
      rw [hm, ih, singleCladeStationaryPMF_apply, singleCladeStationaryPMF_apply, pow_succ,
        ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (pow_nonneg h1p m))]
  · subst h; ext k; cases k with
    | zero => rw [hbind0, singleCladeStationaryPMF_apply, pow_zero, mul_one]
    | succ m =>
      rw [hbindS, singleCladeStationaryPMF_apply, singleCladeStationaryPMF_apply, pow_succ,
        ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (pow_nonneg h1p m))]
/-- At `λ = 2` and `α = 1 / 2`, the `n = 1` stationary generation-`1` probability
`e ^ (-2) * (1 - e ^ (-2))` is strictly unequal to `(surrealPMF 2 (1 / 2) _ 1).toReal`. -/
theorem singleCladeGenStep_stationary_one_ne_surrealPMF :
    Real.exp (-2) * (1 - Real.exp (-2)) ≠ (surrealPMF 2 (1 / 2) (by norm_num) 1).toReal := by
  rw [toReal_surrealPMF_succ]; set u : ℝ := Real.exp (-1)
  have hu_pos : 0 < u := Real.exp_pos (-1)
  have he1 : 2 < Real.exp 1 := by
    simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  have hu_mul : u * Real.exp 1 = 1 := by dsimp only [u]; rw [← Real.exp_add]; norm_num
  have hu_lt : u < 1 / 2 := by nlinarith
  have hu2 : Real.exp (-2) = u ^ 2 := by dsimp only [u]; rw [sq, ← Real.exp_add]; norm_num
  have harg1 : -(2 : ℝ) * (((1 / 2 : ℝ≥0) : ℝ) ^ 1) = -1 := by push_cast; norm_num
  have harg0 : -(2 : ℝ) * (((1 / 2 : ℝ≥0) : ℝ) ^ 0) = -2 := by push_cast; norm_num
  rw [NNReal.coe_ofNat, harg1, harg0, hu2]; change u ^ 2 * (1 - u ^ 2) ≠ u - u ^ 2
  have hpos : 0 < u * (1 - u) * (1 - u - u ^ 2) :=
    mul_pos (mul_pos hu_pos (by linarith)) (by nlinarith)
  intro heq
  linarith [show (u - u ^ 2) - u ^ 2 * (1 - u ^ 2) = u * (1 - u) * (1 - u - u ^ 2) by ring]
/-- Consequently, `singleCladeStationaryPMF 2 ≠ surrealPMF 2 (1 / 2) _`. -/
theorem singleCladeStationaryPMF_ne_surrealPMF :
    singleCladeStationaryPMF 2 ≠ surrealPMF 2 (1 / 2) (by norm_num) := fun heq ↦
  singleCladeGenStep_stationary_one_ne_surrealPMF (by
    have h1 := congrArg (fun p : PMF ℕ ↦ (p 1).toReal) heq
    rw [toReal_singleCladeStationaryPMF] at h1; simpa using h1)

/-! ### 5. Geometric tail asymptotic and intended-domain joint benchmark verification -/

/-- Geometric tail asymptotic of the surreal distribution: for `0 < lam` and `0 < alpha < 1`,
`(surrealPMF lam alpha halpha1 (k + 1)).toReal / (λ (1 - α) α ^ k) → 1` as `k → ∞`. -/
theorem tendsto_surrealPMF_div_geomTail {lam alpha : ℝ≥0} (hlam : 0 < lam)
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) :
    Tendsto (fun k : ℕ ↦ (surrealPMF lam alpha halpha1 (k + 1)).toReal /
      ((lam : ℝ) * (1 - (alpha : ℝ)) * (alpha : ℝ) ^ k)) atTop (𝓝 1) := by
  let d : ℕ → ℝ := fun k ↦ (lam : ℝ) * (1 - (alpha : ℝ)) * (alpha : ℝ) ^ k
  have ha0 : 0 < (alpha : ℝ) := NNReal.coe_pos.mpr halpha0
  have ha1 : (alpha : ℝ) < 1 := by exact_mod_cast halpha1
  have hd_pos : ∀ k : ℕ, 0 < d k := fun k ↦
    mul_pos (mul_pos (NNReal.coe_pos.mpr hlam) (sub_pos.mpr ha1)) (pow_pos ha0 k)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1
  have hd0 : Tendsto d atTop (𝓝 0) := by
    have h := hpow.const_mul ((lam : ℝ) * (1 - (alpha : ℝ))); rwa [mul_zero] at h
  have hneg_d : Tendsto (fun k : ℕ ↦ -(d k)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using hd0.neg) (Eventually.of_forall fun k ↦ neg_ne_zero.mpr (hd_pos k).ne')
  have hderiv : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have hslope : Tendsto (fun k : ℕ ↦ (1 - Real.exp (-(d k))) / d k) atTop (𝓝 1) := by
    refine ((hasDerivAt_iff_tendsto_slope_zero.mp hderiv).comp hneg_d).congr fun k ↦ ?_
    dsimp only [Function.comp_apply]; rw [zero_add, Real.exp_zero, smul_eq_mul]
    have hdk : d k ≠ 0 := (hd_pos k).ne'; field_simp [hdk]; ring
  have hmul1 : Tendsto (fun k : ℕ ↦ -(lam : ℝ) * (alpha : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
    have h := (hpow.comp (tendsto_add_atTop_nat 1)).const_mul (-(lam : ℝ)); rwa [mul_zero] at h
  have hexp1 : Tendsto (fun k : ℕ ↦ Real.exp (-(lam : ℝ) * (alpha : ℝ) ^ (k + 1))) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hmul1; rwa [Real.exp_zero] at h
  refine (by simpa using hexp1.mul hslope : Tendsto (fun k : ℕ ↦
      Real.exp (-(lam : ℝ) * (alpha : ℝ) ^ (k + 1)) * ((1 - Real.exp (-(d k))) / d k))
      atTop (𝓝 1)).congr fun k ↦ ?_
  rw [toReal_surrealPMF_succ, show -(lam : ℝ) * (alpha : ℝ) ^ k =
    -(lam : ℝ) * (alpha : ℝ) ^ (k + 1) + -(d k) by dsimp only [d]; ring, Real.exp_add]; ring
/-- Concrete joint benchmark-regime theorem (`g0Max = 1, n = 4000, λ = 7 / 2, α = 4 / 5`) on
`initialClade 1` in `PGame.{u}`: verifies clade size `3`, active weights, expected generation-`0`
proportion `e ^ (-7 / 2)`, global convergence to `Su(7 / 2, 4 / 5)`, and integer split bounds. -/
theorem benchmarkRegime_nonvacuous :
    let C₀ : List PGame.{u} := initialClade 1
    let hC₀ : C₀ ≠ [] := initialClade_ne_nil 1
    let g₀ : PMF ℕ := cladeListGenPMF C₀ hC₀
    let w₀ : ℕ → ℝ≥0 := invPrevalenceWeight (geomTarget (4 / 5)) g₀
    let hw₀ : ∃ x ∈ C₀, 0 < w₀ (generation x) :=
      exists_pos_invPrevalenceWeight_geomTarget (by norm_num) hC₀
    C₀.length = 3 ∧ (∃ x ∈ C₀, 0 < w₀ (generation x)) ∧
      (∑' C' : Fin 4000 → PGame.{u},
        (cladeStepPMF 4000 (poissonParentPMF (7 / 2)) uniformSplitPMF C₀ w₀ hw₀ C').toReal *
          cladeVecGenProp C' 0) = Real.exp (-(7 / 2 : ℝ)) ∧
      (∀ k : ℕ, Tendsto (fun t : ℕ ↦
        (((surrealGenStep (7 / 2) (4 / 5) (by norm_num) (by norm_num))^[t] g₀) k).toReal)
        atTop (𝓝 ((surrealPMF (7 / 2) (4 / 5) (by norm_num) k).toReal))) ∧
      2 / (7 / 2 : ℝ) * (1 - Real.exp (-(7 / 2 : ℝ))) - Real.exp (-(7 / 2 : ℝ)) ≤
        pmfEventProb (numericOffspringPMF (poissonParentPMF (7 / 2)) uniformSplitPMF C₀ w₀ hw₀)
          IsShortNumericInt ∧
      expectedExtremeSplitProb (poissonParentPMF (7 / 2)) binomialSplitPMF <
        expectedExtremeSplitProb (poissonParentPMF (7 / 2)) uniformSplitPMF := by
  dsimp only; set C₀ : List PGame.{u} := initialClade 1; set hC₀ : C₀ ≠ [] := initialClade_ne_nil 1
  set g₀ : PMF ℕ := cladeListGenPMF C₀ hC₀
  set w₀ : ℕ → ℝ≥0 := invPrevalenceWeight (geomTarget (4 / 5)) g₀
  set hw₀ := exists_pos_invPrevalenceWeight_geomTarget (alpha := 4 / 5) (by norm_num) hC₀
  refine ⟨by rw [length_initialClade]; norm_num, hw₀, ?_,
    tendsto_toReal_iterate_surrealGenStep (7 / 2) (4 / 5) (by norm_num) (by norm_num) g₀, ?_,
    expectedExtremeSplitProb_poisson_binomial_lt_uniform (by norm_num : (0 : ℝ≥0) < 7 / 2)⟩
  · simpa [NNReal.coe_div] using expected_cladeStepPMF_genZero (by decide : (4000 : ℕ) ≠ 0)
      (7 / 2) uniformSplitPMF (fun _ hx ↦ isShort_of_mem_initialClade hx) w₀ hw₀
  · simpa [NNReal.coe_div] using poisson_uniform_numericOffspring_int_prob_ge
      (by norm_num : (0 : ℝ≥0) < 7 / 2) (fun _ hx ↦ isShort_of_mem_initialClade hx)
      (fun _ hx ↦ isNumeric_of_mem_initialClade hx) w₀ hw₀

end Papers.arxiv_2504_07152
