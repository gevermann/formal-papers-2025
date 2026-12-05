module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Ebner, Daniel Hlubinka, "A
   goodness-of-fit test for the Zeta distribution with unknown parameter", arXiv:2512.24128,
   https://arxiv.org/abs/2512.24128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Papers.arxiv_2512_24128.Consistency
public import Papers.arxiv_2512_24128.LimitNull

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi

/-!
# Parametric Bootstrap CDFs, Order-Statistic Quantiles, and KS Concentration (`arXiv:2512.24128v1`)

Foundational empirical CDF, order-statistic quantile, null/limit CDF regularity, local-uniform
plug-in convergence, and distribution-free Kolmogorov–Smirnov concentration results for Subsection
2.3 (`\label{subsec:Boot}`, `main.tex`, lines 615–672) of Bruno
Ebner and Daniel Hlubinka, *A goodness-of-fit test for the Zeta distribution with unknown
parameter* (`arXiv:2512.24128v1`), under standard Lean axioms.

See `Papers.arxiv_2512_24128.ParametricBootstrap` for the two-stage conditional `Zeta(zetaMLE)`
resampling measure and the unconditional parametric bootstrap quantile, level-`α`, and
fixed-alternative consistency theorems.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2512_24128

open RiemannZeta

/-! ### 1. Bootstrap Empirical CDF and Piecewise Order-Statistic Quantile -/

section BootstrapEmpiricalAndQuantile

/-- Bootstrap empirical distribution function `H_{n,b}^*(t) = b⁻¹ ∑_{i=1}^b 1{T_{n,i}^* ≤ t}`
(Subsection 2.3, `main.tex:628`). Totalized to `0` when `b = 0`. -/
def bootstrapEmpiricalCdf (b : ℕ) (Tstar : Fin b → ℝ) (t : ℝ) : ℝ :=
  (b : ℝ)⁻¹ * ∑ i : Fin b, if Tstar i ≤ t then 1 else 0

/-- Definitional formula for `bootstrapEmpiricalCdf`. -/
theorem bootstrapEmpiricalCdf_def (b : ℕ) (Tstar : Fin b → ℝ) (t : ℝ) :
    bootstrapEmpiricalCdf b Tstar t =
      (b : ℝ)⁻¹ * ∑ i : Fin b, if Tstar i ≤ t then 1 else 0 := rfl

@[simp]
theorem bootstrapEmpiricalCdf_zero (Tstar : Fin 0 → ℝ) (t : ℝ) :
    bootstrapEmpiricalCdf 0 Tstar t = 0 := by
  simp [bootstrapEmpiricalCdf_def]

/-- For `b ≥ 1`, `bootstrapEmpiricalCdf b Tstar` agrees everywhere with
`ProbabilityTheory.empiricalCdfOfFintype Tstar`. -/
theorem bootstrapEmpiricalCdf_eq_empiricalCdfOfFintype {b : ℕ} [NeZero b]
    (Tstar : Fin b → ℝ) (t : ℝ) :
    bootstrapEmpiricalCdf b Tstar t = empiricalCdfOfFintype Tstar t := by
  rw [bootstrapEmpiricalCdf_def, empiricalCdfOfFintype_apply, Fintype.card_fin]
  rfl

/-- For `b ≥ 1`, `bootstrapEmpiricalCdf b Tstar` is a cumulative distribution function (`IsCdf`). -/
theorem isCdf_bootstrapEmpiricalCdf {b : ℕ} [NeZero b] (Tstar : Fin b → ℝ) :
    IsCdf (bootstrapEmpiricalCdf b Tstar) := by
  have heq : bootstrapEmpiricalCdf b Tstar = empiricalCdfOfFintype Tstar :=
    funext (bootstrapEmpiricalCdf_eq_empiricalCdfOfFintype Tstar)
  rw [heq]
  exact isCdf_cdf _

/-- Empirical `(1 - α)`-quantile `c_{n,b}^*(α) = H_{n,b}^{*-1}(1 - α)` (`main.tex:633`). -/
def bootstrapQuantile (b : ℕ) (Tstar : Fin b → ℝ) (α : ℝ) : ℝ :=
  genInvCdf (bootstrapEmpiricalCdf b Tstar) (1 - α)

/-- Definitional formula for `bootstrapQuantile`. -/
theorem bootstrapQuantile_def (b : ℕ) (Tstar : Fin b → ℝ) (α : ℝ) :
    bootstrapQuantile b Tstar α = genInvCdf (bootstrapEmpiricalCdf b Tstar) (1 - α) := rfl

/-- Sorted order statistics `T_{1:b}^* ≤ ... ≤ T_{b:b}^*` (`0`-indexed on `Fin b`). -/
def bootstrapOrderStat (b : ℕ) (Tstar : Fin b → ℝ) (i : Fin b) : ℝ :=
  Tstar (Tuple.sort Tstar i)

/-- Definitional formula for `bootstrapOrderStat`. -/
theorem bootstrapOrderStat_def (b : ℕ) (Tstar : Fin b → ℝ) (i : Fin b) :
    bootstrapOrderStat b Tstar i = Tstar (Tuple.sort Tstar i) := rfl

/-- Monotonicity of the sorted order statistics `i ↦ bootstrapOrderStat b Tstar i`. -/
theorem monotone_bootstrapOrderStat (b : ℕ) (Tstar : Fin b → ℝ) :
    Monotone (bootstrapOrderStat b Tstar) :=
  Tuple.monotone_sort Tstar

/-- Explicit piecewise order-statistic quantile formula (`main.tex:633–636`):
`T_{b(1-α):b}^*` when `b(1-α) ∈ ℕ`, and `T_{⌊b(1-α)⌋ + 1 : b}^*` otherwise. -/
def bootstrapOrderStatQuantile (b : ℕ) (Tstar : Fin b → ℝ) (α : ℝ) : ℝ :=
  if hb : 0 < b then
    let m : ℕ :=
      @ite _ (∃ k : ℕ, (b : ℝ) * (1 - α) = (k : ℝ)) (Classical.propDecidable _)
        (Nat.ceil ((b : ℝ) * (1 - α)))
        (Nat.floor ((b : ℝ) * (1 - α)) + 1)
    bootstrapOrderStat b Tstar ⟨min (m - 1) (b - 1), by omega⟩
  else 0

private lemma count_le_orderStat_ge {b : ℕ} (Tstar : Fin b → ℝ) (k : Fin b) :
    k.1 + 1 ≤ ∑ i : Fin b, if Tstar i ≤ bootstrapOrderStat b Tstar k then (1 : ℝ) else 0 := by
  let g : Fin b → ℝ := bootstrapOrderStat b Tstar
  have hg_mono : Monotone g := monotone_bootstrapOrderStat b Tstar
  have hsum_eq : (∑ i : Fin b, if Tstar i ≤ g k then (1 : ℝ) else 0) =
      ∑ j : Fin b, if g j ≤ g k then (1 : ℝ) else 0 :=
    (Equiv.sum_comp (Tuple.sort Tstar) fun i ↦ if Tstar i ≤ g k then (1 : ℝ) else 0).symm
  rw [hsum_eq]
  have hle : (∑ j ∈ Finset.univ.filter (fun j : Fin b ↦ j ≤ k), (1 : ℝ)) ≤
      ∑ j : Fin b, if g j ≤ g k then (1 : ℝ) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hj hgj
    · exact le_rfl
    · exact absurd (hg_mono hj) hgj
    · exact zero_le_one
    · exact le_rfl
  have hcard : (Finset.univ.filter (fun j : Fin b ↦ j ≤ k)).card = k.1 + 1 := by
    have hset : Finset.univ.filter (fun j : Fin b ↦ j ≤ k) = Finset.Iic k := by ext j; simp
    rw [hset, Fin.card_Iic]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_add, Nat.cast_one] at hle
  exact hle

private lemma count_le_lt_orderStat_le {b : ℕ} (Tstar : Fin b → ℝ) (k : Fin b)
    {x : ℝ} (hx : x < bootstrapOrderStat b Tstar k) :
    (∑ i : Fin b, if Tstar i ≤ x then (1 : ℝ) else 0) ≤ k.1 := by
  let g : Fin b → ℝ := bootstrapOrderStat b Tstar
  have hg_mono : Monotone g := monotone_bootstrapOrderStat b Tstar
  have hsum_eq : (∑ i : Fin b, if Tstar i ≤ x then (1 : ℝ) else 0) =
      ∑ j : Fin b, if g j ≤ x then (1 : ℝ) else 0 :=
    (Equiv.sum_comp (Tuple.sort Tstar) fun i ↦ if Tstar i ≤ x then (1 : ℝ) else 0).symm
  rw [hsum_eq]
  have hle : (∑ j : Fin b, if g j ≤ x then (1 : ℝ) else 0) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin b ↦ j < k), (1 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hgj hj
    · exact le_rfl
    · exact absurd ((hg_mono (not_lt.mp hj)).trans hgj) (not_le.mpr hx)
    · exact zero_le_one
    · exact le_rfl
  have hcard : (Finset.univ.filter (fun j : Fin b ↦ j < k)).card = k.1 := by
    have hset : Finset.univ.filter (fun j : Fin b ↦ j < k) = Finset.Iio k := by ext j; simp
    rw [hset, Fin.card_Iio]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hle
  exact hle

/-- **Exact order-statistic identity (`main.tex:633–636`)**: for every `b ≥ 1` and `α ∈ (0, 1)`,
`bootstrapQuantile b Tstar α` coincides with `bootstrapOrderStatQuantile b Tstar α`. -/
theorem bootstrapQuantile_eq_bootstrapOrderStatQuantile {b : ℕ} (hb : 0 < b)
    (Tstar : Fin b → ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    bootstrapQuantile b Tstar α = bootstrapOrderStatQuantile b Tstar α := by
  classical
  have : NeZero b := ⟨hb.ne'⟩
  have hcdf := isCdf_bootstrapEmpiricalCdf Tstar
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hu0 : 0 < 1 - α := sub_pos.mpr hα1
  have hu1 : 1 - α < 1 := sub_lt_self 1 hα0
  have hbu_pos : 0 < (b : ℝ) * (1 - α) := mul_pos hb_pos hu0
  have hbu_lt : (b : ℝ) * (1 - α) < (b : ℝ) := by nlinarith
  let c : ℕ := Nat.ceil ((b : ℝ) * (1 - α))
  have hc_pos : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hbu_pos).ne'
  have hc_le : c ≤ b := Nat.ceil_le.mpr hbu_lt.le
  have hm_eq :
      (@ite _ (∃ k : ℕ, (b : ℝ) * (1 - α) = (k : ℝ)) (Classical.propDecidable _)
        (Nat.ceil ((b : ℝ) * (1 - α)))
        (Nat.floor ((b : ℝ) * (1 - α)) + 1)) = c := by
    split_ifs with hex
    · rfl
    · symm
      refine Nat.ceil_eq_iff (by omega) |>.mpr ⟨?_, ?_⟩
      · have hfl_le : (Nat.floor ((b : ℝ) * (1 - α)) : ℝ) ≤ (b : ℝ) * (1 - α) :=
          Nat.floor_le hbu_pos.le
        have hfl_ne : (b : ℝ) * (1 - α) ≠ (Nat.floor ((b : ℝ) * (1 - α)) : ℝ) := fun heq ↦
          hex ⟨Nat.floor ((b : ℝ) * (1 - α)), heq⟩
        push_cast
        linarith [lt_of_le_of_ne hfl_le hfl_ne.symm]
      · push_cast
        exact (Nat.lt_floor_add_one _).le
  have hmin_eq : min (c - 1) (b - 1) = c - 1 := Nat.min_eq_left (by omega)
  let k : Fin b := ⟨c - 1, by omega⟩
  have hk_succ : k.1 + 1 = c := by dsimp [k]; omega
  have hidx_eq :
      (⟨min ((@ite _ (∃ k : ℕ, (b : ℝ) * (1 - α) = (k : ℝ)) (Classical.propDecidable _)
          (Nat.ceil ((b : ℝ) * (1 - α)))
          (Nat.floor ((b : ℝ) * (1 - α)) + 1)) - 1) (b - 1), by omega⟩ : Fin b) = k := by
    ext; dsimp [k]; rw [hm_eq]; exact hmin_eq
  simp only [bootstrapOrderStatQuantile, hb, ↓reduceDIte]
  rw [hidx_eq]
  refine le_antisymm ?_ ?_
  · rw [bootstrapQuantile_def, hcdf.genInvCdf_le_iff hu0 hu1, bootstrapEmpiricalCdf_def]
    have h1 : (c : ℝ) ≤ ∑ i : Fin b, if Tstar i ≤ bootstrapOrderStat b Tstar k then 1 else 0 := by
      have hk_cast : ((k.1 : ℕ) : ℝ) + 1 = (c : ℝ) := by
        exact_mod_cast hk_succ
      have hcnt := count_le_orderStat_ge Tstar k
      rwa [hk_cast] at hcnt
    calc 1 - α = (b : ℝ)⁻¹ * ((b : ℝ) * (1 - α)) := by field_simp [hb_pos.ne']
      _ ≤ (b : ℝ)⁻¹ * (c : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.le_ceil _) (inv_nonneg.mpr hb_pos.le)
      _ ≤ (b : ℝ)⁻¹ * ∑ i : Fin b, if Tstar i ≤ bootstrapOrderStat b Tstar k then 1 else 0 :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hb_pos.le)
  · rw [bootstrapQuantile_def, genInvCdf_apply]
    refine le_csInf (hcdf.nonempty_setOf_le hu1) fun x hx ↦ ?_
    by_contra! hlt
    rw [mem_ofPred_eq, bootstrapEmpiricalCdf_def] at hx
    have h1 : (∑ i : Fin b, if Tstar i ≤ x then (1 : ℝ) else 0) ≤ (c - 1 : ℕ) := by
      have := count_le_lt_orderStat_le Tstar k hlt
      simpa [k] using this
    have h2 : (b : ℝ) * (1 - α) ≤ (c - 1 : ℕ) := by
      calc (b : ℝ) * (1 - α)
          ≤ (b : ℝ) * ((b : ℝ)⁻¹ * ∑ i : Fin b, if Tstar i ≤ x then 1 else 0) :=
            mul_le_mul_of_nonneg_left hx hb_pos.le
        _ = ∑ i : Fin b, if Tstar i ≤ x then 1 else 0 := by field_simp [hb_pos.ne']
        _ ≤ (c - 1 : ℕ) := h1
    have hceil_le : c ≤ c - 1 := Nat.ceil_le.mpr h2
    omega

/-- Exact finite-sample characterization of bootstrap rejection: for `b ≥ 1`, `α ∈ (0, 1)`, and
any threshold `t ∈ ℝ`, `bootstrapQuantile b Tstar α < t` holds if and only if the proportion of
bootstrap replicates strictly below `t` is at least `1 - α`. -/
theorem bootstrapQuantile_lt_iff {b : ℕ} (hb : 0 < b) (Tstar : Fin b → ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    bootstrapQuantile b Tstar α < t ↔
      1 - α ≤ (b : ℝ)⁻¹ * ∑ i : Fin b, if Tstar i < t then 1 else 0 := by
  have : NeZero b := ⟨hb.ne'⟩
  have hcdf := isCdf_bootstrapEmpiricalCdf Tstar
  have hu0 : 0 < 1 - α := sub_pos.mpr hα1
  have hu1 : 1 - α < 1 := sub_lt_self 1 hα0
  have hb_nn : 0 ≤ (b : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg b)
  constructor
  · intro hlt
    by_contra! hsum_lt
    have hge : t ≤ bootstrapQuantile b Tstar α := by
      rw [bootstrapQuantile_def, genInvCdf_apply]
      refine le_csInf (hcdf.nonempty_setOf_le hu1) fun x hx ↦ ?_
      by_contra! hxt
      rw [Set.mem_ofPred_eq, bootstrapEmpiricalCdf_def] at hx
      have hle_sum : (∑ i : Fin b, if Tstar i ≤ x then (1 : ℝ) else 0) ≤
          ∑ i : Fin b, if Tstar i < t then 1 else 0 :=
        Finset.sum_le_sum fun i _ ↦ by
          by_cases hix : Tstar i ≤ x
          · simp [hix, lt_of_le_of_lt hix hxt]
          · by_cases hit : Tstar i < t <;> simp [hix, hit]
      linarith [mul_le_mul_of_nonneg_left hle_sum hb_nn]
    linarith
  · intro hle
    let S : Finset (Fin b) := Finset.univ.filter fun i : Fin b ↦ Tstar i < t
    have hS_ne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have h0 : (∑ i : Fin b, if Tstar i < t then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hi : i ∉ S := by rw [hemp]; simp
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [hi]
      rw [h0, mul_zero] at hle
      linarith
    let y : ℝ := S.sup' hS_ne Tstar
    have hy_lt : y < t :=
      (Finset.sup'_lt_iff hS_ne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hle_y : 1 - α ≤ bootstrapEmpiricalCdf b Tstar y := by
      rw [bootstrapEmpiricalCdf_def]
      refine hle.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hb_nn)
      by_cases hit : Tstar i < t
      · have hiy : Tstar i ≤ y :=
          Finset.le_sup' Tstar (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hit⟩)
        simp [hit, hiy]
      · by_cases hiy : Tstar i ≤ y <;> simp [hit, hiy]
    rw [bootstrapQuantile_def]
    exact (hcdf.genInvCdf_le_of_le hu0 hle_y).trans_lt hy_lt

end BootstrapEmpiricalAndQuantile

/-! ### 2. Null and Limit CDF Regularity, Local-Uniform Plug-In Convergence, and KS Bound -/

section NullLimitCdfAndKS

/-- Finite-sample null CDF `H_{n, s}(t) = P_s(T_n ≤ t)` (`main.tex:641`). -/
def nullTestStatCdf (w : ℝ → ℝ) (n : ℕ) (s t : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin n ↦ zipfMeasure s).real
    {x : Fin n → ℕ | testStatistic w n (zetaMLE n x) x ≤ t}

/-- Definitional formula for `nullTestStatCdf`. -/
theorem nullTestStatCdf_def (w : ℝ → ℝ) (n : ℕ) (s t : ℝ) :
    nullTestStatCdf w n s t =
      (Measure.pi fun _ : Fin n ↦ zipfMeasure s).real
        {x : Fin n → ℕ | testStatistic w n (zetaMLE n x) x ≤ t} := rfl

/-- Limiting null norm-squared CDF `H_s(t) = P(\|Z\|_{L^2_w}^2 ≤ t)` (`main.tex:642`). -/
def limitNullNormSqCdf (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))] (s t : ℝ) : ℝ :=
  (hilbertGaussian (0 : Lp ℝ 2 (unitIntervalWeightMeasure w))
    (limitNullCovOperator w hw_int s)).real {z | ‖z‖ ^ 2 ≤ t}

/-- Definitional formula for `limitNullNormSqCdf`. -/
theorem limitNullNormSqCdf_def (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))] (s t : ℝ) :
    limitNullNormSqCdf w hw_int s t =
      (hilbertGaussian (0 : Lp ℝ 2 (unitIntervalWeightMeasure w))
        (limitNullCovOperator w hw_int s)).real {z | ‖z‖ ^ 2 ≤ t} := rfl

/-- `limitNullNormSqCdf w hw_int s` is a cumulative distribution function (`IsCdf`). -/
theorem isCdf_limitNullNormSqCdf (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))] (s : ℝ) :
    IsCdf (limitNullNormSqCdf w hw_int s) := by
  have heq : limitNullNormSqCdf w hw_int s =
      cdf ((hilbertGaussian (0 : Lp ℝ 2 (unitIntervalWeightMeasure w))
        (limitNullCovOperator w hw_int s)).map fun z ↦ ‖z‖ ^ 2) := by
    ext t
    rw [limitNullNormSqCdf_def, Measure.cdf_map _ (fun z : Lp ℝ 2 (unitIntervalWeightMeasure w) ↦
      ‖z‖ ^ 2) (by fun_prop) t]
    rfl
  rw [heq]
  exact isCdf_cdf _

/-- Continuity of `H_s` (`main.tex:645`). -/
theorem continuous_limitNullNormSqCdf {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t)
    {s : ℝ} (hs : 1 < s) :
    Continuous (limitNullNormSqCdf w hw_int s) := by
  have heq : limitNullNormSqCdf w hw_int s =
      fun t ↦ (hilbertGaussian (0 : Lp ℝ 2 (unitIntervalWeightMeasure w))
        (limitNullCovOperator w hw_int s)).real {z | ‖z‖ ^ 2 ≤ t} := rfl
  rw [heq]
  exact continuous_measureReal_norm_sq_le_hilbertGaussian
    (isPositive_limitNullCovOperator w hw_int s)
    (limitNullCovOperator_mem_traceClass w hw_int hs)
    (limitNullCovOperator_ne_zero hw_int hw_pos hs)

/-- Strict monotonicity of `H_s` on `[0, ∞)` (`main.tex:645`). -/
theorem strictMonoOn_limitNullNormSqCdf {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t)
    {s : ℝ} (hs : 1 < s) :
    StrictMonoOn (limitNullNormSqCdf w hw_int s) (Set.Ici 0) := by
  have heq : limitNullNormSqCdf w hw_int s =
      fun t ↦ (hilbertGaussian (0 : Lp ℝ 2 (unitIntervalWeightMeasure w))
        (limitNullCovOperator w hw_int s)).real {z | ‖z‖ ^ 2 ≤ t} := rfl
  rw [heq]
  exact strictMonoOn_measureReal_norm_sq_le_hilbertGaussian
    (isPositive_limitNullCovOperator w hw_int s)
    (limitNullCovOperator_mem_traceClass w hw_int hs)
    (limitNullCovOperator_ne_zero hw_int hw_pos hs)

/-- Uniform Kolmogorov convergence `sup_{t ∈ ℝ} |H_{n, s_n}(t) - H_{s_0}(t)| → 0` along any
parameter sequence `s_n → s_0 > 1`. -/
theorem tendsto_sSup_abs_nullTestStatCdf_sub {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t)
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) :
    Tendsto (fun n ↦ sSup (Set.range fun t : ℝ ↦
      |nullTestStatCdf w n (s n) t - limitNullNormSqCdf w hw_int s₀ t|)) atTop (𝓝 0) := by
  have : ∀ n, IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ zipfMeasure (s n)) := fun n ↦ by
    have := isProbabilityMeasure_zipfMeasure (hs_gt n)
    infer_instance
  have hindep : ∀ n, iIndepFun
      ((Finset.range n).restrict fun j (x : Fin n → ℕ) ↦ if hj : j < n then x ⟨j, hj⟩ else 0)
      (Measure.pi fun _ : Fin n ↦ zipfMeasure (s n)) :=
    fun n ↦ iIndepFun_restrict_zipfPi (hs_gt n)
  have hlaw : ∀ n, ∀ j < n, HasLaw
      (fun x : Fin n → ℕ ↦ if hj : j < n then x ⟨j, hj⟩ else 0)
      (zipfMeasure (s n)) (Measure.pi fun _ : Fin n ↦ zipfMeasure (s n)) :=
    fun n _ hj ↦ hasLaw_eval_zipfPi (hs_gt n) hj
  have hlim := tendsto_sSup_abs_measureReal_testStatistic_le hw_int hw_pos hs_gt hs_lim hs₀
    hindep hlaw
  refine hlim.congr fun n ↦ ?_
  have heq_fn (ω : Fin n → ℕ) : (fun j : Fin n ↦ if hj : j.1 < n then ω ⟨j.1, hj⟩ else 0) = ω :=
    funext fun j ↦ by simp
  congr 1; ext y; constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    simpa only [nullTestStatCdf_def, limitNullNormSqCdf_def, heq_fn] using ht
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    simpa only [nullTestStatCdf_def, limitNullNormSqCdf_def, heq_fn] using ht

/-- **Local-uniform parameter neighborhood convergence of `nullTestStatCdf`**:
for every `s₀ > 1` and `η > 0`, there exist `δ > 0` and `N` such that for all `n ≥ N` and all `r`
with `|r - s₀| < δ`, `sup_{t ∈ ℝ} |H_{n, r}(t) - H_{s_0}(t)| < η`. -/
theorem exists_nhds_eventually_sSup_abs_nullTestStatCdf_sub_lt {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t)
    {s₀ : ℝ} (hs₀ : 1 < s₀) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ r : ℝ, |r - s₀| < δ →
      sSup (Set.range fun t : ℝ ↦
        |nullTestStatCdf w n r t - limitNullNormSqCdf w hw_int s₀ t|) < η := by
  by_contra! hcontra
  let rad : ℕ → ℝ := fun k ↦ min ((s₀ - 1) / 2) (1 / ((k : ℝ) + 1))
  have hrad_pos (k : ℕ) : 0 < rad k :=
    lt_min (by linarith) (div_pos zero_lt_one (by positivity))
  have hfreq (k : ℕ) : ∃ᶠ n in atTop, ∃ r : ℝ, |r - s₀| < rad k ∧
      η ≤ sSup (Set.range fun t : ℝ ↦
        |nullTestStatCdf w n r t - limitNullNormSqCdf w hw_int s₀ t|) :=
    hcontra (rad k) (hrad_pos k)
  let step (k : ℕ) (prev : ℕ) : {n : ℕ // prev < n ∧ ∃ r : ℝ, |r - s₀| < rad (k + 1) ∧
      η ≤ sSup (Set.range fun t : ℝ ↦
        |nullTestStatCdf w n r t - limitNullNormSqCdf w hw_int s₀ t|)} :=
    let hex := ((hfreq (k + 1)).and_eventually (eventually_gt_atTop prev)).exists
    ⟨Classical.choose hex, (Classical.choose_spec hex).2, (Classical.choose_spec hex).1⟩
  let m0_ex := (hfreq 0).exists
  let m : ℕ → ℕ := Nat.rec (Classical.choose m0_ex) fun k prev ↦ (step k prev).1
  have hm_strict : StrictMono m := strictMono_nat_of_lt_succ fun k ↦ (step k (m k)).2.1
  have hm_spec (k : ℕ) : ∃ r : ℝ, |r - s₀| < rad k ∧
      η ≤ sSup (Set.range fun t : ℝ ↦
        |nullTestStatCdf w (m k) r t - limitNullNormSqCdf w hw_int s₀ t|) := by
    cases k with
    | zero => exact Classical.choose_spec m0_ex
    | succ k => exact (step k (m k)).2.2
  let r_seq : ℕ → ℝ := fun k ↦ Classical.choose (hm_spec k)
  have hr_rad (k : ℕ) : |r_seq k - s₀| < rad k := (Classical.choose_spec (hm_spec k)).1
  have hr_ge (k : ℕ) : η ≤ sSup (Set.range fun t : ℝ ↦
      |nullTestStatCdf w (m k) (r_seq k) t - limitNullNormSqCdf w hw_int s₀ t|) :=
    (Classical.choose_spec (hm_spec k)).2
  let s : ℕ → ℝ := Function.extend m r_seq (fun _ ↦ s₀)
  have hs_mk (k : ℕ) : s (m k) = r_seq k :=
    hm_strict.injective.extend_apply r_seq (fun _ ↦ s₀) k
  have hs_gt (n : ℕ) : 1 < s n := by
    rcases Classical.em (∃ k : ℕ, m k = n) with ⟨k, rfl⟩ | hex
    · rw [hs_mk k]
      have h1 := (hr_rad k).trans_le (min_le_left _ _)
      rw [abs_lt] at h1; linarith
    · rw [show s n = s₀ from Function.extend_apply' r_seq (fun _ ↦ s₀) n hex]
      exact hs₀
  have hs_lim : Tendsto s atTop (𝓝 s₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨m K + 1, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    rcases Classical.em (∃ k : ℕ, m k = n) with ⟨k, rfl⟩ | hex
    · rw [hs_mk k]
      have hk_gt : K < k := by
        by_contra! hle
        have hm_le : m k ≤ m K := hm_strict.monotone hle
        omega
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1 : 1 / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hk_pos]
        have hK' : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
        have hKk : (K : ℝ) < (k : ℝ) + 1 := by exact_mod_cast (by omega : K < k + 1)
        nlinarith
      exact lt_trans (lt_of_lt_of_le (hr_rad k) (min_le_right _ _)) h1
    · rw [show s n = s₀ from Function.extend_apply' r_seq (fun _ ↦ s₀) n hex, sub_self, abs_zero]
      exact hε
  have hconv := tendsto_sSup_abs_nullTestStatCdf_sub hw_int hw_pos hs_gt hs_lim hs₀
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hconv.eventually (gt_mem_nhds hη))
  have hlt := hN (m N) (hm_strict.id_le N)
  rw [hs_mk N] at hlt
  exact not_le_of_gt hlt (hr_ge N)

/-- **Plug-in bootstrap null CDF convergence (`main.tex:648`)**: whenever `\widehat{s}_n → s_0 > 1`
almost surely, `\lim_{n \to \infty} H_{n, \widehat{s}_n}(t) = H_{s_0}(t)` almost surely (and
uniformly in `t ∈ ℝ`). -/
theorem ae_tendsto_nullTestStatCdf {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s_hat : ℕ → Ω → ℝ} {s₀ : ℝ} (hs₀ : 1 < s₀)
    (hs_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ s_hat n ω) atTop (𝓝 s₀)) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ sSup (Set.range fun t : ℝ ↦
        |nullTestStatCdf w n (s_hat n ω) t - limitNullNormSqCdf w hw_int s₀ t|)) atTop (𝓝 0) ∧
      ∀ t : ℝ, Tendsto (fun n ↦ nullTestStatCdf w n (s_hat n ω) t) atTop
        (𝓝 (limitNullNormSqCdf w hw_int s₀ t)) := by
  filter_upwards [hs_ae] with ω hω
  have hev : ∀ᶠ n in atTop, 1 < s_hat n ω :=
    hω.eventually (Ioi_mem_nhds hs₀)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let s' : ℕ → ℝ := fun n ↦ if N ≤ n then s_hat n ω else s₀
  have hs'_gt : ∀ n, 1 < s' n := fun n ↦ by
    dsimp [s']; split_ifs with hn
    · exact hN n hn
    · exact hs₀
  have hs'_lim : Tendsto s' atTop (𝓝 s₀) :=
    hω.congr' ((eventually_ge_atTop N).mono fun n hn ↦ by simp [s', hn])
  have hunif : Tendsto (fun n ↦ sSup (Set.range fun t : ℝ ↦
      |nullTestStatCdf w n (s_hat n ω) t - limitNullNormSqCdf w hw_int s₀ t|)) atTop (𝓝 0) :=
    (tendsto_sSup_abs_nullTestStatCdf_sub hw_int hw_pos hs'_gt hs'_lim hs₀).congr'
      ((eventually_ge_atTop N).mono fun n hn ↦ by simp [s', hn])
  refine ⟨hunif, fun t ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hunif
  filter_upwards [eventually_ge_atTop N] with n hn
  have hs1 : 1 < s_hat n ω := hN n hn
  have := isProbabilityMeasure_zipfMeasure hs1
  rw [Real.norm_eq_abs]
  have hbdd : BddAbove (Set.range fun u : ℝ ↦
      |nullTestStatCdf w n (s_hat n ω) u - limitNullNormSqCdf w hw_int s₀ u|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨u, rfl⟩
    dsimp only
    rw [nullTestStatCdf_def, limitNullNormSqCdf_def]
    have h1 : 0 ≤ (Measure.pi fun _ : Fin n ↦ zipfMeasure (s_hat n ω)).real
        {x : Fin n → ℕ | testStatistic w n (zetaMLE n x) x ≤ u} := measureReal_nonneg
    have h2 : (Measure.pi fun _ : Fin n ↦ zipfMeasure (s_hat n ω)).real
        {x : Fin n → ℕ | testStatistic w n (zetaMLE n x) x ≤ u} ≤ 1 := measureReal_le_one
    have h3 : 0 ≤ (hilbertGaussian (0 : Lp ℝ 2 (unitIntervalWeightMeasure w))
        (limitNullCovOperator w hw_int s₀)).real {z | ‖z‖ ^ 2 ≤ u} := measureReal_nonneg
    have h4 : (hilbertGaussian (0 : Lp ℝ 2 (unitIntervalWeightMeasure w))
        (limitNullCovOperator w hw_int s₀)).real {z | ‖z‖ ^ 2 ≤ u} ≤ 1 := measureReal_le_one
    rw [abs_le]; constructor <;> linarith
  exact le_csSup hbdd ⟨t, rfl⟩

/-- **Distribution-free uniform bootstrap Glivenko–Cantelli bound**: for any probability measure
`Q` on `ℝ`, `b ≥ 1`, and `ε > 0`, the `Q^{\otimes b}`-probability that
`sup_{t ∈ ℝ} |H_b^*(t) - F_Q(t)| ≥ ε` is at most `2 * (⌊2/ε⌋ + 2) / (b * ε^2)`, independently of
`Q`. -/
theorem measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_le
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {b : ℕ} [NeZero b] {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin b ↦ Q).real
      {x : Fin b → ℝ | ε ≤
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ≤
      (2 * (Nat.floor (2 / ε) + 2 : ℕ) : ℝ) / ((b : ℝ) * ε ^ 2) := by
  have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr (NeZero.ne b)
  let m : ℕ := Nat.floor (2 / ε) + 2
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1m : 1 / (m : ℝ) < ε / 2 := by
    have hlt : 2 / ε < (m : ℝ) := by
      have hm_cast : (m : ℝ) = (Nat.floor (2 / ε) : ℝ) + 2 := by simp [m]
      linarith [Nat.lt_floor_add_one (2 / ε)]
    rw [div_lt_iff₀ hε] at hlt
    rw [div_lt_iff₀ hm_pos]
    linarith
  have h_Iic_any (R : Measure ℝ) [IsProbabilityMeasure R] (q : ℝ) :
      (Measure.pi fun _ : Fin b ↦ R).real
        {x : Fin b → ℝ | ε / 2 ≤
          |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).real (Set.Iic q) -
            R.real (Set.Iic q)|} ≤ 1 / ((b : ℝ) * ε ^ 2) := by
    have hrew : ∀ x : Fin b → ℝ,
        |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).real (Set.Iic q) -
          R.real (Set.Iic q)| =
        |empiricalCdfOfFintype x q - cdf R q| := fun x ↦ by
      rw [empiricalCdfOfFintype_def, cdf_eq_real, cdf_eq_real]
    simp_rw [hrew]
    have hmse := integral_sq_empiricalCdfOfFintype_sub_cdf_le
      (fun i : Fin b ↦ measurable_pi_apply i)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin b ↦ R) i).map_eq)
      (fun _ _ hij ↦ (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).indepFun hij) q
    rw [Fintype.card_fin] at hmse
    have hint_sq : Integrable (fun x : Fin b → ℝ ↦ (empiricalCdfOfFintype x q - cdf R q) ^ 2)
        (Measure.pi fun _ : Fin b ↦ R) :=
      Integrable.of_bound
        (Measurable.pow_const
          ((measurable_empiricalCdfOfFintype_apply q).sub measurable_const) 2).aestronglyMeasurable
        4 (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hb1 := empiricalCdfOfFintype_nonneg x q
          have hb2 := empiricalCdfOfFintype_le_one x q
          have hb3 := cdf_nonneg R q
          have hb4 := cdf_le_one R q
          nlinarith [abs_le.mp (show |empiricalCdfOfFintype x q - cdf R q| ≤ 2 by
            rw [abs_le]; constructor <;> linarith)])
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (μ := Measure.pi fun _ : Fin b ↦ R)
      (f := fun x : Fin b → ℝ ↦ (empiricalCdfOfFintype x q - cdf R q) ^ 2)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_sq ((ε / 2) ^ 2)
    have hset_eq : {x : Fin b → ℝ | ε / 2 ≤ |empiricalCdfOfFintype x q - cdf R q|} =
        {x : Fin b → ℝ | (ε / 2) ^ 2 ≤ (empiricalCdfOfFintype x q - cdf R q) ^ 2} := by
      ext x; simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        calc (ε / 2) ^ 2 ≤ |empiricalCdfOfFintype x q - cdf R q| ^ 2 :=
              pow_le_pow_left₀ (by positivity) h 2
          _ = (empiricalCdfOfFintype x q - cdf R q) ^ 2 := sq_abs _
      · intro h
        by_contra! hlt
        have hsq : |empiricalCdfOfFintype x q - cdf R q| ^ 2 < (ε / 2) ^ 2 :=
          pow_lt_pow_left₀ hlt (abs_nonneg _) (by norm_num)
        rw [sq_abs] at hsq
        linarith
    rw [hset_eq]
    have hreal_m : (ε / 2) ^ 2 *
        (Measure.pi fun _ : Fin b ↦ R).real
          {x : Fin b → ℝ | (ε / 2) ^ 2 ≤ (empiricalCdfOfFintype x q - cdf R q) ^ 2} ≤
        1 / (4 * (b : ℝ)) :=
      hmarkov.trans hmse
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ (by positivity)] at hreal_m ⊢
    nlinarith
  have h_Iio (q : ℝ) :
      (Measure.pi fun _ : Fin b ↦ Q).real
        {x : Fin b → ℝ | ε / 2 ≤
          |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).real (Set.Iio q) -
            Q.real (Set.Iio q)|} ≤ 1 / ((b : ℝ) * ε ^ 2) := by
    let Q' : Measure ℝ := Q.map Neg.neg
    have : IsProbabilityMeasure Q' :=
      ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hmeas_eq (x : Fin b → ℝ) :
        |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).real (Set.Iio q) -
          Q.real (Set.Iio q)| =
        |(TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ -x i) : Measure ℝ).real
            (Set.Iic (-q)) - Q'.real (Set.Iic (-q))| := by
      have hpre_Iic' : Neg.neg ⁻¹' Set.Iic (-q) = Set.Ici q := by ext y; simp
      have h1 : (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ -x i) : Measure ℝ).real
          (Set.Iic (-q)) = 1 -
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).real (Set.Iio q) := by
        rw [Measure.real, TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Iic,
          Measure.real, TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Iio]
        have hsum : (∑ i : Fin b, ((Set.Iic (-q)).indicator (1 : ℝ → ℝ≥0∞) (-x i)).toReal) +
            (∑ i : Fin b, ((Set.Iio q).indicator (1 : ℝ → ℝ≥0∞) (x i)).toReal) = (b : ℝ) := by
          rw [← Finset.sum_add_distrib]
          have hterm : ∀ i : Fin b,
              ((Set.Iic (-q)).indicator (1 : ℝ → ℝ≥0∞) (-x i)).toReal +
                ((Set.Iio q).indicator (1 : ℝ → ℝ≥0∞) (x i)).toReal = 1 := fun i ↦ by
            by_cases hi : x i < q
            · have hneg : ¬ (-x i ≤ -q) := by linarith
              simp [hi, hneg]
            · have hneg : -x i ≤ -q := by linarith
              simp [hi, hneg]
          simp [hterm]
        have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum
          (fun i _ ↦ by by_cases h : -x i ≤ -q <;> simp [h]),
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum
          (fun i _ ↦ by by_cases h : x i < q <;> simp [h]), Fintype.card_fin]
        field_simp [hb_pos.ne']
        linarith
      have h2 : Q'.real (Set.Iic (-q)) = 1 - Q.real (Set.Iio q) := by
        rw [map_measureReal_apply measurable_neg measurableSet_Iic, hpre_Iic',
          show Set.Ici q = (Set.Iio q)ᶜ by ext y; simp, probReal_compl_eq_one_sub measurableSet_Iio]
      rw [h1, h2, show (1 - (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).real
        (Set.Iio q)) - (1 - Q.real (Set.Iio q)) =
        Q.real (Set.Iio q) - (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).real
          (Set.Iio q) by ring, abs_sub_comm]
    have hmp : MeasurePreserving (fun (x : Fin b → ℝ) (i : Fin b) ↦ -x i)
        (Measure.pi fun _ : Fin b ↦ Q) (Measure.pi fun _ : Fin b ↦ Q') :=
      MeasureTheory.measurePreserving_pi (fun _ : Fin b ↦ Q) (fun _ : Fin b ↦ Q')
        (fun _ : Fin b ↦ (⟨measurable_neg, rfl⟩ : MeasurePreserving (fun y : ℝ ↦ -y) Q Q'))
    have hset_pre :
        {x : Fin b → ℝ | ε / 2 ≤
          |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).real (Set.Iio q) -
            Q.real (Set.Iio q)|} =
        (fun (x : Fin b → ℝ) (i : Fin b) ↦ -x i) ⁻¹'
          {y : Fin b → ℝ | ε / 2 ≤
            |(TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ).real (Set.Iic (-q)) -
              Q'.real (Set.Iic (-q))|} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hmeas_eq x]
    have hmeas_set : MeasurableSet
        {y : Fin b → ℝ | ε / 2 ≤
          |(TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ).real (Set.Iic (-q)) -
            Q'.real (Set.Iic (-q))|} := by
      have hrew' (y : Fin b → ℝ) :
          |(TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ).real (Set.Iic (-q)) -
            Q'.real (Set.Iic (-q))| = |empiricalCdfOfFintype y (-q) - cdf Q' (-q)| := by
        rw [empiricalCdfOfFintype_def, cdf_eq_real, cdf_eq_real]
      simp_rw [hrew']
      exact measurableSet_le measurable_const
        ((measurable_empiricalCdfOfFintype_apply (-q)).sub measurable_const).norm
    rw [hset_pre, hmp.measureReal_preimage hmeas_set.nullMeasurableSet]
    exact h_Iic_any Q' (-q)
  have hsub :
      {x : Fin b → ℝ | ε ≤
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ⊆
      ⋃ k ∈ Finset.Ico 1 m,
        ({x : Fin b → ℝ | ε / 2 ≤
          |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).real
              (Set.Iic (Q.quantile ((k : ℝ) / (m : ℝ)))) -
            Q.real (Set.Iic (Q.quantile ((k : ℝ) / (m : ℝ))))|} ∪
        {x : Fin b → ℝ | ε / 2 ≤
          |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).real
              (Set.Iio (Q.quantile ((k : ℝ) / (m : ℝ)))) -
            Q.real (Set.Iio (Q.quantile ((k : ℝ) / (m : ℝ))))|}) := by
    intro x hx
    have hks := kolmogorovSmirnovDist_le_inv_add_sup_quantile
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q hm2
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union] at hx ⊢
    by_contra! hall
    have hsup_lt :
        ((Finset.Ico 1 m).sup' (Finset.nonempty_Ico.mpr (by omega)) fun k ↦
          max |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).real
                  (Set.Iic (Q.quantile ((k : ℝ) / (m : ℝ)))) -
                Q.real (Set.Iic (Q.quantile ((k : ℝ) / (m : ℝ))))|
              |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).real
                  (Set.Iio (Q.quantile ((k : ℝ) / (m : ℝ)))) -
                Q.real (Set.Iio (Q.quantile ((k : ℝ) / (m : ℝ))))|) < ε / 2 := by
      rw [Finset.sup'_lt_iff]
      intro k hk
      exact max_lt (hall k hk).1 (hall k hk).2
    linarith
  calc (Measure.pi fun _ : Fin b ↦ Q).real
        {x : Fin b → ℝ | ε ≤
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q}
      ≤ (Measure.pi fun _ : Fin b ↦ Q).real (⋃ k ∈ Finset.Ico 1 m, _) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ Finset.Ico 1 m, (Measure.pi fun _ : Fin b ↦ Q).real (_ ∪ _) :=
        measureReal_biUnion_finset_le (Finset.Ico 1 m) _
    _ ≤ ∑ k ∈ Finset.Ico 1 m, (1 / ((b : ℝ) * ε ^ 2) + 1 / ((b : ℝ) * ε ^ 2)) :=
        Finset.sum_le_sum fun k _ ↦
          (measureReal_union_le _ _).trans (add_le_add (h_Iic_any Q _) (h_Iio _))
    _ = ((m - 1 : ℕ) : ℝ) * (2 / ((b : ℝ) * ε ^ 2)) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    _ ≤ (2 * (m : ℕ) : ℝ) / ((b : ℝ) * ε ^ 2) := by
        have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
        have hmul_le : ((m - 1 : ℕ) : ℝ) * (2 / ((b : ℝ) * ε ^ 2)) ≤
            (m : ℝ) * (2 / ((b : ℝ) * ε ^ 2)) :=
          mul_le_mul_of_nonneg_right hm1_le (by positivity)
        have heq_rhs : (m : ℝ) * (2 / ((b : ℝ) * ε ^ 2)) =
            (2 * (m : ℕ) : ℝ) / ((b : ℝ) * ε ^ 2) := by ring
        linarith

/-- **Existence of the `b → ∞` Bernoulli empirical proportion tail limit**:
for any probability space `(Ω₀, μ₀)`, measurable event `E ⊆ Ω₀`, and threshold `q ∈ (0, 1)`, the
i.i.d. empirical proportion tail probability
`(Measure.pi fun _ : Fin b ↦ μ₀).real {y | q ≤ b⁻¹ ∑_{i : Fin b} 1{y i ∈ E}}` converges as
`b → ∞` to a finite limit `L ∈ ℝ` (`0` if `μ₀.real E < q`, `Φ(0) = 1/2` if `μ₀.real E = q`, and
`1` if `μ₀.real E > q`). -/
theorem exists_tendsto_measureReal_bernoulli_ge
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    {E : Set Ω₀} (hE : MeasurableSet E) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ L : ℝ, Tendsto (fun b : ℕ ↦
      (Measure.pi fun _ : Fin b ↦ μ₀).real
        {y : Fin b → Ω₀ | q ≤ (b : ℝ)⁻¹ * ∑ i : Fin b, E.indicator (1 : Ω₀ → ℝ) (y i)})
      atTop (𝓝 L) := by
  classical
  let P_inf : Measure (ℕ → Ω₀) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let indE : Ω₀ → ℝ := E.indicator 1
  have hindE_meas : Measurable indE := measurable_const.indicator hE
  have hproj_eq (b : ℕ) :
      (Measure.pi fun _ : Fin b ↦ μ₀).real
        {y : Fin b → Ω₀ | q ≤ (b : ℝ)⁻¹ * ∑ i : Fin b, E.indicator (1 : Ω₀ → ℝ) (y i)} =
      P_inf.real {ω : ℕ → Ω₀ | q ≤ (b : ℝ)⁻¹ * ∑ k ∈ Finset.range b, indE (ω k)} := by
    let proj : (ℕ → Ω₀) → (Fin b → Ω₀) := fun ω i ↦ ω i.1
    have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hfin_indep : iIndepFun (fun (i : Fin b) (ω : ℕ → Ω₀) ↦ ω i.1) P_inf :=
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ₀)).precomp Fin.val_injective
    have hmap : P_inf.map proj = Measure.pi fun _ : Fin b ↦ μ₀ := by
      rw [hfin_indep.map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply i.1).aemeasurable)]
      congr 1; funext i; exact Measure.infinitePi_map_eval _ i.1
    have hmp : MeasurePreserving proj P_inf (Measure.pi fun _ : Fin b ↦ μ₀) := ⟨hproj_meas, hmap⟩
    have hS_meas : MeasurableSet
        {y : Fin b → Ω₀ | q ≤ (b : ℝ)⁻¹ * ∑ i : Fin b, indE (y i)} :=
      measurableSet_le measurable_const
        (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
          hindE_meas.comp (measurable_pi_apply i)))
    change (Measure.pi fun _ : Fin b ↦ μ₀).real
        {y : Fin b → Ω₀ | q ≤ (b : ℝ)⁻¹ * ∑ i : Fin b, indE (y i)} = _
    rw [← hmp.measureReal_preimage hS_meas.nullMeasurableSet]
    congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, proj]
    rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hproj_eq]
  let p : ℝ := μ₀.real E
  let Y : ℕ → (ℕ → Ω₀) → ℝ := fun k ω ↦ indE (ω k)
  have hY_meas (k : ℕ) : Measurable (Y k) := hindE_meas.comp (measurable_pi_apply k)
  have hY_indep : iIndepFun Y P_inf :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ₀)).comp
      (fun _ ↦ indE) (fun _ ↦ hindE_meas)
  have hY_ident (k : ℕ) : IdentDistrib (Y k) (Y 0) P_inf P_inf :=
    (Measure.identDistrib_eval_infinitePi μ₀ k 0).comp hindE_meas
  have hY0_int : Integrable (Y 0) P_inf :=
    Integrable.of_bound (hY_meas 0).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      dsimp [Y, indE]; by_cases h : ω 0 ∈ E <;> simp [h])
  have hY0_mean : P_inf[Y 0] = p := by
    have hev0 : HasLaw (fun ω : ℕ → Ω₀ ↦ ω 0) μ₀ P_inf :=
      ⟨(measurable_pi_apply 0).aemeasurable, Measure.infinitePi_map_eval _ 0⟩
    change ∫ x, (indE ∘ fun ω : ℕ → Ω₀ ↦ ω 0) x ∂P_inf = p
    rw [hev0.integral_comp hindE_meas.aestronglyMeasurable]
    exact integral_indicator_one hE
  have hslln : ∀ᵐ ω ∂P_inf, Tendsto (fun b : ℕ ↦ (b : ℝ)⁻¹ * ∑ k ∈ Finset.range b, Y k ω)
      atTop (𝓝 p) := by
    filter_upwards [ProbabilityTheory.strong_law_ae_real Y hY0_int
      (fun i j hij ↦ hY_indep.indepFun hij) hY_ident] with ω hω
    rw [hY0_mean] at hω
    exact hω.congr fun b ↦ div_eq_inv_mul _ _
  have hAb_meas (b : ℕ) : MeasurableSet
      {ω : ℕ → Ω₀ | q ≤ (b : ℝ)⁻¹ * ∑ k ∈ Finset.range b, Y k ω} :=
    measurableSet_le measurable_const
      (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ hY_meas k))
  rcases lt_trichotomy p q with hp_lt | rfl | hp_gt
  · refine ⟨0, ?_⟩
    have hlim_int : Tendsto (fun b : ℕ ↦ ∫ ω,
        ({ω' : ℕ → Ω₀ | q ≤ (b : ℝ)⁻¹ * ∑ k ∈ Finset.range b, Y k ω'}).indicator
          (1 : (ℕ → Ω₀) → ℝ) ω ∂P_inf) atTop (𝓝 (∫ _ : ℕ → Ω₀, (0 : ℝ) ∂P_inf)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun b ↦ (measurable_const.indicator (hAb_meas b)).aestronglyMeasurable)
        (integrable_const 1)
        (fun b ↦ Eventually.of_forall fun ω ↦ by
          by_cases h : q ≤ (b : ℝ)⁻¹ * ∑ k ∈ Finset.range b, Y k ω <;> simp [h]) ?_
      filter_upwards [hslln] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω.eventually (gt_mem_nhds hp_lt)] with b hb
      simp [not_le.mpr hb]
    rw [integral_zero] at hlim_int
    exact hlim_int.congr fun b ↦ (integral_indicator_one (hAb_meas b))
  · have hv : 0 < p * (1 - p) := mul_pos hq0 (sub_pos.mpr hq1)
    let σ : ℝ := √(p * (1 - p))
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv
    let Z : ℕ → (ℕ → Ω₀) → ℝ := fun k ω ↦ (p - Y k ω) / σ
    have hZ_indep : iIndepFun Z P_inf :=
      hY_indep.comp (fun _ u ↦ (p - u) / σ) (fun _ ↦ by fun_prop)
    have hZ_ident (k : ℕ) : IdentDistrib (Z k) (Z 0) P_inf P_inf :=
      (hY_ident k).comp (u := fun u ↦ (p - u) / σ) (by fun_prop)
    have hZ0 : P_inf[Z 0] = 0 := by
      change ∫ ω, (p - Y 0 ω) / σ ∂P_inf = 0
      simp_rw [div_eq_mul_inv]
      rw [integral_mul_const, integral_sub (integrable_const p) hY0_int, integral_const,
        probReal_univ, one_smul, hY0_mean, sub_self, zero_mul]
    have hZ1 : P_inf[Z 0 ^ 2] = 1 := by
      have hsq_eq (ω : ℕ → Ω₀) :
          (Z 0 ω) ^ 2 = (p ^ 2 + (1 - 2 * p) * Y 0 ω) * (p * (1 - p))⁻¹ := by
        dsimp only [Z, Y, indE]
        have hσ2 : σ ^ 2 = p * (1 - p) := Real.sq_sqrt hv.le
        rw [div_pow, hσ2, div_eq_mul_inv]
        congr 1
        by_cases h : ω 0 ∈ E
        · simp [h]; ring
        · simp [h]
      change ∫ ω, (Z 0 ω) ^ 2 ∂P_inf = 1
      simp_rw [hsq_eq]
      rw [integral_mul_const, integral_add (integrable_const (p ^ 2)) (hY0_int.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul, hY0_mean]
      rw [show p ^ 2 + (1 - 2 * p) * p = p * (1 - p) by ring, mul_inv_cancel₀ hv.ne']
    have hY_gauss : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have h_clt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum
      hY_gauss hZ0 hZ1 hZ_indep hZ_ident
    have h_unif :=
      (ProbabilityTheory.tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
        one_ne_zero h_clt.forall_aemeasurable hY_gauss).mp h_clt
    have h_pt0 : Tendsto
        (fun b : ℕ ↦ P_inf.real {ω | (√(b : ℝ))⁻¹ * ∑ k ∈ Finset.range b, Z k ω ≤ 0})
        atTop (𝓝 (cdf (gaussianReal 0 1) 0)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun b ↦ ?_) h_unif
      rw [Real.norm_eq_abs]
      have hbdd : BddAbove (Set.range fun x : ℝ ↦
          |P_inf.real {ω | (√(b : ℝ))⁻¹ * ∑ k ∈ Finset.range b, Z k ω ≤ x} -
            cdf (gaussianReal 0 1) x|) := by
        refine ⟨2, ?_⟩
        rintro _ ⟨x, rfl⟩
        have hm0 : 0 ≤ P_inf.real {ω | (√(b : ℝ))⁻¹ * ∑ k ∈ Finset.range b, Z k ω ≤ x} :=
          measureReal_nonneg
        have hm1 : P_inf.real {ω | (√(b : ℝ))⁻¹ * ∑ k ∈ Finset.range b, Z k ω ≤ x} ≤ 1 :=
          measureReal_le_one
        have hc0 := cdf_nonneg (gaussianReal 0 1) x
        have hc1 := cdf_le_one (gaussianReal 0 1) x
        rw [abs_le]
        constructor <;> linarith
      exact le_csSup hbdd ⟨0, rfl⟩
    refine ⟨cdf (gaussianReal 0 1) 0, h_pt0.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with b hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hsqrt_pos : 0 < √(b : ℝ) := Real.sqrt_pos.mpr hb_pos
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    have hsum_Z : (√(b : ℝ))⁻¹ * ∑ k ∈ Finset.range b, Z k ω =
        ((√(b : ℝ))⁻¹ * σ⁻¹) * ((b : ℝ) * p - ∑ k ∈ Finset.range b, Y k ω) := by
      dsimp only [Z]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      ring
    rw [hsum_Z, mul_nonpos_iff]
    have hpos_fac : 0 < (√(b : ℝ))⁻¹ * σ⁻¹ :=
      mul_pos (inv_pos.mpr hsqrt_pos) (inv_pos.mpr hσ_pos)
    constructor
    · rintro (⟨_, hle⟩ | ⟨hge, _⟩)
      · have hbp : (b : ℝ) * p ≤ ∑ k ∈ Finset.range b, Y k ω := sub_nonpos.mp hle
        calc p = (b : ℝ)⁻¹ * ((b : ℝ) * p) := by field_simp [hb_pos.ne']
          _ ≤ (b : ℝ)⁻¹ * ∑ k ∈ Finset.range b, Y k ω :=
              mul_le_mul_of_nonneg_left hbp (inv_nonneg.mpr hb_pos.le)
      · linarith
    · intro hp_le
      left
      refine ⟨hpos_fac.le, sub_nonpos.mpr ?_⟩
      calc (b : ℝ) * p ≤ (b : ℝ) * ((b : ℝ)⁻¹ * ∑ k ∈ Finset.range b, Y k ω) :=
            mul_le_mul_of_nonneg_left hp_le hb_pos.le
        _ = ∑ k ∈ Finset.range b, Y k ω := by field_simp [hb_pos.ne']
  · refine ⟨1, ?_⟩
    have hlim_int : Tendsto (fun b : ℕ ↦ ∫ ω,
        ({ω' : ℕ → Ω₀ | q ≤ (b : ℝ)⁻¹ * ∑ k ∈ Finset.range b, Y k ω'}).indicator
          (1 : (ℕ → Ω₀) → ℝ) ω ∂P_inf) atTop (𝓝 (∫ _ : ℕ → Ω₀, (1 : ℝ) ∂P_inf)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun b ↦ (measurable_const.indicator (hAb_meas b)).aestronglyMeasurable)
        (integrable_const 1)
        (fun b ↦ Eventually.of_forall fun ω ↦ by
          by_cases h : q ≤ (b : ℝ)⁻¹ * ∑ k ∈ Finset.range b, Y k ω <;> simp [h]) ?_
      filter_upwards [hslln] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω.eventually (lt_mem_nhds hp_gt)] with b hb
      simp [hb.le]
    rw [integral_const, probReal_univ, one_smul] at hlim_int
    exact hlim_int.congr fun b ↦ (integral_indicator_one (hAb_meas b))

end NullLimitCdfAndKS

end Papers.arxiv_2512_24128
