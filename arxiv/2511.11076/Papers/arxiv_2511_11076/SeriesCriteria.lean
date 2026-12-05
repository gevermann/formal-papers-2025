module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Pilipenko, Vadym Tkachenko,
   "Explosion and implosion of birth-and-death continuous-time random walks", arXiv:2511.11076,
   https://arxiv.org/abs/2511.11076. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11076.Defs

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Analytical Explosion/Implosion Series Criteria and Order-of-Summation Identities

Formalization of the analytical series criteria and order-of-summation identities from Sections 3
and 4 of Pilipenko and Tkachenko (`arXiv:2511.11076`):

1. **Analytical series conditions**: `ExplosionSeriesConv` and `ImplosionSeriesConv`, together with
   their extended-nonnegative (`ℝ≥0∞`) equivalents (`explosionSeriesConv_iff_ennreal_lt_top`,
   `implosionSeriesConv_iff_ennreal_lt_top`).
2. **Fubini reorderings** (`\eqref{eqn: explosion change of order}`–`\eqref{eqn: Phi to 0}`):
   `explosionSeries_ennreal_eq_tsum_defect`, `explosionSeries_eq_tsum_defect`,
   `implosionSeries_ennreal_eq_tsum_defect`, `implosionSeries_eq_tsum_defect`, and
   `tendsto_jumpLaplaceDefect_zero_of_explosionOrImplosion`.

## Main declarations

* `ExplosionSeriesConv`, `ImplosionSeriesConv`, `explosionSeriesConv_iff_ennreal_lt_top`,
  `implosionSeriesConv_iff_ennreal_lt_top`.
* `explosionSeries_ennreal_eq_tsum_defect`, `explosionSeries_eq_tsum_defect`,
  `implosionSeries_ennreal_eq_tsum_defect`, `implosionSeries_eq_tsum_defect`,
  `tendsto_jumpLaplaceDefect_zero_of_explosionOrImplosion`.

## Source correspondence

`Pilipenko-Tkachenko-arXiv.tex`:
* Section 3 (`\eqref{eqn: explosion condition}`–`\eqref{eqn: no implosion condition}`,
  lines 187–201).
* Section 4 (`\eqref{eqn: explosion change of order}`–`\eqref{eqn: Phi to 0}`, lines 224–239).

-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal Topology Asymptotics

namespace Papers.arxiv_2511_11076

/-! ### 1. Analytical Series Conditions and Basic Positivity Properties -/

/-- Analytical explosion series condition:
$\sum_{k=0}^\infty \left(\sum_{i=0}^k \nu_i\right) \delta_k < \infty$. -/
def ExplosionSeriesConv (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) : Prop :=
  Summable (fun k : ℕ ↦
    (∑ i ∈ Finset.range (k + 1), speedMeasure p μPlus μMinus i) * scaleStep p k)

/-- Characterization of `ExplosionSeriesConv`. -/
@[simp]
lemma explosionSeriesConv_iff (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) :
    ExplosionSeriesConv p μPlus μMinus ↔
      Summable (fun k : ℕ ↦
        (∑ i ∈ Finset.range (k + 1), speedMeasure p μPlus μMinus i) * scaleStep p k) :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Analytical implosion series condition:
$\sum_{k=0}^\infty \left(\sum_{i=k+1}^\infty \nu_i\right) \delta_k < \infty$ (with finite total
speed measure $\sum_{i=0}^\infty \nu_i < \infty$) and $\sum_{k=0}^\infty \delta_k = \infty$. -/
def ImplosionSeriesConv (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) : Prop :=
  Summable (speedMeasure p μPlus μMinus) ∧
    Summable (fun k : ℕ ↦
      (∑' i : ℕ, speedMeasure p μPlus μMinus (k + 1 + i)) * scaleStep p k) ∧
    ¬ Summable (scaleStep p)

/-- Characterization of `ImplosionSeriesConv`. -/
@[simp]
lemma implosionSeriesConv_iff (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) :
    ImplosionSeriesConv p μPlus μMinus ↔
      Summable (speedMeasure p μPlus μMinus) ∧
        Summable (fun k : ℕ ↦
          (∑' i : ℕ, speedMeasure p μPlus μMinus (k + 1 + i)) * scaleStep p k) ∧
        ¬ Summable (scaleStep p) :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Every canonical scale increment `scaleStep p k` is strictly positive. -/
lemma scaleStep_pos {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) (k : ℕ) :
    0 < scaleStep p k := by
  rw [scaleStep_def]; exact birthDeathScaleStep_pos hp.2 k

private lemma ae_pos_of_measure_Ioi_zero_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Ioi 0) = 1) : ∀ᵐ x ∂μ, 0 < x := by
  rw [ae_iff, show {x : ℝ | ¬ 0 < x} = (Ioi (0 : ℝ))ᶜ by ext x; simp,
    prob_compl_eq_one_sub₀ measurableSet_Ioi.nullMeasurableSet, hpos]
  norm_num

private lemma integrable_exp_neg_of_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Ioi 0) = 1) : Integrable (fun x : ℝ ↦ Real.exp (-x)) μ := by
  refine (integrable_const (1 : ℝ)).mono' continuous_neg.rexp.aestronglyMeasurable ?_
  filter_upwards [ae_pos_of_measure_Ioi_zero_eq_one hpos] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith

private lemma one_sub_integral_exp_neg_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Ioi 0) = 1) : 0 < 1 - ∫ x : ℝ, Real.exp (-x) ∂μ := by
  have hint : Integrable (fun x : ℝ ↦ 1 - Real.exp (-x)) μ :=
    (integrable_const 1).sub (integrable_exp_neg_of_Ioi hpos)
  have heq : 1 - ∫ x : ℝ, Real.exp (-x) ∂μ = ∫ x : ℝ, (1 - Real.exp (-x)) ∂μ := by
    rw [integral_sub (integrable_const 1) (integrable_exp_neg_of_Ioi hpos),
      integral_const, probReal_univ, one_smul]
  rw [heq, integral_pos_iff_support_of_nonneg_ae ?_ hint]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun x : ℝ ↦ 1 - Real.exp (-x)) := fun x hx ↦ by
      simp only [Function.mem_support, ne_eq, sub_eq_zero]
      exact ne_of_gt (Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp hx]))
    calc (0 : ℝ≥0∞) < 1 := zero_lt_one
      _ = μ (Ioi 0) := hpos.symm
      _ ≤ μ (Function.support fun x : ℝ ↦ 1 - Real.exp (-x)) := measure_mono hsub
  · filter_upwards [ae_pos_of_measure_Ioi_zero_eq_one hpos] with x hx
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))

/-- Decomposition of the Laplace transform defect as a convex combination:
`Φ_i = p_i (1 - mathsf{E} e^{-τ_i^+}) + (1 - p_i) (1 - mathsf{E} e^{-τ_i^-})`. -/
lemma jumpLaplaceDefect_eq_convex (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) (i : ℕ) :
    jumpLaplaceDefect p μPlus μMinus i =
      p i * (1 - ∫ x, Real.exp (-x) ∂(μPlus i)) +
        (1 - p i) * (1 - ∫ x, Real.exp (-x) ∂(μMinus i)) := by
  rw [jumpLaplaceDefect_def, jumpLaplace_def]; ring

/-- Every Laplace transform defect `Φ_i` is strictly positive. -/
lemma jumpLaplaceDefect_pos {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus) (i : ℕ) :
    0 < jumpLaplaceDefect p μPlus μMinus i := by
  have : IsProbabilityMeasure (μPlus i) := hμ.1 i
  have : IsProbabilityMeasure (μMinus i) := hμ.2.1 i
  have h1 := one_sub_integral_exp_neg_pos (hμ.2.2.1 i)
  have h2 := one_sub_integral_exp_neg_pos (hμ.2.2.2 i)
  rw [jumpLaplaceDefect_eq_convex]
  rcases eq_or_ne i 0 with rfl | hi
  · rw [hp.1]; linarith
  · obtain ⟨_, hp1⟩ := hp.2 i (Nat.one_le_iff_ne_zero.mpr hi)
    have hq0 : 0 < 1 - p i := sub_pos.mpr hp1
    positivity

/-- Every speed measure weight `ν_i` is nonnegative. -/
lemma speedMeasure_nonneg {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus) (i : ℕ) :
    0 ≤ speedMeasure p μPlus μMinus i := by
  rw [speedMeasure_def]
  have hφ := (jumpLaplaceDefect_pos hp hμ i).le
  have hp_prod : 0 ≤ ∏ j ∈ Finset.Icc 1 (i - 1), p j :=
    Finset.prod_nonneg fun j hj ↦ (hp.2 j (Finset.mem_Icc.mp hj).1).1.le
  have hq_prod : 0 ≤ ∏ j ∈ Finset.Icc 1 i, (1 - p j) :=
    Finset.prod_nonneg fun j hj ↦ (sub_pos.mpr (hp.2 j (Finset.mem_Icc.mp hj).1).2).le
  positivity

/-- Every speed measure weight `ν_i` is strictly positive. -/
lemma speedMeasure_pos {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus) (i : ℕ) :
    0 < speedMeasure p μPlus μMinus i := by
  rw [speedMeasure_def]
  have hφ := jumpLaplaceDefect_pos hp hμ i
  have hp_prod : 0 < ∏ j ∈ Finset.Icc 1 (i - 1), p j :=
    Finset.prod_pos fun j hj ↦ (hp.2 j (Finset.mem_Icc.mp hj).1).1
  have hq_prod : 0 < ∏ j ∈ Finset.Icc 1 i, (1 - p j) :=
    Finset.prod_pos fun j hj ↦ sub_pos.mpr (hp.2 j (Finset.mem_Icc.mp hj).1).2
  positivity

private lemma summable_iff_of_eventually_bounds {u v w : ℕ → ℝ}
    (hv : ∀ i : ℕ, 0 ≤ v i) (hw : ∀ i : ℕ, 0 ≤ w i) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hev : ∀ᶠ i in atTop, c₁ * v i ≤ u i ∧ u i ≤ c₂ * v i) :
    Summable (fun i : ℕ ↦ u i * w i) ↔ Summable (fun i : ℕ ↦ v i * w i) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  rw [← summable_nat_add_iff N (f := fun i ↦ u i * w i),
    ← summable_nat_add_iff N (f := fun i ↦ v i * w i)]
  have hu_nn : ∀ d : ℕ, 0 ≤ u (d + N) * w (d + N) := fun d ↦
    mul_nonneg ((mul_nonneg hc₁.le (hv _)).trans (hN _ (Nat.le_add_left N d)).1) (hw _)
  constructor
  · intro hsum
    refine Summable.of_nonneg_of_le (fun d ↦ mul_nonneg (hv _) (hw _)) (fun d ↦ ?_)
      (hsum.mul_left c₁⁻¹)
    calc v (d + N) * w (d + N)
        = c₁⁻¹ * (c₁ * v (d + N) * w (d + N)) := by
            rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul]
      _ ≤ c₁⁻¹ * (u (d + N) * w (d + N)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (hN (d + N) (Nat.le_add_left N d)).1 (hw _)) (inv_nonneg.mpr hc₁.le)
  · intro hsum
    refine Summable.of_nonneg_of_le hu_nn (fun d ↦ ?_) (hsum.mul_left c₂)
    calc u (d + N) * w (d + N)
        ≤ (c₂ * v (d + N)) * w (d + N) :=
            mul_le_mul_of_nonneg_right (hN (d + N) (Nat.le_add_left N d)).2 (hw _)
      _ = c₂ * (v (d + N) * w (d + N)) := by ring

private lemma prod_Icc_split {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) (f : ℕ → ℝ) :
    (∏ m ∈ Finset.Icc a b, f m) * (∏ m ∈ Finset.Icc (b + 1) c, f m) =
      ∏ m ∈ Finset.Icc a c, f m := by
  have hunion : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hunion, Finset.prod_union (Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
    simp only [Finset.mem_Icc] at hm1 hm2; omega)]

/-- Factoring `ν_i * δ_k` into `Φ_i * (q_{i+1} ⋯ q_k) / (p_i ⋯ p_k)` for `i ≤ k`. -/
lemma speedMeasure_mul_scaleStep_of_le {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    (μPlus μMinus : ℕ → Measure ℝ) {i k : ℕ} (hik : i ≤ k) :
    speedMeasure p μPlus μMinus i * scaleStep p k =
      jumpLaplaceDefect p μPlus μMinus i *
        ((∏ m ∈ Finset.Icc (i + 1) k, (1 - p m)) / (∏ m ∈ Finset.Icc i k, p m)) := by
  rw [speedMeasure_def, scaleStep_def, birthDeathScaleStep_def, Finset.prod_div_distrib]
  have hp_ne : ∀ a b : ℕ, 1 ≤ a → (∏ m ∈ Finset.Icc a b, p m) ≠ 0 := fun a b ha ↦
    Finset.prod_ne_zero_iff.mpr fun m hm ↦ (hp.2 m (ha.trans (Finset.mem_Icc.mp hm).1)).1.ne'
  have hq_ne : ∀ a b : ℕ, 1 ≤ a → (∏ m ∈ Finset.Icc a b, (1 - p m)) ≠ 0 := fun a b ha ↦
    Finset.prod_ne_zero_iff.mpr fun m hm ↦
      (sub_pos.mpr (hp.2 m (ha.trans (Finset.mem_Icc.mp hm).1)).2).ne'
  rcases eq_or_ne i 0 with rfl | hi
  · have h0_den : ∏ m ∈ Finset.Icc 0 k, p m = ∏ m ∈ Finset.Icc 1 k, p m := by
      have hsplit := prod_Icc_split (a := 0) (b := 0) (c := k) (by omega) hik p
      rw [Finset.Icc_self, Finset.prod_singleton, hp.1, one_mul] at hsplit; exact hsplit.symm
    simp [Finset.Icc_eq_empty_of_lt, h0_den]
  · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
    have hp_split := prod_Icc_split (a := 1) (b := i - 1) (c := k) (by omega) (by omega) p
    rw [Nat.sub_add_cancel hi1] at hp_split
    have hq_split := prod_Icc_split (a := 1) (b := i) (c := k) (by omega) hik (fun m ↦ 1 - p m)
    rw [← hp_split, ← hq_split]
    field_simp [hp_ne 1 (i - 1) le_rfl, hp_ne i k hi1, hq_ne 1 i le_rfl,
      hq_ne (i + 1) k (by omega)]

/-- Factoring `ν_{i+1} * δ_k` into `Φ_{i+1} * (p_{k+1} ⋯ p_i) / (q_{k+1} ⋯ q_{i+1})` for
`k ≤ i`. -/
lemma speedMeasure_succ_mul_scaleStep_of_le {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    (μPlus μMinus : ℕ → Measure ℝ) {k i : ℕ} (hki : k ≤ i) :
    speedMeasure p μPlus μMinus (i + 1) * scaleStep p k =
      jumpLaplaceDefect p μPlus μMinus (i + 1) *
        ((∏ m ∈ Finset.Icc (k + 1) i, p m) / (∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m))) := by
  rw [speedMeasure_def, scaleStep_def, birthDeathScaleStep_def, Finset.prod_div_distrib]
  simp only [Nat.add_sub_cancel]
  have hp_ne : ∀ a b : ℕ, 1 ≤ a → (∏ m ∈ Finset.Icc a b, p m) ≠ 0 := fun a b ha ↦
    Finset.prod_ne_zero_iff.mpr fun m hm ↦ (hp.2 m (ha.trans (Finset.mem_Icc.mp hm).1)).1.ne'
  have hq_ne : ∀ a b : ℕ, 1 ≤ a → (∏ m ∈ Finset.Icc a b, (1 - p m)) ≠ 0 := fun a b ha ↦
    Finset.prod_ne_zero_iff.mpr fun m hm ↦
      (sub_pos.mpr (hp.2 m (ha.trans (Finset.mem_Icc.mp hm).1)).2).ne'
  have hp_split := prod_Icc_split (a := 1) (b := k) (c := i) (by omega) hki p
  have hq_split :=
    prod_Icc_split (a := 1) (b := k) (c := i + 1) (by omega) (by omega) (fun m ↦ 1 - p m)
  rw [← hp_split, ← hq_split]
  field_simp [hp_ne 1 k le_rfl, hp_ne (k + 1) i (by omega), hq_ne 1 k le_rfl,
    hq_ne (k + 1) (i + 1) (by omega)]

/-- The `k = 0` diagonal term in the explosion inner series is at least `1`. -/
lemma one_le_explosion_inner_zero {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) (i : ℕ) :
    1 ≤ (∏ m ∈ Finset.Icc (i + 1) (i + 0), (1 - p m)) / (∏ m ∈ Finset.Icc i (i + 0), p m) := by
  simp only [add_zero, Finset.Icc_eq_empty (by omega : ¬ i + 1 ≤ i), Finset.prod_empty,
    Finset.Icc_self, Finset.prod_singleton]
  rcases eq_or_ne i 0 with rfl | hi
  · simp [hp.1]
  · obtain ⟨hp0, hp1⟩ := hp.2 i (Nat.one_le_iff_ne_zero.mpr hi)
    exact (one_le_div hp0).mpr hp1.le

/-- Every term in the explosion inner series is nonnegative. -/
lemma explosion_inner_nonneg {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) (i k : ℕ) :
    0 ≤ (∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) / (∏ m ∈ Finset.Icc i (i + k), p m) := by
  have hnum : 0 ≤ ∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m) :=
    Finset.prod_nonneg fun m hm ↦
      (sub_pos.mpr (hp.2 m (by have := (Finset.mem_Icc.mp hm).1; omega)).2).le
  have hden : 0 < ∏ m ∈ Finset.Icc i (i + k), p m := Finset.prod_pos fun m hm ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [hp.1]
    · exact (hp.2 m (Nat.one_le_iff_ne_zero.mpr hm0)).1
  positivity

private lemma implosion_inner_term_nonneg {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) (i k : ℕ) :
    0 ≤ (∏ m ∈ Finset.Icc (k + 1) i, p m) / (∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m)) := by
  have hnum : 0 ≤ ∏ m ∈ Finset.Icc (k + 1) i, p m :=
    Finset.prod_nonneg fun m hm ↦ (hp.2 m (by have := (Finset.mem_Icc.mp hm).1; omega)).1.le
  have hden : 0 < ∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m) :=
    Finset.prod_pos fun m hm ↦ sub_pos.mpr (hp.2 m (by have := (Finset.mem_Icc.mp hm).1; omega)).2
  positivity

/-- The finite inner sum in the Fubini-reordered implosion series is at least `1`. -/
lemma one_le_implosion_inner_sum {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) (i : ℕ) :
    1 ≤ ∑ k ∈ Finset.range (i + 1),
      (∏ m ∈ Finset.Icc (k + 1) i, p m) / (∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m)) := by
  have hlast :
      1 ≤ (∏ m ∈ Finset.Icc (i + 1) i, p m) / (∏ m ∈ Finset.Icc (i + 1) (i + 1), (1 - p m)) := by
    rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty, Finset.Icc_self, Finset.prod_singleton]
    obtain ⟨_, hp1⟩ := hp.2 (i + 1) (by omega)
    exact (one_le_div (sub_pos.mpr hp1)).mpr (by linarith)
  exact hlast.trans (Finset.single_le_sum (fun k _ ↦ implosion_inner_term_nonneg hp i k)
    (Finset.mem_range.mpr (Nat.lt_succ_self i)))

/-! ### 2. General Fubini Identities (`\eqref{eqn: explosion change of order}`–
`\eqref{eqn: Phi to 0}`) and `ℝ≥0∞` Equivalents -/

private lemma tsum_shift_eq_of_zero_lt {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : ℕ → α} (i : ℕ) (hzero : ∀ k < i, f k = 0) :
    (∑' k : ℕ, f k) = ∑' d : ℕ, f (i + d) := by
  symm
  refine Function.Injective.tsum_eq (add_right_injective i) fun k hk ↦ ?_
  have hik : i ≤ k := by by_contra! hlt; exact hk (hzero k hlt)
  exact ⟨k - i, Nat.add_sub_of_le hik⟩

private lemma summable_of_ennreal_ofReal_tsum_ne_top {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hne : (∑' k : ℕ, ENNReal.ofReal (f k)) ≠ ⊤) : Summable f := by
  refine summable_of_sum_range_le (c := (∑' k : ℕ, ENNReal.ofReal (f k)).toReal) hf fun n ↦ ?_
  have h1 : ENNReal.ofReal (∑ k ∈ Finset.range n, f k) ≤ ∑' k : ℕ, ENNReal.ofReal (f k) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hf k]; exact sum_le_tsum _
  exact (ENNReal.ofReal_le_iff_le_toReal hne).mp h1

/-- Equivalence between `ExplosionSeriesConv` and finiteness of the extended-nonnegative
series $\sum_{k=0}^\infty (\sum_{i=0}^k \nu_i) \delta_k < \infty$. -/
theorem explosionSeriesConv_iff_ennreal_lt_top
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus) :
    ExplosionSeriesConv p μPlus μMinus ↔
      (∑' k : ℕ, ENNReal.ofReal
        ((∑ i ∈ Finset.range (k + 1), speedMeasure p μPlus μMinus i) * scaleStep p k)) < ⊤ := by
  have hnn : ∀ k : ℕ,
      0 ≤ (∑ i ∈ Finset.range (k + 1), speedMeasure p μPlus μMinus i) * scaleStep p k :=
    fun k ↦ mul_nonneg (Finset.sum_nonneg fun i _ ↦ speedMeasure_nonneg hp hμ i)
      (scaleStep_pos hp k).le
  rw [explosionSeriesConv_iff]
  constructor
  · intro hs
    exact (ENNReal.ofReal_tsum_of_nonneg hnn hs).symm ▸ ENNReal.ofReal_lt_top
  · intro hlt
    exact summable_of_ennreal_ofReal_tsum_ne_top hnn hlt.ne

/-- Equivalence between `ImplosionSeriesConv` and finiteness of the extended-nonnegative double
series $\sum_{k=0}^\infty (\sum_{i=k+1}^\infty \nu_i) \delta_k < \infty$ together with
$\sum_{k=0}^\infty \delta_k = \infty$. -/
theorem implosionSeriesConv_iff_ennreal_lt_top
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus) :
    ImplosionSeriesConv p μPlus μMinus ↔
      (∑' k : ℕ, (∑' i : ℕ, ENNReal.ofReal (speedMeasure p μPlus μMinus (k + 1 + i))) *
          ENNReal.ofReal (scaleStep p k)) < ⊤ ∧
        (∑' k : ℕ, ENNReal.ofReal (scaleStep p k)) = ⊤ := by
  have hscale_iff : ¬ Summable (scaleStep p) ↔
      (∑' k : ℕ, ENNReal.ofReal (scaleStep p k)) = ⊤ := by
    refine ⟨fun hns ↦ ?_, fun htop hs ↦ ?_⟩
    · by_contra hne
      exact hns (summable_of_ennreal_ofReal_tsum_ne_top (fun k ↦ (scaleStep_pos hp k).le) hne)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (scaleStep_pos hp k).le) hs] at htop
      exact ENNReal.ofReal_ne_top htop
  rw [implosionSeriesConv_iff, hscale_iff, ← and_assoc]
  refine and_congr_left fun _ ↦ ⟨fun ⟨hs_nu, hs_outer⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · have hrow_eq : ∀ k : ℕ,
        (∑' i : ℕ, ENNReal.ofReal (speedMeasure p μPlus μMinus (k + 1 + i))) *
          ENNReal.ofReal (scaleStep p k) =
        ENNReal.ofReal ((∑' i : ℕ, speedMeasure p μPlus μMinus (k + 1 + i)) * scaleStep p k) :=
      fun k ↦ by
        rw [ENNReal.ofReal_mul (tsum_nonneg fun i ↦ speedMeasure_nonneg hp hμ _),
          ENNReal.ofReal_tsum_of_nonneg (fun i ↦ speedMeasure_nonneg hp hμ _)
            ((summable_nat_add_iff (k + 1)).mpr hs_nu |>.congr (fun i ↦ by ring_nf))]
    simp_rw [hrow_eq]
    have hnn_outer : ∀ k : ℕ,
        0 ≤ (∑' i : ℕ, speedMeasure p μPlus μMinus (k + 1 + i)) * scaleStep p k :=
      fun k ↦ mul_nonneg (tsum_nonneg fun i ↦ speedMeasure_nonneg hp hμ _) (scaleStep_pos hp k).le
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn_outer hs_outer]
    exact ENNReal.ofReal_lt_top
  · have hterm0 : (∑' i : ℕ, ENNReal.ofReal (speedMeasure p μPlus μMinus (0 + 1 + i))) *
        ENNReal.ofReal (scaleStep p 0) ≤
        ∑' k : ℕ, (∑' i : ℕ, ENNReal.ofReal (speedMeasure p μPlus μMinus (k + 1 + i))) *
          ENNReal.ofReal (scaleStep p k) :=
      le_tsum (f := fun k : ℕ ↦
        (∑' i : ℕ, ENNReal.ofReal (speedMeasure p μPlus μMinus (k + 1 + i))) *
          ENNReal.ofReal (scaleStep p k)) 0
    have hsum1 : Summable (fun i : ℕ ↦ speedMeasure p μPlus μMinus (1 + i)) := by
      refine summable_of_ennreal_ofReal_tsum_ne_top (fun i ↦ speedMeasure_nonneg hp hμ _) ?_
      have h0 := hterm0.trans_lt hlt
      simpa [scaleStep_zero] using h0.ne
    have hs_nu : Summable (speedMeasure p μPlus μMinus) :=
      (summable_nat_add_iff 1).mp (hsum1.congr fun i ↦ by ring_nf)
    refine ⟨hs_nu, summable_of_ennreal_ofReal_tsum_ne_top
      (fun k ↦ mul_nonneg (tsum_nonneg fun i ↦ speedMeasure_nonneg hp hμ _)
        (scaleStep_pos hp k).le) ?_⟩
    have hrow_eq : ∀ k : ℕ,
        ENNReal.ofReal ((∑' i : ℕ, speedMeasure p μPlus μMinus (k + 1 + i)) * scaleStep p k) =
        (∑' i : ℕ, ENNReal.ofReal (speedMeasure p μPlus μMinus (k + 1 + i))) *
          ENNReal.ofReal (scaleStep p k) :=
      fun k ↦ by
        rw [ENNReal.ofReal_mul (tsum_nonneg fun i ↦ speedMeasure_nonneg hp hμ _),
          ENNReal.ofReal_tsum_of_nonneg (fun i ↦ speedMeasure_nonneg hp hμ _)
            ((summable_nat_add_iff (k + 1)).mpr hs_nu |>.congr (fun i ↦ by ring_nf))]
    simp_rw [hrow_eq]; exact hlt.ne

/-- Equation `\eqref{eqn: explosion change of order}` in `ℝ≥0∞`:
$\sum_{k=0}^\infty \left(\sum_{i=0}^k \nu_i\right) \delta_k =
\sum_{i=0}^\infty \Phi_i \sum_{k=i}^\infty \frac{q_{i+1}\cdots q_k}{p_i\cdots p_k}$. -/
theorem explosionSeries_ennreal_eq_tsum_defect
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus) :
    (∑' k : ℕ, ENNReal.ofReal
      ((∑ i ∈ Finset.range (k + 1), speedMeasure p μPlus μMinus i) * scaleStep p k)) =
    ∑' i : ℕ, ENNReal.ofReal (jumpLaplaceDefect p μPlus μMinus i) *
      ∑' k : ℕ, ENNReal.ofReal
        ((∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
          (∏ m ∈ Finset.Icc i (i + k), p m)) := by
  let a : ℕ → ℕ → ℝ≥0∞ := fun i k ↦
    if i ≤ k then ENNReal.ofReal (speedMeasure p μPlus μMinus i * scaleStep p k) else 0
  have hlhs :
      (∑' k : ℕ, ENNReal.ofReal
        ((∑ i ∈ Finset.range (k + 1), speedMeasure p μPlus μMinus i) * scaleStep p k)) =
      ∑' k : ℕ, ∑' i : ℕ, a i k := by
    refine tsum_congr fun k ↦ ?_
    have htsum_a : (∑' i : ℕ, a i k) = ∑ i ∈ Finset.range (k + 1), a i k :=
      tsum_eq_sum fun i hi ↦ by
        simp only [Finset.mem_range, not_lt] at hi
        exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega)
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      mul_nonneg (speedMeasure_nonneg hp hμ i) (scaleStep_pos hp k).le, htsum_a]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact (ite_eq_left_iff.mpr fun hnot ↦
      absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hnot).symm
  have hrhs :
      (∑' i : ℕ, ∑' k : ℕ, a i k) =
      ∑' i : ℕ, ENNReal.ofReal (jumpLaplaceDefect p μPlus μMinus i) *
        ∑' k : ℕ, ENNReal.ofReal
          ((∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
            (∏ m ∈ Finset.Icc i (i + k), p m)) := by
    refine tsum_congr fun i ↦ ?_
    rw [tsum_shift_eq_of_zero_lt i
          (fun k hk ↦ ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega)),
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (le_add_right le_rfl) hnot,
      speedMeasure_mul_scaleStep_of_le hp μPlus μMinus (le_add_right le_rfl),
      ENNReal.ofReal_mul (jumpLaplaceDefect_pos hp hμ i).le]
  rw [hlhs, tsum_comm, hrhs]

/-- Equation `\eqref{eqn: explosion change of order}` in `ℝ`: summability equivalence and exact
`tsum` identity when convergent. -/
theorem explosionSeries_eq_tsum_defect
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus) :
    (ExplosionSeriesConv p μPlus μMinus ↔
      (∀ i : ℕ, Summable (fun k : ℕ ↦
        (∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
          (∏ m ∈ Finset.Icc i (i + k), p m))) ∧
      Summable (fun i : ℕ ↦ jumpLaplaceDefect p μPlus μMinus i *
        ∑' k : ℕ, (∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
          (∏ m ∈ Finset.Icc i (i + k), p m))) ∧
    (ExplosionSeriesConv p μPlus μMinus →
      (∑' k : ℕ, (∑ i ∈ Finset.range (k + 1), speedMeasure p μPlus μMinus i) * scaleStep p k) =
      ∑' i : ℕ, jumpLaplaceDefect p μPlus μMinus i *
        ∑' k : ℕ, (∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
          (∏ m ∈ Finset.Icc i (i + k), p m)) := by
  let g : ℕ × ℕ → ℝ := fun q ↦
    if q.1 ≤ q.2 then speedMeasure p μPlus μMinus q.1 * scaleStep p q.2 else 0
  have hg_nn : 0 ≤ g := fun q ↦ by
    dsimp only [g]; split_ifs
    · exact mul_nonneg (speedMeasure_nonneg hp hμ q.1) (scaleStep_pos hp q.2).le
    · exact le_rfl
  have hrow_eq : ∀ i k : ℕ,
      g (i, k + i) = jumpLaplaceDefect p μPlus μMinus i *
        ((∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
          (∏ m ∈ Finset.Icc i (i + k), p m)) := fun i k ↦ by
    simp only [g, Nat.le_add_left, ↓reduceIte]; rw [Nat.add_comm k i]
    exact speedMeasure_mul_scaleStep_of_le hp μPlus μMinus (le_add_right le_rfl)
  have hrow_sum : ∀ i : ℕ,
      Summable (fun k : ℕ ↦ g (i, k)) ↔
        Summable (fun k : ℕ ↦
          (∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
            (∏ m ∈ Finset.Icc i (i + k), p m)) := fun i ↦ by
    rw [← summable_nat_add_iff i (f := fun k ↦ g (i, k)),
      show (fun k : ℕ ↦ g (i, k + i)) = fun k : ℕ ↦ jumpLaplaceDefect p μPlus μMinus i *
        ((∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
          (∏ m ∈ Finset.Icc i (i + k), p m)) from funext (hrow_eq i),
      summable_mul_left_iff (jumpLaplaceDefect_pos hp hμ i).ne']
  have hrow_tsum : ∀ i : ℕ,
      ∑' k : ℕ, g (i, k) =
        jumpLaplaceDefect p μPlus μMinus i *
          ∑' k : ℕ, (∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
            (∏ m ∈ Finset.Icc i (i + k), p m) := fun i ↦ by
    rw [tsum_shift_eq_of_zero_lt i (fun k hk ↦ by simp [g, show ¬ i ≤ k by omega]),
      show (fun d : ℕ ↦ g (i, i + d)) = fun d : ℕ ↦ jumpLaplaceDefect p μPlus μMinus i *
        ((∏ m ∈ Finset.Icc (i + 1) (i + d), (1 - p m)) /
          (∏ m ∈ Finset.Icc i (i + d), p m)) by
          ext d; rw [← hrow_eq i d, Nat.add_comm d i],
      tsum_mul_left]
  have hcol_sum : ∀ k : ℕ, Summable (fun i : ℕ ↦ g (i, k)) := fun k ↦
    summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun i hi ↦ by
      simp only [Finset.mem_range, not_lt] at hi; simp [g, show ¬ i ≤ k by omega]
  have hcol_tsum : ∀ k : ℕ,
      ∑' i : ℕ, g (i, k) =
        (∑ i ∈ Finset.range (k + 1), speedMeasure p μPlus μMinus i) * scaleStep p k := fun k ↦ by
    rw [tsum_eq_sum (s := Finset.range (k + 1)) fun i hi ↦ by
          simp only [Finset.mem_range, not_lt] at hi; simp [g, show ¬ i ≤ k by omega],
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [g, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)]
  have hg_iff_col : Summable g ↔ ExplosionSeriesConv p μPlus μMinus := by
    rw [(Equiv.prodComm ℕ ℕ).summable_iff.symm]
    refine (summable_prod_of_nonneg (f := fun q : ℕ × ℕ ↦ g q.swap) fun q ↦ hg_nn q.swap).trans ?_
    simp only [Prod.swap_prod_mk, hcol_sum, forall_const, true_and, hcol_tsum,
      explosionSeriesConv_iff]
  have hg_iff_row : Summable g ↔
      (∀ i : ℕ, Summable (fun k : ℕ ↦
        (∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
          (∏ m ∈ Finset.Icc i (i + k), p m))) ∧
      Summable (fun i : ℕ ↦ jumpLaplaceDefect p μPlus μMinus i *
        ∑' k : ℕ, (∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
          (∏ m ∈ Finset.Icc i (i + k), p m)) := by
    rw [summable_prod_of_nonneg hg_nn]; simp only [hrow_sum, hrow_tsum]
  refine ⟨hg_iff_col.symm.trans hg_iff_row, fun hexp ↦ ?_⟩
  simpa only [hcol_tsum, hrow_tsum] using
    Summable.tsum_comm (f := fun i k ↦ g (i, k)) (hg_iff_col.mpr hexp)

/-- Equation `\eqref{eqn: implosion change of order}` in `ℝ≥0∞`:
$\sum_{k=0}^\infty \left(\sum_{i=k+1}^\infty \nu_i\right) \delta_k =
\sum_{i=1}^\infty \Phi_i \sum_{k=0}^{i-1} \frac{p_{k+1}\cdots p_{i-1}}{q_{k+1}\cdots q_i}$. -/
theorem implosionSeries_ennreal_eq_tsum_defect
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus) :
    (∑' k : ℕ, (∑' i : ℕ, ENNReal.ofReal (speedMeasure p μPlus μMinus (k + 1 + i))) *
      ENNReal.ofReal (scaleStep p k)) =
    ∑' i : ℕ, ENNReal.ofReal (jumpLaplaceDefect p μPlus μMinus (i + 1)) *
      ∑ k ∈ Finset.range (i + 1), ENNReal.ofReal
        ((∏ m ∈ Finset.Icc (k + 1) i, p m) /
          (∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m))) := by
  let b : ℕ → ℕ → ℝ≥0∞ := fun i k ↦
    if k ≤ i then ENNReal.ofReal (speedMeasure p μPlus μMinus (i + 1) * scaleStep p k) else 0
  have hlhs :
      (∑' k : ℕ, (∑' i : ℕ, ENNReal.ofReal (speedMeasure p μPlus μMinus (k + 1 + i))) *
        ENNReal.ofReal (scaleStep p k)) =
      ∑' k : ℕ, ∑' i : ℕ, b i k := by
    refine tsum_congr fun k ↦ ?_
    rw [← ENNReal.tsum_mul_right,
      tsum_shift_eq_of_zero_lt k (fun i hi ↦ ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega))]
    refine tsum_congr fun i ↦ ?_
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.le_add_right k i) hnot,
      ← ENNReal.ofReal_mul (speedMeasure_nonneg hp hμ (k + 1 + i))]
    congr 2; ring_nf
  have hrhs :
      (∑' i : ℕ, ∑' k : ℕ, b i k) =
      ∑' i : ℕ, ENNReal.ofReal (jumpLaplaceDefect p μPlus μMinus (i + 1)) *
        ∑ k ∈ Finset.range (i + 1), ENNReal.ofReal
          ((∏ m ∈ Finset.Icc (k + 1) i, p m) /
            (∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m))) := by
    refine tsum_congr fun i ↦ ?_
    rw [tsum_eq_sum (s := Finset.range (i + 1)) fun k hk ↦ by
          simp only [Finset.mem_range, not_lt] at hk
          exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [b]
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hki hnot,
      speedMeasure_succ_mul_scaleStep_of_le hp μPlus μMinus hki,
      ENNReal.ofReal_mul (jumpLaplaceDefect_pos hp hμ (i + 1)).le]
  rw [hlhs, tsum_comm, hrhs]

/-- Equation `\eqref{eqn: implosion change of order}` in `ℝ`: summability equivalence and exact
`tsum` identity when convergent. -/
theorem implosionSeries_eq_tsum_defect
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus) :
    (ImplosionSeriesConv p μPlus μMinus ↔
      Summable (fun i : ℕ ↦ jumpLaplaceDefect p μPlus μMinus (i + 1) *
        ∑ k ∈ Finset.range (i + 1),
          (∏ m ∈ Finset.Icc (k + 1) i, p m) /
            (∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m))) ∧
      ¬ Summable (scaleStep p)) ∧
    (ImplosionSeriesConv p μPlus μMinus →
      (∑' k : ℕ, (∑' i : ℕ, speedMeasure p μPlus μMinus (k + 1 + i)) * scaleStep p k) =
      ∑' i : ℕ, jumpLaplaceDefect p μPlus μMinus (i + 1) *
        ∑ k ∈ Finset.range (i + 1),
          (∏ m ∈ Finset.Icc (k + 1) i, p m) /
            (∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m))) := by
  let g : ℕ × ℕ → ℝ := fun q ↦
    if q.2 ≤ q.1 then speedMeasure p μPlus μMinus (q.1 + 1) * scaleStep p q.2 else 0
  have hg_nn : 0 ≤ g := fun q ↦ by
    dsimp only [g]; split_ifs
    · exact mul_nonneg (speedMeasure_nonneg hp hμ (q.1 + 1)) (scaleStep_pos hp q.2).le
    · exact le_rfl
  have hrow_sum : ∀ i : ℕ, Summable (fun k : ℕ ↦ g (i, k)) := fun i ↦
    summable_of_ne_finset_zero (s := Finset.range (i + 1)) fun k hk ↦ by
      simp only [Finset.mem_range, not_lt] at hk; simp [g, show ¬ k ≤ i by omega]
  have hrow_tsum : ∀ i : ℕ,
      ∑' k : ℕ, g (i, k) =
        jumpLaplaceDefect p μPlus μMinus (i + 1) *
          ∑ k ∈ Finset.range (i + 1),
            (∏ m ∈ Finset.Icc (k + 1) i, p m) /
              (∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m)) := fun i ↦ by
    rw [tsum_eq_sum (s := Finset.range (i + 1)) fun k hk ↦ by
          simp only [Finset.mem_range, not_lt] at hk; simp [g, show ¬ k ≤ i by omega],
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [g, hki, ↓reduceIte]; exact speedMeasure_succ_mul_scaleStep_of_le hp μPlus μMinus hki
  have hcol_sum : ∀ k : ℕ,
      Summable (fun i : ℕ ↦ g (i, k)) ↔ Summable (speedMeasure p μPlus μMinus) := fun k ↦ by
    rw [← summable_nat_add_iff k (f := fun i ↦ g (i, k)),
      ← summable_nat_add_iff (k + 1) (f := speedMeasure p μPlus μMinus),
      show (fun i : ℕ ↦ g (i + k, k)) = fun i : ℕ ↦
        speedMeasure p μPlus μMinus (i + (k + 1)) * scaleStep p k by
          ext i; simp only [g, le_add_iff_nonneg_left, zero_le, ↓reduceIte]; ring_nf,
      summable_mul_right_iff (scaleStep_pos hp k).ne']
  have hcol_tsum : ∀ k : ℕ,
      ∑' i : ℕ, g (i, k) =
        (∑' i : ℕ, speedMeasure p μPlus μMinus (k + 1 + i)) * scaleStep p k := fun k ↦ by
    rw [tsum_shift_eq_of_zero_lt k (fun i hi ↦ by simp [g, show ¬ k ≤ i by omega]),
      show (fun d : ℕ ↦ g (k + d, k)) = fun d : ℕ ↦
        speedMeasure p μPlus μMinus (k + 1 + d) * scaleStep p k by
          ext d; simp only [g, le_add_iff_nonneg_right, zero_le, ↓reduceIte]; ring_nf,
      tsum_mul_right]
  have hg_iff_row : Summable g ↔
      Summable (fun i : ℕ ↦ jumpLaplaceDefect p μPlus μMinus (i + 1) *
        ∑ k ∈ Finset.range (i + 1),
          (∏ m ∈ Finset.Icc (k + 1) i, p m) /
            (∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m))) := by
    rw [summable_prod_of_nonneg hg_nn]
    exact ⟨fun ⟨_, h2⟩ ↦ (funext hrow_tsum) ▸ h2,
      fun h ↦ ⟨hrow_sum, (funext hrow_tsum).symm ▸ h⟩⟩
  have hg_iff_col : Summable g ↔
      Summable (speedMeasure p μPlus μMinus) ∧
      Summable (fun k : ℕ ↦
        (∑' i : ℕ, speedMeasure p μPlus μMinus (k + 1 + i)) * scaleStep p k) := by
    rw [(Equiv.prodComm ℕ ℕ).summable_iff.symm]
    refine (summable_prod_of_nonneg (f := fun q : ℕ × ℕ ↦ g q.swap) fun q ↦ hg_nn q.swap).trans ?_
    simp only [Prod.swap_prod_mk, hcol_sum, hcol_tsum]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 0, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun _ ↦ h1, h2⟩⟩
  refine ⟨?_, fun himp ↦ ?_⟩
  · rw [implosionSeriesConv_iff, ← and_assoc, ← hg_iff_col, hg_iff_row]
  · simpa only [hcol_tsum, hrow_tsum] using
      Summable.tsum_comm (f := fun i k ↦ g (i, k)) (hg_iff_col.mpr ⟨himp.1, himp.2.1⟩)

/-- Comparison equivalence for `ExplosionSeriesConv` when `jumpLaplaceDefect` satisfies uniform
eventually two-sided multiplicative bounds against `φ`. -/
lemma explosionSeries_iff_of_defect_bounds
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus)
    {φ : ℕ → ℝ} (hφ : ∀ i : ℕ, 0 ≤ φ i) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hev : ∀ᶠ i in atTop, c₁ * φ i ≤ jumpLaplaceDefect p μPlus μMinus i ∧
      jumpLaplaceDefect p μPlus μMinus i ≤ c₂ * φ i) :
    ExplosionSeriesConv p μPlus μMinus ↔
      (∀ i : ℕ, Summable (fun k : ℕ ↦
        (∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
          (∏ m ∈ Finset.Icc i (i + k), p m))) ∧
      Summable (fun i : ℕ ↦ φ i *
        ∑' k : ℕ, (∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
          (∏ m ∈ Finset.Icc i (i + k), p m)) := by
  rw [(explosionSeries_eq_tsum_defect hp hμ).1]
  exact and_congr_right fun _ ↦ summable_iff_of_eventually_bounds hφ
    (fun i ↦ tsum_nonneg fun k ↦ explosion_inner_nonneg hp i k) hc₁ hev

/-- Comparison equivalence for `ImplosionSeriesConv` when `jumpLaplaceDefect` satisfies uniform
eventually two-sided multiplicative bounds against `φ`. -/
lemma implosionSeries_iff_of_defect_bounds
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus)
    {φ : ℕ → ℝ} (hφ : ∀ i : ℕ, 0 ≤ φ i) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hev : ∀ᶠ i in atTop, c₁ * φ i ≤ jumpLaplaceDefect p μPlus μMinus i ∧
      jumpLaplaceDefect p μPlus μMinus i ≤ c₂ * φ i) :
    ImplosionSeriesConv p μPlus μMinus ↔
      Summable (fun i : ℕ ↦ φ (i + 1) *
        ∑ k ∈ Finset.range (i + 1),
          (∏ m ∈ Finset.Icc (k + 1) i, p m) /
            (∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m))) ∧
      ¬ Summable (scaleStep p) := by
  rw [(implosionSeries_eq_tsum_defect hp hμ).1]
  exact and_congr_left fun _ ↦ summable_iff_of_eventually_bounds (fun i ↦ hφ (i + 1))
    (fun i ↦ zero_le_one.trans (one_le_implosion_inner_sum hp i)) hc₁
    ((tendsto_add_atTop_nat 1).eventually hev)

/-- Convergence of the explosion series implies $\lim_{i \to \infty} \Phi_i = 0$
(`\eqref{eqn: Phi to 0}`). -/
theorem tendsto_jumpLaplaceDefect_zero_of_explosionSeriesConv
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus)
    (hexp : ExplosionSeriesConv p μPlus μMinus) :
    Tendsto (jumpLaplaceDefect p μPlus μMinus) atTop (𝓝 0) := by
  obtain ⟨hinner, houter⟩ := (explosionSeries_eq_tsum_defect hp hμ).1.mp hexp
  refine squeeze_zero (fun i ↦ (jumpLaplaceDefect_pos hp hμ i).le) (fun i ↦ ?_)
    houter.tendsto_atTop_zero
  exact le_mul_of_one_le_right (jumpLaplaceDefect_pos hp hμ i).le
    ((one_le_explosion_inner_zero hp i).trans
      ((hinner i).le_tsum 0 fun k _ ↦ explosion_inner_nonneg hp i k))

/-- Convergence of the implosion series implies $\lim_{i \to \infty} \Phi_i = 0$
(`\eqref{eqn: Phi to 0}`). -/
theorem tendsto_jumpLaplaceDefect_zero_of_implosionSeriesConv
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus)
    (himp : ImplosionSeriesConv p μPlus μMinus) :
    Tendsto (jumpLaplaceDefect p μPlus μMinus) atTop (𝓝 0) := by
  obtain ⟨houter, _⟩ := (implosionSeries_eq_tsum_defect hp hμ).1.mp himp
  rw [← tendsto_add_atTop_iff_nat 1]
  exact squeeze_zero (fun i ↦ (jumpLaplaceDefect_pos hp hμ (i + 1)).le)
    (fun i ↦ le_mul_of_one_le_right (jumpLaplaceDefect_pos hp hμ (i + 1)).le
      (one_le_implosion_inner_sum hp i)) houter.tendsto_atTop_zero

/-- Equation `\eqref{eqn: Phi to 0}`: convergence of either the explosion series or the implosion
series implies $\lim_{i \to \infty} \Phi_i = 0$. -/
theorem tendsto_jumpLaplaceDefect_zero_of_explosionOrImplosion
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus)
    (hconv : ExplosionSeriesConv p μPlus μMinus ∨ ImplosionSeriesConv p μPlus μMinus) :
    Tendsto (jumpLaplaceDefect p μPlus μMinus) atTop (𝓝 0) :=
  hconv.elim (tendsto_jumpLaplaceDefect_zero_of_explosionSeriesConv hp hμ)
    (tendsto_jumpLaplaceDefect_zero_of_implosionSeriesConv hp hμ)

end Papers.arxiv_2511_11076
