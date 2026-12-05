module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jackson Graves, Daniel X. Guo, Ridge
   Shepherd, Alexander Young, "Modeling Tennis In-Match Momentum Using Probability Method",
   arXiv:2509.22670 (v1), https://arxiv.org/abs/2509.22670. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rally-Count Efficiency

This module formalizes the rally-count efficiency model of Graves, Guo, Shepherd, and Young
(`arXiv:2509.22670v1`, Section 2.3 and Figures 1, 3, and 6) under standard Lean axioms.

For a decay parameter `r` (`r > 1`) and a point lasting `k` rallies (`k = 0` for an ace), the
point winner's efficiency is defined by
`efficiency r k = 2 - ∑ n ∈ Finset.range (k + 1), 1 / r ^ n`.
Shorter rallies yield higher efficiency (`efficiency r 0 = 1`), while longer rallies decrease
monotonically toward the geometric-series limit `asymptoticEfficiency r = (r - 2) / (r - 1)`.
The threshold `r ≥ 2` is sharp for global nonnegativity: when `r ≥ 2`, `efficiency r k` remains
in `(0, 1]` for all `k`, whereas when `1 < r < 2` it eventually becomes negative. In match plots,
the point loser is assigned the complementary efficiency `loserEfficiency r k = 1 - efficiency r k`,
so both players' efficiencies sum to `1` on every point.

## Main declarations

* `efficiency` and `efficiency_def`: point-winner rally-count efficiency and its unfolding lemma.
* `efficiency_zero`, `efficiency_one`, `efficiency_two`, `efficiency_three`, `efficiency_succ`:
  small-rally specializations and the one-step rally recurrence.
* `efficiency_strictAnti`, `efficiency_antitone`, `efficiency_le_one`, `efficiency_eq_one_iff`,
  `efficiency_strictMono_param`: monotonicity in `k` and `r` and the unit upper bound.
* `asymptoticEfficiency`, `asymptoticEfficiency_def`, `efficiency_eq_closedForm`,
  `efficiency_eq_one_sub`, `asymptoticEfficiency_lt_efficiency`, `tendsto_efficiency_atTop`:
  geometric-series closed forms and large-rally limit.
* `efficiency_pos_of_two_le`, `efficiency_mem_unitInterval`, `exists_rallyCount_efficiency_neg`:
  sharp `r ≥ 2` unit-interval threshold versus negativity for `1 < r < 2`.
* `loserEfficiency`, `loserEfficiency_def`, `efficiency_add_loserEfficiency`,
  `loserEfficiency_zero`, `loserEfficiency_strictMono`, `loserEfficiency_mem_unitInterval`,
  `tendsto_loserEfficiency_atTop`: complementary point-loser efficiency and its asymptotic limit.

## Source correspondence

* Section 2.3, Equations (3)–(5): `efficiency`, `efficiency_three`, `efficiency_zero`.
* Figures 1, 3, and 6 (`set_3.png`, `eff_alc_djo.png`, `alc_med_eff.png`): point-winner and
  point-loser efficiency pairs `(efficiency r k, loserEfficiency r k)` summing to `1` and lying
  in `[0, 1]` for `r ≥ 2` (with `r ≈ 3.1` in the match trajectories).
-/

@[expose] public section

namespace Papers.arxiv_2509_22670

/-- Rally-count efficiency of a point winner for decay base `r` and `k` rallies. -/
noncomputable def efficiency (r : ℝ) (k : ℕ) : ℝ :=
  2 - ∑ n ∈ Finset.range (k + 1), 1 / r ^ n

/-- Definitional unfolding lemma for `efficiency`. -/
theorem efficiency_def (r : ℝ) (k : ℕ) :
    efficiency r k = 2 - ∑ n ∈ Finset.range (k + 1), 1 / r ^ n :=
  rfl

/-- An ace (`k = 0` rallies) yields unit efficiency `1`. -/
@[simp]
theorem efficiency_zero (r : ℝ) : efficiency r 0 = 1 := by
  simp [efficiency]
  norm_num

/-- Efficiency for a single-rally point. -/
theorem efficiency_one (r : ℝ) : efficiency r 1 = 1 - 1 / r := by
  simp [efficiency, Finset.sum_range_succ]
  ring

/-- Efficiency for a two-rally point. -/
theorem efficiency_two (r : ℝ) : efficiency r 2 = 1 - 1 / r - 1 / r ^ 2 := by
  simp [efficiency, Finset.sum_range_succ]
  ring

/-- Efficiency for a three-rally point. -/
theorem efficiency_three (r : ℝ) :
    efficiency r 3 = 1 - 1 / r - 1 / r ^ 2 - 1 / r ^ 3 := by
  simp [efficiency, Finset.sum_range_succ]
  ring

/-- Recurrence relation for rally-count efficiency when adding one rally. -/
theorem efficiency_succ (r : ℝ) (k : ℕ) :
    efficiency r (k + 1) = efficiency r k - 1 / r ^ (k + 1) := by
  simp [efficiency, Finset.sum_range_succ]
  ring

/-- For decay base `r > 1`, rally-count efficiency is strictly decreasing in the rally count. -/
theorem efficiency_strictAnti {r : ℝ} (hr : 1 < r) : StrictAnti (efficiency r) := by
  refine strictAnti_nat_of_succ_lt fun k => ?_
  rw [efficiency_succ]
  have hpos : (0 : ℝ) < 1 / r ^ (k + 1) := by positivity
  linarith

/-- For decay base `r ≥ 1`, rally-count efficiency is antitone in the rally count. -/
theorem efficiency_antitone {r : ℝ} (hr : 1 ≤ r) : Antitone (efficiency r) := by
  refine antitone_nat_of_succ_le fun k => ?_
  rw [efficiency_succ]
  have hnonneg : (0 : ℝ) ≤ 1 / r ^ (k + 1) := by positivity
  linarith

/-- For any positive decay base `r > 0`, rally-count efficiency never exceeds `1`. -/
theorem efficiency_le_one {r : ℝ} (hr : 0 < r) (k : ℕ) : efficiency r k ≤ 1 := by
  rw [efficiency]
  have hle : (1 : ℝ) ≤ ∑ n ∈ Finset.range (k + 1), 1 / r ^ n := by
    have hmem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
    have hnonneg : ∀ n ∈ Finset.range (k + 1), (0 : ℝ) ≤ 1 / r ^ n :=
      fun n _ => by positivity
    simpa using Finset.single_le_sum hnonneg hmem
  linarith

/-- For `r > 1`, rally-count efficiency equals `1` if and only if the point is an ace (`k = 0`). -/
theorem efficiency_eq_one_iff {r : ℝ} (hr : 1 < r) (k : ℕ) : efficiency r k = 1 ↔ k = 0 := by
  rcases k with _ | k
  · simp
  · have hlt : efficiency r (k + 1) < efficiency r 0 :=
      efficiency_strictAnti hr (Nat.succ_pos k)
    rw [efficiency_zero] at hlt
    exact ⟨fun h => absurd h hlt.ne, fun h => absurd h (Nat.succ_ne_zero k)⟩

/-- For a positive rally count `k > 0`, efficiency is strictly increasing in the decay base `r`. -/
theorem efficiency_strictMono_param {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h : r₁ < r₂) {k : ℕ}
    (hk : 0 < k) : efficiency r₁ k < efficiency r₂ k := by
  simp only [efficiency]
  have hsum : ∑ n ∈ Finset.range (k + 1), 1 / r₂ ^ n <
      ∑ n ∈ Finset.range (k + 1), 1 / r₁ ^ n := by
    refine Finset.sum_lt_sum ?_ ?_
    · intro n _
      exact one_div_le_one_div_of_le (pow_pos hr₁ n) (pow_le_pow_left₀ hr₁.le h.le n)
    · refine ⟨1, Finset.mem_range.mpr (Nat.succ_lt_succ hk), ?_⟩
      simpa using one_div_lt_one_div_of_lt hr₁ h
  linarith

/-- Limiting rally-count efficiency as the number of rallies tends to infinity. -/
noncomputable def asymptoticEfficiency (r : ℝ) : ℝ :=
  (r - 2) / (r - 1)

/-- Definitional unfolding lemma for `asymptoticEfficiency`. -/
theorem asymptoticEfficiency_def (r : ℝ) :
    asymptoticEfficiency r = (r - 2) / (r - 1) :=
  rfl

/-- Geometric-series closed form for rally-count efficiency. -/
theorem efficiency_eq_closedForm {r : ℝ} (hr : r ≠ 1) (hr0 : r ≠ 0) (k : ℕ) :
    efficiency r k = (r - 2 + r⁻¹ ^ k) / (r - 1) := by
  rw [efficiency]
  have hinv : r⁻¹ ≠ 1 := inv_ne_one.mpr hr
  have hsum : ∑ n ∈ Finset.range (k + 1), 1 / r ^ n = (r⁻¹ ^ (k + 1) - 1) / (r⁻¹ - 1) := by
    simpa only [one_div, inv_pow] using geom_sum_eq hinv (k + 1)
  rw [hsum]
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hinv1 : r⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hinv
  rw [pow_succ']
  field_simp
  ring

/-- Alternative closed form expressing rally-count efficiency as `1` minus a remainder term. -/
theorem efficiency_eq_one_sub {r : ℝ} (hr : r ≠ 1) (hr0 : r ≠ 0) (k : ℕ) :
    efficiency r k = 1 - (1 - r⁻¹ ^ k) / (r - 1) := by
  rw [efficiency_eq_closedForm hr hr0 k]
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  field_simp
  ring

/-- For `r > 1`, rally-count efficiency strictly exceeds its asymptotic limit for every `k`. -/
theorem asymptoticEfficiency_lt_efficiency {r : ℝ} (hr : 1 < r) (k : ℕ) :
    asymptoticEfficiency r < efficiency r k := by
  rw [asymptoticEfficiency, efficiency_eq_closedForm hr.ne' (by linarith) k]
  have hpos : (0 : ℝ) < r⁻¹ ^ k := by positivity
  exact div_lt_div_of_pos_right (by linarith) (sub_pos.mpr hr)

/-- As the rally count `k` tends to infinity, efficiency converges to `(r - 2) / (r - 1)`. -/
theorem tendsto_efficiency_atTop {r : ℝ} (hr : 1 < r) :
    Filter.Tendsto (efficiency r) Filter.atTop (nhds (asymptoticEfficiency r)) := by
  have hcongr : ∀ k : ℕ, (r - 2 + r⁻¹ ^ k) / (r - 1) = efficiency r k :=
    fun k => (efficiency_eq_closedForm hr.ne' (by linarith) k).symm
  refine Filter.Tendsto.congr hcongr ?_
  have hpow : Filter.Tendsto (fun k : ℕ => r⁻¹ ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr)
  simpa [asymptoticEfficiency] using
    ((tendsto_const_nhds.add hpow).div_const (r - 1))

/-- For `r ≥ 2`, rally-count efficiency is strictly positive for every rally count. -/
theorem efficiency_pos_of_two_le {r : ℝ} (hr : 2 ≤ r) (k : ℕ) : 0 < efficiency r k := by
  have hr1 : 1 < r := by linarith
  have hasymp : 0 ≤ asymptoticEfficiency r :=
    div_nonneg (by linarith) (by linarith)
  exact lt_of_le_of_lt hasymp (asymptoticEfficiency_lt_efficiency hr1 k)

/-- For `r ≥ 2`, rally-count efficiency always lies in the closed unit interval `[0, 1]`. -/
theorem efficiency_mem_unitInterval {r : ℝ} (hr : 2 ≤ r) (k : ℕ) :
    efficiency r k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(efficiency_pos_of_two_le hr k).le, efficiency_le_one (by linarith) k⟩

/-- When `1 < r < 2`, sufficiently long rallies produce strictly negative efficiency. -/
theorem exists_rallyCount_efficiency_neg {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) :
    ∃ k : ℕ, efficiency r k < 0 := by
  have hneg : asymptoticEfficiency r < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  exact ((tendsto_efficiency_atTop hr1).eventually (Iio_mem_nhds hneg)).exists

/-- Complementary rally-count efficiency assigned to the point loser. -/
noncomputable def loserEfficiency (r : ℝ) (k : ℕ) : ℝ :=
  1 - efficiency r k

/-- Definitional unfolding lemma for `loserEfficiency`. -/
theorem loserEfficiency_def (r : ℝ) (k : ℕ) :
    loserEfficiency r k = 1 - efficiency r k :=
  rfl

/-- Winner and loser efficiencies on any point sum to `1`. -/
@[simp]
theorem efficiency_add_loserEfficiency (r : ℝ) (k : ℕ) :
    efficiency r k + loserEfficiency r k = 1 := by
  simp [loserEfficiency]

/-- On an ace (`k = 0`), the point loser has efficiency `0`. -/
@[simp]
theorem loserEfficiency_zero (r : ℝ) : loserEfficiency r 0 = 0 := by
  simp [loserEfficiency]

/-- For `r > 1`, point-loser efficiency is strictly increasing in the rally count. -/
theorem loserEfficiency_strictMono {r : ℝ} (hr : 1 < r) : StrictMono (loserEfficiency r) :=
  fun _ _ h => sub_lt_sub_left (efficiency_strictAnti hr h) 1

/-- For `r ≥ 2`, point-loser efficiency lies in the closed unit interval `[0, 1]`. -/
theorem loserEfficiency_mem_unitInterval {r : ℝ} (hr : 2 ≤ r) (k : ℕ) :
    loserEfficiency r k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [loserEfficiency]
  have hmem := efficiency_mem_unitInterval hr k
  exact ⟨by linarith [hmem.1, hmem.2], by linarith [hmem.1, hmem.2]⟩

/-- As the rally count `k` tends to infinity, point-loser efficiency converges to `1 / (r - 1)`. -/
theorem tendsto_loserEfficiency_atTop {r : ℝ} (hr : 1 < r) :
    Filter.Tendsto (loserEfficiency r) Filter.atTop (nhds (1 / (r - 1))) := by
  have heq : 1 - asymptoticEfficiency r = 1 / (r - 1) := by
    rw [asymptoticEfficiency]
    have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr.ne'
    field_simp
    ring
  have hsub : Filter.Tendsto (loserEfficiency r) Filter.atTop
      (nhds (1 - asymptoticEfficiency r)) :=
    tendsto_const_nhds.sub (tendsto_efficiency_atTop hr)
  rwa [heq] at hsub

end Papers.arxiv_2509_22670
