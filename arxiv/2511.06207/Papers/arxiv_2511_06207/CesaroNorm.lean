module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Li, Xinsheng Wang, Jianjie Zhao, "Mean
   Li-Yorke chaos for a sequence of operators on Banach spaces", arXiv:2511.06207,
   https://arxiv.org/abs/2511.06207v1, DOI: https://doi.org/10.1007/s10473-026-0308-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.PNat.Interval

import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Cesàro Norm Averages and Extended Asymptotic Limits

This module develops Cesàro norm averages for sequences of bounded linear operators between normed
spaces over `𝕜` (`[RCLike 𝕜]`), together with their extended upper limit, lower limit, and
supremum valued in `ℝ≥0∞` along `ℕ+`, and proves their algebraic, continuity, order/filter,
subsequence, and index-shift invariance properties under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_06207.cesaroNormAvg`: `n`-th Cesàro norm average
  `(∑ i ∈ Finset.Icc 1 n, ‖T i x‖) / n`.
- `Papers.arxiv_2511_06207.cesaroNormAvgENN`: `ℝ≥0∞`-valued `n`-th Cesàro norm average.
- `Papers.arxiv_2511_06207.meanLimsup`, `Papers.arxiv_2511_06207.meanLiminf`,
  `Papers.arxiv_2511_06207.meanSup`: upper limit, lower limit, and supremum of Cesàro norm
  averages in `ℝ≥0∞`, together with scaling, subadditivity, subsequence characterizations,
  finiteness equivalence (`meanLimsup_lt_top_iff_meanSup_lt_top`), and shift invariance
  (`meanLimsup_shift_eq`).

## Source correspondence

Corresponds to the Cesàro norm average expressions in Sections 2–4 of
`main.tex` (`arXiv:2511.06207v1`).

## Formalization Notes

None.
-/

public section

open scoped ENNReal Topology

namespace Papers.arxiv_2511_06207

section Operators

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-! ### Cesàro norm averages and extended limits -/

/-- The `n`-th Cesàro norm average `(1 / n) * ∑ i ∈ [1, n], ‖T i x‖` of an operator sequence `T`
at a vector `x`. -/
noncomputable def cesaroNormAvg (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x : X) : ℝ :=
  (∑ i ∈ Finset.Icc (1 : ℕ+) n, ‖T i x‖) / (n : ℕ)

/-- The `n`-th Cesàro norm average of `T` at `x` viewed in `ℝ≥0∞`. -/
noncomputable def cesaroNormAvgENN (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (cesaroNormAvg T n x)

/-- The upper Cesàro norm limit `limsup_{n → ∞} (1 / n) ∑_{i=1}^n ‖T_i x‖` in `ℝ≥0∞`. -/
noncomputable def meanLimsup (T : ℕ+ → X →L[𝕜] Y) (x : X) : ℝ≥0∞ :=
  Filter.limsup (fun n : ℕ+ ↦ cesaroNormAvgENN T n x) Filter.atTop

/-- The lower Cesàro norm limit `liminf_{n → ∞} (1 / n) ∑_{i=1}^n ‖T_i x‖` in `ℝ≥0∞`. -/
noncomputable def meanLiminf (T : ℕ+ → X →L[𝕜] Y) (x : X) : ℝ≥0∞ :=
  Filter.liminf (fun n : ℕ+ ↦ cesaroNormAvgENN T n x) Filter.atTop

/-- The supremum `⨆ n : ℕ+, (1 / n) ∑_{i=1}^n ‖T_i x‖` of Cesàro norm averages in `ℝ≥0∞`. -/
noncomputable def meanSup (T : ℕ+ → X →L[𝕜] Y) (x : X) : ℝ≥0∞ :=
  ⨆ n : ℕ+, cesaroNormAvgENN T n x

/-- Definitional unfolding of `cesaroNormAvg`. -/
theorem cesaroNormAvg_def (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x : X) :
    cesaroNormAvg T n x = (∑ i ∈ Finset.Icc (1 : ℕ+) n, ‖T i x‖) / (n : ℕ) := by
  unfold cesaroNormAvg
  rfl

/-- Definitional unfolding of `cesaroNormAvgENN`. -/
theorem cesaroNormAvgENN_def (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x : X) :
    cesaroNormAvgENN T n x = ENNReal.ofReal (cesaroNormAvg T n x) := by
  unfold cesaroNormAvgENN
  rfl

/-- Definitional unfolding of `meanLimsup`. -/
theorem meanLimsup_def (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    meanLimsup T x = Filter.limsup (fun n : ℕ+ ↦ cesaroNormAvgENN T n x) Filter.atTop := by
  unfold meanLimsup
  rfl

/-- Definitional unfolding of `meanLiminf`. -/
theorem meanLiminf_def (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    meanLiminf T x = Filter.liminf (fun n : ℕ+ ↦ cesaroNormAvgENN T n x) Filter.atTop := by
  unfold meanLiminf
  rfl

/-- Definitional unfolding of `meanSup`. -/
theorem meanSup_def (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    meanSup T x = ⨆ n : ℕ+, cesaroNormAvgENN T n x := by
  unfold meanSup
  rfl

/-! ### Basic properties of `cesaroNormAvg` -/

lemma cesaroNormAvg_nonneg (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x : X) :
    0 ≤ cesaroNormAvg T n x := by
  rw [cesaroNormAvg_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg _)

@[simp, grind =]
lemma cesaroNormAvg_zero (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) :
    cesaroNormAvg T n 0 = 0 := by
  simp [cesaroNormAvg_def]

@[simp, grind =]
lemma cesaroNormAvg_neg (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x : X) :
    cesaroNormAvg T n (-x) = cesaroNormAvg T n x := by
  simp [cesaroNormAvg_def]

lemma cesaroNormAvg_sub_comm (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x y : X) :
    cesaroNormAvg T n (x - y) = cesaroNormAvg T n (y - x) := by
  rw [← neg_sub y x, cesaroNormAvg_neg]

@[simp, grind =]
lemma cesaroNormAvg_smul (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (c : 𝕜) (x : X) :
    cesaroNormAvg T n (c • x) = ‖c‖ * cesaroNormAvg T n x := by
  simp only [cesaroNormAvg_def, map_smul, norm_smul, ← Finset.mul_sum, mul_div_assoc]

lemma cesaroNormAvg_add_le (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x y : X) :
    cesaroNormAvg T n (x + y) ≤ cesaroNormAvg T n x + cesaroNormAvg T n y := by
  simp only [cesaroNormAvg_def, ← add_div, ← Finset.sum_add_distrib]
  gcongr with i _
  rw [map_add]
  exact norm_add_le _ _

lemma cesaroNormAvg_sub_le (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x y : X) :
    cesaroNormAvg T n (x - y) ≤ cesaroNormAvg T n x + cesaroNormAvg T n y := by
  simpa [sub_eq_add_neg, cesaroNormAvg_neg] using cesaroNormAvg_add_le T n x (-y)

lemma cesaroNormAvg_sub_eq_sum_norm_sub (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x y : X) :
    cesaroNormAvg T n (x - y) = (∑ i ∈ Finset.Icc (1 : ℕ+) n, ‖T i x - T i y‖) / (n : ℕ) := by
  simp [cesaroNormAvg_def]

lemma continuous_cesaroNormAvg (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) :
    Continuous (cesaroNormAvg T n) := by
  unfold cesaroNormAvg
  fun_prop

lemma continuous_cesaroNormAvg_sub (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) :
    Continuous (fun p : X × X ↦ cesaroNormAvg T n (p.1 - p.2)) :=
  (continuous_cesaroNormAvg T n).comp (continuous_fst.sub continuous_snd)

lemma cesaroNormAvg_le_norm_mul (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x : X) :
    cesaroNormAvg T n x ≤ ((∑ i ∈ Finset.Icc (1 : ℕ+) n, ‖T i‖) / (n : ℕ)) * ‖x‖ := by
  rw [cesaroNormAvg_def, div_mul_eq_mul_div, Finset.sum_mul]
  gcongr with i _
  exact (T i).le_opNorm x

/-! ### Basic properties of `cesaroNormAvgENN` -/

@[simp, grind =]
lemma cesaroNormAvgENN_zero (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) :
    cesaroNormAvgENN T n 0 = 0 := by
  simp [cesaroNormAvgENN_def]

@[simp, grind =]
lemma cesaroNormAvgENN_neg (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x : X) :
    cesaroNormAvgENN T n (-x) = cesaroNormAvgENN T n x := by
  simp [cesaroNormAvgENN_def]

lemma cesaroNormAvgENN_sub_comm (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x y : X) :
    cesaroNormAvgENN T n (x - y) = cesaroNormAvgENN T n (y - x) := by
  rw [cesaroNormAvgENN_def, cesaroNormAvg_sub_comm, ← cesaroNormAvgENN_def]

@[simp, grind =]
lemma cesaroNormAvgENN_smul (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (c : 𝕜) (x : X) :
    cesaroNormAvgENN T n (c • x) = ENNReal.ofReal ‖c‖ * cesaroNormAvgENN T n x := by
  rw [cesaroNormAvgENN_def, cesaroNormAvg_smul, ENNReal.ofReal_mul (norm_nonneg c),
    ← cesaroNormAvgENN_def]

lemma cesaroNormAvgENN_add_le (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x y : X) :
    cesaroNormAvgENN T n (x + y) ≤ cesaroNormAvgENN T n x + cesaroNormAvgENN T n y := by
  rw [cesaroNormAvgENN_def, cesaroNormAvgENN_def, cesaroNormAvgENN_def,
    ← ENNReal.ofReal_add (cesaroNormAvg_nonneg T n x) (cesaroNormAvg_nonneg T n y)]
  exact ENNReal.ofReal_le_ofReal (cesaroNormAvg_add_le T n x y)

lemma cesaroNormAvgENN_ne_top (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x : X) :
    cesaroNormAvgENN T n x ≠ ⊤ := by
  rw [cesaroNormAvgENN_def]
  exact ENNReal.ofReal_ne_top

lemma cesaroNormAvgENN_lt_ofReal_iff (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x : X) {r : ℝ} (hr : 0 < r) :
    cesaroNormAvgENN T n x < ENNReal.ofReal r ↔ cesaroNormAvg T n x < r := by
  rw [cesaroNormAvgENN_def, ENNReal.ofReal_lt_ofReal_iff hr]

lemma cesaroNormAvgENN_le_ofReal_iff (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x : X) {r : ℝ} (hr : 0 ≤ r) :
    cesaroNormAvgENN T n x ≤ ENNReal.ofReal r ↔ cesaroNormAvg T n x ≤ r := by
  rw [cesaroNormAvgENN_def, ENNReal.ofReal_le_ofReal_iff hr]

lemma ofReal_lt_cesaroNormAvgENN_iff (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x : X) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal r < cesaroNormAvgENN T n x ↔ r < cesaroNormAvg T n x := by
  rw [cesaroNormAvgENN_def, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr]

lemma ofReal_le_cesaroNormAvgENN_iff (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x : X) {r : ℝ} :
    ENNReal.ofReal r ≤ cesaroNormAvgENN T n x ↔ r ≤ cesaroNormAvg T n x := by
  rw [cesaroNormAvgENN_def, ENNReal.ofReal_le_ofReal_iff (cesaroNormAvg_nonneg T n x)]

/-! ### Basic properties of `meanLimsup`, `meanLiminf`, and `meanSup` -/

@[simp, grind =]
lemma meanLimsup_zero (T : ℕ+ → X →L[𝕜] Y) : meanLimsup T 0 = 0 := by
  simp [meanLimsup_def]

@[simp, grind =]
lemma meanLiminf_zero (T : ℕ+ → X →L[𝕜] Y) : meanLiminf T 0 = 0 := by
  simp [meanLiminf_def]

@[simp, grind =]
lemma meanSup_zero (T : ℕ+ → X →L[𝕜] Y) : meanSup T 0 = 0 := by
  simp [meanSup_def]

@[simp, grind =]
lemma meanLimsup_neg (T : ℕ+ → X →L[𝕜] Y) (x : X) : meanLimsup T (-x) = meanLimsup T x := by
  simp [meanLimsup_def]

@[simp, grind =]
lemma meanLiminf_neg (T : ℕ+ → X →L[𝕜] Y) (x : X) : meanLiminf T (-x) = meanLiminf T x := by
  simp [meanLiminf_def]

@[simp, grind =]
lemma meanSup_neg (T : ℕ+ → X →L[𝕜] Y) (x : X) : meanSup T (-x) = meanSup T x := by
  simp [meanSup_def]

lemma meanLimsup_sub_comm (T : ℕ+ → X →L[𝕜] Y) (x y : X) :
    meanLimsup T (x - y) = meanLimsup T (y - x) := by
  rw [← neg_sub y x, meanLimsup_neg]

lemma meanLiminf_sub_comm (T : ℕ+ → X →L[𝕜] Y) (x y : X) :
    meanLiminf T (x - y) = meanLiminf T (y - x) := by
  rw [← neg_sub y x, meanLiminf_neg]

lemma meanSup_sub_comm (T : ℕ+ → X →L[𝕜] Y) (x y : X) :
    meanSup T (x - y) = meanSup T (y - x) := by
  rw [← neg_sub y x, meanSup_neg]

@[simp, grind =]
lemma meanLimsup_smul (T : ℕ+ → X →L[𝕜] Y) (c : 𝕜) (x : X) :
    meanLimsup T (c • x) = ENNReal.ofReal ‖c‖ * meanLimsup T x := by
  simp only [meanLimsup_def, cesaroNormAvgENN_smul]
  exact ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top

@[simp, grind =]
lemma meanLiminf_smul (T : ℕ+ → X →L[𝕜] Y) (c : 𝕜) (x : X) :
    meanLiminf T (c • x) = ENNReal.ofReal ‖c‖ * meanLiminf T x := by
  simp only [meanLiminf_def, cesaroNormAvgENN_smul]
  exact ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top

@[simp, grind =]
lemma meanSup_smul (T : ℕ+ → X →L[𝕜] Y) (c : 𝕜) (x : X) :
    meanSup T (c • x) = ENNReal.ofReal ‖c‖ * meanSup T x := by
  simp only [meanSup_def, cesaroNormAvgENN_smul, ENNReal.mul_iSup]

lemma meanLimsup_add_le (T : ℕ+ → X →L[𝕜] Y) (x y : X) :
    meanLimsup T (x + y) ≤ meanLimsup T x + meanLimsup T y := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  have hx_lt : meanLimsup T x < ⊤ := le_self_add.trans_lt htop
  have hy_lt : meanLimsup T y < ⊤ := le_add_self.trans_lt htop
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr hε).ne'
  have hx_ev :
      ∀ᶠ n : ℕ+ in Filter.atTop, cesaroNormAvgENN T n x < meanLimsup T x + (ε : ℝ≥0∞) / 2 := by
    rw [meanLimsup_def] at hx_lt ⊢
    exact Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hx_lt.ne hε2.ne')
  have hy_ev :
      ∀ᶠ n : ℕ+ in Filter.atTop, cesaroNormAvgENN T n y < meanLimsup T y + (ε : ℝ≥0∞) / 2 := by
    rw [meanLimsup_def] at hy_lt ⊢
    exact Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hy_lt.ne hε2.ne')
  rw [meanLimsup_def]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hx_ev, hy_ev] with n hnx hny
  have hsum : cesaroNormAvgENN T n (x + y) ≤
      (meanLimsup T x + (ε : ℝ≥0∞) / 2) + (meanLimsup T y + (ε : ℝ≥0∞) / 2) :=
    (cesaroNormAvgENN_add_le T n x y).trans (add_le_add hnx.le hny.le)
  have heq : (meanLimsup T x + (ε : ℝ≥0∞) / 2) + (meanLimsup T y + (ε : ℝ≥0∞) / 2) =
      meanLimsup T x + meanLimsup T y + (ε : ℝ≥0∞) := by
    calc
      (meanLimsup T x + (ε : ℝ≥0∞) / 2) + (meanLimsup T y + (ε : ℝ≥0∞) / 2)
        = (meanLimsup T x + meanLimsup T y) + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ac_rfl
      _ = meanLimsup T x + meanLimsup T y + (ε : ℝ≥0∞) := by rw [ENNReal.add_halves]
  exact heq ▸ hsum

lemma meanSup_add_le (T : ℕ+ → X →L[𝕜] Y) (x y : X) :
    meanSup T (x + y) ≤ meanSup T x + meanSup T y := by
  rw [meanSup_def, meanSup_def, meanSup_def]
  refine iSup_le fun n ↦ (cesaroNormAvgENN_add_le T n x y).trans ?_
  exact add_le_add (le_iSup (fun m ↦ cesaroNormAvgENN T m x) n)
    (le_iSup (fun m ↦ cesaroNormAvgENN T m y) n)

lemma meanLiminf_le_meanLimsup (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    meanLiminf T x ≤ meanLimsup T x := by
  rw [meanLiminf_def, meanLimsup_def]
  exact Filter.liminf_le_limsup

lemma cesaroNormAvgENN_le_meanSup (T : ℕ+ → X →L[𝕜] Y) (n : ℕ+) (x : X) :
    cesaroNormAvgENN T n x ≤ meanSup T x := by
  rw [meanSup_def]
  exact le_iSup (fun m ↦ cesaroNormAvgENN T m x) n

lemma meanLimsup_le_meanSup (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    meanLimsup T x ≤ meanSup T x := by
  rw [meanLimsup_def]
  exact Filter.limsup_le_of_le (by isBoundedDefault)
    (Filter.Eventually.of_forall fun n ↦ cesaroNormAvgENN_le_meanSup T n x)

/-! ### Order, filter, subsequence, and shift characterizations -/

lemma meanLiminf_eq_zero_iff (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    meanLiminf T x = 0 ↔ ∀ ε > 0, ∀ N : ℕ+, ∃ n ≥ N, cesaroNormAvg T n x < ε := by
  rw [meanLiminf_def, ← le_zero_iff, Filter.liminf_le_iff]
  constructor
  · intro h ε hε N
    have hfreq := h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨n, hn, hlt⟩ := hfreq N
    exact ⟨n, hn, (cesaroNormAvgENN_lt_ofReal_iff T n x hε).mp hlt⟩
  · intro h b hb
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨r, hr0, hrb⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ b := by
      rcases eq_or_ne b ⊤ with rfl | htop
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨b.toReal, ENNReal.toReal_pos hb.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
    obtain ⟨n, hn, hlt⟩ := h r hr0 N
    exact ⟨n, hn, ((cesaroNormAvgENN_lt_ofReal_iff T n x hr0).mpr hlt).trans_le hrb⟩

lemma meanLiminf_eq_zero_iff_exists_strictMono (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    meanLiminf T x = 0 ↔
      ∃ s : ℕ → ℕ+, StrictMono s ∧
        Filter.Tendsto (fun k ↦ cesaroNormAvg T (s k) x) Filter.atTop (nhds 0) := by
  rw [meanLiminf_eq_zero_iff]
  constructor
  · intro h
    have hstep : ∀ (N : ℕ+) (k : ℕ),
        ∃ n : ℕ+, N < n ∧ cesaroNormAvg T n x < 1 / ((k : ℝ) + 1) := by
      intro N k
      obtain ⟨n, hn, hlt⟩ := h (1 / ((k : ℝ) + 1)) (by positivity) (N + 1)
      exact ⟨n, lt_of_lt_of_le (PNat.lt_add_right N 1) hn, hlt⟩
    choose next hnext_gt hnext_lt using hstep
    obtain ⟨n₀, _, hn₀⟩ := h 1 one_pos 1
    let s : ℕ → ℕ+ := Nat.rec n₀ fun k prev ↦ next prev (k + 1)
    have hs_mono : StrictMono s := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (s k) (k + 1)
    have hs_lt : ∀ k : ℕ, cesaroNormAvg T (s k) x < 1 / ((k : ℝ) + 1) := by
      intro k
      cases k with
      | zero => simpa [s] using hn₀
      | succ k => simpa [s] using hnext_lt (s k) (k + 1)
    refine ⟨s, hs_mono, squeeze_zero (fun k ↦ cesaroNormAvg_nonneg T (s k) x)
      (fun k ↦ (hs_lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  · rintro ⟨s, hs, htend⟩ ε hε N
    have h1 : ∀ᶠ k in Filter.atTop, cesaroNormAvg T (s k) x < ε :=
      (tendsto_order.mp htend).2 ε hε
    have h2 : ∀ᶠ k in Filter.atTop, N ≤ s k := by
      have hnat : StrictMono (fun k : ℕ ↦ (s k : ℕ)) := fun a b hab ↦ hs hab
      filter_upwards [hnat.tendsto_atTop.eventually (Filter.eventually_ge_atTop (N : ℕ))] with k hk
      exact hk
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    exact ⟨s k, hk2, hk1⟩

lemma meanLimsup_eq_zero_iff_tendsto (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    meanLimsup T x = 0 ↔
      Filter.Tendsto (fun n : ℕ+ ↦ cesaroNormAvg T n x) Filter.atTop (nhds 0) := by
  constructor
  · intro h
    rw [tendsto_order]
    refine ⟨fun a ha ↦ Filter.Eventually.of_forall fun n ↦
      ha.trans_le (cesaroNormAvg_nonneg T n x), fun ε hε ↦ ?_⟩
    rw [meanLimsup_def] at h
    have hlt : Filter.limsup (fun n : ℕ+ ↦ cesaroNormAvgENN T n x) Filter.atTop <
        ENNReal.ofReal ε := by
      rw [h]
      exact ENNReal.ofReal_pos.mpr hε
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with n hn
    exact (cesaroNormAvgENN_lt_ofReal_iff T n x hε).mp hn
  · intro htend
    rw [meanLimsup_def, ← le_zero_iff, Filter.limsup_le_iff]
    intro b hb
    obtain ⟨r, hr0, hrb⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ b := by
      rcases eq_or_ne b ⊤ with rfl | htop
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨b.toReal, ENNReal.toReal_pos hb.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
    filter_upwards [(tendsto_order.mp htend).2 r hr0] with n hn
    exact ((cesaroNormAvgENN_lt_ofReal_iff T n x hr0).mpr hn).trans_le hrb

lemma meanLimsup_eq_top_iff (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    meanLimsup T x = ⊤ ↔ ∀ M : ℝ, ∀ N : ℕ+, ∃ n ≥ N, M < cesaroNormAvg T n x := by
  rw [meanLimsup_def, eq_top_iff, Filter.le_limsup_iff]
  constructor
  · intro h M N
    have hfreq := h (ENNReal.ofReal (max M 0)) ENNReal.ofReal_lt_top
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨n, hn, hlt⟩ := hfreq N
    have hlt' : max M 0 < cesaroNormAvg T n x :=
      (ofReal_lt_cesaroNormAvgENN_iff T n x (le_max_right M 0)).mp hlt
    exact ⟨n, hn, (le_max_left M 0).trans_lt hlt'⟩
  · intro h b hb
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hlt⟩ := h b.toReal N
    refine ⟨n, hn, ?_⟩
    rw [← ENNReal.ofReal_toReal hb.ne]
    exact (ofReal_lt_cesaroNormAvgENN_iff T n x ENNReal.toReal_nonneg).mpr hlt

lemma meanLimsup_eq_top_iff_exists_strictMono (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    meanLimsup T x = ⊤ ↔
      ∃ s : ℕ → ℕ+, StrictMono s ∧
        Filter.Tendsto (fun k ↦ cesaroNormAvg T (s k) x) Filter.atTop Filter.atTop := by
  rw [meanLimsup_eq_top_iff]
  constructor
  · intro h
    have hstep : ∀ (N : ℕ+) (k : ℕ), ∃ n : ℕ+, N < n ∧ (k : ℝ) < cesaroNormAvg T n x := by
      intro N k
      obtain ⟨n, hn, hlt⟩ := h k (N + 1)
      exact ⟨n, lt_of_lt_of_le (PNat.lt_add_right N 1) hn, hlt⟩
    choose next hnext_gt hnext_lt using hstep
    obtain ⟨n₀, _, hn₀⟩ := h 0 1
    let s : ℕ → ℕ+ := Nat.rec n₀ fun k prev ↦ next prev (k + 1)
    have hs_mono : StrictMono s := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (s k) (k + 1)
    have hs_gt : ∀ k : ℕ, (k : ℝ) < cesaroNormAvg T (s k) x := by
      intro k
      cases k with
      | zero => simpa [s] using hn₀
      | succ k => simpa [s] using hnext_lt (s k) (k + 1)
    refine ⟨s, hs_mono,
      Filter.tendsto_atTop_mono (fun k ↦ (hs_gt k).le) tendsto_natCast_atTop_atTop⟩
  · rintro ⟨s, hs, htend⟩ M N
    have h1 : ∀ᶠ k in Filter.atTop, M < cesaroNormAvg T (s k) x :=
      htend.eventually (Filter.eventually_gt_atTop M)
    have h2 : ∀ᶠ k in Filter.atTop, N ≤ s k := by
      have hnat : StrictMono (fun k : ℕ ↦ (s k : ℕ)) := fun a b hab ↦ hs hab
      filter_upwards [hnat.tendsto_atTop.eventually (Filter.eventually_ge_atTop (N : ℕ))] with k hk
      exact hk
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    exact ⟨s k, hk2, hk1⟩

lemma ofReal_le_meanLimsup_iff (T : ℕ+ → X →L[𝕜] Y) (x : X) {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal δ ≤ meanLimsup T x ↔
      ∀ ε > 0, ∀ N : ℕ+, ∃ n ≥ N, δ - ε < cesaroNormAvg T n x := by
  rw [meanLimsup_def, Filter.le_limsup_iff]
  constructor
  · intro h ε hε N
    by_cases hδε : δ - ε ≤ 0
    · obtain ⟨n, hn, hlt⟩ := (Filter.frequently_atTop.mp
        (h (ENNReal.ofReal (δ / 2))
          ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (half_lt_self hδ)))) N
      have hpos : δ / 2 < cesaroNormAvg T n x :=
        (ofReal_lt_cesaroNormAvgENN_iff T n x (half_pos hδ).le).mp hlt
      exact ⟨n, hn, hδε.trans_lt ((half_pos hδ).trans hpos)⟩
    · have hδε_nonneg : 0 ≤ δ - ε := le_of_not_ge hδε
      have hlt_enn : ENNReal.ofReal (δ - ε) < ENNReal.ofReal δ :=
        (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (sub_lt_self δ hε)
      obtain ⟨n, hn, hlt⟩ := (Filter.frequently_atTop.mp (h _ hlt_enn)) N
      exact ⟨n, hn, (ofReal_lt_cesaroNormAvgENN_iff T n x hδε_nonneg).mp hlt⟩
  · intro h b hb
    have htop : b ≠ ⊤ := ne_top_of_lt hb
    have hlt_real : b.toReal < δ := by
      have : ENNReal.ofReal b.toReal < ENNReal.ofReal δ := by
        rwa [ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp this
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hgt⟩ := h (δ - b.toReal) (sub_pos.mpr hlt_real) N
    refine ⟨n, hn, ?_⟩
    rw [← ENNReal.ofReal_toReal htop, ofReal_lt_cesaroNormAvgENN_iff T n x ENNReal.toReal_nonneg]
    linarith

lemma meanLimsup_pos_iff (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    0 < meanLimsup T x ↔ ∃ δ > 0, ∀ N : ℕ+, ∃ n ≥ N, δ < cesaroNormAvg T n x := by
  constructor
  · intro h
    obtain ⟨r, hr0, hrl⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < meanLimsup T x := by
      rcases eq_or_ne (meanLimsup T x) ⊤ with htop | htop
      · exact ⟨1, one_pos, htop ▸ ENNReal.ofReal_lt_top⟩
      · have hpos : 0 < (meanLimsup T x).toReal := ENNReal.toReal_pos h.ne' htop
        refine ⟨(meanLimsup T x).toReal / 2, half_pos hpos, ?_⟩
        conv_rhs => rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)
    refine ⟨r / 2, half_pos hr0, fun N ↦ ?_⟩
    obtain ⟨n, hn, hgt⟩ := (ofReal_le_meanLimsup_iff T x hr0).mp hrl.le (r / 2) (half_pos hr0) N
    exact ⟨n, hn, by linarith⟩
  · rintro ⟨δ, hδ, h⟩
    have hle : ENNReal.ofReal δ ≤ meanLimsup T x := by
      rw [ofReal_le_meanLimsup_iff T x hδ]
      intro ε hε N
      obtain ⟨n, hn, hgt⟩ := h N
      exact ⟨n, hn, by linarith⟩
    exact (ENNReal.ofReal_pos.mpr hδ).trans_le hle

lemma meanSup_le_ofReal_iff (T : ℕ+ → X →L[𝕜] Y) (x : X) {M : ℝ} (hM : 0 ≤ M) :
    meanSup T x ≤ ENNReal.ofReal M ↔ ∀ n : ℕ+, cesaroNormAvg T n x ≤ M := by
  rw [meanSup_def, iSup_le_iff]
  refine forall_congr' fun n ↦ cesaroNormAvgENN_le_ofReal_iff T n x hM

lemma meanSup_lt_top_iff (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    meanSup T x < ⊤ ↔ ∃ M : ℝ, ∀ n : ℕ+, cesaroNormAvg T n x ≤ M := by
  constructor
  · intro h
    refine ⟨(meanSup T x).toReal, fun n ↦ ?_⟩
    have hle : cesaroNormAvgENN T n x ≤ ENNReal.ofReal (meanSup T x).toReal := by
      rw [ENNReal.ofReal_toReal h.ne]
      exact cesaroNormAvgENN_le_meanSup T n x
    exact (cesaroNormAvgENN_le_ofReal_iff T n x ENNReal.toReal_nonneg).mp hle
  · rintro ⟨M, hM⟩
    have hM0 : 0 ≤ max M 0 := le_max_right M 0
    have hle : meanSup T x ≤ ENNReal.ofReal (max M 0) :=
      (meanSup_le_ofReal_iff T x hM0).mpr fun n ↦ (hM n).trans (le_max_left M 0)
    exact hle.trans_lt ENNReal.ofReal_lt_top

lemma meanLimsup_lt_top_iff_meanSup_lt_top (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    meanLimsup T x < ⊤ ↔ meanSup T x < ⊤ := by
  constructor
  · intro h
    have hlt : Filter.limsup (fun n : ℕ+ ↦ cesaroNormAvgENN T n x) Filter.atTop <
        ENNReal.ofReal ((meanLimsup T x).toReal + 1) := by
      rw [← meanLimsup_def]
      conv_lhs => rw [← ENNReal.ofReal_toReal h.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlt)
    let M₁ : ℝ := (Finset.Icc (1 : ℕ+) N).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le⟩⟩ (fun n ↦ cesaroNormAvg T n x)
    let M : ℝ := max M₁ ((meanLimsup T x).toReal + 1)
    rw [meanSup_lt_top_iff]
    refine ⟨M, fun n ↦ ?_⟩
    rcases le_total n N with hn | hn
    · exact (Finset.le_sup' (f := fun m ↦ cesaroNormAvg T m x)
        (Finset.mem_Icc.mpr ⟨one_le, hn⟩)).trans (le_max_left _ _)
    · have hpos : 0 < (meanLimsup T x).toReal + 1 := by positivity
      exact ((cesaroNormAvgENN_lt_ofReal_iff T n x hpos).mp (hN n hn)).le.trans (le_max_right _ _)
  · intro h
    exact (meanLimsup_le_meanSup T x).trans_lt h

private lemma sum_Icc_pnat_shift (f : ℕ+ → ℝ) (k n : ℕ+) :
    ∑ i ∈ Finset.Icc (1 : ℕ+) n, f (i + k) =
      ∑ j ∈ Finset.Icc (1 : ℕ+) (n + k), f j - ∑ j ∈ Finset.Icc (1 : ℕ+) k, f j := by
  have hdisj : Disjoint (Finset.Icc (1 : ℕ+) k) (Finset.Ioc k (n + k)) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦
      not_le_of_gt (Finset.mem_Ioc.mp hj2).1 (Finset.mem_Icc.mp hj1).2
  have hunion : Finset.Icc (1 : ℕ+) k ∪ Finset.Ioc k (n + k) = Finset.Icc (1 : ℕ+) (n + k) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc, one_le, true_and]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact h.trans (le_of_lt (PNat.lt_add_left k n))
      · exact h
    · intro h
      rcases le_or_gt j k with hjk | hjk
      · exact Or.inl hjk
      · exact Or.inr ⟨hjk, h⟩
  have hsplit : ∑ j ∈ Finset.Icc (1 : ℕ+) (n + k), f j =
      ∑ j ∈ Finset.Icc (1 : ℕ+) k, f j + ∑ j ∈ Finset.Ioc k (n + k), f j := by
    rw [← hunion, Finset.sum_union hdisj]
  have hbij : ∑ i ∈ Finset.Icc (1 : ℕ+) n, f (i + k) = ∑ j ∈ Finset.Ioc k (n + k), f j := by
    refine Finset.sum_nbij (· + k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hi ⊢
      exact ⟨PNat.lt_add_left k i, add_le_add_left hi.2 k⟩
    · intro a _ b _ hab
      exact add_right_cancel hab
    · intro j hj
      have hj' : k < j ∧ j ≤ n + k := Finset.mem_Ioc.mp hj
      have hsub : 0 < (j : ℕ) - (k : ℕ) := Nat.sub_pos_of_lt hj'.1
      let d : ℕ+ := ⟨(j : ℕ) - (k : ℕ), hsub⟩
      refine ⟨d, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_Icc]
        refine ⟨one_le, ?_⟩
        rw [← PNat.coe_le_coe]
        have hjle : (j : ℕ) ≤ (n : ℕ) + (k : ℕ) := hj'.2
        change (j : ℕ) - (k : ℕ) ≤ (n : ℕ)
        omega
      · apply PNat.eq
        change (j : ℕ) - (k : ℕ) + (k : ℕ) = (j : ℕ)
        exact Nat.sub_add_cancel (le_of_lt hj'.1)
  linarith

private lemma limsup_comp_add_right_pnat (u : ℕ+ → ℝ≥0∞) (k : ℕ+) :
    Filter.limsup (fun n : ℕ+ ↦ u (n + k)) Filter.atTop = Filter.limsup u Filter.atTop := by
  have hmap : Filter.map (fun n : ℕ+ ↦ n + k) Filter.atTop = Filter.atTop := by
    refine le_antisymm ?_ ?_
    · change Filter.Tendsto (fun n : ℕ+ ↦ n + k) Filter.atTop Filter.atTop
      rw [Filter.tendsto_atTop_atTop]
      intro b
      exact ⟨b, fun n hn ↦ hn.trans (le_of_lt (PNat.lt_add_right n k))⟩
    · intro s hs
      rw [Filter.mem_map, Filter.mem_atTop_sets] at hs
      obtain ⟨N, hN⟩ := hs
      rw [Filter.mem_atTop_sets]
      refine ⟨N + k, fun m hm ↦ ?_⟩
      by_cases hmk : m = N + k
      · subst hmk
        exact hN N le_rfl
      · have hgt : k < m := (PNat.lt_add_left k N).trans_le hm
        let d : ℕ+ := ⟨(m : ℕ) - (k : ℕ), Nat.sub_pos_of_lt hgt⟩
        have hd_add : d + k = m := by
          apply PNat.eq
          change (m : ℕ) - (k : ℕ) + (k : ℕ) = (m : ℕ)
          exact Nat.sub_add_cancel hgt.le
        have hNd : N ≤ d := by
          rw [← PNat.coe_le_coe]
          have hm' : (N : ℕ) + (k : ℕ) ≤ (m : ℕ) := hm
          change (N : ℕ) ≤ (m : ℕ) - (k : ℕ)
          omega
        simpa [hd_add] using hN d hNd
  rw [Filter.limsup_eq, Filter.limsup_eq]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq]
  change (∀ᶠ m in Filter.map (fun n : ℕ+ ↦ n + k) Filter.atTop, u m ≤ a) ↔ _
  rw [hmap]

/-- Shifting the operator sequence `T` by any positive integer offset `k : ℕ+` preserves
`meanLimsup`. -/
theorem meanLimsup_shift_eq (T : ℕ+ → X →L[𝕜] Y) (k : ℕ+) (x : X) :
    meanLimsup (fun i ↦ T (i + k)) x = meanLimsup T x := by
  let S : ℝ := ∑ j ∈ Finset.Icc (1 : ℕ+) k, ‖T j x‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hrel : ∀ n : ℕ+,
      cesaroNormAvg (fun i ↦ T (i + k)) n x =
        (((n + k : ℕ+) : ℕ) : ℝ) / ((n : ℕ) : ℝ) * cesaroNormAvg T (n + k) x -
          S / ((n : ℕ) : ℝ) := by
    intro n
    rw [cesaroNormAvg_def, cesaroNormAvg_def, sum_Icc_pnat_shift (fun j ↦ ‖T j x‖) k n]
    have hn0 : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    have hnk0 : (((n + k : ℕ+) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n + k).ne_zero
    dsimp [S]
    field_simp [hn0, hnk0]
  have hcoe : Filter.Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨m, hm⟩ := exists_nat_gt b
    refine ⟨⟨m + 1, Nat.succ_pos m⟩, fun n hn ↦ ?_⟩
    have h1 : (m : ℝ) ≤ ((n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_succ m).trans hn
    exact hm.le.trans h1
  have hratio_tendsto :
      Filter.Tendsto (fun n : ℕ+ ↦ (((n + k : ℕ+) : ℕ) : ℝ) / ((n : ℕ) : ℝ))
        Filter.atTop (nhds 1) := by
    have hrewrite : (fun n : ℕ+ ↦ (((n + k : ℕ+) : ℕ) : ℝ) / ((n : ℕ) : ℝ)) =
        fun n : ℕ+ ↦ 1 + ((k : ℕ) : ℝ) / ((n : ℕ) : ℝ) := by
      funext n
      have hn0 : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
      change (((n : ℕ) + (k : ℕ) : ℕ) : ℝ) / ((n : ℕ) : ℝ) = _
      push_cast
      field_simp [hn0]
    rw [hrewrite]
    have hzero : Filter.Tendsto (fun n : ℕ+ ↦ ((k : ℕ) : ℝ) / ((n : ℕ) : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hcoe
    simpa using tendsto_const_nhds.add hzero
  have hSdiv_tendsto :
      Filter.Tendsto (fun n : ℕ+ ↦ S / ((n : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hcoe
  have hshift_eq : Filter.limsup (fun n : ℕ+ ↦ cesaroNormAvgENN T (n + k) x) Filter.atTop =
      meanLimsup T x := by
    rw [meanLimsup_def]
    exact limsup_comp_add_right_pnat (fun n ↦ cesaroNormAvgENN T n x) k
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
    have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    let L : ℝ := (meanLimsup T x).toReal
    have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
    let B : ℝ := L + (ε : ℝ) / 2
    have hB_pos : 0 < B := by positivity
    let η : ℝ := (ε : ℝ) / (2 * B)
    have hη_pos : 0 < η := by positivity
    have h1 : ∀ᶠ n : ℕ+ in Filter.atTop,
        (((n + k : ℕ+) : ℕ) : ℝ) / ((n : ℕ) : ℝ) ≤ 1 + η := by
      have hlt := (tendsto_order.mp hratio_tendsto).2 (1 + η) (lt_add_of_pos_right 1 hη_pos)
      exact hlt.mono fun _ hn ↦ hn.le
    have h2 : ∀ᶠ n : ℕ+ in Filter.atTop, cesaroNormAvg T (n + k) x ≤ B := by
      have hlt : Filter.limsup (fun n : ℕ+ ↦ cesaroNormAvgENN T (n + k) x) Filter.atTop <
          ENNReal.ofReal B := by
        rw [hshift_eq]
        conv_lhs => rw [← ENNReal.ofReal_toReal htop.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hB_pos).mpr (by dsimp [B, L]; linarith)
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with n hn
      exact ((cesaroNormAvgENN_lt_ofReal_iff T (n + k) x hB_pos).mp hn).le
    rw [meanLimsup_def]
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [h1, h2] with n hn1 hn2
    have hbound : cesaroNormAvg (fun i ↦ T (i + k)) n x ≤ L + (ε : ℝ) := by
      rw [hrel n]
      have hnonneg : 0 ≤ cesaroNormAvg T (n + k) x := cesaroNormAvg_nonneg T (n + k) x
      have hSnonneg : 0 ≤ S / ((n : ℕ) : ℝ) := div_nonneg hS (Nat.cast_nonneg _)
      have hmul : (((n + k : ℕ+) : ℕ) : ℝ) / ((n : ℕ) : ℝ) * cesaroNormAvg T (n + k) x ≤
          (1 + η) * B :=
        mul_le_mul hn1 hn2 hnonneg (by positivity)
      have hηB : (1 + η) * B = L + (ε : ℝ) := by
        dsimp [η, B]
        field_simp [hB_pos.ne']
        ring
      linarith
    have htarget : ENNReal.ofReal (L + (ε : ℝ)) = meanLimsup T x + (ε : ℝ≥0∞) := by
      rw [ENNReal.ofReal_add hL_nonneg hε_pos.le, ENNReal.ofReal_toReal htop.ne,
        ENNReal.ofReal_coe_nnreal]
    rw [← htarget, cesaroNormAvgENN_le_ofReal_iff _ _ _ (by positivity)]
    exact hbound
  · rw [← hshift_eq]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
    have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    let L : ℝ := (meanLimsup (fun i ↦ T (i + k)) x).toReal
    have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
    have h1 : ∀ᶠ n : ℕ+ in Filter.atTop,
        cesaroNormAvg (fun i ↦ T (i + k)) n x ≤ L + (ε : ℝ) / 2 := by
      have hlt : Filter.limsup (fun n : ℕ+ ↦ cesaroNormAvgENN (fun i ↦ T (i + k)) n x)
          Filter.atTop < ENNReal.ofReal (L + (ε : ℝ) / 2) := by
        rw [← meanLimsup_def]
        conv_lhs => rw [← ENNReal.ofReal_toReal htop.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by dsimp [L]; linarith)
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with n hn
      exact ((cesaroNormAvgENN_lt_ofReal_iff _ n x (by positivity)).mp hn).le
    have h2 : ∀ᶠ n : ℕ+ in Filter.atTop, S / ((n : ℕ) : ℝ) ≤ (ε : ℝ) / 2 := by
      filter_upwards [(tendsto_order.mp hSdiv_tendsto).2 ((ε : ℝ) / 2) (half_pos hε_pos)] with n hn
      exact hn.le
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [h1, h2] with n hn1 hn2
    have hratio_ge : (1 : ℝ) ≤ (((n + k : ℕ+) : ℕ) : ℝ) / ((n : ℕ) : ℝ) := by
      have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.pos
      rw [one_le_div hn_pos]
      exact_mod_cast (le_of_lt (PNat.lt_add_right n k))
    have hbound : cesaroNormAvg T (n + k) x ≤ L + (ε : ℝ) := by
      have hmul : cesaroNormAvg T (n + k) x ≤
          (((n + k : ℕ+) : ℕ) : ℝ) / ((n : ℕ) : ℝ) * cesaroNormAvg T (n + k) x :=
        le_mul_of_one_le_left (cesaroNormAvg_nonneg T (n + k) x) hratio_ge
      have hrel_n := hrel n
      linarith
    have htarget : ENNReal.ofReal (L + (ε : ℝ)) =
        meanLimsup (fun i ↦ T (i + k)) x + (ε : ℝ≥0∞) := by
      rw [ENNReal.ofReal_add hL_nonneg hε_pos.le, ENNReal.ofReal_toReal htop.ne,
        ENNReal.ofReal_coe_nnreal]
    rw [← htarget, cesaroNormAvgENN_le_ofReal_iff _ _ _ (by positivity)]
    exact hbound

end Operators

end Papers.arxiv_2511_06207
