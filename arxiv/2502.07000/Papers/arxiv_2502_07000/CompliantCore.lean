module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Dmitry Ivanov, Evangelos
   Kranakis, Danny Krizanc, Oscar Morales Ponce, "Multimodal Search on a Line",
   arXiv:2502.07000, https://arxiv.org/abs/2502.07000. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07000.Defs
public import Papers.arxiv_2502_07000.RoundGeometry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Practical Finite-Turn Thorough Search (Algorithm 6 and Lemma 4)

Formalization of Algorithm 6 (`alg`: `CompliantThoroughSearch`) and Lemma 4
(`lem:replacing_thorough`, `replacing_thorough`) from Section 4 of
Coleman–Ivanov–Kranakis–Krizanc–Morales Ponce (`arXiv:2502.07000`), together with exact
cell-level exploration-time bounds and the sharpness counterexample
`replacing_thorough_counterexample`.

## Main definitions

- `compliantRatio`, `compliantUncappedWidth`, `compliantUncappedPrefix`: geometric cell-width
  sequence of Algorithm 6 (`main.tex:819-825`).
- `compliantCellCount`, `compliantCellWidths`, `compliantThoroughSegments`: exact `CellSearch`
  call count (`main.tex:833`), cell-width partition, and segment list of Algorithm 6.

## Main results

- `partitionedThoroughSegments_cell_explore_le`, `partitionedThoroughSegments_cell0_last_mode_ge`:
  exact upper and cell-0 lower bounds on mode-visit times across cell-partitioned thorough search.
- `replacing_thorough` (Lemma 4, `lem:replacing_thorough`): under the explicit conditions
  `2 ≤ p`, `xInit ≠ 0`, `0 < δ`, `0 < ε`, and `(thoroughFactor p : ℝ) < c + ε`,
  `compliantThoroughSegments` preserves endpoints and total duration `thoroughFactor p * δ`
  using `compliantCellCount` calls to `CellSearch` while achieving pointwise competitive ratio at
  most `c + ε`.
- `replacing_thorough_counterexample`: witnesses that omitting `(thoroughFactor p : ℝ) < c + ε`
  breaks loop termination and makes the logarithm argument in `main.tex:833` negative.
-/

public section

namespace Papers.arxiv_2502_07000

/-! ### Algorithm 6 (`CompliantThoroughSearch`) -/

/-- Geometric cell-growth ratio `b = (c + ε - 1) / (p' - 1)` in Algorithm 6 (`main.tex:824`). -/
noncomputable def compliantRatio (p : ℕ) (c ε : ℝ) : ℝ :=
  (c + ε - 1) / ((thoroughFactor p : ℝ) - 1)

/-- Uncapped `k`-th cell width `f(k) = (ε |xInit| / (p' - 1)) * b^k` (`main.tex:840`). -/
noncomputable def compliantUncappedWidth (p : ℕ) (xInit c ε : ℝ) (k : ℕ) : ℝ :=
  (ε * |xInit| / ((thoroughFactor p : ℝ) - 1)) * compliantRatio p c ε ^ k

/-- Cumulative uncapped prefix sum `∑_{j < k} f(j)` (`main.tex:840`). -/
noncomputable def compliantUncappedPrefix (p : ℕ) (xInit c ε : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, compliantUncappedWidth p xInit c ε j

/-- Exact number of `CellSearch` calls made by Algorithm 6 (`main.tex:833`):
`⌈(ln ((c + ε - 1) / (p' - 1)))⁻¹ * ln (1 + (c + ε - p') * δ / (ε * |xInit|))⌉₊`. -/
noncomputable def compliantCellCount (p : ℕ) (xInit δ c ε : ℝ) : ℕ :=
  let p' : ℝ := (thoroughFactor p : ℝ)
  Nat.ceil ((Real.log ((c + ε - 1) / (p' - 1)))⁻¹ *
    Real.log (1 + (c + ε - p') * δ / (ε * |xInit|)))

/-- Exact list of `compliantCellCount` cell widths produced by the `while` loop of Algorithm 6
(`main.tex:819-825`). -/
noncomputable def compliantCellWidths (p : ℕ) (xInit δ c ε : ℝ) : List ℝ :=
  let n := compliantCellCount p xInit δ c ε
  List.ofFn fun j : Fin n ↦
    if j.1 + 1 < n then compliantUncappedWidth p xInit c ε j.1
    else δ - compliantUncappedPrefix p xInit c ε (n - 1)

/-- Segment list of Algorithm 6 (`alg`: `CompliantThoroughSearch`, `main.tex:808-828`). -/
noncomputable def compliantThoroughSegments (p : ℕ) (hp : 0 < p) (xInit δ c ε dir : ℝ) :
    List (Segment p) :=
  partitionedThoroughSegments p hp dir xInit (compliantCellWidths p xInit δ c ε)

/-- Under `2 ≤ p` and `thoroughFactor p < c + ε`, `1 < compliantRatio p c ε`. -/
lemma one_lt_compliantRatio {p : ℕ} (hp2 : 2 ≤ p) {c ε : ℝ}
    (hc : (thoroughFactor p : ℝ) < c + ε) :
    1 < compliantRatio p c ε := by
  have hp' : (3 : ℝ) ≤ (thoroughFactor p : ℝ) := by exact_mod_cast three_le_thoroughFactor hp2
  unfold compliantRatio
  rw [one_lt_div (by linarith)]
  linarith

/-- Closed-form geometric sum for `compliantUncappedPrefix`. -/
lemma compliantUncappedPrefix_eq {p : ℕ} (hp2 : 2 ≤ p) {xInit c ε : ℝ}
    (hc : (thoroughFactor p : ℝ) < c + ε) (k : ℕ) :
    compliantUncappedPrefix p xInit c ε k =
      (ε * |xInit| / (c + ε - (thoroughFactor p : ℝ))) * (compliantRatio p c ε ^ k - 1) := by
  have hp' : (3 : ℝ) ≤ (thoroughFactor p : ℝ) := by exact_mod_cast three_le_thoroughFactor hp2
  have hb1 : 1 < compliantRatio p c ε := one_lt_compliantRatio hp2 hc
  have hbm1 : compliantRatio p c ε - 1 =
      (c + ε - (thoroughFactor p : ℝ)) / ((thoroughFactor p : ℝ) - 1) := by
    unfold compliantRatio
    field_simp [(show (thoroughFactor p : ℝ) - 1 ≠ 0 by linarith)]
    ring
  unfold compliantUncappedPrefix compliantUncappedWidth
  rw [← Finset.mul_sum]
  have hgeom : (compliantRatio p c ε - 1) * ∑ j ∈ Finset.range k, compliantRatio p c ε ^ j =
      compliantRatio p c ε ^ k - 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hsum_eq : ∑ j ∈ Finset.range k, compliantRatio p c ε ^ j =
      (compliantRatio p c ε ^ k - 1) / (compliantRatio p c ε - 1) := by
    rw [eq_div_iff (by linarith), mul_comm]
    exact hgeom
  rw [hsum_eq, hbm1]
  have hp'1 : (thoroughFactor p : ℝ) - 1 ≠ 0 := by linarith
  have hgap : c + ε - (thoroughFactor p : ℝ) ≠ 0 := by linarith
  field_simp [hp'1, hgap]

/-- Under the regularity hypotheses, `compliantCellCount ≥ 1`. -/
lemma one_le_compliantCellCount {p : ℕ} (hp2 : 2 ≤ p) {xInit δ c ε : ℝ}
    (hx : xInit ≠ 0) (hδ : 0 < δ) (hε : 0 < ε) (hc : (thoroughFactor p : ℝ) < c + ε) :
    1 ≤ compliantCellCount p xInit δ c ε := by
  have hb1 : 1 < compliantRatio p c ε := one_lt_compliantRatio hp2 hc
  have hlogb : 0 < Real.log (compliantRatio p c ε) := Real.log_pos hb1
  have harg : 1 < 1 + (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|) := by
    have hpos : 0 < (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|) :=
      div_pos (mul_pos (by linarith) hδ) (mul_pos hε (abs_pos.mpr hx))
    linarith
  have hlogarg : 0 < Real.log (1 + (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|)) :=
    Real.log_pos harg
  have hpos : 0 < (Real.log (compliantRatio p c ε))⁻¹ *
      Real.log (1 + (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|)) :=
    mul_pos (inv_pos.mpr hlogb) hlogarg
  exact Nat.ceil_pos.mpr hpos

/-- For `k < compliantCellCount`, the uncapped prefix sum is strictly below `δ`. -/
lemma compliantUncappedPrefix_lt_of_lt {p : ℕ} (hp2 : 2 ≤ p) {xInit δ c ε : ℝ}
    (hx : xInit ≠ 0) (hδ : 0 < δ) (hε : 0 < ε) (hc : (thoroughFactor p : ℝ) < c + ε)
    {k : ℕ} (hk : k < compliantCellCount p xInit δ c ε) :
    compliantUncappedPrefix p xInit c ε k < δ := by
  have hb1 : 1 < compliantRatio p c ε := one_lt_compliantRatio hp2 hc
  have hlogb : 0 < Real.log (compliantRatio p c ε) := Real.log_pos hb1
  have hlt_R : (k : ℝ) < (Real.log (compliantRatio p c ε))⁻¹ *
      Real.log (1 + (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|)) :=
    Nat.lt_ceil.mp hk
  have hmul : (k : ℝ) * Real.log (compliantRatio p c ε) <
      Real.log (1 + (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|)) := by
    calc
      (k : ℝ) * Real.log (compliantRatio p c ε)
          < (Real.log (compliantRatio p c ε))⁻¹ *
              Real.log (1 + (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|)) *
              Real.log (compliantRatio p c ε) := mul_lt_mul_of_pos_right hlt_R hlogb
      _ = Real.log (1 + (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|)) := by
            field_simp [hlogb.ne']
  rw [← Real.log_pow] at hmul
  have hpow_pos : 0 < compliantRatio p c ε ^ k := pow_pos (by linarith) k
  have harg_pos : 0 < 1 + (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|) := by
    have : 0 < (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|) :=
      div_pos (mul_pos (by linarith) hδ) (mul_pos hε (abs_pos.mpr hx))
    linarith
  have hlt_arg : compliantRatio p c ε ^ k <
      1 + (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|) :=
    (Real.log_lt_log_iff hpow_pos harg_pos).mp hmul
  rw [compliantUncappedPrefix_eq hp2 hc k]
  have hgap : 0 < c + ε - (thoroughFactor p : ℝ) := by linarith
  have hden : 0 < ε * |xInit| := mul_pos hε (abs_pos.mpr hx)
  have h1 : compliantRatio p c ε ^ k - 1 <
      (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|) := by linarith
  have h2 := mul_lt_mul_of_pos_left h1 (div_pos hden hgap)
  have hR : ε * |xInit| / (c + ε - (thoroughFactor p : ℝ)) *
      ((c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|)) = δ := by
    field_simp [hgap.ne', hden.ne']
  linarith

/-- At `n = compliantCellCount`, the uncapped prefix sum covers `δ`. -/
lemma le_compliantUncappedPrefix_count {p : ℕ} (hp2 : 2 ≤ p) {xInit δ c ε : ℝ}
    (hx : xInit ≠ 0) (hδ : 0 < δ) (hε : 0 < ε) (hc : (thoroughFactor p : ℝ) < c + ε) :
    δ ≤ compliantUncappedPrefix p xInit c ε (compliantCellCount p xInit δ c ε) := by
  have hb1 : 1 < compliantRatio p c ε := one_lt_compliantRatio hp2 hc
  have hlogb : 0 < Real.log (compliantRatio p c ε) := Real.log_pos hb1
  set n := compliantCellCount p xInit δ c ε
  have hle_R : (Real.log (compliantRatio p c ε))⁻¹ *
      Real.log (1 + (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|)) ≤ (n : ℝ) :=
    Nat.le_ceil _
  have hmul : Real.log (1 + (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|)) ≤
      (n : ℝ) * Real.log (compliantRatio p c ε) := by
    calc
      Real.log (1 + (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|))
          = (Real.log (compliantRatio p c ε))⁻¹ *
              Real.log (1 + (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|)) *
              Real.log (compliantRatio p c ε) := by field_simp [hlogb.ne']
      _ ≤ (n : ℝ) * Real.log (compliantRatio p c ε) := mul_le_mul_of_nonneg_right hle_R hlogb.le
  rw [← Real.log_pow] at hmul
  have hpow_pos : 0 < compliantRatio p c ε ^ n := pow_pos (by linarith) n
  have harg_pos : 0 < 1 + (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|) := by
    have : 0 < (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|) :=
      div_pos (mul_pos (by linarith) hδ) (mul_pos hε (abs_pos.mpr hx))
    linarith
  have hle_arg : 1 + (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|) ≤
      compliantRatio p c ε ^ n :=
    (Real.log_le_log_iff harg_pos hpow_pos).mp hmul
  rw [compliantUncappedPrefix_eq hp2 hc n]
  have hgap : 0 < c + ε - (thoroughFactor p : ℝ) := by linarith
  have hden : 0 < ε * |xInit| := mul_pos hε (abs_pos.mpr hx)
  have h1 : (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|) ≤
      compliantRatio p c ε ^ n - 1 := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hden hgap).le
  have hR : ε * |xInit| / (c + ε - (thoroughFactor p : ℝ)) *
      ((c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|)) = δ := by
    field_simp [hgap.ne', hden.ne']
  linarith

/-- Length of `compliantCellWidths` equals `compliantCellCount`. -/
@[simp]
lemma compliantCellWidths_length (p : ℕ) (xInit δ c ε : ℝ) :
    (compliantCellWidths p xInit δ c ε).length = compliantCellCount p xInit δ c ε := by
  simp [compliantCellWidths]

/-- `compliantCellWidths` is nonempty under the regularity hypotheses. -/
lemma compliantCellWidths_ne_nil {p : ℕ} (hp2 : 2 ≤ p) {xInit δ c ε : ℝ}
    (hx : xInit ≠ 0) (hδ : 0 < δ) (hε : 0 < ε) (hc : (thoroughFactor p : ℝ) < c + ε) :
    compliantCellWidths p xInit δ c ε ≠ [] := by
  have h1 := one_le_compliantCellCount hp2 hx hδ hε hc
  intro hnil
  have hlen := congrArg List.length hnil
  simp only [compliantCellWidths_length, List.length_nil] at hlen
  omega

/-- Every entry of `compliantCellWidths` is strictly positive. -/
lemma compliantCellWidths_pos {p : ℕ} (hp2 : 2 ≤ p) {xInit δ c ε : ℝ}
    (hx : xInit ≠ 0) (hδ : 0 < δ) (hε : 0 < ε) (hc : (thoroughFactor p : ℝ) < c + ε)
    {w : ℝ} (hw : w ∈ compliantCellWidths p xInit δ c ε) :
    0 < w := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  simp only [compliantCellWidths_length] at hj
  simp only [compliantCellWidths, List.getElem_ofFn]
  split_ifs with hlt
  · have hp' : (3 : ℝ) ≤ (thoroughFactor p : ℝ) := by exact_mod_cast three_le_thoroughFactor hp2
    have hb1 : 1 < compliantRatio p c ε := one_lt_compliantRatio hp2 hc
    unfold compliantUncappedWidth
    exact mul_pos (div_pos (mul_pos hε (abs_pos.mpr hx)) (by linarith)) (pow_pos (by linarith) j)
  · have hlt' : compliantCellCount p xInit δ c ε - 1 < compliantCellCount p xInit δ c ε := by omega
    have hpre := compliantUncappedPrefix_lt_of_lt hp2 hx hδ hε hc hlt'
    linarith

/-- Every `j`-th width in `compliantCellWidths` is bounded above by
`compliantUncappedWidth ... j`. -/
lemma compliantCellWidths_getElem_le {p : ℕ} (hp2 : 2 ≤ p) {xInit δ c ε : ℝ}
    (hx : xInit ≠ 0) (hδ : 0 < δ) (hε : 0 < ε) (hc : (thoroughFactor p : ℝ) < c + ε)
    {j : ℕ} (hj : j < (compliantCellWidths p xInit δ c ε).length) :
    (compliantCellWidths p xInit δ c ε)[j] ≤ compliantUncappedWidth p xInit c ε j := by
  simp only [compliantCellWidths_length] at hj
  simp only [compliantCellWidths, List.getElem_ofFn]
  split_ifs with hlt
  · exact le_rfl
  · have hjeq : j = compliantCellCount p xInit δ c ε - 1 := by omega
    have hcov := le_compliantUncappedPrefix_count hp2 hx hδ hε hc
    have hsucc : compliantCellCount p xInit δ c ε = j + 1 := by omega
    rw [hsucc, compliantUncappedPrefix, Finset.sum_range_succ] at hcov
    rw [← hjeq]
    unfold compliantUncappedPrefix
    linarith

/-- Prefix sum of the first `j` cells of `compliantCellWidths` (for `j < n`) equals
`compliantUncappedPrefix ... j`. -/
lemma compliantCellWidths_take_sum {p : ℕ} {xInit δ c ε : ℝ}
    {j : ℕ} (hj : j < compliantCellCount p xInit δ c ε) :
    ((compliantCellWidths p xInit δ c ε).take j).sum =
      compliantUncappedPrefix p xInit c ε j := by
  set W := compliantCellWidths p xInit δ c ε
  have hlen : (W.take j).length = j := by simp [W, hj.le]
  have htake_eq :
      W.take j = List.ofFn (fun k : Fin j ↦ compliantUncappedWidth p xInit c ε k.1) := by
    refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ ?_
    simp only [List.length_ofFn] at hk2
    simp only [List.getElem_take, List.getElem_ofFn, W, compliantCellWidths]
    have hlt : k + 1 < compliantCellCount p xInit δ c ε := by omega
    simp only [hlt, ↓reduceIte]
  rw [htake_eq, List.sum_ofFn, compliantUncappedPrefix, Fin.sum_univ_eq_sum_range]

/-- Sum of `compliantCellWidths` equals `δ`. -/
lemma compliantCellWidths_sum {p : ℕ} (hp2 : 2 ≤ p) {xInit δ c ε : ℝ}
    (hx : xInit ≠ 0) (hδ : 0 < δ) (hε : 0 < ε) (hc : (thoroughFactor p : ℝ) < c + ε) :
    (compliantCellWidths p xInit δ c ε).sum = δ := by
  have hn : 1 ≤ compliantCellCount p xInit δ c ε := one_le_compliantCellCount hp2 hx hδ hε hc
  set W := compliantCellWidths p xInit δ c ε
  have hlen : W.length = compliantCellCount p xInit δ c ε :=
    compliantCellWidths_length p xInit δ c ε
  have hsplit : W = W.take (compliantCellCount p xInit δ c ε - 1) ++
      [W[compliantCellCount p xInit δ c ε - 1]'(by omega)] := by
    have := List.take_succ_eq_append_getElem (l := W)
      (i := compliantCellCount p xInit δ c ε - 1) (by omega)
    rw [show compliantCellCount p xInit δ c ε - 1 + 1 = W.length by omega, List.take_length] at this
    exact this
  conv_lhs => rw [hsplit]
  rw [List.sum_append, List.sum_singleton, compliantCellWidths_take_sum (by omega)]
  simp only [W, compliantCellWidths, List.getElem_ofFn]
  have hnot : ¬ (compliantCellCount p xInit δ c ε - 1 + 1 < compliantCellCount p xInit δ c ε) := by
    omega
  simp only [hnot, ↓reduceIte]
  ring

/-- First cell width of `compliantCellWidths` equals `min (ε * |xInit| / (p' - 1)) δ`. -/
lemma compliantCellWidths_head_eq {p : ℕ} (hp2 : 2 ≤ p) {xInit δ c ε : ℝ}
    (hx : xInit ≠ 0) (hδ : 0 < δ) (hε : 0 < ε) (hc : (thoroughFactor p : ℝ) < c + ε) :
    (compliantCellWidths p xInit δ c ε)[0]'(by
        rw [compliantCellWidths_length]; exact one_le_compliantCellCount hp2 hx hδ hε hc) =
      min (ε * |xInit| / ((thoroughFactor p : ℝ) - 1)) δ := by
  have hn : 1 ≤ compliantCellCount p xInit δ c ε := one_le_compliantCellCount hp2 hx hδ hε hc
  simp only [compliantCellWidths, List.getElem_ofFn]
  by_cases h1 : 1 < compliantCellCount p xInit δ c ε
  · simp only [zero_add, h1, ↓reduceIte]
    have hlt := compliantUncappedPrefix_lt_of_lt hp2 hx hδ hε hc h1
    simp only [compliantUncappedPrefix, Finset.range_one, Finset.sum_singleton] at hlt
    unfold compliantUncappedWidth at hlt ⊢
    simp only [pow_zero, mul_one] at hlt ⊢
    exact (min_eq_left hlt.le).symm
  · have hneq : compliantCellCount p xInit δ c ε = 1 := by omega
    rw [ite_eq_right (by simpa using h1), hneq]
    simp only [Nat.sub_self, compliantUncappedPrefix, Finset.range_zero, Finset.sum_empty,
      sub_zero]
    have hcov := le_compliantUncappedPrefix_count hp2 hx hδ hε hc
    rw [hneq] at hcov
    simp only [compliantUncappedPrefix, Finset.range_one, Finset.sum_singleton,
      compliantUncappedWidth, pow_zero, mul_one] at hcov
    exact (min_eq_right hcov).symm

/-- Scale invariance of `compliantCellCount`: scaling `xInit` and `δ` by `s > 0` leaves `n`
unchanged. -/
lemma compliantCellCount_scale (p : ℕ) {dir s α c ε : ℝ} (hdir : |dir| = 1) (hs : 0 < s) :
    compliantCellCount p (dir * s) (s * α) c ε = compliantCellCount p 1 α c ε := by
  unfold compliantCellCount
  dsimp only
  have habs : |dir * s| = s := by rw [abs_mul, hdir, one_mul, abs_of_pos hs]
  have h1 : |(1 : ℝ)| = 1 := abs_one
  rw [habs, h1, mul_one]
  have hfrac : (c + ε - (thoroughFactor p : ℝ)) * (s * α) / (ε * s) =
      (c + ε - (thoroughFactor p : ℝ)) * α / ε := by
    have hs0 : s ≠ 0 := hs.ne'
    calc
      (c + ε - (thoroughFactor p : ℝ)) * (s * α) / (ε * s)
          = ((c + ε - (thoroughFactor p : ℝ)) * α * s) / (ε * s) := by ring
      _ = (c + ε - (thoroughFactor p : ℝ)) * α / ε := mul_div_mul_right _ _ hs0
  rw [hfrac]

/-- `compliantThoroughSegments` forms a valid chain from `xInit` to `xInit + dir * δ`. -/
lemma isChain_compliantThoroughSegments {p : ℕ} (hp2 : 2 ≤ p) {xInit δ c ε dir : ℝ}
    (hx : xInit ≠ 0) (hδ : 0 < δ) (hε : 0 < ε) (hc : (thoroughFactor p : ℝ) < c + ε) :
    IsChain (compliantThoroughSegments p (by omega) xInit δ c ε dir) xInit (xInit + dir * δ) := by
  unfold compliantThoroughSegments
  have h := isChain_partitionedThoroughSegments p (by omega) dir xInit
    (compliantCellWidths p xInit δ c ε)
  rwa [compliantCellWidths_sum hp2 hx hδ hε hc] at h

/-- Total duration of `compliantThoroughSegments` equals `thoroughFactor p * δ` (identical to
`ThoroughSearch`). -/
lemma totalDuration_compliantThoroughSegments {p : ℕ} (hp2 : 2 ≤ p) {xInit δ c ε dir : ℝ}
    (hx : xInit ≠ 0) (hδ : 0 < δ) (hε : 0 < ε) (hc : (thoroughFactor p : ℝ) < c + ε)
    (hdir : |dir| = 1) :
    totalDuration (compliantThoroughSegments p (by omega) xInit δ c ε dir) =
      (thoroughFactor p : ℝ) * δ := by
  unfold compliantThoroughSegments
  rw [totalDuration_partitionedThoroughSegments p (by omega) dir xInit _
    (fun w hw ↦ (compliantCellWidths_pos hp2 hx hδ hε hc hw).le) hdir,
    compliantCellWidths_sum hp2 hx hδ hε hc]

/-! ### Exact Cell-Level Exploration Times -/

/-- Exact visit-time upper bound for `cellSearchSegments` when `p` is odd: every mode `m` visits
`xInit + dir * d` (`0 ≤ d ≤ δ`) by elapsed time `(p - 1) * δ + d`. -/
lemma cellSearchSegments_odd_visit_time {p : ℕ} (hp : Odd p)
    (xInit δ dir : ℝ) (hδ : 0 ≤ δ) (hdir : |dir| = 1) {d : ℝ} (hd0 : 0 ≤ d) (hdδ : d ≤ δ) :
    ∀ m : Fin p,
      let L := cellSearchSegments p xInit δ dir
      have hm : m.1 < L.length := by rw [cellSearchSegments_length]; exact m.2
      L[m.1].mode = m ∧
        ∃ u : ℝ, 0 ≤ u ∧ u ≤ L[m.1].duration ∧
          totalDuration (L.take m.1) + u ≤ ((p : ℝ) - 1) * δ + d ∧
          L[m.1].eval u = xInit + dir * d := by
  intro m L hm
  have hx : xInit + dir * d ∈ Set.uIcc xInit (xInit + dir * δ) := by
    rw [Set.mem_uIcc]
    rcases abs_eq (by positivity) |>.mp hdir with rfl | rfl
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have htake : totalDuration (L.take m.1) = (m.1 : ℝ) * δ :=
    totalDuration_take_cellSearchSegments xInit δ dir hδ hdir m.2.le
  have hget := cellSearchSegments_getElem p xInit δ dir m.1 hm
  dsimp only [L]
  rw [htake, hget]
  by_cases hlast : m.1 = p - 1
  · have hev_m : Even m.1 := by obtain ⟨k, hk⟩ := hp; exact ⟨k, by omega⟩
    simp only [hev_m, ↓reduceIte]
    refine ⟨by simp, d, hd0, ?_, ?_, ?_⟩
    · simp only [Segment.move_duration]
      rw [show xInit + dir * δ - xInit = dir * δ by ring, abs_mul, hdir, one_mul, abs_of_nonneg hδ]
      exact hdδ
    · have hm_cast : (m.1 : ℝ) = (p : ℝ) - 1 := by
        rw [hlast, Nat.cast_sub hp.pos, Nat.cast_one]
      rw [hm_cast]
    · exact Segment.move_eval_of_dir xInit δ hδ dir hdir m hd0 hdδ
  · have hcm := cellSearchSegments_visits_mode xInit δ dir m hx
    dsimp only at hcm
    rw [hget] at hcm
    obtain ⟨hmode, u, hu0, hud, hval⟩ := hcm
    refine ⟨hmode, u, hu0, hud, ?_, hval⟩
    have hdur : (if Even m.1 then Segment.move xInit (xInit + dir * δ) m
        else Segment.move (xInit + dir * δ) xInit m).duration = δ := by
      split_ifs <;> simp only [Segment.move_duration]
      · rw [show xInit + dir * δ - xInit = dir * δ by ring, abs_mul, hdir, one_mul,
          abs_of_nonneg hδ]
      · rw [show xInit - (xInit + dir * δ) = -(dir * δ) by ring, abs_neg, abs_mul, hdir, one_mul,
          abs_of_nonneg hδ]
    have hcast : (m.1 : ℝ) + 1 ≤ (p : ℝ) - 1 := by
      have : m.1 + 1 + 1 ≤ p := by omega
      have hR : ((m.1 + 1 + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
      push_cast at hR
      linarith
    have hu_le_δ : u ≤ δ := hdur ▸ hud
    nlinarith

/-- Exact visit time in mode `p - 1` during `cellSearchSegments` for odd `p`: mode `p - 1` appears
only at index `p - 1`, where `xInit + dir * d` is visited at exact time `(p - 1) * δ + d`. -/
lemma cellSearchSegments_odd_last_mode_time {p : ℕ} (hp : Odd p)
    (xInit δ dir : ℝ) (hδ : 0 ≤ δ) (hdir : |dir| = 1) {idx : ℕ}
    (hidx : idx < (cellSearchSegments p xInit δ dir).length)
    (hmode : (cellSearchSegments p xInit δ dir)[idx].mode = ⟨p - 1, by have := hp.pos; omega⟩)
    {u d : ℝ} (hu0 : 0 ≤ u) (hud : u ≤ (cellSearchSegments p xInit δ dir)[idx].duration)
    (hval : (cellSearchSegments p xInit δ dir)[idx].eval u = xInit + dir * d) :
    totalDuration ((cellSearchSegments p xInit δ dir).take idx) + u = ((p : ℝ) - 1) * δ + d := by
  have hget := cellSearchSegments_getElem p xInit δ dir idx hidx
  have hidx_eq : idx = p - 1 := by
    rw [hget] at hmode
    split_ifs at hmode <;>
    · simp only [Segment.move_mode] at hmode
      exact congrArg Fin.val hmode
  subst hidx_eq
  rw [totalDuration_take_cellSearchSegments xInit δ dir hδ hdir (Nat.sub_le p 1)]
  rw [hget] at hval hud
  have hev_last : Even (p - 1) := by obtain ⟨k, hk⟩ := hp; exact ⟨k, by omega⟩
  simp only [hev_last, ↓reduceIte] at hval hud
  have hu_le_δ : u ≤ δ := by
    rw [Segment.move_duration] at hud
    rw [show xInit + dir * δ - xInit = dir * δ by ring, abs_mul, hdir, one_mul,
      abs_of_nonneg hδ] at hud
    exact hud
  have hmv := Segment.move_eval_of_dir (p := p) xInit δ hδ dir hdir
    ⟨p - 1, by have := hp.pos; omega⟩ hu0 hu_le_δ
  rw [hmv] at hval
  have hd_eq : d = u := by
    have hmul : dir * d = dir * u := by linarith
    have hdir_ne : dir ≠ 0 := by intro h0; rw [h0, abs_zero] at hdir; linarith
    exact mul_left_cancel₀ hdir_ne hmul
  have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.pos, Nat.cast_one]
  rw [hp_cast, hd_eq]

/-- Unified cell-level visit-time upper bound for `partitionedThoroughSegments`: every point
`xInit + dir * d` (`0 ≤ d ≤ widths.sum`) falls in some cell `j < widths.length` with prefix
`F_j = (widths.take j).sum` and width `s_j = widths[j]`, and every mode `m : Fin p` visits it
by elapsed time `p' * F_j + (p' - 1) * s_j + (if Odd p then d - F_j else -(d - F_j))`. -/
lemma partitionedThoroughSegments_cell_explore_le {p : ℕ} (hp2 : 2 ≤ p) (dir xInit : ℝ)
    (hdir : |dir| = 1) (widths : List ℝ) (hne : widths ≠ []) (hw : ∀ w ∈ widths, 0 ≤ w)
    {d : ℝ} (hd0 : 0 ≤ d) (hdsum : d ≤ widths.sum) :
    let L := partitionedThoroughSegments p (by omega) dir xInit widths
    ∃ j, ∃ (hj : j < widths.length),
      let F_j := (widths.take j).sum
      let s_j := widths[j]
      F_j ≤ d ∧ d ≤ F_j + s_j ∧
      ∀ m : Fin p,
        ∃ idx, ∃ (hidx : idx < L.length), L[idx].mode = m ∧
          ∃ u : ℝ, 0 ≤ u ∧ u ≤ L[idx].duration ∧
            totalDuration (L.take idx) + u ≤
              (thoroughFactor p : ℝ) * F_j + ((thoroughFactor p : ℝ) - 1) * s_j +
                (if Odd p then d - F_j else -(d - F_j)) ∧
            L[idx].eval u = xInit + dir * d := by
  induction widths generalizing xInit d with
  | nil => exact (hne rfl).elim
  | cons w rest ih =>
    have hw0 : 0 ≤ w := hw w (by simp)
    set C := thoroughCellSegments p (by omega) xInit w dir
    set R := partitionedThoroughSegments p (by omega) dir (xInit + dir * w) rest
    have hL_eq : partitionedThoroughSegments p (by omega) dir xInit (w :: rest) = C ++ R :=
      partitionedThoroughSegments_cons p (by omega) dir xInit w rest
    have hC_dur : totalDuration C = (thoroughFactor p : ℝ) * w :=
      totalDuration_thoroughCellSegments p (by omega) xInit w dir hw0 hdir
    by_cases hdw : d ≤ w
    · refine ⟨0, by simp, ?_, ?_, ?_⟩
      · simp [hd0]
      · simp [hdw]
      · intro m
        rw [hL_eq]
        rcases Nat.even_or_odd p with hev | hodd
        · have hC_eq : C = cellSearchSegments p xInit w dir ++
              [Segment.move xInit (xInit + dir * w) ⟨0, by omega⟩] :=
            thoroughCellSegments_of_even hev (by omega) _ _ _
          have hm_c : m.1 < (cellSearchSegments p xInit w dir).length := by
            rw [cellSearchSegments_length]; exact m.2
          have hcm := cellSearchSegments_even_visit_time hev (by omega) xInit w dir hw0 hdir
            hd0 hdw m
          dsimp only at hcm
          obtain ⟨hmode, u, hu0, hud, htime, hval⟩ := hcm
          have hltC : m.1 < C.length := by rw [hC_eq, List.length_append]; omega
          have hltCR : m.1 < (C ++ R).length := by rw [List.length_append]; omega
          have hgetCR : (C ++ R)[m.1] = (cellSearchSegments p xInit w dir)[m.1] := by
            rw [List.getElem_append_left hltC]
            simp only [hC_eq]
            exact List.getElem_append_left hm_c
          have htakeCR : (C ++ R).take m.1 = (cellSearchSegments p xInit w dir).take m.1 := by
            rw [List.take_append_of_le_length hltC.le]
            simp only [hC_eq]
            exact List.take_append_of_le_length hm_c.le
          refine ⟨m.1, hltCR, hgetCR ▸ hmode, u, hu0, hgetCR ▸ hud, ?_, hgetCR ▸ hval⟩
          rw [htakeCR]
          have hnot_odd : ¬ Odd p := Nat.not_odd_iff_even.mpr hev
          simp only [List.take_zero, List.sum_nil, mul_zero, zero_add, List.getElem_cons_zero,
            sub_zero, hnot_odd, ↓reduceIte, thoroughFactor_of_even hev]
          push_cast
          linarith
        · have hC_eq : C = cellSearchSegments p xInit w dir :=
            thoroughCellSegments_of_odd hodd _ _ _
          have hm_c : m.1 < (cellSearchSegments p xInit w dir).length := by
            rw [cellSearchSegments_length]; exact m.2
          have hcm := cellSearchSegments_odd_visit_time hodd xInit w dir hw0 hdir hd0 hdw m
          dsimp only at hcm
          obtain ⟨hmode, u, hu0, hud, htime, hval⟩ := hcm
          have hltC : m.1 < C.length := by rw [hC_eq]; exact hm_c
          have hltCR : m.1 < (C ++ R).length := by rw [List.length_append]; omega
          have hgetCR : (C ++ R)[m.1] = (cellSearchSegments p xInit w dir)[m.1] := by
            rw [List.getElem_append_left hltC]
            simp only [hC_eq]
          have htakeCR : (C ++ R).take m.1 = (cellSearchSegments p xInit w dir).take m.1 := by
            rw [List.take_append_of_le_length hltC.le]
            simp only [hC_eq]
          refine ⟨m.1, hltCR, hgetCR ▸ hmode, u, hu0, hgetCR ▸ hud, ?_, hgetCR ▸ hval⟩
          rw [htakeCR]
          simp only [List.take_zero, List.sum_nil, mul_zero, zero_add, List.getElem_cons_zero,
            sub_zero, hodd, ↓reduceIte, thoroughFactor_of_odd hodd]
          linarith
    · have hrest_ne : rest ≠ [] := by
        intro hnil
        rw [hnil, List.sum_cons, List.sum_nil, add_zero] at hdsum
        exact hdw hdsum
      simp only [List.sum_cons] at hdsum
      obtain ⟨j', hj', hF1, hF2, hvis⟩ := ih (xInit + dir * w) hrest_ne
        (fun x hx ↦ hw x (List.mem_cons_of_mem w hx)) (d := d - w) (by linarith) (by linarith)
      refine ⟨j' + 1, by simp [hj'], ?_, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.sum_cons]; linarith
      · simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]; linarith
      · intro m
        obtain ⟨idx', hidx', hmode, u, hu0, hud, htime, hval⟩ := hvis m
        rw [hL_eq]
        have hltCR : C.length + idx' < (C ++ R).length := by
          rw [List.length_append]
          exact Nat.add_lt_add_left hidx' C.length
        have hgetCR : (C ++ R)[C.length + idx'] = R[idx'] := by
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simp
        have htakeCR : (C ++ R).take (C.length + idx') = C ++ R.take idx' := by
          rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]
          simp
        refine ⟨C.length + idx', hltCR, hgetCR ▸ hmode, u, hu0, hgetCR ▸ hud, ?_, ?_⟩
        · rw [htakeCR, totalDuration_append, hC_dur]
          simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
          split_ifs at htime ⊢ <;> linarith
        · rw [hgetCR, hval]
          ring

/-- Lower bound on the mode-`(p - 1)` visit time of any point `xInit + dir * d` inside the first
cell (`0 < d < w₀`) of `partitionedThoroughSegments`: mode `p - 1` cannot visit it before elapsed
time `(p' - 1) * w₀ + (if Odd p then d else -d)`. -/
lemma partitionedThoroughSegments_cell0_last_mode_ge {p : ℕ} (hp2 : 2 ≤ p) (dir xInit : ℝ)
    (hdir : |dir| = 1) (w₀ : ℝ) (rest : List ℝ) (hw₀ : 0 < w₀)
    {d : ℝ} (hd0 : 0 < d) (hdw : d < w₀)
    {idx : ℕ}
    (hidx : idx < (partitionedThoroughSegments p (by omega) dir xInit (w₀ :: rest)).length)
    (hmode : (partitionedThoroughSegments p (by omega) dir xInit (w₀ :: rest))[idx].mode =
      ⟨p - 1, by omega⟩)
    {u : ℝ} (hu0 : 0 ≤ u)
    (hud : u ≤ (partitionedThoroughSegments p (by omega) dir xInit (w₀ :: rest))[idx].duration)
    (hval : (partitionedThoroughSegments p (by omega) dir xInit (w₀ :: rest))[idx].eval u =
      xInit + dir * d) :
    ((thoroughFactor p : ℝ) - 1) * w₀ + (if Odd p then d else -d) ≤
      totalDuration ((partitionedThoroughSegments p (by omega) dir xInit (w₀ :: rest)).take idx) +
        u := by
  set C := thoroughCellSegments p (by omega) xInit w₀ dir
  set R := partitionedThoroughSegments p (by omega) dir (xInit + dir * w₀) rest
  have hL_eq : partitionedThoroughSegments p (by omega) dir xInit (w₀ :: rest) = C ++ R :=
    partitionedThoroughSegments_cons p (by omega) dir xInit w₀ rest
  have hC_dur : totalDuration C = (thoroughFactor p : ℝ) * w₀ :=
    totalDuration_thoroughCellSegments p (by omega) xInit w₀ dir hw₀.le hdir
  by_cases hltC : idx < C.length
  · have hget :
        (partitionedThoroughSegments p (by omega) dir xInit (w₀ :: rest))[idx] = C[idx] := by
      simp only [hL_eq]; exact List.getElem_append_left hltC
    have htake : (partitionedThoroughSegments p (by omega) dir xInit (w₀ :: rest)).take idx =
        C.take idx := by
      simp only [hL_eq]; exact List.take_append_of_le_length hltC.le
    rw [hget] at hmode hud hval
    rw [htake]
    rcases Nat.even_or_odd p with hev | hodd
    · have hC_eq : C = cellSearchSegments p xInit w₀ dir ++
          [Segment.move xInit (xInit + dir * w₀) ⟨0, by omega⟩] :=
        thoroughCellSegments_of_even hev (by omega) _ _ _
      have hlen_c : (cellSearchSegments p xInit w₀ dir).length = p :=
        cellSearchSegments_length p xInit w₀ dir
      have hidx_lt_p : idx < (cellSearchSegments p xInit w₀ dir).length := by
        by_contra hge
        have hidx_eq : idx = (cellSearchSegments p xInit w₀ dir).length := by
          rw [hC_eq, List.length_append, List.length_singleton] at hltC; omega
        have hseg : C[idx] = Segment.move xInit (xInit + dir * w₀) ⟨0, by omega⟩ := by
          simp only [hC_eq]
          rw [List.getElem_append_right (by omega)]
          simp [hidx_eq]
        rw [hseg, Segment.move_mode] at hmode
        have : 0 = p - 1 := congrArg Fin.val hmode
        omega
      have hget_c : C[idx] = (cellSearchSegments p xInit w₀ dir)[idx] := by
        simp only [hC_eq]; exact List.getElem_append_left hidx_lt_p
      have htake_c : C.take idx = (cellSearchSegments p xInit w₀ dir).take idx := by
        simp only [hC_eq]; exact List.take_append_of_le_length hidx_lt_p.le
      rw [hget_c] at hmode hud hval
      rw [htake_c, cellSearchSegments_even_last_mode_time hev (by omega) xInit w₀ dir hw₀.le hdir
        hidx_lt_p hmode hu0 hud hval]
      have hnot_odd : ¬ Odd p := Nat.not_odd_iff_even.mpr hev
      simp only [hnot_odd, ↓reduceIte, thoroughFactor_of_even hev]
      push_cast
      linarith
    · have hC_eq : C = cellSearchSegments p xInit w₀ dir :=
        thoroughCellSegments_of_odd hodd _ _ _
      have hidx_c : idx < (cellSearchSegments p xInit w₀ dir).length := by rwa [← hC_eq]
      have hget_c : C[idx] = (cellSearchSegments p xInit w₀ dir)[idx] := by simp only [hC_eq]
      have htake_c : C.take idx = (cellSearchSegments p xInit w₀ dir).take idx := by
        simp only [hC_eq]
      rw [hget_c] at hmode hud hval
      rw [htake_c, cellSearchSegments_odd_last_mode_time hodd xInit w₀ dir hw₀.le hdir
        hidx_c hmode hu0 hud hval]
      simp only [hodd, ↓reduceIte, thoroughFactor_of_odd hodd]
      exact le_rfl
  · have hgeC : C.length ≤ idx := not_lt.mp hltC
    have htake : (partitionedThoroughSegments p (by omega) dir xInit (w₀ :: rest)).take idx =
        C ++ R.take (idx - C.length) := by
      simp only [hL_eq, List.take_append, List.take_of_length_le hgeC]
    rw [htake, totalDuration_append, hC_dur]
    have hnn : 0 ≤ totalDuration (R.take (idx - C.length)) := totalDuration_nonneg _
    split_ifs <;> linarith

/-- Under `2 ≤ p`, multiplying `compliantUncappedWidth` by `p' - 1` cancels the denominator. -/
lemma compliantUncappedWidth_mul_sub_one {p : ℕ} (hp2 : 2 ≤ p) (xInit c ε : ℝ) (k : ℕ) :
    ((thoroughFactor p : ℝ) - 1) * compliantUncappedWidth p xInit c ε k =
      ε * |xInit| * compliantRatio p c ε ^ k := by
  have hp' : (3 : ℝ) ≤ (thoroughFactor p : ℝ) := by exact_mod_cast three_le_thoroughFactor hp2
  unfold compliantUncappedWidth
  field_simp [(show (thoroughFactor p : ℝ) - 1 ≠ 0 by linarith)]

/-- When `δ ≤ ε * |xInit| / (p' - 1)`, Algorithm 6 uses a single cell (`compliantCellCount = 1`). -/
lemma compliantCellCount_eq_one_of_le {p : ℕ} (hp2 : 2 ≤ p) {xInit δ c ε : ℝ}
    (hx : xInit ≠ 0) (hδ : 0 < δ) (hε : 0 < ε) (hc : (thoroughFactor p : ℝ) < c + ε)
    (hbig : δ ≤ ε * |xInit| / ((thoroughFactor p : ℝ) - 1)) :
    compliantCellCount p xInit δ c ε = 1 := by
  have hge := one_le_compliantCellCount hp2 hx hδ hε hc
  have hle : compliantCellCount p xInit δ c ε ≤ 1 := by
    by_contra hgt
    have h2 : 1 < compliantCellCount p xInit δ c ε := by omega
    have hpre := compliantUncappedPrefix_lt_of_lt hp2 hx hδ hε hc h2
    simp only [compliantUncappedPrefix, Finset.range_one, Finset.sum_singleton,
      compliantUncappedWidth, pow_zero, mul_one] at hpre
    linarith
  omega

/-- Monotonicity bound on `compliantCellCount`: if `1 < b₀ ≤ (c + ε - 1) / (p' - 1)` and
`1 + (c + ε - p') * δ / (ε * |xInit|) ≤ M`, then
`compliantCellCount p xInit δ c ε ≤ ⌈(log b₀)⁻¹ * log M⌉₊`. -/
lemma compliantCellCount_le_ceil {p : ℕ} {xInit δ c ε b₀ M : ℝ}
    (hx : xInit ≠ 0) (hδ : 0 < δ) (hε : 0 < ε) (hc : (thoroughFactor p : ℝ) < c + ε)
    (hb₀ : 1 < b₀) (hb_le : b₀ ≤ (c + ε - 1) / ((thoroughFactor p : ℝ) - 1))
    (hM : 1 + (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|) ≤ M) :
    compliantCellCount p xInit δ c ε ≤ Nat.ceil ((Real.log b₀)⁻¹ * Real.log M) := by
  unfold compliantCellCount
  dsimp only
  refine Nat.ceil_mono ?_
  have hlogb₀ : 0 < Real.log b₀ := Real.log_pos hb₀
  have hinv_le : (Real.log ((c + ε - 1) / ((thoroughFactor p : ℝ) - 1)))⁻¹ ≤ (Real.log b₀)⁻¹ :=
    inv_anti₀ hlogb₀ (Real.log_le_log (by linarith) hb_le)
  have harg_gt1 : 1 < 1 + (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|) := by
    have hpos : 0 < (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|) :=
      div_pos (mul_pos (by linarith) hδ) (mul_pos hε (abs_pos.mpr hx))
    linarith
  have hlog_le : Real.log (1 + (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|)) ≤
      Real.log M := Real.log_le_log (by linarith) hM
  exact mul_le_mul hinv_le hlog_le (Real.log_pos harg_gt1).le (inv_nonneg.mpr hlogb₀.le)

/-- Every segment of `compliantThoroughSegments` stays inside `Set.uIcc xInit (xInit + dir * δ)`. -/
lemma compliantThoroughSegments_mem_uIcc {p : ℕ} (hp2 : 2 ≤ p) {xInit δ c ε dir : ℝ}
    (hx : xInit ≠ 0) (hδ : 0 < δ) (hε : 0 < ε) (hc : (thoroughFactor p : ℝ) < c + ε)
    (hdir : |dir| = 1) {s : Segment p}
    (hs : s ∈ compliantThoroughSegments p (by omega) xInit δ c ε dir)
    {u : ℝ} (hu0 : 0 ≤ u) (hud : u ≤ s.duration) :
    s.eval u ∈ Set.uIcc xInit (xInit + dir * δ) := by
  unfold compliantThoroughSegments at hs
  have hmem := partitionedThoroughSegments_mem_uIcc (by omega : 0 < p) hdir
    (fun w hw ↦ (compliantCellWidths_pos hp2 hx hδ hε hc hw).le) hs hu0 hud
  rwa [compliantCellWidths_sum hp2 hx hδ hε hc] at hmem

/-- `compliantThoroughSegments` cell-level visit-time upper bound. -/
lemma compliantThoroughSegments_cell_explore_le {p : ℕ} (hp2 : 2 ≤ p) {xInit δ c ε dir : ℝ}
    (hx : xInit ≠ 0) (hδ : 0 < δ) (hε : 0 < ε) (hc : (thoroughFactor p : ℝ) < c + ε)
    (hdir : |dir| = 1) {d : ℝ} (hd0 : 0 ≤ d) (hdδ : d ≤ δ) :
    let W := compliantCellWidths p xInit δ c ε
    let L := compliantThoroughSegments p (by omega) xInit δ c ε dir
    ∃ j, ∃ (hj : j < W.length),
      let F_j := (W.take j).sum
      let s_j := W[j]
      F_j ≤ d ∧ d ≤ F_j + s_j ∧
      ∀ m : Fin p,
        ∃ idx, ∃ (hidx : idx < L.length), L[idx].mode = m ∧
          ∃ u : ℝ, 0 ≤ u ∧ u ≤ L[idx].duration ∧
            totalDuration (L.take idx) + u ≤
              (thoroughFactor p : ℝ) * F_j + ((thoroughFactor p : ℝ) - 1) * s_j +
                (if Odd p then d - F_j else -(d - F_j)) ∧
            L[idx].eval u = xInit + dir * d := by
  have hW_ne := compliantCellWidths_ne_nil hp2 hx hδ hε hc
  have hW_nn : ∀ w ∈ compliantCellWidths p xInit δ c ε, 0 ≤ w :=
    fun w hw ↦ (compliantCellWidths_pos hp2 hx hδ hε hc hw).le
  have hdsum : d ≤ (compliantCellWidths p xInit δ c ε).sum := by
    rw [compliantCellWidths_sum hp2 hx hδ hε hc]; exact hdδ
  exact partitionedThoroughSegments_cell_explore_le hp2 dir xInit hdir _ hW_ne hW_nn hd0 hdsum

/-- Cell-0 lower bound on mode-`(p - 1)` visit time during `compliantThoroughSegments`: for any
`0 < d < w₀` where `w₀ = min (ε * |xInit| / (p' - 1)) δ`, mode `p - 1` cannot visit
`xInit + dir * d` before elapsed time `(p' - 1) * w₀ + (if Odd p then d else -d)`. -/
lemma compliantThoroughSegments_cell0_last_mode_ge {p : ℕ} (hp2 : 2 ≤ p) {xInit δ c ε dir : ℝ}
    (hx : xInit ≠ 0) (hδ : 0 < δ) (hε : 0 < ε) (hc : (thoroughFactor p : ℝ) < c + ε)
    (hdir : |dir| = 1) {d : ℝ} (hd0 : 0 < d)
    (hdw : d < min (ε * |xInit| / ((thoroughFactor p : ℝ) - 1)) δ)
    {idx : ℕ} (hidx : idx < (compliantThoroughSegments p (by omega) xInit δ c ε dir).length)
    (hmode : (compliantThoroughSegments p (by omega) xInit δ c ε dir)[idx].mode =
      ⟨p - 1, by omega⟩)
    {u : ℝ} (hu0 : 0 ≤ u)
    (hud : u ≤ (compliantThoroughSegments p (by omega) xInit δ c ε dir)[idx].duration)
    (hval : (compliantThoroughSegments p (by omega) xInit δ c ε dir)[idx].eval u =
      xInit + dir * d) :
    let w₀ := min (ε * |xInit| / ((thoroughFactor p : ℝ) - 1)) δ
    ((thoroughFactor p : ℝ) - 1) * w₀ + (if Odd p then d else -d) ≤
      totalDuration ((compliantThoroughSegments p (by omega) xInit δ c ε dir).take idx) + u := by
  dsimp only
  set w₀ := min (ε * |xInit| / ((thoroughFactor p : ℝ) - 1)) δ
  have hp' : (3 : ℝ) ≤ (thoroughFactor p : ℝ) := by exact_mod_cast three_le_thoroughFactor hp2
  have hw₀_pos : 0 < w₀ :=
    lt_min (div_pos (mul_pos hε (abs_pos.mpr hx)) (by linarith)) hδ
  set W := compliantCellWidths p xInit δ c ε
  have hW_ne : W ≠ [] := compliantCellWidths_ne_nil hp2 hx hδ hε hc
  obtain ⟨w_head, rest, hW_cons⟩ := List.exists_cons_of_ne_nil hW_ne
  have hw_head_eq : w_head = w₀ := by
    have h0 := compliantCellWidths_head_eq hp2 hx hδ hε hc
    have hget0 : W[0]'(by rw [hW_cons]; simp) = w_head := by simp [hW_cons]
    exact hget0.symm.trans h0
  subst hw_head_eq
  have hL_eq : compliantThoroughSegments p (by omega) xInit δ c ε dir =
      partitionedThoroughSegments p (by omega) dir xInit (w₀ :: rest) := by
    unfold compliantThoroughSegments
    rw [show compliantCellWidths p xInit δ c ε = w₀ :: rest from hW_cons]
  have hidx' : idx < (partitionedThoroughSegments p (by omega) dir xInit (w₀ :: rest)).length := by
    rwa [← hL_eq]
  have hget : (compliantThoroughSegments p (by omega) xInit δ c ε dir)[idx] =
      (partitionedThoroughSegments p (by omega) dir xInit (w₀ :: rest))[idx] := by
    simp only [hL_eq]
  have htake : (compliantThoroughSegments p (by omega) xInit δ c ε dir).take idx =
      (partitionedThoroughSegments p (by omega) dir xInit (w₀ :: rest)).take idx := by
    simp only [hL_eq]
  rw [hget] at hmode hud hval
  rw [htake]
  exact partitionedThoroughSegments_cell0_last_mode_ge hp2 dir xInit hdir w₀ rest hw₀_pos hd0 hdw
    hidx' hmode hu0 hud hval

/-! ### Lemma 4 (`lem:replacing_thorough`) and Sharpness Counterexample -/

/-- **Lemma 4** (`lem:replacing_thorough`, `main.tex:830-836`): under the explicit conditions
`2 ≤ p`, `xInit ≠ 0`, `0 < δ`, `0 < ε`, and `(thoroughFactor p : ℝ) < c + ε` (see
`replacing_thorough_counterexample` for why the last condition is necessary), replacing a
`ThoroughSearch` call from `xInit` of length `δ` starting at time `T₀ ≤ c * |xInit|` with
`compliantThoroughSegments` preserves the endpoint and total duration `thoroughFactor p * δ`,
makes exactly `n = compliantCellCount p xInit δ c ε` calls to `CellSearch`, and explores every
coordinate `x` in `{x | |xInit| < dir * x ∧ dir * x ≤ |xInit| + δ}` in all `p` modes by time
`(c + ε) * |x|`. -/
theorem replacing_thorough {p : ℕ} (hp2 : 2 ≤ p) {xInit δ c ε T₀ : ℝ}
    (hx : xInit ≠ 0) (hδ : 0 < δ) (hε : 0 < ε) (hc : (thoroughFactor p : ℝ) < c + ε)
    (hT0 : T₀ ≤ c * |xInit|) :
    let dir : ℝ := if 0 ≤ xInit then 1 else -1
    let L := compliantThoroughSegments p (by omega) xInit δ c ε dir
    IsChain L xInit (xInit + dir * δ) ∧
    totalDuration L = (thoroughFactor p : ℝ) * δ ∧
    (compliantCellWidths p xInit δ c ε).length = compliantCellCount p xInit δ c ε ∧
    ∀ x : ℝ, |xInit| < dir * x → dir * x ≤ |xInit| + δ →
      ∀ m : Fin p,
        ∃ idx, ∃ (hidx : idx < L.length), L[idx].mode = m ∧
          ∃ u : ℝ, 0 ≤ u ∧ u ≤ L[idx].duration ∧
            T₀ + totalDuration (L.take idx) + u ≤ (c + ε) * |x| ∧
            L[idx].eval u = x := by
  dsimp only
  set dir : ℝ := if 0 ≤ xInit then 1 else -1
  have hdir : |dir| = 1 := by dsimp only [dir]; split_ifs <;> norm_num
  have hxInit_eq : xInit = dir * |xInit| := by
    dsimp only [dir]
    split_ifs with h0
    · rw [one_mul, abs_of_nonneg h0]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h0), neg_neg]
  refine ⟨isChain_compliantThoroughSegments hp2 hx hδ hε hc,
    totalDuration_compliantThoroughSegments hp2 hx hδ hε hc hdir,
    compliantCellWidths_length p xInit δ c ε, ?_⟩
  intro x hx1 hx2 m
  set W := compliantCellWidths p xInit δ c ε
  have hW_ne : W ≠ [] := compliantCellWidths_ne_nil hp2 hx hδ hε hc
  have hW_nn : ∀ w ∈ W, 0 ≤ w := fun w hw ↦ (compliantCellWidths_pos hp2 hx hδ hε hc hw).le
  have hW_sum : W.sum = δ := compliantCellWidths_sum hp2 hx hδ hε hc
  set d : ℝ := dir * x - |xInit|
  have hd0 : 0 ≤ d := by dsimp only [d]; linarith
  have hd_le : d ≤ W.sum := by rw [hW_sum]; dsimp only [d]; linarith
  have hx_eq : xInit + dir * d = x := by
    dsimp only [d]
    have hdir_sq : dir * dir = 1 := by dsimp only [dir]; split_ifs <;> ring
    linear_combination x * hdir_sq + hxInit_eq
  have habs_x : |x| = |xInit| + d := by
    have hpos_dx : 0 < dir * x := lt_of_le_of_lt (abs_nonneg xInit) hx1
    have h1 : |dir * x| = |x| := by rw [abs_mul, hdir, one_mul]
    rw [← h1, abs_of_pos hpos_dx]
    dsimp only [d]
    ring
  obtain ⟨j, hj, hF1, hF2, hvis⟩ :=
    partitionedThoroughSegments_cell_explore_le hp2 dir xInit hdir W hW_ne hW_nn hd0 hd_le
  obtain ⟨idx, hidx, hmode, u, hu0, hud, htime, hval⟩ := hvis m
  refine ⟨idx, hidx, hmode, u, hu0, hud, ?_, hx_eq ▸ hval⟩
  have hj_lt : j < compliantCellCount p xInit δ c ε := by simpa [W] using hj
  have hF_eq : (W.take j).sum = compliantUncappedPrefix p xInit c ε j :=
    compliantCellWidths_take_sum hj_lt
  have hs_le : W[j] ≤ compliantUncappedWidth p xInit c ε j :=
    compliantCellWidths_getElem_le hp2 hx hδ hε hc hj
  -- Core algebraic cancellation (`main.tex:850-854`):
  -- `c |xInit| + p' F_j + (p' - 1) s_j ≤ (c + ε) (|xInit| + F_j)`.
  have hhp' : (3 : ℝ) ≤ (thoroughFactor p : ℝ) := by exact_mod_cast three_le_thoroughFactor hp2
  have hp'1 : (0 : ℝ) < (thoroughFactor p : ℝ) - 1 := by linarith
  have hcore :
      c * |xInit| + (thoroughFactor p : ℝ) * (W.take j).sum +
          ((thoroughFactor p : ℝ) - 1) * W[j] ≤
        (c + ε) * (|xInit| + (W.take j).sum) := by
    have h1 : ((thoroughFactor p : ℝ) - 1) * W[j] ≤
        ((thoroughFactor p : ℝ) - 1) * compliantUncappedWidth p xInit c ε j :=
      mul_le_mul_of_nonneg_left hs_le hp'1.le
    have hmul_f : ((thoroughFactor p : ℝ) - 1) * compliantUncappedWidth p xInit c ε j =
        ε * |xInit| * compliantRatio p c ε ^ j := by
      unfold compliantUncappedWidth
      field_simp [hp'1.ne']
    have hF_closed := compliantUncappedPrefix_eq (xInit := xInit) hp2 hc j
    have hgap_ne : c + ε - (thoroughFactor p : ℝ) ≠ 0 := by linarith
    have hident :
        c * |xInit| + (thoroughFactor p : ℝ) * compliantUncappedPrefix p xInit c ε j +
            ε * |xInit| * compliantRatio p c ε ^ j =
          (c + ε) * (|xInit| + compliantUncappedPrefix p xInit c ε j) := by
      rw [hF_closed]
      field_simp [hgap_ne]
      ring
    rw [hF_eq]
    linarith
  have hc_ge1 : 1 ≤ c + ε := by linarith
  have hrem_nn : 0 ≤ d - (W.take j).sum := by linarith
  change T₀ + totalDuration ((partitionedThoroughSegments p (by omega) dir xInit W).take idx) +
    u ≤ (c + ε) * |x|
  rw [habs_x]
  split_ifs at htime <;> nlinarith

/-- Counterexample showing why `(thoroughFactor p : ℝ) < c + ε` (omitted in `main.tex:831`) is
necessary for Lemma 4 (`lem:replacing_thorough`): at `p = 3`, `xInit = 1`, `δ = 1/10`, `c = 6/5`,
`ε = 1/10`, a `ThoroughSearch` call starting at `T₀ = 1` satisfies `CR_A(x) ≤ c` on every
`x ∈ (1, 1 + δ]`, yet the cell ratio `b = 3/20 < 1`, the uncapped cell widths sum strictly below
`δ` for every `k : ℕ` (so Algorithm 6's `while x < δ` loop never terminates), and the logarithm
argument in `main.tex:833` is negative (`-7/10 < 0`). -/
theorem replacing_thorough_counterexample :
    let p : ℕ := 3
    let xInit : ℝ := 1
    let δ : ℝ := 1 / 10
    let c : ℝ := 6 / 5
    let ε : ℝ := 1 / 10
    (∀ x : ℝ, 1 < x → x ≤ 1 + δ → (1 + (thoroughFactor p : ℝ) * (x - 1)) / x ≤ c) ∧
    compliantRatio p c ε = 3 / 20 ∧
    (∀ k : ℕ, compliantUncappedPrefix p xInit c ε k < δ) ∧
    1 + (c + ε - (thoroughFactor p : ℝ)) * δ / (ε * |xInit|) < 0 := by
  dsimp only
  have hp' : thoroughFactor 3 = 3 := thoroughFactor_of_odd ⟨1, rfl⟩
  have hb : compliantRatio 3 (6 / 5) (1 / 10) = 3 / 20 := by
    unfold compliantRatio
    rw [hp']
    norm_num
  refine ⟨?_, hb, ?_, ?_⟩
  · intro x hx1 hx2
    rw [hp', div_le_iff₀ (by linarith)]
    norm_num
    linarith
  · intro k
    have hsum : compliantUncappedPrefix 3 1 (6 / 5) (1 / 10) k =
        (1 / 17 : ℝ) * (1 - (3 / 20 : ℝ) ^ k) := by
      unfold compliantUncappedPrefix compliantUncappedWidth
      rw [hp', hb, abs_one, mul_one, ← Finset.mul_sum]
      have hgeom : (1 - (3 / 20 : ℝ)) * ∑ j ∈ Finset.range k, (3 / 20 : ℝ) ^ j =
          1 - (3 / 20 : ℝ) ^ k := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
          ring
      have hsum_eq : ∑ j ∈ Finset.range k, (3 / 20 : ℝ) ^ j =
          (1 - (3 / 20 : ℝ) ^ k) / (17 / 20 : ℝ) := by
        rw [eq_div_iff (by norm_num), mul_comm]
        linarith
      rw [hsum_eq]
      ring
    rw [hsum]
    have hpow_nn : (0 : ℝ) ≤ (3 / 20 : ℝ) ^ k := by positivity
    linarith
  · rw [hp', abs_one]
    norm_num

end Papers.arxiv_2502_07000
