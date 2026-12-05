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

public import TauCeti.Probability.Distributions.Zipf.Finite

import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.LSeries.RiemannZeta
import TauCeti.Probability.Distributions.Zipf.Moments

/-!
# Power-Law and Mean-Matched Geometric Alternatives (`arXiv:2512.24128v1`)

Formalizes the first two alternative probability distributions on `{1, 2, ...}` used in the Monte
Carlo power study of Ebner and Hlubinka (Section 3, `main.tex:859–872`), together with moment
matching and separation theorems from the Zeta family `{Zeta(r) | 1 < r}` under standard Lean
axioms.

## Main declarations

* **Mean-matched geometric alternative (`Geom(s)`)**:
  - `Papers.arxiv_2512_24128.geomAltSuccessProb`,
    `Papers.arxiv_2512_24128.geomAltSuccessProb_def`,
    `Papers.arxiv_2512_24128.geomAltSuccessProb_pos`,
    `Papers.arxiv_2512_24128.geomAltSuccessProb_lt_one`,
    `Papers.arxiv_2512_24128.geomAltWeightReal`,
    `Papers.arxiv_2512_24128.geomAltWeightReal_def`,
    `Papers.arxiv_2512_24128.geomAltWeight`,
    `Papers.arxiv_2512_24128.geomAltWeight_def`,
    `Papers.arxiv_2512_24128.geomAltMeasure`,
    `Papers.arxiv_2512_24128.geomAltMeasure_eq_sum_dirac`,
    `Papers.arxiv_2512_24128.geomAltMeasure_of_le_two`,
    `Papers.arxiv_2512_24128.isProbabilityMeasure_geomAltMeasure`,
    `Papers.arxiv_2512_24128.geomAltMeasure_singleton`,
    `Papers.arxiv_2512_24128.geomAltMeasure_singleton_zero`,
    `Papers.arxiv_2512_24128.geomAltMeasure_real_singleton`,
    `Papers.arxiv_2512_24128.integral_id_map_cast_geomAltMeasure`,
    `Papers.arxiv_2512_24128.geomAltMeasure_ne_zipfMeasure`.
* **Truncated Zipf alternative (`Zipf(s, N)`)**:
  - `Papers.arxiv_2512_24128.zipfTruncMeasure`,
    `Papers.arxiv_2512_24128.zipfTruncMeasure_def`,
    `Papers.arxiv_2512_24128.isProbabilityMeasure_zipfTruncMeasure`,
    `Papers.arxiv_2512_24128.zipfTruncMeasure_singleton`,
    `Papers.arxiv_2512_24128.zipfTruncMeasure_singleton_zero`,
    `Papers.arxiv_2512_24128.zipfTruncMeasure_real_singleton`,
    `Papers.arxiv_2512_24128.zipfTruncMeasure_ne_zipfMeasure`.

## Source correspondence

* `main.tex`, Section 3 (`main.tex:859–872`).
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.Probability
open scoped ENNReal Nat

namespace Papers.arxiv_2512_24128

section Helpers

private lemma one_lt_of_eq_zipfMeasure {μ : Measure ℕ} [IsProbabilityMeasure μ] {r : ℝ}
    (h : μ = zipfMeasure r) : 1 < r := by
  by_contra hr; push Not at hr
  exact IsProbabilityMeasure.ne_zero μ (h.trans (zipfMeasure_of_le_one hr))

private lemma not_zipfMeasure_geom_ratio {r : ℝ} (hr : 1 < r) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsq : a * c ≠ b ^ 2) :
    (zipfMeasure r).real {a} * (zipfMeasure r).real {c} ≠
      ((zipfMeasure r).real {b}) ^ 2 := by
  simp only [zipfMeasure_real_singleton hr, zipfWeightReal_def]
  have hζ : (riemannZeta (r : ℂ)).re ≠ 0 := (riemannZeta_re_pos_of_one_lt hr).ne'
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hc' : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hne : ((a : ℝ) * (c : ℝ)) ^ (-r) ≠ ((b : ℝ) ^ 2) ^ (-r) := by
    intro hpow
    have hbase : (a : ℝ) * (c : ℝ) = (b : ℝ) ^ 2 :=
      (Real.rpow_left_inj (mul_pos ha' hc').le (sq_pos_of_pos hb').le (by linarith)).mp hpow
    exact hsq (by exact_mod_cast hbase)
  rw [Real.mul_rpow ha'.le hc'.le, ← Real.rpow_natCast (b : ℝ) 2,
    ← Real.rpow_mul hb'.le, mul_comm ((2 : ℕ) : ℝ) (-r),
    Real.rpow_mul hb'.le, Real.rpow_natCast] at hne
  intro heq
  have hdiv : ((a : ℝ) ^ (-r) * (c : ℝ) ^ (-r)) / ((riemannZeta (r : ℂ)).re) ^ 2 =
      ((b : ℝ) ^ (-r)) ^ 2 / ((riemannZeta (r : ℂ)).re) ^ 2 := by
    linear_combination heq
  apply hne
  field_simp [hζ] at hdiv
  exact hdiv

end Helpers

/-! ### 1. Mean-matched geometric alternative `Geom(s)` -/

section GeometricAlternative

/-- Success probability `p_s = ζ(s) / ζ(s - 1)` of the mean-matched geometric alternative on
`{1, 2, ...}` for `2 < s`. -/
def geomAltSuccessProb (s : ℝ) : ℝ :=
  (riemannZeta (s : ℂ)).re / (riemannZeta ((s - 1 : ℝ) : ℂ)).re

/-- Definitional formula for `geomAltSuccessProb`. -/
theorem geomAltSuccessProb_def (s : ℝ) :
    geomAltSuccessProb s =
      (riemannZeta (s : ℂ)).re / (riemannZeta ((s - 1 : ℝ) : ℂ)).re := (rfl)

/-- For `2 < s`, the success probability `geomAltSuccessProb s` is strictly positive. -/
theorem geomAltSuccessProb_pos {s : ℝ} (hs : 2 < s) : 0 < geomAltSuccessProb s :=
  div_pos (riemannZeta_re_pos_of_one_lt (by linarith))
    (riemannZeta_re_pos_of_one_lt (by linarith))

/-- For `2 < s`, the success probability `geomAltSuccessProb s` is strictly less than `1`. -/
theorem geomAltSuccessProb_lt_one {s : ℝ} (hs : 2 < s) : geomAltSuccessProb s < 1 := by
  have hs1 : 1 < s := by linarith
  have hs2 : 1 < s - 1 := by linarith
  have hsum_s := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs1
  have hsum_s1 := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs2
  have hle : ∀ n : ℕ, ((n : ℝ) + 1) ^ (-s) ≤ ((n : ℝ) + 1) ^ (-(s - 1)) := fun n ↦
    Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  have hlt1 : ((1 : ℕ) + 1 : ℝ) ^ (-s) < ((1 : ℕ) + 1 : ℝ) ^ (-(s - 1)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hzeta_lt : (riemannZeta (s : ℂ)).re < (riemannZeta ((s - 1 : ℝ) : ℂ)).re := by
    rw [← hsum_s.tsum_eq, ← hsum_s1.tsum_eq]
    exact hsum_s.summable.tsum_lt_tsum hle hlt1 hsum_s1.summable
  exact (div_lt_one (riemannZeta_re_pos_of_one_lt hs2)).mpr hzeta_lt

/-- Real probability mass function of the mean-matched geometric alternative on `{1, 2, ...}`. -/
def geomAltWeightReal (s : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else geomAltSuccessProb s * (1 - geomAltSuccessProb s) ^ (k - 1)

/-- Definitional formula for `geomAltWeightReal`. -/
theorem geomAltWeightReal_def (s : ℝ) (k : ℕ) :
    geomAltWeightReal s k =
      if k = 0 then 0 else geomAltSuccessProb s * (1 - geomAltSuccessProb s) ^ (k - 1) := (rfl)

/-- `ℝ≥0∞`-valued mass of the mean-matched geometric alternative at `k`. -/
def geomAltWeight (s : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (geomAltWeightReal s k)

/-- Definitional formula for `geomAltWeight`. -/
theorem geomAltWeight_def (s : ℝ) (k : ℕ) :
    geomAltWeight s k = ENNReal.ofReal (geomAltWeightReal s k) := (rfl)

/-- The mean-matched geometric alternative `Geom(s)` on `ℕ` (supported on `{1, 2, ...}` for
`2 < s`, and totalized to `0` for `s ≤ 2`). -/
def geomAltMeasure (s : ℝ) : Measure ℕ :=
  if 2 < s then Measure.sum (fun k ↦ geomAltWeight s k • Measure.dirac k) else 0

/-- For `2 < s`, `geomAltMeasure s` is its weighted Dirac sum. -/
theorem geomAltMeasure_eq_sum_dirac {s : ℝ} (hs : 2 < s) :
    geomAltMeasure s = Measure.sum (fun k ↦ geomAltWeight s k • Measure.dirac k) := by
  simp [geomAltMeasure, hs]

/-- For `s ≤ 2`, `geomAltMeasure s` is totalized to the zero measure. -/
@[simp]
theorem geomAltMeasure_of_le_two {s : ℝ} (hs : s ≤ 2) : geomAltMeasure s = 0 := by
  simp [geomAltMeasure, hs.not_gt]

private theorem geomAltWeightReal_nonneg {s : ℝ} (hs : 2 < s) (k : ℕ) :
    0 ≤ geomAltWeightReal s k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [geomAltWeightReal_def]
  · simp only [geomAltWeightReal_def, hk, ↓reduceIte]
    exact mul_nonneg (geomAltSuccessProb_pos hs).le
      (pow_nonneg (sub_nonneg.mpr (geomAltSuccessProb_lt_one hs).le) _)

private theorem hasSum_geomAltWeightReal {s : ℝ} (hs : 2 < s) :
    HasSum (geomAltWeightReal s) 1 := by
  have hp0 := geomAltSuccessProb_pos hs
  have hp1 := geomAltSuccessProb_lt_one hs
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, geomAltWeightReal_def, ↓reduceIte, sub_zero,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
  simpa [hp0.ne'] using
    (hasSum_geometric_of_lt_one (sub_nonneg.mpr hp1.le) (by linarith)).mul_left
      (geomAltSuccessProb s)

/-- For `2 < s`, `geomAltMeasure s` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_geomAltMeasure {s : ℝ} (hs : 2 < s) :
    IsProbabilityMeasure (geomAltMeasure s) := by
  rw [geomAltMeasure_eq_sum_dirac hs]
  exact (hasSum_geomAltWeightReal hs).isProbabilityMeasure_sum_dirac
    (geomAltWeightReal_nonneg hs)

/-- Singleton mass of `geomAltMeasure s` for `2 < s`. -/
@[simp]
theorem geomAltMeasure_singleton {s : ℝ} (hs : 2 < s) (k : ℕ) :
    geomAltMeasure s {k} = geomAltWeight s k := by
  rw [geomAltMeasure_eq_sum_dirac hs]
  exact Measure.sum_smul_dirac_singleton

/-- Every `geomAltMeasure s` assigns zero mass to `0`. -/
@[simp]
theorem geomAltMeasure_singleton_zero (s : ℝ) : geomAltMeasure s {0} = 0 := by
  rcases lt_or_ge 2 s with hs | hs
  · simp [geomAltMeasure_singleton hs, geomAltWeight_def, geomAltWeightReal_def]
  · simp [hs]

/-- Real singleton mass of `geomAltMeasure s` for `2 < s`. -/
@[simp]
theorem geomAltMeasure_real_singleton {s : ℝ} (hs : 2 < s) (k : ℕ) :
    (geomAltMeasure s).real {k} = geomAltWeightReal s k := by
  rw [measureReal_def, geomAltMeasure_singleton hs, geomAltWeight_def,
    ENNReal.toReal_ofReal (geomAltWeightReal_nonneg hs k)]

/-- For `2 < s`, the mean of the real cast of `geomAltMeasure s` matches the mean
`ζ(s - 1) / ζ(s)` of `zipfMeasure s`. -/
theorem integral_id_map_cast_geomAltMeasure {s : ℝ} (hs : 2 < s) :
    ∫ x, x ∂((geomAltMeasure s).map (Nat.cast : ℕ → ℝ)) =
      ∫ x, x ∂((zipfMeasure s).map (Nat.cast : ℕ → ℝ)) := by
  have hp0 := geomAltSuccessProb_pos hs
  have hp1 := geomAltSuccessProb_lt_one hs
  have hr : ‖1 - geomAltSuccessProb s‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp1.le)]; linarith
  have hchoose := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hr).mul_left
    (geomAltSuccessProb s)
  have hsum_val : geomAltSuccessProb s * (1 / (1 - (1 - geomAltSuccessProb s)) ^ (1 + 1)) =
      (geomAltSuccessProb s)⁻¹ := by
    rw [show 1 - (1 - geomAltSuccessProb s) = geomAltSuccessProb s by ring]
    field_simp [hp0.ne']
  have hsum : HasSum (fun k : ℕ ↦ (geomAltWeight s k).toReal * (k : ℝ))
      (geomAltSuccessProb s)⁻¹ := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, geomAltWeight_def, geomAltWeightReal_def, ↓reduceIte,
      Nat.cast_zero, mul_zero, sub_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    rw [← hsum_val]
    refine hchoose.congr_fun fun n ↦ ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg hp0.le (pow_nonneg (sub_nonneg.mpr hp1.le) n)),
      Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
    ring
  rw [MeasurableEmbedding.natCast.integral_map, geomAltMeasure_eq_sum_dirac hs,
    integral_sum_dirac (fun _ ↦ by rw [geomAltWeight_def]; exact ENNReal.ofReal_ne_top)]
  simp_rw [smul_eq_mul]
  rw [hsum.tsum_eq, geomAltSuccessProb_def, inv_div,
    TauCeti.Probability.integral_id_map_cast_zipfMeasure hs]

/-- For every `2 < s` and every `r : ℝ`, `geomAltMeasure s ≠ zipfMeasure r`. -/
theorem geomAltMeasure_ne_zipfMeasure {s : ℝ} (hs : 2 < s) (r : ℝ) :
    geomAltMeasure s ≠ zipfMeasure r := by
  intro heq
  have _ : IsProbabilityMeasure (geomAltMeasure s) := isProbabilityMeasure_geomAltMeasure hs
  have hr : 1 < r := one_lt_of_eq_zipfMeasure heq
  have h1 := congrArg (fun μ : Measure ℕ ↦ μ.real {1}) heq
  have h2 := congrArg (fun μ : Measure ℕ ↦ μ.real {2}) heq
  have h3 := congrArg (fun μ : Measure ℕ ↦ μ.real {3}) heq
  have hgeom : (geomAltMeasure s).real {1} * (geomAltMeasure s).real {3} =
      ((geomAltMeasure s).real {2}) ^ 2 := by
    simp only [geomAltMeasure_real_singleton hs, geomAltWeightReal_def, one_ne_zero, ↓reduceIte,
      OfNat.ofNat_ne_zero, Nat.sub_self, pow_zero, mul_one]
    ring
  rw [h1, h2, h3] at hgeom
  exact not_zipfMeasure_geom_ratio hr (by omega) (by omega) (by omega) (by omega) hgeom

end GeometricAlternative

/-! ### 2. Truncated Zipf alternative `Zipf(s, N)` -/

section TruncatedZipfAlternative

/-- The truncated Zipf distribution `Zipf(s, N)` supported on `{1, ..., N}` for `1 ≤ N`. -/
def zipfTruncMeasure (s : ℝ) (N : ℕ) : Measure ℕ :=
  TauCeti.Probability.finiteZipfMeasure N s

/-- Definitional formula for `zipfTruncMeasure`. -/
theorem zipfTruncMeasure_def (s : ℝ) (N : ℕ) :
    zipfTruncMeasure s N = TauCeti.Probability.finiteZipfMeasure N s := (rfl)

/-- For `1 ≤ N`, `zipfTruncMeasure s N` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_zipfTruncMeasure (s : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (zipfTruncMeasure s N) := by
  rw [zipfTruncMeasure_def]; exact isProbabilityMeasure_finiteZipfMeasure hN s

/-- Singleton mass of `zipfTruncMeasure s N`. -/
@[simp]
theorem zipfTruncMeasure_singleton (s : ℝ) (N k : ℕ) :
    zipfTruncMeasure s N {k} =
      if k ∈ Finset.Icc 1 N then
        ENNReal.ofReal ((k : ℝ) ^ (-s) / finiteZipfNormalizer N s)
      else 0 := by
  rw [zipfTruncMeasure_def, finiteZipfMeasure_singleton]

/-- Every `zipfTruncMeasure s N` assigns zero mass to `0`. -/
theorem zipfTruncMeasure_singleton_zero (s : ℝ) (N : ℕ) : zipfTruncMeasure s N {0} = 0 := by
  simp [zipfTruncMeasure_singleton]

/-- Real singleton mass of `zipfTruncMeasure s N`. -/
@[simp]
theorem zipfTruncMeasure_real_singleton (s : ℝ) (N k : ℕ) :
    (zipfTruncMeasure s N).real {k} =
      if k ∈ Finset.Icc 1 N then (k : ℝ) ^ (-s) / finiteZipfNormalizer N s else 0 := by
  rw [zipfTruncMeasure_def, finiteZipfMeasure_real_singleton]

/-- For every `s : ℝ`, `1 ≤ N`, and `r : ℝ`, `zipfTruncMeasure s N ≠ zipfMeasure r`. -/
theorem zipfTruncMeasure_ne_zipfMeasure (s : ℝ) {N : ℕ} (hN : 1 ≤ N) (r : ℝ) :
    zipfTruncMeasure s N ≠ zipfMeasure r := by
  intro heq
  have _ : IsProbabilityMeasure (zipfTruncMeasure s N) :=
    isProbabilityMeasure_zipfTruncMeasure s hN
  have hr : 1 < r := one_lt_of_eq_zipfMeasure heq
  have hN1 := congrArg (fun μ : Measure ℕ ↦ μ {N + 1}) heq
  have hleft : zipfTruncMeasure s N {N + 1} = 0 := by simp [zipfTruncMeasure_singleton]
  have hright : zipfMeasure r {N + 1} ≠ 0 :=
    (zipfMeasure_singleton_ne_zero_iff hr (N + 1)).mpr (Nat.succ_ne_zero N)
  exact hright (hN1.symm.trans hleft)

end TruncatedZipfAlternative

end Papers.arxiv_2512_24128
