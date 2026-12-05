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

public import TauCeti.Probability.Distributions.Zipf.Basic

import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Splice and Zigzag Alternative Distributions (`arXiv:2512.24128v1`)

Formalizes the Zeta/Geometric splice `ZG(s, N, p_g)`, Geometric/Zeta splice `GZ(s, N, p_g)`, and
Zigzag alternative `Zigzag(s, ε)` on `{1, 2, ...}` from Section 3 (`main.tex:873–883`) of Ebner
and Hlubinka, together with probability measure proofs and separation theorems from the Zeta
family `{Zeta(r) | 1 < r}` under standard Lean axioms.

## Main declarations

* **Zeta/Geometric splice (`ZG(s, N, p_g)`)**:
  `Papers.arxiv_2512_24128.zgSpliceWeightReal`, `Papers.arxiv_2512_24128.zgSpliceWeight`,
  `Papers.arxiv_2512_24128.zgSpliceMeasure`,
  `Papers.arxiv_2512_24128.isProbabilityMeasure_zgSpliceMeasure`,
  `Papers.arxiv_2512_24128.zgSpliceMeasure_singleton_of_le`,
  `Papers.arxiv_2512_24128.zgSpliceMeasure_singleton_of_gt`,
  `Papers.arxiv_2512_24128.zgSpliceMeasure_ne_zipfMeasure`.
* **Geometric/Zeta splice (`GZ(s, N, p_g)`)**:
  `Papers.arxiv_2512_24128.gzSpliceWeightReal`, `Papers.arxiv_2512_24128.gzSpliceWeight`,
  `Papers.arxiv_2512_24128.gzSpliceMeasure`,
  `Papers.arxiv_2512_24128.isProbabilityMeasure_gzSpliceMeasure`,
  `Papers.arxiv_2512_24128.gzSpliceMeasure_singleton_of_le`,
  `Papers.arxiv_2512_24128.gzSpliceMeasure_singleton_of_gt`,
  `Papers.arxiv_2512_24128.gzSpliceMeasure_ne_zipfMeasure`.
* **Zigzag alternative (`Zigzag(s, ε)`)**:
  `Papers.arxiv_2512_24128.zigzagWeightReal`, `Papers.arxiv_2512_24128.zigzagWeight`,
  `Papers.arxiv_2512_24128.zigzagMeasure`, `Papers.arxiv_2512_24128.hasSum_zigzagWeight`,
  `Papers.arxiv_2512_24128.isProbabilityMeasure_zigzagMeasure`,
  `Papers.arxiv_2512_24128.zigzagMeasure_singleton`,
  `Papers.arxiv_2512_24128.zigzagMeasure_eq_zipfMeasure_iff`.

## Source correspondence

* `main.tex`, Section 3 (`main.tex:873–883`).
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

private lemma sum_Icc_one_zipfWeightReal_lt_one {s : ℝ} (hs : 1 < s) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, zipfWeightReal s j < 1 := by
  have hsum := hasSum_zipfWeightReal hs
  have hle : ∑ j ∈ Finset.Icc 1 (N + 1), zipfWeightReal s j ≤ 1 := by
    simpa [hsum.tsum_eq] using
      hsum.summable.sum_le_tsum (Finset.Icc 1 (N + 1)) (fun k _ ↦ zipfWeightReal_nonneg hs k)
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by ext j; simp; omega
  have hsplit : ∑ j ∈ Finset.Icc 1 (N + 1), zipfWeightReal s j =
      (∑ j ∈ Finset.Icc 1 N, zipfWeightReal s j) + zipfWeightReal s (N + 1) := by
    rw [hIcc, Finset.sum_insert (by simp), add_comm]
  have hpos : 0 < zipfWeightReal s (N + 1) :=
    (zipfWeightReal_pos_iff hs (N + 1)).mpr (Nat.succ_ne_zero N)
  linarith

private lemma hasSum_ennreal_ofReal_one {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (hsum : HasSum f 1) : HasSum (fun k ↦ ENNReal.ofReal (f k)) 1 := by
  rw [HasSum]
  have ht : Filter.Tendsto (fun s : Finset ℕ ↦ ENNReal.ofReal (∑ k ∈ s, f k))
      Filter.atTop (nhds (ENNReal.ofReal 1)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum
  rw [ENNReal.ofReal_one] at ht
  exact ht.congr fun s ↦ ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hf0 k

private lemma not_zipfMeasure_geom_ratio {r : ℝ} (hr : 1 < r) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsq : a * c ≠ b ^ 2) :
    (zipfMeasure r).real {a} * (zipfMeasure r).real {c} ≠ ((zipfMeasure r).real {b}) ^ 2 := by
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
      ((b : ℝ) ^ (-r)) ^ 2 / ((riemannZeta (r : ℂ)).re) ^ 2 := by linear_combination heq
  apply hne; field_simp [hζ] at hdiv; exact hdiv

end Helpers

/-! ### 1. Zeta/Geometric splice `ZG(s, N, p_g)` -/

section ZGSpliceAlternative

/-- Real pmf of the Zeta/Geometric splice `ZG(s, N, pg)` matching `Zeta(s)` on `{1, ..., N}` and
having a normalized shifted geometric tail with success probability `pg` beyond `N`. -/
def zgSpliceWeightReal (s : ℝ) (N : ℕ) (pg : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if k ≤ N then zipfWeightReal s k
  else (1 - ∑ j ∈ Finset.Icc 1 N, zipfWeightReal s j) * (1 - pg) ^ (k - N - 1) * pg

/-- Definitional formula for `zgSpliceWeightReal`. -/
theorem zgSpliceWeightReal_def (s : ℝ) (N : ℕ) (pg : ℝ) (k : ℕ) :
    zgSpliceWeightReal s N pg k = if k = 0 then 0 else if k ≤ N then zipfWeightReal s k
      else (1 - ∑ j ∈ Finset.Icc 1 N, zipfWeightReal s j) * (1 - pg) ^ (k - N - 1) * pg := (rfl)

/-- `ℝ≥0∞`-valued mass of `ZG(s, N, pg)` at `k`. -/
def zgSpliceWeight (s : ℝ) (N : ℕ) (pg : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (zgSpliceWeightReal s N pg k)

/-- Definitional formula for `zgSpliceWeight`. -/
theorem zgSpliceWeight_def (s : ℝ) (N : ℕ) (pg : ℝ) (k : ℕ) :
    zgSpliceWeight s N pg k = ENNReal.ofReal (zgSpliceWeightReal s N pg k) := (rfl)

/-- The Zeta/Geometric splice distribution `ZG(s, N, pg)` on `ℕ` (for `1 < s`, `1 ≤ N`,
`0 < pg < 1`, and totalized to `0` outside that parameter domain). -/
def zgSpliceMeasure (s : ℝ) (N : ℕ) (pg : ℝ) : Measure ℕ :=
  if 1 < s ∧ 1 ≤ N ∧ 0 < pg ∧ pg < 1 then
    Measure.sum (fun k ↦ zgSpliceWeight s N pg k • Measure.dirac k)
  else 0

/-- In the valid parameter domain, `zgSpliceMeasure s N pg` is its weighted Dirac sum. -/
theorem zgSpliceMeasure_eq_sum_dirac {s : ℝ} {N : ℕ} {pg : ℝ}
    (hs : 1 < s) (hN : 1 ≤ N) (hpg0 : 0 < pg) (hpg1 : pg < 1) :
    zgSpliceMeasure s N pg = Measure.sum (fun k ↦ zgSpliceWeight s N pg k • Measure.dirac k) := by
  simp [zgSpliceMeasure, hs, hN, hpg0, hpg1]

private theorem zgSpliceWeightReal_nonneg {s : ℝ} {N : ℕ} {pg : ℝ}
    (hs : 1 < s) (hpg0 : 0 < pg) (hpg1 : pg < 1) (k : ℕ) : 0 ≤ zgSpliceWeightReal s N pg k := by
  rw [zgSpliceWeightReal_def]
  split_ifs with hk0 hkN
  · exact le_rfl
  · exact zipfWeightReal_nonneg hs k
  · have hlt := sum_Icc_one_zipfWeightReal_lt_one hs N
    exact mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) _)) hpg0.le

private theorem hasSum_zgSpliceWeightReal {s : ℝ} {N : ℕ} {pg : ℝ}
    (hpg0 : 0 < pg) (hpg1 : pg < 1) : HasSum (zgSpliceWeightReal s N pg) 1 := by
  rw [← hasSum_nat_add_iff' (N + 1)]
  have hhead : ∑ k ∈ Finset.range (N + 1), zgSpliceWeightReal s N pg k =
      ∑ j ∈ Finset.Icc 1 N, zipfWeightReal s j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N)]
    simp only [zgSpliceWeightReal_def, ↓reduceIte, zero_add]
    refine Finset.sum_congr (by ext k; simp) fun k hk ↦ ?_
    have hk1 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    have hkN : k ≤ N := by have := (Finset.mem_Ico.mp hk).2; omega
    simp [hk1, hkN]
  rw [hhead]
  let T : ℝ := 1 - ∑ j ∈ Finset.Icc 1 N, zipfWeightReal s j
  have hg := (hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1 - pg)
    (by linarith : 1 - pg < 1)).mul_left (T * pg)
  have hval : T * pg * (1 - (1 - pg))⁻¹ = 1 - ∑ j ∈ Finset.Icc 1 N, zipfWeightReal s j := by
    rw [show 1 - (1 - pg) = pg by ring]; dsimp only [T]; field_simp [hpg0.ne']
  rw [hval] at hg
  refine hg.congr_fun fun m ↦ ?_
  rw [zgSpliceWeightReal_def, ite_eq_right (by omega), ite_eq_right (by omega),
    show m + (N + 1) - N - 1 = m by omega]; dsimp only [T]; ring

/-- For `1 < s`, `1 ≤ N`, `0 < pg < 1`, `zgSpliceMeasure s N pg` is a probability measure. -/
theorem isProbabilityMeasure_zgSpliceMeasure {s : ℝ} {N : ℕ} {pg : ℝ}
    (hs : 1 < s) (hN : 1 ≤ N) (hpg0 : 0 < pg) (hpg1 : pg < 1) :
    IsProbabilityMeasure (zgSpliceMeasure s N pg) := by
  rw [zgSpliceMeasure_eq_sum_dirac hs hN hpg0 hpg1]
  exact (hasSum_zgSpliceWeightReal hpg0 hpg1).isProbabilityMeasure_sum_dirac
    (zgSpliceWeightReal_nonneg hs hpg0 hpg1)

/-- Singleton mass of `zgSpliceMeasure s N pg`. -/
@[simp] theorem zgSpliceMeasure_singleton {s : ℝ} {N : ℕ} {pg : ℝ}
    (hs : 1 < s) (hN : 1 ≤ N) (hpg0 : 0 < pg) (hpg1 : pg < 1) (k : ℕ) :
    zgSpliceMeasure s N pg {k} = zgSpliceWeight s N pg k := by
  rw [zgSpliceMeasure_eq_sum_dirac hs hN hpg0 hpg1]; exact Measure.sum_smul_dirac_singleton

/-- Every `zgSpliceMeasure s N pg` assigns zero mass to `0`. -/
@[simp] theorem zgSpliceMeasure_singleton_zero (s : ℝ) (N : ℕ) (pg : ℝ) :
    zgSpliceMeasure s N pg {0} = 0 := by
  by_cases h : 1 < s ∧ 1 ≤ N ∧ 0 < pg ∧ pg < 1
  · simp [zgSpliceMeasure_singleton h.1 h.2.1 h.2.2.1 h.2.2.2,
      zgSpliceWeight_def, zgSpliceWeightReal_def]
  · simp [zgSpliceMeasure, h]

/-- For `1 ≤ k ≤ N`, `zgSpliceMeasure s N pg` coincides with `Zeta(s)` at `{k}`. -/
theorem zgSpliceMeasure_singleton_of_le {s : ℝ} {N : ℕ} {pg : ℝ}
    (hs : 1 < s) (hN : 1 ≤ N) (hpg0 : 0 < pg) (hpg1 : pg < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    zgSpliceMeasure s N pg {k} = ENNReal.ofReal (zipfWeightReal s k) := by
  rw [zgSpliceMeasure_singleton hs hN hpg0 hpg1, zgSpliceWeight_def, zgSpliceWeightReal_def,
    ite_eq_right (by omega), ite_eq_left hkN]

/-- For `N < k`, `zgSpliceMeasure s N pg` has shifted geometric mass at `{k}`. -/
theorem zgSpliceMeasure_singleton_of_gt {s : ℝ} {N : ℕ} {pg : ℝ}
    (hs : 1 < s) (hN : 1 ≤ N) (hpg0 : 0 < pg) (hpg1 : pg < 1) {k : ℕ} (hk : N < k) :
    zgSpliceMeasure s N pg {k} = ENNReal.ofReal
      ((1 - ∑ j ∈ Finset.Icc 1 N, zipfWeightReal s j) * (1 - pg) ^ (k - N - 1) * pg) := by
  rw [zgSpliceMeasure_singleton hs hN hpg0 hpg1, zgSpliceWeight_def, zgSpliceWeightReal_def,
    ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Real singleton mass of `zgSpliceMeasure s N pg`. -/
@[simp] theorem zgSpliceMeasure_real_singleton {s : ℝ} {N : ℕ} {pg : ℝ}
    (hs : 1 < s) (hN : 1 ≤ N) (hpg0 : 0 < pg) (hpg1 : pg < 1) (k : ℕ) :
    (zgSpliceMeasure s N pg).real {k} = zgSpliceWeightReal s N pg k := by
  rw [measureReal_def, zgSpliceMeasure_singleton hs hN hpg0 hpg1, zgSpliceWeight_def,
    ENNReal.toReal_ofReal (zgSpliceWeightReal_nonneg hs hpg0 hpg1 k)]

/-- For all `1 < s`, `1 ≤ N`, `0 < pg < 1`, and `r : ℝ`,
`zgSpliceMeasure s N pg ≠ zipfMeasure r`. -/
theorem zgSpliceMeasure_ne_zipfMeasure {s : ℝ} {N : ℕ} {pg : ℝ}
    (hs : 1 < s) (hN : 1 ≤ N) (hpg0 : 0 < pg) (hpg1 : pg < 1) (r : ℝ) :
    zgSpliceMeasure s N pg ≠ zipfMeasure r := by
  intro heq
  have _ : IsProbabilityMeasure (zgSpliceMeasure s N pg) :=
    isProbabilityMeasure_zgSpliceMeasure hs hN hpg0 hpg1
  have hr : 1 < r := one_lt_of_eq_zipfMeasure heq
  have h1 := congrArg (fun μ : Measure ℕ ↦ μ.real {N + 1}) heq
  have h2 := congrArg (fun μ : Measure ℕ ↦ μ.real {N + 2}) heq
  have h3 := congrArg (fun μ : Measure ℕ ↦ μ.real {N + 3}) heq
  have hgeom : (zgSpliceMeasure s N pg).real {N + 1} * (zgSpliceMeasure s N pg).real {N + 3} =
      ((zgSpliceMeasure s N pg).real {N + 2}) ^ 2 := by
    simp only [zgSpliceMeasure_real_singleton hs hN hpg0 hpg1, zgSpliceWeightReal_def]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show N + 1 - N - 1 = 0 by omega, show N + 2 - N - 1 = 1 by omega,
      show N + 3 - N - 1 = 2 by omega]; ring
  rw [h1, h2, h3] at hgeom
  exact not_zipfMeasure_geom_ratio hr (by omega) (by omega) (by omega) (by nlinarith) hgeom

end ZGSpliceAlternative

/-! ### 2. Geometric/Zeta splice `GZ(s, N, p_g)` -/

section GZSpliceAlternative

/-- Real pmf of the Geometric/Zeta splice `GZ(s, N, pg)` with truncated geometric weights on
`{1, ..., N}` and shifted Zeta tail `(1 - pg) ^ N * zipfWeightReal s (k - N)` beyond `N`. -/
def gzSpliceWeightReal (s : ℝ) (N : ℕ) (pg : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if k ≤ N then pg * (1 - pg) ^ (k - 1)
  else (1 - pg) ^ N * zipfWeightReal s (k - N)

/-- Definitional formula for `gzSpliceWeightReal`. -/
theorem gzSpliceWeightReal_def (s : ℝ) (N : ℕ) (pg : ℝ) (k : ℕ) :
    gzSpliceWeightReal s N pg k =
      if k = 0 then 0
      else if k ≤ N then pg * (1 - pg) ^ (k - 1)
      else (1 - pg) ^ N * zipfWeightReal s (k - N) := (rfl)

/-- `ℝ≥0∞`-valued mass of `GZ(s, N, pg)` at `k`. -/
def gzSpliceWeight (s : ℝ) (N : ℕ) (pg : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (gzSpliceWeightReal s N pg k)

/-- Definitional formula for `gzSpliceWeight`. -/
theorem gzSpliceWeight_def (s : ℝ) (N : ℕ) (pg : ℝ) (k : ℕ) :
    gzSpliceWeight s N pg k = ENNReal.ofReal (gzSpliceWeightReal s N pg k) := (rfl)

/-- The Geometric/Zeta splice distribution `GZ(s, N, pg)` on `ℕ` (for `1 < s`, `1 ≤ N`,
`0 < pg < 1`, and totalized to `0` outside that parameter domain). -/
def gzSpliceMeasure (s : ℝ) (N : ℕ) (pg : ℝ) : Measure ℕ :=
  if 1 < s ∧ 1 ≤ N ∧ 0 < pg ∧ pg < 1 then
    Measure.sum (fun k ↦ gzSpliceWeight s N pg k • Measure.dirac k)
  else 0

/-- In the valid parameter domain, `gzSpliceMeasure s N pg` is its weighted Dirac sum. -/
theorem gzSpliceMeasure_eq_sum_dirac {s : ℝ} {N : ℕ} {pg : ℝ}
    (hs : 1 < s) (hN : 1 ≤ N) (hpg0 : 0 < pg) (hpg1 : pg < 1) :
    gzSpliceMeasure s N pg = Measure.sum (fun k ↦ gzSpliceWeight s N pg k • Measure.dirac k) := by
  simp [gzSpliceMeasure, hs, hN, hpg0, hpg1]

private theorem gzSpliceWeightReal_nonneg {s : ℝ} {N : ℕ} {pg : ℝ}
    (hs : 1 < s) (hpg0 : 0 < pg) (hpg1 : pg < 1) (k : ℕ) : 0 ≤ gzSpliceWeightReal s N pg k := by
  rw [gzSpliceWeightReal_def]
  split_ifs with hk0 hkN
  · exact le_rfl
  · exact mul_nonneg hpg0.le (pow_nonneg (by linarith) _)
  · exact mul_nonneg (pow_nonneg (by linarith) N) (zipfWeightReal_nonneg hs (k - N))

private theorem hasSum_gzSpliceWeightReal {s : ℝ} {N : ℕ} {pg : ℝ}
    (hs : 1 < s) (hpg0 : 0 < pg) (hpg1 : pg < 1) : HasSum (gzSpliceWeightReal s N pg) 1 := by
  rw [← hasSum_nat_add_iff' (N + 1)]
  have hhead : ∑ k ∈ Finset.range (N + 1), gzSpliceWeightReal s N pg k = 1 - (1 - pg) ^ N := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N)]
    simp only [gzSpliceWeightReal_def, ↓reduceIte, zero_add]
    rw [Finset.sum_Ico_eq_sum_range, show N + 1 - 1 = N by omega]
    have hcon : ∑ x ∈ Finset.range N,
        (if 1 + x = 0 then (0 : ℝ) else if 1 + x ≤ N then pg * (1 - pg) ^ (1 + x - 1)
          else (1 - pg) ^ N * zipfWeightReal s (1 + x - N)) =
        ∑ x ∈ Finset.range N, pg * (1 - pg) ^ x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxN : 1 + x ≤ N := by have := Finset.mem_range.mp hx; omega
      simp [hxN]
    rw [hcon, ← Finset.mul_sum]
    have hg := geom_sum_mul (1 - pg) N
    rw [show 1 - pg - 1 = -pg by ring,
      show (1 - pg) ^ N - 1 = -(1 - (1 - pg) ^ N) by ring] at hg
    linarith
  rw [hhead, sub_sub_cancel]
  have hzipf : HasSum (fun n ↦ zipfWeightReal s (n + 1)) 1 := by
    have hz := hasSum_zipfWeightReal hs
    rw [← hasSum_nat_add_iff' 1] at hz
    simpa [zipfWeightReal_zero (by linarith : s ≠ 0)] using hz
  have hmul : HasSum (fun n ↦ (1 - pg) ^ N * zipfWeightReal s (n + 1)) ((1 - pg) ^ N) := by
    simpa [mul_one] using hzipf.mul_left ((1 - pg) ^ N)
  refine hmul.congr_fun fun m ↦ ?_
  rw [gzSpliceWeightReal_def, ite_eq_right (by omega), ite_eq_right (by omega),
    show m + (N + 1) - N = m + 1 by omega]

/-- For `1 < s`, `1 ≤ N`, `0 < pg < 1`, `gzSpliceMeasure s N pg` is a probability measure. -/
theorem isProbabilityMeasure_gzSpliceMeasure {s : ℝ} {N : ℕ} {pg : ℝ}
    (hs : 1 < s) (hN : 1 ≤ N) (hpg0 : 0 < pg) (hpg1 : pg < 1) :
    IsProbabilityMeasure (gzSpliceMeasure s N pg) := by
  rw [gzSpliceMeasure_eq_sum_dirac hs hN hpg0 hpg1]
  exact (hasSum_gzSpliceWeightReal hs hpg0 hpg1).isProbabilityMeasure_sum_dirac
    (gzSpliceWeightReal_nonneg hs hpg0 hpg1)

/-- Singleton mass of `gzSpliceMeasure s N pg`. -/
@[simp] theorem gzSpliceMeasure_singleton {s : ℝ} {N : ℕ} {pg : ℝ}
    (hs : 1 < s) (hN : 1 ≤ N) (hpg0 : 0 < pg) (hpg1 : pg < 1) (k : ℕ) :
    gzSpliceMeasure s N pg {k} = gzSpliceWeight s N pg k := by
  rw [gzSpliceMeasure_eq_sum_dirac hs hN hpg0 hpg1]; exact Measure.sum_smul_dirac_singleton

/-- Every `gzSpliceMeasure s N pg` assigns zero mass to `0`. -/
@[simp] theorem gzSpliceMeasure_singleton_zero (s : ℝ) (N : ℕ) (pg : ℝ) :
    gzSpliceMeasure s N pg {0} = 0 := by
  by_cases h : 1 < s ∧ 1 ≤ N ∧ 0 < pg ∧ pg < 1
  · simp [gzSpliceMeasure_singleton h.1 h.2.1 h.2.2.1 h.2.2.2,
      gzSpliceWeight_def, gzSpliceWeightReal_def]
  · simp [gzSpliceMeasure, h]

/-- For `1 ≤ k ≤ N`, `gzSpliceMeasure s N pg` has truncated geometric mass at `{k}`. -/
theorem gzSpliceMeasure_singleton_of_le {s : ℝ} {N : ℕ} {pg : ℝ}
    (hs : 1 < s) (hN : 1 ≤ N) (hpg0 : 0 < pg) (hpg1 : pg < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    gzSpliceMeasure s N pg {k} = ENNReal.ofReal (pg * (1 - pg) ^ (k - 1)) := by
  rw [gzSpliceMeasure_singleton hs hN hpg0 hpg1, gzSpliceWeight_def, gzSpliceWeightReal_def,
    ite_eq_right (by omega), ite_eq_left hkN]

/-- For `N < k`, `gzSpliceMeasure s N pg` has shifted Zeta mass at `{k}`. -/
theorem gzSpliceMeasure_singleton_of_gt {s : ℝ} {N : ℕ} {pg : ℝ}
    (hs : 1 < s) (hN : 1 ≤ N) (hpg0 : 0 < pg) (hpg1 : pg < 1) {k : ℕ} (hk : N < k) :
    gzSpliceMeasure s N pg {k} = ENNReal.ofReal ((1 - pg) ^ N * zipfWeightReal s (k - N)) := by
  rw [gzSpliceMeasure_singleton hs hN hpg0 hpg1, gzSpliceWeight_def, gzSpliceWeightReal_def,
    ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Real singleton mass of `gzSpliceMeasure s N pg`. -/
@[simp] theorem gzSpliceMeasure_real_singleton {s : ℝ} {N : ℕ} {pg : ℝ}
    (hs : 1 < s) (hN : 1 ≤ N) (hpg0 : 0 < pg) (hpg1 : pg < 1) (k : ℕ) :
    (gzSpliceMeasure s N pg).real {k} = gzSpliceWeightReal s N pg k := by
  rw [measureReal_def, gzSpliceMeasure_singleton hs hN hpg0 hpg1, gzSpliceWeight_def,
    ENNReal.toReal_ofReal (gzSpliceWeightReal_nonneg hs hpg0 hpg1 k)]

/-- For all `1 < s`, `1 ≤ N`, `0 < pg < 1`, and `r : ℝ`,
`gzSpliceMeasure s N pg ≠ zipfMeasure r`. -/
theorem gzSpliceMeasure_ne_zipfMeasure {s : ℝ} {N : ℕ} {pg : ℝ}
    (hs : 1 < s) (hN : 1 ≤ N) (hpg0 : 0 < pg) (hpg1 : pg < 1) (r : ℝ) :
    gzSpliceMeasure s N pg ≠ zipfMeasure r := by
  intro heq
  have _ : IsProbabilityMeasure (gzSpliceMeasure s N pg) :=
    isProbabilityMeasure_gzSpliceMeasure hs hN hpg0 hpg1
  have hr : 1 < r := one_lt_of_eq_zipfMeasure heq
  have h1 := congrArg (fun μ : Measure ℕ ↦ μ.real {N + 1}) heq
  have h2 := congrArg (fun μ : Measure ℕ ↦ μ.real {N + 2}) heq
  have h4 := congrArg (fun μ : Measure ℕ ↦ μ.real {N + 4}) heq
  have hgz : (gzSpliceMeasure s N pg).real {N + 1} * (gzSpliceMeasure s N pg).real {N + 4} =
      ((gzSpliceMeasure s N pg).real {N + 2}) ^ 2 := by
    simp only [gzSpliceMeasure_real_singleton hs hN hpg0 hpg1, gzSpliceWeightReal_def]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show N + 1 - N = 1 by omega, show N + 2 - N = 2 by omega, show N + 4 - N = 4 by omega]
    simp only [zipfWeightReal_def, Nat.cast_one, Real.one_rpow, Nat.cast_ofNat]
    have h4eq : (4 : ℝ) ^ (-s) = ((2 : ℝ) ^ (-s)) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul two_pos.le, mul_comm ((2 : ℕ) : ℝ) (-s),
        Real.rpow_mul two_pos.le, Real.rpow_natCast]
    rw [h4eq]; ring
  rw [h1, h2, h4] at hgz
  exact not_zipfMeasure_geom_ratio hr (by omega) (by omega) (by omega) (by nlinarith) hgz

end GZSpliceAlternative

/-! ### 3. Zigzag alternative `Zigzag(s, ε)` -/

section ZigzagAlternative

/-- Real pmf of the zigzag alternative `Zigzag(s, ε)` for `1 < s` and `|ε| < 1`. -/
def zigzagWeightReal (s ε : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) ^ (-s) * (1 + ε * (-1 : ℝ) ^ k) /
    ((riemannZeta (s : ℂ)).re * (1 - ε * (1 - (2 : ℝ) ^ (1 - s))))

/-- Definitional formula for `zigzagWeightReal`. -/
theorem zigzagWeightReal_def (s ε : ℝ) (k : ℕ) :
    zigzagWeightReal s ε k = (k : ℝ) ^ (-s) * (1 + ε * (-1 : ℝ) ^ k) /
      ((riemannZeta (s : ℂ)).re * (1 - ε * (1 - (2 : ℝ) ^ (1 - s)))) := (rfl)

/-- `ℝ≥0∞`-valued mass of `Zigzag(s, ε)` at `k`. -/
def zigzagWeight (s ε : ℝ) (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (zigzagWeightReal s ε k)

/-- Definitional formula for `zigzagWeight`. -/
theorem zigzagWeight_def (s ε : ℝ) (k : ℕ) :
    zigzagWeight s ε k = ENNReal.ofReal (zigzagWeightReal s ε k) := (rfl)

/-- The zigzag alternative `Zigzag(s, ε)` on `ℕ` (for `1 < s`, `|ε| < 1`, and totalized to `0`
outside that parameter domain). -/
def zigzagMeasure (s ε : ℝ) : Measure ℕ :=
  if 1 < s ∧ |ε| < 1 then Measure.sum (fun k ↦ zigzagWeight s ε k • Measure.dirac k) else 0

/-- In the valid parameter domain, `zigzagMeasure s ε` is its weighted Dirac sum. -/
theorem zigzagMeasure_eq_sum_dirac {s ε : ℝ} (hs : 1 < s) (hε : |ε| < 1) :
    zigzagMeasure s ε = Measure.sum (fun k ↦ zigzagWeight s ε k • Measure.dirac k) := by
  simp [zigzagMeasure, hs, hε]

private lemma zigzag_factor_pos {s ε : ℝ} (hs : 1 < s) (hε : |ε| < 1) :
    0 < 1 - ε * (1 - (2 : ℝ) ^ (1 - s)) := by
  have h2pos : 0 < (2 : ℝ) ^ (1 - s) := Real.rpow_pos_of_pos two_pos _
  have h2lt : (2 : ℝ) ^ (1 - s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hfac : |ε * (1 - (2 : ℝ) ^ (1 - s))| < 1 := by
    rw [abs_mul, abs_of_pos (sub_pos.mpr h2lt)]; nlinarith [abs_nonneg ε]
  linarith [(abs_lt.mp hfac).2]

private lemma zigzag_denom_pos {s ε : ℝ} (hs : 1 < s) (hε : |ε| < 1) :
    0 < (riemannZeta (s : ℂ)).re * (1 - ε * (1 - (2 : ℝ) ^ (1 - s))) :=
  mul_pos (riemannZeta_re_pos_of_one_lt hs) (zigzag_factor_pos hs hε)

private theorem zigzagWeightReal_nonneg {s ε : ℝ} (hs : 1 < s) (hε : |ε| < 1) (k : ℕ) :
    0 ≤ zigzagWeightReal s ε k := by
  rw [zigzagWeightReal_def]
  have h1 : 0 ≤ 1 + ε * (-1 : ℝ) ^ k := by
    have habs : |ε * (-1 : ℝ) ^ k| < 1 := by simpa [abs_mul, abs_pow] using hε
    linarith [(abs_lt.mp habs).1]
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) h1)
    (zigzag_denom_pos hs hε).le

/-- Normalization of the real zigzag pmf for `1 < s` and `|ε| < 1`, proved via the alternating
zeta identity `TauCeti.LSeries_neg_one_pow_add_one_eq_mul_riemannZeta`. -/
theorem hasSum_zigzagWeightReal {s ε : ℝ} (hs : 1 < s) (hε : |ε| < 1) :
    HasSum (zigzagWeightReal s ε) 1 := by
  have hsℂ : 1 < (s : ℂ).re := by simpa using hs
  have hLsum : LSeriesSummable (fun n ↦ (-1 : ℂ) ^ (n + 1)) (s : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ by simp) hsℂ
  have hLhas : LSeriesHasSum (fun n ↦ (-1 : ℂ) ^ (n + 1)) (s : ℂ)
      ((1 - (2 : ℂ) ^ (1 - (s : ℂ))) * riemannZeta (s : ℂ)) := by
    rw [← TauCeti.LSeries_neg_one_pow_add_one_eq_mul_riemannZeta hsℂ]; exact hLsum.LSeriesHasSum
  have hrhs : ((1 - (2 : ℂ) ^ (1 - (s : ℂ))) * riemannZeta (s : ℂ)).re =
      (1 - (2 : ℝ) ^ (1 - s)) * (riemannZeta (s : ℂ)).re := by
    have h2 : (2 : ℂ) ^ (1 - (s : ℂ)) = (((2 : ℝ) ^ (1 - s) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow two_pos.le]; simp
    simp [h2, riemannZeta_im_eq_zero_of_one_lt hs]
  have halt : HasSum (fun k : ℕ ↦ (k : ℝ) ^ (-s) * (-1 : ℝ) ^ k)
      (-((1 - (2 : ℝ) ^ (1 - s)) * (riemannZeta (s : ℂ)).re)) := by
    rw [← hrhs]
    refine (Complex.reCLM.hasSum hLhas).neg.congr_fun fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp [Real.zero_rpow (by linarith : -s ≠ 0)]
    · have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hcp : (k : ℂ) ^ (s : ℂ) = (((k : ℝ) ^ s : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow hk0.le, Complex.ofReal_natCast]
      have hneg : ((-1 : ℂ) ^ (k + 1)) = ((((-1 : ℝ) ^ (k + 1)) : ℝ) : ℂ) := by push_cast; rfl
      simp only [Complex.reCLM_apply, LSeries.term_of_ne_zero hk, hneg, hcp]
      rw [← Complex.ofReal_div, Complex.ofReal_re, Real.rpow_neg hk0.le, div_eq_mul_inv,
        pow_succ']; ring
  have hnum := (TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hs).add (halt.mul_left ε)
  have hden := zigzag_denom_pos hs hε
  have hdiv := hnum.div_const ((riemannZeta (s : ℂ)).re * (1 - ε * (1 - (2 : ℝ) ^ (1 - s))))
  have hsum_one : ((riemannZeta (s : ℂ)).re +
      ε * -((1 - (2 : ℝ) ^ (1 - s)) * (riemannZeta (s : ℂ)).re)) /
      ((riemannZeta (s : ℂ)).re * (1 - ε * (1 - (2 : ℝ) ^ (1 - s)))) = 1 := by
    rw [show (riemannZeta (s : ℂ)).re +
        ε * -((1 - (2 : ℝ) ^ (1 - s)) * (riemannZeta (s : ℂ)).re) =
        (riemannZeta (s : ℂ)).re * (1 - ε * (1 - (2 : ℝ) ^ (1 - s))) by ring, div_self hden.ne']
  rw [hsum_one] at hdiv; refine hdiv.congr_fun fun k ↦ ?_; rw [zigzagWeightReal_def]; ring

/-- Normalization of the `ℝ≥0∞`-valued zigzag weights (`HasSum (zigzagWeight s ε) 1`) for `1 < s`
and `|ε| < 1`. -/
theorem hasSum_zigzagWeight {s ε : ℝ} (hs : 1 < s) (hε : |ε| < 1) :
    HasSum (zigzagWeight s ε) 1 :=
  hasSum_ennreal_ofReal_one (zigzagWeightReal_nonneg hs hε) (hasSum_zigzagWeightReal hs hε)

/-- For `1 < s` and `|ε| < 1`, `zigzagMeasure s ε` is a probability measure. -/
theorem isProbabilityMeasure_zigzagMeasure {s ε : ℝ} (hs : 1 < s) (hε : |ε| < 1) :
    IsProbabilityMeasure (zigzagMeasure s ε) := by
  rw [zigzagMeasure_eq_sum_dirac hs hε]
  exact (hasSum_zigzagWeightReal hs hε).isProbabilityMeasure_sum_dirac
    (zigzagWeightReal_nonneg hs hε)

/-- Singleton mass of `zigzagMeasure s ε` for `1 < s` and `|ε| < 1`. -/
@[simp] theorem zigzagMeasure_singleton {s ε : ℝ} (hs : 1 < s) (hε : |ε| < 1) (k : ℕ) :
    zigzagMeasure s ε {k} = zigzagWeight s ε k := by
  rw [zigzagMeasure_eq_sum_dirac hs hε]; exact Measure.sum_smul_dirac_singleton

/-- Every `zigzagMeasure s ε` assigns zero mass to `0`. -/
@[simp] theorem zigzagMeasure_singleton_zero (s ε : ℝ) : zigzagMeasure s ε {0} = 0 := by
  by_cases h : 1 < s ∧ |ε| < 1
  · simp [zigzagMeasure_singleton h.1 h.2, zigzagWeight_def, zigzagWeightReal_def,
      Real.zero_rpow (by linarith : -s ≠ 0)]
  · simp [zigzagMeasure, h]

/-- Real singleton mass of `zigzagMeasure s ε` for `1 < s` and `|ε| < 1`. -/
@[simp] theorem zigzagMeasure_real_singleton {s ε : ℝ} (hs : 1 < s) (hε : |ε| < 1) (k : ℕ) :
    (zigzagMeasure s ε).real {k} = zigzagWeightReal s ε k := by
  rw [measureReal_def, zigzagMeasure_singleton hs hε, zigzagWeight_def,
    ENNReal.toReal_ofReal (zigzagWeightReal_nonneg hs hε k)]

/-- For `1 < s` and `|ε| < 1`, `zigzagMeasure s ε = zipfMeasure r` if and only if `ε = 0` and
`r = s`. -/
theorem zigzagMeasure_eq_zipfMeasure_iff {s ε : ℝ} (hs : 1 < s) (hε : |ε| < 1) (r : ℝ) :
    zigzagMeasure s ε = zipfMeasure r ↔ ε = 0 ∧ r = s := by
  constructor
  · intro heq
    have _ : IsProbabilityMeasure (zigzagMeasure s ε) :=
      isProbabilityMeasure_zigzagMeasure hs hε
    have hr : 1 < r := one_lt_of_eq_zipfMeasure heq
    have h1 := congrArg (fun μ : Measure ℕ ↦ μ.real {1}) heq
    have h2 := congrArg (fun μ : Measure ℕ ↦ μ.real {2}) heq
    have h3 := congrArg (fun μ : Measure ℕ ↦ μ.real {3}) heq
    have h13 : (3 : ℝ) ^ (-s) * (zigzagMeasure s ε).real {1} = (zigzagMeasure s ε).real {3} := by
      simp only [zigzagMeasure_real_singleton hs hε, zigzagWeightReal_def, Nat.cast_one,
        Real.one_rpow, one_mul, pow_one, Nat.cast_ofNat, show (-1 : ℝ) ^ 3 = -1 by norm_num]; ring
    have hz13 : (3 : ℝ) ^ (-r) * (zipfMeasure r).real {1} = (zipfMeasure r).real {3} := by
      simp only [zipfMeasure_real_singleton hr, zipfWeightReal_def, Nat.cast_one, Real.one_rpow,
        Nat.cast_ofNat]; ring
    have hz1pos : 0 < (zipfMeasure r).real {1} := by
      rw [zipfMeasure_real_singleton hr]; exact (zipfWeightReal_pos_iff hr 1).mpr one_ne_zero
    have hpow : (3 : ℝ) ^ (-s) = (3 : ℝ) ^ (-r) := by
      have hmul : (3 : ℝ) ^ (-s) * (zipfMeasure r).real {1} =
          (3 : ℝ) ^ (-r) * (zipfMeasure r).real {1} :=
        calc (3 : ℝ) ^ (-s) * (zipfMeasure r).real {1}
            = (3 : ℝ) ^ (-s) * (zigzagMeasure s ε).real {1} := by rw [h1]
          _ = (zigzagMeasure s ε).real {3} := h13
          _ = (zipfMeasure r).real {3} := h3
          _ = (3 : ℝ) ^ (-r) * (zipfMeasure r).real {1} := hz13.symm
      exact mul_right_cancel₀ hz1pos.ne' hmul
    have hrs : r = s := by
      have hneg := (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 3)
        (by norm_num : (3 : ℝ) ≠ 1)).mp hpow
      linarith
    subst hrs
    simp only [zigzagMeasure_real_singleton hs hε, zipfMeasure_real_singleton hr,
      zigzagWeightReal_def, zipfWeightReal_def, Nat.cast_one, Real.one_rpow, one_mul, pow_one,
      mul_neg, mul_one, Nat.cast_ofNat, show (-1 : ℝ) ^ 2 = 1 by norm_num] at h1 h2
    have h2pos : (2 : ℝ) ^ (-r) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hfac := (zigzag_factor_pos hs hε).ne'
    have hζ := (riemannZeta_re_pos_of_one_lt hs).ne'
    have hcross : (2 : ℝ) ^ (-r) * ((1 + ε) /
        ((riemannZeta (r : ℂ)).re * (1 - ε * (1 - (2 : ℝ) ^ (1 - r))))) =
        (2 : ℝ) ^ (-r) * ((1 - ε) /
        ((riemannZeta (r : ℂ)).re * (1 - ε * (1 - (2 : ℝ) ^ (1 - r))))) := by
      calc (2 : ℝ) ^ (-r) * ((1 + ε) /
            ((riemannZeta (r : ℂ)).re * (1 - ε * (1 - (2 : ℝ) ^ (1 - r)))))
          = (2 : ℝ) ^ (-r) * (1 + ε) /
            ((riemannZeta (r : ℂ)).re * (1 - ε * (1 - (2 : ℝ) ^ (1 - r)))) := by ring
        _ = (2 : ℝ) ^ (-r) / (riemannZeta (r : ℂ)).re := h2
        _ = (2 : ℝ) ^ (-r) * (1 / (riemannZeta (r : ℂ)).re) := by ring
        _ = (2 : ℝ) ^ (-r) * ((1 - ε) /
            ((riemannZeta (r : ℂ)).re * (1 - ε * (1 - (2 : ℝ) ^ (1 - r))))) := by rw [← h1]; ring
    have heps : 1 + ε = 1 - ε := by
      have h12 := mul_left_cancel₀ h2pos hcross; field_simp [hζ, hfac] at h12; exact h12
    exact ⟨by linarith, rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine Measure.ext_of_singleton fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk; rw [zipfMeasure_singleton_zero, zigzagMeasure_singleton_zero]
    · rw [zigzagMeasure_singleton hs hε, zipfMeasure_singleton hs, zigzagWeight_def,
        zipfWeight_def, zigzagWeightReal_def, zipfWeightReal_def]; simp

end ZigzagAlternative

end Papers.arxiv_2512_24128
