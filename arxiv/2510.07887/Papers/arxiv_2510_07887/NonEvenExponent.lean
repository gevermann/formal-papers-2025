module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Gérard Fantolini,
   El-Hassan Youssfi, "On the Commutativity of the Berezin Transform", arXiv:2510.07887,
   https://arxiv.org/abs/2510.07887, DOI: https://doi.org/10.1007/s00013-026-02222-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07887.BerezinTransform

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Moment Matching and Non-Even Exponent Non-Commutativity

Formalizes the asymptotic analysis of the scaled Berezin moment series as `t → 0+` and the
non-even exponent obstruction to commutativity from Section 2 of Alexander Borichev, Gérard
Fantolini, and El-Hassan Youssfi, *On the Commutativity of the Berezin Transform*
(`arXiv:2510.07887`), under standard Lean axioms:
1. **Moment matching below `m / 2`**: proves by strong induction on `n < m / 2` that commutativity
   of `B_{α,m}` and `B_{β,m}` on radial exponential test functions at `0` forces
   `berezinMomentIntegral m α β n = berezinMomentIntegral m β α n`.
2. **Non-even exponent non-commutativity**: proves that if `m > 0` is not an even positive integer
   and `α ≠ β`, then `B_{α,m}` and `B_{β,m}` do not commute at `0` on radial exponential test
   functions `radialExpLp m δ`.

## Main declarations
- `Papers.arxiv_2510_07887.berezinMomentIntegral_eq_of_comm_zero`
- `Papers.arxiv_2510_07887.not_comm_zero_of_not_even`

## Source correspondence
From `BFY6.tex`:
- Section 2, lines 306–338:
  `berezinMomentIntegral_eq_of_comm_zero`.
- Section 2, lines 340–360:
  `not_comm_zero_of_not_even`.

## Formalization Notes
None.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology
open scoped Real

namespace Papers.arxiv_2510_07887

/-! ### 1. Elementary Real Power Bounds and Right-Hand Limits at `0` -/

private lemma abs_one_add_mul_rpow_neg_sub_one_le {a u q : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hq : 0 ≤ q) : |(1 + a * u) ^ (-q) - 1| ≤ q * a * u := by
  let f : ℝ → ℝ := fun x ↦ (1 + a * x) ^ (-q)
  let f' : ℝ → ℝ := fun x ↦ -q * (1 + a * x) ^ (-q - 1) * a
  have hpos : ∀ x ∈ Icc (0 : ℝ) u, 0 < 1 + a * x := fun x hx ↦ by
    have : 0 ≤ a * x := mul_nonneg ha hx.1
    linarith
  have hderiv : ∀ x ∈ Icc (0 : ℝ) u, HasDerivWithinAt f (f' x) (Icc (0 : ℝ) u) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + a * y) a x := by
      convert! (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id' x).const_mul a) using 1
      ring
    convert! (h1.rpow_const (Or.inl (hpos x hx).ne')).hasDerivWithinAt using 1
    dsimp only [f']
    ring
  have hbound : ∀ x ∈ Ico (0 : ℝ) u, ‖f' x‖ ≤ q * a := fun x hx ↦ by
    have hx_mem : x ∈ Icc (0 : ℝ) u := Ico_subset_Icc_self hx
    have h1_le : 1 ≤ 1 + a * x := by
      have : 0 ≤ a * x := mul_nonneg ha hx.1
      linarith
    have hrpow_le : (1 + a * x) ^ (-q - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1_le (by linarith)
    have hrpow_nn : 0 ≤ (1 + a * x) ^ (-q - 1) :=
      Real.rpow_nonneg (hpos x hx_mem).le _
    have hnorm : ‖f' x‖ = q * a * (1 + a * x) ^ (-q - 1) := by
      dsimp only [f']
      rw [Real.norm_eq_abs, show -q * (1 + a * x) ^ (-q - 1) * a =
          -(q * a * (1 + a * x) ^ (-q - 1)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (mul_nonneg hq ha) hrpow_nn)]
    rw [hnorm]
    exact (mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hq ha)).trans_eq (mul_one _)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound u (right_mem_Icc.2 hu)
  have hf0 : f 0 = 1 := by
    dsimp only [f]
    rw [mul_zero, add_zero, Real.one_rpow]
  simpa only [f, hf0, Real.norm_eq_abs, sub_zero] using hmvt

private lemma abs_one_add_mul_rpow_neg_sub_le {a b u q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hq : 0 ≤ q) :
    |(1 + a * u) ^ (-q) - (1 + b * u) ^ (-q)| ≤ q * (a + b) * u := by
  calc
    |(1 + a * u) ^ (-q) - (1 + b * u) ^ (-q)|
        = |((1 + a * u) ^ (-q) - 1) - ((1 + b * u) ^ (-q) - 1)| := by ring_nf
    _ ≤ |(1 + a * u) ^ (-q) - 1| + |(1 + b * u) ^ (-q) - 1| := abs_sub _ _
    _ ≤ q * a * u + q * b * u := add_le_add
          (abs_one_add_mul_rpow_neg_sub_one_le ha hu hq)
          (abs_one_add_mul_rpow_neg_sub_one_le hb hu hq)
    _ = q * (a + b) * u := by ring

private lemma tendsto_rpow_pos_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ t ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous fun t : ℝ ↦ t ^ p :=
    continuous_id.rpow_const fun _ ↦ Or.inr hp.le
  have htend : Tendsto (fun t : ℝ ↦ t ^ p) (𝓝 0) (𝓝 ((0 : ℝ) ^ p)) :=
    hcont.continuousAt.tendsto
  rw [Real.zero_rpow hp.ne'] at htend
  exact htend.mono_left nhdsWithin_le_nhds

private lemma tendsto_rpow_nhdsGT_zero_nhdsGT {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ t ^ p) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_rpow_pos_nhdsGT_zero hp,
      eventually_nhdsWithin_of_forall fun _ ht ↦ Real.rpow_pos_of_pos ht p⟩

private lemma tendsto_one_add_mul_rpow_neg_nhdsGT_zero {a p q : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ (1 + a * t ^ p) ^ (-q)) (𝓝[>] 0) (𝓝 1) := by
  have hbase : Tendsto (fun t : ℝ ↦ 1 + a * t ^ p) (𝓝[>] 0) (𝓝 (1 + a * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_rpow_pos_nhdsGT_zero hp))
  rw [mul_zero, add_zero] at hbase
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (-q)) 1 :=
    Real.continuousAt_rpow_const 1 (-q) (Or.inl one_ne_zero)
  simpa only [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp hbase

private lemma tendsto_one_add_mul_rpow_neg_sub_div_nhdsGT_zero {a b p q : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ ((1 + a * t ^ p) ^ (-q) - (1 + b * t ^ p) ^ (-q)) / t ^ p)
      (𝓝[>] 0) (𝓝 (q * (b - a))) := by
  have hslope : ∀ c : ℝ,
      Tendsto (fun u : ℝ ↦ ((1 + c * u) ^ (-q) - 1) / u) (𝓝[>] 0) (𝓝 (-q * c)) := fun c ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + c * u) c 0 := by
      convert! (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).const_mul c) using 1
      ring
    have hpow : HasDerivAt (fun u : ℝ ↦ (1 + c * u) ^ (-q)) (-q * c) 0 := by
      have hd := hlin.rpow_const (p := -q) (Or.inl (by norm_num : (1 + c * (0 : ℝ)) ≠ 0))
      convert! hd using 1
      rw [mul_zero, add_zero, Real.one_rpow, mul_one, mul_comm]
    have hts := hpow.tendsto_slope_zero_right
    simpa only [zero_add, mul_zero, add_zero, Real.one_rpow, smul_eq_mul, inv_mul_eq_div]
      using hts
  have hdiff : Tendsto (fun u : ℝ ↦ ((1 + a * u) ^ (-q) - (1 + b * u) ^ (-q)) / u)
      (𝓝[>] 0) (𝓝 (q * (b - a))) := by
    have hsub := (hslope a).sub (hslope b)
    have heq : (fun u : ℝ ↦ ((1 + a * u) ^ (-q) - 1) / u - ((1 + b * u) ^ (-q) - 1) / u) =
        fun u : ℝ ↦ ((1 + a * u) ^ (-q) - (1 + b * u) ^ (-q)) / u := by
      funext u
      ring
    rw [heq, show -q * a - -q * b = q * (b - a) by ring] at hsub
    exact hsub
  exact hdiff.comp (tendsto_rpow_nhdsGT_zero_nhdsGT hp)

/-! ### 2. Scaled Moment Series, Tail Bounds, and Termwise Limits -/

private def scaledMomentTerm (m α β t : ℝ) (k : ℕ) : ℝ :=
  t ^ k / (1 + α * t ^ (m / 2)) ^ ((2 * (k : ℝ) + 2) / m) * berezinMomentIntegral m α β k

private lemma scaledMomentTerm_eq_mul_rpow_neg {m α β t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t)
    (k : ℕ) :
    scaledMomentTerm m α β t k =
      t ^ k * (1 + α * t ^ (m / 2)) ^ (-((2 * (k : ℝ) + 2) / m)) *
        berezinMomentIntegral m α β k := by
  have hpow : 0 ≤ t ^ (m / 2) := Real.rpow_nonneg ht _
  have hbase : 0 < 1 + α * t ^ (m / 2) := by positivity
  rw [scaledMomentTerm, div_eq_mul_one_div, one_div, ← Real.rpow_neg hbase.le]

private lemma scaledMomentTerm_nonneg {m α β t : ℝ} (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β)
    (ht : 0 ≤ t) (k : ℕ) : 0 ≤ scaledMomentTerm m α β t k := by
  rw [scaledMomentTerm_eq_mul_rpow_neg hα.le ht k]
  have hpow : 0 ≤ t ^ (m / 2) := Real.rpow_nonneg ht _
  have hbase : 0 < 1 + α * t ^ (m / 2) := by positivity
  exact mul_nonneg (mul_nonneg (pow_nonneg ht k) (Real.rpow_nonneg hbase.le _))
    (berezinMomentIntegral_pos hm hα hβ k).le

private lemma scaledMomentTerm_le {m α β t : ℝ} (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β)
    (ht : 0 ≤ t) (k : ℕ) :
    scaledMomentTerm m α β t k ≤ t ^ k * berezinMomentIntegral m α β k := by
  have hpow : 0 ≤ t ^ (m / 2) := Real.rpow_nonneg ht _
  have h1 : 1 ≤ 1 + α * t ^ (m / 2) := by
    have : 0 ≤ α * t ^ (m / 2) := mul_nonneg hα.le hpow
    linarith
  have hq : 0 ≤ (2 * (k : ℝ) + 2) / m := by positivity
  have hden : 1 ≤ (1 + α * t ^ (m / 2)) ^ ((2 * (k : ℝ) + 2) / m) :=
    Real.one_le_rpow h1 hq
  rw [scaledMomentTerm]
  exact mul_le_mul_of_nonneg_right (div_le_self (pow_nonneg ht k) hden)
    (berezinMomentIntegral_pos hm hα hβ k).le

private lemma summable_scaledMomentTerm {m α β t : ℝ} (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β)
    (ht : 0 < t) : Summable (scaledMomentTerm m α β t) :=
  summable_berezinMomentIntegral_scaled hm hα hβ ht

private lemma tsum_scaledMomentTerm_eq_of_comm_zero {m α β : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hβ : 0 < β) (hcomm : ∀ δ : ℝ, 0 < δ →
      berezinTransformFun β m (berezinTransform α m (radialExpLp m δ)) 0 =
        berezinTransformFun α m (berezinTransform β m (radialExpLp m δ)) 0)
    {t : ℝ} (ht : 0 < t) :
    (∑' k : ℕ, scaledMomentTerm m α β t k) = ∑' k : ℕ, scaledMomentTerm m β α t k :=
  tsum_berezinMomentIntegral_scaled_eq hm hα hβ hcomm ht

private lemma eventually_tsum_scaledMomentTerm_tail_le {m α β : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hβ : 0 < β) (K : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ (∑' j : ℕ, scaledMomentTerm m α β t (j + K)) ∧
        (∑' j : ℕ, scaledMomentTerm m α β t (j + K)) ≤ M * t ^ K := by
  obtain ⟨C, hC_pos, hC⟩ := exists_berezinMomentIntegral_le hm hα hβ
  let r : ℝ := α ^ (2 / m)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hα _
  have ht0_pos : 0 < (2 * r)⁻¹ := by positivity
  refine ⟨2 * C * r ^ K, by positivity, ?_⟩
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < (2 * r)⁻¹ :=
    nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht0_pos)
  filter_upwards [self_mem_nhdsWithin, hlt] with t ht_pos ht_lt
  have htr_nn : 0 ≤ t * r := mul_nonneg ht_pos.le hr_pos.le
  have htr_le : t * r ≤ 1 / 2 := by
    calc
      t * r ≤ (2 * r)⁻¹ * r := mul_le_mul_of_nonneg_right ht_lt.le hr_pos.le
      _ = 1 / 2 := by field_simp [hr_pos.ne']
  have hterm_le : ∀ j : ℕ,
      scaledMomentTerm m α β t (j + K) ≤ (C * r ^ K * t ^ K) * ((1 : ℝ) / 2) ^ j := fun j ↦ by
    have hr_pow : α ^ (2 * ((j + K : ℕ) : ℝ) / m) = r ^ (j + K) := by
      dsimp only [r]
      rw [show 2 * ((j + K : ℕ) : ℝ) / m = (2 / m) * ((j + K : ℕ) : ℝ) by ring,
        Real.rpow_mul hα.le, Real.rpow_natCast]
    have hcoeff_nn : 0 ≤ C * r ^ K * t ^ K :=
      mul_nonneg (mul_nonneg hC_pos.le (pow_nonneg hr_pos.le K)) (pow_nonneg ht_pos.le K)
    calc
      scaledMomentTerm m α β t (j + K)
          ≤ t ^ (j + K) * berezinMomentIntegral m α β (j + K) :=
            scaledMomentTerm_le hm hα hβ ht_pos.le (j + K)
      _ ≤ t ^ (j + K) * (C * α ^ (2 * ((j + K : ℕ) : ℝ) / m)) :=
            mul_le_mul_of_nonneg_left (hC (j + K)) (pow_nonneg ht_pos.le _)
      _ = (C * r ^ K * t ^ K) * (t * r) ^ j := by
            rw [hr_pow, pow_add, pow_add, mul_pow]
            ring
      _ ≤ (C * r ^ K * t ^ K) * ((1 : ℝ) / 2) ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htr_nn htr_le j) hcoeff_nn
  have hsum_tail : Summable fun j : ℕ ↦ scaledMomentTerm m α β t (j + K) :=
    (summable_scaledMomentTerm hm hα hβ ht_pos).comp_injective (add_left_injective K)
  have hsum_dom : Summable fun j : ℕ ↦ (C * r ^ K * t ^ K) * ((1 : ℝ) / 2) ^ j :=
    summable_geometric_two.mul_left _
  refine ⟨tsum_nonneg fun j ↦ scaledMomentTerm_nonneg hm hα hβ ht_pos.le (j + K), ?_⟩
  calc
    (∑' j : ℕ, scaledMomentTerm m α β t (j + K))
        ≤ ∑' j : ℕ, (C * r ^ K * t ^ K) * ((1 : ℝ) / 2) ^ j :=
          hsum_tail.tsum_le_tsum hterm_le hsum_dom
    _ = (C * r ^ K * t ^ K) * ∑' j : ℕ, ((1 : ℝ) / 2) ^ j := tsum_mul_left
    _ = (2 * C * r ^ K) * t ^ K := by
          rw [tsum_geometric_two]
          ring

private lemma tendsto_tsum_scaledMomentTerm_tail_div_rpow_nhdsGT_zero {m α β r : ℝ} (hm : 0 < m)
    (hα : 0 < α) (hβ : 0 < β) {K : ℕ} (hrK : r < (K : ℝ)) :
    Tendsto (fun t : ℝ ↦ (∑' j : ℕ, scaledMomentTerm m α β t (j + K)) / t ^ r)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, _, htail⟩ := eventually_tsum_scaledMomentTerm_tail_le hm hα hβ K
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ (∑' j : ℕ, scaledMomentTerm m α β t (j + K)) / t ^ r ∧
        (∑' j : ℕ, scaledMomentTerm m α β t (j + K)) / t ^ r ≤ M * t ^ ((K : ℝ) - r) := by
    filter_upwards [self_mem_nhdsWithin, htail] with t ht_pos hM_t
    have htr_pos : 0 < t ^ r := Real.rpow_pos_of_pos ht_pos r
    refine ⟨div_nonneg hM_t.1 htr_pos.le, ?_⟩
    calc
      (∑' j : ℕ, scaledMomentTerm m α β t (j + K)) / t ^ r
          ≤ (M * t ^ K) / t ^ r := div_le_div_of_nonneg_right hM_t.2 htr_pos.le
      _ = M * (t ^ (K : ℝ) / t ^ r) := by rw [Real.rpow_natCast, mul_div_assoc]
      _ = M * t ^ ((K : ℝ) - r) := by rw [← Real.rpow_sub ht_pos]
  have hupper : Tendsto (fun t : ℝ ↦ M * t ^ ((K : ℝ) - r)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_rpow_pos_nhdsGT_zero (sub_pos.mpr hrK))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)

private lemma tendsto_scaledMomentTerm_sub_div_pow_of_lt {m α β : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hβ : 0 < β) {n : ℕ} (hn : (n : ℝ) < m / 2) (k : ℕ)
    (hU : berezinMomentIntegral m α β k = berezinMomentIntegral m β α k) :
    Tendsto (fun t : ℝ ↦ (scaledMomentTerm m α β t k - scaledMomentTerm m β α t k) / t ^ n)
      (𝓝[>] 0) (𝓝 0) := by
  let q : ℝ := (2 * (k : ℝ) + 2) / m
  have hq : 0 ≤ q := by positivity
  let U : ℝ := berezinMomentIntegral m α β k
  have hU_nn : 0 ≤ U := (berezinMomentIntegral_pos hm hα hβ k).le
  let C : ℝ := q * (α + β) * U
  have hexp : 0 < m / 2 + (k : ℝ) - (n : ℝ) := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖(scaledMomentTerm m α β t k - scaledMomentTerm m β α t k) / t ^ n‖ ≤
        C * t ^ (m / 2 + (k : ℝ) - (n : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht_pos
    have hu_nn : 0 ≤ t ^ (m / 2) := Real.rpow_nonneg ht_pos.le _
    have htn_pos : 0 < t ^ n := pow_pos ht_pos n
    have hdiv_nn : 0 ≤ t ^ k / t ^ n := div_nonneg (pow_nonneg ht_pos.le _) htn_pos.le
    rw [scaledMomentTerm_eq_mul_rpow_neg hα.le ht_pos.le k,
      scaledMomentTerm_eq_mul_rpow_neg hβ.le ht_pos.le k, ← hU]
    have hrew : (t ^ k * (1 + α * t ^ (m / 2)) ^ (-q) * U -
          t ^ k * (1 + β * t ^ (m / 2)) ^ (-q) * U) / t ^ n =
        (t ^ k / t ^ n) * ((1 + α * t ^ (m / 2)) ^ (-q) - (1 + β * t ^ (m / 2)) ^ (-q)) * U := by
      ring
    rw [hrew, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hdiv_nn, abs_of_nonneg hU_nn]
    have habs := abs_one_add_mul_rpow_neg_sub_le hα.le hβ.le hu_nn hq
    have hrpow_id : (t ^ k / t ^ n) * (q * (α + β) * t ^ (m / 2)) * U =
        C * t ^ (m / 2 + (k : ℝ) - (n : ℝ)) := by
      have hdiv : (t ^ k / t ^ n) * t ^ (m / 2) = t ^ (m / 2 + (k : ℝ) - (n : ℝ)) := by
        rw [← Real.rpow_natCast t k, ← Real.rpow_natCast t n, ← Real.rpow_sub ht_pos,
          ← Real.rpow_add ht_pos]
        congr 1
        ring
      dsimp only [C]
      calc
        (t ^ k / t ^ n) * (q * (α + β) * t ^ (m / 2)) * U
            = q * (α + β) * U * ((t ^ k / t ^ n) * t ^ (m / 2)) := by ring
        _ = q * (α + β) * U * t ^ (m / 2 + (k : ℝ) - (n : ℝ)) := by rw [hdiv]
    calc
      (t ^ k / t ^ n) * |(1 + α * t ^ (m / 2)) ^ (-q) - (1 + β * t ^ (m / 2)) ^ (-q)| * U
          ≤ (t ^ k / t ^ n) * (q * (α + β) * t ^ (m / 2)) * U :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hdiv_nn) hU_nn
      _ = C * t ^ (m / 2 + (k : ℝ) - (n : ℝ)) := hrpow_id
  have hupper : Tendsto (fun t : ℝ ↦ C * t ^ (m / 2 + (k : ℝ) - (n : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_pos_nhdsGT_zero hexp)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)

private lemma tendsto_scaledMomentTerm_sub_div_pow_self {m α β : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hβ : 0 < β) (n : ℕ) :
    Tendsto (fun t : ℝ ↦ (scaledMomentTerm m α β t n - scaledMomentTerm m β α t n) / t ^ n)
      (𝓝[>] 0) (𝓝 (berezinMomentIntegral m α β n - berezinMomentIntegral m β α n)) := by
  let q : ℝ := (2 * (n : ℝ) + 2) / m
  have h_lim : Tendsto (fun t : ℝ ↦
      (1 + α * t ^ (m / 2)) ^ (-q) * berezinMomentIntegral m α β n -
        (1 + β * t ^ (m / 2)) ^ (-q) * berezinMomentIntegral m β α n)
      (𝓝[>] 0) (𝓝 (berezinMomentIntegral m α β n - berezinMomentIntegral m β α n)) := by
    have h1 := (tendsto_one_add_mul_rpow_neg_nhdsGT_zero (a := α) (q := q)
      (half_pos hm)).mul_const (berezinMomentIntegral m α β n)
    have h2 := (tendsto_one_add_mul_rpow_neg_nhdsGT_zero (a := β) (q := q)
      (half_pos hm)).mul_const (berezinMomentIntegral m β α n)
    simpa only [one_mul] using h1.sub h2
  refine h_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht_pos
  have htn : t ^ n ≠ 0 := pow_ne_zero n ht_pos.ne'
  rw [scaledMomentTerm_eq_mul_rpow_neg hα.le ht_pos.le n,
    scaledMomentTerm_eq_mul_rpow_neg hβ.le ht_pos.le n]
  dsimp only [q]
  field_simp [htn]

private lemma tendsto_scaledMomentTerm_sub_div_rpow_zero {m α β : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hβ : 0 < β) (hU0 : berezinMomentIntegral m α β 0 = berezinMomentIntegral m β α 0) :
    Tendsto (fun t : ℝ ↦ (scaledMomentTerm m α β t 0 - scaledMomentTerm m β α t 0) / t ^ (m / 2))
      (𝓝[>] 0) (𝓝 ((2 / m) * (β - α) * berezinMomentIntegral m α β 0)) := by
  have hlim := (tendsto_one_add_mul_rpow_neg_sub_div_nhdsGT_zero (a := α) (b := β)
    (p := m / 2) (q := 2 / m) (half_pos hm)).mul_const (berezinMomentIntegral m α β 0)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht_pos
  rw [scaledMomentTerm_eq_mul_rpow_neg hα.le ht_pos.le 0,
    scaledMomentTerm_eq_mul_rpow_neg hβ.le ht_pos.le 0, ← hU0]
  simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add]
  ring

private lemma tendsto_scaledMomentTerm_sub_div_rpow_succ {m α β : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hβ : 0 < β) (k : ℕ)
    (hU : berezinMomentIntegral m α β (k + 1) = berezinMomentIntegral m β α (k + 1)) :
    Tendsto (fun t : ℝ ↦
        (scaledMomentTerm m α β t (k + 1) - scaledMomentTerm m β α t (k + 1)) / t ^ (m / 2))
      (𝓝[>] 0) (𝓝 0) := by
  let q : ℝ := (2 * ((k + 1 : ℕ) : ℝ) + 2) / m
  have hq : 0 ≤ q := by positivity
  let U : ℝ := berezinMomentIntegral m α β (k + 1)
  have hU_nn : 0 ≤ U := (berezinMomentIntegral_pos hm hα hβ (k + 1)).le
  let C : ℝ := q * (α + β) * U
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖(scaledMomentTerm m α β t (k + 1) - scaledMomentTerm m β α t (k + 1)) / t ^ (m / 2)‖ ≤
        C * t ^ (k + 1) := by
    filter_upwards [self_mem_nhdsWithin] with t ht_pos
    have hu_pos : 0 < t ^ (m / 2) := Real.rpow_pos_of_pos ht_pos _
    have hdiv_nn : 0 ≤ t ^ (k + 1) / t ^ (m / 2) := div_nonneg (pow_nonneg ht_pos.le _) hu_pos.le
    rw [scaledMomentTerm_eq_mul_rpow_neg hα.le ht_pos.le (k + 1),
      scaledMomentTerm_eq_mul_rpow_neg hβ.le ht_pos.le (k + 1), ← hU]
    have hrew : (t ^ (k + 1) * (1 + α * t ^ (m / 2)) ^ (-q) * U -
          t ^ (k + 1) * (1 + β * t ^ (m / 2)) ^ (-q) * U) / t ^ (m / 2) =
        (t ^ (k + 1) / t ^ (m / 2)) *
          ((1 + α * t ^ (m / 2)) ^ (-q) - (1 + β * t ^ (m / 2)) ^ (-q)) * U := by
      ring
    rw [hrew, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hdiv_nn, abs_of_nonneg hU_nn]
    have habs := abs_one_add_mul_rpow_neg_sub_le hα.le hβ.le hu_pos.le hq
    calc
      (t ^ (k + 1) / t ^ (m / 2)) *
            |(1 + α * t ^ (m / 2)) ^ (-q) - (1 + β * t ^ (m / 2)) ^ (-q)| * U
          ≤ (t ^ (k + 1) / t ^ (m / 2)) * (q * (α + β) * t ^ (m / 2)) * U :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hdiv_nn) hU_nn
      _ = C * t ^ (k + 1) := by
            dsimp only [C]
            field_simp [hu_pos.ne']
  have hpow0 : Tendsto (fun t : ℝ ↦ C * t ^ (k + 1)) (𝓝[>] 0) (𝓝 0) := by
    have ht0 : Tendsto (fun t : ℝ ↦ C * t ^ (k + 1)) (𝓝 0) (𝓝 (C * (0 : ℝ) ^ (k + 1))) :=
      (continuous_const.mul (continuous_pow (k + 1))).continuousAt.tendsto
    rw [zero_pow (Nat.succ_ne_zero k), mul_zero] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow0
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)

/-! ### 3. Moment Matching Below `m / 2` and Non-Even Exponent Non-Commutativity -/

/-- If `B_{β,m} B_{α,m} (radialExpLp m δ) 0 = B_{α,m} B_{β,m} (radialExpLp m δ) 0` for all
`δ > 0`, then `berezinMomentIntegral m α β n = berezinMomentIntegral m β α n` for all `n : ℕ`
with `(n : ℝ) < m / 2`. -/
theorem berezinMomentIntegral_eq_of_comm_zero {m α β : ℝ} (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β)
    (hcomm : ∀ δ : ℝ, 0 < δ →
      berezinTransformFun β m (berezinTransform α m (radialExpLp m δ)) 0 =
        berezinTransformFun α m (berezinTransform β m (radialExpLp m δ)) 0)
    {n : ℕ} (hn : (n : ℝ) < m / 2) :
    berezinMomentIntegral m α β n = berezinMomentIntegral m β α n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hlt_lim : Tendsto (fun t : ℝ ↦ ∑ k ∈ Finset.range n,
        (scaledMomentTerm m α β t k - scaledMomentTerm m β α t k) / t ^ n) (𝓝[>] 0) (𝓝 0) := by
      have hsum := tendsto_finsetSum (Finset.range n) fun k hk ↦ by
        have hk_lt : k < n := Finset.mem_range.mp hk
        have hk_r : (k : ℝ) < m / 2 := (Nat.cast_lt.mpr hk_lt).trans hn
        exact tendsto_scaledMomentTerm_sub_div_pow_of_lt hm hα hβ hn k (ih k hk_lt hk_r)
      simpa only [Finset.sum_const_zero] using hsum
    have hself_lim := tendsto_scaledMomentTerm_sub_div_pow_self hm hα hβ n
    have htail_α := tendsto_tsum_scaledMomentTerm_tail_div_rpow_nhdsGT_zero hm hα hβ
      (K := n + 1) (r := (n : ℝ)) (by exact_mod_cast Nat.lt_succ_self n)
    have htail_β := tendsto_tsum_scaledMomentTerm_tail_div_rpow_nhdsGT_zero hm hβ hα
      (K := n + 1) (r := (n : ℝ)) (by exact_mod_cast Nat.lt_succ_self n)
    let F : ℝ → ℝ := fun t ↦
      (∑ k ∈ Finset.range n,
        (scaledMomentTerm m α β t k - scaledMomentTerm m β α t k) / t ^ n) +
      (scaledMomentTerm m α β t n - scaledMomentTerm m β α t n) / t ^ n +
      ((∑' j : ℕ, scaledMomentTerm m α β t (j + (n + 1))) / t ^ (n : ℝ) -
        (∑' j : ℕ, scaledMomentTerm m β α t (j + (n + 1))) / t ^ (n : ℝ))
    have htotal : Tendsto F (𝓝[>] 0)
        (𝓝 (berezinMomentIntegral m α β n - berezinMomentIntegral m β α n)) := by
      simpa only [F, zero_add, sub_self, add_zero] using
        (hlt_lim.add hself_lim).add (htail_α.sub htail_β)
    have hzero : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t = 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht_pos
      have htsum_eq := tsum_scaledMomentTerm_eq_of_comm_zero hm hα hβ hcomm ht_pos
      have hsα := (summable_scaledMomentTerm hm hα hβ ht_pos).sum_add_tsum_nat_add (n + 1)
      have hsβ := (summable_scaledMomentTerm hm hβ hα ht_pos).sum_add_tsum_nat_add (n + 1)
      have hsplit : (∑ k ∈ Finset.range n, scaledMomentTerm m α β t k) +
            scaledMomentTerm m α β t n + ∑' j : ℕ, scaledMomentTerm m α β t (j + (n + 1)) =
          (∑ k ∈ Finset.range n, scaledMomentTerm m β α t k) +
            scaledMomentTerm m β α t n + ∑' j : ℕ, scaledMomentTerm m β α t (j + (n + 1)) := by
        rw [← Finset.sum_range_succ, ← Finset.sum_range_succ, hsα, hsβ, htsum_eq]
      have hnum : (∑ k ∈ Finset.range n, scaledMomentTerm m α β t k) -
            (∑ k ∈ Finset.range n, scaledMomentTerm m β α t k) +
            (scaledMomentTerm m α β t n - scaledMomentTerm m β α t n) +
            ((∑' j : ℕ, scaledMomentTerm m α β t (j + (n + 1))) -
              ∑' j : ℕ, scaledMomentTerm m β α t (j + (n + 1))) = 0 := by
        linarith
      dsimp only [F]
      rw [Real.rpow_natCast, ← Finset.sum_div, Finset.sum_sub_distrib, ← add_div, ← sub_div,
        ← add_div, hnum, zero_div]
    have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)
    exact sub_eq_zero.mp (tendsto_nhds_unique htotal hlim0)

/-- If `m > 0` is not an even integer and `α ≠ β` (`0 < α, β`), then `B_{α,m}` and `B_{β,m}`
fail to commute at `0` on the radial exponential test functions `radialExpLp m δ` (`δ > 0`). -/
theorem not_comm_zero_of_not_even {m α β : ℝ} (hm : 0 < m)
    (hm_ne : ∀ k : ℕ, m ≠ 2 * (k : ℝ)) (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β) :
    ¬ ∀ δ : ℝ, 0 < δ →
      berezinTransformFun β m (berezinTransform α m (radialExpLp m δ)) 0 =
        berezinTransformFun α m (berezinTransform β m (radialExpLp m δ)) 0 := by
  intro hcomm
  let M : ℕ := Nat.floor (m / 2)
  let N : ℕ := M + 1
  have hN_gt : m / 2 < (N : ℝ) := by
    dsimp only [N, M]
    exact_mod_cast Nat.lt_floor_add_one (m / 2)
  have hk_lt : ∀ k : ℕ, k < N → (k : ℝ) < m / 2 := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ m / 2 :=
      ((Nat.cast_le (α := ℝ)).2 (Nat.lt_succ_iff.mp hk)).trans
        (Nat.floor_le (div_nonneg hm.le zero_lt_two.le))
    have hk_ne : (k : ℝ) ≠ m / 2 := fun h ↦ hm_ne k (by linarith)
    exact lt_of_le_of_ne hk_le hk_ne
  have hU : ∀ k : ℕ, k < N → berezinMomentIntegral m α β k = berezinMomentIntegral m β α k :=
    fun k hk ↦ berezinMomentIntegral_eq_of_comm_zero hm hα hβ hcomm (hk_lt k hk)
  have hU0 : berezinMomentIntegral m α β 0 = berezinMomentIntegral m β α 0 :=
    hU 0 (Nat.succ_pos M)
  have h0_lim := tendsto_scaledMomentTerm_sub_div_rpow_zero hm hα hβ hU0
  have hmid_lim : Tendsto (fun t : ℝ ↦ ∑ k ∈ Finset.range M,
      (scaledMomentTerm m α β t (k + 1) - scaledMomentTerm m β α t (k + 1)) / t ^ (m / 2))
      (𝓝[>] 0) (𝓝 0) := by
    have hsum := tendsto_finsetSum (Finset.range M) fun k hk ↦
      tendsto_scaledMomentTerm_sub_div_rpow_succ hm hα hβ k
        (hU (k + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hk)))
    simpa only [Finset.sum_const_zero] using hsum
  have htail_α := tendsto_tsum_scaledMomentTerm_tail_div_rpow_nhdsGT_zero hm hα hβ hN_gt
  have htail_β := tendsto_tsum_scaledMomentTerm_tail_div_rpow_nhdsGT_zero hm hβ hα hN_gt
  let F : ℝ → ℝ := fun t ↦
    (scaledMomentTerm m α β t 0 - scaledMomentTerm m β α t 0) / t ^ (m / 2) +
    (∑ k ∈ Finset.range M,
      (scaledMomentTerm m α β t (k + 1) - scaledMomentTerm m β α t (k + 1)) / t ^ (m / 2)) +
    ((∑' j : ℕ, scaledMomentTerm m α β t (j + N)) / t ^ (m / 2) -
      (∑' j : ℕ, scaledMomentTerm m β α t (j + N)) / t ^ (m / 2))
  have htotal : Tendsto F (𝓝[>] 0) (𝓝 ((2 / m) * (β - α) * berezinMomentIntegral m α β 0)) := by
    simpa only [F, add_zero, sub_self] using (h0_lim.add hmid_lim).add (htail_α.sub htail_β)
  have hzero : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht_pos
    have htsum_eq := tsum_scaledMomentTerm_eq_of_comm_zero hm hα hβ hcomm ht_pos
    have hsα := (summable_scaledMomentTerm hm hα hβ ht_pos).sum_add_tsum_nat_add N
    have hsβ := (summable_scaledMomentTerm hm hβ hα ht_pos).sum_add_tsum_nat_add N
    have hsplit : scaledMomentTerm m α β t 0 +
          (∑ k ∈ Finset.range M, scaledMomentTerm m α β t (k + 1)) +
          ∑' j : ℕ, scaledMomentTerm m α β t (j + N) =
        scaledMomentTerm m β α t 0 +
          (∑ k ∈ Finset.range M, scaledMomentTerm m β α t (k + 1)) +
          ∑' j : ℕ, scaledMomentTerm m β α t (j + N) := by
      have hα_rng : (∑ k ∈ Finset.range N, scaledMomentTerm m α β t k) =
          scaledMomentTerm m α β t 0 +
            ∑ k ∈ Finset.range M, scaledMomentTerm m α β t (k + 1) := by
        dsimp only [N]
        rw [Finset.sum_range_succ', add_comm]
      have hβ_rng : (∑ k ∈ Finset.range N, scaledMomentTerm m β α t k) =
          scaledMomentTerm m β α t 0 +
            ∑ k ∈ Finset.range M, scaledMomentTerm m β α t (k + 1) := by
        dsimp only [N]
        rw [Finset.sum_range_succ', add_comm]
      rw [← hα_rng, ← hβ_rng, hsα, hsβ, htsum_eq]
    have hnum : (scaledMomentTerm m α β t 0 - scaledMomentTerm m β α t 0) +
          ((∑ k ∈ Finset.range M, scaledMomentTerm m α β t (k + 1)) -
            ∑ k ∈ Finset.range M, scaledMomentTerm m β α t (k + 1)) +
          ((∑' j : ℕ, scaledMomentTerm m α β t (j + N)) -
            ∑' j : ℕ, scaledMomentTerm m β α t (j + N)) = 0 := by
      linarith
    dsimp only [F]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← add_div, ← sub_div, ← add_div, hnum,
      zero_div]
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)
  have hprod : (2 / m) * (β - α) * berezinMomentIntegral m α β 0 = 0 :=
    tendsto_nhds_unique htotal hlim0
  have hU0_pos : 0 < berezinMomentIntegral m α β 0 := berezinMomentIntegral_pos hm hα hβ 0
  have h2m_ne : (2 : ℝ) / m ≠ 0 := (div_pos zero_lt_two hm).ne'
  rcases mul_eq_zero.mp hprod with h1 | hU0_zero
  · rcases mul_eq_zero.mp h1 with h2 | hβα
    · exact h2m_ne h2
    · exact hαβ (sub_eq_zero.mp hβα).symm
  · exact hU0_pos.ne' hU0_zero

end Papers.arxiv_2510_07887
