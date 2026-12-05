module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "A Generalisation on Erdős
   Distinct Subset Sums Problem", arXiv:2510.06032, https://arxiv.org/abs/2510.06032. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06032.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Shifted-Lattice Packing and Moment Lower Bounds

This module formalizes unit-cube lattice packing bounds, the layer-cake integral inequality for
shifted integer lattices $\mathbb{Z}^k - c$, and the resulting asymptotic lower bound on
$\mathbb{E}[\|X\|_p^p]$ used across the first-moment, third-moment, and variance arguments:

## Main declarations

* `unitCubeAt`, `volume_unitCubeAt`, `disjoint_unitCubeAt_of_shiftedLattice`: unit half-open
  hypercubes of Lebesgue measure `1` centered at shifted-lattice points.
* `card_shiftedLattice_inter_pNormBall_le`: non-asymptotic unit-cube packing upper bound on the
  number of shifted-lattice points in $B_{k,p}(r)$.
* `sum_rpow_ge_integral_packing`, `shifted_lattice_moment_lower_bound`: explicit and asymptotic
  lower bounds on $\sum_{s \in S} \|s\|_p^p$ for any $2^n$ points in $\mathbb{Z}^k - c$.
* `expectation_pNormVec_rpow_ge`: statistical bridge lower bound on $\mathbb{E}[\|X\|_p^p]$ for
  any $M$-bounded distinct subset sum sequence in $\mathbb{Z}^k$.

## Source correspondence

* `main.tex:138-143` (Lemma `\ref{lem:pnorm}` lower bound): `shifted_lattice_moment_lower_bound`.
* `main.tex:192-195, 231-234`: `expectation_pNormVec_rpow_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_06032

open MeasureTheory Real Filter

/-- Nonnegativity of the `p`-norm on `Fin k → ℝ` for `0 < p`. -/
theorem pNorm_nonneg {k : ℕ} {p : ℝ} (hp : 0 < p) (x : Fin k → ℝ) :
    0 ≤ ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [norm_pNormSpace_eq hp]
  positivity

/-! ### Unit-Cube Lattice Packing and Layer-Cake Bounds -/

/-- The unit half-open hypercube centered at `s : Fin k → ℝ`. -/
@[expose]
noncomputable def unitCubeAt {k : ℕ} (s : Fin k → ℝ) : Set (Fin k → ℝ) :=
  Set.pi Set.univ fun j ↦ Set.Ico (s j - 1 / 2) (s j + 1 / 2)

theorem mem_unitCubeAt_iff {k : ℕ} {s x : Fin k → ℝ} :
    x ∈ unitCubeAt s ↔ ∀ j, s j - 1 / 2 ≤ x j ∧ x j < s j + 1 / 2 := by
  simp [unitCubeAt, Set.mem_pi, Set.mem_Ico]

/-- Measurability of the unit hypercube `unitCubeAt s`. -/
theorem measurableSet_unitCubeAt {k : ℕ} (s : Fin k → ℝ) : MeasurableSet (unitCubeAt s) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- The Lebesgue volume of `unitCubeAt s` is `1`. -/
theorem volume_unitCubeAt {k : ℕ} (s : Fin k → ℝ) : volume (unitCubeAt s) = 1 := by
  rw [unitCubeAt, Real.volume_pi_Ico]
  have h1 : ∀ j : Fin k, (s j + 1 / 2) - (s j - 1 / 2) = 1 := fun j ↦ by ring
  simp_rw [h1]
  simp

/-- Any two distinct points in a common shifted lattice `ℤ^k - c` have disjoint unit cubes. -/
theorem disjoint_unitCubeAt_of_shiftedLattice {k : ℕ} {c s₁ s₂ : Fin k → ℝ}
    {z₁ z₂ : Fin k → ℤ} (hs₁ : ∀ j, s₁ j = (z₁ j : ℝ) - c j)
    (hs₂ : ∀ j, s₂ j = (z₂ j : ℝ) - c j) (hne : s₁ ≠ s₂) :
    Disjoint (unitCubeAt s₁) (unitCubeAt s₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [mem_unitCubeAt_iff] at hx1 hx2
  apply hne
  ext j
  have h1 := hx1 j
  have h2 := hx2 j
  have hsdiff : s₁ j - s₂ j = (z₁ j : ℝ) - (z₂ j : ℝ) := by rw [hs₁ j, hs₂ j]; ring
  have hdiff : |(z₁ j : ℝ) - (z₂ j : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hsdiff]
  have hzd : z₁ j = z₂ j := by
    by_contra hne_j
    have hge : (1 : ℝ) ≤ |(z₁ j : ℝ) - (z₂ j : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne_j)
    linarith
  rw [hs₁ j, hs₂ j, hzd]

/-- The `p`-norm half-diameter of the unit cube `[-1/2, 1/2]^k`, namely `k^(1/p) / 2`. -/
@[expose]
noncomputable def cubeRadius (k : ℕ) (p : ℝ) : ℝ :=
  (k : ℝ) ^ (1 / p) / 2

theorem cubeRadius_def (k : ℕ) (p : ℝ) :
    cubeRadius k p = (k : ℝ) ^ (1 / p) / 2 :=
  rfl

/-- Nonnegativity of `cubeRadius k p`. -/
theorem cubeRadius_nonneg (k : ℕ) (p : ℝ) : 0 ≤ cubeRadius k p := by
  unfold cubeRadius
  positivity

/-- Positivity of `cubeRadius k p` when `k > 0`. -/
theorem cubeRadius_pos {k : ℕ} (hk : 0 < k) (p : ℝ) : 0 < cubeRadius k p := by
  unfold cubeRadius
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  positivity

/-- Every point `x ∈ unitCubeAt s` has `‖x - s‖_p ≤ cubeRadius k p` for `p > 0`. -/
theorem norm_sub_le_cubeRadius_of_mem_unitCubeAt {k : ℕ} {p : ℝ} (hp : 0 < p)
    {s x : Fin k → ℝ} (hx : x ∈ unitCubeAt s) :
    ‖WithLp.toLp (ENNReal.ofReal p) (x - s)‖ ≤ cubeRadius k p := by
  rw [mem_unitCubeAt_iff] at hx
  rw [norm_pNormSpace_eq hp]
  have hcoord : ∀ j : Fin k, |x j - s j| ^ p ≤ (1 / 2 : ℝ) ^ p := fun j ↦ by
    apply Real.rpow_le_rpow (abs_nonneg _) _ hp.le
    rw [abs_le]
    exact ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩
  have hsum : ∑ j : Fin k, |x j - s j| ^ p ≤ (k : ℝ) * (1 / 2 : ℝ) ^ p := by
    calc ∑ j : Fin k, |x j - s j| ^ p
        ≤ ∑ _ : Fin k, (1 / 2 : ℝ) ^ p := Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (k : ℝ) * (1 / 2 : ℝ) ^ p := by simp
  calc (∑ j : Fin k, |x j - s j| ^ p) ^ (1 / p)
      ≤ ((k : ℝ) * (1 / 2 : ℝ) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (by positivity) hsum (by positivity)
    _ = (k : ℝ) ^ (1 / p) * ((1 / 2 : ℝ) ^ p) ^ (1 / p) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = (k : ℝ) ^ (1 / p) / 2 := by
        rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hp.ne', Real.rpow_one]
        ring

/-- Any unit cube centered inside `pNormBall k p r` (`p ≥ 1`) is contained in
`pNormBall k p (r + cubeRadius k p)`. -/
theorem unitCubeAt_subset_pNormBall {k : ℕ} {p r : ℝ} (hp : 1 ≤ p) {s : Fin k → ℝ}
    (hs : ‖WithLp.toLp (ENNReal.ofReal p) s‖ ≤ r) :
    unitCubeAt s ⊆ pNormBall k p (r + cubeRadius k p) := by
  intro x hx
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    fact_iff.mpr (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp)
  have hp0 : 0 < p := by linarith
  have hsub := norm_sub_le_cubeRadius_of_mem_unitCubeAt hp0 hx
  have htri : ‖WithLp.toLp (ENNReal.ofReal p) x‖ ≤
      ‖WithLp.toLp (ENNReal.ofReal p) s‖ + ‖WithLp.toLp (ENNReal.ofReal p) (x - s)‖ := by
    have hsplit : WithLp.toLp (ENNReal.ofReal p) x =
        WithLp.toLp (ENNReal.ofReal p) s + WithLp.toLp (ENNReal.ofReal p) (x - s) := by
      ext j
      simp
    rw [hsplit]
    exact norm_add_le _ _
  rw [mem_pNormBall_norm_iff]
  linarith

/-- Non-asymptotic shifted-lattice packing bound: any finite set `S ⊂ ℤ^k - c` has at most
`V_{k,p}(r + cubeRadius k p)` points of `p`-norm at most `r`. -/
theorem card_shiftedLattice_inter_pNormBall_le {k : ℕ} (hk : 0 < k) {p r : ℝ} (hp : 1 ≤ p)
    (hr : 0 ≤ r) (c : Fin k → ℝ) (S : Finset (Fin k → ℝ))
    (hS : ∀ s ∈ S, ∃ z : Fin k → ℤ, ∀ j, s j = (z j : ℝ) - c j) :
    ((S.filter (fun s ↦ ‖WithLp.toLp (ENNReal.ofReal p) s‖ ≤ r)).card : ℝ) ≤
      pNormBallVolume k p (r + cubeRadius k p) := by
  classical
  let T := S.filter (fun s ↦ ‖WithLp.toLp (ENNReal.ofReal p) s‖ ≤ r)
  have hdisj : (T : Set (Fin k → ℝ)).PairwiseDisjoint unitCubeAt := by
    intro s₁ hs₁ s₂ hs₂ hne
    rcases hS s₁ (Finset.mem_filter.mp hs₁).1 with ⟨z₁, hz₁⟩
    rcases hS s₂ (Finset.mem_filter.mp hs₂).1 with ⟨z₂, hz₂⟩
    exact disjoint_unitCubeAt_of_shiftedLattice hz₁ hz₂ hne
  have hsub : (⋃ s ∈ T, unitCubeAt s) ⊆ pNormBall k p (r + cubeRadius k p) := by
    refine Set.iUnion₂_subset fun s hs ↦ ?_
    exact unitCubeAt_subset_pNormBall hp (Finset.mem_filter.mp hs).2
  have hvol_union : volume (⋃ s ∈ T, unitCubeAt s) = (T.card : ENNReal) := by
    rw [measure_biUnion_finset hdisj (fun s _ ↦ measurableSet_unitCubeAt s)]
    simp [volume_unitCubeAt]
  have hr_nonneg : 0 ≤ r + cubeRadius k p := add_nonneg hr (cubeRadius_nonneg k p)
  have hvol_le :
      (T.card : ENNReal) ≤ ENNReal.ofReal (pNormBallVolume k p (r + cubeRadius k p)) := by
    rw [← hvol_union, ← volume_pNormBall hk hp hr_nonneg]
    exact measure_mono hsub
  have hp0 : 0 < p := by linarith
  have hnonneg : 0 ≤ pNormBallVolume k p (r + cubeRadius k p) :=
    pNormBallVolume_nonneg hp0 hr_nonneg
  rw [← ENNReal.ofReal_natCast T.card] at hvol_le
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hvol_le

/-- Interval integrability of `t ↦ p * t ^ (p - 1)` on `[a, b]` for `p ≥ 1`. -/
theorem intervalIntegrable_rpow_sub_one {a b p : ℝ} (hp : 1 ≤ p) :
    IntervalIntegrable (fun t : ℝ ↦ p * t ^ (p - 1)) volume a b := by
  have hcont : ContinuousOn (fun t : ℝ ↦ p * t ^ (p - 1)) (Set.uIcc a b) := by
    refine Continuous.continuousOn ?_
    exact continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
  exact hcont.intervalIntegrable

/-- Interval integrability of an indicator on a measurable set over `[a, b]` when `a ≤ b`. -/
theorem intervalIntegrable_indicator_of_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) {s : Set ℝ} (hs : MeasurableSet s) :
    IntervalIntegrable (s.indicator f) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hf ⊢
  exact hf.indicator hs

/-- Exact interval integral of `t ↦ p * t ^ (p - 1)` on `[a, b]` for `p ≥ 1`. -/
theorem intervalIntegral_mul_rpow {a b p : ℝ} (hp : 1 ≤ p) :
    ∫ t in a..b, p * t ^ (p - 1) = b ^ p - a ^ p := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  have hp0 : p ≠ 0 := by linarith
  have hadd : p - 1 + 1 = p := by ring
  rw [hadd]
  field_simp [hp0]

/-- Layer-cake representation of `(min a R) ^ p` as the integral of `p * t ^ (p - 1)` restricted
to `t < a` over `[0, R]` for `a ≥ 0`, `R ≥ 0`, and `p ≥ 1`. -/
theorem intervalIntegral_indicator_Iio_rpow {a R p : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hp : 1 ≤ p) :
    ∫ t in (0 : ℝ)..R, (Set.Iio a).indicator (fun t : ℝ ↦ p * t ^ (p - 1)) t = (min a R) ^ p := by
  let f : ℝ → ℝ := fun t ↦ p * t ^ (p - 1)
  have hm0 : 0 ≤ min a R := le_min ha hR
  have hmR : min a R ≤ R := min_le_right a R
  have hma : min a R ≤ a := min_le_left a R
  have hf_int : IntervalIntegrable f volume 0 R := intervalIntegrable_rpow_sub_one hp
  have hind_int : IntervalIntegrable ((Set.Iic a).indicator f) volume 0 R :=
    intervalIntegrable_indicator_of_intervalIntegrable hR hf_int measurableSet_Iic
  have hind_int1 : IntervalIntegrable ((Set.Iic a).indicator f) volume 0 (min a R) :=
    hind_int.mono_set (by
      rw [Set.uIcc_of_le hm0, Set.uIcc_of_le hR]
      exact Set.Icc_subset_Icc_right hmR)
  have hind_int2 : IntervalIntegrable ((Set.Iic a).indicator f) volume (min a R) R :=
    hind_int.mono_set (by
      rw [Set.uIcc_of_le hmR, Set.uIcc_of_le hR]
      exact Set.Icc_subset_Icc_left hm0)
  have hae_io_ic : (Set.Iio a).indicator f =ᵐ[volume] (Set.Iic a).indicator f := by
    filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬t ≠ a} = 0)] with t ht
    have hta : t ≠ a := ht
    by_cases hlt : t < a
    · simp [hlt, hlt.le]
    · have hnle : ¬t ≤ a := fun h ↦ hlt (lt_of_le_of_ne h hta)
      simp [hlt, hnle]
  have heq_io_ic :
      ∫ t in (0 : ℝ)..R, (Set.Iio a).indicator f t =
        ∫ t in (0 : ℝ)..R, (Set.Iic a).indicator f t :=
    intervalIntegral.integral_congr_ae (hae_io_ic.mono fun t ht _ ↦ ht)
  rw [heq_io_ic, ← intervalIntegral.integral_add_adjacent_intervals hind_int1 hind_int2]
  have h1 : ∫ t in (0 : ℝ)..(min a R), (Set.Iic a).indicator f t = (min a R) ^ p := by
    have hcongr : ∫ t in (0 : ℝ)..(min a R), (Set.Iic a).indicator f t =
        ∫ t in (0 : ℝ)..(min a R), f t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hm0] at ht
      rw [Set.indicator_of_mem (ht.2.trans hma)]
    rw [hcongr, intervalIntegral_mul_rpow hp, Real.zero_rpow (by linarith), sub_zero]
  have h2 : ∫ t in (min a R)..R, (Set.Iic a).indicator f t = 0 := by
    rcases le_or_gt R a with hRa | haR
    · simp [min_eq_right hRa]
    · have hm : min a R = a := min_eq_left haR.le
      rw [hm]
      have hzero : ∫ t in a..R, (Set.Iic a).indicator f t = ∫ _ in a..R, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬t ≠ a} = 0)] with t _ hmem
        rw [Set.uIoc_of_le haR.le] at hmem
        have hnot : t ∉ Set.Iic a := not_le.mpr hmem.1
        rw [Set.indicator_of_notMem hnot]
      rw [hzero, intervalIntegral.integral_zero]
  rw [h1, h2, add_zero]

private lemma intervalIntegrable_shifted_rhs {k : ℕ} {p R δ : ℝ} (hp : 1 ≤ p) :
    IntervalIntegrable
      (fun t : ℝ ↦ p * t ^ (p - 1) * pNormBallVolume k p (t + δ)) volume 0 R := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ p * t ^ (p - 1) * (pNormBallUnitCoeff k p * (t + δ) ^ k)) (Set.uIcc 0 R) := by
    refine Continuous.continuousOn ?_
    exact (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).mul
      (continuous_const.mul ((continuous_id.add continuous_const).pow k))
  exact hcont.intervalIntegrable

/-- Explicit non-asymptotic moment lower bound for any `S ⊂ ℤ^k - c` of cardinality `N > 0`:
setting `R_N = (N / C_{k,p})^(1/k)` and `δ = k^(1/p) / 2`, whenever `δ ≤ R_N` we have
`∑ s ∈ S, ‖s‖_p^p ≥ N * R_N^p * ((1 - δ / R_N)^p - p / (k + p))`. -/
theorem sum_rpow_ge_integral_packing {k : ℕ} (hk : 0 < k) {p : ℝ} (hp : 1 ≤ p)
    (c : Fin k → ℝ) (S : Finset (Fin k → ℝ)) (hS_ne : S.Nonempty)
    (hS : ∀ s ∈ S, ∃ z : Fin k → ℤ, ∀ j, s j = (z j : ℝ) - c j)
    (hδ : cubeRadius k p ≤ ((S.card : ℝ) / pNormBallUnitCoeff k p) ^ (1 / (k : ℝ))) :
    (S.card : ℝ) * (((S.card : ℝ) / pNormBallUnitCoeff k p) ^ (1 / (k : ℝ))) ^ p *
        ((1 - cubeRadius k p /
          ((S.card : ℝ) / pNormBallUnitCoeff k p) ^ (1 / (k : ℝ))) ^ p - p / ((k : ℝ) + p)) ≤
      ∑ s ∈ S, ‖WithLp.toLp (ENNReal.ofReal p) s‖ ^ p := by
  classical
  have hp0 : 0 < p := by linarith
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let C := pNormBallUnitCoeff k p
  have hC : 0 < C := pNormBallUnitCoeff_pos hp0
  let δ := cubeRadius k p
  have hδpos : 0 < δ := cubeRadius_pos hk p
  have hδ0 : 0 ≤ δ := hδpos.le
  let N : ℝ := S.card
  have hN : 0 < N := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
  let R_N : ℝ := (N / C) ^ (1 / (k : ℝ))
  have hR_N : 0 < R_N := Real.rpow_pos_of_pos (div_pos hN hC) _
  let R₁ : ℝ := R_N - δ
  have hR₁ : 0 ≤ R₁ := sub_nonneg.mpr hδ
  let f : ℝ → ℝ := fun t ↦ p * t ^ (p - 1)
  have hmin_le : ∀ s ∈ S, (min ‖WithLp.toLp (ENNReal.ofReal p) s‖ R₁) ^ p ≤
      ‖WithLp.toLp (ENNReal.ofReal p) s‖ ^ p := fun s _ ↦
    Real.rpow_le_rpow (le_min (pNorm_nonneg hp0 s) hR₁) (min_le_left _ _) hp0.le
  have hsum_ge_int :
      ∑ s ∈ S, (min ‖WithLp.toLp (ENNReal.ofReal p) s‖ R₁) ^ p =
        ∫ t in (0 : ℝ)..R₁,
          ∑ s ∈ S, (Set.Iio ‖WithLp.toLp (ENNReal.ofReal p) s‖).indicator f t := by
    have hint_s : ∀ s ∈ S,
        IntervalIntegrable
          ((Set.Iio ‖WithLp.toLp (ENNReal.ofReal p) s‖).indicator f) volume 0 R₁ := by
      intro s _
      exact intervalIntegrable_indicator_of_intervalIntegrable hR₁
        (intervalIntegrable_rpow_sub_one hp) measurableSet_Iio
    rw [intervalIntegral.integral_finsetSum hint_s]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact (intervalIntegral_indicator_Iio_rpow (pNorm_nonneg hp0 s) hR₁ hp).symm
  have hpt_eq : ∀ t : ℝ,
      (∑ s ∈ S, (Set.Iio ‖WithLp.toLp (ENNReal.ofReal p) s‖).indicator f t) =
        f t * (N - ((S.filter (fun s ↦ ‖WithLp.toLp (ENNReal.ofReal p) s‖ ≤ t)).card : ℝ)) := by
    intro t
    have hsplit : (S.filter (fun s ↦ t < ‖WithLp.toLp (ENNReal.ofReal p) s‖)).card +
        (S.filter (fun s ↦ ‖WithLp.toLp (ENNReal.ofReal p) s‖ ≤ t)).card = S.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := S)
        (fun s ↦ ‖WithLp.toLp (ENNReal.ofReal p) s‖ ≤ t)
      rw [Nat.add_comm] at h1
      simpa only [not_le] using h1
    have hcard_real :
        ((S.filter (fun s ↦ t < ‖WithLp.toLp (ENNReal.ofReal p) s‖)).card : ℝ) =
          N - ((S.filter (fun s ↦ ‖WithLp.toLp (ENNReal.ofReal p) s‖ ≤ t)).card : ℝ) := by
      have h1 : ((S.filter (fun s ↦ t < ‖WithLp.toLp (ENNReal.ofReal p) s‖)).card : ℝ) +
          ((S.filter (fun s ↦ ‖WithLp.toLp (ENNReal.ofReal p) s‖ ≤ t)).card : ℝ) =
            (S.card : ℝ) := by
        exact_mod_cast hsplit
      dsimp only [N]
      linarith
    calc ∑ s ∈ S, (Set.Iio ‖WithLp.toLp (ENNReal.ofReal p) s‖).indicator f t
        = ∑ s ∈ S, if t < ‖WithLp.toLp (ENNReal.ofReal p) s‖ then f t else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ rfl
      _ = ∑ _ ∈ S.filter (fun s ↦ t < ‖WithLp.toLp (ENNReal.ofReal p) s‖), f t := by
          rw [Finset.sum_filter]
      _ = ((S.filter (fun s ↦ t < ‖WithLp.toLp (ENNReal.ofReal p) s‖)).card : ℝ) * f t := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = f t * (N - ((S.filter (fun s ↦ ‖WithLp.toLp (ENNReal.ofReal p) s‖ ≤ t)).card : ℝ)) := by
          rw [hcard_real, mul_comm]
  have hlower_fn : ∀ t ∈ Set.Icc (0 : ℝ) R₁,
      f t * (N - pNormBallVolume k p (t + δ)) ≤
        ∑ s ∈ S, (Set.Iio ‖WithLp.toLp (ENNReal.ofReal p) s‖).indicator f t := by
    intro t ht
    rw [hpt_eq t]
    have hft : 0 ≤ f t := by
      dsimp only [f]
      exact mul_nonneg hp0.le (Real.rpow_nonneg ht.1 _)
    have hpack := card_shiftedLattice_inter_pNormBall_le hk hp ht.1 c S hS
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hpack N) hft
  have hint_N : IntervalIntegrable (fun t : ℝ ↦ f t * N) volume 0 R₁ :=
    (intervalIntegrable_rpow_sub_one hp).mul_const N
  have hint_V : IntervalIntegrable (fun t : ℝ ↦ f t * pNormBallVolume k p (t + δ)) volume 0 R₁ :=
    intervalIntegrable_shifted_rhs hp
  have hint_lhs :
      IntervalIntegrable (fun t : ℝ ↦ f t * (N - pNormBallVolume k p (t + δ))) volume 0 R₁ := by
    simpa [mul_sub] using hint_N.sub hint_V
  have hint_rhs :
      IntervalIntegrable
        (fun t : ℝ ↦ ∑ s ∈ S, (Set.Iio ‖WithLp.toLp (ENNReal.ofReal p) s‖).indicator f t)
        volume 0 R₁ := by
    have hsum_fn :
        (fun t : ℝ ↦ ∑ s ∈ S, (Set.Iio ‖WithLp.toLp (ENNReal.ofReal p) s‖).indicator f t) =
          ∑ s ∈ S, (Set.Iio ‖WithLp.toLp (ENNReal.ofReal p) s‖).indicator f := by
      ext t; simp
    rw [hsum_fn]
    refine IntervalIntegrable.sum S fun s _ ↦ ?_
    exact intervalIntegrable_indicator_of_intervalIntegrable hR₁
      (intervalIntegrable_rpow_sub_one hp) measurableSet_Iio
  have hint_ge :
      ∫ t in (0 : ℝ)..R₁, f t * (N - pNormBallVolume k p (t + δ)) ≤
        ∫ t in (0 : ℝ)..R₁,
          ∑ s ∈ S, (Set.Iio ‖WithLp.toLp (ENNReal.ofReal p) s‖).indicator f t :=
    intervalIntegral.integral_mono_on hR₁ hint_lhs hint_rhs hlower_fn
  have hsplit_int :
      ∫ t in (0 : ℝ)..R₁, f t * (N - pNormBallVolume k p (t + δ)) =
        (∫ t in (0 : ℝ)..R₁, f t * N) -
          ∫ t in (0 : ℝ)..R₁, f t * pNormBallVolume k p (t + δ) := by
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub hint_N hint_V
  have hterm1 : ∫ t in (0 : ℝ)..R₁, f t * N = N * R_N ^ p * (1 - δ / R_N) ^ p := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral_mul_rpow hp,
      Real.zero_rpow hp0.ne', sub_zero]
    have hR₁_eq : R₁ = R_N * (1 - δ / R_N) := by
      dsimp only [R₁]
      field_simp [hR_N.ne']
    rw [hR₁_eq, Real.mul_rpow hR_N.le (sub_nonneg.mpr ((div_le_one hR_N).mpr hδ))]
    ring
  have hvol_int_le :
      ∫ t in (0 : ℝ)..R₁, f t * pNormBallVolume k p (t + δ) ≤
        N * R_N ^ p * (p / ((k : ℝ) + p)) := by
    have hrhs_int :
        IntervalIntegrable (fun t : ℝ ↦ C * p * (t + δ) ^ ((k : ℝ) + p - 1)) volume 0 R₁ := by
      have hcont : ContinuousOn (fun t : ℝ ↦ C * p * (t + δ) ^ ((k : ℝ) + p - 1))
          (Set.uIcc 0 R₁) :=
        (continuous_const.mul ((continuous_id.add continuous_const).rpow_const
          fun _ ↦ Or.inr (by linarith))).continuousOn
      exact hcont.intervalIntegrable
    have hmono :
        ∫ t in (0 : ℝ)..R₁, f t * pNormBallVolume k p (t + δ) ≤
          ∫ t in (0 : ℝ)..R₁, C * p * (t + δ) ^ ((k : ℝ) + p - 1) := by
      refine intervalIntegral.integral_mono_on hR₁ hint_V hrhs_int fun t ht ↦ ?_
      have ht0 : 0 ≤ t := ht.1
      have htd_pos : 0 < t + δ := by linarith
      have hrpow_le : t ^ (p - 1) ≤ (t + δ) ^ (p - 1) :=
        Real.rpow_le_rpow ht0 (by linarith) (by linarith)
      have hsplit_pow : (t + δ) ^ ((k : ℝ) + p - 1) = (t + δ) ^ k * (t + δ) ^ (p - 1) := by
        have h1 : (k : ℝ) + p - 1 = (k : ℝ) + (p - 1) := by ring
        rw [h1, Real.rpow_add htd_pos, Real.rpow_natCast]
      rw [hsplit_pow]
      have hprod : p * t ^ (p - 1) * (C * (t + δ) ^ k) ≤
          p * (t + δ) ^ (p - 1) * (C * (t + δ) ^ k) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hp0.le) ?_
        exact mul_nonneg hC.le (pow_nonneg htd_pos.le k)
      have hCeq : C * p * ((t + δ) ^ k * (t + δ) ^ (p - 1)) =
          p * (t + δ) ^ (p - 1) * (C * (t + δ) ^ k) := by ring
      rw [hCeq]
      exact hprod
    have heval : ∫ t in (0 : ℝ)..R₁, C * p * (t + δ) ^ ((k : ℝ) + p - 1) =
        C * (p / ((k : ℝ) + p)) * (R_N ^ ((k : ℝ) + p) - δ ^ ((k : ℝ) + p)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_add_right (f := fun u : ℝ ↦ u ^ ((k : ℝ) + p - 1)) δ]
      simp only [zero_add]
      have hR₁_add : R₁ + δ = R_N := by dsimp only [R₁]; ring
      rw [hR₁_add, integral_rpow (Or.inl (by linarith))]
      have hadd : (k : ℝ) + p - 1 + 1 = (k : ℝ) + p := by ring
      rw [hadd]
      ring
    have hRNk : C * R_N ^ (k : ℝ) = N := by
      dsimp only [R_N]
      rw [← Real.rpow_mul (div_pos hN hC).le, one_div_mul_cancel hk_real.ne', Real.rpow_one,
        mul_div_cancel₀ _ hC.ne']
    have hRN_kp : C * R_N ^ ((k : ℝ) + p) = N * R_N ^ p := by
      rw [Real.rpow_add hR_N, ← mul_assoc, hRNk]
    have hδ_nonneg : 0 ≤ δ ^ ((k : ℝ) + p) := Real.rpow_nonneg hδ0 _
    calc ∫ t in (0 : ℝ)..R₁, f t * pNormBallVolume k p (t + δ)
        ≤ C * (p / ((k : ℝ) + p)) * (R_N ^ ((k : ℝ) + p) - δ ^ ((k : ℝ) + p)) :=
          hmono.trans_eq heval
      _ ≤ C * (p / ((k : ℝ) + p)) * R_N ^ ((k : ℝ) + p) := by
          gcongr
          linarith
      _ = (p / ((k : ℝ) + p)) * (C * R_N ^ ((k : ℝ) + p)) := by ring
      _ = N * R_N ^ p * (p / ((k : ℝ) + p)) := by rw [hRN_kp]; ring
  calc N * R_N ^ p * ((1 - δ / R_N) ^ p - p / ((k : ℝ) + p))
      = N * R_N ^ p * (1 - δ / R_N) ^ p - N * R_N ^ p * (p / ((k : ℝ) + p)) := by ring
    _ ≤ (∫ t in (0 : ℝ)..R₁, f t * N) -
          ∫ t in (0 : ℝ)..R₁, f t * pNormBallVolume k p (t + δ) := by
          linarith [hterm1, hvol_int_le]
    _ = ∫ t in (0 : ℝ)..R₁, f t * (N - pNormBallVolume k p (t + δ)) := hsplit_int.symm
    _ ≤ ∫ t in (0 : ℝ)..R₁,
          ∑ s ∈ S, (Set.Iio ‖WithLp.toLp (ENNReal.ofReal p) s‖).indicator f t := hint_ge
    _ = ∑ s ∈ S, (min ‖WithLp.toLp (ENNReal.ofReal p) s‖ R₁) ^ p := hsum_ge_int.symm
    _ ≤ ∑ s ∈ S, ‖WithLp.toLp (ENNReal.ofReal p) s‖ ^ p := Finset.sum_le_sum hmin_le

/-- Divergence to `∞` of `(2^n / C_{k,p})^(1/k)` as `n → ∞` for `k > 0` and `p > 0`. -/
theorem tendsto_two_pow_div_rpow {k : ℕ} (hk : 0 < k) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n / pNormBallUnitCoeff k p) ^ (1 / (k : ℝ)))
      atTop atTop := by
  have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hC : 0 < pNormBallUnitCoeff k p := pNormBallUnitCoeff_pos hp
  have hdiv : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n / pNormBallUnitCoeff k p) atTop atTop :=
    h2.atTop_div_const hC
  have hk_pos : (0 : ℝ) < 1 / (k : ℝ) := div_pos one_pos (Nat.cast_pos.mpr hk)
  exact (tendsto_rpow_atTop hk_pos).comp hdiv

/-- Uniform asymptotic moment lower bound for any `2^n` points in a shifted lattice `ℤ^k - c`:
for fixed `k > 0`, `p ≥ 1`, and `ε > 0`, for all sufficiently large `n`,
`2^(-n) ∑_{s ∈ S} ‖s‖_p^p ≥ (1 - ε) * (k / (k + p)) * (2^n / C_{k,p})^(p / k)`. -/
theorem shifted_lattice_moment_lower_bound {k : ℕ} (hk : 0 < k) {p : ℝ} (hp : 1 ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (c : Fin k → ℝ) (S : Finset (Fin k → ℝ)),
      S.card = 2 ^ n →
      (∀ s ∈ S, ∃ z : Fin k → ℤ, ∀ j, s j = (z j : ℝ) - c j) →
      (1 - ε) * ((k : ℝ) / ((k : ℝ) + p)) *
          (((2 : ℝ) ^ n / pNormBallUnitCoeff k p) ^ (1 / (k : ℝ))) ^ p ≤
        (2 : ℝ)⁻¹ ^ n * ∑ s ∈ S, ‖WithLp.toLp (ENNReal.ofReal p) s‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let δ := cubeRadius k p
  let R_seq : ℕ → ℝ := fun n ↦ ((2 : ℝ) ^ n / pNormBallUnitCoeff k p) ^ (1 / (k : ℝ))
  have hR_top : Tendsto R_seq atTop atTop := tendsto_two_pow_div_rpow hk hp0
  have h_inv_R : Tendsto (fun n ↦ δ / R_seq n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hR_top
  have h_one_sub : Tendsto (fun n ↦ (1 - δ / R_seq n) ^ p) atTop (nhds 1) := by
    have hsub : Tendsto (fun n ↦ 1 - δ / R_seq n) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub h_inv_R
    rw [sub_zero] at hsub
    simpa using (hsub.rpow tendsto_const_nhds (Or.inl (by norm_num)))
  have h_diff : Tendsto (fun n ↦ (1 - δ / R_seq n) ^ p - p / ((k : ℝ) + p)) atTop
      (nhds (1 - p / ((k : ℝ) + p))) :=
    h_one_sub.sub tendsto_const_nhds
  have hlim_eq : (1 : ℝ) - p / ((k : ℝ) + p) = (k : ℝ) / ((k : ℝ) + p) := by
    have hden : (k : ℝ) + p ≠ 0 := by positivity
    field_simp [hden]
    ring
  rw [hlim_eq] at h_diff
  have htarget : (1 - ε) * ((k : ℝ) / ((k : ℝ) + p)) < (k : ℝ) / ((k : ℝ) + p) := by
    have hkp : 0 < (k : ℝ) / ((k : ℝ) + p) := by positivity
    nlinarith
  have h_ev1 : ∀ᶠ n in atTop, δ ≤ R_seq n := hR_top.eventually_ge_atTop δ
  have h_ev2 : ∀ᶠ n in atTop,
      (1 - ε) * ((k : ℝ) / ((k : ℝ) + p)) ≤ (1 - δ / R_seq n) ^ p - p / ((k : ℝ) + p) :=
    (h_diff.eventually (lt_mem_nhds htarget)).mono fun _ h ↦ h.le
  rcases (Filter.eventually_atTop.mp (h_ev1.and h_ev2)) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn c S hcard hS ↦ ?_⟩
  obtain ⟨hδ_le, hbound⟩ := hN₀ n hn
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  have hcard_real : (S.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hcard
  have hδ_le' : δ ≤ ((S.card : ℝ) / pNormBallUnitCoeff k p) ^ (1 / (k : ℝ)) := by
    simpa [R_seq, hcard_real] using hδ_le
  have hpack := sum_rpow_ge_integral_packing hk hp c S hSne hS hδ_le'
  rw [hcard_real] at hpack
  have hC0 : 0 ≤ pNormBallUnitCoeff k p := (pNormBallUnitCoeff_pos hp0).le
  have hpos_coef : 0 ≤ (2 : ℝ) ^ n * (R_seq n) ^ p := by positivity
  have hmul :
      (2 : ℝ) ^ n * (R_seq n) ^ p * ((1 - ε) * ((k : ℝ) / ((k : ℝ) + p))) ≤
        ∑ s ∈ S, ‖WithLp.toLp (ENNReal.ofReal p) s‖ ^ p := by
    calc (2 : ℝ) ^ n * (R_seq n) ^ p * ((1 - ε) * ((k : ℝ) / ((k : ℝ) + p)))
        ≤ (2 : ℝ) ^ n * (R_seq n) ^ p * ((1 - δ / R_seq n) ^ p - p / ((k : ℝ) + p)) :=
          mul_le_mul_of_nonneg_left hbound hpos_coef
      _ ≤ ∑ s ∈ S, ‖WithLp.toLp (ENNReal.ofReal p) s‖ ^ p := hpack
  have h2pow : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  calc (1 - ε) * ((k : ℝ) / ((k : ℝ) + p)) * (R_seq n) ^ p
      = ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n) * ((1 - ε) * ((k : ℝ) / ((k : ℝ) + p)) * (R_seq n) ^ p) := by
        rw [h2pow, one_mul]
    _ = (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n * (R_seq n) ^ p * ((1 - ε) * ((k : ℝ) / ((k : ℝ) + p)))) := by
        ring
    _ ≤ (2 : ℝ)⁻¹ ^ n * ∑ s ∈ S, ‖WithLp.toLp (ENNReal.ofReal p) s‖ ^ p :=
        mul_le_mul_of_nonneg_left hmul (by positivity)

/-- Statistical bridge lower bound: for fixed `k > 0`, `p ≥ 1`, and `ε > 0`, for all sufficiently
large `n`, any `M`-bounded distinct subset sum sequence `a` in `ℤ^k` satisfies
`𝔼[‖X‖_p^p] ≥ (1 - ε) * (k / (k + p)) * (2^n / C_{k,p})^(p / k)`. -/
theorem expectation_pNormVec_rpow_ge {k : ℕ} (hk : 0 < k) {p : ℝ} (hp : 1 ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (M : ℕ) (a : Fin n → Fin k → ℤ),
      IsBoundedDistinctSubsetSum M a →
      (1 - ε) * ((k : ℝ) / ((k : ℝ) + p)) *
          (((2 : ℝ) ^ n / pNormBallUnitCoeff k p) ^ (1 / (k : ℝ))) ^ p ≤
        ∫ ω, ‖pNormVec a p ω‖ ^ p ∂(uniformSignMeasure n) := by
  classical
  rcases shifted_lattice_moment_lower_bound hk hp hε with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn M a ha ↦ ?_⟩
  let c : Fin k → ℝ := fun j ↦ (∑ i : Fin n, (a i j : ℝ)) / 2
  let S : Finset (Fin k → ℝ) := Finset.univ.image (subsetSumShiftVec a)
  have hinj : Function.Injective (subsetSumShiftVec a) := injective_subsetSumShiftVec ha
  have hcard : S.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  have hS : ∀ s ∈ S, ∃ z : Fin k → ℤ, ∀ j, s j = (z j : ℝ) - c j := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨ω, _, rfl⟩
    exact subsetSumShiftVec_mem_shiftedLattice a ω
  have hlow := hN₀ n hn c S hcard hS
  have hsum_eq :
      ∑ ω : signSampleSpace n, ‖pNormVec a p ω‖ ^ p =
        ∑ s ∈ S, ‖WithLp.toLp (ENNReal.ofReal p) s‖ ^ p := by
    rw [Finset.sum_image (f := fun s : Fin k → ℝ ↦ ‖WithLp.toLp (ENNReal.ofReal p) s‖ ^ p)]
    · rfl
    · intro ω₁ _ ω₂ _ h
      exact hinj h
  rw [integral_uniformSignMeasure_real, hsum_eq]
  exact hlow

end Papers.arxiv_2510_06032
