module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent E. Coll, Jr. and Lee B. Whitt,
   "Self-Generated Measures and the Centroid Rigidity of Power Laws", arXiv:2510.22428,
   https://arxiv.org/abs/2510.22428. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22428/README.md.
-/

public import Papers.arxiv_2510_22428.RegularityAndDerivatives

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lebesgue Non-Integrability Counterexample for `u f(u) f'(u)`

Refutes the third Lebesgue-integrability claim in Remark 4.2 (`rem:hyp`) and Lemma 4.5
(`lem:reg-ABC`) of `arXiv:2510.22428` (Eq. (4.3), `eq:I3`: `u ↦ u f(u) f'(u)` interval-integrable
near `0`), using the same smooth positive witness $f(x) = x^{1/2}(2 + \sin(x^{-2}))$ as
`oscillatoryCounterexample1`.

## Main declarations
- `oscillatoryCounterexample3`: refutes Lebesgue integrability of $u f(u) f'(u)$ on $[0, 1]$.
-/

public section

namespace Papers.arxiv_2510_22428

open Filter MeasureTheory Set
open scoped Topology

private noncomputable def oscFn2 (x : ℝ) : ℝ :=
  x ^ (1 / 2 : ℝ) * (2 + Real.sin ((x ^ 2)⁻¹))

private lemma contDiffOn_oscFn2 : ContDiffOn ℝ ⊤ oscFn2 (Ioi 0) := by
  have h1 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne (fun _ hx ↦ ne_of_gt hx)
  have h2 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ (x ^ 2)⁻¹) (Ioi 0) :=
    (contDiffOn_id.pow 2).inv (fun _ hx ↦ pow_ne_zero 2 (ne_of_gt hx))
  have h3 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ 2 + Real.sin ((x ^ 2)⁻¹)) (Ioi 0) :=
    contDiffOn_const.add (Real.contDiff_sin.comp_contDiffOn h2)
  exact h1.mul h3

private lemma oscFn2_pos {x : ℝ} (hx : 0 < x) : 0 < oscFn2 x := by
  refine mul_pos (Real.rpow_pos_of_pos hx _) ?_
  linarith [Real.neg_one_le_sin ((x ^ 2)⁻¹)]

private lemma tendsto_oscFn2_zero :
    Tendsto oscFn2 (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h_rpow : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (nhds 0) (nhds ((0 : ℝ) ^ (1 / 2 : ℝ))) :=
      (Real.continuous_rpow_const (by norm_num)).continuousAt.tendsto
    rw [Real.zero_rpow (by norm_num)] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [one_div] using h_rpow.const_mul 3) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact (oscFn2_pos hx).le
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hsin : 2 + Real.sin ((x ^ 2)⁻¹) ≤ 3 := by linarith [Real.sin_le_one ((x ^ 2)⁻¹)]
    simpa [oscFn2, mul_comm] using
      mul_le_mul_of_nonneg_left hsin (Real.rpow_pos_of_pos hx (1 / 2 : ℝ)).le

private lemma neg_cos_ge_half_of_mem {k : ℕ} {t : ℝ}
    (ht1 : (2 * (k : ℝ) + 2 / 3) * Real.pi ≤ t)
    (ht2 : t ≤ (2 * (k : ℝ) + 4 / 3) * Real.pi) :
    -Real.cos t ≥ 1 / 2 := by
  set θ := t - (2 * (k : ℝ) + 1) * Real.pi
  have ht_eq : t = θ + Real.pi + (k : ℝ) * (2 * Real.pi) := by dsimp [θ]; ring
  have hcos_eq : Real.cos t = -Real.cos θ := by
    rw [ht_eq, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
  have hθ_abs : |θ| ≤ Real.pi / 3 := by
    rw [abs_le]
    constructor <;> dsimp [θ] <;> linarith [Real.pi_pos]
  have hcos_lb : Real.cos (Real.pi / 3) ≤ Real.cos θ := by
    rw [← Real.cos_abs θ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) hθ_abs
  rw [hcos_eq]
  linarith [Real.cos_pi_div_three]

private lemma oscFn2_prod_deriv_lower_bound {u : ℝ} (hu : 0 < u)
    (hcos : -Real.cos ((u ^ 2)⁻¹) ≥ 1 / 2) :
    u⁻¹ ≤ u * oscFn2 u * deriv oscFn2 u := by
  set S := 2 + Real.sin ((u ^ 2)⁻¹)
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * u ^ (1 / 2 - 1 : ℝ)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℝ) * u) u := by simpa using hasDerivAt_pow 2 u
  have h3 : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-((2 : ℝ) * u) / (u ^ 2) ^ 2) u :=
    h2.inv (pow_ne_zero 2 hu.ne')
  have h4 : HasDerivAt (fun t : ℝ ↦ 2 + Real.sin ((t ^ 2)⁻¹))
      (Real.cos ((u ^ 2)⁻¹) * (-((2 : ℝ) * u) / (u ^ 2) ^ 2)) u := by
    simpa using ((Real.hasDerivAt_sin ((u ^ 2)⁻¹)).comp u h3).const_add 2
  have hderiv : deriv oscFn2 u =
      ((1 / 2 : ℝ) * u ^ (1 / 2 - 1 : ℝ)) * S +
        u ^ (1 / 2 : ℝ) * (Real.cos ((u ^ 2)⁻¹) * (-((2 : ℝ) * u) / (u ^ 2) ^ 2)) :=
    (h1.mul h4).deriv
  have hpow1 : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 - 1 : ℝ) = 1 := by
    rw [← Real.rpow_add hu]; norm_num
  have hpow2 : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by
    rw [← Real.rpow_add hu]; norm_num
  have h_eq : u * oscFn2 u * deriv oscFn2 u =
      (1 / 2 : ℝ) * u * S ^ 2 + 2 * S * (-Real.cos ((u ^ 2)⁻¹)) * u⁻¹ := by
    dsimp [oscFn2]
    rw [hderiv, mul_add]
    calc
      u * (u ^ (1 / 2 : ℝ) * S) * ((1 / 2 : ℝ) * u ^ (1 / 2 - 1 : ℝ) * S) +
          u * (u ^ (1 / 2 : ℝ) * S) *
            (u ^ (1 / 2 : ℝ) * (Real.cos ((u ^ 2)⁻¹) * (-((2 : ℝ) * u) / (u ^ 2) ^ 2)))
        = (1 / 2 : ℝ) * u * S ^ 2 * (u ^ (1 / 2 : ℝ) * u ^ (1 / 2 - 1 : ℝ)) +
            2 * S * (-Real.cos ((u ^ 2)⁻¹)) * (u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) * u ^ 2 /
              (u ^ 2) ^ 2 := by ring
      _ = (1 / 2 : ℝ) * u * S ^ 2 * 1 +
            2 * S * (-Real.cos ((u ^ 2)⁻¹)) * u * u ^ 2 / (u ^ 2) ^ 2 := by rw [hpow1, hpow2]
      _ = (1 / 2 : ℝ) * u * S ^ 2 + 2 * S * (-Real.cos ((u ^ 2)⁻¹)) * u⁻¹ := by
            field_simp [hu.ne']
  have hS1 : 1 ≤ S := by dsimp [S]; linarith [Real.neg_one_le_sin ((u ^ 2)⁻¹)]
  have h_term1 : 0 ≤ (1 / 2 : ℝ) * u * S ^ 2 := by positivity
  have hu_inv : 0 < u⁻¹ := inv_pos.mpr hu
  have h_coef : 1 ≤ 2 * S * (-Real.cos ((u ^ 2)⁻¹)) := by nlinarith
  have h_term2 : u⁻¹ ≤ 2 * S * (-Real.cos ((u ^ 2)⁻¹)) * u⁻¹ := by nlinarith
  linarith

/-- Existence of a smooth ($C^\infty$) positive function $f$ on $(0, \infty)$ with
$f(0^+) = 0$ (namely $f(x) = x^{1/2}(2 + \sin(x^{-2}))$) for which $u \mapsto u f(u) f'(u)$
fails to be interval integrable on $[0, 1]$. -/
theorem oscillatoryCounterexample3 :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ ⊤ f (Ioi 0) ∧
      Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      (∀ x > 0, 0 < f x) ∧
      ¬ IntervalIntegrable (fun u ↦ u * f u * deriv f u) volume 0 1 := by
  refine ⟨oscFn2, contDiffOn_oscFn2, tendsto_oscFn2_zero, fun _ hx ↦ oscFn2_pos hx, ?_⟩
  intro hi
  set h : ℝ → ℝ := fun u ↦ u * oscFn2 u * deriv oscFn2 u
  let t1 : ℕ → ℝ := fun k ↦ (2 * ((k + 1 : ℕ) : ℝ) + 2 / 3) * Real.pi
  let t2 : ℕ → ℝ := fun k ↦ (2 * ((k + 1 : ℕ) : ℝ) + 4 / 3) * Real.pi
  let a : ℕ → ℝ := fun k ↦ (Real.sqrt (t2 k))⁻¹
  let b : ℕ → ℝ := fun k ↦ (Real.sqrt (t1 k))⁻¹
  have ht1_gt_one : ∀ k : ℕ, 1 < t1 k := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hpi : 3 < Real.pi := Real.pi_gt_three
    dsimp [t1]; nlinarith
  have ht1_pos : ∀ k : ℕ, 0 < t1 k := fun k ↦ lt_trans zero_lt_one (ht1_gt_one k)
  have ht1_lt_t2 : ∀ k : ℕ, t1 k < t2 k := fun k ↦ by dsimp [t1, t2]; nlinarith [Real.pi_pos]
  have ht2_pos : ∀ k : ℕ, 0 < t2 k := fun k ↦ lt_trans (ht1_pos k) (ht1_lt_t2 k)
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ inv_pos.mpr (Real.sqrt_pos.mpr (ht2_pos k))
  have ha_lt_b : ∀ k : ℕ, a k < b k := fun k ↦ inv_strictAnti₀
    (Real.sqrt_pos.mpr (ht1_pos k)) (Real.sqrt_lt_sqrt (ht1_pos k).le (ht1_lt_t2 k))
  have hb_lt_one : ∀ k : ℕ, b k < 1 := fun k ↦ inv_lt_one_of_one_lt₀ (by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (ht1_gt_one k))
  have hb_succ_lt_a : ∀ k : ℕ, b (k + 1) < a k := fun k ↦ by
    have ht2_lt : t2 k < t1 (k + 1) := by dsimp [t1, t2]; push_cast; nlinarith [Real.pi_pos]
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr (ht2_pos k))
      (Real.sqrt_lt_sqrt (ht2_pos k).le ht2_lt)
  have h_disj : Pairwise (fun j k : ℕ ↦ Disjoint (Ioc (a j) (b j)) (Ioc (a k) (b k))) := by
    have h_anti : ∀ j k : ℕ, j < k → b k < a j := by
      intro j k hjk
      induction k, hjk using Nat.le_induction with
      | base => exact hb_succ_lt_a j
      | succ k _ ih => exact lt_trans (lt_trans (hb_succ_lt_a k) (ha_lt_b k)) ih
    intro j k hne
    rw [Set.disjoint_left]
    intro x hxj hxk
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · linarith [hxj.1, hxk.2, h_anti j k hjk]
    · linarith [hxk.1, hxj.2, h_anti k j hkj]
  have h_sub : ∀ k : ℕ, Ioc (a k) (b k) ⊆ Ioc 0 1 :=
    fun k _ hx ↦ ⟨lt_trans (ha_pos k) hx.1, le_trans hx.2 (hb_lt_one k).le⟩
  have h_step : ∀ k : ℕ,
      ENNReal.ofReal ((1 : ℝ) / (12 * ((k : ℝ) + 1))) ≤
        ∫⁻ u in Ioc (a k) (b k), ENNReal.ofReal ‖h u‖ := by
    intro k
    set s1 := Real.sqrt (t1 k)
    set s2 := Real.sqrt (t2 k)
    have hs1 : 0 < s1 := Real.sqrt_pos.mpr (ht1_pos k)
    have hs2 : 0 < s2 := Real.sqrt_pos.mpr (ht2_pos k)
    have hs1_le_s2 : s1 ≤ s2 := Real.sqrt_le_sqrt (ht1_lt_t2 k).le
    have h_mul : (b k - a k) * (b k)⁻¹ = (t2 k - t1 k) / ((s2 + s1) * s2) := by
      have hsq : s2 ^ 2 - s1 ^ 2 = t2 k - t1 k := by
        dsimp [s1, s2]; rw [Real.sq_sqrt (ht2_pos k).le, Real.sq_sqrt (ht1_pos k).le]
      have ha_eq : a k = s2⁻¹ := rfl
      have hb_eq : b k = s1⁻¹ := rfl
      rw [ha_eq, hb_eq, ← hsq]
      field_simp [hs1.ne', hs2.ne', (add_pos hs2 hs1).ne']
      ring
    have hden_le : (s2 + s1) * s2 ≤ 2 * t2 k := by
      calc (s2 + s1) * s2
          ≤ (s2 + s2) * s2 := by gcongr
        _ = 2 * s2 ^ 2 := by ring
        _ = 2 * t2 k := by rw [Real.sq_sqrt (ht2_pos k).le]
    have ht2_ub : t2 k ≤ 4 * ((k + 1 : ℕ) : ℝ) * Real.pi := by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      dsimp [t2]; nlinarith [Real.pi_pos]
    have ht2_sub : t2 k - t1 k = (2 / 3 : ℝ) * Real.pi := by dsimp [t1, t2]; ring
    have h_prod_lb : (1 : ℝ) / (12 * ((k : ℝ) + 1)) ≤ (b k - a k) * (b k)⁻¹ := by
      rw [h_mul, ht2_sub]
      have hden_ub : (s2 + s1) * s2 ≤ 8 * ((k + 1 : ℕ) : ℝ) * Real.pi := by nlinarith
      have hden_pos : 0 < (s2 + s1) * s2 := mul_pos (add_pos hs2 hs1) hs2
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      calc (1 : ℝ) / (12 * ((k : ℝ) + 1))
          = ((2 / 3 : ℝ) * Real.pi) / (8 * ((k + 1 : ℕ) : ℝ) * Real.pi) := by
              push_cast; field_simp [Real.pi_pos.ne']; ring
        _ ≤ ((2 / 3 : ℝ) * Real.pi) / ((s2 + s1) * s2) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hden_ub
    have h_pt : ∀ u ∈ Ioc (a k) (b k), ENNReal.ofReal ((b k)⁻¹) ≤ ENNReal.ofReal ‖h u‖ := by
      intro u hu
      have hu_pos : 0 < u := lt_trans (ha_pos k) hu.1
      have hat : (a k) ^ 2 = (t2 k)⁻¹ := by
        dsimp [a]; rw [inv_pow, Real.sq_sqrt (ht2_pos k).le]
      have hbt : (b k) ^ 2 = (t1 k)⁻¹ := by
        dsimp [b]; rw [inv_pow, Real.sq_sqrt (ht1_pos k).le]
      have ht1_le : t1 k ≤ (u ^ 2)⁻¹ := by
        rw [← inv_inv (t1 k), ← hbt]
        exact inv_anti₀ (pow_pos hu_pos 2) (pow_le_pow_left₀ hu_pos.le hu.2 2)
      have ht2_ge : (u ^ 2)⁻¹ ≤ t2 k := by
        rw [← inv_inv (t2 k), ← hat]
        exact inv_anti₀ (pow_pos (ha_pos k) 2) (pow_le_pow_left₀ (ha_pos k).le hu.1.le 2)
      have h_inv : (b k)⁻¹ ≤ u⁻¹ := inv_anti₀ hu_pos hu.2
      have h_lb := oscFn2_prod_deriv_lower_bound hu_pos (neg_cos_ge_half_of_mem ht1_le ht2_ge)
      have h_norm : (b k)⁻¹ ≤ ‖h u‖ := by
        rw [Real.norm_eq_abs]
        exact le_trans (le_trans h_inv h_lb) (le_abs_self (h u))
      exact ENNReal.ofReal_le_ofReal h_norm
    have h_int_lb : ENNReal.ofReal ((b k)⁻¹) * ENNReal.ofReal (b k - a k) ≤
        ∫⁻ u in Ioc (a k) (b k), ENNReal.ofReal ‖h u‖ := by
      have h_const : ∫⁻ _ in Ioc (a k) (b k), ENNReal.ofReal ((b k)⁻¹) =
          ENNReal.ofReal ((b k)⁻¹) * ENNReal.ofReal (b k - a k) := by
        rw [setLIntegral_const, Real.volume_Ioc]
      rw [← h_const]
      exact setLIntegral_mono' measurableSet_Ioc h_pt
    have hb_inv_pos : 0 ≤ (b k)⁻¹ := (inv_pos.mpr (lt_trans (ha_pos k) (ha_lt_b k))).le
    have h_mul_eq : ENNReal.ofReal ((b k)⁻¹) * ENNReal.ofReal (b k - a k) =
        ENNReal.ofReal ((b k - a k) * (b k)⁻¹) := by
      rw [← ENNReal.ofReal_mul hb_inv_pos, mul_comm]
    exact (ENNReal.ofReal_le_ofReal h_prod_lb).trans (h_mul_eq ▸ h_int_lb)
  have hi_on : IntegrableOn h (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi
  have h_fin : (∫⁻ u in Ioc 0 1, ENNReal.ofReal ‖h u‖) < ⊤ := hi_on.norm.lintegral_lt_top
  have h_sum_le : ∀ N : ℕ,
      ENNReal.ofReal ((1 / 12 : ℝ) * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)) ≤
        ∫⁻ u in Ioc 0 1, ENNReal.ofReal ‖h u‖ := by
    intro N
    have h_bi : (∫⁻ u in ⋃ k ∈ Finset.range N, Ioc (a k) (b k), ENNReal.ofReal ‖h u‖) =
        ∑ k ∈ Finset.range N, ∫⁻ u in Ioc (a k) (b k), ENNReal.ofReal ‖h u‖ :=
      lintegral_biUnion_finset (h_disj.set_pairwise _) (fun k _ ↦ measurableSet_Ioc) _
    have h_ofReal_sum :
        ENNReal.ofReal ((1 / 12 : ℝ) * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)) =
          ∑ k ∈ Finset.range N, ENNReal.ofReal ((1 : ℝ) / (12 * ((k : ℝ) + 1))) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1; field_simp
      · intro k _; positivity
    rw [h_ofReal_sum]
    exact (Finset.sum_le_sum fun k _ ↦ h_step k).trans
      (h_bi ▸ lintegral_mono_set (Set.iUnion₂_subset fun k _ ↦ h_sub k))
  set M : ℝ := (∫⁻ u in Ioc 0 1, ENNReal.ofReal ‖h u‖).toReal
  have hM : ENNReal.ofReal M = ∫⁻ u in Ioc 0 1, ENNReal.ofReal ‖h u‖ :=
    ENNReal.ofReal_toReal h_fin.ne
  have h_tendsto : Tendsto
      (fun N : ℕ ↦ (1 / 12 : ℝ) * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1))
      atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp h_tendsto) (M + 1)
  have h_le_M : (1 / 12 : ℝ) * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) ≤ M := by
    have h1 := h_sum_le N
    rw [← hM, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h1
    exact h1
  linarith [hN N le_rfl]

end Papers.arxiv_2510_22428
