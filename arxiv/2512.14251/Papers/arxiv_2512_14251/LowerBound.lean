module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nat Sothanaphan, "An improved lower bound
   to Erdos' problem concerning products of distances for fixed diameter", arXiv:2512.14251
   (2025-12-16), https://arxiv.org/abs/2512.14251. Original paper copyright (c) 2025 Nat
   Sothanaphan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Papers.arxiv_2512_14251.FlowExpansion

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Main Asymptotic Lower Bound (`Proposition 1` of `arXiv:2512.14251`)

This module formalizes Section 4.3.4 (*Finishing*) and Proposition 1 (`prop:lowerBd`) of
Nat Sothanaphan, *An improved lower bound to Erdos' problem concerning products of distances for
fixed diameter* (`arXiv:2512.14251`):

1. **Explicit even-`n` construction asymptotic**: `explicit_even_construction_asymptotic` proves
   that for every even `n = 2 * m` (`m ≥ 1000`), the explicit monic degree-`(2 * m)` polynomial
   `rootFamilyPoly (deformedVertex m ((2 * m) * tLowerBound m))` has root-set diameter `2` and
   satisfies `Δ = C (2m)^{2m} (1 + O(1 / m))`.
2. **Limit and `liminf` lower bound**: `tendsto_explicit_even_construction` and
   `liminf_deltaMax_even_ge` establish in `EReal`
   `liminf_{m → ∞} Δ_max(2m) / (2m)^{2m} ≥ C > 1.037 > 1` (without assuming an unproved upper
   bound on `Δ_max(2m) / (2m)^{2m}`).
3. **Combined Proposition 1**: `proposition_1_lower_bound` packages both the `liminf` bound and
   the explicit `O(1 / m)` construction bound.

## Main declarations

* `explicit_even_construction_asymptotic`.
* `tendsto_explicit_even_construction`.
* `liminf_deltaMax_even_ge`.
* `proposition_1_lower_bound`.

## Source correspondence

* `main.tex`, Proposition 1 (`prop:lowerBd`, lines 42–51) and
  Section 4.3.4 (lines 169–174).

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2512_14251

section MainAsymptotics

private lemma polyDiscrAbs_flowVertex_pos {m : ℕ} (hm : 1000 ≤ m) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ tLowerBound m) :
    0 < polyDiscrAbs (rootFamilyPoly (flowVertex m t)) := by
  rw [polyDiscrAbs_rootFamilyPoly_eq_prod_erase]
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  have hdz : 0 < ‖regVertex (2 * m) i - regVertex (2 * m) j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hij (regVertex_injective (2 * m) h))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  have hw_le : ‖(t : ℂ) * vertexRatio m i j‖ ≤ 1 / 4 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    have hrho := norm_vertexRatio_le_two m i j
    have ht_ub : t ≤ Real.pi ^ 2 / (8 * (m : ℝ)) := ht.trans (tLowerBound_le m)
    calc
      t * ‖vertexRatio m i j‖ ≤ (Real.pi ^ 2 / (8 * (m : ℝ))) * 2 := by gcongr
      _ ≤ (16 / (8 * (1000 : ℝ))) * 2 := by gcongr
      _ ≤ 1 / 4 := by norm_num
  have hfactor : flowVertex m t i - flowVertex m t j =
      (regVertex (2 * m) i - regVertex (2 * m) j) * (1 + (t : ℂ) * vertexRatio m i j) := by
    have hne : regVertex (2 * m) i - regVertex (2 * m) j ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hij (regVertex_injective (2 * m) h)
    rw [flowVertex_def, flowVertex_def, vertexRatio_def]
    field_simp [hne]
    ring
  have h1w : 1 / 2 ≤ ‖1 + (t : ℂ) * vertexRatio m i j‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * vertexRatio m i j))
    rw [sub_neg_eq_add, norm_one, norm_neg] at h1
    linarith
  rw [hfactor, norm_mul]
  positivity

private lemma abs_sum_vertexRatio_sq_re_le (m : ℕ) :
    |∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, (vertexRatio m i j ^ 2).re| ≤
      16 * (m : ℝ) ^ 2 := by
  calc
    |∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, (vertexRatio m i j ^ 2).re|
        ≤ ∑ i : Fin (2 * m), |∑ j ∈ Finset.univ.erase i, (vertexRatio m i j ^ 2).re| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, |(vertexRatio m i j ^ 2).re| := by
          gcongr with i
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (2 * m), ∑ _j ∈ Finset.univ.erase _i, (4 : ℝ) := by
          gcongr with i _ j _
          calc
            |(vertexRatio m i j ^ 2).re| ≤ ‖vertexRatio m i j ^ 2‖ := Complex.abs_re_le_norm _
            _ = ‖vertexRatio m i j‖ ^ 2 := norm_pow _ 2
            _ ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_vertexRatio_le_two m i j) 2
            _ = 4 := by norm_num
    _ ≤ ∑ _i : Fin (2 * m), ∑ _j : Fin (2 * m), (4 : ℝ) := by
          gcongr with i
          exact Finset.subset_univ _
    _ = ((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) * 4) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = 16 * (m : ℝ) ^ 2 := by
          push_cast
          ring

private lemma exists_log_ratio_deformedVertex_bound :
    ∃ C_log : ℝ, 0 ≤ C_log ∧ ∀ m : ℕ, 1000 ≤ m →
      |Real.log
            (polyDiscrAbs
                (rootFamilyPoly (deformedVertex m (((2 * m : ℕ) : ℝ) * tLowerBound m))) /
              ((2 * m : ℝ) ^ (2 * m))) -
          (-erdosIntegral.re * (Real.pi ^ 2 / 128))| ≤
        C_log / m := by
  obtain ⟨K, hK0, hK⟩ := exists_sum_vertexRatio_sq_re_bound
  refine ⟨2000 + (Real.pi ^ 2 / 128) * K + 16 * (25 * Real.pi ^ 2 + 20), by positivity,
    fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := h2m_pos.ne'
  have hdef_eq :
      deformedVertex m (((2 * m : ℕ) : ℝ) * tLowerBound m) = flowVertex m (tLowerBound m) := by
    ext j
    rw [← flowVertex_eq_deformedVertex, mul_div_cancel_left₀ _ h2m_ne]
  rw [hdef_eq]
  set Δ : ℝ := polyDiscrAbs (rootFamilyPoly (flowVertex m (tLowerBound m)))
  set S : ℝ :=
    ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, (vertexRatio m i j ^ 2).re
  set t : ℝ := tLowerBound m
  have hΔ_pos : 0 < Δ := polyDiscrAbs_flowVertex_pos hm (tLowerBound_pos hm).le le_rfl
  have hpow_pos : 0 < (2 * (m : ℝ)) ^ (2 * m) := by positivity
  have hlog_div :
      Real.log (Δ / ((2 * m : ℝ) ^ (2 * m))) =
        Real.log Δ - ((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) := by
    rw [Real.log_div hΔ_pos.ne' hpow_pos.ne', Real.log_pow]
    push_cast
    ring
  rw [hlog_div]
  have h_taylor := log_polyDiscrAbs_flowVertex_approx hm (tLowerBound_pos hm).le le_rfl
  have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  have ht_nonneg : 0 ≤ t := (tLowerBound_pos hm).le
  have ht_le : t ≤ Real.pi ^ 2 / (8 * (m : ℝ)) := tLowerBound_le m
  have ht4_bound : 40960 * (m : ℝ) ^ 2 * t ^ 4 ≤ 2000 / (m : ℝ) := by
    have ht4 : t ^ 4 ≤ (Real.pi ^ 2 / (8 * (m : ℝ))) ^ 4 := pow_le_pow_left₀ ht_nonneg ht_le 4
    have hpi8 : (Real.pi ^ 2) ^ 4 ≤ 16 ^ 4 := pow_le_pow_left₀ (by positivity) hpi2 4
    calc
      40960 * (m : ℝ) ^ 2 * t ^ 4
          ≤ 40960 * (m : ℝ) ^ 2 * (Real.pi ^ 2 / (8 * (m : ℝ))) ^ 4 := by gcongr
      _ = (40960 / 4096 : ℝ) * (Real.pi ^ 2) ^ 4 / (m : ℝ) ^ 2 := by
            field_simp [hm_pos.ne']
            ring
      _ ≤ (40960 / 4096 : ℝ) * 16 ^ 4 / (m : ℝ) ^ 2 := by gcongr
      _ = 655360 / (m : ℝ) ^ 2 := by norm_num
      _ ≤ 2000 / (m : ℝ) := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) hm_pos]
            nlinarith
  have ht_sq_split :
      t ^ 2 / 2 =
        (Real.pi ^ 2 / 128) * (Real.pi ^ 2 / (m : ℝ) ^ 2) +
          (-(25 * Real.pi ^ 2 / (m : ℝ) ^ 3) + 20000 / (m : ℝ) ^ 4) := by
    dsimp only [t]
    rw [tLowerBound_def]
    field_simp [hm_pos.ne']
    ring
  have hS_bd : |S| ≤ 16 * (m : ℝ) ^ 2 := abs_sum_vertexRatio_sq_re_le m
  have h_riem :
      |(Real.pi ^ 2 / 128) * ((Real.pi ^ 2 / (m : ℝ) ^ 2) * S) -
          (-(-erdosIntegral.re * (Real.pi ^ 2 / 128)))| ≤
        (Real.pi ^ 2 / 128) * K / (m : ℝ) := by
    have heq :
        (Real.pi ^ 2 / 128) * ((Real.pi ^ 2 / (m : ℝ) ^ 2) * S) -
            (-(-erdosIntegral.re * (Real.pi ^ 2 / 128))) =
          (Real.pi ^ 2 / 128) * ((Real.pi ^ 2 / (m : ℝ) ^ 2) * S - erdosIntegral.re) := by ring
    rw [heq, abs_mul, abs_of_pos (by positivity)]
    calc
      (Real.pi ^ 2 / 128) * |(Real.pi ^ 2 / (m : ℝ) ^ 2) * S - erdosIntegral.re|
          ≤ (Real.pi ^ 2 / 128) * (K / (m : ℝ)) := by gcongr; exact hK m (by omega)
      _ = (Real.pi ^ 2 / 128) * K / (m : ℝ) := by ring
  have h_pert :
      |(-(25 * Real.pi ^ 2 / (m : ℝ) ^ 3) + 20000 / (m : ℝ) ^ 4) * S| ≤
        16 * (25 * Real.pi ^ 2 + 20) / (m : ℝ) := by
    rw [abs_mul]
    have hcoef :
        |-(25 * Real.pi ^ 2 / (m : ℝ) ^ 3) + 20000 / (m : ℝ) ^ 4| ≤
          (25 * Real.pi ^ 2 + 20) / (m : ℝ) ^ 3 := by
      have h20 : 20000 / (m : ℝ) ^ 4 ≤ 20 / (m : ℝ) ^ 3 := by
        rw [div_le_div_iff₀ (pow_pos hm_pos 4) (pow_pos hm_pos 3)]
        have h1 : 20000 * (m : ℝ) ^ 3 ≤ 20 * (m : ℝ) * (m : ℝ) ^ 3 := by
          gcongr
          linarith
        calc
          20000 * (m : ℝ) ^ 3 ≤ 20 * (m : ℝ) * (m : ℝ) ^ 3 := h1
          _ = 20 * (m : ℝ) ^ 4 := by ring
      calc
        |-(25 * Real.pi ^ 2 / (m : ℝ) ^ 3) + 20000 / (m : ℝ) ^ 4|
            ≤ |-(25 * Real.pi ^ 2 / (m : ℝ) ^ 3)| + |20000 / (m : ℝ) ^ 4| := abs_add_le _ _
        _ = 25 * Real.pi ^ 2 / (m : ℝ) ^ 3 + 20000 / (m : ℝ) ^ 4 := by
              rw [abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
        _ ≤ 25 * Real.pi ^ 2 / (m : ℝ) ^ 3 + 20 / (m : ℝ) ^ 3 := by linarith
        _ = (25 * Real.pi ^ 2 + 20) / (m : ℝ) ^ 3 := by ring
    calc
      |-(25 * Real.pi ^ 2 / (m : ℝ) ^ 3) + 20000 / (m : ℝ) ^ 4| * |S|
          ≤ ((25 * Real.pi ^ 2 + 20) / (m : ℝ) ^ 3) * (16 * (m : ℝ) ^ 2) := by gcongr
      _ = 16 * (25 * Real.pi ^ 2 + 20) / (m : ℝ) := by
            field_simp [hm_pos.ne']
  have h_id :
      Real.log Δ - ((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) -
          (-erdosIntegral.re * (Real.pi ^ 2 / 128)) =
        (Real.log Δ - ((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) + (t ^ 2 / 2) * S) -
          ((Real.pi ^ 2 / 128) * ((Real.pi ^ 2 / (m : ℝ) ^ 2) * S) -
            (-(-erdosIntegral.re * (Real.pi ^ 2 / 128)))) -
          (-(25 * Real.pi ^ 2 / (m : ℝ) ^ 3) + 20000 / (m : ℝ) ^ 4) * S := by
    rw [ht_sq_split]
    ring
  rw [h_id]
  have htri :
      |(Real.log Δ - ((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) + (t ^ 2 / 2) * S) -
          ((Real.pi ^ 2 / 128) * ((Real.pi ^ 2 / (m : ℝ) ^ 2) * S) -
            (-(-erdosIntegral.re * (Real.pi ^ 2 / 128)))) -
          (-(25 * Real.pi ^ 2 / (m : ℝ) ^ 3) + 20000 / (m : ℝ) ^ 4) * S| ≤
        |Real.log Δ - ((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) + (t ^ 2 / 2) * S| +
          |(Real.pi ^ 2 / 128) * ((Real.pi ^ 2 / (m : ℝ) ^ 2) * S) -
            (-(-erdosIntegral.re * (Real.pi ^ 2 / 128)))| +
          |(-(25 * Real.pi ^ 2 / (m : ℝ) ^ 3) + 20000 / (m : ℝ) ^ 4) * S| := by
    calc
      |(Real.log Δ - ((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) + (t ^ 2 / 2) * S) -
            ((Real.pi ^ 2 / 128) * ((Real.pi ^ 2 / (m : ℝ) ^ 2) * S) -
              (-(-erdosIntegral.re * (Real.pi ^ 2 / 128)))) -
            (-(25 * Real.pi ^ 2 / (m : ℝ) ^ 3) + 20000 / (m : ℝ) ^ 4) * S|
          ≤ |(Real.log Δ - ((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) + (t ^ 2 / 2) * S) -
                ((Real.pi ^ 2 / 128) * ((Real.pi ^ 2 / (m : ℝ) ^ 2) * S) -
                  (-(-erdosIntegral.re * (Real.pi ^ 2 / 128))))| +
              |(-(25 * Real.pi ^ 2 / (m : ℝ) ^ 3) + 20000 / (m : ℝ) ^ 4) * S| := abs_sub _ _
      _ ≤ |Real.log Δ - ((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) + (t ^ 2 / 2) * S| +
            |(Real.pi ^ 2 / 128) * ((Real.pi ^ 2 / (m : ℝ) ^ 2) * S) -
              (-(-erdosIntegral.re * (Real.pi ^ 2 / 128)))| +
            |(-(25 * Real.pi ^ 2 / (m : ℝ) ^ 3) + 20000 / (m : ℝ) ^ 4) * S| := by
          gcongr
          exact abs_sub _ _
  have hsum_rhs :
      2000 / (m : ℝ) + (Real.pi ^ 2 / 128) * K / (m : ℝ) +
          16 * (25 * Real.pi ^ 2 + 20) / (m : ℝ) =
        (2000 + (Real.pi ^ 2 / 128) * K + 16 * (25 * Real.pi ^ 2 + 20)) / (m : ℝ) := by
    ring
  linarith [h_taylor.trans ht4_bound]

private lemma abs_exp_sub_exp_le {a b : ℝ} (hab : |a - b| ≤ 1) :
    |Real.exp a - Real.exp b| ≤ Real.exp (b + 1) * |a - b| := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
      Real.continuous_exp.continuousOn fun x _ ↦ Real.hasDerivAt_exp x
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    rw [eq_comm, div_eq_iff hne] at hslope
    have heq : Real.exp a - Real.exp b = -(Real.exp c * (b - a)) := by linarith
    rw [heq, abs_neg, abs_mul, abs_of_pos (Real.exp_pos c)]
    have hc_le : Real.exp c ≤ Real.exp (b + 1) := Real.exp_le_exp.mpr (by linarith [hc.2])
    have hba : |b - a| = |a - b| := abs_sub_comm b a
    rw [hba]
    exact mul_le_mul_of_nonneg_right hc_le (abs_nonneg _)
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hgt
      Real.continuous_exp.continuousOn fun x _ ↦ Real.hasDerivAt_exp x
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hgt.ne'
    rw [eq_comm, div_eq_iff hne] at hslope
    rw [hslope, abs_mul, abs_of_pos (Real.exp_pos c)]
    have hc_le : Real.exp c ≤ Real.exp (b + 1) :=
      Real.exp_le_exp.mpr (by linarith [hc.2, (abs_le.mp hab).2])
    exact mul_le_mul_of_nonneg_right hc_le (abs_nonneg _)

/-- **Explicit even-`n` construction asymptotic** (`Proposition 1`, second claim):
for every `m ≥ 1000`, `rootFamilyPoly (deformedVertex m ((2 * m) * tLowerBound m))` is monic of
degree `2 * m` with root-set diameter `2`, and satisfies
`Δ = erdosConst * (2 * m) ^ (2 * m) * (1 + O(1 / m))`. -/
theorem explicit_even_construction_asymptotic :
    ∃ C_err : ℝ, 0 ≤ C_err ∧ ∀ m : ℕ, 1000 ≤ m →
      let f := rootFamilyPoly (deformedVertex m (((2 * m : ℕ) : ℝ) * tLowerBound m))
      f.Monic ∧ f.natDegree = 2 * m ∧ polyRootDiam f = 2 ∧
        |polyDiscrAbs f / ((2 * m : ℝ) ^ (2 * m)) - erdosConst| ≤ C_err / m := by
  obtain ⟨C_log, hC_log0, hC_log⟩ := exists_log_ratio_deformedVertex_bound
  set b : ℝ := -erdosIntegral.re * (Real.pi ^ 2 / 128)
  set M : ℝ := Real.exp (b + C_log) + erdosConst
  have hM_nonneg : 0 ≤ M := by positivity [erdosConst_pos]
  refine ⟨Real.exp (b + 1) * C_log + M * C_log, by positivity, fun m hm ↦ ?_⟩
  dsimp only
  refine ⟨monic_rootFamilyPoly _, natDegree_rootFamilyPoly _,
    polyRootDiam_deformedVertex_eq_two hm, ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hdef_eq :
      deformedVertex m (((2 * m : ℕ) : ℝ) * tLowerBound m) = flowVertex m (tLowerBound m) := by
    ext j
    rw [← flowVertex_eq_deformedVertex, mul_div_cancel_left₀ _ h2m_ne]
  have hΔ_pos :
      0 < polyDiscrAbs (rootFamilyPoly (deformedVertex m (((2 * m : ℕ) : ℝ) * tLowerBound m))) := by
    rw [hdef_eq]
    exact polyDiscrAbs_flowVertex_pos hm (tLowerBound_pos hm).le le_rfl
  have hpow_pos : 0 < (2 * (m : ℝ)) ^ (2 * m) := by positivity
  set r : ℝ :=
    polyDiscrAbs (rootFamilyPoly (deformedVertex m (((2 * m : ℕ) : ℝ) * tLowerBound m))) /
      ((2 * m : ℝ) ^ (2 * m))
  have hr_pos : 0 < r := div_pos hΔ_pos hpow_pos
  have hr_exp : Real.exp (Real.log r) = r := Real.exp_log hr_pos
  have hC_exp : Real.exp b = erdosConst := by
    rw [erdosConst_def]
    dsimp only [b]
    ring_nf
  have hlog_bd : |Real.log r - b| ≤ C_log / m := hC_log m hm
  by_cases hsmall : C_log / m ≤ 1
  · have hab : |Real.log r - b| ≤ 1 := hlog_bd.trans hsmall
    have hexp_bd := abs_exp_sub_exp_le hab
    rw [hr_exp, hC_exp] at hexp_bd
    calc
      |r - erdosConst| ≤ Real.exp (b + 1) * |Real.log r - b| := hexp_bd
      _ ≤ Real.exp (b + 1) * (C_log / m) := by gcongr
      _ = Real.exp (b + 1) * C_log / m := (mul_div_assoc _ _ _).symm
      _ ≤ (Real.exp (b + 1) * C_log + M * C_log) / m := by
            have : 0 ≤ M * C_log / m := by positivity
            rw [add_div]
            linarith
  · push Not at hsmall
    have hlog_lt : Real.log r ≤ b + C_log / m := by linarith [(abs_le.mp hlog_bd).2]
    have hr_le : r ≤ Real.exp (b + C_log / m) := by
      rw [← hr_exp]
      exact Real.exp_le_exp.mpr hlog_lt
    have hm_ge_one : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hdiv_le_C : C_log / m ≤ C_log := div_le_self hC_log0 hm_ge_one
    have hr_le_const : r ≤ Real.exp (b + C_log) :=
      hr_le.trans (Real.exp_le_exp.mpr (by linarith))
    have hdiff_le : |r - erdosConst| ≤ M := by
      calc
        |r - erdosConst| ≤ |r| + |erdosConst| := abs_sub _ _
        _ = r + erdosConst := by
              rw [abs_of_pos hr_pos, abs_of_pos erdosConst_pos]
        _ ≤ Real.exp (b + C_log) + erdosConst := by linarith
    calc
      |r - erdosConst| ≤ M * 1 := by linarith
      _ ≤ M * (C_log / m) := by gcongr
      _ = M * C_log / m := (mul_div_assoc _ _ _).symm
      _ ≤ (Real.exp (b + 1) * C_log + M * C_log) / m := by
            have : 0 ≤ Real.exp (b + 1) * C_log / m := by positivity
            rw [add_div]
            linarith

/-- Along the explicit deformed `2 * m`-gon sequence, `Δ / (2 * m) ^ (2 * m)` converges to
`erdosConst`. -/
theorem tendsto_explicit_even_construction :
    Tendsto
      (fun m : ℕ ↦
        polyDiscrAbs (rootFamilyPoly (deformedVertex m (((2 * m : ℕ) : ℝ) * tLowerBound m))) /
          ((2 * m : ℝ) ^ (2 * m)))
      atTop (𝓝 erdosConst) := by
  obtain ⟨C_err, hC_err0, hC_err⟩ := explicit_even_construction_asymptotic
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdom :
      ∀ᶠ m : ℕ in atTop,
        ‖polyDiscrAbs (rootFamilyPoly (deformedVertex m (((2 * m : ℕ) : ℝ) * tLowerBound m))) /
            ((2 * m : ℝ) ^ (2 * m)) -
          erdosConst‖ ≤
          C_err / (m : ℝ) := by
    refine eventually_atTop.mpr ⟨1000, fun m hm ↦ ?_⟩
    rw [Real.norm_eq_abs]
    exact (hC_err m hm).2.2.2
  have hrhs : Tendsto (fun m : ℕ ↦ C_err / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom hrhs

/-- Lower bound on the `liminf` in `EReal` of `deltaMax (2 * m) / (2 * m) ^ (2 * m)` along even
degrees: `(erdosConst : EReal) ≤ liminf_{m → ∞} deltaMax (2 * m) / (2 * m) ^ (2 * m)`. -/
theorem liminf_deltaMax_even_ge :
    (erdosConst : EReal) ≤
      Filter.liminf
        (fun m : ℕ ↦ ((deltaMax (2 * m) / ((2 * m : ℝ) ^ (2 * m)) : ℝ) : EReal)) atTop := by
  let u : ℕ → EReal := fun m ↦
    ((polyDiscrAbs (rootFamilyPoly (deformedVertex m (((2 * m : ℕ) : ℝ) * tLowerBound m))) /
        ((2 * m : ℝ) ^ (2 * m)) : ℝ) : EReal)
  let v : ℕ → EReal := fun m ↦ ((deltaMax (2 * m) / ((2 * m : ℝ) ^ (2 * m)) : ℝ) : EReal)
  have hu_tendsto : Tendsto u atTop (𝓝 (erdosConst : EReal)) :=
    EReal.tendsto_coe.mpr tendsto_explicit_even_construction
  have huv : ∀ᶠ m : ℕ in atTop, u m ≤ v m := by
    refine eventually_atTop.mpr ⟨1000, fun m hm ↦ ?_⟩
    dsimp only [u, v]
    rw [EReal.coe_le_coe_iff]
    have hle :
        polyDiscrAbs (rootFamilyPoly (deformedVertex m (((2 * m : ℕ) : ℝ) * tLowerBound m))) ≤
          deltaMax (2 * m) :=
      polyDiscrAbs_le_deltaMax (monic_rootFamilyPoly _) (natDegree_rootFamilyPoly _)
        (polyRootDiam_deformedVertex_eq_two hm)
    gcongr
  calc
    (erdosConst : EReal) = Filter.liminf u atTop := hu_tendsto.liminf_eq.symm
    _ ≤ Filter.liminf v atTop := Filter.liminf_le_liminf huv

/-- **Proposition 1** (`prop:lowerBd` of `arXiv:2512.14251`):
for even `n = 2 * m`, `liminf_{m → ∞} Δ_max(2m) / (2m)^{2m} ≥ C > 1.037 > 1` in `EReal`, and there
is an explicit family of monic degree-`2m` polynomials of root-set diameter `2` with
`Δ = C (2m)^{2m} (1 + O(1 / m))`. -/
theorem proposition_1_lower_bound :
    (erdosConst : EReal) ≤
        Filter.liminf
          (fun m : ℕ ↦ ((deltaMax (2 * m) / ((2 * m : ℝ) ^ (2 * m)) : ℝ) : EReal)) atTop ∧
      ((1.037 : ℝ) : EReal) <
        Filter.liminf
          (fun m : ℕ ↦ ((deltaMax (2 * m) / ((2 * m : ℝ) ^ (2 * m)) : ℝ) : EReal)) atTop ∧
      (1 : EReal) <
        Filter.liminf
          (fun m : ℕ ↦ ((deltaMax (2 * m) / ((2 * m : ℝ) ^ (2 * m)) : ℝ) : EReal)) atTop ∧
      ∃ C_err : ℝ, 0 ≤ C_err ∧ ∀ m : ℕ, 1000 ≤ m →
        let f := rootFamilyPoly (deformedVertex m (((2 * m : ℕ) : ℝ) * tLowerBound m))
        f.Monic ∧ f.natDegree = 2 * m ∧ polyRootDiam f = 2 ∧
          |polyDiscrAbs f / ((2 * m : ℝ) ^ (2 * m)) - erdosConst| ≤ C_err / m := by
  refine ⟨liminf_deltaMax_even_ge, ?_, ?_, explicit_even_construction_asymptotic⟩
  · exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr erdosConst_gt_1037) liminf_deltaMax_even_ge
  · exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr one_lt_erdosConst) liminf_deltaMax_even_ge

end MainAsymptotics

end Papers.arxiv_2512_14251
