/-
Copyright (c) 2025 Jacob Kewarth (source paper, CC BY 4.0).
Adapted from "On the Rigidity of the Roots of Power Series with Constrained Coefficients"
(https://arxiv.org/abs/2505.18317), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/).
Modifications: Formalized in Lean 4; provided without warranties of any kind;
no endorsement by the original author is implied.
-/

module

public import Papers.arxiv_2505_18317.DepthProd

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extremal Series Rigidity and Strict Outer Radius Bounds

Formalization of the second half of Section 4.1 (`Sigma_Sets.tex`,
`arXiv:2505.18317v1`, lines 536–634):

1. **Extremal 2-step forcing and Lemma 4.3(1)** (`twoStepSeq_le_one_forces_extremal`,
   `lemma43_part1`, `counterexample_lemma43_part1_simple_root`): conjugate-pair or double-root
   extremal rigidity at `(√M + 1)⁻¹`, plus a counterexample for simple real roots.
2. **Lemma 4.3(2)** (`lemma43_part2`): asymptotic real-root and tail-coefficient forcing `p n k = M`
   for `2 ≤ k ≤ m` when `p n 0 = 1`, `p n 1 = -(2√M + 1)`, and `‖lam₁ n‖, ‖lam₂ n‖ → (√M + 1)⁻¹`.
3. **Lemma 4.3(3)** (`lemma43_part3`, `lemma43_part3_conj`,
   `counterexample_lemma43_part3_negative_real`): asymptotic initial-coefficient forcing for
   distinct roots converging to `+(√M + 1)⁻¹` (or non-real roots with `Re ≥ 0`), plus a
   counterexample for real roots approaching `-(√M + 1)⁻¹`.
4. **Theorem 4.4 (`\label{rho-out}`)**: `not_tendsto_norm_sigmaSet_sdiff_real`,
   `inv_sqrt_maxAbsCoeff_add_one_lt_outerRadius`, and `outerRadius_le_inv_sqrt_add`.

## Main declarations

* `Papers.«arxiv-2505.18317».twoStepSeq_le_one_forces_extremal`,
  `Papers.«arxiv-2505.18317».lemma43_part1`,
  `Papers.«arxiv-2505.18317».counterexample_lemma43_part1_simple_root`.
* `Papers.«arxiv-2505.18317».lemma43_part2`.
* `Papers.«arxiv-2505.18317».lemma43_part3`, `Papers.«arxiv-2505.18317».lemma43_part3_conj`,
  `Papers.«arxiv-2505.18317».counterexample_lemma43_part3_negative_real`.
* `Papers.«arxiv-2505.18317».not_tendsto_norm_sigmaSet_sdiff_real`,
  `Papers.«arxiv-2505.18317».inv_sqrt_maxAbsCoeff_add_one_lt_outerRadius`,
  `Papers.«arxiv-2505.18317».outerRadius_le_inv_sqrt_add`.

For statement notes and counterexamples, see `Papers/arxiv-2505.18317/README.md` (`##
Formalization Notes`).
All theorems in this module depend only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_18317

open Complex Filter Metric Set Topology ConstrainedPowerSeries

section PrivateHelpers

private theorem isBounded_range_of_norm_le_do {α : Type*} [SeminormedAddGroup α]
    {f : ℕ → α} {C : ℝ} (hC : ∀ j, ‖f j‖ ≤ C) : Bornology.IsBounded (Set.range f) :=
  (Metric.isBounded_iff_subset_closedBall (0 : α)).mpr
    ⟨C, by rintro _ ⟨j, rfl⟩; exact mem_closedBall_zero_iff.mpr (hC j)⟩

private theorem isBounded_range_of_isBounded_oneStepSeq_do {p : ℕ → ℂ} {r : ℂ}
    (hq : Bornology.IsBounded (Set.range (oneStepSeq p r))) :
    Bornology.IsBounded (Set.range p) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hq
  let C : ℝ := max R 0
  have hC : ∀ j, ‖oneStepSeq p r j‖ ≤ C := fun j ↦
    (mem_closedBall_zero_iff.mp (hR ⟨j, rfl⟩)).trans (le_max_left R 0)
  refine isBounded_range_of_norm_le_do (C := max C (C + ‖r‖ * C)) fun j ↦ ?_
  cases j with
  | zero => rw [← oneStepSeq_zero p r]; exact (hC 0).trans (le_max_left _ _)
  | succ j =>
      rw [eq_sub_mul_oneStepSeq p r j]
      exact ((norm_sub_le _ _).trans_eq (by rw [norm_mul])).trans
        ((add_le_add (hC (j + 1)) (mul_le_mul_of_nonneg_left (hC j) (norm_nonneg r))).trans
          (le_max_right _ _))

private lemma twoStepSeq_ofReal_eq_oneStepSeq_oneStepSeq_do (p : ℕ → ℝ) (lam : ℂ) (j : ℕ) :
    ((twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) j : ℝ) : ℂ) =
      oneStepSeq (oneStepSeq (fun k ↦ (p k : ℂ)) lam⁻¹) (starRingEnd ℂ lam)⁻¹ j := by
  have hmap := (twoStepSeq_map Complex.ofRealHom p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) j).symm
  simp only [Complex.ofRealHom_eq_coe] at hmap
  have hadd : lam⁻¹ + (starRingEnd ℂ lam)⁻¹ = ((2 * (lam⁻¹).re : ℝ) : ℂ) := by
    rw [← map_inv₀ (starRingEnd ℂ), Complex.add_conj]
  have hmul : lam⁻¹ * (starRingEnd ℂ lam)⁻¹ = ((‖lam‖⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [← map_inv₀ (starRingEnd ℂ), Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_inv]
  rw [hmap, ← hadd, ← hmul]
  exact (oneStepSeq_oneStepSeq_eq_twoStepSeq (fun k ↦ (p k : ℂ)) lam⁻¹
    (starRingEnd ℂ lam)⁻¹ j).symm

private lemma tsum_ofReal_at_ofReal (p : ℕ → ℝ) (x : ℝ) :
    (∑' j : ℕ, (p j : ℂ) * (x : ℂ) ^ j) = ((∑' j : ℕ, p j * x ^ j : ℝ) : ℂ) := by
  have hc : (fun j : ℕ ↦ (p j : ℂ) * (x : ℂ) ^ j) = fun j : ℕ ↦ ((p j * x ^ j : ℝ) : ℂ) :=
    funext fun j ↦ by push_cast; rfl
  rw [hc, Complex.ofReal_tsum]

private lemma tsum_const_mul_ofReal_eq_zero {p : ℕ → ℝ} {z : ℂ} (c : ℝ)
    (hroot : ∑' j : ℕ, (p j : ℂ) * z ^ j = 0) :
    ∑' j : ℕ, ((c * p j : ℝ) : ℂ) * z ^ j = 0 := by
  have hc : (fun j : ℕ ↦ ((c * p j : ℝ) : ℂ) * z ^ j) = fun j : ℕ ↦ (c : ℂ) * ((p j : ℂ) * z ^ j) :=
    funext fun j ↦ by push_cast; ring
  rw [hc, tsum_mul_left, hroot, mul_zero]

private lemma tsum_tail_ge_two_eq (M : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' j : ℕ, (M : ℂ) * z ^ (j + 2) = (M : ℂ) * z ^ 2 * (1 - z)⁻¹ := by
  have hc : (fun j : ℕ ↦ (M : ℂ) * z ^ (j + 2)) = fun j : ℕ ↦ ((M : ℂ) * z ^ 2) * z ^ j :=
    funext fun j ↦ by rw [pow_add]; ring
  rw [hc, tsum_mul_left, tsum_geometric_of_norm_lt_one hz]

private lemma norm_tsum_tail_ge_two_le {p : ℕ → ℝ} {M : ℝ} (hM : ∀ j, |p j| ≤ M)
    (_hM0 : 0 ≤ M) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖∑' j : ℕ, (p (j + 2) : ℂ) * z ^ (j + 2)‖ ≤ M * ‖z‖ ^ 2 / (1 - ‖z‖) := by
  have hgeom : Summable (fun j : ℕ ↦ (M * ‖z‖ ^ 2) * ‖z‖ ^ j) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (M * ‖z‖ ^ 2)
  have hterm : ∀ j : ℕ, ‖(p (j + 2) : ℂ) * z ^ (j + 2)‖ ≤ (M * ‖z‖ ^ 2) * ‖z‖ ^ j := fun j ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, pow_add]
    calc |p (j + 2)| * (‖z‖ ^ j * ‖z‖ ^ 2) ≤ M * (‖z‖ ^ j * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (hM _) (by positivity)
      _ = (M * ‖z‖ ^ 2) * ‖z‖ ^ j := by ring
  have hnorm_sum := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  calc ‖∑' j : ℕ, (p (j + 2) : ℂ) * z ^ (j + 2)‖
        ≤ ∑' j : ℕ, ‖(p (j + 2) : ℂ) * z ^ (j + 2)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' j : ℕ, (M * ‖z‖ ^ 2) * ‖z‖ ^ j := hnorm_sum.tsum_le_tsum hterm hgeom
    _ = (M * ‖z‖ ^ 2) * (1 - ‖z‖)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg z) hz]
    _ = M * ‖z‖ ^ 2 / (1 - ‖z‖) := div_eq_mul_inv _ _

private lemma summable_shift2_ofReal_powerSeries {q : ℕ → ℝ} {B : ℝ} (hB : ∀ j, |q j| ≤ B)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun j : ℕ ↦ ((q (j + 2) : ℝ) : ℂ) * (x : ℂ) ^ (j + 2)) := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hx0]; exact hx1
  have h0 : Summable (fun j : ℕ ↦ ((q (j + 2) : ℝ) : ℂ) * (x : ℂ) ^ j) :=
    summable_powerSeries_of_norm_le (p := fun j ↦ ((q (j + 2) : ℝ) : ℂ)) (M := B)
      (fun j ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hB (j + 2)) hx_norm
  exact (h0.mul_left ((x : ℂ) ^ 2)).congr fun j ↦ by rw [pow_add]; ring

private lemma summable_shift2_sub_of_abs_le {q : ℕ → ℝ} {M x : ℝ} (hq : ∀ j, |q j| ≤ M)
    (hx0 : 0 ≤ x) (hx1 : x < 1) : Summable (fun j : ℕ ↦ (M - q (j + 2)) * x ^ (j + 2)) := by
  have hs := summable_shift2_ofReal_powerSeries (q := fun j ↦ M - q j) (B := 2 * M)
    (fun j ↦ by have habs := abs_le.mp (hq j); rw [abs_of_nonneg (by linarith)]; linarith) hx0 hx1
  exact Complex.summable_ofReal.mp (hs.congr fun j ↦ by push_cast; rfl)

private lemma isNormalized_symmetric_seven {a M : ℝ} (ha1 : 1 < a) (haM : a < M) :
    let S : Set ℝ := {-M, -a, -1, 0, 1, a, M}
    IsNormalizedCoeffSet S ∧ IsSymmetricCoeffSet S ∧ maxAbsCoeff S = M := by
  intro S
  have hfin : S.Finite :=
    ((((((Set.finite_singleton M).insert a).insert 1).insert 0).insert (-1)).insert
      (-a)).insert (-M)
  have hnormS : IsNormalizedCoeffSet S := by
    refine ⟨hfin, ⟨1, by simp [S]⟩, by simp [S], ?_⟩
    rintro s hs hne; simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with h | h | h | h | h | h | h
    · rw [h, abs_neg, abs_of_pos (by linarith)]; linarith
    · rw [h, abs_neg, abs_of_pos (by linarith)]; linarith
    · rw [h]; norm_num
    · exact absurd h hne
    · rw [h]; norm_num
    · rw [h, abs_of_pos (by linarith)]; linarith
    · rw [h, abs_of_pos (by linarith)]; linarith
  have hsymS : IsSymmetricCoeffSet S := by
    rw [isSymmetricCoeffSet_iff]; intro x
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro (h | h | h | h | h | h | h) <;>
      first | left; linarith | right; left; linarith | right; right; left; linarith |
        right; right; right; left; linarith | right; right; right; right; left; linarith |
        right; right; right; right; right; left; linarith |
        right; right; right; right; right; right; linarith
  have hmax : maxAbsCoeff S = M := by
    apply le_antisymm
    · refine (maxAbsCoeff_le_iff hfin.isBounded (by linarith)).mpr fun s hs ↦ ?_
      rw [Real.norm_eq_abs]
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with h | h | h | h | h | h | h
      · rw [h, abs_neg, abs_of_pos (by linarith)]
      · rw [h, abs_neg, abs_of_pos (by linarith)]; linarith
      · rw [h]; norm_num; linarith
      · rw [h]; norm_num; linarith
      · rw [h]; norm_num; linarith
      · rw [h, abs_of_pos (by linarith)]; linarith
      · rw [h, abs_of_pos (by linarith)]
    · simpa [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < M)] using
        norm_le_maxAbsCoeff_of_finite hfin (show M ∈ S by simp [S])
  exact ⟨hnormS, hsymS, hmax⟩

private lemma inv_sqrt_add_one_facts {S : Set ℝ} (hS : IsNormalizedCoeffSet S) :
    1 ≤ maxAbsCoeff S ∧ 0 < Real.sqrt (maxAbsCoeff S) ∧
      0 < (Real.sqrt (maxAbsCoeff S) + 1)⁻¹ ∧ (Real.sqrt (maxAbsCoeff S) + 1)⁻¹ < 1 ∧
      (((Real.sqrt (maxAbsCoeff S) + 1)⁻¹)⁻¹ - 1) ^ 2 = maxAbsCoeff S := by
  have hM1 : 1 ≤ maxAbsCoeff S := one_le_maxAbsCoeff_of_isNormalizedCoeffSet hS
  have hsqrt_pos : 0 < Real.sqrt (maxAbsCoeff S) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨hM1, hsqrt_pos, inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith), ?_⟩
  rw [inv_inv, add_sub_cancel_right, Real.sq_sqrt (by linarith)]

private lemma extremal_identities {M : ℝ} (hM0 : 0 ≤ M) :
    let r₀ : ℝ := (Real.sqrt M + 1)⁻¹
    (2 * Real.sqrt M + 1) * r₀ - 1 = Real.sqrt M / (Real.sqrt M + 1) ∧
      M * r₀ ^ 2 / (1 - r₀) = Real.sqrt M / (Real.sqrt M + 1) := by
  intro r₀
  have hne : Real.sqrt M + 1 ≠ 0 := by linarith [Real.sqrt_nonneg M]
  have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0
  have h1 : (2 * Real.sqrt M + 1) * r₀ - 1 = Real.sqrt M / (Real.sqrt M + 1) := by
    dsimp only [r₀]; field_simp [hne]; ring
  have h1r : 1 - r₀ = Real.sqrt M / (Real.sqrt M + 1) := by
    dsimp only [r₀]; field_simp [hne]; ring
  refine ⟨h1, ?_⟩
  rcases eq_or_lt_of_le hM0 with rfl | hMpos
  · simp
  · have hsp : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
    dsimp only [r₀]; rw [h1r]; field_simp [hne, hsp]; linear_combination -hsq

private lemma norm_sq_one_sub_ofReal_mul (A : ℝ) (z : ℂ) :
    ‖1 - (A : ℂ) * z‖ ^ 2 = (A * ‖z‖ - 1) ^ 2 + 2 * A * (‖z‖ - z.re) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    sub_im, one_im, mul_im, zero_sub]
  have hre_im : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  linear_combination A ^ 2 * hre_im

private lemma norm_sq_sub_ofReal (z : ℂ) (r : ℝ) :
    ‖z - (r : ℂ)‖ ^ 2 = (‖z‖ - r) ^ 2 + 2 * r * (‖z‖ - z.re) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
  have hre_im : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  nlinarith

private lemma sign_normalize_seq {S : Set ℝ} (hsym : IsSymmetricCoeffSet S)
    {p : ℕ → ℝ} (hp : ∀ j, p j ∈ S) (hp0 : |p 0| = 1) :
    ∃ c ∈ ({-1, 1} : Set ℝ), c * p 0 = 1 ∧ ∀ j, c * p j ∈ S := by
  classical
  let c : ℝ := if p 0 = 1 then 1 else -1
  refine ⟨c, by dsimp only [c]; split_ifs <;> simp, ?_, fun j ↦ ?_⟩
  · dsimp only [c]; rcases (abs_eq zero_le_one).mp hp0 with h1 | hm1
    · simp [h1]
    · simp [hm1]; norm_num
  · dsimp only [c]; split_ifs
    · simpa using hp j
    · simpa using neg_mem_of_isSymmetricCoeffSet hsym (hp j)

private lemma exists_pos_margin_of_finite {T : Set ℝ} (hT : T.Finite)
    (hpos : ∀ x ∈ T, 0 < x) : ∃ δ > 0, ∀ x ∈ T, δ ≤ x := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, fun _ h ↦ False.elim h⟩
  · refine ⟨hT.toFinset.min' (hT.toFinset_nonempty.mpr hne), ?_, fun x hx ↦
      Finset.min'_le _ _ (hT.mem_toFinset.mpr hx)⟩
    exact hpos _ ((hT.mem_toFinset).mp (Finset.min'_mem _ (hT.toFinset_nonempty.mpr hne)))

private theorem tendsto_tsum_ofReal_at_ofReal_of_root_tendsto {p : ℕ → ℕ → ℝ} {M r₀ : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ n j, |p n j| ≤ M) (hr₀_nonneg : 0 ≤ r₀) (hr₀_lt : r₀ < 1)
    {lam : ℕ → ℂ} (hroot : ∀ n, ∑' j, (p n j : ℂ) * (lam n) ^ j = 0)
    (hlim : Tendsto lam atTop (𝓝 (r₀ : ℂ))) :
    Tendsto (fun n ↦ ∑' j : ℕ, p n j * r₀ ^ j) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨R, hR_gt, hR_lt⟩ := exists_between hr₀_lt
  have hR_pos : 0 < R := hr₀_nonneg.trans_lt hR_gt
  have htail_lim : Tendsto (fun N : ℕ ↦ 2 * M * R ^ (N + 1) / (1 - R)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ (2 * M * R / (1 - R)) * R ^ N) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hR_pos.le hR_lt)
    exact h0.congr fun N ↦ by rw [pow_succ]; ring
  obtain ⟨N, hN⟩ := (htail_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))).exists
  have hfin_lim : ∀ K : ℕ, Tendsto
      (fun n ↦ ∑ j ∈ Finset.range K, M * ‖(r₀ : ℂ) ^ j - (lam n) ^ j‖) atTop (𝓝 0) := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
        have hterm : Tendsto (fun n ↦ M * ‖(r₀ : ℂ) ^ K - (lam n) ^ K‖) atTop (𝓝 0) := by
          have h := (tendsto_const_nhds (x := M)).mul
            (((tendsto_const_nhds (x := (r₀ : ℂ) ^ K)).sub (hlim.pow K)).norm)
          simpa only [sub_self, norm_zero, mul_zero] using h
        simpa only [Finset.sum_range_succ, add_zero] using ih.add hterm
  have hnorm_lim : Tendsto (fun n ↦ ‖lam n‖) atTop (𝓝 r₀) := by
    simpa only [Function.comp_def, Complex.norm_real, Real.norm_of_nonneg hr₀_nonneg] using
      continuous_norm.continuousAt.tendsto.comp hlim
  filter_upwards [hnorm_lim.eventually (gt_mem_nhds hR_gt),
    (hfin_lim (N + 1)).eventually (gt_mem_nhds (by positivity : 0 < ε / 2))] with n hz_lt_R hfin_lt
  have hr₀_norm_le : ‖(r₀ : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr₀_nonneg]; exact hR_gt.le
  let T₁ : ℂ := (∑' j : ℕ, (p n j : ℂ) * (r₀ : ℂ) ^ j) -
    ∑ j ∈ Finset.range (N + 1), (p n j : ℂ) * (r₀ : ℂ) ^ j
  let T₂ : ℂ := (∑' j : ℕ, (p n j : ℂ) * (lam n) ^ j) -
    ∑ j ∈ Finset.range (N + 1), (p n j : ℂ) * (lam n) ^ j
  let F : ℂ := ∑ j ∈ Finset.range (N + 1), (p n j : ℂ) * ((r₀ : ℂ) ^ j - (lam n) ^ j)
  have hdiff : ((∑' j : ℕ, p n j * r₀ ^ j : ℝ) : ℂ) = T₁ - T₂ + F := by
    dsimp only [T₁, T₂, F]
    rw [← tsum_ofReal_at_ofReal, hroot n]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
  have ht1 : ‖T₁‖ ≤ M * R ^ (N + 1) / (1 - R) :=
    norm_tsum_pow_sub_partialSum_le (p := fun j ↦ (p n j : ℂ)) (M := M)
      (fun j ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hM n j) hM0 hr₀_norm_le hR_lt N
  have ht2 : ‖T₂‖ ≤ M * R ^ (N + 1) / (1 - R) :=
    norm_tsum_pow_sub_partialSum_le (p := fun j ↦ (p n j : ℂ)) (M := M)
      (fun j ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hM n j) hM0 hz_lt_R.le hR_lt N
  have hfin_le : ‖F‖ ≤ ∑ j ∈ Finset.range (N + 1), M * ‖(r₀ : ℂ) ^ j - (lam n) ^ j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM n j) (norm_nonneg _)
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
  calc ‖T₁ - T₂ + F‖ ≤ (‖T₁‖ + ‖T₂‖) + ‖F‖ :=
          by linarith [norm_add_le (T₁ - T₂) F, norm_sub_le T₁ T₂]
    _ < (M * R ^ (N + 1) / (1 - R) + M * R ^ (N + 1) / (1 - R)) + ε / 2 :=
          add_lt_add_of_le_of_lt (add_le_add ht1 ht2) (hfin_le.trans_lt hfin_lt)
    _ = 2 * M * R ^ (N + 1) / (1 - R) + ε / 2 := by ring
    _ < ε / 2 + ε / 2 := by linarith [hN]
    _ = ε := add_halves ε

private theorem exists_subseq_limit_of_tendsto_norm {S : Set ℝ} (hS : S.Finite)
    {p : ℕ → ℕ → ℝ} (hp : ∀ n j, p n j ∈ S) {w : ℕ → ℂ} {r₀ : ℝ}
    (hr₀_lt : r₀ < 1) (hw_norm : Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 r₀)) :
    ∃ (φ : ℕ → ℕ) (p_lim : ℕ → ℝ) (w_lim : ℂ),
      StrictMono φ ∧ (∀ j, p_lim j ∈ S) ∧ (∀ j, ∀ᶠ k in atTop, p (φ k) j = p_lim j) ∧
      Tendsto (w ∘ φ) atTop (𝓝 w_lim) ∧ ‖w_lim‖ = r₀ := by
  have : Finite S := hS
  have : CompactSpace S := Finite.compactSpace
  have : CompactSpace (ℕ → S) := Pi.compactSpace
  let pS : ℕ → (ℕ → S) := fun n j ↦ ⟨p n j, hp n j⟩
  obtain ⟨pS_lim, _, ψ₁, hψ₁_mono, hψ₁_lim⟩ :=
    isCompact_univ.isSeqCompact (fun n ↦ Set.mem_univ (pS n))
  let p_lim : ℕ → ℝ := fun j ↦ (pS_lim j : ℝ)
  have hp_coord : ∀ j, ∀ᶠ k in atTop, p (ψ₁ k) j = p_lim j := fun j ↦ by
    have h1 := ((continuous_apply j).tendsto pS_lim).comp hψ₁_lim
    exact (h1.eventually ((isOpen_discrete ({pS_lim j} : Set S)).mem_nhds rfl)).mono fun k hk ↦
      congrArg Subtype.val hk
  obtain ⟨R, hR_gt, _⟩ := exists_between hr₀_lt
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((hw_norm.comp hψ₁_mono.tendsto_atTop).eventually (gt_mem_nhds hR_gt))
  obtain ⟨w_lim, _, ψ₂, hψ₂_mono, hψ₂_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) R).isSeqCompact fun k ↦
      mem_closedBall_zero_iff.mpr (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).le
  let φ : ℕ → ℕ := fun m ↦ ψ₁ (ψ₂ m + N₀)
  have hφ_mono : StrictMono φ := hψ₁_mono.comp ((strictMono_id.add_const N₀).comp hψ₂_mono)
  have hp_final : ∀ j, ∀ᶠ m in atTop, p (φ m) j = p_lim j := fun j ↦
    ((tendsto_add_atTop_nat N₀).comp hψ₂_mono.tendsto_atTop).eventually (hp_coord j)
  have hw_lim_norm : ‖w_lim‖ = r₀ := tendsto_nhds_unique
    (continuous_norm.continuousAt.tendsto.comp hψ₂_lim) (hw_norm.comp hφ_mono.tendsto_atTop)
  exact ⟨φ, p_lim, w_lim, hφ_mono, fun j ↦ (pS_lim j).2, hp_final, hψ₂_lim, hw_lim_norm⟩

private theorem abs_twoStepSeq_le_one_of_subseq_limit {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    {p : ℕ → ℕ → ℝ} (hp : ∀ m j, p m j ∈ S) (hp0 : ∀ m, p m 0 ≠ 0)
    {p_lim : ℕ → ℝ} (hp_coord : ∀ j, ∀ᶠ m in atTop, p m j = p_lim j)
    {w : ℕ → ℂ} (hball : ∀ m, w m ∈ Metric.ball (0 : ℂ) 1) (him : ∀ m, (w m).im ≠ 0)
    (hroot : ∀ m, ∑' j, (p m j : ℂ) * (w m) ^ j = 0)
    {w_lim : ℂ} (hw_lim : Tendsto w atTop (𝓝 w_lim))
    (hw_norm : ‖w_lim‖ = (Real.sqrt (maxAbsCoeff S) + 1)⁻¹) :
    ∀ j, |twoStepSeq p_lim (2 * (w_lim⁻¹).re) (‖w_lim‖⁻¹ ^ 2) j| ≤ 1 := by
  obtain ⟨hM1, _, hr₀_pos, _, hsqrt_sq⟩ := inv_sqrt_add_one_facts hS
  have hw_lim_ne : w_lim ≠ 0 := norm_ne_zero_iff.mp (hw_norm.symm ▸ hr₀_pos.ne')
  have hw_norm_lim : Tendsto (fun m ↦ ‖w m‖) atTop (𝓝 (Real.sqrt (maxAbsCoeff S) + 1)⁻¹) := by
    have h := continuous_norm.continuousAt.tendsto.comp hw_lim; rwa [hw_norm] at h
  intro j
  have ha_lim : Tendsto (fun m ↦ 2 * ((w m)⁻¹).re) atTop (𝓝 (2 * (w_lim⁻¹).re)) :=
    tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp (hw_lim.inv₀ hw_lim_ne))
  have hb_lim : Tendsto (fun m ↦ ‖w m‖⁻¹ ^ 2) atTop (𝓝 (‖w_lim‖⁻¹ ^ 2)) :=
    ((continuous_norm.continuousAt.tendsto.comp hw_lim).inv₀
      (norm_ne_zero_iff.mpr hw_lim_ne)).pow 2
  have hrec_lim : Tendsto (fun m ↦ twoStepSeq (p m) (2 * ((w m)⁻¹).re) (‖w m‖⁻¹ ^ 2) j)
      atTop (𝓝 (twoStepSeq p_lim (2 * (w_lim⁻¹).re) (‖w_lim‖⁻¹ ^ 2) j)) := by
    induction j using Nat.strong_induction_on with
    | ind n ih =>
        match n with
        | 0 => exact tendsto_const_nhds.congr' ((hp_coord 0).mono fun m hm ↦ by simp [hm])
        | 1 =>
            have hp1_lim := tendsto_const_nhds.congr' ((hp_coord 1).mono fun _ h ↦ h.symm)
            exact (hp1_lim.add (ha_lim.mul (ih 0 (by omega)))).congr fun m ↦ by
              simp [twoStepSeq_one]
        | k + 2 =>
            have hpk_lim := tendsto_const_nhds.congr' ((hp_coord (k + 2)).mono fun _ h ↦ h.symm)
            exact ((hpk_lim.add (ha_lim.mul (ih (k + 1) (by omega)))).sub
              (hb_lim.mul (ih k (by omega)))).congr fun m ↦ by simp [twoStepSeq_succ_succ]
  have hthr_lim : Tendsto (fun m ↦ maxAbsCoeff S / (‖w m‖⁻¹ - 1) ^ 2) atTop (𝓝 1) := by
    have hsq := ((hw_norm_lim.inv₀ hr₀_pos.ne').sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2
    rw [hsqrt_sq] at hsq
    have hdiv := (tendsto_const_nhds (x := maxAbsCoeff S)).div hsq (by linarith : maxAbsCoeff S ≠ 0)
    rwa [div_self (by linarith)] at hdiv
  refine le_of_tendsto_of_tendsto (continuous_abs.continuousAt.tendsto.comp hrec_lim)
    hthr_lim (Eventually.of_forall fun m ↦ ?_)
  exact abs_twoStepSeq_le_div_of_tsum_eq_zero_of_im_or_deriv
    (fun k ↦ by simpa [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite (hp m k))
    (hp0 m) (hball m) (hroot m) (Or.inl (him m)) j

private lemma tsum_ofReal_extremal_decomp {M : ℝ} (hM0 : 0 ≤ M) {q : ℕ → ℝ}
    (hqM : ∀ j, |q j| ≤ M) (hq0 : q 0 = 1) (hq1 : q 1 = -(2 * Real.sqrt M + 1))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑' j : ℕ, q j * x ^ j =
      (1 - (Real.sqrt M + 1) * x) ^ 2 / (1 - x) - ∑' j : ℕ, (M - q (j + 2)) * x ^ (j + 2) := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hx0]; exact hx1
  have hsum_q : Summable (fun j : ℕ ↦ (q j : ℂ) * (x : ℂ) ^ j) :=
    summable_powerSeries_of_norm_le (p := fun j ↦ (q j : ℂ)) (M := M)
      (fun j ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hqM j) hx_norm
  have hsum_d : Summable (fun j : ℕ ↦ ((M - q (j + 2) : ℝ) : ℂ) * (x : ℂ) ^ (j + 2)) :=
    (Complex.summable_ofReal.mpr (summable_shift2_sub_of_abs_le hqM hx0 hx1)).congr fun j ↦ by
      push_cast; rfl
  have hsum_m : Summable (fun j : ℕ ↦ (M : ℂ) * (x : ℂ) ^ (j + 2)) :=
    summable_shift2_ofReal_powerSeries (q := fun _ ↦ M) (B := M)
      (fun _ ↦ by rw [abs_of_nonneg hM0]) hx0 hx1
  have hhead : ∑ j ∈ Finset.range 2, (q j : ℂ) * (x : ℂ) ^ j =
      1 - ((2 * Real.sqrt M + 1 : ℝ) : ℂ) * (x : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, hq0, hq1,
      pow_zero, mul_one, pow_one, Complex.ofReal_one, Complex.ofReal_neg]; ring
  have htail : ∑' j : ℕ, (q (j + 2) : ℂ) * (x : ℂ) ^ (j + 2) =
      (∑' j : ℕ, (M : ℂ) * (x : ℂ) ^ (j + 2)) -
        ∑' j : ℕ, ((M - q (j + 2) : ℝ) : ℂ) * (x : ℂ) ^ (j + 2) := by
    rw [← hsum_m.tsum_sub hsum_d]; refine tsum_congr fun j ↦ ?_; push_cast; ring
  have h1x_c : (1 : ℂ) - (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 : ℝ) - x ≠ 0)
  have hsq_c : ((Real.sqrt M : ℝ) : ℂ) ^ 2 = (M : ℂ) := by exact_mod_cast Real.sq_sqrt hM0
  have hc_eq : ∑' j : ℕ, (q j : ℂ) * (x : ℂ) ^ j =
      (((1 - (Real.sqrt M + 1) * x) ^ 2 / (1 - x) -
        ∑' j : ℕ, (M - q (j + 2)) * x ^ (j + 2) : ℝ) : ℂ) := by
    rw [← hsum_q.sum_add_tsum_nat_add 2, hhead, htail, tsum_tail_ge_two_eq M hx_norm]
    have hd_real : ∑' j : ℕ, ((M - q (j + 2) : ℝ) : ℂ) * (x : ℂ) ^ (j + 2) =
        ((∑' j : ℕ, (M - q (j + 2)) * x ^ (j + 2) : ℝ) : ℂ) := by
      have hc : (fun j : ℕ ↦ ((M - q (j + 2) : ℝ) : ℂ) * (x : ℂ) ^ (j + 2)) =
          fun j : ℕ ↦ (((M - q (j + 2)) * x ^ (j + 2) : ℝ) : ℂ) := funext fun j ↦ by push_cast; rfl
      rw [hc, Complex.ofReal_tsum]
    rw [hd_real]; push_cast; field_simp [h1x_c]; linear_combination -(x : ℂ) ^ 2 * hsq_c
  rw [tsum_ofReal_at_ofReal] at hc_eq; exact Complex.ofReal_injective hc_eq

end PrivateHelpers

section Lemma43Part1

/-- **Extremal 2-step sequence forcing**: if `S` is a normalized real coefficient set, `p : ℕ → ℝ`
takes values in `S` with `p 0 = 1`, `lam` has `‖lam‖ = (Real.sqrt (maxAbsCoeff S) + 1)⁻¹` and
`0 ≤ lam.re`, and `|twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) j| ≤ 1` for all `j`, then
`lam = (((Real.sqrt (maxAbsCoeff S) + 1)⁻¹ : ℝ) : ℂ)`,
`p 1 = -(2 * Real.sqrt (maxAbsCoeff S) + 1)`, and `p j = maxAbsCoeff S` for all `j ≥ 2`. -/
theorem twoStepSeq_le_one_forces_extremal {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    {p : ℕ → ℝ} (hp : ∀ j, p j ∈ S) (hp0 : p 0 = 1)
    {lam : ℂ} (hnorm : ‖lam‖ = (Real.sqrt (maxAbsCoeff S) + 1)⁻¹) (hre : 0 ≤ lam.re)
    (hq : ∀ j, |twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) j| ≤ 1) :
    lam = (((Real.sqrt (maxAbsCoeff S) + 1)⁻¹ : ℝ) : ℂ) ∧
      p 1 = -(2 * Real.sqrt (maxAbsCoeff S) + 1) ∧ ∀ j, 2 ≤ j → p j = maxAbsCoeff S := by
  let M : ℝ := maxAbsCoeff S
  obtain ⟨hM1, hsqrt_pos, _, _, _⟩ := inv_sqrt_add_one_facts hS
  have hlam_inv_norm : ‖lam‖⁻¹ = Real.sqrt M + 1 := by rw [hnorm, inv_inv]
  have hr1 : 1 < ‖lam⁻¹‖ := by rw [norm_inv, hlam_inv_norm]; linarith
  have hr2 : 1 < ‖(starRingEnd ℂ lam)⁻¹‖ := by simpa only [norm_inv, Complex.norm_conj] using hr1
  have hnorm2 : ‖(starRingEnd ℂ lam)⁻¹‖ = ‖lam‖⁻¹ := by rw [norm_inv, Complex.norm_conj]
  have hsqrt_sq : (‖lam‖⁻¹ - 1) ^ 2 = M := by
    rw [hlam_inv_norm, add_sub_cancel_right, Real.sq_sqrt (by linarith)]
  let q₁ : ℕ → ℂ := oneStepSeq (fun m ↦ (p m : ℂ)) lam⁻¹
  let q₂ : ℕ → ℂ := oneStepSeq q₁ (starRingEnd ℂ lam)⁻¹
  let u : ℕ → ℝ := twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2)
  have hq₂_eq : ∀ j, q₂ j = (u j : ℂ) := fun j ↦
    (twoStepSeq_ofReal_eq_oneStepSeq_oneStepSeq_do p lam j).symm
  have hq₂_bdd : Bornology.IsBounded (Set.range q₂) := isBounded_range_of_norm_le_do fun j ↦ by
    rw [hq₂_eq j, Complex.norm_real, Real.norm_eq_abs]; exact hq j
  have hq₁_bdd := isBounded_range_of_isBounded_oneStepSeq_do hq₂_bdd
  have hp_c_bdd := isBounded_range_of_isBounded_oneStepSeq_do hq₁_bdd
  have hroot_p : ∑' m, (p m : ℂ) * (1 / lam⁻¹) ^ m = 0 :=
    (tsum_inv_eq_zero_iff_isBounded_oneStepSeq hp_c_bdd hr1).mpr hq₁_bdd
  have hroot_q₁ : ∑' m, q₁ m * (1 / (starRingEnd ℂ lam)⁻¹) ^ m = 0 :=
    (tsum_inv_eq_zero_iff_isBounded_oneStepSeq hq₁_bdd hr2).mpr hq₂_bdd
  have hq₁_le : ∀ m, ‖q₁ m‖ ≤ M / (‖lam‖⁻¹ - 1) := fun m ↦ by
    simpa only [norm_inv] using norm_oneStepSeq_le_div_of_tsum_inv_eq_zero
      (fun k ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using
        norm_le_maxAbsCoeff_of_finite hS.finite (hp k)) hr1 hroot_p m
  have hq₂_zero : ‖q₂ 0‖ = (M / (‖lam‖⁻¹ - 1)) / (‖(starRingEnd ℂ lam)⁻¹‖ - 1) := by
    have h1 : ‖q₂ 0‖ = 1 := by simp [q₂, q₁, hp0]
    have h2 : (M / (‖lam‖⁻¹ - 1)) / (‖(starRingEnd ℂ lam)⁻¹‖ - 1) = 1 := by
      rw [hnorm2, div_div, ← sq, hsqrt_sq, div_self (by linarith)]
    rw [h1, h2]
  have hforce := norm_oneStepSeq_eq_and_norm_coeff_eq_of_eq_div hq₁_le hr2 hroot_q₁ hq₂_zero
  have hu_abs : ∀ k, |u k| = 1 := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [u, hp0]
    · have hk_eq : ‖q₂ k‖ = (M / (‖lam‖⁻¹ - 1)) / (‖(starRingEnd ℂ lam)⁻¹‖ - 1) := (hforce k hk).1
      rw [hq₂_eq k, Complex.norm_real, Real.norm_eq_abs, hnorm2, div_div, ← sq, hsqrt_sq,
        div_self (by linarith)] at hk_eq
      exact hk_eq
  let a : ℝ := 2 * (lam⁻¹).re; let b : ℝ := ‖lam‖⁻¹ ^ 2
  have ha_nonneg : 0 ≤ a := by
    dsimp only [a]; rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    exact mul_nonneg zero_le_two (div_nonneg hre (sq_nonneg ‖lam‖))
  have hb_eq : b = M + 2 * Real.sqrt M + 1 := by
    dsimp only [b]; rw [hlam_inv_norm, add_sq, Real.sq_sqrt (by linarith)]; ring
  have hp_le_M : ∀ j, p j ≤ M := fun j ↦ (le_abs_self (p j)).trans
    (by simpa [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite (hp j))
  have hu_one : ∀ k, u k = 1 := by
    intro k; induction k with
    | zero => simp [u, hp0]
    | succ k ih =>
        rcases (abs_eq zero_le_one).mp (hu_abs (k + 1)) with h1 | hm1
        · exact h1
        · exfalso
          have hu2 : u (k + 2) = p (k + 2) - a - b := by
            have hrec : u (k + 2) = p (k + 2) + a * u (k + 1) - b * u k := twoStepSeq_succ_succ ..
            rw [hrec, ih, hm1]; ring
          have hge : -1 ≤ u (k + 2) := (abs_le.mp (hu_abs (k + 2)).le).1
          linarith [hp_le_M (k + 2)]
  have hu2_eq : p 2 + a - b = 1 := by
    have h2 : u 2 = p 2 + a * u 1 - b * u 0 := twoStepSeq_succ_succ ..
    rw [hu_one 2, hu_one 1, hu_one 0] at h2; linarith
  have ha_ge : 2 * Real.sqrt M + 2 ≤ a := by linarith [hp_le_M 2]
  have ha_le : a ≤ 2 * Real.sqrt M + 2 := by
    dsimp only [a]
    have hre_le : (lam⁻¹).re ≤ ‖lam⁻¹‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    rw [norm_inv, hlam_inv_norm] at hre_le; linarith
  have ha_eq : a = 2 * Real.sqrt M + 2 := le_antisymm ha_le ha_ge
  have hlam_inv_re : (lam⁻¹).re = Real.sqrt M + 1 := by dsimp only [a] at ha_eq; linarith
  have hlam_inv_im : (lam⁻¹).im = 0 := by
    have hsq : (lam⁻¹).re ^ 2 + (lam⁻¹).im ^ 2 = ‖lam⁻¹‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rw [norm_inv, hlam_inv_norm, hlam_inv_re] at hsq; nlinarith
  have hlam_inv_eq : lam⁻¹ = (((Real.sqrt M + 1 : ℝ) : ℂ)) := Complex.ext hlam_inv_re hlam_inv_im
  have hlam_eq : lam = (((Real.sqrt M + 1)⁻¹ : ℝ) : ℂ) := by
    rw [← inv_inv lam, hlam_inv_eq, Complex.ofReal_inv]
  have hp1_eq : p 1 = -(2 * Real.sqrt M + 1) := by
    have h1 : u 1 = p 1 + a * p 0 := twoStepSeq_one ..
    rw [hu_one 1, ha_eq, hp0] at h1; linarith
  have hpj_eq : ∀ j, 2 ≤ j → p j = M := fun j hj ↦ by
    rcases Nat.exists_eq_add_of_le' hj with ⟨m, rfl⟩
    have hm : u (m + 2) = p (m + 2) + a * u (m + 1) - b * u m := twoStepSeq_succ_succ ..
    rw [hu_one (m + 2), hu_one (m + 1), hu_one m, ha_eq, hb_eq] at hm; linarith
  exact ⟨hlam_eq, hp1_eq, hpj_eq⟩

private lemma extremal_of_abs_twoStepSeq_le_one {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S)
    {p : ℕ → ℝ} (hp : ∀ j, p j ∈ S) (hp0 : p 0 ≠ 0)
    {lam : ℂ} (hnorm : ‖lam‖ = (Real.sqrt (maxAbsCoeff S) + 1)⁻¹) (hre : 0 ≤ lam.re)
    (h2step : ∀ j, |twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) j| ≤ 1) :
    lam = (((Real.sqrt (maxAbsCoeff S) + 1)⁻¹ : ℝ) : ℂ) ∧
      ∃ c ∈ ({-1, 1} : Set ℝ), c * p 0 = 1 ∧
        c * p 1 = -(2 * Real.sqrt (maxAbsCoeff S) + 1) ∧ ∀ j, 2 ≤ j → c * p j = maxAbsCoeff S := by
  have hp0_abs : |p 0| = 1 := le_antisymm (by simpa using h2step 0) (hS.one_le_abs (hp 0) hp0)
  obtain ⟨c, hc_mem, hcp0, hcp_mem⟩ := sign_normalize_seq hsym hp hp0_abs
  have hc_abs : |c| = 1 := by
    rcases hc_mem with rfl | h
    · norm_num
    · rw [Set.mem_singleton_iff] at h; subst h; norm_num
  have hforce := twoStepSeq_le_one_forces_extremal hS hcp_mem hcp0 hnorm hre
    fun j ↦ by rw [twoStepSeq_const_mul, abs_mul, hc_abs, one_mul]; exact h2step j
  exact ⟨hforce.1, c, hc_mem, hcp0, hforce.2.1, hforce.2.2⟩

/-- **Extremal conjugate-root rigidity at `(Real.sqrt M + 1)⁻¹`**: if `S` is a normalized
symmetric finite real coefficient set with `M = maxAbsCoeff S`, `p j ∈ S`, `p 0 ≠ 0`,
`‖lam₁‖ = (Real.sqrt M + 1)⁻¹`, `0 ≤ lam₁.re`, `lam₂ = starRingEnd ℂ lam₁`,
`∑' j, (p j : ℂ) * lam₁ ^ j = 0`, and either `lam₁ ≠ lam₂` or
`deriv (fun z ↦ ∑' j, (p j : ℂ) * z ^ j) lam₁ = 0`, then
`lam₁ = (((Real.sqrt M + 1)⁻¹ : ℝ) : ℂ)`, `lam₂ = (((Real.sqrt M + 1)⁻¹ : ℝ) : ℂ)`, and there
exists `c ∈ ({-1, 1} : Set ℝ)` such that `c * p 0 = 1`, `c * p 1 = -(2 * Real.sqrt M + 1)`, and
`∀ j, 2 ≤ j → c * p j = M`. -/
theorem lemma43_part1 {S : Set ℝ} (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S)
    {p : ℕ → ℝ} (hp : ∀ j, p j ∈ S) (hp0 : p 0 ≠ 0) {lam₁ lam₂ : ℂ}
    (hnorm : ‖lam₁‖ = (Real.sqrt (maxAbsCoeff S) + 1)⁻¹)
    (hre : 0 ≤ lam₁.re) (hconj : lam₂ = starRingEnd ℂ lam₁)
    (hroot : ∑' j, (p j : ℂ) * lam₁ ^ j = 0)
    (hmult : lam₁ ≠ lam₂ ∨ deriv (fun z ↦ ∑' j, (p j : ℂ) * z ^ j) lam₁ = 0) :
    lam₁ = (((Real.sqrt (maxAbsCoeff S) + 1)⁻¹ : ℝ) : ℂ) ∧
      lam₂ = (((Real.sqrt (maxAbsCoeff S) + 1)⁻¹ : ℝ) : ℂ) ∧
      ∃ c ∈ ({-1, 1} : Set ℝ), c * p 0 = 1 ∧
        c * p 1 = -(2 * Real.sqrt (maxAbsCoeff S) + 1) ∧
        ∀ j, 2 ≤ j → c * p j = maxAbsCoeff S := by
  obtain ⟨hM1, _, _, hr₀_lt, hsqrt_sq⟩ := inv_sqrt_add_one_facts hS
  have hcond : lam₁.im ≠ 0 ∨ deriv (fun z ↦ ∑' j, (p j : ℂ) * z ^ j) lam₁ = 0 := by
    rcases hmult with hne | hder
    · exact Or.inl fun him0 ↦ hne (by rw [hconj, Complex.conj_eq_iff_im.mpr him0])
    · exact Or.inr hder
  have h2step : ∀ j, |twoStepSeq p (2 * (lam₁⁻¹).re) (‖lam₁‖⁻¹ ^ 2) j| ≤ 1 := fun j ↦ by
    have h := abs_twoStepSeq_le_div_of_tsum_eq_zero_of_im_or_deriv
      (fun k ↦ by
        simpa only [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite (hp k))
      hp0 (mem_ball_zero_iff.mpr (hnorm.symm ▸ hr₀_lt)) hroot hcond j
    have h1 : maxAbsCoeff S / (‖lam₁‖⁻¹ - 1) ^ 2 = 1 := by
      rw [hnorm, hsqrt_sq, div_self (by linarith)]
    exact h.trans_eq h1
  obtain ⟨hlam₁_eq, c, hc_mem, hcp0, hcp1, hcpj⟩ :=
    extremal_of_abs_twoStepSeq_le_one hS hsym hp hp0 hnorm hre h2step
  exact ⟨hlam₁_eq, by rw [hconj, hlam₁_eq, Complex.conj_ofReal], c, hc_mem, hcp0, hcp1, hcpj⟩

/-- **Counterexample showing a simple real root does not force extremal coefficients**: for
`S = {-4, -3, -1, 0, 1, 3, 4}`, `maxAbsCoeff S = 4`, `(Real.sqrt 4 + 1)⁻¹ = 1 / 3`, and
`P(z) = 1 - 3z` vanishes at `lam₁ = lam₂ = 1 / 3` (`lam₁ = starRingEnd ℂ lam₂`), yet
`deriv P (1 / 3) = -3 ≠ 0` and `p 1 = -3 ≠ -5`. -/
theorem counterexample_lemma43_part1_simple_root :
    let S : Set ℝ := {-4, -3, -1, 0, 1, 3, 4}
    let p : ℕ → ℝ := fun j ↦ if j = 0 then 1 else if j = 1 then -3 else 0
    let lam : ℂ := ((1 / 3 : ℝ) : ℂ)
    IsNormalizedCoeffSet S ∧ IsSymmetricCoeffSet S ∧ maxAbsCoeff S = 4 ∧
      (∀ j, p j ∈ S) ∧ p 0 = 1 ∧ ‖lam‖ = (Real.sqrt (maxAbsCoeff S) + 1)⁻¹ ∧
      0 ≤ lam.re ∧ lam = starRingEnd ℂ lam ∧
      ∑' j, (p j : ℂ) * lam ^ j = 0 ∧
      deriv (fun z ↦ ∑' j, (p j : ℂ) * z ^ j) lam ≠ 0 ∧
      p 1 ≠ -(2 * Real.sqrt (maxAbsCoeff S) + 1) := by
  let S : Set ℝ := {-4, -3, -1, 0, 1, 3, 4}
  let p : ℕ → ℝ := fun j ↦ if j = 0 then 1 else if j = 1 then -3 else 0
  let lam : ℂ := ((1 / 3 : ℝ) : ℂ)
  obtain ⟨hnormS, hsymS, hmax⟩ :=
    isNormalized_symmetric_seven (a := 3) (M := 4) (by norm_num) (by norm_num)
  have hp : ∀ j, p j ∈ S := fun j ↦ by rcases j with _ | _ | j <;> simp [p, S]
  have hsqrt4 : Real.sqrt 4 = 2 := by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos] <;> norm_num
  have hnorm_lam : ‖lam‖ = (Real.sqrt (maxAbsCoeff S) + 1)⁻¹ := by
    rw [hmax, hsqrt4]; simp only [lam, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hfun_eq : (fun z : ℂ ↦ ∑' j, (p j : ℂ) * z ^ j) = fun z : ℂ ↦ 1 - 3 * z := by
    ext z
    have hvanish : ∀ j : ℕ, j ∉ Finset.range 2 → (p j : ℂ) * z ^ j = 0 := fun j hj ↦ by
      rcases Nat.exists_eq_add_of_le'
        (by simp only [Finset.mem_range, not_lt] at hj; exact hj : 2 ≤ j) with ⟨m, rfl⟩
      simp [p]
    rw [tsum_eq_sum hvanish]; simp [Finset.sum_range_succ, p]; ring
  have hroot : ∑' j, (p j : ℂ) * lam ^ j = 0 := by
    have h0 := congrFun hfun_eq lam; rw [h0]; simp [lam]
  have hderiv : deriv (fun z ↦ ∑' j, (p j : ℂ) * z ^ j) lam ≠ 0 := by
    rw [hfun_eq]
    have hd : HasDerivAt (fun z : ℂ ↦ 1 - 3 * z) (-3 : ℂ) lam := by
      simpa only [Pi.mul_apply, zero_sub, zero_mul, mul_one, add_zero, zero_add] using
        (hasDerivAt_const lam (1 : ℂ)).fun_sub
          ((hasDerivAt_const lam (3 : ℂ)).mul (hasDerivAt_id' lam))
    rw [hd.deriv]; norm_num
  have hp1 : p 1 ≠ -(2 * Real.sqrt (maxAbsCoeff S) + 1) := by
    rw [hmax, hsqrt4]; simp only [p]; norm_num
  exact ⟨hnormS, hsymS, hmax, hp, rfl, hnorm_lam,
    by simp only [ofReal_re]; norm_num, by simp only [Complex.conj_ofReal], hroot, hderiv, hp1⟩

end Lemma43Part1

section Lemma43Part2

private lemma tendsto_ofReal_inv_sqrt_add_one_of_root {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S)
    {p : ℕ → ℕ → ℝ} (hp : ∀ n j, p n j ∈ S) (hp0 : ∀ n, p n 0 = 1)
    (hp1 : ∀ n, p n 1 = -(2 * Real.sqrt (maxAbsCoeff S) + 1))
    {lam : ℕ → ℂ} (hball : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1)
    (hroot : ∀ n, ∑' j, (p n j : ℂ) * (lam n) ^ j = 0)
    (hnorm : Tendsto (fun n ↦ ‖lam n‖) atTop (𝓝 (Real.sqrt (maxAbsCoeff S) + 1)⁻¹)) :
    Tendsto lam atTop (𝓝 (((Real.sqrt (maxAbsCoeff S) + 1)⁻¹ : ℝ) : ℂ)) := by
  let M : ℝ := maxAbsCoeff S
  let r₀ : ℝ := (Real.sqrt M + 1)⁻¹
  let A : ℝ := 2 * Real.sqrt M + 1
  obtain ⟨hM1, _, hr₀_pos, hr₀_lt, _⟩ := inv_sqrt_add_one_facts hS
  obtain ⟨hA_r₀, htail_r₀⟩ := extremal_identities (by linarith : 0 ≤ M)
  have hbound : ∀ n, ‖1 - (A : ℂ) * lam n‖ ≤ M * ‖lam n‖ ^ 2 / (1 - ‖lam n‖) := by
    intro n
    have hz_lt : ‖lam n‖ < 1 := mem_ball_zero_iff.mp (hball n)
    have hsplit := (summable_ofReal_powerSeries_of_isBounded hS.finite.isBounded
      (hp n) hz_lt).sum_add_tsum_nat_add 2
    rw [hroot n] at hsplit
    have hhead : ∑ j ∈ Finset.range 2, (p n j : ℂ) * (lam n) ^ j = 1 - (A : ℂ) * lam n := by
      simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, hp0 n, hp1 n,
        pow_zero, mul_one, pow_one, Complex.ofReal_one, Complex.ofReal_neg]
      dsimp only [A]; ring
    rw [hhead] at hsplit
    rw [eq_neg_of_add_eq_zero_left hsplit, norm_neg]
    exact norm_tsum_tail_ge_two_le
      (fun j ↦ by
        simpa [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite (hp n j))
      (by linarith) hz_lt
  have hre_lim : Tendsto (fun n ↦ ‖lam n‖ - (lam n).re) atTop (𝓝 0) := by
    have hrhs_lim : Tendsto (fun n ↦ (M * ‖lam n‖ ^ 2 / (1 - ‖lam n‖)) ^ 2) atTop
        (𝓝 ((Real.sqrt M / (Real.sqrt M + 1)) ^ 2)) := by
      have h := (((tendsto_const_nhds (x := M)).mul (hnorm.pow 2)).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hnorm) (by linarith : 1 - r₀ ≠ 0)).pow 2
      rwa [htail_r₀] at h
    have hlhs_lim : Tendsto (fun n ↦ (A * ‖lam n‖ - 1) ^ 2) atTop
        (𝓝 ((Real.sqrt M / (Real.sqrt M + 1)) ^ 2)) := by
      have h := (((tendsto_const_nhds (x := A)).mul hnorm).sub
        (tendsto_const_nhds (x := (1 : ℝ)))).pow 2
      rwa [hA_r₀] at h
    have hdiff_lim : Tendsto
        (fun n ↦ (M * ‖lam n‖ ^ 2 / (1 - ‖lam n‖)) ^ 2 - (A * ‖lam n‖ - 1) ^ 2) atTop (𝓝 0) := by
      simpa only [sub_self] using hrhs_lim.sub hlhs_lim
    have hA_pos : 0 < 2 * A := by dsimp only [A]; linarith
    have hsqueeze : Tendsto (fun n ↦ 2 * A * (‖lam n‖ - (lam n).re)) atTop (𝓝 0) := by
      refine squeeze_zero
        (fun n ↦ mul_nonneg hA_pos.le
          (sub_nonneg.mpr ((le_abs_self _).trans (Complex.abs_re_le_norm _))))
        (fun n ↦ ?_) hdiff_lim
      have hsq_le : ‖1 - (A : ℂ) * lam n‖ ^ 2 ≤ (M * ‖lam n‖ ^ 2 / (1 - ‖lam n‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hbound n) 2
      rw [norm_sq_one_sub_ofReal_mul] at hsq_le; linarith
    have hsqueeze' : Tendsto (fun n ↦ (2 * A)⁻¹ * (2 * A * (‖lam n‖ - (lam n).re)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hsqueeze.const_mul (2 * A)⁻¹
    exact hsqueeze'.congr fun n ↦ by rw [← mul_assoc, inv_mul_cancel₀ hA_pos.ne', one_mul]
  rw [Metric.tendsto_nhds]; refine fun ε hε ↦ ?_
  have hdist_sq_lim : Tendsto (fun n ↦ ‖lam n - (r₀ : ℂ)‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (‖lam n‖ - r₀) ^ 2 + 2 * r₀ * (‖lam n‖ - (lam n).re)) atTop
        (𝓝 ((r₀ - r₀) ^ 2 + 2 * r₀ * 0)) :=
      ((hnorm.sub tendsto_const_nhds).pow 2).add (tendsto_const_nhds.mul hre_lim)
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at h1
    exact h1.congr fun n ↦ (norm_sq_sub_ofReal (lam n) r₀).symm
  have hnorm_lim : Tendsto (fun n ↦ ‖lam n - (r₀ : ℂ)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hdist_sq_lim
  refine (hnorm_lim.eventually (gt_mem_nhds hε)).mono fun n hn ↦ ?_; rwa [Complex.dist_eq]

private lemma eventually_im_eq_zero_of_extremal_coeff {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (h2M : 2 * Real.sqrt (maxAbsCoeff S) + 1 ∈ S)
    {p : ℕ → ℕ → ℝ} (hp : ∀ n j, p n j ∈ S) (hp0 : ∀ n, p n 0 = 1)
    (hp1 : ∀ n, p n 1 = -(2 * Real.sqrt (maxAbsCoeff S) + 1))
    {lam : ℕ → ℂ} (hball : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1)
    (hroot : ∀ n, ∑' j, (p n j : ℂ) * (lam n) ^ j = 0)
    (hnorm : Tendsto (fun n ↦ ‖lam n‖) atTop (𝓝 (Real.sqrt (maxAbsCoeff S) + 1)⁻¹)) :
    ∀ᶠ n in atTop, (lam n).im = 0 := by
  let M : ℝ := maxAbsCoeff S
  let r₀ : ℝ := (Real.sqrt M + 1)⁻¹
  obtain ⟨hM1, hsqrt_pos, hr₀_pos, hr₀_lt, _⟩ := inv_sqrt_add_one_facts hS
  have h2M_le : 2 * Real.sqrt M + 1 ≤ M :=
    (le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite h2M)
  have hM_gt_one : 1 < M := by linarith
  have hM_abs : ∀ n j, |p n j| ≤ M := fun n j ↦ by
    simpa [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite (hp n j)
  have hsum_d_r₀ : ∀ n, Summable (fun m : ℕ ↦ (M - p n (m + 2)) * r₀ ^ (m + 2)) := fun n ↦
    summable_shift2_sub_of_abs_le (hM_abs n) hr₀_pos.le hr₀_lt
  let r₃ : ℝ := (M ^ ((3 : ℝ)⁻¹) + 1)⁻¹
  have hr₀_lt_r₃ : r₀ < r₃ := by
    have hpow_lt : M ^ ((3 : ℝ)⁻¹) < Real.sqrt M := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_lt_rpow_of_exponent_lt hM_gt_one (by norm_num)
    exact inv_strictAnti₀
      (by linarith [Real.rpow_pos_of_pos (by linarith : 0 < M) ((3 : ℝ)⁻¹)]) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hnorm.eventually (gt_mem_nhds hr₀_lt_r₃))
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  by_cases hallM : ∀ j, 2 ≤ j → p n j = M
  · have hz_lt : ‖lam n‖ < 1 := mem_ball_zero_iff.mp (hball n)
    have hsplit := (summable_ofReal_powerSeries_of_isBounded hS.finite.isBounded
      (hp n) hz_lt).sum_add_tsum_nat_add 2
    rw [hroot n] at hsplit
    have hhead : ∑ j ∈ Finset.range 2, (p n j : ℂ) * (lam n) ^ j =
        1 - ((2 * Real.sqrt M + 1 : ℝ) : ℂ) * (lam n) := by
      simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, hp0 n, hp1 n,
        pow_zero, mul_one, pow_one, Complex.ofReal_one, Complex.ofReal_neg]; ring
    have htail : ∑' j : ℕ, (p n (j + 2) : ℂ) * (lam n) ^ (j + 2) =
        (M : ℂ) * (lam n) ^ 2 * (1 - lam n)⁻¹ := by
      have hc : (fun j : ℕ ↦ (p n (j + 2) : ℂ) * (lam n) ^ (j + 2)) =
          fun j : ℕ ↦ (M : ℂ) * (lam n) ^ (j + 2) := funext fun j ↦ by rw [hallM (j + 2) (by omega)]
      rw [hc, tsum_tail_ge_two_eq M hz_lt]
    rw [hhead, htail] at hsplit
    have h1z : 1 - lam n ≠ 0 := fun h0 ↦ by
      have heq1 : lam n = 1 := (sub_eq_zero.mp h0).symm
      rw [heq1, norm_one] at hz_lt; exact lt_irrefl 1 hz_lt
    have hsq_c : ((Real.sqrt M : ℝ) : ℂ) ^ 2 = (M : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by linarith)
    have hnum : (1 - ((Real.sqrt M + 1 : ℝ) : ℂ) * lam n) ^ 2 = 0 := by
      have hmul := congrArg (· * (1 - lam n)) hsplit
      simp only [zero_mul] at hmul; push_cast at hmul ⊢
      calc (1 - ((Real.sqrt M : ℂ) + 1) * lam n) ^ 2
          = (1 - (2 * (Real.sqrt M : ℂ) + 1) * lam n) * (1 - lam n) + (M : ℂ) * (lam n) ^ 2 := by
              linear_combination (lam n) ^ 2 * hsq_c
        _ = (1 - (2 * (Real.sqrt M : ℂ) + 1) * lam n +
              (M : ℂ) * (lam n) ^ 2 * (1 - lam n)⁻¹) * (1 - lam n) := by
              field_simp [h1z]
        _ = 0 := hmul
    have hlin : ((Real.sqrt M + 1 : ℝ) : ℂ) * lam n = 1 :=
      (sub_eq_zero.mp (sq_eq_zero_iff.mp hnum)).symm
    have hlam_eq : lam n = (r₀ : ℂ) := by
      have hne : ((Real.sqrt M + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      dsimp only [r₀]; rw [ofReal_inv]
      calc lam n = ((Real.sqrt M + 1 : ℝ) : ℂ)⁻¹ * (((Real.sqrt M + 1 : ℝ) : ℂ) * lam n) := by
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        _ = ((Real.sqrt M + 1 : ℝ) : ℂ)⁻¹ := by rw [hlin, mul_one]
    rw [hlam_eq, Complex.ofReal_im]
  · push Not at hallM; obtain ⟨j₀, hj₀_ge, hj₀_ne⟩ := hallM
    rcases Nat.exists_eq_add_of_le' hj₀_ge with ⟨m₀, rfl⟩
    have hp_lt : p n (m₀ + 2) < M :=
      lt_of_le_of_ne ((le_abs_self _).trans (hM_abs n (m₀ + 2))) hj₀_ne
    have hDn_pos : 0 < ∑' j : ℕ, (M - p n (j + 2)) * r₀ ^ (j + 2) :=
      lt_of_lt_of_le (mul_pos (sub_pos.mpr hp_lt) (pow_pos hr₀_pos (m₀ + 2)))
        ((hsum_d_r₀ n).le_tsum m₀ fun m _ ↦ mul_nonneg
          (sub_nonneg.mpr ((le_abs_self _).trans (hM_abs n (m + 2)))) (pow_nonneg hr₀_pos.le _))
    have hzero_r₀ : 1 - (Real.sqrt M + 1) * r₀ = 0 := by
      dsimp only [r₀]; rw [mul_inv_cancel₀ (by linarith), sub_self]
    let f : ℝ → ℝ := fun x ↦ ∑' j : ℕ, p n j * x ^ j
    have hf_r₀ : f r₀ < 0 := by
      dsimp only [f]
      rw [tsum_ofReal_extremal_decomp (by linarith) (hM_abs n) (hp0 n) (hp1 n) hr₀_pos.le hr₀_lt,
        hzero_r₀, zero_pow two_ne_zero, zero_div, zero_sub]; linarith
    have hf_0 : 0 < f 0 := by
      have hc : ((f 0 : ℝ) : ℂ) = 1 := by
        rw [← tsum_ofReal_at_ofReal, Complex.ofReal_zero, tsum_pow_at_zero, hp0 n,
          Complex.ofReal_one]
      have hf0_eq : f 0 = 1 := Complex.ofReal_injective hc; linarith
    have hf_cont : ContinuousOn f (Set.Icc 0 r₀) := by
      have hdiff := differentiableOn_tsum_pow_of_norm_le (p := fun j ↦ (p n j : ℂ)) (M := M)
        (fun j ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hM_abs n j)
      have hcont_c : ContinuousOn (fun x : ℝ ↦ ∑' j : ℕ, (p n j : ℂ) * (x : ℂ) ^ j)
          (Set.Icc 0 r₀) :=
        hdiff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx ↦ by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1]
          exact hx.2.trans_lt hr₀_lt
      have heq : (fun x : ℝ ↦ ((f x : ℝ) : ℂ)) =
          fun x : ℝ ↦ ∑' j : ℕ, (p n j : ℂ) * (x : ℂ) ^ j :=
        funext fun x ↦ (tsum_ofReal_at_ofReal (p n) x).symm
      exact Complex.continuous_re.continuousOn.comp (heq ▸ hcont_c) fun _ _ ↦ Set.mem_univ _
    obtain ⟨μ, hμ_mem, hμ_root⟩ := intermediate_value_Ioo' hr₀_pos.le hf_cont ⟨hf_r₀, hf_0⟩
    by_contra him_ne
    let roots : Fin 3 → ℂ | ⟨0, _⟩ => lam n | ⟨1, _⟩ => starRingEnd ℂ (lam n) | ⟨2, _⟩ => (μ : ℂ)
    have hroots_ball : ∀ i, roots i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ by
      fin_cases i <;> dsimp only [roots]
      · exact hball n
      · simpa only [mem_ball_zero_iff, Complex.norm_conj] using hball n
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hμ_mem.1.le]
        exact hμ_mem.2.trans hr₀_lt
    have hconj_ne : lam n ≠ starRingEnd ℂ (lam n) := fun h ↦
      him_ne (Complex.conj_eq_iff_im.mp h.symm)
    have hreal_ne₁ : lam n ≠ (μ : ℂ) := fun h ↦ him_ne (by rw [h, Complex.ofReal_im])
    have hreal_ne₂ : starRingEnd ℂ (lam n) ≠ (μ : ℂ) := fun h ↦
      him_ne (by
        have him_c := congrArg Complex.im h
        simp only [Complex.conj_im, Complex.ofReal_im, neg_eq_zero] at him_c
        exact him_c)
    have hroots_inj : Function.Injective roots := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [roots]
    have hroots_zero : ∀ i, ∑' j, ((p n j : ℝ) : ℂ) * (roots i) ^ j = 0 := fun i ↦ by
      fin_cases i <;> dsimp only [roots]
      · exact hroot n
      · rw [tsum_ofReal_mul_conj, hroot n, map_zero]
      · rw [tsum_ofReal_at_ofReal]; change ((f μ : ℝ) : ℂ) = 0; rw [hμ_root, Complex.ofReal_zero]
    have hroots_lt :
        ∀ i : Fin 3, ‖roots i‖ < (maxAbsCoeff (Complex.ofReal '' S) ^ ((3 : ℝ)⁻¹) + 1)⁻¹ := by
      rw [maxAbsCoeff_image_ofReal]; intro i; fin_cases i <;> dsimp only [roots]
      · exact hN n hn
      · simpa only [Complex.norm_conj] using hN n hn
      · rw [Complex.norm_real, Real.norm_of_nonneg hμ_mem.1.le]; exact hμ_mem.2.trans hr₀_lt_r₃
    exact not_forall_norm_lt_maxAbsCoeff_of_tsum_eq_zero (hS.finite.image _).isBounded
      (by norm_num) (fun j ↦ ⟨p n j, hp n j, rfl⟩) (by simp [hp0 n])
      hroots_ball hroots_inj hroots_zero hroots_lt

/-- **Asymptotic real-root and tail-coefficient forcing at `(Real.sqrt M + 1)⁻¹`**: if `S` is a
normalized finite real coefficient set with `M = maxAbsCoeff S`, `2 * Real.sqrt M + 1 ∈ S`, and
`p : ℕ → ℕ → ℝ` satisfies `p n j ∈ S`, `p n 0 = 1`, and `p n 1 = -(2 * Real.sqrt M + 1)` with
roots `lam₁ n, lam₂ n ∈ Metric.ball 0 1` such that `‖lam₁ n‖ → (Real.sqrt M + 1)⁻¹` and
`‖lam₂ n‖ → (Real.sqrt M + 1)⁻¹`, then:
1. Eventually `(lam₁ n).im = 0` and `(lam₂ n).im = 0` (both roots are real), and
2. For every `m : ℕ`, eventually `p n k = M` for all `2 ≤ k ∧ k ≤ m`. -/
theorem lemma43_part2 {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    (h2M : 2 * Real.sqrt (maxAbsCoeff S) + 1 ∈ S)
    {p : ℕ → ℕ → ℝ} (hp : ∀ n j, p n j ∈ S) (hp0 : ∀ n, p n 0 = 1)
    (hp1 : ∀ n, p n 1 = -(2 * Real.sqrt (maxAbsCoeff S) + 1))
    {lam₁ lam₂ : ℕ → ℂ} (hball₁ : ∀ n, lam₁ n ∈ Metric.ball (0 : ℂ) 1)
    (hball₂ : ∀ n, lam₂ n ∈ Metric.ball (0 : ℂ) 1)
    (hroot₁ : ∀ n, ∑' j, (p n j : ℂ) * (lam₁ n) ^ j = 0)
    (hroot₂ : ∀ n, ∑' j, (p n j : ℂ) * (lam₂ n) ^ j = 0)
    (hnorm₁ : Tendsto (fun n ↦ ‖lam₁ n‖) atTop (𝓝 (Real.sqrt (maxAbsCoeff S) + 1)⁻¹))
    (hnorm₂ : Tendsto (fun n ↦ ‖lam₂ n‖) atTop (𝓝 (Real.sqrt (maxAbsCoeff S) + 1)⁻¹)) :
    (∀ᶠ n in atTop, (lam₁ n).im = 0 ∧ (lam₂ n).im = 0) ∧
      (∀ m : ℕ, ∀ᶠ n in atTop, ∀ k, 2 ≤ k → k ≤ m → p n k = maxAbsCoeff S) := by
  let M : ℝ := maxAbsCoeff S
  let r₀ : ℝ := (Real.sqrt M + 1)⁻¹
  obtain ⟨hM1, _, hr₀_pos, hr₀_lt, _⟩ := inv_sqrt_add_one_facts hS
  have hM_abs : ∀ n j, |p n j| ≤ M := fun n j ↦ by
    simpa [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite (hp n j)
  have hPn_r₀_lim : Tendsto (fun n ↦ ∑' j : ℕ, p n j * r₀ ^ j) atTop (𝓝 0) :=
    tendsto_tsum_ofReal_at_ofReal_of_root_tendsto (by linarith) hM_abs hr₀_pos.le hr₀_lt hroot₁
      (tendsto_ofReal_inv_sqrt_add_one_of_root hS hp hp0 hp1 hball₁ hroot₁ hnorm₁)
  have hzero_r₀ : 1 - (Real.sqrt M + 1) * r₀ = 0 := by
    dsimp only [r₀]; rw [mul_inv_cancel₀ (by linarith), sub_self]
  have hsum_d_r₀ : ∀ n, Summable (fun m : ℕ ↦ (M - p n (m + 2)) * r₀ ^ (m + 2)) := fun n ↦
    summable_shift2_sub_of_abs_le (hM_abs n) hr₀_pos.le hr₀_lt
  have hDn_lim : Tendsto (fun n ↦ ∑' j : ℕ, (M - p n (j + 2)) * r₀ ^ (j + 2)) atTop (𝓝 0) := by
    have heq : ∀ n, ∑' j : ℕ, (M - p n (j + 2)) * r₀ ^ (j + 2) =
        -∑' j : ℕ, p n j * r₀ ^ j := fun n ↦ by
      have hf := tsum_ofReal_extremal_decomp (by linarith) (hM_abs n) (hp0 n) (hp1 n)
        hr₀_pos.le hr₀_lt
      rw [hzero_r₀, zero_pow two_ne_zero, zero_div, zero_sub] at hf; linarith
    simpa only [heq, neg_zero] using hPn_r₀_lim.neg
  obtain ⟨δ, hδ_pos, hδ_le⟩ :=
    exists_pos_margin_of_finite
      ((hS.finite.subset Set.sdiff_subset).image (fun s ↦ M - s)) fun x hx ↦ by
      rcases hx with ⟨s, ⟨hsS, hsM⟩, rfl⟩
      have hs_le : s ≤ M := (le_abs_self s).trans
        (by simpa [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite hsS)
      exact sub_pos.mpr (lt_of_le_of_ne hs_le (Set.mem_singleton_iff.not.mp hsM))
  have hcoeff_ev : ∀ k : ℕ, 2 ≤ k → ∀ᶠ n in atTop, p n k = M := fun k hk ↦ by
    rcases Nat.exists_eq_add_of_le' hk with ⟨j, rfl⟩
    have hnonneg : ∀ n m, 0 ≤ (M - p n (m + 2)) * r₀ ^ (m + 2) := fun n m ↦
      mul_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (hM_abs n (m + 2))))
        (pow_nonneg hr₀_pos.le _)
    have hterm_lim : Tendsto (fun n ↦ (M - p n (j + 2)) * r₀ ^ (j + 2)) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ hnonneg n j)
        (fun n ↦ (hsum_d_r₀ n).le_tsum j fun m _ ↦ hnonneg n m) hDn_lim
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hterm_lim.eventually (gt_mem_nhds (mul_pos hδ_pos (pow_pos hr₀_pos (j + 2)))))
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩; by_contra hneM
    have hle := hδ_le (M - p n (j + 2)) ⟨p n (j + 2), ⟨hp n (j + 2), hneM⟩, rfl⟩
    have hmul_le := mul_le_mul_of_nonneg_right hle (pow_nonneg hr₀_pos.le (j + 2))
    linarith [hN n hn]
  refine ⟨?_, fun m ↦ ?_⟩
  · filter_upwards [eventually_im_eq_zero_of_extremal_coeff hS h2M hp hp0 hp1 hball₁ hroot₁ hnorm₁,
      eventually_im_eq_zero_of_extremal_coeff hS h2M hp hp0 hp1 hball₂ hroot₂ hnorm₂] with
      n h1 h2 using ⟨h1, h2⟩
  · have hall : ∀ᶠ n in atTop, ∀ k ∈ Finset.Icc 2 m, p n k = M := by
      rw [Finset.eventually_all]; exact fun k hk ↦ hcoeff_ev k (Finset.mem_Icc.mp hk).1
    exact hall.mono fun n hn k hk2 hkm ↦ hn k (Finset.mem_Icc.mpr ⟨hk2, hkm⟩)

end Lemma43Part2

section Lemma43Part3

/-- **Asymptotic initial-coefficient forcing at `+(Real.sqrt M + 1)⁻¹`**: if `S` is a normalized
symmetric finite real coefficient set with `M = maxAbsCoeff S`, `p : ℕ → ℕ → ℝ` satisfies
`p n j ∈ S` and `p n 0 ≠ 0`, and `lam₁ n ≠ lam₂ n` are distinct roots in `Metric.ball (0 : ℂ) 1`
converging to `((Real.sqrt M + 1)⁻¹ : ℂ)`, then eventually there exists `c ∈ ({-1, 1} : Set ℝ)`
such that `c * p n 0 = 1` and `c * p n 1 = -(2 * Real.sqrt M + 1)`. -/
theorem lemma43_part3 {S : Set ℝ} (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S)
    {p : ℕ → ℕ → ℝ} (hp : ∀ n j, p n j ∈ S) (hp0 : ∀ n, p n 0 ≠ 0)
    {lam₁ lam₂ : ℕ → ℂ} (hball₁ : ∀ n, lam₁ n ∈ Metric.ball (0 : ℂ) 1)
    (hball₂ : ∀ n, lam₂ n ∈ Metric.ball (0 : ℂ) 1)
    (hne : ∀ n, lam₁ n ≠ lam₂ n)
    (hroot₁ : ∀ n, ∑' j, (p n j : ℂ) * (lam₁ n) ^ j = 0)
    (hroot₂ : ∀ n, ∑' j, (p n j : ℂ) * (lam₂ n) ^ j = 0)
    (hlim₁ : Tendsto lam₁ atTop (𝓝 (((Real.sqrt (maxAbsCoeff S) + 1)⁻¹ : ℝ) : ℂ)))
    (hlim₂ : Tendsto lam₂ atTop (𝓝 (((Real.sqrt (maxAbsCoeff S) + 1)⁻¹ : ℝ) : ℂ))) :
    ∀ᶠ n in atTop, ∃ c ∈ ({-1, 1} : Set ℝ),
      c * p n 0 = 1 ∧ c * p n 1 = -(2 * Real.sqrt (maxAbsCoeff S) + 1) := by
  classical
  let M : ℝ := maxAbsCoeff S
  let r₀ : ℝ := (Real.sqrt M + 1)⁻¹
  obtain ⟨hM1, _, hr₀_pos, hr₀_lt, hsqrt_sq⟩ := inv_sqrt_add_one_facts hS
  obtain ⟨hA_r₀, htail_r₀⟩ := extremal_identities (by linarith : 0 ≤ M)
  have hnorm₁ : Tendsto (fun n ↦ ‖lam₁ n‖) atTop (𝓝 r₀) := by
    simpa only [Function.comp_def, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le] using
      continuous_norm.continuousAt.tendsto.comp hlim₁
  have hnorm₂ : Tendsto (fun n ↦ ‖lam₂ n‖) atTop (𝓝 r₀) := by
    simpa only [Function.comp_def, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le] using
      continuous_norm.continuousAt.tendsto.comp hlim₂
  have hp0_abs_ev : ∀ᶠ n in atTop, |p n 0| = 1 := by
    let B : Set ℝ := (fun s ↦ M / |s|) '' {s ∈ S | 1 < |s|}
    have hBfin : B.Finite := (hS.finite.subset fun _ (hx : _ ∈ {s ∈ S | 1 < |s|}) ↦ hx.1).image _
    let U : ℝ :=
      if hBne : B.Nonempty then hBfin.toFinset.max' (hBfin.toFinset_nonempty.mpr hBne) else M / 2
    have hU_lt : U < M := by
      dsimp only [U]; split_ifs with hBne
      · rcases (hBfin.mem_toFinset).mp (Finset.max'_mem _ _) with ⟨s, ⟨_, hs1⟩, heq⟩
        rw [← heq]; exact div_lt_self (by linarith) hs1
      · linarith
    have hprod_lim : Tendsto (fun n ↦ (‖lam₁ n‖⁻¹ - 1) * (‖lam₂ n‖⁻¹ - 1)) atTop (𝓝 M) := by
      have hmul := ((hnorm₁.inv₀ hr₀_pos.ne').sub (tendsto_const_nhds (x := (1 : ℝ)))).mul
        ((hnorm₂.inv₀ hr₀_pos.ne').sub (tendsto_const_nhds (x := (1 : ℝ))))
      have hlim_eq : (r₀⁻¹ - 1) * (r₀⁻¹ - 1) = M := by dsimp only [r₀]; rw [← sq]; exact hsqrt_sq
      rwa [hlim_eq] at hmul
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hprod_lim.eventually (lt_mem_nhds hU_lt))
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hge1 : 1 ≤ |p n 0| := hS.one_le_abs (hp n 0) (hp0 n)
    by_contra hne1
    have hgt1 : 1 < |p n 0| := lt_of_le_of_ne hge1 (Ne.symm hne1)
    have hmemB : M / |p n 0| ∈ B := ⟨p n 0, ⟨hp n 0, hgt1⟩, rfl⟩
    have hleU : M / |p n 0| ≤ U := by
      dsimp only [U]; rw [dite_eq_left]
      · exact Finset.le_max' _ _ (hBfin.mem_toFinset.mpr hmemB)
      · exact ⟨_, hmemB⟩
    let roots : Fin 2 → ℂ := fun i ↦ if i = 0 then lam₁ n else lam₂ n
    have hprod := prod_inv_norm_sub_one_le_div_norm_lead
      (p := fun j ↦ (p n j : ℂ)) (lam := roots) (Complex.ofReal_ne_zero.mpr (hp0 n))
      (fun j ↦ by
        simpa [Complex.norm_real, Real.norm_eq_abs] using
          norm_le_maxAbsCoeff_of_finite hS.finite (hp n j))
      (fun i : Fin 2 ↦ by fin_cases i <;> dsimp only [roots] <;> simp [hball₁ n, hball₂ n])
      (fun (i j : Fin 2) hij ↦ by
        fin_cases i <;> fin_cases j <;>
          simp only [roots, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero] at hij ⊢
        · exact absurd hij (hne n)
        · exact absurd hij.symm (hne n))
      (fun i : Fin 2 ↦ by fin_cases i <;> dsimp only [roots] <;> simp [hroot₁ n, hroot₂ n])
    rw [Fin.prod_univ_two] at hprod
    simp only [roots, ↓reduceIte, one_ne_zero, Complex.norm_real, Real.norm_eq_abs] at hprod
    linarith [hN n hn]
  let c : ℕ → ℝ := fun n ↦ if p n 0 = 1 then 1 else -1; let p' : ℕ → ℕ → ℝ := fun n j ↦ c n * p n j
  have hc_mem : ∀ n, c n ∈ ({-1, 1} : Set ℝ) := fun n ↦ by dsimp only [c]; split_ifs <;> simp
  have hp'_mem : ∀ n j, p' n j ∈ S := fun n j ↦ by
    dsimp only [p', c]; split_ifs
    · simpa using hp n j
    · simpa using neg_mem_of_isSymmetricCoeffSet hsym (hp n j)
  have hcp0_ev : ∀ᶠ n in atTop, p' n 0 = 1 := hp0_abs_ev.mono fun n habs ↦ by
    rcases (abs_eq zero_le_one).mp habs with h | h <;> simp [p', c, h]
  have hM_abs : ∀ n j, |p' n j| ≤ M := fun n j ↦ by
    simpa [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite (hp'_mem n j)
  have hroot'₁ : ∀ n, ∑' j, (p' n j : ℂ) * (lam₁ n) ^ j = 0 := fun n ↦
    tsum_const_mul_ofReal_eq_zero (c n) (hroot₁ n)
  have hroot'₂ : ∀ n, ∑' j, (p' n j : ℂ) * (lam₂ n) ^ j = 0 := fun n ↦
    tsum_const_mul_ofReal_eq_zero (c n) (hroot₂ n)
  have hPr₀_lim : Tendsto (fun n ↦ ∑' j : ℕ, p' n j * r₀ ^ j) atTop (𝓝 0) :=
    tendsto_tsum_ofReal_at_ofReal_of_root_tendsto (by linarith) hM_abs hr₀_pos.le hr₀_lt
      hroot'₁ hlim₁
  have hnot_lt_ev : ∀ᶠ n in atTop, ¬ p' n 1 < -(2 * Real.sqrt M + 1) := by
    let Dlo : Set ℝ :=
      (fun s ↦ -(2 * Real.sqrt M + 1) - s) '' {s ∈ S | s < -(2 * Real.sqrt M + 1)}
    have hDlofin : Dlo.Finite :=
      (hS.finite.subset fun _ (hx : _ ∈ {s ∈ S | s < -(2 * Real.sqrt M + 1)}) ↦ hx.1).image _
    obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_margin_of_finite hDlofin fun x hx ↦ by
      rcases hx with ⟨s, ⟨_, hslt⟩, rfl⟩; linarith
    filter_upwards [hcp0_ev,
      hPr₀_lim.eventually (lt_mem_nhds (neg_lt_zero.mpr (mul_pos hδ_pos hr₀_pos)))] with
      n hp'0 hPr₀_gt hlt
    change -(δ * r₀) < ∑' j : ℕ, p' n j * r₀ ^ j at hPr₀_gt
    have hmargin := hδ_le (-(2 * Real.sqrt M + 1) - p' n 1) ⟨p' n 1, ⟨hp'_mem n 1, hlt⟩, rfl⟩
    have hsum_r₀ : Summable (fun j : ℕ ↦ p' n j * r₀ ^ j) := by
      have hc_s : Summable (fun j : ℕ ↦ (p' n j : ℂ) * (r₀ : ℂ) ^ j) :=
        summable_powerSeries_of_norm_le (M := M)
          (fun j ↦ by simpa [Complex.norm_real] using hM_abs n j)
          (by rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]; exact hr₀_lt)
      exact Complex.summable_ofReal.mp (hc_s.congr fun j ↦ by push_cast; rfl)
    have hsum_m : Summable (fun j : ℕ ↦ M * r₀ ^ (j + 2)) :=
      ((summable_geometric_of_lt_one hr₀_pos.le hr₀_lt).mul_left (M * r₀ ^ 2)).congr fun j ↦ by
        rw [pow_add]; ring
    have hsplit := hsum_r₀.sum_add_tsum_nat_add 2
    have hhead : ∑ j ∈ Finset.range 2, p' n j * r₀ ^ j = 1 + p' n 1 * r₀ := by
      simp [Finset.sum_range_succ, hp'0]
    have htail_le : ∑' j : ℕ, p' n (j + 2) * r₀ ^ (j + 2) ≤ ∑' j : ℕ, M * r₀ ^ (j + 2) :=
      ((summable_nat_add_iff 2).mpr hsum_r₀).tsum_le_tsum
        (fun j ↦ mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (hM_abs n (j + 2))) (pow_nonneg hr₀_pos.le _)) hsum_m
    have htail_eq : ∑' j : ℕ, M * r₀ ^ (j + 2) = M * r₀ ^ 2 / (1 - r₀) := by
      have hc : (fun j : ℕ ↦ M * r₀ ^ (j + 2)) = fun j : ℕ ↦ (M * r₀ ^ 2) * r₀ ^ j :=
        funext fun j ↦ by rw [pow_add]; ring
      rw [hc, tsum_mul_left, tsum_geometric_of_lt_one hr₀_pos.le hr₀_lt, div_eq_mul_inv]
    have hexact : 1 - (2 * Real.sqrt M + 1) * r₀ + M * r₀ ^ 2 / (1 - r₀) = 0 := by
      dsimp only [r₀] at hA_r₀ htail_r₀ ⊢; linarith
    have hp1_mul : p' n 1 * r₀ ≤ -(2 * Real.sqrt M + 1) * r₀ - δ * r₀ := by nlinarith
    rw [← hsplit, hhead] at hPr₀_gt
    have htail_bound : ∑' i : ℕ, p' n (i + 2) * r₀ ^ (i + 2) ≤ M * r₀ ^ 2 / (1 - r₀) :=
      htail_le.trans_eq htail_eq
    have hneg_eq : -(2 * Real.sqrt M + 1) * r₀ = -((2 * Real.sqrt M + 1) * r₀) := by ring
    linarith
  have hnot_gt_ev : ∀ᶠ n in atTop, ¬ -(2 * Real.sqrt M + 1) < p' n 1 := by
    let Dhi : Set ℝ :=
      (fun s ↦ s - -(2 * Real.sqrt M + 1)) '' {s ∈ S | -(2 * Real.sqrt M + 1) < s}
    have hDhifin : Dhi.Finite :=
      (hS.finite.subset fun _ (hx : _ ∈ {s ∈ S | -(2 * Real.sqrt M + 1) < s}) ↦ hx.1).image _
    obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_margin_of_finite hDhifin fun x hx ↦ by
      rcases hx with ⟨s, ⟨_, hsgt⟩, rfl⟩; linarith
    have hinv₁_lim : Tendsto (fun n ↦ (lam₁ n)⁻¹) atTop (𝓝 ((r₀⁻¹ : ℝ) : ℂ)) := by
      simpa [r₀, M, Complex.ofReal_inv] using hlim₁.inv₀ (Complex.ofReal_ne_zero.mpr hr₀_pos.ne')
    have hinv₂_lim : Tendsto (fun n ↦ (lam₂ n)⁻¹) atTop (𝓝 ((r₀⁻¹ : ℝ) : ℂ)) := by
      simpa [r₀, M, Complex.ofReal_inv] using hlim₂.inv₀ (Complex.ofReal_ne_zero.mpr hr₀_pos.ne')
    have hsum_re_lim : Tendsto (fun n ↦ ((lam₁ n)⁻¹ + (lam₂ n)⁻¹).re) atTop
        (𝓝 (2 * Real.sqrt M + 2)) := by
      have hre := Complex.continuous_re.continuousAt.tendsto.comp (hinv₁_lim.add hinv₂_lim)
      have hlim_eq : (((r₀⁻¹ : ℝ) : ℂ) + ((r₀⁻¹ : ℝ) : ℂ)).re = 2 * Real.sqrt M + 2 := by
        simp only [add_re, ofReal_re]; dsimp only [r₀]; rw [inv_inv]; ring
      rwa [hlim_eq] at hre
    have hthr_lim : Tendsto (fun n ↦ M / ((‖lam₁ n‖⁻¹ - 1) * (‖lam₂ n‖⁻¹ - 1))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n ↦ ‖lam₁ n‖⁻¹ - 1) atTop (𝓝 (Real.sqrt M)) := by
        have h := (hnorm₁.inv₀ hr₀_pos.ne').sub (tendsto_const_nhds (x := (1 : ℝ)))
        have hlim_eq : r₀⁻¹ - 1 = Real.sqrt M := by dsimp only [r₀]; rw [inv_inv]; ring
        rwa [hlim_eq] at h
      have h2 : Tendsto (fun n ↦ ‖lam₂ n‖⁻¹ - 1) atTop (𝓝 (Real.sqrt M)) := by
        have h := (hnorm₂.inv₀ hr₀_pos.ne').sub (tendsto_const_nhds (x := (1 : ℝ)))
        have hlim_eq : r₀⁻¹ - 1 = Real.sqrt M := by dsimp only [r₀]; rw [inv_inv]; ring
        rwa [hlim_eq] at h
      have hmul := h1.mul h2; rw [← sq, Real.sq_sqrt (by linarith)] at hmul
      have hdiv := (tendsto_const_nhds (x := M)).div hmul (by linarith : M ≠ 0)
      rwa [div_self (by linarith)] at hdiv
    filter_upwards [hcp0_ev,
      hsum_re_lim.eventually
        (lt_mem_nhds (by linarith : 2 * Real.sqrt M + 2 - δ / 2 < 2 * Real.sqrt M + 2)),
      hthr_lim.eventually
        (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + δ / 2))] with n hp'0 hre_gt hthr_lt hgt
    have hmargin := hδ_le (p' n 1 - -(2 * Real.sqrt M + 1)) ⟨p' n 1, ⟨hp'_mem n 1, hgt⟩, rfl⟩
    have hlam₁_ne : lam₁ n ≠ 0 := fun h0 ↦ by
      have h := hroot'₁ n; rw [h0, tsum_pow_at_zero, hp'0, Complex.ofReal_one] at h
      exact one_ne_zero h
    have hlam₂_ne : lam₂ n ≠ 0 := fun h0 ↦ by
      have h := hroot'₂ n; rw [h0, tsum_pow_at_zero, hp'0, Complex.ofReal_one] at h
      exact one_ne_zero h
    have hr₁_gt : 1 < ‖(lam₁ n)⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hlam₁_ne)).mpr (mem_ball_zero_iff.mp (hball₁ n))
    have hr₂_gt : 1 < ‖(lam₂ n)⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hlam₂_ne)).mpr (mem_ball_zero_iff.mp (hball₂ n))
    let q₁ : ℕ → ℂ := oneStepSeq (fun m ↦ (p' n m : ℂ)) (lam₁ n)⁻¹
    have hroot'₁_inv : ∑' m, (p' n m : ℂ) * (1 / (lam₁ n)⁻¹) ^ m = 0 := by
      simpa only [one_div, inv_inv] using hroot'₁ n
    have hq₁_le : ∀ m, ‖q₁ m‖ ≤ M / (‖lam₁ n‖⁻¹ - 1) := fun m ↦ by
      simpa only [norm_inv] using norm_oneStepSeq_le_div_of_tsum_inv_eq_zero
        (fun j ↦ by simpa [Complex.norm_real] using hM_abs n j) hr₁_gt hroot'₁_inv m
    have hident := one_sub_mul_tsum_oneStepSeq_eq
      (isBounded_range_of_norm_le_do hq₁_le) (mem_ball_zero_iff.mp (hball₂ n))
    change (1 - (lam₁ n)⁻¹ * lam₂ n) * ∑' m, q₁ m * (lam₂ n) ^ m =
      ∑' m, (p' n m : ℂ) * (lam₂ n) ^ m at hident
    rw [hroot'₂ n] at hident
    have hfac : 1 - (lam₁ n)⁻¹ * lam₂ n ≠ 0 := fun h0 ↦ by
      have hmul : (lam₁ n)⁻¹ * lam₂ n = 1 := (sub_eq_zero.mp h0).symm
      have heq : lam₂ n = lam₁ n := by
        calc lam₂ n = lam₁ n * ((lam₁ n)⁻¹ * lam₂ n) := by
              rw [← mul_assoc, mul_inv_cancel₀ hlam₁_ne, one_mul]
          _ = lam₁ n := by rw [hmul, mul_one]
      exact hne n heq.symm
    have hq₂_1_le := norm_oneStepSeq_le_div_of_tsum_inv_eq_zero hq₁_le hr₂_gt
      (by simpa only [one_div, inv_inv] using (mul_eq_zero.mp hident).resolve_left hfac) 1
    rw [norm_inv, div_div] at hq₂_1_le
    have hq₂_1_eq : oneStepSeq q₁ (lam₂ n)⁻¹ 1 = (p' n 1 : ℂ) + ((lam₁ n)⁻¹ + (lam₂ n)⁻¹) := by
      simp only [oneStepSeq_succ, oneStepSeq_zero, q₁, hp'0, Complex.ofReal_one, mul_one]; ring
    have hre_ge : 1 + δ / 2 ≤ (oneStepSeq q₁ (lam₂ n)⁻¹ 1).re := by
      rw [hq₂_1_eq, add_re, ofReal_re]; linarith
    have hnorm_ge : 1 + δ / 2 ≤ ‖oneStepSeq q₁ (lam₂ n)⁻¹ 1‖ :=
      hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    linarith
  filter_upwards [hcp0_ev, hnot_lt_ev, hnot_gt_ev] with n hp'0 h1 h2
  refine ⟨c n, hc_mem n, hp'0, ?_⟩
  linarith [le_of_not_gt h1, le_of_not_gt h2]

/-- **Conjugate-pair initial-coefficient forcing**: for a sequence of non-real roots `lam n`
with `0 ≤ (lam n).re`, `(lam n).im ≠ 0`, and `‖lam n‖ → (Real.sqrt (maxAbsCoeff S) + 1)⁻¹`,
eventually `∃ c ∈ ({-1, 1} : Set ℝ), c * p n 0 = 1 ∧
c * p n 1 = -(2 * Real.sqrt (maxAbsCoeff S) + 1)`. -/
theorem lemma43_part3_conj {S : Set ℝ} (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S)
    {p : ℕ → ℕ → ℝ} (hp : ∀ n j, p n j ∈ S) (hp0 : ∀ n, p n 0 ≠ 0)
    {lam : ℕ → ℂ} (hball : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1)
    (hre : ∀ n, 0 ≤ (lam n).re) (him : ∀ n, (lam n).im ≠ 0)
    (hroot : ∀ n, ∑' j, (p n j : ℂ) * (lam n) ^ j = 0)
    (hnorm : Tendsto (fun n ↦ ‖lam n‖) atTop (𝓝 (Real.sqrt (maxAbsCoeff S) + 1)⁻¹)) :
    ∀ᶠ n in atTop, ∃ c ∈ ({-1, 1} : Set ℝ),
      c * p n 0 = 1 ∧ c * p n 1 = -(2 * Real.sqrt (maxAbsCoeff S) + 1) := by
  obtain ⟨_, _, _, hr₀_lt, _⟩ := inv_sqrt_add_one_facts hS
  by_contra hnot_ev; rw [Filter.not_eventually] at hnot_ev
  obtain ⟨φ, hφ_mono, hφ_bad⟩ := extraction_of_frequently_atTop hnot_ev
  obtain ⟨ψ, p_lim, w_lim, hψ_mono, hp_lim_mem, hp_final, hw_lim, hw_lim_norm⟩ :=
    exists_subseq_limit_of_tendsto_norm hS.finite (fun k j ↦ hp (φ k) j) hr₀_lt
      (hnorm.comp hφ_mono.tendsto_atTop)
  let idx : ℕ → ℕ := φ ∘ ψ
  have hw_lim_re : 0 ≤ w_lim.re :=
    ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp hw_lim) fun m ↦ hre (idx m)
  have hp_lim_0 : p_lim 0 ≠ 0 := by
    obtain ⟨m, hm⟩ := (hp_final 0).exists; rw [← hm]; exact hp0 (idx m)
  have h2step_lim := abs_twoStepSeq_le_one_of_subseq_limit hS (fun m j ↦ hp (idx m) j)
    (fun m ↦ hp0 (idx m)) hp_final (fun m ↦ hball (idx m)) (fun m ↦ him (idx m))
    (fun m ↦ hroot (idx m)) hw_lim hw_lim_norm
  have hw_lim_eq := (extremal_of_abs_twoStepSeq_le_one hS hsym hp_lim_mem hp_lim_0
    hw_lim_norm hw_lim_re h2step_lim).1
  have hw_sub_lim : Tendsto (fun m ↦ lam (idx m)) atTop
      (𝓝 (((Real.sqrt (maxAbsCoeff S) + 1)⁻¹ : ℝ) : ℂ)) := hw_lim_eq ▸ hw_lim
  have hw_conj_lim : Tendsto (fun m ↦ starRingEnd ℂ (lam (idx m))) atTop
      (𝓝 (((Real.sqrt (maxAbsCoeff S) + 1)⁻¹ : ℝ) : ℂ)) := by
    have h := Complex.continuous_conj.continuousAt.tendsto.comp hw_sub_lim
    rwa [Complex.conj_ofReal] at h
  have hpart3 := lemma43_part3 hS hsym (fun m j ↦ hp (idx m) j) (fun m ↦ hp0 (idx m))
    (fun m ↦ hball (idx m))
    (fun m ↦ by simpa [mem_ball_zero_iff, Complex.norm_conj] using hball (idx m))
    (fun m h ↦ him (idx m) (Complex.conj_eq_iff_im.mp h.symm))
    (fun m ↦ hroot (idx m)) (fun m ↦ by rw [tsum_ofReal_mul_conj, hroot (idx m), map_zero])
    hw_sub_lim hw_conj_lim
  obtain ⟨m, hm⟩ := hpart3.exists; exact hφ_bad (ψ m) hm

/-- **Counterexample showing initial-coefficient forcing requires convergence to
`+(Real.sqrt M + 1)⁻¹`**:
for `S = {-9, -7, -1, 0, 1, 7, 9}`, `maxAbsCoeff S = 9`, `(Real.sqrt 9 + 1)⁻¹ = 1 / 4`, and for
every `n`, the polynomial `P_n(z) = (1 + 4 z)^2 / (1 + z) - 9 z^{2 n + 6}` has coefficients
in `S`, `p n 0 = 1`, `p n 1 = 7 ≠ -7`, and two distinct real roots `lam₁ n ≠ lam₂ n` in
`(-1 / 2, 0)` both converging to `-1 / 4` (so `‖lam₁ n‖ → 1 / 4` and `‖lam₂ n‖ → 1 / 4`). -/
theorem counterexample_lemma43_part3_negative_real :
    let S : Set ℝ := {-9, -7, -1, 0, 1, 7, 9}
    let p : ℕ → ℕ → ℝ := fun n j ↦
      if j = 0 then 1 else if j = 1 then 7
      else if j = 2 * n + 6 then 0 else if Even j then 9 else -9
    IsNormalizedCoeffSet S ∧ IsSymmetricCoeffSet S ∧ maxAbsCoeff S = 9 ∧
      (∀ n j, p n j ∈ S) ∧ (∀ n, p n 0 = 1) ∧ (∀ n, p n 1 = 7) ∧
      ∃ lam₁ lam₂ : ℕ → ℂ,
        (∀ n, lam₁ n ∈ Metric.ball (0 : ℂ) 1) ∧ (∀ n, lam₂ n ∈ Metric.ball (0 : ℂ) 1) ∧
        (∀ n, lam₁ n ≠ lam₂ n) ∧
        (∀ n, ∑' j, (p n j : ℂ) * (lam₁ n) ^ j = 0) ∧
        (∀ n, ∑' j, (p n j : ℂ) * (lam₂ n) ^ j = 0) ∧
        Tendsto (fun n ↦ ‖lam₁ n‖) atTop (𝓝 (Real.sqrt (maxAbsCoeff S) + 1)⁻¹) ∧
        Tendsto (fun n ↦ ‖lam₂ n‖) atTop (𝓝 (Real.sqrt (maxAbsCoeff S) + 1)⁻¹) := by
  let S : Set ℝ := {-9, -7, -1, 0, 1, 7, 9}
  let p : ℕ → ℕ → ℝ := fun n j ↦
    if j = 0 then 1 else if j = 1 then 7 else if j = 2 * n + 6 then 0 else if Even j then 9 else -9
  obtain ⟨hnormS, hsymS, hmax⟩ :=
    isNormalized_symmetric_seven (a := 7) (M := 9) (by norm_num) (by norm_num)
  have hp_mem : ∀ n j, p n j ∈ S := fun n j ↦ by dsimp only [p]; split_ifs <;> simp [S]
  have hsqrt9 : Real.sqrt 9 = 3 := by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos] <;> norm_num
  have hval : ∀ (n : ℕ) (x : ℝ), |x| < 1 →
      ∑' j : ℕ, (p n j : ℂ) * (x : ℂ) ^ j =
        (((1 + 4 * x) ^ 2 / (1 + x) - 9 * x ^ (2 * n + 6) : ℝ) : ℂ) := by
    intro n x hx1
    have hx_norm : ‖(x : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx1
    let g : ℕ → ℝ := fun j ↦ if j = 0 then 1 else if j = 1 then 7 else if Even j then 9 else -9
    have hdiff_single : ∀ j : ℕ, (p n j : ℂ) * (x : ℂ) ^ j =
        (g j : ℂ) * (x : ℂ) ^ j -
          (if j = 2 * n + 6 then (9 : ℂ) * (x : ℂ) ^ (2 * n + 6) else 0) := fun j ↦ by
      have hev : Even (2 * n + 6) := ⟨n + 3, by omega⟩
      by_cases hj : j = 2 * n + 6
      · subst hj; simp [p, g, hev]
      · simp [p, g, hj]
    have hsum_g : Summable (fun j : ℕ ↦ (g j : ℂ) * (x : ℂ) ^ j) :=
      summable_powerSeries_of_norm_le (M := 9)
        (fun j ↦ by dsimp only [g]; split_ifs <;> simp; norm_num) hx_norm
    have hsingle_sum : Summable (fun j : ℕ ↦
        if j = 2 * n + 6 then (9 : ℂ) * (x : ℂ) ^ (2 * n + 6) else 0) :=
      summable_of_ne_finset_zero (s := {2 * n + 6}) fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa using hj)
    have htsum_split : ∑' j : ℕ, (p n j : ℂ) * (x : ℂ) ^ j =
        (∑' j : ℕ, (g j : ℂ) * (x : ℂ) ^ j) - (9 : ℂ) * (x : ℂ) ^ (2 * n + 6) := by
      rw [tsum_congr hdiff_single, hsum_g.tsum_sub hsingle_sum, tsum_ite_eq]
    have hg_head : ∑ j ∈ Finset.range 2, (g j : ℂ) * (x : ℂ) ^ j = 1 + 7 * (x : ℂ) := by
      simp [Finset.sum_range_succ, g]
    have hg_tail : ∑' j : ℕ, (g (j + 2) : ℂ) * (x : ℂ) ^ (j + 2) =
        (9 : ℂ) * (x : ℂ) ^ 2 * (1 + (x : ℂ))⁻¹ := by
      have hc : (fun j : ℕ ↦ (g (j + 2) : ℂ) * (x : ℂ) ^ (j + 2)) =
          fun j : ℕ ↦ ((9 : ℂ) * (x : ℂ) ^ 2) * (-(x : ℂ)) ^ j := by
        ext j; dsimp only [g]; simp only [Nat.even_add_one, Nat.not_even_iff_odd]
        rcases Nat.even_or_odd j with hev | hodd
        · have hnot : ¬ Odd j := Nat.not_odd_iff_even.mpr hev
          simp [hnot, pow_add, hev.neg_pow]; ring
        · have hnot : ¬ Even j := Nat.not_even_iff_odd.mpr hodd
          simp [hodd, pow_add, hodd.neg_pow]; ring
      rw [hc, tsum_mul_left,
        tsum_geometric_of_norm_lt_one (by simpa only [norm_neg] using hx_norm), sub_neg_eq_add]
    have h1x_c : (1 : ℂ) + (x : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith [abs_lt.mp hx1] : (1 : ℝ) + x ≠ 0)
    rw [htsum_split, ← hsum_g.sum_add_tsum_nat_add 2, hg_head, hg_tail]
    push_cast; field_simp [h1x_c]; ring
  let f : ℕ → ℝ → ℝ := fun n x ↦ (1 + 4 * x) ^ 2 / (1 + x) - 9 * x ^ (2 * n + 6)
  have hf_cont : ∀ n, ContinuousOn (f n) (Set.Icc (-3 / 8 : ℝ) (-1 / 8)) := fun n ↦
    ContinuousOn.sub
      (ContinuousOn.div ((continuous_const.add (continuous_id.const_mul 4)).pow 2).continuousOn
        (continuous_const.add continuous_id).continuousOn fun _ hx ↦ by linarith [hx.1])
      ((continuous_pow (2 * n + 6)).continuousOn.const_mul 9)
  have hf_at_quarter : ∀ n, f n (-1 / 4) < 0 := fun n ↦ by
    dsimp only [f]
    have hzero : (1 + 4 * (-1 / 4 : ℝ)) ^ 2 / (1 + (-1 / 4 : ℝ)) = 0 := by norm_num
    have hpow_pos : 0 < (-1 / 4 : ℝ) ^ (2 * n + 6) := by
      have hidx : 2 * n + 6 = 2 * (n + 3) := by omega
      rw [hidx, pow_mul]; exact pow_pos (by norm_num) (n + 3)
    linarith
  let δ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 3)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by dsimp only [δ]; positivity
  have hδ_le_eighth : ∀ n, δ n ≤ 1 / 8 := fun n ↦
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 3 ≤ n + 3)).trans_eq (by norm_num)
  have hf_pm_pos : ∀ (n : ℕ) (s : ℝ), s = -1 ∨ s = 1 → 0 < f n (-1 / 4 + s * δ n) := by
    intro n s hs; dsimp only [f]
    have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hden_pos : 0 < 1 + (-1 / 4 + s * δ n) := by
      rcases hs with rfl | rfl <;> linarith [hδ_pos n, hδ_le_eighth n]
    have hden_le : 1 + (-1 / 4 + s * δ n) ≤ 7 / 8 := by
      rcases hs with rfl | rfl <;> linarith [hδ_pos n, hδ_le_eighth n]
    have hnum_eq : (1 + 4 * (-1 / 4 + s * δ n)) ^ 2 = 16 * (δ n) ^ 2 := by
      calc (1 + 4 * (-1 / 4 + s * δ n)) ^ 2 = 16 * s ^ 2 * (δ n) ^ 2 := by ring
        _ = 16 * (δ n) ^ 2 := by rw [hs_sq]; ring
    have hfirst_ge : (128 / 7 : ℝ) * (δ n) ^ 2 ≤
        (1 + 4 * (-1 / 4 + s * δ n)) ^ 2 / (1 + (-1 / 4 + s * δ n)) := by
      rw [hnum_eq, le_div_iff₀ hden_pos]; nlinarith [sq_nonneg (δ n)]
    have hpow_le : (-1 / 4 + s * δ n) ^ (2 * n + 6) ≤ (1 / 2 : ℝ) ^ (2 * n + 6) := by
      have hev : Even (2 * n + 6) := ⟨n + 3, by omega⟩
      rw [← hev.pow_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ _; rw [abs_le]
      rcases hs with rfl | rfl <;> constructor <;> linarith [hδ_pos n, hδ_le_eighth n]
    have h2n6_eq : (1 / 2 : ℝ) ^ (2 * n + 6) = (δ n) ^ 2 := by
      dsimp only [δ]; rw [← pow_mul]; congr 1; omega
    have hsq_pos : 0 < (δ n) ^ 2 := sq_pos_of_pos (hδ_pos n); linarith
  have hex_x₁ : ∀ n, ∃ x₁ ∈ Set.Ioo (-1 / 4 - δ n) (-1 / 4), f n x₁ = 0 := fun n ↦
    intermediate_value_Ioo' (by linarith [hδ_pos n])
      ((hf_cont n).mono (Set.Icc_subset_Icc (by linarith [hδ_le_eighth n]) (by norm_num)))
      ⟨hf_at_quarter n, by
        have h := hf_pm_pos n (-1) (Or.inl rfl)
        rwa [show (-1 / 4 : ℝ) + -1 * δ n = -1 / 4 - δ n by ring] at h⟩
  have hex_x₂ : ∀ n, ∃ x₂ ∈ Set.Ioo (-1 / 4) (-1 / 4 + δ n), f n x₂ = 0 := fun n ↦
    intermediate_value_Ioo (by linarith [hδ_pos n])
      ((hf_cont n).mono (Set.Icc_subset_Icc (by norm_num) (by linarith [hδ_le_eighth n])))
      ⟨hf_at_quarter n, by have h := hf_pm_pos n 1 (Or.inr rfl); rwa [one_mul] at h⟩
  choose x₁ hx₁_mem hx₁_root using hex_x₁; choose x₂ hx₂_mem hx₂_root using hex_x₂
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    exact h0.congr fun n ↦ by dsimp only [δ]; rw [← pow_add, Nat.add_comm 3 n]
  refine ⟨hnormS, hsymS, hmax, hp_mem, fun _ ↦ rfl, fun _ ↦ rfl,
    fun n ↦ (x₁ n : ℂ), fun n ↦ (x₂ n : ℂ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [(hx₁_mem n).1, (hx₁_mem n).2, hδ_le_eighth n]
  · intro n; rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [(hx₂_mem n).1, (hx₂_mem n).2, hδ_le_eighth n]
  · intro n h; have heq := Complex.ofReal_injective h; linarith [(hx₁_mem n).2, (hx₂_mem n).1]
  · intro n
    have hlt1 : |x₁ n| < 1 :=
      abs_lt.mpr ⟨by linarith [(hx₁_mem n).1, hδ_le_eighth n], by linarith [(hx₁_mem n).2]⟩
    rw [hval n (x₁ n) hlt1]; change ((f n (x₁ n) : ℝ) : ℂ) = 0; rw [hx₁_root n, Complex.ofReal_zero]
  · intro n
    have hlt2 : |x₂ n| < 1 :=
      abs_lt.mpr ⟨by linarith [(hx₂_mem n).1], by linarith [(hx₂_mem n).2, hδ_le_eighth n]⟩
    rw [hval n (x₂ n) hlt2]; change ((f n (x₂ n) : ℝ) : ℂ) = 0; rw [hx₂_root n, Complex.ofReal_zero]
  · have hx₁_lo : Tendsto (fun n ↦ -1 / 4 - δ n) atTop (𝓝 (-1 / 4 : ℝ)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hδ_lim
    have hx₁_lim : Tendsto x₁ atTop (𝓝 (-1 / 4 : ℝ)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hx₁_lo tendsto_const_nhds
        (fun n ↦ (hx₁_mem n).1.le) (fun n ↦ (hx₁_mem n).2.le)
    rw [hmax, hsqrt9]
    simpa only [Function.comp_def, Complex.norm_real, Real.norm_eq_abs,
      show |-1 / 4| = (3 + 1 : ℝ)⁻¹ by norm_num] using
      (continuous_abs.continuousAt.tendsto.comp hx₁_lim)
  · have hx₂_hi : Tendsto (fun n ↦ -1 / 4 + δ n) atTop (𝓝 (-1 / 4 : ℝ)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hδ_lim
    have hx₂_lim : Tendsto x₂ atTop (𝓝 (-1 / 4 : ℝ)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx₂_hi
        (fun n ↦ (hx₂_mem n).1.le) (fun n ↦ (hx₂_mem n).2.le)
    rw [hmax, hsqrt9]
    simpa only [Function.comp_def, Complex.norm_real, Real.norm_eq_abs,
      show |-1 / 4| = (3 + 1 : ℝ)⁻¹ by norm_num] using
      (continuous_abs.continuousAt.tendsto.comp hx₂_lim)

end Lemma43Part3

section Theorem44

/-- **No non-real roots approaching `(Real.sqrt M + 1)⁻¹`**: if `S` is a finite
nonempty symmetric normalized set of real numbers and `M = maxAbsCoeff S`, there is no sequence
`lam : ℕ → ℂ` in `sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal` such that
`‖lam n‖ → (Real.sqrt M + 1)⁻¹`. -/
theorem not_tendsto_norm_sigmaSet_sdiff_real {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S)
    {lam : ℕ → ℂ} (hmem : ∀ n, lam n ∈ sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal)
    (hnorm : Tendsto (fun n ↦ ‖lam n‖) atTop (𝓝 (Real.sqrt (maxAbsCoeff S) + 1)⁻¹)) :
    False := by
  obtain ⟨_, _, _, hr₀_lt, _⟩ := inv_sqrt_add_one_facts hS
  have hex_w : ∀ n, ∃ w : ℂ, 0 ≤ w.re ∧ 0 ≤ w.im ∧ ‖w‖ = ‖lam n‖ ∧
      w ∉ Set.range Complex.ofReal ∧ w ∈ sigmaSet (Complex.ofReal '' S) := fun n ↦ by
    obtain ⟨w, hre, him, hwn, hwreal, hwsigma⟩ := first_quadrant_reduction hsym (lam n)
    exact ⟨w, hre, him, hwn, fun h ↦ (hmem n).2 (hwreal.mp h), hwsigma.mpr (hmem n).1⟩
  choose w hw_re hw_im hw_norm_eq hw_nreal hw_sigma using hex_w
  have hw_im_ne : ∀ n, (w n).im ≠ 0 := fun n him0 ↦
    hw_nreal n ⟨(w n).re, Complex.ext rfl him0.symm⟩
  choose p hp hp0 hroot using fun n ↦
    ((mem_sigmaSet_image_ofReal_iff hS.finite.isBounded).mp (hw_sigma n)).2
  have hw_norm_lim : Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 (Real.sqrt (maxAbsCoeff S) + 1)⁻¹) :=
    hnorm.congr fun n ↦ (hw_norm_eq n).symm
  obtain ⟨φ, p_lim, w_lim, hφ_mono, hp_lim_mem, hp_final, hw_lim, hw_lim_norm⟩ :=
    exists_subseq_limit_of_tendsto_norm hS.finite hp hr₀_lt hw_norm_lim
  have hw_lim_re : 0 ≤ w_lim.re :=
    ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp hw_lim) fun k ↦ hw_re (φ k)
  have hp_lim_0 : p_lim 0 ≠ 0 := by
    obtain ⟨k, hk⟩ := (hp_final 0).exists; rw [← hk]; exact hp0 (φ k)
  have h2step_lim := abs_twoStepSeq_le_one_of_subseq_limit hS (fun k j ↦ hp (φ k) j)
    (fun k ↦ hp0 (φ k)) hp_final (fun k ↦ sigmaSet_subset_ball _ (hw_sigma (φ k)))
    (fun k ↦ hw_im_ne (φ k)) (fun k ↦ hroot (φ k)) hw_lim hw_lim_norm
  obtain ⟨_, c₀, hc₀_mem, _, hcp1_lim, _⟩ :=
    extremal_of_abs_twoStepSeq_le_one hS hsym hp_lim_mem hp_lim_0 hw_lim_norm hw_lim_re h2step_lim
  have h2M_mem : 2 * Real.sqrt (maxAbsCoeff S) + 1 ∈ S := by
    have hcp1_S : c₀ * p_lim 1 ∈ S := by
      rcases hc₀_mem with rfl | h
      · simpa using neg_mem_of_isSymmetricCoeffSet hsym (hp_lim_mem 1)
      · rw [Set.mem_singleton_iff] at h; subst h; simpa using hp_lim_mem 1
    have hneg := neg_mem_of_isSymmetricCoeffSet hsym hcp1_S
    rwa [show -(c₀ * p_lim 1) = 2 * Real.sqrt (maxAbsCoeff S) + 1 by linarith] at hneg
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (lemma43_part3_conj hS hsym
    (fun k j ↦ hp (φ k) j) (fun k ↦ hp0 (φ k)) (fun k ↦ sigmaSet_subset_ball _ (hw_sigma (φ k)))
    (fun k ↦ hw_re (φ k)) (fun k ↦ hw_im_ne (φ k)) (fun k ↦ hroot (φ k))
    (hw_norm_lim.comp hφ_mono.tendsto_atTop))
  choose c hc_mem hcp0_k hcp1_k using fun m ↦ hK₀ (m + K₀) (Nat.le_add_left K₀ m)
  have hp_shift_mem : ∀ m j, c m * p (φ (m + K₀)) j ∈ S := fun m j ↦ by
    rcases hc_mem m with h | h
    · rw [h]; simpa using neg_mem_of_isSymmetricCoeffSet hsym (hp (φ (m + K₀)) j)
    · rw [Set.mem_singleton_iff] at h; rw [h]; simpa using hp (φ (m + K₀)) j
  have hpart2 := lemma43_part2 hS h2M_mem hp_shift_mem hcp0_k hcp1_k
    (fun m ↦ sigmaSet_subset_ball _ (hw_sigma (φ (m + K₀))))
    (fun m ↦ sigmaSet_subset_ball _ (hw_sigma (φ (m + K₀))))
    (fun m ↦ tsum_const_mul_ofReal_eq_zero (c m) (hroot (φ (m + K₀))))
    (fun m ↦ tsum_const_mul_ofReal_eq_zero (c m) (hroot (φ (m + K₀))))
    ((hw_norm_lim.comp hφ_mono.tendsto_atTop).comp (tendsto_add_atTop_nat K₀))
    ((hw_norm_lim.comp hφ_mono.tendsto_atTop).comp (tendsto_add_atTop_nat K₀))
  obtain ⟨m, hm⟩ := hpart2.1.exists; exact hw_im_ne (φ (m + K₀)) hm.1

/-- **Strict lower bound on `outerRadius S`**: for any finite nonempty symmetric
normalized set of real numbers `S`, `(Real.sqrt (maxAbsCoeff S) + 1)⁻¹ < outerRadius S`. -/
theorem inv_sqrt_maxAbsCoeff_add_one_lt_outerRadius {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) :
    (Real.sqrt (maxAbsCoeff S) + 1)⁻¹ < outerRadius S := by
  let r₀ : ℝ := (Real.sqrt (maxAbsCoeff S) + 1)⁻¹
  have hle : r₀ ≤ outerRadius S := inv_sqrt_maxAbsCoeff_add_one_le_outerRadius hS hsym
  by_contra hnot_lt
  have heq : outerRadius S = r₀ := le_antisymm (le_of_not_gt hnot_lt) hle
  obtain ⟨_, _, hr₀_pos, _, _⟩ := inv_sqrt_add_one_facts hS
  have hbdd := bddAbove_outerRadius_set
    (nonempty_sigmaSet_sdiff_real_of_isNormalized_isSymmetric hS hsym)
  have hex_lam : ∀ n : ℕ, ∃ z ∈ sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal,
      ‖z‖ < r₀ + 1 / ((n : ℝ) + 1) := fun n ↦ by
    by_contra hnone; push Not at hnone
    have hsub : sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal ⊆
        {z : ℂ | r₀ + 1 / ((n : ℝ) + 1) ≤ ‖z‖ ∧ ‖z‖ < 1} := fun z hz ↦
      ⟨hnone z hz, mem_ball_zero_iff.mp (sigmaSet_subset_ball _ hz.1)⟩
    have hle' := le_outerRadius_of_subset_annulus (by positivity) hsub hbdd
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  choose lam hlam_mem hlam_lt using hex_lam
  have hlim : Tendsto (fun n ↦ ‖lam n‖) atTop (𝓝 r₀) := by
    have hrhs_lim : Tendsto (fun n : ℕ ↦ r₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 r₀) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
      (fun n ↦ inv_sqrt_maxAbsCoeff_add_one_le_norm_of_mem_sigmaSet_sdiff_real hS (hlam_mem n))
      (fun n ↦ (hlam_lt n).le)
  exact not_tendsto_norm_sigmaSet_sdiff_real hS hsym hlam_mem hlim

/-- **Explicit upper bound on `outerRadius S`**: for any finite nonempty symmetric
normalized set of real numbers `S`, `outerRadius S` is at most
`(Real.sqrt (maxAbsCoeff S + sSup {s ∈ S | 1 ≤ s ∧ s < 2 * Real.sqrt (maxAbsCoeff S) + 1}))⁻¹`. -/
theorem outerRadius_le_inv_sqrt_add {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) :
    outerRadius S ≤
      (Real.sqrt (maxAbsCoeff S +
        sSup {s ∈ S | 1 ≤ s ∧ s < 2 * Real.sqrt (maxAbsCoeff S) + 1}))⁻¹ := by
  let M : ℝ := maxAbsCoeff S
  let K : Set ℝ := {s ∈ S | 1 ≤ s ∧ s < 2 * Real.sqrt M + 1}
  obtain ⟨hM1, _, _, _, _⟩ := inv_sqrt_add_one_facts hS
  have hKfin : K.Finite := hS.finite.subset fun _ h ↦ h.1
  have hKne : K.Nonempty := ⟨1, hS.one_mem, le_rfl, by linarith⟩
  let k : ℝ := sSup K
  have hk_mem_K : k ∈ K := by
    have hmax := hKfin.toFinset.max'_mem (hKfin.toFinset_nonempty.mpr hKne)
    have hsup : sSup K = hKfin.toFinset.max' (hKfin.toFinset_nonempty.mpr hKne) :=
      le_antisymm (csSup_le hKne fun _ hx ↦ Finset.le_max' _ _ (hKfin.mem_toFinset.mpr hx))
        (le_csSup hKfin.bddAbove ((hKfin.mem_toFinset).mp hmax))
    change sSup K ∈ K; rw [hsup]; exact (hKfin.mem_toFinset).mp hmax
  obtain ⟨hk_S, hk_ge1, hk_lt⟩ := hk_mem_K
  have hdisc : 0 < 4 * M - (k - 1) ^ 2 := by
    have hsq : (k - 1) ^ 2 < (2 * Real.sqrt M) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
    rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq; linarith
  have hMk_pos : 0 < M + k := by linarith
  let x₀ : ℝ := (k + 1) / (2 * (M + k))
  let y₀ : ℝ := Real.sqrt (4 * M - (k - 1) ^ 2) / (2 * (M + k))
  let z₀ : ℂ := ⟨x₀, y₀⟩
  have hy₀_pos : 0 < y₀ := div_pos (Real.sqrt_pos.mpr hdisc) (by positivity)
  have hsq_disc : Real.sqrt (4 * M - (k - 1) ^ 2) ^ 2 = 4 * M - (k - 1) ^ 2 := Real.sq_sqrt hdisc.le
  have hz₀_norm_sq : ‖z₀‖ ^ 2 = (M + k)⁻¹ := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h1 : x₀ * x₀ + y₀ * y₀ =
        ((k + 1) ^ 2 + Real.sqrt (4 * M - (k - 1) ^ 2) ^ 2) / (4 * (M + k) ^ 2) := by
      dsimp only [x₀, y₀]; field_simp; ring
    have hnum : (k + 1) ^ 2 + (4 * M - (k - 1) ^ 2) = 4 * (M + k) := by ring
    dsimp only [z₀]; rw [h1, hsq_disc, hnum]; field_simp [hMk_pos.ne']
  have hz₀_norm : ‖z₀‖ = (Real.sqrt (M + k))⁻¹ :=
    (sq_eq_sq₀ (norm_nonneg z₀) (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp
      (by rw [hz₀_norm_sq, inv_pow, Real.sq_sqrt hMk_pos.le])
  have hz₀_lt : ‖z₀‖ < 1 := by
    rw [hz₀_norm]
    exact inv_lt_one_of_one_lt₀ (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by linarith))
  have hz₀_nreal : z₀ ∉ Set.range Complex.ofReal := by
    rintro ⟨x, hx⟩; have him := congrArg Complex.im hx
    simp only [Complex.ofReal_im, z₀] at him; exact hy₀_pos.ne' him.symm
  have hz₀_quad : 1 - ((k + 1 : ℝ) : ℂ) * z₀ + ((M + k : ℝ) : ℂ) * z₀ ^ 2 = 0 := by
    have hsq_disc' : Real.sqrt (M * 4 - (k - 1) ^ 2) ^ 2 = 4 * M - (k - 1) ^ 2 := by
      rw [mul_comm M 4]; exact hsq_disc
    apply Complex.ext
    · simp only [sub_re, add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        sq, zero_re, z₀, x₀, y₀]; field_simp [hMk_pos.ne']; rw [hsq_disc']; nlinarith
    · simp only [sub_im, add_im, one_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        sq, zero_im, z₀, x₀, y₀]; field_simp [hMk_pos.ne']; ring
  let p : ℕ → ℝ := fun j ↦ if j = 0 then 1 else if j = 1 then -k else M
  have hp_mem : ∀ j, p j ∈ S := fun j ↦ by
    rcases j with _ | _ | j
    · simpa [p] using hS.one_mem
    · simpa [p] using neg_mem_of_isSymmetricCoeffSet hsym hk_S
    · simpa [p] using maxAbsCoeff_mem_of_isSymmetric_finite hS.finite hS.nonempty hsym
  have hroot : ∑' j : ℕ, (p j : ℂ) * z₀ ^ j = 0 := by
    have hsplit := (summable_ofReal_powerSeries_of_isBounded hS.finite.isBounded
      hp_mem hz₀_lt).sum_add_tsum_nat_add 2
    have hhead : ∑ j ∈ Finset.range 2, (p j : ℂ) * z₀ ^ j = 1 - (k : ℂ) * z₀ := by
      simp [Finset.sum_range_succ, p]; ring
    have htail : ∑' j : ℕ, (p (j + 2) : ℂ) * z₀ ^ (j + 2) = (M : ℂ) * z₀ ^ 2 * (1 - z₀)⁻¹ := by
      rw [show (fun j : ℕ ↦ (p (j + 2) : ℂ) * z₀ ^ (j + 2)) =
        fun j : ℕ ↦ (M : ℂ) * z₀ ^ (j + 2) by ext j; simp [p], tsum_tail_ge_two_eq M hz₀_lt]
    have h1z : 1 - z₀ ≠ 0 := fun h0 ↦ by
      have heq1 : z₀ = 1 := (sub_eq_zero.mp h0).symm; rw [heq1, norm_one] at hz₀_lt
      exact lt_irrefl 1 hz₀_lt
    rw [← hsplit, hhead, htail]
    have hnum_eq : (1 - (k : ℂ) * z₀) * (1 - z₀) + (M : ℂ) * z₀ ^ 2 =
        1 - ((k + 1 : ℝ) : ℂ) * z₀ + ((M + k : ℝ) : ℂ) * z₀ ^ 2 := by push_cast; ring
    calc 1 - (k : ℂ) * z₀ + (M : ℂ) * z₀ ^ 2 * (1 - z₀)⁻¹
          = ((1 - (k : ℂ) * z₀) * (1 - z₀) + (M : ℂ) * z₀ ^ 2) * (1 - z₀)⁻¹ := by field_simp [h1z]
      _ = (1 - ((k + 1 : ℝ) : ℂ) * z₀ + ((M + k : ℝ) : ℂ) * z₀ ^ 2) * (1 - z₀)⁻¹ := by rw [hnum_eq]
      _ = 0 := by rw [hz₀_quad, zero_mul]
  exact (outerRadius_le_norm_of_mem_sdiff ⟨(mem_sigmaSet_image_ofReal_iff
    hS.finite.isBounded).mpr ⟨hz₀_lt, p, hp_mem, by simp [p], hroot⟩, hz₀_nreal⟩).trans_eq
    hz₀_norm

end Theorem44
end Papers.arxiv_2505_18317
