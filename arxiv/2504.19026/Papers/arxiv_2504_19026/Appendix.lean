module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Smooth Approximations
   of the Rounding Function", arXiv:2504.19026 (v1), https://arxiv.org/abs/2504.19026v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2504_19026.Defs
public import Papers.arxiv_2504_19026.Convergence
public import Papers.arxiv_2504_19026.Smoothness
public import Papers.arxiv_2504_19026.Truncation

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Smooth Approximations of the Rounding Function: Appendix A and Floor-Window Analysis

This module formalizes the Python reference constructions and numerical regularization remarks
in Appendix A of Stanislav Semenov, *Smooth Approximations of the Rounding Function*
(`arXiv:2504.19026v1`), together with their piecewise smoothness on open unit intervals and jump
discontinuities induced by `np.floor(xi)`.

## Main declarations

- `Papers.arxiv_2504_19026.tendsto_roundNormWindowAddReg_intCast`,
  `Papers.arxiv_2504_19026.tendsto_roundNormWindowAddReg_zero_of_not_int`,
  `Papers.arxiv_2504_19026.tendsto_roundNormWindowReg_intCast`, and
  `Papers.arxiv_2504_19026.tendsto_roundNormWindowReg_zero_of_not_int`: fixed-`eps > 0`
  asymptotic behavior as `k → ∞` (converging to `m` at integers and `0` away from integers).
- `Papers.arxiv_2504_19026.tendsto_roundNormWindowAddReg_nhdsGT` and
  `Papers.arxiv_2504_19026.tendsto_roundNormWindowReg_nhdsGT`: recovery of `roundNormWindow` as
  `eps → 0⁺`.
- `Papers.arxiv_2504_19026.preciseNeighborWindow`,
  `Papers.arxiv_2504_19026.smoothRoundPreciseNum`,
  `Papers.arxiv_2504_19026.smoothRoundPreciseDen`, and
  `Papers.arxiv_2504_19026.smoothRoundPrecise`: Appendix A's 4-neighbor construction
  `[⌊x⌋ - 1, ⌊x⌋ + 2]` with additive `eps` denominator regularization.
- `Papers.arxiv_2504_19026.abs_roundNorm_sub_smoothRoundPrecise_zero_le`,
  `Papers.arxiv_2504_19026.tendsto_smoothRoundPrecise_zero_classicalRound`,
  `Papers.arxiv_2504_19026.tendsto_smoothRoundPrecise_zero_midpointRound`, and
  `Papers.arxiv_2504_19026.tendsto_smoothRoundPrecise_nhdsGT`: `O(exp (-2 * k))` truncation
  bound and convergence for the 4-neighbor formula (`eps = 0` and `eps → 0⁺`).
- `Papers.arxiv_2504_19026.contDiffOn_roundSigmaWindow_Ioo`,
  `Papers.arxiv_2504_19026.contDiffOn_roundNormWindow_Ioo`,
  `Papers.arxiv_2504_19026.contDiffOn_roundNormWindowAddReg_Ioo`,
  `Papers.arxiv_2504_19026.contDiffOn_roundNormWindowReg_ten_Ioo`, and
  `Papers.arxiv_2504_19026.contDiffOn_smoothRoundPrecise_Ioo`: piecewise `C^∞` regularity on
  each open unit interval `(m, m + 1)`.
- `Papers.arxiv_2504_19026.not_continuousAt_roundSigmaWindow_zero`,
  `Papers.arxiv_2504_19026.not_continuousAt_roundNormWindow_intCast`,
  `Papers.arxiv_2504_19026.not_continuousAt_roundNormWindowAddReg_zero`, and
  `Papers.arxiv_2504_19026.not_continuousAt_smoothRoundPrecise_intCast`: jump discontinuities
  at integers caused by `⌊x⌋` window switching.

## Source correspondence

- Appendix A (`rounding_function.tex`, lines 293–307, 311–342,
  374): `preciseNeighborWindow`, `smoothRoundPrecise`, fixed-`eps` vs `eps → 0⁺` regularization
  limits, piecewise `C^∞` regularity on `(m, m + 1)`, and integer jump discontinuities.
- Conclusion (`rounding_function.tex`, line 256): contrasts the
  infinite-sum `C^∞(ℝ)` constructions (`Smoothness.lean`) with the `np.floor(xi)`-based finite
  implementations in Appendix A.
-/

public section

namespace Papers.arxiv_2504_19026

open Filter Real Set
open scoped Topology

/-! ### Section A.1: Fixed-`eps` and `eps → 0⁺` Regularization Limits -/

private lemma tendsto_finset_sum {α ι : Type*} {s : Finset ι} {f : ι → α → ℝ}
    {l : Filter α} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_mul_exp_neg_mul_zero {d : ℝ} (hd : 0 < d) :
    Tendsto (fun k : ℝ ↦ k * Real.exp (-k * d)) atTop (𝓝 0) := by
  have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hd)
  have hmul : Tendsto (fun k : ℝ ↦ d⁻¹ * ((d * k) ^ 1 * Real.exp (-(d * k)))) atTop (𝓝 0) := by
    simpa [mul_zero] using hbase.const_mul d⁻¹
  refine hmul.congr fun k ↦ ?_
  rw [pow_one, mul_comm d k, neg_mul_comm]
  field_simp [hd.ne']

private lemma tendsto_rho_zero_of_ne {n : ℤ} {x : ℝ} (hne : x ≠ (n : ℝ)) :
    Tendsto (fun k : ℝ ↦ rho n x k) atTop (𝓝 0) := by
  have hd : 0 < |x - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  refine squeeze_zero' (eventually_ge_atTop (0 : ℝ) |>.mono fun _ hk ↦ rho_nonneg n x hk)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun _ hk ↦ rho_le_exp n x hk)
    (tendsto_mul_exp_neg_mul_zero hd)

private lemma rho_intCast_self (m : ℤ) (k : ℝ) : rho m (m : ℝ) k = k / 4 := by
  rw [rho_def, sub_self, mul_zero, Real.sigmoid_zero]
  ring

private lemma tendsto_finset_num_zero_of_not_int (s : Finset ℤ) {x : ℝ}
    (hx : ∀ m : ℤ, x ≠ (m : ℝ)) :
    Tendsto (fun k : ℝ ↦ ∑ n ∈ s, (n : ℝ) * rho n x k) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∑ n ∈ s, ((n : ℝ) * 0) := by simp
  rw [h0]
  refine tendsto_finset_sum fun n _ ↦ ?_
  exact (tendsto_rho_zero_of_ne (hx n)).const_mul (n : ℝ)

private lemma tendsto_finset_den_zero_of_not_int (s : Finset ℤ) {x : ℝ}
    (hx : ∀ m : ℤ, x ≠ (m : ℝ)) :
    Tendsto (fun k : ℝ ↦ ∑ n ∈ s, rho n x k) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∑ _n ∈ s, (0 : ℝ) := by simp
  rw [h0]
  exact tendsto_finset_sum fun n _ ↦ tendsto_rho_zero_of_ne (hx n)

private lemma tendsto_finset_den_atTop_of_mem {s : Finset ℤ} {m : ℤ} (hm : m ∈ s) :
    Tendsto (fun k : ℝ ↦ ∑ n ∈ s, rho n (m : ℝ) k) atTop atTop := by
  have hdiv : Tendsto (fun k : ℝ ↦ k / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  refine tendsto_atTop_mono' atTop ?_ hdiv
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with k hk
  rw [← rho_intCast_self m k]
  exact Finset.single_le_sum (fun n _ ↦ rho_nonneg n (m : ℝ) hk) hm

private lemma tendsto_finset_weighted_ratio_add_intCast {s : Finset ℤ} {m : ℤ} (hm : m ∈ s)
    (eps : ℝ) :
    Tendsto (fun k : ℝ ↦
      (∑ n ∈ s, (n : ℝ) * rho n (m : ℝ) k) / ((∑ n ∈ s, rho n (m : ℝ) k) + eps))
      atTop (𝓝 (m : ℝ)) := by
  let D : ℝ → ℝ := fun k ↦ ∑ n ∈ s, rho n (m : ℝ) k
  let E : ℝ → ℝ := fun k ↦ ∑ n ∈ s, ((n : ℝ) - (m : ℝ)) * rho n (m : ℝ) k
  have hD_top : Tendsto D atTop atTop := tendsto_finset_den_atTop_of_mem hm
  have hD_eps_top : Tendsto (fun k ↦ D k + eps) atTop atTop :=
    hD_top.atTop_add tendsto_const_nhds
  have hD_eps_inv : Tendsto (fun k ↦ (D k + eps)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hD_eps_top
  have hE_zero : Tendsto E atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _n ∈ s, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum fun n _ ↦ ?_
    rcases eq_or_ne n m with rfl | hne
    · simp
    · simpa [mul_zero] using (tendsto_rho_zero_of_ne (by exact_mod_cast hne.symm)).const_mul
        ((n : ℝ) - (m : ℝ))
  have h_quot : Tendsto (fun k ↦ D k / (D k + eps)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k ↦ 1 - eps * (D k + eps)⁻¹) atTop (𝓝 (1 - eps * 0)) :=
      tendsto_const_nhds.sub (hD_eps_inv.const_mul eps)
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hD_eps_top.eventually_gt_atTop 0] with k hk
    have hk_ne : D k + eps ≠ 0 := hk.ne'
    field_simp [hk_ne]
    ring
  have h_err : Tendsto (fun k ↦ E k * (D k + eps)⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using hE_zero.mul hD_eps_inv
  have h_all := (h_quot.const_mul (m : ℝ)).add h_err
  rw [mul_one, add_zero] at h_all
  refine h_all.congr' ?_
  filter_upwards [hD_eps_top.eventually_gt_atTop 0] with k _
  have hsplit : (∑ n ∈ s, (n : ℝ) * rho n (m : ℝ) k) = (m : ℝ) * D k + E k := by
    dsimp [D, E]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hsplit, add_div, mul_div_assoc', div_eq_mul_inv (E k)]

/-- For fixed `eps : ℝ` and `R ≥ 0`, `roundNormWindowAddReg (m : ℝ) k eps R → m` as `k → ∞` at
every integer `m : ℤ`. -/
theorem tendsto_roundNormWindowAddReg_intCast (m : ℤ) (eps : ℝ) {R : ℤ} (hR : 0 ≤ R) :
    Tendsto (fun k : ℝ ↦ roundNormWindowAddReg (m : ℝ) k eps R) atTop (𝓝 (m : ℝ)) := by
  have hmem : m ∈ neighborWindow (m : ℝ) R := by
    rw [mem_neighborWindow_iff, Int.floor_intCast]
    omega
  simpa only [roundNormWindowAddReg_def, roundNormWindowNum_def, roundNormWindowDen_def] using
    tendsto_finset_weighted_ratio_add_intCast hmem eps

/-- For any non-integer `x : ℝ` and fixed `eps > 0`, `roundNormWindowAddReg x k eps R → 0` as
`k → ∞` (showing that fixed additive denominator regularization forces non-integers to `0` at
extreme sharpness). -/
theorem tendsto_roundNormWindowAddReg_zero_of_not_int {x eps : ℝ} (hx : ∀ m : ℤ, x ≠ (m : ℝ))
    (heps : 0 < eps) (R : ℤ) :
    Tendsto (fun k : ℝ ↦ roundNormWindowAddReg x k eps R) atTop (𝓝 0) := by
  have hnum := tendsto_finset_num_zero_of_not_int (neighborWindow x R) hx
  have hden := tendsto_finset_den_zero_of_not_int (neighborWindow x R) hx
  have htot : Tendsto (fun k : ℝ ↦ roundNormWindowDen x k R + eps) atTop (𝓝 (0 + eps)) :=
    hden.add tendsto_const_nhds
  rw [zero_add] at htot
  have hlim : Tendsto (fun k : ℝ ↦ roundNormWindowNum x k R / (roundNormWindowDen x k R + eps))
      atTop (𝓝 (0 / eps)) :=
    hnum.div htot heps.ne'
  simpa only [roundNormWindowAddReg_def, zero_div] using hlim

/-- For any fixed `eps : ℝ` and `R ≥ 0`, `roundNormWindowReg (m : ℝ) k eps R → m` as `k → ∞` at
every integer `m : ℤ`. -/
theorem tendsto_roundNormWindowReg_intCast (m : ℤ) (eps : ℝ) {R : ℤ} (hR : 0 ≤ R) :
    Tendsto (fun k : ℝ ↦ roundNormWindowReg (m : ℝ) k eps R) atTop (𝓝 (m : ℝ)) := by
  have hmem : m ∈ neighborWindow (m : ℝ) R := by
    rw [mem_neighborWindow_iff, Int.floor_intCast]
    omega
  have hD_top : Tendsto (fun k : ℝ ↦ roundNormWindowDen (m : ℝ) k R) atTop atTop :=
    tendsto_finset_den_atTop_of_mem hmem
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hD_top.eventually_ge_atTop eps] with k hk hge
  rw [roundNormWindowReg_def, max_eq_left hge, ← roundNormWindow_def,
    roundNormWindow_intCast m hk hR]

/-- For any non-integer `x : ℝ` and fixed `eps > 0`, `roundNormWindowReg x k eps R → 0` as
`k → ∞` (clamping the denominator at `eps` zeros out non-integers as `k → ∞`). -/
theorem tendsto_roundNormWindowReg_zero_of_not_int {x eps : ℝ} (hx : ∀ m : ℤ, x ≠ (m : ℝ))
    (heps : 0 < eps) (R : ℤ) :
    Tendsto (fun k : ℝ ↦ roundNormWindowReg x k eps R) atTop (𝓝 0) := by
  have hnum := tendsto_finset_num_zero_of_not_int (neighborWindow x R) hx
  have hden := tendsto_finset_den_zero_of_not_int (neighborWindow x R) hx
  have hmax : Tendsto (fun k : ℝ ↦ max (roundNormWindowDen x k R) eps) atTop (𝓝 (max 0 eps)) :=
    hden.max tendsto_const_nhds
  rw [max_eq_right heps.le] at hmax
  have hlim :
      Tendsto (fun k : ℝ ↦ roundNormWindowNum x k R / max (roundNormWindowDen x k R) eps)
        atTop (𝓝 (0 / eps)) :=
    hnum.div hmax heps.ne'
  simpa only [roundNormWindowReg_def, zero_div] using hlim

/-- As `eps → 0⁺` for fixed `x : ℝ`, `k > 0`, and `R ≥ 0`, `roundNormWindowAddReg x k eps R`
converges to `roundNormWindow x k R`. -/
theorem tendsto_roundNormWindowAddReg_nhdsGT (x : ℝ) {k : ℝ} (hk : 0 < k)
    {R : ℤ} (hR : 0 ≤ R) :
    Tendsto (fun eps : ℝ ↦ roundNormWindowAddReg x k eps R) (𝓝[>] 0)
      (𝓝 (roundNormWindow x k R)) := by
  have hden_pos : 0 < roundNormWindowDen x k R := roundNormWindowDen_pos x hk hR
  have hden_lim : Tendsto (fun eps : ℝ ↦ roundNormWindowDen x k R + eps) (𝓝[>] 0)
      (𝓝 (roundNormWindowDen x k R + 0)) :=
    tendsto_const_nhds.add continuousWithinAt_id
  rw [add_zero] at hden_lim
  have hlim :
      Tendsto (fun eps : ℝ ↦ roundNormWindowNum x k R / (roundNormWindowDen x k R + eps))
        (𝓝[>] 0) (𝓝 (roundNormWindowNum x k R / roundNormWindowDen x k R)) :=
    tendsto_const_nhds.div hden_lim hden_pos.ne'
  simpa only [roundNormWindowAddReg_def, roundNormWindow_def] using hlim

/-- As `eps → 0⁺` for fixed `x : ℝ`, `k > 0`, and `R ≥ 0`, `roundNormWindowReg x k eps R`
equals `roundNormWindow x k R` eventually and therefore converges to `roundNormWindow x k R`. -/
theorem tendsto_roundNormWindowReg_nhdsGT (x : ℝ) {k : ℝ} (hk : 0 < k)
    {R : ℤ} (hR : 0 ≤ R) :
    Tendsto (fun eps : ℝ ↦ roundNormWindowReg x k eps R) (𝓝[>] 0)
      (𝓝 (roundNormWindow x k R)) := by
  have hden_pos : 0 < roundNormWindowDen x k R := roundNormWindowDen_pos x hk hR
  have h_ev : (fun _ : ℝ ↦ roundNormWindow x k R) =ᶠ[𝓝[>] 0]
      (fun eps : ℝ ↦ roundNormWindowReg x k eps R) := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [eventually_lt_nhds hden_pos] with eps heps _
    rw [roundNormWindowReg_def, roundNormWindow_def, max_eq_left heps.le]
  exact tendsto_const_nhds.congr' h_ev

/-! ### Section A.2: Appendix A's 4-Neighbor `smooth_round_precise` Construction -/

/-- Appendix A's 4-neighbor integer window `[⌊x⌋ - 1, ⌊x⌋ + 2]` used in `smooth_round_precise`. -/
@[expose] noncomputable def preciseNeighborWindow (x : ℝ) : Finset ℤ :=
  Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 2)

lemma preciseNeighborWindow_def (x : ℝ) :
    preciseNeighborWindow x = Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 2) :=
  rfl

@[simp]
lemma mem_preciseNeighborWindow_iff {x : ℝ} {n : ℤ} :
    n ∈ preciseNeighborWindow x ↔ ⌊x⌋ - 1 ≤ n ∧ n ≤ ⌊x⌋ + 2 :=
  Finset.mem_Icc

/-- `preciseNeighborWindow x` contains exactly `4` integers for every `x : ℝ`. -/
theorem preciseNeighborWindow_card (x : ℝ) : (preciseNeighborWindow x).card = 4 := by
  rw [preciseNeighborWindow_def, Int.card_Icc]
  have h : ⌊x⌋ + 2 + 1 - (⌊x⌋ - 1) = 4 := by ring
  rw [h]
  rfl

/-- `preciseNeighborWindow x` is nonempty (it contains `⌊x⌋`). -/
theorem preciseNeighborWindow_nonempty (x : ℝ) : (preciseNeighborWindow x).Nonempty :=
  ⟨⌊x⌋, mem_preciseNeighborWindow_iff.mpr ⟨by omega, by omega⟩⟩

theorem floor_mem_preciseNeighborWindow (x : ℝ) : ⌊x⌋ ∈ preciseNeighborWindow x :=
  mem_preciseNeighborWindow_iff.mpr ⟨by omega, by omega⟩

/-- The classical nearest integer `round x` belongs to `preciseNeighborWindow x`. -/
theorem round_mem_preciseNeighborWindow (x : ℝ) : round x ∈ preciseNeighborWindow x := by
  have h := mem_neighborWindow_iff.mp (round_mem_neighborWindow x (R := 1) le_rfl)
  exact mem_preciseNeighborWindow_iff.mpr ⟨h.1, by omega⟩

/-- On `[m, m + 1)`, `preciseNeighborWindow x` is constantly `Finset.Icc (m - 1) (m + 2)`. -/
theorem preciseNeighborWindow_eq_on_Ico (m : ℤ) {x : ℝ} (hx : x ∈ Ico (m : ℝ) ((m : ℝ) + 1)) :
    preciseNeighborWindow x = Finset.Icc (m - 1) (m + 2) := by
  rw [preciseNeighborWindow_def, Int.floor_eq_iff.mpr hx]

/-- Every integer `n ∉ preciseNeighborWindow x` satisfies `2 + |x - round x| ≤ |x - n|`, giving
the same `O(exp (-2 * k))` truncation order as the symmetric `5`-neighbor window. -/
theorem two_add_abs_sub_round_le_of_not_mem_preciseNeighborWindow {x : ℝ} {n : ℤ}
    (hn : n ∉ preciseNeighborWindow x) :
    (2 : ℝ) + |x - (round x : ℝ)| ≤ |x - (n : ℝ)| := by
  rw [mem_preciseNeighborWindow_iff] at hn
  have hcases : n ≤ ⌊x⌋ - 2 ∨ ⌊x⌋ + 3 ≤ n := by omega
  have hfloor : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hceil : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  by_cases hhalf : x < (⌊x⌋ : ℝ) + 1 / 2
  · have hr : round x = ⌊x⌋ := round_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [hr, abs_of_nonneg (sub_nonneg.mpr hfloor)]
    rcases hcases with hleft | hright
    · have hn_le : (n : ℝ) ≤ (⌊x⌋ : ℝ) - 2 := by exact_mod_cast hleft
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hle_n : (⌊x⌋ : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hright
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
  · have hr : round x = ⌊x⌋ + 1 := by
      rw [round_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    rw [hr, Int.cast_add, Int.cast_one, abs_sub_comm, abs_of_nonneg (by linarith)]
    rcases hcases with hleft | hright
    · have hn_le : (n : ℝ) ≤ (⌊x⌋ : ℝ) - 2 := by exact_mod_cast hleft
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hle_n : (⌊x⌋ : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hright
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith

/-- Numerator `∑ n ∈ [⌊x⌋ - 1, ⌊x⌋ + 2], n * rho n x k` of Appendix A's `smooth_round_precise`. -/
@[expose] noncomputable def smoothRoundPreciseNum (x k : ℝ) : ℝ :=
  ∑ n ∈ preciseNeighborWindow x, (n : ℝ) * rho n x k

lemma smoothRoundPreciseNum_def (x k : ℝ) :
    smoothRoundPreciseNum x k = ∑ n ∈ preciseNeighborWindow x, (n : ℝ) * rho n x k :=
  rfl

/-- Denominator `∑ n ∈ [⌊x⌋ - 1, ⌊x⌋ + 2], rho n x k` of Appendix A's `smooth_round_precise`. -/
@[expose] noncomputable def smoothRoundPreciseDen (x k : ℝ) : ℝ :=
  ∑ n ∈ preciseNeighborWindow x, rho n x k

lemma smoothRoundPreciseDen_def (x k : ℝ) :
    smoothRoundPreciseDen x k = ∑ n ∈ preciseNeighborWindow x, rho n x k :=
  rfl

/-- Appendix A's 4-neighbor `smooth_round_precise` with additive denominator regularization
`eps` (set to `10^(-8)` in the Python listing and `0` for the unregularized quotient). -/
@[expose] noncomputable def smoothRoundPrecise (x k eps : ℝ) : ℝ :=
  smoothRoundPreciseNum x k / (smoothRoundPreciseDen x k + eps)

lemma smoothRoundPrecise_def (x k eps : ℝ) :
    smoothRoundPrecise x k eps =
      smoothRoundPreciseNum x k / (smoothRoundPreciseDen x k + eps) :=
  rfl

/-- For `k > 0`, `smoothRoundPreciseDen x k` is strictly positive. -/
theorem smoothRoundPreciseDen_pos (x : ℝ) {k : ℝ} (hk : 0 < k) :
    0 < smoothRoundPreciseDen x k := by
  rw [smoothRoundPreciseDen_def]
  exact Finset.sum_pos (fun n _ ↦ rho_pos n x hk) (preciseNeighborWindow_nonempty x)

/-- For `k ≥ 0`, `smoothRoundPreciseDen x k` is uniformly bounded below by
`(k / 4) * exp (-k / 2)`. -/
theorem smoothRoundPreciseDen_ge_quarter_exp (x : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    (k / 4) * Real.exp (-k / 2) ≤ smoothRoundPreciseDen x k := by
  rw [smoothRoundPreciseDen_def]
  have hmem : round x ∈ preciseNeighborWindow x := round_mem_preciseNeighborWindow x
  have hterm : rho (round x) x k ≤ ∑ n ∈ preciseNeighborWindow x, rho n x k :=
    Finset.single_le_sum (fun n _ ↦ rho_nonneg n x hk) hmem
  have hdist : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_classicalRound_le_half x
  have hlow : (k / 4) * Real.exp (-k / 2) ≤ rho (round x) x k := by
    have hq := quarter_mul_exp_le_rho (round x) x hk
    have hexp : Real.exp (-k / 2) ≤ Real.exp (-k * |x - (round x : ℝ)|) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_left hexp (by linarith)).trans hq
  exact hlow.trans hterm

/-- Quantitative truncation error bound for unregularized `smoothRoundPrecise x k 0` (`k ≥ 1`):
error against `roundNorm x k` decays as `O(exp (-2 * k))`. -/
theorem abs_roundNorm_sub_smoothRoundPrecise_zero_le (x : ℝ) {k : ℝ} (hk : 1 ≤ k) :
    |roundNorm x k - smoothRoundPrecise x k 0| ≤
      (4 * Real.exp (2 + 1 / 2) *
        ∑' n : ℤ, (|(n : ℝ)| + (|(⌊x⌋ : ℝ)| + 2)) * Real.exp (-|x - (n : ℝ)|)) *
        Real.exp (-k * 2) := by
  rw [smoothRoundPrecise_def, add_zero, smoothRoundPreciseNum_def, smoothRoundPreciseDen_def]
  refine abs_roundNorm_sub_finset_le x hk (by positivity) (preciseNeighborWindow x)
    (preciseNeighborWindow_nonempty x) (fun n hn ↦ ?_)
    (fun _ hn ↦ two_add_abs_sub_round_le_of_not_mem_preciseNeighborWindow hn)
  rw [mem_preciseNeighborWindow_iff] at hn
  rw [abs_le]
  have hlow : (⌊x⌋ : ℝ) - 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
  have hhigh : (n : ℝ) ≤ (⌊x⌋ : ℝ) + 2 := by exact_mod_cast hn.2
  exact ⟨by linarith [neg_abs_le (⌊x⌋ : ℝ)], by linarith [le_abs_self (⌊x⌋ : ℝ)]⟩

/-- `roundNorm x k - smoothRoundPrecise x k 0 → 0` as `k → ∞`. -/
theorem tendsto_roundNorm_sub_smoothRoundPrecise_zero (x : ℝ) :
    Tendsto (fun k : ℝ ↦ roundNorm x k - smoothRoundPrecise x k 0) atTop (𝓝 0) := by
  set C : ℝ := 4 * Real.exp (2 + 1 / 2) *
    ∑' n : ℤ, (|(n : ℝ)| + (|(⌊x⌋ : ℝ)| + 2)) * Real.exp (-|x - (n : ℝ)|)
  have h_exp : Tendsto (fun k : ℝ ↦ Real.exp (-k * 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const (by norm_num))
  have h_bound : Tendsto (fun k : ℝ ↦ C * Real.exp (-k * 2)) atTop (𝓝 0) := by
    rw [← mul_zero C]
    exact h_exp.const_mul C
  refine squeeze_zero_norm' ?_ h_bound
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
  rw [Real.norm_eq_abs]
  exact abs_roundNorm_sub_smoothRoundPrecise_zero_le x hk

/-- Away from half-integers, `smoothRoundPrecise x k 0 → classicalRound x` as `k → ∞`. -/
theorem tendsto_smoothRoundPrecise_zero_classicalRound {x : ℝ} (hx : ¬IsHalfInt x) :
    Tendsto (fun k : ℝ ↦ smoothRoundPrecise x k 0) atTop (𝓝 (classicalRound x)) := by
  have h := (tendsto_roundNorm_classicalRound hx).sub
    (tendsto_roundNorm_sub_smoothRoundPrecise_zero x)
  rw [sub_zero] at h
  exact h.congr fun k ↦ by ring

/-- Across all of `ℝ`, `smoothRoundPrecise x k 0 → midpointRound x` as `k → ∞`. -/
theorem tendsto_smoothRoundPrecise_zero_midpointRound (x : ℝ) :
    Tendsto (fun k : ℝ ↦ smoothRoundPrecise x k 0) atTop (𝓝 (midpointRound x)) := by
  have h := (tendsto_roundNorm_midpointRound x).sub
    (tendsto_roundNorm_sub_smoothRoundPrecise_zero x)
  rw [sub_zero] at h
  exact h.congr fun k ↦ by ring

/-- Regularization perturbation bound for `smoothRoundPrecise` (`k > 0`, `eps ≥ 0`). -/
theorem abs_smoothRoundPrecise_sub_zero_le (x : ℝ) {k eps : ℝ} (hk : 0 < k) (heps : 0 ≤ eps) :
    |smoothRoundPrecise x k eps - smoothRoundPrecise x k 0| ≤
      eps * (|(⌊x⌋ : ℝ)| + 2) / smoothRoundPreciseDen x k := by
  set D : ℝ := smoothRoundPreciseDen x k
  set N : ℝ := smoothRoundPreciseNum x k
  have hD_pos : 0 < D := smoothRoundPreciseDen_pos x hk
  have hDe_pos : 0 < D + eps := by linarith
  have hN_le : |N| ≤ (|(⌊x⌋ : ℝ)| + 2) * D := by
    rw [show N = smoothRoundPreciseNum x k from rfl, smoothRoundPreciseNum_def,
      show D = smoothRoundPreciseDen x k from rfl, smoothRoundPreciseDen_def, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    rw [abs_mul, abs_of_nonneg (rho_nonneg n x hk.le)]
    rw [mem_preciseNeighborWindow_iff] at hn
    have hn_le : |(n : ℝ)| ≤ |(⌊x⌋ : ℝ)| + 2 := by
      rw [abs_le]
      have hlow : (⌊x⌋ : ℝ) - 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
      have hhigh : (n : ℝ) ≤ (⌊x⌋ : ℝ) + 2 := by exact_mod_cast hn.2
      exact ⟨by linarith [neg_abs_le (⌊x⌋ : ℝ)], by linarith [le_abs_self (⌊x⌋ : ℝ)]⟩
    exact mul_le_mul_of_nonneg_right hn_le (rho_nonneg n x hk.le)
  have hdiff : smoothRoundPrecise x k eps - smoothRoundPrecise x k 0 =
      -(N * eps) / ((D + eps) * D) := by
    rw [smoothRoundPrecise_def, smoothRoundPrecise_def, add_zero]
    change N / (D + eps) - N / D = -(N * eps) / ((D + eps) * D)
    field_simp [hD_pos.ne', hDe_pos.ne']
    ring
  rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_nonneg heps, abs_of_pos (mul_pos hDe_pos hD_pos)]
  calc (|N| * eps) / ((D + eps) * D)
      ≤ (((|(⌊x⌋ : ℝ)| + 2) * D) * eps) / ((D + eps) * D) := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN_le heps)
          (mul_pos hDe_pos hD_pos).le
    _ ≤ (eps * (|(⌊x⌋ : ℝ)| + 2) * D) / (D * D) := by
        have hden : D * D ≤ (D + eps) * D := by nlinarith
        have hnum : 0 ≤ eps * (|(⌊x⌋ : ℝ)| + 2) * D := by positivity
        rw [show (|(⌊x⌋ : ℝ)| + 2) * D * eps = eps * (|(⌊x⌋ : ℝ)| + 2) * D by ring]
        exact div_le_div_of_nonneg_left hnum (mul_pos hD_pos hD_pos) hden
    _ = eps * (|(⌊x⌋ : ℝ)| + 2) / D := by
        field_simp [hD_pos.ne']

/-- As `eps → 0⁺` for fixed `x : ℝ` and `k > 0`, `smoothRoundPrecise x k eps` converges to
`smoothRoundPrecise x k 0`. -/
theorem tendsto_smoothRoundPrecise_nhdsGT (x : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun eps : ℝ ↦ smoothRoundPrecise x k eps) (𝓝[>] 0)
      (𝓝 (smoothRoundPrecise x k 0)) := by
  have hden_pos : 0 < smoothRoundPreciseDen x k := smoothRoundPreciseDen_pos x hk
  have hden_lim : Tendsto (fun eps : ℝ ↦ smoothRoundPreciseDen x k + eps) (𝓝[>] 0)
      (𝓝 (smoothRoundPreciseDen x k + 0)) :=
    tendsto_const_nhds.add continuousWithinAt_id
  rw [add_zero] at hden_lim
  have hlim :
      Tendsto (fun eps : ℝ ↦ smoothRoundPreciseNum x k / (smoothRoundPreciseDen x k + eps))
        (𝓝[>] 0) (𝓝 (smoothRoundPreciseNum x k / smoothRoundPreciseDen x k)) :=
    tendsto_const_nhds.div hden_lim hden_pos.ne'
  simpa only [smoothRoundPrecise_def, add_zero] using hlim

/-- For any integer `m : ℤ` and fixed `eps : ℝ`, `smoothRoundPrecise (m : ℝ) k eps → m` as
`k → ∞`. -/
theorem tendsto_smoothRoundPrecise_intCast (m : ℤ) (eps : ℝ) :
    Tendsto (fun k : ℝ ↦ smoothRoundPrecise (m : ℝ) k eps) atTop (𝓝 (m : ℝ)) := by
  have hmem : m ∈ preciseNeighborWindow (m : ℝ) := by
    rw [mem_preciseNeighborWindow_iff, Int.floor_intCast]
    omega
  simpa only [smoothRoundPrecise_def, smoothRoundPreciseNum_def, smoothRoundPreciseDen_def] using
    tendsto_finset_weighted_ratio_add_intCast hmem eps

/-- For any non-integer `x : ℝ` and fixed `eps > 0`, `smoothRoundPrecise x k eps → 0` as
`k → ∞` (the fixed `1e-8` denominator term dominates non-integer `x` as `k → ∞`). -/
theorem tendsto_smoothRoundPrecise_zero_of_not_int {x eps : ℝ} (hx : ∀ m : ℤ, x ≠ (m : ℝ))
    (heps : 0 < eps) :
    Tendsto (fun k : ℝ ↦ smoothRoundPrecise x k eps) atTop (𝓝 0) := by
  have hnum := tendsto_finset_num_zero_of_not_int (preciseNeighborWindow x) hx
  have hden := tendsto_finset_den_zero_of_not_int (preciseNeighborWindow x) hx
  have htot : Tendsto (fun k : ℝ ↦ smoothRoundPreciseDen x k + eps) atTop (𝓝 (0 + eps)) :=
    hden.add tendsto_const_nhds
  rw [zero_add] at htot
  have hlim :
      Tendsto (fun k : ℝ ↦ smoothRoundPreciseNum x k / (smoothRoundPreciseDen x k + eps))
        atTop (𝓝 (0 / eps)) :=
    hnum.div htot heps.ne'
  simpa only [smoothRoundPrecise_def, zero_div] using hlim

/-! ### Section A.3: Piecewise `C^∞` Smoothness on `(m, m + 1)` and Integer Jumps -/

private lemma contDiff_finset_roundNormAddReg {s : Finset ℤ} {k eps : ℝ} (hk : 0 < k)
    (hs : s.Nonempty) (heps : 0 ≤ eps) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ (∑ n ∈ s, (n : ℝ) * rho n x k) / ((∑ n ∈ s, rho n x k) + eps)) := by
  refine ContDiff.fun_div ?_ ?_ (fun x ↦ ?_)
  · exact ContDiff.sum fun n _ ↦ contDiff_const.mul (contDiff_rho n k)
  · exact (ContDiff.sum fun n _ ↦ contDiff_rho n k).add contDiff_const
  · exact (add_pos_of_pos_of_nonneg
      (Finset.sum_pos (fun n _ ↦ rho_pos n x hk) hs) heps).ne'

/-- On each open unit interval `(m, m + 1)`, `roundSigmaWindow · k R` is `C^∞`. -/
theorem contDiffOn_roundSigmaWindow_Ioo (m : ℤ) (k : ℝ) (R : ℤ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ roundSigmaWindow x k R) (Ioo (m : ℝ) ((m : ℝ) + 1)) := by
  refine (contDiff_finset_sum_roundSigmaTerm (Finset.Icc (m - R) (m + R)) k).contDiffOn.congr
    fun x hx ↦ ?_
  rw [roundSigmaWindow_def, neighborWindow_eq_on_Ico m R ⟨hx.1.le, hx.2⟩]

/-- On each open unit interval `(m, m + 1)`, `roundNormWindow · k R` is `C^∞` for `k > 0`,
`R ≥ 0`. -/
theorem contDiffOn_roundNormWindow_Ioo (m : ℤ) {k : ℝ} (hk : 0 < k) {R : ℤ} (hR : 0 ≤ R) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ roundNormWindow x k R) (Ioo (m : ℝ) ((m : ℝ) + 1)) := by
  have hs : (Finset.Icc (m - R) (m + R)).Nonempty :=
    ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  refine (contDiff_finset_roundNorm hs hk).contDiffOn.congr fun x hx ↦ ?_
  rw [roundNormWindow_def, roundNormWindowNum_def, roundNormWindowDen_def,
    neighborWindow_eq_on_Ico m R ⟨hx.1.le, hx.2⟩]

/-- On each open unit interval `(m, m + 1)`, `roundNormWindowAddReg · k eps R` is `C^∞` for
`k > 0`, `eps ≥ 0`, `R ≥ 0`. -/
theorem contDiffOn_roundNormWindowAddReg_Ioo (m : ℤ) {k eps : ℝ} (hk : 0 < k) (heps : 0 ≤ eps)
    {R : ℤ} (hR : 0 ≤ R) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ roundNormWindowAddReg x k eps R)
      (Ioo (m : ℝ) ((m : ℝ) + 1)) := by
  have hs : (Finset.Icc (m - R) (m + R)).Nonempty :=
    ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  refine (contDiff_finset_roundNormAddReg hk hs heps).contDiffOn.congr fun x hx ↦ ?_
  rw [roundNormWindowAddReg_def, roundNormWindowNum_def, roundNormWindowDen_def,
    neighborWindow_eq_on_Ico m R ⟨hx.1.le, hx.2⟩]

/-- On each open unit interval `(m, m + 1)`, Appendix A's plotted `roundNormWindowReg · 10 1e-8 R`
(`R ≥ 1`, e.g. `R = 2`) is `C^∞`. -/
theorem contDiffOn_roundNormWindowReg_ten_Ioo (m : ℤ) {R : ℤ} (hR : 1 ≤ R) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ roundNormWindowReg x 10 ((10 : ℝ) ^ (-8 : ℤ)) R)
      (Ioo (m : ℝ) ((m : ℝ) + 1)) := by
  refine (contDiffOn_roundNormWindow_Ioo m (k := 10) (by norm_num)
    (by omega : 0 ≤ R)).congr fun x _ ↦ ?_
  exact roundNormWindowReg_ten_eq_roundNormWindow x hR

/-- On each open unit interval `(m, m + 1)`, Appendix A's 4-neighbor `smoothRoundPrecise` is `C^∞`
for every `k > 0` and `eps ≥ 0`. -/
theorem contDiffOn_smoothRoundPrecise_Ioo (m : ℤ) {k eps : ℝ} (hk : 0 < k) (heps : 0 ≤ eps) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ smoothRoundPrecise x k eps)
      (Ioo (m : ℝ) ((m : ℝ) + 1)) := by
  have hs : (Finset.Icc (m - 1) (m + 2)).Nonempty :=
    ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  refine (contDiff_finset_roundNormAddReg hk hs heps).contDiffOn.congr fun x hx ↦ ?_
  rw [smoothRoundPrecise_def, smoothRoundPreciseNum_def, smoothRoundPreciseDen_def,
    preciseNeighborWindow_eq_on_Ico m ⟨hx.1.le, hx.2⟩]

private lemma eventually_neighborWindow_left (m R : ℤ) :
    ∀ᶠ x in 𝓝[<] (m : ℝ), neighborWindow x R = Finset.Icc (m - 1 - R) (m - 1 + R) := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_gt_nhds (show (m : ℝ) - 1 < (m : ℝ) by linarith)] with x hx1 hx2
  have hmem : x ∈ Ico (((m - 1 : ℤ) : ℝ)) (((m - 1 : ℤ) : ℝ) + 1) := by
    push_cast
    exact ⟨hx1.le, by linarith [mem_Iio.mp hx2]⟩
  rw [neighborWindow_eq_on_Ico (m - 1) R hmem]

private lemma sum_Icc_left_shift_split (f : ℤ → ℝ) {R : ℤ} (hR : 0 ≤ R) :
    ∑ n ∈ Finset.Icc (-1 - R) (-1 + R), f n =
      f (-1 - R) + (∑ n ∈ Finset.Icc (-R) R, f n - f R) := by
  have hset : Finset.Icc (-1 - R) (-1 + R) = insert (-1 - R) ((Finset.Icc (-R) R).erase R) := by
    ext n
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]
    omega
  have hnot : -1 - R ∉ (Finset.Icc (-R) R).erase R := by
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  have hRmem : R ∈ Finset.Icc (-R) R := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hset, Finset.sum_insert hnot, ← Finset.sum_erase_eq_sub hRmem]

/-- Due to `⌊x⌋` jumping at integers, Appendix A's `roundSigmaWindow` (`round_sigma_original`)
has a jump discontinuity at `x = 0` for every `k > 0` and `R ≥ 1`. -/
theorem not_continuousAt_roundSigmaWindow_zero {k : ℝ} (hk : 0 < k) {R : ℤ} (hR : 1 ≤ R) :
    ¬ContinuousAt (fun x ↦ roundSigmaWindow x k R) 0 := by
  intro hcont
  let L : ℝ := ∑ n ∈ Finset.Icc (-1 - R) (-1 + R), roundSigmaTerm n 0 k
  have hcontL :
      Tendsto (fun x ↦ ∑ n ∈ Finset.Icc (-1 - R) (-1 + R), roundSigmaTerm n x k)
        (𝓝[<] (0 : ℝ)) (𝓝 L) :=
    ((contDiff_finset_sum_roundSigmaTerm (Finset.Icc (-1 - R) (-1 + R))
      k).continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hev : (fun x ↦ ∑ n ∈ Finset.Icc (-1 - R) (-1 + R), roundSigmaTerm n x k) =ᶠ[𝓝[<] (0 : ℝ)]
      fun x ↦ roundSigmaWindow x k R := by
    have hwin : ∀ᶠ x in 𝓝[<] (0 : ℝ), neighborWindow x R = Finset.Icc (-1 - R) (-1 + R) := by
      simpa using eventually_neighborWindow_left 0 R
    filter_upwards [hwin] with x hx
    rw [roundSigmaWindow_def, hx]
  have hleft : Tendsto (fun x ↦ roundSigmaWindow x k R) (𝓝[<] (0 : ℝ)) (𝓝 L) :=
    hcontL.congr' hev
  have hright : Tendsto (fun x ↦ roundSigmaWindow x k R) (𝓝[<] (0 : ℝ))
      (𝓝 (roundSigmaWindow 0 k R)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq : L = roundSigmaWindow 0 k R := tendsto_nhds_unique hleft hright
  have hR0 : 0 ≤ R := by omega
  have hzero : (∑ n ∈ Finset.Icc (-R) R, roundSigmaTerm n 0 k) = 0 := by
    simpa [roundSigmaWindow_def, neighborWindow_def] using roundSigmaWindow_zero k R
  have hL_lt : L < 0 := by
    dsimp [L]
    rw [sum_Icc_left_shift_split (fun n ↦ roundSigmaTerm n 0 k) hR0, hzero, zero_sub]
    have h1 : roundSigmaTerm (-1 - R) 0 k < 0 := by
      rw [roundSigmaTerm_def]
      have hneg1 : ((-1 - R : ℤ) : ℝ) < 0 := by exact_mod_cast (by omega : -1 - R < 0)
      exact mul_neg_of_neg_of_pos hneg1 (sigmoidWindow_pos (-1 - R) 0 hk)
    have h2 : 0 < roundSigmaTerm R 0 k := by
      rw [roundSigmaTerm_def]
      have hposR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
      exact mul_pos hposR (sigmoidWindow_pos R 0 hk)
    linarith
  rw [roundSigmaWindow_zero k R] at heq
  linarith

/-- Due to `⌊x⌋` jumping at integers, `roundNormWindow · k R` has a jump discontinuity at every
integer `m : ℤ` for all `k > 0` and `R ≥ 0`. -/
theorem not_continuousAt_roundNormWindow_intCast (m : ℤ) {k : ℝ} (hk : 0 < k)
    {R : ℤ} (hR : 0 ≤ R) :
    ¬ContinuousAt (fun x ↦ roundNormWindow x k R) (m : ℝ) := by
  intro hcont
  let sL : Finset ℤ := Finset.Icc (m - 1 - R) (m - 1 + R)
  have hsL : sL.Nonempty := ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let L : ℝ := (∑ n ∈ sL, (n : ℝ) * rho n (m : ℝ) k) / (∑ n ∈ sL, rho n (m : ℝ) k)
  have hcontL :
      Tendsto (fun x ↦ (∑ n ∈ sL, (n : ℝ) * rho n x k) / (∑ n ∈ sL, rho n x k))
        (𝓝[<] (m : ℝ)) (𝓝 L) :=
    ((contDiff_finset_roundNorm hsL hk).continuous.continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  have hev : (fun x ↦ (∑ n ∈ sL, (n : ℝ) * rho n x k) / (∑ n ∈ sL, rho n x k)) =ᶠ[𝓝[<] (m : ℝ)]
      fun x ↦ roundNormWindow x k R := by
    filter_upwards [eventually_neighborWindow_left m R] with x hx
    rw [roundNormWindow_def, roundNormWindowNum_def, roundNormWindowDen_def, hx]
  have hleft : Tendsto (fun x ↦ roundNormWindow x k R) (𝓝[<] (m : ℝ)) (𝓝 L) :=
    hcontL.congr' hev
  have hright : Tendsto (fun x ↦ roundNormWindow x k R) (𝓝[<] (m : ℝ))
      (𝓝 (roundNormWindow (m : ℝ) k R)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq : L = (m : ℝ) := by
    have h := tendsto_nhds_unique hleft hright
    rwa [roundNormWindow_intCast m hk hR] at h
  have hden_pos : 0 < ∑ n ∈ sL, rho n (m : ℝ) k :=
    Finset.sum_pos (fun n _ ↦ rho_pos n (m : ℝ) hk) hsL
  have hshift_zero : (∑ j ∈ Finset.Icc (-R) R, (j : ℝ) * rho j 0 k) = 0 := by
    have h := roundNormWindowNum_zero k R
    rwa [roundNormWindowNum_def, neighborWindow_def, Int.floor_zero, zero_sub, zero_add] at h
  have hgap : (∑ n ∈ sL, (n : ℝ) * rho n (m : ℝ) k) - (m : ℝ) * (∑ n ∈ sL, rho n (m : ℝ) k) =
      (-1 - R : ℝ) * rho (-1 - R) 0 k - (R : ℝ) * rho R 0 k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hsum_shift :
        ∑ n ∈ sL, ((n : ℝ) * rho n (m : ℝ) k - (m : ℝ) * rho n (m : ℝ) k) =
          ∑ j ∈ Finset.Icc (-1 - R) (-1 + R), (j : ℝ) * rho j 0 k := by
      refine (Finset.sum_equiv (Equiv.addRight m) (fun j ↦ ?_) (fun j _ ↦ ?_)).symm
      · rw [Finset.mem_Icc, Finset.mem_Icc]
        change -1 - R ≤ j ∧ j ≤ -1 + R ↔ m - 1 - R ≤ j + m ∧ j + m ≤ m - 1 + R
        omega
      · change (j : ℝ) * rho j 0 k =
          ((j + m : ℤ) : ℝ) * rho (j + m) (m : ℝ) k - (m : ℝ) * rho (j + m) (m : ℝ) k
        have hr : rho (j + m) (m : ℝ) k = rho j 0 k := by
          simpa using rho_add_intCast j m 0 k
        rw [hr, Int.cast_add]
        ring
    rw [hsum_shift, sum_Icc_left_shift_split (fun j ↦ (j : ℝ) * rho j 0 k) hR, hshift_zero,
      zero_sub]
    push_cast
    rfl
  have hgap_neg : (-1 - (R : ℝ)) * rho (-1 - R) 0 k - (R : ℝ) * rho R 0 k < 0 := by
    have h1 : (-1 - (R : ℝ)) * rho (-1 - R) 0 k < 0 := by
      have hneg : -1 - (R : ℝ) < 0 := by exact_mod_cast (by omega : -1 - R < 0)
      exact mul_neg_of_neg_of_pos hneg (rho_pos (-1 - R) 0 hk)
    have h2 : 0 ≤ (R : ℝ) * rho R 0 k :=
      mul_nonneg (by exact_mod_cast hR) (rho_nonneg R 0 hk.le)
    linarith
  have heq_mul : (∑ n ∈ sL, (n : ℝ) * rho n (m : ℝ) k) = (m : ℝ) * (∑ n ∈ sL, rho n (m : ℝ) k) :=
    (div_eq_iff hden_pos.ne').mp heq
  linarith

/-- For `k = 10`, `eps = 10^(-8)`, and `R ≥ 1` (e.g. `R = 2` in Appendix A),
`roundNormWindowReg · 10 (10^(-8)) R` equals `roundNormWindow · 10 R` everywhere and therefore
likewise has a jump discontinuity at every integer `m : ℤ`. -/
theorem not_continuousAt_roundNormWindowReg_ten_intCast (m : ℤ) {R : ℤ} (hR : 1 ≤ R) :
    ¬ContinuousAt (fun x ↦ roundNormWindowReg x 10 ((10 : ℝ) ^ (-8 : ℤ)) R) (m : ℝ) := by
  have hfun : (fun x ↦ roundNormWindowReg x 10 ((10 : ℝ) ^ (-8 : ℤ)) R) =
      fun x ↦ roundNormWindow x 10 R :=
    funext fun x ↦ roundNormWindowReg_ten_eq_roundNormWindow x hR
  rw [hfun]
  exact not_continuousAt_roundNormWindow_intCast m (by norm_num) (by omega)

/-- Due to `⌊x⌋` jumping at `x = 0`, `roundNormWindowAddReg · k eps R` has a jump discontinuity
at `0` for all `k > 0`, `eps ≥ 0`, `R ≥ 0`. -/
theorem not_continuousAt_roundNormWindowAddReg_zero {k eps : ℝ} (hk : 0 < k) (heps : 0 ≤ eps)
    {R : ℤ} (hR : 0 ≤ R) :
    ¬ContinuousAt (fun x ↦ roundNormWindowAddReg x k eps R) 0 := by
  intro hcont
  let sL : Finset ℤ := Finset.Icc (-1 - R) (-1 + R)
  have hsL : sL.Nonempty := ⟨-1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let L : ℝ := (∑ n ∈ sL, (n : ℝ) * rho n 0 k) / ((∑ n ∈ sL, rho n 0 k) + eps)
  have hcontL :
      Tendsto (fun x ↦ (∑ n ∈ sL, (n : ℝ) * rho n x k) / ((∑ n ∈ sL, rho n x k) + eps))
        (𝓝[<] (0 : ℝ)) (𝓝 L) :=
    ((contDiff_finset_roundNormAddReg hk hsL heps).continuous.continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  have hev :
      (fun x ↦ (∑ n ∈ sL, (n : ℝ) * rho n x k) / ((∑ n ∈ sL, rho n x k) + eps)) =ᶠ[𝓝[<] (0 : ℝ)]
        fun x ↦ roundNormWindowAddReg x k eps R := by
    have hwin : ∀ᶠ x in 𝓝[<] (0 : ℝ), neighborWindow x R = sL := by
      simpa [sL] using eventually_neighborWindow_left 0 R
    filter_upwards [hwin] with x hx
    rw [roundNormWindowAddReg_def, roundNormWindowNum_def, roundNormWindowDen_def, hx]
  have hleft : Tendsto (fun x ↦ roundNormWindowAddReg x k eps R) (𝓝[<] (0 : ℝ)) (𝓝 L) :=
    hcontL.congr' hev
  have hzero : roundNormWindowAddReg 0 k eps R = 0 := by
    rw [roundNormWindowAddReg_def, roundNormWindowNum_zero k R, zero_div]
  have hright : Tendsto (fun x ↦ roundNormWindowAddReg x k eps R) (𝓝[<] (0 : ℝ))
      (𝓝 (roundNormWindowAddReg 0 k eps R)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq : L = 0 := by
    have h := tendsto_nhds_unique hleft hright
    rwa [hzero] at h
  have hden_pos : 0 < (∑ n ∈ sL, rho n 0 k) + eps :=
    add_pos_of_pos_of_nonneg (Finset.sum_pos (fun n _ ↦ rho_pos n 0 hk) hsL) heps
  have hshift_zero : (∑ j ∈ Finset.Icc (-R) R, (j : ℝ) * rho j 0 k) = 0 := by
    have h := roundNormWindowNum_zero k R
    rwa [roundNormWindowNum_def, neighborWindow_def, Int.floor_zero, zero_sub, zero_add] at h
  have hnum_neg : (∑ n ∈ sL, (n : ℝ) * rho n 0 k) < 0 := by
    dsimp [sL]
    rw [sum_Icc_left_shift_split (fun j ↦ (j : ℝ) * rho j 0 k) hR, hshift_zero, zero_sub]
    have h1 : ((-1 - R : ℤ) : ℝ) * rho (-1 - R) 0 k < 0 := by
      have hneg : ((-1 - R : ℤ) : ℝ) < 0 := by exact_mod_cast (by omega : -1 - R < 0)
      exact mul_neg_of_neg_of_pos hneg (rho_pos (-1 - R) 0 hk)
    have h2 : 0 ≤ (R : ℝ) * rho R 0 k :=
      mul_nonneg (by exact_mod_cast hR) (rho_nonneg R 0 hk.le)
    linarith
  have hL_neg : L < 0 := div_neg_of_neg_of_pos hnum_neg hden_pos
  linarith

/-- Due to `⌊x⌋` switching the 4-neighbor window at every integer `m : ℤ`, Appendix A's
`smoothRoundPrecise` has a jump discontinuity of exact magnitude
`4 * rho 2 0 k / (smoothRoundPreciseDen m k + eps) > 0` at every integer `m : ℤ` (`k > 0`,
`eps ≥ 0`). -/
theorem not_continuousAt_smoothRoundPrecise_intCast (m : ℤ) {k eps : ℝ} (hk : 0 < k)
    (heps : 0 ≤ eps) :
    ¬ContinuousAt (fun x ↦ smoothRoundPrecise x k eps) (m : ℝ) := by
  intro hcont
  let sL : Finset ℤ := Finset.Icc (m - 2) (m + 1)
  have hsL : sL.Nonempty := ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let L : ℝ := (∑ n ∈ sL, (n : ℝ) * rho n (m : ℝ) k) / ((∑ n ∈ sL, rho n (m : ℝ) k) + eps)
  have hcontL :
      Tendsto (fun x ↦ (∑ n ∈ sL, (n : ℝ) * rho n x k) / ((∑ n ∈ sL, rho n x k) + eps))
        (𝓝[<] (m : ℝ)) (𝓝 L) :=
    ((contDiff_finset_roundNormAddReg hk hsL heps).continuous.continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  have hev :
      (fun x ↦ (∑ n ∈ sL, (n : ℝ) * rho n x k) / ((∑ n ∈ sL, rho n x k) + eps)) =ᶠ[𝓝[<] (m : ℝ)]
        fun x ↦ smoothRoundPrecise x k eps := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [eventually_gt_nhds (show (m : ℝ) - 1 < (m : ℝ) by linarith)] with x hx1 hx2
    have hmem : x ∈ Ico (((m - 1 : ℤ) : ℝ)) (((m - 1 : ℤ) : ℝ) + 1) := by
      push_cast
      exact ⟨hx1.le, by linarith [mem_Iio.mp hx2]⟩
    have hwin : preciseNeighborWindow x = sL := by
      rw [preciseNeighborWindow_eq_on_Ico (m - 1) hmem]
      dsimp [sL]
      ring_nf
    rw [smoothRoundPrecise_def, smoothRoundPreciseNum_def, smoothRoundPreciseDen_def, hwin]
  have hleft : Tendsto (fun x ↦ smoothRoundPrecise x k eps) (𝓝[<] (m : ℝ)) (𝓝 L) :=
    hcontL.congr' hev
  have hright : Tendsto (fun x ↦ smoothRoundPrecise x k eps) (𝓝[<] (m : ℝ))
      (𝓝 (smoothRoundPrecise (m : ℝ) k eps)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq : L = smoothRoundPrecise (m : ℝ) k eps := tendsto_nhds_unique hleft hright
  have hden_eq : (∑ n ∈ sL, rho n (m : ℝ) k) = smoothRoundPreciseDen (m : ℝ) k := by
    rw [smoothRoundPreciseDen_def, preciseNeighborWindow_def, Int.floor_intCast]
    let inv : ℤ ≃ ℤ :=
      ⟨fun n ↦ 2 * m - n, fun n ↦ 2 * m - n, fun _ ↦ by dsimp only; omega,
        fun _ ↦ by dsimp only; omega⟩
    refine Finset.sum_equiv inv (fun n ↦ ?_) (fun n _ ↦ ?_)
    · rw [Finset.mem_Icc, Finset.mem_Icc]
      change m - 2 ≤ n ∧ n ≤ m + 1 ↔ m - 1 ≤ 2 * m - n ∧ 2 * m - n ≤ m + 2
      omega
    · change rho n (m : ℝ) k = rho (2 * m - n) (m : ℝ) k
      have h1 : rho n (m : ℝ) k = rho (n - m) 0 k := by
        have h := rho_add_intCast (n - m) m 0 k
        rw [sub_add_cancel, zero_add] at h
        exact h
      have h2 : rho (2 * m - n) (m : ℝ) k = rho (m - n) 0 k := by
        have h := rho_add_intCast (m - n) m 0 k
        have hid : m - n + m = 2 * m - n := by omega
        rw [hid, zero_add] at h
        exact h
      rw [h1, h2]
      have h3 : m - n = -(n - m) := by omega
      rw [h3]
      have hr := rho_neg (n - m) 0 k
      rw [neg_zero] at hr
      exact hr.symm
  have hnum_gap :
      smoothRoundPreciseNum (m : ℝ) k - (∑ n ∈ sL, (n : ℝ) * rho n (m : ℝ) k) =
        4 * rho 2 0 k := by
    rw [smoothRoundPreciseNum_def, preciseNeighborWindow_def, Int.floor_intCast]
    have hsR : Finset.Icc (m - 1) (m + 2) = insert (m + 2) (Finset.Icc (m - 1) (m + 1)) := by
      ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hsL' : sL = insert (m - 2) (Finset.Icc (m - 1) (m + 1)) := by
      ext n; simp only [sL, Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot1 : m + 2 ∉ Finset.Icc (m - 1) (m + 1) := by simp only [Finset.mem_Icc]; omega
    have hnot2 : m - 2 ∉ Finset.Icc (m - 1) (m + 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsR, Finset.sum_insert hnot1, hsL', Finset.sum_insert hnot2]
    have hpos2 : rho (m + 2) (m : ℝ) k = rho 2 0 k := by
      have h := rho_add_intCast 2 m 0 k
      simpa [add_comm (2 : ℤ) m] using h
    have hneg2 : rho (m - 2) (m : ℝ) k = rho 2 0 k := by
      have h := rho_add_intCast (-2) m 0 k
      have hid : (-2 : ℤ) + m = m - 2 := by omega
      have hneg : rho (-2) 0 k = rho 2 0 k := by simpa using rho_neg 2 0 k
      simpa [hid, hneg] using h
    push_cast
    rw [hpos2, hneg2]
    ring
  have hden_pos : 0 < smoothRoundPreciseDen (m : ℝ) k + eps :=
    add_pos_of_pos_of_nonneg (smoothRoundPreciseDen_pos (m : ℝ) hk) heps
  rw [smoothRoundPrecise_def] at heq
  dsimp [L] at heq
  rw [hden_eq] at heq
  have hnum_eq : (∑ n ∈ sL, (n : ℝ) * rho n (m : ℝ) k) = smoothRoundPreciseNum (m : ℝ) k :=
    (div_left_inj₀ hden_pos.ne').mp heq
  have hrho_pos : 0 < 4 * rho 2 0 k := mul_pos (by norm_num) (rho_pos 2 0 hk)
  linarith

end Papers.arxiv_2504_19026
