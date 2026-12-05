module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Pang, Jun Wang, "A new iterated
   Tikhonov regularization method for Fredholm integral equation of first kind",
   arXiv:2504.00209, https://arxiv.org/abs/2504.00209. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00209.FractionalWeightedTikhonov

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Saturation of Fractional Weighted Tikhonov Regularization (Section 3, Theorem 3.3)

Formalizes the filter comparison inequalities and saturation theorem at $\mathcal{O}(\delta^{2/3})$
(Theorem 3.3 of Pang & Wang, `arXiv:2504.00209`), together with the explicit counterexample on
the top singular eigenspace when $l \ge 1$.

## Main declarations

- `filter_sub_rpow_bounds`: comparison
  `min 1 r * (1 - q_l^1(α, μ)) ≤ 1 - q_l^r(α, μ) ≤ max 1 r * (1 - q_l^1(α, μ))`.
- `saturation_fracWeightedOp`: Theorem 3.3 — if worst-case error is `o(δ^(2/3))` as `δ → 0⁺`,
  then `⟪x_j, x⟫ = 0` for every mode with `l = 0` or `μ_j < μ_1`.
- `saturation_fracWeightedOp_mem_ker_orthogonal` and `saturation_fracWeightedOp_zero_eq_zero`:
  prove `x ∈ (ker K)ᗮ` under the same `o(δ^(2/3))` hypothesis, and hence `x = 0` unconditionally
  when `l = 0`.
- `saturation_top_singular_counterexample`: explicit witness on `l2InvSuccSingularSystem` showing
  that for `l ≥ 1`, a nonzero top singular vector `x = l2BasisVec 0` achieves error
  `O(δ) = o(δ^(2/3))` under `α(δ, y^δ) = δ ^ (-100)`.

## Formalization notes

- In `manuscript.tex` line 292 (Theorem 3.3), $x = 0$ is stated for all $l \in \mathbb{N}$
  without excluding the top singular eigenspace $\ker(I - K^* K / \|K^* K\|)$, on which
  $(1 - (\mu_1 / \mu_1)^2)^l = 0$ makes $q_l^r(\alpha, \mu_1) = 1$ identically for $l \ge 1$.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace Asymptotics

namespace Papers.arxiv_2504_00209

/-! ### Saturation at `O(δ^{2/3})` and Top-Singular-Space Counterexample (Section 3, Theorem 3.3) -/

section Saturation

/-- Comparison inequalities for `1 - q_l^r(α, μ)` against `1 - q_l^1(α, μ)`
(Section 3, Theorem 3.3 proof):
`min 1 r * (1 - q_l^1(α, μ)) ≤ 1 - q_l^r(α, μ) ≤ max 1 r * (1 - q_l^1(α, μ))`. -/
theorem filter_sub_rpow_bounds {μ₁ α μ r : ℝ} (l : ℕ) (hα : 0 < α) (hμ : 0 < μ)
    (hμμ₁ : μ ≤ μ₁) (hr : 0 < r) :
    min 1 r * (1 - fracWeightedFilter μ₁ l 1 α μ) ≤ 1 - fracWeightedFilter μ₁ l r α μ ∧
      1 - fracWeightedFilter μ₁ l r α μ ≤ max 1 r * (1 - fracWeightedFilter μ₁ l 1 α μ) := by
  have h0 := fracWeightedFilter_nonneg (r := 1) l hα hμ hμμ₁
  have h1 := fracWeightedFilter_le_one l hα hμ hμμ₁ zero_lt_one
  have heq := fracWeightedFilter_eq_rpow_one (r := r) l hα hμ hμμ₁
  rw [heq]
  exact ⟨min_mul_le_one_sub_rpow h0 h1 hr, one_sub_rpow_le_max_mul h0 h1 hr⟩

/-- **Theorem 3.3 (Saturation of `R_{\alpha, l}^r`)**:
for any `r ≥ 1 / 2`, `l ∈ ℕ`, `x : X`, and any parameter choice rule `α = α(δ, y^δ) > 0`,
if the worst-case error over `‖K x - y^δ‖ ≤ δ` is `o(δ ^ (2 / 3))` as `δ → 0⁺`, then every
singular component `⟪x_j, x⟫` with `l = 0` or `μ_j < μ_1` vanishes (in particular, `x = 0` whenever
`x ∈ (ker K)ᗮ` and either `l = 0` or `x` is orthogonal to the top singular eigenspace). -/
theorem saturation_fracWeightedOp {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : X →L[ℝ] Y} (S : SingularSystem K) (l : ℕ) {r : ℝ} (hr : 1 / 2 ≤ r)
    {x : X}
    (alpha : ℝ → Y → ℝ)
    (hα : ∀ {δ : ℝ} {yδ : Y}, 0 < δ → ‖K x - yδ‖ ≤ δ → 0 < alpha δ yδ)
    {M : ℝ → ℝ}
    (hM_bound : ∀ {δ : ℝ} {yδ : Y} (hδ : 0 < δ) (hy : ‖K x - yδ‖ ≤ δ),
      ‖x - fracWeightedOp S l hr (hα hδ hy) yδ‖ ≤ M δ)
    (hM_littleO : M =o[𝓝[>] (0 : ℝ)] (fun δ : ℝ ↦ δ ^ (2 / 3 : ℝ))) :
    ∀ j : ℕ, (l = 0 ∨ S.sv j < S.sv 0) → ⟪S.rightVec j, x⟫_ℝ = 0 := by
  have hr_pos : 0 < r := by linarith
  have hcr_pos : 0 < (2 : ℝ) ^ (1 / r) - 1 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 / r) :=
      Real.one_lt_rpow (by norm_num) (by positivity)
    linarith
  let cr : ℝ := (2 : ℝ) ^ (1 / r) - 1
  have hδk_pos : ∀ k : ℕ, 0 < S.sv k ^ 3 := fun k ↦ pow_pos (S.sv_pos k) 3
  have hδk_tendsto : Tendsto (fun k : ℕ ↦ S.sv k ^ 3) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hδk_pos⟩
    simpa using S.sv_tendsto_zero.pow 3
  have hM_seq := hM_littleO.comp_tendsto hδk_tendsto
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    ((Asymptotics.isLittleO_iff.mp hM_seq) (by norm_num : (0 : ℝ) < 1 / 4))
  have hα_lower : ∀ k ≥ K₁, ∃ (y_k : Y) (hy_k : ‖K x - y_k‖ ≤ S.sv k ^ 3),
      cr * S.sv k ^ 2 ≤ alpha (S.sv k ^ 3) y_k ∧
        ∀ j ≠ k, ⟪S.leftVec j, K x - y_k⟫_ℝ = 0 := by
    intro k hk
    let δk : ℝ := S.sv k ^ 3
    have hδk : 0 < δk := hδk_pos k
    have hδk_rpow : δk ^ (2 / 3 : ℝ) = S.sv k ^ 2 := by
      dsimp only [δk]
      rw [← Real.rpow_natCast (S.sv k) 3, ← Real.rpow_mul (S.sv_pos k).le]
      norm_num
    have hMk : |M δk| ≤ (1 / 4) * S.sv k ^ 2 := by
      have h : |M δk| ≤ (1 / 4) * |δk ^ (2 / 3 : ℝ)| := by
        simpa [Function.comp_apply, Real.norm_eq_abs] using hK₁ k hk
      rwa [hδk_rpow, abs_of_nonneg (sq_nonneg (S.sv k))] at h
    let yp : Y := K x + δk • S.leftVec k
    let ym : Y := K x - δk • S.leftVec k
    have hyp : ‖K x - yp‖ ≤ δk := by
      dsimp only [yp]
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδk.le,
        (S.orthonormal_left.1 k), mul_one]
    have hym : ‖K x - ym‖ ≤ δk := by
      dsimp only [ym]
      rw [sub_sub_self, norm_smul, Real.norm_of_nonneg hδk.le,
        (S.orthonormal_left.1 k), mul_one]
    have h_inner_p : ⟪S.rightVec k, x - fracWeightedOp S l hr (hα hδk hyp) yp⟫_ℝ =
        (1 - fracWeightedFilter (S.sv 0) l r (alpha δk yp) (S.sv k)) * ⟪S.rightVec k, x⟫_ℝ -
          fracWeightedFilter (S.sv 0) l r (alpha δk yp) (S.sv k) * S.sv k ^ 2 := by
      rw [fracWeightedOp_def, sub_filterOp_noisy_eq, inner_add_right,
        inner_rightVec_sub_filterOp_apply S _ _ (hα hδk hyp) x k,
        inner_rightVec_filterOp]
      have hinner : ⟪S.leftVec k, K x - yp⟫_ℝ = -δk := by
        dsimp only [yp]
        rw [sub_add_cancel_left, inner_neg_right, inner_smul_right,
          real_inner_self_eq_norm_sq, (S.orthonormal_left.1 k), one_pow, mul_one]
      rw [hinner]
      dsimp only [δk]
      field_simp [(S.sv_pos k).ne']
      ring
    have h_inner_m : ⟪S.rightVec k, x - fracWeightedOp S l hr (hα hδk hym) ym⟫_ℝ =
        (1 - fracWeightedFilter (S.sv 0) l r (alpha δk ym) (S.sv k)) * ⟪S.rightVec k, x⟫_ℝ +
          fracWeightedFilter (S.sv 0) l r (alpha δk ym) (S.sv k) * S.sv k ^ 2 := by
      rw [fracWeightedOp_def, sub_filterOp_noisy_eq, inner_add_right,
        inner_rightVec_sub_filterOp_apply S _ _ (hα hδk hym) x k,
        inner_rightVec_filterOp]
      have hinner : ⟪S.leftVec k, K x - ym⟫_ℝ = δk := by
        dsimp only [ym]
        rw [sub_sub_self, inner_smul_right,
          real_inner_self_eq_norm_sq, (S.orthonormal_left.1 k), one_pow, mul_one]
      rw [hinner]
      dsimp only [δk]
      field_simp [(S.sv_pos k).ne']
    have hbound_p : |⟪S.rightVec k, x - fracWeightedOp S l hr (hα hδk hyp) yp⟫_ℝ| ≤ M δk := by
      refine le_trans ?_ (hM_bound hδk hyp)
      have hcs := abs_real_inner_le_norm (S.rightVec k)
        (x - fracWeightedOp S l hr (hα hδk hyp) yp)
      rwa [S.orthonormal_right.1 k, one_mul] at hcs
    have hbound_m : |⟪S.rightVec k, x - fracWeightedOp S l hr (hα hδk hym) ym⟫_ℝ| ≤ M δk := by
      refine le_trans ?_ (hM_bound hδk hym)
      have hcs := abs_real_inner_le_norm (S.rightVec k)
        (x - fracWeightedOp S l hr (hα hδk hym) ym)
      rwa [S.orthonormal_right.1 k, one_mul] at hcs
    have h_either_le_half :
        fracWeightedFilter (S.sv 0) l r (alpha δk yp) (S.sv k) ≤ 1 / 2 ∨
          fracWeightedFilter (S.sv 0) l r (alpha δk ym) (S.sv k) ≤ 1 / 2 := by
      by_contra hboth
      push Not at hboth
      have hM_lt : M δk < (1 / 2) * S.sv k ^ 2 := by
        have habs := (le_abs_self (M δk)).trans hMk
        have hpos : 0 < S.sv k ^ 2 := sq_pos_of_pos (S.sv_pos k)
        linarith
      rcases le_or_gt 0 ⟪S.rightVec k, x⟫_ℝ with hc_ge | hc_lt
      · have h1 : 0 ≤ (1 - fracWeightedFilter (S.sv 0) l r (alpha δk ym) (S.sv k)) *
            ⟪S.rightVec k, x⟫_ℝ :=
          mul_nonneg (sub_nonneg.mpr
            (fracWeightedFilter_le_one l (hα hδk hym) (S.sv_pos k) (S.sv_le_zero k) hr_pos)) hc_ge
        have h2 : (1 / 2) * S.sv k ^ 2 <
            fracWeightedFilter (S.sv 0) l r (alpha δk ym) (S.sv k) * S.sv k ^ 2 :=
          mul_lt_mul_of_pos_right hboth.2 (sq_pos_of_pos (S.sv_pos k))
        have h3 : (1 / 2) * S.sv k ^ 2 < M δk := by
          have habs := le_abs_self
            ((1 - fracWeightedFilter (S.sv 0) l r (alpha δk ym) (S.sv k)) * ⟪S.rightVec k, x⟫_ℝ +
              fracWeightedFilter (S.sv 0) l r (alpha δk ym) (S.sv k) * S.sv k ^ 2)
          rw [← h_inner_m] at habs
          linarith [habs.trans hbound_m]
        linarith
      · have h1 : (1 - fracWeightedFilter (S.sv 0) l r (alpha δk yp) (S.sv k)) *
            ⟪S.rightVec k, x⟫_ℝ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos
            (sub_nonneg.mpr
              (fracWeightedFilter_le_one l (hα hδk hyp) (S.sv_pos k) (S.sv_le_zero k) hr_pos))
            hc_lt.le
        have h2 : (1 / 2) * S.sv k ^ 2 <
            fracWeightedFilter (S.sv 0) l r (alpha δk yp) (S.sv k) * S.sv k ^ 2 :=
          mul_lt_mul_of_pos_right hboth.1 (sq_pos_of_pos (S.sv_pos k))
        have h3 : (1 / 2) * S.sv k ^ 2 < M δk := by
          have habs := neg_le_abs
            ((1 - fracWeightedFilter (S.sv 0) l r (alpha δk yp) (S.sv k)) * ⟪S.rightVec k, x⟫_ℝ -
              fracWeightedFilter (S.sv 0) l r (alpha δk yp) (S.sv k) * S.sv k ^ 2)
          rw [← h_inner_p] at habs
          linarith [habs.trans hbound_p]
        linarith
    have hα_from_half : ∀ {α : ℝ}, 0 < α →
        fracWeightedFilter (S.sv 0) l r α (S.sv k) ≤ 1 / 2 → cr * S.sv k ^ 2 ≤ α := by
      intro α hα_pos hq_half
      rw [fracWeightedFilter_eq_rpow_one l hα_pos (S.sv_pos k) (S.sv_le_zero k)] at hq_half
      have hq1_nn := fracWeightedFilter_nonneg (r := 1) l hα_pos (S.sv_pos k) (S.sv_le_zero k)
      have hq1_le : fracWeightedFilter (S.sv 0) l 1 α (S.sv k) ≤ (1 / 2 : ℝ) ^ (1 / r) := by
        calc fracWeightedFilter (S.sv 0) l 1 α (S.sv k)
            = ((fracWeightedFilter (S.sv 0) l 1 α (S.sv k)) ^ r) ^ (1 / r) := by
              rw [← Real.rpow_mul hq1_nn, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
          _ ≤ (1 / 2 : ℝ) ^ (1 / r) := Real.rpow_le_rpow (by positivity) hq_half (by positivity)
      have hden := fracWeightedDenom_pos l hα_pos (S.sv_pos k) (S.sv_le_zero k)
      simp only [fracWeightedFilter_def, Real.rpow_one, mul_one, Real.rpow_two] at hq1_le
      rw [div_le_iff₀ hden, one_div, Real.inv_rpow (by norm_num)] at hq1_le
      have hmul : S.sv k ^ 2 * (2 : ℝ) ^ (1 / r) ≤
          α * (1 - (S.sv k / S.sv 0) ^ 2) ^ l + S.sv k ^ 2 := by
        have hpos : 0 < (2 : ℝ) ^ (1 / r) := by positivity
        calc S.sv k ^ 2 * (2 : ℝ) ^ (1 / r)
            ≤ (2 ^ (1 / r))⁻¹ * (α * (1 - (S.sv k / S.sv 0) ^ 2) ^ l + S.sv k ^ 2) *
                (2 : ℝ) ^ (1 / r) := mul_le_mul_of_nonneg_right hq1_le hpos.le
          _ = α * (1 - (S.sv k / S.sv 0) ^ 2) ^ l + S.sv k ^ 2 := by
              rw [mul_assoc, mul_comm (α * (1 - (S.sv k / S.sv 0) ^ 2) ^ l + S.sv k ^ 2),
                ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      have hw_le := weight_factor_le_one l (S.sv_pos k).le (S.sv_le_zero k)
      have hαw : α * (1 - (S.sv k / S.sv 0) ^ 2) ^ l ≤ α := mul_le_of_le_one_right hα_pos.le hw_le
      dsimp only [cr]; linarith
    rcases h_either_le_half with hqp | hqm
    · refine ⟨yp, hyp, hα_from_half (hα hδk hyp) hqp, fun j hjk ↦ ?_⟩
      dsimp only [yp]
      rw [sub_add_cancel_left, inner_neg_right, inner_smul_right,
        S.orthonormal_left.2 hjk, mul_zero, neg_zero]
    · refine ⟨ym, hym, hα_from_half (hα hδk hym) hqm, fun j hjk ↦ ?_⟩
      dsimp only [ym]
      rw [sub_sub_self, inner_smul_right, S.orthonormal_left.2 hjk, mul_zero]
  intro j hcase
  have hwj : 0 < (1 - (S.sv j / S.sv 0) ^ 2) ^ l :=
    weight_factor_pos l (S.sv_pos j).le hcase
  let wj : ℝ := (1 - (S.sv j / S.sv 0) ^ 2) ^ l
  let c_low : ℝ := min 1 r * (cr * wj / (cr * S.sv 0 ^ 2 * wj + S.sv j ^ 2))
  have hc_low : 0 < c_low := by
    have hμ0 : 0 < S.sv 0 := S.sv_pos 0
    have hμj : 0 < S.sv j := S.sv_pos j
    have hcr : 0 < cr := hcr_pos
    dsimp only [c_low]; positivity
  have hcomp_bound : ∀ k ≥ max K₁ (j + 1),
      c_low * |⟪S.rightVec j, x⟫_ℝ| * S.sv k ^ 2 ≤ M (S.sv k ^ 3) := by
    intro k hk
    have hk1 : K₁ ≤ k := (le_max_left _ _).trans hk
    have hjk : j ≠ k := Nat.ne_of_lt ((le_max_right _ _).trans hk)
    obtain ⟨y_k, hy_k, hα_ge, horth_k⟩ := hα_lower k hk1
    let δk : ℝ := S.sv k ^ 3
    have hδk : 0 < δk := hδk_pos k
    have hα_pos := hα hδk hy_k
    have hinner_j : ⟪S.rightVec j, x - fracWeightedOp S l hr hα_pos y_k⟫_ℝ =
        (1 - fracWeightedFilter (S.sv 0) l r (alpha δk y_k) (S.sv j)) * ⟪S.rightVec j, x⟫_ℝ := by
      rw [fracWeightedOp_def, sub_filterOp_noisy_eq, inner_add_right,
        inner_rightVec_sub_filterOp_apply S _ _ hα_pos x j,
        inner_rightVec_filterOp, horth_k j hjk, mul_zero, add_zero]
    have h1q : c_low * S.sv k ^ 2 ≤
        1 - fracWeightedFilter (S.sv 0) l r (alpha δk y_k) (S.sv j) := by
      have hmin := (filter_sub_rpow_bounds l hα_pos (S.sv_pos j) (S.sv_le_zero j) hr_pos).1
      rw [one_sub_fracWeightedFilter_one l hα_pos (S.sv_pos j) (S.sv_le_zero j)] at hmin
      refine le_trans ?_ hmin
      dsimp only [c_low]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      let α : ℝ := alpha δk y_k
      have hcr : 0 < cr := hcr_pos
      have hμ0 : 0 < S.sv 0 := S.sv_pos 0
      have hμj : 0 < S.sv j := S.sv_pos j
      have hα_lb : cr * S.sv k ^ 2 ≤ α := hα_ge
      have hα_ub : cr * S.sv k ^ 2 ≤ cr * S.sv 0 ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (S.sv_pos k).le (S.sv_le_zero k) 2) hcr.le
      have hden1 : 0 < cr * S.sv 0 ^ 2 * wj + S.sv j ^ 2 := by positivity
      have hden2 : 0 < α * wj + S.sv j ^ 2 := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden1 hden2]
      calc cr * wj * S.sv k ^ 2 * (α * wj + S.sv j ^ 2)
          = (cr * S.sv k ^ 2) * wj * (α * wj + S.sv j ^ 2) := by ring
        _ ≤ α * wj * (cr * S.sv 0 ^ 2 * wj + S.sv j ^ 2) := by
          have h1 : (cr * S.sv k ^ 2) * wj * (α * wj) =
              α * wj * (cr * S.sv k ^ 2 * wj) := by ring
          have h2 : (cr * S.sv k ^ 2) * wj * S.sv j ^ 2 ≤ α * wj * S.sv j ^ 2 := by gcongr
          have h3 : α * wj * (cr * S.sv k ^ 2 * wj) ≤ α * wj * (cr * S.sv 0 ^ 2 * wj) := by gcongr
          linarith
    have habs_j : |⟪S.rightVec j, x - fracWeightedOp S l hr hα_pos y_k⟫_ℝ| ≤ M δk := by
      refine le_trans ?_ (hM_bound hδk hy_k)
      have hcs := abs_real_inner_le_norm (S.rightVec j)
        (x - fracWeightedOp S l hr hα_pos y_k)
      rwa [S.orthonormal_right.1 j, one_mul] at hcs
    rw [hinner_j, abs_mul, abs_of_nonneg (sub_nonneg.mpr
      (fracWeightedFilter_le_one l hα_pos (S.sv_pos j) (S.sv_le_zero j) hr_pos))] at habs_j
    calc c_low * |⟪S.rightVec j, x⟫_ℝ| * S.sv k ^ 2
        = (c_low * S.sv k ^ 2) * |⟪S.rightVec j, x⟫_ℝ| := by ring
      _ ≤ (1 - fracWeightedFilter (S.sv 0) l r (alpha δk y_k) (S.sv j)) *
            |⟪S.rightVec j, x⟫_ℝ| := mul_le_mul_of_nonneg_right h1q (abs_nonneg _)
      _ ≤ M δk := habs_j
  have hlim_zero : Tendsto (fun k : ℕ ↦ M (S.sv k ^ 3) / S.sv k ^ 2) atTop (𝓝 0) := by
    have h0 := hM_seq.tendsto_div_nhds_zero
    refine h0.congr fun k ↦ ?_
    have hpow32 : (S.sv k ^ 3) ^ (2 / 3 : ℝ) = S.sv k ^ 2 := by
      rw [← Real.rpow_natCast (S.sv k) 3, ← Real.rpow_mul (S.sv_pos k).le]
      norm_num
    simp [Function.comp_apply, hpow32]
  have hle_zero : c_low * |⟪S.rightVec j, x⟫_ℝ| ≤ 0 := by
    refine ge_of_tendsto hlim_zero (eventually_atTop.mpr ⟨max K₁ (j + 1), fun k hk ↦ ?_⟩)
    exact (le_div_iff₀ (sq_pos_of_pos (S.sv_pos k))).mpr (hcomp_bound k hk)
  have habs_le : |⟪S.rightVec j, x⟫_ℝ| ≤ 0 :=
    nonpos_of_mul_nonpos_right hle_zero hc_low
  exact abs_eq_zero.mp (le_antisymm habs_le (abs_nonneg _))

/-- Any `x : X` satisfying the `o(δ ^ (2 / 3))` error condition of `saturation_fracWeightedOp`
must lie in `(ker K)ᗮ`. -/
theorem saturation_fracWeightedOp_mem_ker_orthogonal {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : X →L[ℝ] Y} (S : SingularSystem K) (l : ℕ) {r : ℝ} (hr : 1 / 2 ≤ r)
    {x : X}
    (alpha : ℝ → Y → ℝ)
    (hα : ∀ {δ : ℝ} {yδ : Y}, 0 < δ → ‖K x - yδ‖ ≤ δ → 0 < alpha δ yδ)
    {M : ℝ → ℝ}
    (hM_bound : ∀ {δ : ℝ} {yδ : Y} (hδ : 0 < δ) (hy : ‖K x - yδ‖ ≤ δ),
      ‖x - fracWeightedOp S l hr (hα hδ hy) yδ‖ ≤ M δ)
    (hM_littleO : M =o[𝓝[>] (0 : ℝ)] (fun δ : ℝ ↦ δ ^ (2 / 3 : ℝ))) :
    x ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ := by
  let U : Submodule ℝ X := (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ
  let x_orth : X := U.starProjection x
  have hx_orth_mem : x_orth ∈ U := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hKw : K w = 0 := hw
    have hproj := S.hasSum_proj_ker_orthogonal x
    change HasSum (fun k ↦ ⟪S.rightVec k, x⟫_ℝ • S.rightVec k) x_orth at hproj
    let φ : X →L[ℝ] ℝ := innerSL ℝ w
    have hmap := hproj.map φ φ.continuous
    have hzero : ∀ k, φ (⟪S.rightVec k, x⟫_ℝ • S.rightVec k) = 0 := by
      intro k
      change ⟪w, ⟪S.rightVec k, x⟫_ℝ • S.rightVec k⟫_ℝ = 0
      have hadj : K.adjoint (S.leftVec k) = S.sv k • S.rightVec k := S.adjoint_apply_left k
      have hr_eq : S.rightVec k = (S.sv k)⁻¹ • K.adjoint (S.leftVec k) := by
        rw [hadj, smul_smul, inv_mul_cancel₀ (S.sv_pos k).ne', one_smul]
      rw [inner_smul_right, hr_eq, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
        hKw, inner_zero_left, mul_zero, mul_zero]
    exact (hmap.congr_fun fun k ↦ (hzero k).symm).unique hasSum_zero
  have hx_ker_inner : ∀ j : ℕ, ⟪S.rightVec j, x - x_orth⟫_ℝ = 0 := by
    intro j
    have hproj := S.hasSum_proj_ker_orthogonal x
    change HasSum (fun k ↦ ⟪S.rightVec k, x⟫_ℝ • S.rightVec k) x_orth at hproj
    rw [inner_sub_right, ← hproj.tsum_eq,
      orthonormal_inner_tsum_smul S.orthonormal_right
        (orthonormal_summable_inner_sq S.orthonormal_right x) j,
      sub_self]
  have hx_ker : x - x_orth ∈ LinearMap.ker (K : X →ₗ[ℝ] Y) :=
    S.ker_of_inner_right_eq_zero (x - x_orth) hx_ker_inner
  have hnorm_ker_le : ∀ {δ : ℝ} (hδ : 0 < δ), ‖x - x_orth‖ ≤ M δ := by
    intro δ hδ
    have hy : ‖K x - K x‖ ≤ δ := by rw [sub_self, norm_zero]; exact hδ.le
    set α : ℝ := alpha δ (K x)
    have hα_pos : 0 < α := hα hδ hy
    have hq := isFilterFunction_fracWeightedFilter S l hr
    obtain ⟨B, hB⟩ := hq.ratio_bddAbove hα_pos
    have hsumm : Summable fun j ↦
        (fracWeightedFilter (S.sv 0) l r α (S.sv j) / S.sv j * ⟪S.leftVec j, K x⟫_ℝ) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
        ((orthonormal_summable_inner_sq S.orthonormal_left (K x)).mul_left ((max B 0) ^ 2))
      rw [mul_pow, ← sq_abs (fracWeightedFilter (S.sv 0) l r α (S.sv j) / S.sv j)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) ((hB (Set.mem_range_self j)).trans (le_max_left _ _)) 2)
        (sq_nonneg _)
    have hhas : HasSum
        (fun j ↦ (fracWeightedFilter (S.sv 0) l r α (S.sv j) / S.sv j * ⟪S.leftVec j, K x⟫_ℝ) •
          S.rightVec j)
        (fracWeightedOp S l hr hα_pos (K x)) := by
      rw [fracWeightedOp_def, filterOp_apply]
      exact orthonormal_hasSum_smul_of_summable_sq S.orthonormal_right hsumm
    have hinner_R : ⟪x - x_orth, fracWeightedOp S l hr hα_pos (K x)⟫_ℝ = 0 := by
      let φ : X →L[ℝ] ℝ := innerSL ℝ (x - x_orth)
      have hmap : HasSum (fun j ↦ φ ((fracWeightedFilter (S.sv 0) l r α (S.sv j) / S.sv j *
          ⟪S.leftVec j, K x⟫_ℝ) • S.rightVec j))
          (φ (fracWeightedOp S l hr hα_pos (K x))) := hhas.map φ φ.continuous
      have hzero : ∀ j, φ ((fracWeightedFilter (S.sv 0) l r α (S.sv j) / S.sv j *
          ⟪S.leftVec j, K x⟫_ℝ) • S.rightVec j) = 0 := by
        intro j
        change ⟪x - x_orth, (fracWeightedFilter (S.sv 0) l r α (S.sv j) / S.sv j *
          ⟪S.leftVec j, K x⟫_ℝ) • S.rightVec j⟫_ℝ = 0
        rw [inner_smul_right]
        have h0 : ⟪x - x_orth, S.rightVec j⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact hx_ker_inner j
        rw [h0, mul_zero]
      simp only [hzero] at hmap
      exact hmap.unique hasSum_zero
    have hinner_orth : ⟪x - x_orth, x_orth⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_left_of_mem_orthogonal hx_ker hx_orth_mem
    have horth_diff : ⟪x - x_orth, x_orth - fracWeightedOp S l hr hα_pos (K x)⟫_ℝ = 0 := by
      rw [inner_sub_right, hinner_orth, hinner_R, sub_zero]
    have hpyth : ‖x - fracWeightedOp S l hr hα_pos (K x)‖ ^ 2 =
        ‖x - x_orth‖ ^ 2 + ‖x_orth - fracWeightedOp S l hr hα_pos (K x)‖ ^ 2 := by
      have hdecomp : x - fracWeightedOp S l hr hα_pos (K x) =
          (x - x_orth) + (x_orth - fracWeightedOp S l hr hα_pos (K x)) := by abel
      rw [hdecomp, norm_add_sq_real, horth_diff]
      ring
    have hsq : ‖x - x_orth‖ ^ 2 ≤ (M δ) ^ 2 := by
      calc ‖x - x_orth‖ ^ 2
          ≤ ‖x - x_orth‖ ^ 2 + ‖x_orth - fracWeightedOp S l hr hα_pos (K x)‖ ^ 2 :=
            le_add_of_nonneg_right (sq_nonneg _)
        _ = ‖x - fracWeightedOp S l hr hα_pos (K x)‖ ^ 2 := hpyth.symm
        _ ≤ (M δ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hM_bound hδ hy) 2
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hM_bound hδ hy))).mp hsq
  have hM_ev := (Asymptotics.isLittleO_iff.mp hM_littleO) zero_lt_one
  have hle_ev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ‖x - x_orth‖ ≤ δ ^ (2 / 3 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin, hM_ev] with δ (hδ : 0 < δ) hδ_M
    have h1 := hnorm_ker_le hδ
    have h2 : M δ ≤ |M δ| := le_abs_self (M δ)
    have h3 : ‖δ ^ (2 / 3 : ℝ)‖ = δ ^ (2 / 3 : ℝ) :=
      Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _)
    rw [Real.norm_eq_abs, one_mul, h3] at hδ_M
    linarith
  have htend : Tendsto (fun δ : ℝ ↦ δ ^ (2 / 3 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun δ : ℝ ↦ δ ^ (2 / 3 : ℝ)) 0 :=
      continuousAt_id.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 2 / 3))
    have h0 : (0 : ℝ) ^ (2 / 3 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    simpa [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hnorm_zero : ‖x - x_orth‖ ≤ 0 := ge_of_tendsto htend hle_ev
  have hx_eq : x = x_orth := sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_zero)
  rwa [hx_eq]

/-- When `l = 0`, the saturation condition of `saturation_fracWeightedOp` yields `x = 0`
unconditionally without assuming `ker K = {0}`. -/
theorem saturation_fracWeightedOp_zero_eq_zero {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : X →L[ℝ] Y} (S : SingularSystem K) {r : ℝ} (hr : 1 / 2 ≤ r)
    {x : X}
    (alpha : ℝ → Y → ℝ)
    (hα : ∀ {δ : ℝ} {yδ : Y}, 0 < δ → ‖K x - yδ‖ ≤ δ → 0 < alpha δ yδ)
    {M : ℝ → ℝ}
    (hM_bound : ∀ {δ : ℝ} {yδ : Y} (hδ : 0 < δ) (hy : ‖K x - yδ‖ ≤ δ),
      ‖x - fracWeightedOp S 0 hr (hα hδ hy) yδ‖ ≤ M δ)
    (hM_littleO : M =o[𝓝[>] (0 : ℝ)] (fun δ : ℝ ↦ δ ^ (2 / 3 : ℝ))) :
    x = 0 := by
  have hx_orth := saturation_fracWeightedOp_mem_ker_orthogonal S 0 hr alpha hα hM_bound hM_littleO
  have hx_inner := saturation_fracWeightedOp S 0 hr alpha hα hM_bound hM_littleO
  have hx_ker : x ∈ LinearMap.ker (K : X →ₗ[ℝ] Y) :=
    S.ker_of_inner_right_eq_zero x fun j ↦ hx_inner j (Or.inl rfl)
  exact inner_self_eq_zero.mp (Submodule.inner_left_of_mem_orthogonal hx_ker hx_orth)

/-- **Top-singular-eigenspace counterexample to unqualified Theorem 3.3 (`l ≥ 1`)**:
on `l2InvSuccSingularSystem`, when `l ≥ 1` and `x = l2BasisVec 0 ≠ 0` lies in the top singular
eigenspace (`μ_0 = 1`), `q_l^r(α, μ_0) = 1` identically for all `α > 0`. Choosing
`α(δ, y^δ) = δ ^ (-100)` yields `‖x - R_{\alpha, l}^r y^δ‖ = O(δ) = o(δ ^ (2 / 3))` as `δ → 0⁺`
despite `x ≠ 0`. -/
theorem saturation_top_singular_counterexample {l : ℕ} (hl : 1 ≤ l) {r : ℝ} (hr : 1 / 2 ≤ r) :
    let S := l2InvSuccSingularSystem
    let x : lp (fun _ : ℕ ↦ ℝ) 2 := l2BasisVec 0
    let alpha : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun δ _ ↦ δ ^ (-100 : ℝ)
    let C : ℝ := max (Real.sqrt 2) ((2 : ℝ) ^ ((l : ℝ) / 2))
    let M : ℝ → ℝ := fun δ ↦ C * max δ (δ ^ (51 : ℝ))
    x ≠ 0 ∧
      x ∈ (LinearMap.ker (l2InvSuccOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2))ᗮ ∧
      (∀ {δ : ℝ} {yδ : lp (fun _ : ℕ ↦ ℝ) 2}, 0 < δ → ‖l2InvSuccOp x - yδ‖ ≤ δ → 0 < alpha δ yδ) ∧
      (∀ {δ : ℝ} {yδ : lp (fun _ : ℕ ↦ ℝ) 2} (hδ : 0 < δ) (_ : ‖l2InvSuccOp x - yδ‖ ≤ δ),
        ‖x - fracWeightedOp S l hr (Real.rpow_pos_of_pos hδ (-100 : ℝ)) yδ‖ ≤ M δ) ∧
      M =o[𝓝[>] (0 : ℝ)] (fun δ : ℝ ↦ δ ^ (2 / 3 : ℝ)) := by
  intro S x alpha C M
  have hx_ne : x ≠ 0 := by
    intro h0
    have hnorm := orthonormal_l2BasisVec.1 0
    change ‖x‖ = 1 at hnorm
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hS_sv0 : S.sv 0 = 1 := by simp [S]
  have hS_r0 : S.rightVec 0 = x := by simp [S, x]
  have hS_l0 : S.leftVec 0 = x := by simp [S, x]
  have hx_orth :
      x ∈ (LinearMap.ker (l2InvSuccOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hKw : l2InvSuccOp w = 0 := hw
    have hadj : l2InvSuccOp.adjoint (S.leftVec 0) = S.sv 0 • S.rightVec 0 :=
      S.adjoint_apply_left 0
    rw [hS_sv0, one_smul, hS_r0, hS_l0] at hadj
    calc ⟪w, x⟫_ℝ
        = ⟪w, l2InvSuccOp.adjoint x⟫_ℝ := by rw [hadj]
      _ = ⟪l2InvSuccOp w, x⟫_ℝ := ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = 0 := by rw [hKw, inner_zero_left]
  have hq0_eq_one : ∀ {α : ℝ}, 0 < α → fracWeightedFilter (S.sv 0) l r α (S.sv 0) = 1 := by
    intro α _
    simp [fracWeightedFilter_def, hS_sv0, zero_pow (Nat.ne_of_gt hl)]
  have hbias_zero : ∀ {α : ℝ} (hα : 0 < α),
      fracWeightedOp S l hr hα (l2InvSuccOp x) = x := by
    intro α hα
    have hKx : l2InvSuccOp x = (1 : ℝ) • S.leftVec 0 := by
      rw [← hS_r0, S.apply_right 0, hS_sv0]
    rw [hKx, map_smul, one_smul, fracWeightedOp_apply, filterOp_apply_leftVec, hq0_eq_one hα,
      hS_sv0, div_one, one_smul, hS_r0]
  refine ⟨hx_ne, hx_orth, fun hδ _ ↦ Real.rpow_pos_of_pos hδ _, fun {δ yδ} hδ hy ↦ ?_, ?_⟩
  · set hα : 0 < δ ^ (-100 : ℝ) := Real.rpow_pos_of_pos hδ _
    rw [fracWeightedOp_def, sub_filterOp_noisy_eq,
      show filterOp S _ _ hα = fracWeightedOp S l hr hα from rfl,
      hbias_zero hα, sub_self, zero_add]
    refine ((fracWeightedOp S l hr hα).le_opNorm (l2InvSuccOp x - yδ)).trans ?_
    have hop_le : ‖fracWeightedOp S l hr hα‖ ≤ C * max 1 (δ ^ (50 : ℝ)) := by
      rw [fracWeightedOp_def, opNorm_filterOp_eq]
      refine ciSup_le fun j ↦ ?_
      have hμ := S.sv_pos j
      have hμμ₁ := S.sv_le_zero j
      have hq0 := fracWeightedFilter_nonneg (r := r) l hα hμ hμμ₁
      rw [abs_of_nonneg (div_nonneg hq0 hμ.le)]
      refine (fracWeightedFilter_div_sv_le l hα hμ hμμ₁ hr).trans ?_
      rw [hS_sv0, div_one]
      have hα_rpow : (δ ^ (-100 : ℝ)) ^ (-(1 / 2 : ℝ)) = δ ^ (50 : ℝ) := by
        rw [← Real.rpow_mul hδ.le]
        congr 1; norm_num
      rw [hα_rpow]
      refine max_le ?_ ?_
      · exact (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
      · calc (2 : ℝ) ^ ((l : ℝ) / 2) * δ ^ (50 : ℝ)
            ≤ C * δ ^ (50 : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          _ ≤ C * max 1 (δ ^ (50 : ℝ)) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have hmul : C * max 1 (δ ^ (50 : ℝ)) * δ ≤ M δ := by
      dsimp only [M]
      by_cases hδ1 : δ ≤ 1
      · have h50 : δ ^ (50 : ℝ) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by norm_num)
        have h51 : δ ^ (51 : ℝ) ≤ δ := by
          calc δ ^ (51 : ℝ) = δ ^ (50 : ℝ) * δ := by
                conv_rhs => rhs; rw [← Real.rpow_one δ]
                rw [← Real.rpow_add hδ]; congr 1; norm_num
            _ ≤ 1 * δ := mul_le_mul_of_nonneg_right h50 hδ.le
            _ = δ := one_mul δ
        rw [max_eq_left h50, mul_one, max_eq_left h51]
      · push Not at hδ1
        have h50 : 1 ≤ δ ^ (50 : ℝ) := Real.one_le_rpow hδ1.le (by norm_num)
        have h51 : δ ≤ δ ^ (51 : ℝ) := by
          calc δ = 1 * δ := (one_mul δ).symm
            _ ≤ δ ^ (50 : ℝ) * δ := mul_le_mul_of_nonneg_right h50 hδ.le
            _ = δ ^ (51 : ℝ) := by
                conv_lhs => rhs; rw [← Real.rpow_one δ]
                rw [← Real.rpow_add hδ]; congr 1; norm_num
        rw [max_eq_right h50, max_eq_right h51, mul_assoc]
        have hpow51 : δ ^ (50 : ℝ) * δ = δ ^ (51 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one δ]
          rw [← Real.rpow_add hδ]; congr 1; norm_num
        rw [hpow51]
    exact (mul_le_mul_of_nonneg_right hop_le (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hy (by positivity)).trans hmul)
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let b : ℝ := min 1 ((c / C) ^ 3)
    have hb_pos : 0 < b := lt_min zero_lt_one (pow_pos (div_pos hc hC_pos) 3)
    filter_upwards [Ioo_mem_nhdsGT hb_pos] with δ hδ_mem
    have hδ0 : 0 < δ := hδ_mem.1
    have hδ1 : δ ≤ 1 := hδ_mem.2.le.trans (min_le_left _ _)
    have hδ_le_cube : δ ≤ (c / C) ^ 3 := hδ_mem.2.le.trans (min_le_right _ _)
    have h51 : δ ^ (51 : ℝ) ≤ δ := by
      calc δ ^ (51 : ℝ) = δ ^ (50 : ℝ) * δ := by
            conv_rhs => rhs; rw [← Real.rpow_one δ]
            rw [← Real.rpow_add hδ0]; congr 1; norm_num
        _ ≤ 1 * δ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_one hδ0.le hδ1 (by norm_num)) hδ0.le
        _ = δ := one_mul δ
    have hM_eq : M δ = C * δ := by dsimp only [M]; rw [max_eq_left h51]
    have h13 : δ ^ (1 / 3 : ℝ) ≤ c / C := by
      calc δ ^ (1 / 3 : ℝ) ≤ ((c / C) ^ 3) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow hδ0.le hδ_le_cube (by positivity)
        _ = c / C := by
            rw [← Real.rpow_natCast (c / C) 3, ← Real.rpow_mul (div_nonneg hc.le hC_pos.le)]
            norm_num
    have hsplit : δ = δ ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one δ]
      rw [← Real.rpow_add hδ0]; congr 1; norm_num
    rw [hM_eq, Real.norm_of_nonneg (mul_nonneg hC_pos.le hδ0.le),
      Real.norm_of_nonneg (Real.rpow_nonneg hδ0.le _)]
    calc C * δ = C * (δ ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ)) := by rw [← hsplit]
      _ ≤ C * ((c / C) * δ ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h13 (Real.rpow_nonneg hδ0.le _)) hC_pos.le
      _ = c * δ ^ (2 / 3 : ℝ) := by field_simp [hC_pos.ne']

end Saturation

end Papers.arxiv_2504_00209
