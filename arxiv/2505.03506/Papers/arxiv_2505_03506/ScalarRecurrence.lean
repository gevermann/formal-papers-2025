module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojun Chen, C. T. Kelley, Lei Wang, "A
   New Complexity Result for Strongly Convex Optimization with Locally $\alpha$-H{\"o}lder
   Continuous Gradients", arXiv:2505.03506, https://arxiv.org/abs/2505.03506. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2505_03506.GradientFlow

import Papers.arxiv_2505_03506.ScalarBounds

/-!
# Scalar Error Recurrence for Forward Euler Discretization

Auxiliary scalar recurrence bounds supporting Theorem 1 (`\label{thm:convergence}`,
`Complexity.tex`, Section 3, lines 493–522) in `Papers.arxiv_2505_03506.Discretization`,
together with a concrete rational counterexample (`scalar_recurrence_exceeds_one_counterexample`)
showing why the integrated `1 / (1 + α)` local truncation error factor is essential.

## Main declarations

- `scalar_recurrence_le_one`.
- `scalar_recurrence_exceeds_one_counterexample`.

## Source correspondence

- `Complexity.tex`, Section 3 (`\label{thm:convergence}`,
  lines 493–522): `scalar_recurrence_le_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_03506

section ScalarRecurrence

private lemma weighted_young_sq {c a r : ℝ} (hc : 0 < c) :
    (a + r) ^ 2 ≤ (1 + 1 / c) * a ^ 2 + (1 + c) * r ^ 2 := by
  rw [← mul_le_mul_iff_of_pos_left hc]
  have hlhs : c * (a + r) ^ 2 = c * a ^ 2 + 2 * c * a * r + c * r ^ 2 := by ring
  have hrhs : c * ((1 + 1 / c) * a ^ 2 + (1 + c) * r ^ 2) =
      (c + 1) * a ^ 2 + (c + c ^ 2) * r ^ 2 := by
    field_simp [hc.ne']
  rw [hlhs, hrhs]
  nlinarith [sq_nonneg (a - c * r)]

private lemma scalar_recurrence_small_Ks {K : ℕ} {α s b : ℝ}
    (h1α_pos : 0 < 1 + α) (hs0 : 0 < s) (hs1 : s ≤ 1 / 4) (hb0 : 0 ≤ b) (hbK : 2 * (K : ℝ) * b ≤ 1)
    (hKs : (K : ℝ) * s ≤ (3 / 10 : ℝ) * (1 + α) ^ 2)
    {y : ℕ → ℝ} (hy0 : y 0 = 0)
    (hy_nonneg : ∀ l ≤ K, 0 ≤ y l)
    (hstep_sq : ∀ j < K, y j ≤ 1 →
      y (j + 1) ^ 2 ≤ (s / (1 + α) + Real.sqrt ((1 - 2 * s) * y j ^ 2 + b)) ^ 2) :
    ∀ l ≤ K, y l ≤ 1 := by
  have hind : ∀ l ≤ K,
      y l ^ 2 ≤ (5 / 4 : ℝ) * (l : ℝ) * s / (1 + α) ^ 2 + (5 / 4 : ℝ) * (l : ℝ) * b ∧
        y l ≤ 1 := by
    intro l
    induction l with
    | zero => intro _; simp [hy0]
    | succ j ih =>
        intro hj1
        have hj : j < K := hj1
        obtain ⟨ih_sq, ih_le1⟩ := ih hj.le
        have hyj0 := hy_nonneg j hj.le
        let a := s / (1 + α)
        let r := Real.sqrt ((1 - 2 * s) * y j ^ 2 + b)
        have h12s_nn : 0 ≤ 1 - 2 * s := by linarith
        have hr_sq : r ^ 2 = (1 - 2 * s) * y j ^ 2 + b := Real.sq_sqrt (by positivity)
        have hyoung : (a + r) ^ 2 ≤ (1 + 1 / s) * a ^ 2 + (1 + s) * r ^ 2 :=
          weighted_young_sq hs0
        have ha_term : (1 + 1 / s) * a ^ 2 ≤ (5 / 4 : ℝ) * s / (1 + α) ^ 2 := by
          have heq : (1 + 1 / s) * a ^ 2 = (1 + s) * s / (1 + α) ^ 2 := by
            dsimp [a]
            field_simp [hs0.ne', h1α_pos.ne']
            ring
          rw [heq]
          have hnum : (1 + s) * s ≤ (5 / 4 : ℝ) * s := by nlinarith
          exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
        have hr_term : (1 + s) * r ^ 2 ≤ y j ^ 2 + (5 / 4 : ℝ) * b := by
          rw [hr_sq]
          nlinarith [sq_nonneg s, sq_nonneg (y j)]
        have hnext_sq :
            y (j + 1) ^ 2 ≤
              (5 / 4 : ℝ) * ((j + 1 : ℕ) : ℝ) * s / (1 + α) ^ 2 +
                (5 / 4 : ℝ) * ((j + 1 : ℕ) : ℝ) * b := by
          have h1 := (hstep_sq j hj ih_le1).trans hyoung
          have h2 : y (j + 1) ^ 2 ≤
              y j ^ 2 + (5 / 4 : ℝ) * s / (1 + α) ^ 2 + (5 / 4 : ℝ) * b := by
            linarith
          have h3 : (5 / 4 : ℝ) * (j : ℝ) * s / (1 + α) ^ 2 +
              (5 / 4 : ℝ) * s / (1 + α) ^ 2 =
              (5 / 4 : ℝ) * ((j + 1 : ℕ) : ℝ) * s / (1 + α) ^ 2 := by
            push_cast; ring
          have h4 : (5 / 4 : ℝ) * (j : ℝ) * b + (5 / 4 : ℝ) * b =
              (5 / 4 : ℝ) * ((j + 1 : ℕ) : ℝ) * b := by
            push_cast; ring
          linarith
        have hbound1 :
            (5 / 4 : ℝ) * ((j + 1 : ℕ) : ℝ) * s / (1 + α) ^ 2 +
              (5 / 4 : ℝ) * ((j + 1 : ℕ) : ℝ) * b ≤ 1 := by
          have hjK : (((j + 1 : ℕ) : ℝ)) ≤ (K : ℝ) := Nat.cast_le.mpr hj1
          have hterm1 : (5 / 4 : ℝ) * ((j + 1 : ℕ) : ℝ) * s / (1 + α) ^ 2 ≤ 3 / 8 := by
            rw [div_le_iff₀ (sq_pos_of_pos h1α_pos)]
            have hjs : ((j + 1 : ℕ) : ℝ) * s ≤ (K : ℝ) * s :=
              mul_le_mul_of_nonneg_right hjK hs0.le
            nlinarith [sq_pos_of_pos h1α_pos]
          have hterm2 : (5 / 4 : ℝ) * ((j + 1 : ℕ) : ℝ) * b ≤ 5 / 8 := by
            have hjb : ((j + 1 : ℕ) : ℝ) * b ≤ (K : ℝ) * b :=
              mul_le_mul_of_nonneg_right hjK hb0
            linarith
          linarith
        refine ⟨hnext_sq, ?_⟩
        have hsq1 : y (j + 1) ^ 2 ≤ 1 := hnext_sq.trans hbound1
        nlinarith [hy_nonneg (j + 1) hj1]
  exact fun l hl ↦ (hind l hl).2

private lemma r_rate_band_mono {α s a₁ s₁ : ℝ} (h1α_pos : 0 < 1 + α) (h1s_pos : 0 < 1 - s)
    (h1s1_pos : 0 < 1 - s₁) (h1a1_pos : 0 < 1 + a₁) (hs_half : s ≤ 1 / 2)
    (ha_u : α ≤ a₁) (hs_u : s ≤ s₁) :
    (1 + 2 * α - 2 * α * s) / ((1 + α) * (1 - s)) ≤
      (1 + 2 * a₁ * (1 - s₁)) / ((1 + a₁) * (1 - s₁)) := by
  have hstep_a : (1 + 2 * α * (1 - s)) / (1 + α) ≤ (1 + 2 * a₁ * (1 - s)) / (1 + a₁) := by
    rw [div_le_div_iff₀ h1α_pos h1a1_pos]
    have hdiff : (1 + 2 * a₁ * (1 - s)) * (1 + α) -
        (1 + 2 * α * (1 - s)) * (1 + a₁) = (a₁ - α) * (1 - 2 * s) := by ring
    have h1 : 0 ≤ (a₁ - α) * (1 - 2 * s) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hstep_s : (1 + 2 * a₁ * (1 - s)) / ((1 + a₁) * (1 - s)) ≤
      (1 + 2 * a₁ * (1 - s₁)) / ((1 + a₁) * (1 - s₁)) := by
    have h1 : (1 + 2 * a₁ * (1 - s)) / (1 - s) = 1 / (1 - s) + 2 * a₁ := by
      field_simp [h1s_pos.ne']
    have h2 : (1 + 2 * a₁ * (1 - s₁)) / (1 - s₁) = 1 / (1 - s₁) + 2 * a₁ := by
      field_simp [h1s1_pos.ne']
    have hinv : 1 / (1 - s) ≤ 1 / (1 - s₁) := one_div_le_one_div_of_le h1s1_pos (by linarith)
    calc (1 + 2 * a₁ * (1 - s)) / ((1 + a₁) * (1 - s))
        = ((1 + 2 * a₁ * (1 - s)) / (1 - s)) / (1 + a₁) := by
            rw [div_div, mul_comm (1 - s) (1 + a₁)]
      _ ≤ ((1 + 2 * a₁ * (1 - s₁)) / (1 - s₁)) / (1 + a₁) :=
          div_le_div_of_nonneg_right (by linarith) h1a1_pos.le
      _ = (1 + 2 * a₁ * (1 - s₁)) / ((1 + a₁) * (1 - s₁)) := by
          rw [div_div, mul_comm (1 - s₁) (1 + a₁)]
  calc (1 + 2 * α - 2 * α * s) / ((1 + α) * (1 - s))
      = ((1 + 2 * α * (1 - s)) / (1 + α)) / (1 - s) := by
          rw [div_div]; congr 1; ring
    _ ≤ ((1 + 2 * a₁ * (1 - s)) / (1 + a₁)) / (1 - s) :=
        div_le_div_of_nonneg_right hstep_a h1s_pos.le
    _ = (1 + 2 * a₁ * (1 - s)) / ((1 + a₁) * (1 - s)) := by rw [div_div]
    _ ≤ (1 + 2 * a₁ * (1 - s₁)) / ((1 + a₁) * (1 - s₁)) := hstep_s

private lemma one_sub_r_rate_props {α s : ℝ}
    (h1α_pos : 0 < 1 + α) (h1s_pos : 0 < 1 - s) (hs0 : 0 < s) (hs1 : s ≤ 1 / 4) (hα0 : 0 < α) :
    let r_rate := (1 + (s / (1 + α)) / (1 - s)) * (1 - 2 * s)
    1 - r_rate = s * (1 + 2 * α - 2 * α * s) / ((1 + α) * (1 - s)) ∧
      0 < 1 - r_rate := by
  intro r_rate
  have h1_r_eq : 1 - r_rate = s * (1 + 2 * α - 2 * α * s) / ((1 + α) * (1 - s)) := by
    dsimp [r_rate]
    field_simp [h1α_pos.ne', h1s_pos.ne']
    ring
  refine ⟨h1_r_eq, ?_⟩
  rw [h1_r_eq]
  have hnum : 0 < 1 + 2 * α - 2 * α * s := by nlinarith
  positivity

private lemma scalar_recurrence_small_s_dispatch {K : ℕ} {α s b : ℝ}
    (hα1 : α ≤ 1) (hα_gt : 1 / 10 < α) (hs0 : 0 < s) (hs_eighth : s ≤ 1 / 8)
    (hb0 : 0 ≤ b) (hbK : 2 * (K : ℝ) * b ≤ 1)
    (hKs_gt : (3 / 10 : ℝ) * (1 + α) ^ 2 < (K : ℝ) * s) :
    let a := s / (1 + α)
    let c := a / (1 - s)
    let r_rate := (1 + c) * (1 - 2 * s)
    let inc := (1 + 1 / c) * a ^ 2 + (1 + c) * b
    let z_fp := inc / (1 - r_rate)
    z_fp * (1 - r_rate ^ K) ≤ 1 := by
  intro a c r_rate inc z_fp
  have h1α_pos : 0 < 1 + α := by linarith
  have h1s_pos : 0 < 1 - s := by linarith
  have h12s_pos : 0 < 1 - 2 * s := by linarith
  have hr_rate_pos : 0 < r_rate := mul_pos (by dsimp [c, a]; positivity) h12s_pos
  obtain ⟨h1_r_eq, h1_r_pos⟩ :=
    one_sub_r_rate_props h1α_pos h1s_pos hs0 (by linarith) (by linarith)
  have hr_rate_le1 : r_rate ≤ 1 := by linarith
  have hrK_nonneg : 0 ≤ r_rate ^ K := pow_nonneg hr_rate_pos.le K
  have hrK_le1 : r_rate ^ K ≤ 1 := pow_le_one₀ hr_rate_pos.le hr_rate_le1
  have hz_fp_nonneg : 0 ≤ z_fp := div_nonneg (by dsimp [inc, c, a]; positivity) h1_r_pos.le
  have hz_fp_eq : z_fp =
      ((1 - s) * (1 + α - α * s) / (1 + α) + (1 + α - α * s) * (b / s)) /
        (1 + 2 * α - 2 * α * s) := by
    have hinc_eq : inc = s * (1 + α - α * s) / (1 + α) ^ 2 +
        (1 + α - α * s) / ((1 + α) * (1 - s)) * b := by
      dsimp [inc, c, a]
      field_simp [hs0.ne', h1α_pos.ne', h1s_pos.ne']
      ring
    dsimp [z_fp]
    rw [hinc_eq, h1_r_eq]
    field_simp [hs0.ne', h1α_pos.ne', h1s_pos.ne']
  have hK_pos : 0 < (K : ℝ) := by
    rcases Nat.eq_zero_or_pos K with rfl | hKp
    · have hpos : 0 < (3 / 10 : ℝ) * (1 + α) ^ 2 := by positivity
      rw [Nat.cast_zero, zero_mul] at hKs_gt; linarith
    · exact Nat.cast_pos.mpr hKp
  let x := (K : ℝ) * s
  have hx_pos : 0 < x := mul_pos hK_pos hs0
  have hbs_ub : b / s ≤ 1 / (2 * x) := by
    rw [div_le_div_iff₀ hs0 (by positivity)]
    dsimp [x]; nlinarith
  have hexp_band : ∀ {s₁ a₁ cN cD : ℝ},
      s ≤ s₁ → α ≤ a₁ → s₁ ≤ 1 / 8 → 0 < a₁ →
      let u_max := (1 + 2 * a₁ * (1 - s₁)) / ((1 + a₁) * (1 - s₁)) * s₁
      u_max < 1 →
      ((1 + 2 * a₁ * (1 - s₁)) / ((1 + a₁) * (1 - s₁))) / (1 - u_max) ≤ cN / cD →
      Real.exp (-(cN / cD) * x) ≤ r_rate ^ K := by
    intro s₁ a₁ cN cD hs_u ha_u hs₁8 ha1 u_max hu_lt hc_le
    have h1s1_pos : 0 < 1 - s₁ := by linarith
    have h1a1_pos : 0 < 1 + a₁ := by linarith
    have hraw_mono := r_rate_band_mono h1α_pos h1s_pos h1s1_pos h1a1_pos
      (by linarith) ha_u hs_u
    have h1_r_le_raw : 1 - r_rate ≤
        s * ((1 + 2 * a₁ * (1 - s₁)) / ((1 + a₁) * (1 - s₁))) := by
      rw [h1_r_eq]
      have heq1 : s * (1 + 2 * α - 2 * α * s) / ((1 + α) * (1 - s)) =
          s * ((1 + 2 * α - 2 * α * s) / ((1 + α) * (1 - s))) := by ring
      rw [heq1]
      exact mul_le_mul_of_nonneg_left hraw_mono hs0.le
    have hu_pos : 0 < u_max := by
      dsimp [u_max]
      have hs1_pos : 0 < s₁ := hs0.trans_le hs_u
      positivity
    let m := (1 - u_max) / u_max
    have hm_pos : 0 < m := div_pos (by linarith) hu_pos
    have hm_inv : (m + 1) / m = 1 / (1 - u_max) := by
      dsimp [m]; field_simp [hu_pos.ne', (by linarith : 1 - u_max ≠ 0)]; ring
    have hm_1 : 1 / (m + 1) = u_max := by
      dsimp [m]; field_simp [hu_pos.ne', (by linarith : 1 - u_max ≠ 0)]; ring
    have hbase : Real.exp (-(1 / (1 - u_max)) * (1 - r_rate)) ≤ r_rate := by
      have hu_le1 : 1 - r_rate ≤ u_max := by
        refine h1_r_le_raw.trans ?_
        have hrate_nn : 0 ≤ (1 + 2 * a₁ * (1 - s₁)) / ((1 + a₁) * (1 - s₁)) := by positivity
        simpa [u_max, mul_comm] using mul_le_mul_of_nonneg_right hs_u hrate_nn
      have hexp := exp_neg_one_plus_inv_le_one_sub hm_pos h1_r_pos.le (by linarith [hm_1])
      rw [hm_inv] at hexp
      linarith
    have hpow : (Real.exp (-(1 / (1 - u_max)) * (1 - r_rate))) ^ K ≤ r_rate ^ K :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hbase K
    rw [← Real.exp_nat_mul] at hpow
    have hexp_mono : Real.exp (-(cN / cD) * x) ≤
        Real.exp ((K : ℝ) * (-(1 / (1 - u_max)) * (1 - r_rate))) := by
      apply Real.exp_le_exp.mpr
      have hprod : (1 / (1 - u_max)) * (1 - r_rate) ≤ (cN / cD) * s := by
        have h1 : (1 / (1 - u_max)) * (1 - r_rate) ≤
            (1 / (1 - u_max)) * (s * ((1 + 2 * a₁ * (1 - s₁)) / ((1 + a₁) * (1 - s₁)))) :=
          mul_le_mul_of_nonneg_left h1_r_le_raw (div_nonneg zero_le_one (by linarith))
        have h2 : (1 / (1 - u_max)) *
            (s * ((1 + 2 * a₁ * (1 - s₁)) / ((1 + a₁) * (1 - s₁)))) =
            (((1 + 2 * a₁ * (1 - s₁)) / ((1 + a₁) * (1 - s₁))) / (1 - u_max)) * s := by
          ring
        have h3 : (((1 + 2 * a₁ * (1 - s₁)) / ((1 + a₁) * (1 - s₁))) / (1 - u_max)) * s ≤
            (cN / cD) * s := mul_le_mul_of_nonneg_right hc_le hs0.le
        linarith
      dsimp [x]
      nlinarith [Nat.cast_nonneg (α := ℝ) K]
    exact hexp_mono.trans hpow
  have hmain_bound : z_fp * (1 - r_rate ^ K) ≤ 1 := by
    clear_value z_fp inc r_rate c a
    have hband_solve : ∀ {s₀ s₁ a₀ a₁ : ℝ} {cN cD aN aD bN bD p0 pLast : ℕ}
        {grid ps : List ℕ},
        checkGridNat cN cD aN aD bN bD grid = true →
        grid = p0 :: ps →
        0 < cD → 0 < aD → 0 < bD →
        s₀ ≤ s → s ≤ s₁ → s₁ ≤ 1 / 8 → a₀ ≤ α → α ≤ a₁ → 0 < a₀ →
        (p0 : ℝ) / 1000 ≤ x →
        (p0 :: ps).getLast? = some pLast → 0 < pLast →
        aN * bD * 2 * pLast + 1000 * bN * aD ≤ aD * bD * 2 * pLast →
        (1 + 2 * a₁ * (1 - s₁)) / ((1 + a₁) * (1 - s₁)) * s₁ < 1 →
        ((1 + 2 * a₁ * (1 - s₁)) / ((1 + a₁) * (1 - s₁))) /
          (1 - (1 + 2 * a₁ * (1 - s₁)) / ((1 + a₁) * (1 - s₁)) * s₁) ≤
          (cN : ℝ) / (cD : ℝ) →
        (aN : ℝ) / (aD : ℝ) = (1 - s₀) / (1 + 2 * a₀ * (1 - s₁)) →
        (bN : ℝ) / (bD : ℝ) = (1 + a₀) / (1 + 2 * a₀ * (1 - s₁)) →
        z_fp * (1 - r_rate ^ K) ≤ 1 := by
      intro s₀ s₁ a₀ a₁ cN cD aN aD bN bD p0 pLast grid ps hgrid hgrid_eq hcD haD hbD
        hs₀ hs₁ hs₁8 ha₀ ha₁ ha₀_pos hx₀ hlast hpLast hcut hu_lt hc_le ha_eq hb_eq
      have h1_2a_pos : 0 < 1 + 2 * α - 2 * α * s := by nlinarith only [hα_gt, hs0, hs_eighth]
      have hρ_pos : 0 < 1 + 2 * a₀ * (1 - s₁) := by nlinarith only [ha₀_pos, hs₁8]
      have hz_ub : z_fp ≤ (aN : ℝ) / (aD : ℝ) + ((bN : ℝ) / (bD : ℝ)) / (2 * x) := by
        rw [hz_fp_eq]
        have hz1 := zfp_upper_bounds ha₀ hs₁ (by linarith only [hs₁8]) hs0
          (by linarith only [hs₁, hs₁8]) h1α_pos h1_2a_pos (div_nonneg hb0 hs0.le) ha_eq hb_eq
          rfl hρ_pos hs₀ ha₀_pos
        have hbD_nn : 0 ≤ (bN : ℝ) / (bD : ℝ) := by positivity
        have hz2 : (bN : ℝ) / (bD : ℝ) * (b / s) ≤ (bN : ℝ) / (bD : ℝ) * (1 / (2 * x)) :=
          mul_le_mul_of_nonneg_left hbs_ub hbD_nn
        have hdiv_eq : (bN : ℝ) / (bD : ℝ) * (1 / (2 * x)) =
            ((bN : ℝ) / (bD : ℝ)) / (2 * x) := by ring
        linarith only [hz1, hz2, hdiv_eq]
      have hexp := hexp_band hs₁ ha₁ hs₁8 (ha₀_pos.trans_le (ha₀.trans ha₁)) hu_lt hc_le
      exact checkGridNat_dispatch_of_eq hcD haD hbD hgrid hgrid_eq hx₀ hlast hpLast hcut
        hz_fp_nonneg hrK_nonneg hrK_le1 hexp hz_ub
    have hsolve_s_band : ∀ {s₀ s₁ : ℝ}, s₀ ≤ s → s ≤ s₁ → s₁ ≤ 1 / 8 →
        (s₀ = 0 ∧ s₁ = 1 / 16) ∨ (s₀ = 1 / 16 ∧ s₁ = 1 / 8) →
        z_fp * (1 - r_rate ^ K) ≤ 1 := by
      intro s₀ s₁ hs₀ hs₁ hs₁8 hsb
      rcases hsb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases hα_third : 1 / 3 ≤ α
        · have hx0 : (533 : ℝ) / 1000 ≤ x := by
            have h1 : (4 / 3 : ℝ) ^ 2 ≤ (1 + α) ^ 2 :=
              pow_le_pow_left₀ (by norm_num) (by linarith) 2
            dsimp [x]; linarith
          exact hband_solve (cN := 17) (cD := 10) (aN := 8) (aD := 13) (bN := 32) (bD := 39)
            (p0 := 533) (ps := [740, 1110]) (pLast := 1110)
            checkGrid04 (by decide) (by norm_num) (by norm_num) (by norm_num)
            hs₀ hs₁ hs₁8 hα_third hα1 (by norm_num) hx0 rfl (by norm_num) (by decide)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · push Not at hα_third
          by_cases hα_fifth : 1 / 5 ≤ α
          · have hx0 : (432 : ℝ) / 1000 ≤ x := by
              have h1 : (6 / 5 : ℝ) ^ 2 ≤ (1 + α) ^ 2 :=
                pow_le_pow_left₀ (by norm_num) (by linarith) 2
              dsimp [x]; linarith
            exact hband_solve (cN := 71) (cD := 50) (aN := 8) (aD := 11) (bN := 48) (bD := 55)
              (p0 := 432) (ps := [590, 790, 1050, 1440, 1850]) (pLast := 1850)
              checkGrid03 (by decide) (by norm_num) (by norm_num) (by norm_num)
              hs₀ hs₁ hs₁8 hα_fifth hα_third.le (by norm_num) hx0 rfl (by norm_num) (by decide)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · push Not at hα_fifth
            by_cases hα_seventh : 1 / 7 ≤ α
            · have hx0 : (391 : ℝ) / 1000 ≤ x := by
                have h1 : (8 / 7 : ℝ) ^ 2 ≤ (1 + α) ^ 2 :=
                  pow_le_pow_left₀ (by norm_num) (by linarith) 2
                dsimp [x]; linarith
              exact hband_solve (cN := 133) (cD := 100) (aN := 56) (aD := 71) (bN := 64) (bD := 71)
                (p0 := 391) (ps := [540, 710, 900, 1110, 1340, 1620, 2030, 2390]) (pLast := 2390)
                checkGrid02 (by decide) (by norm_num) (by norm_num) (by norm_num)
                hs₀ hs₁ hs₁8 hα_seventh hα_fifth.le (by norm_num) hx0 rfl (by norm_num) (by decide)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · push Not at hα_seventh
              by_cases hα_eighth : 1 / 8 ≤ α
              · have hx0 : (379 : ℝ) / 1000 ≤ x := by
                  have h1 : (9 / 8 : ℝ) ^ 2 ≤ (1 + α) ^ 2 :=
                    pow_le_pow_left₀ (by norm_num) (by linarith) 2
                  dsimp [x]; linarith
                exact hband_solve (cN := 32) (cD := 25) (aN := 64) (aD := 79) (bN := 72) (bD := 79)
                  (p0 := 379) (ps := [530, 700, 890, 1090, 1290, 1510, 1760, 2090, 2650])
                  (pLast := 2650)
                  checkGrid01 (by decide) (by norm_num) (by norm_num) (by norm_num)
                  hs₀ hs₁ hs₁8 hα_eighth hα_seventh.le (by norm_num) hx0 rfl (by norm_num)
                  (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              · push Not at hα_eighth
                have hx0 : (363 : ℝ) / 1000 ≤ x := by
                  have h1 : (11 / 10 : ℝ) ^ 2 ≤ (1 + α) ^ 2 :=
                    pow_le_pow_left₀ (by norm_num) (by linarith) 2
                  dsimp [x]; linarith
                exact hband_solve (cN := 127) (cD := 100) (aN := 16) (aD := 19)
                  (bN := 88) (bD := 95) (p0 := 363)
                  (ps := [500, 650, 800, 940, 1070, 1190, 1290, 1380, 1460, 1530, 1600, 1660,
                    1720, 1770, 1820, 1870, 1920, 1970, 2030, 2090, 2160, 2250, 2370, 2540,
                    2850, 3190])
                  (pLast := 3190)
                  checkGrid00 (by decide) (by norm_num) (by norm_num) (by norm_num)
                  hs₀ hs₁ hs₁8 hα_gt.le hα_eighth.le (by norm_num) hx0 rfl (by norm_num)
                  (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · by_cases hα_third : 1 / 3 ≤ α
        · have hx0 : (533 : ℝ) / 1000 ≤ x := by
            have h1 : (4 / 3 : ℝ) ^ 2 ≤ (1 + α) ^ 2 :=
              pow_le_pow_left₀ (by norm_num) (by linarith) 2
            dsimp [x]; linarith
          exact hband_solve (cN := 49) (cD := 25) (aN := 45) (aD := 76) (bN := 16) (bD := 19)
            (p0 := 533) (ps := [640, 810, 1150]) (pLast := 1150)
            checkGrid14 (by decide) (by norm_num) (by norm_num) (by norm_num)
            hs₀ hs₁ hs₁8 hα_third hα1 (by norm_num) hx0 rfl (by norm_num) (by decide)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · push Not at hα_third
          by_cases hα_fifth : 1 / 5 ≤ α
          · have hx0 : (432 : ℝ) / 1000 ≤ x := by
              have h1 : (6 / 5 : ℝ) ^ 2 ≤ (1 + α) ^ 2 :=
                pow_le_pow_left₀ (by norm_num) (by linarith) 2
              dsimp [x]; linarith
            exact hband_solve (cN := 41) (cD := 25) (aN := 25) (aD := 36) (bN := 8) (bD := 9)
              (p0 := 432) (ps := [520, 620, 740, 890, 1090, 1420, 1710]) (pLast := 1710)
              checkGrid13 (by decide) (by norm_num) (by norm_num) (by norm_num)
              hs₀ hs₁ hs₁8 hα_fifth hα_third.le (by norm_num) hx0 rfl (by norm_num) (by decide)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · push Not at hα_fifth
            by_cases hα_seventh : 1 / 7 ≤ α
            · have hx0 : (391 : ℝ) / 1000 ≤ x := by
                have h1 : (8 / 7 : ℝ) ^ 2 ≤ (1 + α) ^ 2 :=
                  pow_le_pow_left₀ (by norm_num) (by linarith) 2
                dsimp [x]; linarith
              exact hband_solve (cN := 77) (cD := 50) (aN := 3) (aD := 4) (bN := 32) (bD := 35)
                (p0 := 391) (ps := [470, 560, 650, 740, 840, 950, 1070, 1210, 1390, 1660, 2080])
                (pLast := 2080)
                checkGrid12 (by decide) (by norm_num) (by norm_num) (by norm_num)
                hs₀ hs₁ hs₁8 hα_seventh hα_fifth.le (by norm_num) hx0 rfl (by norm_num) (by decide)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · push Not at hα_seventh
              by_cases hα_eighth : 1 / 8 ≤ α
              · have hx0 : (379 : ℝ) / 1000 ≤ x := by
                  have h1 : (9 / 8 : ℝ) ^ 2 ≤ (1 + α) ^ 2 :=
                    pow_le_pow_left₀ (by norm_num) (by linarith) 2
                  dsimp [x]; linarith
                exact hband_solve (cN := 149) (cD := 100) (aN := 10) (aD := 13)
                  (bN := 12) (bD := 13) (p0 := 379)
                  (ps := [460, 550, 640, 730, 830, 930, 1030, 1140, 1260, 1400, 1580, 1870, 2250])
                  (pLast := 2250)
                  checkGrid11 (by decide) (by norm_num) (by norm_num) (by norm_num)
                  hs₀ hs₁ hs₁8 hα_eighth hα_seventh.le (by norm_num) hx0 rfl (by norm_num)
                  (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              · push Not at hα_eighth
                have hx0 : (363 : ℝ) / 1000 ≤ x := by
                  have h1 : (11 / 10 : ℝ) ^ 2 ≤ (1 + α) ^ 2 :=
                    pow_le_pow_left₀ (by norm_num) (by linarith) 2
                  dsimp [x]; linarith
                exact hband_solve (cN := 147) (cD := 100) (aN := 75) (aD := 94)
                  (bN := 44) (bD := 47) (p0 := 363)
                  (ps := [440, 520, 600, 670, 740, 800, 860, 910, 960, 1010, 1050, 1090, 1130,
                    1160, 1190, 1220, 1250, 1280, 1310, 1340, 1370, 1400, 1430, 1460, 1500, 1540,
                    1590, 1640, 1710, 1800, 1930, 2150, 2570])
                  (pLast := 2570)
                  checkGrid10 (by decide) (by norm_num) (by norm_num) (by norm_num)
                  hs₀ hs₁ hs₁8 hα_gt.le hα_eighth.le (by norm_num) hx0 rfl (by norm_num)
                  (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases hs_16 : s ≤ 1 / 16
    · exact hsolve_s_band hs0.le hs_16 (by norm_num) (Or.inl ⟨rfl, rfl⟩)
    · push Not at hs_16
      exact hsolve_s_band hs_16.le hs_eighth le_rfl (Or.inr ⟨rfl, rfl⟩)
  exact hmain_bound

private lemma scalar_recurrence_finite_dispatch {K : ℕ} {α s b : ℝ}
    (hα1 : α ≤ 1) (hα_gt : 1 / 10 < α) (hs0 : 0 < s) (hs1 : s ≤ 1 / 4) (hs_gt : 1 / 8 < s)
    (hb0 : 0 ≤ b) (hbK : 2 * (K : ℝ) * b ≤ 1)
    (hb_gt_lin : (2 * α / (1 + α)) * s < b)
    (hKs_gt : (3 / 10 : ℝ) * (1 + α) ^ 2 < (K : ℝ) * s)
    (hK_ge2 : 2 ≤ K) (hK_lt15 : K < 15) :
    let a := s / (1 + α)
    let c := a / (1 - s)
    let r_rate := (1 + c) * (1 - 2 * s)
    let inc := (1 + 1 / c) * a ^ 2 + (1 + c) * b
    let z_fp := inc / (1 - r_rate)
    z_fp * (1 - r_rate ^ K) ≤ 1 := by
  intro a c r_rate inc z_fp
  have h1α_pos : 0 < 1 + α := by linarith
  have h1s_pos : 0 < 1 - s := by linarith
  have h12s_pos : 0 < 1 - 2 * s := by linarith
  have hr_rate_pos : 0 < r_rate := mul_pos (by dsimp [c, a]; positivity) h12s_pos
  obtain ⟨h1_r_eq, h1_r_pos⟩ :=
    one_sub_r_rate_props h1α_pos h1s_pos hs0 hs1 (by linarith)
  have hz_fp_nonneg : 0 ≤ z_fp := div_nonneg (by dsimp [inc, c, a]; positivity) h1_r_pos.le
  have hz_fp_eq : z_fp =
      ((1 - s) * (1 + α - α * s) / (1 + α) + (1 + α - α * s) * (b / s)) /
        (1 + 2 * α - 2 * α * s) := by
    have hinc_eq : inc = s * (1 + α - α * s) / (1 + α) ^ 2 +
        (1 + α - α * s) / ((1 + α) * (1 - s)) * b := by
      dsimp [inc, c, a]
      field_simp [hs0.ne', h1α_pos.ne', h1s_pos.ne']
      ring
    dsimp [z_fp]
    rw [hinc_eq, h1_r_eq]
    field_simp [hs0.ne', h1α_pos.ne', h1s_pos.ne']
  have hK_pos : 0 < (K : ℝ) := by positivity
  let x := (K : ℝ) * s
  have hx_pos : 0 < x := mul_pos hK_pos hs0
  have hbs_ub : b / s ≤ 1 / (2 * x) := by
    rw [div_le_div_iff₀ hs0 (by positivity)]
    dsimp [x]; nlinarith
  have hx_lt_sharp : x < (1 + α) / (4 * α) := by
    have hmul1 : (2 * α / (1 + α)) * s < 1 / (2 * (K : ℝ)) := by
      have hb_le : b ≤ 1 / (2 * (K : ℝ)) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      linarith
    have hmul2 : (2 * α / (1 + α)) * (2 * x) < 1 := by
      have h1 : (2 * α / (1 + α)) * (2 * (K : ℝ) * s) =
          2 * (K : ℝ) * ((2 * α / (1 + α)) * s) := by ring
      have h2 : 2 * (K : ℝ) * ((2 * α / (1 + α)) * s) <
          2 * (K : ℝ) * (1 / (2 * (K : ℝ))) :=
        mul_lt_mul_of_pos_left hmul1 (by positivity)
      have h3 : 2 * (K : ℝ) * (1 / (2 * (K : ℝ))) = 1 := by
        field_simp [hK_pos.ne']
      dsimp [x]; linarith
    rw [lt_div_iff₀ (by positivity)]
    have hpos_den : 0 < 1 + α := h1α_pos
    rw [← mul_lt_mul_iff_of_pos_right hpos_den]
    have hlhs : x * (4 * α) * (1 + α) = (1 + α) ^ 2 * ((2 * α / (1 + α)) * (2 * x)) := by
      field_simp [hpos_den.ne']; ring
    have hrhs : (1 + α) * (1 + α) = (1 + α) ^ 2 := by ring
    rw [hlhs, hrhs]
    have hsq_pos : 0 < (1 + α) ^ 2 := sq_pos_of_pos hpos_den
    nlinarith
  have hfinite_box : ∀ i < 6,
      ((6 + i : ℕ) : ℝ) / 48 ≤ s → s ≤ ((7 + i : ℕ) : ℝ) / 48 →
      ∀ (aLN aLD aHN aHD : ℕ),
      (aLN, aLD, aHN, aHD) ∈ finiteAlphaList →
      (aLN : ℝ) / (aLD : ℝ) ≤ α → α ≤ (aHN : ℝ) / (aHD : ℝ) →
      z_fp * (1 - r_rate ^ K) ≤ 1 := by
    intro i hi hs₀ hs₁ aLN aLD aHN aHD hmem haL haH
    have hi_mem : i ∈ List.range 6 := List.mem_range.mpr hi
    have hd_mem : K - 2 ∈ List.range 13 := List.mem_range.mpr (by omega)
    have hchk1 := List.all_eq_true.mp checkAllFinite_true i hi_mem
    have hchk2 := List.all_eq_true.mp hchk1 (K - 2) hd_mem
    have hchk3 := List.all_eq_true.mp hchk2 (aLN, aLD, aHN, aHD) hmem
    have hK_eq : K - 2 + 2 = K := by omega
    rw [hK_eq] at hchk3
    have hmem_cases : (aLN, aLD, aHN, aHD) = (1, 10, 1, 7) ∨
        (aLN, aLD, aHN, aHD) = (1, 7, 1, 4) ∨
        (aLN, aLD, aHN, aHD) = (1, 4, 1, 2) ∨
        (aLN, aLD, aHN, aHD) = (1, 2, 1, 1) := by
      simpa [finiteAlphaList_def] using hmem
    have haLD_pos : 0 < aLD := by
      rcases hmem_cases with h | h | h | h <;> cases h <;> norm_num
    have haLN_pos : 0 < aLN := by
      rcases hmem_cases with h | h | h | h <;> cases h <;> norm_num
    have haHD_pos : 0 < aHD := by
      rcases hmem_cases with h | h | h | h <;> cases h <;> norm_num
    have haL_pos : (0 : ℝ) < (aLN : ℝ) / (aLD : ℝ) := by positivity
    dsimp only at hchk3
    rw [checkFiniteTriple_def] at hchk3
    rcases Bool.or_eq_true_iff.mp hchk3 with hcut12 | hmain
    · rcases Bool.or_eq_true_iff.mp hcut12 with hcut1 | hcut2
      · exfalso
        have hnat : K * (7 + i) * 10 * aLD * aLD ≤
            48 * 3 * (aLD + aLN) * (aLD + aLN) := decide_eq_true_eq.mp hcut1
        have hcast : (K : ℝ) * ((7 + i : ℕ) : ℝ) * 10 * (aLD : ℝ) ^ 2 ≤
            48 * 3 * ((aLD : ℝ) + (aLN : ℝ)) ^ 2 := by
          have h0 : ((K * (7 + i) * 10 * aLD * aLD : ℕ) : ℝ) ≤
              ((48 * 3 * (aLD + aLN) * (aLD + aLN) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          simp only [Nat.cast_mul, Nat.cast_ofNat] at h0
          rw [Nat.cast_add aLD aLN] at h0
          linarith only [h0, show (aLD : ℝ) ^ 2 = (aLD : ℝ) * (aLD : ℝ) by ring,
            show ((aLD : ℝ) + (aLN : ℝ)) ^ 2 =
              ((aLD : ℝ) + (aLN : ℝ)) * ((aLD : ℝ) + (aLN : ℝ)) by ring]
        have hdiv1 : (K : ℝ) * (((7 + i : ℕ) : ℝ) / 48) ≤
            (3 / 10 : ℝ) * (1 + (aLN : ℝ) / (aLD : ℝ)) ^ 2 := by
          have haLD_r : (0 : ℝ) < (aLD : ℝ) := Nat.cast_pos.mpr haLD_pos
          have hpos_rhs : (0 : ℝ) < 48 * 10 * (aLD : ℝ) ^ 2 := by positivity
          rw [← mul_le_mul_iff_of_pos_right hpos_rhs]
          have hl : (K : ℝ) * (((7 + i : ℕ) : ℝ) / 48) * (48 * 10 * (aLD : ℝ) ^ 2) =
              (K : ℝ) * ((7 + i : ℕ) : ℝ) * 10 * (aLD : ℝ) ^ 2 := by ring
          have hr : (3 / 10 : ℝ) * (1 + (aLN : ℝ) / (aLD : ℝ)) ^ 2 *
                (48 * 10 * (aLD : ℝ) ^ 2) =
              48 * 3 * ((aLD : ℝ) + (aLN : ℝ)) ^ 2 := by
            field_simp [haLD_r.ne']
          linarith
        have hxs : x ≤ (K : ℝ) * (((7 + i : ℕ) : ℝ) / 48) :=
          mul_le_mul_of_nonneg_left hs₁ hK_pos.le
        have hxa : (3 / 10 : ℝ) * (1 + (aLN : ℝ) / (aLD : ℝ)) ^ 2 ≤
            (3 / 10 : ℝ) * (1 + α) ^ 2 := by nlinarith only [haL, haL_pos, hα_gt]
        linarith only [hxs, hdiv1, hxa, hKs_gt]
      · exfalso
        have hnat : 12 * (aLD + aLN) ≤ K * (6 + i) * aLN := decide_eq_true_eq.mp hcut2
        have hcast : 12 * ((aLD : ℝ) + (aLN : ℝ)) ≤
            (K : ℝ) * ((6 + i : ℕ) : ℝ) * (aLN : ℝ) := by
          exact_mod_cast hnat
        have hdiv1 : (1 + (aLN : ℝ) / (aLD : ℝ)) / (4 * ((aLN : ℝ) / (aLD : ℝ))) ≤
            (K : ℝ) * (((6 + i : ℕ) : ℝ) / 48) := by
          have haLD_r : (0 : ℝ) < (aLD : ℝ) := Nat.cast_pos.mpr haLD_pos
          have haLN_r : (0 : ℝ) < (aLN : ℝ) := Nat.cast_pos.mpr haLN_pos
          rw [← mul_le_mul_iff_of_pos_right (by positivity : (0 : ℝ) < 48 * (aLN : ℝ))]
          have hl : (1 + (aLN : ℝ) / (aLD : ℝ)) / (4 * ((aLN : ℝ) / (aLD : ℝ))) *
                (48 * (aLN : ℝ)) = 12 * ((aLD : ℝ) + (aLN : ℝ)) := by
            field_simp [haLD_r.ne', haLN_r.ne']; ring
          have hr : (K : ℝ) * (((6 + i : ℕ) : ℝ) / 48) * (48 * (aLN : ℝ)) =
              (K : ℝ) * ((6 + i : ℕ) : ℝ) * (aLN : ℝ) := by ring
          linarith only [hcast, hl, hr]
        have hxs : (K : ℝ) * (((6 + i : ℕ) : ℝ) / 48) ≤ x :=
          mul_le_mul_of_nonneg_left hs₀ hK_pos.le
        have hxa : (1 + α) / (4 * α) ≤
            (1 + (aLN : ℝ) / (aLD : ℝ)) / (4 * ((aLN : ℝ) / (aLD : ℝ))) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [haL, haL_pos, hα_gt]
        linarith only [hxs, hdiv1, hxa, hx_lt_sharp]
    · have hineq :
          ((42 - i) * aLD * 2 *
              max (48 * 3 * (aLD + aLN) * (aLD + aLN)) (K * (6 + i) * 10 * aLD * aLD) +
            48 * (aLD + aLN) * (480 * aLD * aLD)) *
            ((48 * (aHD + aHN) * (41 - i)) ^ K -
              (48 * (aHD + aHN) * (41 - i) -
                (7 + i) * (48 * aHD + 2 * aHN * (41 - i))) ^ K) ≤
            (48 * aLD + 2 * aLN * (41 - i)) * 2 *
              max (48 * 3 * (aLD + aLN) * (aLD + aLN)) (K * (6 + i) * 10 * aLD * aLD) *
              (48 * (aHD + aHN) * (41 - i)) ^ K := decide_eq_true_eq.mp hmain
      let rD : ℕ := 48 * (aHD + aHN) * (41 - i)
      let rN : ℕ := rD - (7 + i) * (48 * aHD + 2 * aHN * (41 - i))
      let rhoD : ℕ := 48 * aLD + 2 * aLN * (41 - i)
      let aN : ℕ := (42 - i) * aLD
      let bN : ℕ := 48 * (aLD + aLN)
      let xLD : ℕ := 480 * aLD * aLD
      let xLN : ℕ :=
        max (48 * 3 * (aLD + aLN) * (aLD + aLN)) (K * (6 + i) * 10 * aLD * aLD)
      have hrN_le_rD : (7 + i) * (48 * aHD + 2 * aHN * (41 - i)) ≤ rD := by
        dsimp [rD]
        rcases hmem_cases with h | h | h | h <;> cases h <;>
          (rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
            rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      have hrN_pow_le : rN ^ K ≤ rD ^ K :=
        Nat.pow_le_pow_left (Nat.sub_le _ _) K
      have h41_pos : 0 < 41 - i := by omega
      have hrD_pos : (0 : ℝ) < (rD : ℝ) := by dsimp [rD]; positivity
      have hrhoD_pos : (0 : ℝ) < (rhoD : ℝ) := by dsimp [rhoD]; positivity
      have hxLD_pos : (0 : ℝ) < (xLD : ℝ) := by dsimp [xLD]; positivity
      have hxLN_pos : (0 : ℝ) < (xLN : ℝ) := by
        have : 0 < 48 * 3 * (aLD + aLN) * (aLD + aLN) := by positivity
        have h1 : 0 < xLN := lt_of_lt_of_le this (le_max_left _ _)
        exact Nat.cast_pos.mpr h1
      have hs_hi_lt1 : ((7 + i : ℕ) : ℝ) / 48 < 1 := by
        have h1 : (i : ℝ) ≤ 5 := by exact_mod_cast Nat.lt_succ_iff.mp hi
        push_cast; linarith only [h1]
      have hr_bnd : (rN : ℝ) / (rD : ℝ) ≤ r_rate := by
        have h1_rN : 1 - (rN : ℝ) / (rD : ℝ) =
            (((7 + i : ℕ) : ℝ) / 48) *
              ((1 + 2 * ((aHN : ℝ) / (aHD : ℝ)) * (((41 - i : ℕ) : ℝ) / 48)) /
                ((1 + (aHN : ℝ) / (aHD : ℝ)) * (((41 - i : ℕ) : ℝ) / 48))) := by
          have hsub : ((rN : ℕ) : ℝ) =
              (rD : ℝ) - ((7 + i : ℕ) : ℝ) * (48 * (aHD : ℝ) +
                2 * (aHN : ℝ) * ((41 - i : ℕ) : ℝ)) := by
            dsimp [rN]
            rw [Nat.cast_sub hrN_le_rD]
            push_cast; ring
          have haHD_r : (0 : ℝ) < (aHD : ℝ) := Nat.cast_pos.mpr haHD_pos
          have h41_r : (0 : ℝ) < ((41 - i : ℕ) : ℝ) := Nat.cast_pos.mpr h41_pos
          rw [hsub]
          dsimp [rD]
          push_cast
          field_simp [haHD_r.ne', h41_r.ne']
          ring
        have h41_eq : (((41 - i : ℕ) : ℝ) / 48) = 1 - ((7 + i : ℕ) : ℝ) / 48 := by
          have hi_le : 7 + i ≤ 48 := by omega
          have h1 : ((41 - i : ℕ) : ℝ) = 48 - ((7 + i : ℕ) : ℝ) := by
            have : 41 - i = 48 - (7 + i) := by omega
            rw [this, Nat.cast_sub hi_le]; push_cast; ring
          rw [h1]; ring
        have h1s_hi : 0 < 1 - ((7 + i : ℕ) : ℝ) / 48 := sub_pos.mpr hs_hi_lt1
        have h1aH : 0 < 1 + (aHN : ℝ) / (aHD : ℝ) := by positivity
        have hraw_le := r_rate_band_mono h1α_pos h1s_pos h1s_hi h1aH
          (by linarith only [hs1]) haH hs₁
        have hnum_nn : 0 ≤ 1 + 2 * α - 2 * α * s := by nlinarith only [hα_gt, hs0, hs1]
        have hraw_nn : 0 ≤ (1 + 2 * α - 2 * α * s) / ((1 + α) * (1 - s)) :=
          div_nonneg hnum_nn (mul_nonneg h1α_pos.le h1s_pos.le)
        have h1_r_le : 1 - r_rate ≤ 1 - (rN : ℝ) / (rD : ℝ) := by
          rw [h1_r_eq, h1_rN, h41_eq]
          have heq1 : s * (1 + 2 * α - 2 * α * s) / ((1 + α) * (1 - s)) =
              s * ((1 + 2 * α - 2 * α * s) / ((1 + α) * (1 - s))) := by ring
          rw [heq1]
          exact mul_le_mul hs₁ hraw_le hraw_nn (by positivity)
        linarith only [h1_r_le]
      have hr_pow : ((rN : ℝ) / (rD : ℝ)) ^ K ≤ r_rate ^ K :=
        pow_le_pow_left₀ (by positivity) hr_bnd K
      have hxL_le_x : (xLN : ℝ) / (xLD : ℝ) ≤ x := by
        have haLD_r : (0 : ℝ) < (aLD : ℝ) := Nat.cast_pos.mpr haLD_pos
        rw [div_le_iff₀ hxLD_pos]
        have hcast_max :
            (xLN : ℝ) =
              max (48 * 3 * ((aLD : ℝ) + (aLN : ℝ)) ^ 2)
                ((K : ℝ) * ((6 + i : ℕ) : ℝ) * 10 * (aLD : ℝ) ^ 2) := by
          dsimp [xLN]
          rw [Nat.cast_max]
          simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
          ring_nf
        have hcast_xLD : (xLD : ℝ) = 480 * (aLD : ℝ) ^ 2 := by
          dsimp [xLD]
          simp only [Nat.cast_mul, Nat.cast_ofNat]
          ring
        rw [hcast_max, hcast_xLD]
        refine max_le ?_ ?_
        · have hx_aL : (3 / 10 : ℝ) * (1 + (aLN : ℝ) / (aLD : ℝ)) ^ 2 ≤ x := by
            have h : (3 / 10 : ℝ) * (1 + (aLN : ℝ) / (aLD : ℝ)) ^ 2 ≤
                (3 / 10 : ℝ) * (1 + α) ^ 2 := by nlinarith only [haL, haL_pos, hα_gt]
            dsimp [x]; linarith only [h, hKs_gt]
          have hpos_rhs : (0 : ℝ) < 480 * (aLD : ℝ) ^ 2 := by positivity
          rw [← mul_le_mul_iff_of_pos_right hpos_rhs] at hx_aL
          have hl : (3 / 10 : ℝ) * (1 + (aLN : ℝ) / (aLD : ℝ)) ^ 2 *
                (480 * (aLD : ℝ) ^ 2) =
              48 * 3 * ((aLD : ℝ) + (aLN : ℝ)) ^ 2 := by
            field_simp [haLD_r.ne']; ring
          linarith only [hx_aL, hl]
        · have hxs : (K : ℝ) * (((6 + i : ℕ) : ℝ) / 48) ≤ x :=
            mul_le_mul_of_nonneg_left hs₀ hK_pos.le
          have hpos_rhs : (0 : ℝ) < 480 * (aLD : ℝ) ^ 2 := by positivity
          rw [← mul_le_mul_iff_of_pos_right hpos_rhs] at hxs
          have hl : (K : ℝ) * (((6 + i : ℕ) : ℝ) / 48) * (480 * (aLD : ℝ) ^ 2) =
              (K : ℝ) * ((6 + i : ℕ) : ℝ) * 10 * (aLD : ℝ) ^ 2 := by ring
          linarith only [hxs, hl]
      have h42 : ((42 - i : ℕ) : ℝ) = 48 - ((6 + i : ℕ) : ℝ) := by
        have hi42 : 6 + i ≤ 48 := by omega
        have : 42 - i = 48 - (6 + i) := by omega
        rw [this, Nat.cast_sub hi42]; norm_num
      have h41 : ((41 - i : ℕ) : ℝ) = 48 - ((7 + i : ℕ) : ℝ) := by
        have hi41 : 7 + i ≤ 48 := by omega
        have : 41 - i = 48 - (7 + i) := by omega
        rw [this, Nat.cast_sub hi41]; norm_num
      have haD_eq : ((aN : ℝ) * 48) / ((rhoD : ℝ) * 48) =
          (1 - ((6 + i : ℕ) : ℝ) / 48) /
            (1 + 2 * ((aLN : ℝ) / (aLD : ℝ)) * (1 - ((7 + i : ℕ) : ℝ) / 48)) := by
        have haLD_r : (0 : ℝ) < (aLD : ℝ) := Nat.cast_pos.mpr haLD_pos
        dsimp [aN, rhoD]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
        rw [h42, h41]
        simp only [Nat.cast_add, Nat.cast_ofNat]
        field_simp [haLD_r.ne']
      have hbD_eq : ((bN : ℝ)) / (rhoD : ℝ) =
          (1 + (aLN : ℝ) / (aLD : ℝ)) /
            (1 + 2 * ((aLN : ℝ) / (aLD : ℝ)) * (1 - ((7 + i : ℕ) : ℝ) / 48)) := by
        have haLD_r : (0 : ℝ) < (aLD : ℝ) := Nat.cast_pos.mpr haLD_pos
        dsimp [bN, rhoD]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
        rw [h41]
        simp only [Nat.cast_add, Nat.cast_ofNat]
        field_simp [haLD_r.ne']
      have haD_eq' : (aN : ℝ) / (rhoD : ℝ) =
          (1 - ((6 + i : ℕ) : ℝ) / 48) /
            (1 + 2 * ((aLN : ℝ) / (aLD : ℝ)) * (1 - ((7 + i : ℕ) : ℝ) / 48)) := by
        calc (aN : ℝ) / (rhoD : ℝ) = ((aN : ℝ) * 48) / ((rhoD : ℝ) * 48) := by ring
          _ = _ := haD_eq
      have h1_2a_pos : 0 < 1 + 2 * α - 2 * α * s := by nlinarith only [hα_gt, hs0, hs1]
      have hρ_pos : 0 < 1 + 2 * ((aLN : ℝ) / (aLD : ℝ)) *
          (1 - ((7 + i : ℕ) : ℝ) / 48) := by
        have h1 : ((7 + i : ℕ) : ℝ) ≤ 12 := by exact_mod_cast (by omega : 7 + i ≤ 12)
        have h2 : 0 ≤ 1 - ((7 + i : ℕ) : ℝ) / 48 := by linarith only [h1]
        have h3 : 0 ≤ 2 * ((aLN : ℝ) / (aLD : ℝ)) * (1 - ((7 + i : ℕ) : ℝ) / 48) :=
          mul_nonneg (by positivity) h2
        linarith only [h3]
      have hz_ub : z_fp ≤ (aN : ℝ) / (rhoD : ℝ) +
          ((bN : ℝ) / (rhoD : ℝ)) / (2 * ((xLN : ℝ) / (xLD : ℝ))) := by
        rw [hz_fp_eq]
        have hz1 := zfp_upper_bounds haL hs₁ hs_hi_lt1.le hs0 (by linarith only [hs1]) h1α_pos
          h1_2a_pos (div_nonneg hb0 hs0.le) haD_eq' hbD_eq rfl hρ_pos hs₀ haL_pos
        have hbs_le_xL : b / s ≤ 1 / (2 * ((xLN : ℝ) / (xLD : ℝ))) :=
          hbs_ub.trans (one_div_le_one_div_of_le (by positivity) (by linarith only [hxL_le_x]))
        have hz2 : (bN : ℝ) / (rhoD : ℝ) * (b / s) ≤
            (bN : ℝ) / (rhoD : ℝ) * (1 / (2 * ((xLN : ℝ) / (xLD : ℝ)))) :=
          mul_le_mul_of_nonneg_left hbs_le_xL (by positivity)
        have hdiv_eq : (bN : ℝ) / (rhoD : ℝ) * (1 / (2 * ((xLN : ℝ) / (xLD : ℝ)))) =
            ((bN : ℝ) / (rhoD : ℝ)) / (2 * ((xLN : ℝ) / (xLD : ℝ))) := by ring
        linarith only [hz1, hz2, hdiv_eq]
      have hineq_r :
          ((aN : ℝ) * 2 * (xLN : ℝ) + (bN : ℝ) * (xLD : ℝ)) *
              ((rD : ℝ) ^ K - (rN : ℝ) ^ K) ≤
            (rhoD : ℝ) * 2 * (xLN : ℝ) * (rD : ℝ) ^ K := by
        have hsub_nat : ((rD ^ K - rN ^ K : ℕ) : ℝ) = (rD : ℝ) ^ K - (rN : ℝ) ^ K := by
          rw [Nat.cast_sub hrN_pow_le]; push_cast; ring
        have hcast :
            (((aN * 2 * xLN + bN * xLD) * (rD ^ K - rN ^ K) : ℕ) : ℝ) ≤
              ((rhoD * 2 * xLN * rD ^ K : ℕ) : ℝ) := by
          exact_mod_cast hineq
        push_cast at hcast
        rwa [hsub_nat] at hcast
      have hbox_le1 :
          ((aN : ℝ) / (rhoD : ℝ) +
              ((bN : ℝ) / (rhoD : ℝ)) / (2 * ((xLN : ℝ) / (xLD : ℝ)))) *
            (1 - ((rN : ℝ) / (rD : ℝ)) ^ K) ≤ 1 := by
        have hden_pos : 0 < (rhoD : ℝ) * 2 * (xLN : ℝ) * (rD : ℝ) ^ K := by positivity
        have hid :
            ((aN : ℝ) / (rhoD : ℝ) +
                ((bN : ℝ) / (rhoD : ℝ)) / (2 * ((xLN : ℝ) / (xLD : ℝ)))) *
              (1 - ((rN : ℝ) / (rD : ℝ)) ^ K) =
              ((aN : ℝ) * 2 * (xLN : ℝ) + (bN : ℝ) * (xLD : ℝ)) *
                ((rD : ℝ) ^ K - (rN : ℝ) ^ K) /
                ((rhoD : ℝ) * 2 * (xLN : ℝ) * (rD : ℝ) ^ K) := by
          rw [div_pow]
          field_simp [hrhoD_pos.ne', hxLN_pos.ne', hxLD_pos.ne',
            (pow_pos hrD_pos K).ne']
        rw [hid, div_le_one hden_pos]
        exact hineq_r
      have hr_rate_le1 : r_rate ≤ 1 := by linarith only [h1_r_pos]
      have hrK_le1 : r_rate ^ K ≤ 1 := pow_le_one₀ hr_rate_pos.le hr_rate_le1
      have hr_pow_le1 : ((rN : ℝ) / (rD : ℝ)) ^ K ≤ 1 :=
        pow_le_one₀ (div_nonneg (Nat.cast_nonneg _) hrD_pos.le) (hr_bnd.trans hr_rate_le1)
      have hbox_nn :
          0 ≤ (aN : ℝ) / (rhoD : ℝ) +
            ((bN : ℝ) / (rhoD : ℝ)) / (2 * ((xLN : ℝ) / (xLD : ℝ))) := by
        positivity
      have hprod_le :
          z_fp * (1 - r_rate ^ K) ≤
            ((aN : ℝ) / (rhoD : ℝ) +
                ((bN : ℝ) / (rhoD : ℝ)) / (2 * ((xLN : ℝ) / (xLD : ℝ)))) *
              (1 - ((rN : ℝ) / (rD : ℝ)) ^ K) :=
        mul_le_mul hz_ub (by linarith only [hr_pow]) (by linarith only [hrK_le1]) hbox_nn
      exact hprod_le.trans hbox_le1
  have hfinite_s_band : ∀ i < 6,
      ((6 + i : ℕ) : ℝ) / 48 ≤ s → s ≤ ((7 + i : ℕ) : ℝ) / 48 →
      z_fp * (1 - r_rate ^ K) ≤ 1 := by
    intro i hi hs₀ hs₁
    by_cases hα_half : 1 / 2 ≤ α
    · exact hfinite_box i hi hs₀ hs₁ 1 2 1 1 (by simp [finiteAlphaList_def])
        (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hα_half)
        (by simpa only [Nat.cast_one, div_one] using hα1)
    · push Not at hα_half
      by_cases hα_fourth : 1 / 4 ≤ α
      · exact hfinite_box i hi hs₀ hs₁ 1 4 1 2 (by simp [finiteAlphaList_def])
          (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hα_fourth)
          (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hα_half.le)
      · push Not at hα_fourth
        by_cases hα_seventh : 1 / 7 ≤ α
        · exact hfinite_box i hi hs₀ hs₁ 1 7 1 4 (by simp [finiteAlphaList_def])
            (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hα_seventh)
            (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hα_fourth.le)
        · push Not at hα_seventh
          exact hfinite_box i hi hs₀ hs₁ 1 10 1 7 (by simp [finiteAlphaList_def])
            (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hα_gt.le)
            (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hα_seventh.le)
  by_cases h_i0 : s ≤ 7 / 48
  · exact hfinite_s_band 0 (by omega) (by norm_num; linarith) (by norm_num; linarith)
  · push Not at h_i0
    by_cases h_i1 : s ≤ 8 / 48
    · exact hfinite_s_band 1 (by omega) (by norm_num; linarith) (by norm_num; linarith)
    · push Not at h_i1
      by_cases h_i2 : s ≤ 9 / 48
      · exact hfinite_s_band 2 (by omega) (by norm_num; linarith) (by norm_num; linarith)
      · push Not at h_i2
        by_cases h_i3 : s ≤ 10 / 48
        · exact hfinite_s_band 3 (by omega) (by norm_num; linarith) (by norm_num; linarith)
        · push Not at h_i3
          by_cases h_i4 : s ≤ 11 / 48
          · exact hfinite_s_band 4 (by omega) (by norm_num; linarith) (by norm_num; linarith)
          · push Not at h_i4
            exact hfinite_s_band 5 (by omega) (by norm_num; linarith) (by norm_num; linarith)

/-- Core scalar stability lemma for the normalized discretization error `y l = E_l / (C_E τ^α)` in
Theorem 1: if `y 0 = 0`, `0 < α ≤ 1`, `0 < s ≤ 1 / 4`, `0 ≤ b`,
`2 * K * b ≤ 1`, and for `α ≤ 1 / 10` we have `b ≤ 2 ^ (2 * α) * s ^ (2 * (1 - α))`, then the
integrated recurrence
`(max 0 (y (j + 1) - s / (1 + α))) ^ 2 ≤ (1 - 2 * s) * y j ^ 2 + b * y j ^ (2 * α)`
ensures `y l ≤ 1` for all `l ≤ K`. -/
theorem scalar_recurrence_le_one {K : ℕ} {α s b : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 4) (hb0 : 0 ≤ b) (hbK : 2 * (K : ℝ) * b ≤ 1)
    (hb_small_alpha : α ≤ 1 / 10 → b ≤ (2 : ℝ) ^ (2 * α) * s ^ (2 * (1 - α)))
    {y : ℕ → ℝ} (hy0 : y 0 = 0)
    (hstep : ∀ j < K, 0 ≤ y (j + 1) ∧
      (max 0 (y (j + 1) - s / (1 + α))) ^ 2 ≤ (1 - 2 * s) * y j ^ 2 + b * y j ^ (2 * α)) :
    ∀ l ≤ K, y l ≤ 1 := by
  have h1α_pos : 0 < 1 + α := by linarith
  have h12s_pos : 0 < 1 - 2 * s := by linarith
  have hy_nonneg : ∀ l ≤ K, 0 ≤ y l := by
    intro l hl
    cases l with
    | zero => rw [hy0]
    | succ j => exact (hstep j hl).1
  have hstep_lin : ∀ j < K, y j ≤ 1 →
      y (j + 1) ≤ s / (1 + α) + Real.sqrt ((1 - 2 * s) * y j ^ 2 + b) := by
    intro j hj hy1
    have hyj0 : 0 ≤ y j := hy_nonneg j hj.le
    have hrpow1 : y j ^ (2 * α) ≤ 1 := Real.rpow_le_one hyj0 hy1 (by positivity)
    have hrad_le :
        (1 - 2 * s) * y j ^ 2 + b * y j ^ (2 * α) ≤ (1 - 2 * s) * y j ^ 2 + b := by
      nlinarith
    have hmax_le :
        max 0 (y (j + 1) - s / (1 + α)) ≤ Real.sqrt ((1 - 2 * s) * y j ^ 2 + b) :=
      Real.le_sqrt_of_sq_le ((hstep j hj).2.trans hrad_le)
    have hsub_le : y (j + 1) - s / (1 + α) ≤ Real.sqrt ((1 - 2 * s) * y j ^ 2 + b) :=
      (le_max_right _ _).trans hmax_le
    linarith
  have hstep_sq : ∀ j < K, y j ≤ 1 →
      y (j + 1) ^ 2 ≤ (s / (1 + α) + Real.sqrt ((1 - 2 * s) * y j ^ 2 + b)) ^ 2 := by
    intro j hj hy1
    have hyj1_0 : 0 ≤ y (j + 1) := (hstep j hj).1
    have hlin := hstep_lin j hj hy1
    have hrhs0 : 0 ≤ s / (1 + α) + Real.sqrt ((1 - 2 * s) * y j ^ 2 + b) := by positivity
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hyj1_0, abs_of_nonneg hrhs0]; exact hlin)
  by_cases hb_one_step : b ≤ (2 * α / (1 + α)) * s + s ^ 2 / (1 + α) ^ 2
  · intro l hl
    induction l with
    | zero => rw [hy0]; exact zero_le_one
    | succ j ih =>
        have hj : j < K := hl
        have hyj1 := ih hj.le
        have hyj0 := hy_nonneg j hj.le
        have h1_s : 0 ≤ 1 - s / (1 + α) := by
          have : s / (1 + α) ≤ 1 := (div_le_one h1α_pos).mpr (by linarith)
          linarith
        have hrad_le : (1 - 2 * s) * y j ^ 2 + b ≤ (1 - s / (1 + α)) ^ 2 := by
          have hyj_sq : (1 - 2 * s) * y j ^ 2 ≤ 1 - 2 * s := by
            have hy2 : y j ^ 2 ≤ 1 := by nlinarith
            nlinarith
          have hsq_id : (1 - s / (1 + α)) ^ 2 =
              (1 - 2 * s) + ((2 * α / (1 + α)) * s + s ^ 2 / (1 + α) ^ 2) := by
            field_simp [h1α_pos.ne']
            ring
          linarith
        have hsqrt_le : Real.sqrt ((1 - 2 * s) * y j ^ 2 + b) ≤ 1 - s / (1 + α) :=
          (Real.sqrt_le_sqrt hrad_le).trans_eq (Real.sqrt_sq h1_s)
        linarith [hstep_lin j hj hyj1]
  · push Not at hb_one_step
    have hα_gt : 1 / 10 < α := by
      by_contra hle
      push Not at hle
      linarith [(hb_small_alpha hle).trans (small_alpha_b_bound hα0 hle hs0 hs1)]
    have hb_gt_lin : (2 * α / (1 + α)) * s < b := by
      have hsq_nn : 0 ≤ s ^ 2 / (1 + α) ^ 2 := by positivity
      linarith
    by_cases hKs : (K : ℝ) * s ≤ (3 / 10 : ℝ) * (1 + α) ^ 2
    · exact scalar_recurrence_small_Ks h1α_pos hs0 hs1 hb0 hbK hKs hy0 hy_nonneg hstep_sq
    · push Not at hKs
      by_contra hnot_all
      push Not at hnot_all
      classical
      let l₀ := Nat.find hnot_all
      obtain ⟨hl₀K, hyl₀⟩ := Nat.find_spec hnot_all
      have hmin_l₀ : ∀ m < l₀, y m ≤ 1 := by
        intro m hm
        by_contra hgt
        push Not at hgt
        exact Nat.find_min hnot_all hm ⟨hm.le.trans hl₀K, hgt⟩
      let a := s / (1 + α)
      let c := a / (1 - s)
      have h1s_pos : 0 < 1 - s := by linarith
      have hc_pos : 0 < c := div_pos (by positivity) h1s_pos
      let r_rate := (1 + c) * (1 - 2 * s)
      let inc := (1 + 1 / c) * a ^ 2 + (1 + c) * b
      have hr_rate_pos : 0 < r_rate := mul_pos (by linarith) h12s_pos
      obtain ⟨h1_r_eq, h1_r_pos⟩ :=
        one_sub_r_rate_props h1α_pos h1s_pos hs0 hs1 hα0
      have hr_rate_le1 : r_rate ≤ 1 := by linarith
      have hstep_r : ∀ j < K, y j ≤ 1 → y (j + 1) ^ 2 ≤ r_rate * y j ^ 2 + inc := by
        intro j hj hy1
        let r := Real.sqrt ((1 - 2 * s) * y j ^ 2 + b)
        have hr_sq : r ^ 2 = (1 - 2 * s) * y j ^ 2 + b := Real.sq_sqrt (by positivity)
        have hyoung : (a + r) ^ 2 ≤ (1 + 1 / c) * a ^ 2 + (1 + c) * r ^ 2 :=
          weighted_young_sq hc_pos
        calc y (j + 1) ^ 2 ≤ (a + r) ^ 2 := hstep_sq j hj hy1
          _ ≤ (1 + 1 / c) * a ^ 2 + (1 + c) * r ^ 2 := hyoung
          _ = r_rate * y j ^ 2 + inc := by dsimp [r_rate, inc]; rw [hr_sq]; ring
      let z_fp := inc / (1 - r_rate)
      have hz_fp_nonneg : 0 ≤ z_fp := div_nonneg (by positivity) h1_r_pos.le
      have hgeom : ∀ m ≤ l₀, y m ^ 2 ≤ z_fp * (1 - r_rate ^ m) := by
        intro m
        induction m with
        | zero =>
            intro _
            simp [hy0]
        | succ k ih =>
            intro hk1
            have hk_lt : k < l₀ := Nat.lt_of_succ_le hk1
            have hk_lt_K : k < K := lt_of_lt_of_le hk_lt hl₀K
            have hy_le1 : y k ≤ 1 := hmin_l₀ k hk_lt
            have ihk := ih hk_lt.le
            have hstepk := hstep_r k hk_lt_K hy_le1
            have hinc_eq : inc = z_fp * (1 - r_rate) := (div_mul_cancel₀ _ h1_r_pos.ne').symm
            have hpow_eq : r_rate ^ (k + 1) = r_rate * r_rate ^ k := pow_succ' r_rate k
            have hcalc : r_rate * (z_fp * (1 - r_rate ^ k)) + z_fp * (1 - r_rate) =
                z_fp * (1 - r_rate ^ (k + 1)) := by
              rw [hpow_eq]; ring
            have hmono : r_rate * y k ^ 2 ≤ r_rate * (z_fp * (1 - r_rate ^ k)) :=
              mul_le_mul_of_nonneg_left ihk hr_rate_pos.le
            linarith
      have hgeom_l₀ : y l₀ ^ 2 ≤ z_fp * (1 - r_rate ^ K) := by
        have h1 := hgeom l₀ le_rfl
        have hr_pow_K : r_rate ^ K ≤ r_rate ^ l₀ :=
          pow_le_pow_of_le_one hr_rate_pos.le hr_rate_le1 hl₀K
        have hsub_le : 1 - r_rate ^ l₀ ≤ 1 - r_rate ^ K := by linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hsub_le hz_fp_nonneg)
      have hfinal_sq : y l₀ ^ 2 ≤ 1 := by
        by_cases hs_eighth : s ≤ 1 / 8
        · exact hgeom_l₀.trans (scalar_recurrence_small_s_dispatch hα1 hα_gt hs0 hs_eighth
            hb0 hbK hKs)
        · push Not at hs_eighth
          by_cases hK15 : 15 ≤ K
          · have hb_le30 : b ≤ 1 / 30 := by
              have hK15' : (15 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK15
              nlinarith
            have hy_step1 : ∀ j < K, y j ≤ 1 → y (j + 1) ≤ 1 := by
              intro j hj hy1
              have hlin := hstep_lin j hj hy1
              have ha_le : s / (1 + α) ≤ (10 / 11 : ℝ) * s := by
                rw [div_le_iff₀ h1α_pos]; nlinarith
              have hrad : (1 - 2 * s) * y j ^ 2 + b ≤ (1 - (10 / 11 : ℝ) * s) ^ 2 := by
                have hyj0 := hy_nonneg j hj.le
                have hy2 : y j ^ 2 ≤ 1 := by nlinarith
                have h12 : (1 - 2 * s) * y j ^ 2 ≤ 1 - 2 * s := by nlinarith
                have hquad : b ≤ (2 / 11 : ℝ) * s + (100 / 121 : ℝ) * s ^ 2 := by
                  nlinarith [sq_nonneg (s - 1 / 8)]
                nlinarith
              have h1s10 : 0 ≤ 1 - (10 / 11 : ℝ) * s := by linarith
              have hsq := (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq h1s10)
              linarith
            have hall : ∀ l ≤ K, y l ≤ 1 := by
              intro l hl
              induction l with
              | zero => rw [hy0]; exact zero_le_one
              | succ j ih => exact hy_step1 j hl (ih (Nat.le_of_succ_le hl))
            exact False.elim (not_le_of_gt hyl₀ (hall l₀ hl₀K))
          · push Not at hK15
            have hK_pos : 0 < (K : ℝ) := by
              rcases Nat.eq_zero_or_pos K with rfl | hKp
              · have hpos : 0 < (3 / 10 : ℝ) * (1 + α) ^ 2 := by positivity
                simp at hKs; linarith
              · exact Nat.cast_pos.mpr hKp
            have hK_ge2 : 2 ≤ K := by
              have hK_gt1 : (1 : ℝ) < (K : ℝ) := by
                have h1 : (K : ℝ) * s ≤ (K : ℝ) * (1 / 4) :=
                  mul_le_mul_of_nonneg_left hs1 hK_pos.le
                have hx_lb : 363 / 1000 ≤ (K : ℝ) * s := by
                  have h : (11 / 10 : ℝ) ^ 2 ≤ (1 + α) ^ 2 :=
                    pow_le_pow_left₀ (by norm_num) (by linarith only [hα_gt]) 2
                  linarith only [hKs, h]
                linarith only [h1, hx_lb]
              have hK_gt1' : ((1 : ℕ) : ℝ) < (K : ℝ) := by rw [Nat.cast_one]; exact hK_gt1
              have : 1 < K := Nat.cast_lt.mp hK_gt1'
              omega
            exact hgeom_l₀.trans (scalar_recurrence_finite_dispatch hα1 hα_gt hs0 hs1 hs_eighth
              hb0 hbK hb_gt_lin hKs hK_ge2 hK15)
      nlinarith only [hyl₀, hfinal_sq]

private noncomputable def counterexampleRecurrence : ℕ → ℝ
  | 0 => 0
  | j + 1 =>
      (1 / 16 : ℝ) + Real.sqrt ((1 - 2 * (1 / 16 : ℝ)) * counterexampleRecurrence j ^ 2 + 1 / 66)

private def counterexampleLowerBoundsList : List ℚ :=
  [0, 1855 / 10000, 2752 / 10000, 3478 / 10000, 4103 / 10000, 4655 / 10000,
   5149 / 10000, 5596 / 10000, 6002 / 10000, 6372 / 10000, 6711 / 10000,
   7022 / 10000, 7307 / 10000, 7570 / 10000, 7812 / 10000, 8035 / 10000,
   8241 / 10000, 8431 / 10000, 8606 / 10000, 8768 / 10000, 8918 / 10000,
   9057 / 10000, 9186 / 10000, 9305 / 10000, 9415 / 10000, 9517 / 10000,
   9612 / 10000, 9700 / 10000, 9781 / 10000, 9856 / 10000, 9926 / 10000,
   9991 / 10000, 10051 / 10000]

private def counterexampleLowerBounds (k : ℕ) : ℚ :=
  counterexampleLowerBoundsList.getD k 0

private def checkLowerBounds : ℕ → Bool
  | 0 => true
  | k + 1 =>
      checkLowerBounds k &&
        decide ((0 : ℚ) ≤ counterexampleLowerBounds k ∧
          (1 / 16 : ℚ) ≤ counterexampleLowerBounds (k + 1) ∧
          (counterexampleLowerBounds (k + 1) - 1 / 16) ^ 2 ≤
            (1 - 2 * (1 / 16 : ℚ)) * counterexampleLowerBounds k ^ 2 + 1 / 66)

private lemma checkLowerBounds_32 : checkLowerBounds 32 = true := by
  simp only [checkLowerBounds, counterexampleLowerBounds, counterexampleLowerBoundsList,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Bool.and_eq_true]
  repeat' constructor <;> norm_num

private lemma counterexampleLowerBounds_step_rat :
    ∀ k < 32,
      (0 : ℚ) ≤ counterexampleLowerBounds k ∧
        (1 / 16 : ℚ) ≤ counterexampleLowerBounds (k + 1) ∧
        (counterexampleLowerBounds (k + 1) - 1 / 16) ^ 2 ≤
          (1 - 2 * (1 / 16 : ℚ)) * counterexampleLowerBounds k ^ 2 + 1 / 66 := by
  have haux : ∀ n ≤ 32, checkLowerBounds n = true → ∀ k < n,
      (0 : ℚ) ≤ counterexampleLowerBounds k ∧
        (1 / 16 : ℚ) ≤ counterexampleLowerBounds (k + 1) ∧
        (counterexampleLowerBounds (k + 1) - 1 / 16) ^ 2 ≤
          (1 - 2 * (1 / 16 : ℚ)) * counterexampleLowerBounds k ^ 2 + 1 / 66 := by
    intro n
    induction n with
    | zero => intro _ _ k hk; omega
    | succ m ih =>
        intro hm hchk k hk
        simp only [checkLowerBounds, Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact ih (Nat.le_of_succ_le hm) hchk.1 k hlt
        · exact hchk.2
  exact haux 32 le_rfl checkLowerBounds_32

private lemma counterexampleLowerBounds_step {k : ℕ} (hk : k < 32) :
    (0 : ℝ) ≤ counterexampleLowerBounds k ∧
      (1 / 16 : ℝ) ≤ counterexampleLowerBounds (k + 1) ∧
      ((counterexampleLowerBounds (k + 1) : ℝ) - 1 / 16) ^ 2 ≤
        (1 - 2 * (1 / 16 : ℝ)) * (counterexampleLowerBounds k : ℝ) ^ 2 + 1 / 66 := by
  obtain ⟨h1, h2, h3⟩ := counterexampleLowerBounds_step_rat k hk
  refine ⟨by exact_mod_cast Rat.cast_le.mpr h1, ?_, ?_⟩
  · have h2' : ((1 / 16 : ℚ) : ℝ) ≤ (counterexampleLowerBounds (k + 1) : ℝ) := Rat.cast_le.mpr h2
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h2'
  · have h3' : (((counterexampleLowerBounds (k + 1) - 1 / 16) ^ 2 : ℚ) : ℝ) ≤
        (((1 - 2 * (1 / 16 : ℚ)) * counterexampleLowerBounds k ^ 2 + 1 / 66 : ℚ) : ℝ) :=
      Rat.cast_le.mpr h3
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat] using h3'

/-- **Counterexample to the unscaled scalar induction bound `y l ≤ 1` in `Complexity.tex:508–516`**:
For `K = 33`, `s = 1 / 16 ≤ 1 / 4`, and `b = 1 / 66` (`2 * K * b = 1`), the exact scalar
recurrence `y 0 = 0`, `(max 0 (y (j + 1) - s)) ^ 2 = (1 - 2 * s) * y j ^ 2 + b` satisfies
`1 < y 32` (`y 32 ≥ 10051 / 10000`), showing why the integrated `1 / (1 + α)` factor in
`forwardEuler_local_truncation_error_sharp` is essential. -/
theorem scalar_recurrence_exceeds_one_counterexample :
    ∃ (K : ℕ) (s b : ℝ) (y : ℕ → ℝ),
      0 < s ∧ s ≤ 1 / 4 ∧ 0 ≤ b ∧ 2 * (K : ℝ) * b ≤ 1 ∧ y 0 = 0 ∧
        (∀ j < K, 0 ≤ y (j + 1) ∧
          (max 0 (y (j + 1) - s)) ^ 2 ≤ (1 - 2 * s) * y j ^ 2 + b) ∧
        ∃ l ≤ K, 1 < y l := by
  refine ⟨33, 1 / 16, 1 / 66, counterexampleRecurrence, by norm_num, by norm_num,
    by norm_num, by norm_num, rfl, fun j _ ↦ ?_, 32, by omega, ?_⟩
  · have hnonneg :
        0 ≤ (1 - 2 * (1 / 16 : ℝ)) * counterexampleRecurrence j ^ 2 + 1 / 66 := by
      positivity
    refine ⟨by dsimp [counterexampleRecurrence]; positivity, ?_⟩
    have hdiff : counterexampleRecurrence (j + 1) - 1 / 16 =
        Real.sqrt ((1 - 2 * (1 / 16 : ℝ)) * counterexampleRecurrence j ^ 2 + 1 / 66) := by
      dsimp [counterexampleRecurrence]; ring
    rw [hdiff, max_eq_right (Real.sqrt_nonneg _), Real.sq_sqrt hnonneg]
  · have hlower : ∀ k ≤ 32, (counterexampleLowerBounds k : ℝ) ≤ counterexampleRecurrence k := by
      intro k
      induction k with
      | zero =>
          intro _
          simp [counterexampleLowerBounds, counterexampleLowerBoundsList, counterexampleRecurrence]
      | succ j ih =>
          intro hj1
          have hj : j < 32 := hj1
          obtain ⟨ha0, hb_ge, hsq⟩ := counterexampleLowerBounds_step hj
          have hih := ih hj.le
          have hsq_le :
              ((counterexampleLowerBounds (j + 1) : ℝ) - 1 / 16) ^ 2 ≤
                (1 - 2 * (1 / 16 : ℝ)) * counterexampleRecurrence j ^ 2 + 1 / 66 := by
            have h1 : (counterexampleLowerBounds j : ℝ) ^ 2 ≤
                counterexampleRecurrence j ^ 2 := by nlinarith
            nlinarith
          have hsqrt := Real.le_sqrt_of_sq_le hsq_le
          have hrec_eq : counterexampleRecurrence (j + 1) =
              (1 / 16 : ℝ) +
                Real.sqrt ((1 - 2 * (1 / 16 : ℝ)) * counterexampleRecurrence j ^ 2 + 1 / 66) :=
            rfl
          linarith
    have h32 := hlower 32 le_rfl
    have hgt : (1 : ℝ) < (counterexampleLowerBounds 32 : ℝ) := by
      simp only [counterexampleLowerBounds, counterexampleLowerBoundsList]
      norm_num
    linarith

end ScalarRecurrence

end Papers.arxiv_2505_03506
