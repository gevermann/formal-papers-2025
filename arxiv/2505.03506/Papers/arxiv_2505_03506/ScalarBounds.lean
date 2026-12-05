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

/-!
# Auxiliary Scalar and Grid Bounds for Forward Euler Recurrence

Elementary exponential, Taylor, rational-grid, and finite-box certificate lemmas supporting the
scalar recurrence stability proof in `Papers.arxiv_2505_03506.ScalarRecurrence`.

## Main declarations

- `small_alpha_b_bound`.
- `zfp_upper_bounds`.
- `checkGridNat`, `checkGridNat_dispatch`, `grid00`–`grid14`, `checkGrid00`–`checkGrid14`.
- `finiteAlphaList`, `checkFiniteTriple`, `checkAllFinite_true`.

## Source correspondence

- `Complexity.tex`, Section 3 (`\label{thm:convergence}`,
  lines 493–522): auxiliary scalar bounds for the scalar recurrence in `ScalarRecurrence.lean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_03506

section ScalarBounds

/-- Lower bound `2 ≤ exp (7 / 10)` from the degree-3 Taylor polynomial. -/
theorem two_le_exp_seven_tenths : (2 : ℝ) ≤ Real.exp (7 / 10 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, div_one] at h
  norm_num at h
  linarith

/-- Rational upper bound `log 2 ≤ 7 / 10`. -/
theorem log_two_le_seven_tenths : Real.log 2 ≤ 7 / 10 := by
  rw [← Real.exp_le_exp, Real.exp_log two_pos]
  exact two_le_exp_seven_tenths

/-- Quadratic exponential upper bound `exp t ≤ 1 + t + t ^ 2` for `0 ≤ t ≤ 9 / 10`. -/
theorem exp_le_one_add_quad {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 9 / 10) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  have hb4 := Real.exp_bound' ht0 (by linarith : t ≤ 1) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat, div_one] at hb4
  norm_num at hb4
  have ht3 : t ^ 3 ≤ (9 / 10 : ℝ) * t ^ 2 := by
    have h1 : t ^ 3 = t * t ^ 2 := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right ht1 (sq_nonneg t)
  have ht4 : t ^ 4 ≤ (9 / 10 : ℝ) ^ 2 * t ^ 2 := by
    have h1 : t ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by nlinarith
    calc t ^ 4 = t ^ 2 * t ^ 2 := by ring
      _ ≤ (9 / 10 : ℝ) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
  nlinarith [sq_nonneg t]

/-- Sharp quadratic exponential upper bound `exp t ≤ 1 + t + (61 / 100) * t ^ 2` for
`0 ≤ t ≤ 14 / 25`. -/
theorem exp_le_one_add_c61 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 14 / 25) :
    Real.exp t ≤ 1 + t + (61 / 100 : ℝ) * t ^ 2 := by
  have hb4 := Real.exp_bound' ht0 (by linarith : t ≤ 1) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat, div_one] at hb4
  norm_num at hb4
  have ht3 : t ^ 3 ≤ (14 / 25 : ℝ) * t ^ 2 := by
    have h1 : t ^ 3 = t * t ^ 2 := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right ht1 (sq_nonneg t)
  have ht4 : t ^ 4 ≤ (14 / 25 : ℝ) ^ 2 * t ^ 2 := by
    have h1 : t ^ 2 ≤ (14 / 25 : ℝ) ^ 2 := by nlinarith
    calc t ^ 4 = t ^ 2 * t ^ 2 := by ring
      _ ≤ (14 / 25 : ℝ) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
  nlinarith [sq_nonneg t]

/-- Exponential lower-linear inequality `exp (-((m + 1) / m) * u) ≤ 1 - u` on
`[0, 1 / (m + 1)]`. -/
theorem exp_neg_one_plus_inv_le_one_sub {m : ℝ} (hm : 0 < m) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / (m + 1)) :
    Real.exp (-((m + 1) / m) * u) ≤ 1 - u := by
  have h1u_pos : 0 < 1 - u := by
    have : 1 / (m + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hexp : 1 + ((m + 1) / m) * u ≤ Real.exp (((m + 1) / m) * u) := by
    linarith [Real.add_one_le_exp (((m + 1) / m) * u)]
  have hprod : 1 ≤ (1 - u) * (1 + ((m + 1) / m) * u) := by
    have hmul : (1 - u) * (1 + ((m + 1) / m) * u) - 1 =
        u * (1 / m - ((m + 1) / m) * u) := by
      field_simp [hm.ne']
      ring
    have hquad : 0 ≤ 1 / m - ((m + 1) / m) * u := by
      have h1 : ((m + 1) / m) * u ≤ ((m + 1) / m) * (1 / (m + 1)) :=
        mul_le_mul_of_nonneg_left hu1 (by positivity)
      have h2 : ((m + 1) / m) * (1 / (m + 1)) = 1 / m := by
        field_simp [hm.ne', (by linarith : m + 1 ≠ 0)]
      linarith
    have hnonneg : 0 ≤ u * (1 / m - ((m + 1) / m) * u) := mul_nonneg hu0 hquad
    linarith
  have hprod_exp : 1 ≤ (1 - u) * Real.exp (((m + 1) / m) * u) :=
    hprod.trans (mul_le_mul_of_nonneg_left hexp h1u_pos.le)
  rw [show -((m + 1) / m) * u = -(((m + 1) / m) * u) by ring, Real.exp_neg, ← one_div,
    div_le_iff₀ (Real.exp_pos _)]
  linarith

private def lowerSq6 (u₀ : ℕ) : ℕ :=
  let u1 := (u₀ * u₀) / 1000000
  let u2 := (u1 * u1) / 1000000
  let u3 := (u2 * u2) / 1000000
  let u4 := (u3 * u3) / 1000000
  let u5 := (u4 * u4) / 1000000
  (u5 * u5) / 1000000

private lemma lowerSq6_le (u₀ : ℕ) :
    ((lowerSq6 u₀ : ℕ) : ℝ) / 1000000 ≤ (((u₀ : ℕ) : ℝ) / 1000000) ^ (64 : ℕ) := by
  have hsq : ∀ v : ℕ, (((v * v) / 1000000 : ℕ) : ℝ) / 1000000 ≤
      (((v : ℕ) : ℝ) / 1000000) ^ 2 := by
    intro v
    have hnat : ((v * v) / 1000000) * 1000000 ≤ v * v := Nat.div_mul_le_self _ _
    have hreal : (((v * v) / 1000000 : ℕ) : ℝ) * 1000000 ≤ ((v : ℕ) : ℝ) * ((v : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  let u1 := (u₀ * u₀) / 1000000
  let u2 := (u1 * u1) / 1000000
  let u3 := (u2 * u2) / 1000000
  let u4 := (u3 * u3) / 1000000
  let u5 := (u4 * u4) / 1000000
  let u6 := (u5 * u5) / 1000000
  have h1 := hsq u₀
  have h2 := (hsq u1).trans (pow_le_pow_left₀ (by positivity) h1 2)
  have h3 := (hsq u2).trans (pow_le_pow_left₀ (by positivity) h2 2)
  have h4 := (hsq u3).trans (pow_le_pow_left₀ (by positivity) h3 2)
  have h5 := (hsq u4).trans (pow_le_pow_left₀ (by positivity) h4 2)
  have h6 := (hsq u5).trans (pow_le_pow_left₀ (by positivity) h5 2)
  simpa [lowerSq6, u1, u2, u3, u4, u5, u6, ← pow_mul] using h6

private def eLoNat (cNum cDen p1 : ℕ) : ℕ :=
  let den := 64 * cDen * 1000
  let u0 := ((den - cNum * p1) * 1000000) / den
  lowerSq6 u0

private lemma eLoNat_le_exp {cNum cDen p1 : ℕ} (hcD : 0 < cDen)
    (hbd : cNum * p1 ≤ 64 * cDen * 1000) :
    ((eLoNat cNum cDen p1 : ℕ) : ℝ) / 1000000 ≤
      Real.exp (-((cNum : ℝ) / (cDen : ℝ)) * ((p1 : ℝ) / 1000)) := by
  let den := 64 * cDen * 1000
  let u0 := ((den - cNum * p1) * 1000000) / den
  have hden_pos : 0 < den := by positivity
  have hu0_div : u0 * den ≤ (den - cNum * p1) * 1000000 := Nat.div_mul_le_self _ _
  have hu0_real : (u0 : ℝ) * (den : ℝ) ≤
      (((den : ℝ) - (cNum : ℝ) * (p1 : ℝ)) * 1000000) := by
    have hsub : ((den - cNum * p1 : ℕ) : ℝ) = (den : ℝ) - (cNum : ℝ) * (p1 : ℝ) := by
      rw [Nat.cast_sub hbd]
      dsimp [den]
      push_cast
      ring
    have h1 : (u0 : ℝ) * (den : ℝ) ≤ ((den - cNum * p1 : ℕ) : ℝ) * 1000000 := by
      exact_mod_cast hu0_div
    rw [hsub] at h1
    exact h1
  have hu0_le_q : ((u0 : ℕ) : ℝ) / 1000000 ≤
      1 - (((cNum : ℝ) / (cDen : ℝ)) * ((p1 : ℝ) / 1000)) / 64 := by
    have hden_eq : (den : ℝ) = 64 * (cDen : ℝ) * 1000 := by dsimp [den]; push_cast; ring
    have hcD_r : (0 : ℝ) < (cDen : ℝ) := Nat.cast_pos.mpr hcD
    have hden_r : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos
    have h1 : ((u0 : ℕ) : ℝ) / 1000000 ≤ ((den : ℝ) - (cNum : ℝ) * (p1 : ℝ)) / (den : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hden_r]
      linarith
    refine h1.trans_eq ?_
    rw [hden_eq]
    field_simp [hcD_r.ne']
  have hexp1 : 1 - (((cNum : ℝ) / (cDen : ℝ)) * ((p1 : ℝ) / 1000)) / 64 ≤
      Real.exp (-((((cNum : ℝ) / (cDen : ℝ)) * ((p1 : ℝ) / 1000)) / 64)) := by
    linarith [Real.add_one_le_exp (-((((cNum : ℝ) / (cDen : ℝ)) * ((p1 : ℝ) / 1000)) / 64))]
  have hpow : (((u0 : ℕ) : ℝ) / 1000000) ^ (64 : ℕ) ≤
      Real.exp (-((cNum : ℝ) / (cDen : ℝ)) * ((p1 : ℝ) / 1000)) := by
    have h1 := pow_le_pow_left₀ (by positivity) (hu0_le_q.trans hexp1) 64
    rw [← Real.exp_nat_mul] at h1
    refine h1.trans_eq ?_
    congr 1
    push_cast
    ring
  exact (lowerSq6_le u0).trans hpow

/-- Rational grid verifier checking `z_fp * (1 - r_rate ^ K) ≤ 1` along `[p0 / 1000, ...]`
for `s ≤ 1 / 8`. -/
def checkGridNat (cNum cDen aNum aDen bNum bDen : ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | p0 :: p1 :: ps =>
      let eLo := eLoNat cNum cDen p1
      decide (0 < p0) &&
        decide (cNum * p1 ≤ 64 * cDen * 1000) &&
        decide (eLo ≤ 1000000) &&
        decide ((aNum * bDen * 2 * p0 + 1000 * bNum * aDen) * (1000000 - eLo) ≤
          aDen * bDen * 2 * p0 * 1000000) &&
        checkGridNat cNum cDen aNum aDen bNum bDen (p1 :: ps)

private lemma checkGridNat_pair_sound {cNum cDen aNum aDen bNum bDen p0 p1 : ℕ} {x z rK : ℝ}
    (hcD : 0 < cDen) (haD : 0 < aDen) (hbD : 0 < bDen)
    (hchk : checkGridNat cNum cDen aNum aDen bNum bDen [p0, p1] = true)
    (_ : 0 ≤ z) (_ : 0 ≤ rK) (_ : rK ≤ 1)
    (hrK : Real.exp (-((cNum : ℝ) / (cDen : ℝ)) * x) ≤ rK)
    (hz : z ≤ (aNum : ℝ) / (aDen : ℝ) + ((bNum : ℝ) / (bDen : ℝ)) / (2 * x))
    (hx0 : (p0 : ℝ) / 1000 ≤ x) (hx1 : x ≤ (p1 : ℝ) / 1000) :
    z * (1 - rK) ≤ 1 := by
  simp only [checkGridNat, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hp0, hbd⟩, heLo_le⟩, hineq⟩ := hchk
  have hp0_r : (0 : ℝ) < (p0 : ℝ) / 1000 := by positivity
  have hx_pos : 0 < x := lt_of_lt_of_le hp0_r hx0
  have haD_r : (0 : ℝ) < (aDen : ℝ) := Nat.cast_pos.mpr haD
  have hbD_r : (0 : ℝ) < (bDen : ℝ) := Nat.cast_pos.mpr hbD
  have hz_ub :
      z ≤ (aNum : ℝ) / (aDen : ℝ) + ((bNum : ℝ) / (bDen : ℝ)) / (2 * ((p0 : ℝ) / 1000)) := by
    refine hz.trans ?_
    have hdiv : ((bNum : ℝ) / (bDen : ℝ)) / (2 * x) ≤
        ((bNum : ℝ) / (bDen : ℝ)) / (2 * ((p0 : ℝ) / 1000)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith
  have he_exp : ((eLoNat cNum cDen p1 : ℕ) : ℝ) / 1000000 ≤
      Real.exp (-((cNum : ℝ) / (cDen : ℝ)) * x) := by
    refine (eLoNat_le_exp hcD hbd).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonpos_left hx1 (neg_nonpos.mpr (by positivity))
  have he_rK : ((eLoNat cNum cDen p1 : ℕ) : ℝ) / 1000000 ≤ rK := he_exp.trans hrK
  have hsub_le : 1 - rK ≤ 1 - ((eLoNat cNum cDen p1 : ℕ) : ℝ) / 1000000 := by linarith
  have he_le1 : ((eLoNat cNum cDen p1 : ℕ) : ℝ) / 1000000 ≤ 1 := by
    have h1 : ((eLoNat cNum cDen p1 : ℕ) : ℝ) ≤ 1000000 := by exact_mod_cast heLo_le
    linarith
  have hmul1 : z * (1 - rK) ≤
      ((aNum : ℝ) / (aDen : ℝ) + ((bNum : ℝ) / (bDen : ℝ)) / (2 * ((p0 : ℝ) / 1000))) *
        (1 - ((eLoNat cNum cDen p1 : ℕ) : ℝ) / 1000000) :=
    mul_le_mul hz_ub hsub_le (by linarith) (by positivity)
  have hineq_r :
      (((aNum : ℝ) * (bDen : ℝ) * 2 * (p0 : ℝ) + 1000 * (bNum : ℝ) * (aDen : ℝ)) *
        (1000000 - ((eLoNat cNum cDen p1 : ℕ) : ℝ))) ≤
        (aDen : ℝ) * (bDen : ℝ) * 2 * (p0 : ℝ) * 1000000 := by
    have hsub_nat : ((1000000 - eLoNat cNum cDen p1 : ℕ) : ℝ) =
        1000000 - ((eLoNat cNum cDen p1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub heLo_le]; norm_num
    have hcast : (((aNum * bDen * 2 * p0 + 1000 * bNum * aDen) *
        (1000000 - eLoNat cNum cDen p1) : ℕ) : ℝ) ≤
        ((aDen * bDen * 2 * p0 * 1000000 : ℕ) : ℝ) := by
      exact_mod_cast hineq
    push_cast at hcast
    rwa [hsub_nat] at hcast
  have hid :
      ((aNum : ℝ) / (aDen : ℝ) + ((bNum : ℝ) / (bDen : ℝ)) / (2 * ((p0 : ℝ) / 1000))) *
        (1 - ((eLoNat cNum cDen p1 : ℕ) : ℝ) / 1000000) =
        (((aNum : ℝ) * (bDen : ℝ) * 2 * (p0 : ℝ) + 1000 * (bNum : ℝ) * (aDen : ℝ)) *
          (1000000 - ((eLoNat cNum cDen p1 : ℕ) : ℝ))) /
          ((aDen : ℝ) * (bDen : ℝ) * 2 * (p0 : ℝ) * 1000000) := by
    have hp0_ne : (p0 : ℝ) ≠ 0 := by positivity
    field_simp [haD_r.ne', hbD_r.ne', hp0_ne]
  have hmul2 :
      ((aNum : ℝ) / (aDen : ℝ) + ((bNum : ℝ) / (bDen : ℝ)) / (2 * ((p0 : ℝ) / 1000))) *
        (1 - ((eLoNat cNum cDen p1 : ℕ) : ℝ) / 1000000) ≤ 1 := by
    rw [hid, div_le_one (by positivity)]
    exact hineq_r
  exact hmul1.trans hmul2

private lemma checkGridNat_sound {cNum cDen aNum aDen bNum bDen : ℕ}
    (hcD : 0 < cDen) (haD : 0 < aDen) (hbD : 0 < bDen) :
    ∀ {grid : List ℕ}, checkGridNat cNum cDen aNum aDen bNum bDen grid = true →
      ∀ {x z rK : ℝ}, 0 ≤ z → 0 ≤ rK → rK ≤ 1 →
      Real.exp (-((cNum : ℝ) / (cDen : ℝ)) * x) ≤ rK →
      z ≤ (aNum : ℝ) / (aDen : ℝ) + ((bNum : ℝ) / (bDen : ℝ)) / (2 * x) →
      ∀ {p0 p1 : ℕ} {ps : List ℕ} {pLast : ℕ},
        grid = p0 :: p1 :: ps →
        (p0 : ℝ) / 1000 ≤ x →
        grid.getLast? = some pLast →
        x ≤ (pLast : ℝ) / 1000 →
        z * (1 - rK) ≤ 1 := by
  intro grid
  induction grid with
  | nil =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ h1
      cases h1
  | cons q0 rest ih =>
      intro hchk x z rK hz0 hrK0 hrK1 hrK hz p0 p1 ps pLast heq hx0 hlast hxmax
      cases rest with
      | nil => cases heq
      | cons q1 ps0 =>
          have hq0 : q0 = p0 := (List.cons.inj heq).1
          have hrest : q1 :: ps0 = p1 :: ps := (List.cons.inj heq).2
          have hq1 : q1 = p1 := (List.cons.inj hrest).1
          have hps : ps0 = ps := (List.cons.inj hrest).2
          subst hq0 hq1 hps
          simp only [checkGridNat] at hchk
          obtain ⟨hchk1, hchk2⟩ := Bool.and_eq_true _ _ |>.mp hchk
          by_cases hx_le : x ≤ (q1 : ℝ) / 1000
          · have hpair : checkGridNat cNum cDen aNum aDen bNum bDen [q0, q1] = true := by
              simp only [checkGridNat, Bool.and_true]
              exact hchk1
            exact checkGridNat_pair_sound hcD haD hbD hpair hz0 hrK0 hrK1 hrK hz hx0 hx_le
          · push Not at hx_le
            have hlast' : (q1 :: ps0).getLast? = some pLast := by simpa using hlast
            cases ps0 with
            | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hlast'
                subst hlast'
                linarith
            | cons q2 ps' =>
                exact ih hchk2 hz0 hrK0 hrK1 hrK hz rfl hx_le.le hlast' hxmax

private lemma checkGridNat_cut {aNum aDen bNum bDen p1 : ℕ} {x z rK : ℝ}
    (haD : 0 < aDen) (hbD : 0 < bDen) (hpLast : 0 < p1)
    (hcut : (aNum * bDen * 2 * p1 + 1000 * bNum * aDen) ≤ aDen * bDen * 2 * p1)
    (hz0 : 0 ≤ z) (hrK0 : 0 ≤ rK) (_ : rK ≤ 1)
    (hx : (p1 : ℝ) / 1000 ≤ x)
    (hz : z ≤ (aNum : ℝ) / (aDen : ℝ) + ((bNum : ℝ) / (bDen : ℝ)) / (2 * x)) :
    z * (1 - rK) ≤ 1 := by
  have hp1_r : (0 : ℝ) < (p1 : ℝ) / 1000 := by positivity
  have haD_r : (0 : ℝ) < (aDen : ℝ) := Nat.cast_pos.mpr haD
  have hbD_r : (0 : ℝ) < (bDen : ℝ) := Nat.cast_pos.mpr hbD
  have hz_ub :
      z ≤ (aNum : ℝ) / (aDen : ℝ) + ((bNum : ℝ) / (bDen : ℝ)) / (2 * ((p1 : ℝ) / 1000)) := by
    refine hz.trans ?_
    have hdiv : ((bNum : ℝ) / (bDen : ℝ)) / (2 * x) ≤
        ((bNum : ℝ) / (bDen : ℝ)) / (2 * ((p1 : ℝ) / 1000)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith
  have hcut_r : (aNum : ℝ) * (bDen : ℝ) * 2 * (p1 : ℝ) + 1000 * (bNum : ℝ) * (aDen : ℝ) ≤
      (aDen : ℝ) * (bDen : ℝ) * 2 * (p1 : ℝ) := by
    exact_mod_cast hcut
  have hid : (aNum : ℝ) / (aDen : ℝ) + ((bNum : ℝ) / (bDen : ℝ)) / (2 * ((p1 : ℝ) / 1000)) =
      ((aNum : ℝ) * (bDen : ℝ) * 2 * (p1 : ℝ) + 1000 * (bNum : ℝ) * (aDen : ℝ)) /
        ((aDen : ℝ) * (bDen : ℝ) * 2 * (p1 : ℝ)) := by
    have hp1_ne : (p1 : ℝ) ≠ 0 := by positivity
    field_simp [haD_r.ne', hbD_r.ne', hp1_ne]
  have hz_le1 : z ≤ 1 := by
    refine hz_ub.trans ?_
    rw [hid, div_le_one (by positivity)]
    exact hcut_r
  nlinarith

/-- Soundness dispatcher combining `checkGridNat` on the bounded interval `[p0/1000, pLast/1000]`
with the `x ≥ pLast / 1000` tail cutoff. -/
theorem checkGridNat_dispatch {cNum cDen aNum aDen bNum bDen : ℕ}
    (hcD : 0 < cDen) (haD : 0 < aDen) (hbD : 0 < bDen)
    {p0 pLast : ℕ} {ps : List ℕ} {x z rK : ℝ}
    (hgrid : checkGridNat cNum cDen aNum aDen bNum bDen (p0 :: ps) = true)
    (hhead : (p0 : ℝ) / 1000 ≤ x)
    (hlast : (p0 :: ps).getLast? = some pLast)
    (hpLast : 0 < pLast)
    (hcut : (aNum * bDen * 2 * pLast + 1000 * bNum * aDen) ≤ aDen * bDen * 2 * pLast)
    (hz0 : 0 ≤ z) (hrK0 : 0 ≤ rK) (hrK1 : rK ≤ 1)
    (hrK : Real.exp (-((cNum : ℝ) / (cDen : ℝ)) * x) ≤ rK)
    (hz : z ≤ (aNum : ℝ) / (aDen : ℝ) + ((bNum : ℝ) / (bDen : ℝ)) / (2 * x)) :
    z * (1 - rK) ≤ 1 := by
  by_cases hx_le : x ≤ (pLast : ℝ) / 1000
  · cases ps with
    | nil =>
        have hlast_eq : p0 = pLast := by
          simpa only [List.getLast?_singleton, Option.some.injEq] using hlast
        subst hlast_eq
        exact checkGridNat_cut haD hbD hpLast hcut hz0 hrK0 hrK1 hhead hz
    | cons p1 ps' =>
        exact checkGridNat_sound hcD haD hbD hgrid hz0 hrK0 hrK1 hrK hz rfl hhead hlast hx_le
  · push Not at hx_le
    exact checkGridNat_cut haD hbD hpLast hcut hz0 hrK0 hrK1 hx_le.le hz

/-- Wrapper around `checkGridNat_dispatch` accepting an abstract `grid` equal to `p0 :: ps`
so callers do not unfold `grid` or `checkGridNat` during unification. -/
theorem checkGridNat_dispatch_of_eq {cNum cDen aNum aDen bNum bDen : ℕ}
    (hcD : 0 < cDen) (haD : 0 < aDen) (hbD : 0 < bDen)
    {grid : List ℕ} {p0 pLast : ℕ} {ps : List ℕ} {x z rK : ℝ}
    (hgrid : checkGridNat cNum cDen aNum aDen bNum bDen grid = true)
    (hgrid_eq : grid = p0 :: ps)
    (hhead : (p0 : ℝ) / 1000 ≤ x)
    (hlast : (p0 :: ps).getLast? = some pLast)
    (hpLast : 0 < pLast)
    (hcut : (aNum * bDen * 2 * pLast + 1000 * bNum * aDen) ≤ aDen * bDen * 2 * pLast)
    (hz0 : 0 ≤ z) (hrK0 : 0 ≤ rK) (hrK1 : rK ≤ 1)
    (hrK : Real.exp (-((cNum : ℝ) / (cDen : ℝ)) * x) ≤ rK)
    (hz : z ≤ (aNum : ℝ) / (aDen : ℝ) + ((bNum : ℝ) / (bDen : ℝ)) / (2 * x)) :
    z * (1 - rK) ≤ 1 := by
  subst hgrid_eq
  exact checkGridNat_dispatch hcD haD hbD hgrid hhead hlast hpLast hcut hz0 hrK0 hrK1 hrK hz

/-- Verification grid for `0 < s ≤ 1 / 16` and `1 / 10 < α ≤ 1 / 8`. -/
@[expose] def grid00 : List ℕ :=
  [363, 500, 650, 800, 940, 1070, 1190, 1290, 1380, 1460, 1530, 1600, 1660,
   1720, 1770, 1820, 1870, 1920, 1970, 2030, 2090, 2160, 2250, 2370, 2540, 2850, 3190]
/-- Verification grid for `0 < s ≤ 1 / 16` and `1 / 8 < α ≤ 1 / 7`. -/
@[expose] def grid01 : List ℕ := [379, 530, 700, 890, 1090, 1290, 1510, 1760, 2090, 2650]
/-- Verification grid for `0 < s ≤ 1 / 16` and `1 / 7 < α ≤ 1 / 5`. -/
@[expose] def grid02 : List ℕ := [391, 540, 710, 900, 1110, 1340, 1620, 2030, 2390]
/-- Verification grid for `0 < s ≤ 1 / 16` and `1 / 5 < α ≤ 1 / 3`. -/
@[expose] def grid03 : List ℕ := [432, 590, 790, 1050, 1440, 1850]
/-- Verification grid for `0 < s ≤ 1 / 16` and `1 / 3 < α ≤ 1`. -/
@[expose] def grid04 : List ℕ := [533, 740, 1110]

/-- Verification grid for `1 / 16 < s ≤ 1 / 8` and `1 / 10 < α ≤ 1 / 8`. -/
@[expose] def grid10 : List ℕ :=
  [363, 440, 520, 600, 670, 740, 800, 860, 910, 960, 1010, 1050, 1090, 1130, 1160,
   1190, 1220, 1250, 1280, 1310, 1340, 1370, 1400, 1430, 1460, 1500, 1540, 1590,
   1640, 1710, 1800, 1930, 2150, 2570]
/-- Verification grid for `1 / 16 < s ≤ 1 / 8` and `1 / 8 < α ≤ 1 / 7`. -/
@[expose] def grid11 : List ℕ :=
  [379, 460, 550, 640, 730, 830, 930, 1030, 1140, 1260, 1400, 1580, 1870, 2250]
/-- Verification grid for `1 / 16 < s ≤ 1 / 8` and `1 / 7 < α ≤ 1 / 5`. -/
@[expose] def grid12 : List ℕ :=
  [391, 470, 560, 650, 740, 840, 950, 1070, 1210, 1390, 1660, 2080]
/-- Verification grid for `1 / 16 < s ≤ 1 / 8` and `1 / 5 < α ≤ 1 / 3`. -/
@[expose] def grid13 : List ℕ := [432, 520, 620, 740, 890, 1090, 1420, 1710]
/-- Verification grid for `1 / 16 < s ≤ 1 / 8` and `1 / 3 < α ≤ 1`. -/
@[expose] def grid14 : List ℕ := [533, 640, 810, 1150]

theorem checkGrid00 : checkGridNat 127 100 16 19 88 95 grid00 = true := by decide
theorem checkGrid01 : checkGridNat 32 25 64 79 72 79 grid01 = true := by decide
theorem checkGrid02 : checkGridNat 133 100 56 71 64 71 grid02 = true := by decide
theorem checkGrid03 : checkGridNat 71 50 8 11 48 55 grid03 = true := by decide
theorem checkGrid04 : checkGridNat 17 10 8 13 32 39 grid04 = true := by decide
theorem checkGrid10 : checkGridNat 147 100 75 94 44 47 grid10 = true := by decide
theorem checkGrid11 : checkGridNat 149 100 10 13 12 13 grid11 = true := by decide
theorem checkGrid12 : checkGridNat 77 50 3 4 32 35 grid12 = true := by decide
theorem checkGrid13 : checkGridNat 41 25 25 36 8 9 grid13 = true := by decide
theorem checkGrid14 : checkGridNat 49 25 45 76 16 19 grid14 = true := by decide

/-- Rational partition `(aLN, aLD, aHN, aHD)` of `(1 / 10, 1]` used for `1 / 8 < s ≤ 1 / 4`,
`2 ≤ K ≤ 14`. -/
def finiteAlphaList : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 10, 1, 7), (1, 7, 1, 4), (1, 4, 1, 2), (1, 2, 1, 1)]

theorem finiteAlphaList_def :
    finiteAlphaList = [(1, 10, 1, 7), (1, 7, 1, 4), (1, 4, 1, 2), (1, 2, 1, 1)] := by
  unfold finiteAlphaList; rfl

/-- Finite-box integer certificate for `(s_i, K, [a_L, a_H])`. -/
def checkFiniteTriple (i K aLN aLD aHN aHD : ℕ) : Bool :=
  let rD := 48 * (aHD + aHN) * (41 - i)
  let rN := rD - (7 + i) * (48 * aHD + 2 * aHN * (41 - i))
  let rhoD := 48 * aLD + 2 * aLN * (41 - i)
  let aN := (42 - i) * aLD
  let bN := 48 * (aLD + aLN)
  let xLD := 480 * aLD * aLD
  let xLN := max (48 * 3 * (aLD + aLN) * (aLD + aLN)) (K * (6 + i) * 10 * aLD * aLD)
  decide (K * (7 + i) * 10 * aLD * aLD ≤ 48 * 3 * (aLD + aLN) * (aLD + aLN)) ||
    decide (12 * (aLD + aLN) ≤ K * (6 + i) * aLN) ||
    decide ((aN * 2 * xLN + bN * xLD) * (rD ^ K - rN ^ K) ≤ rhoD * 2 * xLN * rD ^ K)

theorem checkFiniteTriple_def (i K aLN aLD aHN aHD : ℕ) :
    checkFiniteTriple i K aLN aLD aHN aHD =
      (let rD := 48 * (aHD + aHN) * (41 - i)
      let rN := rD - (7 + i) * (48 * aHD + 2 * aHN * (41 - i))
      let rhoD := 48 * aLD + 2 * aLN * (41 - i)
      let aN := (42 - i) * aLD
      let bN := 48 * (aLD + aLN)
      let xLD := 480 * aLD * aLD
      let xLN := max (48 * 3 * (aLD + aLN) * (aLD + aLN)) (K * (6 + i) * 10 * aLD * aLD)
      decide (K * (7 + i) * 10 * aLD * aLD ≤ 48 * 3 * (aLD + aLN) * (aLD + aLN)) ||
        decide (12 * (aLD + aLN) ≤ K * (6 + i) * aLN) ||
        decide ((aN * 2 * xLN + bN * xLD) * (rD ^ K - rN ^ K) ≤ rhoD * 2 * xLN * rD ^ K)) := by
  unfold checkFiniteTriple; rfl

theorem checkAllFinite_true :
    (List.range 6).all (fun i ↦
      (List.range 13).all (fun d ↦
        finiteAlphaList.all (fun (aLN, aLD, aHN, aHD) ↦
          checkFiniteTriple i (d + 2) aLN aLD aHN aHD))) = true := by
  decide

private lemma small_alpha_b_bound_case_quad {α s t c₁ c₂ : ℝ} (hα0 : 0 < α) (hs0 : 0 < s)
    (ht0 : 0 ≤ t) (hst_eq : s * t = 2 * α * (s * Real.log (2 / s)))
    (hc₁ : t ≤ c₁) (hc₂ : s * Real.log (2 / s) ≤ c₂)
    (hnum : 2 * (1 + c₁) * c₂ ≤ 15 / 11) :
    s * (t + t ^ 2) ≤ (15 / 11 : ℝ) * α := by
  have htt : t ^ 2 ≤ c₁ * t := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hc₁ ht0
  have hst1 : s * (t + t ^ 2) ≤ (1 + c₁) * (s * t) := by
    calc s * (t + t ^ 2) ≤ s * (t + c₁ * t) := mul_le_mul_of_nonneg_left (by linarith) hs0.le
      _ = (1 + c₁) * (s * t) := by ring
  have hst2 : s * t ≤ 2 * c₂ * α := by
    rw [hst_eq]
    have h1 : 2 * α * (s * Real.log (2 / s)) ≤ 2 * α * c₂ :=
      mul_le_mul_of_nonneg_left hc₂ (by positivity)
    linarith
  have hc1_nn : 0 ≤ 1 + c₁ := by linarith
  calc s * (t + t ^ 2) ≤ (1 + c₁) * (s * t) := hst1
    _ ≤ (1 + c₁) * (2 * c₂ * α) := mul_le_mul_of_nonneg_left hst2 hc1_nn
    _ = (2 * (1 + c₁) * c₂) * α := by ring
    _ ≤ (15 / 11 : ℝ) * α := mul_le_mul_of_nonneg_right hnum hα0.le

private lemma small_alpha_b_bound_case_c61 {α s t c₁ c₂ : ℝ} (hα0 : 0 < α) (hs0 : 0 < s)
    (ht0 : 0 ≤ t) (hst_eq : s * t = 2 * α * (s * Real.log (2 / s)))
    (hc₁ : t ≤ c₁) (hc₂ : s * Real.log (2 / s) ≤ c₂)
    (hnum : 2 * (1 + (61 / 100 : ℝ) * c₁) * c₂ ≤ 15 / 11) :
    s * (t + (61 / 100 : ℝ) * t ^ 2) ≤ (15 / 11 : ℝ) * α := by
  have htt : t ^ 2 ≤ c₁ * t := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hc₁ ht0
  have hst1 : s * (t + (61 / 100 : ℝ) * t ^ 2) ≤ (1 + (61 / 100 : ℝ) * c₁) * (s * t) := by
    have h1 : t + (61 / 100 : ℝ) * t ^ 2 ≤ (1 + (61 / 100 : ℝ) * c₁) * t := by linarith
    calc s * (t + (61 / 100 : ℝ) * t ^ 2)
        ≤ s * ((1 + (61 / 100 : ℝ) * c₁) * t) := mul_le_mul_of_nonneg_left h1 hs0.le
      _ = (1 + (61 / 100 : ℝ) * c₁) * (s * t) := by ring
  have hst2 : s * t ≤ 2 * c₂ * α := by
    rw [hst_eq]
    have h1 : 2 * α * (s * Real.log (2 / s)) ≤ 2 * α * c₂ :=
      mul_le_mul_of_nonneg_left hc₂ (by positivity)
    linarith
  have hc1_nn : 0 ≤ 1 + (61 / 100 : ℝ) * c₁ := by linarith
  calc s * (t + (61 / 100 : ℝ) * t ^ 2) ≤ (1 + (61 / 100 : ℝ) * c₁) * (s * t) := hst1
    _ ≤ (1 + (61 / 100 : ℝ) * c₁) * (2 * c₂ * α) := mul_le_mul_of_nonneg_left hst2 hc1_nn
    _ = (2 * (1 + (61 / 100 : ℝ) * c₁) * c₂) * α := by ring
    _ ≤ (15 / 11 : ℝ) * α := mul_le_mul_of_nonneg_right hnum hα0.le

private lemma log_s_le_seven_fifteenths {s : ℝ} (hs0 : 0 < s) (hs5 : s ≤ 1 / 5) :
    s * Real.log (2 / s) ≤ 7 / 15 := by
  have hlog10 : Real.log 10 ≤ 7 / 3 := by
    have hpow3 : (10 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
    have hlog3 : 3 * Real.log 10 ≤ 10 * Real.log 2 := by
      calc 3 * Real.log 10 = Real.log ((10 : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log ((2 : ℝ) ^ (10 : ℕ)) := Real.log_le_log (by norm_num) hpow3
        _ = 10 * Real.log 2 := by rw [Real.log_pow]; norm_num
    linarith [log_two_le_seven_tenths]
  have h5s_pos : (0 : ℝ) < 5 * s := by linarith
  have hlog_split : Real.log (2 / s) = Real.log 10 + Real.log (1 / (5 * s)) := by
    have hmul_eq : (10 : ℝ) * (1 / (5 * s)) = 2 / s := by
      rw [mul_one_div, div_eq_div_iff h5s_pos.ne' hs0.ne']
      ring
    rw [← Real.log_mul (by norm_num) (one_div_pos.mpr h5s_pos).ne', hmul_eq]
  have hlog_rem : Real.log (1 / (5 * s)) ≤ 1 / (5 * s) - 1 :=
    Real.log_le_sub_one_of_pos (one_div_pos.mpr h5s_pos)
  have hcomb : Real.log (2 / s) ≤ (7 / 3 : ℝ) + (1 / (5 * s) - 1) := by linarith
  have hs_mul : s * (1 / (5 * s)) = 1 / 5 := by
    rw [mul_one_div, div_eq_div_iff h5s_pos.ne' (by norm_num)]
    ring
  calc s * Real.log (2 / s)
      ≤ s * ((7 / 3 : ℝ) + (1 / (5 * s) - 1)) := mul_le_mul_of_nonneg_left hcomb hs0.le
    _ = (4 / 3 : ℝ) * s + s * (1 / (5 * s)) := by ring
    _ = (4 / 3 : ℝ) * s + 1 / 5 := by rw [hs_mul]
    _ ≤ (4 / 3 : ℝ) * (1 / 5) + 1 / 5 := by linarith
    _ = 7 / 15 := by norm_num

private lemma log_s_le_twenty_one_fortieths {s : ℝ} (hs0 : 0 < s) (hs4 : s ≤ 1 / 4) :
    s * Real.log (2 / s) ≤ 21 / 40 := by
  have hlog8 : Real.log 8 ≤ 21 / 10 := by
    have heq8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [heq8, Real.log_pow]; norm_num; linarith [log_two_le_seven_tenths]
  have h4s_pos : (0 : ℝ) < 4 * s := by linarith
  have hlog_split : Real.log (2 / s) = Real.log 8 + Real.log (1 / (4 * s)) := by
    have hmul_eq : (8 : ℝ) * (1 / (4 * s)) = 2 / s := by
      rw [mul_one_div, div_eq_div_iff h4s_pos.ne' hs0.ne']
      ring
    rw [← Real.log_mul (by norm_num) (one_div_pos.mpr h4s_pos).ne', hmul_eq]
  have hlog_rem : Real.log (1 / (4 * s)) ≤ 1 / (4 * s) - 1 :=
    Real.log_le_sub_one_of_pos (one_div_pos.mpr h4s_pos)
  have hcomb : Real.log (2 / s) ≤ (21 / 10 : ℝ) + (1 / (4 * s) - 1) := by linarith
  have hs_mul : s * (1 / (4 * s)) = 1 / 4 := by
    rw [mul_one_div, div_eq_div_iff h4s_pos.ne' (by norm_num)]
    ring
  calc s * Real.log (2 / s)
      ≤ s * ((21 / 10 : ℝ) + (1 / (4 * s) - 1)) := mul_le_mul_of_nonneg_left hcomb hs0.le
    _ = (11 / 10 : ℝ) * s + s * (1 / (4 * s)) := by ring
    _ = (11 / 10 : ℝ) * s + 1 / 4 := by rw [hs_mul]
    _ ≤ (11 / 10 : ℝ) * (1 / 4) + 1 / 4 := by linarith
    _ = 21 / 40 := by norm_num

private lemma small_alpha_b_bound_big_s {α s : ℝ} (hα0 : 0 < α) (hα_small : α ≤ 1 / 10)
    (hs0 : 0 < s) (hs_eighth : 1 / 8 < s) (hs1 : s ≤ 1 / 4) :
    s * Real.exp (2 * α * Real.log (2 / s)) ≤ 2 * α / (1 + α) + s / (1 + α) ^ 2 := by
  have h1α_pos : 0 < 1 + α := by linarith
  have h2s_pos : 0 < 2 / s := div_pos two_pos hs0
  have hlog_nonneg : 0 ≤ Real.log (2 / s) := Real.log_nonneg (by rw [le_div_iff₀ hs0]; linarith)
  set t := 2 * α * Real.log (2 / s)
  have ht_def : t = 2 * α * Real.log (2 / s) := rfl
  have ht0 : 0 ≤ t := mul_nonneg (mul_nonneg zero_le_two hα0.le) hlog_nonneg
  have hlog_ub8 : Real.log (2 / s) ≤ 14 / 5 := by
    have hlt : 2 / s ≤ (2 : ℝ) ^ (4 : ℕ) := by
      rw [div_le_iff₀ hs0]; norm_num at hs_eighth ⊢; linarith
    calc Real.log (2 / s) ≤ Real.log ((2 : ℝ) ^ (4 : ℕ)) := Real.log_le_log h2s_pos hlt
      _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 4 * (7 / 10) := by linarith [log_two_le_seven_tenths]
      _ = 14 / 5 := by norm_num
  have ht_ub56 : t ≤ 14 / 25 := by
    rw [ht_def, mul_assoc]
    have hmul := mul_le_mul (by linarith : 2 * α ≤ 1 / 5) hlog_ub8 hlog_nonneg (by norm_num)
    linarith
  have hexp_c4 : Real.exp t ≤ 1 + t + (61 / 100 : ℝ) * t ^ 2 :=
    exp_le_one_add_c61 ht0 ht_ub56
  have hrhs_ge : (15 / 11 : ℝ) ≤ 2 / (1 + α) - (2 + α) * s / (1 + α) ^ 2 := by
    have hid : 2 / (1 + α) - (2 + α) * s / (1 + α) ^ 2 =
        (1 / (1 + α)) * (2 - ((2 + α) / (1 + α)) * s) := by
      field_simp [h1α_pos.ne']
    have hratio : (2 + α) / (1 + α) ≤ 2 := by rw [div_le_iff₀ h1α_pos]; linarith
    have hinner : (3 / 2 : ℝ) ≤ 2 - ((2 + α) / (1 + α)) * s := by
      have h1 : ((2 + α) / (1 + α)) * s ≤ 2 * s := mul_le_mul_of_nonneg_right hratio hs0.le
      linarith
    have hinv : (10 / 11 : ℝ) ≤ 1 / (1 + α) := by rw [le_div_iff₀ h1α_pos]; linarith
    rw [hid]
    nlinarith
  have hsub : s - s / (1 + α) ^ 2 = α * ((2 + α) * s / (1 + α) ^ 2) := by
    field_simp [h1α_pos.ne']; ring
  have hident : 2 * α / (1 + α) = α * (2 / (1 + α)) := by ring
  have hst_eq : s * t = 2 * α * (s * Real.log (2 / s)) := by rw [ht_def]; ring
  have hquad : s * (t + (61 / 100 : ℝ) * t ^ 2) ≤ (15 / 11 : ℝ) * α := by
    by_cases hs_fifth : s ≤ 1 / 5
    · exact small_alpha_b_bound_case_c61 hα0 hs0 ht0 hst_eq ht_ub56
        (log_s_le_seven_fifteenths hs0 hs_fifth) (by norm_num)
    · push Not at hs_fifth
      have hlog_ub5 : Real.log (2 / s) ≤ 7 / 3 := by
        have hpow3 : (2 / s) ^ 3 ≤ (2 : ℝ) ^ (10 : ℕ) := by
          have h2s : 2 / s ≤ 10 := by rw [div_le_iff₀ hs0]; linarith
          calc (2 / s) ^ 3 ≤ 10 ^ 3 := pow_le_pow_left₀ h2s_pos.le h2s 3
            _ ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
        have hlog3 : 3 * Real.log (2 / s) ≤ 10 * Real.log 2 := by
          calc 3 * Real.log (2 / s) = Real.log ((2 / s) ^ 3) := by rw [Real.log_pow]; norm_num
            _ ≤ Real.log ((2 : ℝ) ^ (10 : ℕ)) := Real.log_le_log (pow_pos h2s_pos 3) hpow3
            _ = 10 * Real.log 2 := by rw [Real.log_pow]; norm_num
        linarith [log_two_le_seven_tenths]
      have ht_ub47 : t ≤ 7 / 15 := by
        rw [ht_def, mul_assoc]
        have hmul := mul_le_mul (by linarith : 2 * α ≤ 1 / 5) hlog_ub5 hlog_nonneg (by norm_num)
        linarith
      exact small_alpha_b_bound_case_c61 hα0 hs0 ht0 hst_eq ht_ub47
        (log_s_le_twenty_one_fortieths hs0 hs1) (by norm_num)
  have hmul : s * Real.exp t ≤ s + s * (t + (61 / 100 : ℝ) * t ^ 2) := by
    have h1 : s * Real.exp t ≤ s * (1 + t + (61 / 100 : ℝ) * t ^ 2) :=
      mul_le_mul_of_nonneg_left hexp_c4 hs0.le
    linarith
  nlinarith

private lemma log_s_le_four_nineteenths {s : ℝ} (hs0 : 0 < s) (hs_small : s ≤ 1 / 64) :
    s * Real.log (2 / s) ≤ 4 / 19 := by
  have h2s_pos : 0 < 2 / s := div_pos two_pos hs0
  have hlog_bd : Real.log (2 / s) ≤ 4 * (2 / s) ^ (1 / 4 : ℝ) := by
    have h1 : Real.log ((2 / s) ^ (1 / 4 : ℝ)) ≤ (2 / s) ^ (1 / 4 : ℝ) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2s_pos _)).trans (by linarith)
    rw [Real.log_rpow h2s_pos] at h1
    linarith
  have hpow4 : (2 / s) ^ (1 / 4 : ℝ) * s ≤ 1 / 19 := by
    have h1 : (2 / s) ^ (1 / 4 : ℝ) * s = (2 * s ^ 3) ^ (1 / 4 : ℝ) := by
      rw [Real.div_rpow two_pos.le hs0.le, Real.mul_rpow two_pos.le (pow_nonneg hs0.le 3),
        ← Real.rpow_natCast s 3, ← Real.rpow_mul hs0.le]
      have hexp : ((3 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 - 1 / 4 := by norm_num
      rw [hexp, Real.rpow_sub hs0, Real.rpow_one]
      ring
    rw [h1]
    have hle : 2 * s ^ 3 ≤ (1 / 19 : ℝ) ^ 4 := by
      have hs3 : s ^ 3 ≤ (1 / 64 : ℝ) ^ 3 := pow_le_pow_left₀ hs0.le hs_small 3
      linarith
    calc (2 * s ^ 3) ^ (1 / 4 : ℝ) ≤ ((1 / 19 : ℝ) ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hle (by norm_num)
      _ = 1 / 19 := by
          rw [← Real.rpow_natCast (1 / 19 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
          norm_num
  calc s * Real.log (2 / s) ≤ s * (4 * (2 / s) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_bd hs0.le
    _ = 4 * ((2 / s) ^ (1 / 4 : ℝ) * s) := by ring
    _ ≤ 4 * (1 / 19) := by linarith
    _ = 4 / 19 := by norm_num

private lemma small_alpha_b_bound_small_s {α s : ℝ} (hα0 : 0 < α) (hα_small : α ≤ 1 / 10)
    (hs0 : 0 < s) (hs_eighth : s ≤ 1 / 8)
    (ht_le : 2 * α * Real.log (2 / s) ≤ 9 / 10) :
    s * Real.exp (2 * α * Real.log (2 / s)) ≤ 2 * α / (1 + α) + s / (1 + α) ^ 2 := by
  have h1α_pos : 0 < 1 + α := by linarith
  have h2s_pos : 0 < 2 / s := div_pos two_pos hs0
  have hlog_nonneg : 0 ≤ Real.log (2 / s) := Real.log_nonneg (by rw [le_div_iff₀ hs0]; linarith)
  set t := 2 * α * Real.log (2 / s)
  have ht_def : t = 2 * α * Real.log (2 / s) := rfl
  have ht0 : 0 ≤ t := mul_nonneg (mul_nonneg zero_le_two hα0.le) hlog_nonneg
  have hrhs_ge : (15 / 11 : ℝ) ≤ 2 / (1 + α) - (2 + α) * s / (1 + α) ^ 2 := by
    have hid : 2 / (1 + α) - (2 + α) * s / (1 + α) ^ 2 =
        (1 / (1 + α)) * (2 - ((2 + α) / (1 + α)) * s) := by
      field_simp [h1α_pos.ne']
    have hratio : (2 + α) / (1 + α) ≤ 2 := by rw [div_le_iff₀ h1α_pos]; linarith
    have hinner : (3 / 2 : ℝ) ≤ 2 - ((2 + α) / (1 + α)) * s := by
      have h1 : ((2 + α) / (1 + α)) * s ≤ 2 * s := mul_le_mul_of_nonneg_right hratio hs0.le
      linarith
    have hinv : (10 / 11 : ℝ) ≤ 1 / (1 + α) := by rw [le_div_iff₀ h1α_pos]; linarith
    rw [hid]
    nlinarith
  have hsub : s - s / (1 + α) ^ 2 = α * ((2 + α) * s / (1 + α) ^ 2) := by
    field_simp [h1α_pos.ne']; ring
  have hident : 2 * α / (1 + α) = α * (2 / (1 + α)) := by ring
  have hst_eq : s * t = 2 * α * (s * Real.log (2 / s)) := by rw [ht_def]; ring
  have hexp_t : Real.exp t ≤ 1 + t + t ^ 2 := exp_le_one_add_quad ht0 ht_le
  have hquad : s * (t + t ^ 2) ≤ (15 / 11 : ℝ) * α := by
    by_cases hs_small : s ≤ 1 / 64
    · exact small_alpha_b_bound_case_quad hα0 hs0 ht0 hst_eq ht_le
        (log_s_le_four_nineteenths hs0 hs_small) (by norm_num)
    · push Not at hs_small
      by_cases hs_32 : s ≤ 1 / 32
      · have hlog_ub : Real.log (2 / s) ≤ 49 / 10 := by
          have hlt : 2 / s ≤ (2 : ℝ) ^ (7 : ℕ) := by
            rw [div_le_iff₀ hs0]; norm_num at hs_small ⊢; linarith
          calc Real.log (2 / s) ≤ Real.log ((2 : ℝ) ^ (7 : ℕ)) := Real.log_le_log h2s_pos hlt
            _ = 7 * Real.log 2 := by rw [Real.log_pow]; norm_num
            _ ≤ 7 * (7 / 10) := by linarith [log_two_le_seven_tenths]
            _ = 49 / 10 := by norm_num
        exact small_alpha_b_bound_case_quad hα0 hs0 ht0 hst_eq ht_le
          (mul_le_mul hs_32 hlog_ub hlog_nonneg (by norm_num)) (by norm_num)
      · push Not at hs_32
        by_cases hs_sixteenth : s ≤ 1 / 16
        · have hlog_ub : Real.log (2 / s) ≤ 21 / 5 := by
            have hlt : 2 / s ≤ (2 : ℝ) ^ (6 : ℕ) := by
              rw [div_le_iff₀ hs0]; norm_num at hs_32 ⊢; linarith
            calc Real.log (2 / s) ≤ Real.log ((2 : ℝ) ^ (6 : ℕ)) := Real.log_le_log h2s_pos hlt
              _ = 6 * Real.log 2 := by rw [Real.log_pow]; norm_num
              _ ≤ 6 * (7 / 10) := by linarith [log_two_le_seven_tenths]
              _ = 21 / 5 := by norm_num
          have ht_ub : t ≤ 21 / 25 := by
            rw [ht_def, mul_assoc]
            have hmul := mul_le_mul (by linarith : 2 * α ≤ 1 / 5) hlog_ub hlog_nonneg (by norm_num)
            linarith
          exact small_alpha_b_bound_case_quad hα0 hs0 ht0 hst_eq ht_ub
            (mul_le_mul hs_sixteenth hlog_ub hlog_nonneg (by norm_num)) (by norm_num)
        · push Not at hs_sixteenth
          by_cases hs_tenth : s ≤ 1 / 10
          · have hlog_ub : Real.log (2 / s) ≤ 7 / 2 := by
              have hlt : 2 / s ≤ (2 : ℝ) ^ (5 : ℕ) := by
                rw [div_le_iff₀ hs0]; norm_num at hs_sixteenth ⊢; linarith
              calc Real.log (2 / s) ≤ Real.log ((2 : ℝ) ^ (5 : ℕ)) := Real.log_le_log h2s_pos hlt
                _ = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
                _ ≤ 5 * (7 / 10) := by linarith [log_two_le_seven_tenths]
                _ = 7 / 2 := by norm_num
            have ht_ub : t ≤ 7 / 10 := by
              rw [ht_def, mul_assoc]
              have hmul := mul_le_mul (by linarith : 2 * α ≤ 1 / 5) hlog_ub hlog_nonneg
                (by norm_num)
              linarith
            exact small_alpha_b_bound_case_quad hα0 hs0 ht0 hst_eq ht_ub
              (mul_le_mul hs_tenth hlog_ub hlog_nonneg (by norm_num)) (by norm_num)
          · push Not at hs_tenth
            have hlog_ub : Real.log (2 / s) ≤ 63 / 20 := by
              have hsq : (2 / s) ^ 2 ≤ (2 : ℝ) ^ (9 : ℕ) := by
                have h2s_le : 2 / s ≤ 20 := by rw [div_le_iff₀ hs0]; linarith
                calc (2 / s) ^ 2 ≤ 20 ^ 2 := pow_le_pow_left₀ h2s_pos.le h2s_le 2
                  _ ≤ (2 : ℝ) ^ (9 : ℕ) := by norm_num
              have hlog2 : 2 * Real.log (2 / s) ≤ 9 * Real.log 2 := by
                calc 2 * Real.log (2 / s) = Real.log ((2 / s) ^ 2) := by
                      rw [Real.log_pow]; norm_num
                  _ ≤ Real.log ((2 : ℝ) ^ (9 : ℕ)) :=
                      Real.log_le_log (sq_pos_of_pos h2s_pos) hsq
                  _ = 9 * Real.log 2 := by rw [Real.log_pow]; norm_num
              linarith [log_two_le_seven_tenths]
            have ht_ub : t ≤ 63 / 100 := by
              rw [ht_def]
              nlinarith
            exact small_alpha_b_bound_case_quad hα0 hs0 ht0 hst_eq ht_ub
              (mul_le_mul hs_eighth hlog_ub hlog_nonneg (by norm_num)) (by norm_num)
  have hmul : s * Real.exp t ≤ s + s * (t + t ^ 2) := by
    have h1 : s * Real.exp t ≤ s * (1 + t + t ^ 2) :=
      mul_le_mul_of_nonneg_left hexp_t hs0.le
    linarith
  nlinarith

/-- Small-exponent one-step threshold bound: for `0 < α ≤ 1 / 10` and `0 < s ≤ 1 / 4`,
`2 ^ (2 * α) * s ^ (2 * (1 - α)) ≤ (2 * α / (1 + α)) * s + s ^ 2 / (1 + α) ^ 2`. -/
theorem small_alpha_b_bound {α s : ℝ} (hα0 : 0 < α) (hα_small : α ≤ 1 / 10)
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 4) :
    (2 : ℝ) ^ (2 * α) * s ^ (2 * (1 - α)) ≤
      (2 * α / (1 + α)) * s + s ^ 2 / (1 + α) ^ 2 := by
  have h1α_pos : 0 < 1 + α := by linarith
  have h2s_pos : 0 < 2 / s := div_pos two_pos hs0
  have hlog_nonneg : 0 ≤ Real.log (2 / s) := Real.log_nonneg (by rw [le_div_iff₀ hs0]; linarith)
  suffices hdiv : (2 : ℝ) ^ (2 * α) * s ^ (1 - 2 * α) ≤
      2 * α / (1 + α) + s / (1 + α) ^ 2 by
    have hmul := mul_le_mul_of_nonneg_left hdiv hs0.le
    have hlhs : s * ((2 : ℝ) ^ (2 * α) * s ^ (1 - 2 * α)) =
        (2 : ℝ) ^ (2 * α) * s ^ (2 * (1 - α)) := by
      have hexp : (2 * (1 - α) : ℝ) = 1 + (1 - 2 * α) := by ring
      rw [hexp, Real.rpow_add hs0 1 (1 - 2 * α), Real.rpow_one]
      ring
    have hrhs : s * (2 * α / (1 + α) + s / (1 + α) ^ 2) =
        (2 * α / (1 + α)) * s + s ^ 2 / (1 + α) ^ 2 := by ring
    linarith
  have heq : (2 : ℝ) ^ (2 * α) * s ^ (1 - 2 * α) =
      s * Real.exp (2 * α * Real.log (2 / s)) := by
    have hs_exp : s = Real.exp (Real.log s) := (Real.exp_log hs0).symm
    calc (2 : ℝ) ^ (2 * α) * s ^ (1 - 2 * α)
        = Real.exp (Real.log 2 * (2 * α)) * Real.exp (Real.log s * (1 - 2 * α)) := by
            rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hs0]
      _ = Real.exp (Real.log 2 * (2 * α) + Real.log s * (1 - 2 * α)) :=
            (Real.exp_add _ _).symm
      _ = Real.exp (Real.log s + 2 * α * (Real.log 2 - Real.log s)) := by
            congr 1; ring
      _ = Real.exp (Real.log s) * Real.exp (2 * α * Real.log (2 / s)) := by
            rw [Real.log_div two_ne_zero hs0.ne', Real.exp_add]
      _ = s * Real.exp (2 * α * Real.log (2 / s)) := by
            rw [← hs_exp]
  rw [heq]
  set t := 2 * α * Real.log (2 / s)
  have ht_def : t = 2 * α * Real.log (2 / s) := rfl
  clear_value t
  have ht0 : 0 ≤ t := by rw [ht_def]; positivity
  by_cases ht_gt : 9 / 10 < t
  · set u := (1 - 2 * α) * Real.log (2 / s)
    have h12α : (4 / 5 : ℝ) ≤ 1 - 2 * α := by linarith
    have hlog_gt : 9 / (20 * α) < Real.log (2 / s) := by
      rw [div_lt_iff₀ (by positivity)]
      rw [ht_def] at ht_gt
      linarith
    have hu_ge : 9 / (25 * α) ≤ u := by
      have h1 : (4 / 5 : ℝ) * (9 / (20 * α)) ≤ (1 - 2 * α) * Real.log (2 / s) :=
        mul_le_mul h12α hlog_gt.le (by positivity) (by linarith)
      have h2 : (4 / 5 : ℝ) * (9 / (20 * α)) = 9 / (25 * α) := by field_simp [hα0.ne']; ring
      linarith
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
    have hexp_u : s * Real.exp t = 2 * Real.exp (-u) := by
      have hlog_eq : s = 2 * Real.exp (-Real.log (2 / s)) := by
        rw [Real.exp_neg, Real.exp_log h2s_pos]
        field_simp [hs0.ne']
      nth_rw 1 [hlog_eq]
      rw [mul_assoc, ← Real.exp_add, ht_def]
      congr 2
      change -Real.log (2 / s) + 2 * α * Real.log (2 / s) = -((1 - 2 * α) * Real.log (2 / s))
      ring
    rw [hexp_u]
    have halpha_frac : (20 / 11 : ℝ) * α ≤ 2 * α / (1 + α) := by
      rw [le_div_iff₀ h1α_pos]; nlinarith
    have hs_nn : 0 ≤ s / (1 + α) ^ 2 := by positivity
    by_cases hα_tiny : α ≤ 1 / 12
    · have htaylor := Real.sum_le_exp_of_nonneg hu_pos.le 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        Nat.cast_one, pow_zero, pow_one] at htaylor
      have hu4 : u ^ 4 / 24 ≤ Real.exp u := by
        have hpos_terms : 0 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by positivity
        linarith
      have hexp_neg : Real.exp (-u) ≤ 24 / u ^ 4 := by
        rw [Real.exp_neg, ← one_div]
        have hu4_pos : 0 < u ^ 4 / 24 := by positivity
        exact (one_div_le_one_div_of_le hu4_pos hu4).trans_eq (one_div_div _ _)
      have hu4_ge : (9 / (25 * α)) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by positivity) hu_ge 4
      have hbound1 : 2 * Real.exp (-u) ≤ 48 * (25 * α / 9) ^ 4 := by
        have h1 : 24 / u ^ 4 ≤ 24 / (9 / (25 * α)) ^ 4 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hu4_ge
        have h2 : 24 / (9 / (25 * α)) ^ 4 = 24 * (25 * α / 9) ^ 4 := by
          field_simp [hα0.ne']
        linarith
      have hα4 : (25 * α / 9) ^ 4 ≤ (25 / 108 : ℝ) ^ 3 * (25 * α / 9) := by
        have hle : 25 * α / 9 ≤ 25 / 108 := by linarith
        have hpow3 : (25 * α / 9) ^ 3 ≤ (25 / 108 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hle 3
        calc (25 * α / 9) ^ 4 = (25 * α / 9) ^ 3 * (25 * α / 9) := by ring
          _ ≤ (25 / 108 : ℝ) ^ 3 * (25 * α / 9) := mul_le_mul_of_nonneg_right hpow3 (by positivity)
      linarith
    · push Not at hα_tiny
      have hu_ge72 : 7 / 2 ≤ u := by
        have h1 : 9 ≤ u * (25 * α) := (div_le_iff₀ (by positivity : (0 : ℝ) < 25 * α)).mp hu_ge
        nlinarith
      have hexp_ge32 : (32 : ℝ) ≤ Real.exp u := by
        have h5 : (2 : ℝ) ^ (5 : ℕ) ≤ Real.exp (7 / 2 : ℝ) := by
          have heq : (7 / 2 : ℝ) = ((5 : ℕ) : ℝ) * (7 / 10 : ℝ) := by norm_num
          rw [heq, Real.exp_nat_mul]
          exact pow_le_pow_left₀ zero_le_two two_le_exp_seven_tenths 5
        have hmono : Real.exp (7 / 2 : ℝ) ≤ Real.exp u := Real.exp_le_exp.mpr hu_ge72
        norm_num at h5
        linarith
      have hexp_neg : 2 * Real.exp (-u) ≤ 1 / 16 := by
        rw [Real.exp_neg, ← one_div]
        have hinv : 1 / Real.exp u ≤ 1 / 32 :=
          one_div_le_one_div_of_le (by norm_num) hexp_ge32
        linarith
      linarith
  · push Not at ht_gt
    rw [ht_def]
    rw [ht_def] at ht_gt
    by_cases hs_eighth : s ≤ 1 / 8
    · exact small_alpha_b_bound_small_s hα0 hα_small hs0 hs_eighth ht_gt
    · push Not at hs_eighth
      exact small_alpha_b_bound_big_s hα0 hα_small hs0 hs_eighth hs1

/-- Box monotonicity bound for the fixed point `z_fp` over `[s₀, s₁] × [a₀, α]`. -/
theorem zfp_upper_bounds {α s b_s : ℝ}
    {s₀ a₀ s₁ aN aD bN bD ρ : ℝ}
    (ha₀ : a₀ ≤ α) (hs₁ : s ≤ s₁) (hs₁_le1 : s₁ ≤ 1) (hs0 : 0 < s) (hs_lt1 : s < 1)
    (h1α_pos : 0 < 1 + α) (h1_2a_pos : 0 < 1 + 2 * α - 2 * α * s)
    (hb_s : 0 ≤ b_s)
    (haD : aN / aD = (1 - s₀) / ρ) (hbD : bN / bD = (1 + a₀) / ρ)
    (hρ : ρ = 1 + 2 * a₀ * (1 - s₁)) (hρ_pos : 0 < ρ)
    (hs₀ : s₀ ≤ s) (ha_pos : 0 < a₀) :
    ((1 - s) * (1 + α - α * s) / (1 + α) + (1 + α - α * s) * b_s) / (1 + 2 * α - 2 * α * s) ≤
      aN / aD + (bN / bD) * b_s := by
  have h1as_le : 1 + α - α * s ≤ 1 + α := by nlinarith [hs0.le]
  have h1_s_le : (1 - s) * (1 + α - α * s) / (1 + α) ≤ 1 - s₀ := by
    have hdiv1 : (1 + α - α * s) / (1 + α) ≤ 1 := (div_le_one h1α_pos).mpr h1as_le
    calc (1 - s) * (1 + α - α * s) / (1 + α)
        = (1 - s) * ((1 + α - α * s) / (1 + α)) := by ring
      _ ≤ (1 - s) * 1 := mul_le_mul_of_nonneg_left hdiv1 (sub_nonneg.mpr hs_lt1.le)
      _ ≤ 1 - s₀ := by linarith
  have hρ_le : ρ ≤ 1 + 2 * α - 2 * α * s := by
    rw [hρ]
    have h1 : a₀ * (1 - s₁) ≤ α * (1 - s) :=
      mul_le_mul ha₀ (by linarith) (by linarith) (by linarith)
    linarith
  have hterm1 : (1 - s) * (1 + α - α * s) / (1 + α) / (1 + 2 * α - 2 * α * s) ≤ aN / aD := by
    rw [haD]
    have h1s0_nn : 0 ≤ 1 - s₀ := by linarith
    exact div_le_div₀ h1s0_nn h1_s_le hρ_pos hρ_le
  have hterm2_coeff : (1 + α - α * s) / (1 + 2 * α - 2 * α * s) ≤ bN / bD := by
    rw [hbD, div_le_div_iff₀ h1_2a_pos hρ_pos, hρ]
    have hdiff :
        (1 + a₀) * (1 + 2 * α - 2 * α * s) - (1 + α - α * s) * (1 + 2 * a₀ * (1 - s₁)) =
          (α * (1 - s) - a₀ * (1 - s₁)) +
            a₀ * s₁ + 2 * a₀ * α * (1 - s) * s₁ := by
      ring
    have h1 : 0 ≤ α * (1 - s) - a₀ * (1 - s₁) := by
      have : a₀ * (1 - s₁) ≤ α * (1 - s) :=
        mul_le_mul ha₀ (by linarith) (by linarith) (by linarith)
      linarith
    have hs1_nn : 0 ≤ s₁ := hs0.le.trans hs₁
    have h2 : 0 ≤ a₀ * s₁ := mul_nonneg ha_pos.le hs1_nn
    have h3 : 0 ≤ 2 * a₀ * α * (1 - s) * s₁ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) hs1_nn
    linarith
  have hterm2 : (1 + α - α * s) * b_s / (1 + 2 * α - 2 * α * s) ≤ (bN / bD) * b_s := by
    calc (1 + α - α * s) * b_s / (1 + 2 * α - 2 * α * s)
        = ((1 + α - α * s) / (1 + 2 * α - 2 * α * s)) * b_s := by ring
      _ ≤ (bN / bD) * b_s := mul_le_mul_of_nonneg_right hterm2_coeff hb_s
  rw [add_div]
  linarith

end ScalarBounds

end Papers.arxiv_2505_03506
