module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "A diffusion model
   of surface soil pollution based on planar finite-velocity stochastic motion with random
   lifetime", arXiv:2511.08116, https://arxiv.org/abs/2511.08116v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08116.PBMUnitIntegral

/-!
# Base Cases `k = 0` and `k = 1` for the Unit-Interval Laplace–Hypergeometric Identity

This module proves `lightUnitIntegral k α z = lightUnitClosed k α z` for `k = 0` and `k = 1`,
first for `0 < α < 1` via binomial/exponential series expansion and Fubini–Tonelli interchange, and
then for all `0 < α` (`α ∉ ℤ`) by parametric differentiation `∂_z` induction in `α ↦ α + 1`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Real Nat Interval

namespace Papers.arxiv_2511_08116

private lemma generalizedHypergeometric1F2_zero_left (b c w : ℝ) :
    generalizedHypergeometric1F2 0 b c w = 1 := by
  rw [generalizedHypergeometric1F2_def, tsum_eq_single 0]
  · simp
  · intro m hm
    have hev : (ascPochhammer ℝ m).eval 0 = 0 := by
      rcases Nat.exists_eq_succ_of_ne_zero hm with ⟨k, rfl⟩
      rw [ascPochhammer_succ_eval]
      simp; omega
    simp [hev]

private lemma lightUnit_zero_of_lt_one {alpha z : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (hz : 0 < z) :
    lightUnitIntegral 0 alpha z = lightUnitClosed 0 alpha z := by
  let G : ℕ → ℝ → ℝ := fun n u ↦
    ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) *
      (u ^ (alpha - 2 - 2 * (n : ℝ)) * Real.exp (-z * u))
  have hG_meas : ∀ n : ℕ, Measurable (G n) := fun _ ↦ by fun_prop
  have hG_nonneg : ∀ n : ℕ, ∀ u ∈ Ioi (1 : ℝ), 0 ≤ G n u := fun n u hu ↦ by
    dsimp only [G]
    have hu_pos : 0 < u := zero_lt_one.trans hu
    have hap := ascPochhammer_one_half_pos n
    positivity
  have hG_sum : ∀ u ∈ Ioi (1 : ℝ),
      HasSum (fun n : ℕ ↦ G n u)
        (u ^ (alpha - 2) * Real.exp (-z * u) * (1 - u ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ))) := by
    intro u (hu : 1 < u)
    have hu_pos : 0 < u := zero_lt_one.trans hu
    have ht0 : 0 ≤ u ^ (-2 : ℝ) := Real.rpow_nonneg hu_pos.le _
    have ht1 : u ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hu (by norm_num)
    have hs := (hasSum_one_sub_rpow_neg_one_half ht0 ht1).mul_left
      (u ^ (alpha - 2) * Real.exp (-z * u))
    refine hs.congr_fun fun n ↦ ?_
    dsimp only [G]
    rw [← Real.rpow_natCast (u ^ (-2 : ℝ)) n, ← Real.rpow_mul hu_pos.le]
    have hpow : u ^ (alpha - 2) * u ^ (-2 * (n : ℝ)) = u ^ (alpha - 2 - 2 * (n : ℝ)) := by
      rw [← Real.rpow_add hu_pos]; congr 1; ring
    symm
    calc u ^ (alpha - 2) * Real.exp (-z * u) *
            (((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) * u ^ (-2 * (n : ℝ)))
        = ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) *
            ((u ^ (alpha - 2) * u ^ (-2 * (n : ℝ))) * Real.exp (-z * u)) := by ring
      _ = ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) *
            (u ^ (alpha - 2 - 2 * (n : ℝ)) * Real.exp (-z * u)) := by rw [hpow]
  have hG_sum' : ∀ u ∈ Ioi (1 : ℝ),
      HasSum (fun n : ℕ ↦ G n u)
        (u ^ (alpha - 1) * Real.exp (-z * u) * (u ^ 2 - 1) ^ ((((0 : ℕ) : ℝ) - 1) / 2)) := by
    intro u (hu : 1 < u)
    have hu_pos : 0 < u := zero_lt_one.trans hu
    have hrad : (u ^ 2 - 1) ^ ((((0 : ℕ) : ℝ) - 1) / 2) =
        u ^ (-1 : ℝ) * (1 - u ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      have heq : u ^ 2 - 1 = u ^ (2 : ℝ) * (1 - u ^ (-2 : ℝ)) := by
        rw [mul_sub, mul_one, ← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero, Real.rpow_two]
      have h1u : 0 < 1 - u ^ (-2 : ℝ) := by
        have : u ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hu (by norm_num)
        linarith
      rw [show (((0 : ℕ) : ℝ) - 1) / 2 = -(1 / 2 : ℝ) by norm_num,
        heq, Real.mul_rpow (Real.rpow_pos_of_pos hu_pos _).le h1u.le,
        ← Real.rpow_mul hu_pos.le]
      congr 2; ring
    have hupow : u ^ (alpha - 1) = u ^ (alpha - 2) * u ^ (1 : ℝ) := by
      rw [← Real.rpow_add hu_pos]; congr 1; ring
    have hu1 : u ^ (1 : ℝ) * u ^ (-1 : ℝ) = 1 := by
      rw [← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero]
    convert hG_sum u hu using 1
    rw [hrad, hupow]
    calc u ^ (alpha - 2) * u ^ (1 : ℝ) * Real.exp (-z * u) *
            (u ^ (-1 : ℝ) * (1 - u ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)))
        = u ^ (alpha - 2) * (u ^ (1 : ℝ) * u ^ (-1 : ℝ)) * Real.exp (-z * u) *
            (1 - u ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by ring
      _ = u ^ (alpha - 2) * Real.exp (-z * u) * (1 - u ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
          rw [hu1, mul_one]
  have hton := hasSum_integral_of_nonneg_le (μ := volume.restrict (Ioi (1 : ℝ)))
    hG_meas (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioi (hG_nonneg n))
    (ae_restrict_of_forall_mem measurableSet_Ioi hG_sum')
    (integrableOn_lightUnit 0 halpha0 hz)
  have hint_G : ∀ n : ℕ, (∫ u in Ioi (1 : ℝ), G n u) =
      ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) *
        (z ^ (2 * (n : ℝ) + 1 - alpha) * Real.Gamma (alpha - 1 - 2 * (n : ℝ))) +
      ∑' m : ℕ,
        ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) *
          (((-z) ^ m / m.factorial) / (2 * (n : ℝ) + 1 - alpha - (m : ℝ))) := by
    intro n
    dsimp only [G]
    rw [integral_const_mul, integral_Ioi_one_rpow_mul_exp_neg_of_unit halpha0 halpha1 hz n,
      mul_add, ← tsum_mul_left]
  simp_rw [hint_G] at hton
  let A : ℕ → ℝ := fun n ↦
    ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) *
      (z ^ (2 * (n : ℝ) + 1 - alpha) * Real.Gamma (alpha - 1 - 2 * (n : ℝ)))
  let C : ℕ × ℕ → ℝ := fun p ↦
    ((ascPochhammer ℝ p.1).eval (1 / 2) / p.1.factorial) *
      (((-z) ^ p.2 / p.2.factorial) / (2 * (p.1 : ℝ) + 1 - alpha - (p.2 : ℝ)))
  have hA_eq : ∀ n : ℕ, A n =
      z ^ (1 - alpha) * Real.Gamma (alpha - 1) *
        (((ascPochhammer ℝ n).eval (1 / 2) /
          ((ascPochhammer ℝ n).eval (-((alpha - 2) / 2)) *
            (ascPochhammer ℝ n).eval (-((alpha - 3) / 2)))) *
          ((z ^ 2 / 4) ^ n / n.factorial)) := by
    intro n
    dsimp only [A]
    have hx : ∀ r : ℕ, (alpha - 1) - (r : ℝ) ≠ 0 := fun r hr ↦ by
      rcases r with _ | r
      · simp at hr; linarith
      · have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
        linarith
    rw [gamma_sub_two_mul_eq (alpha - 1) hx n]
    have hzpow : z ^ (2 * (n : ℝ) + 1 - alpha) =
        z ^ (1 - alpha) * (z ^ 2 / 4) ^ n * (4 : ℝ) ^ n := by
      have h4n : (z ^ 2 / 4) ^ n * (4 : ℝ) ^ n = z ^ (2 * (n : ℝ)) := by
        rw [div_pow, div_mul_cancel₀ _ (by positivity : (4 : ℝ) ^ n ≠ 0), ← pow_mul,
          ← Real.rpow_natCast z (2 * n), Nat.cast_mul, Nat.cast_ofNat]
      rw [mul_assoc (z ^ (1 - alpha)), h4n, ← Real.rpow_add hz]
      congr 1; ring
    rw [hzpow, show (alpha - 1 - 1) / 2 = (alpha - 2) / 2 by ring,
      show (alpha - 1 - 2) / 2 = (alpha - 3) / 2 by ring]
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hfact : (n.factorial : ℝ) ≠ 0 := by positivity
    have ha1 : (ascPochhammer ℝ n).eval (-((alpha - 2) / 2)) ≠ 0 := by
      refine ascPochhammer_eval_ne_zero_of_forall (fun m hm ↦ ?_) n
      linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
    have ha2 : (ascPochhammer ℝ n).eval (-((alpha - 3) / 2)) ≠ 0 := by
      refine ascPochhammer_eval_ne_zero_of_forall (fun m hm ↦ ?_) n
      linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
    field_simp [h4, hfact, ha1, ha2]
  have hA_sum : HasSum A
      (z ^ (1 - alpha) * Real.Gamma (alpha - 1) *
        generalizedHypergeometric1F2 (1 / 2) (-((alpha - 2) / 2)) (-((alpha - 3) / 2))
          (z ^ 2 / 4)) := by
    have hfun : A = fun n : ℕ ↦
        z ^ (1 - alpha) * Real.Gamma (alpha - 1) *
          (((ascPochhammer ℝ n).eval (1 / 2) /
            ((ascPochhammer ℝ n).eval (-((alpha - 2) / 2)) *
              (ascPochhammer ℝ n).eval (-((alpha - 3) / 2)))) *
            ((z ^ 2 / 4) ^ n / n.factorial)) := funext hA_eq
    rw [hfun]
    have hs := summable_generalizedHypergeometric1F2 (1 / 2)
      (eta := -((alpha - 2) / 2)) (zeta := -((alpha - 3) / 2))
      (fun m hm ↦ by linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m])
      (fun m hm ↦ by linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]) (z ^ 2 / 4)
    rw [generalizedHypergeometric1F2_def, ← tsum_mul_left]
    exact (hs.mul_left (z ^ (1 - alpha) * Real.Gamma (alpha - 1))).hasSum
  have hC_sum : Summable C := by
    let c : ℝ := min (1 - alpha) alpha
    have hc_pos : 0 < c := lt_min (by linarith) halpha0
    have hs1 : Summable fun p : ℕ × ℕ ↦
        (1 - alpha)⁻¹ *
          (((ascPochhammer ℝ p.1).eval (1 / 2) / p.1.factorial) / ((p.1 : ℝ) + 1)) *
          (z ^ p.2 / p.2.factorial) := by
      have hf := (hasSum_beta_one_half_inv_add one_pos).summable
      have hg := (real_hasSum_exp z).summable
      simpa [mul_assoc] using (hf.mul_of_nonneg hg
        (fun n ↦ by have := ascPochhammer_one_half_pos n; positivity)
        (fun m ↦ by positivity)).mul_left (1 - alpha)⁻¹
    have hs2 : Summable fun p : ℕ × ℕ ↦
        c⁻¹ * (1 / 2 : ℝ) ^ p.1 * ((2 * z) ^ p.2 / p.2.factorial) := by
      have hf : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hg := (real_hasSum_exp (2 * z)).summable
      simpa [mul_assoc] using (hf.mul_of_nonneg hg
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left c⁻¹
    refine Summable.of_norm_bounded (hs1.add hs2) fun p ↦ ?_
    rcases p with ⟨n, m⟩
    dsimp only [C]
    have hap_pos : 0 < (ascPochhammer ℝ n).eval (1 / 2) / n.factorial := by
      have := ascPochhammer_one_half_pos n; positivity
    have hap_le : (ascPochhammer ℝ n).eval (1 / 2) / n.factorial ≤ 1 :=
      ascPochhammer_one_half_div_fact_le_one n
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_div, abs_div, abs_pow, abs_neg,
      abs_of_pos (ascPochhammer_one_half_pos n),
      abs_of_pos (by positivity : (0 : ℝ) < n.factorial),
      abs_of_pos hz, abs_of_pos (by positivity : (0 : ℝ) < m.factorial)]
    rcases le_or_gt m n with hmn | hnm
    · have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      have hden_ge : (1 - alpha) * ((n : ℝ) + 1) ≤ |2 * (n : ℝ) + 1 - alpha - (m : ℝ)| := by
        have hpos : 0 < 2 * (n : ℝ) + 1 - alpha - (m : ℝ) := by linarith
        rw [abs_of_pos hpos]; nlinarith
      have hterm1 : ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) *
          ((z ^ m / m.factorial) / |2 * (n : ℝ) + 1 - alpha - (m : ℝ)|) ≤
          (1 - alpha)⁻¹ *
            (((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) / ((n : ℝ) + 1)) *
            (z ^ m / m.factorial) := by
        calc ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) *
              ((z ^ m / m.factorial) / |2 * (n : ℝ) + 1 - alpha - (m : ℝ)|)
            ≤ ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) *
                ((z ^ m / m.factorial) / ((1 - alpha) * ((n : ℝ) + 1))) := by gcongr
          _ = (1 - alpha)⁻¹ *
                (((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) / ((n : ℝ) + 1)) *
                (z ^ m / m.factorial) := by
              have h1a : 1 - alpha ≠ 0 := by linarith
              have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
              field_simp [h1a, hn1]
      linarith [show 0 ≤ c⁻¹ * (1 / 2 : ℝ) ^ n * ((2 * z) ^ m / m.factorial) by positivity]
    · have hden_ge : c ≤ |2 * (n : ℝ) + 1 - alpha - (m : ℝ)| := by
        rcases le_or_gt m (2 * n) with hm2 | hm2
        · have hm2_r : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm2
          have hpos : 0 < 2 * (n : ℝ) + 1 - alpha - (m : ℝ) := by linarith
          rw [abs_of_pos hpos]
          exact (min_le_left _ _).trans (by linarith)
        · have hm2_r : 2 * (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm2
          have hneg : 2 * (n : ℝ) + 1 - alpha - (m : ℝ) < 0 := by linarith
          rw [abs_of_neg hneg]
          exact (min_le_right _ _).trans (by linarith)
      have hpow2 : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ m := by
        rw [one_div, inv_pow, ← div_eq_inv_mul, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) hnm.le
      have hterm2 : ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) *
          ((z ^ m / m.factorial) / |2 * (n : ℝ) + 1 - alpha - (m : ℝ)|) ≤
          c⁻¹ * (1 / 2 : ℝ) ^ n * ((2 * z) ^ m / m.factorial) := by
        calc ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) *
              ((z ^ m / m.factorial) / |2 * (n : ℝ) + 1 - alpha - (m : ℝ)|)
            ≤ 1 * ((z ^ m / m.factorial) / c) := by gcongr
          _ ≤ ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ m) * ((z ^ m / m.factorial) / c) := by gcongr
          _ = c⁻¹ * (1 / 2 : ℝ) ^ n * ((2 * z) ^ m / m.factorial) := by
              rw [mul_pow]; field_simp [hc_pos.ne']
      linarith [show 0 ≤ (1 - alpha)⁻¹ *
        (((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) / ((n : ℝ) + 1)) *
        (z ^ m / m.factorial) by positivity]
  have hB_sum : HasSum (fun n : ℕ ↦ ∑' m : ℕ, C (n, m)) (∑' m : ℕ, ∑' n : ℕ, C (n, m)) := by
    rw [Summable.tsum_comm (f := fun n m ↦ C (n, m)) hC_sum]
    exact hC_sum.prod.hasSum
  let F : ℕ → ℝ := fun m ↦ ∑' n : ℕ, C (n, m)
  have hF_summ : Summable F := hC_sum.prod_symm.prod
  have hF_even : ∀ j : ℕ, F (2 * j) =
      (1 / 2 : ℝ) * ProbabilityTheory.beta (((0 : ℕ) + 1) / 2) (-((alpha + 0 - 1) / 2)) *
        (((ascPochhammer ℝ j).eval (alpha / 2) /
          ((ascPochhammer ℝ j).eval (1 / 2) *
            (ascPochhammer ℝ j).eval ((alpha + 0 + 1) / 2))) *
          ((z ^ 2 / 4) ^ j / j.factorial)) := by
    intro j
    dsimp only [F, C]
    have hpull : (∑' n : ℕ, ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) *
        (((-z) ^ (2 * j) / (2 * j).factorial) /
          (2 * (n : ℝ) + 1 - alpha - ((2 * j : ℕ) : ℝ)))) =
        ((-z) ^ (2 * j) / (2 * j).factorial) *
          ∑' n : ℕ, ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) /
            (2 * (n : ℝ) + 1 - alpha - ((2 * j : ℕ) : ℝ)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ by ring
    rw [hpull]
    let s : ℝ := (1 - alpha - 2 * (j : ℝ)) / 2
    have hs0 : ∀ n : ℕ, s + (n : ℝ) ≠ 0 := fun n hn ↦ by
      dsimp only [s] at hn
      rcases lt_trichotomy n j with hnj | rfl | hjn
      · have hnj_r : (n : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hnj
        linarith
      · linarith
      · have hjn_r : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjn
        linarith
    have hs1 : ∀ n : ℕ, s + 1 / 2 + (n : ℝ) ≠ 0 := fun n hn ↦ by
      dsimp only [s] at hn
      rcases lt_trichotomy n j with hnj | rfl | hjn
      · have hnj_r : (n : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hnj
        linarith
      · linarith
      · have hjn_r : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjn
        linarith
    have hinner : (∑' n : ℕ, ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) /
        (2 * (n : ℝ) + 1 - alpha - ((2 * j : ℕ) : ℝ))) =
        (1 / 2 : ℝ) * (Real.Gamma (1 / 2) * Real.Gamma ((1 - alpha) / 2 - (j : ℝ)) /
          Real.Gamma ((2 - alpha) / 2 - (j : ℝ))) := by
      have hcongr : (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) /
          (2 * (n : ℝ) + 1 - alpha - ((2 * j : ℕ) : ℝ))) =
          fun n : ℕ ↦ (1 / 2 : ℝ) *
            (((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) / ((n : ℝ) + s)) := by
        ext n
        dsimp only [s]
        push_cast
        have h2 : 2 * (n : ℝ) + 1 - alpha - 2 * (j : ℝ) =
            2 * ((n : ℝ) + (1 - alpha - 2 * (j : ℝ)) / 2) := by ring
        rw [h2]
        field_simp
      rw [hcongr, tsum_mul_left, (hasSum_beta_one_half_inv_add_of_ne hs0 hs1).tsum_eq]
      have hs_eq1 : s = (1 - alpha) / 2 - (j : ℝ) := by dsimp only [s]; ring
      have hs_eq2 : s + 1 / 2 = (2 - alpha) / 2 - (j : ℝ) := by dsimp only [s]; ring
      rw [hs_eq2, hs_eq1]
    rw [hinner]
    have hx1 : ∀ r : ℕ, (1 - alpha) / 2 - (r : ℝ) ≠ 0 := fun r hr ↦ by
      rcases r with _ | r
      · simp at hr; linarith
      · have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
        linarith
    have hx2 : ∀ r : ℕ, (2 - alpha) / 2 - (r : ℝ) ≠ 0 := fun r hr ↦ by
      rcases r with _ | r
      · simp at hr; linarith
      · have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
        linarith
    rw [gamma_sub_nat_eq ((1 - alpha) / 2) hx1 j, gamma_sub_nat_eq ((2 - alpha) / 2) hx2 j,
      factorial_two_mul j]
    simp only [Nat.cast_zero, zero_add, add_zero]
    rw [ProbabilityTheory.beta]
    have harg1 : -((alpha - 1) / 2) = (1 - alpha) / 2 := by ring
    have harg2 : 1 / 2 + (1 - alpha) / 2 = (2 - alpha) / 2 := by ring
    have harg3 : 1 - (1 - alpha) / 2 = (alpha + 1) / 2 := by ring
    have harg4 : 1 - (2 - alpha) / 2 = alpha / 2 := by ring
    rw [harg1, harg2, harg3, harg4]
    have hneg1 : (-z) ^ (2 * j) = (z ^ 2) ^ j := by rw [pow_mul, neg_sq]
    rw [hneg1, div_pow]
    have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
    have hfact : (j.factorial : ℝ) ≠ 0 := by positivity
    have ha12 : (ascPochhammer ℝ j).eval (1 / 2) ≠ 0 := (ascPochhammer_one_half_pos j).ne'
    have ha_a1 : (ascPochhammer ℝ j).eval ((alpha + 1) / 2) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall (fun _ ↦ by positivity) j
    have ha_a : (ascPochhammer ℝ j).eval (alpha / 2) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall (fun _ ↦ by positivity) j
    have hga : Real.Gamma ((2 - alpha) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hsign : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h4, hfact, ha12, ha_a1, ha_a, hga, hsign]
  have hF_odd : ∀ j : ℕ, F (2 * j + 1) =
      -(1 / 2 : ℝ) * z * ProbabilityTheory.beta (((0 : ℕ) + 1) / 2) (-((alpha + 0) / 2)) *
        (((ascPochhammer ℝ j).eval ((1 + alpha) / 2) /
          ((ascPochhammer ℝ j).eval (3 / 2) *
            (ascPochhammer ℝ j).eval ((alpha + 0) / 2 + 1))) *
          ((z ^ 2 / 4) ^ j / j.factorial)) := by
    intro j
    dsimp only [F, C]
    have hpull : (∑' n : ℕ, ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) *
        (((-z) ^ (2 * j + 1) / (2 * j + 1).factorial) /
          (2 * (n : ℝ) + 1 - alpha - ((2 * j + 1 : ℕ) : ℝ)))) =
        ((-z) ^ (2 * j + 1) / (2 * j + 1).factorial) *
          ∑' n : ℕ, ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) /
            (2 * (n : ℝ) + 1 - alpha - ((2 * j + 1 : ℕ) : ℝ)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ by ring
    rw [hpull]
    let s : ℝ := (-alpha - 2 * (j : ℝ)) / 2
    have hs0 : ∀ n : ℕ, s + (n : ℝ) ≠ 0 := fun n hn ↦ by
      dsimp only [s] at hn
      rcases le_or_gt n j with hnj | hjn
      · have hnj_r : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast hnj
        linarith
      · have hjn_r : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjn
        linarith
    have hs1 : ∀ n : ℕ, s + 1 / 2 + (n : ℝ) ≠ 0 := fun n hn ↦ by
      dsimp only [s] at hn
      rcases lt_trichotomy n j with hnj | rfl | hjn
      · have hnj_r : (n : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hnj
        linarith
      · linarith
      · have hjn_r : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjn
        linarith
    have hinner : (∑' n : ℕ, ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) /
        (2 * (n : ℝ) + 1 - alpha - ((2 * j + 1 : ℕ) : ℝ))) =
        (1 / 2 : ℝ) * (Real.Gamma (1 / 2) * Real.Gamma (-alpha / 2 - (j : ℝ)) /
          Real.Gamma ((1 - alpha) / 2 - (j : ℝ))) := by
      have hcongr : (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) /
          (2 * (n : ℝ) + 1 - alpha - ((2 * j + 1 : ℕ) : ℝ))) =
          fun n : ℕ ↦ (1 / 2 : ℝ) *
            (((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) / ((n : ℝ) + s)) := by
        ext n
        dsimp only [s]
        push_cast
        have h2 : 2 * (n : ℝ) + 1 - alpha - (2 * (j : ℝ) + 1) =
            2 * ((n : ℝ) + (-alpha - 2 * (j : ℝ)) / 2) := by ring
        rw [h2]
        field_simp
      rw [hcongr, tsum_mul_left, (hasSum_beta_one_half_inv_add_of_ne hs0 hs1).tsum_eq]
      have hs_eq1 : s = -alpha / 2 - (j : ℝ) := by dsimp only [s]; ring
      have hs_eq2 : s + 1 / 2 = (1 - alpha) / 2 - (j : ℝ) := by dsimp only [s]; ring
      rw [hs_eq2, hs_eq1]
    rw [hinner]
    have hx1 : ∀ r : ℕ, -alpha / 2 - (r : ℝ) ≠ 0 := fun r hr ↦ by
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith
    have hx2 : ∀ r : ℕ, (1 - alpha) / 2 - (r : ℝ) ≠ 0 := fun r hr ↦ by
      rcases r with _ | r
      · simp at hr; linarith
      · have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
        linarith
    rw [gamma_sub_nat_eq (-alpha / 2) hx1 j, gamma_sub_nat_eq ((1 - alpha) / 2) hx2 j,
      factorial_two_mul_add_one j]
    simp only [Nat.cast_zero, zero_add, add_zero]
    unfold ProbabilityTheory.beta
    have harg1 : -(alpha / 2) = -alpha / 2 := by ring
    rw [harg1]
    have harg2 : 1 / 2 + -alpha / 2 = (1 - alpha) / 2 := by ring
    have harg3 : 1 - -alpha / 2 = alpha / 2 + 1 := by ring
    have harg4 : 1 - (1 - alpha) / 2 = (1 + alpha) / 2 := by ring
    rw [harg2, harg3, harg4]
    have hneg1 : (-z) ^ (2 * j + 1) = -z * (z ^ 2) ^ j := by
      rw [pow_succ, pow_mul, neg_sq]; ring
    rw [hneg1, div_pow]
    have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
    have hfact : (j.factorial : ℝ) ≠ 0 := by positivity
    have ha32 : (ascPochhammer ℝ j).eval (3 / 2) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall (fun _ ↦ by positivity) j
    have ha_a1 : (ascPochhammer ℝ j).eval (alpha / 2 + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall (fun _ ↦ by positivity) j
    have ha_a : (ascPochhammer ℝ j).eval ((1 + alpha) / 2) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall (fun _ ↦ by positivity) j
    have hga : Real.Gamma ((1 - alpha) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hsign : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h4, hfact, ha32, ha_a1, ha_a, hga, hsign]
  have h1F2_1 : HasSum (fun j : ℕ ↦ F (2 * j))
      ((1 / 2 : ℝ) * ProbabilityTheory.beta (((0 : ℕ) + 1) / 2) (-((alpha + 0 - 1) / 2)) *
        generalizedHypergeometric1F2 (alpha / 2) (1 / 2) ((alpha + 0 + 1) / 2) (z ^ 2 / 4)) := by
    have hfun : (fun j : ℕ ↦ F (2 * j)) = fun j : ℕ ↦
        (1 / 2 : ℝ) * ProbabilityTheory.beta (((0 : ℕ) + 1) / 2) (-((alpha + 0 - 1) / 2)) *
          (((ascPochhammer ℝ j).eval (alpha / 2) /
            ((ascPochhammer ℝ j).eval (1 / 2) *
              (ascPochhammer ℝ j).eval ((alpha + 0 + 1) / 2))) *
            ((z ^ 2 / 4) ^ j / j.factorial)) := funext hF_even
    rw [hfun]
    simp only [Nat.cast_zero, zero_add, add_zero]
    have hs := summable_generalizedHypergeometric1F2 (alpha / 2)
      (eta := 1 / 2) (zeta := (alpha + 1) / 2)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) (z ^ 2 / 4)
    rw [generalizedHypergeometric1F2_def]
    exact hs.hasSum.mul_left _
  have h1F2_2 : HasSum (fun j : ℕ ↦ F (2 * j + 1))
      (-(1 / 2 : ℝ) * z * ProbabilityTheory.beta (((0 : ℕ) + 1) / 2) (-((alpha + 0) / 2)) *
        generalizedHypergeometric1F2 ((1 + alpha) / 2) (3 / 2) ((alpha + 0) / 2 + 1)
          (z ^ 2 / 4)) := by
    have hfun : (fun j : ℕ ↦ F (2 * j + 1)) = fun j : ℕ ↦
        -(1 / 2 : ℝ) * z * ProbabilityTheory.beta (((0 : ℕ) + 1) / 2) (-((alpha + 0) / 2)) *
          (((ascPochhammer ℝ j).eval ((1 + alpha) / 2) /
            ((ascPochhammer ℝ j).eval (3 / 2) *
              (ascPochhammer ℝ j).eval ((alpha + 0) / 2 + 1))) *
            ((z ^ 2 / 4) ^ j / j.factorial)) := funext hF_odd
    rw [hfun]
    simp only [Nat.cast_zero, zero_add, add_zero]
    have hs := summable_generalizedHypergeometric1F2 ((1 + alpha) / 2)
      (eta := 3 / 2) (zeta := alpha / 2 + 1)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) (z ^ 2 / 4)
    rw [generalizedHypergeometric1F2_def]
    exact hs.hasSum.mul_left _
  have hF_tot : (∑' m : ℕ, F m) =
      (1 / 2 : ℝ) * ProbabilityTheory.beta (((0 : ℕ) + 1) / 2) (-((alpha + 0 - 1) / 2)) *
        generalizedHypergeometric1F2 (alpha / 2) (1 / 2) ((alpha + 0 + 1) / 2) (z ^ 2 / 4) -
      (1 / 2 : ℝ) * z * ProbabilityTheory.beta (((0 : ℕ) + 1) / 2) (-((alpha + 0) / 2)) *
        generalizedHypergeometric1F2 ((1 + alpha) / 2) (3 / 2) ((alpha + 0) / 2 + 1)
          (z ^ 2 / 4) := by
    have h1 := (hasSum_even_odd_split hF_summ).unique (h1F2_1.add h1F2_2)
    linarith
  have htot := hton.unique (hA_sum.add hB_sum)
  rw [lightUnitIntegral_def, lightUnitClosed_def]
  rw [htot, hF_tot]
  simp only [Nat.cast_zero, zero_sub, add_zero, sub_zero]
  have hneg : -(-1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hneg]
  ring

private lemma hasDerivAt_lightUnitClosed (k : ℕ) {alpha z : ℝ}
    (halpha : 0 < alpha) (hnonint : ∀ n : ℤ, alpha ≠ n) (hz : 0 < z) :
    HasDerivAt (lightUnitClosed k alpha) (-lightUnitClosed k (alpha + 1) z) z := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hne_ak1 : ∀ n : ℕ, -((alpha + (k : ℝ) - 1) / 2) + (n : ℝ) ≠ 0 := fun n h ↦ by
    have : alpha = ((2 * (n : ℤ) - (k : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact hnonint _ this
  have hne_ak : ∀ n : ℕ, -((alpha + (k : ℝ)) / 2) + (n : ℝ) ≠ 0 := fun n h ↦ by
    have : alpha = ((2 * (n : ℤ) - (k : ℤ) : ℤ) : ℝ) := by push_cast; linarith
    exact hnonint _ this
  have hne_ak2 : ∀ n : ℕ, -((alpha + (k : ℝ) - 2) / 2) + (n : ℝ) ≠ 0 := fun n h ↦ by
    have : alpha = ((2 * (n : ℤ) - (k : ℤ) + 2 : ℤ) : ℝ) := by push_cast; linarith
    exact hnonint _ this
  have hne_ak3 : ∀ n : ℕ, -((alpha + (k : ℝ) - 3) / 2) + (n : ℝ) ≠ 0 := fun n h ↦ by
    have : alpha = ((2 * (n : ℤ) - (k : ℤ) + 3 : ℤ) : ℝ) := by push_cast; linarith
    exact hnonint _ this
  have hne_ak1' : ∀ n : ℕ, -(((alpha + 1) + (k : ℝ) - 3) / 2) + (n : ℝ) ≠ 0 := fun n h ↦
    hne_ak2 n (by linarith)
  have hne_ak2' : ∀ n : ℕ, -(((alpha + 1) + (k : ℝ) - 2) / 2) + (n : ℝ) ≠ 0 := fun n h ↦
    hne_ak1 n (by linarith)
  have hd1 :=
    (hasDerivAt_1F2_quad (alpha / 2) (eta := 1 / 2) (zeta := (alpha + (k : ℝ) + 1) / 2)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) z).const_mul
      (ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ) - 1) / 2)))
  have hd2 := ((hasDerivAt_id' z).mul
    (hasDerivAt_1F2_quad ((1 + alpha) / 2) (eta := 3 / 2) (zeta := (alpha + (k : ℝ)) / 2 + 1)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) z)).const_mul
    (ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ)) / 2)))
  have hzpow : HasDerivAt (fun s : ℝ ↦ s ^ (1 - alpha - (k : ℝ)))
      ((1 - alpha - (k : ℝ)) * z ^ (-alpha - (k : ℝ))) z := by
    convert (hasDerivAt_id' z).rpow_const (Or.inl hz.ne') using 1
    have hexp : 1 - alpha - (k : ℝ) - 1 = -alpha - (k : ℝ) := by ring
    rw [hexp]; ring
  have hd3 := (hzpow.mul
    (hasDerivAt_1F2_quad (-(((k : ℝ) - 1) / 2)) hne_ak2 hne_ak3 z)).const_mul
    (2 * Real.Gamma (alpha + (k : ℝ) - 1))
  have hfun : lightUnitClosed k alpha = fun s : ℝ ↦
      (1 / 2 : ℝ) * (
        ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ) - 1) / 2)) *
          generalizedHypergeometric1F2 (alpha / 2) (1 / 2) ((alpha + (k : ℝ) + 1) / 2)
            (s ^ 2 / 4) -
        ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ)) / 2)) *
          (s * generalizedHypergeometric1F2 ((1 + alpha) / 2) (3 / 2) ((alpha + (k : ℝ)) / 2 + 1)
            (s ^ 2 / 4)) +
        2 * Real.Gamma (alpha + (k : ℝ) - 1) *
          (s ^ (1 - alpha - (k : ℝ)) *
            generalizedHypergeometric1F2 (-(((k : ℝ) - 1) / 2))
              (-((alpha + (k : ℝ) - 2) / 2)) (-((alpha + (k : ℝ) - 3) / 2)) (s ^ 2 / 4))) := by
    ext s; rw [lightUnitClosed_def]; ring
  have hcomb := ((hd1.sub hd2).add hd3).const_mul (1 / 2 : ℝ)
  dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply] at hcomb
  rw [← hfun] at hcomb
  refine hcomb.congr_deriv ?_
  rw [lightUnitClosed_def]
  have hterm1 :
      ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ) - 1) / 2)) *
        ((z * (alpha / 2) / (2 * (1 / 2) * ((alpha + (k : ℝ) + 1) / 2))) *
          generalizedHypergeometric1F2 (alpha / 2 + 1) (1 / 2 + 1) ((alpha + (k : ℝ) + 1) / 2 + 1)
            (z ^ 2 / 4)) =
      z * ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-(((alpha + 1) + (k : ℝ)) / 2)) *
        generalizedHypergeometric1F2 ((1 + (alpha + 1)) / 2) (3 / 2)
          (((alpha + 1) + (k : ℝ)) / 2 + 1) (z ^ 2 / 4) := by
    have hb1 : ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ) - 1) / 2)) =
        ((alpha + (k : ℝ) + 1) / alpha) *
          ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-(((alpha + 1) + (k : ℝ)) / 2)) := by
      rw [ProbabilityTheory.beta, ProbabilityTheory.beta]
      have harg1 : -((alpha + (k : ℝ) - 1) / 2) = (-(((alpha + 1) + (k : ℝ)) / 2)) + 1 := by ring
      have harg2 : ((k : ℝ) + 1) / 2 + -((alpha + (k : ℝ) - 1) / 2) =
          (((k : ℝ) + 1) / 2 + -(((alpha + 1) + (k : ℝ)) / 2)) + 1 := by ring
      have harg3 : ((k : ℝ) + 1) / 2 + -(((alpha + 1) + (k : ℝ)) / 2) = -alpha / 2 := by ring
      rw [harg2, harg1, Real.Gamma_add_one (by have := hne_ak1 0; linarith),
        Real.Gamma_add_one (by rw [harg3]; linarith), harg3]
      have hg0 : Real.Gamma (-alpha / 2) ≠ 0 := by
        refine Real.Gamma_ne_zero fun m hm ↦ ?_
        have : alpha = ((2 * (m : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        exact hnonint _ this
      have ha0 : alpha ≠ 0 := halpha.ne'
      field_simp [hg0, ha0]
      ring
    rw [hb1,
      show alpha / 2 + 1 = (1 + (alpha + 1)) / 2 by ring,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      show (alpha + (k : ℝ) + 1) / 2 + 1 = ((alpha + 1) + (k : ℝ)) / 2 + 1 by ring]
    have ha0 : alpha ≠ 0 := halpha.ne'
    have hak1 : alpha + (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [ha0, hak1]
  have hterm2 :
      ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ)) / 2)) *
        (1 * generalizedHypergeometric1F2 ((1 + alpha) / 2) (3 / 2) ((alpha + (k : ℝ)) / 2 + 1)
            (z ^ 2 / 4) +
          z * ((z * ((1 + alpha) / 2) / (2 * (3 / 2) * ((alpha + (k : ℝ)) / 2 + 1))) *
            generalizedHypergeometric1F2 ((1 + alpha) / 2 + 1) (3 / 2 + 1)
              ((alpha + (k : ℝ)) / 2 + 1 + 1) (z ^ 2 / 4))) =
      ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-(((alpha + 1) + (k : ℝ) - 1) / 2)) *
        generalizedHypergeometric1F2 ((alpha + 1) / 2) (1 / 2) (((alpha + 1) + (k : ℝ) + 1) / 2)
          (z ^ 2 / 4) := by
    have hb2 : -(((alpha + 1) + (k : ℝ) - 1) / 2) = -((alpha + (k : ℝ)) / 2) := by ring
    rw [hb2]
    congr 1
    let a : ℝ := (1 + alpha) / 2
    let c : ℝ := (alpha + (k : ℝ)) / 2 + 1
    let w : ℝ := z ^ 2 / 4
    have ha_eq : (alpha + 1) / 2 = a := by dsimp only [a]; ring
    have hc_eq : ((alpha + 1) + (k : ℝ) + 1) / 2 = c := by dsimp only [c]; ring
    rw [ha_eq, hc_eq,
      generalizedHypergeometric1F2_def a (3 / 2) c w,
      generalizedHypergeometric1F2_def (a + 1) (3 / 2 + 1) (c + 1) w,
      generalizedHypergeometric1F2_def a (1 / 2) c w]
    have hs1 := summable_generalizedHypergeometric1F2 a (eta := 3 / 2) (zeta := c)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) w
    have hs2 := (summable_generalizedHypergeometric1F2 (a + 1) (eta := 3 / 2 + 1) (zeta := c + 1)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) w).mul_left
      (z * (z * a / (2 * (3 / 2) * c)))
    have hs3 := summable_generalizedHypergeometric1F2 a (eta := 1 / 2) (zeta := c)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) w
    rw [one_mul, ← mul_assoc z, ← tsum_mul_left, hs1.tsum_eq_zero_add, hs3.tsum_eq_zero_add,
      add_assoc]
    congr 1
    · simp [w]
    · have hs1_shift : Summable fun m ↦
          (ascPochhammer ℝ (m + 1)).eval a /
            ((ascPochhammer ℝ (m + 1)).eval (3 / 2) * (ascPochhammer ℝ (m + 1)).eval c) *
            (w ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
        hs1.comp_injective (add_left_injective 1)
      rw [← hs1_shift.tsum_add hs2]
      refine tsum_congr fun m ↦ ?_
      simp only [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      have hpoch_shift : ∀ (x : ℝ) (r : ℕ),
          x * (ascPochhammer ℝ r).eval (x + 1) =
            (ascPochhammer ℝ r).eval x * (x + (r : ℝ)) := by
        intro x r
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
          push_cast
          linear_combination (x + (r : ℝ) + 1) * ihr
      have hpoch : (3 / 2 : ℝ) * (ascPochhammer ℝ m).eval (3 / 2 + 1) =
          (ascPochhammer ℝ m).eval (3 / 2) * (3 / 2 + (m : ℝ)) := hpoch_shift (3 / 2) m
      have hpoch12 : (1 / 2 : ℝ) * (ascPochhammer ℝ m).eval (3 / 2) =
          (ascPochhammer ℝ m).eval (1 / 2) * (1 / 2 + (m : ℝ)) := by
        convert hpoch_shift (1 / 2) m using 2; norm_num
      have hc0 : c ≠ 0 := by dsimp only [c]; positivity
      have hfact : (m.factorial : ℝ) ≠ 0 := by positivity
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hp32 : (ascPochhammer ℝ m).eval (3 / 2) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_forall (fun _ ↦ by positivity) m
      have hp32_1 : (ascPochhammer ℝ m).eval (3 / 2 + 1) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_forall (fun _ ↦ by positivity) m
      have hp32_1' : (ascPochhammer ℝ m).eval ((3 + 2) / 2) ≠ 0 := by
        convert hp32_1 using 2; norm_num
      have hp12 : (ascPochhammer ℝ m).eval (1 / 2) ≠ 0 := (ascPochhammer_one_half_pos m).ne'
      have hpc : (ascPochhammer ℝ m).eval c ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_forall (fun _ ↦ by dsimp only [c]; positivity) m
      have hpc1 : (ascPochhammer ℝ m).eval (c + 1) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_forall (fun _ ↦ by dsimp only [c]; positivity) m
      have hpcm : c + (m : ℝ) ≠ 0 := by dsimp only [c]; positivity
      have hp32m : (3 / 2 : ℝ) + (m : ℝ) ≠ 0 := by positivity
      have hp12m : (1 / 2 : ℝ) + (m : ℝ) ≠ 0 := by positivity
      have hpc_rel := hpoch_shift c m
      have hpa_rel := hpoch_shift a m
      rw [pow_succ, show w = z ^ 2 / 4 from rfl]
      field_simp [hc0, hfact, hm1, hp32, hp32_1, hp32_1', hp12, hpc, hpc1, hpcm, hp32m, hp12m]
      rw [show (3 + 2) / 2 = (3 / 2 : ℝ) + 1 by norm_num]
      have h1_id : (ascPochhammer ℝ m).eval a * (a + (m : ℝ)) * 3 * 2 * c *
          (ascPochhammer ℝ m).eval (c + 1) * (ascPochhammer ℝ m).eval (3 / 2 + 1) *
          (ascPochhammer ℝ m).eval (1 / 2) * (1 + (m : ℝ) * 2) =
          4 * ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
            ((ascPochhammer ℝ m).eval (3 / 2) * (3 / 2 + (m : ℝ))) *
            ((ascPochhammer ℝ m).eval c * (c + (m : ℝ))) *
            (ascPochhammer ℝ m).eval (3 / 2) := by
        linear_combination
          4 * ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
            (c * (ascPochhammer ℝ m).eval (c + 1)) *
            ((ascPochhammer ℝ m).eval (1 / 2) * (1 + (m : ℝ) * 2)) * hpoch +
          4 * ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
            ((ascPochhammer ℝ m).eval (3 / 2) * (3 / 2 + (m : ℝ))) *
            ((ascPochhammer ℝ m).eval (1 / 2) * (1 + (m : ℝ) * 2)) * hpc_rel -
          8 * ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
            ((ascPochhammer ℝ m).eval (3 / 2) * (3 / 2 + (m : ℝ))) *
            ((ascPochhammer ℝ m).eval c * (c + (m : ℝ))) * hpoch12
      have h2_id : a * (ascPochhammer ℝ m).eval (3 / 2) * (3 + (m : ℝ) * 2) *
          (ascPochhammer ℝ m).eval c * (c + (m : ℝ)) * 4 * ((m : ℝ) + 1) *
          (ascPochhammer ℝ m).eval (a + 1) *
          (ascPochhammer ℝ m).eval (1 / 2) * (1 + (m : ℝ) * 2) =
          8 * ((m : ℝ) + 1) * ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
            ((ascPochhammer ℝ m).eval (3 / 2) * (3 / 2 + (m : ℝ))) *
            ((ascPochhammer ℝ m).eval c * (c + (m : ℝ))) *
            (ascPochhammer ℝ m).eval (3 / 2) := by
        linear_combination
          4 * (ascPochhammer ℝ m).eval (3 / 2) * (3 + (m : ℝ) * 2) *
            ((ascPochhammer ℝ m).eval c * (c + (m : ℝ))) * ((m : ℝ) + 1) *
            ((ascPochhammer ℝ m).eval (1 / 2) * (1 + (m : ℝ) * 2)) * hpa_rel -
          16 * ((m : ℝ) + 1) * ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
            ((ascPochhammer ℝ m).eval (3 / 2) * (3 / 2 + (m : ℝ))) *
            ((ascPochhammer ℝ m).eval c * (c + (m : ℝ))) * hpoch12
      have h3_id : (ascPochhammer ℝ m).eval a * (a + (m : ℝ)) * 3 * 2 *
          (ascPochhammer ℝ m).eval (3 / 2) * (3 + (m : ℝ) * 2) * c *
          (ascPochhammer ℝ m).eval (c + 1) * (ascPochhammer ℝ m).eval (3 / 2 + 1) =
          (8 * (3 / 2 + (m : ℝ))) * ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
            ((ascPochhammer ℝ m).eval (3 / 2) * (3 / 2 + (m : ℝ))) *
            ((ascPochhammer ℝ m).eval c * (c + (m : ℝ))) *
            (ascPochhammer ℝ m).eval (3 / 2) := by
        linear_combination
          4 * ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
            (ascPochhammer ℝ m).eval (3 / 2) * (3 + (m : ℝ) * 2) *
            (c * (ascPochhammer ℝ m).eval (c + 1)) * hpoch +
          4 * ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
            (ascPochhammer ℝ m).eval (3 / 2) * (3 + (m : ℝ) * 2) *
            ((ascPochhammer ℝ m).eval (3 / 2) * (3 / 2 + (m : ℝ))) * hpc_rel
      calc _ = (8 * (3 / 2 + (m : ℝ))) * ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
              ((ascPochhammer ℝ m).eval (3 / 2) * (3 / 2 + (m : ℝ))) *
              ((ascPochhammer ℝ m).eval c * (c + (m : ℝ))) *
              (ascPochhammer ℝ m).eval (3 / 2) := by
            linear_combination h1_id + h2_id
        _ = (ascPochhammer ℝ m).eval a * (a + (m : ℝ)) * 3 * 2 *
              (ascPochhammer ℝ m).eval (3 / 2) * (3 + (m : ℝ) * 2) * c *
              (ascPochhammer ℝ m).eval (3 / 2 + 1) * (ascPochhammer ℝ m).eval (c + 1) := by
            linear_combination -h3_id
  have hterm3 :
      2 * Real.Gamma (alpha + (k : ℝ) - 1) *
        ((1 - alpha - (k : ℝ)) * z ^ (-alpha - (k : ℝ)) *
          generalizedHypergeometric1F2 (-(((k : ℝ) - 1) / 2))
            (-((alpha + (k : ℝ) - 2) / 2)) (-((alpha + (k : ℝ) - 3) / 2)) (z ^ 2 / 4) +
          z ^ (1 - alpha - (k : ℝ)) *
            ((z * (-(((k : ℝ) - 1) / 2)) /
              (2 * (-((alpha + (k : ℝ) - 2) / 2)) * (-((alpha + (k : ℝ) - 3) / 2)))) *
              generalizedHypergeometric1F2 (-(((k : ℝ) - 1) / 2) + 1)
                (-((alpha + (k : ℝ) - 2) / 2) + 1) (-((alpha + (k : ℝ) - 3) / 2) + 1)
                (z ^ 2 / 4))) =
      -(2 * z ^ (1 - (alpha + 1) - (k : ℝ)) * Real.Gamma ((alpha + 1) + (k : ℝ) - 1) *
        generalizedHypergeometric1F2 (-(((k : ℝ) - 1) / 2))
          (-(((alpha + 1) + (k : ℝ) - 2) / 2)) (-(((alpha + 1) + (k : ℝ) - 3) / 2))
          (z ^ 2 / 4)) := by
    let a : ℝ := -(((k : ℝ) - 1) / 2)
    let b : ℝ := -((alpha + (k : ℝ) - 2) / 2)
    let c : ℝ := -((alpha + (k : ℝ) - 3) / 2)
    let w : ℝ := z ^ 2 / 4
    have hga : Real.Gamma ((alpha + 1) + (k : ℝ) - 1) =
        (alpha + (k : ℝ) - 1) * Real.Gamma (alpha + (k : ℝ) - 1) := by
      rw [show (alpha + 1) + (k : ℝ) - 1 = (alpha + (k : ℝ) - 1) + 1 by ring]
      refine Real.Gamma_add_one fun h0 ↦ hnonint (1 - (k : ℤ)) ?_
      push_cast; linarith
    have hz1 : z ^ (1 - (alpha + 1) - (k : ℝ)) = z ^ (-alpha - (k : ℝ)) := by congr 1; ring
    have hz2 : z ^ (1 - alpha - (k : ℝ)) * z = z ^ (-alpha - (k : ℝ)) * z ^ 2 := by
      have h1 : z ^ (1 - alpha - (k : ℝ)) = z ^ (-alpha - (k : ℝ)) * z ^ (1 : ℝ) := by
        rw [← Real.rpow_add hz]; congr 1; ring
      rw [h1, Real.rpow_one]; ring
    rw [hga, hz1,
      show -(((alpha + 1) + (k : ℝ) - 2) / 2) = c - 1 by dsimp only [c]; ring,
      show -(((alpha + 1) + (k : ℝ) - 3) / 2) = b by dsimp only [b]; ring]
    have hfactor :
        2 * Real.Gamma (alpha + (k : ℝ) - 1) *
          ((1 - alpha - (k : ℝ)) * z ^ (-alpha - (k : ℝ)) *
            generalizedHypergeometric1F2 a b c w +
            z ^ (1 - alpha - (k : ℝ)) *
              ((z * a / (2 * b * c)) *
                generalizedHypergeometric1F2 (a + 1) (b + 1) (c + 1) w)) =
        2 * z ^ (-alpha - (k : ℝ)) * Real.Gamma (alpha + (k : ℝ) - 1) *
          ((1 - alpha - (k : ℝ)) * generalizedHypergeometric1F2 a b c w +
            (z ^ 2 * a / (2 * b * c)) *
              generalizedHypergeometric1F2 (a + 1) (b + 1) (c + 1) w) := by
      have : z ^ (1 - alpha - (k : ℝ)) * (z * a / (2 * b * c)) =
          z ^ (-alpha - (k : ℝ)) * (z ^ 2 * a / (2 * b * c)) := by
        linear_combination (a / (2 * b * c)) * hz2
      linear_combination (2 * Real.Gamma (alpha + (k : ℝ) - 1) *
        generalizedHypergeometric1F2 (a + 1) (b + 1) (c + 1) w) * this
    rw [hfactor]
    have hser : (1 - alpha - (k : ℝ)) * generalizedHypergeometric1F2 a b c w +
        (z ^ 2 * a / (2 * b * c)) * generalizedHypergeometric1F2 (a + 1) (b + 1) (c + 1) w =
        -(alpha + (k : ℝ) - 1) * generalizedHypergeometric1F2 a (c - 1) b w := by
      rw [generalizedHypergeometric1F2_def a b c w,
        generalizedHypergeometric1F2_def (a + 1) (b + 1) (c + 1) w,
        generalizedHypergeometric1F2_def a (c - 1) b w,
        ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
      have hs1 := (summable_generalizedHypergeometric1F2 a hne_ak2 hne_ak3 w).mul_left
        (1 - alpha - (k : ℝ))
      have hs2 := (summable_generalizedHypergeometric1F2 (a + 1) (eta := b + 1) (zeta := c + 1)
        (fun n h ↦ hne_ak2 (n + 1) (by dsimp only [b] at h; push_cast; linarith))
        (fun n h ↦ hne_ak3 (n + 1) (by dsimp only [c] at h; push_cast; linarith)) w).mul_left
        (z ^ 2 * a / (2 * b * c))
      have hs3 := (summable_generalizedHypergeometric1F2 a hne_ak2' hne_ak1' w).mul_left
        (-(alpha + (k : ℝ) - 1))
      have hc1_eq : -((alpha + 1 + (k : ℝ) - 2) / 2) = c - 1 := by dsimp only [c]; ring
      have hb_eq0 : -((alpha + 1 + (k : ℝ) - 3) / 2) = b := by dsimp only [b]; ring
      simp only [hc1_eq, hb_eq0] at hs3
      rw [hs1.tsum_eq_zero_add, hs3.tsum_eq_zero_add, add_assoc]
      congr 1
      · simp [w]; ring
      · have hs1_shift : Summable fun m ↦ (1 - alpha - (k : ℝ)) *
            ((ascPochhammer ℝ (m + 1)).eval a /
              ((ascPochhammer ℝ (m + 1)).eval (-((alpha + (k : ℝ) - 2) / 2)) *
                (ascPochhammer ℝ (m + 1)).eval (-((alpha + (k : ℝ) - 3) / 2))) *
              (w ^ (m + 1) / ((m + 1).factorial : ℝ))) :=
          hs1.comp_injective (add_left_injective 1)
        rw [← hs1_shift.tsum_add hs2]
        refine tsum_congr fun m ↦ ?_
        simp only [ascPochhammer_succ_eval,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hb0 : b ≠ 0 := by simpa [b] using hne_ak2 0
        have hc0 : c ≠ 0 := by simpa [c] using hne_ak3 0
        have hc1_0 : c - 1 ≠ 0 := by convert hne_ak2' 0 using 1; dsimp only [c]; ring
        have hfact : (m.factorial : ℝ) ≠ 0 := by positivity
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hpb : (ascPochhammer ℝ m).eval b ≠ 0 :=
          ascPochhammer_eval_ne_zero_of_forall (by simpa [b] using hne_ak2) m
        have hpb1 : (ascPochhammer ℝ m).eval (b + 1) ≠ 0 :=
          ascPochhammer_eval_ne_zero_of_forall
            (fun r h ↦ hne_ak2 (r + 1) (by push_cast; linarith)) m
        have hpc : (ascPochhammer ℝ m).eval c ≠ 0 :=
          ascPochhammer_eval_ne_zero_of_forall (by simpa [c] using hne_ak3) m
        have hpc1 : (ascPochhammer ℝ m).eval (c + 1) ≠ 0 :=
          ascPochhammer_eval_ne_zero_of_forall
            (fun r h ↦ hne_ak3 (r + 1) (by push_cast; linarith)) m
        have hpcm1 : (ascPochhammer ℝ m).eval (c - 1) ≠ 0 :=
          ascPochhammer_eval_ne_zero_of_forall
            (fun r ↦ by convert hne_ak2' r using 1; dsimp only [c]; ring) m
        have hpbm : b + (m : ℝ) ≠ 0 := by simpa [b] using hne_ak2 m
        have hpcm : c + (m : ℝ) ≠ 0 := by simpa [c] using hne_ak3 m
        have hpcm1m : c - 1 + (m : ℝ) ≠ 0 := by
          convert hne_ak2' m using 1; dsimp only [c]; ring
        have hpoch_shift : ∀ (x : ℝ) (r : ℕ),
            x * (ascPochhammer ℝ r).eval (x + 1) =
              (ascPochhammer ℝ r).eval x * (x + (r : ℝ)) := by
          intro x r
          induction r with
          | zero => simp
          | succ r ihr =>
            rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
            push_cast
            linear_combination (x + (r : ℝ) + 1) * ihr
        have hpa_rel := hpoch_shift a m
        have hpb_rel := hpoch_shift b m
        have hpc_rel := hpoch_shift c m
        have hpc_shift : (c - 1) * (ascPochhammer ℝ m).eval c =
            (ascPochhammer ℝ m).eval (c - 1) * (c - 1 + (m : ℝ)) := by
          simpa [sub_add_cancel] using hpoch_shift (c - 1) m
        have hlin : (1 - alpha - (k : ℝ)) + 2 * ((m : ℝ) + 1) =
            (-(alpha + (k : ℝ) - 1) / (c - 1)) * (c + (m : ℝ)) := by
          have hc_def : c - 1 = -(alpha + (k : ℝ) - 1) / 2 := by dsimp only [c]; ring
          have hc_def2 : c = -(alpha + (k : ℝ) - 3) / 2 := by dsimp only [c]; ring
          have hne_num : alpha + (k : ℝ) - 1 ≠ 0 := by
            intro h0; apply hc1_0; rw [hc_def, h0]; norm_num
          rw [hc_def, hc_def2]
          field_simp [hne_num]
          ring
        have hb_eq : -((alpha + (k : ℝ) - 2) / 2) = b := rfl
        have hc_eq : -((alpha + (k : ℝ) - 3) / 2) = c := rfl
        rw [hb_eq, hc_eq, pow_succ, show w = z ^ 2 / 4 from rfl]
        field_simp [hb0, hc0, hc1_0, hfact, hm1, hpb, hpb1, hpc, hpc1,
          hpcm1, hpbm, hpcm, hpcm1m]
        have h1_id : (1 - alpha - (k : ℝ)) * (ascPochhammer ℝ m).eval a * (a + (m : ℝ)) * b * c *
            2 * (ascPochhammer ℝ m).eval (b + 1) * (ascPochhammer ℝ m).eval (c + 1) =
            2 * (1 - alpha - (k : ℝ)) * ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
              ((ascPochhammer ℝ m).eval b * (b + (m : ℝ))) *
              ((ascPochhammer ℝ m).eval c * (c + (m : ℝ))) := by
          linear_combination
            2 * (1 - alpha - (k : ℝ)) * ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
              (c * (ascPochhammer ℝ m).eval (c + 1)) * hpb_rel +
            2 * (1 - alpha - (k : ℝ)) * ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
              ((ascPochhammer ℝ m).eval b * (b + (m : ℝ))) * hpc_rel
        have h2_id : a * (ascPochhammer ℝ m).eval b * (b + (m : ℝ)) * (ascPochhammer ℝ m).eval c *
            (c + (m : ℝ)) * 4 * ((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (a + 1) =
            4 * ((m : ℝ) + 1) * ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
              ((ascPochhammer ℝ m).eval b * (b + (m : ℝ))) *
              ((ascPochhammer ℝ m).eval c * (c + (m : ℝ))) := by
          linear_combination
            4 * ((m : ℝ) + 1) * ((ascPochhammer ℝ m).eval b * (b + (m : ℝ))) *
              ((ascPochhammer ℝ m).eval c * (c + (m : ℝ))) * hpa_rel
        have h3_id : (ascPochhammer ℝ m).eval a * (a + (m : ℝ)) * b * (ascPochhammer ℝ m).eval c *
            c * (c + (m : ℝ)) * 2 * (ascPochhammer ℝ m).eval (b + 1) *
            (ascPochhammer ℝ m).eval (c + 1) * (alpha + (k : ℝ) - 1) =
            2 * (alpha + (k : ℝ) - 1) * ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
              ((ascPochhammer ℝ m).eval b * (b + (m : ℝ))) *
              ((ascPochhammer ℝ m).eval c * (c + (m : ℝ))) *
              ((ascPochhammer ℝ m).eval c * (c + (m : ℝ))) := by
          linear_combination
            2 * (alpha + (k : ℝ) - 1) * ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
              (c * (ascPochhammer ℝ m).eval (c + 1)) *
              ((ascPochhammer ℝ m).eval c * (c + (m : ℝ))) * hpb_rel +
            2 * (alpha + (k : ℝ) - 1) * ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
              ((ascPochhammer ℝ m).eval b * (b + (m : ℝ))) *
              ((ascPochhammer ℝ m).eval c * (c + (m : ℝ))) * hpc_rel
        calc ((1 - alpha - (k : ℝ)) * (ascPochhammer ℝ m).eval a * (a + (m : ℝ)) * b * c * 2 *
                  (ascPochhammer ℝ m).eval (b + 1) * (ascPochhammer ℝ m).eval (c + 1) +
                a * (ascPochhammer ℝ m).eval b * (b + (m : ℝ)) * (ascPochhammer ℝ m).eval c *
                  (c + (m : ℝ)) * 4 * ((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (a + 1)) *
              (ascPochhammer ℝ m).eval (c - 1) * (c - 1 + (m : ℝ))
            = (2 * ((1 - alpha - (k : ℝ)) + 2 * ((m : ℝ) + 1))) *
                ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
                ((ascPochhammer ℝ m).eval b * (b + (m : ℝ))) *
                ((ascPochhammer ℝ m).eval c * (c + (m : ℝ))) *
                ((ascPochhammer ℝ m).eval (c - 1) * (c - 1 + (m : ℝ))) := by
              rw [h1_id, h2_id]; ring
          _ = (2 * ((-(alpha + (k : ℝ) - 1) / (c - 1)) * (c + (m : ℝ)))) *
                ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
                ((ascPochhammer ℝ m).eval b * (b + (m : ℝ))) *
                ((ascPochhammer ℝ m).eval c * (c + (m : ℝ))) *
                ((c - 1) * (ascPochhammer ℝ m).eval c) := by
              rw [hlin, hpc_shift]
          _ = -(2 * (alpha + (k : ℝ) - 1) * ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) *
                ((ascPochhammer ℝ m).eval b * (b + (m : ℝ))) *
                ((ascPochhammer ℝ m).eval c * (c + (m : ℝ))) *
                ((ascPochhammer ℝ m).eval c * (c + (m : ℝ)))) := by
              field_simp [hc1_0]
          _ = -((ascPochhammer ℝ m).eval a * (a + (m : ℝ)) * b * (ascPochhammer ℝ m).eval c *
                  c * (c + (m : ℝ)) * 2 * (ascPochhammer ℝ m).eval (b + 1) *
                  (ascPochhammer ℝ m).eval (c + 1) * (alpha + (k : ℝ) - 1)) := by
              rw [h3_id]
    rw [hser]
    ring
  linear_combination (1 / 2 : ℝ) * (hterm1 - hterm2 + hterm3)

private lemma lightUnit_of_lt_one_ind (k : ℕ)
    (hbase : ∀ {a y : ℝ}, 0 < a → a < 1 → 0 < y → lightUnitIntegral k a y = lightUnitClosed k a y)
    {alpha z : ℝ} (halpha : 0 < alpha) (hnonint : ∀ n : ℤ, alpha ≠ n) (hz : 0 < z) :
    lightUnitIntegral k alpha z = lightUnitClosed k alpha z := by
  suffices h : ∀ N : ℕ, ∀ a : ℝ, 0 < a → a < (N : ℝ) + 1 → (∀ n : ℤ, a ≠ n) →
      ∀ y : ℝ, 0 < y → lightUnitIntegral k a y = lightUnitClosed k a y by
    obtain ⟨N, hN⟩ := exists_nat_gt alpha
    exact h N alpha halpha (by linarith) hnonint z hz
  intro N
  induction N with
  | zero =>
    intro a ha0 ha1 _ y hy
    simp only [Nat.cast_zero, zero_add] at ha1
    exact hbase ha0 ha1 hy
  | succ N ih =>
    intro a ha0 haN1 hnonint_a y hy
    rcases lt_or_ge a 1 with ha1 | ha1
    · exact hbase ha0 ha1 hy
    · have ha_sub : 0 < a - 1 := by
        have hne1 : a ≠ 1 := by simpa using hnonint_a 1
        exact sub_pos.mpr (lt_of_le_of_ne ha1 hne1.symm)
      have hnonint_sub : ∀ n : ℤ, a - 1 ≠ n := fun n hn ↦ by
        have : a = ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact hnonint_a _ this
      have hev : lightUnitClosed k (a - 1) =ᶠ[𝓝 y] lightUnitIntegral k (a - 1) := by
        filter_upwards [isOpen_Ioi.mem_nhds hy] with w (hw : 0 < w)
        exact (ih (a - 1) ha_sub (by push_cast at haN1; linarith) hnonint_sub w hw).symm
      have hd1 := (hasDerivAt_lightUnitIntegral k ha_sub hy).congr_of_eventuallyEq hev
      have hd2 := hasDerivAt_lightUnitClosed k ha_sub hnonint_sub hy
      have huniq := hd1.unique hd2
      rw [show (a - 1) + 1 = a by ring] at huniq
      linarith

lemma lightUnit_zero_of_pos {alpha z : ℝ}
    (halpha : 0 < alpha) (hnonint : ∀ n : ℤ, alpha ≠ n) (hz : 0 < z) :
    lightUnitIntegral 0 alpha z = lightUnitClosed 0 alpha z :=
  lightUnit_of_lt_one_ind 0 (fun ha0 ha1 hy ↦ lightUnit_zero_of_lt_one ha0 ha1 hy) halpha hnonint hz

private lemma lightUnit_one_of_lt_one {alpha z : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (hz : 0 < z) :
    lightUnitIntegral 1 alpha z = lightUnitClosed 1 alpha z := by
  have hint_0 : IntegrableOn (fun u : ℝ ↦ u ^ (alpha - 1) * Real.exp (-z * u)) (Ioi (0 : ℝ)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := alpha - 1) (b := z)
      (by linarith) one_pos hz
    exact h.congr_fun (fun u _ ↦ by simp [Real.rpow_one]) measurableSet_Ioi
  have hint_1 : IntegrableOn (fun u : ℝ ↦ u ^ (alpha - 1) * Real.exp (-z * u)) (Ioi (1 : ℝ)) :=
    hint_0.mono_set (Ioi_subset_Ioi zero_le_one)
  have hsplit : (∫ u in Ioi (1 : ℝ), u ^ (alpha - 1) * Real.exp (-z * u)) =
      (∫ u in Ioi (0 : ℝ), u ^ (alpha - 1) * Real.exp (-z * u)) -
        (∫ u in Ioc (0 : ℝ) 1, u ^ (alpha - 1) * Real.exp (-z * u)) := by
    have h01 : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hadd := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_0.mono_set Ioc_subset_Ioi_self) hint_1
    rw [← h01] at hadd; linarith
  have heval_0 : (∫ u in Ioi (0 : ℝ), u ^ (alpha - 1) * Real.exp (-z * u)) =
      z ^ (-alpha) * Real.Gamma alpha := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi halpha0 hz
    rw [one_div, Real.inv_rpow hz.le, ← Real.rpow_neg hz.le] at h
    simpa [mul_comm] using h
  let T : ℕ → ℝ → ℝ := fun m u ↦ ((-z) ^ m / m.factorial) * u ^ (alpha + (m : ℝ) - 1)
  have hT_int : ∀ m : ℕ, Integrable (T m) (volume.restrict (Ioc (0 : ℝ) 1)) := fun m ↦ by
    dsimp only [T]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegral.intervalIntegrable_rpow'
        (by linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m] :
          (-1 : ℝ) < alpha + m - 1)).const_mul _)
  have hT_norm : ∀ m : ℕ, (∫ u in Ioc (0 : ℝ) 1, ‖T m u‖) ≤ (z ^ m / m.factorial) / alpha := by
    intro m
    have hle : (∫ u in Ioc (0 : ℝ) 1, ‖T m u‖) ≤
        ∫ u in Ioc (0 : ℝ) 1, (z ^ m / m.factorial) * u ^ (alpha - 1) := by
      refine setIntegral_mono_on (hT_int m).norm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _))
        measurableSet_Ioc ?_
      intro u hu
      dsimp only [T]
      rw [norm_mul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos hz,
        abs_of_pos (by positivity : (0 : ℝ) < m.factorial),
        Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
      have hrpow_le : u ^ (alpha + (m : ℝ) - 1) ≤ u ^ (alpha - 1) := by
        rw [Real.rpow_def_of_pos hu.1, Real.rpow_def_of_pos hu.1]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log u ≤ 0 := Real.log_nonpos hu.1.le hu.2
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    refine hle.trans_eq ?_
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith))]
    have hsub : alpha - 1 + 1 = alpha := by ring
    rw [hsub, Real.zero_rpow halpha0.ne', Real.one_rpow]
    ring
  have hT_sum : Summable fun m : ℕ ↦ ∫ u in Ioc (0 : ℝ) 1, ‖T m u‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hT_norm
      ((real_hasSum_exp z).summable.div_const alpha)
  have hswap := integral_tsum_of_summable_integral_norm hT_int hT_sum
  have hcongr : (∫ u in Ioc (0 : ℝ) 1, u ^ (alpha - 1) * Real.exp (-z * u)) =
      ∫ u in Ioc (0 : ℝ) 1, ∑' m : ℕ, T m u := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hs := (real_hasSum_exp (-z * u)).mul_left (u ^ (alpha - 1))
    rw [← hs.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    dsimp only [T]
    rw [mul_pow, ← Real.rpow_natCast u m]
    calc u ^ (alpha - 1) * ((-z) ^ m * u ^ (m : ℝ) / m.factorial)
        = ((-z) ^ m / m.factorial) * (u ^ (alpha - 1) * u ^ (m : ℝ)) := by ring
      _ = ((-z) ^ m / m.factorial) * u ^ (alpha + (m : ℝ) - 1) := by
          rw [← Real.rpow_add hu.1]; congr 2; ring
  have heval_01 : (∫ u in Ioc (0 : ℝ) 1, u ^ (alpha - 1) * Real.exp (-z * u)) =
      ∑' m : ℕ, ((-z) ^ m / m.factorial) / (alpha + (m : ℝ)) := by
    rw [hcongr, ← hswap]
    refine tsum_congr fun m ↦ ?_
    dsimp only [T]
    have hpos_m : (-1 : ℝ) < alpha + (m : ℝ) - 1 := by
      linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
    have ha_ne : alpha + (m : ℝ) ≠ 0 := by positivity
    have hden : alpha + (m : ℝ) - 1 + 1 = alpha + (m : ℝ) := by ring
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl hpos_m), hden,
      Real.zero_rpow ha_ne, Real.one_rpow]
    ring
  let F : ℕ → ℝ := fun m ↦ ((-z) ^ m / m.factorial) / (alpha + (m : ℝ))
  have hF_summ : Summable F := by
    refine Summable.of_norm_bounded ((real_hasSum_exp z).summable.div_const alpha) fun m ↦ ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_div, abs_div, abs_pow, abs_neg, abs_of_pos hz,
      abs_of_pos (by positivity : (0 : ℝ) < m.factorial), abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) halpha0
      (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
  have hpoch_step : ∀ (x : ℝ) (j : ℕ),
      (ascPochhammer ℝ j).eval (x + 1) * x = (ascPochhammer ℝ j).eval x * (x + (j : ℝ)) := by
    intro x j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      push_cast
      linear_combination (x + (j : ℝ) + 1) * ih
  have hF_even : ∀ j : ℕ, -F (2 * j) =
      (1 / 2 : ℝ) * ProbabilityTheory.beta (((1 : ℕ) + 1) / 2) (-((alpha + 1 - 1) / 2)) *
        (((ascPochhammer ℝ j).eval (alpha / 2) /
          ((ascPochhammer ℝ j).eval (1 / 2) *
            (ascPochhammer ℝ j).eval ((alpha + 1 + 1) / 2))) *
          ((z ^ 2 / 4) ^ j / j.factorial)) := by
    intro j
    dsimp only [F]
    rw [factorial_two_mul j]
    simp only [Nat.cast_one, add_sub_cancel_right]
    rw [ProbabilityTheory.beta]
    have harg1 : (1 + 1 : ℝ) / 2 = 1 := by norm_num
    have harg2 : 1 + -(alpha / 2) = 1 - alpha / 2 := by ring
    have harg3 : (alpha + 1 + 1) / 2 = alpha / 2 + 1 := by ring
    rw [harg1, Real.Gamma_one, harg2, harg3]
    have hga : Real.Gamma (1 - alpha / 2) = (-alpha / 2) * Real.Gamma (-alpha / 2) := by
      rw [show 1 - alpha / 2 = (-alpha / 2) + 1 by ring]
      exact Real.Gamma_add_one (by linarith)
    rw [hga]
    have hneg1 : (-z) ^ (2 * j) = (z ^ 2) ^ j := by rw [pow_mul, neg_sq]
    rw [hneg1, div_pow]
    have hpr := hpoch_step (alpha / 2) j
    have ha0 : alpha ≠ 0 := halpha0.ne'
    have hga0 : Real.Gamma (-alpha / 2) ≠ 0 := by
      refine Real.Gamma_ne_zero fun m hm ↦ ?_
      have hlin : alpha = 2 * (m : ℝ) := by linear_combination -2 * hm
      rcases m with _ | m
      · simp at hlin; linarith
      · have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith
    have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
    have hfact : (j.factorial : ℝ) ≠ 0 := by positivity
    have ha12 : (ascPochhammer ℝ j).eval (1 / 2) ≠ 0 := (ascPochhammer_one_half_pos j).ne'
    have ha_a : (ascPochhammer ℝ j).eval (alpha / 2) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall (fun _ ↦ by positivity) j
    have ha_a1 : (ascPochhammer ℝ j).eval (alpha / 2 + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall (fun _ ↦ by positivity) j
    have hden : alpha + ((2 * j : ℕ) : ℝ) ≠ 0 := by positivity
    have hga0' : Real.Gamma (-(alpha / 2)) ≠ 0 := by convert hga0 using 2; ring
    have ha_a1' : (ascPochhammer ℝ j).eval ((alpha + 2) / 2) ≠ 0 := by
      convert ha_a1 using 2; ring
    push_cast at hden ⊢
    field_simp [ha0, hga0, hga0', h4, hfact, ha12, ha_a, ha_a1, ha_a1', hden]
    rw [show (alpha + 2) / 2 = alpha / 2 + 1 by ring]
    linear_combination -2 * hpr
  have hF_odd : ∀ j : ℕ, -F (2 * j + 1) =
      -(1 / 2 : ℝ) * z * ProbabilityTheory.beta (((1 : ℕ) + 1) / 2) (-((alpha + 1) / 2)) *
        (((ascPochhammer ℝ j).eval ((1 + alpha) / 2) /
          ((ascPochhammer ℝ j).eval (3 / 2) *
            (ascPochhammer ℝ j).eval ((alpha + 1) / 2 + 1))) *
          ((z ^ 2 / 4) ^ j / j.factorial)) := by
    intro j
    dsimp only [F]
    rw [factorial_two_mul_add_one j]
    simp only [Nat.cast_one]
    rw [ProbabilityTheory.beta]
    have harg1 : (1 + 1 : ℝ) / 2 = 1 := by norm_num
    have harg2 : 1 + -((alpha + 1) / 2) = (1 - alpha) / 2 := by ring
    rw [harg1, Real.Gamma_one, harg2]
    have hga : Real.Gamma ((1 - alpha) / 2) =
        (-((alpha + 1) / 2)) * Real.Gamma (-((alpha + 1) / 2)) := by
      rw [show (1 - alpha) / 2 = (-((alpha + 1) / 2)) + 1 by ring]
      exact Real.Gamma_add_one (by linarith)
    rw [hga]
    have hneg1 : (-z) ^ (2 * j + 1) = -z * (z ^ 2) ^ j := by
      rw [pow_succ, pow_mul, neg_sq]; ring
    rw [hneg1, div_pow]
    have hpr := hpoch_step ((alpha + 1) / 2) j
    have ha1_ne : alpha + 1 ≠ 0 := by positivity
    have hga0 : Real.Gamma (-((alpha + 1) / 2)) ≠ 0 := by
      refine Real.Gamma_ne_zero fun m hm ↦ ?_
      have hlin : alpha + 1 = 2 * (m : ℝ) := by linear_combination -2 * hm
      rcases m with _ | m
      · simp at hlin; linarith
      · have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith
    have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
    have hfact : (j.factorial : ℝ) ≠ 0 := by positivity
    have ha32 : (ascPochhammer ℝ j).eval (3 / 2) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall (fun _ ↦ by positivity) j
    have ha_a : (ascPochhammer ℝ j).eval ((1 + alpha) / 2) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall (fun _ ↦ by positivity) j
    have ha_a1 : (ascPochhammer ℝ j).eval ((alpha + 1) / 2 + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall (fun _ ↦ by positivity) j
    have ha_a1' : (ascPochhammer ℝ j).eval ((alpha + 1 + 2) / 2) ≠ 0 := by
      convert ha_a1 using 2; ring
    have hden : alpha + ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have heq_a : (1 + alpha) / 2 = (alpha + 1) / 2 := by ring
    rw [heq_a] at ha_a ⊢
    push_cast at hden ⊢
    field_simp [ha1_ne, hga0, h4, hfact, ha32, ha_a, ha_a1, ha_a1', hden]
    rw [show (alpha + 1 + 2) / 2 = (alpha + 1) / 2 + 1 by ring]
    linear_combination 2 * hpr
  have h1F2_1 : HasSum (fun j : ℕ ↦ -F (2 * j))
      ((1 / 2 : ℝ) * ProbabilityTheory.beta (((1 : ℕ) + 1) / 2) (-((alpha + 1 - 1) / 2)) *
        generalizedHypergeometric1F2 (alpha / 2) (1 / 2) ((alpha + 1 + 1) / 2) (z ^ 2 / 4)) := by
    have hfun : (fun j : ℕ ↦ -F (2 * j)) = fun j : ℕ ↦
        (1 / 2 : ℝ) * ProbabilityTheory.beta (((1 : ℕ) + 1) / 2) (-((alpha + 1 - 1) / 2)) *
          (((ascPochhammer ℝ j).eval (alpha / 2) /
            ((ascPochhammer ℝ j).eval (1 / 2) *
              (ascPochhammer ℝ j).eval ((alpha + 1 + 1) / 2))) *
            ((z ^ 2 / 4) ^ j / j.factorial)) := funext hF_even
    rw [hfun]
    simp only [Nat.cast_one]
    have hs := summable_generalizedHypergeometric1F2 (alpha / 2)
      (eta := 1 / 2) (zeta := (alpha + 1 + 1) / 2)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) (z ^ 2 / 4)
    rw [generalizedHypergeometric1F2_def]
    exact hs.hasSum.mul_left _
  have h1F2_2 : HasSum (fun j : ℕ ↦ -F (2 * j + 1))
      (-(1 / 2 : ℝ) * z * ProbabilityTheory.beta (((1 : ℕ) + 1) / 2) (-((alpha + 1) / 2)) *
        generalizedHypergeometric1F2 ((1 + alpha) / 2) (3 / 2) ((alpha + 1) / 2 + 1)
          (z ^ 2 / 4)) := by
    have hfun : (fun j : ℕ ↦ -F (2 * j + 1)) = fun j : ℕ ↦
        -(1 / 2 : ℝ) * z * ProbabilityTheory.beta (((1 : ℕ) + 1) / 2) (-((alpha + 1) / 2)) *
          (((ascPochhammer ℝ j).eval ((1 + alpha) / 2) /
            ((ascPochhammer ℝ j).eval (3 / 2) *
              (ascPochhammer ℝ j).eval ((alpha + 1) / 2 + 1))) *
            ((z ^ 2 / 4) ^ j / j.factorial)) := funext hF_odd
    rw [hfun]
    simp only [Nat.cast_one]
    have hs := summable_generalizedHypergeometric1F2 ((1 + alpha) / 2)
      (eta := 3 / 2) (zeta := (alpha + 1) / 2 + 1)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) (z ^ 2 / 4)
    rw [generalizedHypergeometric1F2_def]
    exact hs.hasSum.mul_left _
  have hF_tot : -(∑' m : ℕ, F m) =
      (1 / 2 : ℝ) * ProbabilityTheory.beta (((1 : ℕ) + 1) / 2) (-((alpha + 1 - 1) / 2)) *
        generalizedHypergeometric1F2 (alpha / 2) (1 / 2) ((alpha + 1 + 1) / 2) (z ^ 2 / 4) -
      (1 / 2 : ℝ) * z * ProbabilityTheory.beta (((1 : ℕ) + 1) / 2) (-((alpha + 1) / 2)) *
        generalizedHypergeometric1F2 ((1 + alpha) / 2) (3 / 2) ((alpha + 1) / 2 + 1)
          (z ^ 2 / 4) := by
    have h1 := ((hasSum_even_odd_split hF_summ).neg.congr_fun (fun j ↦ by ring)).unique
      (h1F2_1.add h1F2_2)
    linarith
  rw [lightUnitIntegral_def, lightUnitClosed_def]
  have hint_eq : (∫ u in Ioi (1 : ℝ),
      u ^ (alpha - 1) * Real.exp (-z * u) * (u ^ 2 - 1) ^ ((((1 : ℕ) : ℝ) - 1) / 2)) =
      ∫ u in Ioi (1 : ℝ), u ^ (alpha - 1) * Real.exp (-z * u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp
  rw [hint_eq, hsplit, heval_0, heval_01]
  have hF_def : (∑' m : ℕ, ((-z) ^ m / m.factorial) / (alpha + (m : ℝ))) = ∑' m : ℕ, F m := rfl
  rw [hF_def]
  simp only [Nat.cast_one]
  have h1F2_0 : generalizedHypergeometric1F2 (-(((1 : ℝ) - 1) / 2))
      (-((alpha + 1 - 2) / 2)) (-((alpha + 1 - 3) / 2)) (z ^ 2 / 4) = 1 := by
    rw [show -(((1 : ℝ) - 1) / 2) = 0 by ring]
    exact generalizedHypergeometric1F2_zero_left (-((alpha + 1 - 2) / 2))
      (-((alpha + 1 - 3) / 2)) (z ^ 2 / 4)
  rw [h1F2_0]
  have hz_exp : z ^ (1 - alpha - 1) = z ^ (-alpha) := by congr 1; ring
  have hga_exp : Real.Gamma (alpha + 1 - 1) = Real.Gamma alpha := by congr 1; ring
  rw [hz_exp, hga_exp]
  linarith

lemma lightUnit_one {alpha z : ℝ}
    (halpha : 0 < alpha) (hnonint : ∀ n : ℤ, alpha ≠ n) (hz : 0 < z) :
    lightUnitIntegral 1 alpha z = lightUnitClosed 1 alpha z :=
  lightUnit_of_lt_one_ind 1 (fun ha0 ha1 hy ↦ lightUnit_one_of_lt_one ha0 ha1 hy) halpha hnonint hz

end Papers.arxiv_2511_08116
