module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, "On a constant
   related to the Bellman function of three integral variables of the dyadic maximal operator:
   Part B", arXiv:2501.14235v1, https://arxiv.org/abs/2501.14235. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14235.LimitAnalysis
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Curve Case and Global Monotonicity on `InImplicitDomain`

This module proves that $\gamma(s_1, s_2) < 0$ along the curve $s_2 = H_q(\omega_p(s_1))$, combines
continuity and the $s_1 \to 0^+$ negativity of $\gamma_0(s_2)$ to show $\gamma(s_1, s_2) \le 0$
everywhere on `InImplicitDomain`, and establishes strict antitone monotonicity of
$s_1 \mapsto t(s_1, s_2)$ on `InImplicitDomain`.

## Main declarations

* `bellmanTauVal_melasCurve`, `bellmanImplicitEq_melasCurve`, `melasCurve_mem_inImplicitDomain`,
  `tBellman_melasCurve`, `bellmanTau_melasCurve`, `gammaCoeff_neg_melasCurve`,
  `strictMonoOn_melasCurve`, `rpow_lt_melasCurve`: evaluation, sign, monotonicity, and TikZ curve
  ordering along $s_2 = H_q(\omega_p(s_1))$.
* `bellmanTauVal_strictMonoOn_s1`, `gammaCoeff_nonpos`: strict monotonicity of
  $\tau(s_1, s_2, t)$ in $s_1$ and global nonpositivity $\gamma(s_1, s_2) \le 0$ on
  `InImplicitDomain`.
* `tBellman_antitoneOn`, `tBellman_strictAntiOn`, `tBellman_strictAntiOn_witness`: antitone and
  strict antitone monotonicity of $s_1 \mapsto t(s_1, s_2)$ on `InImplicitDomain`.

## Source correspondence

Corresponds to Section 2 (`sec:3`, lines 250–302 and 389–430, including the $(s_1, s_2)$ TikZ phase
diagram) of `main.tex` (`arXiv:2501.14235v1`).

## Formalization notes

None (see `LimitAnalysis` for the line 387 inequality discrepancy).
-/

public section

namespace Papers.arxiv_2501_14235

/-! ### Curve $\omega_p(s_1) = \omega_q(s_2)$ (`main.tex` lines 251–278) -/

private lemma melasCurve_mem_inHalfDomain {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Set.Ioo 0 1) (hs₂ : s₂ = melasH q (melasOmega p s₁)) :
    InHalfDomain p q s₁ s₂ ∧ s₂ ∈ Set.Ioo 0 1 ∧ melasH q (p / (p - 1)) < s₂ := by
  have hp : 1 < p := hq.trans hqp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  let lam := melasOmega p s₁
  have hlam_ioo : lam ∈ Set.Ioo 1 (p / (p - 1)) := melasOmega_mem_Ioo hp hs₁
  have hr_lt : p / (p - 1) < q / (q - 1) := by
    rw [div_lt_div_iff₀ hp1 hq1]
    nlinarith
  have hlam_q : lam ∈ Set.Ioo 1 (q / (q - 1)) := ⟨hlam_ioo.1, hlam_ioo.2.trans hr_lt⟩
  have hs₂_ioo : s₂ ∈ Set.Ioo 0 1 := by
    rw [hs₂]
    exact mapsTo_melasH_Ioo hq hlam_q
  have hs₂_gt : melasH q (p / (p - 1)) < s₂ := by
    rw [hs₂]
    have h1 : lam ∈ Set.Icc 1 (q / (q - 1)) := Set.Ioo_subset_Icc_self hlam_q
    have h2 : p / (p - 1) ∈ Set.Icc 1 (q / (q - 1)) :=
      ⟨(by rw [one_le_div hp1]; linarith), hr_lt.le⟩
    exact strictAntiOn_melasH hq h1 h2 hlam_ioo.2
  have hs₁_eq : s₁ = melasH p lam := (melasH_melasOmega hp (Set.Ioo_subset_Icc_self hs₁)).symm
  have hs₁_lt : s₁ < s₂ ^ ((p - 1) / (q - 1)) := by
    rw [hs₁_eq, hs₂]
    exact melasH_curve_domain_bound hq hqp hlam_ioo
  refine ⟨(inHalfDomain_iff p q s₁ s₂).mpr ⟨hq, hqp, hs₂_ioo.1, hs₂_ioo.2, hs₁.1, hs₁_lt.le⟩,
    hs₂_ioo, hs₂_gt⟩

/-- On the curve $s_2 = H_q(\omega_p(s_1))$ with $s_1 \in (0, 1)$,
$\tau(s_1, s_2, \omega_p(s_1)) = s_2$. -/
theorem bellmanTauVal_melasCurve {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Set.Ioo 0 1) (hs₂ : s₂ = melasH q (melasOmega p s₁)) :
    bellmanTauVal p q s₁ s₂ (melasOmega p s₁) = s₂ := by
  have hp : 1 < p := hq.trans hqp
  obtain ⟨hhalf, hs₂_ioo, _⟩ := melasCurve_mem_inHalfDomain hq hqp hs₁ hs₂
  let lam := melasOmega p s₁
  have hlam_ioo : lam ∈ Set.Ioo 1 (p / (p - 1)) := melasOmega_mem_Ioo hp hs₁
  have hlam1 : 1 < lam := hlam_ioo.1
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam1
  have hden : 0 < lam ^ (p - q) - s₁ / s₂ := t_rpow_sub_s1_div_s2_pos hhalf hlam1.le
  have hs₁_eq : s₁ = p * lam ^ (p - 1) - (p - 1) * lam ^ p := by
    have := melasH_melasOmega hp (Set.Ioo_subset_Icc_self hs₁)
    rw [melasH_def] at this
    exact this.symm
  have hs₂_eq : s₂ = q * lam ^ (q - 1) - (q - 1) * lam ^ q := by
    rw [hs₂, melasH_def]
  have hp_pow : lam ^ p = lam ^ (p - 1) * lam := by
    conv_lhs => rw [show p = (p - 1) + 1 by ring]
    rw [Real.rpow_add hlam0, Real.rpow_one]
  have hq_pow : lam ^ q = lam ^ (q - 1) * lam := by
    conv_lhs => rw [show q = (q - 1) + 1 by ring]
    rw [Real.rpow_add hlam0, Real.rpow_one]
  have hpq1 : lam ^ (p - q) * lam ^ (q - 1) = lam ^ (p - 1) := by
    rw [← Real.rpow_add hlam0]
    congr 1
    ring
  have hpqq : lam ^ (p - q) * lam ^ q = lam ^ p := by
    rw [← Real.rpow_add hlam0]
    congr 1
    ring
  rw [bellmanTauVal_def]
  change ((p - q) / p) * ((lam ^ p - s₁) / (lam ^ (p - q) - s₁ / s₂)) = s₂
  have hnum_id : ((p - q) / p) * (lam ^ p - s₁) = (p - q) * lam ^ (p - 1) * (lam - 1) := by
    rw [hs₁_eq, hp_pow]
    have hp0 : p ≠ 0 := by linarith
    field_simp
    ring
  have hden_id : (lam ^ (p - q) - s₁ / s₂) * s₂ = (p - q) * lam ^ (p - 1) * (lam - 1) := by
    have hs₂_ne : s₂ ≠ 0 := hs₂_ioo.1.ne'
    calc
      (lam ^ (p - q) - s₁ / s₂) * s₂ = lam ^ (p - q) * s₂ - s₁ := by
        rw [sub_mul, div_mul_cancel₀ _ hs₂_ne]
      _ = lam ^ (p - q) * (q * lam ^ (q - 1) - (q - 1) * lam ^ q) -
            (p * lam ^ (p - 1) - (p - 1) * lam ^ p) := by rw [hs₂_eq, hs₁_eq]
      _ = q * (lam ^ (p - q) * lam ^ (q - 1)) - (q - 1) * (lam ^ (p - q) * lam ^ q) -
            (p * lam ^ (p - 1) - (p - 1) * lam ^ p) := by ring
      _ = q * lam ^ (p - 1) - (q - 1) * lam ^ p - (p * lam ^ (p - 1) - (p - 1) * lam ^ p) := by
          rw [hpq1, hpqq]
      _ = (p - q) * (lam ^ p - lam ^ (p - 1)) := by ring
      _ = (p - q) * lam ^ (p - 1) * (lam - 1) := by rw [hp_pow]; ring
  have hmul : s₂ * (lam ^ (p - q) - s₁ / s₂) = ((p - q) / p) * (lam ^ p - s₁) := by
    rw [mul_comm, hden_id, hnum_id]
  have hden_ne : lam ^ (p - q) - s₁ / s₂ ≠ 0 := hden.ne'
  rw [← mul_div_assoc, div_eq_iff hden_ne]
  exact hmul.symm

/-- On the curve $s_2 = H_q(\omega_p(s_1))$ with $s_1 \in (0, 1)$,
$\omega_p(s_1)$ solves `bellmanImplicitEq`. -/
theorem bellmanImplicitEq_melasCurve {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Set.Ioo 0 1) (hs₂ : s₂ = melasH q (melasOmega p s₁)) :
    bellmanImplicitEq p q s₁ s₂ (melasOmega p s₁) := by
  have hp : 1 < p := hq.trans hqp
  obtain ⟨hhalf, hs₂_ioo, _⟩ := melasCurve_mem_inHalfDomain hq hqp hs₁ hs₂
  let lam := melasOmega p s₁
  have hlam_ioo : lam ∈ Set.Ioo 1 (p / (p - 1)) := melasOmega_mem_Ioo hp hs₁
  have hr_lt : p / (p - 1) < q / (q - 1) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hp) (sub_pos.mpr hq)]
    nlinarith
  have hlam_icc : lam ∈ Set.Icc 1 (q / (q - 1)) :=
    ⟨hlam_ioo.1.le, (hlam_ioo.2.trans hr_lt).le⟩
  have hω_s₂ : melasOmega q s₂ = lam := by
    rw [hs₂]
    exact melasOmega_melasH hq hlam_icc
  have htau : bellmanTauVal p q s₁ s₂ lam = s₂ := bellmanTauVal_melasCurve hq hqp hs₁ hs₂
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam_ioo.1
  have hs₁_eq : s₁ = p * lam ^ (p - 1) - (p - 1) * lam ^ p := by
    have := melasH_melasOmega hp (Set.Ioo_subset_Icc_self hs₁)
    rw [melasH_def] at this
    exact this.symm
  have hs₂_eq : s₂ = q * lam ^ (q - 1) - (q - 1) * lam ^ q := by
    rw [hs₂, melasH_def]
  have hp_pow : lam ^ p = lam ^ (p - 1) * lam := by
    conv_lhs => rw [show p = (p - 1) + 1 by ring]
    rw [Real.rpow_add hlam0, Real.rpow_one]
  have hq_pow : lam ^ q = lam ^ (q - 1) * lam := by
    conv_lhs => rw [show q = (q - 1) + 1 by ring]
    rw [Real.rpow_add hlam0, Real.rpow_one]
  have hpq1 : lam ^ (p - q) * lam ^ (q - 1) = lam ^ (p - 1) := by
    rw [← Real.rpow_add hlam0]
    congr 1
    ring
  have hpqq : lam ^ (p - q) * lam ^ q = lam ^ p := by
    rw [← Real.rpow_add hlam0]
    congr 1
    ring
  rw [bellmanImplicitEq_iff, bellmanImplicitLHS_def, bellmanImplicitRHS_def, bellmanAlpha_def]
  change q * (p * (melasOmega q (bellmanTauVal p q s₁ s₂ lam)) ^ (q - 1) -
      (p - 1) * (melasOmega q (bellmanTauVal p q s₁ s₂ lam)) ^ q) *
      (lam ^ (p - q) - s₁ / s₂) =
    (p - q) * s₁ * ((melasOmega q s₂) ^ q / s₂ - 1)
  rw [htau, hω_s₂]
  have hs₂_ne : s₂ ≠ 0 := hs₂_ioo.1.ne'
  have hden_id : lam ^ (p - q) - s₁ / s₂ = (p - q) * lam ^ (p - 1) * (lam - 1) / s₂ := by
    rw [eq_div_iff hs₂_ne, sub_mul, div_mul_cancel₀ _ hs₂_ne, hs₂_eq, hs₁_eq]
    calc
      lam ^ (p - q) * (q * lam ^ (q - 1) - (q - 1) * lam ^ q) -
          (p * lam ^ (p - 1) - (p - 1) * lam ^ p)
          = q * (lam ^ (p - q) * lam ^ (q - 1)) - (q - 1) * (lam ^ (p - q) * lam ^ q) -
              (p * lam ^ (p - 1) - (p - 1) * lam ^ p) := by ring
      _ = q * lam ^ (p - 1) - (q - 1) * lam ^ p - (p * lam ^ (p - 1) - (p - 1) * lam ^ p) := by
          rw [hpq1, hpqq]
      _ = (p - q) * (lam ^ p - lam ^ (p - 1)) := by ring
      _ = (p - q) * lam ^ (p - 1) * (lam - 1) := by rw [hp_pow]; ring
  have hα_id : lam ^ q / s₂ - 1 = q * lam ^ (q - 1) * (lam - 1) / s₂ := by
    rw [eq_div_iff hs₂_ne, sub_mul, div_mul_cancel₀ _ hs₂_ne, one_mul, hs₂_eq, hq_pow]
    ring
  rw [hden_id, hα_id]
  have hid1 : (p * lam ^ (q - 1) - (p - 1) * lam ^ q) * lam ^ (p - 1) =
      s₁ * lam ^ (q - 1) := by
    rw [hs₁_eq, hp_pow, hq_pow]
    ring
  calc
    q * (p * lam ^ (q - 1) - (p - 1) * lam ^ q) * ((p - q) * lam ^ (p - 1) * (lam - 1) / s₂)
        = (p - q) * q * ((p * lam ^ (q - 1) - (p - 1) * lam ^ q) * lam ^ (p - 1)) *
            (lam - 1) / s₂ := by ring
    _ = (p - q) * q * (s₁ * lam ^ (q - 1)) * (lam - 1) / s₂ := by rw [hid1]
    _ = (p - q) * s₁ * (q * lam ^ (q - 1) * (lam - 1) / s₂) := by ring

/-- Every point $(s_1, H_q(\omega_p(s_1)))$ with $s_1 \in (0, 1)$ lies in `InImplicitDomain`
(`main.tex` line 251). -/
theorem melasCurve_mem_inImplicitDomain {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Set.Ioo 0 1) (hs₂ : s₂ = melasH q (melasOmega p s₁)) :
    InImplicitDomain p q s₁ s₂ := by
  have hp : 1 < p := hq.trans hqp
  obtain ⟨hhalf, hs₂_ioo, hs₂_gt⟩ := melasCurve_mem_inHalfDomain hq hqp hs₁ hs₂
  let lam := melasOmega p s₁
  have hlam1 : 1 < lam := (melasOmega_mem_Ioo hp hs₁).1
  have htau_eq : bellmanTauVal p q s₁ s₂ lam = s₂ := bellmanTauVal_melasCurve hq hqp hs₁ hs₂
  have hlam_lt : lam < bellmanTMax p q s₁ s₂ := by
    rw [← bellmanTauVal_lt_one_iff hhalf hlam1.le, htau_eq]
    exact hs₂_ioo.2
  have hlhs_lt : bellmanImplicitLHS p q s₁ s₂ lam <
      bellmanImplicitLHS p q s₁ s₂ (bellmanTMax p q s₁ s₂) := by
    refine bellmanImplicitLHS_strictMonoOn hhalf ⟨⟨hlam1.le, hlam_lt.le⟩, ?_⟩
      ⟨⟨(one_lt_bellmanTMax hhalf).le, le_rfl⟩, ?_⟩ hlam_lt
    · rwa [htau_eq]
    · rw [bellmanTauVal_bellmanTMax hhalf]
      exact (melasH_endpoint_mem_Ioo hq hqp).2
  have heq := (bellmanImplicitEq_iff _ _ _ _ _).mp (bellmanImplicitEq_melasCurve hq hqp hs₁ hs₂)
  rw [heq] at hlhs_lt
  have hs₁_lt_zero := (bellmanImplicitLHS_bellmanTMax_gt_iff hhalf).mp hlhs_lt
  obtain ⟨_, _, _, _, hs₁0, hs₁_le⟩ := (inHalfDomain_iff p q s₁ s₂).mp hhalf
  exact (inImplicitDomain_iff p q s₁ s₂).mpr
    ⟨hq, hqp, hs₂_ioo.1, hs₂_ioo.2, hs₁0, lt_min_iff.mpr ⟨by
      have h1 : s₁ < s₂ ^ ((p - 1) / (q - 1)) := by
        have hs₁_eq : s₁ = melasH p lam :=
          (melasH_melasOmega hp (Set.Ioo_subset_Icc_self hs₁)).symm
        rw [hs₁_eq, hs₂]
        exact melasH_curve_domain_bound hq hqp (melasOmega_mem_Ioo hp hs₁)
      exact h1, hs₁_lt_zero⟩⟩

/-- On the curve $s_2 = H_q(\omega_p(s_1))$ with $s_1 \in (0, 1)$, $t(s_1, s_2) = \omega_p(s_1)$
(`main.tex` line 256). -/
theorem tBellman_melasCurve {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Set.Ioo 0 1) (hs₂ : s₂ = melasH q (melasOmega p s₁)) :
    tBellman p q s₁ s₂ = melasOmega p s₁ := by
  have hp : 1 < p := hq.trans hqp
  have hdom := melasCurve_mem_inImplicitDomain hq hqp hs₁ hs₂
  let lam := melasOmega p s₁
  have hlam1 : 1 < lam := (melasOmega_mem_Ioo hp hs₁).1
  have htau_eq : bellmanTauVal p q s₁ s₂ lam = s₂ := bellmanTauVal_melasCurve hq hqp hs₁ hs₂
  have hs₂_ioo := (melasCurve_mem_inHalfDomain hq hqp hs₁ hs₂).2.1
  have hlam_lt : lam < bellmanTMax p q s₁ s₂ := by
    rw [← bellmanTauVal_lt_one_iff hdom.inHalfDomain hlam1.le, htau_eq]
    exact hs₂_ioo.2
  exact (tBellman_eq hdom ⟨hlam1.le, hlam_lt.le⟩
    (bellmanImplicitEq_melasCurve hq hqp hs₁ hs₂)).symm

/-- On the curve $s_2 = H_q(\omega_p(s_1))$ with $s_1 \in (0, 1)$, $\tau(s_1, s_2) = s_2$
(`main.tex` line 267). -/
theorem bellmanTau_melasCurve {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Set.Ioo 0 1) (hs₂ : s₂ = melasH q (melasOmega p s₁)) :
    bellmanTau p q s₁ s₂ = s₂ := by
  rw [bellmanTau_def, tBellman_melasCurve hq hqp hs₁ hs₂]
  exact bellmanTauVal_melasCurve hq hqp hs₁ hs₂

/-- On the curve $s_2 = H_q(\omega_p(s_1))$ with $s_1 \in (0, 1)$, $\gamma(s_1, s_2) < 0$
(`main.tex` line 275). -/
theorem gammaCoeff_neg_melasCurve {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Set.Ioo 0 1) (hs₂ : s₂ = melasH q (melasOmega p s₁)) :
    gammaCoeff p q s₁ s₂ < 0 := by
  have hp : 1 < p := hq.trans hqp
  obtain ⟨_, hs₂_ioo, _⟩ := melasCurve_mem_inHalfDomain hq hqp hs₁ hs₂
  let lam := melasOmega p s₁
  have hlam_ioo : lam ∈ Set.Ioo 1 (p / (p - 1)) := melasOmega_mem_Ioo hp hs₁
  have hr_lt : p / (p - 1) < q / (q - 1) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hp) (sub_pos.mpr hq)]
    nlinarith
  have hlam_icc : lam ∈ Set.Icc 1 (q / (q - 1)) :=
    ⟨hlam_ioo.1.le, (hlam_ioo.2.trans hr_lt).le⟩
  have hω_eq : melasOmega q s₂ = lam := by
    rw [hs₂]
    exact melasOmega_melasH hq hlam_icc
  have ht_eq : tBellman p q s₁ s₂ = lam := tBellman_melasCurve hq hqp hs₁ hs₂
  have hτ_eq : bellmanTau p q s₁ s₂ = s₂ := bellmanTau_melasCurve hq hqp hs₁ hs₂
  have hα_pos : 0 < bellmanAlpha q s₂ := bellmanAlpha_pos hq hs₂_ioo
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp0 : 0 < p := by linarith
  have hlam1 : 0 < lam - 1 := sub_pos.mpr hlam_ioo.1
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam_ioo.1
  have hneg :
      bellmanAlpha q s₂ * ((q - p) * lam / (p * (q - 1) * (lam - 1))) < 0 := by
    refine mul_neg_of_pos_of_neg hα_pos ?_
    refine div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hqp) hlam0) ?_
    exact mul_pos (mul_pos hp0 hq1) hlam1
  have hid :
      gammaCoeff p q s₁ s₂ =
        bellmanAlpha q s₂ * ((q - p) * lam / (p * (q - 1) * (lam - 1))) := by
    rw [gammaCoeff_def, hτ_eq, hω_eq, ht_eq]
    have hα_def : lam ^ q / s₂ - 1 = bellmanAlpha q s₂ := by
      rw [bellmanAlpha_def, hω_eq]
    rw [hα_def]
    have hp_ne : p ≠ 0 := hp0.ne'
    have hq1_ne : q - 1 ≠ 0 := hq1.ne'
    have hlam1_ne : lam - 1 ≠ 0 := hlam1.ne'
    field_simp
    ring
  rwa [hid]

/-- Strict monotonicity of the boundary curve $s_1 \mapsto H_q(\omega_p(s_1))$ on $[0, 1]$, from
$H_q(p / (p - 1))$ at $0$ to $1$ at $1$ (`main.tex` lines 279–302). -/
theorem strictMonoOn_melasCurve {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    StrictMonoOn (fun s₁ ↦ melasH q (melasOmega p s₁)) (Set.Icc 0 1) := by
  have hp : 1 < p := hq.trans hqp
  have hpq_end : p / (p - 1) < q / (q - 1) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hp) (sub_pos.mpr hq)]
    nlinarith
  intro u hu v hv huv
  have hω_lt : melasOmega p v < melasOmega p u := strictAntiOn_melasOmega hp hu hv huv
  have hu_mem := melasOmega_mem_Icc hp hu
  have hv_mem := melasOmega_mem_Icc hp hv
  exact strictAntiOn_melasH hq ⟨hv_mem.1, hv_mem.2.trans hpq_end.le⟩
    ⟨hu_mem.1, hu_mem.2.trans hpq_end.le⟩ hω_lt

/-- Strict ordering $s_1^{(q - 1)/(p - 1)} < H_q(\omega_p(s_1))$ between the two boundary curves in
the $(s_1, s_2)$ TikZ diagram (`main.tex` lines 279–302) for $1 < q < p$ and $s_1 \in (0, 1)$. -/
theorem rpow_lt_melasCurve {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p) (hs₁ : s₁ ∈ Set.Ioo 0 1) :
    s₁ ^ ((q - 1) / (p - 1)) < melasH q (melasOmega p s₁) := by
  have hp : 1 < p := hq.trans hqp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let z : ℝ := melasOmega p s₁
  have hz : z ∈ Set.Ioo 1 (p / (p - 1)) := melasOmega_mem_Ioo hp hs₁
  have hlt : s₁ < (melasH q z) ^ ((p - 1) / (q - 1)) := by
    have h := melasH_curve_domain_bound hq hqp hz
    rwa [melasH_melasOmega hp (Set.Ioo_subset_Icc_self hs₁)] at h
  have hr_lt : p / (p - 1) < q / (q - 1) := by
    rw [div_lt_div_iff₀ hp1 hq1]
    nlinarith
  have hHq_pos : 0 < melasH q z :=
    (mapsTo_melasH_Ioo hq ⟨hz.1, hz.2.trans hr_lt⟩).1
  have hrpow := Real.rpow_lt_rpow hs₁.1.le hlt (div_pos hq1 hp1)
  have hexp : ((p - 1) / (q - 1)) * ((q - 1) / (p - 1)) = 1 := by
    field_simp [hq1.ne', hp1.ne']
  rw [← Real.rpow_mul hHq_pos.le, hexp, Real.rpow_one] at hrpow
  exact hrpow

/-! ### Global nonpositivity of $\gamma$ and strict monotonicity on `InImplicitDomain` -/

/-- Strict monotonicity of $s_1 \mapsto \tau(s_1, s_2, t)$ on `InHalfDomain` for fixed $t > 1$ and
$s_2 \in (0, 1)$ (`main.tex` lines 405–409, $\partial \tau / \partial s_1 > 0$). -/
theorem bellmanTauVal_strictMonoOn_s1 {p q s₂ t : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂ : s₂ ∈ Set.Ioo 0 1) (ht : 1 < t) :
    StrictMonoOn (fun s₁ ↦ bellmanTauVal p q s₁ s₂ t) {s₁ | InHalfDomain p q s₁ s₂} := by
  have hset : {s₁ | InHalfDomain p q s₁ s₂} = Set.Ioc 0 (s₂ ^ ((p - 1) / (q - 1))) := by
    ext s₁
    simp only [Set.mem_ofPred_eq, Set.mem_Ioc, inHalfDomain_iff]
    exact ⟨fun ⟨_, _, _, _, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hq, hqp, hs₂.1, hs₂.2, h1, h2⟩⟩
  rw [hset]
  have hp0 : 0 < p := by linarith
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 (s₂ ^ ((p - 1) / (q - 1))))
    (f' := fun s₁ ↦ ((p - q) / p) * (t ^ p / s₂ - t ^ (p - q)) /
      (t ^ (p - q) - s₁ / s₂) ^ 2) ?_ ?_ ?_
  · have hfun : ContinuousOn (fun s₁ ↦ ((p - q) / p) * ((t ^ p - s₁) / (t ^ (p - q) - s₁ / s₂)))
        (Set.Ioc 0 (s₂ ^ ((p - 1) / (q - 1)))) := by
      refine ContinuousOn.const_mul ?_ ((p - q) / p)
      refine ContinuousOn.div (continuous_const.sub continuous_id).continuousOn
        (continuous_const.sub (continuous_id.div_const s₂)).continuousOn ?_
      intro u hu
      have hu_dom : InHalfDomain p q u s₂ :=
        (inHalfDomain_iff p q u s₂).mpr ⟨hq, hqp, hs₂.1, hs₂.2, hu.1, hu.2⟩
      exact (t_rpow_sub_s1_div_s2_pos hu_dom ht.le).ne'
    refine hfun.congr fun u _ ↦ bellmanTauVal_def p q u s₂ t
  · intro u hu
    rw [interior_Ioc] at hu
    have hu_dom : InHalfDomain p q u s₂ :=
      (inHalfDomain_iff p q u s₂).mpr ⟨hq, hqp, hs₂.1, hs₂.2, hu.1, hu.2.le⟩
    exact (hasDerivAt_bellmanTauVal_s1 hu_dom ht.le).hasDerivWithinAt
  · intro u hu
    rw [interior_Ioc] at hu
    have hu_dom : InHalfDomain p q u s₂ :=
      (inHalfDomain_iff p q u s₂).mpr ⟨hq, hqp, hs₂.1, hs₂.2, hu.1, hu.2.le⟩
    have hden : 0 < t ^ (p - q) - u / s₂ := t_rpow_sub_s1_div_s2_pos hu_dom ht.le
    have htpq : t ^ (p - q) < t ^ p := by
      have hid : t ^ p = t ^ (p - q) * t ^ q := by
        rw [← Real.rpow_add ht0]
        congr 1
        ring
      have hq0 : 0 < q := by linarith
      have htq : 1 < t ^ q := Real.one_lt_rpow ht hq0
      have hpow_pos : 0 < t ^ (p - q) := Real.rpow_pos_of_pos ht0 _
      nlinarith
    have htp_div : t ^ p < t ^ p / s₂ :=
      (lt_div_iff₀ hs₂.1).mpr (by nlinarith [Real.rpow_pos_of_pos ht0 p, hs₂.2])
    have hnum_pos : 0 < t ^ p / s₂ - t ^ (p - q) := by linarith
    positivity

/-- Nonpositivity $\gamma(s_1, s_2) \le 0$ everywhere on `InImplicitDomain`
(`main.tex` lines 389–418). -/
theorem gammaCoeff_nonpos {p q s₁ s₂ : ℝ} (h : InImplicitDomain p q s₁ s₂) :
    gammaCoeff p q s₁ s₂ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  obtain ⟨hq, hqp, hs₂0, hs₂1, hs₁0, hs₁_min⟩ := (inImplicitDomain_iff p q s₁ s₂).mp h
  have hs₂_ioo : s₂ ∈ Set.Ioo 0 1 := ⟨hs₂0, hs₂1⟩
  have hγ_lim_neg : gammaLimit p q s₂ < 0 := gammaLimit_neg hq hqp hs₂_ioo
  have hev_neg : ∀ᶠ u in nhdsWithin 0 (Set.Ioi 0), gammaCoeff p q u s₂ < 0 :=
    (tendsto_gammaCoeff_nhdsWithin_zero hq hqp hs₂_ioo).eventually (Iio_mem_nhds hγ_lim_neg)
  have hev_ioo : ∀ᶠ u in nhdsWithin 0 (Set.Ioi 0), u ∈ Set.Ioo 0 s₁ := Ioo_mem_nhdsGT hs₁0
  obtain ⟨u₀, hu₀_ioo, hu₀_neg⟩ := (hev_ioo.and hev_neg).exists
  let S : Set ℝ := {u | 0 < u ∧ u ≤ s₁ ∧ gammaCoeff p q u s₂ ≤ 0}
  have hu₀_mem : u₀ ∈ S := ⟨hu₀_ioo.1, hu₀_ioo.2.le, hu₀_neg.le⟩
  have hS_ne : S.Nonempty := ⟨u₀, hu₀_mem⟩
  have hS_bdd : BddAbove S := ⟨s₁, fun _ hu ↦ hu.2.1⟩
  let b : ℝ := sSup S
  have hu₀_le_b : u₀ ≤ b := le_csSup hS_bdd hu₀_mem
  have hb_le_s₁ : b ≤ s₁ := csSup_le hS_ne fun _ hu ↦ hu.2.1
  have hb0 : 0 < b := lt_of_lt_of_le hu₀_ioo.1 hu₀_le_b
  have hb_dom : InImplicitDomain p q b s₂ :=
    (inImplicitDomain_iff p q b s₂).mpr
      ⟨hq, hqp, hs₂0, hs₂1, hb0, hb_le_s₁.trans_lt hs₁_min⟩
  have hb_lt_s₁ : b < s₁ := by
    refine lt_of_le_of_ne hb_le_s₁ ?_
    intro hbeq
    have hcont : ContinuousAt (fun u ↦ gammaCoeff p q u s₂) s₁ := continuousAt_gammaCoeff_s1 h
    have hev_pos := hcont.eventually (Ioi_mem_nhds hpos)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev_pos
    have hlt_b : b - min (δ / 2) (b / 2) < b := by
      have : 0 < min (δ / 2) (b / 2) := lt_min (half_pos hδ) (half_pos hb0)
      linarith
    obtain ⟨v, hv_mem, hv_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt_b
    have hv_le : v ≤ s₁ := hv_mem.2.1
    have hdist : dist v s₁ < δ := by
      rw [Real.dist_eq, abs_lt]
      have : min (δ / 2) (b / 2) ≤ δ / 2 := min_le_left _ _
      constructor <;> linarith
    have hv_pos : 0 < gammaCoeff p q v s₂ := hball hdist
    exact hv_mem.2.2.not_gt hv_pos
  have hgt_on : ∀ u ∈ Set.Ioc b s₁, 0 < gammaCoeff p q u s₂ := by
    intro u hu
    by_contra hle
    push Not at hle
    have hu_mem : u ∈ S := ⟨hb0.trans hu.1, hu.2, hle⟩
    exact hu.1.not_ge (le_csSup hS_bdd hu_mem)
  have hb_eq_zero : gammaCoeff p q b s₂ = 0 := by
    have hcont := continuousAt_gammaCoeff_s1 hb_dom
    have hb_nonpos : gammaCoeff p q b s₂ ≤ 0 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (Ioi_mem_nhds hgt))
      have hlt_b : b - min (δ / 2) (b / 2) < b := by
        have : 0 < min (δ / 2) (b / 2) := lt_min (half_pos hδ) (half_pos hb0)
        linarith
      obtain ⟨v, hv_mem, hv_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt_b
      have hv_le_b : v ≤ b := le_csSup hS_bdd hv_mem
      have hdist : dist v b < δ := by
        rw [Real.dist_eq, abs_lt]
        have : min (δ / 2) (b / 2) ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith
      exact hv_mem.2.2.not_gt (hball hdist)
    have hb_nonneg : 0 ≤ gammaCoeff p q b s₂ := by
      by_contra hlt
      push Not at hlt
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (Iio_mem_nhds hlt))
      let u := min s₁ (b + δ / 2)
      have hu_mem : u ∈ Set.Ioc b s₁ := ⟨lt_min hb_lt_s₁ (by linarith), min_le_left _ _⟩
      have hdist : dist u b < δ := by
        rw [Real.dist_eq, abs_lt]
        have : u ≤ b + δ / 2 := min_le_right _ _
        constructor <;> linarith [hu_mem.1]
      exact (hgt_on u hu_mem).not_gt (hball hdist)
    exact le_antisymm hb_nonpos hb_nonneg
  have ht_mono : StrictMonoOn (fun u ↦ tBellman p q u s₂) (Set.Icc b s₁) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc b s₁)
      (f' := fun u ↦ tBellman p q u s₂ * gammaCoeff p q u s₂ / deltaCoeff p q u s₂) ?_ ?_ ?_
    · refine (continuousOn_tBellman_s1 p q s₂).mono fun u hu ↦ ?_
      exact (inImplicitDomain_iff p q u s₂).mpr
        ⟨hq, hqp, hs₂0, hs₂1, hb0.trans_le hu.1, hu.2.trans_lt hs₁_min⟩
    · intro u hu
      rw [interior_Icc] at hu
      have hu_dom : InImplicitDomain p q u s₂ :=
        (inImplicitDomain_iff p q u s₂).mpr
          ⟨hq, hqp, hs₂0, hs₂1, hb0.trans hu.1, hu.2.le.trans_lt hs₁_min⟩
      exact (hasDerivAt_tBellman_s1 hu_dom).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu_dom : InImplicitDomain p q u s₂ :=
        (inImplicitDomain_iff p q u s₂).mpr
          ⟨hq, hqp, hs₂0, hs₂1, hb0.trans hu.1, hu.2.le.trans_lt hs₁_min⟩
      have ht_pos : 0 < tBellman p q u s₂ := lt_trans zero_lt_one (one_lt_tBellman hu_dom)
      have hγ_pos : 0 < gammaCoeff p q u s₂ := hgt_on u ⟨hu.1, hu.2.le⟩
      have hδ_pos : 0 < deltaCoeff p q u s₂ := deltaCoeff_pos hu_dom
      exact div_pos (mul_pos ht_pos hγ_pos) hδ_pos
  have ht_lt : tBellman p q b s₂ < tBellman p q s₁ s₂ :=
    ht_mono ⟨le_rfl, hb_lt_s₁.le⟩ ⟨hb_lt_s₁.le, le_rfl⟩ hb_lt_s₁
  have htb1 : 1 < tBellman p q b s₂ := one_lt_tBellman hb_dom
  have hτ_step1 :
      bellmanTauVal p q b s₂ (tBellman p q b s₂) <
        bellmanTauVal p q s₁ s₂ (tBellman p q b s₂) :=
    bellmanTauVal_strictMonoOn_s1 hq hqp hs₂_ioo htb1 hb_dom.inHalfDomain h.inHalfDomain hb_lt_s₁
  have hτ_step2 :
      bellmanTauVal p q s₁ s₂ (tBellman p q b s₂) <
        bellmanTauVal p q s₁ s₂ (tBellman p q s₁ s₂) :=
    strictMonoOn_bellmanTauVal_t h.inHalfDomain htb1.le (one_lt_tBellman h).le ht_lt
  have hτ_lt : bellmanTau p q b s₂ < bellmanTau p q s₁ s₂ := by
    rw [bellmanTau_def, bellmanTau_def]
    exact hτ_step1.trans hτ_step2
  have hτb_ioo : bellmanTau p q b s₂ ∈ Set.Ioo 0 1 := by
    have hm := bellmanTau_mem_Ioo hb_dom
    exact ⟨(melasH_endpoint_mem_Ioo hq hqp).1.trans hm.1, hm.2⟩
  have hτs_ioo : bellmanTau p q s₁ s₂ ∈ Set.Ioo 0 1 := by
    have hm := bellmanTau_mem_Ioo h
    exact ⟨(melasH_endpoint_mem_Ioo hq hqp).1.trans hm.1, hm.2⟩
  have hω_lt : melasOmega q (bellmanTau p q s₁ s₂) < melasOmega q (bellmanTau p q b s₂) :=
    strictAntiOn_melasOmega hq (Set.Ioo_subset_Icc_self hτb_ioo)
      (Set.Ioo_subset_Icc_self hτs_ioo) hτ_lt
  have hωs1 : 1 < melasOmega q (bellmanTau p q s₁ s₂) := one_lt_melasOmega hq hτs_ioo
  have hωb1 : 1 < melasOmega q (bellmanTau p q b s₂) := one_lt_melasOmega hq hτb_ioo
  have hfrac_lt :
      (p - q) / (melasOmega q (bellmanTau p q b s₂) - 1) <
        (p - q) / (melasOmega q (bellmanTau p q s₁ s₂) - 1) :=
    div_lt_div_of_pos_left (sub_pos.mpr hqp) (sub_pos.mpr hωs1) (by linarith)
  have hq0 : 0 < q := by linarith
  have hc_q : 0 < (tBellman p q b s₂) ^ q / s₂ - 1 := by
    have h1 : 1 < (tBellman p q b s₂) ^ q := Real.one_lt_rpow htb1 hq0
    rw [sub_pos, one_lt_div hs₂0]
    exact hs₂1.trans h1
  have hpow_lt : (tBellman p q b s₂) ^ q < (tBellman p q s₁ s₂) ^ q :=
    Real.rpow_lt_rpow (lt_trans zero_lt_one htb1).le ht_lt hq0
  have hts_lt : (tBellman p q b s₂) ^ q / s₂ - 1 < (tBellman p q s₁ s₂) ^ q / s₂ - 1 := by
    linarith [div_lt_div_of_pos_right hpow_lt hs₂0]
  have hp1q : 0 < (p - 1) * q := by nlinarith
  have hc1_pos :
      0 < (p - 1) * q + (p - q) / (melasOmega q (bellmanTau p q b s₂) - 1) := by
    have : 0 < (p - q) / (melasOmega q (bellmanTau p q b s₂) - 1) :=
      div_pos (sub_pos.mpr hqp) (sub_pos.mpr hωb1)
    linarith
  have hc_lt :
      (p - 1) * q + (p - q) / (melasOmega q (bellmanTau p q b s₂) - 1) <
        (p - 1) * q + (p - q) / (melasOmega q (bellmanTau p q s₁ s₂) - 1) := by linarith
  have hmul_lt := mul_lt_mul'' hc_lt hts_lt hc1_pos.le hc_q.le
  have hfac_pos : 0 < 1 / (p * (q - 1)) :=
    one_div_pos.mpr (mul_pos (by linarith) (sub_pos.mpr hq))
  have hterm_lt :
      (1 / (p * (q - 1))) *
          ((p - 1) * q + (p - q) / (melasOmega q (bellmanTau p q b s₂) - 1)) *
          ((tBellman p q b s₂) ^ q / s₂ - 1) <
        (1 / (p * (q - 1))) *
          ((p - 1) * q + (p - q) / (melasOmega q (bellmanTau p q s₁ s₂) - 1)) *
          ((tBellman p q s₁ s₂) ^ q / s₂ - 1) := by
    rw [mul_assoc (1 / (p * (q - 1))), mul_assoc (1 / (p * (q - 1)))]
    exact mul_lt_mul_of_pos_left hmul_lt hfac_pos
  have hγ_lt : gammaCoeff p q s₁ s₂ < gammaCoeff p q b s₂ := by
    rw [gammaCoeff_eq_add h, gammaCoeff_eq_add hb_dom]
    linarith
  linarith

/-- Antitone monotonicity of $s_1 \mapsto t(s_1, s_2)$ on `{s₁ | InImplicitDomain p q s₁ s₂}`. -/
theorem tBellman_antitoneOn (p q s₂ : ℝ) :
    AntitoneOn (fun s₁ ↦ tBellman p q s₁ s₂) {s₁ | InImplicitDomain p q s₁ s₂} := by
  by_cases hpar : 1 < q ∧ q < p ∧ 0 < s₂ ∧ s₂ < 1
  · rcases hpar with ⟨hq, hqp, hs₂0, hs₂1⟩
    let M : ℝ := min (s₂ ^ ((p - 1) / (q - 1))) (bellmanS1Zero p q s₂)
    have hset : {s₁ | InImplicitDomain p q s₁ s₂} = Set.Ioo 0 M := by
      ext s₁
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo, inImplicitDomain_iff]
      exact ⟨fun ⟨_, _, _, _, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hq, hqp, hs₂0, hs₂1, h1, h2⟩⟩
    rw [hset]
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 M)
      (f' := fun u ↦ tBellman p q u s₂ * gammaCoeff p q u s₂ / deltaCoeff p q u s₂) ?_ ?_ ?_
    · rw [← hset]
      exact continuousOn_tBellman_s1 p q s₂
    · intro u hu
      rw [interior_Ioo] at hu
      have hu_dom : InImplicitDomain p q u s₂ :=
        (inImplicitDomain_iff p q u s₂).mpr ⟨hq, hqp, hs₂0, hs₂1, hu.1, hu.2⟩
      exact (hasDerivAt_tBellman_s1 hu_dom).hasDerivWithinAt
    · intro u hu
      rw [interior_Ioo] at hu
      have hu_dom : InImplicitDomain p q u s₂ :=
        (inImplicitDomain_iff p q u s₂).mpr ⟨hq, hqp, hs₂0, hs₂1, hu.1, hu.2⟩
      have ht_pos : 0 < tBellman p q u s₂ := lt_trans zero_lt_one (one_lt_tBellman hu_dom)
      have hγ_nonpos : gammaCoeff p q u s₂ ≤ 0 := gammaCoeff_nonpos hu_dom
      have hδ_pos : 0 < deltaCoeff p q u s₂ := deltaCoeff_pos hu_dom
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht_pos.le hγ_nonpos)
        hδ_pos.le
  · intro s₁ hs₁
    exfalso
    obtain ⟨hq, hqp, hs₂0, hs₂1, _⟩ := (inImplicitDomain_iff p q s₁ s₂).mp hs₁
    exact hpar ⟨hq, hqp, hs₂0, hs₂1⟩

/-- Strict antitone monotonicity of $s_1 \mapsto t(s_1, s_2)$ on `InImplicitDomain`
(`main.tex` lines 418–429). -/
theorem tBellman_strictAntiOn (p q s₂ : ℝ) :
    StrictAntiOn (fun s₁ ↦ tBellman p q s₁ s₂) {s₁ | InImplicitDomain p q s₁ s₂} := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hanti := tBellman_antitoneOn p q s₂ hu₁ hu₂ hlt.le
  refine lt_of_le_of_ne hanti ?_
  intro heq
  obtain ⟨hq, hqp, hs₂0, hs₂1, hu₁0, _⟩ := (inImplicitDomain_iff p q u₁ s₂).mp hu₁
  obtain ⟨_, _, _, _, _, hu₂_min⟩ := (inImplicitDomain_iff p q u₂ s₂).mp hu₂
  have hs₂_ioo : s₂ ∈ Set.Ioo 0 1 := ⟨hs₂0, hs₂1⟩
  let c : ℝ := tBellman p q u₁ s₂
  have hc1 : 1 < c := one_lt_tBellman hu₁
  have hconst : ∀ u ∈ Set.Icc u₁ u₂, tBellman p q u s₂ = c := by
    intro u hu
    have hu_dom : InImplicitDomain p q u s₂ :=
      (inImplicitDomain_iff p q u s₂).mpr
        ⟨hq, hqp, hs₂0, hs₂1, hu₁0.trans_le hu.1, hu.2.trans_lt hu₂_min⟩
    have hle1 : tBellman p q u s₂ ≤ c := tBellman_antitoneOn p q s₂ hu₁ hu_dom hu.1
    have hle2 : tBellman p q u₂ s₂ ≤ tBellman p q u s₂ := tBellman_antitoneOn p q s₂ hu_dom hu₂ hu.2
    linarith [heq]
  have hγ_zero : ∀ u ∈ Set.Ioo u₁ u₂, gammaCoeff p q u s₂ = 0 := by
    intro u hu
    have hu_dom : InImplicitDomain p q u s₂ :=
      (inImplicitDomain_iff p q u s₂).mpr
        ⟨hq, hqp, hs₂0, hs₂1, hu₁0.trans hu.1, hu.2.trans hu₂_min⟩
    have hev : ∀ᶠ v in nhds u, tBellman p q v s₂ = c := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun v hv ↦ ?_
      exact hconst v (Set.Ioo_subset_Icc_self hv)
    have hderiv0 : HasDerivAt (fun v ↦ tBellman p q v s₂) 0 u :=
      (hasDerivAt_const u c).congr_of_eventuallyEq hev
    have hderiv1 : HasDerivAt (fun v ↦ tBellman p q v s₂)
        (tBellman p q u s₂ * gammaCoeff p q u s₂ / deltaCoeff p q u s₂) u :=
      hasDerivAt_tBellman_s1 hu_dom
    have hdeq := hderiv1.unique hderiv0
    have ht_ne : tBellman p q u s₂ ≠ 0 := (lt_trans zero_lt_one (one_lt_tBellman hu_dom)).ne'
    have hδ_ne : deltaCoeff p q u s₂ ≠ 0 := (deltaCoeff_pos hu_dom).ne'
    rw [div_eq_zero_iff, mul_eq_zero] at hdeq
    rcases hdeq with (h0 | h0) | h0
    · exact absurd h0 ht_ne
    · exact h0
    · exact absurd h0 hδ_ne
  let v₁ : ℝ := (2 * u₁ + u₂) / 3
  let v₂ : ℝ := (u₁ + 2 * u₂) / 3
  have hv₁_ioo : v₁ ∈ Set.Ioo u₁ u₂ := ⟨by dsimp [v₁]; linarith, by dsimp [v₁]; linarith⟩
  have hv₂_ioo : v₂ ∈ Set.Ioo u₁ u₂ := ⟨by dsimp [v₂]; linarith, by dsimp [v₂]; linarith⟩
  have hv₁₂ : v₁ < v₂ := by dsimp [v₁, v₂]; linarith
  have hv₁_dom : InImplicitDomain p q v₁ s₂ :=
    (inImplicitDomain_iff p q v₁ s₂).mpr
      ⟨hq, hqp, hs₂0, hs₂1, hu₁0.trans hv₁_ioo.1, hv₁_ioo.2.trans hu₂_min⟩
  have hv₂_dom : InImplicitDomain p q v₂ s₂ :=
    (inImplicitDomain_iff p q v₂ s₂).mpr
      ⟨hq, hqp, hs₂0, hs₂1, hu₁0.trans hv₂_ioo.1, hv₂_ioo.2.trans hu₂_min⟩
  have htv₁ : tBellman p q v₁ s₂ = c := hconst v₁ (Set.Ioo_subset_Icc_self hv₁_ioo)
  have htv₂ : tBellman p q v₂ s₂ = c := hconst v₂ (Set.Ioo_subset_Icc_self hv₂_ioo)
  have hτ_lt : bellmanTau p q v₁ s₂ < bellmanTau p q v₂ s₂ := by
    rw [bellmanTau_def, bellmanTau_def, htv₁, htv₂]
    exact bellmanTauVal_strictMonoOn_s1 hq hqp hs₂_ioo hc1 hv₁_dom.inHalfDomain
      hv₂_dom.inHalfDomain hv₁₂
  have hτ₁_ioo : bellmanTau p q v₁ s₂ ∈ Set.Ioo 0 1 := by
    have hm := bellmanTau_mem_Ioo hv₁_dom
    exact ⟨(melasH_endpoint_mem_Ioo hq hqp).1.trans hm.1, hm.2⟩
  have hτ₂_ioo : bellmanTau p q v₂ s₂ ∈ Set.Ioo 0 1 := by
    have hm := bellmanTau_mem_Ioo hv₂_dom
    exact ⟨(melasH_endpoint_mem_Ioo hq hqp).1.trans hm.1, hm.2⟩
  have hω_lt : melasOmega q (bellmanTau p q v₂ s₂) < melasOmega q (bellmanTau p q v₁ s₂) :=
    strictAntiOn_melasOmega hq (Set.Ioo_subset_Icc_self hτ₁_ioo)
      (Set.Ioo_subset_Icc_self hτ₂_ioo) hτ_lt
  have hω₂1 : 1 < melasOmega q (bellmanTau p q v₂ s₂) := one_lt_melasOmega hq hτ₂_ioo
  have hfrac_lt :
      (p - q) / (melasOmega q (bellmanTau p q v₁ s₂) - 1) <
        (p - q) / (melasOmega q (bellmanTau p q v₂ s₂) - 1) :=
    div_lt_div_of_pos_left (sub_pos.mpr hqp) (sub_pos.mpr hω₂1) (by linarith)
  have hq0 : 0 < q := by linarith
  have hc_q : 0 < c ^ q / s₂ - 1 := by
    rw [sub_pos, one_lt_div hs₂0]
    exact hs₂1.trans (Real.one_lt_rpow hc1 hq0)
  have hfac_pos : 0 < 1 / (p * (q - 1)) :=
    one_div_pos.mpr (mul_pos (by linarith) (sub_pos.mpr hq))
  have hγ₁ : gammaCoeff p q v₁ s₂ = 0 := hγ_zero v₁ hv₁_ioo
  have hγ₂ : gammaCoeff p q v₂ s₂ = 0 := hγ_zero v₂ hv₂_ioo
  rw [gammaCoeff_eq_add hv₁_dom, htv₁] at hγ₁
  rw [gammaCoeff_eq_add hv₂_dom, htv₂] at hγ₂
  have hlt_sub :
      (1 / (p * (q - 1))) *
          ((p - 1) * q + (p - q) / (melasOmega q (bellmanTau p q v₁ s₂) - 1)) *
          (c ^ q / s₂ - 1) <
        (1 / (p * (q - 1))) *
          ((p - 1) * q + (p - q) / (melasOmega q (bellmanTau p q v₂ s₂) - 1)) *
          (c ^ q / s₂ - 1) := by
    refine mul_lt_mul_of_pos_right ?_ hc_q
    exact mul_lt_mul_of_pos_left (by linarith) hfac_pos
  linarith

/-- Non-vacuity witness for `InImplicitDomain` and `tBellman_strictAntiOn` on the concrete
parameters `p = 5`, `q = 2`, `s₂ = 24 / 25`. -/
theorem tBellman_strictAntiOn_witness :
    ∃ u₁ u₂ : ℝ, u₁ < u₂ ∧ InImplicitDomain 5 2 u₁ (24 / 25) ∧
      InImplicitDomain 5 2 u₂ (24 / 25) ∧
      tBellman 5 2 u₂ (24 / 25) < tBellman 5 2 u₁ (24 / 25) := by
  obtain ⟨_, _, _, _, _, _, δ, hδ, hδ_ball⟩ := line387_counterexample
  have hu₁ : InImplicitDomain 5 2 (δ / 3) (24 / 25) :=
    (hδ_ball (δ / 3) ⟨by linarith, by linarith⟩).1
  have hu₂ : InImplicitDomain 5 2 (δ / 2) (24 / 25) :=
    (hδ_ball (δ / 2) ⟨by linarith, by linarith⟩).1
  exact ⟨δ / 3, δ / 2, by linarith, hu₁, hu₂,
    tBellman_strictAntiOn 5 2 (24 / 25) hu₁ hu₂ (by linarith)⟩

end Papers.arxiv_2501_14235

end
