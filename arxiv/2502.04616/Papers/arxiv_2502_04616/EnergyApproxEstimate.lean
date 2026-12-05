module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, Rihui Lan,
   Shusen Xie, "Energy dissipation law and maximum bound principle-preserving linear BDF2
   schemes with variable steps for the Allen-Cahn equation", arXiv:2502.04616,
   https://arxiv.org/abs/2502.04616, DOI: https://doi.org/10.1007/s10915-025-03077-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04616.ErrPhiEstimate

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy Approximation, Global Well-Posedness, and Joint Non-Vacuity

This module formalizes Theorem `thm:Err_Energy` (\eqref{thmErrE:0}--\eqref{thmErrE:1},
Section 4 and Appendix \ref{App:A}), global trajectory well-posedness for BDF2-sESAV-I, and
a joint non-degenerate graded-step domain witness for `arXiv:2502.04616`.

## Main declarations

- `thm_Err_Energy`: first-order in time, second-order in space approximation of the original
  free energy $E_h[\phi^n]$ by the discrete modified energy $\mathcal{E}_h[\phi^n, R^n]$ and
  nearly monotone energy dissipation of $E_h[\phi^n]$.
- `existsUnique_bdf2sESAV1Solution`: unique global existence of a BDF2-sESAV-I trajectory on
  $0 \le n \le N$ from any initial grid function $\phi_0$.
- `joint_nonvacuity_bdf2_sESAV1`: non-degenerate variable-step witness satisfying all standing
  hypotheses of `bdf2_sESAV1_mbp`, `bdf2_sESAV1_energy_dissipation`, `thm_ErrR`, `thm_ErrPhi`,
  and `thm_Err_Energy`.

## Source correspondence

- `Linear_BDF2_sESAV.AllenCahn.tex:739-754, 1213-1244`.
-/

public section

namespace Papers.arxiv_2502_04616

open scoped BigOperators Matrix

private theorem sq_add_two_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma bdf2sESAV1_of_linear {P : TemporalPartition} {ε h κ : ℝ} {F f V : ℝ → ℝ}
    {M : ℕ} [NeZero M] {n : ℕ} (hn : 1 ≤ n) (ϕ ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ)
    (heq : bdf2sESAV1Op P ε h κ M n *ᵥ ϕ n =
      P.bdf2Kernel n 0 • ϕ (n - 1) -
        (∑ k ∈ Finset.Icc 1 (n - 1), P.bdf2Kernel n (n - k) • nablaTau ϕ k) +
        V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n + κ • ϕHat n)) :
    bdf2Diff P ϕ n =
      ε ^ 2 • (discreteLaplacian2D M h *ᵥ ϕ n) +
        V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n) -
        κ • (ϕ n - V (gDiscrete h F (ϕHat n) (R (n - 1))) • ϕHat n) := by
  have hsplit : bdf2Diff P ϕ n =
      P.bdf2Kernel n 0 • ϕ n - P.bdf2Kernel n 0 • ϕ (n - 1) +
        ∑ k ∈ Finset.Icc 1 (n - 1), P.bdf2Kernel n (n - k) • nablaTau ϕ k := by
    rw [bdf2Diff_def]
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega), Nat.sub_self, nablaTau_apply, smul_sub,
      add_comm]
  rw [bdf2sESAV1Op_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec] at heq
  rw [hsplit]
  ext p
  have hp := congrFun heq p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply] at hp ⊢
  linarith

private lemma potential_grid_diff_linfty_le {M : ℕ} [NeZero M] {L h β Kbar : ℝ}
    (hL : L = (M : ℝ) * h) (hKbar : 0 ≤ Kbar)
    {F f : ℝ → ℝ} (hF_deriv : ∀ z ∈ Set.Icc (-β) β, HasDerivAt F (-f z) z)
    (hf_bound : ∀ z ∈ Set.Icc (-β) β, |f z| ≤ Kbar)
    {u v : GridFunc M} (hu : linftyNorm u ≤ β) (hv : linftyNorm v ≤ β) :
    |discretePotentialEnergy h F u - discretePotentialEnergy h F v| ≤
      L ^ 2 * Kbar * linftyNorm (u - v) := by
  have hF_cont : ContinuousOn F (Set.Icc (-β) β) := fun z hz ↦
    (hF_deriv z hz).continuousAt.continuousWithinAt
  have hmvt : ∀ a b, a ∈ Set.Icc (-β) β → b ∈ Set.Icc (-β) β → a ≤ b →
      |F b - F a| ≤ Kbar * |b - a| := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope F (fun z ↦ -f z) hlt
        (hF_cont.mono (Set.Icc_subset_Icc ha.1 hb.2))
        (fun z hz ↦ hF_deriv z ⟨ha.1.trans hz.1.le, hz.2.le.trans hb.2⟩)
      have hfc : |-f c| ≤ Kbar := by
        rw [abs_neg]
        exact hf_bound c ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩
      rw [hsl, abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at hfc
      rwa [abs_of_pos (sub_pos.mpr hlt)]
  have hpt : ∀ p : ZMod M × ZMod M, |F (u p) - F (v p)| ≤ Kbar * linftyNorm (u - v) := fun p ↦ by
    have hpu := abs_le.mp ((abs_apply_le_linftyNorm u p).trans hu)
    have hpv := abs_le.mp ((abs_apply_le_linftyNorm v p).trans hv)
    have h1 : |F (u p) - F (v p)| ≤ Kbar * |u p - v p| := by
      rcases le_total (v p) (u p) with hle | hle
      · exact hmvt _ _ hpv hpu hle
      · rw [abs_sub_comm (F (u p)), abs_sub_comm (u p) (v p)]
        exact hmvt _ _ hpu hpv hle
    exact h1.trans (mul_le_mul_of_nonneg_left (abs_apply_le_linftyNorm (u - v) p) hKbar)
  rw [discretePotentialEnergy_apply, discretePotentialEnergy_apply, ← mul_sub, abs_mul,
    abs_of_nonneg (sq_nonneg h), ← Finset.sum_sub_distrib]
  calc h ^ 2 * |∑ p : ZMod M × ZMod M, (F (u p) - F (v p))|
      ≤ h ^ 2 * ∑ p : ZMod M × ZMod M, |F (u p) - F (v p)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg h)
    _ ≤ h ^ 2 * ∑ _p : ZMod M × ZMod M, Kbar * linftyNorm (u - v) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hpt p) (sq_nonneg h)
    _ = L ^ 2 * Kbar * linftyNorm (u - v) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        rw [hL]; push_cast; ring

/-- **Theorem `thm:Err_Energy` (\eqref{thmErrE:0}--\eqref{thmErrE:1}, Section 4 & App. A)**:
Under the conditions of Theorem `thm:ErrR`, the discrete original energy $E_h[\phi^n]$ stays
within $\mathcal{O}(\tau + h^2)$ of the discrete modified energy $\mathcal{E}_h[\phi^n, R^n]$
with a uniform constant $C > 0$ independent of $(P, M, N, h, \phi, \hat{\phi}, R)$, and satisfies
the near-monotone energy dissipation estimates $E_h[\phi^n] \le E_h[\phi^{n-1}] + C(\tau + h^2)$
and $E_h[\phi^n] \le E_h[\phi^0] + C(\tau + h^2)$ for all $1 \le n \le N$. -/
theorem thm_Err_Energy {L T δ η ε κ β Kbar : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 4.864)
    (hη0 : 0 < η) (hη1 : η < 1)
    {F f f' V : ℝ → ℝ}
    (D : ContinuousAllenCahnData L T ε F f f' β Kbar)
    (hMBP : HasSignMBP f β) (hbound : ∀ x ∈ Set.Ioo (-β) β, |f' x| ≤ κ)
    (hκ : 0 < κ) (hV1 : AuxCutoffA1 V) (hV2 : AuxCutoffA2 V) :
    ∃ C > 0, ∀ (P : TemporalPartition) {M N : ℕ} [NeZero M] {h : ℝ},
      0 < h → L = (M : ℝ) * h → P.time N ≤ T →
      (∀ k, 2 ≤ k → k ≤ N + 1 → P.ratio k ≤ 4.864 - δ) →
      (∀ k, 2 ≤ k → k ≤ N → NumericalAnalysis.vBDF2RatioFactor (P.ratio k) ≤ η) →
      (∀ n, 1 ≤ n → n ≤ N → P.τ n ≤
        (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n))) *
          ((1 - η) / (κ + 4 * ε ^ 2 / h ^ 2))) →
      P.τ 1 ^ 3 ≤ P.maxTau N ^ 4 →
      (∀ n, 1 ≤ n → n ≤ N → P.τ n ≤ thm_ErrR_threshold L β κ Kbar D.M_t1 δ) →
      ∀ {ϕ ϕHat : ℕ → GridFunc M} {R : ℕ → ℝ},
      IsBDF2sESAV1Solution P ε h κ F f V N ϕ ϕHat R →
      ϕ 0 = gridSample h D.ϕ 0 →
      (∀ n, n ≤ N →
        |discreteOrigEnergy M ε h F (ϕ n) -
          discreteModEnergy P (4.864 - δ) ε h ϕ R n| ≤ C * (P.maxTau N + h ^ 2)) ∧
      (∀ n, 1 ≤ n → n ≤ N →
        discreteOrigEnergy M ε h F (ϕ n) ≤
          discreteOrigEnergy M ε h F (ϕ (n - 1)) + C * (P.maxTau N + h ^ 2) ∧
        discreteOrigEnergy M ε h F (ϕ n) ≤
          discreteOrigEnergy M ε h F (ϕ 0) + C * (P.maxTau N + h ^ 2)) := by
  have hL_pos := D.hL
  have hT_nn := D.hT
  have hε_pos := D.hε
  have hKbar_nn := D.hKbar
  have hrmax_nn : 0 ≤ 4.864 - δ := by linarith only [hδ1]
  obtain ⟨C₁, hC₁_pos, _, _, hErrR⟩ := thm_ErrR hδ0 hδ1 hη0 hη1 D hMBP hbound hκ hV1 hV2
  obtain ⟨C_phi, hC_phi_pos, hErrPhi⟩ := thm_ErrPhi hδ0 hδ1 hη0 hη1 D hMBP hbound hκ hV1 hV2
  let C₀ : ℝ := L ^ 2 * Kbar * C_phi + L ^ 2 * D.M_F2 / 6 + Real.sqrt C₁ +
    Real.sqrt (4.864 - δ) * (L * D.M_t1) ^ 2 + 2 * C₁ * (1 + L ^ 2)
  have hC₀_nn : 0 ≤ C₀ := by
    have := D.M_F2_nonneg; have := D.M_t1_nonneg
    dsimp [C₀]; positivity
  let C : ℝ := 2 * C₀ + 1
  have hC_pos : 0 < C := by dsimp [C]; linarith only [hC₀_nn]
  refine ⟨C, hC_pos, ?_⟩
  intro P M N _ h hh hLM hTN hr_ed hη_lb hτ_mbp hτ_1 hτ_hat ϕ ϕHat R hsol hinit
  rcases Nat.eq_or_lt_of_le (Nat.zero_le N) with rfl | h1N
  · refine ⟨fun n hn ↦ ?_, fun n hn1 hn0 ↦ by omega⟩
    obtain rfl : n = 0 := by omega
    have hR0 := (isBDF2sESAV1Solution_def P ε h κ F f V 0 ϕ ϕHat R).mp hsol |>.1
    rw [discreteModEnergy_zero_eq_orig P (4.864 - δ) ε h F ϕ hR0, sub_self, abs_zero]
    exact mul_nonneg hC_pos.le (add_nonneg (P.maxTau_nonneg 0) (sq_nonneg h))
  let tau : ℝ := P.maxTau N
  have htau_pos : 0 < tau := P.maxTau_pos h1N
  have htau_le1 : tau ≤ 1 := (P.maxTau_le h1N hτ_hat).trans (thm_ErrR_threshold_le_one hκ.le)
  have htau2_le : tau ^ 2 ≤ tau := by nlinarith only [htau_pos.le, htau_le1]
  have hh_le_L : h ≤ L := calc
    h ≤ (M : ℝ) * h := le_mul_of_one_le_left hh.le (by exact_mod_cast NeZero.pos M)
    _ = L := hLM.symm
  have hh4_le : h ^ 4 ≤ L ^ 2 * h ^ 2 := by
    have h2 : h ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hh.le hh_le_L 2
    exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg h)).trans_eq' (by ring)
  have hinit_mbp : linftyNorm (ϕ 0) ≤ β := by
    rw [hinit, ← P.time_zero]
    exact D.gridSample_mbp h (time_mem_Icc_T P (Nat.zero_le N) hTN)
  have hmbp := bdf2_sESAV1_mbp P hη0 hη1 hMBP D.f_cont
    (fun x hx ↦ D.f_deriv x (Set.Ioo_subset_Icc_self hx)) hκ hbound hV2 hε_pos hh hη_lb
    hτ_mbp hsol hinit_mbp
  have hphi_mbp : ∀ k, k ≤ N → linftyNorm (ϕ k) ≤ β := fun k hk ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact hinit_mbp
    · exact (hmbp k hk1 hk).1
  have hErrR_P := hErrR P h1N hh hLM hTN hr_ed hη_lb hτ_mbp hτ_1 hτ_hat hsol hinit
  have hErrPhi_P := hErrPhi P hh hLM hTN hr_ed hη_lb hτ_mbp hτ_1 hτ_hat hsol hinit
  have hdiff_le : ∀ n, n ≤ N →
      |discreteOrigEnergy M ε h F (ϕ n) -
        discreteModEnergy P (4.864 - δ) ε h ϕ R n| ≤ C₀ * (tau + h ^ 2) := by
    intro n hnN
    rcases Nat.eq_or_lt_of_le (Nat.zero_le n) with rfl | hn1
    · have hR0 := (isBDF2sESAV1Solution_def P ε h κ F f V N ϕ ϕHat R).mp hsol |>.1
      rw [discreteModEnergy_zero_eq_orig P (4.864 - δ) ε h F ϕ hR0, sub_self, abs_zero]
      exact mul_nonneg hC₀_nn (by positivity)
    have hτn := P.τ_pos n hn1
    let e := ePhi P h D.ϕ ϕ
    let phiExN := gridSample (M := M) h D.ϕ (P.time n)
    have hE_diff :
        discreteOrigEnergy M ε h F (ϕ n) - discreteModEnergy P (4.864 - δ) ε h ϕ R n =
          (discretePotentialEnergy h F (ϕ n) - R n) -
            bdf2GridEnergyAux P (4.864 - δ) h (nablaTau ϕ) n := by
      rw [discreteOrigEnergy_def, discreteModEnergy_pos P (4.864 - δ) ε h ϕ R hn1]
      ring
    have hpot_split :
        discretePotentialEnergy h F (ϕ n) - R n =
          (discretePotentialEnergy h F (ϕ n) - discretePotentialEnergy h F phiExN) +
            (discretePotentialEnergy h F phiExN - D.RExact (P.time n)) +
            (D.RExact (P.time n) - R n) := by ring
    have hpot_1 :
        |discretePotentialEnergy h F (ϕ n) - discretePotentialEnergy h F phiExN| ≤
          L ^ 2 * Kbar * C_phi * (tau + h ^ 2) := by
      have hp := potential_grid_diff_linfty_le hLM hKbar_nn D.F_deriv
        (fun z hz ↦ (D.f_bounds z hz).2.1) (hphi_mbp n hnN)
        (D.gridSample_mbp h (time_mem_Icc_T P hnN hTN))
      have he_eq : linftyNorm (ϕ n - phiExN) = linftyNorm (e n) := by
        rw [← linftyNorm_neg, neg_sub]
        dsimp [e, phiExN]
        rw [ePhi_def]
      have he_le : linftyNorm (e n) ≤ C_phi * (tau + h ^ 2) := by
        have h1 := hErrPhi_P n hnN
        have h2 : tau ^ 2 + h ^ 2 ≤ tau + h ^ 2 := by linarith only [htau2_le]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hC_phi_pos.le)
      rw [he_eq] at hp
      exact (hp.trans (mul_le_mul_of_nonneg_left he_le
        (mul_nonneg (sq_nonneg _) hKbar_nn))).trans_eq (by ring)
    have hpot_2 :
        |discretePotentialEnergy h F phiExN - D.RExact (P.time n)| ≤
          (L ^ 2 * D.M_F2 / 6) * (tau + h ^ 2) := by
      have hq := D.quad_potential_error_le hh hLM (time_mem_Icc_T P hnN hTN)
      have hh2 : h ^ 2 ≤ tau + h ^ 2 := by linarith only [htau_pos.le]
      exact hq.trans (mul_le_mul_of_nonneg_left hh2
        (div_nonneg (mul_nonneg (sq_nonneg _) D.M_F2_nonneg) (by norm_num)))
    have hpot_3 : |D.RExact (P.time n) - R n| ≤ Real.sqrt C₁ * (tau + h ^ 2) := by
      have hR_w := (hErrR_P n hn1 hnN).1
      have ha := bdf2GridEnergyAux_nonneg P hrmax_nn h (nablaTau e) hn1
      have hb : 0 ≤ (κ / 4) * discreteL2Norm h (e n) ^ 2 := by positivity
      have hc : 0 ≤ (ε ^ 2 / 2) *
          discreteVecInner h (discreteGrad2D M h (e n)) (discreteGrad2D M h (e n)) :=
        mul_nonneg (by positivity) (discreteVecInner_self_nonneg h _)
      have heR_sq : |eR P D.RExact R n| ^ 2 ≤ C₁ * (tau ^ 2 + h ^ 4) := by
        dsimp [e] at ha hb hc; dsimp [tau]; linarith only [hR_w, ha, hb, hc]
      have hsq_le : C₁ * (tau ^ 2 + h ^ 4) ≤ (Real.sqrt C₁ * (tau + h ^ 2)) ^ 2 := by
        have h_tauh : tau ^ 2 + h ^ 4 ≤ (tau + h ^ 2) ^ 2 := by
          have h2 : 0 ≤ 2 * tau * h ^ 2 := by positivity
          linarith only [h2, show (tau + h ^ 2) ^ 2 = tau ^ 2 + 2 * tau * h ^ 2 + h ^ 4 by ring]
        calc C₁ * (tau ^ 2 + h ^ 4) ≤ C₁ * (tau + h ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left h_tauh hC₁_pos.le
          _ = (Real.sqrt C₁ * (tau + h ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hC₁_pos.le]
      have hsq_rt := Real.sqrt_le_sqrt (heR_sq.trans hsq_le)
      rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (by positivity), eR_def] at hsq_rt
      exact hsq_rt
    have hG_bound :
        bdf2GridEnergyAux P (4.864 - δ) h (nablaTau ϕ) n ≤
          (Real.sqrt (4.864 - δ) * (L * D.M_t1) ^ 2 + 2 * C₁ * (1 + L ^ 2)) *
            (tau + h ^ 2) := by
      let nablaEx := nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n
      have hsplit : nablaTau ϕ n = nablaEx - nablaTau e n := by
        ext p; simp only [nablaEx, e, ePhi_def, nablaTau_apply, Pi.sub_apply]; ring
      have htri : discreteL2Norm h (nablaTau ϕ n) ≤
          discreteL2Norm h nablaEx + discreteL2Norm h (nablaTau e n) := by
        rw [hsplit]; exact discreteL2Norm_sub_le h _ _
      have hsq_tri : discreteL2Norm h (nablaTau ϕ n) ^ 2 ≤
          2 * discreteL2Norm h nablaEx ^ 2 + 2 * discreteL2Norm h (nablaTau e n) ^ 2 :=
        (pow_le_pow_left₀ (discreteL2Norm_nonneg _ _) htri 2).trans (sq_add_two_le _ _)
      let coeff : ℝ :=
        (P.ratio (n + 1) * Real.sqrt (4.864 - δ)) / (2 * (1 + P.ratio (n + 1))) / P.τ n
      have hr_nn : 0 ≤ P.ratio (n + 1) := P.ratio_nonneg (n + 1)
      have hcoeff_nn : 0 ≤ coeff := by dsimp [coeff]; positivity
      have hratio_le1 : P.ratio (n + 1) / (1 + P.ratio (n + 1)) ≤ 1 :=
        div_le_one_of_le₀ (by linarith only) (by linarith only [hr_nn])
      have hcoeff_le : coeff ≤ (Real.sqrt (4.864 - δ) / 2) / P.τ n := by
        have h1 : (P.ratio (n + 1) * Real.sqrt (4.864 - δ)) / (2 * (1 + P.ratio (n + 1))) =
            (P.ratio (n + 1) / (1 + P.ratio (n + 1))) * (Real.sqrt (4.864 - δ) / 2) := by
          have hpos : 1 + P.ratio (n + 1) ≠ 0 := by linarith only [hr_nn]
          field_simp [hpos]
        have h2 := mul_le_mul_of_nonneg_right hratio_le1
          (by positivity : 0 ≤ Real.sqrt (4.864 - δ) / 2)
        rw [one_mul, ← h1] at h2
        exact div_le_div_of_nonneg_right h2 hτn.le
      have hEx_sq : discreteL2Norm h nablaEx ^ 2 ≤ (L * D.M_t1 * P.τ n) ^ 2 :=
        pow_le_pow_left₀ (discreteL2Norm_nonneg _ _)
          (gridSample_nablaTau_l2_le D P hh hLM hTN hn1 hnN) 2
      have hterm1 :
          coeff * (2 * discreteL2Norm h nablaEx ^ 2) ≤
            Real.sqrt (4.864 - δ) * (L * D.M_t1) ^ 2 * (tau + h ^ 2) := by
        have hm1 : coeff * (2 * discreteL2Norm h nablaEx ^ 2) ≤
            ((Real.sqrt (4.864 - δ) / 2) / P.τ n) * (2 * (L * D.M_t1 * P.τ n) ^ 2) :=
          mul_le_mul hcoeff_le (mul_le_mul_of_nonneg_left hEx_sq (by norm_num))
            (by positivity) (by positivity)
        have heq : ((Real.sqrt (4.864 - δ) / 2) / P.τ n) * (2 * (L * D.M_t1 * P.τ n) ^ 2) =
            Real.sqrt (4.864 - δ) * (L * D.M_t1) ^ 2 * P.τ n := by
          field_simp [hτn.ne']
        have hτ_le : P.τ n ≤ tau + h ^ 2 := by
          have := P.le_maxTau hn1 hnN
          linarith only [this, sq_nonneg h]
        have hm2 := mul_le_mul_of_nonneg_left hτ_le
          (mul_nonneg (Real.sqrt_nonneg (4.864 - δ)) (sq_nonneg (L * D.M_t1)))
        exact hm1.trans (heq.trans_le hm2)
      have hterm2 :
          coeff * (2 * discreteL2Norm h (nablaTau e n) ^ 2) ≤
            2 * C₁ * (1 + L ^ 2) * (tau + h ^ 2) := by
        have hGe : coeff * (2 * discreteL2Norm h (nablaTau e n) ^ 2) =
            2 * bdf2GridEnergyAux P (4.864 - δ) h (nablaTau e) n := by
          rw [bdf2GridEnergyAux_eq]; dsimp [coeff]; ring
        have hR_w := (hErrR_P n hn1 hnN).1
        have hb : 0 ≤ (κ / 4) * discreteL2Norm h (e n) ^ 2 := by positivity
        have hc : 0 ≤ (ε ^ 2 / 2) *
            discreteVecInner h (discreteGrad2D M h (e n)) (discreteGrad2D M h (e n)) :=
          mul_nonneg (by positivity) (discreteVecInner_self_nonneg h _)
        have hd : 0 ≤ |eR P D.RExact R n| ^ 2 := sq_nonneg _
        have hG_e : bdf2GridEnergyAux P (4.864 - δ) h (nablaTau e) n ≤ C₁ * (tau ^ 2 + h ^ 4) := by
          dsimp [e] at hR_w ⊢; linarith only [hR_w, hb, hc, hd]
        have hth : tau ^ 2 + h ^ 4 ≤ (1 + L ^ 2) * (tau + h ^ 2) := by
          have hp1 : 0 ≤ L ^ 2 * tau := mul_nonneg (sq_nonneg _) htau_pos.le
          have hp2 : 0 ≤ h ^ 2 := sq_nonneg h
          linarith only [htau2_le, hh4_le, hp1, hp2,
            show (1 + L ^ 2) * (tau + h ^ 2) =
              tau + L ^ 2 * tau + h ^ 2 + L ^ 2 * h ^ 2 by ring]
        rw [hGe]
        have hm := mul_le_mul_of_nonneg_left (hG_e.trans (mul_le_mul_of_nonneg_left hth hC₁_pos.le))
          (by norm_num : (0 : ℝ) ≤ 2)
        exact hm.trans_eq (by ring)
      rw [bdf2GridEnergyAux_eq]
      have hm := mul_le_mul_of_nonneg_left hsq_tri hcoeff_nn
      rw [mul_add] at hm
      exact hm.trans (by linarith only [hterm1, hterm2])
    have hpot_abs :
        |discretePotentialEnergy h F (ϕ n) - R n| ≤
          (L ^ 2 * Kbar * C_phi + L ^ 2 * D.M_F2 / 6 + Real.sqrt C₁) * (tau + h ^ 2) := by
      have htri : |discretePotentialEnergy h F (ϕ n) - R n| ≤
          |discretePotentialEnergy h F (ϕ n) - discretePotentialEnergy h F phiExN| +
            |discretePotentialEnergy h F phiExN - D.RExact (P.time n)| +
            |D.RExact (P.time n) - R n| := by
        rw [hpot_split]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have heR_eq : |D.RExact (P.time n) - R n| ≤ Real.sqrt C₁ * (tau + h ^ 2) := hpot_3
      linarith only [htri, hpot_1, hpot_2, heR_eq]
    have hG_abs :
        |bdf2GridEnergyAux P (4.864 - δ) h (nablaTau ϕ) n| =
          bdf2GridEnergyAux P (4.864 - δ) h (nablaTau ϕ) n :=
      abs_of_nonneg (bdf2GridEnergyAux_nonneg P hrmax_nn h (nablaTau ϕ) hn1)
    rw [hE_diff]
    have htri := abs_sub (discretePotentialEnergy h F (ϕ n) - R n)
      (bdf2GridEnergyAux P (4.864 - δ) h (nablaTau ϕ) n)
    rw [hG_abs] at htri
    dsimp [C₀]
    linarith only [htri, hpot_abs, hG_bound]
  have hdiss := bdf2_sESAV1_energy_dissipation P hδ0 hδ1 hκ.le F f V hr_ed hsol
  have hmod_init := bdf2_sESAV1_modEnergy_le_init P hδ0 hδ1 hκ.le F f V hr_ed hsol
  refine ⟨fun n hnN ↦ ?_, fun n hn1 hnN ↦ ?_⟩
  · have h_pad : 0 ≤ (C₀ + 1) * (tau + h ^ 2) :=
      mul_nonneg (by linarith only [hC₀_nn]) (by positivity)
    exact (hdiff_le n hnN).trans (by dsimp [C]; linarith only [h_pad])
  · have h1 := (abs_le.mp (hdiff_le n hnN)).2
    have h2 := (abs_le.mp (hdiff_le (n - 1) (by omega))).1
    have hd := hdiss n hn1 hnN
    have hm := hmod_init n hnN
    have h_pad : 0 ≤ 1 * (tau + h ^ 2) := by positivity
    have h_pad2 : 0 ≤ (C₀ + 1) * (tau + h ^ 2) :=
      mul_nonneg (by linarith only [hC₀_nn]) (by positivity)
    constructor
    · dsimp [C]; linarith only [h1, h2, hd, h_pad]
    · dsimp [C]; linarith only [h1, hm, h_pad2]

/-- Unique global existence of a variable-step BDF2-sESAV-I solution trajectory on $0 \le n \le N$
from any initial grid function $\phi_0$. -/
theorem existsUnique_bdf2sESAV1Solution (P : TemporalPartition) (ε h : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (F f V : ℝ → ℝ) {M : ℕ} [NeZero M] (N : ℕ) (ϕ₀ : GridFunc M) :
    ∃ ϕ ϕHat : ℕ → GridFunc M, ∃ R : ℕ → ℝ,
      ϕ 0 = ϕ₀ ∧ IsBDF2sESAV1Solution P ε h κ F f V N ϕ ϕHat R ∧
      (∀ ϕ' ϕHat' : ℕ → GridFunc M, ∀ R' : ℕ → ℝ,
        ϕ' 0 = ϕ₀ → IsBDF2sESAV1Solution P ε h κ F f V N ϕ' ϕHat' R' →
        (∀ k, k ≤ N → ϕ' k = ϕ k) ∧ (∀ k, 1 ≤ k → k ≤ N → ϕHat' k = ϕHat k) ∧
          (∀ k, k ≤ N → R' k = R k)) := by
  induction N with
  | zero =>
    refine ⟨fun _ ↦ ϕ₀, fun _ ↦ 0, fun _ ↦ discretePotentialEnergy h F ϕ₀, rfl, ?_, ?_⟩
    · rw [isBDF2sESAV1Solution_def]
      exact ⟨rfl, fun n hn1 hn0 ↦ by omega⟩
    · intro ϕ' ϕHat' R' hϕ0' hsol'
      rw [isBDF2sESAV1Solution_def] at hsol'
      refine ⟨fun k hk ↦ ?_, fun k hk1 hk0 ↦ by omega, fun k hk ↦ ?_⟩
      · obtain rfl : k = 0 := by omega
        exact hϕ0'
      · obtain rfl : k = 0 := by omega
        rw [hsol'.1, hϕ0']
  | succ m ih =>
    obtain ⟨ϕm, ϕHatm, Rm, hϕ0m, hsolm, huniqm⟩ := ih
    obtain ⟨sol, hsol_prop, hsol_uniq⟩ :=
      existsUnique_bdf2sESAV1Step P ε h hκ F f V (n := m + 1) (by omega) ϕm (Rm m)
    let ϕ : ℕ → GridFunc M := Function.update ϕm (m + 1) sol.2.1
    let ϕHat : ℕ → GridFunc M := Function.update ϕHatm (m + 1) sol.1
    let R : ℕ → ℝ := Function.update Rm (m + 1) sol.2.2
    have hϕ_0 : ϕ 0 = ϕ₀ := by dsimp [ϕ]; rw [Function.update_of_ne (by omega), hϕ0m]
    have hR_0 : R 0 = discretePotentialEnergy h F (ϕ 0) := by
      dsimp [R, ϕ]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact (isBDF2sESAV1Solution_def P ε h κ F f V m ϕm ϕHatm Rm).mp hsolm |>.1
    have hϕ_eq : ∀ k, k ≤ m → ϕ k = ϕm k := fun k hk ↦ by
      dsimp [ϕ]; exact Function.update_of_ne (by omega) _ _
    have hR_eq : ∀ k, k ≤ m → R k = Rm k := fun k hk ↦ by
      dsimp [R]; exact Function.update_of_ne (by omega) _ _
    have hsol_succ : IsBDF2sESAV1Solution P ε h κ F f V (m + 1) ϕ ϕHat R := by
      rw [isBDF2sESAV1Solution_def]
      refine ⟨hR_0, fun n hn1 hnN ↦ ?_⟩
      rcases eq_or_lt_of_le hnN with rfl | hnm
      · obtain ⟨_, _, _, hstep_at⟩ := hsol_prop
        rw [isBDF2sESAV1AtStep_def] at hstep_at ⊢
        have hHat_self : ϕHat (m + 1) = sol.1 := by dsimp [ϕHat]; simp
        have hR_self : R (m + 1) = sol.2.2 := by dsimp [R]; simp
        have hR_prev : R m = Rm m := hR_eq m le_rfl
        have hR_up : Function.update (fun _ : ℕ ↦ Rm m) (m + 1) sol.2.2 (m + 1) = sol.2.2 := by simp
        have hR_up0 : Function.update (fun _ : ℕ ↦ Rm m) (m + 1) sol.2.2 m = Rm m := by
          rw [Function.update_of_ne (by omega)]
        have hbdf2_eq : bdf2Diff P ϕ (m + 1) =
            bdf2Diff P (Function.update ϕm (m + 1) sol.2.1) (m + 1) := rfl
        simpa only [ϕ, hHat_self, hR_self, hR_prev, hR_up, hR_up0, Nat.add_sub_cancel,
          ↓reduceIte] using hstep_at
      · have hn_le : n ≤ m := by omega
        have hprev_step :=
          (isBDF2sESAV1Solution_def P ε h κ F f V m ϕm ϕHatm Rm).mp hsolm |>.2 n hn1 hn_le
        rw [isBDF2sESAV1AtStep_def] at hprev_step ⊢
        have hbdf2_prev : bdf2Diff P ϕ n = bdf2Diff P ϕm n := by
          rw [bdf2Diff_def, bdf2Diff_def]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn := (Finset.mem_Icc.mp hk).2
          rw [nablaTau_apply, nablaTau_apply, hϕ_eq k (by omega), hϕ_eq (k - 1) (by omega)]
        have hHat_n : ϕHat n = ϕHatm n := by
          dsimp [ϕHat]; exact Function.update_of_ne (by omega) _ _
        rw [hϕ_eq n hn_le, hϕ_eq (n - 1) (by omega), hR_eq n hn_le, hR_eq (n - 1) (by omega),
          hHat_n, hbdf2_prev]
        exact hprev_step
    refine ⟨ϕ, ϕHat, R, hϕ_0, hsol_succ, ?_⟩
    intro ϕ' ϕHat' R' hϕ0' hsol'
    have hsolm' : IsBDF2sESAV1Solution P ε h κ F f V m ϕ' ϕHat' R' := by
      rw [isBDF2sESAV1Solution_def] at hsol' ⊢
      exact ⟨hsol'.1, fun n hn1 hnm ↦ hsol'.2 n hn1 (by omega)⟩
    obtain ⟨h1m, h2m, h3m⟩ := huniqm ϕ' ϕHat' R' hϕ0' hsolm'
    have hstep_at' :=
      (isBDF2sESAV1Solution_def P ε h κ F f V (m + 1) ϕ' ϕHat' R').mp hsol' |>.2 (m + 1)
        (by omega) le_rfl
    rw [isBDF2sESAV1AtStep_def, Nat.add_sub_cancel] at hstep_at'
    have hsum' :
        ∑ k ∈ Finset.Icc 1 m, P.bdf2Kernel (m + 1) (m + 1 - k) • nablaTau ϕ' k =
          ∑ k ∈ Finset.Icc 1 m, P.bdf2Kernel (m + 1) (m + 1 - k) • nablaTau ϕm k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm := (Finset.mem_Icc.mp hk).2
      rw [nablaTau_apply, nablaTau_apply, h1m k hkm, h1m (k - 1) (by omega)]
    have hlin' := bdf2sESAV1_linear_eq (P := P) (ε := ε) (h := h) (κ := κ) (F := F) (f := f)
      (V := V) (M := M) (n := m + 1) (by omega) hstep_at'.2.1
    rw [Nat.add_sub_cancel, h1m m le_rfl, h3m m le_rfl, hsum'] at hlin'
    have hpred' : IsBDF1PredictorStep M h ε κ f (P.τ (m + 1)) (ϕm m) (ϕHat' (m + 1)) := by
      rw [← h1m m le_rfl]; exact hstep_at'.1
    have hR_at' :
        (R' (m + 1) - Rm m) / P.τ (m + 1) =
          -discreteInner h
            (V (gDiscrete h F (ϕHat' (m + 1)) (Rm m)) • (f ∘ ϕHat' (m + 1)) -
              κ • (ϕ' (m + 1) - V (gDiscrete h F (ϕHat' (m + 1)) (Rm m)) • ϕHat' (m + 1)))
            ((1 / P.τ (m + 1)) • (ϕ' (m + 1) - ϕm m)) := by
      rw [← h1m m le_rfl, ← h3m m le_rfl]; exact hstep_at'.2.2
    have huniq_step : (ϕHat' (m + 1), ϕ' (m + 1), R' (m + 1)) = sol := by
      refine hsol_uniq (ϕHat' (m + 1), ϕ' (m + 1), R' (m + 1)) ⟨hpred', hlin', hR_at', ?_⟩
      rw [isBDF2sESAV1AtStep_def, Nat.add_sub_cancel]
      have hup_m : Function.update ϕm (m + 1) (ϕ' (m + 1)) m = ϕm m :=
        Function.update_of_ne (by omega) _ _
      have hup_R : Function.update (fun _ : ℕ ↦ Rm m) (m + 1) (R' (m + 1)) m = Rm m :=
        Function.update_of_ne (by omega) _ _
      have hup_sum :
          ∑ k ∈ Finset.Icc 1 m, P.bdf2Kernel (m + 1) (m + 1 - k) •
              nablaTau (Function.update ϕm (m + 1) (ϕ' (m + 1))) k =
            ∑ k ∈ Finset.Icc 1 m, P.bdf2Kernel (m + 1) (m + 1 - k) • nablaTau ϕm k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm := (Finset.mem_Icc.mp hk).2
        rw [nablaTau_apply, nablaTau_apply, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      refine ⟨by simpa only [Function.update_self, hup_m, ↓reduceIte] using hpred', ?_,
        by simpa only [Function.update_self, hup_m, hup_R, ↓reduceIte] using hR_at'⟩
      refine bdf2sESAV1_of_linear (by omega) (Function.update ϕm (m + 1) (ϕ' (m + 1)))
        (fun k ↦ if k = m + 1 then ϕHat' (m + 1) else 0)
        (Function.update (fun _ ↦ Rm m) (m + 1) (R' (m + 1))) ?_
      simpa only [Nat.add_sub_cancel, Function.update_self, hup_m, hup_R, hup_sum,
        ↓reduceIte] using hlin'
    have hEqHat : ϕHat' (m + 1) = sol.1 := congrArg Prod.fst huniq_step
    have hEqPhi : ϕ' (m + 1) = sol.2.1 := congrArg (fun p ↦ p.2.1) huniq_step
    have hEqR : R' (m + 1) = sol.2.2 := congrArg (fun p ↦ p.2.2) huniq_step
    refine ⟨fun k hk ↦ ?_, fun k hk1 hk ↦ ?_, fun k hk ↦ ?_⟩
    · rcases eq_or_lt_of_le hk with rfl | hkm
      · dsimp [ϕ]; simp [hEqPhi]
      · rw [h1m k (by omega), hϕ_eq k (by omega)]
    · rcases eq_or_lt_of_le hk with rfl | hkm
      · dsimp [ϕHat]; simp [hEqHat]
      · have hk_le : k ≤ m := by omega
        dsimp [ϕHat]; rw [Function.update_of_ne (by omega)]; exact h2m k hk1 hk_le
    · rcases eq_or_lt_of_le hk with rfl | hkm
      · dsimp [R]; simp [hEqR]
      · rw [h3m k (by omega), hR_eq k (by omega)]

/-- Joint non-vacuity witness on a non-degenerate graded variable-step partition ($N = 10$ steps,
$M = 2$, $\eta = \eta_*(2) = 8/9$, $F$ the double-well potential, $V$ the piecewise cubic Hermite
cutoff `auxCutoffV`, $\kappa = 2$, $\beta = 1$) simultaneously inhabiting the standing hypotheses
and conclusions of `bdf2_sESAV1_mbp`, `bdf2_sESAV1_energy_dissipation`, `thm_ErrR`, `thm_ErrPhi`,
and `thm_Err_Energy`. -/
theorem joint_nonvacuity_bdf2_sESAV1 :
    ∃ (P : TemporalPartition) (L T δ η ε h κ β Kbar : ℝ)
      (D : ContinuousAllenCahnData L T ε dwPotential dwReaction
        (fun x ↦ 1 - 3 * x ^ 2) β Kbar)
      (ϕ ϕHat : ℕ → GridFunc 2) (R : ℕ → ℝ),
      0 < h ∧ L = (2 : ℝ) * h ∧ P.time 10 ≤ T ∧
      0 < δ ∧ δ < 4.864 ∧ 0 < η ∧ η < 1 ∧ 0 < κ ∧
      HasSignMBP dwReaction β ∧ (∀ x ∈ Set.Ioo (-β) β, |1 - 3 * x ^ 2| ≤ κ) ∧
      AuxCutoffA1 auxCutoffV ∧ AuxCutoffA2 auxCutoffV ∧
      (∀ k, 2 ≤ k → k ≤ 11 → P.ratio k ≤ 4.864 - δ) ∧
      (∀ k, 2 ≤ k → k ≤ 10 → NumericalAnalysis.vBDF2RatioFactor (P.ratio k) ≤ η) ∧
      (∀ n, 1 ≤ n → n ≤ 10 → P.τ n ≤
        (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n))) *
          ((1 - η) / (κ + 4 * ε ^ 2 / h ^ 2))) ∧
      P.τ 1 ^ 3 ≤ P.maxTau 10 ^ 4 ∧
      (∀ n, 1 ≤ n → n ≤ 10 → P.τ n ≤ thm_ErrR_threshold L β κ Kbar D.M_t1 δ) ∧
      IsBDF2sESAV1Solution P ε h κ dwPotential dwReaction auxCutoffV 10 ϕ ϕHat R ∧
      ϕ 0 = gridSample h D.ϕ 0 ∧
      linftyNorm (ϕ 0) ≤ β ∧
      (∀ n, 1 ≤ n → n ≤ 10 →
        linftyNorm (ϕ n) ≤ β ∧ linftyNorm (recombinedSeq η ϕ n) ≤ (1 - η) * β) ∧
      (∀ n, 1 ≤ n → n ≤ 10 →
        discreteModEnergy P (4.864 - δ) ε h ϕ R n ≤
          discreteModEnergy P (4.864 - δ) ε h ϕ R (n - 1)) ∧
      (∃ C > 0, ∀ n, n ≤ 10 →
        |discreteOrigEnergy 2 ε h dwPotential (ϕ n) -
          discreteModEnergy P (4.864 - δ) ε h ϕ R n| ≤ C * (P.maxTau 10 + h ^ 2)) := by
  let P : TemporalPartition :=
    { τ := fun k ↦ if k = 1 then 1 / 2000 else if k = 2 then 1 / 1000
        else if k = 3 then 1 / 500 else 1 / 250
      τ_pos := fun k _ ↦ by split_ifs <;> norm_num }
  let L : ℝ := 1 / 100
  let T : ℝ := 1
  let δ : ℝ := 1
  let η : ℝ := optimalEta 2
  let ε : ℝ := 1 / 1000
  let h : ℝ := 1 / 200
  let κ : ℝ := 2
  let β : ℝ := 1
  let Kbar : ℝ := 2
  let D : ContinuousAllenCahnData L T ε dwPotential dwReaction
      (fun x ↦ 1 - 3 * x ^ 2) β Kbar :=
    { ϕ := fun _ _ ↦ 1
      ϕt := fun _ _ ↦ 0
      ϕtt := fun _ _ ↦ 0
      ϕttt := fun _ _ ↦ 0
      M_t1 := 0
      M_t2 := 0
      M_t3 := 0
      M_x4 := 0
      M_F2 := 0
      M_ft2 := 0
      hL := by norm_num
      hT := by norm_num
      hε := by norm_num
      hKbar := by norm_num
      mbp_bound := fun _ _ _ _ ↦ by norm_num
      cont_space := fun _ _ ↦ continuousOn_const
      ϕt_cont_space := fun _ _ ↦ continuousOn_const
      per_x := fun _ _ _ ↦ rfl
      per_y := fun _ _ _ ↦ rfl
      ϕt_per_x := fun _ _ _ ↦ rfl
      ϕt_per_y := fun _ _ _ ↦ rfl
      hasDeriv_t := fun _ _ t _ ↦ hasDerivAt_const t 1
      hasDeriv_tt := fun _ _ t _ ↦ hasDerivAt_const t 0
      hasDeriv_ttt := fun _ _ t _ ↦ hasDerivAt_const t 0
      F_deriv := fun z _ ↦ dwPotential_hasDerivAt z
      f_deriv := fun z _ ↦ dwReaction_hasDerivAt z
      f_cont :=
        (continuous_iff_continuousAt.mpr
          fun t ↦ (dwReaction_hasDerivAt t).continuousAt).continuousOn
      f_bounds := fun z hz ↦ by
        have h1 : |z| ≤ 1 := abs_le.mpr hz
        have hz2 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
        have hF : |dwPotential z| ≤ 2 := by
          rw [dwPotential_def, abs_of_nonneg (by positivity)]
          have : (z ^ 2 - 1) ^ 2 ≤ 1 := by nlinarith [hz2, sq_nonneg z]
          linarith
        have hf : |dwReaction z| ≤ 2 := by
          rw [dwReaction_def]
          calc |z - z ^ 3| ≤ |z| + |z ^ 3| := abs_sub _ _
            _ = |z| + |z| ^ 3 := by rw [abs_pow]
            _ ≤ 1 + 1 ^ 3 := add_le_add h1 (pow_le_pow_left₀ (abs_nonneg _) h1 3)
            _ = 2 := by norm_num
        exact ⟨hF, hf, dwReaction_deriv_bound hz⟩
      contDiff_x := fun _ _ ↦ contDiff_const
      contDiff_y := fun _ _ ↦ contDiff_const
      pde := fun _ _ _ _ ↦ by
        simp only [iteratedDeriv_const, Nat.reduceEqDiff, ↓reduceIte, add_zero, mul_zero,
          zero_add, dwReaction_def]; norm_num
      t_bounds := fun _ _ _ _ ↦ by norm_num
      x4_bounds := fun _ _ _ _ _ _ ↦ by
        simp only [iteratedDeriv_const, Nat.reduceEqDiff, ↓reduceIte, abs_zero, le_refl, and_self]
      F_comp_c2_x := fun _ _ _ _ x _ ↦ ⟨contDiffAt_const, by
        simp only [iteratedDeriv_const, Nat.reduceEqDiff, ↓reduceIte, abs_zero, le_refl]⟩
      F_comp_c2_y := fun _ _ _ _ y _ ↦ ⟨contDiffAt_const, by
        simp only [iteratedDeriv_const, Nat.reduceEqDiff, ↓reduceIte, abs_zero, le_refl]⟩
      ft_comp_c2_x := fun _ _ _ _ x _ ↦ ⟨contDiffAt_const, by
        simp only [iteratedDeriv_const, Nat.reduceEqDiff, ↓reduceIte, abs_zero, le_refl]⟩
      ft_comp_c2_y := fun _ _ _ _ y _ ↦ ⟨contDiffAt_const, by
        simp only [iteratedDeriv_const, Nat.reduceEqDiff, ↓reduceIte, abs_zero, le_refl]⟩ }
  let ϕ : ℕ → GridFunc 2 := fun _ _ ↦ 1
  let ϕHat : ℕ → GridFunc 2 := fun _ _ ↦ 1
  let R : ℕ → ℝ := fun _ ↦ 0
  have hh : 0 < h := by norm_num [h]
  have hLM : L = (2 : ℝ) * h := by norm_num [L, h]
  have hTN : P.time 10 ≤ T := by
    rw [TemporalPartition.time_def]
    calc ∑ k ∈ Finset.Icc 1 10, P.τ k
        ≤ ∑ _k ∈ Finset.Icc 1 10, (1 / 250 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ by dsimp [P]; split_ifs <;> norm_num
      _ = 10 * (1 / 250 : ℝ) := by simp
      _ ≤ T := by norm_num [T]
  have hη_val : η = 8 / 9 := by dsimp [η]; rw [optimalEta_def]; norm_num
  have hη0 : 0 < η := by rw [hη_val]; norm_num
  have hη1 : η < 1 := by rw [hη_val]; norm_num
  have hmaxTau : P.maxTau 10 = 1 / 250 := by
    refine le_antisymm (P.maxTau_le (by omega) fun n _ _ ↦ ?_) ?_
    · dsimp [P]; split_ifs <;> norm_num
    · have h4 : P.τ 4 = 1 / 250 := by dsimp [P]
      rw [← h4]; exact P.le_maxTau (by omega) (by omega)
  have hr_vals : ∀ k, 2 ≤ k → P.ratio k = 2 ∨ P.ratio k = 1 := fun k hk2 ↦ by
    rw [P.ratio_eq_div hk2]
    dsimp [P]
    rcases eq_or_lt_of_le hk2 with rfl | hk3
    · left; norm_num
    · rcases eq_or_lt_of_le (show 3 ≤ k from hk3) with rfl | hk4
      · left; norm_num
      · rcases eq_or_lt_of_le (show 4 ≤ k from hk4) with rfl | hk5
        · left; norm_num
        · right
          have h1 : k ≠ 1 := by omega
          have h2 : k ≠ 2 := by omega
          have h3 : k ≠ 3 := by omega
          have h4 : k - 1 ≠ 1 := by omega
          have h5 : k - 1 ≠ 2 := by omega
          have h6 : k - 1 ≠ 3 := by omega
          simp [h1, h2, h3, h4, h5, h6]
  have hr_ed : ∀ k, 2 ≤ k → k ≤ 11 → P.ratio k ≤ 4.864 - δ := fun k hk2 _ ↦ by
    rcases hr_vals k hk2 with h | h <;> rw [h] <;> norm_num [δ]
  have hη_lb : ∀ k, 2 ≤ k → k ≤ 10 →
      NumericalAnalysis.vBDF2RatioFactor (P.ratio k) ≤ η := fun k hk2 _ ↦ by
    rw [NumericalAnalysis.vBDF2RatioFactor_def, hη_val]
    rcases hr_vals k hk2 with h | h <;> rw [h] <;> norm_num
  have hτ_mbp : ∀ n, 1 ≤ n → n ≤ 10 → P.τ n ≤
      (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n))) *
        ((1 - η) / (κ + 4 * ε ^ 2 / h ^ 2)) := fun n hn1 _ ↦ by
    rw [hη_val]
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · rw [P.ratio_one]
      norm_num [P, ε, h, κ]
    · have hτn_le : P.τ n ≤ 1 / 250 := by dsimp [P]; split_ifs <;> norm_num
      refine hτn_le.trans ?_
      rcases hr_vals n hn2 with hr | hr <;> rw [hr] <;> norm_num [ε, h, κ]
  have hτ_1 : P.τ 1 ^ 3 ≤ P.maxTau 10 ^ 4 := by
    rw [hmaxTau]
    have h1 : P.τ 1 = 1 / 2000 := by dsimp [P]
    rw [h1]; norm_num
  have hτ_hat : ∀ n, 1 ≤ n → n ≤ 10 → P.τ n ≤ thm_ErrR_threshold L β κ Kbar D.M_t1 δ :=
    fun n _ _ ↦ by
      have hτn_le : P.τ n ≤ 1 / 250 := by dsimp [P]; split_ifs <;> norm_num
      refine hτn_le.trans ?_
      dsimp [D, L, β, κ, Kbar, δ]
      rw [thm_ErrR_threshold_def]
      norm_num
  have hbound : ∀ x ∈ Set.Ioo (-β) β, |1 - 3 * x ^ 2| ≤ κ := fun x hx ↦
    dwReaction_deriv_bound (Set.Ioo_subset_Icc_self hx)
  have hsol : IsBDF2sESAV1Solution P ε h κ dwPotential dwReaction auxCutoffV 10 ϕ ϕHat R := by
    rw [isBDF2sESAV1Solution_def]
    refine ⟨?_, fun n hn1 _ ↦ ?_⟩
    · simp only [R, ϕ, discretePotentialEnergy_apply, dwPotential_def]; norm_num
    · rw [isBDF2sESAV1AtStep_def]
      have hlap : discreteLaplacian2D 2 h *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
        ext ⟨i, j⟩
        rw [discreteLaplacian2D_mulVec, Pi.zero_apply]
        ring
      have hf1 : dwReaction ∘ (fun _ : ZMod 2 × ZMod 2 ↦ (1 : ℝ)) = 0 := by
        ext _; simp [dwReaction_def]
      have hdiff1 : bdf1Diff P ϕ n = 0 := by
        ext _; simp [ϕ, bdf1Diff_apply]
      have hdiff2 : bdf2Diff P ϕ n = 0 := by
        ext _; simp [ϕ, bdf2Diff_def, nablaTau_apply]
      refine ⟨?_, ?_, ?_⟩
      · rw [isBDF1PredictorStep_def]
        dsimp only [ϕ, ϕHat]
        rw [hlap, hf1]
        simp
      · dsimp only [ϕ, ϕHat, R]
        rw [hdiff2, hlap, hf1]
        have hg1 : gDiscrete h dwPotential (fun _ : ZMod 2 × ZMod 2 ↦ (1 : ℝ)) 0 = 1 := by
          rw [gDiscrete_def, discretePotentialEnergy_apply]
          simp [dwPotential_def]
        simp [hg1]
      · dsimp only [ϕ, ϕHat, R]
        rw [sub_self, zero_div, sub_self, smul_zero, discreteInner_zero_right, neg_zero]
  have hinit : ϕ 0 = gridSample h D.ϕ 0 := by
    rw [gridSample_def]
  have hinit_mbp : linftyNorm (ϕ 0) ≤ β := by
    refine linftyNorm_le_iff.mpr fun _ ↦ by norm_num [ϕ, β]
  have hmbp := bdf2_sESAV1_mbp P hη0 hη1 dwReaction_hasSignMBP D.f_cont
    (fun x hx ↦ D.f_deriv x (Set.Ioo_subset_Icc_self hx)) (by norm_num [κ]) hbound
    auxCutoffV_a2 (by norm_num [ε]) hh hη_lb hτ_mbp hsol hinit_mbp
  have hed := bdf2_sESAV1_energy_dissipation P (by norm_num [δ]) (by norm_num [δ])
    (by norm_num [κ]) dwPotential dwReaction auxCutoffV hr_ed hsol
  obtain ⟨C, hC_pos, hErrE_all⟩ :=
    thm_Err_Energy (δ := δ) (by norm_num [δ]) (by norm_num [δ]) hη0 hη1 D dwReaction_hasSignMBP
      hbound (by norm_num [κ]) auxCutoffV_a1 auxCutoffV_a2
  have hErrE := (hErrE_all P hh hLM hTN hr_ed hη_lb hτ_mbp hτ_1 hτ_hat hsol hinit).1
  exact ⟨P, L, T, δ, η, ε, h, κ, β, Kbar, D, ϕ, ϕHat, R, hh, hLM, hTN, by norm_num [δ],
    by norm_num [δ], hη0, hη1, by norm_num [κ], dwReaction_hasSignMBP, hbound, auxCutoffV_a1,
    auxCutoffV_a2, hr_ed, hη_lb, hτ_mbp, hτ_1, hτ_hat, hsol, hinit, hinit_mbp, hmbp, hed,
    ⟨C, hC_pos, hErrE⟩⟩

end Papers.arxiv_2502_04616
