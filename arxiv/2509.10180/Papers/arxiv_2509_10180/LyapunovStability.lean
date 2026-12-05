module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danni Zhang, Dongling Wang, "Convergence to
   equilibrium for fully discretizations of nonlocal Cahn-Hilliard equation", arXiv:2509.10180
   (v1), https://arxiv.org/abs/2509.10180. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10180.ConvexSplitting
public import Papers.arxiv_2509_10180.SemiImplicitSSI1

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Uniform-in-$\tau$ Lyapunov Stability of Local Minimizers for First-Order Schemes

This module formalizes Remark 3.1 of Zhang and Wang (`arXiv:2509.10180v1`, citing Merlet and
Pierre), proving that any (not necessarily strict or isolated) local minimizer of the discrete
energy functional is Lyapunov stable uniformly with respect to the time step size $\tau$ across
all three first-order fully discrete schemes (Backward Euler, Convex Splitting, and SSI1).

## Main declarations

- `uniform_lyapunov_stability_of_localMin_lojasiewicz`: abstract uniform-as-$\tau \to 0$ Łojasiewicz
  Lyapunov stability theorem on $\mathbb{R}^M$ for globally lower-bounded energies.
- `backwardEuler_localMin_uniform_stable`: uniform-as-$\tau \to 0$ stability of local minimizers of
  $E_h$ along Backward Euler trajectories for $\tau \in (0, \tau_0]$.
- `convexSplitting_localMin_uniform_stable`: uniform-as-$\tau \to 0$ stability of local minimizers
  of $E_h$ along Convex Splitting trajectories for $\tau \in (0, \tau_0]$.
- `ssi1_localMin_uniform_stable`: uniform-as-$\tau \to 0$ stability of local minimizers of $E_{K,h}$
  along SSI1 trajectories for $\tau \in (0, \tau_0]$.

## Source correspondence

- Section 3.3, Remark 3.1 (`NCHV3.tex`, lines 760–762).
-/

public section

namespace Papers.arxiv_2509_10180

noncomputable section

open scoped BigOperators Gradient
open Filter Topology

private lemma step_norm_le_uniform_tail {ν γ₁ M_ratio B_step a b s g c₂ c₃ : ℝ}
    (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2) (hγ₁ : 0 < γ₁) (hM : 0 < M_ratio) (hB : 0 < B_step)
    (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hratio : c₃ / c₂ ≤ M_ratio) (hstep_c : 1 / c₂ ≤ B_step ^ 2)
    (hb : 0 < b) (hba : b ≤ a) (ha1 : a ≤ 1) (hs : 0 ≤ s)
    (hH1 : c₂ * s ^ 2 ≤ a - b) (hH2 : g ≤ c₃ * s) (hLoj : b ^ (1 - ν) ≤ γ₁ * g) :
    s ≤ max ((γ₁ * M_ratio) / (ν * (2 : ℝ) ^ (ν - 1)))
      (B_step / (1 - (2 : ℝ) ^ (-ν))) * (a ^ ν - b ^ ν) := by
  have hab_pow : 0 ≤ a ^ ν - b ^ ν := sub_nonneg.2 (Real.rpow_le_rpow hb.le hba hν0.le)
  have ha_pos : 0 < a := lt_of_lt_of_le hb hba
  rcases le_or_gt a (2 * b) with ha2b | ha2b
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hab_pow)
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · positivity
    · have hpow_a : (2 : ℝ) ^ (ν - 1) * b ^ (ν - 1) ≤ a ^ (ν - 1) := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hb.le]
        exact Real.rpow_le_rpow_of_nonpos ha_pos ha2b (by linarith)
      have hconcave : ν * a ^ (ν - 1) * (a - b) ≤ a ^ ν - b ^ ν := by
        rcases eq_or_lt_of_le hba with rfl | hlt
        · simp
        · have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ ν) (Set.Icc b a) := fun t ht ↦
            (Real.differentiableAt_rpow_const_of_ne ν
              (lt_of_lt_of_le hb ht.1).ne').differentiableWithinAt
          have hderiv : ∀ t ∈ Set.Ioo b a,
              HasDerivAt (fun x : ℝ ↦ x ^ ν) (ν * t ^ (ν - 1)) t := fun t ht ↦
            Real.hasDerivAt_rpow_const (Or.inl (lt_trans hb ht.1).ne')
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ ν)
            (fun t ↦ ν * t ^ (ν - 1)) hlt hdiff.continuousOn hderiv
          have hpow_le : a ^ (ν - 1) ≤ ξ ^ (ν - 1) :=
            Real.rpow_le_rpow_of_nonpos (lt_trans hb hξ.1) hξ.2.le (by linarith)
          have hval : a ^ ν - b ^ ν = ν * ξ ^ (ν - 1) * (a - b) := by
            have h := (div_eq_iff (sub_pos.2 hlt).ne').1 hslope.symm; linarith
          rw [hval]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hν0.le)
            (sub_nonneg.2 hba)
      have hdiff_bound : ν * (2 : ℝ) ^ (ν - 1) * b ^ (ν - 1) * (c₂ * s ^ 2) ≤ a ^ ν - b ^ ν :=
        le_trans (mul_le_mul_of_nonneg_left hH1 (by positivity))
          (le_trans (mul_le_mul_of_nonneg_right
            (by nlinarith [hν0, Real.rpow_pos_of_pos hb (ν - 1)]) (sub_nonneg.2 hba)) hconcave)
      have hgrad_bound : b ^ (1 - ν) ≤ (γ₁ * c₃) * s := by
        calc b ^ (1 - ν) ≤ γ₁ * g := hLoj
          _ ≤ γ₁ * (c₃ * s) := mul_le_mul_of_nonneg_left hH2 hγ₁.le
          _ = (γ₁ * c₃) * s := by ring
      have hprod := mul_le_mul hgrad_bound hdiff_bound (by positivity) (by positivity)
      have hcancel : b ^ (1 - ν) * (ν * (2 : ℝ) ^ (ν - 1) * b ^ (ν - 1) * (c₂ * s ^ 2)) =
          (ν * (2 : ℝ) ^ (ν - 1) * c₂) * s ^ 2 := by
        calc b ^ (1 - ν) * (ν * (2 : ℝ) ^ (ν - 1) * b ^ (ν - 1) * (c₂ * s ^ 2))
            = (ν * (2 : ℝ) ^ (ν - 1) * c₂) * (b ^ (1 - ν) * b ^ (ν - 1)) * s ^ 2 := by ring
          _ = (ν * (2 : ℝ) ^ (ν - 1) * c₂) * 1 * s ^ 2 := by
              rw [← Real.rpow_add hb, show (1 - ν) + (ν - 1) = 0 by ring, Real.rpow_zero]
          _ = (ν * (2 : ℝ) ^ (ν - 1) * c₂) * s ^ 2 := by ring
      rw [hcancel] at hprod
      have hdenom_pos : 0 < ν * (2 : ℝ) ^ (ν - 1) := by positivity
      have hc3_le : c₃ ≤ M_ratio * c₂ := (div_le_iff₀ hc₂).mp hratio
      have hsq : (ν * (2 : ℝ) ^ (ν - 1)) * s ≤ (γ₁ * M_ratio) * (a ^ ν - b ^ ν) := by
        have h1 : (ν * (2 : ℝ) ^ (ν - 1) * c₂) * s ≤ (γ₁ * c₃) * (a ^ ν - b ^ ν) := by
          nlinarith [sq_nonneg s, hs_pos]
        have h2 : (γ₁ * c₃) * (a ^ ν - b ^ ν) ≤ (γ₁ * (M_ratio * c₂)) * (a ^ ν - b ^ ν) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc3_le hγ₁.le) hab_pow
        nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hdenom_pos]
      linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hab_pow)
    have hb_pow : b ^ ν ≤ (2 : ℝ) ^ (-ν) * a ^ ν := by
      have h1 : b ^ ν ≤ (a / 2) ^ ν := Real.rpow_le_rpow hb.le (by linarith) hν0.le
      rwa [div_eq_inv_mul, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2⁻¹) ha_pos.le,
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have h1_sub_pos : 0 < 1 - (2 : ℝ) ^ (-ν) := by
      have hlt1 : (2 : ℝ) ^ (-ν) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.2 hν0)
      linarith
    have hs_sq : s ^ 2 ≤ B_step ^ 2 * a := by
      have h2 := mul_le_mul_of_nonneg_left (show c₂ * s ^ 2 ≤ a by linarith) (inv_pos.2 hc₂).le
      rw [← mul_assoc, inv_mul_cancel₀ hc₂.ne', one_mul] at h2
      have h3 : c₂⁻¹ ≤ B_step ^ 2 := by simpa [one_div] using hstep_c
      exact le_trans h2 (mul_le_mul_of_nonneg_right h3 ha_pos.le)
    have hs_le : s ≤ B_step * a ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (sq_nonneg s) hs_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs, Nat.cast_ofNat,
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
        Real.mul_rpow (sq_nonneg B_step) ha_pos.le,
        ← Real.rpow_natCast B_step 2, ← Real.rpow_mul hB.le, Nat.cast_ofNat,
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    calc s ≤ B_step * a ^ (1 / 2 : ℝ) := hs_le
      _ ≤ B_step * a ^ ν :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ha_pos ha1 hν1) hB.le
      _ = (B_step / (1 - (2 : ℝ) ^ (-ν))) * ((1 - (2 : ℝ) ^ (-ν)) * a ^ ν) := by
          field_simp [h1_sub_pos.ne']
      _ ≤ (B_step / (1 - (2 : ℝ) ^ (-ν))) * (a ^ ν - b ^ ν) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Remark 3.1 (`NCHV3.tex`, lines 760–762): uniform-as-$\tau \to 0$ Lyapunov stability of any
local minimizer $U^*$ of a continuous, globally lower-bounded energy $G$ satisfying the Łojasiewicz
inequality at $U^*$, uniformly across all gradient-descent-like trajectories with
$c_3 / c_2 \le M_{\mathrm{ratio}}$ and $1 / c_2 \le B_{\mathrm{step}}^2$. -/
theorem uniform_lyapunov_stability_of_localMin_lojasiewicz {M : ℕ}
    {G : EuclideanSpace ℝ (Fin M) → ℝ} (hG_cont : Continuous G)
    {G_low : ℝ} (hG_low : ∀ V : EuclideanSpace ℝ (Fin M), G_low ≤ G V)
    {U_star : EuclideanSpace ℝ (Fin M)} (hLoj : SatisfiesLojasiewiczAt G U_star)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hmin : ∀ V : EuclideanSpace ℝ (Fin M), ‖V - U_star‖ < r₀ → G U_star ≤ G V)
    {M_ratio : ℝ} (hM : 0 < M_ratio)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B_step > (0 : ℝ), ∃ η > (0 : ℝ), ∀ (U : ℕ → EuclideanSpace ℝ (Fin M)) (c₂ c₃ : ℝ),
      0 < c₂ → 0 < c₃ → c₃ / c₂ ≤ M_ratio → 1 / c₂ ≤ B_step ^ 2 →
      (∀ n : ℕ, G (U n) - G (U (n + 1)) ≥ c₂ * ‖U (n + 1) - U n‖ ^ 2) →
      (∀ n : ℕ, ‖gradient G (U (n + 1))‖ ≤ c₃ * ‖U (n + 1) - U n‖) →
      ‖U 0 - U_star‖ < η →
      ∀ n : ℕ, ‖U n - U_star‖ < δ := by
  rw [satisfiesLojasiewiczAt_iff] at hLoj
  obtain ⟨ν, hν, γ₁, hγ₁, σ, hσ, hLoj_ball⟩ := hLoj
  set R := min δ (min r₀ σ)
  have hR_pos : 0 < R := lt_min hδ (lt_min hr₀ hσ)
  have hgap_low : 0 < G U_star - G_low + 1 := by linarith [hG_low U_star]
  set B_step := (R / 4) / Real.sqrt (G U_star - G_low + 1)
  have hB : 0 < B_step := by dsimp only [B_step]; positivity
  set C := max ((γ₁ * M_ratio) / (ν * (2 : ℝ) ^ (ν - 1))) (B_step / (1 - (2 : ℝ) ^ (-ν)))
  have hC_pos : 0 < C := lt_of_lt_of_le
    (div_pos (mul_pos hγ₁ hM) (mul_pos hν.1 (Real.rpow_pos_of_pos two_pos _))) (le_max_left _ _)
  have hopen : {V : EuclideanSpace ℝ (Fin M) |
      |G V - G U_star| < min 1 ((R / (2 * B_step)) ^ 2) ∧
      ‖V - U_star‖ + C * |G V - G U_star| ^ ν < R / 2} ∈ 𝓝 U_star := by
    have hlim1 : |G U_star - G U_star| = 0 := by simp
    have hlim2 : ‖U_star - U_star‖ + C * |G U_star - G U_star| ^ ν = 0 := by
      simp [Real.zero_rpow hν.1.ne']
    have hc1 : Continuous (fun V ↦ |G V - G U_star|) := (hG_cont.sub continuous_const).abs
    have hc2 : Continuous (fun V ↦ ‖V - U_star‖ + C * |G V - G U_star| ^ ν) :=
      ((continuous_id.sub continuous_const).norm).add
        (continuous_const.mul ((Real.continuous_rpow_const hν.1.le).comp hc1))
    have hnhd1 : (fun V ↦ |G V - G U_star|) ⁻¹'
        Set.Iio (min 1 ((R / (2 * B_step)) ^ 2)) ∈ 𝓝 U_star :=
      hc1.continuousAt (by rw [hlim1]; exact Iio_mem_nhds (lt_min zero_lt_one (by positivity)))
    have hnhd2 : (fun V ↦ ‖V - U_star‖ + C * |G V - G U_star| ^ ν) ⁻¹'
        Set.Iio (R / 2) ∈ 𝓝 U_star :=
      hc2.continuousAt (by rw [hlim2]; exact Iio_mem_nhds (half_pos hR_pos))
    exact Filter.inter_mem hnhd1 hnhd2
  obtain ⟨η₀, hη₀, hball_η⟩ := Metric.mem_nhds_iff.mp hopen
  set η := min η₀ (R / 2)
  refine ⟨B_step, hB, η, lt_min hη₀ (half_pos hR_pos),
    fun U c₂ c₃ hc₂ hc₃ hratio hstep_c hH1 hH2 hU0 ↦ ?_⟩
  have hU0_in : U 0 ∈ Metric.ball U_star η₀ := by
    rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hU0 (min_le_left _ _)
  rcases hball_η hU0_in with ⟨hG0_small, hsum0⟩
  let e : ℕ → ℝ := fun n ↦ G (U n) - G U_star
  have he_anti : Antitone e := antitone_nat_of_succ_le fun n ↦ by
    have hnn : 0 ≤ c₂ * ‖U (n + 1) - U n‖ ^ 2 := by positivity
    dsimp only [e]; linarith [hH1 n]
  have hind : ∀ n : ℕ,
      ‖U n - U_star‖ < R / 2 ∧
      0 ≤ e n ∧
      (∑ i ∈ Finset.range n, ‖U (i + 1) - U i‖) ≤ C * (e 0 ^ ν - e n ^ ν) := by
    intro n
    induction n with
    | zero =>
      have hU0_r0 : ‖U 0 - U_star‖ < r₀ :=
        lt_of_lt_of_le (lt_of_lt_of_le hU0 (min_le_right _ _))
          (le_trans (half_le_self hR_pos.le) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have he0_nn : 0 ≤ e 0 := sub_nonneg.mpr (hmin (U 0) hU0_r0)
      exact ⟨lt_of_lt_of_le hU0 (min_le_right _ _), he0_nn, by simp⟩
    | succ k ih =>
      rcases ih with ⟨hk_ball, hek_nn, hk_sum⟩
      have hstep_c_inv : c₂⁻¹ ≤ B_step ^ 2 := by simpa [one_div] using hstep_c
      have hek_le1 : e k ≤ 1 := by
        have he0_abs : e 0 = |G (U 0) - G U_star| :=
          (abs_of_nonneg (le_trans hek_nn (he_anti (Nat.zero_le k)))).symm
        exact le_trans (he_anti (Nat.zero_le k))
          (he0_abs ▸ (lt_of_lt_of_le hG0_small (min_le_left _ _)).le)
      have hstep_k : ‖U (k + 1) - U k‖ < R / 2 := by
        have hdrop : c₂ * ‖U (k + 1) - U k‖ ^ 2 ≤ G U_star - G_low + 1 := by
          have hlow := hG_low (U (k + 1))
          dsimp only [e] at hek_le1
          linarith [hH1 k]
        have h1 : ‖U (k + 1) - U k‖ ^ 2 ≤ B_step ^ 2 * (G U_star - G_low + 1) := by
          have h2 := mul_le_mul_of_nonneg_left hdrop (inv_pos.mpr hc₂).le
          rw [← mul_assoc, inv_mul_cancel₀ hc₂.ne', one_mul] at h2
          exact le_trans h2 (mul_le_mul_of_nonneg_right hstep_c_inv hgap_low.le)
        have hB_eq : B_step ^ 2 * (G U_star - G_low + 1) = (R / 4) ^ 2 := by
          dsimp only [B_step]
          rw [div_pow, Real.sq_sqrt hgap_low.le, div_mul_cancel₀ _ hgap_low.ne']
        have hsq_lt : ‖U (k + 1) - U k‖ ^ 2 < (R / 2) ^ 2 := by
          rw [hB_eq] at h1
          have hquarter : (R / 4) ^ 2 < (R / 2) ^ 2 := by nlinarith [hR_pos]
          exact lt_of_le_of_lt h1 hquarter
        nlinarith [norm_nonneg (U (k + 1) - U k), half_pos hR_pos]
      have hk1_R : ‖U (k + 1) - U_star‖ < R := by
        have htri : ‖U (k + 1) - U_star‖ ≤ ‖U (k + 1) - U k‖ + ‖U k - U_star‖ := by
          simpa using norm_add_le (U (k + 1) - U k) (U k - U_star)
        linarith
      have hk1_r0 : ‖U (k + 1) - U_star‖ < r₀ :=
        lt_of_lt_of_le hk1_R (le_trans (min_le_right _ _) (min_le_left _ _))
      have he_next_nn : 0 ≤ e (k + 1) := sub_nonneg.mpr (hmin (U (k + 1)) hk1_r0)
      by_cases he_next_le : e (k + 1) ≤ 0
      · have he_next_zero : e (k + 1) = 0 := le_antisymm he_next_le he_next_nn
        by_cases hek_zero : e k = 0
        · have hsq0 : c₂ * ‖U (k + 1) - U k‖ ^ 2 ≤ 0 := by
            dsimp only [e] at hek_zero he_next_zero; linarith [hH1 k]
          have hstep0 : ‖U (k + 1) - U k‖ = 0 := by
            by_contra hne
            have : 0 < c₂ * ‖U (k + 1) - U k‖ ^ 2 := mul_pos hc₂ (sq_pos_of_ne_zero hne)
            linarith
          have heq_U : U (k + 1) = U k := sub_eq_zero.mp (norm_eq_zero.mp hstep0)
          refine ⟨by rwa [heq_U], he_next_nn, ?_⟩
          rw [Finset.sum_range_succ, hstep0, add_zero, he_next_zero, ← hek_zero]
          exact hk_sum
        · have hek_pos : 0 < e k := lt_of_le_of_ne hek_nn (Ne.symm hek_zero)
          have hstep_le : ‖U (k + 1) - U k‖ ≤ C * (e k ^ ν - e (k + 1) ^ ν) := by
            have h1 : ‖U (k + 1) - U k‖ ^ 2 ≤ B_step ^ 2 * e k := by
              have h2 := mul_le_mul_of_nonneg_left
                (show c₂ * ‖U (k + 1) - U k‖ ^ 2 ≤ e k by
                  dsimp only [e] at he_next_nn ⊢; linarith [hH1 k])
                (inv_pos.mpr hc₂).le
              rw [← mul_assoc, inv_mul_cancel₀ hc₂.ne', one_mul] at h2
              exact le_trans h2 (mul_le_mul_of_nonneg_right hstep_c_inv hek_nn)
            have hs_le : ‖U (k + 1) - U k‖ ≤ B_step * e k ^ (1 / 2 : ℝ) := by
              have hr := Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
              rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
                show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
                Real.mul_rpow (sq_nonneg B_step) hek_pos.le, ← Real.rpow_natCast B_step 2,
                ← Real.rpow_mul hB.le, Nat.cast_ofNat,
                show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
            have h1_sub_pos : 0 < 1 - (2 : ℝ) ^ (-ν) := by
              have hlt1 : (2 : ℝ) ^ (-ν) < 1 :=
                Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.2 hν.1)
              linarith
            have hC_ge : B_step ≤ C := by
              calc B_step ≤ B_step / (1 - (2 : ℝ) ^ (-ν)) :=
                    le_div_self hB.le h1_sub_pos (by
                      have := Real.rpow_pos_of_pos two_pos (-ν); linarith)
                _ ≤ C := le_max_right _ _
            rw [he_next_zero, Real.zero_rpow hν.1.ne', sub_zero]
            calc ‖U (k + 1) - U k‖ ≤ B_step * e k ^ (1 / 2 : ℝ) := hs_le
              _ ≤ B_step * e k ^ ν :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_ge hek_pos hek_le1 hν.2) hB.le
              _ ≤ C * e k ^ ν :=
                  mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hek_pos.le ν)
          have hsum_succ : (∑ i ∈ Finset.range (k + 1), ‖U (i + 1) - U i‖) ≤
              C * (e 0 ^ ν - e (k + 1) ^ ν) := by
            rw [Finset.sum_range_succ]; linarith
          have hteles : ‖U (k + 1) - U_star‖ ≤
              ‖U 0 - U_star‖ + ∑ i ∈ Finset.range (k + 1), ‖U (i + 1) - U i‖ := by
            clear hk_ball hek_nn hk_sum hek_le1 he_next_le hstep_k hk1_R hk1_r0 he_next_nn
              he_next_zero hek_zero hek_pos hstep_le hsum_succ
            induction k with
            | zero =>
              rw [Finset.sum_range_one, add_comm ‖U 0 - U_star‖]
              simpa using norm_add_le (U 1 - U 0) (U 0 - U_star)
            | succ m ihm =>
              rw [Finset.sum_range_succ]
              have htri : ‖U (m + 1 + 1) - U_star‖ ≤
                  ‖U (m + 1) - U_star‖ + ‖U (m + 1 + 1) - U (m + 1)‖ := by
                rw [add_comm ‖U (m + 1) - U_star‖]
                simpa using norm_add_le (U (m + 1 + 1) - U (m + 1)) (U (m + 1) - U_star)
              linarith
          have he0_abs : |G (U 0) - G U_star| = e 0 :=
            abs_of_nonneg (le_trans hek_nn (he_anti (Nat.zero_le k)))
          rw [he0_abs] at hsum0
          have hnn_pow : 0 ≤ C * e (k + 1) ^ ν :=
            mul_nonneg hC_pos.le (Real.rpow_nonneg he_next_nn ν)
          exact ⟨by linarith, he_next_nn, hsum_succ⟩
      · push Not at he_next_le
        have hk1_σ : ‖U (k + 1) - U_star‖ < σ :=
          lt_of_lt_of_le hk1_R (le_trans (min_le_right _ _) (min_le_right _ _))
        have hLoj_k : e (k + 1) ^ (1 - ν) ≤ γ₁ * ‖gradient G (U (k + 1))‖ := by
          have h := hLoj_ball (U (k + 1)) hk1_σ
          rwa [abs_of_pos he_next_le] at h
        have hstep_le : ‖U (k + 1) - U k‖ ≤ C * (e k ^ ν - e (k + 1) ^ ν) :=
          step_norm_le_uniform_tail hν.1 hν.2 hγ₁ hM hB hc₂ hc₃ hratio hstep_c he_next_le
            (he_anti (Nat.le_succ k)) hek_le1 (norm_nonneg _)
            (by dsimp only [e]; linarith [hH1 k]) (hH2 k) hLoj_k
        have hsum_succ : (∑ i ∈ Finset.range (k + 1), ‖U (i + 1) - U i‖) ≤
            C * (e 0 ^ ν - e (k + 1) ^ ν) := by
          rw [Finset.sum_range_succ]; linarith
        have hteles : ‖U (k + 1) - U_star‖ ≤
            ‖U 0 - U_star‖ + ∑ i ∈ Finset.range (k + 1), ‖U (i + 1) - U i‖ := by
          clear hk_ball hek_nn hk_sum hek_le1 he_next_le hstep_k hk1_R hk1_r0 he_next_nn hk1_σ
            hLoj_k hstep_le hsum_succ
          induction k with
          | zero =>
            rw [Finset.sum_range_one, add_comm ‖U 0 - U_star‖]
            simpa using norm_add_le (U 1 - U 0) (U 0 - U_star)
          | succ m ihm =>
            rw [Finset.sum_range_succ]
            have htri : ‖U (m + 1 + 1) - U_star‖ ≤
                ‖U (m + 1) - U_star‖ + ‖U (m + 1 + 1) - U (m + 1)‖ := by
              rw [add_comm ‖U (m + 1) - U_star‖]
              simpa using norm_add_le (U (m + 1 + 1) - U (m + 1)) (U (m + 1) - U_star)
            linarith
        have he0_abs : |G (U 0) - G U_star| = e 0 :=
          abs_of_nonneg (le_trans hek_nn (he_anti (Nat.zero_le k)))
        rw [he0_abs] at hsum0
        have hnn_pow : 0 ≤ C * e (k + 1) ^ ν :=
          mul_nonneg hC_pos.le (Real.rpow_nonneg he_next_le.le ν)
        exact ⟨by linarith, he_next_le.le, hsum_succ⟩
  intro n
  exact lt_of_lt_of_le (hind n).1 (le_trans (half_le_self hR_pos.le) (min_le_left _ _))

private lemma reducedEnergy_ge_lower {L ε : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N]
    {J : VertexGrid N} (hJ_nn : ∀ q, 0 ≤ J q) (u_star : CellGrid N)
    (V : EuclideanSpace ℝ (Fin (reducedDim N))) :
    -((3 / 4 : ℝ) * L ^ 2) / gridStep L N ^ 2 ≤ reducedEnergy L ε J u_star V := by
  have hh_sq_pos : 0 < gridStep L N ^ 2 := sq_pos_of_pos (gridStep_pos hL N)
  set v := fromReduced u_star V
  have hmv : cellInner v (oneCellGrid N) = cellInner u_star (oneCellGrid N) :=
    cellInner_fromReduced_oneCellGrid u_star V
  have hlow_v := discreteEnergy_ge_half_l2Norm_sq L ε hJ_nn v
  rw [discreteEnergy_eq_gridStep_sq_mul_reducedEnergy L ε J hmv, toReduced_fromReduced] at hlow_v
  have hnn_l2 : 0 ≤ (1 / 2 : ℝ) * l2Norm L v ^ 2 := by positivity
  exact (div_le_iff₀ hh_sq_pos).mpr (by linarith)

private lemma reducedEnergy_localMin {L ε : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N]
    (J : VertexGrid N) {u_star : CellGrid N} {r₀ : ℝ}
    (hloc_min : ∀ v : CellGrid N,
      cellInner v (oneCellGrid N) = cellInner u_star (oneCellGrid N) →
      ‖toReduced (v - u_star)‖ < r₀ →
      discreteEnergy L ε J u_star ≤ discreteEnergy L ε J v)
    (V : EuclideanSpace ℝ (Fin (reducedDim N))) (hV : ‖V - toReduced u_star‖ < r₀) :
    reducedEnergy L ε J u_star (toReduced u_star) ≤ reducedEnergy L ε J u_star V := by
  have hh_sq_pos : 0 < gridStep L N ^ 2 := sq_pos_of_pos (gridStep_pos hL N)
  set v := fromReduced u_star V
  have hmv : cellInner v (oneCellGrid N) = cellInner u_star (oneCellGrid N) :=
    cellInner_fromReduced_oneCellGrid u_star V
  have he := hloc_min v hmv (by simpa [v, toReduced_sub, toReduced_fromReduced] using hV)
  rw [discreteEnergy_eq_gridStep_sq_mul_reducedEnergy L ε J rfl,
    discreteEnergy_eq_gridStep_sq_mul_reducedEnergy L ε J hmv, toReduced_fromReduced] at he
  exact le_of_mul_le_mul_left he hh_sq_pos

private lemma zeroMeanProj_eq_neg_inv_tau_invNegLaplacian {L τ : ℝ} (hL : 0 < L)
    {N : ℕ} [NeZero N] {u_next u_curr ω_next : CellGrid N}
    (hdiff_mem : u_next - u_curr ∈ zeroMeanSubspace N)
    (hlap : (fun p ↦ (u_next p - u_curr p) / τ) = laplacianH L ω_next) :
    (zeroMeanProj N ω_next).1 = -(1 / τ) • invNegLaplacian L hL (u_next - u_curr) := by
  have hlap_eq : (fun p ↦ -laplacianH L (zeroMeanProj N ω_next).1 p) =
      -(1 / τ) • (u_next - u_curr) := by
    rw [laplacianH_zeroMeanProj, ← hlap]; funext p; simp [div_eq_inv_mul]
  rw [← invNegLaplacian_negLaplacian_of_mem_zeroMeanSubspace L hL (zeroMeanProj N ω_next).2,
    hlap_eq, invNegLaplacian_smul_of_mem hL (-(1 / τ)) hdiff_mem]

/-- Remark 3.1 specialized to the Backward Euler scheme: any local minimizer $u^*$ of $E_h$ on its
mass hyperplane is Lyapunov stable uniformly with respect to $\tau \in (0, \tau_0]$. -/
theorem backwardEuler_localMin_uniform_stable {L ε C_J : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hCJ_pos : 0 < C_J) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J) (hgap : 0 < nonlocalGap L ε J)
    (hCJ : ∀ (φ ψ : CellGrid N) (α : ℝ), 0 < α →
      -(2 * gridStep L N ^ 2 * cellInner (gridConv L J ψ) (laplacianH L φ)) ≤
        (C_J / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2)
    {u_star : CellGrid N} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hloc_min : ∀ v : CellGrid N,
      cellInner v (oneCellGrid N) = cellInner u_star (oneCellGrid N) →
      ‖toReduced (v - u_star)‖ < r₀ →
      discreteEnergy L ε J u_star ≤ discreteEnergy L ε J v)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ₀ > (0 : ℝ), τ₀ ≤ 2 * nonlocalGap L ε J / (C_J * ε ^ 4) ∧
      ∃ η > (0 : ℝ), ∀ (τ : ℝ) (u ω : ℕ → CellGrid N),
        0 < τ → τ ≤ τ₀ →
        IsBackwardEulerSeq L τ ε J u ω →
        cellInner (u 0) (oneCellGrid N) = cellInner u_star (oneCellGrid N) →
        ‖toReduced (u 0 - u_star)‖ < η →
        ∀ n : ℕ, ‖toReduced (u n - u_star)‖ < δ := by
  set G := reducedEnergy L ε J u_star
  set y_star := toReduced u_star
  have hG_an := analyticOnNhd_reducedEnergy L ε J u_star
  have hLoj := satisfiesLojasiewiczAt_of_analyticOnNhd hG_an y_star
  have hh_sq_pos : 0 < gridStep L N ^ 2 := sq_pos_of_pos (gridStep_pos hL N)
  have hG_low : ∀ V : EuclideanSpace ℝ (Fin (reducedDim N)),
      -((3 / 4 : ℝ) * L ^ 2) / gridStep L N ^ 2 ≤ G V :=
    reducedEnergy_ge_lower hL hJ_nn u_star
  have hmin_y :
      ∀ V : EuclideanSpace ℝ (Fin (reducedDim N)), ‖V - y_star‖ < r₀ → G y_star ≤ G V :=
    reducedEnergy_localMin hL J hloc_min
  obtain ⟨c_min, _, C_inv, hc_min, _, hC_inv, hspec⟩ := exists_invNegLaplacian_spectral_bounds hL N
  set τ_max := 2 * nonlocalGap L ε J / (C_J * ε ^ 4)
  have hτ_max_pos : 0 < τ_max := by positivity
  set M_ratio := 2 * gridStep L N ^ 2 * C_inv / c_min
  obtain ⟨B_step, hB, η, hη, hstab⟩ := uniform_lyapunov_stability_of_localMin_lojasiewicz
    (continuousOn_univ.mp hG_an.continuousOn) hG_low hLoj hr₀ hmin_y
    (by positivity : 0 < M_ratio) hδ
  set τ₀ := min τ_max (c_min * B_step ^ 2 / (2 * gridStep L N ^ 2))
  have hτ₀_pos : 0 < τ₀ := lt_min hτ_max_pos (by positivity)
  refine ⟨τ₀, hτ₀_pos, min_le_left _ _, η, hη, fun τ u ω hτ hτ_le hseq hm0 h0 n ↦ ?_⟩
  have hτ_le_max : τ ≤ τ_max := le_trans hτ_le (min_le_left _ _)
  have hτ_le_B : τ ≤ c_min * B_step ^ 2 / (2 * gridStep L N ^ 2) :=
    le_trans hτ_le (min_le_right _ _)
  have hmass : ∀ k, cellInner (u k) (oneCellGrid N) = cellInner u_star (oneCellGrid N) := fun k ↦
    (hseq.mass_conservation hL hτ k).trans hm0
  set Y : ℕ → EuclideanSpace ℝ (Fin (reducedDim N)) := fun k ↦ toReduced (u k)
  set c₂ := c_min / (2 * τ * gridStep L N ^ 2)
  set c₃ := C_inv / τ
  have hratio : c₃ / c₂ ≤ M_ratio := by
    dsimp only [c₂, c₃, M_ratio]
    have : (C_inv / τ) / (c_min / (2 * τ * gridStep L N ^ 2)) =
        2 * gridStep L N ^ 2 * C_inv / c_min := by field_simp [hτ.ne', hh_sq_pos.ne', hc_min.ne']
    linarith
  have hstep_c : 1 / c₂ ≤ B_step ^ 2 := by
    have h1 : 1 / c₂ = 2 * τ * gridStep L N ^ 2 / c_min := by
      dsimp only [c₂]; field_simp [hτ.ne', hh_sq_pos.ne', hc_min.ne']
    rw [h1]
    have h2 : 2 * τ * gridStep L N ^ 2 ≤ c_min * B_step ^ 2 := by
      have hmul := (le_div_iff₀ (mul_pos two_pos hh_sq_pos)).mp hτ_le_B
      linarith
    exact (div_le_iff₀ hc_min).mpr (by linarith)
  have hH1 : ∀ k, G (Y k) - G (Y (k + 1)) ≥ c₂ * ‖Y (k + 1) - Y k‖ ^ 2 := fun k ↦ by
    have hdiff_mem : u (k + 1) - u k ∈ zeroMeanSubspace N :=
      mem_zeroMeanSubspace_iff.mpr ((hseq.step k).mass_conservation hL hτ).1
    have hd := (hseq.step k).energy_dissipation hL hτ hε hCJ_pos hJ_nn hJ_even hCJ hτ_le_max
    rw [discreteEnergy_eq_gridStep_sq_mul_reducedEnergy L ε J (hmass (k + 1)),
      discreteEnergy_eq_gridStep_sq_mul_reducedEnergy L ε J (hmass k)] at hd
    have hsp : c_min * ‖Y (k + 1) - Y k‖ ^ 2 ≤ hMinus1Norm L hL (u (k + 1) - u k) ^ 2 := by
      simpa only [Y, toReduced_sub] using (hspec (u (k + 1) - u k) hdiff_mem).1
    have hmul := mul_le_mul_of_nonneg_left hsp (show 0 ≤ 1 / (2 * τ) by positivity)
    have hmul_eq : (1 / (2 * τ)) * (c_min * ‖Y (k + 1) - Y k‖ ^ 2) =
        (c_min / (2 * τ)) * ‖Y (k + 1) - Y k‖ ^ 2 := by ring
    rw [hmul_eq] at hmul
    have hdiv := (div_le_iff₀ hh_sq_pos).mpr (show
      (c_min / (2 * τ)) * ‖Y (k + 1) - Y k‖ ^ 2 ≤
        (G (Y k) - G (Y (k + 1))) * gridStep L N ^ 2 by dsimp only [G, Y] at hd ⊢; linarith)
    calc G (Y k) - G (Y (k + 1))
        ≥ (c_min / (2 * τ)) * ‖Y (k + 1) - Y k‖ ^ 2 / gridStep L N ^ 2 := hdiv
      _ = c₂ * ‖Y (k + 1) - Y k‖ ^ 2 := by dsimp only [c₂]; ring
  have hH2 : ∀ k, ‖gradient G (Y (k + 1))‖ ≤ c₃ * ‖Y (k + 1) - Y k‖ := fun k ↦ by
    have hdiff_mem : u (k + 1) - u k ∈ zeroMeanSubspace N :=
      mem_zeroMeanSubspace_iff.mpr ((hseq.step k).mass_conservation hL hτ).1
    dsimp only [G]
    rw [gradient_reducedEnergy L ε hJ_even u_star (Y (k + 1)),
      fromReduced_toReduced_of_mass_eq (hmass (k + 1)), ← (hseq.step k).pot_eq]
    have hproj_eq : (zeroMeanProj N (ω (k + 1))).1 =
        -(1 / τ) • invNegLaplacian L hL (u (k + 1) - u k) :=
      zeroMeanProj_eq_neg_inv_tau_invNegLaplacian hL hdiff_mem (hseq.step k).lap_eq
    have hto_ω : toReduced (ω (k + 1)) =
        (-(1 / τ)) • toReduced (invNegLaplacian L hL (u (k + 1) - u k)) := by
      rw [← toReduced_zeroMeanProj (ω (k + 1)), hproj_eq, toReduced_smul]
    rw [hto_ω, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hτ)]
    have hbnd := (hspec (u (k + 1) - u k) hdiff_mem).2.2
    rw [toReduced_sub] at hbnd
    calc (1 / τ) * ‖toReduced (invNegLaplacian L hL (u (k + 1) - u k))‖
        ≤ (1 / τ) * (C_inv * ‖Y (k + 1) - Y k‖) :=
          mul_le_mul_of_nonneg_left hbnd (by positivity)
      _ = c₃ * ‖Y (k + 1) - Y k‖ := by dsimp only [c₃]; ring
  have hres := hstab Y c₂ c₃ (by positivity) (by positivity) hratio hstep_c hH1 hH2
    (by simpa only [Y, y_star, toReduced_sub] using h0) n
  simpa only [Y, y_star, toReduced_sub] using hres

/-- Remark 3.1 specialized to the Convex Splitting scheme: any local minimizer $u^*$ of $E_h$ on its
mass hyperplane is Lyapunov stable uniformly with respect to $\tau \in (0, \tau_0]$. -/
theorem convexSplitting_localMin_uniform_stable {L ε : ℝ} (hL : 0 < L)
    {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    {u_star : CellGrid N} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hloc_min : ∀ v : CellGrid N,
      cellInner v (oneCellGrid N) = cellInner u_star (oneCellGrid N) →
      ‖toReduced (v - u_star)‖ < r₀ →
      discreteEnergy L ε J u_star ≤ discreteEnergy L ε J v)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ₀ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ (τ : ℝ) (u ω : ℕ → CellGrid N),
      0 < τ → τ ≤ τ₀ →
      IsConvexSplittingSeq L τ ε J u ω →
      cellInner (u 0) (oneCellGrid N) = cellInner u_star (oneCellGrid N) →
      ‖toReduced (u 0 - u_star)‖ < η →
      ∀ n : ℕ, ‖toReduced (u n - u_star)‖ < δ := by
  have hc1_nn : 0 ≤ convOne L J := by
    rw [convOne_def]; exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun q _ ↦ hJ_nn q)
  set G := reducedEnergy L ε J u_star
  set y_star := toReduced u_star
  have hG_an := analyticOnNhd_reducedEnergy L ε J u_star
  have hLoj := satisfiesLojasiewiczAt_of_analyticOnNhd hG_an y_star
  have hh_sq_pos : 0 < gridStep L N ^ 2 := sq_pos_of_pos (gridStep_pos hL N)
  have hG_low : ∀ V : EuclideanSpace ℝ (Fin (reducedDim N)),
      -((3 / 4 : ℝ) * L ^ 2) / gridStep L N ^ 2 ≤ G V :=
    reducedEnergy_ge_lower hL hJ_nn u_star
  have hmin_y :
      ∀ V : EuclideanSpace ℝ (Fin (reducedDim N)), ‖V - y_star‖ < r₀ → G y_star ≤ G V :=
    reducedEnergy_localMin hL J hloc_min
  obtain ⟨c_min, _, C_inv, hc_min, _, hC_inv, hspec⟩ := exists_invNegLaplacian_spectral_bounds hL N
  set K_op := (1 + ε ^ 2 * convOne L J) + ε ^ 2 * (convOne L J + 1)
  set M_ratio := gridStep L N ^ 2 * (C_inv + K_op) / c_min
  obtain ⟨B_step, hB, η, hη, hstab⟩ := uniform_lyapunov_stability_of_localMin_lojasiewicz
    (continuousOn_univ.mp hG_an.continuousOn) hG_low hLoj hr₀ hmin_y
    (by positivity : 0 < M_ratio) hδ
  set τ₀ := min (1 : ℝ) (c_min * B_step ^ 2 / gridStep L N ^ 2)
  have hτ₀_pos : 0 < τ₀ := lt_min zero_lt_one (by positivity)
  refine ⟨τ₀, hτ₀_pos, η, hη, fun τ u ω hτ hτ_le hseq hm0 h0 n ↦ ?_⟩
  have hτ_le1 : τ ≤ 1 := le_trans hτ_le (min_le_left _ _)
  have hτ_le_B : τ ≤ c_min * B_step ^ 2 / gridStep L N ^ 2 := le_trans hτ_le (min_le_right _ _)
  have hmass : ∀ k, cellInner (u k) (oneCellGrid N) = cellInner u_star (oneCellGrid N) := fun k ↦
    (hseq.mass_conservation hL hτ k).trans hm0
  set Y : ℕ → EuclideanSpace ℝ (Fin (reducedDim N)) := fun k ↦ toReduced (u k)
  set c₂ := c_min / (τ * gridStep L N ^ 2)
  set c₃ := C_inv / τ + K_op
  have hratio : c₃ / c₂ ≤ M_ratio := by
    have h1 : c₃ / c₂ = gridStep L N ^ 2 * (C_inv + τ * K_op) / c_min := by
      dsimp only [c₂, c₃]; field_simp [hτ.ne', hh_sq_pos.ne', hc_min.ne']
    rw [h1]
    have hK_nn : 0 ≤ K_op := by positivity
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith) hh_sq_pos.le) hc_min.le
  have hstep_c : 1 / c₂ ≤ B_step ^ 2 := by
    have h1 : 1 / c₂ = τ * gridStep L N ^ 2 / c_min := by
      dsimp only [c₂]; field_simp [hτ.ne', hh_sq_pos.ne', hc_min.ne']
    rw [h1]
    have h2 : τ * gridStep L N ^ 2 ≤ c_min * B_step ^ 2 :=
      (le_div_iff₀ hh_sq_pos).mp hτ_le_B
    exact (div_le_iff₀ hc_min).mpr (by linarith)
  have hω_proj : ∀ k : ℕ,
      (zeroMeanProj N (ω (k + 1))).1 = -(1 / τ) • invNegLaplacian L hL (u (k + 1) - u k) :=
    fun k ↦ zeroMeanProj_eq_neg_inv_tau_invNegLaplacian hL
      (mem_zeroMeanSubspace_iff.mpr ((hseq.step k).mass_conservation hL hτ).1)
      (hseq.step k).lap_eq
  have hH1 : ∀ k, G (Y k) - G (Y (k + 1)) ≥ c₂ * ‖Y (k + 1) - Y k‖ ^ 2 := fun k ↦ by
    have hdiff_mem : u (k + 1) - u k ∈ zeroMeanSubspace N :=
      mem_zeroMeanSubspace_iff.mpr ((hseq.step k).mass_conservation hL hτ).1
    have hd := (hseq.step k).energy_dissipation hτ hJ_nn hJ_even
    have hh1_ω : τ * h1SemiNorm L (ω (k + 1)) ^ 2 =
        (1 / τ) * hMinus1Norm L hL (u (k + 1) - u k) ^ 2 := by
      have hgrad_proj : h1SemiNorm L (ω (k + 1)) ^ 2 =
          h1SemiNorm L (zeroMeanProj N (ω (k + 1))).1 ^ 2 := by
        rw [h1SemiNorm_sq_eq_neg_laplacian, h1SemiNorm_sq_eq_neg_laplacian, laplacianH_zeroMeanProj,
          cellInner_comm, cellInner_zeroMeanProj_right _ (negLaplacian_mem_zeroMeanSubspace _ _),
          cellInner_comm]
      rw [hgrad_proj, hω_proj k, h1SemiNorm_sq,
        hMinus1Norm_sq_eq_h1SemiNorm_invNegLaplacian L hL hdiff_mem, h1SemiNorm_sq]
      have hsmul_grad : gradInner L (-(1 / τ) • invNegLaplacian L hL (u (k + 1) - u k))
          (-(1 / τ) • invNegLaplacian L hL (u (k + 1) - u k)) =
          (1 / τ ^ 2) * gradInner L (invNegLaplacian L hL (u (k + 1) - u k))
            (invNegLaplacian L hL (u (k + 1) - u k)) := by
        simp only [gradInner_def, edgeXInner_eq_sum, edgeYInner_eq_sum, gradX_apply, gradY_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hsmul_grad]; field_simp [hτ.ne']
    rw [hh1_ω, discreteEnergy_eq_gridStep_sq_mul_reducedEnergy L ε J (hmass (k + 1)),
      discreteEnergy_eq_gridStep_sq_mul_reducedEnergy L ε J (hmass k)] at hd
    have hnn_extra : 0 ≤ ε ^ 2 * convOne L J * l2Norm L (u (k + 1) - u k) ^ 2 := by positivity
    have hsp : c_min * ‖Y (k + 1) - Y k‖ ^ 2 ≤ hMinus1Norm L hL (u (k + 1) - u k) ^ 2 := by
      simpa only [Y, toReduced_sub] using (hspec (u (k + 1) - u k) hdiff_mem).1
    have hmul := mul_le_mul_of_nonneg_left hsp (one_div_pos.mpr hτ).le
    have hmul_eq : (1 / τ) * (c_min * ‖Y (k + 1) - Y k‖ ^ 2) =
        (c_min / τ) * ‖Y (k + 1) - Y k‖ ^ 2 := by ring
    rw [hmul_eq] at hmul
    have hdiv := (div_le_iff₀ hh_sq_pos).mpr (show
      (c_min / τ) * ‖Y (k + 1) - Y k‖ ^ 2 ≤
        (G (Y k) - G (Y (k + 1))) * gridStep L N ^ 2 by dsimp only [G, Y] at hd ⊢; linarith)
    calc G (Y k) - G (Y (k + 1))
        ≥ (c_min / τ) * ‖Y (k + 1) - Y k‖ ^ 2 / gridStep L N ^ 2 := hdiv
      _ = c₂ * ‖Y (k + 1) - Y k‖ ^ 2 := by dsimp only [c₂]; ring
  have hH2 : ∀ k, ‖gradient G (Y (k + 1))‖ ≤ c₃ * ‖Y (k + 1) - Y k‖ := fun k ↦ by
    set δk := u (k + 1) - u k
    have hδ_mem : δk ∈ zeroMeanSubspace N :=
      mem_zeroMeanSubspace_iff.mpr ((hseq.step k).mass_conservation hL hτ).1
    dsimp only [G]
    rw [gradient_reducedEnergy L ε hJ_even u_star (Y (k + 1)),
      fromReduced_toReduced_of_mass_eq (hmass (k + 1))]
    have hchem_eq : chemPotential L ε J (u (k + 1)) =
        ω (k + 1) - (1 + ε ^ 2 * convOne L J) • δk - ε ^ 2 • gridConv L J δk := by
      rw [(hseq.step k).pot_eq]; funext p
      have hc_sub := congrFun (gridConv_sub L J (u (k + 1)) (u k)) p
      dsimp only [δk] at hc_sub ⊢
      simp only [chemPotential_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hc_sub ⊢
      rw [hc_sub]; ring
    rw [hchem_eq, toReduced_sub, toReduced_sub, toReduced_smul, toReduced_smul]
    have hto_ω : toReduced (ω (k + 1)) = (-(1 / τ)) • toReduced (invNegLaplacian L hL δk) := by
      rw [← toReduced_zeroMeanProj (ω (k + 1)), hω_proj k, toReduced_smul]
    have hb1 : ‖toReduced (ω (k + 1))‖ ≤ (C_inv / τ) * ‖Y (k + 1) - Y k‖ := by
      rw [hto_ω, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hτ)]
      have hb := (hspec δk hδ_mem).2.2
      have hY_sub : toReduced δk = Y (k + 1) - Y k := toReduced_sub _ _
      rw [hY_sub] at hb
      calc (1 / τ) * ‖toReduced (invNegLaplacian L hL δk)‖
          ≤ (1 / τ) * (C_inv * ‖Y (k + 1) - Y k‖) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (C_inv / τ) * ‖Y (k + 1) - Y k‖ := by ring
    have hb2 : ‖(1 + ε ^ 2 * convOne L J) • toReduced δk‖ =
        (1 + ε ^ 2 * convOne L J) * ‖Y (k + 1) - Y k‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), toReduced_sub]
    have hb3 : ‖ε ^ 2 • toReduced (gridConv L J δk)‖ ≤
        ε ^ 2 * (convOne L J + 1) * ‖Y (k + 1) - Y k‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
      have hc := norm_toReduced_gridConv_le L hJ_nn hδ_mem
      rw [toReduced_sub] at hc
      calc ε ^ 2 * ‖toReduced (gridConv L J δk)‖
          ≤ ε ^ 2 * ((convOne L J + 1) * ‖Y (k + 1) - Y k‖) :=
            mul_le_mul_of_nonneg_left hc (sq_nonneg ε)
        _ = ε ^ 2 * (convOne L J + 1) * ‖Y (k + 1) - Y k‖ := by ring
    have htri1 := norm_sub_le (toReduced (ω (k + 1)) - (1 + ε ^ 2 * convOne L J) • toReduced δk)
      (ε ^ 2 • toReduced (gridConv L J δk))
    have htri2 := norm_sub_le (toReduced (ω (k + 1))) ((1 + ε ^ 2 * convOne L J) • toReduced δk)
    dsimp only [c₃, K_op]
    linarith
  have hres := hstab Y c₂ c₃ (by positivity) (by positivity) hratio hstep_c hH1 hH2
    (by simpa only [Y, y_star, toReduced_sub] using h0) n
  simpa only [Y, y_star, toReduced_sub] using hres

/-- Remark 3.1 specialized to the SSI1 scheme: any local minimizer $u^*$ of $E_{K,h}$ on its mass
hyperplane is Lyapunov stable uniformly with respect to $\tau \in (0, \tau_0]$. -/
theorem ssi1_localMin_uniform_stable {L ε K S β : ℝ} (hL : 0 < L) (hK : 1 < K)
    (hβ : HasBoundedSecondDeriv (truncPotential K) β) (hS : β / 2 ≤ S)
    {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    {u_star : CellGrid N} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hloc_min : ∀ v : CellGrid N,
      cellInner v (oneCellGrid N) = cellInner u_star (oneCellGrid N) →
      ‖toReduced (v - u_star)‖ < r₀ →
      truncDiscreteEnergy L ε K J u_star ≤ truncDiscreteEnergy L ε K J v)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ₀ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ (τ : ℝ) (u ω : ℕ → CellGrid N),
      0 < τ → τ ≤ τ₀ →
      IsSSI1Seq L τ ε K S J u ω →
      cellInner (u 0) (oneCellGrid N) = cellInner u_star (oneCellGrid N) →
      ‖toReduced (u 0 - u_star)‖ < η →
      ∀ n : ℕ, ‖toReduced (u n - u_star)‖ < δ := by
  have hβ_pos : 0 < β := hβ.pos
  have hS_pos : 0 < S := lt_of_lt_of_le (half_pos hβ_pos) hS
  set G := truncReducedEnergy L ε K J u_star
  set y_star := toReduced u_star
  have hcd1 : ContDiff ℝ 1 G :=
    (contDiff_truncReducedEnergy L ε hK J u_star).of_le (by decide)
  have hLoj := satisfiesLojasiewiczAt_of_isSemialgebraicMap hcd1
    (isSemialgebraicMap_truncReducedEnergy L ε K J u_star) y_star
  have hh_sq_pos : 0 < gridStep L N ^ 2 := sq_pos_of_pos (gridStep_pos hL N)
  obtain ⟨c_K, hc_K⟩ := truncDiscreteEnergy_ge_half_l2Norm_sq L ε hK hJ_nn
  set G_low : ℝ := -(c_K * L ^ 2) / gridStep L N ^ 2
  have hG_low : ∀ V : EuclideanSpace ℝ (Fin (reducedDim N)), G_low ≤ G V := by
    intro V
    set v := fromReduced u_star V
    have hmv : cellInner v (oneCellGrid N) = cellInner u_star (oneCellGrid N) :=
      cellInner_fromReduced_oneCellGrid u_star V
    have hlow_v := hc_K v
    rw [truncDiscreteEnergy_eq_gridStep_sq_mul_truncReducedEnergy L ε K J hmv,
      toReduced_fromReduced] at hlow_v
    have hnn_l2 : 0 ≤ (1 / 2 : ℝ) * l2Norm L v ^ 2 := by positivity
    exact (div_le_iff₀ hh_sq_pos).mpr (by dsimp only [G] at hlow_v ⊢; linarith)
  have hmin_y :
      ∀ V : EuclideanSpace ℝ (Fin (reducedDim N)), ‖V - y_star‖ < r₀ → G y_star ≤ G V := by
    intro V hV
    set v := fromReduced u_star V
    have hmv : cellInner v (oneCellGrid N) = cellInner u_star (oneCellGrid N) :=
      cellInner_fromReduced_oneCellGrid u_star V
    have he := hloc_min v hmv (by simpa [v, y_star, toReduced_sub, toReduced_fromReduced] using hV)
    rw [truncDiscreteEnergy_eq_gridStep_sq_mul_truncReducedEnergy L ε K J rfl,
      truncDiscreteEnergy_eq_gridStep_sq_mul_truncReducedEnergy L ε K J hmv,
      toReduced_fromReduced] at he
    exact le_of_mul_le_mul_left he hh_sq_pos
  obtain ⟨c_min, _, C_inv, hc_min, _, hC_inv, hspec⟩ := exists_invNegLaplacian_spectral_bounds hL N
  set M_ratio := gridStep L N ^ 2 * (C_inv + (β + S)) / c_min
  obtain ⟨B_step, hB, η, hη, hstab⟩ := uniform_lyapunov_stability_of_localMin_lojasiewicz
    hcd1.continuous hG_low hLoj hr₀ hmin_y (by positivity : 0 < M_ratio) hδ
  set τ₀ := min (1 : ℝ) (c_min * B_step ^ 2 / gridStep L N ^ 2)
  have hτ₀_pos : 0 < τ₀ := lt_min zero_lt_one (by positivity)
  refine ⟨τ₀, hτ₀_pos, η, hη, fun τ u ω hτ hτ_le hseq hm0 h0 n ↦ ?_⟩
  have hτ_le1 : τ ≤ 1 := le_trans hτ_le (min_le_left _ _)
  have hτ_le_B : τ ≤ c_min * B_step ^ 2 / gridStep L N ^ 2 := le_trans hτ_le (min_le_right _ _)
  have hmass : ∀ k, cellInner (u k) (oneCellGrid N) = cellInner u_star (oneCellGrid N) := fun k ↦
    (hseq.mass_conservation hL hτ k).trans hm0
  set Y : ℕ → EuclideanSpace ℝ (Fin (reducedDim N)) := fun k ↦ toReduced (u k)
  set c₂ := c_min / (τ * gridStep L N ^ 2)
  set c₃ := C_inv / τ + β + S
  have hratio : c₃ / c₂ ≤ M_ratio := by
    have h1 : c₃ / c₂ = gridStep L N ^ 2 * (C_inv + τ * (β + S)) / c_min := by
      dsimp only [c₂, c₃]; field_simp [hτ.ne', hh_sq_pos.ne', hc_min.ne']; ring
    rw [h1]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith [hβ_pos, hS_pos]) hh_sq_pos.le) hc_min.le
  have hstep_c : 1 / c₂ ≤ B_step ^ 2 := by
    have h1 : 1 / c₂ = τ * gridStep L N ^ 2 / c_min := by
      dsimp only [c₂]; field_simp [hτ.ne', hh_sq_pos.ne', hc_min.ne']
    rw [h1]
    have h2 : τ * gridStep L N ^ 2 ≤ c_min * B_step ^ 2 :=
      (le_div_iff₀ hh_sq_pos).mp hτ_le_B
    exact (div_le_iff₀ hc_min).mpr (by linarith)
  have hω_proj : ∀ k : ℕ,
      (zeroMeanProj N (ω (k + 1))).1 = -(1 / τ) • invNegLaplacian L hL (u (k + 1) - u k) :=
    fun k ↦ zeroMeanProj_eq_neg_inv_tau_invNegLaplacian hL
      (mem_zeroMeanSubspace_iff.mpr ((hseq.step k).mass_conservation hL hτ).1)
      (hseq.step k).lap_eq
  have hH1 : ∀ k, G (Y k) - G (Y (k + 1)) ≥ c₂ * ‖Y (k + 1) - Y k‖ ^ 2 := fun k ↦ by
    have hdiff_mem : u (k + 1) - u k ∈ zeroMeanSubspace N :=
      mem_zeroMeanSubspace_iff.mpr ((hseq.step k).mass_conservation hL hτ).1
    have hd := (hseq.step k).energy_dissipation hK hτ hβ hS hJ_nn hJ_even
    have hh1_ω : τ * h1SemiNorm L (ω (k + 1)) ^ 2 =
        (1 / τ) * hMinus1Norm L hL (u (k + 1) - u k) ^ 2 := by
      have hgrad_proj : h1SemiNorm L (ω (k + 1)) ^ 2 =
          h1SemiNorm L (zeroMeanProj N (ω (k + 1))).1 ^ 2 := by
        rw [h1SemiNorm_sq_eq_neg_laplacian, h1SemiNorm_sq_eq_neg_laplacian, laplacianH_zeroMeanProj,
          cellInner_comm, cellInner_zeroMeanProj_right _ (negLaplacian_mem_zeroMeanSubspace _ _),
          cellInner_comm]
      rw [hgrad_proj, hω_proj k, h1SemiNorm_sq,
        hMinus1Norm_sq_eq_h1SemiNorm_invNegLaplacian L hL hdiff_mem, h1SemiNorm_sq]
      have hsmul_grad : gradInner L (-(1 / τ) • invNegLaplacian L hL (u (k + 1) - u k))
          (-(1 / τ) • invNegLaplacian L hL (u (k + 1) - u k)) =
          (1 / τ ^ 2) * gradInner L (invNegLaplacian L hL (u (k + 1) - u k))
            (invNegLaplacian L hL (u (k + 1) - u k)) := by
        simp only [gradInner_def, edgeXInner_eq_sum, edgeYInner_eq_sum, gradX_apply, gradY_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hsmul_grad]; field_simp [hτ.ne']
    rw [hh1_ω, truncDiscreteEnergy_eq_gridStep_sq_mul_truncReducedEnergy L ε K J (hmass (k + 1)),
      truncDiscreteEnergy_eq_gridStep_sq_mul_truncReducedEnergy L ε K J (hmass k)] at hd
    have hsp : c_min * ‖Y (k + 1) - Y k‖ ^ 2 ≤ hMinus1Norm L hL (u (k + 1) - u k) ^ 2 := by
      simpa only [Y, toReduced_sub] using (hspec (u (k + 1) - u k) hdiff_mem).1
    have hmul := mul_le_mul_of_nonneg_left hsp (one_div_pos.mpr hτ).le
    have hmul_eq : (1 / τ) * (c_min * ‖Y (k + 1) - Y k‖ ^ 2) =
        (c_min / τ) * ‖Y (k + 1) - Y k‖ ^ 2 := by ring
    rw [hmul_eq] at hmul
    have hdiv := (div_le_iff₀ hh_sq_pos).mpr (show
      (c_min / τ) * ‖Y (k + 1) - Y k‖ ^ 2 ≤
        (G (Y k) - G (Y (k + 1))) * gridStep L N ^ 2 by dsimp only [G, Y] at hd ⊢; linarith)
    calc G (Y k) - G (Y (k + 1))
        ≥ (c_min / τ) * ‖Y (k + 1) - Y k‖ ^ 2 / gridStep L N ^ 2 := hdiv
      _ = c₂ * ‖Y (k + 1) - Y k‖ ^ 2 := by dsimp only [c₂]; ring
  have hH2 : ∀ k, ‖gradient G (Y (k + 1))‖ ≤ c₃ * ‖Y (k + 1) - Y k‖ := fun k ↦ by
    set δk := u (k + 1) - u k
    have hδ_mem : δk ∈ zeroMeanSubspace N :=
      mem_zeroMeanSubspace_iff.mpr ((hseq.step k).mass_conservation hL hτ).1
    dsimp only [G]
    rw [gradient_truncReducedEnergy L ε hK hJ_even u_star (Y (k + 1)),
      fromReduced_toReduced_of_mass_eq (hmass (k + 1))]
    set dF : CellGrid N := fun p ↦ truncPotentialDeriv K (u (k + 1) p) -
      truncPotentialDeriv K (u k p)
    have hchem_eq : truncChemPotential L ε K J (u (k + 1)) = ω (k + 1) + dF - S • δk := by
      rw [(hseq.step k).pot_eq]; funext p
      simp only [truncChemPotential_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        dF, δk]; ring
    rw [hchem_eq, toReduced_sub, toReduced_add, toReduced_smul]
    have hto_ω : toReduced (ω (k + 1)) = (-(1 / τ)) • toReduced (invNegLaplacian L hL δk) := by
      rw [← toReduced_zeroMeanProj (ω (k + 1)), hω_proj k, toReduced_smul]
    have hb1 : ‖toReduced (ω (k + 1))‖ ≤ (C_inv / τ) * ‖Y (k + 1) - Y k‖ := by
      rw [hto_ω, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hτ)]
      have hb := (hspec δk hδ_mem).2.2
      have hY_sub : toReduced δk = Y (k + 1) - Y k := toReduced_sub _ _
      rw [hY_sub] at hb
      calc (1 / τ) * ‖toReduced (invNegLaplacian L hL δk)‖
          ≤ (1 / τ) * (C_inv * ‖Y (k + 1) - Y k‖) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (C_inv / τ) * ‖Y (k + 1) - Y k‖ := by ring
    have hb2 : ‖toReduced dF‖ ≤ β * ‖Y (k + 1) - Y k‖ := by
      have hsq : ‖toReduced dF‖ ^ 2 ≤ (β * ‖Y (k + 1) - Y k‖) ^ 2 := by
        calc ‖toReduced dF‖ ^ 2 ≤ cellInner dF dF := norm_sq_toReduced_le_cellInner dF
          _ = ∑ p, (dF p) ^ 2 := by simp [cellInner_def, sq]
          _ ≤ ∑ p, (β * |δk p|) ^ 2 := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              have hlip := hβ.abs_deriv_sub_le (u (k + 1) p) (u k p)
              rw [deriv_truncPotential hK, deriv_truncPotential hK] at hlip
              rw [← sq_abs (dF p)]
              exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hlip
          _ = β ^ 2 * cellInner δk δk := by
              rw [cellInner_def, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [mul_pow, sq_abs]; ring
          _ = (β * ‖Y (k + 1) - Y k‖) ^ 2 := by
              rw [← norm_sq_toReduced_of_mem_zeroMeanSubspace hδ_mem, toReduced_sub]; ring
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hβ_pos.le (norm_nonneg _))).mp hsq
    have hb3 : ‖S • toReduced δk‖ = S * ‖Y (k + 1) - Y k‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hS_pos, toReduced_sub]
    have htri1 := norm_sub_le (toReduced (ω (k + 1)) + toReduced dF) (S • toReduced δk)
    have htri2 := norm_add_le (toReduced (ω (k + 1))) (toReduced dF)
    dsimp only [c₃]
    linarith
  have hres := hstab Y c₂ c₃ (by positivity) (by positivity) hratio hstep_c hH1 hH2
    (by simpa only [Y, y_star, toReduced_sub] using h0) n
  simpa only [Y, y_star, toReduced_sub] using hres

end

end Papers.arxiv_2509_10180
