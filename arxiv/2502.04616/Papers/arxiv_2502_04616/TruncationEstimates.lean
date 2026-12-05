module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, Rihui Lan,
   Shusen Xie, "Energy Dissipation Law and Maximum Bound Principle-Preserving Linear BDF2
   Schemes with Variable Steps for the Allen–Cahn Equation", arXiv:2502.04616,
   https://arxiv.org/abs/2502.04616, DOI: https://doi.org/10.1007/s10915-025-03077-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04616.ErrorEstimates

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Predictor Estimates, Error Equations, and Truncation Error Bounds

This module formalizes the BDF1 predictor error estimates Lemma \ref{lem:estihat}
(Appendix \ref{App:B}), the coupled phase/SAV error equations \eqref{ErrR_3}--\eqref{ErrR_4},
and the truncation error bounds \eqref{Errh_1}, \eqref{Trun_11}, and \eqref{ErrT_21} for
`arXiv:2502.04616`.

## Main declarations

- `truncErr1`, `truncErr1_linfty_le` (\eqref{Errh_1}, \eqref{Trun_11}).
- `ePhiHat_step_eq`, `estihat_l2_bound`, `estihat_linfty_bound`
  (\eqref{Errh_2}, \label{lem:estihat}, Appendix \ref{App:B}).
- `truncErr2`, `truncErr3`, `ePhi_step_eq`, `eR_step_eq`,
  `truncErr2_linfty_le`, `truncErr3_abs_le` (\eqref{ErrR_3}, \eqref{ErrR_4}, \eqref{ErrT_21}).

## Source correspondence

- `Linear_BDF2_sESAV.AllenCahn.tex:778-807, 1246-1285`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_04616

open scoped BigOperators Matrix

/-! ### 1. BDF1 Predictor Error Equation and Lemma \ref{lem:estihat} (Appendix \ref{App:B}) -/

section PredictorAndTruncation1

/-- Forward temporal difference quotient bound
$|(\phi(t_n) - \phi(t_{n-1})) / \tau_n - \partial_t \phi(t_n)| \le \frac{M_{t,2}}{2} \tau_n$. -/
private lemma backward_euler_temporal_trunc_le {g g' g'' : ℝ → ℝ} {t₀ t₁ M₂ : ℝ}
    (hlt : t₀ < t₁)
    (hg : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt g' (g'' t) t)
    (hM₂ : ∀ t ∈ Set.Icc t₀ t₁, |g'' t| ≤ M₂) :
    |(g t₁ - g t₀) / (t₁ - t₀) - g' t₁| ≤ (M₂ / 2) * (t₁ - t₀) := by
  have hdt : 0 < t₁ - t₀ := sub_pos.mpr hlt
  let w : ℝ → ℝ := fun s ↦ g s - g t₁ + g' t₁ * (t₁ - s)
  let w' : ℝ → ℝ := fun s ↦ g' s - g' t₁
  have hw_deriv : ∀ s ∈ Set.Icc t₀ t₁, HasDerivWithinAt w (w' s) (Set.Icc t₀ t₁) s := fun s hs ↦ by
    have h1 : HasDerivWithinAt g (g' s) (Set.Icc t₀ t₁) s := (hg s hs).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun x ↦ g' t₁ * (t₁ - x)) (-g' t₁) (Set.Icc t₀ t₁) s := by
      have hsub : HasDerivAt (fun x ↦ t₁ - x) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub t₁
      exact ((hsub.const_mul (g' t₁)).hasDerivWithinAt).congr_deriv (by ring)
    have h12 := (h1.sub_const (g t₁)).add h2
    exact h12.congr_deriv (by ring)
  have hquad_pos : ∀ (sgn : ℝ), |sgn| ≤ 1 →
      sgn * (g t₀ - g t₁ + g' t₁ * (t₁ - t₀)) ≤ (M₂ / 2) * (t₁ - t₀) ^ 2 := by
    intro sgn hsgn
    let q : ℝ → ℝ := fun s ↦ (M₂ / 2) * (t₁ - s) ^ 2 - sgn * (g s - g t₁ + g' t₁ * (t₁ - s))
    let q' : ℝ → ℝ := fun s ↦ -M₂ * (t₁ - s) - sgn * (g' s - g' t₁)
    have hq_deriv : ∀ s ∈ Set.Icc t₀ t₁, HasDerivWithinAt q (q' s) (Set.Icc t₀ t₁) s :=
      fun s hs ↦ by
        have hpow : HasDerivWithinAt (fun x ↦ (M₂ / 2) * (t₁ - x) ^ 2)
            (-M₂ * (t₁ - s)) (Set.Icc t₀ t₁) s := by
          have hsub : HasDerivAt (fun x ↦ t₁ - x) (-1) s := by
            simpa using (hasDerivAt_id s).const_sub t₁
          exact (((hsub.pow 2).const_mul (M₂ / 2)).hasDerivWithinAt).congr_deriv (by ring)
        exact hpow.sub ((hw_deriv s hs).const_mul sgn)
    have hq_anti : ∀ s ∈ Set.Ioo t₀ t₁, q' s ≤ 0 := fun s hs ↦ by
      have hg'_cont : ContinuousOn g' (Set.Icc s t₁) := fun t ht ↦
        (hg' t ⟨hs.1.le.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g' g'' hs.2 hg'_cont
        fun t ht ↦ hg' t ⟨hs.1.le.trans ht.1.le, ht.2.le⟩
      have hdiff : g' t₁ - g' s = g'' c * (t₁ - s) := by
        rw [hsl, div_mul_cancel₀ _ (sub_pos.mpr hs.2).ne']
      have hbound : |sgn * (g' s - g' t₁)| ≤ M₂ * (t₁ - s) := by
        rw [abs_mul, abs_sub_comm (g' s), hdiff, abs_mul, abs_of_pos (sub_pos.mpr hs.2)]
        have hts_nn : 0 ≤ t₁ - s := (sub_pos.mpr hs.2).le
        have hM2_nn : 0 ≤ M₂ :=
          (abs_nonneg _).trans (hM₂ c ⟨hs.1.le.trans hc.1.le, hc.2.le⟩)
        calc |sgn| * (|g'' c| * (t₁ - s))
            ≤ 1 * (M₂ * (t₁ - s)) :=
              mul_le_mul hsgn (mul_le_mul_of_nonneg_right
                (hM₂ c ⟨hs.1.le.trans hc.1.le, hc.2.le⟩) hts_nn)
                (mul_nonneg (abs_nonneg _) hts_nn) zero_le_one
          _ = M₂ * (t₁ - s) := one_mul _
      dsimp [q']; linarith [(abs_le.mp hbound).1]
    have hq_antitone : AntitoneOn q (Set.Icc t₀ t₁) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁)
        (fun s hs ↦ (hq_deriv s hs).continuousWithinAt)
        (fun s hs ↦ (hq_deriv s (interior_subset hs)).mono interior_subset)
        (by rw [interior_Icc]; exact hq_anti)
    have hle : q t₁ ≤ q t₀ :=
      hq_antitone (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt.le
    have hqt1 : q t₁ = 0 := by simp [q]
    dsimp [q] at hle hqt1; linarith
  have habs_w : |g t₀ - g t₁ + g' t₁ * (t₁ - t₀)| ≤ (M₂ / 2) * (t₁ - t₀) ^ 2 :=
    abs_le.mpr ⟨by linarith [hquad_pos (-1) (by norm_num)], by linarith [hquad_pos 1 (by norm_num)]⟩
  have hdiv : |(g t₁ - g t₀) / (t₁ - t₀) - g' t₁| =
      |g t₀ - g t₁ + g' t₁ * (t₁ - t₀)| / (t₁ - t₀) := by
    rw [show (g t₁ - g t₀) / (t₁ - t₀) - g' t₁ =
        -(g t₀ - g t₁ + g' t₁ * (t₁ - t₀)) / (t₁ - t₀) by field_simp [hdt.ne']; ring,
      abs_div, abs_neg, abs_of_pos hdt]
  rw [hdiv, div_le_iff₀ hdt]
  exact habs_w.trans_eq (by ring)

/-- Local truncation error $T_1^n$ in \eqref{Errh_1} for the BDF1 predictor:
$T_1^n = \mathcal{D}_1 \phi(t_n) - \varepsilon^2 \Delta_h \phi(t_n) - f(\phi(t_{n-1})) +
\kappa (\phi(t_n) - \phi(t_{n-1}))$. -/
noncomputable def truncErr1 (P : TemporalPartition) (ε h κ : ℝ) {M : ℕ} [NeZero M]
    (f : ℝ → ℝ) (ϕExact : ℝ → ℝ × ℝ → ℝ) (n : ℕ) : GridFunc M :=
  bdf1Diff P (fun k ↦ gridSample h ϕExact (P.time k)) n -
    ε ^ 2 • (discreteLaplacian2D M h *ᵥ
      gridSample h ϕExact (P.time n)) -
    (f ∘ gridSample h ϕExact (P.time (n - 1))) +
    κ • (gridSample h ϕExact (P.time n) -
      gridSample h ϕExact (P.time (n - 1)))

theorem truncErr1_def (P : TemporalPartition) (ε h κ : ℝ) {M : ℕ} [NeZero M]
    (f : ℝ → ℝ) (ϕExact : ℝ → ℝ × ℝ → ℝ) (n : ℕ) :
    truncErr1 P ε h κ f ϕExact n =
      bdf1Diff P (fun k ↦ gridSample h ϕExact (P.time k)) n -
        ε ^ 2 • (discreteLaplacian2D M h *ᵥ
          gridSample h ϕExact (P.time n)) -
        (f ∘ gridSample h ϕExact (P.time (n - 1))) +
        κ • (gridSample h ϕExact (P.time n) -
          gridSample h ϕExact (P.time (n - 1))) := by rfl

/-- Predictor error equation \eqref{Errh_2}:
$(1 + \kappa \tau_n) \hat{e}_\phi^n - \tau_n \varepsilon^2 \Delta_h \hat{e}_\phi^n =
(1 + \kappa \tau_n) e_\phi^{n-1} + \tau_n (f(\phi(t_{n-1})) - f(\phi^{n-1})) + \tau_n T_1^n$. -/
theorem ePhiHat_step_eq (P : TemporalPartition) {ε h κ : ℝ} {M : ℕ} [NeZero M]
    (f : ℝ → ℝ) (ϕExact : ℝ → ℝ × ℝ → ℝ) (ϕ ϕHat : ℕ → GridFunc M) {n : ℕ} (hn : 1 ≤ n)
    (hpred : IsBDF1PredictorStep M h ε κ f (P.τ n) (ϕ (n - 1)) (ϕHat n)) :
    ((1 + κ * P.τ n) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        (P.τ n * ε ^ 2) • discreteLaplacian2D M h) *ᵥ ePhiHat P h ϕExact ϕHat n =
      (1 + κ * P.τ n) • ePhi P h ϕExact ϕ (n - 1) +
        P.τ n • (f ∘ gridSample h ϕExact (P.time (n - 1)) - f ∘ ϕ (n - 1)) +
        P.τ n • truncErr1 P ε h κ f ϕExact n := by
  have hτn : P.τ n ≠ 0 := (P.τ_pos n hn).ne'
  rw [isBDF1PredictorStep_def] at hpred
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ePhiHat_def, Matrix.mulVec_sub, ePhi_def, truncErr1_def, bdf1Diff_apply]
  ext p
  have hp := congrFun hpred p
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hp ⊢
  have hp' : P.τ n * ((1 / P.τ n) * (ϕHat n p - ϕ (n - 1) p)) =
      P.τ n * (ε ^ 2 * (discreteLaplacian2D M h *ᵥ ϕHat n) p + f (ϕ (n - 1) p) -
        κ * (ϕHat n p - ϕ (n - 1) p)) := congrArg (P.τ n * ·) hp
  have h1 : P.τ n * ((1 / P.τ n) * (ϕHat n p - ϕ (n - 1) p)) = ϕHat n p - ϕ (n - 1) p := by
    field_simp [hτn]
  rw [h1] at hp'
  calc (1 + κ * P.τ n) *
          (gridSample h ϕExact (P.time n) p - ϕHat n p) -
        P.τ n * ε ^ 2 * ((discreteLaplacian2D M h *ᵥ
          gridSample h ϕExact (P.time n)) p -
          (discreteLaplacian2D M h *ᵥ ϕHat n) p)
      = (1 + κ * P.τ n) * (gridSample h ϕExact (P.time n) p -
            gridSample h ϕExact (P.time (n - 1)) p) -
          P.τ n * ε ^ 2 * (discreteLaplacian2D M h *ᵥ
            gridSample h ϕExact (P.time n)) p -
          ((ϕHat n p - ϕ (n - 1) p) - P.τ n * ε ^ 2 * (discreteLaplacian2D M h *ᵥ ϕHat n) p +
            κ * P.τ n * (ϕHat n p - ϕ (n - 1) p)) +
          (1 + κ * P.τ n) *
            (gridSample h ϕExact (P.time (n - 1)) p - ϕ (n - 1) p) := by
          ring
    _ = (1 + κ * P.τ n) * (gridSample h ϕExact (P.time n) p -
            gridSample h ϕExact (P.time (n - 1)) p) -
          P.τ n * ε ^ 2 * (discreteLaplacian2D M h *ᵥ
            gridSample h ϕExact (P.time n)) p -
          P.τ n * f (ϕ (n - 1) p) +
          (1 + κ * P.τ n) *
            (gridSample h ϕExact (P.time (n - 1)) p - ϕ (n - 1) p) := by
          linarith [hp']
    _ = _ := by
          simp only [mul_add, mul_sub]
          have hτ2 : P.τ n * (1 / P.τ n * gridSample h ϕExact (P.time n) p) -
              P.τ n * (1 / P.τ n * gridSample h ϕExact (P.time (n - 1)) p) =
              gridSample h ϕExact (P.time n) p -
                gridSample h ϕExact (P.time (n - 1)) p := by
            field_simp [hτn]
          linarith [hτ2]

/-- Uniform local truncation error bound \eqref{Trun_11}:
$\|T_1^n\|_\infty \le (\frac{1}{2} M_{t,2} + (\overline{K} + \kappa) M_{t,1}) \tau_n +
(\frac{1}{6} \varepsilon^2 M_{x,4}) h^2$. -/
theorem truncErr1_linfty_le {L T ε : ℝ} {f f' : ℝ → ℝ} {β Kbar : ℝ}
    (D : ContinuousAllenCahnPredData L T ε f f' β Kbar)
    (P : TemporalPartition) {h κ : ℝ} {M N : ℕ} [NeZero M]
    (hh : 0 < h) (hLM : L = (M : ℝ) * h) (hTN : P.time N ≤ T)
    (hκ : 0 ≤ κ) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    linftyNorm (truncErr1 (M := M) P ε h κ f D.ϕ n) ≤
      (D.M_t2 / 2 + (Kbar + κ) * D.M_t1) * P.τ n + (ε ^ 2 * D.M_x4 / 6) * h ^ 2 := by
  refine linftyNorm_le_iff.mpr fun ⟨i, j⟩ ↦ ?_
  let x : ℝ := (i.val : ℝ) * h
  let y : ℝ := (j.val : ℝ) * h
  have ht0 := time_mem_Icc_T P (by omega : n - 1 ≤ N) hTN
  have ht1 := time_mem_Icc_T P hnN hTN
  have hsn : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
  have ht_eq : P.time n = P.time (n - 1) + P.τ n := by
    calc P.time n = P.time ((n - 1) + 1) := by rw [hsn]
      _ = P.time (n - 1) + P.τ ((n - 1) + 1) := P.time_succ (n - 1)
      _ = P.time (n - 1) + P.τ n := by rw [hsn]
  have hlt : P.time (n - 1) < P.time n := by linarith [P.τ_pos n hn1]
  have ht_diff : P.time n - P.time (n - 1) = P.τ n := by linarith
  have htemp : |(D.ϕ (P.time n) (x, y) - D.ϕ (P.time (n - 1)) (x, y)) / P.τ n -
      D.ϕt (P.time n) (x, y)| ≤ (D.M_t2 / 2) * P.τ n := by
    rw [← ht_diff]
    exact backward_euler_temporal_trunc_le hlt
      (fun t ht ↦ D.hasDeriv_t x y t ⟨ht0.1.trans ht.1, ht.2.trans ht1.2⟩)
      (fun t ht ↦ D.hasDeriv_tt x y t ⟨ht0.1.trans ht.1, ht.2.trans ht1.2⟩)
      (fun t ht ↦ (D.t12_bounds t ⟨ht0.1.trans ht.1, ht.2.trans ht1.2⟩ x y).2)
  have hlap := periodic_laplacian_truncation_le hh hLM (D.ϕ (P.time n))
    (D.per_x (P.time n)) (D.per_y (P.time n))
    (D.contDiff_x (P.time n)) (D.contDiff_y (P.time n))
    (fun a ha b hb ↦ (D.x4_bounds (P.time n) ht1 a ha b hb).1)
    (fun a ha b hb ↦ (D.x4_bounds (P.time n) ht1 a ha b hb).2) i j
  dsimp only at hlap
  have hphi_diff : |D.ϕ (P.time n) (x, y) - D.ϕ (P.time (n - 1)) (x, y)| ≤ D.M_t1 * P.τ n := by
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht ↦ (D.hasDeriv_t x y t ⟨ht0.1.trans ht.1, ht.2.trans ht1.2⟩).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs]
        exact (D.t12_bounds t ⟨ht0.1.trans ht.1, ht.2.le.trans ht1.2⟩ x y).1)
      (P.time n) (Set.right_mem_Icc.mpr hlt.le)
    simpa only [Real.norm_eq_abs, ht_diff] using hmvt
  have hf_diff : |f (D.ϕ (P.time n) (x, y)) - f (D.ϕ (P.time (n - 1)) (x, y))| ≤
      Kbar * (D.M_t1 * P.τ n) := by
    have hmvt : ∀ a b, a ∈ Set.Icc (-β) β → b ∈ Set.Icc (-β) β → a ≤ b →
        |f b - f a| ≤ Kbar * |b - a| := by
      intro a b ha hb hab
      rcases eq_or_lt_of_le hab with rfl | hlt'
      · simp
      · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hlt'
          (D.f_cont.mono (Set.Icc_subset_Icc ha.1 hb.2))
          fun z hz ↦ D.f_deriv z ⟨ha.1.trans hz.1.le, hz.2.le.trans hb.2⟩
        have hfc := D.f_deriv_bound c ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩
        rw [hsl, abs_div, abs_of_pos (sub_pos.mpr hlt'), div_le_iff₀ (sub_pos.mpr hlt')] at hfc
        rwa [abs_of_pos (sub_pos.mpr hlt')]
    have h1 := abs_le.mp (D.mbp_bound (P.time n) ht1 x y)
    have h0 := abs_le.mp (D.mbp_bound (P.time (n - 1)) ht0 x y)
    have hlip : |f (D.ϕ (P.time n) (x, y)) - f (D.ϕ (P.time (n - 1)) (x, y))| ≤
        Kbar * |D.ϕ (P.time n) (x, y) - D.ϕ (P.time (n - 1)) (x, y)| := by
      rcases le_total (D.ϕ (P.time (n - 1)) (x, y)) (D.ϕ (P.time n) (x, y)) with hle | hle
      · exact hmvt _ _ h0 h1 hle
      · rw [abs_sub_comm (f _), abs_sub_comm (D.ϕ _ _)]; exact hmvt _ _ h1 h0 hle
    exact hlip.trans (mul_le_mul_of_nonneg_left hphi_diff D.hKbar)
  have hpde := D.pde (P.time n) ht1 x y
  have hval :
      truncErr1 P ε h κ f D.ϕ n (i, j) =
        ((D.ϕ (P.time n) (x, y) - D.ϕ (P.time (n - 1)) (x, y)) / P.τ n -
            D.ϕt (P.time n) (x, y)) -
          ε ^ 2 * ((discreteLaplacian2D M h *ᵥ
              (fun p ↦ D.ϕ (P.time n) ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h))) (i, j) -
            (iteratedDeriv 2 (fun t ↦ D.ϕ (P.time n) (t, y)) x +
              iteratedDeriv 2 (fun t ↦ D.ϕ (P.time n) (x, t)) y)) +
          (f (D.ϕ (P.time n) (x, y)) - f (D.ϕ (P.time (n - 1)) (x, y))) +
          κ * (D.ϕ (P.time n) (x, y) - D.ϕ (P.time (n - 1)) (x, y)) := by
    rw [truncErr1_def]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      bdf1Diff_apply, gridSample_def]
    dsimp only [x, y]
    rw [hpde]
    ring
  rw [hval]
  calc |((D.ϕ (P.time n) (x, y) - D.ϕ (P.time (n - 1)) (x, y)) / P.τ n - D.ϕt (P.time n) (x, y)) -
          ε ^ 2 * ((discreteLaplacian2D M h *ᵥ
              (fun p ↦ D.ϕ (P.time n) ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h))) (i, j) -
            (iteratedDeriv 2 (fun t ↦ D.ϕ (P.time n) (t, y)) x +
              iteratedDeriv 2 (fun t ↦ D.ϕ (P.time n) (x, t)) y)) +
          (f (D.ϕ (P.time n) (x, y)) - f (D.ϕ (P.time (n - 1)) (x, y))) +
          κ * (D.ϕ (P.time n) (x, y) - D.ϕ (P.time (n - 1)) (x, y))|
      ≤ |(D.ϕ (P.time n) (x, y) - D.ϕ (P.time (n - 1)) (x, y)) / P.τ n - D.ϕt (P.time n) (x, y)| +
          ε ^ 2 * |(discreteLaplacian2D M h *ᵥ
              (fun p ↦ D.ϕ (P.time n) ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h))) (i, j) -
            (iteratedDeriv 2 (fun t ↦ D.ϕ (P.time n) (t, y)) x +
              iteratedDeriv 2 (fun t ↦ D.ϕ (P.time n) (x, t)) y)| +
          |f (D.ϕ (P.time n) (x, y)) - f (D.ϕ (P.time (n - 1)) (x, y))| +
          κ * |D.ϕ (P.time n) (x, y) - D.ϕ (P.time (n - 1)) (x, y)| := by
        have ha1 := abs_add_le
          (((D.ϕ (P.time n) (x, y) - D.ϕ (P.time (n - 1)) (x, y)) / P.τ n -
              D.ϕt (P.time n) (x, y)) -
            ε ^ 2 * ((discreteLaplacian2D M h *ᵥ
                (fun p ↦ D.ϕ (P.time n) ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h))) (i, j) -
              (iteratedDeriv 2 (fun t ↦ D.ϕ (P.time n) (t, y)) x +
                iteratedDeriv 2 (fun t ↦ D.ϕ (P.time n) (x, t)) y)) +
            (f (D.ϕ (P.time n) (x, y)) - f (D.ϕ (P.time (n - 1)) (x, y))))
          (κ * (D.ϕ (P.time n) (x, y) - D.ϕ (P.time (n - 1)) (x, y)))
        have ha2 := abs_add_le
          (((D.ϕ (P.time n) (x, y) - D.ϕ (P.time (n - 1)) (x, y)) / P.τ n -
              D.ϕt (P.time n) (x, y)) -
            ε ^ 2 * ((discreteLaplacian2D M h *ᵥ
                (fun p ↦ D.ϕ (P.time n) ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h))) (i, j) -
              (iteratedDeriv 2 (fun t ↦ D.ϕ (P.time n) (t, y)) x +
                iteratedDeriv 2 (fun t ↦ D.ϕ (P.time n) (x, t)) y)))
          (f (D.ϕ (P.time n) (x, y)) - f (D.ϕ (P.time (n - 1)) (x, y)))
        have ha3 := abs_sub
          ((D.ϕ (P.time n) (x, y) - D.ϕ (P.time (n - 1)) (x, y)) / P.τ n - D.ϕt (P.time n) (x, y))
          (ε ^ 2 * ((discreteLaplacian2D M h *ᵥ
              (fun p ↦ D.ϕ (P.time n) ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h))) (i, j) -
            (iteratedDeriv 2 (fun t ↦ D.ϕ (P.time n) (t, y)) x +
              iteratedDeriv 2 (fun t ↦ D.ϕ (P.time n) (x, t)) y)))
        rw [abs_mul, abs_of_nonneg (sq_nonneg ε)] at ha3
        rw [abs_mul, abs_of_nonneg hκ] at ha1
        linarith
    _ ≤ (D.M_t2 / 2) * P.τ n + ε ^ 2 * ((D.M_x4 / 6) * h ^ 2) + Kbar * (D.M_t1 * P.τ n) +
          κ * (D.M_t1 * P.τ n) :=
        add_le_add (add_le_add (add_le_add htemp
          (mul_le_mul_of_nonneg_left hlap (sq_nonneg ε))) hf_diff)
          (mul_le_mul_of_nonneg_left hphi_diff hκ)
    _ = (D.M_t2 / 2 + (Kbar + κ) * D.M_t1) * P.τ n + (ε ^ 2 * D.M_x4 / 6) * h ^ 2 := by ring

private lemma f_grid_diff_l2_le {M : ℕ} [NeZero M] {h β Kbar : ℝ}
    {f f' : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc (-β) β))
    (hf_deriv : ∀ z ∈ Set.Icc (-β) β, HasDerivAt f (f' z) z)
    (hf_bound : ∀ z ∈ Set.Icc (-β) β, |f' z| ≤ Kbar) (hKbar : 0 ≤ Kbar)
    {u v : GridFunc M} (hu : linftyNorm u ≤ β) (hv : linftyNorm v ≤ β) :
    discreteL2Norm h (f ∘ u - f ∘ v) ≤ Kbar * discreteL2Norm h (u - v) := by
  have hmvt : ∀ a b, a ∈ Set.Icc (-β) β → b ∈ Set.Icc (-β) β → a ≤ b →
      |f b - f a| ≤ Kbar * |b - a| := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (hf_cont.mono (Set.Icc_subset_Icc ha.1 hb.2))
        fun z hz ↦ hf_deriv z ⟨ha.1.trans hz.1.le, hz.2.le.trans hb.2⟩
      have hfc := hf_bound c ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩
      rw [hsl, abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at hfc
      rwa [abs_of_pos (sub_pos.mpr hlt)]
  have hpt : ∀ p, |f (u p) - f (v p)| ≤ Kbar * |u p - v p| := fun p ↦ by
    have hpu := abs_le.mp ((abs_apply_le_linftyNorm u p).trans hu)
    have hpv := abs_le.mp ((abs_apply_le_linftyNorm v p).trans hv)
    rcases le_total (v p) (u p) with hle | hle
    · exact hmvt _ _ hpv hpu hle
    · rw [abs_sub_comm (f (u p)), abs_sub_comm (u p) (v p)]
      exact hmvt _ _ hpu hpv hle
  rw [discreteL2Norm_def, discreteL2Norm_def]
  have hsqrt_k : Real.sqrt (Kbar ^ 2 * discreteInner h (u - v) (u - v)) =
      Kbar * Real.sqrt (discreteInner h (u - v) (u - v)) := by
    rw [Real.sqrt_mul (sq_nonneg Kbar), Real.sqrt_sq hKbar]
  rw [← hsqrt_k]
  refine Real.sqrt_le_sqrt ?_
  rw [discreteInner_def, discreteInner_def]
  have hsum :
      ∑ p : ZMod M × ZMod M, (f (u p) - f (v p)) * (f (u p) - f (v p)) ≤
        ∑ p : ZMod M × ZMod M, Kbar ^ 2 * ((u p - v p) * (u p - v p)) := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [← sq, ← sq_abs (f (u p) - f (v p)), ← sq, ← sq_abs (u p - v p)]
    calc |f (u p) - f (v p)| ^ 2 ≤ (Kbar * |u p - v p|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hpt p) 2
      _ = Kbar ^ 2 * |u p - v p| ^ 2 := by ring
  calc h ^ 2 * ∑ p, (f ∘ u - f ∘ v) p * (f ∘ u - f ∘ v) p
      = h ^ 2 * ∑ p, (f (u p) - f (v p)) * (f (u p) - f (v p)) := rfl
    _ ≤ h ^ 2 * ∑ p, Kbar ^ 2 * ((u p - v p) * (u p - v p)) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg h)
    _ = Kbar ^ 2 * (h ^ 2 * ∑ p, (u - v) p * (u - v) p) := by
        rw [← Finset.mul_sum]; simp only [Pi.sub_apply]; ring

private lemma f_grid_diff_linfty_le {M : ℕ} [NeZero M] {β Kbar : ℝ}
    {f f' : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc (-β) β))
    (hf_deriv : ∀ z ∈ Set.Icc (-β) β, HasDerivAt f (f' z) z)
    (hf_bound : ∀ z ∈ Set.Icc (-β) β, |f' z| ≤ Kbar)
    {u v : GridFunc M} (hu : linftyNorm u ≤ β) (hv : linftyNorm v ≤ β) :
    linftyNorm (f ∘ u - f ∘ v) ≤ Kbar * linftyNorm (u - v) := by
  refine linftyNorm_le_iff.mpr fun p ↦ ?_
  have hpu := abs_le.mp ((abs_apply_le_linftyNorm u p).trans hu)
  have hpv := abs_le.mp ((abs_apply_le_linftyNorm v p).trans hv)
  have hmvt : ∀ a b, a ∈ Set.Icc (-β) β → b ∈ Set.Icc (-β) β → a ≤ b →
      |f b - f a| ≤ Kbar * |b - a| := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (hf_cont.mono (Set.Icc_subset_Icc ha.1 hb.2))
        fun z hz ↦ hf_deriv z ⟨ha.1.trans hz.1.le, hz.2.le.trans hb.2⟩
      have hfc := hf_bound c ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩
      rw [hsl, abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at hfc
      rwa [abs_of_pos (sub_pos.mpr hlt)]
  have hle : |f (u p) - f (v p)| ≤ Kbar * |u p - v p| := by
    rcases le_total (v p) (u p) with h | h
    · exact hmvt _ _ hpv hpu h
    · rw [abs_sub_comm (f (u p)), abs_sub_comm (u p) (v p)]; exact hmvt _ _ hpu hpv h
  calc |(f ∘ u - f ∘ v) p| = |f (u p) - f (v p)| := rfl
    _ ≤ Kbar * |u p - v p| := hle
    _ ≤ Kbar * linftyNorm (u - v) :=
        mul_le_mul_of_nonneg_left (abs_apply_le_linftyNorm (u - v) p)
          ((abs_nonneg _).trans (hf_bound (u p) hpu))

/-- **Lemma `lem:estihat` (Discrete $L^2$ estimate, Appendix \ref{App:B})**:
Assuming $\|\phi^{n-1}\|_\infty \le \beta$ and $\kappa \ge 0$, we have
$\|\hat{e}_\phi^n\| \le \frac{1 + (\kappa + \overline{K}) \tau_n}{1 + \kappa \tau_n}
\|e_\phi^{n-1}\| + C \tau_n (\tau_n + h^2)$. -/
theorem estihat_l2_bound {L T ε : ℝ} {f f' : ℝ → ℝ} {β Kbar : ℝ}
    (D : ContinuousAllenCahnPredData L T ε f f' β Kbar)
    (P : TemporalPartition) {h κ : ℝ} {M N : ℕ} [NeZero M]
    (hh : 0 < h) (hLM : L = (M : ℝ) * h) (hTN : P.time N ≤ T)
    (hκ : 0 ≤ κ) (ϕ ϕHat : ℕ → GridFunc M) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hpred : IsBDF1PredictorStep M h ε κ f (P.τ n) (ϕ (n - 1)) (ϕHat n))
    (hphi_mbp : linftyNorm (ϕ (n - 1)) ≤ β) :
    let eH := ePhiHat P h D.ϕ ϕHat n
    let eP := ePhi P h D.ϕ ϕ (n - 1)
    let C_1 := max (D.M_t2 / 2 + (Kbar + κ) * D.M_t1) (ε ^ 2 * D.M_x4 / 6)
    discreteL2Norm h eH ≤
      ((1 + (κ + Kbar) * P.τ n) / (1 + κ * P.τ n)) * discreteL2Norm h eP +
        L * C_1 * P.τ n * (P.τ n + h ^ 2) := by
  intro eH eP C_1
  have hτn : 0 < P.τ n := P.τ_pos n hn1
  have h1κ : 0 < 1 + κ * P.τ n := by positivity
  have heq := ePhiHat_step_eq P f D.ϕ ϕ ϕHat hn1 hpred
  have hdot := congrArg (fun u ↦ discreteInner h u eH) heq
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    discreteInner_sub_left, discreteInner_smul_left, discreteInner_smul_left,
    discreteInner_add_left, discreteInner_add_left, discreteInner_smul_left,
    discreteInner_smul_left, discreteInner_smul_left] at hdot
  have hlap := discreteInner_laplacian_self_nonpos M h eH
  have hquad :
      (1 + κ * P.τ n) * discreteL2Norm h eH ^ 2 ≤
        (1 + κ * P.τ n) * discreteInner h eP eH +
          P.τ n * discreteInner h
            (f ∘ gridSample h D.ϕ (P.time (n - 1)) - f ∘ ϕ (n - 1)) eH +
          P.τ n * discreteInner h (truncErr1 P ε h κ f D.ϕ n) eH := by
    rw [discreteL2Norm_sq]
    have hneg : 0 ≤ -(P.τ n * ε ^ 2 * discreteInner h (discreteLaplacian2D M h *ᵥ eH) eH) := by
      have hmul : P.τ n * ε ^ 2 * discreteInner h (discreteLaplacian2D M h *ᵥ eH) eH ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hτn.le (sq_nonneg ε)) hlap
      linarith
    change (1 + κ * P.τ n) * discreteInner h eH eH -
        P.τ n * ε ^ 2 * discreteInner h (discreteLaplacian2D M h *ᵥ eH) eH =
      (1 + κ * P.τ n) * discreteInner h eP eH +
        P.τ n * discreteInner h
          (f ∘ gridSample h D.ϕ (P.time (n - 1)) - f ∘ ϕ (n - 1)) eH +
        P.τ n * discreteInner h (truncErr1 P ε h κ f D.ϕ n) eH at hdot
    linarith
  have hcs1 : discreteInner h eP eH ≤ discreteL2Norm h eP * discreteL2Norm h eH :=
    (le_abs_self _).trans (abs_discreteInner_le h eP eH)
  have ht0 := time_mem_Icc_T P (by omega : n - 1 ≤ N) hTN
  have hf_diff : discreteL2Norm h
      (f ∘ gridSample (M := M) h D.ϕ (P.time (n - 1)) - f ∘ ϕ (n - 1)) ≤
      Kbar * discreteL2Norm h eP := by
    simpa only [eP, ePhi_def] using
      f_grid_diff_l2_le (h := h) D.f_cont D.f_deriv D.f_deriv_bound D.hKbar
        (D.gridSample_mbp h ht0) hphi_mbp
  have hcs2 :
      discreteInner h
          (f ∘ gridSample h D.ϕ (P.time (n - 1)) - f ∘ ϕ (n - 1)) eH ≤
        Kbar * discreteL2Norm h eP * discreteL2Norm h eH := by
    refine ((le_abs_self _).trans (abs_discreteInner_le h _ _)).trans ?_
    exact mul_le_mul_of_nonneg_right hf_diff (discreteL2Norm_nonneg h eH)
  have hT1_l2 : discreteL2Norm h (truncErr1 (M := M) P ε h κ f D.ϕ n) ≤
      L * (C_1 * (P.τ n + h ^ 2)) := by
    have hinf := truncErr1_linfty_le D P hh hLM hTN hκ hn1 hnN
    have hle_C1 :
        (D.M_t2 / 2 + (Kbar + κ) * D.M_t1) * P.τ n + (ε ^ 2 * D.M_x4 / 6) * h ^ 2 ≤
          C_1 * (P.τ n + h ^ 2) := by
      have ha : D.M_t2 / 2 + (Kbar + κ) * D.M_t1 ≤ C_1 := le_max_left _ _
      have hb : ε ^ 2 * D.M_x4 / 6 ≤ C_1 := le_max_right _ _
      nlinarith [hτn.le, sq_nonneg h]
    calc discreteL2Norm h (truncErr1 (M := M) P ε h κ f D.ϕ n)
        ≤ (M : ℝ) * h * linftyNorm (truncErr1 (M := M) P ε h κ f D.ϕ n) :=
          discreteL2Norm_le_mul_linftyNorm hh.le _
      _ = L * linftyNorm (truncErr1 (M := M) P ε h κ f D.ϕ n) := by rw [← hLM]
      _ ≤ L * (C_1 * (P.τ n + h ^ 2)) :=
          mul_le_mul_of_nonneg_left (hinf.trans hle_C1) D.hL.le
  have hcs3 :
      discreteInner h (truncErr1 P ε h κ f D.ϕ n) eH ≤
        L * (C_1 * (P.τ n + h ^ 2)) * discreteL2Norm h eH :=
    ((le_abs_self _).trans (abs_discreteInner_le h _ _)).trans
      (mul_le_mul_of_nonneg_right hT1_l2 (discreteL2Norm_nonneg h eH))
  have hcombined :
      (1 + κ * P.τ n) * discreteL2Norm h eH ^ 2 ≤
        ((1 + (κ + Kbar) * P.τ n) * discreteL2Norm h eP +
          L * C_1 * P.τ n * (P.τ n + h ^ 2)) * discreteL2Norm h eH := by
    have h1 := mul_le_mul_of_nonneg_left hcs1 h1κ.le
    have h2 := mul_le_mul_of_nonneg_left hcs2 hτn.le
    have h3 := mul_le_mul_of_nonneg_left hcs3 hτn.le
    linarith
  by_cases heH0 : discreteL2Norm h eH = 0
  · rw [heH0]
    have hC1_nn : 0 ≤ C_1 :=
      le_max_of_le_right (div_nonneg (mul_nonneg (sq_nonneg ε) D.M_x4_nonneg) (by norm_num))
    have heP_nn := discreteL2Norm_nonneg h eP
    have hK_nn := D.hKbar
    have hL_nn := D.hL.le
    positivity
  · have heH_pos : 0 < discreteL2Norm h eH := lt_of_le_of_ne (discreteL2Norm_nonneg h eH)
      (Ne.symm heH0)
    have hdiv_norm :
        (1 + κ * P.τ n) * discreteL2Norm h eH ≤
          (1 + (κ + Kbar) * P.τ n) * discreteL2Norm h eP +
            L * C_1 * P.τ n * (P.τ n + h ^ 2) := by
      have hsq : ((1 + κ * P.τ n) * discreteL2Norm h eH) * discreteL2Norm h eH ≤
          ((1 + (κ + Kbar) * P.τ n) * discreteL2Norm h eP +
            L * C_1 * P.τ n * (P.τ n + h ^ 2)) * discreteL2Norm h eH := by
        linarith
      exact le_of_mul_le_mul_right hsq heH_pos
    have hfin := div_le_div_of_nonneg_right hdiv_norm h1κ.le
    rw [mul_div_cancel_left₀ _ h1κ.ne'] at hfin
    have hrhs_le :
        ((1 + (κ + Kbar) * P.τ n) * discreteL2Norm h eP +
            L * C_1 * P.τ n * (P.τ n + h ^ 2)) / (1 + κ * P.τ n) ≤
          ((1 + (κ + Kbar) * P.τ n) / (1 + κ * P.τ n)) * discreteL2Norm h eP +
            L * C_1 * P.τ n * (P.τ n + h ^ 2) := by
      rw [add_div, div_mul_eq_mul_div]
      refine add_le_add le_rfl (div_le_self ?_ (by linarith [mul_nonneg hκ hτn.le]))
      have hC1_nn : 0 ≤ C_1 :=
        le_max_of_le_right (div_nonneg (mul_nonneg (sq_nonneg ε) D.M_x4_nonneg) (by norm_num))
      exact mul_nonneg (mul_nonneg (mul_nonneg D.hL.le hC1_nn) hτn.le)
        (add_nonneg hτn.le (sq_nonneg h))
    exact hfin.trans hrhs_le

/-- **Lemma `lem:estihat` (Discrete $L^\infty$ estimate, Appendix \ref{App:B})**:
Assuming $\|\phi^{n-1}\|_\infty \le \beta$ and $\kappa \ge 0$, we have
$\|\hat{e}_\phi^n\|_\infty \le \frac{1 + (\kappa + \overline{K}) \tau_n}{1 + \kappa \tau_n}
\|e_\phi^{n-1}\|_\infty + C \tau_n (\tau_n + h^2)$. -/
theorem estihat_linfty_bound {L T ε : ℝ} {f f' : ℝ → ℝ} {β Kbar : ℝ}
    (D : ContinuousAllenCahnPredData L T ε f f' β Kbar)
    (P : TemporalPartition) {h κ : ℝ} {M N : ℕ} [NeZero M]
    (hh : 0 < h) (hLM : L = (M : ℝ) * h) (hTN : P.time N ≤ T)
    (hκ : 0 ≤ κ) (ϕ ϕHat : ℕ → GridFunc M) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hpred : IsBDF1PredictorStep M h ε κ f (P.τ n) (ϕ (n - 1)) (ϕHat n))
    (hphi_mbp : linftyNorm (ϕ (n - 1)) ≤ β) :
    let eH := ePhiHat P h D.ϕ ϕHat n
    let eP := ePhi P h D.ϕ ϕ (n - 1)
    let C_1 := max (D.M_t2 / 2 + (Kbar + κ) * D.M_t1) (ε ^ 2 * D.M_x4 / 6)
    linftyNorm eH ≤
      ((1 + (κ + Kbar) * P.τ n) / (1 + κ * P.τ n)) * linftyNorm eP +
        C_1 * P.τ n * (P.τ n + h ^ 2) := by
  intro eH eP C_1
  have hτn : 0 < P.τ n := P.τ_pos n hn1
  have h1κ : 0 < 1 + κ * P.τ n := by positivity
  have heq := ePhiHat_step_eq P f D.ϕ ϕ ϕHat hn1 hpred
  have hlow := linfty_sub_laplacian_lower M h1κ (Real.sqrt (P.τ n) * ε) h eH
  have hmat :
      ((1 + κ * P.τ n) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
          (Real.sqrt (P.τ n) * ε) ^ 2 • discreteLaplacian2D M h) =
        ((1 + κ * P.τ n) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
          (P.τ n * ε ^ 2) • discreteLaplacian2D M h) := by
    rw [mul_pow, Real.sq_sqrt hτn.le]
  rw [hmat, heq] at hlow
  have htri :
      linftyNorm ((1 + κ * P.τ n) • eP +
          P.τ n • (f ∘ gridSample h D.ϕ (P.time (n - 1)) - f ∘ ϕ (n - 1)) +
          P.τ n • truncErr1 (M := M) P ε h κ f D.ϕ n) ≤
        (1 + κ * P.τ n) * linftyNorm eP +
          P.τ n * linftyNorm
            (f ∘ gridSample (M := M) h D.ϕ (P.time (n - 1)) - f ∘ ϕ (n - 1)) +
          P.τ n * linftyNorm (truncErr1 (M := M) P ε h κ f D.ϕ n) := by
    have ha1 := linftyNorm_add_le
      ((1 + κ * P.τ n) • eP +
        P.τ n • (f ∘ gridSample h D.ϕ (P.time (n - 1)) - f ∘ ϕ (n - 1)))
      (P.τ n • truncErr1 P ε h κ f D.ϕ n)
    have ha2 := linftyNorm_add_le ((1 + κ * P.τ n) • eP)
      (P.τ n • (f ∘ gridSample h D.ϕ (P.time (n - 1)) - f ∘ ϕ (n - 1)))
    rw [linftyNorm_smul, abs_of_pos h1κ, linftyNorm_smul, abs_of_pos hτn] at ha2
    rw [linftyNorm_smul, abs_of_pos hτn] at ha1
    exact ha1.trans (add_le_add ha2 le_rfl)
  have ht0 := time_mem_Icc_T P (by omega : n - 1 ≤ N) hTN
  have hf_diff : linftyNorm
      (f ∘ gridSample (M := M) h D.ϕ (P.time (n - 1)) - f ∘ ϕ (n - 1)) ≤
      Kbar * linftyNorm eP := by
    simpa only [eP, ePhi_def] using
      f_grid_diff_linfty_le D.f_cont D.f_deriv D.f_deriv_bound
        (D.gridSample_mbp h ht0) hphi_mbp
  have hT1 := truncErr1_linfty_le D P hh hLM hTN hκ hn1 hnN
  have hle_C1 :
      (D.M_t2 / 2 + (Kbar + κ) * D.M_t1) * P.τ n + (ε ^ 2 * D.M_x4 / 6) * h ^ 2 ≤
        C_1 * (P.τ n + h ^ 2) := by
    have ha : D.M_t2 / 2 + (Kbar + κ) * D.M_t1 ≤ C_1 := le_max_left _ _
    have hb : ε ^ 2 * D.M_x4 / 6 ≤ C_1 := le_max_right _ _
    nlinarith [hτn.le, sq_nonneg h]
  have hrhs_bound :
      (1 + κ * P.τ n) * linftyNorm eH ≤
        (1 + (κ + Kbar) * P.τ n) * linftyNorm eP + C_1 * P.τ n * (P.τ n + h ^ 2) := by
    calc (1 + κ * P.τ n) * linftyNorm eH
        ≤ _ := hlow
      _ ≤ _ := htri
      _ ≤ (1 + κ * P.τ n) * linftyNorm eP + P.τ n * (Kbar * linftyNorm eP) +
            P.τ n * (C_1 * (P.τ n + h ^ 2)) :=
          add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf_diff hτn.le))
            (mul_le_mul_of_nonneg_left (hT1.trans hle_C1) hτn.le)
      _ = (1 + (κ + Kbar) * P.τ n) * linftyNorm eP + C_1 * P.τ n * (P.τ n + h ^ 2) := by ring
  have hfin := div_le_div_of_nonneg_right hrhs_bound h1κ.le
  rw [mul_div_cancel_left₀ _ h1κ.ne'] at hfin
  refine hfin.trans ?_
  rw [add_div, div_mul_eq_mul_div]
  refine add_le_add le_rfl (div_le_self ?_ (by linarith [mul_nonneg hκ hτn.le]))
  have hC1_nn : 0 ≤ C_1 :=
    le_max_of_le_right (div_nonneg (mul_nonneg (sq_nonneg ε) D.M_x4_nonneg) (by norm_num))
  exact mul_nonneg (mul_nonneg hC1_nn hτn.le) (add_nonneg hτn.le (sq_nonneg h))

end PredictorAndTruncation1

/-! ### 2. Coupled Error Equations (\eqref{ErrR_3}--\eqref{ErrR_4}) and Bounds (\eqref{ErrT_21}) -/

section SchemeErrorEquations

/-- Local truncation error $T_2^n$ in \eqref{ErrR_3}:
$T_2^n = \mathcal{D}_2 \phi(t_n) - \varepsilon^2 \Delta_h \phi(t_n) - f(\phi(t_n))$. -/
noncomputable def truncErr2 (P : TemporalPartition) (ε h : ℝ) {M : ℕ} [NeZero M]
    (f : ℝ → ℝ) (ϕExact : ℝ → ℝ × ℝ → ℝ) (n : ℕ) : GridFunc M :=
  bdf2Diff P (fun k ↦ gridSample h ϕExact (P.time k)) n -
    ε ^ 2 • (discreteLaplacian2D M h *ᵥ
      gridSample h ϕExact (P.time n)) -
    (f ∘ gridSample h ϕExact (P.time n))

theorem truncErr2_def (P : TemporalPartition) (ε h : ℝ) {M : ℕ} [NeZero M]
    (f : ℝ → ℝ) (ϕExact : ℝ → ℝ × ℝ → ℝ) (n : ℕ) :
    truncErr2 P ε h f ϕExact n =
      bdf2Diff P (fun k ↦ gridSample h ϕExact (P.time k)) n -
        ε ^ 2 • (discreteLaplacian2D M h *ᵥ
          gridSample h ϕExact (P.time n)) -
        (f ∘ gridSample h ϕExact (P.time n)) := by rfl

/-- Local truncation error $T_3^n$ in \eqref{ErrR_4}:
$T_3^n = \mathcal{D}_1 R(t_n) + \langle f(\phi(t_n)), \mathcal{D}_1 \phi(t_n) \rangle$. -/
noncomputable def truncErr3 (P : TemporalPartition) (h : ℝ) (M : ℕ) [NeZero M]
    (f : ℝ → ℝ) (ϕExact : ℝ → ℝ × ℝ → ℝ) (RExact : ℝ → ℝ) (n : ℕ) : ℝ :=
  bdf1Diff P (fun k ↦ RExact (P.time k)) n +
    discreteInner h (f ∘ gridSample (M := M) h ϕExact (P.time n))
      (bdf1Diff P (fun k ↦ gridSample h ϕExact (P.time k)) n)

theorem truncErr3_def (P : TemporalPartition) (h : ℝ) (M : ℕ) [NeZero M]
    (f : ℝ → ℝ) (ϕExact : ℝ → ℝ × ℝ → ℝ) (RExact : ℝ → ℝ) (n : ℕ) :
    truncErr3 P h M f ϕExact RExact n =
      bdf1Diff P (fun k ↦ RExact (P.time k)) n +
        discreteInner h (f ∘ gridSample (M := M) h ϕExact (P.time n))
          (bdf1Diff P (fun k ↦ gridSample h ϕExact (P.time k)) n) := by rfl

/-- Phase error equation \eqref{ErrR_3} for the BDF2-sESAV-I scheme \eqref{sch:2_1}:
$\mathcal{D}_2 e_\phi^n = \varepsilon^2 \Delta_h e_\phi^n + f(\phi(t_n)) -
V(g_h(\hat{\phi}^n, R^{n-1})) f(\hat{\phi}^n) +
\kappa (\phi^n - V(g_h(\hat{\phi}^n, R^{n-1})) \hat{\phi}^n) + T_2^n$. -/
theorem ePhi_step_eq (P : TemporalPartition) {ε h κ : ℝ} {M : ℕ} [NeZero M]
    (F f V : ℝ → ℝ) (ϕExact : ℝ → ℝ × ℝ → ℝ) (ϕ ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) (n : ℕ)
    (hstep : IsBDF2sESAV1AtStep P ε h κ F f V n ϕ ϕHat R) :
    bdf2Diff P (ePhi P h ϕExact ϕ) n =
      ε ^ 2 • (discreteLaplacian2D M h *ᵥ ePhi P h ϕExact ϕ n) +
        (f ∘ gridSample h ϕExact (P.time n) -
          V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n)) +
        κ • (ϕ n - V (gDiscrete h F (ϕHat n) (R (n - 1))) • ϕHat n) +
        truncErr2 P ε h f ϕExact n := by
  rw [isBDF2sESAV1AtStep_def] at hstep
  have hlin_bdf2 : bdf2Diff P (ePhi P h ϕExact ϕ) n =
      bdf2Diff P (fun k ↦ gridSample h ϕExact (P.time k)) n - bdf2Diff P ϕ n := by
    simp only [bdf2Diff_def, ePhi_def, nablaTau_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext p; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hlin_bdf2, hstep.2.1, ePhi_def, Matrix.mulVec_sub, truncErr2_def]
  ext p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  ring

/-- Auxiliary SAV error equation \eqref{ErrR_4} for the BDF2-sESAV-I scheme \eqref{sch:2_1}. -/
theorem eR_step_eq (P : TemporalPartition) {ε h κ : ℝ} {M : ℕ} [NeZero M]
    (F f V : ℝ → ℝ) (ϕExact : ℝ → ℝ × ℝ → ℝ) (RExact : ℝ → ℝ)
    (ϕ ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) (n : ℕ)
    (hstep : IsBDF2sESAV1AtStep P ε h κ F f V n ϕ ϕHat R) :
    (eR P RExact R n - eR P RExact R (n - 1)) / P.τ n =
      -discreteInner h (f ∘ gridSample (M := M) h ϕExact (P.time n))
          (bdf1Diff P (fun k ↦ gridSample h ϕExact (P.time k)) n) +
        discreteInner h (V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n))
          (bdf1Diff P ϕ n) -
        κ * discreteInner h (ϕ n - V (gDiscrete h F (ϕHat n) (R (n - 1))) • ϕHat n)
          (bdf1Diff P ϕ n) +
        truncErr3 P h M f ϕExact RExact n := by
  rw [isBDF2sESAV1AtStep_def] at hstep
  have hR_exact : bdf1Diff P (fun k ↦ RExact (P.time k)) n =
      (RExact (P.time n) - RExact (P.time (n - 1))) / P.τ n := by
    rw [bdf1Diff_apply, smul_eq_mul, one_div_mul_eq_div]
  have hstepR := hstep.2.2
  rw [discreteInner_sub_left, discreteInner_smul_left] at hstepR
  rw [eR_def, eR_def, truncErr3_def, hR_exact]
  change (RExact (P.time n) - R n - (RExact (P.time (n - 1)) - R (n - 1))) / P.τ n =
      -discreteInner h (f ∘ gridSample (M := M) h ϕExact (P.time n))
          (bdf1Diff P (fun k ↦ gridSample h ϕExact (P.time k)) n) +
        discreteInner h (V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n))
          (bdf1Diff P ϕ n) -
        κ * discreteInner h (ϕ n - V (gDiscrete h F (ϕHat n) (R (n - 1))) • ϕHat n)
          (bdf1Diff P ϕ n) +
        ((RExact (P.time n) - RExact (P.time (n - 1))) / P.τ n +
          discreteInner h (f ∘ gridSample (M := M) h ϕExact (P.time n))
            (bdf1Diff P (fun k ↦ gridSample h ϕExact (P.time k)) n))
  rw [discreteInner_smul_left] at hstepR ⊢
  have hdiv : (RExact (P.time n) - R n - (RExact (P.time (n - 1)) - R (n - 1))) / P.τ n =
      (RExact (P.time n) - RExact (P.time (n - 1))) / P.τ n - (R n - R (n - 1)) / P.τ n := by ring
  have hbdf : bdf1Diff P ϕ n = (1 / P.τ n) • (ϕ n - ϕ (n - 1)) := by
    rw [bdf1Diff_apply]
  rw [hbdf]
  linarith

/-- Uniform second-order truncation error bound \eqref{ErrT_21} for $T_2^n$:
- $\|T_2^1\|_\infty \le \frac{M_{t,2}}{2} \tau_1 + \frac{\varepsilon^2 M_{x,4}}{6} h^2$;
- $\|T_2^n\|_\infty \le \frac{M_{t,3}}{6} (\tau_{n-1} + \tau_n)^2 +
  \frac{\varepsilon^2 M_{x,4}}{6} h^2$ for all $n \ge 2$ (directly via
  `NumericalAnalysis.norm_vBDF2_truncation_le` with $\rho_{\min} = r_n$, requiring zero extra
  lower ratio bound). -/
theorem truncErr2_linfty_le {L T ε : ℝ} {F f f' : ℝ → ℝ} {β Kbar : ℝ}
    (D : ContinuousAllenCahnData L T ε F f f' β Kbar)
    (P : TemporalPartition) {h : ℝ} {M N : ℕ} [NeZero M]
    (hh : 0 < h) (hLM : L = (M : ℝ) * h) (hTN : P.time N ≤ T)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (n = 1 → linftyNorm (truncErr2 (M := M) P ε h f D.ϕ 1) ≤
      (D.M_t2 / 2) * P.τ 1 + (ε ^ 2 * D.M_x4 / 6) * h ^ 2) ∧
    (2 ≤ n → linftyNorm (truncErr2 (M := M) P ε h f D.ϕ n) ≤
      (D.M_t3 / 6) * (P.τ (n - 1) + P.τ n) ^ 2 + (ε ^ 2 * D.M_x4 / 6) * h ^ 2) := by
  have hpt : ∀ (m : ℕ) (_hm1 : 1 ≤ m) (hmN : m ≤ N) (i j : ZMod M),
      let x : ℝ := (i.val : ℝ) * h
      let y : ℝ := (j.val : ℝ) * h
      |(discreteLaplacian2D M h *ᵥ
            (fun p ↦ D.ϕ (P.time m) ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h))) (i, j) -
          (iteratedDeriv 2 (fun t ↦ D.ϕ (P.time m) (t, y)) x +
            iteratedDeriv 2 (fun t ↦ D.ϕ (P.time m) (x, t)) y)| ≤
        (D.M_x4 / 6) * h ^ 2 := fun m _ hmN i j ↦
    periodic_laplacian_truncation_le hh hLM (D.ϕ (P.time m))
      (D.per_x (P.time m)) (D.per_y (P.time m))
      (D.contDiff_x (P.time m)) (D.contDiff_y (P.time m))
      (fun a ha b hb ↦
        (D.x4_bounds (P.time m) (time_mem_Icc_T P hmN hTN) a ha b hb).1)
      (fun a ha b hb ↦
        (D.x4_bounds (P.time m) (time_mem_Icc_T P hmN hTN) a ha b hb).2)
      i j
  constructor
  · rintro rfl
    refine linftyNorm_le_iff.mpr fun ⟨i, j⟩ ↦ ?_
    let x : ℝ := (i.val : ℝ) * h
    let y : ℝ := (j.val : ℝ) * h
    have ht0 := time_mem_Icc_T P (by omega : 0 ≤ N) hTN
    have ht1 := time_mem_Icc_T P hnN hTN
    have hlt : P.time 0 < P.time 1 := by
      rw [P.time_zero, P.time_succ, P.time_zero]; linarith [P.τ_pos 1 hn1]
    have ht_diff : P.time 1 - P.time 0 = P.τ 1 := by
      rw [P.time_zero, P.time_succ, P.time_zero]; ring
    have htemp : |(D.ϕ (P.time 1) (x, y) - D.ϕ (P.time 0) (x, y)) / P.τ 1 -
        D.ϕt (P.time 1) (x, y)| ≤ (D.M_t2 / 2) * P.τ 1 := by
      rw [← ht_diff]
      exact backward_euler_temporal_trunc_le hlt
        (fun t ht ↦ D.hasDeriv_t x y t ⟨ht0.1.trans ht.1, ht.2.trans ht1.2⟩)
        (fun t ht ↦ D.hasDeriv_tt x y t ⟨ht0.1.trans ht.1, ht.2.trans ht1.2⟩)
        (fun t ht ↦ (D.t_bounds t ⟨ht0.1.trans ht.1, ht.2.trans ht1.2⟩ x y).2.1)
    have hlap := hpt 1 hn1 hnN i j
    dsimp only at hlap
    have hpde := D.pde (P.time 1) ht1 x y
    have hval :
        truncErr2 P ε h f D.ϕ 1 (i, j) =
          ((D.ϕ (P.time 1) (x, y) - D.ϕ (P.time 0) (x, y)) / P.τ 1 - D.ϕt (P.time 1) (x, y)) -
            ε ^ 2 * ((discreteLaplacian2D M h *ᵥ
                (fun p ↦ D.ϕ (P.time 1) ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h))) (i, j) -
              (iteratedDeriv 2 (fun t ↦ D.ϕ (P.time 1) (t, y)) x +
                iteratedDeriv 2 (fun t ↦ D.ϕ (P.time 1) (x, t)) y)) := by
      rw [truncErr2_def, bdf2Diff_one]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, bdf1Diff_apply,
        gridSample_def]
      dsimp only [x, y]; rw [hpde]; ring
    rw [hval]
    calc |_| ≤ |_| + ε ^ 2 * |_| := by
          have hs := abs_sub
            ((D.ϕ (P.time 1) (x, y) - D.ϕ (P.time 0) (x, y)) / P.τ 1 - D.ϕt (P.time 1) (x, y))
            (ε ^ 2 * ((discreteLaplacian2D M h *ᵥ
                (fun p ↦ D.ϕ (P.time 1) ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h))) (i, j) -
              (iteratedDeriv 2 (fun t ↦ D.ϕ (P.time 1) (t, y)) x +
                iteratedDeriv 2 (fun t ↦ D.ϕ (P.time 1) (x, t)) y)))
          rwa [abs_mul, abs_of_nonneg (sq_nonneg ε)] at hs
      _ ≤ (D.M_t2 / 2) * P.τ 1 + ε ^ 2 * ((D.M_x4 / 6) * h ^ 2) :=
          add_le_add htemp (mul_le_mul_of_nonneg_left hlap (sq_nonneg ε))
      _ = (D.M_t2 / 2) * P.τ 1 + (ε ^ 2 * D.M_x4 / 6) * h ^ 2 := by ring
  · intro hn2
    refine linftyNorm_le_iff.mpr fun ⟨i, j⟩ ↦ ?_
    let x : ℝ := (i.val : ℝ) * h
    let y : ℝ := (j.val : ℝ) * h
    have ht_prev2 := time_mem_Icc_T P (by omega : n - 2 ≤ N) hTN
    have ht_n := time_mem_Icc_T P hnN hTN
    have hs1 : n - 2 + 1 = n - 1 := by omega
    have hs2 : n - 1 + 1 = n := by omega
    have htCurr : P.time (n - 1) = P.time (n - 2) + P.τ (n - 1) := by
      calc P.time (n - 1) = P.time (n - 2 + 1) := by rw [hs1]
        _ = P.time (n - 2) + P.τ (n - 2 + 1) := P.time_succ (n - 2)
        _ = P.time (n - 2) + P.τ (n - 1) := by rw [hs1]
    have htNext : P.time n = P.time (n - 1) + P.τ n := by
      calc P.time n = P.time ((n - 1) + 1) := by rw [hs2]
        _ = P.time (n - 1) + P.τ ((n - 1) + 1) := P.time_succ (n - 1)
        _ = P.time (n - 1) + P.τ n := by rw [hs2]
    have hτprev := P.τ_pos (n - 1) (by omega)
    have hτn := P.τ_pos n hn1
    have hrn := P.ratio_pos hn2
    have htrunc := NumericalAnalysis.norm_vBDF2_truncation_le
      (u := fun s ↦ D.ϕ s (x, y)) (u' := fun s ↦ D.ϕt s (x, y))
      (u'' := fun s ↦ D.ϕtt s (x, y)) (u''' := fun s ↦ D.ϕttt s (x, y))
      (tPrev := P.time (n - 2)) (tCurr := P.time (n - 1)) (tNext := P.time n)
      (dtPrev := P.τ (n - 1)) (dt := P.τ n) (ρ := P.ratio n) (ρMin := P.ratio n)
      (M₃ := D.M_t3) hτprev hτn htCurr htNext (P.ratio_eq_div hn2) hrn le_rfl
      (fun s hs ↦ D.hasDeriv_t x y s ⟨ht_prev2.1.trans hs.1, hs.2.trans ht_n.2⟩)
      (fun s hs ↦ D.hasDeriv_tt x y s ⟨ht_prev2.1.trans hs.1, hs.2.trans ht_n.2⟩)
      (fun s hs ↦ D.hasDeriv_ttt x y s ⟨ht_prev2.1.trans hs.1, hs.2.trans ht_n.2⟩)
      (fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact (D.t_bounds s ⟨ht_prev2.1.trans hs.1, hs.2.trans ht_n.2⟩ x y).2.2)
    have hdiff_eq :
        bdf2Diff P (fun k ↦ gridSample h D.ϕ (P.time k)) n (i, j) =
          NumericalAnalysis.vBDF2Diff (P.τ n) (P.ratio n)
            (D.ϕ (P.time n) (x, y)) (D.ϕ (P.time (n - 1)) (x, y))
            (D.ϕ (P.time (n - 2)) (x, y)) := by
      rw [bdf2Diff_eq_vBDF2Diff P _ hn2]
      simp only [NumericalAnalysis.vBDF2Diff_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        gridSample_def]
      rfl
    have htemp : |bdf2Diff P (fun k ↦ gridSample h D.ϕ (P.time k)) n (i, j) -
        D.ϕt (P.time n) (x, y)| ≤ (D.M_t3 / 6) * (P.τ (n - 1) + P.τ n) ^ 2 := by
      rw [hdiff_eq]
      have hdiv :
          P.τ n * |NumericalAnalysis.vBDF2Diff (P.τ n) (P.ratio n)
                (D.ϕ (P.time n) (x, y)) (D.ϕ (P.time (n - 1)) (x, y))
                (D.ϕ (P.time (n - 2)) (x, y)) - D.ϕt (P.time n) (x, y)| ≤
            ((1 + (P.ratio n)⁻¹) / 6) * D.M_t3 * P.τ n ^ 3 := by
        have hvd : P.τ n * NumericalAnalysis.vBDF2Diff (P.τ n) (P.ratio n)
              (D.ϕ (P.time n) (x, y)) (D.ϕ (P.time (n - 1)) (x, y))
              (D.ϕ (P.time (n - 2)) (x, y)) =
            NumericalAnalysis.vBDF2Coeff0 (P.ratio n) * D.ϕ (P.time n) (x, y) +
              NumericalAnalysis.vBDF2Coeff1 (P.ratio n) * D.ϕ (P.time (n - 1)) (x, y) +
              NumericalAnalysis.vBDF2Coeff2 (P.ratio n) * D.ϕ (P.time (n - 2)) (x, y) := by
          rw [NumericalAnalysis.vBDF2Diff_def, smul_eq_mul, smul_eq_mul, smul_eq_mul,
            smul_eq_mul, mul_inv_cancel_left₀ hτn.ne']
        calc P.τ n * |NumericalAnalysis.vBDF2Diff (P.τ n) (P.ratio n)
                (D.ϕ (P.time n) (x, y)) (D.ϕ (P.time (n - 1)) (x, y))
                (D.ϕ (P.time (n - 2)) (x, y)) - D.ϕt (P.time n) (x, y)|
            = |P.τ n * (NumericalAnalysis.vBDF2Diff (P.τ n) (P.ratio n)
                  (D.ϕ (P.time n) (x, y)) (D.ϕ (P.time (n - 1)) (x, y))
                  (D.ϕ (P.time (n - 2)) (x, y)) - D.ϕt (P.time n) (x, y))| := by
              rw [abs_mul, abs_of_pos hτn]
          _ = |NumericalAnalysis.vBDF2Coeff0 (P.ratio n) * D.ϕ (P.time n) (x, y) +
                  NumericalAnalysis.vBDF2Coeff1 (P.ratio n) * D.ϕ (P.time (n - 1)) (x, y) +
                  NumericalAnalysis.vBDF2Coeff2 (P.ratio n) * D.ϕ (P.time (n - 2)) (x, y) -
                  P.τ n * D.ϕt (P.time n) (x, y)| := by
              rw [mul_sub, hvd]
          _ ≤ ((1 + (P.ratio n)⁻¹) / 6) * D.M_t3 * P.τ n ^ 3 := by
              simpa only [Real.norm_eq_abs, smul_eq_mul] using htrunc
      have hle_sum : ((1 + (P.ratio n)⁻¹) / 6) * D.M_t3 * P.τ n ^ 3 =
          P.τ n * ((D.M_t3 / 6) * ((P.τ n) ^ 2 + P.τ (n - 1) * P.τ n)) := by
        rw [P.ratio_eq_div hn2, inv_div]
        field_simp [hτn.ne', hτprev.ne']
      rw [hle_sum] at hdiv
      have hstep1 := le_of_mul_le_mul_left hdiv hτn
      have hquad : (P.τ n) ^ 2 + P.τ (n - 1) * P.τ n ≤ (P.τ (n - 1) + P.τ n) ^ 2 := by
        nlinarith [sq_nonneg (P.τ (n - 1)), mul_pos hτprev hτn]
      exact hstep1.trans (mul_le_mul_of_nonneg_left hquad (div_nonneg D.M_t3_nonneg (by norm_num)))
    have hlap := hpt n hn1 hnN i j
    dsimp only at hlap
    have hpde := D.pde (P.time n) ht_n x y
    have hval :
        truncErr2 P ε h f D.ϕ n (i, j) =
          (bdf2Diff P (fun k ↦ gridSample h D.ϕ (P.time k)) n (i, j) -
              D.ϕt (P.time n) (x, y)) -
            ε ^ 2 * ((discreteLaplacian2D M h *ᵥ
                (fun p ↦ D.ϕ (P.time n) ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h))) (i, j) -
              (iteratedDeriv 2 (fun t ↦ D.ϕ (P.time n) (t, y)) x +
                iteratedDeriv 2 (fun t ↦ D.ϕ (P.time n) (x, t)) y)) := by
      rw [truncErr2_def]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, gridSample_def]
      dsimp only [x, y]; rw [hpde]; ring
    rw [hval]
    calc |_| ≤ |_| + ε ^ 2 * |_| := by
          have hs := abs_sub
            (bdf2Diff P (fun k ↦ gridSample h D.ϕ (P.time k)) n (i, j) -
              D.ϕt (P.time n) (x, y))
            (ε ^ 2 * ((discreteLaplacian2D M h *ᵥ
                (fun p ↦ D.ϕ (P.time n) ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h))) (i, j) -
              (iteratedDeriv 2 (fun t ↦ D.ϕ (P.time n) (t, y)) x +
                iteratedDeriv 2 (fun t ↦ D.ϕ (P.time n) (x, t)) y)))
          rwa [abs_mul, abs_of_nonneg (sq_nonneg ε)] at hs
      _ ≤ (D.M_t3 / 6) * (P.τ (n - 1) + P.τ n) ^ 2 + ε ^ 2 * ((D.M_x4 / 6) * h ^ 2) :=
          add_le_add htemp (mul_le_mul_of_nonneg_left hlap (sq_nonneg ε))
      _ = (D.M_t3 / 6) * (P.τ (n - 1) + P.τ n) ^ 2 + (ε ^ 2 * D.M_x4 / 6) * h ^ 2 := by ring

/-- Uniform first-order truncation error bound \eqref{ErrT_21} for $T_3^n$:
$|T_3^n| \le \frac{L^2 (\overline{K} M_{t,2} + \overline{K} M_{t,1}^2 +
\overline{K} M_{t,2})}{2} \tau_n + \frac{L^2 M_{ft,2}}{6} h^2$ (proved via MVT/quadratic
comparison for $R'(t)$, 1st-order Taylor for $\mathcal{D}_1 \phi$, and 2D periodic trapezoidal
quadrature `quad_ft_error_le`). -/
theorem truncErr3_abs_le {L T ε : ℝ} {F f f' : ℝ → ℝ} {β Kbar : ℝ}
    (D : ContinuousAllenCahnData L T ε F f f' β Kbar)
    (P : TemporalPartition) {h : ℝ} {M N : ℕ} [NeZero M]
    (hh : 0 < h) (hLM : L = (M : ℝ) * h) (hTN : P.time N ≤ T)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    |truncErr3 P h M f D.ϕ D.RExact n| ≤
      (L ^ 2 * (Kbar * D.M_t2 + Kbar * D.M_t1 ^ 2) / 2 +
          L ^ 2 * Kbar * (D.M_t2 / 2)) * P.τ n +
        (L ^ 2 * D.M_ft2 / 6) * h ^ 2 := by
  have ht0 := time_mem_Icc_T P (by omega : n - 1 ≤ N) hTN
  have ht1 := time_mem_Icc_T P hnN hTN
  have hsn : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
  have ht_eq : P.time n = P.time (n - 1) + P.τ n := by
    calc P.time n = P.time ((n - 1) + 1) := by rw [hsn]
      _ = P.time (n - 1) + P.τ ((n - 1) + 1) := P.time_succ (n - 1)
      _ = P.time (n - 1) + P.τ n := by rw [hsn]
  have hlt : P.time (n - 1) < P.time n := by linarith [P.τ_pos n hn1]
  have ht_diff : P.time n - P.time (n - 1) = P.τ n := by linarith
  let R' : ℝ → ℝ := fun t ↦ -(∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
    f (D.ϕ t (x, y)) * D.ϕt t (x, y))
  let C_t : ℝ := Kbar * D.M_t2 + Kbar * D.M_t1 ^ 2
  let MR' : ℝ := L ^ 2 * C_t
  have hC_t_nn : 0 ≤ C_t := by
    have h1 := D.hKbar
    have h2 := D.M_t2_nonneg
    positivity
  have hR'_lip : ∀ t ∈ Set.Icc (P.time (n - 1)) (P.time n),
      |R' t - R' (P.time n)| ≤ MR' * (P.time n - t) := by
    intro t ht
    have ht_mem : t ∈ Set.Icc 0 T := ⟨ht0.1.trans ht.1, ht.2.trans ht1.2⟩
    have hpt : ∀ x y : ℝ,
        |f (D.ϕ t (x, y)) * D.ϕt t (x, y) -
            f (D.ϕ (P.time n) (x, y)) * D.ϕt (P.time n) (x, y)| ≤
          C_t * (P.time n - t) := by
      intro x y
      have hphi_t := D.mbp_bound t ht_mem x y
      have hphi_n := D.mbp_bound (P.time n) ht1 x y
      have hdt_phi : |D.ϕ t (x, y) - D.ϕ (P.time n) (x, y)| ≤ D.M_t1 * (P.time n - t) := by
        have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
          (fun s hs ↦
            (D.hasDeriv_t x y s ⟨ht_mem.1.trans hs.1, hs.2.trans ht1.2⟩).hasDerivWithinAt)
          (fun s hs ↦ by
            rw [Real.norm_eq_abs]
            exact (D.t_bounds s ⟨ht_mem.1.trans hs.1, hs.2.le.trans ht1.2⟩ x y).1)
          (P.time n) (Set.right_mem_Icc.mpr ht.2)
        rw [Real.norm_eq_abs, abs_sub_comm (D.ϕ (P.time n) _)] at hmvt
        exact hmvt
      have hdt_phit : |D.ϕt t (x, y) - D.ϕt (P.time n) (x, y)| ≤ D.M_t2 * (P.time n - t) := by
        have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
          (fun s hs ↦
            (D.hasDeriv_tt x y s ⟨ht_mem.1.trans hs.1, hs.2.trans ht1.2⟩).hasDerivWithinAt)
          (fun s hs ↦ by
            rw [Real.norm_eq_abs]
            exact (D.t_bounds s ⟨ht_mem.1.trans hs.1, hs.2.le.trans ht1.2⟩ x y).2.1)
          (P.time n) (Set.right_mem_Icc.mpr ht.2)
        rw [Real.norm_eq_abs, abs_sub_comm (D.ϕt (P.time n) _)] at hmvt
        exact hmvt
      have hf_lip : |f (D.ϕ t (x, y)) - f (D.ϕ (P.time n) (x, y))| ≤
          Kbar * (D.M_t1 * (P.time n - t)) := by
        have hmvt : ∀ a b, a ∈ Set.Icc (-β) β → b ∈ Set.Icc (-β) β → a ≤ b →
            |f b - f a| ≤ Kbar * |b - a| := by
          intro a b ha hb hab
          rcases eq_or_lt_of_le hab with rfl | hlt'
          · simp
          · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hlt'
              (D.f_cont.mono (Set.Icc_subset_Icc ha.1 hb.2))
              fun z hz ↦ D.f_deriv z ⟨ha.1.trans hz.1.le, hz.2.le.trans hb.2⟩
            have hfc := (D.f_bounds c ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩).2.2
            rw [hsl, abs_div, abs_of_pos (sub_pos.mpr hlt'), div_le_iff₀ (sub_pos.mpr hlt')] at hfc
            rwa [abs_of_pos (sub_pos.mpr hlt')]
        have hl : |f (D.ϕ t (x, y)) - f (D.ϕ (P.time n) (x, y))| ≤
            Kbar * |D.ϕ t (x, y) - D.ϕ (P.time n) (x, y)| := by
          rcases le_total (D.ϕ (P.time n) (x, y)) (D.ϕ t (x, y)) with hle | hle
          · exact hmvt _ _ (abs_le.mp hphi_n) (abs_le.mp hphi_t) hle
          · rw [abs_sub_comm (f _), abs_sub_comm (D.ϕ t _)]
            exact hmvt _ _ (abs_le.mp hphi_t) (abs_le.mp hphi_n) hle
        exact hl.trans (mul_le_mul_of_nonneg_left hdt_phi D.hKbar)
      have hf_bnd := (D.f_bounds _ (abs_le.mp hphi_t)).2.1
      have hpt_bnd := (D.t_bounds (P.time n) ht1 x y).1
      have hK_nn := D.hKbar
      have hM1_nn := D.M_t1_nonneg
      have hdt_nn : 0 ≤ P.time n - t := sub_nonneg.mpr ht.2
      calc |f (D.ϕ t (x, y)) * D.ϕt t (x, y) - f (D.ϕ (P.time n) (x, y)) * D.ϕt (P.time n) (x, y)|
          = |f (D.ϕ t (x, y)) * (D.ϕt t (x, y) - D.ϕt (P.time n) (x, y)) +
              (f (D.ϕ t (x, y)) - f (D.ϕ (P.time n) (x, y))) * D.ϕt (P.time n) (x, y)| := by
            ring_nf
        _ ≤ |f (D.ϕ t (x, y))| * |D.ϕt t (x, y) - D.ϕt (P.time n) (x, y)| +
            |f (D.ϕ t (x, y)) - f (D.ϕ (P.time n) (x, y))| * |D.ϕt (P.time n) (x, y)| := by
            calc _ ≤ |_| + |_| := abs_add_le _ _
              _ = _ := by rw [abs_mul, abs_mul]
        _ ≤ Kbar * (D.M_t2 * (P.time n - t)) + (Kbar * (D.M_t1 * (P.time n - t))) * D.M_t1 :=
            add_le_add (mul_le_mul hf_bnd hdt_phit (abs_nonneg _) hK_nn)
              (mul_le_mul hf_lip hpt_bnd (abs_nonneg _)
                (mul_nonneg hK_nn (mul_nonneg hM1_nn hdt_nn)))
        _ = C_t * (P.time n - t) := by dsimp [C_t]; ring
    have hg_cont : ∀ (s : ℝ) (_hs : s ∈ Set.Icc 0 T),
        ContinuousOn (fun p ↦ f (D.ϕ s p) * D.ϕt s p) (Set.Icc 0 L ×ˢ Set.Icc 0 L) :=
      fun s hs ↦ (D.f_cont.comp (D.cont_space s hs) fun p _ ↦
        abs_le.mp (D.mbp_bound s hs p.1 p.2)).mul (D.ϕt_cont_space s hs)
    have hint_y : ∀ (s : ℝ) (_hs : s ∈ Set.Icc 0 T) (x : ℝ) (_hx : x ∈ Set.Icc 0 L),
        IntervalIntegrable (fun y ↦ f (D.ϕ s (x, y)) * D.ϕt s (x, y)) MeasureTheory.volume 0 L :=
      fun s hs x hx ↦ ((hg_cont s hs).comp (Continuous.continuousOn (by fun_prop))
        fun y hy ↦ ⟨hx, hy⟩).intervalIntegrable_of_Icc D.hL.le
    have hint_x : ∀ (s : ℝ) (_hs : s ∈ Set.Icc 0 T),
        IntervalIntegrable
          (fun x ↦ ∫ y in (0 : ℝ)..L, f (D.ϕ s (x, y)) * D.ϕt s (x, y))
          MeasureTheory.volume 0 L := by
      intro s hs
      have hIcc : ContinuousOn (fun p ↦ f (D.ϕ s p) * D.ϕt s p) (Set.Icc 0 L ×ˢ Set.Icc 0 L) :=
        hg_cont s hs
      have hint_on : MeasureTheory.IntegrableOn (fun p ↦ f (D.ϕ s p) * D.ϕt s p)
          (Set.Ioc 0 L ×ˢ Set.Ioc 0 L) :=
        (hIcc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      have hint_icc : MeasureTheory.Integrable (fun p ↦ f (D.ϕ s p) * D.ϕt s p)
          ((MeasureTheory.volume.restrict (Set.Ioc 0 L)).prod
            (MeasureTheory.volume.restrict (Set.Ioc 0 L))) := by
        rwa [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le D.hL.le, MeasureTheory.IntegrableOn]
      simp_rw [intervalIntegral.integral_of_le D.hL.le]
      exact hint_icc.integral_prod_left
    have hsub_outer :
        ∫ x in (0 : ℝ)..L,
            (∫ y in (0 : ℝ)..L, f (D.ϕ t (x, y)) * D.ϕt t (x, y)) -
              ∫ y in (0 : ℝ)..L, f (D.ϕ (P.time n) (x, y)) * D.ϕt (P.time n) (x, y) =
          (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, f (D.ϕ t (x, y)) * D.ϕt t (x, y)) -
            ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
              f (D.ϕ (P.time n) (x, y)) * D.ϕt (P.time n) (x, y) :=
      intervalIntegral.integral_sub (hint_x t ht_mem) (hint_x (P.time n) ht1)
    have hinner_diff : ∀ x ∈ Set.Icc (0 : ℝ) L,
        |(∫ y in (0 : ℝ)..L, f (D.ϕ t (x, y)) * D.ϕt t (x, y)) -
            ∫ y in (0 : ℝ)..L, f (D.ϕ (P.time n) (x, y)) * D.ϕt (P.time n) (x, y)| ≤
          L * (C_t * (P.time n - t)) := by
      intro x hx
      rw [← intervalIntegral.integral_sub (hint_y t ht_mem x hx) (hint_y (P.time n) ht1 x hx)]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
        (f := fun y ↦ f (D.ϕ t (x, y)) * D.ϕt t (x, y) -
          f (D.ϕ (P.time n) (x, y)) * D.ϕt (P.time n) (x, y))
        fun y _ ↦ by simpa only [Real.norm_eq_abs] using hpt x y
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos D.hL] at hb
      exact hb.trans_eq (by ring)
    have houter_bnd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
      (f := fun x ↦ (∫ y in (0 : ℝ)..L, f (D.ϕ t (x, y)) * D.ϕt t (x, y)) -
        ∫ y in (0 : ℝ)..L, f (D.ϕ (P.time n) (x, y)) * D.ϕt (P.time n) (x, y))
      fun x hx ↦ by
        rw [Set.uIoc_of_le D.hL.le] at hx
        simpa only [Real.norm_eq_abs] using hinner_diff x (Set.Ioc_subset_Icc_self hx)
    rw [Real.norm_eq_abs, hsub_outer, sub_zero, abs_of_pos D.hL] at houter_bnd
    change |R' t - R' (P.time n)| ≤ MR' * (P.time n - t)
    dsimp [R', MR']
    rw [show -((∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, f (D.ϕ t (x, y)) * D.ϕt t (x, y))) -
        -(∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
          f (D.ϕ (P.time n) (x, y)) * D.ϕt (P.time n) (x, y)) =
        -((∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, f (D.ϕ t (x, y)) * D.ϕt t (x, y)) -
          ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
            f (D.ϕ (P.time n) (x, y)) * D.ϕt (P.time n) (x, y)) by ring,
      abs_neg]
    exact houter_bnd.trans_eq (by ring)
  have hR_mvt : |(D.RExact (P.time n) - D.RExact (P.time (n - 1))) / P.τ n - R' (P.time n)| ≤
      (MR' / 2) * P.τ n := by
    have hquad_pos : ∀ sgn : ℝ, |sgn| ≤ 1 →
        sgn * (D.RExact (P.time (n - 1)) - D.RExact (P.time n) + R' (P.time n) * P.τ n) ≤
          (MR' / 2) * P.τ n ^ 2 := by
      intro sgn hsgn
      let q : ℝ → ℝ := fun s ↦ (MR' / 2) * (P.time n - s) ^ 2 -
        sgn * (D.RExact s - D.RExact (P.time n) + R' (P.time n) * (P.time n - s))
      let q' : ℝ → ℝ := fun s ↦ -MR' * (P.time n - s) - sgn * (R' s - R' (P.time n))
      have hq_deriv : ∀ s ∈ Set.Icc (P.time (n - 1)) (P.time n),
          HasDerivWithinAt q (q' s) (Set.Icc (P.time (n - 1)) (P.time n)) s := fun s hs ↦ by
        have hpow : HasDerivWithinAt (fun x ↦ (MR' / 2) * (P.time n - x) ^ 2)
            (-MR' * (P.time n - s)) (Set.Icc (P.time (n - 1)) (P.time n)) s := by
          have hsub : HasDerivAt (fun x ↦ P.time n - x) (-1) s := by
            simpa using (hasDerivAt_id s).const_sub (P.time n)
          exact (((hsub.pow 2).const_mul (MR' / 2)).hasDerivWithinAt).congr_deriv (by ring)
        have hR_s : HasDerivWithinAt D.RExact (R' s) (Set.Icc (P.time (n - 1)) (P.time n)) s :=
          (D.RExact_hasDerivWithinAt ⟨ht0.1.trans hs.1, hs.2.trans ht1.2⟩).mono
            fun u hu ↦ ⟨ht0.1.trans hu.1, hu.2.trans ht1.2⟩
        have hlin : HasDerivWithinAt (fun x ↦ R' (P.time n) * (P.time n - x))
            (-R' (P.time n)) (Set.Icc (P.time (n - 1)) (P.time n)) s := by
          have hsub : HasDerivAt (fun x ↦ P.time n - x) (-1) s := by
            simpa using (hasDerivAt_id s).const_sub (P.time n)
          exact ((hsub.const_mul (R' (P.time n))).hasDerivWithinAt).congr_deriv (by ring)
        have hw : HasDerivWithinAt
            (fun x ↦ D.RExact x - D.RExact (P.time n) + R' (P.time n) * (P.time n - x))
            (R' s - R' (P.time n)) (Set.Icc (P.time (n - 1)) (P.time n)) s :=
          ((hR_s.sub_const _).add hlin).congr_deriv (by ring)
        exact hpow.sub (hw.const_mul sgn)
      have hq_anti : ∀ s ∈ Set.Ioo (P.time (n - 1)) (P.time n), q' s ≤ 0 := fun s hs ↦ by
        have hbound : |sgn * (R' s - R' (P.time n))| ≤ MR' * (P.time n - s) := by
          rw [abs_mul]
          have hts_nn : 0 ≤ P.time n - s := (sub_pos.mpr hs.2).le
          calc |sgn| * |R' s - R' (P.time n)|
              ≤ 1 * (MR' * (P.time n - s)) :=
                mul_le_mul hsgn (hR'_lip s ⟨hs.1.le, hs.2.le⟩) (abs_nonneg _) zero_le_one
            _ = MR' * (P.time n - s) := one_mul _
        dsimp [q']; linarith [(abs_le.mp hbound).1]
      have hq_antitone : AntitoneOn q (Set.Icc (P.time (n - 1)) (P.time n)) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (P.time (n - 1)) (P.time n))
          (fun s hs ↦ (hq_deriv s hs).continuousWithinAt)
          (fun s hs ↦ (hq_deriv s (interior_subset hs)).mono interior_subset)
          (by rw [interior_Icc]; exact hq_anti)
      have hle : q (P.time n) ≤ q (P.time (n - 1)) :=
        hq_antitone (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt.le
      have hqn : q (P.time n) = 0 := by simp [q]
      dsimp [q] at hle hqn; rw [ht_diff] at hle; linarith
    have habs_w : |D.RExact (P.time (n - 1)) - D.RExact (P.time n) + R' (P.time n) * P.τ n| ≤
        (MR' / 2) * P.τ n ^ 2 :=
      abs_le.mpr ⟨by linarith [hquad_pos (-1) (by norm_num)],
        by linarith [hquad_pos 1 (by norm_num)]⟩
    have hτn : 0 < P.τ n := P.τ_pos n hn1
    have hdiv : |(D.RExact (P.time n) - D.RExact (P.time (n - 1))) / P.τ n - R' (P.time n)| =
        |D.RExact (P.time (n - 1)) - D.RExact (P.time n) + R' (P.time n) * P.τ n| / P.τ n := by
      rw [show (D.RExact (P.time n) - D.RExact (P.time (n - 1))) / P.τ n - R' (P.time n) =
          -(D.RExact (P.time (n - 1)) - D.RExact (P.time n) + R' (P.time n) * P.τ n) / P.τ n by
          field_simp [hτn.ne']; ring,
        abs_div, abs_neg, abs_of_pos hτn]
    rw [hdiv, div_le_iff₀ hτn]
    exact habs_w.trans_eq (by ring)
  have hgrid_dt :
      |discreteInner h (f ∘ gridSample (M := M) h D.ϕ (P.time n))
            (bdf1Diff P (fun k ↦ gridSample h D.ϕ (P.time k)) n) -
          discreteInner h (f ∘ gridSample (M := M) h D.ϕ (P.time n))
            (gridSample h D.ϕt (P.time n))| ≤
        L ^ 2 * Kbar * (D.M_t2 / 2) * P.τ n := by
    let phiN := gridSample (M := M) h D.ϕ (P.time n)
    let dtErr : GridFunc M :=
      bdf1Diff P (fun k ↦ gridSample h D.ϕ (P.time k)) n - gridSample h D.ϕt (P.time n)
    have heq :
        discreteInner h (f ∘ phiN) (bdf1Diff P (fun k ↦ gridSample h D.ϕ (P.time k)) n) -
          discreteInner h (f ∘ phiN) (gridSample h D.ϕt (P.time n)) =
          discreteInner h (f ∘ phiN) dtErr := (discreteInner_sub_right h (f ∘ phiN) _ _).symm
    rw [heq]
    have hdt_linfty : linftyNorm dtErr ≤ (D.M_t2 / 2) * P.τ n := by
      refine linftyNorm_le_iff.mpr fun ⟨i, j⟩ ↦ ?_
      let x : ℝ := (i.val : ℝ) * h
      let y : ℝ := (j.val : ℝ) * h
      have htemp := backward_euler_temporal_trunc_le hlt
        (fun t ht ↦ D.hasDeriv_t x y t ⟨ht0.1.trans ht.1, ht.2.trans ht1.2⟩)
        (fun t ht ↦ D.hasDeriv_tt x y t ⟨ht0.1.trans ht.1, ht.2.trans ht1.2⟩)
        (fun t ht ↦ (D.t_bounds t ⟨ht0.1.trans ht.1, ht.2.trans ht1.2⟩ x y).2.1)
      have hval : dtErr (i, j) =
          (D.ϕ (P.time n) (x, y) - D.ϕ (P.time (n - 1)) (x, y)) / (P.time n - P.time (n - 1)) -
            D.ϕt (P.time n) (x, y) := by
        dsimp [dtErr]
        simp only [gridSample_def]
        dsimp only [x, y]; rw [ht_diff]; ring
      rw [hval]
      exact htemp.trans_eq (by rw [ht_diff])
    have hf_linfty : linftyNorm (f ∘ phiN) ≤ Kbar :=
      linftyNorm_le_iff.mpr fun p ↦ by
        simp only [Function.comp_apply, phiN, gridSample_def]
        exact (D.f_bounds _ (abs_le.mp (D.mbp_bound (P.time n) ht1 _ _))).2.1
    have hcs := abs_discreteInner_le h (f ∘ phiN) dtErr
    have hl2_f : discreteL2Norm h (f ∘ phiN) ≤ L * Kbar := by
      calc discreteL2Norm h (f ∘ phiN)
          ≤ (M : ℝ) * h * linftyNorm (f ∘ phiN) := discreteL2Norm_le_mul_linftyNorm hh.le _
        _ = L * linftyNorm (f ∘ phiN) := by rw [← hLM]
        _ ≤ L * Kbar := mul_le_mul_of_nonneg_left hf_linfty D.hL.le
    have hl2_dt : discreteL2Norm h dtErr ≤ L * ((D.M_t2 / 2) * P.τ n) := by
      calc discreteL2Norm h dtErr
          ≤ (M : ℝ) * h * linftyNorm dtErr := discreteL2Norm_le_mul_linftyNorm hh.le _
        _ = L * linftyNorm dtErr := by rw [← hLM]
        _ ≤ L * ((D.M_t2 / 2) * P.τ n) := mul_le_mul_of_nonneg_left hdt_linfty D.hL.le
    calc |discreteInner h (f ∘ phiN) dtErr|
        ≤ discreteL2Norm h (f ∘ phiN) * discreteL2Norm h dtErr := hcs
      _ ≤ (L * Kbar) * (L * ((D.M_t2 / 2) * P.τ n)) :=
          mul_le_mul hl2_f hl2_dt (discreteL2Norm_nonneg _ _) (mul_nonneg D.hL.le D.hKbar)
      _ = L ^ 2 * Kbar * (D.M_t2 / 2) * P.τ n := by ring
  have hquad := D.quad_ft_error_le hh hLM ht1
  have hbdf1R : bdf1Diff P (fun k ↦ D.RExact (P.time k)) n =
      (D.RExact (P.time n) - D.RExact (P.time (n - 1))) / P.τ n := by
    rw [bdf1Diff_apply, smul_eq_mul, one_div_mul_eq_div]
  rw [truncErr3_def, hbdf1R]
  have hdecomp :
      (D.RExact (P.time n) - D.RExact (P.time (n - 1))) / P.τ n +
          discreteInner h (f ∘ gridSample (M := M) h D.ϕ (P.time n))
            (bdf1Diff P (fun k ↦ gridSample h D.ϕ (P.time k)) n) =
        ((D.RExact (P.time n) - D.RExact (P.time (n - 1))) / P.τ n - R' (P.time n)) +
          (discreteInner h (f ∘ gridSample (M := M) h D.ϕ (P.time n))
              (bdf1Diff P (fun k ↦ gridSample h D.ϕ (P.time k)) n) -
            discreteInner h (f ∘ gridSample (M := M) h D.ϕ (P.time n))
              (gridSample h D.ϕt (P.time n))) +
          (discreteInner h (f ∘ gridSample (M := M) h D.ϕ (P.time n))
              (gridSample h D.ϕt (P.time n)) -
            ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
              f (D.ϕ (P.time n) (x, y)) * D.ϕt (P.time n) (x, y)) := by
    dsimp only [R']; ring
  rw [hdecomp]
  set A1 := (D.RExact (P.time n) - D.RExact (P.time (n - 1))) / P.τ n - R' (P.time n)
  set A2 := discreteInner h (f ∘ gridSample (M := M) h D.ϕ (P.time n))
      (bdf1Diff P (fun k ↦ gridSample h D.ϕ (P.time k)) n) -
    discreteInner h (f ∘ gridSample (M := M) h D.ϕ (P.time n))
      (gridSample h D.ϕt (P.time n))
  set A3 := discreteInner h (f ∘ gridSample (M := M) h D.ϕ (P.time n))
      (gridSample h D.ϕt (P.time n)) -
    ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, f (D.ϕ (P.time n) (x, y)) * D.ϕt (P.time n) (x, y)
  have htri : |A1 + A2 + A3| ≤ (|A1| + |A2|) + |A3| :=
    (abs_add_le (A1 + A2) A3).trans (add_le_add (abs_add_le A1 A2) le_rfl)
  calc |A1 + A2 + A3| ≤ (|A1| + |A2|) + |A3| := htri
    _ ≤ (MR' / 2) * P.τ n + L ^ 2 * Kbar * (D.M_t2 / 2) * P.τ n +
          (L ^ 2 * D.M_ft2 / 6) * h ^ 2 :=
        add_le_add (add_le_add hR_mvt hgrid_dt) hquad
    _ = (L ^ 2 * (Kbar * D.M_t2 + Kbar * D.M_t1 ^ 2) / 2 +
          L ^ 2 * Kbar * (D.M_t2 / 2)) * P.τ n +
          (L ^ 2 * D.M_ft2 / 6) * h ^ 2 := by dsimp [MR', C_t]; ring

end SchemeErrorEquations

end Papers.arxiv_2502_04616
