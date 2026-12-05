module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Junquera, "A non-local quenching
   system with coupled and uncoupled singular absorption terms", arXiv:2512.13291,
   https://arxiv.org/abs/2512.13291. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13291.SimultaneousRates
import Papers.arxiv_2512_13291.WellPosedness

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Simultaneous Quenching Rates: Subcritical Coincident-Minimum Regime (Section 5, Theorem 1.4(v))

This module proves Theorem 1.4(v) (`lema.qrate.sim`) of `arXiv:2512.13291v1`:

* `Papers.arxiv_2512_13291.simultaneous_quenching_rate_case_v`: when $p - \beta < 1$ and
  $q - \alpha < 1$, for any simultaneously quenching classical solution $(u, v)$ whose spatial
  minima coincide ($x_u(t) = x_v(t)$) on $[t_{\min}, T)$,
  $$u(x_u(t), t) \sim (T - t)^{\frac{p - 1 - \beta}{pq - (1 + \alpha)(1 + \beta)}}, \qquad
    v(x_u(t), t) \sim (T - t)^{\frac{q - 1 - \alpha}{pq - (1 + \alpha)(1 + \beta)}},$$
  and the identical asymptotic rates hold along $x_v(t)$.

## Source correspondence

* `quenching_system_with_extra_terms_251021.tex`
  (`arXiv:2512.13291v1`): Section 1 (Theorem 1.4(v) / `lema.qrate.sim`, lines 268–272) and
  Section 5 (lines 857–890 and 977–992).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_2512_13291

/-- Theorem 1.4(v) (`lema.qrate.sim`): for $p - \beta < 1$ and $q - \alpha < 1$, if $(u, v)$
is a simultaneously quenching classical solution with $x_u(t) = x_v(t)$ for all
$t \in [t_{\min}, T)$, then
$$u(x_u(t), t) \sim (T - t)^{\frac{p - 1 - \beta}{pq - (1 + \alpha)(1 + \beta)}}, \qquad
  v(x_u(t), t) \sim (T - t)^{\frac{q - 1 - \alpha}{pq - (1 + \alpha)(1 + \beta)}},$$
and the identical asymptotic rates hold along $x_v(t)$. -/
theorem simultaneous_quenching_rate_case_v {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    (hq : Quenches T_fin u v)
    (hp_lt : p - beta < 1) (hq_lt : q - alpha < 1)
    (hsim : IsSimultaneousQuenching T_fin u v)
    {t_min : ℝ} (ht_min : t_min ∈ Set.Ico 0 T_fin)
    (hx_eq : ∀ t ∈ Set.Ico t_min T_fin,
      spatialMinPt hΩ.nonempty hΩ.isBounded (u t) =
        spatialMinPt hΩ.nonempty hΩ.isBounded (v t)) :
    let x_u : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (u t)
    let x_v : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (v t)
    let expU : ℝ := (p - 1 - beta) / (p * q - (1 + alpha) * (1 + beta))
    let expV : ℝ := (q - 1 - alpha) / (p * q - (1 + alpha) * (1 + beta))
    AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expU) (fun t ↦ u t (x_u t)) ∧
    AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expV) (fun t ↦ v t (x_u t)) ∧
    AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expU) (fun t ↦ u t (x_v t)) ∧
    AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expV) (fun t ↦ v t (x_v t)) := by
  dsimp only
  have hsim' := (isSimultaneousQuenching_iff T_fin u v).mp hsim
  have hlim_u := tendsto_spatialMin_of_quenchesComponent hΩ hJ hp hsol hsim'.1
  have hlim_v := tendsto_spatialMin_of_quenchesComponent hΩ hJ (isPosParams_swap_sim hp)
    (isClassicalSolution_swap_sim hsol) hsim'.2
  have hlim_v_xu : Tendsto (fun t ↦ v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)))
      (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0) := by
    refine hlim_v.congr' (Filter.mem_of_superset (Ico_mem_nhdsLT ht_min.2) fun t ht ↦ ?_)
    change spatialMin (v t) = v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))
    rw [hx_eq t ht, spatialMinPt_spec hΩ.nonempty hΩ.isBounded (v t)]
  have hlim_u_xv : Tendsto (fun t ↦ u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)))
      (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0) := by
    refine hlim_u.congr' (Filter.mem_of_superset (Ico_mem_nhdsLT ht_min.2) fun t ht ↦ ?_)
    change spatialMin (u t) = u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))
    rw [← hx_eq t ht, spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)]
  obtain ⟨t₁, ht₁, hrhs_u⟩ :=
    rhs_u_asymp_at_spatialMinPt hΩ hJ hp hsol hq.pos_time hlim_u hlim_v_xu
  obtain ⟨t₂, ht₂, hrhs_v⟩ := rhs_u_asymp_at_spatialMinPt hΩ hJ (isPosParams_swap_sim hp)
    (isClassicalSolution_swap_sim hsol) hq.pos_time hlim_v hlim_u_xv
  dsimp only at hrhs_u hrhs_v
  let t₃ : ℝ := max t_min (max t₁ t₂)
  have ht₃ : t₃ ∈ Set.Ico 0 T_fin :=
    ⟨le_max_of_le_left ht_min.1, max_lt ht_min.2 (max_lt ht₁.2 ht₂.2)⟩
  let ru : ℝ := 1 + alpha - q
  let rv : ℝ := 1 + beta - p
  have hru : 0 < ru := by dsimp [ru]; linarith
  have hrv : 0 < rv := by dsimp [rv]; linarith
  have hint_rel : ∀ t ∈ Set.Ico t₃ T_fin, ∀ s ∈ Set.Ico t T_fin,
      (lam * ru / 2) * ((spatialMin (v t)) ^ rv - (spatialMin (v s)) ^ rv) ≤
        (3 * mu * rv / 2) * ((spatialMin (u t)) ^ ru - (spatialMin (u s)) ^ ru) ∧
      (mu * rv / 2) * ((spatialMin (u t)) ^ ru - (spatialMin (u s)) ^ ru) ≤
        (3 * lam * ru / 2) * ((spatialMin (v t)) ^ rv - (spatialMin (v s)) ^ rv) := by
    intro t ht s hs
    have hIcc_ts : Set.Icc t s ⊆ timeInterval (T_fin : WithTop ℝ) := by
      intro τ hτ
      rw [timeInterval_coe]
      exact ⟨ht₃.1.trans (ht.1.trans hτ.1), hτ.2.trans_lt hs.2⟩
    have hftc_u := spatialMin_rpow_sub_eq_integral hΩ hsol ru hs.1 hIcc_ts
    have hftc_v := spatialMin_rpow_sub_eq_integral hΩ (isClassicalSolution_swap_sim hsol)
      rv hs.1 hIcc_ts
    dsimp only at hftc_u hftc_v
    have hcont_u : ContinuousOn (fun τ ↦ spatialMin (u τ)) (Set.Icc t s) :=
      (continuous_spatialMin hΩ.nonempty hΩ.isBounded).comp_continuousOn
        (hsol.continuousOn_u.mono hIcc_ts)
    have hcont_v : ContinuousOn (fun τ ↦ spatialMin (v τ)) (Set.Icc t s) :=
      (continuous_spatialMin hΩ.nonempty hΩ.isBounded).comp_continuousOn
        (hsol.continuousOn_v.mono hIcc_ts)
    have hpos_mu : ∀ τ ∈ Set.Icc t s, 0 < spatialMin (u τ) := fun τ hτ ↦
      spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u τ) (hsol.u_pos (hIcc_ts hτ))
    have hpos_mv : ∀ τ ∈ Set.Icc t s, 0 < spatialMin (v τ) := fun τ hτ ↦
      spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (v τ) (hsol.v_pos (hIcc_ts hτ))
    let g : ℝ → ℝ := fun τ ↦ (spatialMin (u τ)) ^ (-q) * (spatialMin (v τ)) ^ (-p)
    have hg_cont : ContinuousOn g (Set.Icc t s) :=
      (hcont_u.rpow_const fun τ hτ ↦ Or.inl (hpos_mu τ hτ).ne').mul
        (hcont_v.rpow_const fun τ hτ ↦ Or.inl (hpos_mv τ hτ).ne')
    have hg_int : IntervalIntegrable g volume t s := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1]
      exact hg_cont.integrableOn_Icc
    have hg_nn : ∀ τ ∈ Set.Icc t s, 0 ≤ g τ := fun τ hτ ↦
      mul_nonneg (Real.rpow_nonneg (hpos_mu τ hτ).le _) (Real.rpow_nonneg (hpos_mv τ hτ).le _)
    have h_u_pw : ∀ τ ∈ Set.Icc t s,
        -(3 * lam * ru / 2) * g τ ≤
          ru * (spatialMin (u τ)) ^ (ru - 1) *
            (nonlocalDiff Ω J (u τ) (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ)) -
              lam * (v τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-p) *
                (u τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-alpha)) ∧
        ru * (spatialMin (u τ)) ^ (ru - 1) *
          (nonlocalDiff Ω J (u τ) (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ)) -
            lam * (v τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-p) *
              (u τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-alpha)) ≤
          -(lam * ru / 2) * g τ := by
      intro τ hτ
      have hτ_min : τ ∈ Set.Ico t_min T_fin :=
        ⟨(le_max_left _ _).trans (ht.1.trans hτ.1), hτ.2.trans_lt hs.2⟩
      have hτ1 : τ ∈ Set.Ico t₁ T_fin :=
        ⟨((le_max_left _ _).trans (le_max_right _ _)).trans (ht.1.trans hτ.1),
          hτ.2.trans_lt hs.2⟩
      have hmu_p := hpos_mu τ hτ
      have hmv_p := hpos_mv τ hτ
      have hux : u τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ)) = spatialMin (u τ) :=
        spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u τ)
      have hvx : v τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ)) = spatialMin (v τ) := by
        rw [hx_eq τ hτ_min, spatialMinPt_spec hΩ.nonempty hΩ.isBounded (v τ)]
      have hpre_nn : 0 ≤ ru * (spatialMin (u τ)) ^ (ru - 1) :=
        mul_nonneg hru.le (Real.rpow_nonneg hmu_p.le _)
      have hlo := mul_le_mul_of_nonneg_left (hrhs_u τ hτ1).1 hpre_nn
      have hhi := mul_le_mul_of_nonneg_left (hrhs_u τ hτ1).2 hpre_nn
      have hpow_u : (spatialMin (u τ)) ^ (ru - 1) * (spatialMin (u τ)) ^ (-alpha) =
          (spatialMin (u τ)) ^ (-q) := by
        rw [← Real.rpow_add hmu_p]
        congr 1; dsimp [ru]; ring
      rw [hux, hvx] at hlo hhi
      have hid1 : ru * (spatialMin (u τ)) ^ (ru - 1) *
          (-(3 * lam / 2) * (spatialMin (v τ)) ^ (-p) * (spatialMin (u τ)) ^ (-alpha)) =
          -(3 * lam * ru / 2) * g τ := by
        dsimp [g]
        calc ru * (spatialMin (u τ)) ^ (ru - 1) *
              (-(3 * lam / 2) * (spatialMin (v τ)) ^ (-p) * (spatialMin (u τ)) ^ (-alpha))
            = -(3 * lam * ru / 2) *
                (((spatialMin (u τ)) ^ (ru - 1) * (spatialMin (u τ)) ^ (-alpha)) *
                  (spatialMin (v τ)) ^ (-p)) := by ring
          _ = -(3 * lam * ru / 2) * ((spatialMin (u τ)) ^ (-q) * (spatialMin (v τ)) ^ (-p)) := by
                rw [hpow_u]
      have hid2 : ru * (spatialMin (u τ)) ^ (ru - 1) *
          (-(lam / 2) * (spatialMin (v τ)) ^ (-p) * (spatialMin (u τ)) ^ (-alpha)) =
          -(lam * ru / 2) * g τ := by
        dsimp [g]
        calc ru * (spatialMin (u τ)) ^ (ru - 1) *
              (-(lam / 2) * (spatialMin (v τ)) ^ (-p) * (spatialMin (u τ)) ^ (-alpha))
            = -(lam * ru / 2) *
                (((spatialMin (u τ)) ^ (ru - 1) * (spatialMin (u τ)) ^ (-alpha)) *
                  (spatialMin (v τ)) ^ (-p)) := by ring
          _ = -(lam * ru / 2) * ((spatialMin (u τ)) ^ (-q) * (spatialMin (v τ)) ^ (-p)) := by
                rw [hpow_u]
      exact ⟨by rw [hux, hvx, ← hid1]; exact hlo, by rw [hux, hvx, ← hid2]; exact hhi⟩
    have h_v_pw : ∀ τ ∈ Set.Icc t s,
        -(3 * mu * rv / 2) * g τ ≤
          rv * (spatialMin (v τ)) ^ (rv - 1) *
            (nonlocalDiff Ω J (v τ) (spatialMinPt hΩ.nonempty hΩ.isBounded (v τ)) -
              mu * (u τ (spatialMinPt hΩ.nonempty hΩ.isBounded (v τ))) ^ (-q) *
                (v τ (spatialMinPt hΩ.nonempty hΩ.isBounded (v τ))) ^ (-beta)) ∧
        rv * (spatialMin (v τ)) ^ (rv - 1) *
          (nonlocalDiff Ω J (v τ) (spatialMinPt hΩ.nonempty hΩ.isBounded (v τ)) -
            mu * (u τ (spatialMinPt hΩ.nonempty hΩ.isBounded (v τ))) ^ (-q) *
              (v τ (spatialMinPt hΩ.nonempty hΩ.isBounded (v τ))) ^ (-beta)) ≤
          -(mu * rv / 2) * g τ := by
      intro τ hτ
      have hτ_min : τ ∈ Set.Ico t_min T_fin :=
        ⟨(le_max_left _ _).trans (ht.1.trans hτ.1), hτ.2.trans_lt hs.2⟩
      have hτ2 : τ ∈ Set.Ico t₂ T_fin :=
        ⟨((le_max_right _ _).trans (le_max_right _ _)).trans (ht.1.trans hτ.1),
          hτ.2.trans_lt hs.2⟩
      have hmu_p := hpos_mu τ hτ
      have hmv_p := hpos_mv τ hτ
      have hvx : v τ (spatialMinPt hΩ.nonempty hΩ.isBounded (v τ)) = spatialMin (v τ) :=
        spatialMinPt_spec hΩ.nonempty hΩ.isBounded (v τ)
      have hux : u τ (spatialMinPt hΩ.nonempty hΩ.isBounded (v τ)) = spatialMin (u τ) := by
        rw [← hx_eq τ hτ_min, spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u τ)]
      have hpre_nn : 0 ≤ rv * (spatialMin (v τ)) ^ (rv - 1) :=
        mul_nonneg hrv.le (Real.rpow_nonneg hmv_p.le _)
      have hlo := mul_le_mul_of_nonneg_left (hrhs_v τ hτ2).1 hpre_nn
      have hhi := mul_le_mul_of_nonneg_left (hrhs_v τ hτ2).2 hpre_nn
      have hpow_v : (spatialMin (v τ)) ^ (rv - 1) * (spatialMin (v τ)) ^ (-beta) =
          (spatialMin (v τ)) ^ (-p) := by
        rw [← Real.rpow_add hmv_p]
        congr 1; dsimp [rv]; ring
      rw [hux, hvx] at hlo hhi
      have hid1 : rv * (spatialMin (v τ)) ^ (rv - 1) *
          (-(3 * mu / 2) * (spatialMin (u τ)) ^ (-q) * (spatialMin (v τ)) ^ (-beta)) =
          -(3 * mu * rv / 2) * g τ := by
        dsimp [g]
        calc rv * (spatialMin (v τ)) ^ (rv - 1) *
              (-(3 * mu / 2) * (spatialMin (u τ)) ^ (-q) * (spatialMin (v τ)) ^ (-beta))
            = -(3 * mu * rv / 2) *
                ((spatialMin (u τ)) ^ (-q) *
                  ((spatialMin (v τ)) ^ (rv - 1) * (spatialMin (v τ)) ^ (-beta))) := by ring
          _ = -(3 * mu * rv / 2) * ((spatialMin (u τ)) ^ (-q) * (spatialMin (v τ)) ^ (-p)) := by
                rw [hpow_v]
      have hid2 : rv * (spatialMin (v τ)) ^ (rv - 1) *
          (-(mu / 2) * (spatialMin (u τ)) ^ (-q) * (spatialMin (v τ)) ^ (-beta)) =
          -(mu * rv / 2) * g τ := by
        dsimp [g]
        calc rv * (spatialMin (v τ)) ^ (rv - 1) *
              (-(mu / 2) * (spatialMin (u τ)) ^ (-q) * (spatialMin (v τ)) ^ (-beta))
            = -(mu * rv / 2) *
                ((spatialMin (u τ)) ^ (-q) *
                  ((spatialMin (v τ)) ^ (rv - 1) * (spatialMin (v τ)) ^ (-beta))) := by ring
          _ = -(mu * rv / 2) * ((spatialMin (u τ)) ^ (-q) * (spatialMin (v τ)) ^ (-p)) := by
                rw [hpow_v]
      exact ⟨by rw [hux, hvx, ← hid1]; exact hlo, by rw [hux, hvx, ← hid2]; exact hhi⟩
    have hint_u_fn : IntervalIntegrable
        (fun τ ↦ ru * (spatialMin (u τ)) ^ (ru - 1) *
          (nonlocalDiff Ω J (u τ) (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ)) -
            lam * (v τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-p) *
              (u τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-alpha)))
        volume t s := by
      obtain ⟨_, hae_diff, hdanskin⟩ := danskin_spatialMin_deriv_ae hΩ hsol hs.1 hIcc_ts
      obtain ⟨K_m, hK_m⟩ := lipschitzOnWith_spatialMin_u_sim hΩ hsol hs.1 hIcc_ts
      obtain ⟨t_a, ht_a_mem, ht_a⟩ :=
        isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hs.1) hcont_u
      obtain ⟨t_b, _, ht_b⟩ :=
        isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hs.1) hcont_u
      have hc0 : 0 < spatialMin (u t_a) := hpos_mu t_a ht_a_mem
      let M0 : ℝ := |ru| * max ((spatialMin (u t_a)) ^ (ru - 1)) ((spatialMin (u t_b)) ^ (ru - 1))
      have hM0_nn : 0 ≤ M0 :=
        mul_nonneg (abs_nonneg _) (le_max_of_le_left (Real.rpow_nonneg hc0.le _))
      have hL0 : LipschitzOnWith ⟨M0, hM0_nn⟩ (fun y : ℝ ↦ y ^ ru)
          (Set.Icc (spatialMin (u t_a)) (spatialMin (u t_b))) := by
        refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ)
          (fun y hy ↦ (Real.hasDerivAt_rpow_const
            (Or.inl (hc0.trans_le hy.1).ne')).differentiableAt)
          (fun y hy ↦ ?_) (convex_Icc _ _)
        have hy_pos : 0 < y := hc0.trans_le hy.1
        have hderiv : deriv (fun x : ℝ ↦ x ^ ru) y = ru * y ^ (ru - 1) :=
          (Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')).deriv
        change (‖deriv (fun x : ℝ ↦ x ^ ru) y‖₊ : ℝ) ≤ M0
        rw [hderiv, coe_nnNorm, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ru)
        rcases le_total (ru - 1) 0 with hle | hge
        · exact (Real.rpow_le_rpow_of_nonpos hc0 hy.1 hle).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow hy_pos.le hy.2 hge).trans (le_max_right _ _)
      have hac0 : AbsolutelyContinuousOnInterval (fun τ ↦ (spatialMin (u τ)) ^ ru) t s := by
        have hcomp0 : LipschitzOnWith (⟨M0, hM0_nn⟩ * K_m)
            (fun τ ↦ (spatialMin (u τ)) ^ ru) (Set.uIcc t s) := by
          rw [Set.uIcc_of_le hs.1]
          exact hL0.comp hK_m fun τ hτ ↦ ⟨ht_a hτ, ht_b hτ⟩
        exact hcomp0.absolutelyContinuousOnInterval
      refine hac0.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
      have hne_a : ∀ᶠ τ in ae (volume : Measure ℝ), τ ≠ t := ae_iff.mpr (by simp)
      have hne_b : ∀ᶠ τ in ae (volume : Measure ℝ), τ ≠ s := ae_iff.mpr (by simp)
      filter_upwards [hae_diff, hne_a, hne_b] with τ hdiff hτa hτb hτ_mem
      rw [Set.uIoc_of_le hs.1] at hτ_mem
      have hτ_icc : τ ∈ Set.Icc t s := ⟨hτ_mem.1.le, hτ_mem.2⟩
      have hτ_oo : τ ∈ Set.Ioo t s :=
        ⟨lt_of_le_of_ne hτ_mem.1.le (Ne.symm hτa), lt_of_le_of_ne hτ_mem.2 hτb⟩
      have hm_diff := hdiff hτ_icc
      have hm_pos : 0 < spatialMin (u τ) := hc0.trans_le (ht_a hτ_icc)
      have hchain : HasDerivAt (fun r ↦ (spatialMin (u r)) ^ ru)
          (ru * (spatialMin (u τ)) ^ (ru - 1) * deriv (fun r ↦ spatialMin (u r)) τ) τ := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_rpow_const (Or.inl hm_pos.ne') (p := ru)).comp τ hm_diff.hasDerivAt
      rw [hchain.deriv, hdanskin τ hτ_oo hm_diff]
    have hint_v_fn : IntervalIntegrable
        (fun τ ↦ rv * (spatialMin (v τ)) ^ (rv - 1) *
          (nonlocalDiff Ω J (v τ) (spatialMinPt hΩ.nonempty hΩ.isBounded (v τ)) -
            mu * (u τ (spatialMinPt hΩ.nonempty hΩ.isBounded (v τ))) ^ (-q) *
              (v τ (spatialMinPt hΩ.nonempty hΩ.isBounded (v τ))) ^ (-beta)))
        volume t s := by
      obtain ⟨_, hae_diff, hdanskin⟩ :=
        danskin_spatialMin_deriv_ae hΩ (isClassicalSolution_swap_sim hsol) hs.1 hIcc_ts
      obtain ⟨K_m, hK_m⟩ :=
        lipschitzOnWith_spatialMin_u_sim hΩ (isClassicalSolution_swap_sim hsol) hs.1 hIcc_ts
      obtain ⟨t_a, ht_a_mem, ht_a⟩ :=
        isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hs.1) hcont_v
      obtain ⟨t_b, _, ht_b⟩ :=
        isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hs.1) hcont_v
      have hc0 : 0 < spatialMin (v t_a) := hpos_mv t_a ht_a_mem
      let M0 : ℝ := |rv| * max ((spatialMin (v t_a)) ^ (rv - 1)) ((spatialMin (v t_b)) ^ (rv - 1))
      have hM0_nn : 0 ≤ M0 :=
        mul_nonneg (abs_nonneg _) (le_max_of_le_left (Real.rpow_nonneg hc0.le _))
      have hL0 : LipschitzOnWith ⟨M0, hM0_nn⟩ (fun y : ℝ ↦ y ^ rv)
          (Set.Icc (spatialMin (v t_a)) (spatialMin (v t_b))) := by
        refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ)
          (fun y hy ↦ (Real.hasDerivAt_rpow_const
            (Or.inl (hc0.trans_le hy.1).ne')).differentiableAt)
          (fun y hy ↦ ?_) (convex_Icc _ _)
        have hy_pos : 0 < y := hc0.trans_le hy.1
        have hderiv : deriv (fun x : ℝ ↦ x ^ rv) y = rv * y ^ (rv - 1) :=
          (Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')).deriv
        change (‖deriv (fun x : ℝ ↦ x ^ rv) y‖₊ : ℝ) ≤ M0
        rw [hderiv, coe_nnNorm, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg rv)
        rcases le_total (rv - 1) 0 with hle | hge
        · exact (Real.rpow_le_rpow_of_nonpos hc0 hy.1 hle).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow hy_pos.le hy.2 hge).trans (le_max_right _ _)
      have hac0 : AbsolutelyContinuousOnInterval (fun τ ↦ (spatialMin (v τ)) ^ rv) t s := by
        have hcomp0 : LipschitzOnWith (⟨M0, hM0_nn⟩ * K_m)
            (fun τ ↦ (spatialMin (v τ)) ^ rv) (Set.uIcc t s) := by
          rw [Set.uIcc_of_le hs.1]
          exact hL0.comp hK_m fun τ hτ ↦ ⟨ht_a hτ, ht_b hτ⟩
        exact hcomp0.absolutelyContinuousOnInterval
      refine hac0.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
      have hne_a : ∀ᶠ τ in ae (volume : Measure ℝ), τ ≠ t := ae_iff.mpr (by simp)
      have hne_b : ∀ᶠ τ in ae (volume : Measure ℝ), τ ≠ s := ae_iff.mpr (by simp)
      filter_upwards [hae_diff, hne_a, hne_b] with τ hdiff hτa hτb hτ_mem
      rw [Set.uIoc_of_le hs.1] at hτ_mem
      have hτ_icc : τ ∈ Set.Icc t s := ⟨hτ_mem.1.le, hτ_mem.2⟩
      have hτ_oo : τ ∈ Set.Ioo t s :=
        ⟨lt_of_le_of_ne hτ_mem.1.le (Ne.symm hτa), lt_of_le_of_ne hτ_mem.2 hτb⟩
      have hm_diff := hdiff hτ_icc
      have hm_pos : 0 < spatialMin (v τ) := hc0.trans_le (ht_a hτ_icc)
      have hchain : HasDerivAt (fun r ↦ (spatialMin (v r)) ^ rv)
          (rv * (spatialMin (v τ)) ^ (rv - 1) * deriv (fun r ↦ spatialMin (v r)) τ) τ := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_rpow_const (Or.inl hm_pos.ne') (p := rv)).comp τ hm_diff.hasDerivAt
      rw [hchain.deriv, hdanskin τ hτ_oo hm_diff]
    have hu_lo := intervalIntegral.integral_mono_on hs.1
      (hg_int.const_mul (-(3 * lam * ru / 2))) hint_u_fn fun τ hτ ↦ (h_u_pw τ hτ).1
    have hu_hi := intervalIntegral.integral_mono_on hs.1
      hint_u_fn (hg_int.const_mul (-(lam * ru / 2))) fun τ hτ ↦ (h_u_pw τ hτ).2
    have hv_lo := intervalIntegral.integral_mono_on hs.1
      (hg_int.const_mul (-(3 * mu * rv / 2))) hint_v_fn fun τ hτ ↦ (h_v_pw τ hτ).1
    have hv_hi := intervalIntegral.integral_mono_on hs.1
      hint_v_fn (hg_int.const_mul (-(mu * rv / 2))) fun τ hτ ↦ (h_v_pw τ hτ).2
    rw [intervalIntegral.integral_const_mul] at hu_lo hu_hi hv_lo hv_hi
    rw [← hftc_u] at hu_lo hu_hi
    rw [← hftc_v] at hv_lo hv_hi
    let I : ℝ := ∫ τ in t..s, g τ
    have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hs.1 hg_nn
    have h1 : (lam * ru / 2) * I ≤ (spatialMin (u t)) ^ ru - (spatialMin (u s)) ^ ru := by
      linarith [show -(lam * ru / 2) * I = -((lam * ru / 2) * I) by ring]
    have h2 : (spatialMin (u t)) ^ ru - (spatialMin (u s)) ^ ru ≤ (3 * lam * ru / 2) * I := by
      linarith [show -(3 * lam * ru / 2) * I = -((3 * lam * ru / 2) * I) by ring]
    have h3 : (mu * rv / 2) * I ≤ (spatialMin (v t)) ^ rv - (spatialMin (v s)) ^ rv := by
      linarith [show -(mu * rv / 2) * I = -((mu * rv / 2) * I) by ring]
    have h4 : (spatialMin (v t)) ^ rv - (spatialMin (v s)) ^ rv ≤ (3 * mu * rv / 2) * I := by
      linarith [show -(3 * mu * rv / 2) * I = -((3 * mu * rv / 2) * I) by ring]
    refine ⟨?_, ?_⟩
    · have hm1 := mul_le_mul_of_nonneg_left h4 (by positivity [hp.lam_pos] : 0 ≤ lam * ru / 2)
      have hm2 := mul_le_mul_of_nonneg_left h1 (by positivity [hp.mu_pos] : 0 ≤ 3 * mu * rv / 2)
      linarith [show (lam * ru / 2) * ((3 * mu * rv / 2) * I) =
        (3 * mu * rv / 2) * ((lam * ru / 2) * I) by ring]
    · have hm1 := mul_le_mul_of_nonneg_left h2 (by positivity [hp.mu_pos] : 0 ≤ mu * rv / 2)
      have hm2 := mul_le_mul_of_nonneg_left h3 (by positivity [hp.lam_pos] : 0 ≤ 3 * lam * ru / 2)
      linarith [show (mu * rv / 2) * ((3 * lam * ru / 2) * I) =
        (3 * lam * ru / 2) * ((mu * rv / 2) * I) by ring]
  have hlim_pow_u : Tendsto (fun s ↦ (spatialMin (u s)) ^ ru)
      (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0) := by
    simpa [Real.zero_rpow hru.ne'] using hlim_u.rpow_const (Or.inr hru.le)
  have hlim_pow_v : Tendsto (fun s ↦ (spatialMin (v s)) ^ rv)
      (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0) := by
    simpa [Real.zero_rpow hrv.ne'] using hlim_v.rpow_const (Or.inr hrv.le)
  have heq_pow : AsympEquiv T_fin
      (fun t ↦ (spatialMin (u t)) ^ ru) (fun t ↦ (spatialMin (v t)) ^ rv) := by
    refine AsympEquiv.of_eventually
      ⟨(mu * rv) / (3 * lam * ru), by positivity [hp.lam_pos, hp.mu_pos],
        (3 * mu * rv) / (lam * ru), by positivity [hp.lam_pos, hp.mu_pos],
        t₃, ht₃, fun t ht ↦ ?_⟩
    have hnhds_ts : Set.Ico t T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT ht.2
    have hl1 :
        Tendsto (fun s ↦ (lam * ru / 2) * ((spatialMin (v t)) ^ rv - (spatialMin (v s)) ^ rv))
          (nhdsWithin T_fin (Set.Iio T_fin))
          (nhds ((lam * ru / 2) * ((spatialMin (v t)) ^ rv - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hlim_pow_v)
    have hr1 :
        Tendsto (fun s ↦ (3 * mu * rv / 2) * ((spatialMin (u t)) ^ ru - (spatialMin (u s)) ^ ru))
          (nhdsWithin T_fin (Set.Iio T_fin))
          (nhds ((3 * mu * rv / 2) * ((spatialMin (u t)) ^ ru - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hlim_pow_u)
    have hl2 :
        Tendsto (fun s ↦ (mu * rv / 2) * ((spatialMin (u t)) ^ ru - (spatialMin (u s)) ^ ru))
          (nhdsWithin T_fin (Set.Iio T_fin))
          (nhds ((mu * rv / 2) * ((spatialMin (u t)) ^ ru - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hlim_pow_u)
    have hr2 :
        Tendsto (fun s ↦ (3 * lam * ru / 2) * ((spatialMin (v t)) ^ rv - (spatialMin (v s)) ^ rv))
          (nhdsWithin T_fin (Set.Iio T_fin))
          (nhds ((3 * lam * ru / 2) * ((spatialMin (v t)) ^ rv - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hlim_pow_v)
    have hlim1 := le_of_tendsto_of_tendsto hl1 hr1
      (Filter.mem_of_superset hnhds_ts fun s hs ↦ (hint_rel t ht s hs).1)
    have hlim2 := le_of_tendsto_of_tendsto hl2 hr2
      (Filter.mem_of_superset hnhds_ts fun s hs ↦ (hint_rel t ht s hs).2)
    have hc_u : 0 < lam * ru := mul_pos hp.lam_pos hru
    have hc_v : 0 < mu * rv := mul_pos hp.mu_pos hrv
    refine ⟨?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_le_iff₀' (by linarith : 0 < 3 * lam * ru)]
      linarith
    · rw [div_mul_eq_mul_div, le_div_iff₀' hc_u]
      linarith
  have hpos_u : ∀ t ∈ Set.Ico 0 T_fin, 0 < spatialMin (u t) := fun t ht ↦
    spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u t)
      (hsol.u_pos (by rw [timeInterval_coe]; exact ht))
  have hpos_v : ∀ t ∈ Set.Ico 0 T_fin, 0 < spatialMin (v t) := fun t ht ↦
    spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (v t)
      (hsol.v_pos (by rw [timeInterval_coe]; exact ht))
  have hvp_xu : AsympEquiv T_fin
      (fun t ↦ (spatialMin (u t)) ^ (-p * ru / rv))
      (fun t ↦ (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (-p)) := by
    have hpow := heq_pow.rpow_of_nonpos (neg_nonpos.mpr (div_nonneg hp.p_pos.le hrv.le))
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_pos_of_pos (hpos_u t ht) _⟩
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_pos_of_pos (hpos_v t ht) _⟩
    refine (hpow.congr_left ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩).congr_right
      ⟨t_min, ht_min, fun t ht ↦ ?_⟩
    · rw [← Real.rpow_mul (hpos_u t ht).le]; congr 1; ring
    · rw [← Real.rpow_mul (hpos_v t ⟨ht_min.1.trans ht.1, ht.2⟩).le,
        hx_eq t ht, spatialMinPt_spec hΩ.nonempty hΩ.isBounded (v t)]
      congr 1; field_simp [hrv.ne']
  let Δ : ℝ := p * q - (1 + alpha) * (1 + beta)
  let D_Δ : ℝ := -Δ
  have hD_id : D_Δ = ru * p + rv * (1 + alpha) := by dsimp [D_Δ, Δ, ru, rv]; ring
  have hD : 0 < D_Δ := by
    rw [hD_id]
    have ha1 : 0 < 1 + alpha := by linarith [hp.alpha_pos]
    positivity [hp.p_pos]
  let γ : ℝ := D_Δ / rv
  have hγ : 0 < γ := div_pos hD hrv
  have hγ_id : γ - 1 - p * ru / rv = alpha := by
    have hp_val : p = 1 + beta - rv := by dsimp [rv]; ring
    have hq_val : q = 1 + alpha - ru := by dsimp [ru]; ring
    dsimp [γ, D_Δ, Δ]
    rw [hp_val, hq_val]
    field_simp [hrv.ne']
    ring
  rw [asympEquiv_iff] at hvp_xu
  rcases hvp_xu with ⟨C₁, hC₁, C₂, hC₂, t₄, ht₄, hvp_bd⟩
  let t₀ : ℝ := max t₁ t₄
  have ht₀ : t₀ ∈ Set.Ico 0 T_fin := ⟨le_max_of_le_left ht₁.1, max_lt ht₁.2 ht₄.2⟩
  let B₁ : ℝ := γ * (lam / 2) * C₁
  let B₂ : ℝ := γ * (3 * lam / 2) * C₂
  have hB₁ : 0 < B₁ := by positivity [hp.lam_pos]
  have hB₂ : 0 < B₂ := by positivity [hp.lam_pos]
  have hrhs_pow : ∀ t ∈ Set.Ico t₀ T_fin,
      let x_u := spatialMinPt hΩ.nonempty hΩ.isBounded (u t);
      -B₂ ≤ γ * (spatialMin (u t)) ^ (γ - 1) *
        (nonlocalDiff Ω J (u t) x_u - lam * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha)) ∧
      γ * (spatialMin (u t)) ^ (γ - 1) *
        (nonlocalDiff Ω J (u t) x_u - lam * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha)) ≤ -B₁ := by
    intro t ht x_u
    have ht1 : t ∈ Set.Ico t₁ T_fin := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
    have ht4 : t ∈ Set.Ico t₄ T_fin := ⟨(le_max_right _ _).trans ht.1, ht.2⟩
    have hm_pos := hpos_u t ⟨ht₀.1.trans ht.1, ht.2⟩
    have hux : u t x_u = spatialMin (u t) := spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)
    have hpre_nn : 0 ≤ γ * (spatialMin (u t)) ^ (γ - 1) :=
      mul_nonneg hγ.le (Real.rpow_nonneg hm_pos.le _)
    have hmul_lo := mul_le_mul_of_nonneg_left (hrhs_u t ht1).1 hpre_nn
    have hmul_hi := mul_le_mul_of_nonneg_left (hrhs_u t ht1).2 hpre_nn
    have hcancel : (spatialMin (u t)) ^ (γ - 1) *
        ((spatialMin (u t)) ^ (-p * ru / rv) * (spatialMin (u t)) ^ (-alpha)) = 1 := by
      rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
      have hexp : γ - 1 + (-p * ru / rv + -alpha) = 0 := by
        calc γ - 1 + (-p * ru / rv + -alpha) = (γ - 1 - p * ru / rv) - alpha := by ring
          _ = alpha - alpha := by rw [hγ_id]
          _ = 0 := sub_self alpha
      rw [hexp, Real.rpow_zero]
    have hvp1 := (hvp_bd t ht4).1
    have hvp2 := (hvp_bd t ht4).2
    have hup_nn : 0 ≤ (spatialMin (u t)) ^ (-alpha) := Real.rpow_nonneg hm_pos.le _
    refine ⟨?_, ?_⟩
    · calc -B₂ = -B₂ * ((spatialMin (u t)) ^ (γ - 1) *
              ((spatialMin (u t)) ^ (-p * ru / rv) * (spatialMin (u t)) ^ (-alpha))) := by
            rw [hcancel, mul_one]
        _ = γ * (spatialMin (u t)) ^ (γ - 1) *
              (-(3 * lam / 2) * (C₂ * (spatialMin (u t)) ^ (-p * ru / rv)) *
                (spatialMin (u t)) ^ (-alpha)) := by
            dsimp [B₂]; ring
        _ ≤ γ * (spatialMin (u t)) ^ (γ - 1) *
              (-(3 * lam / 2) * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha)) := by
            refine mul_le_mul_of_nonneg_left ?_ hpre_nn
            rw [hux]
            nlinarith [mul_le_mul_of_nonneg_right hvp2 hup_nn, hp.lam_pos]
        _ ≤ _ := hmul_lo
    · calc _ ≤ γ * (spatialMin (u t)) ^ (γ - 1) *
              (-(lam / 2) * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha)) := hmul_hi
        _ ≤ γ * (spatialMin (u t)) ^ (γ - 1) *
              (-(lam / 2) * (C₁ * (spatialMin (u t)) ^ (-p * ru / rv)) *
                (spatialMin (u t)) ^ (-alpha)) := by
            refine mul_le_mul_of_nonneg_left ?_ hpre_nn
            rw [hux]
            nlinarith [mul_le_mul_of_nonneg_right hvp1 hup_nn, hp.lam_pos]
        _ = -B₁ * ((spatialMin (u t)) ^ (γ - 1) *
              ((spatialMin (u t)) ^ (-p * ru / rv) * (spatialMin (u t)) ^ (-alpha))) := by
            dsimp [B₁]; ring
        _ = -B₁ := by rw [hcancel, mul_one]
  have hu_min_rate := asympEquiv_spatialMin_rpow_of_rhs_bounds hΩ hsol hlim_u
    hγ hB₁ hB₂ ht₀ hrhs_pow
  have hexpU_eq : (1 : ℝ) / γ = (p - 1 - beta) / Δ := by
    dsimp [γ, D_Δ, rv]
    rw [one_div_div]
    ring
  rw [hexpU_eq] at hu_min_rate
  have hu_xu_rate : AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ ((p - 1 - beta) / Δ))
      (fun t ↦ u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) :=
    hu_min_rate.congr_right ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t _ ↦
      (spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)).symm⟩
  have hv_min_rate : AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ ((q - 1 - alpha) / Δ))
      (fun t ↦ spatialMin (v t)) := by
    have hpow := heq_pow.rpow_of_nonneg (one_div_nonneg.mpr hrv.le)
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_nonneg (hpos_u t ht).le _⟩
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_nonneg (hpos_v t ht).le _⟩
    have hpow' : AsympEquiv T_fin
        (fun t ↦ (spatialMin (u t)) ^ (ru / rv)) (fun t ↦ spatialMin (v t)) := by
      refine (hpow.congr_left ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩).congr_right
        ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩
      · rw [← Real.rpow_mul (hpos_u t ht).le]; congr 1; ring
      · rw [← Real.rpow_mul (hpos_v t ht).le, mul_one_div_cancel hrv.ne', Real.rpow_one]
    have hpow_T := hu_min_rate.rpow_of_nonneg (div_nonneg hru.le hrv.le)
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _⟩
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ (hpos_u t ht).le⟩
    refine (hpow_T.trans hpow').congr_left ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩
    rw [← Real.rpow_mul (sub_nonneg.mpr ht.2.le)]
    congr 1
    have hΔ_ne : Δ ≠ 0 := by
      have : Δ = -D_Δ := by dsimp [D_Δ]; ring
      rw [this]; exact neg_ne_zero.mpr hD.ne'
    have h1 : p - 1 - beta = -rv := by dsimp [rv]; ring
    have h2 : q - 1 - alpha = -ru := by dsimp [ru]; ring
    rw [h1, h2]
    field_simp [hrv.ne', hΔ_ne]
  have hv_xu_rate : AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ ((q - 1 - alpha) / Δ))
      (fun t ↦ v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) :=
    hv_min_rate.congr_right ⟨t_min, ht_min, fun t ht ↦ by
      rw [hx_eq t ht, spatialMinPt_spec hΩ.nonempty hΩ.isBounded (v t)]⟩
  have hu_xv_rate : AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ ((p - 1 - beta) / Δ))
      (fun t ↦ u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) :=
    hu_xu_rate.congr_right ⟨t_min, ht_min, fun t ht ↦ by rw [hx_eq t ht]⟩
  have hv_xv_rate : AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ ((q - 1 - alpha) / Δ))
      (fun t ↦ v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) :=
    hv_xu_rate.congr_right ⟨t_min, ht_min, fun t ht ↦ by rw [hx_eq t ht]⟩
  exact ⟨hu_xu_rate, hv_xu_rate, hu_xv_rate, hv_xv_rate⟩

/-- Unconditional non-vacuity witness for `simultaneous_quenching_rate_case_v`, constructed on the
unit ball $B_1(0) \subset \mathbb{R}^2$ with the standard Gaussian kernel, unit coupling and
absorption parameters $(1, 1, 1, 1, 1, 1)$, and symmetric constant initial data
$u_0 = v_0 \equiv 1/4$. -/
theorem simultaneous_quenching_rate_case_v_nonvacuous :
    ∃ (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))) (J : EuclideanSpace ℝ (Fin N) → ℝ)
      (lam mu p q alpha beta : ℝ) (u₀ v₀ : C(closure Ω, ℝ)) (T_fin : ℝ)
      (u v : ℝ → C(closure Ω, ℝ)) (t_min : ℝ),
      ∃ (hΩ : IsNonlocalDomain Ω),
        IsNonlocalKernel J ∧
        IsPosParams lam mu p q alpha beta ∧
        IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
          (T_fin : WithTop ℝ) u v ∧
        Quenches T_fin u v ∧
        p - beta < 1 ∧
        q - alpha < 1 ∧
        IsSimultaneousQuenching T_fin u v ∧
        t_min ∈ Set.Ico 0 T_fin ∧
        (∀ t ∈ Set.Ico t_min T_fin,
          spatialMinPt hΩ.nonempty hΩ.isBounded (u t) =
            spatialMinPt hΩ.nonempty hΩ.isBounded (v t)) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  have hΩ : IsNonlocalDomain Ω := isNonlocalDomain_ball (by norm_num) 0 zero_lt_one
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  let J : EuclideanSpace ℝ (Fin 2) → ℝ := gaussianKernel (N := 2) 1
  have hJ : IsNonlocalKernel J := isNonlocalKernel_gaussian zero_lt_one
  have hp : IsPosParams 1 1 1 1 1 1 := (isPosParams_iff 1 1 1 1 1 1).mpr
    ⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one⟩
  let u₀ : C(closure Ω, ℝ) := ContinuousMap.const (closure Ω) (1 / 4 : ℝ)
  have hpos₀ : ∀ x : closure Ω, 0 < u₀ x ∧ 0 < u₀ x := fun _ ↦
    ⟨by dsimp [u₀]; norm_num, by dsimp [u₀]; norm_num⟩
  have hwp := (afjWellPosednessHypothesis_iff Ω J 1 1 1 1 1 1).mp
    (afjWellPosedness Ω J 1 1 1 1 1 1)
  obtain ⟨T, u, v, hsol, hdich, _, huniq, _⟩ := hwp hΩ hJ hp u₀ u₀ hpos₀
  let x₀ : closure Ω := ⟨0, subset_closure (Metric.mem_ball_self zero_lt_one)⟩
  have hu₀_norm : ‖u₀‖ ≤ 1 :=
    (ContinuousMap.norm_le u₀ zero_le_one).mpr fun _ ↦ by dsimp [u₀]; norm_num
  have hu₀_small : u₀ x₀ ≤ (1 / ((max 1 ‖u₀‖) ^ (1 + 1 : ℝ) + 1)) ^ (1 / 1 : ℝ) := by
    rw [max_eq_left hu₀_norm]
    dsimp [u₀]
    norm_num
  have hT_le := (finite_time_quenching_of_small_point hΩ hJ hp zero_lt_one x₀
    hu₀_small hu₀_small hsol).2.2
  rcases hdich with rfl | ⟨T_fin, rfl, hq⟩
  · exact absurd hT_le (not_le_of_gt (WithTop.coe_lt_top _))
  · have hq' := (quenches_iff T_fin u v).mp hq
    have huv_eq : ∀ t ∈ timeInterval (T_fin : WithTop ℝ), v t = u t := fun t ht ↦
      ((huniq v u (T_fin : WithTop ℝ) (isClassicalSolution_swap_sim hsol)
        (Or.inr ⟨T_fin, rfl, quenches_swap_sim hq⟩)).2 t ht).1
    have hev_eq : ∀ᶠ t in nhdsWithin T_fin (Set.Iio T_fin), v t = u t :=
      Filter.mem_of_superset (Ico_mem_nhdsLT hq.pos_time) fun t ht ↦
        huv_eq t (by rwa [timeInterval_coe])
    have hqu : QuenchesComponent T_fin u :=
      (quenchesComponent_iff T_fin u).mpr
        ⟨hq.pos_time,
         Filter.mem_of_superset (hq'.2.1.and hev_eq) fun t ⟨hmin, hvt⟩ ↦ by
           rwa [hvt, min_self] at hmin,
         fun ε hε ↦ ((hq'.2.2 ε hε).and_eventually hev_eq).mono fun t ⟨hlt, hvt⟩ ↦ by
           rwa [hvt, min_self] at hlt⟩
    have hqv : QuenchesComponent T_fin v :=
      (quenchesComponent_iff T_fin v).mpr
        ⟨hq.pos_time,
         Filter.mem_of_superset (hq'.2.1.and hev_eq) fun t ⟨hmin, hvt⟩ ↦ by
           rwa [← hvt, min_self] at hmin,
         fun ε hε ↦ ((hq'.2.2 ε hε).and_eventually hev_eq).mono fun t ⟨hlt, hvt⟩ ↦ by
           rwa [← hvt, min_self] at hlt⟩
    refine ⟨2, Ω, J, 1, 1, 1, 1, 1, 1, u₀, u₀, T_fin, u, v, 0, hΩ, hJ, hp, hsol, hq,
      by norm_num, by norm_num, (isSimultaneousQuenching_iff T_fin u v).mpr ⟨hqu, hqv⟩,
      ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩
    rw [huv_eq t (by rwa [timeInterval_coe])]

end Papers.arxiv_2512_13291
