module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.07134/README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Papers.arxiv_2503_07134.NonlinearIntegralEquations
public import Papers.arxiv_2503_07134.PiecewiseSpaces

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_07134.VolterraExistence

/-!
# Global Existence, Uniqueness, and Stability for Nonlinear Volterra Equations

This module formalizes the global existence, uniqueness, and initial-value uniform convergence
theorem (`SatzEEglobal`) for nonlinear Volterra integral equations in Appendix II.2
(`II-Differentialgleichung.tex:339-427`) of Nico Tauchnitz's monograph *Optimal control problems
with free right end point* (`arXiv:2503.07134v1`) under standard Lean axioms, together with a
general Banach-space tube perturbation engine and piecewise-`C¹` ODE specializations on
neighborhood strips.

## Main declarations

* `existsUnique_volterra_global_of_tube`: Banach-space global perturbation existence, uniqueness,
  and Volterra–Gronwall Lipschitz stability around a reference trajectory on `[c, d] ⊆ [a, b]`
  under continuous forcing perturbations.
* `existsUnique_volterra_global_initialValue_of_tube`: specialization to constant initial-value
  perturbations `z ∈ ball x₀ δ`, packaging `sol : E → C(Icc c d, E)` with continuity at `x₀` and
  uniform convergence on `Icc c d`.
* `existsUnique_volterra_global`: global existence, uniqueness, and uniform convergence in initial
  values around an interior reference solution (`SatzEEglobal`).
* `existsUnique_ode_global_of_subinterval` and `existsUnique_ode_global_of_tube`: specializations
  to `t`-independent ODE right-hand sides `f : ℝ → E → E` on `volterraStripS`, upgrading perturbed
  solutions to `TauCeti.IsPiecewiseC1On` with `pwDeriv` and pointwise derivative identities.

## Source correspondence

* `II-Differentialgleichung.tex` (`SatzEEglobal` and continuation proof, lines 339–427):
  `existsUnique_volterra_global_of_tube`, `existsUnique_volterra_global_initialValue_of_tube`,
  `existsUnique_volterra_global`.
* `II-Differentialgleichung.tex` (`DGL1`–`DGL3` ODE equivalence, lines 180–194, 339–349):
  `existsUnique_ode_global_of_subinterval`, `existsUnique_ode_global_of_tube`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2503_07134

/-! ### Banach-Space Tube Global Perturbation Engine -/

section TubeGlobalEngine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Global existence, uniqueness, and Gronwall Lipschitz stability for a nonlinear Volterra
integral equation `x(t) = ξ(t) + ∫ c..t, φ(t, s, x(s)) ds` on `[c, d] ⊆ [a, b]` (`c ≤ d`) around
a continuous reference solution `x_ref` with spatial tube radius `ρ > 0` inside `R`. -/
theorem existsUnique_volterra_global_of_tube
    {φ : ℝ → ℝ → E → E} {R : Set (ℝ × ℝ × E)} {a b L M c d ρ : ℝ}
    (hφ : IsVolterraLipschitzOn φ R a b L M)
    (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b)
    {x_ref ξ_ref : ℝ → E} (hx_ref : ContinuousOn x_ref (Icc c d))
    (href_eq : ∀ t ∈ Icc c d, x_ref t = ξ_ref t + ∫ s in c..t, φ t s (x_ref s))
    (hρ : 0 < ρ)
    (hR : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, ∀ v : E, ‖v - x_ref s‖ ≤ ρ → (t, s, v) ∈ R) :
    ∃ δ > 0, ∀ ξ : ℝ → E, ContinuousOn ξ (Icc c d) →
      (∀ t ∈ Icc c d, ‖ξ t - ξ_ref t‖ < δ) →
      ∃ x : ℝ → E,
        ContinuousOn x (Icc c d) ∧
        (∀ t ∈ Icc c d, ‖x t - x_ref t‖ < ρ) ∧
        (∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, x s) ∈ R) ∧
        (∀ t ∈ Icc c d, x t = ξ t + ∫ s in c..t, φ t s (x s)) ∧
        (∀ y : ℝ → E, ContinuousOn y (Icc c d) →
          (∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, y s) ∈ R) →
          (∀ t ∈ Icc c d, y t = ξ t + ∫ s in c..t, φ t s (y s)) →
          EqOn y x (Icc c d)) ∧
        (∀ δ' : ℝ, 0 ≤ δ' → (∀ t ∈ Icc c d, ‖ξ t - ξ_ref t‖ ≤ δ') →
          ∀ t ∈ Icc c d, ‖x t - x_ref t‖ ≤ δ' * Real.exp (L * (t - c))) := by
  have hx_ref_R : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, x_ref s) ∈ R :=
    fun t ht s hs ↦ hR t ht s hs (x_ref s) (by simp [hρ.le])
  rcases hcd.eq_or_lt with hcd_eq | hcd_lt
  · have hc_mem : c ∈ Icc c d := left_mem_Icc.mpr hcd
    have href_c : x_ref c = ξ_ref c := by simpa using href_eq c hc_mem
    refine ⟨ρ, hρ, fun ξ hξ hξ_bd ↦ ⟨ξ, hξ, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro t ht
      have htc : t = c := le_antisymm (ht.2.trans_eq hcd_eq.symm) ht.1
      rw [htc, href_c]
      exact hξ_bd c hc_mem
    · intro t ht s hs
      have hsc : s = c := le_antisymm (hs.2.trans_eq hcd_eq.symm) hs.1
      refine hR t ht s hs (ξ s) ?_
      rw [hsc, href_c]
      exact (hξ_bd c hc_mem).le
    · intro t ht
      have htc : t = c := le_antisymm (ht.2.trans_eq hcd_eq.symm) ht.1
      simp [htc]
    · intro y _ _ hy_eq t ht
      have htc : t = c := le_antisymm (ht.2.trans_eq hcd_eq.symm) ht.1
      have hyc := hy_eq c hc_mem
      simp only [intervalIntegral.integral_same, add_zero] at hyc
      rwa [htc]
    · intro δ' _ hξ_le t ht
      have htc : t = c := le_antisymm (ht.2.trans_eq hcd_eq.symm) ht.1
      rw [htc, href_c]
      simpa using hξ_le c hc_mem
  · have hL : 0 < L := hφ.lip_pos
    have hM : 0 < M := hφ.bound_pos
    have hlen : 0 < d - c := sub_pos.mpr hcd_lt
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (2 * (d - c) * L) (4 * (d - c) * M / ρ))
    have hN_pos : (0 : ℝ) < N :=
      lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hN_gt.le)
    let h : ℝ := (d - c) / N
    have hh_pos : 0 < h := div_pos hlen hN_pos
    have hhL : h * L < 1 := by
      have h1 : 2 * (d - c) * L < N := (le_max_left _ _).trans_lt hN_gt
      have h2 : h * L < 1 / 2 := by
        dsimp [h]
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ hN_pos two_pos]
        linarith
      linarith
    have hhM : 2 * h * M ≤ ρ / 2 := by
      have h1 : 4 * (d - c) * M / ρ < N := (le_max_right _ _).trans_lt hN_gt
      have h2 : 4 * (d - c) * M < N * ρ := (div_lt_iff₀ hρ).mp h1
      dsimp [h]
      rw [show 2 * ((d - c) / N) * M = 2 * (d - c) * M / N by ring]
      rw [div_le_div_iff₀ hN_pos two_pos]
      linarith
    let C_exp : ℝ := 1 + L * (d - c) * Real.exp (L * (d - c))
    have hC_pos : 0 < C_exp := by positivity
    let E_exp : ℝ := Real.exp (L * (d - c))
    have hE_pos : 0 < E_exp := Real.exp_pos _
    have hE_ge_one : 1 ≤ E_exp := Real.one_le_exp (by positivity)
    let δ : ℝ := min (ρ / (2 * C_exp)) (ρ / (2 * E_exp))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_C : δ * C_exp ≤ ρ / 2 := by
      have h1 : δ ≤ ρ / (2 * C_exp) := min_le_left _ _
      calc δ * C_exp ≤ (ρ / (2 * C_exp)) * C_exp := mul_le_mul_of_nonneg_right h1 hC_pos.le
        _ = ρ / 2 := by field_simp [hC_pos.ne']
    have hδ_E : δ * E_exp ≤ ρ / 2 := by
      have h1 : δ ≤ ρ / (2 * E_exp) := min_le_right _ _
      calc δ * E_exp ≤ (ρ / (2 * E_exp)) * E_exp := mul_le_mul_of_nonneg_right h1 hE_pos.le
        _ = ρ / 2 := by field_simp [hE_pos.ne']
    let grid : ℕ → ℝ := fun k ↦ c + k * h
    have hgrid_zero : grid 0 = c := by simp [grid]
    have hgrid_N : grid N = d := by
      dsimp [grid, h]
      field_simp [hN_pos.ne']
      ring
    have hgrid_le_c : ∀ k : ℕ, c ≤ grid k := fun k ↦ by
      dsimp [grid]; exact le_add_of_nonneg_right (by positivity)
    have hgrid_succ : ∀ k : ℕ, grid (k + 1) - grid k = h := fun k ↦ by
      dsimp [grid]; push_cast; ring
    have hgrid_le_d : ∀ k ≤ N, grid k ≤ d := fun k hk ↦ by
      rw [← hgrid_N]
      dsimp [grid]
      have hk_r : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
      nlinarith
    refine ⟨δ, hδ, fun ξ hξ hξ_bd ↦ ?_⟩
    have hstep : ∀ k ≤ N, ∃ x : ℝ → E,
        ContinuousOn x (Icc c (grid k)) ∧
        (∀ s ∈ Icc c (grid k), ‖x s - x_ref s‖ < ρ) ∧
        (∀ t ∈ Icc c (grid k), x t = ξ t + ∫ s in c..t, φ t s (x s)) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [hgrid_zero]
        refine ⟨ξ, hξ.mono (Icc_subset_Icc_right hcd), ?_, ?_⟩
        · intro s hs
          have hsc : s = c := le_antisymm hs.2 hs.1
          have hc_cd : c ∈ Icc c d := left_mem_Icc.mpr hcd
          have href_c : x_ref c = ξ_ref c := by simpa using href_eq c hc_cd
          have hδ_lt_ρ : δ < ρ := by nlinarith [hδ_E, hE_ge_one, hδ]
          rw [hsc, href_c]
          exact (hξ_bd c hc_cd).trans hδ_lt_ρ
        · intro t ht
          have htc : t = c := le_antisymm ht.2 ht.1
          simp [htc]
      | succ k ih =>
        intro hk1
        obtain ⟨x, hx_cont, hx_lt, hx_eq⟩ := ih (Nat.le_of_succ_le hk1)
        set tk := grid k
        set tk1 := grid (k + 1)
        have hc_tk : c ≤ tk := hgrid_le_c k
        have htk_diff : tk1 - tk = h := hgrid_succ k
        have htk_tk1 : tk ≤ tk1 := by linarith
        have htk1_d : tk1 ≤ d := hgrid_le_d (k + 1) hk1
        have htk_d : tk ≤ d := htk_tk1.trans htk1_d
        have hI_left_cd : Icc c tk ⊆ Icc c d := Icc_subset_Icc_right htk_d
        have hI_right_cd : Icc tk tk1 ⊆ Icc c d := Icc_subset_Icc hc_tk htk1_d
        have hI_next_cd : Icc c tk1 ⊆ Icc c d := Icc_subset_Icc_right htk1_d
        have hx_R_cd : ∀ t ∈ Icc c d, ∀ s ∈ Icc c tk, (t, s, x s) ∈ R :=
          fun t ht s hs ↦ hR t ht s (hI_left_cd hs) (x s) (hx_lt s hs).le
        have hx_gron : ∀ s ∈ Icc c tk, ‖x s - x_ref s‖ ≤ δ * E_exp := by
          intro s hs
          have hle := volterra_gronwall_le hφ hc_tk (hI_left_cd.trans hsub)
            (left_mem_Icc.mpr hc_tk) hx_cont (hx_ref.mono hI_left_cd)
            (fun t ht r hr ↦ hx_R_cd t (hI_left_cd ht) r hr)
            (fun t ht r hr ↦ hx_ref_R t (hI_left_cd ht) r (hI_left_cd hr))
            hx_eq (fun t ht ↦ href_eq t (hI_left_cd ht)) hδ.le
            (fun t ht ↦ (hξ_bd t (hI_left_cd ht)).le) s hs
          have hexp_le : Real.exp (L * |s - c|) ≤ E_exp := by
            refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hL.le)
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
            linarith [hs.2]
          exact hle.trans (mul_le_mul_of_nonneg_left hexp_le hδ.le)
        let ξ_step : ℝ → E := fun t ↦ ξ t + ∫ s in c..tk, φ t s (x s)
        have hξ_step_cont : ContinuousOn ξ_step (Icc tk tk1) :=
          (hξ.mono hI_right_cd).add
            (hφ.continuousOn_fixedIntegral hc_tk (hI_left_cd.trans hsub) hx_cont
              fun t ht s hs ↦ hx_R_cd t (hI_right_cd ht) s hs)
        have hrad_eq : max (tk - tk) (tk1 - tk) = h := by
          rw [sub_self, htk_diff, max_eq_right hh_pos.le]
        have hmap_step : ∀ t ∈ Icc tk tk1,
            ‖ξ_step t - x_ref t‖ + max (tk - tk) (tk1 - tk) * M ≤ ρ := by
          intro t ht
          have ht_cd : t ∈ Icc c d := hI_right_cd ht
          have hint_x : IntervalIntegrable (fun s ↦ φ t s (x s)) volume c tk :=
            hφ.intervalIntegrable_comp_of_prod hc_tk (hI_left_cd.trans hsub) hx_cont
              (fun t' ht' s hs ↦ hx_R_cd t' (hI_right_cd ht') s hs) ht
          have hint_ref_cd : IntervalIntegrable (fun s ↦ φ t s (x_ref s)) volume c d :=
            hφ.intervalIntegrable_comp hcd hsub hx_ref hx_ref_R ht_cd
          have hint_ref_left : IntervalIntegrable (fun s ↦ φ t s (x_ref s)) volume c tk :=
            hint_ref_cd.mono_set (uIcc_subset_uIcc (uIcc_of_le hcd ▸ left_mem_Icc.mpr hcd)
              (uIcc_of_le hcd ▸ ⟨hc_tk, htk_d⟩))
          have hint_ref_right : IntervalIntegrable (fun s ↦ φ t s (x_ref s)) volume tk t :=
            hint_ref_cd.mono_set (uIcc_subset_uIcc (uIcc_of_le hcd ▸ ⟨hc_tk, htk_d⟩)
              (uIcc_of_le hcd ▸ ht_cd))
          have href_split : ∫ s in c..t, φ t s (x_ref s) =
              (∫ s in c..tk, φ t s (x_ref s)) + ∫ s in tk..t, φ t s (x_ref s) :=
            (intervalIntegral.integral_add_adjacent_intervals hint_ref_left hint_ref_right).symm
          have hint_sub : ∫ s in c..tk, (φ t s (x s) - φ t s (x_ref s)) =
              (∫ s in c..tk, φ t s (x s)) - ∫ s in c..tk, φ t s (x_ref s) :=
            intervalIntegral.integral_sub hint_x hint_ref_left
          have hdiff_eq : ξ_step t - x_ref t =
              (ξ t - ξ_ref t) + (∫ s in c..tk, (φ t s (x s) - φ t s (x_ref s))) -
                ∫ s in tk..t, φ t s (x_ref s) := by
            dsimp only [ξ_step]
            rw [href_eq t ht_cd, href_split, hint_sub]
            abel
          have hbd_hist : ‖∫ s in c..tk, (φ t s (x s) - φ t s (x_ref s))‖ ≤
              (L * (δ * E_exp)) * (d - c) := by
            have h1 : ‖∫ s in c..tk, (φ t s (x s) - φ t s (x_ref s))‖ ≤
                (L * (δ * E_exp)) * |tk - c| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
              have hs_left : s ∈ Icc c tk := uIcc_subset_Icc (left_mem_Icc.mpr hc_tk)
                (right_mem_Icc.mpr hc_tk) (uIoc_subset_uIcc hs)
              calc ‖φ t s (x s) - φ t s (x_ref s)‖
                  ≤ L * ‖x s - x_ref s‖ :=
                    hφ.lipschitz (hx_R_cd t ht_cd s hs_left)
                      (hx_ref_R t ht_cd s (hI_left_cd hs_left))
                _ ≤ L * (δ * E_exp) := mul_le_mul_of_nonneg_left (hx_gron s hs_left) hL.le
            refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            rw [abs_of_nonneg (sub_nonneg.mpr hc_tk)]
            linarith
          have hbd_tail : ‖∫ s in tk..t, φ t s (x_ref s)‖ ≤ h * M := by
            have h1 : ‖∫ s in tk..t, φ t s (x_ref s)‖ ≤ M * |t - tk| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
              have hs_cd : s ∈ Icc c d := hI_right_cd (uIcc_subset_Icc
                (left_mem_Icc.mpr htk_tk1) ht (uIoc_subset_uIcc hs))
              exact hφ.norm_le (hx_ref_R t ht_cd s hs_cd)
            have hlen_t : |t - tk| ≤ h := by
              rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
              linarith [ht.2, htk_diff]
            calc ‖∫ s in tk..t, φ t s (x_ref s)‖ ≤ M * |t - tk| := h1
              _ ≤ M * h := mul_le_mul_of_nonneg_left hlen_t hM.le
              _ = h * M := mul_comm M h
          have hnorm_sub : ‖ξ_step t - x_ref t‖ ≤
              ‖ξ t - ξ_ref t‖ + ‖∫ s in c..tk, (φ t s (x s) - φ t s (x_ref s))‖ +
                ‖∫ s in tk..t, φ t s (x_ref s)‖ := by
            rw [hdiff_eq]
            have htri1 := norm_sub_le
              ((ξ t - ξ_ref t) + ∫ s in c..tk, (φ t s (x s) - φ t s (x_ref s)))
              (∫ s in tk..t, φ t s (x_ref s))
            have htri2 := norm_add_le (ξ t - ξ_ref t)
              (∫ s in c..tk, (φ t s (x s) - φ t s (x_ref s)))
            linarith
          have hC_rewrite : δ + (L * (δ * E_exp)) * (d - c) = δ * C_exp := by
            dsimp [C_exp]; ring
          rw [hrad_eq]
          linarith [hξ_bd t ht_cd, hnorm_sub, hbd_hist, hbd_tail, hC_rewrite, hδ_C, hhM]
        obtain ⟨w, hw_cont, hw_bd, hw_eq, _⟩ :=
          volterra_contraction_on_subinterval hφ htk_tk1 (hI_right_cd.trans hsub)
            (left_mem_Icc.mpr htk_tk1) (hx_ref.mono hI_right_cd) hξ_step_cont hρ
            (fun t ht s hs v hv ↦ hR t (hI_right_cd ht) s (hI_right_cd hs) v hv)
            (by rwa [hrad_eq]) hmap_step
        let x' : ℝ → E := fun t ↦ if t ≤ tk then x t else w t
        have hw_tk : w tk = x tk := by
          have h1 := hw_eq tk (left_mem_Icc.mpr htk_tk1)
          have h2 := hx_eq tk (right_mem_Icc.mpr hc_tk)
          simpa [ξ_step, h2] using h1
        have hx'_left : EqOn x' x (Icc c tk) := fun t ht ↦ by simp [x', ht.2]
        have hx'_right : EqOn x' w (Icc tk tk1) := fun t ht ↦ by
          rcases ht.1.eq_or_lt with rfl | hlt
          · simp [x', hw_tk]
          · simp [x', hlt.not_ge]
        have hc_tk1 : c ≤ tk1 := hc_tk.trans htk_tk1
        have hx'_cont : ContinuousOn x' (Icc c tk1) := by
          rw [← Icc_union_Icc_eq_Icc hc_tk htk_tk1]
          exact (hx_cont.congr hx'_left).union_of_isClosed (hw_cont.congr hx'_right)
            isClosed_Icc isClosed_Icc
        have hx'_R : ∀ t ∈ Icc c tk1, ∀ s ∈ Icc c tk1, (t, s, x' s) ∈ R := by
          intro t ht s hs
          refine hR t (hI_next_cd ht) s (hI_next_cd hs) (x' s) ?_
          rcases le_or_gt s tk with hstk | htks
          · rw [hx'_left ⟨hs.1, hstk⟩]
            exact (hx_lt s ⟨hs.1, hstk⟩).le
          · rw [hx'_right ⟨htks.le, hs.2⟩]
            exact hw_bd s ⟨htks.le, hs.2⟩
        have hx'_eq : ∀ t ∈ Icc c tk1, x' t = ξ t + ∫ s in c..t, φ t s (x' s) := by
          intro t ht
          rcases le_or_gt t tk with httk | htkt
          · have ht_l : t ∈ Icc c tk := ⟨ht.1, httk⟩
            rw [hx'_left ht_l, hx_eq t ht_l]
            refine congrArg (fun z ↦ ξ t + z) (intervalIntegral.integral_congr fun s hs ↦ ?_)
            exact congrArg (φ t s)
              (hx'_left (uIcc_subset_Icc (left_mem_Icc.mpr hc_tk) ht_l hs)).symm
          · have ht_r : t ∈ Icc tk tk1 := ⟨htkt.le, ht.2⟩
            have hint_all : IntervalIntegrable (fun s ↦ φ t s (x' s)) volume c tk1 :=
              hφ.intervalIntegrable_comp hc_tk1 (hI_next_cd.trans hsub) hx'_cont hx'_R ht
            have h1 : IntervalIntegrable (fun s ↦ φ t s (x' s)) volume c tk :=
              hint_all.mono_set (uIcc_subset_uIcc (uIcc_of_le hc_tk1 ▸ left_mem_Icc.mpr hc_tk1)
                (uIcc_of_le hc_tk1 ▸ ⟨hc_tk, htk_tk1⟩))
            have h2 : IntervalIntegrable (fun s ↦ φ t s (x' s)) volume tk t :=
              hint_all.mono_set (uIcc_subset_uIcc (uIcc_of_le hc_tk1 ▸ ⟨hc_tk, htk_tk1⟩)
                (uIcc_of_le hc_tk1 ▸ ht))
            have hint_l : ∫ s in c..tk, φ t s (x' s) = ∫ s in c..tk, φ t s (x s) :=
              intervalIntegral.integral_congr fun s hs ↦ by
                rw [uIcc_of_le hc_tk] at hs
                exact congrArg (φ t s) (hx'_left hs)
            have hint_r : ∫ s in tk..t, φ t s (x' s) = ∫ s in tk..t, φ t s (w s) :=
              intervalIntegral.integral_congr fun s hs ↦
                congrArg (φ t s) (hx'_right (uIcc_subset_Icc (left_mem_Icc.mpr htk_tk1) ht_r hs))
            rw [hx'_right ht_r, hw_eq t ht_r]
            dsimp only [ξ_step]
            rw [← hint_l, ← hint_r, add_assoc,
              intervalIntegral.integral_add_adjacent_intervals h1 h2]
        have hx'_lt : ∀ s ∈ Icc c tk1, ‖x' s - x_ref s‖ < ρ := by
          intro s hs
          have hle := volterra_gronwall_le hφ hc_tk1 (hI_next_cd.trans hsub)
            (left_mem_Icc.mpr hc_tk1) hx'_cont (hx_ref.mono hI_next_cd) hx'_R
            (fun t ht r hr ↦ hx_ref_R t (hI_next_cd ht) r (hI_next_cd hr))
            hx'_eq (fun t ht ↦ href_eq t (hI_next_cd ht)) hδ.le
            (fun t ht ↦ (hξ_bd t (hI_next_cd ht)).le) s hs
          have hexp_le : Real.exp (L * |s - c|) ≤ E_exp := by
            refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hL.le)
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
            linarith [hs.2]
          have h1 : ‖x' s - x_ref s‖ ≤ δ * E_exp :=
            hle.trans (mul_le_mul_of_nonneg_left hexp_le hδ.le)
          linarith [hδ_E, hρ]
        exact ⟨x', hx'_cont, hx'_lt, hx'_eq⟩
    obtain ⟨x, hx_cont, hx_lt, hx_eq⟩ := hstep N le_rfl
    rw [hgrid_N] at hx_cont hx_lt hx_eq
    have hx_R : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, x s) ∈ R :=
      fun t ht s hs ↦ hR t ht s hs (x s) (hx_lt s hs).le
    refine ⟨x, hx_cont, hx_lt, hx_R, hx_eq, ?_, ?_⟩
    · intro y hy_cont hy_R hy_eq
      exact volterra_eqOn_of_eq_forcing hφ hcd hsub (left_mem_Icc.mpr hcd) hy_cont hx_cont
        hy_R hx_R hy_eq hx_eq (eqOn_refl ξ _)
    · intro δ' hδ' hξ_le t ht
      have hle := volterra_gronwall_le hφ hcd hsub (left_mem_Icc.mpr hcd) hx_cont hx_ref
        hx_R hx_ref_R hx_eq href_eq hδ' hξ_le t ht
      rwa [abs_of_nonneg (sub_nonneg.mpr ht.1)] at hle

/-- Specialization of `existsUnique_volterra_global_of_tube` to constant initial-value
perturbations `z ∈ ball x₀ δ`, packaging a solution map `sol : E → C(Icc c d, E)` that maps `x₀`
to `x_ref`, is continuous at `x₀`, satisfies the Gronwall Lipschitz bound, and converges uniformly
on `[c, d]` as `z → x₀`. -/
theorem existsUnique_volterra_global_initialValue_of_tube
    {φ : ℝ → ℝ → E → E} {R : Set (ℝ × ℝ × E)} {a b L M c d ρ : ℝ}
    (hφ : IsVolterraLipschitzOn φ R a b L M)
    (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b)
    {x_ref : ℝ → E} {x₀ : E} (hx_ref : ContinuousOn x_ref (Icc c d))
    (href_eq : ∀ t ∈ Icc c d, x_ref t = x₀ + ∫ s in c..t, φ t s (x_ref s))
    (hρ : 0 < ρ)
    (hR : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, ∀ v : E, ‖v - x_ref s‖ ≤ ρ → (t, s, v) ∈ R) :
    ∃ δ > 0, ∃ sol : E → C(Icc c d, E),
      sol x₀ = ⟨fun t ↦ x_ref t.1, continuousOn_iff_continuous_domRestrict.mp hx_ref⟩ ∧
      ContinuousAt sol x₀ ∧
      TendstoUniformlyOn
        (fun z t ↦ if h : t ∈ Icc c d then sol z ⟨t, h⟩ else z) x_ref (𝓝 x₀) (Icc c d) ∧
      ∀ z ∈ Metric.ball x₀ δ,
        (∀ t : Icc c d, ‖sol z t - x_ref t.1‖ < ρ) ∧
        (∀ t s : Icc c d, (t.1, s.1, sol z s) ∈ R) ∧
        (∀ t (ht : t ∈ Icc c d),
          sol z ⟨t, ht⟩ =
            z + ∫ s in c..t, φ t s (if hs : s ∈ Icc c d then sol z ⟨s, hs⟩ else z)) ∧
        (∀ y : ℝ → E, ContinuousOn y (Icc c d) →
          (∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, y s) ∈ R) →
          (∀ t ∈ Icc c d, y t = z + ∫ s in c..t, φ t s (y s)) →
          ∀ t (ht : t ∈ Icc c d), y t = sol z ⟨t, ht⟩) ∧
        ‖sol z - sol x₀‖ ≤ ‖z - x₀‖ * Real.exp (L * (d - c)) := by
  classical
  obtain ⟨δ, hδ, hex⟩ := existsUnique_volterra_global_of_tube hφ hcd hsub hx_ref href_eq hρ hR
  have hball : ∀ z ∈ Metric.ball x₀ δ,
      ∃ x : ℝ → E,
        ContinuousOn x (Icc c d) ∧
        (∀ t ∈ Icc c d, ‖x t - x_ref t‖ < ρ) ∧
        (∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, x s) ∈ R) ∧
        (∀ t ∈ Icc c d, x t = z + ∫ s in c..t, φ t s (x s)) ∧
        (∀ y : ℝ → E, ContinuousOn y (Icc c d) →
          (∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, y s) ∈ R) →
          (∀ t ∈ Icc c d, y t = z + ∫ s in c..t, φ t s (y s)) →
          EqOn y x (Icc c d)) ∧
        (∀ δ' : ℝ, 0 ≤ δ' → (∀ t ∈ Icc c d, ‖z - x₀‖ ≤ δ') →
          ∀ t ∈ Icc c d, ‖x t - x_ref t‖ ≤ δ' * Real.exp (L * (t - c))) :=
    fun z hz ↦ hex (fun _ ↦ z) continuousOn_const fun _ _ ↦ by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
  let sol : E → C(Icc c d, E) := fun z ↦
    if hz : z ∈ Metric.ball x₀ δ then
      ⟨fun t ↦ Classical.choose (hball z hz) t.1,
        continuousOn_iff_continuous_domRestrict.mp (Classical.choose_spec (hball z hz)).1⟩
    else ContinuousMap.const _ z
  have hsol_spec : ∀ z (hz : z ∈ Metric.ball x₀ δ),
      let x := Classical.choose (hball z hz)
      (∀ t : Icc c d, sol z t = x t.1) ∧
      ContinuousOn x (Icc c d) ∧
      (∀ t ∈ Icc c d, ‖x t - x_ref t‖ < ρ) ∧
      (∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, x s) ∈ R) ∧
      (∀ t ∈ Icc c d, x t = z + ∫ s in c..t, φ t s (x s)) ∧
      (∀ y : ℝ → E, ContinuousOn y (Icc c d) →
        (∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, y s) ∈ R) →
        (∀ t ∈ Icc c d, y t = z + ∫ s in c..t, φ t s (y s)) →
        EqOn y x (Icc c d)) ∧
      (∀ t ∈ Icc c d, ‖x t - x_ref t‖ ≤ ‖z - x₀‖ * Real.exp (L * (t - c))) := by
    intro z hz
    obtain ⟨hc, hlt, hR_x, heq_x, huniq, hgron⟩ := Classical.choose_spec (hball z hz)
    refine ⟨fun t ↦ ?_, hc, hlt, hR_x, heq_x, huniq,
      hgron ‖z - x₀‖ (norm_nonneg _) (fun _ _ ↦ le_rfl)⟩
    dsimp only [sol]
    split_ifs
    rfl
  have hx₀_mem : x₀ ∈ Metric.ball x₀ δ := Metric.mem_ball_self hδ
  have hx_ref_R : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, x_ref s) ∈ R :=
    fun t ht s hs ↦ hR t ht s hs (x_ref s) (by simp [hρ.le])
  have hsol_x₀ :
      sol x₀ = ⟨fun t ↦ x_ref t.1, continuousOn_iff_continuous_domRestrict.mp hx_ref⟩ := by
    obtain ⟨happ, _, _, _, _, huniq, _⟩ := hsol_spec x₀ hx₀_mem
    ext t
    rw [happ t]
    exact (huniq x_ref hx_ref hx_ref_R href_eq t.2).symm
  have hsol_lip : ∀ z ∈ Metric.ball x₀ δ,
      ‖sol z - sol x₀‖ ≤ ‖z - x₀‖ * Real.exp (L * (d - c)) := by
    intro z hz
    obtain ⟨happ, _, _, _, _, _, hgron⟩ := hsol_spec z hz
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    have hval : (sol z - sol x₀) t = Classical.choose (hball z hz) t.1 - x_ref t.1 := by
      rw [ContinuousMap.sub_apply, happ t, hsol_x₀]; rfl
    rw [hval]
    have hexp_le : Real.exp (L * (t.1 - c)) ≤ Real.exp (L * (d - c)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [t.2.2]) hφ.lip_pos.le)
    exact (hgron t.1 t.2).trans (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _))
  have hcont_at : ContinuousAt sol x₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let K : ℝ := Real.exp (L * (d - c)) + 1
    have hK : 0 < K := by positivity
    refine ⟨min δ (ε / K), lt_min hδ (div_pos hε hK), fun z hz_dist ↦ ?_⟩
    have hz_ball : z ∈ Metric.ball x₀ δ :=
      Metric.mem_ball.mpr (hz_dist.trans_le (min_le_left _ _))
    have hz_K : ‖z - x₀‖ < ε / K := by
      simpa [dist_eq_norm] using hz_dist.trans_le (min_le_right _ _)
    rw [dist_eq_norm]
    calc ‖sol z - sol x₀‖ ≤ ‖z - x₀‖ * Real.exp (L * (d - c)) := hsol_lip z hz_ball
      _ ≤ ‖z - x₀‖ * K := mul_le_mul_of_nonneg_left (by dsimp [K]; linarith) (norm_nonneg _)
      _ < (ε / K) * K := mul_lt_mul_of_pos_right hz_K hK
      _ = ε := div_mul_cancel₀ ε hK.ne'
  have hunif : TendstoUniformlyOn
      (fun z t ↦ if h : t ∈ Icc c d then sol z ⟨t, h⟩ else z) x_ref (𝓝 x₀) (Icc c d) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hcont_at.tendsto (Metric.ball_mem_nhds (sol x₀) hε)] with z hz t ht
    split_ifs
    rw [dist_comm]
    have hx_t : x_ref t = sol x₀ ⟨t, ht⟩ := by rw [hsol_x₀]; rfl
    rw [hx_t]
    exact (ContinuousMap.dist_apply_le_dist ⟨t, ht⟩).trans_lt hz
  refine ⟨δ, hδ, sol, hsol_x₀, hcont_at, hunif, fun z hz ↦ ?_⟩
  obtain ⟨happ, _, hlt, hR_x, heq_x, huniq, _⟩ := hsol_spec z hz
  refine ⟨fun t ↦ by rw [happ t]; exact hlt t.1 t.2,
    fun t s ↦ by rw [happ s]; exact hR_x t.1 t.2 s.1 s.2,
    fun t ht ↦ ?_, fun y hy_c hy_R hy_eq t ht ↦ ?_, hsol_lip z hz⟩
  · rw [happ ⟨t, ht⟩, heq_x t ht]
    refine congrArg (fun w ↦ z + w) (intervalIntegral.integral_congr fun s hs ↦ ?_)
    have hs_cd : s ∈ Icc c d := uIcc_subset_Icc (left_mem_Icc.mpr hcd) ht hs
    split_ifs
    rw [happ ⟨s, hs_cd⟩]
  · rw [happ ⟨t, ht⟩]
    exact huniq y hy_c hy_R hy_eq ht

end TubeGlobalEngine

/-! ### Global Existence, Uniqueness, and Continuity (`SatzEEglobal`) -/

section GlobalExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Global existence, uniqueness, and uniform continuity in the initial value around an interior
reference solution of a nonlinear Volterra integral equation on `[t₀, t₁]`. -/
theorem existsUnique_volterra_global
    {φ : ℝ → ℝ → E → E} {R : Set (ℝ × ℝ × E)} {a b L M t₀ t₁ : ℝ}
    (hφ : IsVolterraLipschitzOn φ R a b L M) (ht : t₀ ≤ t₁)
    (hR_sub : R ⊆ {p | p.1 ∈ Icc a b ∧ p.2.1 ∈ Icc a b})
    {x : ℝ → E} {x₀ : E} (hx : ContinuousOn x (Icc t₀ t₁))
    (heq : ∀ t ∈ Icc t₀ t₁, x t = x₀ + ∫ s in t₀..t, φ t s (x s))
    (hint : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, (t, s, x s) ∈ interior R) :
    ∃ δ > 0, ∃ sol : E → C(Icc t₀ t₁, E),
      sol x₀ = ⟨fun t ↦ x t.1, continuousOn_iff_continuous_domRestrict.mp hx⟩ ∧
      Tendsto sol (𝓝 x₀)
        (𝓝 ⟨fun t ↦ x t.1, continuousOn_iff_continuous_domRestrict.mp hx⟩) ∧
      TendstoUniformlyOn
        (fun z t ↦ if h : t ∈ Icc t₀ t₁ then sol z ⟨t, h⟩ else z) x (𝓝 x₀) (Icc t₀ t₁) ∧
      ∀ z ∈ Metric.ball x₀ δ,
        (∀ t s : Icc t₀ t₁, (t.1, s.1, sol z s) ∈ R) ∧
        (∀ t (ht_m : t ∈ Icc t₀ t₁),
          sol z ⟨t, ht_m⟩ =
            z + ∫ s in t₀..t, φ t s (if hs : s ∈ Icc t₀ t₁ then sol z ⟨s, hs⟩ else z)) ∧
        (∀ y : ℝ → E, ContinuousOn y (Icc t₀ t₁) →
          (∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, (t, s, y s) ∈ R) →
          (∀ t ∈ Icc t₀ t₁, y t = z + ∫ s in t₀..t, φ t s (y s)) →
          ∀ t (ht_m : t ∈ Icc t₀ t₁), y t = sol z ⟨t, ht_m⟩) ∧
        ‖sol z - sol x₀‖ ≤ ‖z - x₀‖ * Real.exp (L * (t₁ - t₀)) := by
  have hsub_ab : Icc t₀ t₁ ⊆ Icc a b := fun t ht_m ↦
    Ioo_subset_Icc_self (mem_Ioo_of_mem_interior_strip hR_sub (hint t ht_m t ht_m)).1
  let K : Set (ℝ × ℝ) := Icc t₀ t₁ ×ˢ Icc t₀ t₁
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hg : ContinuousOn (fun p : ℝ × ℝ ↦ x p.2) K :=
    hx.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  obtain ⟨ρ₀, hρ₀, htube⟩ := exists_tube_around_compact_image hK hg
    (fun ⟨t, s⟩ ⟨ht_m, hs_m⟩ ↦ hint t ht_m s hs_m)
  have hR_tube : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁,
      ∀ v : E, ‖v - x s‖ ≤ ρ₀ / 2 → (t, s, v) ∈ R :=
    fun t ht_m s hs_m v hv ↦
      htube (t, s) ⟨ht_m, hs_m⟩ t s (by simp [hρ₀]) (by simp [hρ₀]) v
        (hv.trans_lt (half_lt_self hρ₀))
  obtain ⟨δ, hδ, sol, hsol_x₀, hcont_at, hunif, hsol⟩ :=
    existsUnique_volterra_global_initialValue_of_tube hφ ht hsub_ab hx heq (half_pos hρ₀) hR_tube
  refine ⟨δ, hδ, sol, hsol_x₀, hsol_x₀ ▸ hcont_at.tendsto, hunif, fun z hz ↦ ?_⟩
  obtain ⟨_, hR_z, heq_z, huniq_z, hlip_z⟩ := hsol z hz
  exact ⟨hR_z, heq_z, huniq_z, hlip_z⟩

end GlobalExistence

/-! ### Piecewise-`C¹` ODE Specializations on Strip Tubes -/

section ODESpecialization

variable {E : Type*} [NormedAddCommGroup E]

private lemma exists_isPiecewiseContinuousOn_ode_rhs
    {f : ℝ → E → E} {R : Set (ℝ × ℝ × E)} {a b L M c d : ℝ}
    (hf : IsVolterraLipschitzOn (fun _ s v ↦ f s v) R a b L M)
    (hcd : c < d) (hsub : Icc c d ⊆ Icc a b)
    {y : ℝ → E} (hy : ContinuousOn y (Icc c d))
    (hyR : ∀ r ∈ Icc c d, (c, r, y r) ∈ R) :
    ∃ g : ℝ → E,
      IsPiecewiseContinuousOn g c d ∧
      (∀ r ∈ Ico c d, g r = f r (y r)) ∧
      (d = b → g d = f d (y d)) := by
  classical
  obtain ⟨_, _, _, ⟨N, s, Φ, hs_mono, hs0, hslast, hcont, heq, hlast⟩, _, _⟩ := hf
  have had : a < d := (hsub (left_mem_Icc.mpr hcd.le)).1.trans_lt hcd
  have hdb : d ≤ b := (hsub (right_mem_Icc.mpr hcd.le)).2
  let J : Finset (Fin (N + 2)) := Finset.univ.filter fun j ↦ s j < d
  have hJ : J.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0 ▸ had⟩⟩
  set j_d := J.max' hJ
  have hjd_lt : s j_d < d := (Finset.mem_filter.mp (J.max'_mem hJ)).2
  have hjd_ne : j_d ≠ Fin.last (N + 1) := fun h ↦ by
    rw [h, hslast] at hjd_lt; exact hjd_lt.not_ge hdb
  let i_d : Fin (N + 1) := j_d.castPred hjd_ne
  have hid_lt : s i_d.castSucc < d := by simpa [i_d, Fin.castSucc_castPred] using hjd_lt
  have hid_ge : d ≤ s i_d.succ := by
    by_contra! hlt
    have hlt_j : j_d < i_d.succ := by
      simpa [i_d, Fin.castSucc_castPred] using @Fin.castSucc_lt_succ (N + 1) i_d
    exact (J.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)).not_gt hlt_j
  let g : ℝ → E := fun r ↦ if r < d then f r (y r) else Φ i_d (c, d, y d)
  have hpiece_cont : ∀ i : Fin (N + 1),
      ContinuousOn (fun r ↦ Φ i (c, r, y r)) (Icc c d ∩ Icc (s i.castSucc) (s i.succ)) :=
    fun i ↦ (hcont i).comp
      (continuous_const.continuousOn.prodMk (continuous_id.continuousOn.prodMk
        (hy.mono inter_subset_left)))
      fun r hr ↦ ⟨hyR r hr.1, hr.2⟩
  have hfind_slab : ∀ r ∈ Ico a b, ∃ i : Fin (N + 1), r ∈ Ico (s i.castSucc) (s i.succ) := by
    intro r hr
    let S₀ : Finset (Fin (N + 2)) := Finset.univ.filter fun j ↦ s j ≤ r
    have hS₀ : S₀.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0 ▸ hr.1⟩⟩
    set j := S₀.max' hS₀
    have hj_le : s j ≤ r := (Finset.mem_filter.mp (S₀.max'_mem hS₀)).2
    have hj_ne : j ≠ Fin.last (N + 1) := fun h ↦ by
      rw [h, hslast] at hj_le; exact hj_le.not_gt hr.2
    refine ⟨j.castPred hj_ne, by simpa [Fin.castSucc_castPred] using hj_le, ?_⟩
    by_contra! hle
    have hlt_j : j < (j.castPred hj_ne).succ := by
      simpa [Fin.castSucc_castPred] using @Fin.castSucc_lt_succ (N + 1) (j.castPred hj_ne)
    exact (S₀.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)).not_gt hlt_j
  let S : Finset ℝ := (Finset.univ.image s).filter (· ∈ Ioo c d)
  refine ⟨g, ⟨S, fun r hr ↦ (Finset.mem_filter.mp hr).2, fun r hr ↦ ?_, fun r hr ↦ ?_⟩,
    fun r hr ↦ ite_eq_left_iff.mpr fun h ↦ (h hr.2).elim, fun hdb_eq ↦ ?_⟩
  · rcases hr.1.2.eq_or_lt with hrd | hrd
    · have hmem_d : d ∈ Icc c d ∩ Icc (s i_d.castSucc) (s i_d.succ) :=
        ⟨hrd ▸ hr.1, hid_lt.le, hid_ge⟩
      rw [hrd]
      refine ((hpiece_cont i_d d hmem_d).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hid_lt), self_mem_nhdsWithin]
          with u hu1 hu2
        exact ⟨hu2, hu1.le, hu2.2.trans hid_ge⟩
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hid_lt), self_mem_nhdsWithin]
          with u hu1 hu2
        dsimp only [g]
        split_ifs with hud
        · exact (heq i_d (c, u, y u) (hyR u hu2) ⟨hu1.le, hud.trans_le hid_ge⟩).symm
        · have hud_eq : u = d := le_antisymm hu2.2 (not_lt.mp hud)
          rw [hud_eq]
      · dsimp only [g]
        exact (ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim)
    · have hr_ab : r ∈ Ico a b := ⟨(hsub hr.1).1, hrd.trans_le hdb⟩
      obtain ⟨i, hi⟩ := hfind_slab r hr_ab
      have hmem_r : r ∈ Icc c d ∩ Icc (s i.castSucc) (s i.succ) :=
        ⟨hr.1, Ico_subset_Icc_self hi⟩
      rcases hr.1.1.eq_or_lt with hcr_eq | hcr
      · have hhi : r < min d (s i.succ) := lt_min hrd hi.2
        refine ((hpiece_cont i r hmem_r).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hhi), self_mem_nhdsWithin]
            with u hu1 hu2
          exact ⟨hu2, hi.1.trans (hcr_eq ▸ hu2.1), (lt_min_iff.mp hu1).2.le⟩
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hhi), self_mem_nhdsWithin]
            with u hu1 hu2
          have hu_lt := lt_min_iff.mp hu1
          dsimp only [g]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hu_lt.1).elim]
          exact (heq i (c, u, y u) (hyR u hu2) ⟨hi.1.trans (hcr_eq ▸ hu2.1), hu_lt.2⟩).symm
        · dsimp only [g]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hrd).elim]
          exact (heq i (c, r, y r) (hyR r hr.1) hi).symm
      · have hne_cast : s i.castSucc < r := hi.1.lt_of_ne fun h ↦ hr.2 <| by
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, ⟨hcr, hrd⟩⟩)
          rw [← h]
          exact Finset.mem_image_of_mem s (Finset.mem_univ i.castSucc)
        have hlo : max c (s i.castSucc) < r := max_lt hcr hne_cast
        have hhi : r < min d (s i.succ) := lt_min hrd hi.2
        refine ((hpiece_cont i r hmem_r).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hlo hhi), self_mem_nhdsWithin]
            with u hu1 hu2
          exact ⟨hu2, (max_lt_iff.mp hu1.1).2.le, (lt_min_iff.mp hu1.2).2.le⟩
        · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hlo hhi), self_mem_nhdsWithin]
            with u hu1 hu2
          have hu_lo := max_lt_iff.mp hu1.1
          have hu_hi := lt_min_iff.mp hu1.2
          dsimp only [g]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hu_hi.1).elim]
          exact (heq i (c, u, y u) (hyR u hu2) ⟨hu_lo.2.le, hu_hi.2⟩).symm
        · dsimp only [g]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hrd).elim]
          exact (heq i (c, r, y r) (hyR r hr.1) hi).symm
  · have hr_Ioo : r ∈ Ioo c d := (Finset.mem_filter.mp hr).2
    have hr_cd : r ∈ Icc c d := Ioo_subset_Icc_self hr_Ioo
    have hr_ab : r ∈ Ico a b := ⟨(hsub hr_cd).1, hr_Ioo.2.trans_le hdb⟩
    obtain ⟨i, hi⟩ := hfind_slab r hr_ab
    have hhi : r < min d (s i.succ) := lt_min hr_Ioo.2 hi.2
    have hR_cont : ContinuousWithinAt g (Ici r) r := by
      refine ((hpiece_cont i r ⟨hr_cd, Ico_subset_Icc_self hi⟩).mono_of_mem_nhdsWithin
        ?_).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hhi), self_mem_nhdsWithin]
          with u hu1 hu2
        exact ⟨⟨hr_Ioo.1.le.trans hu2, (lt_min_iff.mp hu1).1.le⟩,
          hi.1.trans hu2, (lt_min_iff.mp hu1).2.le⟩
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hhi), self_mem_nhdsWithin]
          with u hu1 hu2
        have hu_hi := lt_min_iff.mp hu1
        have hu_cd : u ∈ Icc c d := ⟨hr_Ioo.1.le.trans hu2, hu_hi.1.le⟩
        dsimp only [g]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hu_hi.1).elim]
        exact (heq i (c, u, y u) (hyR u hu_cd) ⟨hi.1.trans hu2, hu_hi.2⟩).symm
      · dsimp only [g]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hr_Ioo.2).elim]
        exact (heq i (c, r, y r) (hyR r hr_cd) hi).symm
    let J_r : Finset (Fin (N + 2)) := Finset.univ.filter fun j ↦ s j < r
    have ha_lt_r : s 0 < r := hs0.symm ▸ (hsub (left_mem_Icc.mpr hcd.le)).1.trans_lt hr_Ioo.1
    have hJr : J_r.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_lt_r⟩⟩
    set j_r := J_r.max' hJr
    have hjr_lt : s j_r < r := (Finset.mem_filter.mp (J_r.max'_mem hJr)).2
    have hjr_ne : j_r ≠ Fin.last (N + 1) := fun h ↦ by
      rw [h, hslast] at hjr_lt; exact hjr_lt.not_ge (hr_Ioo.2.le.trans hdb)
    let i_l : Fin (N + 1) := j_r.castPred hjr_ne
    have hil_lt : s i_l.castSucc < r := by simpa [i_l, Fin.castSucc_castPred] using hjr_lt
    have hil_ge : r ≤ s i_l.succ := by
      by_contra! hlt
      have hlt_j : j_r < i_l.succ := by
        simpa [i_l, Fin.castSucc_castPred] using @Fin.castSucc_lt_succ (N + 1) i_l
      exact (J_r.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)).not_gt hlt_j
    have hlo : max c (s i_l.castSucc) < r := max_lt hr_Ioo.1 hil_lt
    have hmem_l : r ∈ Icc c d ∩ Icc (s i_l.castSucc) (s i_l.succ) :=
      ⟨hr_cd, hil_lt.le, hil_ge⟩
    have hlim : Tendsto (fun u ↦ Φ i_l (c, u, y u)) (𝓝[<] r) (𝓝 (Φ i_l (c, r, y r))) := by
      refine (hpiece_cont i_l r hmem_l).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
          (tendsto_id.mono_left nhdsWithin_le_nhds) ?_)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlo), self_mem_nhdsWithin] with u hu1 hu2
      exact ⟨⟨(max_lt_iff.mp hu1).1.le, hu2.le.trans hr_Ioo.2.le⟩,
        (max_lt_iff.mp hu1).2.le, hu2.le.trans hil_ge⟩
    refine ⟨hR_cont, Φ i_l (c, r, y r), hlim.congr' ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlo), self_mem_nhdsWithin] with u hu1 hu2
    have hu_lo := max_lt_iff.mp hu1
    have hu_d : u < d := hu2.trans hr_Ioo.2
    have hu_cd : u ∈ Icc c d := ⟨hu_lo.1.le, hu_d.le⟩
    dsimp only [g]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hu_d).elim]
    exact heq i_l (c, u, y u) (hyR u hu_cd) ⟨hu_lo.2.le, hu2.trans_le hil_ge⟩
  · subst hdb_eq
    dsimp only [g]
    rw [ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim]
    have hid_eq : i_d = Fin.last N := by
      by_contra hne
      have hlt_last : i_d.succ < Fin.last (N + 1) := by
        have h1 : (i_d : ℕ) < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp i_d.isLt)
          fun h ↦ hne (Fin.ext h)
        exact Fin.lt_def.mpr (by simpa [Fin.val_succ, Fin.val_last] using Nat.succ_lt_succ h1)
      have hlt_d : s i_d.succ < d := by simpa [hslast] using hs_mono hlt_last
      exact (hid_ge.trans_lt hlt_d).false
    rw [hid_eq]
    exact hlast c (y d) (hyR d (right_mem_Icc.mpr hcd.le))

variable [NormedSpace ℝ E] [CompleteSpace E]

private lemma pwDeriv_const_add_integral {g : ℝ → E} {c d : ℝ}
    (hg : IsPiecewiseContinuousOn g c d) (hcd : c < d) (z : E) {s : ℝ} (hs : s ∈ Icc c d) :
    pwDeriv (fun u ↦ z + ∫ r in c..u, g r) d s = g s := by
  let F : ℝ → E := fun u ↦ ∫ r in c..u, g r
  have hF_pc1 : TauCeti.IsPiecewiseC1On F c d :=
    intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hg hcd.le
  obtain ⟨_, hF_right, hF_left, _⟩ := (tauCeti_isPiecewiseC1On_iff_pwDeriv hcd.le).mp hF_pc1
  have hpw := pwDeriv_intervalIntegral_eq_of_mem_Icc hg hcd hs
  rcases hs.2.eq_or_lt with hsd | hsd
  · rw [hsd] at hpw ⊢
    rw [pwDeriv_of_ge le_rfl] at hpw ⊢
    rw [(HasDerivWithinAt.const_add z (hF_left hcd).hasDerivWithinAt).derivWithin
      (uniqueDiffWithinAt_Iic d)]
    exact hpw
  · rw [pwDeriv_of_lt hsd] at hpw ⊢
    rw [(HasDerivWithinAt.const_add z (hF_right s ⟨hs.1, hsd⟩).hasDerivWithinAt).derivWithin
      (uniqueDiffWithinAt_Ici s)]
    exact hpw

/-- Global existence, uniqueness, Gronwall stability, and piecewise-`C¹` regularity for a
`t`-independent ODE `x_z(t) = z + ∫ c..t, f(s, x_z(s)) ds` on a subinterval `[c, d] ⊆ [a, b]`
(`c < d`) within `volterraStripS x_ref a b γ`. -/
theorem existsUnique_ode_global_of_subinterval
    {f : ℝ → E → E} {x_ref : ℝ → E} {a b L M c d γ : ℝ}
    (hf : IsVolterraLipschitzOn (fun _ s v ↦ f s v) (volterraStripS x_ref a b γ) a b L M)
    (hcd : c < d) (hsub : Icc c d ⊆ Icc a b) (hγ : 0 < γ)
    (hx_ref : ContinuousOn x_ref (Icc c d))
    (href_eq : ∀ t ∈ Icc c d, x_ref t = x_ref c + ∫ s in c..t, f s (x_ref s)) :
    ∃ δ > 0, ∃ sol : E → ℝ → E,
      EqOn (sol (x_ref c)) x_ref (Icc c d) ∧
      TendstoUniformlyOn sol x_ref (𝓝 (x_ref c)) (Icc c d) ∧
      ∀ z ∈ Metric.ball (x_ref c) δ,
        TauCeti.IsPiecewiseC1On (sol z) c d ∧
        (∀ t ∈ Icc c d, ‖sol z t - x_ref t‖ < γ) ∧
        (∀ t ∈ Icc c d, sol z t = z + ∫ s in c..t, f s (sol z s)) ∧
        (∀ s ∈ Ico c d, pwDeriv (sol z) d s = f s (sol z s)) ∧
        (d = b → IsPiecewiseContinuousOn (fun s ↦ f s (sol z s)) c d ∧
          ∀ s ∈ Icc c d, pwDeriv (sol z) d s = f s (sol z s)) ∧
        (∃ S : Finset ℝ, (S : Set ℝ) ⊆ Ioo c d ∧
          ∀ s ∈ Ioo c d \ (S : Set ℝ),
            DifferentiableAt ℝ (sol z) s ∧ deriv (sol z) s = f s (sol z s)) ∧
        (∀ y : ℝ → E, ContinuousOn y (Icc c d) →
          (∀ s ∈ Icc c d, ‖y s - x_ref s‖ ≤ γ) →
          (∀ t ∈ Icc c d, y t = z + ∫ s in c..t, f s (y s)) →
          EqOn y (sol z) (Icc c d)) ∧
        (∀ t ∈ Icc c d, ‖sol z t - x_ref t‖ ≤ ‖z - x_ref c‖ * Real.exp (L * (t - c))) := by
  have hR : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d,
      ∀ v : E, ‖v - x_ref s‖ ≤ γ → (t, s, v) ∈ volterraStripS x_ref a b γ :=
    fun _ ht _ hs _ hv ↦ ⟨hsub ht, hsub hs, hv⟩
  obtain ⟨δ, hδ, solC, hsolC_x₀, _, hunif, hsolC⟩ :=
    existsUnique_volterra_global_initialValue_of_tube hf hcd.le hsub hx_ref href_eq hγ hR
  let sol : E → ℝ → E := fun z t ↦ if ht : t ∈ Icc c d then solC z ⟨t, ht⟩ else z
  have hsol_eq_solC : ∀ (z : E) {t : ℝ} (ht : t ∈ Icc c d), sol z t = solC z ⟨t, ht⟩ := by
    intro z t ht; dsimp only [sol]; split_ifs; rfl
  have hsol_ref : EqOn (sol (x_ref c)) x_ref (Icc c d) := fun t ht ↦ by
    rw [hsol_eq_solC _ ht, hsolC_x₀]; rfl
  refine ⟨δ, hδ, sol, hsol_ref, hunif, fun z hz ↦ ?_⟩
  obtain ⟨hlt, hR_z, heq_z, huniq_z, _⟩ := hsolC z hz
  have hsol_cont : ContinuousOn (sol z) (Icc c d) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((solC z).continuous.congr fun t ↦ (hsol_eq_solC z t.2).symm)
  have hsol_int_eq : ∀ t ∈ Icc c d, sol z t = z + ∫ s in c..t, f s (sol z s) := fun t ht ↦ by
    rw [hsol_eq_solC z ht, heq_z t ht]
  have hsol_R_c : ∀ r ∈ Icc c d, (c, r, sol z r) ∈ volterraStripS x_ref a b γ := fun r hr ↦ by
    rw [hsol_eq_solC z hr]
    exact hR_z ⟨c, left_mem_Icc.mpr hcd.le⟩ ⟨r, hr⟩
  obtain ⟨g, hg_pc, hg_Ico, hg_b⟩ :=
    exists_isPiecewiseContinuousOn_ode_rhs hf hcd hsub hsol_cont hsol_R_c
  have hsol_g_eq : EqOn (sol z) (fun u ↦ z + ∫ r in c..u, g r) (Icc c d) := fun t ht ↦ by
    rw [hsol_int_eq t ht]
    refine congrArg (fun w ↦ z + w) (intervalIntegral.integral_congr_ae ?_)
    filter_upwards [show ∀ᵐ r ∂volume, r ≠ d by simp [ae_iff, measure_singleton]] with r hrd hr
    have hr_cd : r ∈ Icc c d := uIcc_subset_Icc (left_mem_Icc.mpr hcd.le) ht (uIoc_subset_uIcc hr)
    exact (hg_Ico r ⟨hr_cd.1, hr_cd.2.lt_of_ne hrd⟩).symm
  have hpc1_rhs : TauCeti.IsPiecewiseC1On (fun u ↦ z + ∫ r in c..u, g r) c d :=
    (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const).add
      (intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hg_pc hcd.le)
  have hpc1 : TauCeti.IsPiecewiseC1On (sol z) c d :=
    hpc1_rhs.congr (uIcc_of_le hcd.le ▸ hsol_g_eq)
  have hpw_g : ∀ s ∈ Icc c d, pwDeriv (sol z) d s = g s := fun s hs ↦ by
    rw [pwDeriv_congr hcd hsol_g_eq hs, pwDeriv_const_add_integral hg_pc hcd z hs]
  have hpw_Ico : ∀ s ∈ Ico c d, pwDeriv (sol z) d s = f s (sol z s) := fun s hs ↦ by
    rw [hpw_g s (Ico_subset_Icc_self hs), hg_Ico s hs]
  obtain ⟨S, hS, hS_diff⟩ := exists_finset_pwDeriv_eq_deriv hpc1 hcd.le
  refine ⟨hpc1, fun t ht ↦ by rw [hsol_eq_solC z ht]; exact hlt ⟨t, ht⟩, hsol_int_eq, hpw_Ico,
    fun hdb ↦ ?_, ⟨S, hS, fun s hs ↦ ?_⟩, fun y hy_c hy_bd hy_eq t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hg_eq_f : EqOn (fun s ↦ f s (sol z s)) g (Icc c d) := fun s hs ↦ by
      rcases hs.2.eq_or_lt with hsd | hsd
      · rw [hsd]; exact (hg_b hdb).symm
      · exact (hg_Ico s ⟨hs.1, hsd⟩).symm
    exact ⟨hg_pc.congr hg_eq_f, fun s hs ↦ (hpw_g s hs).trans (hg_eq_f hs).symm⟩
  · obtain ⟨hdiff_s, hpw_s⟩ := hS_diff s hs
    exact ⟨hdiff_s, by rw [← hpw_s, hpw_Ico s ⟨hs.1.1.le, hs.1.2⟩]⟩
  · rw [hsol_eq_solC z ht]
    exact huniq_z y hy_c (fun t' ht' s' hs' ↦ ⟨hsub ht', hsub hs', hy_bd s' hs'⟩) hy_eq t ht
  · have hle := volterra_gronwall_le hf hcd.le hsub (left_mem_Icc.mpr hcd.le) hsol_cont hx_ref
      (fun t' ht' s' hs' ↦ ⟨hsub ht', hsub hs', by
        rw [hsol_eq_solC z hs']; exact (hlt ⟨s', hs'⟩).le⟩)
      (fun t' ht' s' hs' ↦ ⟨hsub ht', hsub hs', by simp [hγ.le]⟩)
      hsol_int_eq href_eq (norm_nonneg _) (fun _ _ ↦ le_rfl) t ht
    rwa [abs_of_nonneg (sub_nonneg.mpr ht.1)] at hle

/-- Global existence, uniqueness, Gronwall stability, and piecewise-`C¹` regularity for a
`t`-independent ODE `x_z(t) = z + ∫ c..t, f(s, x_z(s)) ds` on `volterraStripS x_ref c d γ`
(`c < d`, `0 < γ`). -/
theorem existsUnique_ode_global_of_tube
    {f : ℝ → E → E} {x_ref : ℝ → E} {L M c d γ : ℝ}
    (hf : IsVolterraLipschitzOn (fun _ s v ↦ f s v) (volterraStripS x_ref c d γ) c d L M)
    (hγ : 0 < γ) (hx_ref : ContinuousOn x_ref (Icc c d))
    (href_eq : ∀ t ∈ Icc c d, x_ref t = x_ref c + ∫ s in c..t, f s (x_ref s)) :
    ∃ δ > 0, ∃ sol : E → ℝ → E,
      EqOn (sol (x_ref c)) x_ref (Icc c d) ∧
      TendstoUniformlyOn sol x_ref (𝓝 (x_ref c)) (Icc c d) ∧
      ∀ z ∈ Metric.ball (x_ref c) δ,
        TauCeti.IsPiecewiseC1On (sol z) c d ∧
        IsPiecewiseContinuousOn (fun s ↦ f s (sol z s)) c d ∧
        (∀ t ∈ Icc c d, ‖sol z t - x_ref t‖ < γ) ∧
        (∀ t ∈ Icc c d, sol z t = z + ∫ s in c..t, f s (sol z s)) ∧
        (∀ s ∈ Icc c d, pwDeriv (sol z) d s = f s (sol z s)) ∧
        (∃ S : Finset ℝ, (S : Set ℝ) ⊆ Ioo c d ∧
          ∀ s ∈ Ioo c d \ (S : Set ℝ),
            DifferentiableAt ℝ (sol z) s ∧ deriv (sol z) s = f s (sol z s)) ∧
        (∀ y : ℝ → E, ContinuousOn y (Icc c d) →
          (∀ s ∈ Icc c d, ‖y s - x_ref s‖ ≤ γ) →
          (∀ t ∈ Icc c d, y t = z + ∫ s in c..t, f s (y s)) →
          EqOn y (sol z) (Icc c d)) ∧
        (∀ t ∈ Icc c d, ‖sol z t - x_ref t‖ ≤ ‖z - x_ref c‖ * Real.exp (L * (t - c))) := by
  obtain ⟨δ, hδ, sol, href, hunif, hsol⟩ :=
    existsUnique_ode_global_of_subinterval hf hf.lt Subset.rfl hγ hx_ref href_eq
  refine ⟨δ, hδ, sol, href, hunif, fun z hz ↦ ?_⟩
  obtain ⟨hpc1, hlt, heq, _, hd_eq, hdiff, huniq, hgron⟩ := hsol z hz
  obtain ⟨hpc_rhs, hpw_Icc⟩ := hd_eq rfl
  exact ⟨hpc1, hpc_rhs, hlt, heq, hpw_Icc, hdiff, huniq, hgron⟩

end ODESpecialization

end Papers.arxiv_2503_07134
