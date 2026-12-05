module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Rybarczyk, Małgorzata Sulkowska,
   "Modularity of preferential attachment graphs", arXiv:2501.06771,
   https://arxiv.org/abs/2501.06771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06771.Martingales

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2501_06771.AnalyticEstimates
import Papers.arxiv_2501_06771.MartingaleInequalities

/-!
# Subset Volume Concentration in Preferential Attachment Trees and Multigraphs

This module formalizes exponential tail bounds and uniform high-probability concentration for subset
volumes in preferential attachment trees `paTree` and collapsed multigraphs `paGraph` with respect
to the arrival-time measure `muMeasure`, proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2501.06771».exists_vol_concentration_all`,
  `Papers.«arxiv-2501.06771».vol_concentration_all`:
  exponential tail bound `2 * 2^(-(1 + ε/2) t / h)` for tree subset volumes around
  `2 √t μ(prefixSet S t)` via the Warnke–Freedman inequality applied to `volMartingale`.
* `Papers.«arxiv-2501.06771».volume_paGraph_prefixSet_eq_paTree`:
  identification of prefix subset volumes in `paGraph h i` with mini-vertex prefix volumes in
  `paTree (h * i)`.
* `Papers.«arxiv-2501.06771».vol_concentration_for_all_i`,
  `Papers.«arxiv-2501.06771».vol_concentration`:
  uniform high-probability volume concentration simultaneously over all `S ⊆ V(paGraph h n ω)` and
  all vertex horizons `i ∈ {⌊log₂ n⌋, …, n}`, and its specialization at `i = n`.
* `Papers.«arxiv-2501.06771».vol_concentration_all_steps_treeVolProcess`,
  `Papers.«arxiv-2501.06771».vol_concentration_all_steps`:
  uniform high-probability volume concentration across all mini-vertex steps
  `t ∈ {h ⌊log₂ n⌋, …, h n}` simultaneously for all `S ⊆ V(paGraph h n ω)`.

## Source correspondence

* `modularity_PA.tex` (`arXiv:2501.06771`):
  `\label{thm:vol_concentration}`, `\label{thm:vol_concentration_all}`,
  `\label{cor:vol_conc_for_all_i}`, and `\label{lemma:Zis_all_concentrated}`.

## Formalization notes

None.
-/

public section

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Graph

namespace Papers.arxiv_2501_06771

/-! ### Exponential concentration of tree subset volumes (`\label{thm:vol_concentration_all}`) -/

private lemma nat_div_step_bounds {h t : ℕ} (hh : 1 ≤ h) :
    h * (t / h) ≤ t ∧ t < h * (t / h + 1) ∧ (4 * h ≤ t → 4 ≤ t / h) := by
  have hmod := Nat.div_add_mod t h
  have hlt := Nat.mod_lt t hh
  refine ⟨by omega, by linarith [mul_add h (t / h) 1, mul_one h], fun ht4 ↦ ?_⟩
  have hdiv := Nat.div_le_div_right (c := h) (by linarith : h * 4 ≤ t)
  rwa [Nat.mul_div_cancel_left 4 hh] at hdiv

private lemma paTreeMeasure_real_le_one (M : ℕ) (A : Set (PATrajectory M)) :
    (paTreeMeasure M).real A ≤ 1 :=
  (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ

private lemma inv_sqrt_pi_mul_coeffC_bounds {t : ℕ} (ht : 1 ≤ t) :
    Real.sqrt t ≤ 1 / (Real.sqrt Real.pi * coeffC t) ∧
      1 / (Real.sqrt Real.pi * coeffC t) ≤ Real.sqrt t + 1 / (2 * Real.sqrt t) := by
  obtain ⟨hlo, hhi⟩ := coeffC_bounds ht
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hc_pos : 0 < coeffC t := coeffC_pos t
  have hsp_st : Real.sqrt (Real.pi * t) = Real.sqrt Real.pi * Real.sqrt t :=
    Real.sqrt_mul Real.pi_pos.le t
  constructor
  · rw [le_div_iff₀ (mul_pos hsp hc_pos)]
    have h1 : coeffC t * (Real.sqrt Real.pi * Real.sqrt t) ≤ 1 := by
      rw [← hsp_st]
      exact (mul_le_mul_of_nonneg_right hhi (by positivity)).trans_eq
        (one_div_mul_cancel (by positivity))
    linarith
  · rw [div_le_iff₀ (mul_pos hsp hc_pos)]
    have hexp_ge : 1 - 1 / (4 * (t : ℝ)) ≤
        Real.exp (-1 / (8 * (t : ℝ)) - 1 / (4 * 144 * (t : ℝ) ^ 2)) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      have hsq : 1 / (4 * 144 * (t : ℝ) ^ 2) ≤ 1 / (8 * (t : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith [show (-1 / (8 * (t : ℝ)) - 1 / (4 * 144 * (t : ℝ) ^ 2)) + 1 -
          (1 - 1 / (4 * (t : ℝ))) = 1 / (8 * (t : ℝ)) - 1 / (4 * 144 * (t : ℝ) ^ 2) by
        field_simp [ht_pos.ne']; ring]
    have hspc_ge : (1 - 1 / (4 * (t : ℝ))) / Real.sqrt t ≤ Real.sqrt Real.pi * coeffC t := by
      have h1 := mul_le_mul_of_nonneg_left hlo hsp.le
      rw [hsp_st, show Real.sqrt Real.pi *
          (Real.exp (-1 / (8 * (t : ℝ)) - 1 / (4 * 144 * (t : ℝ) ^ 2)) *
            (1 / (Real.sqrt Real.pi * Real.sqrt t))) =
          Real.exp (-1 / (8 * (t : ℝ)) - 1 / (4 * 144 * (t : ℝ) ^ 2)) / Real.sqrt t by
        field_simp [hsp.ne', hst.ne']] at h1
      exact (div_le_div_of_nonneg_right hexp_ge hst.le).trans h1
    have hprod_ge : 1 ≤ ((1 - 1 / (4 * (t : ℝ))) / Real.sqrt t) *
        (Real.sqrt t + 1 / (2 * Real.sqrt t)) := by
      have hsq_st : Real.sqrt t * Real.sqrt t = (t : ℝ) := Real.mul_self_sqrt ht_pos.le
      rw [show ((1 - 1 / (4 * (t : ℝ))) / Real.sqrt t) * (Real.sqrt t + 1 / (2 * Real.sqrt t)) =
          1 + (2 * (t : ℝ) - 1) / (8 * (t : ℝ) ^ 2) by
        field_simp [ht_pos.ne', hst.ne']; nlinarith [hsq_st]]
      linarith [show 0 ≤ (2 * (t : ℝ) - 1) / (8 * (t : ℝ) ^ 2) from
        div_nonneg (by linarith) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hspc_ge
      (by positivity : 0 ≤ Real.sqrt t + 1 / (2 * Real.sqrt t))]

private lemma log_div_nat_div_le {h t : ℕ} (hh : 1 ≤ h) (ht : 4 * h ≤ t) :
    Real.log ((t : ℝ) / ((t / h : ℕ) : ℝ)) ≤ Real.log h + 1 / (((t / h - 1 : ℕ) : ℝ)) := by
  obtain ⟨_, ht_lt, ht₀_ge4⟩ := nat_div_step_bounds hh
  have ht₀4 := ht₀_ge4 ht
  set t₀ := t / h
  have hm_pos : (0 : ℝ) < ((t₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t₀ - 1)
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by positivity
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
  have hquot_le : (t : ℝ) / (t₀ : ℝ) ≤ (h : ℝ) * (1 + 1 / (t₀ : ℝ)) := by
    rw [div_le_iff₀ ht₀_pos]
    have hcast : (t : ℝ) ≤ (h : ℝ) * ((t₀ : ℝ) + 1) := by exact_mod_cast ht_lt.le
    linarith [show (h : ℝ) * (1 + 1 / (t₀ : ℝ)) * (t₀ : ℝ) = (h : ℝ) * ((t₀ : ℝ) + 1) by
      field_simp [ht₀_pos.ne']]
  have hlog1 := Real.log_le_log (by positivity) hquot_le
  rw [Real.log_mul hh_pos.ne' (by positivity)] at hlog1
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (t₀ : ℝ)),
    one_div_le_one_div_of_le hm_pos (by exact_mod_cast (Nat.sub_le t₀ 1) : ((t₀ - 1 : ℕ) : ℝ) ≤ t₀)]

private lemma sqrt_div_nat_div_sub_one_le {h t : ℕ} (hh : 1 ≤ h) (ht : 4 * h ≤ t) :
    Real.sqrt (((t : ℝ) / (h : ℝ)) / (((t / h - 1 : ℕ) : ℝ))) ≤
      1 + 1 / (((t / h - 1 : ℕ) : ℝ)) := by
  obtain ⟨_, ht_lt, ht₀_ge4⟩ := nat_div_step_bounds hh
  have ht₀4 := ht₀_ge4 ht
  set t₀ := t / h
  set m : ℝ := ((t₀ - 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := by dsimp [m]; exact_mod_cast (by omega : 1 ≤ t₀ - 1)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hth_le : (t : ℝ) / (h : ℝ) ≤ m + 2 := by
    rw [div_le_iff₀ hh_pos, show (m + 2) * (h : ℝ) = (h : ℝ) * ((t₀ : ℝ) + 1) by
      dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ t₀), Nat.cast_one]; ring]
    exact_mod_cast ht_lt.le
  refine Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀ hm_pos).mpr ?_⟩
  linarith [show (1 + 1 / m) ^ 2 * m = m + 2 + 1 / m by field_simp [hm_pos.ne']; ring,
    show 0 ≤ 1 / m by positivity]

private lemma freedman_vol_exponent_ge {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε)
    {t : ℕ} (ht4 : 4 * h ≤ t)
    (hm_ge : 3 * (1 + ε / 2) * (1 + (4 / 3) * (1 + (3 / 4) * ε) * gVolBar h) /
        (ε * (1 + (3 / 4) * ε) * gVolBar h) ≤ (((t / h - 1 : ℕ) : ℝ))) :
    let t₀ := t / h
    let c' := 1 + (3 / 4) * ε
    let A := 2 / Real.sqrt (Real.pi * ((t₀ - 1 : ℕ) : ℝ))
    let W := (1 / (4 * Real.pi)) * (Real.log ((t : ℝ) / (t₀ : ℝ)) + 1 / (8 * (t₀ : ℝ) ^ 2))
    let lam := c' * gVolBar h / Real.sqrt Real.pi * Real.sqrt ((t : ℝ) / (h : ℝ))
    (1 + ε / 2) * Real.log 2 * ((t : ℝ) / (h : ℝ)) ≤
      lam ^ 2 / (2 * W + 2 * A * lam / 3) := by
  intro t₀ c' A W lam
  have ht₀_ge4 : 4 ≤ t₀ := (nat_div_step_bounds hh).2.2 ht4
  set m : ℝ := ((t₀ - 1 : ℕ) : ℝ)
  have hm_ge1 : (1 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (by omega : 1 ≤ t₀ - 1)
  have hm_pos : 0 < m := by linarith
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 1 ≤ t)
  have hx_pos : 0 < (t : ℝ) / (h : ℝ) := div_pos ht_pos hh_pos
  have hg_pos : 0 < gVolBar h := gVolBar_pos h
  have hc'_pos : 0 < c' := by dsimp [c']; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogh_nn : 0 ≤ Real.log h := Real.log_nonneg (by exact_mod_cast hh)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsp_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have ht₀_le_t : t₀ ≤ t := Nat.div_le_self t h
  have ht₀_pos : (0 : ℝ) < t₀ := by positivity
  have hW_pos : 0 < W := mul_pos (by positivity) (add_pos_of_nonneg_of_pos
    (Real.log_nonneg ((one_le_div ht₀_pos).mpr (by exact_mod_cast ht₀_le_t))) (by positivity))
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hden_pos : 0 < 2 * W + 2 * A * lam / 3 := by positivity
  set D : ℝ := (1 / 2) * (Real.log ((t : ℝ) / (t₀ : ℝ)) + 1 / (8 * (t₀ : ℝ) ^ 2)) +
    (4 / 3) * c' * gVolBar h * Real.sqrt (((t : ℝ) / (h : ℝ)) / m)
  have hden_eq : 2 * W + 2 * A * lam / 3 = D / Real.pi := by
    dsimp only [W, A, lam, D, m]
    rw [Real.sqrt_mul hpi_pos.le, Real.sqrt_div hx_pos.le]
    have hsm_pos : 0 < Real.sqrt (((t₀ - 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr hm_pos
    have hsp_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi_pos.le
    field_simp [hpi_pos.ne', hsp_pos.ne', hsm_pos.ne']
    rw [hsp_sq]; ring
  have hlam_sq : lam ^ 2 = (c' ^ 2 * gVolBar h ^ 2 / Real.pi) * ((t : ℝ) / (h : ℝ)) := by
    dsimp only [lam]
    rw [mul_pow, div_pow, Real.sq_sqrt hpi_pos.le, Real.sq_sqrt hx_pos.le]; ring
  have hD_pos : 0 < D := (div_pos_iff_of_pos_right hpi_pos).mp (hden_eq ▸ hden_pos)
  rw [show lam ^ 2 / (2 * W + 2 * A * lam / 3) =
      (c' ^ 2 * gVolBar h ^ 2 / D) * ((t : ℝ) / (h : ℝ)) by
    rw [hlam_sq, hden_eq]; field_simp [hpi_pos.ne', hD_pos.ne']]
  refine mul_le_mul_of_nonneg_right ((le_div_iff₀ hD_pos).mpr ?_) hx_pos.le
  set D_inf : ℝ := (1 / 2) * Real.log h + (4 / 3) * c' * gVolBar h
  set K : ℝ := 1 + (4 / 3) * c' * gVolBar h
  have hD_le : D ≤ D_inf + K / m := by
    have hlog := log_div_nat_div_le hh ht4
    have hsqrt := sqrt_div_nat_div_sub_one_le hh ht4
    have h8 : 1 / (8 * (t₀ : ℝ) ^ 2) ≤ 1 / m := one_div_le_one_div_of_le hm_pos (by
      have : m ≤ (t₀ : ℝ) := by dsimp [m]; exact_mod_cast (Nat.sub_le t₀ 1)
      nlinarith)
    have hprod := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ (4 / 3) * c' * gVolBar h)
    dsimp only [D, D_inf, K, m, t₀] at hlog hsqrt h8 hprod ⊢
    linarith [show (1 / 2) * (Real.log h + 1 / ((t / h - 1 : ℕ) : ℝ) +
          1 / ((t / h - 1 : ℕ) : ℝ)) +
        (4 / 3) * c' * gVolBar h * (1 + 1 / ((t / h - 1 : ℕ) : ℝ)) =
        ((1 / 2) * Real.log h + (4 / 3) * c' * gVolBar h) +
          (1 + (4 / 3) * c' * gVolBar h) / ((t / h - 1 : ℕ) : ℝ) by
      field_simp [hm_pos.ne']; ring]
  have hgap : (1 / 3) * ε * c' * Real.log 2 * gVolBar h ≤
      c' ^ 2 * gVolBar h ^ 2 - (1 + ε / 2) * Real.log 2 * D_inf := by
    rw [show c' ^ 2 * gVolBar h ^ 2 - (1 + ε / 2) * Real.log 2 * D_inf =
        (1 / 2) * Real.log 2 * Real.log h * (ε + (9 / 16) * ε ^ 2) +
          (1 / 3) * ε * c' * Real.log 2 * gVolBar h by
      dsimp only [D_inf, c']; rw [gVolBar_sq_eq hh]; ring]
    linarith [show 0 ≤ (1 / 2) * Real.log 2 * Real.log h * (ε + (9 / 16) * ε ^ 2) by positivity]
  have hK_le : (1 + ε / 2) * Real.log 2 * (K / m) ≤
      (1 / 3) * ε * c' * Real.log 2 * gVolBar h := by
    rw [mul_div_assoc', div_le_iff₀ hm_pos]
    have hm_ge' : 3 * (1 + ε / 2) * K / (ε * c' * gVolBar h) ≤ m := hm_ge
    rw [div_le_iff₀ (by positivity)] at hm_ge'
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hD_le (by positivity : 0 ≤ (1 + ε / 2) * Real.log 2)]

private lemma abs_treeVolProcess_sub_lt_of_volMartingale_lt {h n t : ℕ} (hh : 1 ≤ h)
    {ε : ℝ} (hε : 0 < ε) (ht4 : 4 * h ≤ t) (htM : t ≤ h * n)
    (ht_det : (4 + (1 + (3 / 4) * ε) * gVolBar h) * Real.sqrt h /
        (2 * ε + (ε / 4) * gVolBar h) ≤ Real.sqrt t)
    (S : Set ℕ) (ω : PATrajectory (h * n))
    (hmg : |volMartingale (h * n) S t ω - volMartingale (h * n) S (t / h) ω| <
        (1 + (3 / 4) * ε) * gVolBar h / Real.sqrt Real.pi * Real.sqrt ((t : ℝ) / (h : ℝ))) :
    |treeVolProcess (h * n) S t ω - 2 * Real.sqrt t * muMeasure (h * n) (prefixSet S t)| <
      (1 + ε) * gVol h * (t : ℝ) / Real.sqrt h := by
  set t₀ := t / h
  set c' := 1 + (3 / 4) * ε
  set lam := c' * gVolBar h / Real.sqrt Real.pi * Real.sqrt ((t : ℝ) / (h : ℝ))
  have ht1 : 1 ≤ t := by omega
  have ht₀_ge4 : 4 ≤ t₀ := (nat_div_step_bounds hh).2.2 ht4
  have ht₀1 : 1 ≤ t₀ := by omega
  have ht₀M : t₀ ≤ h * n := (Nat.div_le_self t h).trans htM
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀1
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
  have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hsp_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsh_ge1 : 1 ≤ Real.sqrt h := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hh)
  have hst_ge1 : 1 ≤ Real.sqrt t := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast ht1)
  have hg_pos : 0 < gVolBar h := gVolBar_pos h
  have hc'_pos : 0 < c' := by dsimp [c']; linarith
  set R := 1 / (Real.sqrt Real.pi * coeffC t)
  obtain ⟨hR_lo, hR_hi⟩ := inv_sqrt_pi_mul_coeffC_bounds ht1
  have hR_pos : 0 < R := hst_pos.trans_le hR_lo
  have hinv_ct : 1 / coeffC t = Real.sqrt Real.pi * R := by
    dsimp [R]; field_simp [hsp_pos.ne', (coeffC_pos t).ne']
  obtain ⟨hmg_lo, hmg_hi⟩ := abs_lt.mp hmg
  rw [volMartingale_eq_sub_muMeasure ⟨ht1, htM⟩ S ω,
    volMartingale_eq_sub_muMeasure ⟨ht₀1, ht₀M⟩ S ω] at hmg_lo hmg_hi
  set Zt := treeVolProcess (h * n) S t ω
  set Z0 := treeVolProcess (h * n) S t₀ ω
  set μt := muMeasure (h * n) (prefixSet S t)
  set μ0 := muMeasure (h * n) (prefixSet S t₀)
  have hμt_nn : 0 ≤ μt := muMeasure_nonneg _ _
  have hμ0_nn : 0 ≤ μ0 := muMeasure_nonneg _ _
  have hμt_le : μt ≤ Real.sqrt t + 1 / 2 := muMeasure_prefixSet_le ⟨ht1, htM⟩ S
  have hμ0_le : μ0 ≤ Real.sqrt t₀ + 1 / 2 := muMeasure_prefixSet_le ⟨ht₀1, ht₀M⟩ S
  have hZ0_nn : 0 ≤ Z0 := treeVolProcess_nonneg _ S t₀ ω
  have hZ0_le : Z0 ≤ 2 * (t₀ : ℝ) := treeVolProcess_le_two_mul ⟨ht₀1, ht₀M⟩ S ω
  have hst0_le : Real.sqrt t₀ ≤ Real.sqrt t / Real.sqrt h := by
    rw [← Real.sqrt_div ht_pos.le]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hh_pos).mpr
      (by linarith [(by exact_mod_cast (nat_div_step_bounds hh).1 : (h : ℝ) * t₀ ≤ t)]))
  have hR_mul_st : (Real.sqrt t + 1 / (2 * Real.sqrt t)) * (Real.sqrt t / Real.sqrt h) =
      (t : ℝ) / Real.sqrt h + 1 / (2 * Real.sqrt h) := by
    have hsq : Real.sqrt t * Real.sqrt t = (t : ℝ) := Real.mul_self_sqrt ht_pos.le
    field_simp [hst_pos.ne', hsh_pos.ne']; nlinarith [hsq]
  have hinv_2sh_le : 1 / (2 * Real.sqrt h) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  have hinv_2st_le : 1 / (2 * Real.sqrt t) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  have hlam_term : Real.sqrt Real.pi * R * lam ≤
      c' * gVolBar h * ((t : ℝ) / Real.sqrt h) + c' * gVolBar h := by
    rw [show Real.sqrt Real.pi * R * lam = c' * gVolBar h * (R * (Real.sqrt t / Real.sqrt h)) by
      dsimp only [lam]; rw [Real.sqrt_div ht_pos.le]; field_simp [hsp_pos.ne', hsh_pos.ne']]
    have h1 := mul_le_mul_of_nonneg_right hR_hi (by positivity : 0 ≤ Real.sqrt t / Real.sqrt h)
    rw [hR_mul_st] at h1
    have h2 := mul_le_mul_of_nonneg_left
      (by linarith : R * (Real.sqrt t / Real.sqrt h) ≤ (t : ℝ) / Real.sqrt h + 1)
      (by positivity : 0 ≤ c' * gVolBar h)
    linarith [show c' * gVolBar h * ((t : ℝ) / Real.sqrt h + 1) =
      c' * gVolBar h * ((t : ℝ) / Real.sqrt h) + c' * gVolBar h by ring]
  set δ := 2 * ε + (ε / 4) * gVolBar h
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have herr_absorb : Real.sqrt t + 3 + c' * gVolBar h ≤ δ * ((t : ℝ) / Real.sqrt h) := by
    have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ_pos).mp ht_det)
      (div_nonneg hst_pos.le hsh_pos.le)
    have hlhs : (4 + c' * gVolBar h) * Real.sqrt h * (Real.sqrt t / Real.sqrt h) =
        (4 + c' * gVolBar h) * Real.sqrt t := by field_simp [hsh_pos.ne']
    have hrhs : Real.sqrt t * δ * (Real.sqrt t / Real.sqrt h) = δ * ((t : ℝ) / Real.sqrt h) := by
      have hsq : Real.sqrt t * Real.sqrt t = (t : ℝ) := Real.mul_self_sqrt ht_pos.le
      rw [show Real.sqrt t * δ * (Real.sqrt t / Real.sqrt h) =
        δ * ((Real.sqrt t * Real.sqrt t) / Real.sqrt h) by ring, hsq]
    have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ 3 + c' * gVolBar h) hst_ge1
    linarith [show (4 + c' * gVolBar h) * Real.sqrt t =
      Real.sqrt t + (3 + c' * gVolBar h) * Real.sqrt t by ring]
  rw [abs_lt, show (1 + ε) * gVol h * (t : ℝ) / Real.sqrt h =
      (2 + c' * gVolBar h + δ) * ((t : ℝ) / Real.sqrt h) by
    rw [show gVol h = gVolBar h + 2 by linarith [gVolBar_def h]]; dsimp only [c', δ]; ring]
  have hadd_rate : (2 + c' * gVolBar h + δ) * ((t : ℝ) / Real.sqrt h) =
      2 * ((t : ℝ) / Real.sqrt h) + c' * gVolBar h * ((t : ℝ) / Real.sqrt h) +
        δ * ((t : ℝ) / Real.sqrt h) := by ring
  rw [hadd_rate]
  constructor
  · have hct_gt : (2 / Real.sqrt Real.pi) * μt - (2 / Real.sqrt Real.pi) * μ0 - lam <
        coeffC t * Zt := by linarith [mul_nonneg (coeffC_nonneg t₀) hZ0_nn]
    have hZt_gt : 2 * R * μt - 2 * R * μ0 - Real.sqrt Real.pi * R * lam < Zt := by
      have hm := mul_lt_mul_of_pos_left hct_gt (one_div_pos.mpr (coeffC_pos t))
      rwa [show (1 / coeffC t) * (coeffC t * Zt) = Zt by field_simp [(coeffC_pos t).ne'],
        show (1 / coeffC t) * ((2 / Real.sqrt Real.pi) * μt - (2 / Real.sqrt Real.pi) * μ0 - lam) =
          2 * R * μt - 2 * R * μ0 - Real.sqrt Real.pi * R * lam by
          rw [hinv_ct]; field_simp [hsp_pos.ne']] at hm
    have h1 : 2 * Real.sqrt t * μt ≤ 2 * R * μt := mul_le_mul_of_nonneg_right (by linarith) hμt_nn
    have h2 : 2 * R * μ0 ≤ 2 * ((t : ℝ) / Real.sqrt h) + Real.sqrt t + 2 := by
      have ha := mul_le_mul_of_nonneg_left (mul_le_mul (show R ≤ Real.sqrt t + 1 / (2 * Real.sqrt t)
          from hR_hi) (by linarith : μ0 ≤ Real.sqrt t / Real.sqrt h + 1 / 2)
        hμ0_nn (by positivity)) zero_le_two
      have hb : 2 * ((Real.sqrt t + 1 / (2 * Real.sqrt t)) * (Real.sqrt t / Real.sqrt h + 1 / 2)) =
          2 * ((Real.sqrt t + 1 / (2 * Real.sqrt t)) * (Real.sqrt t / Real.sqrt h)) +
            Real.sqrt t + 1 / (2 * Real.sqrt t) := by ring
      have hc : 2 * (R * μ0) = 2 * R * μ0 := by ring
      have hd : 2 * (1 / (2 * Real.sqrt h)) ≤ 1 := by
        rw [show (2 : ℝ) * (1 / (2 * Real.sqrt h)) = 1 / Real.sqrt h by ring]
        exact (div_le_one hsh_pos).mpr hsh_ge1
      linarith [hR_mul_st]
    linarith
  · have hct_lt : coeffC t * Zt < (2 / Real.sqrt Real.pi) * μt + coeffC t₀ * Z0 + lam := by
      linarith [show 0 ≤ (2 / Real.sqrt Real.pi) * μ0 by positivity]
    have hZt_lt : Zt < 2 * R * μt + (Real.sqrt Real.pi * R) * (coeffC t₀ * Z0) +
        Real.sqrt Real.pi * R * lam := by
      have hm := mul_lt_mul_of_pos_left hct_lt (one_div_pos.mpr (coeffC_pos t))
      rwa [show (1 / coeffC t) * (coeffC t * Zt) = Zt by field_simp [(coeffC_pos t).ne'],
        show (1 / coeffC t) * ((2 / Real.sqrt Real.pi) * μt + coeffC t₀ * Z0 + lam) =
          2 * R * μt + (Real.sqrt Real.pi * R) * (coeffC t₀ * Z0) +
            Real.sqrt Real.pi * R * lam by rw [hinv_ct]; field_simp [hsp_pos.ne']] at hm
    have h1 : 2 * R * μt ≤ 2 * Real.sqrt t * μt + 2 := by
      have ha := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (show R ≤ _ from hR_hi) hμt_nn) zero_le_two
      have hb : 2 * ((Real.sqrt t + 1 / (2 * Real.sqrt t)) * μt) =
          2 * Real.sqrt t * μt + μt / Real.sqrt t := by field_simp [hst_pos.ne']
      have hc : μt / Real.sqrt t ≤ 2 := (div_le_iff₀ hst_pos).mpr (by linarith)
      have hd : 2 * (R * μt) = 2 * R * μt := by ring
      linarith
    have h2 : (Real.sqrt Real.pi * R) * (coeffC t₀ * Z0) ≤ 2 * ((t : ℝ) / Real.sqrt h) + 1 := by
      have hst0_pos : 0 < Real.sqrt t₀ := Real.sqrt_pos.mpr ht₀_pos
      have hsq0 : Real.sqrt t₀ * Real.sqrt t₀ = (t₀ : ℝ) := Real.mul_self_sqrt ht₀_pos.le
      have hp := mul_le_mul (coeffC_bounds ht₀1).2 hZ0_le hZ0_nn (by positivity)
      rw [Real.sqrt_mul Real.pi_pos.le] at hp
      have hp' : coeffC t₀ * Z0 ≤ 2 * Real.sqrt t₀ / Real.sqrt Real.pi := by
        calc coeffC t₀ * Z0 ≤ 1 / (Real.sqrt Real.pi * Real.sqrt t₀) * (2 * (t₀ : ℝ)) := hp
          _ = 1 / (Real.sqrt Real.pi * Real.sqrt t₀) * (2 * (Real.sqrt t₀ * Real.sqrt t₀)) := by
              rw [hsq0]
          _ = 2 * Real.sqrt t₀ / Real.sqrt Real.pi := by
              field_simp [hsp_pos.ne', hst0_pos.ne']
      have hm1 := mul_le_mul_of_nonneg_left hp' (by positivity : 0 ≤ Real.sqrt Real.pi * R)
      rw [show (Real.sqrt Real.pi * R) * (2 * Real.sqrt t₀ / Real.sqrt Real.pi) =
          2 * (R * Real.sqrt t₀) by field_simp [hsp_pos.ne']] at hm1
      have ha := mul_le_mul_of_nonneg_left (mul_le_mul (show R ≤ _ from hR_hi) hst0_le
        (Real.sqrt_nonneg _) (by positivity)) zero_le_two
      have hb : 2 * (1 / (2 * Real.sqrt h)) ≤ 1 := by
        rw [show (2 : ℝ) * (1 / (2 * Real.sqrt h)) = 1 / Real.sqrt h by ring]
        exact (div_le_one hsh_pos).mpr hsh_ge1
      linarith [hR_mul_st]
    linarith

/-- Uniform exponential tail bound for subset volumes in the preferential attachment tree: for every
`h ≥ 1` and `ε > 0`, there exists a threshold `T₀ ≥ 1` such that for all `n, t` with
`T₀ ≤ t ≤ h * n` and every `S : Set ℕ`, the probability that
`|vol_{T_t}(prefixSet S t) - 2 √t μ(prefixSet S t)| ≥ (1 + ε) gVol(h) t / √h` is at most
`2 * 2^(-(1 + ε / 2) t / h)`. -/
theorem exists_vol_concentration_all {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ (n t : ℕ) (ht : t ∈ Set.Icc T₀ (h * n)) (S : Set ℕ),
      (paTreeMeasure (h * n)).real {ω |
        (1 + ε) * gVol h * (t : ℝ) / Real.sqrt h ≤
          |((paTree t (paPrefixProj t ht.2 ω)).volume (prefixSet S t) : ℝ) -
            2 * Real.sqrt t * muMeasure (h * n) (prefixSet S t)|} ≤
        2 * (2 : ℝ) ^ (-(1 + ε / 2) * (t : ℝ) / (h : ℝ)) := by
  set c' : ℝ := 1 + (3 / 4) * ε
  set K : ℝ := 1 + (4 / 3) * c' * gVolBar h
  set m_min : ℕ := ⌈3 * (1 + ε / 2) * K / (ε * c' * gVolBar h)⌉₊ + 1
  set δ : ℝ := 2 * ε + (ε / 4) * gVolBar h
  set t_det : ℕ := ⌈((4 + c' * gVolBar h) * Real.sqrt h / δ) ^ 2⌉₊
  refine ⟨max (max (4 * h) (h * (m_min + 1))) t_det, by omega, fun n t ⟨htT, htM⟩ S ↦ ?_⟩
  have ht4 : 4 * h ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans htT)
  have ht_m : h * (m_min + 1) ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans htT)
  have ht_d : t_det ≤ t := (le_max_right _ _).trans htT
  have ht1 : 1 ≤ t := by omega
  set t₀ := t / h
  have ht₀_ge4 : 4 ≤ t₀ := (nat_div_step_bounds hh).2.2 ht4
  have ht₀_ge_m : m_min + 1 ≤ t₀ :=
    (Nat.mul_div_cancel_left (m_min + 1) hh).symm.trans_le (Nat.div_le_div_right ht_m)
  have ht₀_le_t : t₀ ≤ t := Nat.div_le_self t h
  have hm_ge : 3 * (1 + ε / 2) * K / (ε * c' * gVolBar h) ≤ (((t₀ - 1 : ℕ) : ℝ)) := by
    refine le_trans ?_ (by exact_mod_cast (by omega : m_min ≤ t₀ - 1) : (m_min : ℝ) ≤ _)
    dsimp [m_min]; push_cast; linarith [Nat.le_ceil (3 * (1 + ε / 2) * K / (ε * c' * gVolBar h))]
  have hg_pos : 0 < gVolBar h := gVolBar_pos h
  have hc'_pos : 0 < c' := by dsimp [c']; linarith
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have ht_det_sqrt : (4 + c' * gVolBar h) * Real.sqrt h / δ ≤ Real.sqrt t :=
    (Real.le_sqrt (by positivity) (Nat.cast_nonneg t)).mpr
      ((Nat.le_ceil _).trans (by exact_mod_cast ht_d))
  set A : ℝ := 2 / Real.sqrt (Real.pi * ((t₀ - 1 : ℕ) : ℝ))
  set W : ℝ := (1 / (4 * Real.pi)) * (Real.log ((t : ℝ) / (t₀ : ℝ)) + 1 / (8 * (t₀ : ℝ) ^ 2))
  set lam : ℝ := c' * gVolBar h / Real.sqrt Real.pi * Real.sqrt ((t : ℝ) / (h : ℝ))
  have hm_pos : (0 : ℝ) < ((t₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t₀ - 1)
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
  have ht₀_pos : (0 : ℝ) < t₀ := by positivity
  have hW_pos : 0 < W := mul_pos (by positivity) (add_pos_of_nonneg_of_pos
    (Real.log_nonneg ((one_le_div ht₀_pos).mpr (by exact_mod_cast ht₀_le_t))) (by positivity))
  have hinc : ∀ j ∈ Set.Icc (t₀ + 1) t, ∀ᵐ ω ∂(paTreeMeasure (h * n)),
      |volMartingale (h * n) S j ω - volMartingale (h * n) S (j - 1) ω| ≤ A := by
    rintro j ⟨hj_lo, hj_hi⟩; refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hstep := abs_volMartingale_sub_le (by omega : 1 ≤ j - 1) (by omega : j - 1 + 1 ≤ h * n) S ω
    rw [show j - 1 + 1 = j by omega] at hstep
    exact hstep.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (by omega : t₀ - 1 ≤ j - 1)) Real.pi_pos.le)))
  have hvar : ∀ᵐ ω ∂(paTreeMeasure (h * n)), ∑ j ∈ Finset.Icc (t₀ + 1) t,
      condVar (paFiltration (h * n) (j - 1))
        (fun ω' ↦ volMartingale (h * n) S j ω' - volMartingale (h * n) S (j - 1) ω')
        (paTreeMeasure (h * n)) ω ≤ W := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hterm : ∀ j ∈ Finset.Icc (t₀ + 1) t,
        condVar (paFiltration (h * n) (j - 1))
          (fun ω' ↦ volMartingale (h * n) S j ω' - volMartingale (h * n) S (j - 1) ω')
          (paTreeMeasure (h * n)) ω ≤ (1 / (4 * Real.pi)) * (1 / (j : ℝ)) := fun j hj ↦ by
      rcases Finset.mem_Icc.mp hj with ⟨hj_lo, hj_hi⟩
      have hcv := condVar_volMartingale_sub_le_pt (by omega : 1 ≤ j - 1)
        (by omega : j - 1 + 1 ≤ h * n) S ω
      rw [show j - 1 + 1 = j by omega] at hcv
      exact hcv.trans_eq
        (by rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one, sub_add_cancel]; ring)
    exact (Finset.sum_le_sum hterm).trans ((Finset.mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left (sum_Icc_inv_le_log_div_add (by omega : 1 ≤ t₀) ht₀_le_t)
        (by positivity)))
  have hfreed := freedman_abs_inequality_Icc (martingale_volMartingale (h * n) S) ht₀_le_t
    (fun j _ ↦ memLp_volMartingale (h * n) S j) (show 0 < lam by positivity) hW_pos
    (show 0 < A by positivity) hinc hvar
  have hsub : {ω : PATrajectory (h * n) |
      (1 + ε) * gVol h * (t : ℝ) / Real.sqrt h ≤
        |((paTree t (paPrefixProj t htM ω)).volume (prefixSet S t) : ℝ) -
          2 * Real.sqrt t * muMeasure (h * n) (prefixSet S t)|} ⊆
      {ω : PATrajectory (h * n) |
        lam ≤ |volMartingale (h * n) S t ω - volMartingale (h * n) S t₀ ω|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt; push Not at hlt
    have habs := abs_treeVolProcess_sub_lt_of_volMartingale_lt hh hε ht4 htM ht_det_sqrt S ω hlt
    rw [treeVolProcess_eq ⟨ht1, htM⟩ S ω] at habs; linarith
  have hexp_le : Real.exp (-lam ^ 2 / (2 * W + 2 * A * lam / 3)) ≤
      (2 : ℝ) ^ (-(1 + ε / 2) * (t : ℝ) / (h : ℝ)) := by
    rw [Real.rpow_def_of_pos two_pos]
    have hneg : -lam ^ 2 / (2 * W + 2 * A * lam / 3) ≤
        -((1 + ε / 2) * Real.log 2 * ((t : ℝ) / (h : ℝ))) := by
      rw [neg_div]; exact neg_le_neg (freedman_vol_exponent_ge hh hε ht4 hm_ge)
    exact Real.exp_le_exp.mpr (hneg.trans_eq (by ring))
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hfreed.trans (by linarith))

/-- Filter-eventual exponential tail bound for subset volumes in the preferential attachment tree:
for `h ≥ 1` and `ε > 0`, eventually in `t`, for every horizon `n` with `t ≤ h * n` and every
`S : Set ℕ`, the tail probability beyond `(1 + ε) gVol(h) t / √h` is at most
`2 * 2^(-(1 + ε / 2) t / h)`. -/
theorem vol_concentration_all {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ (n : ℕ) (ht : t ≤ h * n) (S : Set ℕ),
      (paTreeMeasure (h * n)).real {ω |
        (1 + ε) * gVol h * (t : ℝ) / Real.sqrt h ≤
          |((paTree t (paPrefixProj t ht ω)).volume (prefixSet S t) : ℝ) -
            2 * Real.sqrt t * muMeasure (h * n) (prefixSet S t)|} ≤
        2 * (2 : ℝ) ^ (-(1 + ε / 2) * (t : ℝ) / (h : ℝ)) := by
  obtain ⟨T₀, _, hbound⟩ := exists_vol_concentration_all hh hε
  filter_upwards [eventually_ge_atTop T₀] with t ht n htn S
  exact hbound n t ⟨ht, htn⟩ S

/-! ### Uniform volume concentration across prefixes and subsets
(`\label{cor:vol_conc_for_all_i}`, `\label{thm:vol_concentration}`) -/

private lemma paMiniVertices_prefixSet_eq {h n i : ℕ} (hh : 1 ≤ h) (hi : i ≤ n) (S : Set ℕ) :
    paMiniVertices h i (prefixSet S i) = prefixSet (paMiniVertices h n S) (h * i) := by
  ext u
  simp only [mem_paMiniVertices_iff, mem_prefixSet_iff, Set.mem_Icc]
  refine ⟨fun ⟨⟨hu1, hui⟩, huS, _, _⟩ ↦
      ⟨⟨⟨hu1, hui.trans (Nat.mul_le_mul_left h hi)⟩, huS⟩, hu1, hui⟩,
    fun ⟨⟨_, huS⟩, hu1, hui⟩ ↦ ?_⟩
  have hv := paMiniToVertex_mem_Icc hh ⟨hu1, hui⟩
  exact ⟨⟨hu1, hui⟩, huS, hv.1, hv.2⟩

/-- Identification of the prefix subset volume `(paGraph h i ...).volume (prefixSet S i)` at vertex
step `i ≤ n` with the mini-vertex prefix volume in `paTree (h * i)`. -/
theorem volume_paGraph_prefixSet_eq_paTree {h n i : ℕ} (hh : 1 ≤ h) (hi : i ≤ n)
    (ω : PATrajectory (h * n)) (S : Set ℕ) :
    (paGraph h i (paPrefixProj (h * i) (Nat.mul_le_mul_left h hi) ω)).volume (prefixSet S i) =
      (paTree (h * i) (paPrefixProj (h * i) (Nat.mul_le_mul_left h hi) ω)).volume
        (prefixSet (paMiniVertices h n S) (h * i)) := by
  rw [volume_paGraph_eq_paTree hh, paMiniVertices_prefixSet_eq hh hi S]

private lemma sum_Icc_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {L n : ℕ} (hLn : L ≤ n) :
    ∑ i ∈ Finset.Icc L n, r ^ i ≤ r ^ L / (1 - r) := by
  rw [le_div_iff₀ (sub_pos.mpr hr1), mul_comm]
  have htel : ∀ m, L ≤ m →
      (1 - r) * ∑ i ∈ Finset.Icc L m, r ^ i = r ^ L - r ^ (m + 1) := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => simp [pow_succ]; ring
    | succ m hm ih => rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; simp [pow_succ]; ring
  rw [htel n hLn]
  linarith [pow_nonneg hr0 (n + 1)]

private lemma tendsto_nat_log_two_atTop : Tendsto (Nat.log 2) atTop atTop :=
  tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr
    ⟨2 ^ B, fun _ hn ↦ Nat.le_log_of_pow_le (by norm_num) hn⟩

/-- Uniform high-probability subset volume concentration across all prefix multigraphs `paGraph h i`
for `i ∈ {⌊log₂ n⌋, …, n}` and all vertex subsets `S ⊆ V(paGraph h n ω)`. -/
theorem vol_concentration_for_all_i {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real {ω |
      ∀ (i : ℕ) (hi : i ∈ Set.Icc ⌊Real.logb 2 (n : ℝ)⌋₊ n),
        ∀ S ⊆ V(paGraph h n ω),
          |((paGraph h i (paPrefixProj (h * i) (Nat.mul_le_mul_left h hi.2) ω)).volume
              (prefixSet S i) : ℝ) -
            2 * Real.sqrt ((h * i : ℕ) : ℝ) *
              muMeasure (h * n) (prefixSet (paMiniVertices h n S) (h * i))| ≤
          (1 + ε) * gVol h * ((h * i : ℕ) : ℝ) / Real.sqrt h})
      atTop (𝓝 1) := by
  obtain ⟨T₀, hT₀, htail⟩ := exists_vol_concentration_all hh hε
  let E : ∀ n : ℕ, Set (PATrajectory (h * n)) := fun n ↦
    {ω | ∀ (i : ℕ) (hi : i ∈ Set.Icc ⌊Real.logb 2 (n : ℝ)⌋₊ n),
      ∀ S ⊆ V(paGraph h n ω),
        |((paGraph h i (paPrefixProj (h * i) (Nat.mul_le_mul_left h hi.2) ω)).volume
            (prefixSet S i) : ℝ) -
          2 * Real.sqrt ((h * i : ℕ) : ℝ) *
            muMeasure (h * n) (prefixSet (paMiniVertices h n S) (h * i))| ≤
        (1 + ε) * gVol h * ((h * i : ℕ) : ℝ) / Real.sqrt h}
  set r : ℝ := (2 : ℝ) ^ (-(ε / 2))
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hupper_tendsto : Tendsto (fun n : ℕ ↦ 2 * (r ^ Nat.log 2 n / (1 - r))) atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp tendsto_nat_log_two_atTop
    simpa using (hp.div_const (1 - r)).const_mul 2
  have hcompl_zero : Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real (E n)ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hupper_tendsto
    filter_upwards [eventually_ge_atTop (2 ^ T₀)] with n hn
    classical
    let Bad (i : ℕ) (A : Finset ℕ) : Set (PATrajectory (h * n)) :=
      {ω | (1 + ε) * gVol h * ((h * i : ℕ) : ℝ) / Real.sqrt h ≤
        |treeVolProcess (h * n) (paMiniVertices h n (A : Set ℕ)) (h * i) ω -
          2 * Real.sqrt ((h * i : ℕ) : ℝ) *
            muMeasure (h * n) (prefixSet (paMiniVertices h n (A : Set ℕ)) (h * i))|}
    have hL_eq : ⌊Real.logb 2 (n : ℝ)⌋₊ = Nat.log 2 n := floor_logb_two_eq_nat_log n
    have hT_le_L : T₀ ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
    have hsub : (E n)ᶜ ⊆
        ⋃ i ∈ Finset.Icc (Nat.log 2 n) n, ⋃ A ∈ (Finset.Icc 1 i).powerset, Bad i A := by
      intro ω hω
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
      push Not at hω
      rcases hω with ⟨i, hi, S, _, hlt⟩
      rw [hL_eq] at hi
      let A : Finset ℕ := (Finset.Icc 1 i).filter (· ∈ S)
      have hA_coe : (A : Set ℕ) = prefixSet S i := by
        ext v; simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, mem_prefixSet_iff]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
      have hmini_eq : prefixSet (paMiniVertices h n (A : Set ℕ)) (h * i) =
          prefixSet (paMiniVertices h n S) (h * i) := by
        rw [hA_coe, prefixSet_def S i, paMiniVertices_inter_Icc hh S, prefixSet_def, prefixSet_def,
          Set.inter_assoc, Set.inter_self]
      have hi1 : 1 ≤ h * i := Nat.mul_pos hh (hT₀.trans (hT_le_L.trans hi.1))
      have hiM : h * i ≤ h * n := Nat.mul_le_mul_left h hi.2
      refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_Icc.mpr hi, Set.mem_iUnion₂.mpr
        ⟨A, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩⟩
      simp only [Bad, Set.mem_ofPred_eq]
      rw [treeVolProcess_eq ⟨hi1, hiM⟩, hmini_eq, ← volume_paGraph_prefixSet_eq_paTree hh hi.2 ω S]
      exact hlt.le
    have hbad_le : ∀ i ∈ Finset.Icc (Nat.log 2 n) n, ∀ A ∈ (Finset.Icc 1 i).powerset,
        (paTreeMeasure (h * n)).real (Bad i A) ≤
          2 * (2 : ℝ) ^ (-(1 + ε / 2) * ((h * i : ℕ) : ℝ) / (h : ℝ)) := by
      intro i hi A _
      rcases Finset.mem_Icc.mp hi with ⟨hi_lo, hi_hi⟩
      have hi_T : T₀ ≤ h * i :=
        (hT_le_L.trans hi_lo).trans ((one_mul i).symm.trans_le (Nat.mul_le_mul_right i hh))
      have hi_M : h * i ≤ h * n := Nat.mul_le_mul_left h hi_hi
      have heq_set : Bad i A = {ω | (1 + ε) * gVol h * ((h * i : ℕ) : ℝ) / Real.sqrt h ≤
          |((paTree (h * i) (paPrefixProj (h * i) hi_M ω)).volume
              (prefixSet (paMiniVertices h n (A : Set ℕ)) (h * i)) : ℝ) -
            2 * Real.sqrt ((h * i : ℕ) : ℝ) *
              muMeasure (h * n) (prefixSet (paMiniVertices h n (A : Set ℕ)) (h * i))|} := by
        ext ω; simp only [Bad, Set.mem_ofPred_eq, treeVolProcess_eq ⟨hT₀.trans hi_T, hi_M⟩]
      rw [heq_set]
      exact htail n (h * i) ⟨hi_T, hi_M⟩ (paMiniVertices h n (A : Set ℕ))
    have hstep1 := (measureReal_mono hsub (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le (μ := paTreeMeasure (h * n)) _ _)
    have hstep2 : ∑ i ∈ Finset.Icc (Nat.log 2 n) n,
          (paTreeMeasure (h * n)).real (⋃ A ∈ (Finset.Icc 1 i).powerset, Bad i A) ≤
        ∑ i ∈ Finset.Icc (Nat.log 2 n) n, 2 * r ^ i := by
      refine Finset.sum_le_sum fun i hi ↦
        (measureReal_biUnion_finset_le (μ := paTreeMeasure (h * n)) _ _).trans ?_
      refine (Finset.sum_le_sum fun A hA ↦ hbad_le i hi A hA).trans_eq ?_
      rw [Finset.sum_const, Finset.card_powerset, Nat.card_Icc, show i + 1 - 1 = i by omega,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hh_ne : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
      rw [show -(1 + ε / 2) * ((h * i : ℕ) : ℝ) / (h : ℝ) = -(1 + ε / 2) * (i : ℝ) by
          push_cast; field_simp [hh_ne],
        ← Real.rpow_natCast (2 : ℝ) i,
        show (2 : ℝ) ^ (i : ℝ) * (2 * (2 : ℝ) ^ (-(1 + ε / 2) * (i : ℝ))) =
          2 * ((2 : ℝ) ^ (i : ℝ) * (2 : ℝ) ^ (-(1 + ε / 2) * (i : ℝ))) by ring,
        ← Real.rpow_add two_pos,
        show (i : ℝ) + -(1 + ε / 2) * (i : ℝ) = -(ε / 2) * (i : ℝ) by ring,
        Real.rpow_mul two_pos.le, Real.rpow_natCast]
    exact hstep1.trans (hstep2.trans ((Finset.mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left (sum_Icc_geom_le hr0.le hr1 (nat_log_two_le_self n)) zero_le_two)))
  have h1 : Tendsto (fun n : ℕ ↦ 1 - (paTreeMeasure (h * n)).real (E n)ᶜ) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hcompl_zero
  refine h1.congr fun n ↦ ?_
  rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ, sub_sub_cancel]

/-- Uniform high-probability subset volume concentration on `paGraph h n`: for every `h ≥ 1` and
`ε > 0`, with probability tending to `1` as `n → ∞`, every subset `S ⊆ V(paGraph h n ω)` satisfies
`|vol_{G_n^h}(S) - 2 √(h n) μ(paMiniVertices h n S)| ≤ (1 + ε) gVol(h) (h n) / √h`. -/
theorem vol_concentration {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real {ω |
      ∀ S ⊆ V(paGraph h n ω),
        |((paGraph h n ω).volume S : ℝ) -
          2 * Real.sqrt ((h * n : ℕ) : ℝ) * muMeasure (h * n) (paMiniVertices h n S)| ≤
        (1 + ε) * gVol h * ((h * n : ℕ) : ℝ) / Real.sqrt h})
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (vol_concentration_for_all_i hh hε)
    tendsto_const_nhds (fun n ↦ measureReal_mono fun ω hω S hS ↦ ?_)
    (fun n ↦ paTreeMeasure_real_le_one (h * n) _)
  have hn_mem : n ∈ Set.Icc ⌊Real.logb 2 (n : ℝ)⌋₊ n :=
    ⟨(floor_logb_two_eq_nat_log n).trans_le (nat_log_two_le_self n), le_rfl⟩
  have hspec := hω n hn_mem S hS
  have hS_sub : S ⊆ Set.Icc 1 n := by rwa [vertexSet_paGraph hh ω] at hS
  have hmS_sub : paMiniVertices h n S ⊆ Set.Icc 1 (h * n) := fun u hu ↦
    (mem_paMiniVertices_iff h n S u).mp hu |>.1
  simpa only [paPrefixProj_refl, prefixSet_eq_self_of_subset hS_sub,
    prefixSet_eq_self_of_subset hmS_sub] using hspec

/-! ### Uniform volume concentration across all mini-vertex steps
(`\label{lemma:Zis_all_concentrated}`) -/

private lemma treeVolProcess_add_bounds {M j k : ℕ} (hj1 : 1 ≤ j) (hjkM : j + k ≤ M)
    (U : Set ℕ) (ω : PATrajectory M) :
    treeVolProcess M U j ω ≤ treeVolProcess M U (j + k) ω ∧
      treeVolProcess M U (j + k) ω ≤ treeVolProcess M U j ω + 2 * (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hlo, hhi⟩ := ih (by omega)
    obtain ⟨hstep_lo, hstep_hi⟩ := treeVolProcess_mono_succ_le (by omega : 1 ≤ j + k)
      (by omega : j + k + 1 ≤ M) U ω
    rw [← Nat.add_assoc]; push_cast; exact ⟨hlo.trans hstep_lo, by linarith⟩

private lemma two_sqrt_mul_muMeasure_add_bounds {M j k : ℕ} (hj1 : 1 ≤ j) (hjkM : j + k ≤ M)
    (U : Set ℕ) :
    2 * Real.sqrt j * muMeasure M (prefixSet U j) ≤
        2 * Real.sqrt ((j + k : ℕ) : ℝ) * muMeasure M (prefixSet U (j + k)) ∧
      2 * Real.sqrt ((j + k : ℕ) : ℝ) * muMeasure M (prefixSet U (j + k)) ≤
        2 * Real.sqrt j * muMeasure M (prefixSet U j) + 3 * (k : ℝ) := by
  set μj := muMeasure M (prefixSet U j)
  set μjk := muMeasure M (prefixSet U (j + k))
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
  have hsj_pos : 0 < Real.sqrt j := Real.sqrt_pos.mpr hj_pos
  have hsj_ge1 : 1 ≤ Real.sqrt j := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hj1)
  have hs_le : Real.sqrt j ≤ Real.sqrt ((j + k : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_add_right j k))
  have hμ_mono : μj ≤ μjk := muMeasure_mono_set M fun u hu ↦ by
    rcases mem_prefixSet_iff.mp hu with ⟨h1, h2, _⟩
    exact mem_prefixSet_iff.mpr ⟨h1, h2, by omega⟩
  constructor
  · exact mul_le_mul (by linarith) hμ_mono (muMeasure_nonneg M _) (by positivity)
  · have hpart1 : 2 * (Real.sqrt ((j + k : ℕ) : ℝ) - Real.sqrt j) * μjk ≤ 2 * (k : ℝ) := by
      have hμjk_le : μjk ≤ Real.sqrt ((j + k : ℕ) : ℝ) + Real.sqrt j := by
        linarith [muMeasure_prefixSet_le (M := M) (t := j + k) ⟨by omega, hjkM⟩ U]
      have hm := mul_le_mul_of_nonneg_left hμjk_le
        (by linarith : 0 ≤ 2 * (Real.sqrt ((j + k : ℕ) : ℝ) - Real.sqrt j))
      have hs1 : Real.sqrt ((j + k : ℕ) : ℝ) ^ 2 = (j : ℝ) + (k : ℝ) :=
        (Real.sq_sqrt (Nat.cast_nonneg (j + k))).trans (by push_cast; rfl)
      have hs2 : Real.sqrt j ^ 2 = (j : ℝ) := Real.sq_sqrt hj_pos.le
      nlinarith
    have hpart2 : 2 * Real.sqrt j * (μjk - μj) ≤ (k : ℝ) := by
      have hsplit : ∑ ℓ ∈ Finset.Icc 1 (j + k), indDelta U ℓ * coeffC (ℓ - 1) =
          ∑ ℓ ∈ Finset.Icc 1 j, indDelta U ℓ * coeffC (ℓ - 1) +
            ∑ ℓ ∈ Finset.Icc (j + 1) (j + k), indDelta U ℓ * coeffC (ℓ - 1) := by
        rw [← Finset.sum_sdiff (Finset.Icc_subset_Icc_right (Nat.le_add_right j k)), add_comm]
        refine congrArg₂ (· + ·) rfl (Finset.sum_congr ?_ fun _ _ ↦ rfl)
        ext ℓ; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
      have hdiff : μjk - μj = (Real.sqrt Real.pi / 2) *
          ∑ ℓ ∈ Finset.Icc (j + 1) (j + k), indDelta U ℓ * coeffC (ℓ - 1) := by
        dsimp only [μjk, μj]
        rw [muMeasure_prefixSet_eq hjkM U, muMeasure_prefixSet_eq (by omega : j ≤ M) U, hsplit]
        ring
      have hsp_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have hsum_le : ∑ ℓ ∈ Finset.Icc (j + 1) (j + k), indDelta U ℓ * coeffC (ℓ - 1) ≤
          (k : ℝ) * (1 / (Real.sqrt Real.pi * Real.sqrt j)) := by
        have hle : ∑ ℓ ∈ Finset.Icc (j + 1) (j + k), indDelta U ℓ * coeffC (ℓ - 1) ≤
            ∑ _ℓ ∈ Finset.Icc (j + 1) (j + k), (1 / (Real.sqrt Real.pi * Real.sqrt j)) :=
          Finset.sum_le_sum fun ℓ hℓ ↦ by
            have hℓ_lo := (Finset.mem_Icc.mp hℓ).1
            exact (mul_le_of_le_one_left (coeffC_nonneg _) (indDelta_le_one U ℓ)).trans
              ((coeffC_antitone (by omega : j ≤ ℓ - 1)).trans
                ((coeffC_bounds hj1).2.trans_eq (by rw [Real.sqrt_mul Real.pi_pos.le])))
        exact hle.trans_eq (by
          rw [Finset.sum_const, Nat.card_Icc, show j + k + 1 - (j + 1) = k by omega, nsmul_eq_mul])
      rw [hdiff, show 2 * Real.sqrt j * ((Real.sqrt Real.pi / 2) *
          ∑ ℓ ∈ Finset.Icc (j + 1) (j + k), indDelta U ℓ * coeffC (ℓ - 1)) =
          (Real.sqrt j * Real.sqrt Real.pi) *
            ∑ ℓ ∈ Finset.Icc (j + 1) (j + k), indDelta U ℓ * coeffC (ℓ - 1) by ring]
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
        (by field_simp [hsj_pos.ne', hsp_pos.ne'])
    linarith

/-- Uniform high-probability subset volume concentration across all mini-vertex arrival times
`t ∈ {h ⌊log₂ n⌋, …, h n}`, phrased in terms of `treeVolProcess`. -/
theorem vol_concentration_all_steps_treeVolProcess {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real {ω |
      ∀ t ∈ Set.Icc (h * ⌊Real.logb 2 (n : ℝ)⌋₊) (h * n),
        ∀ S ⊆ V(paGraph h n ω),
          |treeVolProcess (h * n) (paMiniVertices h n S) t ω -
            2 * Real.sqrt t * muMeasure (h * n) (prefixSet (paMiniVertices h n S) t)| ≤
          (1 + ε) * gVol h * (t : ℝ) / Real.sqrt h})
      atTop (𝓝 1) := by
  set N₀ : ℕ := ⌈3 * Real.sqrt h / ((ε / 2) * gVol h)⌉₊ + 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (vol_concentration_for_all_i hh (half_pos hε))
    tendsto_const_nhds ?_ (Eventually.of_forall fun n ↦ paTreeMeasure_real_le_one (h * n) _)
  filter_upwards [eventually_ge_atTop (2 ^ N₀)] with n hn
  refine measureReal_mono fun ω hω t ht S hS ↦ ?_
  have hN_le_L : N₀ ≤ ⌊Real.logb 2 (n : ℝ)⌋₊ := by
    rw [floor_logb_two_eq_nat_log]; exact Nat.le_log_of_pow_le (by norm_num) hn
  have hL_ge1 : 1 ≤ ⌊Real.logb 2 (n : ℝ)⌋₊ := by dsimp [N₀] at hN_le_L; omega
  set i := t / h
  set j := h * i
  set k := t % h
  have hjk : j + k = t := Nat.div_add_mod t h
  have hk_lt : k < h := Nat.mod_lt t hh
  have hi_lo : ⌊Real.logb 2 (n : ℝ)⌋₊ ≤ i := by
    have := Nat.div_le_div_right (c := h) ht.1
    rwa [Nat.mul_div_cancel_left _ hh] at this
  have hi_hi : i ≤ n := by
    have := Nat.div_le_div_right (c := h) ht.2
    rwa [Nat.mul_div_cancel_left _ hh] at this
  have hj1 : 1 ≤ j := Nat.mul_pos hh (hL_ge1.trans hi_lo)
  have hjM : j ≤ h * n := Nat.mul_le_mul_left h hi_hi
  have hjkM : j + k ≤ h * n := hjk.trans_le ht.2
  set mS := paMiniVertices h n S
  have hbase := hω i ⟨hi_lo, hi_hi⟩ S hS
  rw [volume_paGraph_prefixSet_eq_paTree hh hi_hi ω S, ← treeVolProcess_eq ⟨hj1, hjM⟩ mS ω] at hbase
  obtain ⟨hZ_lo, hZ_hi⟩ := treeVolProcess_add_bounds hj1 hjkM mS ω
  obtain ⟨hμ_lo, hμ_hi⟩ := two_sqrt_mul_muMeasure_add_bounds hj1 hjkM mS
  rw [hjk] at hZ_lo hZ_hi hμ_lo hμ_hi
  have hk_le_h : (k : ℝ) ≤ (h : ℝ) := by exact_mod_cast hk_lt.le
  have hj_le_t : (j : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by linarith [hjk] : j ≤ t)
  have hg_pos : 0 < gVol h := gVol_pos h
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
  have hrate_mono : (1 + ε / 2) * gVol h * (j : ℝ) / Real.sqrt h ≤
      (1 + ε / 2) * gVol h * (t : ℝ) / Real.sqrt h := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hj_le_t hsh_pos.le) (by positivity)
  have habsorb : 3 * (h : ℝ) ≤ (ε / 2) * gVol h * (t : ℝ) / Real.sqrt h := by
    have hL_ge : 3 * Real.sqrt h / ((ε / 2) * gVol h) ≤ (⌊Real.logb 2 (n : ℝ)⌋₊ : ℝ) := by
      refine le_trans ?_ (by exact_mod_cast hN_le_L : (N₀ : ℝ) ≤ _)
      dsimp [N₀]; push_cast
      linarith [Nat.le_ceil (3 * Real.sqrt h / ((ε / 2) * gVol h))]
    rw [div_le_iff₀ (by positivity)] at hL_ge
    rw [le_div_iff₀ hsh_pos]
    have ht_ge : (h : ℝ) * (⌊Real.logb 2 (n : ℝ)⌋₊ : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
    linarith [mul_le_mul_of_nonneg_left hL_ge hh_pos.le,
      mul_le_mul_of_nonneg_left ht_ge (by positivity : 0 ≤ (ε / 2) * gVol h)]
  rw [abs_le] at hbase ⊢
  rw [show (1 + ε) * gVol h * (t : ℝ) / Real.sqrt h =
    (1 + ε / 2) * gVol h * (t : ℝ) / Real.sqrt h +
      (ε / 2) * gVol h * (t : ℝ) / Real.sqrt h by ring]
  constructor <;> linarith

/-- Uniform high-probability subset volume concentration across all mini-vertex arrival times
`t ∈ {h ⌊log₂ n⌋, …, h n}` simultaneously for all vertex subsets `S ⊆ V(paGraph h n ω)`. -/
theorem vol_concentration_all_steps {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real {ω |
      ∀ (t : ℕ) (ht : t ∈ Set.Icc (h * ⌊Real.logb 2 (n : ℝ)⌋₊) (h * n)),
        ∀ S ⊆ V(paGraph h n ω),
          |((paTree t (paPrefixProj t ht.2 ω)).volume
              (prefixSet (paMiniVertices h n S) t) : ℝ) -
            2 * Real.sqrt t * muMeasure (h * n) (prefixSet (paMiniVertices h n S) t)| ≤
          (1 + ε) * gVol h * (t : ℝ) / Real.sqrt h})
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (vol_concentration_all_steps_treeVolProcess hh hε) tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ paTreeMeasure_real_le_one (h * n) _)
  filter_upwards [eventually_ge_atTop 2] with n hn
  refine measureReal_mono fun ω hω t ht S hS ↦ ?_
  have hL_ge1 : 1 ≤ ⌊Real.logb 2 (n : ℝ)⌋₊ := by
    rw [floor_logb_two_eq_nat_log]
    exact Nat.le_log_of_pow_le (by norm_num) hn
  have ht1 : 1 ≤ t := Nat.le_trans (Nat.mul_pos hh hL_ge1) ht.1
  simpa only [treeVolProcess_eq ⟨ht1, ht.2⟩] using hω t ht S hS

end Papers.arxiv_2501_06771
