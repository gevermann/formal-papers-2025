module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import Papers.arxiv_2507_16411.WeakFormulation
public import Papers.arxiv_2507_16411.TestFunctions
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonnegativity and Master Nonlinear Capacity Inequalities

Proves nonnegativity propagation for mild solutions with nonnegative initial data and derives
the master local and nonlocal nonlinear capacity inequalities via the rescaled Korányi–time
test function method on $\mathbf{H}_n$ in `arXiv:2507.16411`.

## Main declarations

* `Papers.arxiv_2507_16411.nonneg_of_isMildSolutionOn`.
* `Papers.arxiv_2507_16411.nonlinear_capacity_inequality_local`.
* `Papers.arxiv_2507_16411.nonlinear_capacity_inequality_nonlocal`.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Section 4 (`\label{sec4}`, lines 623–644): nonnegativity propagation
  (`nonneg_of_isMildSolutionOn`) and master nonlinear capacity estimates
  (`nonlinear_capacity_inequality_local`, `nonlinear_capacity_inequality_nonlocal`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN HeisenbergMixedHeat

private abbrev ProdSpace (n : ℕ) :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ

private instance instSigmaFiniteVolumeCap (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) :=
  haarMeasure_eq_volume (n := n) ▸ inferInstance

private instance instIsHaarMeasureVolumeCap (n : ℕ) :
    (volume : Measure (HeisenbergGroupN n)).IsHaarMeasure :=
  haarMeasure_eq_volume (n := n) ▸ inferInstance

/-! ### 1. Nonnegativity and Master Nonlinear Capacity Inequalities -/

section NonlinearCapacity

private noncomputable def youngConst (p c : ℝ) : ℝ :=
  ((p - 1) / p) * (p * c) ^ (-(1 / (p - 1)))

private theorem youngConst_pos {p c : ℝ} (hp : 1 < p) (hc : 0 < c) : 0 < youngConst p c := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  dsimp [youngConst]; exact mul_pos (div_pos hp1 hp0) (Real.rpow_pos_of_pos (mul_pos hp0 hc) _)

private theorem young_rpow_absorb {p a b c : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) : a * b ≤ c * a ^ p + youngConst p c * b ^ (p / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw : 1 / p + (p - 1) / p = 1 := by field_simp [hp0.ne']; ring
  have hpc : 0 < p * c := mul_pos hp0 hc
  let x : ℝ := p * c * a ^ p; let y : ℝ := (p * c) ^ (-(1 / (p - 1))) * b ^ (p / (p - 1))
  have hx_pow : x ^ (1 / p) = (p * c) ^ (1 / p) * a := by
    dsimp [x]; rw [Real.mul_rpow hpc.le (Real.rpow_nonneg ha p), ← Real.rpow_mul ha,
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hy_pow : y ^ ((p - 1) / p) = (p * c) ^ (-(1 / p)) * b := by
    dsimp [y]; rw [Real.mul_rpow (Real.rpow_nonneg hpc.le _) (Real.rpow_nonneg hb _),
      ← Real.rpow_mul hpc.le, ← Real.rpow_mul hb,
      show -(1 / (p - 1)) * ((p - 1) / p) = -(1 / p) by field_simp [hp0.ne', hp1.ne'],
      show (p / (p - 1)) * ((p - 1) / p) = 1 by field_simp [hp0.ne', hp1.ne'], Real.rpow_one]
  have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / p) (w₂ := (p - 1) / p)
    (p₁ := x) (p₂ := y) (by positivity) (by positivity)
    (mul_nonneg hpc.le (Real.rpow_nonneg ha p))
    (mul_nonneg (Real.rpow_nonneg hpc.le _) (Real.rpow_nonneg hb _)) hw
  rw [hx_pow, hy_pow] at hgm
  rw [show ((p * c) ^ (1 / p) * a) * ((p * c) ^ (-(1 / p)) * b) = a * b by
    calc _ = ((p * c) ^ (1 / p) * (p * c) ^ (-(1 / p))) * (a * b) := by ring
      _ = a * b := by rw [← Real.rpow_add hpc, add_neg_cancel, Real.rpow_zero, one_mul]] at hgm
  refine hgm.trans_eq ?_; dsimp [x, y, youngConst]; field_simp [hp0.ne']

private theorem continuousOn_powerComp {n : ℕ} {p T : ℝ} (hp : 1 < p)
    {w : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hw : ContinuousOn w (Icc 0 T)) :
    ContinuousOn (fun r ↦ (isPowerLipschitz_signedPower hp).compZeroAtInfty hp
      (signedPower_zero p) (w r)) (Icc 0 T) := by
  let hg := isPowerLipschitz_signedPower hp; have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  obtain ⟨Mw₀, hMw₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  let Mw : ℝ := max Mw₀ 0; let L0 : ℝ := 2 * p * (Mw + 4) ^ (p - 1) + 1
  have hL0 : 0 < L0 := by dsimp [L0]; positivity
  rw [Metric.continuousOn_iff] at hw ⊢; intro r₀ hr₀ ε hε
  obtain ⟨d0, hd0, hd0_lt⟩ := hw r₀ hr₀ (min 1 (ε / L0)) (lt_min zero_lt_one (div_pos hε hL0))
  refine ⟨d0, hd0, fun r hr hd ↦ ?_⟩; have h1 := hd0_lt r hr hd; rw [dist_eq_norm] at h1 ⊢
  have htri : ‖w r‖ ≤ ‖w r₀‖ + ‖w r - w r₀‖ := by simpa using norm_add_le (w r₀) (w r - w r₀)
  have hnr₀ : ‖w r₀‖ ≤ Mw := (hMw₀ r₀ hr₀).trans (le_max_left Mw₀ 0)
  have h1_le1 : ‖w r - w r₀‖ ≤ 1 := (lt_of_lt_of_le h1 (min_le_left _ _)).le
  have hnr : ‖w r‖ ≤ Mw + 4 := by linarith
  have hpw := add_le_add (Real.rpow_le_rpow (norm_nonneg _) hnr hp1)
    (Real.rpow_le_rpow (norm_nonneg _) (by linarith : ‖w r₀‖ ≤ Mw + 4) hp1)
  calc ‖hg.compZeroAtInfty hp (signedPower_zero p) (w r) -
          hg.compZeroAtInfty hp (signedPower_zero p) (w r₀)‖
      ≤ p * ‖w r - w r₀‖ * (‖w r‖ ^ (p - 1) + ‖w r₀‖ ^ (p - 1)) :=
        hg.norm_compZeroAtInfty_sub_le hp (signedPower_zero p) (w r) (w r₀)
    _ ≤ L0 * ‖w r - w r₀‖ := by
        have := mul_le_mul_of_nonneg_left hpw (mul_nonneg hg.1 (norm_nonneg (w r - w r₀)))
        dsimp [L0]; nlinarith [norm_nonneg (w r - w r₀)]
    _ < ε := (mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 (min_le_right _ _)) hL0).trans_eq
        (mul_div_cancel₀ ε hL0.ne')

private theorem powerDuhamel_eq_of_eqOn {n : ℕ} (hn : 1 ≤ n)
    {p₁ p₂ γ s : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hs : 0 ≤ s)
    (u₀ : C₀(HeisenbergGroupN n, ℝ)) {u v : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (heq : EqOn u v (Icc 0 s)) :
    powerDuhamelOperator hn hp₁ hp₂ γ u₀ u s = powerDuhamelOperator hn hp₁ hp₂ γ u₀ v s := by
  rw [powerDuhamelOperator_def, powerDuhamelOperator_def,
    duhamelOperator_def, duhamelOperator_def]
  congr 1
  · congr 1; refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le hs] at hr; congr 1; rw [memoryTerm_def, memoryTerm_def]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [uIoc_of_le hr.1.le] at hτ; rw [heq ⟨hτ.1.le, hτ.2.trans hr.2⟩]
  · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le hs] at hr; rw [heq ⟨hr.1.le, hr.2⟩]

private theorem duhamel_sub_eq_on_prefix {n : ℕ} (hn : 1 ≤ n)
    {p₁ p₂ γ t₀ t₁ : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hγ : γ < 1)
    (ht₀ : 0 ≤ t₀) (_ht₀₁ : t₀ ≤ t₁) (u₀ : C₀(HeisenbergGroupN n, ℝ))
    {u v : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (hu_cont : ContinuousOn u (Icc 0 t₁)) (hv_cont : ContinuousOn v (Icc 0 t₁))
    (heq0 : EqOn u v (Icc 0 t₀)) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ht₁_sub : t₁ - t₀ ≤ δ)
    (hub : ∀ s ∈ Icc 0 t₁, ‖u s‖ ≤ M) (hvb : ∀ s ∈ Icc 0 t₁, ‖v s‖ ≤ M)
    {R : ℝ} (hR : 0 ≤ R) (hR_bdd : ∀ s ∈ Icc t₀ t₁, ‖u s - v s‖ ≤ R)
    {s : ℝ} (hs : s ∈ Icc t₀ t₁) :
    ‖powerDuhamelOperator hn hp₁ hp₂ γ u₀ u s - powerDuhamelOperator hn hp₁ hp₂ γ u₀ v s‖ ≤
      (2 * p₁ * (δ / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) +
        2 * p₂ * δ * M ^ (p₂ - 1)) * R := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ; have h2γ : 0 < 2 - γ := by linarith
  have hp1_1 : 0 ≤ p₁ - 1 := sub_nonneg.mpr hp₁.le
  have hp2_1 : 0 ≤ p₂ - 1 := sub_nonneg.mpr hp₂.le
  let hf := isPowerLipschitz_signedPower hp₁; let hg := isPowerLipschitz_signedPower hp₂
  let F₁ := memoryTerm (n := n) hf hp₁ (signedPower_zero p₁) γ
  let F₂ : (ℝ → C₀(HeisenbergGroupN n, ℝ)) → ℝ → C₀(HeisenbergGroupN n, ℝ) :=
    fun w r ↦ hg.compZeroAtInfty hp₂ (signedPower_zero p₂) (w r)
  have hs_mem : s ∈ Icc 0 t₁ := ⟨ht₀.trans hs.1, hs.2⟩
  have hint_of : ∀ g : ℝ → C₀(HeisenbergGroupN n, ℝ), ContinuousOn g (Icc 0 t₁) →
      IntervalIntegrable (fun r ↦ heisenbergHeatSemigroupZeroAtInfty n hn (s - r) (g r))
        volume 0 s := fun g hg_c ↦ ContinuousOn.intervalIntegrable (uIcc_of_le hs_mem.1 ▸
    (continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
      (((continuous_const (y := s)).sub continuous_id).continuousOn.prodMk
        (hg_c.mono (Icc_subset_Icc_right hs_mem.2))))
  have hint_mem_u :=
    hint_of (F₁ u) (continuousOn_memoryTerm hf hp₁ (signedPower_zero p₁) hγ hu_cont)
  have hint_mem_v :=
    hint_of (F₁ v) (continuousOn_memoryTerm hf hp₁ (signedPower_zero p₁) hγ hv_cont)
  have hint_loc_u := hint_of (F₂ u) (continuousOn_powerComp hp₂ hu_cont)
  have hint_loc_v := hint_of (F₂ v) (continuousOn_powerComp hp₂ hv_cont)
  rw [powerDuhamelOperator_def, powerDuhamelOperator_def,
    duhamelOperator_def, duhamelOperator_def,
    show ∀ a b c d e : C₀(HeisenbergGroupN n, ℝ),
      (a + b + c) - (a + d + e) = (b - d) + (c - e) by intros; abel,
    ← intervalIntegral.integral_sub hint_mem_u hint_mem_v,
    ← intervalIntegral.integral_sub hint_loc_u hint_loc_v]
  have hsplit_int : ∀ {g : ℝ → C₀(HeisenbergGroupN n, ℝ)},
      IntervalIntegrable g volume 0 s → (∀ r ∈ Icc 0 t₀, g r = 0) →
      (∫ r in (0 : ℝ)..s, g r) = ∫ r in t₀..s, g r := fun hg_i hg0 ↦ by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_i.mono_set
        (by rw [uIcc_of_le ht₀, uIcc_of_le hs_mem.1]; exact Icc_subset_Icc_right hs.1))
      (hg_i.mono_set
        (by rw [uIcc_of_le hs.1, uIcc_of_le hs_mem.1]; exact Icc_subset_Icc_left ht₀)),
      intervalIntegral.integral_of_le ht₀,
      setIntegral_eq_zero_of_forall_eq_zero fun r (hr : r ∈ Ioc 0 t₀) ↦ hg0 r ⟨hr.1.le, hr.2⟩,
      zero_add]
  have hmem_r : ∀ r ∈ Ioc t₀ s,
      ‖F₁ u r - F₁ v r‖ ≤ 2 * p₁ * ((r - t₀) ^ (1 - γ) / (1 - γ)) * M ^ (p₁ - 1) * R := by
    intro r hr; have hr₀ : 0 ≤ r := ht₀.trans hr.1.le; have hrt : r ≤ t₁ := hr.2.trans hs.2
    have hiu :=
      intervalIntegrable_memory_integrand hf hp₁ (signedPower_zero p₁) hγ hr₀ hrt hu_cont
    have hiv :=
      intervalIntegrable_memory_integrand hf hp₁ (signedPower_zero p₁) hγ hr₀ hrt hv_cont
    dsimp [F₁]; rw [memoryTerm_def, memoryTerm_def, ← intervalIntegral.integral_sub hiu hiv,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((hiu.sub hiv).mono_set
          (by rw [uIcc_of_le ht₀, uIcc_of_le hr₀]; exact Icc_subset_Icc_right hr.1.le))
        ((hiu.sub hiv).mono_set
          (by rw [uIcc_of_le hr.1.le, uIcc_of_le hr₀]; exact Icc_subset_Icc_left ht₀)),
      intervalIntegral.integral_of_le ht₀,
      setIntegral_eq_zero_of_forall_eq_zero
        fun τ (hτ : τ ∈ Ioc 0 t₀) ↦ by rw [heq0 ⟨hτ.1.le, hτ.2⟩, sub_self], zero_add]
    have hdom : ∀ τ ∈ Ioc t₀ r,
        ‖((r - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ (signedPower_zero p₁) (u τ) -
          ((r - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ (signedPower_zero p₁) (v τ)‖ ≤
          (2 * p₁ * M ^ (p₁ - 1) * R) * (r - τ) ^ (-γ) := fun τ hτ ↦ by
      rw [(smul_sub ((r - τ) ^ (-γ)) (hf.compZeroAtInfty hp₁ (signedPower_zero p₁) (u τ))
        (hf.compZeroAtInfty hp₁ (signedPower_zero p₁) (v τ))).symm, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)]
      calc _ ≤ (r - τ) ^ (-γ) * (p₁ * ‖u τ - v τ‖ * (‖u τ‖ ^ (p₁ - 1) + ‖v τ‖ ^ (p₁ - 1))) :=
            mul_le_mul_of_nonneg_left
              (hf.norm_compZeroAtInfty_sub_le hp₁ (signedPower_zero p₁) (u τ) (v τ))
              (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)
        _ ≤ (r - τ) ^ (-γ) * (p₁ * R * (M ^ (p₁ - 1) + M ^ (p₁ - 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
              (hR_bdd τ ⟨hτ.1.le, hτ.2.trans hrt⟩) (zero_le_one.trans hp₁.le))
              (add_le_add (Real.rpow_le_rpow (norm_nonneg _)
                (hub τ ⟨ht₀.trans hτ.1.le, hτ.2.trans hrt⟩) hp1_1)
                (Real.rpow_le_rpow (norm_nonneg _)
                  (hvb τ ⟨ht₀.trans hτ.1.le, hτ.2.trans hrt⟩) hp1_1))
              (by positivity) (mul_nonneg (zero_le_one.trans hp₁.le) hR))
              (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)
        _ = (2 * p₁ * M ^ (p₁ - 1) * R) * (r - τ) ^ (-γ) := by ring
    have hint_τ : IntervalIntegrable
        (fun τ : ℝ ↦ (2 * p₁ * M ^ (p₁ - 1) * R) * (r - τ) ^ (-γ)) volume t₀ r := by
      simpa using (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r - t₀)
        (by linarith : -1 < -γ)).comp_sub_left r).symm).const_mul (2 * p₁ * M ^ (p₁ - 1) * R)
    calc ‖∫ τ in t₀..r, _‖ ≤ ∫ τ in t₀..r, (2 * p₁ * M ^ (p₁ - 1) * R) * (r - τ) ^ (-γ) :=
          intervalIntegral.norm_integral_le_of_norm_le hr.1.le (Eventually.of_forall hdom) hint_τ
      _ = 2 * p₁ * ((r - t₀) ^ (1 - γ) / (1 - γ)) * M ^ (p₁ - 1) * R := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (-γ)) r,
            sub_self, integral_rpow (Or.inl (by linarith : -1 < -γ)),
            Real.zero_rpow (by linarith : -γ + 1 ≠ 0), show -γ + 1 = 1 - γ by ring]; ring
  have hmem_int : ‖∫ r in (0 : ℝ)..s,
      (heisenbergHeatSemigroupZeroAtInfty n hn (s - r) (F₁ u r) -
        heisenbergHeatSemigroupZeroAtInfty n hn (s - r) (F₁ v r))‖ ≤
      2 * p₁ * (δ / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) * R := by
    rw [hsplit_int (hint_mem_u.sub hint_mem_v) fun r hr ↦ by
      have hmeq : F₁ u r = F₁ v r := by
        dsimp [F₁]; rw [memoryTerm_def, memoryTerm_def]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
        rw [uIoc_of_le hr.1] at hτ; rw [heq0 ⟨hτ.1.le, hτ.2.trans hr.2⟩]
      rw [hmeq, sub_self]]
    have hint_r : IntervalIntegrable
        (fun r : ℝ ↦ (2 * p₁ * M ^ (p₁ - 1) * R / (1 - γ)) * (r - t₀) ^ (1 - γ)) volume t₀ s := by
      simpa using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s - t₀)
        (by linarith : -1 < 1 - γ)).comp_sub_right t₀).const_mul
        (2 * p₁ * M ^ (p₁ - 1) * R / (1 - γ))
    have hpow_le : (s - t₀) ^ (2 - γ) ≤ δ :=
      (Real.rpow_le_rpow (sub_nonneg.mpr hs.1) (by linarith [hs.2, ht₁_sub]) h2γ.le).trans
        ((Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)).trans_eq (Real.rpow_one δ))
    calc _ ≤ ∫ r in t₀..s, (2 * p₁ * M ^ (p₁ - 1) * R / (1 - γ)) * (r - t₀) ^ (1 - γ) :=
          intervalIntegral.norm_integral_le_of_norm_le hs.1 (Eventually.of_forall fun r hr ↦ by
            rw [← map_sub]
            exact (norm_heisenbergHeatSemigroupZeroAtInfty_le n hn (s - r) _).trans
              ((hmem_r r hr).trans_eq (by ring))) hint_r
      _ = (2 * p₁ * M ^ (p₁ - 1) * R) * ((s - t₀) ^ (2 - γ) / ((1 - γ) * (2 - γ))) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ (1 - γ)) t₀,
            sub_self, integral_rpow (Or.inl (by linarith : -1 < 1 - γ)),
            Real.zero_rpow (by linarith : 1 - γ + 1 ≠ 0), sub_zero,
            show 1 - γ + 1 = 2 - γ by ring]; field_simp [h1γ.ne', h2γ.ne']
      _ ≤ (2 * p₁ * M ^ (p₁ - 1) * R) * (δ / ((1 - γ) * (2 - γ))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow_le (mul_pos h1γ h2γ).le)
            (by positivity)
      _ = 2 * p₁ * (δ / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) * R := by ring
  have hloc_int : ‖∫ r in (0 : ℝ)..s,
      (heisenbergHeatSemigroupZeroAtInfty n hn (s - r) (F₂ u r) -
        heisenbergHeatSemigroupZeroAtInfty n hn (s - r) (F₂ v r))‖ ≤
      2 * p₂ * δ * M ^ (p₂ - 1) * R := by
    rw [hsplit_int (hint_loc_u.sub hint_loc_v) fun r hr ↦ by dsimp [F₂]; rw [heq0 hr, sub_self]]
    have hdom_r : ∀ r ∈ Ioc t₀ s,
        ‖heisenbergHeatSemigroupZeroAtInfty n hn (s - r) (F₂ u r) -
          heisenbergHeatSemigroupZeroAtInfty n hn (s - r) (F₂ v r)‖ ≤
          2 * p₂ * M ^ (p₂ - 1) * R := fun r hr ↦ by
      rw [← map_sub]; refine (norm_heisenbergHeatSemigroupZeroAtInfty_le n hn (s - r) _).trans ?_
      dsimp [F₂]
      calc _ ≤ p₂ * ‖u r - v r‖ * (‖u r‖ ^ (p₂ - 1) + ‖v r‖ ^ (p₂ - 1)) :=
            hg.norm_compZeroAtInfty_sub_le hp₂ (signedPower_zero p₂) (u r) (v r)
        _ ≤ p₂ * R * (M ^ (p₂ - 1) + M ^ (p₂ - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hR_bdd r ⟨hr.1.le, hr.2.trans hs.2⟩)
              (zero_le_one.trans hp₂.le))
              (add_le_add (Real.rpow_le_rpow (norm_nonneg _)
                (hub r ⟨ht₀.trans hr.1.le, hr.2.trans hs.2⟩) hp2_1)
                (Real.rpow_le_rpow (norm_nonneg _)
                  (hvb r ⟨ht₀.trans hr.1.le, hr.2.trans hs.2⟩) hp2_1))
              (by positivity) (mul_nonneg (zero_le_one.trans hp₂.le) hR)
        _ = 2 * p₂ * M ^ (p₂ - 1) * R := by ring
    calc _ ≤ ∫ _ in t₀..s, (2 * p₂ * M ^ (p₂ - 1) * R : ℝ) :=
          intervalIntegral.norm_integral_le_of_norm_le hs.1 (Eventually.of_forall hdom_r)
            intervalIntegrable_const
      _ = (s - t₀) * (2 * p₂ * M ^ (p₂ - 1) * R) := by simp; ring
      _ ≤ δ * (2 * p₂ * M ^ (p₂ - 1) * R) :=
          mul_le_mul_of_nonneg_right (by linarith [hs.2, ht₁_sub]) (by positivity)
      _ = 2 * p₂ * δ * M ^ (p₂ - 1) * R := by ring
  linarith [norm_add_le
    (∫ r in (0 : ℝ)..s, (heisenbergHeatSemigroupZeroAtInfty n hn (s - r) (F₁ u r) -
      heisenbergHeatSemigroupZeroAtInfty n hn (s - r) (F₁ v r)))
    (∫ r in (0 : ℝ)..s, (heisenbergHeatSemigroupZeroAtInfty n hn (s - r) (F₂ u r) -
      heisenbergHeatSemigroupZeroAtInfty n hn (s - r) (F₂ v r)))]

/-- Nonnegativity propagation for mild solutions on $[0, T]$ with $u_0 \ge 0$ and $\gamma < 1$. -/
theorem nonneg_of_isMildSolutionOn {n : ℕ} (hn : 1 ≤ n)
    {p₁ p₂ γ T : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hγ : γ < 1) (hT : 0 < T)
    {u₀ : C₀(HeisenbergGroupN n, ℝ)} (hu₀ : ∀ η : HeisenbergGroupN n, 0 ≤ u₀ η)
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu : IsMildSolutionOn hn hp₁ hp₂ γ u₀ T u) :
    ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n, 0 ≤ u t η := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ; have h2γ : 0 < 2 - γ := by linarith
  obtain ⟨Mu₀, hMu₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.1
  let M : ℝ := max Mu₀ 0 + 1
  have hub : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M := fun t ht ↦ by
    dsimp [M]; linarith [hMu₀ t ht, le_max_left Mu₀ (0 : ℝ)]
  let M' : ℝ := 2 * M + 1; have hM' : 0 < M' := by dsimp [M']; positivity
  let L : ℝ := 2 * p₁ * (1 / ((1 - γ) * (2 - γ))) * M' ^ (p₁ - 1) +
    2 * p₂ * M' ^ (p₂ - 1) + 1
  have hL : 0 < L := by
    have := zero_lt_one.trans hp₁; have := zero_lt_one.trans hp₂; dsimp [L]; positivity
  let δ : ℝ := min 1 (1 / (2 * (3 * M + 1) * L))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδL : δ * L ≤ 1 / (2 * (3 * M + 1)) :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le).trans_eq
      (by field_simp [hL.ne', (by positivity : (0 : ℝ) < 3 * M + 1).ne'])
  have h3M : (2 : ℝ) ≤ 2 * (3 * M + 1) := by dsimp [M]; linarith [le_max_right Mu₀ (0 : ℝ)]
  have hδL_half : δ * L ≤ 1 / 2 :=
    hδL.trans (div_le_div_of_nonneg_left zero_le_one zero_lt_two h3M)
  have hstep : ∀ t₀ : ℝ, 0 ≤ t₀ → t₀ ≤ T → (∀ s ∈ Icc 0 t₀, ∀ η, 0 ≤ u s η) →
      ∀ s ∈ Icc 0 (min (t₀ + δ) T), ∀ η, 0 ≤ u s η := by
    intro t₀ ht₀ ht₀T hnn₀
    let t₁ : ℝ := min (t₀ + δ) T
    have ht₀₁ : t₀ ≤ t₁ := le_min (by linarith) ht₀T
    have ht₁T : t₁ ≤ T := min_le_right _ _
    have ht₁_sub : t₁ - t₀ ≤ δ := by linarith [min_le_left (t₀ + δ) T]
    let E := C(Icc 0 t₁, C₀(HeisenbergGroupN n, ℝ))
    let extFun : E → ℝ → C₀(HeisenbergGroupN n, ℝ) := fun v s ↦
      v ⟨min (max s 0) t₁, le_min (le_max_right _ _) (ht₀.trans ht₀₁), min_le_right _ _⟩
    have hext_apply : ∀ (v : E) (r : Icc 0 t₁), extFun v r.1 = v r := fun v r ↦ by
      dsimp [extFun]; congr 1; ext; simp [max_eq_left r.2.1, min_eq_left r.2.2]
    have hext_cont : ∀ v : E, ContinuousOn (extFun v) (Icc 0 t₁) := fun v ↦
      (map_continuous v).continuousOn.comp
        (Continuous.subtype_mk ((continuous_id.max continuous_const).min continuous_const)
          fun _ ↦ ⟨le_min (le_max_right _ _) (ht₀.trans ht₀₁), min_le_right _ _⟩).continuousOn
        fun _ _ ↦ mem_univ _
    let S : Set E := {v : E | (∀ r : Icc 0 t₁, r.1 ≤ t₀ → v r = u r.1) ∧
      (∀ r : Icc 0 t₁, ‖v r‖ ≤ M') ∧ (∀ (r : Icc 0 t₁) (η : HeisenbergGroupN n), 0 ≤ v r η)}
    have hS_closed : IsClosed S := by
      have hev : ∀ r : Icc 0 t₁, Continuous (fun v : E ↦ v r) := fun r ↦
        LipschitzWith.continuous (K := 1) fun v₁ v₂ ↦ by
          simpa [edist_dist] using ENNReal.ofReal_le_ofReal (ContinuousMap.dist_apply_le_dist r)
      have hev_pt : ∀ (r : Icc 0 t₁) (η : HeisenbergGroupN n), Continuous (fun v : E ↦ v r η) :=
        fun r η ↦ (zeroAtInftyEvalCLM n η).continuous.comp (hev r)
      refine ((show {v : E | ∀ r : Icc 0 t₁, r.1 ≤ t₀ → v r = u r.1} =
          ⋂ (r : Icc 0 t₁) (_ : r.1 ≤ t₀), {v : E | v r = u r.1} by ext; simp) ▸
          isClosed_iInter fun r ↦ isClosed_iInter fun _ ↦
            isClosed_eq (hev r) continuous_const).inter
        (((show {v : E | ∀ r : Icc 0 t₁, ‖v r‖ ≤ M'} =
            ⋂ r : Icc 0 t₁, {v : E | ‖v r‖ ≤ M'} by ext; simp) ▸
          isClosed_iInter fun r ↦ isClosed_le (hev r).norm continuous_const).inter
        ((show {v : E | ∀ (r : Icc 0 t₁) (η : HeisenbergGroupN n), 0 ≤ v r η} =
          ⋂ (r : Icc 0 t₁) (η : HeisenbergGroupN n), {v : E | 0 ≤ v r η} by ext; simp) ▸
          isClosed_iInter fun r ↦ isClosed_iInter fun η ↦
            isClosed_le continuous_const (hev_pt r η)))
    let v₀ : E := ⟨fun r ↦ u (min r.1 t₀), continuousOn_iff_continuous_domRestrict.mp
      (hu.1.comp (continuous_id.min continuous_const).continuousOn
        fun s (hs : s ∈ Icc 0 t₁) ↦ ⟨le_min hs.1 ht₀, (min_le_right _ _).trans ht₀T⟩)⟩
    have hv₀_mem : v₀ ∈ S := ⟨fun r hr ↦ by change u (min r.1 t₀) = u r.1; rw [min_eq_left hr],
      fun r ↦ (hub (min r.1 t₀) ⟨le_min r.2.1 ht₀, (min_le_right _ _).trans ht₀T⟩).trans
        (by dsimp [M']; linarith),
      fun r η ↦ hnn₀ (min r.1 t₀) ⟨le_min r.2.1 ht₀, min_le_right _ _⟩ η⟩
    let Φ : E → E := fun v ↦ ⟨fun r ↦ powerDuhamelOperator hn hp₁ hp₂ γ u₀ (extFun v) r.1,
      continuousOn_iff_continuous_domRestrict.mp
        ((continuousOn_duhamelOperator hn (isPowerLipschitz_signedPower hp₁) hp₁
          (signedPower_zero p₁) (isPowerLipschitz_signedPower hp₂) hp₂
          (signedPower_zero p₂) hγ u₀ (hext_cont v)).congr fun s _ ↦
          powerDuhamelOperator_def hn hp₁ hp₂ γ u₀ (extFun v) s)⟩
    have hΦ_apply : ∀ (v : E) (r : Icc 0 t₁),
        Φ v r = powerDuhamelOperator hn hp₁ hp₂ γ u₀ (extFun v) r.1 := fun _ _ ↦ rfl
    have hc_le_L : 2 * p₁ * (δ / ((1 - γ) * (2 - γ))) * M' ^ (p₁ - 1) +
        2 * p₂ * δ * M' ^ (p₂ - 1) ≤ δ * L := by
      dsimp [L]; ring_nf; linarith [mul_nonneg hδ.le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hdiff_le : ∀ v₁ ∈ S, ∀ v₂ ∈ S, ∀ r : Icc 0 t₁,
        ‖Φ v₁ r - Φ v₂ r‖ ≤ (δ * L) * dist v₁ v₂ := fun v₁ hv₁ v₂ hv₂ r ↦ by
      rw [hΦ_apply, hΦ_apply]
      rcases le_total r.1 t₀ with hr | hr
      · have heq_r : powerDuhamelOperator hn hp₁ hp₂ γ u₀ (extFun v₁) r.1 =
            powerDuhamelOperator hn hp₁ hp₂ γ u₀ (extFun v₂) r.1 := by
          refine powerDuhamel_eq_of_eqOn hn hp₁ hp₂ r.2.1 u₀ fun s hs ↦ ?_
          have hm : s ∈ Icc 0 t₁ := ⟨hs.1, hs.2.trans r.2.2⟩
          rw [hext_apply v₁ ⟨s, hm⟩, hext_apply v₂ ⟨s, hm⟩,
            hv₁.1 ⟨s, hm⟩ (hs.2.trans hr), hv₂.1 ⟨s, hm⟩ (hs.2.trans hr)]
        rw [heq_r, sub_self, norm_zero]; exact mul_nonneg (mul_nonneg hδ.le hL.le) dist_nonneg
      · exact (duhamel_sub_eq_on_prefix hn hp₁ hp₂ hγ ht₀ ht₀₁ u₀ (hext_cont v₁) (hext_cont v₂)
          (fun s hs ↦ by
            have hm : s ∈ Icc 0 t₁ := ⟨hs.1, hs.2.trans ht₀₁⟩
            rw [hext_apply v₁ ⟨s, hm⟩, hext_apply v₂ ⟨s, hm⟩,
              hv₁.1 ⟨s, hm⟩ hs.2, hv₂.1 ⟨s, hm⟩ hs.2])
          hM'.le hδ hδ1 ht₁_sub
          (fun s hs ↦ by rw [hext_apply v₁ ⟨s, hs⟩]; exact hv₁.2.1 ⟨s, hs⟩)
          (fun s hs ↦ by rw [hext_apply v₂ ⟨s, hs⟩]; exact hv₂.2.1 ⟨s, hs⟩)
          dist_nonneg (fun s hs ↦ by
            have hm : s ∈ Icc 0 t₁ := ⟨ht₀.trans hs.1, hs.2⟩
            rw [hext_apply v₁ ⟨s, hm⟩, hext_apply v₂ ⟨s, hm⟩, ← dist_eq_norm]
            exact ContinuousMap.dist_apply_le_dist (⟨s, hm⟩ : Icc 0 t₁))
          ⟨hr, r.2.2⟩).trans (mul_le_mul_of_nonneg_right hc_le_L dist_nonneg)
    have hmaps : MapsTo Φ S S := fun v hv ↦ by
      refine ⟨fun r hr ↦ ?_, fun r ↦ ?_, fun r η ↦ ?_⟩
      · rw [hΦ_apply, hu.2 r.1 ⟨r.2.1, hr.trans ht₀T⟩, ← powerDuhamelOperator_def]
        exact powerDuhamel_eq_of_eqOn hn hp₁ hp₂ r.2.1 u₀ fun s hs ↦ by
          have hm : s ∈ Icc 0 t₁ := ⟨hs.1, hs.2.trans r.2.2⟩
          rw [hext_apply v ⟨s, hm⟩, hv.1 ⟨s, hm⟩ (hs.2.trans hr)]
      · rcases le_total r.1 t₀ with hr | hr
        · have heq : Φ v r = u r.1 := by
            rw [hΦ_apply, hu.2 r.1 ⟨r.2.1, hr.trans ht₀T⟩, ← powerDuhamelOperator_def]
            exact powerDuhamel_eq_of_eqOn hn hp₁ hp₂ r.2.1 u₀ fun s hs ↦ by
              have hm : s ∈ Icc 0 t₁ := ⟨hs.1, hs.2.trans r.2.2⟩
              rw [hext_apply v ⟨s, hm⟩, hv.1 ⟨s, hm⟩ (hs.2.trans hr)]
          rw [heq]; exact (hub r.1 ⟨r.2.1, r.2.2.trans ht₁T⟩).trans (by dsimp [M']; linarith)
        · have hrT : r.1 ∈ Icc 0 T := ⟨r.2.1, r.2.2.trans ht₁T⟩
          have hsub := duhamel_sub_eq_on_prefix hn hp₁ hp₂ hγ ht₀ ht₀₁ u₀
            (hext_cont v) (hu.1.mono (Icc_subset_Icc_right ht₁T))
            (fun s hs ↦ by
              have hm : s ∈ Icc 0 t₁ := ⟨hs.1, hs.2.trans ht₀₁⟩
              rw [hext_apply v ⟨s, hm⟩, hv.1 ⟨s, hm⟩ hs.2])
            hM'.le hδ hδ1 ht₁_sub
            (fun s hs ↦ by rw [hext_apply v ⟨s, hs⟩]; exact hv.2.1 ⟨s, hs⟩)
            (fun s hs ↦ (hub s ⟨hs.1, hs.2.trans ht₁T⟩).trans (by dsimp [M']; linarith))
            (by positivity : (0 : ℝ) ≤ 3 * M + 1)
            (fun s hs ↦ by
              have hm : s ∈ Icc 0 t₁ := ⟨ht₀.trans hs.1, hs.2⟩
              rw [hext_apply v ⟨s, hm⟩]
              have htri := norm_sub_le (v ⟨s, hm⟩) (u s)
              have hvq := hv.2.1 ⟨s, hm⟩; have huq := hub s ⟨hm.1, hm.2.trans ht₁T⟩
              dsimp [M'] at hvq; linarith) ⟨hr, r.2.2⟩
          have hc_le : (2 * p₁ * (δ / ((1 - γ) * (2 - γ))) * M' ^ (p₁ - 1) +
              2 * p₂ * δ * M' ^ (p₂ - 1)) * (3 * M + 1) ≤ 1 / 2 :=
            (mul_le_mul_of_nonneg_right hc_le_L (by positivity)).trans
              ((mul_le_mul_of_nonneg_right hδL (by positivity)).trans_eq
                (by field_simp [(by positivity : (0 : ℝ) < 3 * M + 1).ne']))
          have htri : ‖powerDuhamelOperator hn hp₁ hp₂ γ u₀ (extFun v) r.1‖ ≤
              ‖u r.1‖ + ‖powerDuhamelOperator hn hp₁ hp₂ γ u₀ (extFun v) r.1 - u r.1‖ := by
            simpa using norm_add_le (u r.1)
              (powerDuhamelOperator hn hp₁ hp₂ γ u₀ (extFun v) r.1 - u r.1)
          have heq_u : powerDuhamelOperator hn hp₁ hp₂ γ u₀ u r.1 = u r.1 := by
            rw [powerDuhamelOperator_def, ← hu.2 r.1 hrT]
          rw [← heq_u] at htri
          have hur : ‖powerDuhamelOperator hn hp₁ hp₂ γ u₀ u r.1‖ ≤ M := by
            rw [heq_u]; exact hub r.1 hrT
          rw [hΦ_apply]; dsimp [M']; linarith [hsub.trans hc_le, htri, hur]
      · rw [hΦ_apply, powerDuhamelOperator_def]
        exact duhamelOperator_nonneg hn (isPowerLipschitz_signedPower hp₁) hp₁
          (signedPower_zero p₁) (isPowerLipschitz_signedPower hp₂) hp₂
          (signedPower_zero p₂) hγ r.2.1 r.2.2 hu₀ (hext_cont v)
          (fun s hs η' ↦ by rw [hext_apply v ⟨s, hs⟩]; exact hv.2.2 ⟨s, hs⟩ η')
          (fun x hx ↦ (signedPower_zero p₁) ▸ (monotone_signedPower hp₁).imp hx)
          (fun x hx ↦ (signedPower_zero p₂) ▸ (monotone_signedPower hp₂).imp hx) η
    have hcontract : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict Φ) := by
      refine ⟨by norm_num, fun v₁ v₂ ↦ ?_⟩
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      change dist (Φ v₁.1) (Φ v₂.1) ≤ (1 / 2 : ℝ) * dist v₁.1 v₂.1
      rw [ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
      intro r; rw [dist_eq_norm]
      exact (hdiff_le v₁.1 v₁.2 v₂.1 v₂.2 r).trans
        (mul_le_mul_of_nonneg_right hδL_half dist_nonneg)
    obtain ⟨w, hw_mem, hw_fix, -⟩ :=
      hcontract.exists_fixedPoint' hS_closed.isComplete hmaps hv₀_mem (edist_ne_top _ _)
    have hw_mild : IsMildSolutionOn hn hp₁ hp₂ γ u₀ t₁ (extFun w) := ⟨hext_cont w, fun s hs ↦ by
      have hfix_s : Φ w ⟨s, hs⟩ = w ⟨s, hs⟩ := congrFun (congrArg DFunLike.coe hw_fix) ⟨s, hs⟩
      rw [hext_apply w ⟨s, hs⟩, ← hfix_s, hΦ_apply, powerDuhamelOperator_def]⟩
    have heq_u_w : EqOn u (extFun w) (Icc 0 t₁) :=
      eq_on_of_isGeneralMildSolutionOn hn (isPowerLipschitz_signedPower hp₁) hp₁
        (signedPower_zero p₁) (isPowerLipschitz_signedPower hp₂) hp₂
        (signedPower_zero p₂) hγ (lt_min (by linarith [hδ]) hT) u₀
        ⟨hu.1.mono (Icc_subset_Icc_right ht₁T), fun s hs ↦ hu.2 s ⟨hs.1, hs.2.trans ht₁T⟩⟩ hw_mild
    intro s hs η; rw [heq_u_w hs, hext_apply w ⟨s, hs⟩]; exact hw_mem.2.2 ⟨s, hs⟩ η
  have hind : ∀ k : ℕ, ∀ s ∈ Icc 0 (min ((k : ℝ) * δ) T),
      ∀ η : HeisenbergGroupN n, 0 ≤ u s η := by
    intro k; induction k with
    | zero =>
      intro s hs η; have hs0 : s = 0 := by simp at hs; linarith [hs.1, hs.2]
      subst hs0; have h0 := hu.2 0 ⟨le_rfl, hT.le⟩
      simp only [duhamelOperator_def, intervalIntegral.integral_same, add_zero,
        heisenbergHeatSemigroupZeroAtInfty_zero] at h0; rw [h0]; exact hu₀ η
    | succ k ih =>
      have hmin_eq : min (min ((k : ℝ) * δ) T + δ) T = min (((k + 1 : ℕ) : ℝ) * δ) T := by
        push_cast; rw [← min_add_add_right, min_assoc, min_eq_right (by linarith : T ≤ T + δ)]
        congr 1; ring
      rw [← hmin_eq]; exact hstep (min ((k : ℝ) * δ) T)
        (le_min (mul_nonneg (Nat.cast_nonneg k) hδ.le) hT.le) (min_le_right _ _) ih
  obtain ⟨k, hk⟩ := exists_nat_gt (T / δ)
  intro t ht η; exact hind k t (by rwa [min_eq_right ((div_lt_iff₀ hδ).mp hk).le]) η

private theorem integrable_spaceTime_of_continuous_support {n : ℕ} {T R : ℝ} (hT : 0 < T)
    {F : ℝ → HeisenbergGroupN n → ℝ}
    (hF_cont : Continuous (fun p : ℝ × HeisenbergGroupN n ↦ F p.1 p.2))
    (hF_supp : ∀ t ∈ Icc 0 T, ∀ η ∉ closedBall (1 : HeisenbergGroupN n) R, F t η = 0) :
    (∀ t ∈ Icc 0 T, Integrable (fun η ↦ F t η)) ∧
      IntervalIntegrable (fun t ↦ ∫ η, F t η) volume 0 T := by
  let B : Set (HeisenbergGroupN n) := closedBall 1 R
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hB_fin : volume B < ⊤ := volume_closedBall_lt_top (1 : HeisenbergGroupN n) R
  obtain ⟨MF₀, hMF₀⟩ := ((isCompact_Icc.prod (isCompact_closedBall_one (n := n) R) :
    IsCompact (Icc 0 T ×ˢ B))).exists_bound_of_continuousOn hF_cont.continuousOn
  let MF : ℝ := max MF₀ 0
  have hdom : ∀ t ∈ Icc 0 T, ∀ η, ‖F t η‖ ≤ B.indicator (fun _ ↦ MF) η := fun t ht η ↦ by
    by_cases hη : η ∈ B
    · rw [Set.indicator_of_mem hη]; exact (hMF₀ (t, η) ⟨ht, hη⟩).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hη, hF_supp t ht η hη, norm_zero]
  have hint_t : ∀ t ∈ Icc 0 T, Integrable (fun η ↦ F t η) := fun t ht ↦
    ((integrableOn_const (hs := hB_fin.ne)).integrable_indicator hB_meas).mono'
      (hF_cont.comp ((continuous_const (y := t)).prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall (hdom t ht))
  refine ⟨hint_t, ContinuousOn.intervalIntegrable ?_⟩; rw [uIcc_of_le hT.le]
  exact continuousOn_of_dominated (bound := B.indicator fun _ ↦ MF)
    (fun t ht ↦ (hint_t t ht).aestronglyMeasurable)
    (fun t ht ↦ Eventually.of_forall (hdom t ht))
    ((integrableOn_const (hs := hB_fin.ne)).integrable_indicator hB_meas)
    (Eventually.of_forall fun η ↦
      (hF_cont.comp (continuous_id.prodMk (continuous_const (y := η)))).continuousOn)

private noncomputable def clamp0T (T t : ℝ) : ℝ := max 0 (min t T)

private theorem clamp0T_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clamp0T T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

private theorem clamp0T_eq_of_mem {T t : ℝ} (ht : t ∈ Icc 0 T) : clamp0T T t = t := by
  simp [clamp0T, min_eq_left ht.2, max_eq_right ht.1]

private theorem continuous_eval_clamped {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu : ContinuousOn u (Icc 0 T)) :
    Continuous (fun p : ℝ × HeisenbergGroupN n ↦ u (clamp0T T p.1) p.2) := by
  have hu_c : Continuous (fun t : ℝ ↦ u (clamp0T T t)) :=
    hu.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      (clamp0T_mem hT)
  rw [Metric.continuous_iff]; intro p₀ ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuous_iff.mp hu_c p₀.1 (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuous_iff.mp (map_continuous (u (clamp0T T p₀.1)))
    p₀.2 (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hd ↦ ?_⟩; rw [Real.dist_eq]
  have ha0 : |(u (clamp0T T p.1) - u (clamp0T T p₀.1)) p.2| ≤
      ‖u (clamp0T T p.1) - u (clamp0T T p₀.1)‖ := by
    simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm
      (u (clamp0T T p.1) - u (clamp0T T p₀.1)).toBCF p.2
  have ha := ha0.trans_lt (by simpa [dist_eq_norm] using h1 p.1 ((le_max_left _ _).trans_lt
    ((Prod.dist_eq (x := p) (y := p₀) ▸ hd).trans_le (min_le_left _ _))))
  have hb := h2 p.2 ((le_max_right _ _).trans_lt
    ((Prod.dist_eq (x := p) (y := p₀) ▸ hd).trans_le (min_le_right _ _)))
  rw [Real.dist_eq] at hb; simp only [FunLike.coe_sub, Pi.sub_apply] at ha
  linarith [abs_sub_le (u (clamp0T T p.1) p.2) (u (clamp0T T p₀.1) p.2) (u (clamp0T T p₀.1) p₀.2)]

private theorem unitKoranyiBallVol_toReal_pos (n : ℕ) : 0 < (unitKoranyiBallVol n).toReal := by
  have h1 := volume_closedBall_pos (1 : HeisenbergGroupN n) zero_lt_one
  rw [volume_closedBall_eq (1 : HeisenbergGroupN n) zero_le_one, one_pow, ENNReal.ofReal_one,
    mul_one] at h1; exact h1

private theorem volume_real_rescaledBall (n : ℕ) {R : ℝ} (hR : 0 < R) :
    volume.real (closedBall (1 : HeisenbergGroupN n) ((2 : ℝ) ^ ((1 : ℝ) / 4) * R)) =
      (unitKoranyiBallVol n).toReal *
        ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (homDim n) * R ^ (homDim n) := by
  rw [Measure.real_def, volume_closedBall_eq (1 : HeisenbergGroupN n) (by positivity),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_pow,
    ← Real.rpow_natCast, ← Real.rpow_natCast, homDim_def]; push_cast; ring

private theorem continuous_rescaledCutoff_prod {n : ℕ} (T R : ℝ) (ℓ m : ℕ) :
    Continuous (fun p : ℝ × HeisenbergGroupN n ↦ rescaledSpaceTimeCutoff T R ℓ m p.1 p.2) := by
  have h1 : Continuous (fun p : ℝ × HeisenbergGroupN n ↦ (1 - p.1 / T) ^ ℓ) :=
    (continuous_const.sub (continuous_fst.div_const T)).pow ℓ
  have h2 : Continuous (fun p : ℝ × HeisenbergGroupN n ↦ rescaledKoranyiCutoff R m p.2) :=
    (contDiff_rescaledKoranyiCutoff (n := n) R m).continuous.comp
      (homeomorphProd.continuous.comp continuous_snd)
  simp_rw [rescaledSpaceTimeCutoff_apply]; exact h1.mul h2

private theorem continuous_rescaledCutoff_dt_add_subLaplacian {n : ℕ} (T R : ℝ) (ℓ m : ℕ) :
    Continuous (fun p : ℝ × HeisenbergGroupN n ↦
      deriv (fun s ↦ rescaledSpaceTimeCutoff T R ℓ m s p.2) p.1 +
        subLaplacian (rescaledSpaceTimeCutoff T R ℓ m p.1) p.2) := by
  have hφ_c : Continuous (rescaledKoranyiCutoff (n := n) R m) :=
    (contDiff_rescaledKoranyiCutoff (n := n) R m).continuous.comp homeomorphProd.continuous
  have hdt : Continuous (fun p : ℝ × HeisenbergGroupN n ↦
      deriv (fun s ↦ rescaledSpaceTimeCutoff T R ℓ m s p.2) p.1) := by
    rw [show (fun p : ℝ × HeisenbergGroupN n ↦
        deriv (fun s ↦ rescaledSpaceTimeCutoff T R ℓ m s p.2) p.1) =
        fun p ↦ (ℓ : ℝ) * (1 - p.1 / T) ^ (ℓ - 1) * (-T⁻¹) * rescaledKoranyiCutoff R m p.2 by
      ext p; simp_rw [rescaledSpaceTimeCutoff_apply]
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s / T) (-T⁻¹) p.1 := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id p.1).mul_const T⁻¹).const_sub (1 : ℝ)
      have hd := ((h1.pow ℓ).mul_const (rescaledKoranyiCutoff R m p.2)).deriv
      dsimp only [Pi.pow_apply] at hd; exact hd]
    exact (((continuous_const.mul ((continuous_const.sub
      (continuous_fst.div_const T)).pow (ℓ - 1))).mul continuous_const)).mul
      (hφ_c.comp continuous_snd)
  have hφ3 : ContDiff ℝ 3 ((rescaledKoranyiCutoff (n := n) R m) ∘ equivProd.symm) :=
    (contDiff_rescaledKoranyiCutoff (n := n) R m).of_le (by norm_num)
  have hsub_c : Continuous (subLaplacian (rescaledKoranyiCutoff (n := n) R m)) := by
    rw [show subLaplacian (rescaledKoranyiCutoff (n := n) R m) =
        (fun z ↦ ∑ j : Fin n,
          ((leftFieldX j (leftFieldX j (rescaledKoranyiCutoff R m))) (equivProd.symm z) +
           (leftFieldY j (leftFieldY j (rescaledKoranyiCutoff R m))) (equivProd.symm z))) ∘
          homeomorphProd from funext fun η ↦ by
      rw [subLaplacian_def]; simp [homeomorphProd_apply, equivProd_symm_apply]]
    refine Continuous.comp ?_ homeomorphProd.continuous
    generalize (Finset.univ : Finset (Fin n)) = S
    refine Finset.induction_on S continuous_const fun j s hj ih ↦ ?_
    simp_rw [Finset.sum_insert hj]
    have hX2 := contDiff_leftFieldX_cap1 j (contDiff_leftFieldX_cap2 j hφ3)
    have hY2 := contDiff_leftFieldY_cap1 j (contDiff_leftFieldY_cap2 j hφ3)
    exact (hX2.continuous.add hY2.continuous).add ih
  have hsub : Continuous (fun p : ℝ × HeisenbergGroupN n ↦
      subLaplacian (rescaledSpaceTimeCutoff T R ℓ m p.1) p.2) := by
    simp_rw [subLaplacian_rescaledSpaceTimeCutoff]
    exact ((continuous_const.sub (continuous_fst.div_const T)).pow ℓ).mul
      (hsub_c.comp continuous_snd)
  exact hdt.add hsub

private theorem scale_factor_bound {p T R C_sub : ℝ} (ℓ : ℕ)
    (hp : 1 < p) (hT : 0 < T) (hR : 0 < R) (hC_sub : 0 ≤ C_sub) :
    T * ((ℓ : ℝ) * T⁻¹ + C_sub * R ^ (-2 : ℝ)) ^ (p / (p - 1)) ≤
      (2 : ℝ) ^ (p / (p - 1)) * ((ℓ : ℝ) ^ (p / (p - 1)) + C_sub ^ (p / (p - 1))) *
        (T ^ (1 - p / (p - 1)) + T * R ^ (-2 * p / (p - 1))) := by
  let q : ℝ := p / (p - 1); have hq : 0 < q := div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)
  have h2pow : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ q ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) :=
    fun a b ha hb ↦ by
      calc (a + b) ^ q ≤ (2 * max a b) ^ q :=
            Real.rpow_le_rpow (add_nonneg ha hb)
              (by linarith [le_max_left a b, le_max_right a b]) hq.le
        _ = (2 : ℝ) ^ q * (max a b) ^ q := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
        _ ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := mul_le_mul_of_nonneg_left (by
            rcases le_total a b with hab | hba
            · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha q]
            · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb q])
            (Real.rpow_nonneg zero_le_two _)
  have hAc_q : ((ℓ : ℝ) * T⁻¹ + C_sub * R ^ (-2 : ℝ)) ^ q ≤
      (2 : ℝ) ^ q * ((ℓ : ℝ) ^ q * T ^ (-q) + C_sub ^ q * R ^ (-2 * p / (p - 1))) :=
    (h2pow _ _ (by positivity) (by positivity)).trans_eq (by
      rw [Real.mul_rpow (Nat.cast_nonneg ℓ) (inv_nonneg.mpr hT.le), Real.inv_rpow hT.le,
        Real.rpow_neg hT.le, Real.mul_rpow hC_sub (Real.rpow_nonneg hR.le _),
        ← Real.rpow_mul hR.le, show (-2 : ℝ) * q = -2 * p / (p - 1) by dsimp [q]; ring])
  have hT1 : T * T ^ (-q) = T ^ (1 - p / (p - 1)) := by
    calc T * T ^ (-q) = T ^ (1 : ℝ) * T ^ (-q) := by rw [Real.rpow_one]
      _ = T ^ ((1 : ℝ) + -q) := (Real.rpow_add hT _ _).symm
      _ = T ^ (1 - p / (p - 1)) := by rw [sub_eq_add_neg (1 : ℝ)]
  have ha_le : (ℓ : ℝ) ^ q * T ^ (1 - p / (p - 1)) + C_sub ^ q * (T * R ^ (-2 * p / (p - 1))) ≤
      ((ℓ : ℝ) ^ q + C_sub ^ q) * (T ^ (1 - p / (p - 1)) + T * R ^ (-2 * p / (p - 1))) := by
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg ℓ) q, Real.rpow_nonneg hC_sub q,
      Real.rpow_nonneg hT.le (1 - p / (p - 1)),
      mul_nonneg hT.le (Real.rpow_nonneg hR.le (-2 * p / (p - 1)))]
  calc T * ((ℓ : ℝ) * T⁻¹ + C_sub * R ^ (-2 : ℝ)) ^ q
      ≤ T * ((2 : ℝ) ^ q * ((ℓ : ℝ) ^ q * T ^ (-q) + C_sub ^ q * R ^ (-2 * p / (p - 1)))) :=
        mul_le_mul_of_nonneg_left hAc_q hT.le
    _ = (2 : ℝ) ^ q *
          ((ℓ : ℝ) ^ q * (T * T ^ (-q)) + C_sub ^ q * (T * R ^ (-2 * p / (p - 1)))) := by ring
    _ ≤ (2 : ℝ) ^ q * (((ℓ : ℝ) ^ q + C_sub ^ q) *
          (T ^ (1 - p / (p - 1)) + T * R ^ (-2 * p / (p - 1)))) :=
        mul_le_mul_of_nonneg_left (by simp only [hT1]; exact ha_le)
          (Real.rpow_nonneg zero_le_two _)
    _ = (2 : ℝ) ^ q * ((ℓ : ℝ) ^ q + C_sub ^ q) *
          (T ^ (1 - p / (p - 1)) + T * R ^ (-2 * p / (p - 1))) := by ring

private theorem rescaledCutoff_young_absorb {n : ℕ} {p c α T R C_sub : ℝ} {ℓ m : ℕ}
    (hp : 1 < p) (hc : 0 < c) (hα : 0 < α) (hT : 0 < T) (hR : 0 < R) (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m)
    (hαp : α ≤ ((ℓ - 1 : ℕ) : ℝ) * p) (hmp : 2 * p ≤ (m : ℝ) * (p - 1))
    (hC_sub_nn : 0 ≤ C_sub)
    (hC_sub : ∀ {T' R' p' : ℝ} (ℓ' : ℕ), 0 < T' → 0 < R' → 1 < p' →
      2 * p' ≤ (m : ℝ) * (p' - 1) → ∀ t ∈ Icc 0 T', ∀ η : HeisenbergGroupN n,
        |subLaplacian (rescaledSpaceTimeCutoff T' R' ℓ' m t) η| ≤
          C_sub * R' ^ (-2 : ℝ) * (rescaledSpaceTimeCutoff T' R' ℓ' m t η) ^ (1 / p'))
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_nn : ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n, 0 ≤ u t η) :
    -(∫ t in (0 : ℝ)..T, ∫ η, u t η *
      (deriv (fun s ↦ rescaledSpaceTimeCutoff T R ℓ m s η) t +
        subLaplacian (rescaledSpaceTimeCutoff T R ℓ m t) η)) ≤
      c * (∫ t in (0 : ℝ)..T, ∫ η,
          (u t η) ^ p * ((1 - t / T) ^ α * rescaledKoranyiCutoff R m η)) +
        youngConst p c * (2 : ℝ) ^ (p / (p - 1)) *
          ((ℓ : ℝ) ^ (p / (p - 1)) + C_sub ^ (p / (p - 1))) *
          ((unitKoranyiBallVol n).toReal * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (homDim n)) *
          R ^ (homDim n) * (T ^ (1 - p / (p - 1)) + T * R ^ (-2 * p / (p - 1))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let R₀ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4) * R; let B : Set (HeisenbergGroupN n) := closedBall 1 R₀
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hB_fin : volume B < ⊤ := volume_closedBall_lt_top (1 : HeisenbergGroupN n) R₀
  have hφ_supp : ∀ η ∉ B, rescaledKoranyiCutoff R m η = 0 := fun η hη ↦
    rescaledKoranyiCutoff_eq_zero hR (by omega) (le_of_lt (by
      simpa [B, R₀, mem_closedBall, dist_eq, inv_one, one_mul, not_le] using hη))
  let A_c : ℝ := (ℓ : ℝ) * T⁻¹ + C_sub * R ^ (-2 : ℝ)
  have hAc_nn : 0 ≤ A_c := by dsimp [A_c]; positivity
  let W_c : ℝ := youngConst p c * A_c ^ (p / (p - 1))
  have hWc_nn : 0 ≤ W_c := mul_nonneg (youngConst_pos hp hc).le (Real.rpow_nonneg hAc_nn _)
  have hu_ec := continuous_eval_clamped hT.le hu_cont
  let Ψ_abs : ℝ → HeisenbergGroupN n → ℝ := fun t η ↦
    (1 - clamp0T T t / T) ^ α * rescaledKoranyiCutoff R m η
  have hΨ_cont : Continuous (fun q : ℝ × HeisenbergGroupN n ↦ Ψ_abs q.1 q.2) :=
    ((continuous_const.sub
      ((continuous_const.max (continuous_fst.min continuous_const)).div_const T)).rpow_const
      fun _ ↦ Or.inr hα.le).mul
      ((contDiff_rescaledKoranyiCutoff (n := n) R m).continuous.comp
        (homeomorphProd.continuous.comp continuous_snd))
  let P : ℝ → HeisenbergGroupN n → ℝ := fun t η ↦ (u (clamp0T T t) η) ^ p * Ψ_abs t η
  have hP_int := integrable_spaceTime_of_continuous_support (n := n) hT (F := P)
    ((hu_ec.rpow_const fun _ ↦ Or.inr hp0.le).mul hΨ_cont)
    (fun t _ η hη ↦ by dsimp only [P, Ψ_abs]; rw [hφ_supp η hη, mul_zero, mul_zero])
  let D : ℝ → HeisenbergGroupN n → ℝ := fun t η ↦
    deriv (fun s ↦ rescaledSpaceTimeCutoff T R ℓ m s η) t +
      subLaplacian (rescaledSpaceTimeCutoff T R ℓ m t) η
  have hD_supp : ∀ t ∈ Icc 0 T, ∀ η ∉ B, D t η = 0 := fun t ht η hη ↦ by
    have hdt0 : deriv (fun s ↦ rescaledSpaceTimeCutoff T R ℓ m s η) t = 0 := by
      simp_rw [rescaledSpaceTimeCutoff_apply]
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s / T) (-T⁻¹) t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id t).mul_const T⁻¹).const_sub (1 : ℝ)
      have hd := ((h1.pow ℓ).mul_const (rescaledKoranyiCutoff R m η)).deriv
      dsimp only [Pi.pow_apply] at hd; exact hd.trans (by rw [hφ_supp η hη, mul_zero])
    have hsub0 : subLaplacian (rescaledSpaceTimeCutoff T R ℓ m t) η = 0 := by
      have hbd := hC_sub ℓ hT hR hp hmp t ht η
      have hψ0 : rescaledSpaceTimeCutoff T R ℓ m t η = 0 := by
        simp [rescaledSpaceTimeCutoff_apply, hφ_supp η hη]
      rw [hψ0, Real.zero_rpow (one_div_pos.mpr hp0).ne', mul_zero] at hbd
      exact abs_nonpos_iff.mp hbd
    dsimp [D]; rw [hdt0, hsub0, add_zero]
  let UD : ℝ → HeisenbergGroupN n → ℝ := fun t η ↦ u (clamp0T T t) η * D t η
  have hD_st := integrable_spaceTime_of_continuous_support (n := n) hT (F := UD)
    (hu_ec.mul (continuous_rescaledCutoff_dt_add_subLaplacian T R ℓ m))
    (fun t ht η hη ↦ by dsimp only [UD]; rw [hD_supp t ht η hη, mul_zero])
  have hD_int : IntervalIntegrable (fun t ↦ ∫ η, u t η * D t η) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le] at hD_st ⊢
    exact hD_st.2.congr_fun
      (fun t ht ↦ by dsimp only [UD]; rw [clamp0T_eq_of_mem ⟨ht.1.le, ht.2⟩]) measurableSet_Ioc
  have hP_eq : (∫ t in (0 : ℝ)..T, ∫ η,
      (u t η) ^ p * ((1 - t / T) ^ α * rescaledKoranyiCutoff R m η)) =
      ∫ t in (0 : ℝ)..T, ∫ η, P t η :=
    intervalIntegral.integral_congr fun t ht ↦ integral_congr_ae (Eventually.of_forall fun η ↦ by
      dsimp only [P, Ψ_abs]; rw [clamp0T_eq_of_mem (uIcc_of_le hT.le ▸ ht)])
  have hW_int : IntervalIntegrable (fun _ : ℝ ↦ ∫ η, B.indicator (fun _ ↦ W_c) η) volume 0 T :=
    intervalIntegrable_const
  have hW_eval : (∫ _ in (0 : ℝ)..T, ∫ η, B.indicator (fun _ ↦ W_c) η) =
      T * (volume.real B * W_c) := by
    simp [integral_indicator_const _ hB_meas, Measure.real_def, smul_eq_mul]; ring
  have hstep1 : -(∫ t in (0 : ℝ)..T, ∫ η, u t η * D t η) ≤
      c * (∫ t in (0 : ℝ)..T, ∫ η, P t η) +
        (∫ _ in (0 : ℝ)..T, ∫ η, B.indicator (fun _ ↦ W_c) η) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hP_int.2.const_mul _) hW_int]
    refine intervalIntegral.integral_mono_on hT.le hD_int.neg
      ((hP_int.2.const_mul _).add hW_int) fun t ht ↦ ?_
    have hD_t : Integrable (fun η ↦ u t η * D t η) := by
      simpa [UD, clamp0T_eq_of_mem ht] using hD_st.1 t ht
    rw [← integral_neg, ← integral_const_mul, ← integral_add ((hP_int.1 t ht).const_mul _)
      ((integrableOn_const (hs := hB_fin.ne)).integrable_indicator hB_meas)]
    refine integral_mono hD_t.neg (((hP_int.1 t ht).const_mul _).add
      ((integrableOn_const (hs := hB_fin.ne)).integrable_indicator hB_meas)) fun η ↦ ?_
    dsimp only [Pi.neg_apply, P, Ψ_abs]; rw [clamp0T_eq_of_mem ht]
    by_cases hη : η ∈ B
    · rw [Set.indicator_of_mem hη]
      set b : ℝ := 1 - t / T; set φ : ℝ := rescaledKoranyiCutoff R m η
      have hb0 : 0 ≤ b := sub_nonneg.mpr ((div_le_one hT).mpr ht.2)
      have hb1 : b ≤ 1 := sub_le_self 1 (div_nonneg ht.1 hT.le)
      have hφ0 : 0 ≤ φ := rescaledKoranyiCutoff_nonneg R m η
      have hφ1 : φ ≤ 1 := rescaledKoranyiCutoff_le_one R m η
      have hkp : α / p ≤ ((ℓ - 1 : ℕ) : ℝ) := (div_le_iff₀ hp0).mpr hαp
      have hw1 := rpow_cutoff_weight_le hT hp (by omega : 1 ≤ ℓ - 1) hα.le hkp ht φ hφ0 hφ1
      have hdt_bd : |deriv (fun s ↦ rescaledSpaceTimeCutoff T R ℓ m s η) t| ≤
          (ℓ : ℝ) * T⁻¹ * (b ^ α * φ) ^ (1 / p) := by
        simp_rw [rescaledSpaceTimeCutoff_apply]
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s / T) (-T⁻¹) t := by
          simpa [div_eq_mul_inv] using ((hasDerivAt_id t).mul_const T⁻¹).const_sub (1 : ℝ)
        have hd := ((h1.pow ℓ).mul_const (rescaledKoranyiCutoff R m η)).deriv
        dsimp only [Pi.pow_apply] at hd
        rw [hd, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg ℓ),
          abs_of_nonneg (pow_nonneg hb0 _), abs_of_nonneg (inv_nonneg.mpr hT.le),
          abs_of_nonneg hφ0]
        calc (ℓ : ℝ) * b ^ (ℓ - 1) * T⁻¹ * φ = (ℓ : ℝ) * T⁻¹ * (b ^ (ℓ - 1) * φ) := by ring
          _ ≤ (ℓ : ℝ) * T⁻¹ * (b ^ α * φ) ^ (1 / p) :=
              mul_le_mul_of_nonneg_left hw1 (by positivity)
      have hsub_bd : |subLaplacian (rescaledSpaceTimeCutoff T R ℓ m t) η| ≤
          C_sub * R ^ (-2 : ℝ) * (b ^ α * φ) ^ (1 / p) := by
        have h0 := hC_sub 0 hT hR hp hmp t ht η
        rw [subLaplacian_rescaledSpaceTimeCutoff, rescaledSpaceTimeCutoff_apply, pow_zero,
          one_mul, one_mul] at h0
        have hbℓ : b ^ ℓ ≤ (b ^ α) ^ (1 / p) := by
          simpa [b] using rpow_cutoff_weight_le hT hp (by omega : 1 ≤ ℓ) hα.le
            (hkp.trans (by exact_mod_cast Nat.sub_le ℓ 1)) ht 1 zero_le_one le_rfl
        have hpow_le : b ^ ℓ * φ ^ (1 / p) ≤ (b ^ α * φ) ^ (1 / p) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hb0 α) hφ0]
          exact mul_le_mul_of_nonneg_right hbℓ (Real.rpow_nonneg hφ0 _)
        rw [subLaplacian_rescaledSpaceTimeCutoff, abs_mul, abs_of_nonneg (pow_nonneg hb0 ℓ)]
        calc b ^ ℓ * |subLaplacian (rescaledKoranyiCutoff R m) η|
            ≤ b ^ ℓ * (C_sub * R ^ (-2 : ℝ) * φ ^ (1 / p)) :=
              mul_le_mul_of_nonneg_left h0 (pow_nonneg hb0 ℓ)
          _ = C_sub * R ^ (-2 : ℝ) * (b ^ ℓ * φ ^ (1 / p)) := by ring
          _ ≤ C_sub * R ^ (-2 : ℝ) * (b ^ α * φ) ^ (1 / p) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
      let a : ℝ := u t η * (b ^ α * φ) ^ (1 / p)
      have ha0 : 0 ≤ a :=
        mul_nonneg (hu_nn t ht η) (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hb0 _) hφ0) _)
      have hap : a ^ p = (u t η) ^ p * (b ^ α * φ) := by
        dsimp [a]; rw [Real.mul_rpow (hu_nn t ht η)
          (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hb0 _) hφ0) _),
          ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hb0 _) hφ0),
          one_div_mul_cancel hp0.ne', Real.rpow_one]
      have hD_bd : |D t η| ≤ A_c * (b ^ α * φ) ^ (1 / p) :=
        (abs_add_le _ _).trans ((add_le_add hdt_bd hsub_bd).trans_eq (by dsimp [A_c]; ring))
      calc -(u t η * D t η) ≤ |u t η * D t η| := neg_le_abs _
        _ = u t η * |D t η| := by rw [abs_mul, abs_of_nonneg (hu_nn t ht η)]
        _ ≤ u t η * (A_c * (b ^ α * φ) ^ (1 / p)) :=
            mul_le_mul_of_nonneg_left hD_bd (hu_nn t ht η)
        _ = a * A_c := by dsimp [a]; ring
        _ ≤ c * a ^ p + youngConst p c * A_c ^ (p / (p - 1)) :=
            young_rpow_absorb hp ha0 hAc_nn hc
        _ = c * ((u t η) ^ p * (b ^ α * φ)) + W_c := by rw [hap]
    · rw [Set.indicator_of_notMem hη, hD_supp t ht η hη, hφ_supp η hη]; simp
  set K_vol : ℝ := (unitKoranyiBallVol n).toReal * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (homDim n)
  have hK_pos : 0 < K_vol := by
    have := unitKoranyiBallVol_toReal_pos n; dsimp [K_vol]; positivity
  have hsc := mul_le_mul_of_nonneg_left (scale_factor_bound ℓ hp hT hR hC_sub_nn)
    (mul_nonneg hK_pos.le (youngConst_pos hp hc).le)
  have hrhs_eq : K_vol * R ^ (homDim n) * (T * W_c) ≤
      youngConst p c * (2 : ℝ) ^ (p / (p - 1)) *
        ((ℓ : ℝ) ^ (p / (p - 1)) + C_sub ^ (p / (p - 1))) * K_vol *
        R ^ (homDim n) * (T ^ (1 - p / (p - 1)) + T * R ^ (-2 * p / (p - 1))) := by
    dsimp [W_c, A_c] at hsc ⊢
    calc K_vol * R ^ (homDim n) *
          (T * (youngConst p c * ((ℓ : ℝ) * T⁻¹ + C_sub * R ^ (-2 : ℝ)) ^ (p / (p - 1))))
        = R ^ (homDim n) * (K_vol * youngConst p c *
            (T * ((ℓ : ℝ) * T⁻¹ + C_sub * R ^ (-2 : ℝ)) ^ (p / (p - 1)))) := by ring
      _ ≤ R ^ (homDim n) * (K_vol * youngConst p c *
            ((2 : ℝ) ^ (p / (p - 1)) * ((ℓ : ℝ) ^ (p / (p - 1)) + C_sub ^ (p / (p - 1))) *
              (T ^ (1 - p / (p - 1)) + T * R ^ (-2 * p / (p - 1))))) :=
          mul_le_mul_of_nonneg_left hsc (by positivity)
      _ = _ := by ring
  have hterm_eq : T * (volume.real B * W_c) = K_vol * R ^ (homDim n) * (T * W_c) := by
    rw [volume_real_rescaledBall n hR]; dsimp [K_vol]; ring
  change -(∫ t in (0 : ℝ)..T, ∫ η, u t η * D t η) ≤ _
  rw [← hP_eq, hW_eval, hterm_eq] at hstep1
  exact hstep1.trans (add_le_add le_rfl hrhs_eq)

private theorem weak_rescaledCutoff_nonlin_le {n : ℕ} (hn : 1 ≤ n)
    {p₁ p₂ γ T R : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hγ₁ : γ < 1) (hT : 0 < T) (hR : 0 < R)
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) {u₀ : C₀(HeisenbergGroupN n, ℝ)}
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu : IsMildSolutionOn hn hp₁ hp₂ γ u₀ T u)
    {G : ℝ → HeisenbergGroupN n → ℝ}
    (hG_int : (∀ t ∈ Icc 0 T, Integrable (fun η ↦ G t η)) ∧
      IntervalIntegrable (fun t ↦ ∫ η, G t η) volume 0 T)
    (hG_le : ∀ t ∈ Icc 0 T, ∀ η, G t η ≤
      ((∫ s in (0 : ℝ)..t, (t - s) ^ (-γ) * signedPower p₁ (u s η)) +
        signedPower p₂ (u t η)) * rescaledSpaceTimeCutoff T R ℓ m t η) :
    (∫ η, u₀ η * rescaledKoranyiCutoff R m η) + (∫ t in (0 : ℝ)..T, ∫ η, G t η) ≤
      -(∫ t in (0 : ℝ)..T, ∫ η, u t η *
        (deriv (fun s ↦ rescaledSpaceTimeCutoff T R ℓ m s η) t +
          subLaplacian (rescaledSpaceTimeCutoff T R ℓ m t) η)) := by
  have hweak := (weak_formulation_of_isMildSolutionOn hn hp₁ hp₂ hγ₁ hT hu).2
    (rescaledSpaceTimeCutoff T R ℓ m)
    (isSpaceTimeTestFunOn_rescaledSpaceTimeCutoff (n := n) (ℓ := ℓ) (m := m) hT hR hℓ hm)
  let R₀ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4) * R; let B : Set (HeisenbergGroupN n) := closedBall 1 R₀
  have hψ_supp : ∀ t : ℝ, ∀ η ∉ B, rescaledSpaceTimeCutoff T R ℓ m t η = 0 := fun t η hη ↦ by
    rw [rescaledSpaceTimeCutoff_apply]
    rw [rescaledKoranyiCutoff_eq_zero hR hm (le_of_lt (by
      simpa [B, R₀, mem_closedBall, dist_eq, inv_one, one_mul, not_le] using hη)), mul_zero]
  have hf := isPowerLipschitz_signedPower hp₁; have hu_ec := continuous_eval_clamped hT.le hu.1
  let NL : ℝ → HeisenbergGroupN n → ℝ := fun t η ↦
    (memoryTerm hf hp₁ (signedPower_zero p₁) γ u (clamp0T T t) η +
      signedPower p₂ (u (clamp0T T t) η)) * rescaledSpaceTimeCutoff T R ℓ m t η
  have hNL_int := integrable_spaceTime_of_continuous_support (n := n) hT (F := NL)
    (((continuous_eval_clamped hT.le
      (continuousOn_memoryTerm hf hp₁ (signedPower_zero p₁) hγ₁ hu.1)).add
      ((continuous_signedPower hp₂).comp hu_ec)).mul (continuous_rescaledCutoff_prod T R ℓ m))
    (fun t _ η hη ↦ by dsimp only [NL]; rw [hψ_supp t η hη, mul_zero])
  have hNL_eq : (∫ t in (0 : ℝ)..T, ∫ η, NL t η) = ∫ t in (0 : ℝ)..T, ∫ η,
      ((∫ s in (0 : ℝ)..t, (t - s) ^ (-γ) * signedPower p₁ (u s η)) +
        signedPower p₂ (u t η)) * rescaledSpaceTimeCutoff T R ℓ m t η :=
    intervalIntegral.integral_congr fun t ht ↦ integral_congr_ae (Eventually.of_forall fun η ↦ by
      have ht' := uIcc_of_le hT.le ▸ ht; dsimp only [NL]
      rw [clamp0T_eq_of_mem ht', memoryTerm_apply hf hp₁ (signedPower_zero p₁) γ
        (intervalIntegrable_memory_integrand hf hp₁ (signedPower_zero p₁) hγ₁ ht'.1 ht'.2 hu.1)
          η])
  have hmono : (∫ t in (0 : ℝ)..T, ∫ η, G t η) ≤ ∫ t in (0 : ℝ)..T, ∫ η, NL t η :=
    intervalIntegral.integral_mono_on hT.le hG_int.2 hNL_int.2 fun t ht ↦
      integral_mono (hG_int.1 t ht) (hNL_int.1 t ht) fun η ↦ by
        dsimp only [NL]; rw [clamp0T_eq_of_mem ht]
        rw [memoryTerm_apply hf hp₁ (signedPower_zero p₁) γ
          (intervalIntegrable_memory_integrand hf hp₁ (signedPower_zero p₁) hγ₁ ht.1 ht.2 hu.1) η]
        exact hG_le t ht η
  have hψ0 : (∫ η, u₀ η * rescaledSpaceTimeCutoff T R ℓ m 0 η) =
      ∫ η, u₀ η * rescaledKoranyiCutoff R m η :=
    integral_congr_ae (Eventually.of_forall fun η ↦ by
      simp [rescaledSpaceTimeCutoff_apply, zero_div, sub_zero, one_pow])
  linarith [hweak, hψ0, hNL_eq, hmono]

/-- **Master local nonlinear capacity inequality** (`FK22072025.tex`, Section 4): for any mild
solution $u$ on $[0, T]$ ($T > 0$) with $u_0 \ge 0$ and sufficiently large cutoff exponents
$\ell, m \in \mathbb{N}$,
$$\int_{\mathbf{H}_n} u_0(\eta)\,\phi_R(\eta)\,d\eta
  + \frac{1}{2} \int_0^T \int_{\mathbf{H}_n} u(t, \eta)^{p_2}\,
    \psi_{T, R, \ell, m}(t, \eta)\,d\eta\,dt
  \le C_2 R^Q \bigl(T^{1 - p_2/(p_2 - 1)} + T R^{-2 p_2/(p_2 - 1)}\bigr).$$ -/
theorem nonlinear_capacity_inequality_local {n : ℕ} (hn : 1 ≤ n)
    {p₁ p₂ γ : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (_hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m)
    (hℓp₂ : p₂ ≤ (ℓ : ℝ) * (p₂ - 1)) (hmp₂ : 2 * p₂ ≤ (m : ℝ) * (p₂ - 1)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {T R : ℝ} {u₀ : C₀(HeisenbergGroupN n, ℝ)}
      {u : ℝ → C₀(HeisenbergGroupN n, ℝ)}, 0 < T → 0 < R →
      (∀ η : HeisenbergGroupN n, 0 ≤ u₀ η) →
      IsMildSolutionOn hn hp₁ hp₂ γ u₀ T u →
      (∫ η : HeisenbergGroupN n, u₀ η * rescaledKoranyiCutoff R m η) +
        (1 / 2) * (∫ t in (0 : ℝ)..T, ∫ η : HeisenbergGroupN n,
          (u t η) ^ p₂ * rescaledSpaceTimeCutoff T R ℓ m t η) ≤
        C₂ * R ^ (homDim n) * (T ^ (1 - p₂ / (p₂ - 1)) + T * R ^ (-2 * p₂ / (p₂ - 1))) := by
  obtain ⟨C_sub, hC_sub_nn, hC_sub⟩ := abs_subLaplacian_rescaledSpaceTimeCutoff_le (n := n) hm
  let q₂ : ℝ := p₂ / (p₂ - 1)
  let K_vol : ℝ := (unitKoranyiBallVol n).toReal * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (homDim n)
  let C₂ : ℝ := youngConst p₂ (1 / 2) * (2 : ℝ) ^ q₂ * ((ℓ : ℝ) ^ q₂ + C_sub ^ q₂) * K_vol + 1
  have hC₂ : 0 < C₂ := by
    have := youngConst_pos hp₂ (by norm_num : (0 : ℝ) < 1 / 2)
    have := unitKoranyiBallVol_toReal_pos n; dsimp [C₂, K_vol]; positivity
  refine ⟨C₂, hC₂, fun {T R u₀ u} hT hR hu₀ hu ↦ ?_⟩
  have hu_nn := nonneg_of_isMildSolutionOn hn hp₁ hp₂ hγ₁ hT hu₀ hu
  have hp₂0 : 0 < p₂ := zero_lt_one.trans hp₂; have hu_ec := continuous_eval_clamped hT.le hu.1
  let P₂ : ℝ → HeisenbergGroupN n → ℝ := fun t η ↦
    (u (clamp0T T t) η) ^ p₂ * rescaledSpaceTimeCutoff T R ℓ m t η
  have hP₂_int := integrable_spaceTime_of_continuous_support (n := n) hT (F := P₂)
    ((hu_ec.rpow_const fun _ ↦ Or.inr hp₂0.le).mul (continuous_rescaledCutoff_prod T R ℓ m))
    (fun t _ η hη ↦ by
      dsimp only [P₂]; rw [rescaledSpaceTimeCutoff_apply]
      rw [rescaledKoranyiCutoff_eq_zero hR (by omega) (le_of_lt (by
        simpa [mem_closedBall, dist_eq, inv_one, one_mul, not_le] using hη)), mul_zero, mul_zero])
  have hP₂_eq : (∫ t in (0 : ℝ)..T, ∫ η, P₂ t η) =
      ∫ t in (0 : ℝ)..T, ∫ η, (u t η) ^ p₂ * rescaledSpaceTimeCutoff T R ℓ m t η :=
    intervalIntegral.integral_congr fun t ht ↦ integral_congr_ae (Eventually.of_forall fun η ↦ by
      dsimp only [P₂]; rw [clamp0T_eq_of_mem (uIcc_of_le hT.le ▸ ht)])
  have hwk := weak_rescaledCutoff_nonlin_le hn hp₁ hp₂ hγ₁ hT hR (ℓ := ℓ) (m := m)
    (by omega) (by omega) hu hP₂_int fun t ht η ↦ by
      dsimp only [P₂]; rw [clamp0T_eq_of_mem ht]
      refine mul_le_mul_of_nonneg_right ?_ (rescaledSpaceTimeCutoff_nonneg hT ℓ m ht η)
      have hmem_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, (t - τ) ^ (-γ) * signedPower p₁ (u τ η) :=
        intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦ mul_nonneg
          (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)
          ((signedPower_zero p₁) ▸
            (monotone_signedPower hp₁).imp (hu_nn τ ⟨hτ.1, hτ.2.trans ht.2⟩ η))
      rw [signedPower_of_nonneg hp₂0 (hu_nn t ht η)]; linarith
  have hαp₂ : (ℓ : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) * p₂ := by
    rw [Nat.cast_sub (by omega : 1 ≤ ℓ)]; push_cast; nlinarith
  have habs := rescaledCutoff_young_absorb (n := n) (α := (ℓ : ℝ)) hp₂
    (by norm_num : (0 : ℝ) < 1 / 2)
    (by positivity) hT hR hℓ hm hαp₂ hmp₂ hC_sub_nn hC_sub hu.1 hu_nn
  rw [show (∫ t in (0 : ℝ)..T, ∫ η,
        (u t η) ^ p₂ * ((1 - t / T) ^ (ℓ : ℝ) * rescaledKoranyiCutoff R m η)) =
      ∫ t in (0 : ℝ)..T, ∫ η, (u t η) ^ p₂ * rescaledSpaceTimeCutoff T R ℓ m t η from
    intervalIntegral.integral_congr fun t _ ↦ integral_congr_ae (Eventually.of_forall fun η ↦ by
      simp [rescaledSpaceTimeCutoff_apply, Real.rpow_natCast])] at habs
  have hterm_nn : 0 ≤ R ^ (homDim n) *
      (T ^ (1 - p₂ / (p₂ - 1)) + T * R ^ (-2 * p₂ / (p₂ - 1))) := by positivity
  have hcap : (∫ η, u₀ η * rescaledKoranyiCutoff R m η) +
      (1 / 2) * (∫ t in (0 : ℝ)..T, ∫ η,
        (u t η) ^ p₂ * rescaledSpaceTimeCutoff T R ℓ m t η) ≤
      (C₂ - 1) * R ^ (homDim n) * (T ^ (1 - p₂ / (p₂ - 1)) + T * R ^ (-2 * p₂ / (p₂ - 1))) := by
    rw [show (C₂ - 1) * R ^ (homDim n) *
        (T ^ (1 - p₂ / (p₂ - 1)) + T * R ^ (-2 * p₂ / (p₂ - 1))) =
        youngConst p₂ (1 / 2) * (2 : ℝ) ^ q₂ * ((ℓ : ℝ) ^ q₂ + C_sub ^ q₂) * K_vol *
          R ^ (homDim n) * (T ^ (1 - p₂ / (p₂ - 1)) + T * R ^ (-2 * p₂ / (p₂ - 1))) by
      dsimp [C₂]; ring]
    dsimp [K_vol, q₂] at habs ⊢; linarith [hwk, hP₂_eq, habs]
  dsimp [C₂]; nlinarith

private theorem beta_memory_fubini_time {n : ℕ} {p₁ γ T R Mu : ℝ} {ℓ m : ℕ}
    (hp₁ : 1 < p₁) (hγ₁ : γ < 1) (hT : 0 < T) (hMu : 0 ≤ Mu)
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_nn : ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n, 0 ≤ u t η)
    (hu_bdd : ∀ r ∈ Icc 0 T, ∀ η : HeisenbergGroupN n, (u r η) ^ p₁ ≤ Mu ^ p₁)
    (η : HeisenbergGroupN n) :
    ProbabilityTheory.beta (1 - γ) ((ℓ : ℝ) + 1) * T ^ (1 - γ) *
      (∫ s in (0 : ℝ)..T,
        (u s η) ^ p₁ * (1 - s / T) ^ ((ℓ : ℝ) + 1 - γ) * rescaledKoranyiCutoff R m η) =
      ∫ t in (0 : ℝ)..T,
        (∫ s in (0 : ℝ)..t, (t - s) ^ (-γ) * (u s η) ^ p₁) *
          rescaledSpaceTimeCutoff T R ℓ m t η := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁; have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁
  have hu_ec := continuous_eval_clamped hT.le hu_cont
  have h_eq_beta : ProbabilityTheory.beta (1 - γ) ((ℓ : ℝ) + 1) * T ^ (1 - γ) *
      (∫ s in (0 : ℝ)..T,
        (u s η) ^ p₁ * (1 - s / T) ^ ((ℓ : ℝ) + 1 - γ) * rescaledKoranyiCutoff R m η) =
      ∫ s in (0 : ℝ)..T, ((u s η) ^ p₁ * rescaledKoranyiCutoff R m η) *
        (∫ t in Ioo s T, (t - s) ^ (-γ) * (1 - t / T) ^ ℓ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [integral_Ioo_sub_rpow_mul_one_sub_div_pow hγ₁ ℓ hT (uIcc_of_le hT.le ▸ hs)]; ring
  rw [h_eq_beta, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let G : ℝ × ℝ → ℝ := fun q ↦
    if q.1 < q.2 then ((q.2 - q.1) ^ (-γ) * (u (clamp0T T q.1) η) ^ p₁) *
      rescaledSpaceTimeCutoff T R ℓ m q.2 η else 0
  have hG_meas : AEStronglyMeasurable G (μT.prod μT) :=
    (((((continuous_snd.sub continuous_fst).measurable.pow_const (-γ)).mul
      (((hu_ec.comp (continuous_fst.prodMk continuous_const)).rpow_const
        fun _ ↦ Or.inr hp₁0.le).measurable)).mul
      ((continuous_rescaledCutoff_prod T R ℓ m).comp
        (continuous_snd.prodMk continuous_const)).measurable).ite
      (isOpen_lt continuous_fst continuous_snd).measurableSet measurable_const)
      |>.aestronglyMeasurable
  have hG_dom_t : ∀ t ∈ Ioo 0 T,
      Integrable (fun s ↦ (Ioo 0 t).indicator (fun x ↦ Mu ^ p₁ * (t - x) ^ (-γ)) s) μT := by
    intro t ht
    have hdom0 : IntegrableOn (fun x : ℝ ↦ Mu ^ p₁ * (t - x) ^ (-γ)) (Ioo 0 t) :=
      ((integrableOn_Ioo_sub_rpow_mul_rpow (a := γ) (b := 0) hγ₁ zero_lt_one ht.1).congr_fun
        (fun _ _ ↦ by simp [Real.rpow_zero]) measurableSet_Ioo).const_mul (Mu ^ p₁)
    exact (hdom0.integrable_indicator measurableSet_Ioo).restrict
  have hG_le_dom : ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioo 0 T,
      ‖G (s, t)‖ ≤ (Ioo 0 t).indicator (fun x ↦ Mu ^ p₁ * (t - x) ^ (-γ)) s :=
    fun t ht s hs ↦ by
      dsimp only [G]; split_ifs with hlt
      · have hs_mem : s ∈ Ioo 0 t := ⟨hs.1, hlt⟩
        have hb0 : 0 ≤ 1 - t / T := sub_nonneg.mpr ((div_le_one hT).mpr ht.2.le)
        have hψ_le1 : rescaledSpaceTimeCutoff T R ℓ m t η ≤ 1 := by
          rw [rescaledSpaceTimeCutoff_apply]
          exact (mul_le_mul_of_nonneg_left (rescaledKoranyiCutoff_le_one R m η)
            (pow_nonneg hb0 ℓ)).trans ((mul_one _).trans_le
              (pow_le_one₀ hb0 (sub_le_self 1 (div_nonneg ht.1.le hT.le))))
        rw [Set.indicator_of_mem hs_mem, clamp0T_eq_of_mem ⟨hs.1.le, hs.2.le⟩,
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _)
            (Real.rpow_nonneg (hu_nn s ⟨hs.1.le, hs.2.le⟩ η) p₁))
            (rescaledSpaceTimeCutoff_nonneg hT ℓ m ⟨ht.1.le, ht.2.le⟩ η))]
        calc (t - s) ^ (-γ) * (u s η) ^ p₁ * rescaledSpaceTimeCutoff T R ℓ m t η
            ≤ (t - s) ^ (-γ) * (u s η) ^ p₁ * 1 := mul_le_mul_of_nonneg_left hψ_le1
              (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _)
                (Real.rpow_nonneg (hu_nn s ⟨hs.1.le, hs.2.le⟩ η) p₁))
          _ ≤ Mu ^ p₁ * (t - s) ^ (-γ) := by
              rw [mul_one, mul_comm]
              exact mul_le_mul_of_nonneg_right (hu_bdd s ⟨hs.1.le, hs.2.le⟩ η)
                (Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _)
      · rw [norm_zero]
        exact Set.indicator_nonneg (fun x (hx : x ∈ Ioo 0 t) ↦
          mul_nonneg (Real.rpow_nonneg hMu _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)) s
  have hG_int_s : ∀ᵐ t ∂μT, Integrable (fun s ↦ G (s, t)) μT := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hG_meas.prodMk_right] with t ht hGm
    refine (hG_dom_t t ht).mono' hGm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hG_le_dom t ht s hs
  have hG_norm_int : Integrable (fun t ↦ ∫ s, ‖G (s, t)‖ ∂μT) μT := by
    refine (integrableOn_const (C := (Mu ^ p₁ / (1 - γ)) * T ^ (1 - γ))
      (hs := measure_Ioo_lt_top.ne)).mono'
      (MeasureTheory.AEStronglyMeasurable.integral_prod_right'
        (hG_meas.norm.comp_quasiMeasurePreserving
          (Measure.measurePreserving_swap (μ := μT) (ν := μT)).quasiMeasurePreserving)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hG_int_s] with t ht hGt
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hdom_eval : (∫ s, (Ioo 0 t).indicator (fun x ↦ Mu ^ p₁ * (t - x) ^ (-γ)) s ∂μT) =
        Mu ^ p₁ * (t ^ (1 - γ) / (1 - γ)) := by
      rw [setIntegral_indicator measurableSet_Ioo,
        show (Ioo 0 T) ∩ (Ioo 0 t) = Ioo 0 t from by
          ext s; simp only [mem_inter_iff, mem_Ioo]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h⟩⟩,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (-γ)) t, sub_self, sub_zero,
        integral_rpow (Or.inl (by linarith : -1 < -γ)),
        Real.zero_rpow (by linarith : -γ + 1 ≠ 0), show -γ + 1 = 1 - γ by ring]; ring
    have hpow_t : Mu ^ p₁ * (t ^ (1 - γ) / (1 - γ)) ≤ (Mu ^ p₁ / (1 - γ)) * T ^ (1 - γ) := by
      rw [← mul_div_assoc, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2.le h1γ.le)
        (div_nonneg (Real.rpow_nonneg hMu p₁) h1γ.le)
    have hmono_s : (∫ s, ‖G (s, t)‖ ∂μT) ≤
        ∫ s, (Ioo 0 t).indicator (fun x ↦ Mu ^ p₁ * (t - x) ^ (-γ)) s ∂μT := by
      refine integral_mono_ae hGt.norm (hG_dom_t t ht) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hG_le_dom t ht s hs
    exact hmono_s.trans (hdom_eval.trans_le hpow_t)
  have h1 : (∫ s in Ioo 0 T, ((u s η) ^ p₁ * rescaledKoranyiCutoff R m η) *
      (∫ t in Ioo s T, (t - s) ^ (-γ) * (1 - t / T) ^ ℓ)) = ∫ s, ∫ t, G (s, t) ∂μT ∂μT :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      have hind_t : (∫ t in Ioo 0 T, G (s, t)) = ∫ t in Ioo 0 T, (Ioo s T).indicator
          (fun t ↦ ((t - s) ^ (-γ) * (u s η) ^ p₁) * rescaledSpaceTimeCutoff T R ℓ m t η) t :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          by_cases hst : s < t
          · rw [Set.indicator_of_mem (⟨hst, ht.2⟩ : t ∈ Ioo s T)]
            simp only [G, ite_true, hst, clamp0T_eq_of_mem ⟨hs.1.le, hs.2.le⟩]
          · rw [Set.indicator_of_notMem (fun h : t ∈ Ioo s T ↦ hst h.1)]; simp [G, hst]
      change _ = ∫ t in Ioo 0 T, G (s, t)
      rw [hind_t, setIntegral_indicator measurableSet_Ioo,
        show (Ioo 0 T) ∩ (Ioo s T) = Ioo s T from by
          ext t; simp only [mem_inter_iff, mem_Ioo]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hs.1.trans h.1, h.2⟩, h⟩⟩, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [rescaledSpaceTimeCutoff_apply]; ring
  have h2 : (∫ t in Ioo 0 T, (∫ s in (0 : ℝ)..t, (t - s) ^ (-γ) * (u s η) ^ p₁) *
      rescaledSpaceTimeCutoff T R ℓ m t η) = ∫ t, ∫ s, G (s, t) ∂μT ∂μT :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
        ← integral_mul_const]
      have hind_s : (∫ s in Ioo 0 T, G (s, t)) = ∫ s in Ioo 0 T, (Ioo 0 t).indicator
          (fun s ↦ ((t - s) ^ (-γ) * (u s η) ^ p₁) * rescaledSpaceTimeCutoff T R ℓ m t η) s :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          by_cases hst : s < t
          · rw [Set.indicator_of_mem (⟨hs.1, hst⟩ : s ∈ Ioo 0 t)]
            simp only [G, ite_true, hst, clamp0T_eq_of_mem ⟨hs.1.le, hs.2.le⟩]
          · rw [Set.indicator_of_notMem (fun h : s ∈ Ioo 0 t ↦ hst h.2)]; simp [G, hst]
      change _ = ∫ s in Ioo 0 T, G (s, t)
      rw [hind_s, setIntegral_indicator measurableSet_Ioo,
        show (Ioo 0 T) ∩ (Ioo 0 t) = Ioo 0 t from by
          ext s; simp only [mem_inter_iff, mem_Ioo]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h⟩⟩]
  rw [h1, h2, MeasureTheory.integral_integral_swap
    ((MeasureTheory.integrable_prod_iff' hG_meas).mpr ⟨hG_int_s, hG_norm_int⟩)]

private theorem beta_memory_fubini_space {n : ℕ} {p₁ γ T R : ℝ} {ℓ m : ℕ}
    (hp₁ : 1 < p₁) (hγ₁ : γ < 1) (hT : 0 < T) (hR : 0 < R) (hm : 1 ≤ m)
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu_cont : ContinuousOn u (Icc 0 T)) :
    (∫ s in (0 : ℝ)..T, ∫ η,
      (u s η) ^ p₁ * (1 - s / T) ^ ((ℓ : ℝ) + 1 - γ) * rescaledKoranyiCutoff R m η) =
      ∫ η, ∫ s in (0 : ℝ)..T,
        (u s η) ^ p₁ * (1 - s / T) ^ ((ℓ : ℝ) + 1 - γ) * rescaledKoranyiCutoff R m η := by
  have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁; have hu_ec := continuous_eval_clamped hT.le hu_cont
  let R₀ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4) * R; let B : Set (HeisenbergGroupN n) := closedBall 1 R₀
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hφ_supp : ∀ η ∉ B, rescaledKoranyiCutoff R m η = 0 := fun η hη ↦
    rescaledKoranyiCutoff_eq_zero hR hm (le_of_lt (by
      simpa [B, R₀, mem_closedBall, dist_eq, inv_one, one_mul, not_le] using hη))
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μB : Measure (HeisenbergGroupN n) := volume.restrict B
  let H : ℝ × HeisenbergGroupN n → ℝ := fun q ↦
    (u (clamp0T T q.1) q.2) ^ p₁ * (1 - q.1 / T) ^ ((ℓ : ℝ) + 1 - γ) *
      rescaledKoranyiCutoff R m q.2
  have hH1 : Continuous (fun q : ℝ × HeisenbergGroupN n ↦ (u (clamp0T T q.1) q.2) ^ p₁) :=
    hu_ec.rpow_const fun _ ↦ Or.inr hp₁0.le
  have hH2 : Continuous (fun q : ℝ × HeisenbergGroupN n ↦ (1 - q.1 / T) ^ ((ℓ : ℝ) + 1 - γ)) :=
    (continuous_const.sub (continuous_fst.div_const T)).rpow_const
      fun _ ↦ Or.inr (by linarith : 0 ≤ (ℓ : ℝ) + 1 - γ)
  have hH3 : Continuous (fun q : ℝ × HeisenbergGroupN n ↦ rescaledKoranyiCutoff R m q.2) :=
    (contDiff_rescaledKoranyiCutoff (n := n) R m).continuous.comp
      (homeomorphProd.continuous.comp continuous_snd)
  have hH_cont : Continuous H := (hH1.mul hH2).mul hH3
  have hH_int : Integrable H (μT.prod μB) := by
    have hcomp : IntegrableOn H (Icc 0 T ×ˢ B) :=
      hH_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall_one (n := n) R₀))
    rw [show μT.prod μB = (volume : Measure (ℝ × HeisenbergGroupN n)).restrict (Ioo 0 T ×ˢ B) from
      by rw [Measure.volume_eq_prod, Measure.prod_restrict]]
    exact hcomp.mono_set (prod_mono Ioo_subset_Icc_self Subset.rfl)
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  have h1 : (∫ s in Ioo 0 T, ∫ η,
      (u s η) ^ p₁ * (1 - s / T) ^ ((ℓ : ℝ) + 1 - γ) * rescaledKoranyiCutoff R m η) =
      ∫ s, ∫ η, H (s, η) ∂μB ∂μT := by
    change _ = ∫ s in Ioo 0 T, ∫ η in B, H (s, η)
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun η hη ↦ by simp [hφ_supp η hη]]
    refine setIntegral_congr_fun hB_meas fun η _ ↦ ?_
    dsimp only [H]; rw [clamp0T_eq_of_mem ⟨hs.1.le, hs.2.le⟩]
  have h2 : (∫ η, ∫ s in (0 : ℝ)..T,
      (u s η) ^ p₁ * (1 - s / T) ^ ((ℓ : ℝ) + 1 - γ) * rescaledKoranyiCutoff R m η) =
      ∫ η, ∫ s, H (s, η) ∂μT ∂μB := by
    change _ = ∫ η in B, ∫ s in Ioo 0 T, H (s, η)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun η hη ↦ by simp [hφ_supp η hη]]
    refine setIntegral_congr_fun hB_meas fun η _ ↦ ?_
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    dsimp only [H]; rw [clamp0T_eq_of_mem ⟨hs.1.le, hs.2.le⟩]
  rw [h1, h2, MeasureTheory.integral_integral_swap hH_int]

/-- **Master nonlocal nonlinear capacity inequality** (`FK22072025.tex`, Section 4): for any mild
solution $u$ on $[0, T]$ ($T > 0$) with $u_0 \ge 0$, $0 \le \gamma < 1$, and sufficiently large
cutoff exponents $\ell, m \in \mathbb{N}$,
$$\int_{\mathbf{H}_n} u_0(\eta)\,\phi_R(\eta)\,d\eta
  + \frac{1}{2} B(1 - \gamma, \ell + 1) T^{1 - \gamma}
    \int_0^T \int_{\mathbf{H}_n} u(s, \eta)^{p_1}
      (1 - s / T)^{\ell + 1 - \gamma} \phi_R(\eta)\,d\eta\,ds
  \le C_1 R^Q \bigl(T^{1 - (p_1 + 1 - \gamma)/(p_1 - 1)} +
    T^{1 - (1 - \gamma)/(p_1 - 1)} R^{-2 p_1/(p_1 - 1)}\bigr).$$ -/
theorem nonlinear_capacity_inequality_nonlocal {n : ℕ} (hn : 1 ≤ n)
    {p₁ p₂ γ : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (_hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m)
    (hℓp₁ : p₁ + 1 - γ ≤ (ℓ : ℝ) * (p₁ - 1)) (hmp₁ : 2 * p₁ ≤ (m : ℝ) * (p₁ - 1)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {T R : ℝ} {u₀ : C₀(HeisenbergGroupN n, ℝ)}
      {u : ℝ → C₀(HeisenbergGroupN n, ℝ)}, 0 < T → 0 < R →
      (∀ η : HeisenbergGroupN n, 0 ≤ u₀ η) →
      IsMildSolutionOn hn hp₁ hp₂ γ u₀ T u →
      (∫ η : HeisenbergGroupN n, u₀ η * rescaledKoranyiCutoff R m η) +
        (1 / 2) * ProbabilityTheory.beta (1 - γ) ((ℓ : ℝ) + 1) * T ^ (1 - γ) *
          (∫ s in (0 : ℝ)..T, ∫ η : HeisenbergGroupN n,
            (u s η) ^ p₁ * (1 - s / T) ^ ((ℓ : ℝ) + 1 - γ) * rescaledKoranyiCutoff R m η) ≤
        C₁ * R ^ (homDim n) *
          (T ^ (1 - (p₁ + 1 - γ) / (p₁ - 1)) +
            T ^ (1 - (1 - γ) / (p₁ - 1)) * R ^ (-2 * p₁ / (p₁ - 1))) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁; have hp₁1 : 0 < p₁ - 1 := sub_pos.mpr hp₁
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  have hβ_pos : 0 < ProbabilityTheory.beta (1 - γ) ((ℓ : ℝ) + 1) :=
    ProbabilityTheory.beta_pos h1γ hℓ1_pos
  obtain ⟨C_sub, hC_sub_nn, hC_sub⟩ := abs_subLaplacian_rescaledSpaceTimeCutoff_le (n := n) hm
  let q₁ : ℝ := p₁ / (p₁ - 1)
  let K_vol : ℝ := (unitKoranyiBallVol n).toReal * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (homDim n)
  let C₁ : ℝ := youngConst p₁ ((1 / 2) * ProbabilityTheory.beta (1 - γ) ((ℓ : ℝ) + 1)) *
    (2 : ℝ) ^ q₁ * ((ℓ : ℝ) ^ q₁ + C_sub ^ q₁) * K_vol + 1
  have hC₁ : 0 < C₁ := by
    have := youngConst_pos hp₁ (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hβ_pos)
    have := unitKoranyiBallVol_toReal_pos n; dsimp [C₁, K_vol]; positivity
  refine ⟨C₁, hC₁, fun {T R u₀ u} hT hR hu₀ hu ↦ ?_⟩
  have hu_nn := nonneg_of_isMildSolutionOn hn hp₁ hp₂ hγ₁ hT hu₀ hu
  let R₀ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4) * R; let B : Set (HeisenbergGroupN n) := closedBall 1 R₀
  have hφ_supp : ∀ η ∉ B, rescaledKoranyiCutoff R m η = 0 := fun η hη ↦
    rescaledKoranyiCutoff_eq_zero hR (by omega) (le_of_lt (by
      simpa [B, R₀, mem_closedBall, dist_eq, inv_one, one_mul, not_le] using hη))
  have hf := isPowerLipschitz_signedPower hp₁
  let M_int : ℝ → HeisenbergGroupN n → ℝ := fun t η ↦
    memoryTerm hf hp₁ (signedPower_zero p₁) γ u (clamp0T T t) η *
      rescaledSpaceTimeCutoff T R ℓ m t η
  have hM_int := integrable_spaceTime_of_continuous_support (n := n) hT (F := M_int)
    ((continuous_eval_clamped hT.le
      (continuousOn_memoryTerm hf hp₁ (signedPower_zero p₁) hγ₁ hu.1)).mul
      (continuous_rescaledCutoff_prod T R ℓ m))
    (fun t _ η hη ↦ by
      dsimp only [M_int]
      rw [rescaledSpaceTimeCutoff_apply, hφ_supp η hη, mul_zero, mul_zero])
  have hM_eq : (∫ t in (0 : ℝ)..T, ∫ η, M_int t η) = ∫ t in (0 : ℝ)..T, ∫ η,
      (∫ s in (0 : ℝ)..t, (t - s) ^ (-γ) * (u s η) ^ p₁) *
        rescaledSpaceTimeCutoff T R ℓ m t η :=
    intervalIntegral.integral_congr fun t ht ↦ integral_congr_ae (Eventually.of_forall fun η ↦ by
      have ht' := uIcc_of_le hT.le ▸ ht; dsimp only [M_int]
      rw [clamp0T_eq_of_mem ht', memoryTerm_apply hf hp₁ (signedPower_zero p₁) γ
        (intervalIntegrable_memory_integrand hf hp₁ (signedPower_zero p₁) hγ₁ ht'.1 ht'.2 hu.1) η]
      congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht'.1] at hs
        rw [signedPower_of_nonneg hp₁0 (hu_nn s ⟨hs.1, hs.2.trans ht'.2⟩ η)])
  have hwk := weak_rescaledCutoff_nonlin_le hn hp₁ hp₂ hγ₁ hT hR (ℓ := ℓ) (m := m)
    (by omega) (by omega) hu hM_int fun t ht η ↦ by
      dsimp only [M_int]; rw [clamp0T_eq_of_mem ht]
      refine mul_le_mul_of_nonneg_right ?_ (rescaledSpaceTimeCutoff_nonneg hT ℓ m ht η)
      rw [memoryTerm_apply hf hp₁ (signedPower_zero p₁) γ
        (intervalIntegrable_memory_integrand hf hp₁ (signedPower_zero p₁) hγ₁ ht.1 ht.2 hu.1) η]
      have hloc_nn : 0 ≤ signedPower p₂ (u t η) := by
        rw [signedPower_of_nonneg (zero_lt_one.trans hp₂) (hu_nn t ht η)]
        exact Real.rpow_nonneg (hu_nn t ht η) p₂
      exact le_add_of_nonneg_right hloc_nn
  obtain ⟨Mu₀, hMu₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.1
  let Mu : ℝ := max Mu₀ 0
  have hu_bdd : ∀ r ∈ Icc 0 T, ∀ η : HeisenbergGroupN n, (u r η) ^ p₁ ≤ Mu ^ p₁ := fun r hr η ↦ by
    have hux : |u r η| ≤ ‖u r‖ := by
      simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (u r).toBCF η
    exact Real.rpow_le_rpow (hu_nn r hr η)
      ((le_abs_self _).trans (hux.trans ((hMu₀ r hr).trans (le_max_left _ _)))) hp₁0.le
  let c_nl : ℝ := (1 / 2) * ProbabilityTheory.beta (1 - γ) ((ℓ : ℝ) + 1) * T ^ (1 - γ)
  have hc_nl : 0 < c_nl := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hβ_pos)
    (Real.rpow_pos_of_pos hT _)
  have hαp₁ : (ℓ : ℝ) + 1 - γ ≤ ((ℓ - 1 : ℕ) : ℝ) * p₁ := by
    rw [Nat.cast_sub (by omega : 1 ≤ ℓ)]; push_cast; nlinarith
  have habs := rescaledCutoff_young_absorb (n := n) (α := (ℓ : ℝ) + 1 - γ) hp₁
    hc_nl (by linarith) hT hR hℓ hm hαp₁ hmp₁ hC_sub_nn hC_sub hu.1 hu_nn
  have habs_int : (∫ t in (0 : ℝ)..T, ∫ η,
      (u t η) ^ p₁ * ((1 - t / T) ^ ((ℓ : ℝ) + 1 - γ) * rescaledKoranyiCutoff R m η)) =
      ∫ s in (0 : ℝ)..T, ∫ η,
        (u s η) ^ p₁ * (1 - s / T) ^ ((ℓ : ℝ) + 1 - γ) * rescaledKoranyiCutoff R m η :=
    intervalIntegral.integral_congr fun t _ ↦ integral_congr_ae (Eventually.of_forall fun η ↦
      (mul_assoc _ _ _).symm)
  rw [habs_int] at habs
  have hsp := beta_memory_fubini_space (ℓ := ℓ) (m := m) hp₁ hγ₁ hT hR (by omega) hu.1
  have hM_fubini : (∫ t in (0 : ℝ)..T, ∫ η, M_int t η) = ∫ η, ∫ t in (0 : ℝ)..T, M_int t η := by
    let μT : Measure ℝ := volume.restrict (Ioo 0 T)
    let μB : Measure (HeisenbergGroupN n) := volume.restrict B
    have hM_cont : Continuous (fun q : ℝ × HeisenbergGroupN n ↦ M_int q.1 q.2) :=
      (continuous_eval_clamped hT.le
        (continuousOn_memoryTerm hf hp₁ (signedPower_zero p₁) hγ₁ hu.1)).mul
        (continuous_rescaledCutoff_prod T R ℓ m)
    have hM_prod_int : Integrable (fun q : ℝ × HeisenbergGroupN n ↦ M_int q.1 q.2)
        (μT.prod μB) := by
      have hcomp : IntegrableOn (fun q : ℝ × HeisenbergGroupN n ↦ M_int q.1 q.2)
          (Icc 0 T ×ˢ B) :=
        hM_cont.continuousOn.integrableOn_compact
          (isCompact_Icc.prod (isCompact_closedBall_one (n := n) R₀))
      rw [show μT.prod μB =
          (volume : Measure (ℝ × HeisenbergGroupN n)).restrict (Ioo 0 T ×ˢ B) from
        by rw [Measure.volume_eq_prod, Measure.prod_restrict]]
      exact hcomp.mono_set (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
    have hM_supp : ∀ t : ℝ, ∀ η ∉ B, M_int t η = 0 := fun t η hη ↦ by
      dsimp only [M_int]; rw [rescaledSpaceTimeCutoff_apply, hφ_supp η hη, mul_zero, mul_zero]
    have h1 : (∫ t in (0 : ℝ)..T, ∫ η, M_int t η) = ∫ t, ∫ η, M_int t η ∂μB ∂μT := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
      change _ = ∫ t in Ioo 0 T, ∫ η in B, M_int t η
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun η hη ↦ hM_supp t η hη]
    have h2 : (∫ η, ∫ t in (0 : ℝ)..T, M_int t η) = ∫ η, ∫ t, M_int t η ∂μT ∂μB := by
      change _ = ∫ η in B, ∫ t in Ioo 0 T, M_int t η
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun η hη ↦ by
        simp [intervalIntegral.integral_of_le hT.le, hM_supp _ η hη]]
      refine setIntegral_congr_fun hB_meas fun η _ ↦ ?_
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    rw [h1, h2, MeasureTheory.integral_integral_swap hM_prod_int]
  have h_nl_eq : c_nl *
      (∫ s in (0 : ℝ)..T, ∫ η,
        (u s η) ^ p₁ * (1 - s / T) ^ ((ℓ : ℝ) + 1 - γ) * rescaledKoranyiCutoff R m η) =
      (1 / 2) * (∫ t in (0 : ℝ)..T, ∫ η,
        (∫ s in (0 : ℝ)..t, (t - s) ^ (-γ) * (u s η) ^ p₁) *
          rescaledSpaceTimeCutoff T R ℓ m t η) := by
    rw [hsp, ← integral_const_mul, ← hM_eq, hM_fubini, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
    dsimp only [c_nl]
    rw [mul_assoc (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ),
      beta_memory_fubini_time hp₁ hγ₁ hT (le_max_right _ _) hu.1 hu_nn hu_bdd η]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht' := uIcc_of_le hT.le ▸ ht; dsimp only [M_int]
    rw [clamp0T_eq_of_mem ht', memoryTerm_apply hf hp₁ (signedPower_zero p₁) γ
      (intervalIntegrable_memory_integrand hf hp₁ (signedPower_zero p₁) hγ₁ ht'.1 ht'.2 hu.1) η]
    congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht'.1] at hs
      rw [signedPower_of_nonneg hp₁0 (hu_nn s ⟨hs.1, hs.2.trans ht'.2⟩ η)]
  have hyc_eq : youngConst p₁ c_nl =
      youngConst p₁ ((1 / 2) * ProbabilityTheory.beta (1 - γ) ((ℓ : ℝ) + 1)) *
        T ^ (-(1 - γ) / (p₁ - 1)) := by
    let c₀ := (1 / 2) * ProbabilityTheory.beta (1 - γ) ((ℓ : ℝ) + 1)
    have hc₀ : 0 < c₀ := mul_pos (by norm_num) hβ_pos
    dsimp [youngConst, c_nl]
    rw [show p₁ * (c₀ * T ^ (1 - γ)) = (p₁ * c₀) * T ^ (1 - γ) by ring,
      Real.mul_rpow (mul_pos hp₁0 hc₀).le (Real.rpow_nonneg hT.le _),
      ← Real.rpow_mul hT.le,
      show (1 - γ) * -(1 / (p₁ - 1)) = -(1 - γ) / (p₁ - 1) by ring]; ring
  have hexp_t : T ^ (-(1 - γ) / (p₁ - 1)) *
      (T ^ (1 - p₁ / (p₁ - 1)) + T * R ^ (-2 * p₁ / (p₁ - 1))) =
      T ^ (1 - (p₁ + 1 - γ) / (p₁ - 1)) +
        T ^ (1 - (1 - γ) / (p₁ - 1)) * R ^ (-2 * p₁ / (p₁ - 1)) := by
    rw [mul_add, ← Real.rpow_add hT, ← mul_assoc,
      show T ^ (-(1 - γ) / (p₁ - 1)) * T = T ^ (-(1 - γ) / (p₁ - 1)) * T ^ (1 : ℝ) by
        rw [Real.rpow_one], ← Real.rpow_add hT]
    congr 1
    · congr 1; field_simp [hp₁1.ne']; ring
    · congr 2; field_simp [hp₁1.ne']; ring
  have hterm_nn : 0 ≤ R ^ (homDim n) *
      (T ^ (1 - (p₁ + 1 - γ) / (p₁ - 1)) +
        T ^ (1 - (1 - γ) / (p₁ - 1)) * R ^ (-2 * p₁ / (p₁ - 1))) := by positivity
  have hcap : (∫ η, u₀ η * rescaledKoranyiCutoff R m η) +
      c_nl * (∫ s in (0 : ℝ)..T, ∫ η,
        (u s η) ^ p₁ * (1 - s / T) ^ ((ℓ : ℝ) + 1 - γ) * rescaledKoranyiCutoff R m η) ≤
      (C₁ - 1) * R ^ (homDim n) *
        (T ^ (1 - (p₁ + 1 - γ) / (p₁ - 1)) +
          T ^ (1 - (1 - γ) / (p₁ - 1)) * R ^ (-2 * p₁ / (p₁ - 1))) := by
    have hcoeff : (C₁ - 1) * R ^ (homDim n) *
        (T ^ (1 - (p₁ + 1 - γ) / (p₁ - 1)) +
          T ^ (1 - (1 - γ) / (p₁ - 1)) * R ^ (-2 * p₁ / (p₁ - 1))) =
        youngConst p₁ c_nl * (2 : ℝ) ^ q₁ * ((ℓ : ℝ) ^ q₁ + C_sub ^ q₁) *
          ((unitKoranyiBallVol n).toReal * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (homDim n)) *
          R ^ (homDim n) * (T ^ (1 - q₁) + T * R ^ (-2 * p₁ / (p₁ - 1))) := by
      dsimp [C₁, K_vol, q₁]; rw [hyc_eq, ← hexp_t]; ring
    rw [hcoeff]; dsimp [q₁] at habs ⊢; linarith [hwk, hM_eq, habs, h_nl_eq]
  dsimp [C₁, c_nl] at hcap ⊢; nlinarith

end NonlinearCapacity

end Papers.arxiv_2507_16411
