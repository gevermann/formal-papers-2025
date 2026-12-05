/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. De Carvalho, Fábio P. Machado,
   "Frog model on Z with random survival parameter", arXiv:2503.09766,
   https://arxiv.org/abs/2503.09766, DOI: https://doi.org/10.1016/j.spa.2025.104856. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.09766/README.md.
-/

public import Papers.arxiv_2503_09766.GeomWalkDisp
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Exponential Barriers and Site-Block Independence for Bounded-Parameter Frog Models

This module establishes the technical Borel–Cantelli, exponential population-growth, and disjoint
site-block independence estimates used to prove almost-sure extinction when `π ≤ a < 1` and
`E[log^+ η_0] < ∞` (Section 1 & Equation (1.2), `\label{eq:amp02}`, of
`beta-ressubmissao_SPA-02Out.tex`).

## Main declarations

- **Tail bounds and finite lifetimes**:
  - `geomFrog_L_tail_le`, `geomFrog_maxDisp_tail_le`, `geomFrog_ae_lt_top_L`.
- **Logarithmic moment and no-long-jumps estimates**:
  - `geomFrog_tsum_log_gt_lt_top`, `geomFrog_ae_no_long_jumps_right`.
- **Disjoint site-block independence and cylinder events**:
  - `geomFrog_indepFun_disjoint_sites`, `blockSafeCyl`, `blockSafeCyl_def`,
    `measurableSet_blockSafeCyl`, `preimage_blockSafeCyl`, `two_pow_cube_block_disjoint`.

## Source correspondence

- Section 1 (`beta-ressubmissao_SPA-02Out.tex`, lines 141–149) & Equation (1.2)
  (`\label{eq:amp02}`): preliminary estimates for `geomFrog_extinction_of_prob_Icc_eq_one` and
  `geomFrog_const_extinction`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_09766

/-! ### Tail bounds and almost-sure finiteness of lifetimes -/

/-- Upper tail bound on geometric lifetimes when `π_{x,i} ≤ a < 1` almost surely. -/
theorem geomFrog_L_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} (hgeom : IsGeomFrogProcess P η L S π)
    {a : ℝ} (ha1 : a < 1)
    (hπ : ∀ᵐ ω ∂P, ∀ x i, π ω x i ≤ a) (z : ℤ) (i k : ℕ) :
    P {ω | (k : ℕ∞) ≤ L ω z i} ≤ ENNReal.ofReal (a ^ k) := by
  let _ : IsProbabilityMeasure P := hgeom.isProbabilityMeasure
  have huniv := hgeom.condLaw_L_π z i MeasurableSet.univ
    (MeasurableSet.of_discrete (s := {l : ℕ∞ | (k : ℕ∞) ≤ l}))
  simp only [Set.mem_univ, Set.ofPred_true, Set.univ_inter, Measure.restrict_univ] at huniv
  change P {ω | (k : ℕ∞) ≤ L ω z i} =
    ∫⁻ ω, geomLifetimeMeasure (π ω z i) {l : ℕ∞ | (k : ℕ∞) ≤ l} ∂P at huniv
  refine huniv.trans_le ?_
  calc
    (∫⁻ ω, geomLifetimeMeasure (π ω z i) {l : ℕ∞ | (k : ℕ∞) ≤ l} ∂P)
        ≤ ∫⁻ _ : Ω, ENNReal.ofReal (a ^ k) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hgeom.ae_mem_Ioc_π z i, hπ] with ω hIoc hle
          exact geomLifetimeMeasure_Ici_le_of_le hIoc.1.le (hle z i) ha1 k
    _ = ENNReal.ofReal (a ^ k) := by rw [lintegral_const, measure_univ, mul_one]

/-- Upper tail bound on maximal particle displacement when `π_{x,i} ≤ a < 1` almost surely. -/
theorem geomFrog_maxDisp_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} (hgeom : IsGeomFrogProcess P η L S π)
    {a : ℝ} (ha1 : a < 1)
    (hπ : ∀ᵐ ω ∂P, ∀ x i, π ω x i ≤ a) (z : ℤ) (i k : ℕ) :
    P {ω | (k : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) z i} ≤ ENNReal.ofReal (a ^ k) := by
  have hae_nn : ∀ᵐ ω ∂P, IsNearestNeighborWalk (fun m ↦ S ω z i m - z) := by
    have hS := hgeom.hasLaw_S z i
    have hmeas : Measurable fun (w : ℕ → ℤ) (m : ℕ) ↦ w m + (-z) :=
      measurable_pi_iff.mpr fun m ↦ (measurable_pi_apply m).add measurable_const
    have hlaw0 : HasLaw (fun ω m ↦ S ω z i m + (-z))
        (TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
          (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩)) P := by
      refine ⟨hmeas.comp_aemeasurable hS.aemeasurable, ?_⟩
      change P.map ((fun (w : ℕ → ℤ) (m : ℕ) ↦ w m + (-z)) ∘ fun ω m ↦ S ω z i m) = _
      rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hS.aemeasurable,
        hS.map_eq, walkLaw_map_add z (-z), add_neg_cancel]
    simpa [sub_eq_add_neg] using hasLaw_walkLaw_ae_nn hlaw0
  exact (measure_mono_ae (hae_nn.mono fun ω hw hmax ↦ maxDisp_le_lifetime_of_nn hw hmax)).trans
    (geomFrog_L_tail_le hgeom ha1 hπ z i k)

/-- Almost-sure finiteness of all particle lifetimes when `π_{x,i} ≤ a < 1` almost surely. -/
theorem geomFrog_ae_lt_top_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} (hgeom : IsGeomFrogProcess P η L S π)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hπ : ∀ᵐ ω ∂P, ∀ x i, π ω x i ≤ a) :
    ∀ᵐ ω ∂P, ∀ x i, L ω x i < ⊤ := by
  rw [ae_all_iff]; intro x; rw [ae_all_iff]; intro i
  have hzero : P {ω | L ω x i = ⊤} = 0 := by
    refine le_antisymm ?_ bot_le
    have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (a ^ k)) atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1)
    exact ge_of_tendsto' hlim fun k ↦
      (measure_mono fun ω hLtop ↦ by
        simp only [Set.mem_ofPred_eq] at hLtop ⊢; simp [hLtop]).trans
        (geomFrog_L_tail_le hgeom ha1 hπ x i k)
  rw [ae_iff]; simpa [not_lt, top_le_iff] using hzero

/-! ### Logarithmic moment sum and absence of long jumps across scales -/

/-- Summability of `P(log(1 ∨ η_0) > n c)` under `E[log(1 ∨ η_0)] < ∞`. -/
theorem geomFrog_tsum_log_gt_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) {c : ℝ} (hc : 0 < c)
    (hlog : Integrable (fun ω ↦ Real.log (max 1 (η ω 0 : ℝ))) P) :
    (∑' n : ℕ, P {ω | (n : ℝ) * c < Real.log (max 1 (η ω 0 : ℝ))}) < ⊤ := by
  let _ : IsProbabilityMeasure P := hfrog.isProbabilityMeasure
  let f : Ω → ℝ := fun ω ↦ Real.log (max 1 (η ω 0 : ℝ))
  have hf_nonneg : ∀ ω, 0 ≤ f ω := fun ω ↦ Real.log_nonneg (le_max_left 1 _)
  have hf_meas : Measurable f := Real.measurable_log.comp
    (measurable_const.max (Measurable.of_discrete.comp (hfrog.measurable_η 0)))
  have hfin_int : (∫⁻ ω, ENNReal.ofReal (f ω / c + 1) ∂P) < ⊤ := by
    rw [show (fun ω ↦ ENNReal.ofReal (f ω / c + 1)) = fun ω ↦ ‖f ω / c + 1‖ₑ by
      ext ω; rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (add_nonneg (div_nonneg (hf_nonneg ω) hc.le) zero_le_one)]]
    exact ((hlog.div_const c).add (integrable_const 1)).hasFiniteIntegral
  have hsum_lint : ∀ M : ℕ, ∑ n ∈ Finset.range M, P {ω | (n : ℝ) * c < f ω} =
      ∫⁻ ω, ∑ n ∈ Finset.range M,
        ({ω | (n : ℝ) * c < f ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ∂P := by
    intro M; induction M with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih,
          show P {ω | (m : ℝ) * c < f ω} =
            ∫⁻ ω, {ω | (m : ℝ) * c < f ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P by
              rw [show {ω | (m : ℝ) * c < f ω} = f ⁻¹' Set.Ioi ((m : ℝ) * c) from rfl,
                lintegral_indicator (hf_meas measurableSet_Ioi), setLIntegral_const, one_mul],
          ← lintegral_add_right
            (f := fun ω ↦ ∑ n ∈ Finset.range m,
              {ω | (n : ℝ) * c < f ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω)
            (g := {ω | (m : ℝ) * c < f ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)))
            (measurable_const.indicator (hf_meas measurableSet_Ioi))]
        exact lintegral_congr fun ω ↦ by rw [Finset.sum_range_succ]
  rw [tsum_eq_iSup_sum]
  refine (iSup_le fun s ↦ ?_).trans_lt hfin_int
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
  refine (Finset.sum_le_sum_of_subset hN).trans
    ((hsum_lint N).le.trans (lintegral_mono fun ω ↦ ?_))
  let M_ω : ℕ := Nat.floor (f ω / c) + 1
  have hsub : ((Finset.range N).filter (fun n : ℕ ↦ (n : ℝ) * c < f ω)) ⊆ Finset.range M_ω := by
    intro n hn; rw [Finset.mem_filter, Finset.mem_range] at hn; rw [Finset.mem_range]
    have := Nat.le_floor ((lt_div_iff₀ hc).mpr hn.2).le; omega
  have hcard : ∑ n ∈ Finset.range N,
      ({ω | (n : ℝ) * c < f ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ≤ (M_ω : ℝ≥0∞) := by
    rw [show ∑ n ∈ Finset.range N, ({ω | (n : ℝ) * c < f ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) =
        (((Finset.range N).filter (fun n : ℕ ↦ (n : ℝ) * c < f ω)).card : ℝ≥0∞) by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by by_cases h : (n : ℝ) * c < f ω <;> simp [h]]
    exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by simp))
  refine hcard.trans ?_; rw [← ENNReal.ofReal_natCast M_ω]
  refine ENNReal.ofReal_le_ofReal ?_
  have hfl := Nat.floor_le (div_nonneg (hf_nonneg ω) hc.le)
  have hM : (M_ω : ℝ) = (Nat.floor (f ω / c) : ℝ) + 1 := by simp [M_ω]
  linarith

private lemma geomFrog_ae_exp_growth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} (hgeom : IsGeomFrogProcess P η L S π)
    {c : ℝ} (hc : 0 < c)
    (hlog : Integrable (fun ω ↦ Real.log (max 1 (η ω 0 : ℝ))) P) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, 1 ≤ K ∧
      ∀ x : ℤ, (η ω x : ℝ) ≤ (K : ℝ) * Real.exp (c * ((|x| : ℝ) + 1)) := by
  let _ : IsProbabilityMeasure P := hgeom.isProbabilityMeasure
  let f : Ω → ℝ := fun ω ↦ Real.log (max 1 (η ω 0 : ℝ))
  have htsum_nat := geomFrog_tsum_log_gt_lt_top hgeom.toIsFrogProcess hc hlog
  let E : ℤ → Set Ω := fun x ↦ {ω | c * ((|x| : ℝ) + 1) < Real.log (max 1 (η ω x : ℝ))}
  have htsum_int : (∑' x : ℤ, P (E x)) < ⊤ := by
    have hle_x : ∀ x : ℤ, P (E x) ≤ P {ω | (x.natAbs : ℝ) * c < f ω} := by
      intro x
      have hmeas_g : Measurable fun n : ℕ ↦ Real.log (max 1 (n : ℝ)) := Measurable.of_discrete
      have heq_law : P (E x) = P {ω | c * ((|x| : ℝ) + 1) < f ω} := by
        change P (((fun n : ℕ ↦ Real.log (max 1 (n : ℝ))) ∘ fun ω ↦ η ω x) ⁻¹'
          Set.Ioi (c * ((|x| : ℝ) + 1))) =
          P (((fun n : ℕ ↦ Real.log (max 1 (n : ℝ))) ∘ fun ω ↦ η ω 0) ⁻¹'
            Set.Ioi (c * ((|x| : ℝ) + 1)))
        rw [← Measure.map_apply (hmeas_g.comp (hgeom.measurable_η x)) measurableSet_Ioi,
          ← Measure.map_apply (hmeas_g.comp (hgeom.measurable_η 0)) measurableSet_Ioi,
          ((hgeom.identDistrib_η x).comp hmeas_g).map_eq]
      rw [heq_law]; refine measure_mono fun ω (hω : c * ((|x| : ℝ) + 1) < f ω) ↦ ?_
      change (x.natAbs : ℝ) * c < f ω
      have : (|x| : ℝ) = (x.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      nlinarith
    let g : ℕ → ℝ≥0∞ := fun k ↦ P {ω | ((Equiv.intEquivNat.symm k).natAbs : ℝ) * c < f ω}
    have h_eo : (∑' k : ℕ, g k) ≤ ∑' n : ℕ, (g (2 * n) + g (2 * n + 1)) := by
      rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
      obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
      have hrange2 : ∀ M : ℕ, ∑ k ∈ Finset.range (2 * M), g k =
          ∑ n ∈ Finset.range M, (g (2 * n) + g (2 * n + 1)) := by
        intro M; induction M with
        | zero => simp
        | succ m ih =>
            rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ,
              Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
      exact (Finset.sum_le_sum_of_subset fun k hk ↦
        Finset.mem_range.mpr (by have := Finset.mem_range.mp (hN hk); omega)).trans
        ((hrange2 N).le.trans (sum_le_tsum (Finset.range N)))
    have hsplit_int : (∑' x : ℤ, P {ω | (x.natAbs : ℝ) * c < f ω}) ≤
        (∑' n : ℕ, P {ω | (n : ℝ) * c < f ω}) + (∑' n : ℕ, P {ω | (n : ℝ) * c < f ω}) := by
      rw [← Equiv.tsum_eq Equiv.intEquivNat.symm]; refine h_eo.trans ?_; rw [tsum_add]
      refine add_le_add (tsum_le_tsum fun n ↦ ?_) (tsum_le_tsum fun n ↦ ?_)
      · have h_even : Equiv.intEquivNat.symm (2 * n) = (n : ℤ) :=
          Equiv.intEquivNat.symm_apply_eq.mpr rfl
        simp only [g, h_even, Int.natAbs_natCast, le_rfl]
      · have h_odd : Equiv.intEquivNat.symm (2 * n + 1) = Int.negSucc n :=
          Equiv.intEquivNat.symm_apply_eq.mpr rfl
        refine measure_mono fun ω hω ↦ ?_
        simp only [h_odd, Int.natAbs_negSucc, Set.mem_ofPred_eq] at hω
        change (n : ℝ) * c < f ω; push_cast at hω; nlinarith
    exact (tsum_le_tsum hle_x).trans_lt
      (hsplit_int.trans_lt (ENNReal.add_lt_top.mpr ⟨htsum_nat, htsum_nat⟩))
  have hsum_nat_E : (∑' n : ℕ, P (E (Equiv.intEquivNat.symm n))) ≠ ⊤ := by
    rw [Equiv.tsum_eq Equiv.intEquivNat.symm (fun x ↦ P (E x))]; exact htsum_int.ne
  filter_upwards [ae_eventually_notMem hsum_nat_E] with ω hω
  rw [eventually_atTop] at hω; obtain ⟨N₀, hN₀⟩ := hω
  let B_fin : Finset ℤ := (Finset.range (N₀ + 1)).image Equiv.intEquivNat.symm
  let K : ℕ := 1 + B_fin.sup fun y ↦ η ω y
  refine ⟨K, by omega, fun x ↦ ?_⟩
  by_cases hxB : x ∈ B_fin
  · have := Finset.le_sup (f := fun y ↦ η ω y) hxB
    have := Real.one_le_exp (by positivity : 0 ≤ c * ((|x| : ℝ) + 1))
    have : (η ω x : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show η ω x ≤ K by omega)
    nlinarith
  · have hn_ge : N₀ ≤ Equiv.intEquivNat x := by
      by_contra! hlt
      exact hxB (Finset.mem_image.mpr
        ⟨Equiv.intEquivNat x, Finset.mem_range.mpr (by omega), by simp⟩)
    have hnotE := hN₀ (Equiv.intEquivNat x) hn_ge
    simp only [Equiv.symm_apply_apply, E, Set.mem_ofPred_eq, not_lt] at hnotE
    have hmax_le : max 1 (η ω x : ℝ) ≤ Real.exp (c * ((|x| : ℝ) + 1)) := by
      rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))]
      exact Real.exp_le_exp.mpr hnotE
    exact (le_max_right 1 _).trans (hmax_le.trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (by exact_mod_cast (show 1 ≤ K by omega))))

/-- Almost surely, for all sufficiently large scale indices `r`, no particle starting at
`x ≤ 2^(r^3)` reaches beyond `2^(r^3) + 2^(r^3 - 1)`. -/
theorem geomFrog_ae_no_long_jumps_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} (hgeom : IsGeomFrogProcess P η L S π)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hπ : ∀ᵐ ω ∂P, ∀ x i, π ω x i ≤ a)
    (hlog : Integrable (fun ω ↦ Real.log (max 1 (η ω 0 : ℝ))) P) :
    ∀ᵐ ω ∂P, ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ x ≤ ((2 : ℤ) ^ (r ^ 3)), ∀ i < η ω x,
      ¬ (((((2 : ℤ) ^ (r ^ 3) + (2 : ℤ) ^ (r ^ 3 - 1)) - x).toNat : ℕ∞) ≤
        frogRightDisp (L ω) (S ω) x i) := by
  let _ : IsProbabilityMeasure P := hgeom.isProbabilityMeasure
  let c : ℝ := (-Real.log a) / 8
  have hc : 0 < c := div_pos (neg_pos.mpr (Real.log_neg ha0 ha1)) (by norm_num)
  have ha_eq : ∀ d : ℕ, a ^ d = Real.exp (-8 * c * (d : ℝ)) := fun d ↦ by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos ha0]; congr 1; simp only [c]; ring
  have hfor_K : ∀ K : ℕ, 1 ≤ K → ∀ᵐ ω ∂P,
      (∀ x : ℤ, (η ω x : ℝ) ≤ (K : ℝ) * Real.exp (c * ((|x| : ℝ) + 1))) →
      ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ x ≤ ((2 : ℤ) ^ (r ^ 3)), ∀ i < η ω x,
        ¬ (((((2 : ℤ) ^ (r ^ 3) + (2 : ℤ) ^ (r ^ 3 - 1)) - x).toNat : ℕ∞) ≤
          frogRightDisp (L ω) (S ω) x i) := by
    intro K hK1
    let C₀ : ℝ := 2 * (K : ℝ) * Real.exp c
    let G_K : Set Ω := {ω | ∀ x : ℤ, (η ω x : ℝ) ≤ (K : ℝ) * Real.exp (c * ((|x| : ℝ) + 1))}
    let Bad (r : ℕ) : Set Ω := G_K ∩ {ω | ∃ x ≤ ((2 : ℤ) ^ (r ^ 3)), ∃ i < η ω x,
      ((((2 : ℤ) ^ (r ^ 3) + (2 : ℤ) ^ (r ^ 3 - 1)) - x).toNat : ℕ∞) ≤
        frogRightDisp (L ω) (S ω) x i}
    have hsum_bad : (∑' r : ℕ, P (Bad r)) < ⊤ := by
      have hgeom_sum : Summable (fun n : ℕ ↦ Real.exp (-7 * c * (n : ℝ))) := by
        convert summable_geometric_of_lt_one (Real.exp_nonneg (-7 * c))
          (Real.exp_lt_one_iff.mpr (by linarith)) using 1
        ext n; rw [← Real.exp_nat_mul]; congr 1; ring
      let C_tail : ℝ := ∑' n : ℕ, Real.exp (-7 * c * (n : ℝ))
      have hC_nonneg : 0 ≤ C_tail := tsum_nonneg fun _ ↦ Real.exp_nonneg _
      have hbound_r : ∀ r : ℕ, 2 ≤ r → P (Bad r) ≤
          ENNReal.ofReal (C₀ *
            (((2 : ℝ) ^ (r ^ 3) + 1) * Real.exp (-6 * c * ((2 : ℝ) ^ (r ^ 3 - 1))) +
              C_tail * Real.exp (-8 * c * ((2 : ℝ) ^ (r ^ 3 - 1))))) := by
        intro r hr2
        let R := r ^ 3; let zR : ℤ := (2 : ℤ) ^ R; let mR : ℤ := (2 : ℤ) ^ (R - 1)
        let m : ℝ := (2 : ℝ) ^ (R - 1)
        have hR2 : 2 ≤ R := by have : 8 ≤ r ^ 3 := Nat.pow_le_pow_left hr2 3; omega
        have hcastR : ((2 ^ R : ℕ) : ℤ) = zR := by push_cast; rfl
        have hcastR1 : ((2 ^ (R - 1) : ℕ) : ℤ) = mR := by push_cast; rfl
        have hzR0 : 0 ≤ zR := pow_nonneg (by norm_num) R
        have hmR0 : 0 ≤ mR := pow_nonneg (by norm_num) (R - 1)
        let cap (x : ℤ) : ℕ := Nat.floor ((K : ℝ) * Real.exp (c * ((|x| : ℝ) + 1)))
        let dist (x : ℤ) : ℕ := ((zR + mR) - x).toNat
        have hsub_union : Bad r ⊆
            ⋃ n : ℕ, ⋃ i ∈ Finset.range (cap (zR - (n : ℤ)) + 1),
              {ω | ((dist (zR - (n : ℤ)) : ℕ) : ℕ∞) ≤
                frogMaxDisp (L ω) (S ω) (zR - (n : ℤ)) i} := by
          intro ω ⟨hGK, x, hx_le, i, hi_lt, hdisp⟩
          simp only [Set.mem_iUnion, exists_prop, Finset.mem_range]
          have hxn : zR - ((zR - x).toNat : ℤ) = x := by
            have : 0 ≤ zR - x := sub_nonneg.mpr hx_le; omega
          refine ⟨(zR - x).toNat, i, ?_, ?_⟩
          · rw [hxn]; exact Nat.lt_succ_of_lt (hi_lt.trans_le (Nat.le_floor (hGK x)))
          · rw [hxn]; exact (le_frogMaxDisp_iff (L ω) (S ω) x i (dist x)).mpr (Or.inl hdisp)
        have h_term : ∀ n : ℕ,
            P (⋃ i ∈ Finset.range (cap (zR - (n : ℤ)) + 1),
                {ω | ((dist (zR - (n : ℤ)) : ℕ) : ℕ∞) ≤
                  frogMaxDisp (L ω) (S ω) (zR - (n : ℤ)) i}) ≤
              ENNReal.ofReal (C₀ * (if n ≤ 2 ^ R then Real.exp (-6 * c * m)
                else Real.exp (-7 * c * (n : ℝ)) * Real.exp (-8 * c * m))) := by
          intro n; let x : ℤ := zR - (n : ℤ)
          calc
            _ ≤ ∑ i ∈ Finset.range (cap x + 1),
                  P {ω | ((dist x : ℕ) : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) x i} :=
                measure_biUnion_finset_le _ _
            _ ≤ ∑ _ ∈ Finset.range (cap x + 1), ENNReal.ofReal (a ^ (dist x)) :=
                Finset.sum_le_sum fun i _ ↦ geomFrog_maxDisp_tail_le hgeom ha1 hπ x i (dist x)
            _ = ENNReal.ofReal (((cap x + 1 : ℕ) : ℝ) * a ^ (dist x)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
            _ ≤ _ := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hfl := Nat.floor_le (by positivity :
                  0 ≤ (K : ℝ) * Real.exp (c * ((|x| : ℝ) + 1)))
                have hK_real : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1
                have hexp1 : (1 : ℝ) ≤ Real.exp (c * ((|x| : ℝ) + 1)) :=
                  Real.one_le_exp (by positivity)
                have hcap_le : ((cap x + 1 : ℕ) : ℝ) ≤
                    2 * (K : ℝ) * Real.exp (c * ((|x| : ℝ) + 1)) := by push_cast; nlinarith
                have hpow2 : (2 : ℝ) ^ R = 2 * m := by
                  have hR1 : R = (R - 1) + 1 := by omega
                  dsimp [m]; conv_lhs => rw [hR1, pow_succ']
                have hcap_mul : ((cap x + 1 : ℕ) : ℝ) * Real.exp (-8 * c * (dist x : ℝ)) ≤
                    2 * (K : ℝ) *
                      (Real.exp (c * ((|x| : ℝ) + 1)) * Real.exp (-8 * c * (dist x : ℝ))) := by
                  nlinarith [Real.exp_nonneg (-8 * c * (dist x : ℝ))]
                by_cases hn_le : n ≤ 2 ^ R
                · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn_le h), ha_eq]
                  have h1 : (n : ℤ) ≤ zR := hcastR ▸ Nat.cast_le.mpr hn_le
                  have habs_le : (|x| : ℝ) ≤ (2 : ℝ) ^ R := by
                    rw [show (|x| : ℝ) = (x : ℝ) by
                      rw [← Int.cast_abs, abs_of_nonneg (by dsimp [x]; omega)]]
                    exact_mod_cast (show x ≤ ((2 ^ R : ℕ) : ℤ) by rw [hcastR]; dsimp [x]; omega)
                  have hdist_ge : m ≤ (dist x : ℝ) := by
                    have hz : 0 ≤ (zR + mR) - x := by dsimp [x]; omega
                    dsimp [m]; exact_mod_cast Int.ofNat_le.mp
                      (show ((2 ^ (R - 1) : ℕ) : ℤ) ≤ ((dist x : ℕ) : ℤ) by
                        rw [hcastR1, Int.toNat_of_nonneg hz]; dsimp [x]; omega)
                  have hexp_le :
                      Real.exp (c * ((|x| : ℝ) + 1)) * Real.exp (-8 * c * (dist x : ℝ)) ≤
                        Real.exp c * Real.exp (-6 * c * m) := by
                    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
                  exact hcap_mul.trans
                    ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq
                      (by dsimp [C₀]; ring))
                · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn_le), ha_eq]
                  have h1 : zR < (n : ℤ) := hcastR ▸ Nat.cast_lt.mpr (Nat.lt_of_not_le hn_le)
                  have habs_le : (|x| : ℝ) ≤ (n : ℝ) := by
                    rw [show (|x| : ℝ) = -(x : ℝ) by
                      rw [← Int.cast_abs, abs_of_neg (by dsimp [x]; omega), Int.cast_neg]]
                    exact_mod_cast (show -x ≤ (n : ℤ) by dsimp [x]; omega)
                  have hdist_ge : m + (n : ℝ) ≤ (dist x : ℝ) := by
                    have hz : 0 ≤ (zR + mR) - x := by dsimp [x]; omega
                    dsimp [m]; exact_mod_cast Int.ofNat_le.mp
                      (show ((2 ^ (R - 1) + n : ℕ) : ℤ) ≤ ((dist x : ℕ) : ℤ) by
                        push_cast; rw [Int.toNat_of_nonneg hz]; dsimp [x]; omega)
                  have hexp_le :
                      Real.exp (c * ((|x| : ℝ) + 1)) * Real.exp (-8 * c * (dist x : ℝ)) ≤
                        Real.exp c * (Real.exp (-7 * c * (n : ℝ)) * Real.exp (-8 * c * m)) := by
                    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
                    exact Real.exp_le_exp.mpr (by nlinarith)
                  exact hcap_mul.trans
                    ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq
                      (by dsimp [C₀]; ring))
        have hfin_part : (∑' n : ℕ, if n ≤ 2 ^ R then
              ENNReal.ofReal (C₀ * Real.exp (-6 * c * m)) else 0) =
            ENNReal.ofReal (C₀ * (((2 : ℝ) ^ R + 1) * Real.exp (-6 * c * m))) := by
          rw [tsum_eq_sum (s := Finset.range (2 ^ R + 1))]
          · rw [Finset.sum_congr rfl (fun n hn ↦ ite_eq_left_iff.mpr fun hnot ↦
                absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hnot),
              Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; push_cast; ring
          · intro n hn; exact ite_eq_right_iff.mpr fun hle ↦
              absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hn
        have hinf_part : (∑' n : ℕ, ENNReal.ofReal (C₀ *
              (Real.exp (-7 * c * (n : ℝ)) * Real.exp (-8 * c * m)))) =
            ENNReal.ofReal (C₀ * (C_tail * Real.exp (-8 * c * m))) := by
          have hsmul : Summable fun n : ℕ ↦
              C₀ * (Real.exp (-7 * c * (n : ℝ)) * Real.exp (-8 * c * m)) := by
            simpa [mul_assoc] using (hgeom_sum.mul_right (Real.exp (-8 * c * m))).mul_left C₀
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsmul,
            tsum_mul_left, tsum_mul_right]
        calc
          P (Bad r) ≤ ∑' n : ℕ, P (⋃ i ∈ Finset.range (cap (zR - (n : ℤ)) + 1),
              {ω | ((dist (zR - (n : ℤ)) : ℕ) : ℕ∞) ≤
                frogMaxDisp (L ω) (S ω) (zR - (n : ℤ)) i}) :=
            (measure_mono hsub_union).trans (measure_iUnion_le _)
          _ ≤ ∑' n : ℕ, ENNReal.ofReal (C₀ * (if n ≤ 2 ^ R then Real.exp (-6 * c * m)
                else Real.exp (-7 * c * (n : ℝ)) * Real.exp (-8 * c * m))) := tsum_le_tsum h_term
          _ ≤ (∑' n : ℕ, if n ≤ 2 ^ R then ENNReal.ofReal (C₀ * Real.exp (-6 * c * m)) else 0) +
              ∑' n : ℕ, ENNReal.ofReal (C₀ *
                (Real.exp (-7 * c * (n : ℝ)) * Real.exp (-8 * c * m))) := by
              rw [← tsum_add]; refine tsum_le_tsum fun n ↦ ?_
              by_cases hn_le : n ≤ 2 ^ R <;> simp [hn_le]
          _ = ENNReal.ofReal (C₀ * (((2 : ℝ) ^ R + 1) * Real.exp (-6 * c * m) +
                C_tail * Real.exp (-8 * c * m))) := by
              rw [hfin_part, hinf_part, ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
        ((tendsto_self_mul_const_pow_of_lt_one (Real.exp_nonneg (-c))
          (Real.exp_lt_one_iff.mpr (by linarith))).eventually_lt_const
          (by norm_num : (0 : ℝ) < 1 / 4))
      have h_all_bound : ∀ r : ℕ, max 2 (M₀ + 2) ≤ r →
          P (Bad r) ≤ ENNReal.ofReal ((C₀ * (1 + C_tail)) * ((1 / 2 : ℝ) ^ r)) := by
        intro r hr; let m : ℝ := (2 : ℝ) ^ (r ^ 3 - 1)
        have hr2 : 2 ≤ r := le_trans (le_max_left _ _) hr
        have hrM : M₀ + 2 ≤ r := le_trans (le_max_right _ _) hr
        have hr_le_R1 : r + 1 ≤ r ^ 3 - 1 := by
          have : 8 ≤ r ^ 3 := Nat.pow_le_pow_left hr2 3
          have : 4 * r ≤ r ^ 2 * r := Nat.mul_le_mul_right r (Nat.pow_le_pow_left hr2 2)
          have : r ^ 3 = r ^ 2 * r := by ring
          omega
        have hm_ge : M₀ ≤ 2 ^ (r ^ 3 - 1) :=
          (le_of_lt (by omega : M₀ < r + 1)).trans
            (hr_le_R1.trans (Nat.le_of_lt Nat.lt_two_pow_self))
        have h4m : 4 * m ≤ Real.exp (c * m) := by
          have hlt := hM₀ (2 ^ (r ^ 3 - 1)) hm_ge; rw [← Real.exp_nat_mul] at hlt; push_cast at hlt
          have h1 := mul_lt_mul_of_pos_right (show m * Real.exp (-c * m) < 1 / 4 by
            dsimp [m]; convert hlt using 2; ring) (Real.exp_pos (c * m))
          rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at h1
          linarith
        have h2r3 : (2 : ℝ) ^ (r ^ 3) + 1 ≤ Real.exp (c * m) := by
          have hpow : (2 : ℝ) ^ (r ^ 3) = 2 * m := by
            dsimp [m]; conv_lhs => rw [show r ^ 3 = (r ^ 3 - 1) + 1 by omega, pow_succ']
          linarith [show (1 : ℝ) ≤ m by dsimp [m]; exact_mod_cast Nat.one_le_two_pow]
        have h2r_le : (2 : ℝ) ^ r ≤ Real.exp (c * m) := by
          have h1 : (2 : ℝ) ^ r ≤ m := by
            dsimp [m]; exact pow_le_pow_right₀ (by norm_num) (by omega)
          linarith [show (0 : ℝ) ≤ m by positivity]
        have hr_le_m' : (r : ℝ) ≤ m := by
          dsimp [m]; exact_mod_cast ((by omega : r ≤ r + 1).trans
            (hr_le_R1.trans (Nat.le_of_lt Nat.lt_two_pow_self)))
        have hterm1 : ((2 : ℝ) ^ (r ^ 3) + 1) * Real.exp (-6 * c * m) * (2 : ℝ) ^ r ≤
            (Real.exp (-c)) ^ r := by
          calc
            _ ≤ Real.exp (c * m) * Real.exp (-6 * c * m) * Real.exp (c * m) := by gcongr
            _ = Real.exp (-4 * c * m) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-c * (r : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
            _ = (Real.exp (-c)) ^ r := by rw [← Real.exp_nat_mul]; congr 1; ring
        have hterm2 :
            C_tail * Real.exp (-8 * c * m) * (2 : ℝ) ^ r ≤ C_tail * (Real.exp (-c)) ^ r := by
          have h1 : Real.exp (-8 * c * m) * (2 : ℝ) ^ r ≤ (Real.exp (-c)) ^ r := by
            calc
              _ ≤ Real.exp (-8 * c * m) * Real.exp (c * m) := by gcongr
              _ = Real.exp (-7 * c * m) := by rw [← Real.exp_add]; congr 1; ring
              _ ≤ Real.exp (-c * (r : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
              _ = (Real.exp (-c)) ^ r := by rw [← Real.exp_nat_mul]; congr 1; ring
          nlinarith
        have hpow_half : (2 : ℝ) ^ r * ((1 / 2 : ℝ) ^ r) = 1 := by rw [← mul_pow]; norm_num
        have hexp_le1 : (Real.exp (-c)) ^ r ≤ 1 :=
          pow_le_one₀ (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
        refine (hbound_r r hr2).trans (ENNReal.ofReal_le_ofReal ?_)
        have hcomb : (((2 : ℝ) ^ (r ^ 3) + 1) * Real.exp (-6 * c * m) +
            C_tail * Real.exp (-8 * c * m)) * (2 : ℝ) ^ r ≤ 1 + C_tail := by
          nlinarith [show (((2 : ℝ) ^ (r ^ 3) + 1) * Real.exp (-6 * c * m) +
              C_tail * Real.exp (-8 * c * m)) * (2 : ℝ) ^ r =
            ((2 : ℝ) ^ (r ^ 3) + 1) * Real.exp (-6 * c * m) * (2 : ℝ) ^ r +
              C_tail * Real.exp (-8 * c * m) * (2 : ℝ) ^ r by ring]
        calc
          _ = C₀ * ((((2 : ℝ) ^ (r ^ 3) + 1) * Real.exp (-6 * c * m) +
                C_tail * Real.exp (-8 * c * m)) * (2 : ℝ) ^ r) * ((1 / 2 : ℝ) ^ r) := by
              rw [mul_assoc C₀, mul_assoc _ ((2 : ℝ) ^ r), hpow_half, mul_one]
          _ ≤ C₀ * (1 + C_tail) * ((1 / 2 : ℝ) ^ r) := by gcongr
          _ = (C₀ * (1 + C_tail)) * ((1 / 2 : ℝ) ^ r) := by ring
      set R₀ := max 2 (M₀ + 2)
      have hgeom_half :
          (∑' r : ℕ, ENNReal.ofReal ((C₀ * (1 + C_tail)) * ((1 / 2 : ℝ) ^ r))) < ⊤ := by
        have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (C₀ * (1 + C_tail))
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]; exact ENNReal.ofReal_lt_top
      have hsplit_bad : ∀ K' : ℕ, (∑' r : ℕ, P (Bad r)) =
          (∑ i ∈ Finset.range K', P (Bad i)) + ∑' i : ℕ, P (Bad (i + K')) := by
        intro K'; induction K' with
        | zero => simp
        | succ m ih =>
            rw [ih, Finset.sum_range_succ, add_assoc]
            congr 1; rw [ennreal_tsum_zero_add (fun i ↦ P (Bad (i + m)))]
            simp [add_left_comm, add_comm]
      rw [hsplit_bad R₀]
      refine ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun r _ ↦ measure_lt_top P _, ?_⟩
      exact (tsum_le_tsum fun r ↦ h_all_bound (r + R₀) (Nat.le_add_left R₀ r)).trans_lt
        ((tsum_le_tsum fun r ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right r R₀))
          (by positivity))).trans_lt hgeom_half)
    filter_upwards [ae_eventually_notMem hsum_bad.ne] with ω hω hGK
    rw [eventually_atTop] at hω; obtain ⟨r₀, hr₀⟩ := hω
    exact ⟨r₀, fun r hr x hx i hi hdisp ↦ hr₀ r hr ⟨hGK, x, hx, i, hi, hdisp⟩⟩
  have hall_K : ∀ᵐ ω ∂P, ∀ K : ℕ, 1 ≤ K →
      (∀ x : ℤ, (η ω x : ℝ) ≤ (K : ℝ) * Real.exp (c * ((|x| : ℝ) + 1))) →
      ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ x ≤ ((2 : ℤ) ^ (r ^ 3)), ∀ i < η ω x,
        ¬ (((((2 : ℤ) ^ (r ^ 3) + (2 : ℤ) ^ (r ^ 3 - 1)) - x).toNat : ℕ∞) ≤
          frogRightDisp (L ω) (S ω) x i) := by
    rw [ae_all_iff]; intro K
    by_cases hK1 : 1 ≤ K
    · filter_upwards [hfor_K K hK1] with ω hω _ hGK; exact hω hGK
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hK1
  filter_upwards [geomFrog_ae_exp_growth hgeom hc hlog, hall_K] with ω ⟨K, hK1, hGK⟩ hK
  exact hK K hK1 hGK

/-! ### Disjoint site-block independence and barrier cylinder events -/

private lemma indepFun_pair_of_indepFun {Ω α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y₁ : Ω → β₁} {Y₂ : Ω → β₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (h_pair : IndepFun (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) P)
    (hX : IndepFun X₁ Y₁ P) (hY : IndepFun X₂ Y₂ P)
    (h1 : IndepFun X₁ X₂ P) (h2 : IndepFun Y₁ Y₂ P) :
    IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y₁ ω, Y₂ ω)) P := by
  let μ := Measure.map (fun ω ↦ ((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω))) P
  let μX := Measure.map (fun ω ↦ (X₁ ω, X₂ ω)) P
  let μY := Measure.map (fun ω ↦ (Y₁ ω, Y₂ ω)) P
  have hmX : Measurable fun ω ↦ (X₁ ω, X₂ ω) := hX₁.prodMk hX₂
  have hmY : Measurable fun ω ↦ (Y₁ ω, Y₂ ω) := hY₁.prodMk hY₂
  rw [indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable hmY.aemeasurable]
  refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_; rw [Measure.prod_prod]
  induction s, hs using MeasurableSpace.induction_on_inter
    generateFrom_prod.symm isPiSystem_prod generalizing t ht with
  | empty => simp
  | basic s hsp =>
      rcases hsp with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
      induction t, ht using MeasurableSpace.induction_on_inter
        generateFrom_prod.symm isPiSystem_prod with
      | empty => simp
      | basic t htp =>
          rcases htp with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
          rw [Measure.map_apply (hmX.prodMk hmY) ((hs₁.prod hs₂).prod (ht₁.prod ht₂)),
            Measure.map_apply hmX (hs₁.prod hs₂), Measure.map_apply hmY (ht₁.prod ht₂),
            show (fun ω ↦ ((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω))) ⁻¹' ((s₁ ×ˢ s₂) ×ˢ (t₁ ×ˢ t₂)) =
              ((fun ω ↦ (X₁ ω, Y₁ ω)) ⁻¹' (s₁ ×ˢ t₁)) ∩ ((fun ω ↦ (X₂ ω, Y₂ ω)) ⁻¹' (s₂ ×ˢ t₂)) by
              ext ω; simp [and_left_comm, and_assoc],
            h_pair.measure_inter_preimage_eq_mul (s₁ ×ˢ t₁) (s₂ ×ˢ t₂)
              (hs₁.prod ht₁) (hs₂.prod ht₂),
            show (fun ω ↦ (X₁ ω, Y₁ ω)) ⁻¹' (s₁ ×ˢ t₁) = X₁ ⁻¹' s₁ ∩ Y₁ ⁻¹' t₁ from rfl,
            show (fun ω ↦ (X₂ ω, Y₂ ω)) ⁻¹' (s₂ ×ˢ t₂) = X₂ ⁻¹' s₂ ∩ Y₂ ⁻¹' t₂ from rfl,
            hX.measure_inter_preimage_eq_mul s₁ t₁ hs₁ ht₁,
            hY.measure_inter_preimage_eq_mul s₂ t₂ hs₂ ht₂,
            show (fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' (s₁ ×ˢ s₂) = X₁ ⁻¹' s₁ ∩ X₂ ⁻¹' s₂ from rfl,
            show (fun ω ↦ (Y₁ ω, Y₂ ω)) ⁻¹' (t₁ ×ˢ t₂) = Y₁ ⁻¹' t₁ ∩ Y₂ ⁻¹' t₂ from rfl,
            h1.measure_inter_preimage_eq_mul s₁ s₂ hs₁ hs₂,
            h2.measure_inter_preimage_eq_mul t₁ t₂ ht₁ ht₂]; ring
      | compl t ht ih =>
          have htot := congrArg μ (show (s₁ ×ˢ s₂) ×ˢ Set.univ =
            ((s₁ ×ˢ s₂) ×ˢ t) ∪ ((s₁ ×ˢ s₂) ×ˢ tᶜ) by
              ext ⟨x, y⟩; simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_union,
                Set.mem_compl_iff]; tauto)
          rw [measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
              (Set.mem_compl_iff _ _).mp (Set.mem_prod.mp h2).2 (Set.mem_prod.mp h1).2)
            ((hs₁.prod hs₂).prod ht.compl), ih] at htot
          have htot_u : μ ((s₁ ×ˢ s₂) ×ˢ Set.univ) = μX (s₁ ×ˢ s₂) := by
            rw [Measure.map_apply (hmX.prodMk hmY) ((hs₁.prod hs₂).prod MeasurableSet.univ),
              Measure.map_apply hmX (hs₁.prod hs₂), Set.prod_univ]; rfl
          have ht_add : μY t + μY tᶜ = 1 := by
            rw [← measure_union disjoint_compl_right ht.compl, Set.union_compl_self, measure_univ]
          refine (ENNReal.add_right_inj (ENNReal.mul_ne_top (measure_ne_top μX (s₁ ×ˢ s₂))
            (measure_ne_top μY t))).mp ?_
          calc
            _ = μ ((s₁ ×ˢ s₂) ×ˢ Set.univ) := htot.symm
            _ = μX (s₁ ×ˢ s₂) * (μY t + μY tᶜ) := by rw [htot_u, ht_add, mul_one]
            _ = _ := mul_add _ _ _
      | iUnion f hdisj hf ih =>
          rw [Set.prod_iUnion, measure_iUnion
              (fun i j hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
                Set.disjoint_left.mp (@hdisj i j hij)
                  (Set.mem_prod.mp h1).2 (Set.mem_prod.mp h2).2)
              (fun n ↦ (hs₁.prod hs₂).prod (hf n)),
            measure_iUnion hdisj hf, ← ENNReal.tsum_mul_left]
          exact tsum_congr ih
  | compl s hs ih =>
      have htot := congrArg μ (show Set.univ ×ˢ t = (s ×ˢ t) ∪ (sᶜ ×ˢ t) by
        ext ⟨x, y⟩; simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union,
          Set.mem_compl_iff]; tauto)
      rw [measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
          (Set.mem_compl_iff _ _).mp (Set.mem_prod.mp h2).1 (Set.mem_prod.mp h1).1)
        (hs.compl.prod ht), ih ht] at htot
      have htot_u : μ (Set.univ ×ˢ t) = μY t := by
        rw [Measure.map_apply (hmX.prodMk hmY) (MeasurableSet.univ.prod ht),
          Measure.map_apply hmY ht, Set.univ_prod]; rfl
      have hs_add : μX s + μX sᶜ = 1 := by
        rw [← measure_union disjoint_compl_right hs.compl, Set.union_compl_self, measure_univ]
      refine (ENNReal.add_right_inj (ENNReal.mul_ne_top (measure_ne_top μX s)
        (measure_ne_top μY t))).mp ?_
      calc
        _ = μ (Set.univ ×ˢ t) := htot.symm
        _ = (μX s + μX sᶜ) * μY t := by rw [htot_u, hs_add, one_mul]
        _ = _ := add_mul _ _ _
  | iUnion f hdisj hf ih =>
      rw [Set.iUnion_prod_const, measure_iUnion
          (fun i j hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
            Set.disjoint_left.mp (@hdisj i j hij)
              (Set.mem_prod.mp h1).1 (Set.mem_prod.mp h2).1)
          (fun n ↦ (hf n).prod ht),
        measure_iUnion hdisj hf, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun n ↦ ih n ht

/-- Independence of `(η, L, S)` restrictions across disjoint finite site sets `A` and `B`. -/
theorem geomFrog_indepFun_disjoint_sites {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) {A B : Finset ℤ} (hAB : Disjoint A B) :
    IndepFun
      (fun ω ↦ (((fun x : A ↦ η ω x.1), (fun p : A × ℕ ↦ L ω p.1.1 p.2)),
        (fun q : A × ℕ ↦ fun n ↦ S ω q.1.1 q.2 n)))
      (fun ω ↦ (((fun x : B ↦ η ω x.1), (fun p : B × ℕ ↦ L ω p.1.1 p.2)),
        (fun q : B × ℕ ↦ fun n ↦ S ω q.1.1 q.2 n))) P := by
  let _ : IsProbabilityMeasure P := hfrog.isProbabilityMeasure
  let pη (X : Finset ℤ) (f : ℤ → ℕ) : X → ℕ := fun x ↦ f x.1
  let pL (X : Finset ℤ) (g : ℤ → ℕ → ℕ∞) : X × ℕ → ℕ∞ := fun p ↦ g p.1.1 p.2
  let pS (X : Finset ℤ) (s : ℤ → ℕ → ℕ → ℤ) : X × ℕ → ℕ → ℤ := fun q n ↦ s q.1.1 q.2 n
  have hpη : ∀ X : Finset ℤ, Measurable (pη X) := fun X ↦
    measurable_pi_iff.mpr fun x ↦ measurable_pi_apply x.1
  have hpL : ∀ X : Finset ℤ, Measurable (pL X) := fun X ↦
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1.1)
  have hpS : ∀ X : Finset ℤ, Measurable (pS X) := fun X ↦ measurable_pi_iff.mpr fun q ↦
    measurable_pi_iff.mpr fun n ↦
      (measurable_pi_apply n).comp ((measurable_pi_apply q.2).comp (measurable_pi_apply q.1.1))
  have hmη : ∀ X : Finset ℤ, Measurable (pη X ∘ η) := fun X ↦
    measurable_pi_iff.mpr fun x ↦ hfrog.measurable_η x.1
  have hmL : ∀ X : Finset ℤ, Measurable (pL X ∘ L) := fun X ↦
    measurable_pi_iff.mpr fun p ↦ hfrog.measurable_L p.1.1 p.2
  have hmS : ∀ X : Finset ℤ, Measurable (pS X ∘ S) := fun X ↦ measurable_pi_iff.mpr fun q ↦
    measurable_pi_iff.mpr fun n ↦ hfrog.measurable_S q.1.1 q.2 n
  let idx (X : Finset ℤ) : Set (ℤ × ℕ) := {p | p.1 ∈ X}
  have hdisj_idx : Disjoint (idx A) (idx B) :=
    Set.disjoint_left.mpr fun p hpA hpB ↦ Finset.disjoint_left.mp hAB hpA hpB
  have hind_η : IndepFun (pη A ∘ η) (pη B ∘ η) P :=
    ProbabilityTheory.iIndepFun.indepFun_finset A B hAB hfrog.iIndepFun_η hfrog.measurable_η
  have hind_L : IndepFun (pL A ∘ L) (pL B ∘ L) P :=
    (hfrog.iIndepFun_L.indepFun_set (idx A) (idx B) hdisj_idx
      (fun p ↦ hfrog.measurable_L p.1 p.2)).comp
      (measurable_pi_iff.mpr fun p : A × ℕ ↦
        measurable_pi_apply (⟨(p.1.1, p.2), p.1.2⟩ : idx A))
      (measurable_pi_iff.mpr fun p : B × ℕ ↦
        measurable_pi_apply (⟨(p.1.1, p.2), p.1.2⟩ : idx B))
  have hind_S : IndepFun (pS A ∘ S) (pS B ∘ S) P :=
    (hfrog.iIndepFun_S.indepFun_set (idx A) (idx B) hdisj_idx
      (fun q ↦ measurable_pi_iff.mpr fun n ↦ hfrog.measurable_S q.1 q.2 n)).comp
      (measurable_pi_iff.mpr fun q : A × ℕ ↦
        measurable_pi_apply (⟨(q.1.1, q.2), q.1.2⟩ : idx A))
      (measurable_pi_iff.mpr fun q : B × ℕ ↦
        measurable_pi_apply (⟨(q.1.1, q.2), q.1.2⟩ : idx B))
  have hind_ηL :
      IndepFun (fun ω ↦ (pη A (η ω), pL A (L ω))) (fun ω ↦ (pη B (η ω), pL B (L ω))) P :=
    indepFun_pair_of_indepFun (hmη A) (hmL A) (hmη B) (hmL B)
      (hfrog.indep_η_L.comp ((hpη A).prodMk (hpη B)) ((hpL A).prodMk (hpL B)))
      hind_η hind_L (hfrog.indep_η_L.comp (hpη A) (hpL A)) (hfrog.indep_η_L.comp (hpη B) (hpL B))
  exact indepFun_pair_of_indepFun ((hmη A).prodMk (hmL A)) (hmS A) ((hmη B).prodMk (hmL B)) (hmS B)
    (hfrog.indep_ηL_S.comp
      ((((hpη A).comp measurable_fst).prodMk ((hpL A).comp measurable_snd)).prodMk
        (((hpη B).comp measurable_fst).prodMk ((hpL B).comp measurable_snd)))
      ((hpS A).prodMk (hpS B)))
    hind_ηL hind_S
    (hfrog.indep_ηL_S.comp (((hpη A).comp measurable_fst).prodMk ((hpL A).comp measurable_snd))
      (hpS A))
    (hfrog.indep_ηL_S.comp (((hpη B).comp measurable_fst).prodMk ((hpL B).comp measurable_snd))
      (hpS B))

/-- Measurable cylinder event asserting that no particle starting in `I ⊆ A` exceeds barrier
`B_val` before its lifetime expires. -/
def blockSafeCyl (A I : Finset ℤ) (B_val : ℤ) :
    Set (((A → ℕ) × (A × ℕ → ℕ∞)) × (A × ℕ → ℕ → ℤ)) :=
  ⋂ y : A, ((if y.1 ∈ I then ∅ else Set.univ) ∪
    ⋂ i : ℕ, ⋂ n : ℕ,
      ((((fun f : A → ℕ ↦ f y) ∘ Prod.fst ∘ Prod.fst) ⁻¹' Set.Ioi i)ᶜ ∪
        (((fun g : A × ℕ → ℕ∞ ↦ g (y, i)) ∘ Prod.snd ∘ Prod.fst) ⁻¹' Set.Ici (n : ℕ∞))ᶜ ∪
        (((fun s : A × ℕ → ℕ → ℤ ↦ s (y, i) n) ∘ Prod.snd) ⁻¹' Set.Iic B_val)))

/-- Definitional unfolding of `blockSafeCyl`. -/
theorem blockSafeCyl_def (A I : Finset ℤ) (B_val : ℤ) :
    blockSafeCyl A I B_val =
      ⋂ y : A, ((if y.1 ∈ I then ∅ else Set.univ) ∪
        ⋂ i : ℕ, ⋂ n : ℕ,
          ((((fun f : A → ℕ ↦ f y) ∘ Prod.fst ∘ Prod.fst) ⁻¹' Set.Ioi i)ᶜ ∪
            (((fun g : A × ℕ → ℕ∞ ↦ g (y, i)) ∘ Prod.snd ∘ Prod.fst) ⁻¹' Set.Ici (n : ℕ∞))ᶜ ∪
            (((fun s : A × ℕ → ℕ → ℤ ↦ s (y, i) n) ∘ Prod.snd) ⁻¹' Set.Iic B_val))) := by
  rw [blockSafeCyl]

/-- Measurability of `blockSafeCyl A I B_val`. -/
theorem measurableSet_blockSafeCyl (A I : Finset ℤ) (B_val : ℤ) :
    MeasurableSet (blockSafeCyl A I B_val) :=
  MeasurableSet.iInter fun y ↦ (by by_cases hy : y.1 ∈ I <;> simp [hy] :
      MeasurableSet (if y.1 ∈ I then (∅ : Set _) else Set.univ)).union
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun n ↦
      ((((measurable_pi_apply y).comp (measurable_fst.comp measurable_fst))
        (measurableSet_Ioi (a := i))).compl.union
        (((measurable_pi_apply (y, i)).comp (measurable_snd.comp measurable_fst))
          MeasurableSet.of_discrete).compl).union
        (((measurable_pi_apply n).comp ((measurable_pi_apply (y, i)).comp measurable_snd))
          MeasurableSet.of_discrete))

/-- Preimage characterization of `blockSafeCyl A I B_val` for `I ⊆ A`. -/
theorem preimage_blockSafeCyl {Ω : Type*} (η : Ω → ℤ → ℕ) (L : Ω → ℤ → ℕ → ℕ∞)
    (S : Ω → ℤ → ℕ → ℕ → ℤ) {A I : Finset ℤ} (hIA : I ⊆ A) (B_val : ℤ) :
    (fun ω ↦ (((fun x : A ↦ η ω x.1), (fun p : A × ℕ ↦ L ω p.1.1 p.2)),
        (fun q : A × ℕ ↦ fun n ↦ S ω q.1.1 q.2 n))) ⁻¹' blockSafeCyl A I B_val =
      {ω | ∀ y ∈ I, ∀ i < η ω y, ∀ n : ℕ, (n : ℕ∞) ≤ L ω y i → S ω y i n ≤ B_val} := by
  ext ω
  simp only [blockSafeCyl, Set.mem_preimage, Set.mem_iInter, Set.mem_union,
    Set.mem_compl_iff, Set.mem_Ioi, Set.mem_Ici, Set.mem_Iic, Function.comp_apply,
    Set.mem_ofPred_eq]
  refine ⟨fun h y hy i hi n hn ↦ ?_, fun h ⟨y, _⟩ ↦ ?_⟩
  · rcases h ⟨y, hIA hy⟩ with hnot | h'
    · simp [hy] at hnot
    · rcases h' i n with (h1 | h2) | h3
      · exact absurd hi h1
      · exact absurd hn h2
      · exact h3
  · by_cases hy : y ∈ I
    · right; intro i n
      by_cases hi : i < η ω y
      · by_cases hn : (n : ℕ∞) ≤ L ω y i
        · exact Or.inr (h y hy i hi n hn)
        · exact Or.inl (Or.inr hn)
      · exact Or.inl (Or.inl hi)
    · left; simp [hy]

/-- Disjointness of the dyadic cube intervals `(2^(a^3), 2^(a^3) + 2^(a^3 - 1)]` for `a ≠ b ≥ 2`. -/
theorem two_pow_cube_block_disjoint {a b : ℕ} (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (hab : a ≠ b) :
    Disjoint (Finset.Ioc ((2 : ℤ) ^ (a ^ 3)) ((2 : ℤ) ^ (a ^ 3) + (2 : ℤ) ^ (a ^ 3 - 1)))
      (Finset.Ioc ((2 : ℤ) ^ (b ^ 3)) ((2 : ℤ) ^ (b ^ 3) + (2 : ℤ) ^ (b ^ 3 - 1))) := by
  have hstep : ∀ u v : ℕ, 2 ≤ u → u < v →
      (2 : ℤ) ^ (u ^ 3) + (2 : ℤ) ^ (u ^ 3 - 1) < (2 : ℤ) ^ (v ^ 3) := by
    intro u v hu2 huv
    have hu_pow : u ^ 3 + 1 ≤ v ^ 3 := by
      have : (u + 1) ^ 3 ≤ v ^ 3 := Nat.pow_le_pow_left huv 3
      have : (u + 1) ^ 3 = u ^ 3 + 3 * u ^ 2 + 3 * u + 1 := by ring
      omega
    have hm_lt : (2 : ℤ) ^ (u ^ 3 - 1) < (2 : ℤ) ^ (u ^ 3) := by
      have : u ^ 3 - 1 < u ^ 3 := by have : 8 ≤ u ^ 3 := Nat.pow_le_pow_left hu2 3; omega
      exact_mod_cast Nat.pow_lt_pow_right (by norm_num) this
    have h2z_le : 2 * (2 : ℤ) ^ (u ^ 3) ≤ (2 : ℤ) ^ (v ^ 3) := by
      have h2 : ((2 ^ (u ^ 3 + 1) : ℕ) : ℤ) ≤ ((2 ^ (v ^ 3) : ℕ) : ℤ) :=
        Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) hu_pow)
      have h3 : ((2 ^ (u ^ 3 + 1) : ℕ) : ℤ) = 2 * (2 : ℤ) ^ (u ^ 3) := by
        push_cast; rw [pow_succ']
      have h4 : ((2 ^ (v ^ 3) : ℕ) : ℤ) = (2 : ℤ) ^ (v ^ 3) := by push_cast; rfl
      omega
    omega
  rw [Finset.disjoint_left]; intro y hyA hyB; simp only [Finset.mem_Ioc] at hyA hyB
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have := hstep a b ha2 hlt; omega
  · have := hstep b a hb2 hgt; omega

end Papers.arxiv_2503_09766
