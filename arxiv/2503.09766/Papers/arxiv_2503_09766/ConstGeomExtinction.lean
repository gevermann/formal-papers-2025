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

public import Papers.arxiv_2503_09766.GeomFrogBarrier
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli

/-!
# Almost-Sure Extinction for Bounded and Constant-Parameter Geometric Frog Models

This module proves almost-sure extinction for the frog model `FM(ℤ, 𝒢_π, η)` under
`E[log(1 ∨ η_0)] < ∞` when either `P(π_{0,0} ∈ [0, a]) = 1` for some `a < 1` (Section 1,
lines 148–149 of `beta-ressubmissao_SPA-02Out.tex`) or `π_{0,0} = p`
almost surely for a constant `p ∈ (0, 1)` (Equation (1.2), `\label{eq:amp02}`,
Alves–Machado–Popov 2002, Theorem 1.1).

## Main declarations

- `geomFrog_extinction_of_ae_le`: almost-sure extinction when `∀ x i, π_{x,i} ≤ a < 1` a.s.
- `geomFrog_extinction_of_prob_Icc_eq_one`: almost-sure extinction when
  `P(π_{0,0} ∈ [0, a]) = 1` for some `a < 1` (Section 1, lines 148–149).
- `geomFrog_const_extinction`: Equation (1.2) (`\label{eq:amp02}`), almost-sure extinction for
  constant `P(π_{0,0} = p) = 1`, `p ∈ (0, 1)`.

## Source correspondence

- Equation (1.2) (`\label{eq:amp02}`, `beta-ressubmissao_SPA-02Out.tex`, lines 141–145):
  `geomFrog_const_extinction`.
- Trivial bounded-parameter extinction (lines 148–149): `geomFrog_extinction_of_prob_Icc_eq_one`,
  `geomFrog_extinction_of_ae_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_09766

private lemma geomFrog_ae_right_barrier {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} (hgeom : IsGeomFrogProcess P η L S π)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hπ : ∀ᵐ ω ∂P, ∀ x i, π ω x i ≤ a)
    (hlog : Integrable (fun ω ↦ Real.log (max 1 (η ω 0 : ℝ))) P) :
    ∀ᵐ ω ∂P, ∃ B : ℤ, 0 < B ∧
      ∀ x ≤ B, ∀ i < η ω x, ∀ n : ℕ, (n : ℕ∞) ≤ L ω x i → S ω x i n ≤ B := by
  let _ : IsProbabilityMeasure P := hgeom.isProbabilityMeasure
  obtain ⟨M, hM_pos⟩ : ∃ M : ℕ, 0 < P {ω | η ω 0 ≤ M} := by
    by_contra! hall0
    have h0 : P (⋃ M : ℕ, {ω | η ω 0 ≤ M}) = 0 :=
      measure_iUnion_null fun M ↦ le_antisymm (hall0 M) bot_le
    rw [show (⋃ M : ℕ, {ω | η ω 0 ≤ M}) = Set.univ by
      ext ω; exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨η ω 0, by simp⟩⟩,
      measure_univ] at h0
    exact one_ne_zero h0
  let q₀ : ℝ≥0∞ := P {ω | η ω 0 ≤ M}
  have hq_site : ∀ y : ℤ, P {ω | η ω y ≤ M} = q₀ := fun y ↦ by
    change P ((fun ω ↦ η ω y) ⁻¹' Set.Iic M) = P ((fun ω ↦ η ω 0) ⁻¹' Set.Iic M)
    rw [← Measure.map_apply (hgeom.measurable_η y) MeasurableSet.of_discrete,
      ← Measure.map_apply (hgeom.measurable_η 0) MeasurableSet.of_discrete,
      (hgeom.identDistrib_η y).map_eq]
  have hL0_site : ∀ (y : ℤ) (i : ℕ), ENNReal.ofReal (1 - a) ≤ P {ω | L ω y i = 0} := by
    intro y i
    have huniv := hgeom.condLaw_L_π y i MeasurableSet.univ (measurableSet_singleton 0)
    simp only [Set.mem_univ, Set.ofPred_true, Set.univ_inter, Measure.restrict_univ] at huniv
    change P {ω | L ω y i = 0} = ∫⁻ ω, geomLifetimeMeasure (π ω y i) {0} ∂P at huniv
    rw [huniv]
    have hae : ∀ᵐ ω ∂P, ENNReal.ofReal (1 - a) ≤ geomLifetimeMeasure (π ω y i) {0} := by
      filter_upwards [hgeom.ae_mem_Ioc_π y i, hπ] with ω hIoc hle
      rw [geomLifetimeMeasure_zero_singleton hIoc.1 ((hle y i).trans_lt ha1)]
      exact ENNReal.ofReal_le_ofReal (by linarith [hle y i])
    exact (lintegral_mono_ae hae).trans' ((lintegral_const _).trans (by simp)).ge
  let c : ℝ := (-Real.log a) / 8
  have hc : 0 < c := div_pos (neg_pos.mpr (Real.log_neg ha0 ha1)) (by norm_num)
  have ha_eq : ∀ d : ℕ, a ^ d = Real.exp (-8 * c * (d : ℝ)) := fun d ↦ by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos ha0]; congr 1; simp only [c]; ring
  let cap₀ (j : ℕ) : ℕ := Nat.floor (Real.exp (c * ((j : ℝ) + 1)))
  let term (j : ℕ) : ℝ≥0∞ :=
    P {ω | cap₀ j + 1 ≤ η ω 0} + ENNReal.ofReal (((cap₀ j + 1 : ℕ) : ℝ) * a ^ (j + 1))
  have hsum_term : (∑' j : ℕ, term j) < ⊤ := by
    rw [tsum_add]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · refine (tsum_le_tsum fun j ↦ measure_mono fun ω hω ↦ ?_).trans_lt
        (geomFrog_tsum_log_gt_lt_top hgeom.toIsFrogProcess hc hlog)
      change cap₀ j + 1 ≤ η ω 0 at hω
      change (j : ℝ) * c < Real.log (max 1 (η ω 0 : ℝ))
      have hfl : Real.exp (c * ((j : ℝ) + 1)) < ((cap₀ j + 1 : ℕ) : ℝ) := by
        simpa [cap₀] using Nat.lt_floor_add_one (Real.exp (c * ((j : ℝ) + 1)))
      have hlt := Real.log_lt_log (Real.exp_pos _)
        (hfl.trans_le ((Nat.cast_le.mpr hω).trans (le_max_right 1 _)))
      rw [Real.log_exp] at hlt; nlinarith
    · have hs_real : Summable fun j : ℕ ↦ ((cap₀ j + 1 : ℕ) : ℝ) * a ^ (j + 1) := by
        refine ((summable_geometric_of_lt_one (Real.exp_nonneg (-7 * c))
          (Real.exp_lt_one_iff.mpr (by linarith))).mul_left 2).of_nonneg_of_le
          (fun _ ↦ by positivity) fun j ↦ ?_
        have hfl := Nat.floor_le (Real.exp_nonneg (c * ((j : ℝ) + 1)))
        have hexp1 : (1 : ℝ) ≤ Real.exp (c * ((j : ℝ) + 1)) := Real.one_le_exp (by positivity)
        have hcap_le : ((cap₀ j + 1 : ℕ) : ℝ) ≤ 2 * Real.exp (c * ((j : ℝ) + 1)) := by
          have hcast : ((cap₀ j + 1 : ℕ) : ℝ) = (cap₀ j : ℝ) + 1 := by push_cast; rfl
          linarith
        rw [ha_eq]
        calc
          ((cap₀ j + 1 : ℕ) : ℝ) * Real.exp (-8 * c * ((j + 1 : ℕ) : ℝ))
              ≤ 2 * Real.exp (c * ((j : ℝ) + 1)) * Real.exp (-8 * c * ((j + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right hcap_le (Real.exp_nonneg _)
          _ = 2 * Real.exp (-7 * c * ((j : ℝ) + 1)) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
          _ ≤ 2 * (Real.exp (-7 * c)) ^ j := by
                rw [← Real.exp_nat_mul]
                exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs_real]
      exact ENNReal.ofReal_lt_top
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : ℕ, (∑' j : ℕ, term (j + J₀)) ≤ ENNReal.ofReal (1 / 2) := by
    have hs_real : Summable fun j : ℕ ↦ (term j).toReal := ENNReal.summable_toReal hsum_term.ne
    have hsub0 : Tendsto (fun N ↦ (∑' j, (term j).toReal) - ∑ j ∈ Finset.range N, (term j).toReal)
        atTop (nhds 0) := by
      simpa using
        (tendsto_const_nhds (x := ∑' j, (term j).toReal)).sub hs_real.hasSum.tendsto_sum_nat
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp
      (hsub0.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))
    refine ⟨J₀, ?_⟩
    have htail_eq : (∑' j : ℕ, (term (j + J₀)).toReal) =
        (∑' j : ℕ, (term j).toReal) - ∑ j ∈ Finset.range J₀, (term j).toReal := by
      have h := Summable.sum_add_tsum_nat_add J₀ hs_real; linarith
    rw [show (∑' j : ℕ, term (j + J₀)) = ENNReal.ofReal (∑' j : ℕ, (term (j + J₀)).toReal) by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
        (hs_real.comp_injective (add_left_injective J₀))]
      exact tsum_congr fun j ↦ (ENNReal.ofReal_toReal
        ((le_tsum (fun i ↦ term i) (j + J₀)).trans_lt hsum_term).ne).symm]
    exact ENNReal.ofReal_le_ofReal (by rw [htail_eq]; exact (hJ₀ J₀ le_rfl).le)
  let proj (X : Finset ℤ) (ω : Ω) : ((X → ℕ) × (X × ℕ → ℕ∞)) × (X × ℕ → ℕ → ℤ) :=
    (((fun x : X ↦ η ω x.1), (fun p : X × ℕ ↦ L ω p.1.1 p.2)),
      (fun q : X × ℕ ↦ fun n ↦ S ω q.1.1 q.2 n))
  have hproj_meas : ∀ X : Finset ℤ, Measurable (proj X) := fun X ↦
    (((measurable_pi_iff.mpr fun x : X ↦ hgeom.measurable_η x.1).prodMk
      (measurable_pi_iff.mpr fun p : X × ℕ ↦ hgeom.measurable_L p.1.1 p.2)).prodMk
      (measurable_pi_iff.mpr fun q : X × ℕ ↦ measurable_pi_iff.mpr fun n ↦
        hgeom.measurable_S q.1.1 q.2 n))
  set z_r : ℕ → ℤ := fun r ↦ (2 : ℤ) ^ (r ^ 3)
  set m_r : ℕ → ℤ := fun r ↦ (2 : ℤ) ^ (r ^ 3 - 1)
  set BlockSafe : ℕ → Set Ω := fun r ↦
    {ω | ∀ y ∈ Finset.Ioc (z_r r) (z_r r + m_r r), ∀ i < η ω y, ∀ n : ℕ,
      (n : ℕ∞) ≤ L ω y i → S ω y i n ≤ z_r r + m_r r}
  let δ₀ : ℝ≥0∞ := q₀ ^ J₀ * (ENNReal.ofReal (1 - a)) ^ (J₀ * M)
  have hδ₀_pos : 0 < δ₀ :=
    ENNReal.mul_pos (pow_ne_zero J₀ hM_pos.ne')
      (pow_ne_zero (J₀ * M) (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha1)).ne')
  set R_start : ℕ := max 2 (J₀ + 2)
  have hblock_pos : ∀ k : ℕ, δ₀ * ENNReal.ofReal (1 / 2) ≤ P (BlockSafe (k + R_start)) := by
    intro k; set r := k + R_start
    have hr2 : 2 ≤ r := le_trans (le_max_left _ _) (Nat.le_add_left R_start k)
    have hrJ : J₀ + 2 ≤ r := le_trans (le_max_right _ _) (Nat.le_add_left R_start k)
    have hJm : (J₀ : ℤ) < m_r r := by
      have hr_le : r ≤ r ^ 3 - 1 := by
        have : 2 * r ≤ r * r := Nat.mul_le_mul_right r hr2
        have : r * r ≤ r ^ 3 := by
          simpa [pow_succ', mul_assoc] using Nat.mul_le_mul_left (r * r) (by omega : 1 ≤ r)
        omega
      have h1 : J₀ + 2 ≤ 2 ^ (r ^ 3 - 1) :=
        hrJ.trans (hr_le.trans (Nat.le_of_lt Nat.lt_two_pow_self))
      simpa [m_r] using
        (Nat.cast_lt.mpr (by omega) : ((J₀ : ℕ) : ℤ) < ((2 ^ (r ^ 3 - 1) : ℕ) : ℤ))
    set Left_r : Finset ℤ := Finset.Ioc (z_r r + m_r r - (J₀ : ℤ)) (z_r r + m_r r)
    set Right_r : Finset ℤ := Finset.Ioc (z_r r) (z_r r + m_r r - (J₀ : ℤ))
    have hdisj_LR : Disjoint Left_r Right_r := Finset.disjoint_left.mpr fun y hyL hyR ↦ by
      simp only [Left_r, Right_r, Finset.mem_Ioc] at hyL hyR; omega
    set E_left : Set Ω :=
      (⋂ y ∈ Left_r, {ω | η ω y ≤ M}) ∩ (⋂ p ∈ Left_r ×ˢ Finset.range M, {ω | L ω p.1 p.2 = 0})
    set E_right : Set Ω :=
      {ω | ∀ y ∈ Right_r, η ω y ≤ cap₀ (z_r r + m_r r - y).toNat ∧
        ∀ i < cap₀ (z_r r + m_r r - y).toNat + 1, ∀ n : ℕ,
          (n : ℕ∞) ≤ L ω y i → S ω y i n ≤ z_r r + m_r r}
    set S_L : Set (((Left_r → ℕ) × (Left_r × ℕ → ℕ∞)) × (Left_r × ℕ → ℕ → ℤ)) :=
      (⋂ y : Left_r, ((fun f : Left_r → ℕ ↦ f y) ∘ Prod.fst ∘ Prod.fst) ⁻¹' Set.Iic M) ∩
        ⋂ y : Left_r, ⋂ i ∈ Finset.range M,
          ((fun g : Left_r × ℕ → ℕ∞ ↦ g (y, i)) ∘ Prod.snd ∘ Prod.fst) ⁻¹' {0}
    set S_R : Set (((Right_r → ℕ) × (Right_r × ℕ → ℕ∞)) × (Right_r × ℕ → ℕ → ℤ)) :=
      ⋂ y : Right_r,
        (((fun f : Right_r → ℕ ↦ f y) ∘ Prod.fst ∘ Prod.fst) ⁻¹'
            Set.Iic (cap₀ (z_r r + m_r r - y.1).toNat)) ∩
          ⋂ i ∈ Finset.range (cap₀ (z_r r + m_r r - y.1).toNat + 1),
            ⋂ n : ℕ,
              ((((fun g : Right_r × ℕ → ℕ∞ ↦ g (y, i)) ∘ Prod.snd ∘ Prod.fst) ⁻¹'
                  Set.Ici (n : ℕ∞))ᶜ ∪
                (((fun s : Right_r × ℕ → ℕ → ℤ ↦ s (y, i) n) ∘ Prod.snd) ⁻¹'
                  Set.Iic (z_r r + m_r r)))
    have hSL_m : MeasurableSet S_L :=
      (MeasurableSet.iInter fun y ↦
        ((measurable_pi_apply y).comp (measurable_fst.comp measurable_fst))
          MeasurableSet.of_discrete).inter
        (MeasurableSet.iInter fun y ↦ Finset.measurableSet_biInter _ fun i _ ↦
          ((measurable_pi_apply (y, i)).comp (measurable_snd.comp measurable_fst))
            (measurableSet_singleton 0))
    have hSR_m : MeasurableSet S_R :=
      MeasurableSet.iInter fun y ↦
        (((measurable_pi_apply y).comp (measurable_fst.comp measurable_fst))
          MeasurableSet.of_discrete).inter
          (Finset.measurableSet_biInter _ fun i _ ↦ MeasurableSet.iInter fun n ↦
            (((measurable_pi_apply (y, i)).comp (measurable_snd.comp measurable_fst))
              MeasurableSet.of_discrete).compl.union
              (((measurable_pi_apply n).comp ((measurable_pi_apply (y, i)).comp measurable_snd))
                MeasurableSet.of_discrete))
    have hpreL : proj Left_r ⁻¹' S_L = E_left := by
      ext ω; simp only [proj, S_L, E_left, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_Iic, Finset.mem_range, Set.mem_singleton_iff, Function.comp_apply,
        Set.mem_ofPred_eq, Finset.mem_product, Prod.forall, Subtype.forall]
      exact and_congr_right fun _ ↦
        ⟨fun h a b hab ↦ h a hab.1 b hab.2, fun h a ha b hb ↦ h a b ⟨ha, hb⟩⟩
    have hpreR : proj Right_r ⁻¹' S_R = E_right := by
      ext ω; simp only [proj, S_R, E_right, Set.mem_preimage, Set.mem_iInter, Set.mem_inter_iff,
        Set.mem_Iic, Set.mem_Ici, Finset.mem_range, Set.mem_union, Set.mem_compl_iff,
        Function.comp_apply, Set.mem_ofPred_eq, Subtype.forall]
      refine forall₂_congr fun y _ ↦ and_congr_right fun _ ↦
        forall₂_congr fun i _ ↦ forall_congr' fun n ↦ ?_; tauto
    have hER_meas : MeasurableSet E_right := hpreR ▸ hSR_m.preimage (hproj_meas Right_r)
    have hEL_prob : δ₀ ≤ P E_left := by
      let S_η : Set (ℤ → ℕ) := ⋂ y ∈ Left_r, (fun f : ℤ → ℕ ↦ f y) ⁻¹' Set.Iic M
      let S_L0 : Set (ℤ → ℕ → ℕ∞) :=
        ⋂ p ∈ Left_r ×ˢ Finset.range M, (fun g : ℤ → ℕ → ℕ∞ ↦ g p.1 p.2) ⁻¹' {0}
      have hSη_m : MeasurableSet S_η :=
        Finset.measurableSet_biInter _ fun y _ ↦ (measurable_pi_apply y) MeasurableSet.of_discrete
      have hSL0_m : MeasurableSet S_L0 :=
        Finset.measurableSet_biInter _ fun p _ ↦
          ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1)) (measurableSet_singleton 0)
      have hE_eq : E_left = (fun ω ↦ η ω) ⁻¹' S_η ∩ (fun ω ↦ L ω) ⁻¹' S_L0 := by
        ext ω; simp [E_left, S_η, S_L0]
      have hind_ηL_E : P E_left = P ((fun ω ↦ η ω) ⁻¹' S_η) * P ((fun ω ↦ L ω) ⁻¹' S_L0) := by
        rw [hE_eq, hgeom.indep_η_L.measure_inter_preimage_eq_mul S_η S_L0 hSη_m hSL0_m]
      have hcard_L : Left_r.card = J₀ := by simp [Left_r]
      have hprod_η : P ((fun ω ↦ η ω) ⁻¹' S_η) = q₀ ^ J₀ := by
        rw [show (fun ω ↦ η ω) ⁻¹' S_η = ⋂ y ∈ Left_r, (fun ω ↦ η ω y) ⁻¹' Set.Iic M by
            ext ω; simp [S_η],
          (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hgeom.iIndepFun_η)
            Left_r (sets := fun _ ↦ Set.Iic M) (fun _ _ ↦ MeasurableSet.of_discrete)]
        exact (Finset.prod_congr rfl fun y _ ↦ hq_site y).trans (by rw [Finset.prod_const, hcard_L])
      have hprod_L : (ENNReal.ofReal (1 - a)) ^ (J₀ * M) ≤ P ((fun ω ↦ L ω) ⁻¹' S_L0) := by
        rw [show (fun ω ↦ L ω) ⁻¹' S_L0 =
            ⋂ p ∈ Left_r ×ˢ Finset.range M, (fun ω ↦ L ω p.1 p.2) ⁻¹' {0} by ext ω; simp [S_L0],
          (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hgeom.iIndepFun_L)
            (Left_r ×ˢ Finset.range M) (sets := fun _ ↦ {0}) (fun _ _ ↦ measurableSet_singleton 0),
          show (ENNReal.ofReal (1 - a)) ^ (J₀ * M) =
            ∏ _ ∈ Left_r ×ˢ Finset.range M, ENNReal.ofReal (1 - a) by
            rw [Finset.prod_const, Finset.card_product, hcard_L, Finset.card_range]]
        exact Finset.prod_le_prod fun p _ ↦ hL0_site p.1 p.2
      rw [hind_ηL_E, hprod_η]; exact mul_le_mul_of_nonneg_left hprod_L bot_le
    have hER_prob : ENNReal.ofReal (1 / 2) ≤ P E_right := by
      let D : ℕ := (m_r r).toNat
      have hsub_compl : E_rightᶜ ⊆ ⋃ d ∈ Finset.range D,
          ({ω | cap₀ (d + J₀) + 1 ≤ η ω (z_r r + m_r r - ((d + J₀ : ℕ) : ℤ))} ∪
            ⋃ i ∈ Finset.range (cap₀ (d + J₀) + 1),
              {ω | ((d + J₀ + 1 : ℕ) : ℕ∞) ≤
                frogMaxDisp (L ω) (S ω) (z_r r + m_r r - ((d + J₀ : ℕ) : ℤ)) i}) := by
        intro ω hnot
        simp only [E_right, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_and, not_le]
          at hnot
        obtain ⟨y, hyR, hy_fail⟩ := hnot
        simp only [Right_r, Finset.mem_Ioc] at hyR
        let j : ℕ := (z_r r + m_r r - y).toNat
        have hj_ge : J₀ ≤ j := by dsimp [j]; omega
        have hd_add : (j - J₀) + J₀ = j := Nat.sub_add_cancel hj_ge
        have hy_eq : y = z_r r + m_r r - (((j - J₀) + J₀ : ℕ) : ℤ) := by
          have hd_j : (j - J₀) + J₀ = j := hd_add; dsimp [j] at hd_j; omega
        simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_union]
        refine ⟨j - J₀, by dsimp [D, j]; omega, ?_⟩
        by_cases hη_le : η ω y ≤ cap₀ j
        · right; obtain ⟨i, hi_cap, n, hnL, hS_gt⟩ := hy_fail hη_le
          refine ⟨i, by rw [hd_add]; omega,
            (le_frogMaxDisp_iff (L ω) (S ω) _ i ((j - J₀) + J₀ + 1)).mpr (Or.inl ?_)⟩
          rw [← hy_eq, le_frogRightDisp_iff (hgeom.start_at ω y i) ((j - J₀) + J₀ + 1)]
          refine ⟨n, hnL, ?_⟩
          have hd_j : (j - J₀) + J₀ = j := hd_add; dsimp [j] at hd_j; push_cast; omega
        · left; rw [← hy_eq, hd_add]; exact Nat.lt_of_not_le hη_le
      have hcompl_le : P E_rightᶜ ≤ ENNReal.ofReal (1 / 2) := by
        calc
          P E_rightᶜ ≤ ∑ d ∈ Finset.range D,
              P ({ω | cap₀ (d + J₀) + 1 ≤ η ω (z_r r + m_r r - ((d + J₀ : ℕ) : ℤ))} ∪
                ⋃ i ∈ Finset.range (cap₀ (d + J₀) + 1),
                  {ω | ((d + J₀ + 1 : ℕ) : ℕ∞) ≤
                    frogMaxDisp (L ω) (S ω) (z_r r + m_r r - ((d + J₀ : ℕ) : ℤ)) i}) :=
            (measure_mono hsub_compl).trans (measure_biUnion_finset_le _ _)
          _ ≤ ∑ d ∈ Finset.range D, term (d + J₀) := by
              refine Finset.sum_le_sum fun d _ ↦ ?_
              let y_d : ℤ := z_r r + m_r r - ((d + J₀ : ℕ) : ℤ)
              have hη_eq : P {ω | cap₀ (d + J₀) + 1 ≤ η ω y_d} =
                  P {ω | cap₀ (d + J₀) + 1 ≤ η ω 0} := by
                change P ((fun ω ↦ η ω y_d) ⁻¹' Set.Ici _) = P ((fun ω ↦ η ω 0) ⁻¹' Set.Ici _)
                rw [← Measure.map_apply (hgeom.measurable_η y_d) MeasurableSet.of_discrete,
                  ← Measure.map_apply (hgeom.measurable_η 0) MeasurableSet.of_discrete,
                  (hgeom.identDistrib_η y_d).map_eq]
              have hdisp_le : P (⋃ i ∈ Finset.range (cap₀ (d + J₀) + 1),
                  {ω | ((d + J₀ + 1 : ℕ) : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) y_d i}) ≤
                  ENNReal.ofReal (((cap₀ (d + J₀) + 1 : ℕ) : ℝ) * a ^ (d + J₀ + 1)) := by
                calc
                  _ ≤ ∑ i ∈ Finset.range (cap₀ (d + J₀) + 1),
                        P {ω | ((d + J₀ + 1 : ℕ) : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) y_d i} :=
                      measure_biUnion_finset_le _ _
                  _ ≤ ∑ _ ∈ Finset.range (cap₀ (d + J₀) + 1),
                        ENNReal.ofReal (a ^ (d + J₀ + 1)) :=
                      Finset.sum_le_sum fun i _ ↦
                        geomFrog_maxDisp_tail_le hgeom ha1 hπ y_d i (d + J₀ + 1)
                  _ = _ := by
                      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
              exact (measure_union_le _ _).trans (add_le_add hη_eq.le hdisp_le)
          _ ≤ ∑' j : ℕ, term (j + J₀) := sum_le_tsum (Finset.range D)
          _ ≤ ENNReal.ofReal (1 / 2) := hJ₀
      have htot := prob_add_prob_compl (μ := P) hER_meas
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num] at htot
      by_contra! hlt
      exact lt_irrefl _ (calc
        ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)
            = P E_rightᶜ + P E_right := by rw [← htot, add_comm]
          _ < P E_rightᶜ + ENNReal.ofReal (1 / 2) :=
                ENNReal.add_lt_add_left (measure_ne_top P E_rightᶜ) hlt
          _ ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := add_le_add_left hcompl_le _)
    have hind_LR : P (E_left ∩ E_right) = P E_left * P E_right := by
      rw [← hpreL, ← hpreR]
      exact (geomFrog_indepFun_disjoint_sites hgeom.toIsFrogProcess
        hdisj_LR).measure_inter_preimage_eq_mul S_L S_R hSL_m hSR_m
    have hsub_safe : E_left ∩ E_right ⊆ BlockSafe r := by
      rintro ω ⟨⟨hL_η, hL_L⟩, hR⟩ y hy i hi n hnL; simp only [Finset.mem_Ioc] at hy
      by_cases hyJ : z_r r + m_r r - (J₀ : ℤ) < y
      · have hyL : y ∈ Left_r := Finset.mem_Ioc.mpr ⟨hyJ, hy.2⟩
        have hL0 : L ω y i = 0 := Set.mem_iInter₂.mp hL_L (y, i)
          (Finset.mem_product.mpr ⟨hyL, Finset.mem_range.mpr
            (hi.trans_le (Set.mem_iInter₂.mp hL_η y hyL))⟩)
        rw [hL0] at hnL
        have hn0 : n = 0 := Nat.eq_zero_of_le_zero (ENat.natCast_le_natCast.mp hnL)
        subst hn0; rw [hgeom.start_at ω y i]; exact hy.2
      · obtain ⟨_, hR_jump⟩ := hR y (Finset.mem_Ioc.mpr ⟨hy.1, by omega⟩)
        exact hR_jump i (by omega) n hnL
    exact (mul_le_mul' hEL_prob hER_prob).trans (hind_LR.symm.trans_le (measure_mono hsub_safe))
  have hBlock_meas : ∀ k : ℕ, MeasurableSet (BlockSafe (k + R_start)) := fun k ↦ by
    set r := k + R_start; set I := Finset.Ioc (z_r r) (z_r r + m_r r)
    have hpre : proj I ⁻¹' blockSafeCyl I I (z_r r + m_r r) = BlockSafe r :=
      preimage_blockSafeCyl η L S (Finset.Subset.rfl : I ⊆ I) (z_r r + m_r r)
    exact hpre ▸ (measurableSet_blockSafeCyl I I (z_r r + m_r r)).preimage (hproj_meas I)
  have hBlock_indep : iIndepSet (fun k ↦ BlockSafe (k + R_start)) P := by
    rw [iIndepSet_iff_meas_biInter hBlock_meas]; intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
        rw [Finset.set_biInter_insert, Finset.prod_insert hk, ← ih]
        set r := k + R_start
        let I_of (k' : ℕ) : Finset ℤ :=
          Finset.Ioc (z_r (k' + R_start)) (z_r (k' + R_start) + m_r (k' + R_start))
        set A : Finset ℤ := I_of k
        set B : Finset ℤ := s.biUnion I_of
        have hAB : Disjoint A B := Finset.disjoint_left.mpr fun y hyA hyB ↦ by
          obtain ⟨k', hk's, hyB'⟩ := Finset.mem_biUnion.mp hyB
          exact Finset.disjoint_left.mp
            (two_pow_cube_block_disjoint (le_trans (le_max_left _ _) (Nat.le_add_left R_start k))
              (le_trans (le_max_left _ _) (Nat.le_add_left R_start k'))
              (by have : k ≠ k' := fun h ↦ hk (h ▸ hk's); omega)) hyA hyB'
        set SB : Set (((B → ℕ) × (B × ℕ → ℕ∞)) × (B × ℕ → ℕ → ℤ)) :=
          ⋂ k' ∈ s, blockSafeCyl B (I_of k') (z_r (k' + R_start) + m_r (k' + R_start))
        have hpreA : proj A ⁻¹' blockSafeCyl A A (z_r r + m_r r) = BlockSafe r :=
          preimage_blockSafeCyl η L S (Finset.Subset.rfl : A ⊆ A) (z_r r + m_r r)
        have hpreB : proj B ⁻¹' SB = ⋂ k' ∈ s, BlockSafe (k' + R_start) := by
          simp only [SB, Set.preimage_iInter]
          exact Set.iInter₂_congr fun k' hk' ↦
            preimage_blockSafeCyl η L S (Finset.subset_biUnion_of_mem I_of hk')
              (z_r (k' + R_start) + m_r (k' + R_start))
        rw [← hpreA, ← hpreB]
        exact (geomFrog_indepFun_disjoint_sites hgeom.toIsFrogProcess
          hAB).measure_inter_preimage_eq_mul _ SB (measurableSet_blockSafeCyl _ _ _)
          (Finset.measurableSet_biInter _ fun _ _ ↦ measurableSet_blockSafeCyl _ _ _)
  have htsum_top : (∑' k : ℕ, P (BlockSafe (k + R_start))) = ⊤ :=
    top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero
      (ENNReal.mul_pos hδ₀_pos.ne' (ENNReal.ofReal_pos.mpr (by norm_num)).ne').ne').symm.trans_le
      (tsum_le_tsum hblock_pos))
  have hae_freq : ∀ᵐ ω ∂P, ∃ᶠ k : ℕ in atTop, ω ∈ BlockSafe (k + R_start) := by
    rw [ae_iff]
    have hlim_meas : MeasurableSet (limsup (fun k ↦ BlockSafe (k + R_start)) atTop) := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
        MeasurableSet.iUnion fun _ ↦ hBlock_meas n
    convert (prob_compl_eq_zero_iff hlim_meas).mpr
      (ProbabilityTheory.measure_limsup_eq_one hBlock_meas hBlock_indep htsum_top) using 2
    ext ω; simp [Filter.limsup_eq_iInf_iSup_of_nat]
  filter_upwards [geomFrog_ae_no_long_jumps_right hgeom ha0 ha1 hπ hlog, hae_freq] with
    ω ⟨r₀, hr₀⟩ hfreq
  obtain ⟨k, hk_ge, hsafe⟩ := (Filter.frequently_atTop.mp hfreq) r₀
  set r := k + R_start
  refine ⟨z_r r + m_r r, by dsimp [z_r, m_r]; positivity, fun x hx i hi n hnL ↦ ?_⟩
  by_cases hx_le : x ≤ z_r r
  · by_contra! hgt
    have hdisp : (((z_r r + m_r r - x).toNat : ℕ∞) ≤ frogRightDisp (L ω) (S ω) x i) := by
      rw [le_frogRightDisp_iff (hgeom.start_at ω x i) _]; exact ⟨n, hnL, by omega⟩
    exact hr₀ r (hk_ge.trans (Nat.le_add_right k R_start)) x hx_le i hi hdisp
  · exact hsafe x (Finset.mem_Ioc.mpr ⟨by omega, hx⟩) i hi n hnL

private lemma isGeomFrogProcess_reflect {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} (hgeom : IsGeomFrogProcess P η L S π) :
    IsGeomFrogProcess P (fun ω x ↦ η ω (-x)) (fun ω x i ↦ L ω (-x) i)
      (fun ω x i n ↦ -S ω (-x) i n) (fun ω x i ↦ π ω (-x) i) where
  isProbabilityMeasure := hgeom.isProbabilityMeasure
  measurable_η x := hgeom.measurable_η (-x)
  measurable_L x i := hgeom.measurable_L (-x) i
  measurable_S x i n := (hgeom.measurable_S (-x) i n).neg
  start_at ω x i := by simp [hgeom.start_at ω (-x) i]
  iIndepFun_η := hgeom.iIndepFun_η.precomp neg_injective
  identDistrib_η x := by simpa using hgeom.identDistrib_η (-x)
  iIndepFun_L := hgeom.iIndepFun_L.precomp ((Equiv.neg ℤ).prodCongr (Equiv.refl ℕ)).injective
  identDistrib_L x i := hgeom.identDistrib_L (-x) i
  iIndepFun_S :=
    (hgeom.iIndepFun_S.precomp ((Equiv.neg ℤ).prodCongr (Equiv.refl ℕ)).injective).comp
      (fun _ ↦ fun w n ↦ -w n) (fun _ ↦ by fun_prop)
  hasLaw_S x i := by
    have hS := hgeom.hasLaw_S (-x) i
    have hmeas : Measurable (fun w : ℕ → ℤ ↦ fun n ↦ -w n) := by fun_prop
    refine ⟨hmeas.comp_aemeasurable hS.aemeasurable, ?_⟩
    change P.map ((fun w : ℕ → ℤ ↦ fun n ↦ -w n) ∘ fun ω n ↦ S ω (-x) i n) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hS.aemeasurable, hS.map_eq,
      walkLaw_map_neg (-x), neg_neg]
  indep_η_L := hgeom.indep_η_L.comp
    (by fun_prop : Measurable fun f : ℤ → ℕ ↦ fun x ↦ f (-x))
    (by fun_prop : Measurable fun g : ℤ → ℕ → ℕ∞ ↦ fun x i ↦ g (-x) i)
  indep_ηL_S := hgeom.indep_ηL_S.comp
    (by fun_prop : Measurable fun q : (ℤ → ℕ) × (ℤ → ℕ → ℕ∞) ↦
      (fun x ↦ q.1 (-x), fun x i ↦ q.2 (-x) i))
    (by fun_prop : Measurable fun s : ℤ → ℕ → ℕ → ℤ ↦ fun x i n ↦ -s (-x) i n)
  measurable_π x i := hgeom.measurable_π (-x) i
  ae_mem_Ioc_π x i := hgeom.ae_mem_Ioc_π (-x) i
  iIndepFun_π := hgeom.iIndepFun_π.precomp ((Equiv.neg ℤ).prodCongr (Equiv.refl ℕ)).injective
  identDistrib_π x i := hgeom.identDistrib_π (-x) i
  indep_πL_ηS := hgeom.indep_πL_ηS.comp
    (by fun_prop : Measurable fun q : (ℤ → ℕ → ℝ) × (ℤ → ℕ → ℕ∞) ↦
      (fun x i ↦ q.1 (-x) i, fun x i ↦ q.2 (-x) i))
    (by fun_prop : Measurable fun q : (ℤ → ℕ) × (ℤ → ℕ → ℕ → ℤ) ↦
      (fun x ↦ q.1 (-x), fun x i n ↦ -q.2 (-x) i n))
  condLaw_L_π x i := hgeom.condLaw_L_π (-x) i

private lemma not_frogSurvives_of_barriers {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞} {S : ℤ → ℕ → ℕ → ℤ}
    (hL : ∀ x, ∀ i < η x, L x i < ⊤)
    {A B : ℤ} (hA0 : A < 0) (hB0 : 0 < B)
    (hA : ∀ x, A ≤ x → ∀ i < η x, ∀ n : ℕ, (n : ℕ∞) ≤ L x i → A ≤ S x i n)
    (hB : ∀ x ≤ B, ∀ i < η x, ∀ n : ℕ, (n : ℕ∞) ≤ L x i → S x i n ≤ B) :
    ¬ FrogSurvives η L S := by
  intro hsurv
  let V : Finset ℤ := Finset.Icc A B
  have hvis_V : ∀ t : ℕ, ∀ x ∈ frogVisitedAt η L S t, x ∈ V := by
    intro t; induction t with
    | zero =>
        rw [frogVisitedAt_zero]; intro x hx; rw [Set.mem_singleton_iff.mp hx]
        exact Finset.mem_Icc.mpr ⟨hA0.le, hB0.le⟩
    | succ t ih =>
        rw [frogVisitedAt_succ]
        rintro x (hx | ⟨u, r, hrt, ⟨hur, _⟩, i, hi, hnL, rfl⟩)
        · exact ih x hx
        · obtain ⟨huA, huB⟩ := Finset.mem_Icc.mp (ih u (frogVisitedAt_mono η L S hrt hur))
          exact Finset.mem_Icc.mpr ⟨hA u huA i hi _ hnL, hB u huB i hi _ hnL⟩
  let M : ℕ := V.sup fun x ↦ (Finset.range (η x)).sup fun i ↦ (L x i).toNat
  have hL_le_M : ∀ x ∈ V, ∀ i < η x, L x i ≤ (M : ℕ∞) := by
    intro x hxV i hi
    lift L x i to ℕ using (hL x i hi).ne with m hm
    refine Nat.cast_le.mpr ((show m ≤ (Finset.range (η x)).sup fun j ↦ (L x j).toNat by
      simpa [← hm] using (Finset.le_sup (f := fun j ↦ (L x j).toNat)
        (Finset.mem_range.mpr hi))).trans (Finset.le_sup
      (f := fun y ↦ (Finset.range (η y)).sup fun j ↦ (L y j).toNat) hxV))
  have hchain : ∀ k : ℕ, ∀ t : ℕ, k * (M + 1) ≤ t →
      ∀ x ∈ V, frogActivationTime η L S x = (t : ℕ∞) →
      ∃ xs : List ℤ, xs.Nodup ∧ xs.length = k + 1 ∧
        (∀ z ∈ xs, z ∈ V) ∧ (∀ z ∈ xs, frogActivationTime η L S z ≤ (t : ℕ∞)) := by
    intro k; induction k with
    | zero =>
        intro t _ x hxV hx_act
        exact ⟨[x], List.nodup_singleton x, rfl, fun z hz ↦ List.mem_singleton.mp hz ▸ hxV,
          fun z hz ↦ (List.mem_singleton.mp hz ▸ hx_act).le⟩
    | succ k ih =>
        intro t ht_ge x hxV hx_act
        have h1_le : 1 ≤ M + 1 := Nat.succ_le_succ (Nat.zero_le M)
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by nlinarith : t ≠ 0)
        have hxm_not : x ∉ frogVisitedAt η L S m := fun hxm ↦ by
          have := Nat.cast_le.mp (hx_act ▸ frogActivationTime_le_of_mem hxm); omega
        have hxm1 := mem_frogVisitedAt_of_activationTime_eq hx_act
        rw [frogVisitedAt_succ, Set.mem_union] at hxm1
        obtain ⟨u, r, hrm, ⟨hur, hfirst⟩, i, hi, hrL, _⟩ := hxm1.resolve_left hxm_not
        have huV : u ∈ V := hvis_V r u hur
        have hdiff_le : m + 1 - r ≤ M := Nat.cast_le.mp (hrL.trans (hL_le_M u huV i hi))
        have hu_le_r : frogActivationTime η L S u ≤ (r : ℕ∞) := frogActivationTime_le_of_mem hur
        obtain ⟨s, hs⟩ : ∃ s : ℕ, frogActivationTime η L S u = (s : ℕ∞) := by
          cases h_u : frogActivationTime η L S u with
          | top => exact absurd h_u (hu_le_r.trans_lt (ENat.natCast_lt_top r)).ne
          | coe s => exact ⟨s, rfl⟩
        have hsr : s = r := by
          have hs_le : s ≤ r := Nat.cast_le.mp (hs ▸ hu_le_r)
          by_contra hne_sr
          exact hfirst s (by omega) (mem_frogVisitedAt_of_activationTime_eq hs)
        have hu_act : frogActivationTime η L S u = (r : ℕ∞) := hs.trans (congrArg Nat.cast hsr)
        have hmul_k : k * (M + 1) + (M + 1) = (k + 1) * (M + 1) := by ring
        obtain ⟨xs, hnodup, hlen, hxsV, hxs_act⟩ := ih r (by omega) u huV hu_act
        have hx_not_mem : x ∉ xs := fun hx_mem ↦ by
          have := Nat.cast_le.mp (hx_act ▸ hxs_act x hx_mem); omega
        refine ⟨x :: xs, List.nodup_cons.mpr ⟨hx_not_mem, hnodup⟩, by simp [hlen], ?_, ?_⟩
        · rintro z hz; rcases List.mem_cons.mp hz with rfl | hz'
          · exact hxV
          · exact hxsV z hz'
        · rintro z hz; rcases List.mem_cons.mp hz with rfl | hz'
          · exact hx_act.le
          · exact (hxs_act z hz').trans (Nat.cast_le.mpr (by omega))
  have hsurv_all : ∀ t : ℕ, (frogActiveParticlesAt η L S t).Nonempty := frogSurvives_iff.mp hsurv
  obtain ⟨p, hp_mem⟩ := hsurv_all ((V.card + 1) * (M + 1))
  obtain ⟨hpη, hp_le, hle_pL⟩ := mem_frogActiveParticlesAt_iff.mp hp_mem
  obtain ⟨t, ht_act⟩ : ∃ t : ℕ, frogActivationTime η L S p.1 = (t : ℕ∞) := by
    cases h_p : frogActivationTime η L S p.1 with
    | top => exact absurd h_p (hp_le.trans_lt (ENat.natCast_lt_top _)).ne
    | coe t => exact ⟨t, rfl⟩
  have hpV : p.1 ∈ V := hvis_V t p.1 (mem_frogVisitedAt_of_activationTime_eq ht_act)
  have htot_le : (((V.card + 1) * (M + 1) : ℕ) : ℕ∞) ≤ ((t + M : ℕ) : ℕ∞) :=
    hle_pL.trans ((add_le_add ht_act.le (hL_le_M p.1 hpV p.2 hpη)).trans_eq (by simp))
  have ht_ge : V.card * (M + 1) ≤ t := by have := Nat.cast_le.mp htot_le; nlinarith
  obtain ⟨xs, hnodup, hlen, hxsV, _⟩ := hchain V.card t ht_ge p.1 hpV ht_act
  have hcard_le : xs.toFinset.card ≤ V.card :=
    Finset.card_le_card fun z hz ↦ hxsV z (List.mem_toFinset.mp hz)
  rw [List.toFinset_card_of_nodup hnodup, hlen] at hcard_le; omega

/-- Section 1 (uniformly subcritical extinction): if `∀ x i, π_{x,i} ≤ a < 1` almost surely and
`E[log^+ η_0] < ∞`, then `FM(ℤ, 𝒢_π, η)` dies out almost surely. -/
theorem geomFrog_extinction_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} (hgeom : IsGeomFrogProcess P η L S π)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hπ : ∀ᵐ ω ∂P, ∀ x i, π ω x i ≤ a)
    (hlog : Integrable (fun ω ↦ Real.log (max 1 (η ω 0 : ℝ))) P) :
    P {ω | FrogSurvives (η ω) (L ω) (S ω)} = 0 := by
  have hπ_ref : ∀ᵐ ω ∂P, ∀ x i, π ω (-x) i ≤ a := hπ.mono fun _ h x i ↦ h (-x) i
  have hae_not : ∀ᵐ ω ∂P, ¬ FrogSurvives (η ω) (L ω) (S ω) := by
    filter_upwards [geomFrog_ae_lt_top_L hgeom ha0 ha1 hπ,
      geomFrog_ae_right_barrier hgeom ha0 ha1 hπ hlog,
      geomFrog_ae_right_barrier (isGeomFrogProcess_reflect hgeom) ha0 ha1 hπ_ref hlog] with
      ω hL ⟨B, hB0, hB⟩ ⟨B', hB'0, hB'⟩
    refine not_frogSurvives_of_barriers (fun x i _ ↦ hL x i)
      (A := -B') (B := B) (by omega) hB0 (fun x hx i hi n hnL ↦ ?_) hB
    have h1 := hB' (-x) (by omega) i (by simpa using hi) n (by simpa using hnL)
    simp only [neg_neg] at h1; omega
  rw [ae_iff] at hae_not; simpa using hae_not

/-- Section 1 (uniformly subcritical extinction, lines 148–149): if `P(π_{0,0} ∈ [0, a]) = 1` for
some `a < 1` and `E[log(1 ∨ η_0)] < ∞`, then `FM(ℤ, 𝒢_π, η)` dies out almost surely. -/
theorem geomFrog_extinction_of_prob_Icc_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} (hgeom : IsGeomFrogProcess P η L S π)
    {a : ℝ} (ha1 : a < 1)
    (hπ : P {ω | π ω 0 0 ∈ Set.Icc (0 : ℝ) a} = 1)
    (hlog : Integrable (fun ω ↦ Real.log (max 1 (η ω 0 : ℝ))) P) :
    P {ω | FrogSurvives (η ω) (L ω) (S ω)} = 0 := by
  let _ : IsProbabilityMeasure P := hgeom.isProbabilityMeasure
  have hae_Icc0 : ∀ᵐ ω ∂P, π ω 0 0 ∈ Set.Icc (0 : ℝ) a := by
    rw [ae_iff, show {ω | π ω 0 0 ∉ Set.Icc (0 : ℝ) a} =
        ((fun ω ↦ π ω 0 0) ⁻¹' Set.Icc (0 : ℝ) a)ᶜ from rfl,
      prob_compl_eq_one_sub ((hgeom.measurable_π 0 0) measurableSet_Icc)]
    change 1 - P {ω | π ω 0 0 ∈ Set.Icc (0 : ℝ) a} = 0
    rw [hπ, tsub_self]
  obtain ⟨ω₀, hIoc₀, hIcc₀⟩ := ((hgeom.ae_mem_Ioc_π 0 0).and hae_Icc0).exists
  have ha0 : 0 < a := hIoc₀.1.trans_le hIcc₀.2
  have hae_le : ∀ᵐ ω ∂P, ∀ x i, π ω x i ≤ a := by
    rw [ae_all_iff]; intro x; rw [ae_all_iff]; intro i
    have heq : P {ω | π ω x i ∈ Set.Icc (0 : ℝ) a} = 1 := by
      change P ((fun ω ↦ π ω x i) ⁻¹' Set.Icc 0 a) = 1
      rw [← Measure.map_apply (hgeom.measurable_π x i) measurableSet_Icc,
        (hgeom.identDistrib_π x i).map_eq,
        Measure.map_apply (hgeom.measurable_π 0 0) measurableSet_Icc]
      exact hπ
    have hae_xi : ∀ᵐ ω ∂P, π ω x i ∈ Set.Icc (0 : ℝ) a := by
      rw [ae_iff, show {ω | π ω x i ∉ Set.Icc (0 : ℝ) a} =
          ((fun ω ↦ π ω x i) ⁻¹' Set.Icc (0 : ℝ) a)ᶜ from rfl,
        prob_compl_eq_one_sub ((hgeom.measurable_π x i) measurableSet_Icc)]
      change 1 - P {ω | π ω x i ∈ Set.Icc (0 : ℝ) a} = 0
      rw [heq, tsub_self]
    exact hae_xi.mono fun _ h ↦ h.2
  exact geomFrog_extinction_of_ae_le hgeom ha0 ha1 hae_le hlog

/-- Equation (1.2) (`\label{eq:amp02}`, Alves–Machado–Popov 2002, Theorem 1.1): for a constant
subcritical survival parameter `p ∈ (0, 1)` (`P(π_{0,0} = p) = 1`) and `E[log(1 ∨ η_0)] < ∞`, the
frog model on `ℤ` dies out almost surely. -/
theorem geomFrog_const_extinction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} (hgeom : IsGeomFrogProcess P η L S π)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hπ : P {ω | π ω 0 0 = p} = 1)
    (hlog : Integrable (fun ω ↦ Real.log (max 1 (η ω 0 : ℝ))) P) :
    P {ω | FrogSurvives (η ω) (L ω) (S ω)} = 0 := by
  let _ : IsProbabilityMeasure P := hgeom.isProbabilityMeasure
  have hIcc : P {ω | π ω 0 0 ∈ Set.Icc (0 : ℝ) p} = 1 := by
    refine le_antisymm prob_le_one (hπ ▸ measure_mono fun ω (hω : π ω 0 0 = p) ↦ ?_)
    exact ⟨hω ▸ hp0.le, hω.le⟩
  exact geomFrog_extinction_of_prob_Icc_eq_one hgeom hp1 hIcc hlog

end Papers.arxiv_2503_09766
