module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuxia Chen, Sean Moushegian, Vahid Tarokh,
   Taposh Banerjee, "Score-Based Quickest Change Detection and Fault Identification for
   Multi-Stream Signals", arXiv:2511.03967 (v1), https://arxiv.org/abs/2511.03967. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.HyvarinenScore
public import Papers.arxiv_2511_03967.ConditionalSurvival
public import Papers.arxiv_2511_03967.Defs
public import Papers.arxiv_2511_03967.ProblemFormulation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2511_03967.DelayAnalysis
import Papers.arxiv_2511_03967.FalseAlarm
import Papers.arxiv_2511_03967.StrictPositivity

/-!
# Conditional Isolation Decomposition (`proof:prob_upperbound`, Steps 1–5)

This module formalizes the five division-free decomposition inequalities comprising Appendix B
(`proof:prob_upperbound`) of Chen, Moushegian, Tarokh, and Banerjee (`arXiv:2511.03967v1`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_03967.integrable_lowerBoundAux_clip`: integrability of `l_{ij}(Z; b)` for
  bounded `[0, b]`-valued `Z`.
- `Papers.arxiv_2511_03967.cond_measureReal_diagnosis_eq_le_channelStoppingTime`: Step 1.
- `Papers.arxiv_2511_03967.cond_expect_channelStoppingTime_sub_min_le`: Step 2.
- `Papers.arxiv_2511_03967.cond_expect_min_sub_nu_le`: Step 3 (`eq:ratio_a`).
- `Papers.arxiv_2511_03967.cond_expect_self_sub_nu_ge`: Step 4 (`eq:T_i_nu`) via Tonelli.
- `Papers.arxiv_2511_03967.cond_expect_lowerBoundAux_diff_le`: Step 5
  (`eq:l_ij_diff_a`–`eq:l_ij_diff_d`) via FTC and Fubini.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_03967

section Helpers

private lemma integrable_of_integral_exp_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hmgf : ∫ ω, Real.exp (Z ω) ∂P = 1) :
    Integrable (fun ω ↦ Real.exp (Z ω)) P := by
  by_contra hni; rw [integral_undef hni] at hmgf; norm_num at hmgf

private lemma ofReal_untopA_eq_toENNReal {t : WithTop ℕ} (ht : t ≠ ⊤) :
    ENNReal.ofReal (((t.untopA : ℕ) : ℝ)) = ENat.toENNReal t := by
  cases t with
  | top => exact absurd rfl ht
  | coe k => exact (ENNReal.ofReal_natCast k).trans (ENat.toENNReal_coe k).symm

private lemma cond_measureReal_eq_div {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {s : Set Ω} (hs : MeasurableSet s) (t : Set Ω) :
    (μ[|s]).real t = μ.real (s ∩ t) / μ.real s := by
  rw [measureReal_def, ProbabilityTheory.cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, div_eq_inv_mul]

private lemma measurable_untopA_real {α : Type*} [MeasurableSpace α] {τ : α → WithTop ℕ}
    (hτ : Measurable τ) : Measurable (fun a ↦ (((τ a).untopA : ℕ) : ℝ)) :=
  (measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopA : ℕ) : ℝ))).comp hτ

private lemma measurable_toENNReal {α : Type*} [MeasurableSpace α] {τ : α → WithTop ℕ}
    (hτ : Measurable τ) : Measurable (fun a ↦ ENat.toENNReal (τ a)) :=
  (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ

private lemma untopA_le_of_le {a b : WithTop ℕ} (h : a ≤ b) (hb : b ≠ ⊤) :
    a.untopA ≤ b.untopA := by
  cases b with
  | top => exact absurd rfl hb
  | coe n =>
    cases a with
    | top => exact absurd (top_le_iff.mp h) WithTop.coe_ne_top
    | coe m => exact WithTop.coe_le_coe.mp h

private lemma sub_untopA_le_of_le_add {a b : WithTop ℕ} {k : ℕ} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : a ≤ (k : WithTop ℕ) + b) :
    (((a.untopA : ℕ) : ℝ)) - (k : ℝ) ≤ ((b.untopA : ℕ) : ℝ) := by
  cases a with
  | top => exact absurd rfl ha
  | coe na =>
    cases b with
    | top => exact absurd rfl hb
    | coe nb =>
      change WithTop.some na ≤ (k : WithTop ℕ) + WithTop.some nb at h
      have h' : (na : WithTop ℕ) ≤ ((k + nb : ℕ) : WithTop ℕ) := by
        rw [Nat.cast_add]; exact h
      have hle : na ≤ k + nb := WithTop.coe_le_coe.mp h'
      change ((na : ℕ) : ℝ) - (k : ℝ) ≤ (nb : ℝ)
      exact_mod_cast (by omega : (na : ℤ) - k ≤ nb)

private lemma integrable_min_untopA {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ₁ τ₂ : Ω → WithTop ℕ} (hτ₁ : Measurable τ₁) (hτ₂ : Measurable τ₂)
    (hint₁ : Integrable (fun ω ↦ (((τ₁ ω).untopA : ℕ) : ℝ)) μ)
    (hae₁ : ∀ᵐ ω ∂μ, τ₁ ω ≠ ⊤) :
    Integrable (fun ω ↦ (((min (τ₁ ω) (τ₂ ω)).untopA : ℕ) : ℝ)) μ := by
  refine hint₁.mono (measurable_untopA_real (hτ₁.min hτ₂)).aestronglyMeasurable ?_
  filter_upwards [hae₁] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (untopA_le_of_le (min_le_left _ _) hω)

private def jointW : ℕ → (ℝ × (ℕ → ℝ)) → ℝ
  | 0, p => p.1
  | n + 1, p => max (jointW n p + p.2 n) 0

private lemma measurable_jointHeadStoppingTime (b : ℝ) :
    Measurable (fun p : ℝ × (ℕ → ℝ) ↦
      ENat.toENNReal (ProbabilityTheory.headCusumStoppingTime (fun t (u : ℕ → ℝ) ↦ u t)
        p.1 b p.2)) := by
  have hW_eq : ∀ n (p : ℝ × (ℕ → ℝ)),
      jointW n p = ProbabilityTheory.headCusumProcess (fun t (u : ℕ → ℝ) ↦ u t) p.1 n p.2 := by
    intro n p; induction n with
    | zero => simp only [jointW, ProbabilityTheory.headCusumProcess_zero]
    | succ n ih => simp only [jointW, ProbabilityTheory.headCusumProcess_succ, ih]
  have hW_meas : ∀ n, Measurable (jointW n) := by
    intro n; induction n with
    | zero => exact measurable_fst
    | succ n ih => exact (ih.add ((measurable_pi_apply n).comp measurable_snd)).max measurable_const
  let τ : ℝ × (ℕ → ℝ) → WithTop ℕ := fun p ↦
    ProbabilityTheory.headCusumStoppingTime (fun t (u : ℕ → ℝ) ↦ u t) p.1 b p.2
  have hle_meas : ∀ n : ℕ, MeasurableSet {p | τ p ≤ (n : WithTop ℕ)} := fun n ↦ by
    have heq : {p : ℝ × (ℕ → ℝ) | τ p ≤ (n : WithTop ℕ)} =
        ⋃ k ∈ Finset.Icc 1 n, {p | b ≤ jointW k p} := by
      ext p; simp only [Set.mem_ofPred_eq, mem_iUnion, Finset.mem_Icc, τ]
      rw [ProbabilityTheory.headCusumStoppingTime_le_iff]
      exact ⟨fun ⟨k, hk1, hkn, hbk⟩ ↦ ⟨k, ⟨hk1, hkn⟩, by rwa [hW_eq]⟩,
        fun ⟨k, ⟨hk1, hkn⟩, hbk⟩ ↦ ⟨k, hk1, hkn, by rwa [← hW_eq]⟩⟩
    rw [heq]
    exact Finset.measurableSet_biUnion (Finset.Icc 1 n) fun k _ ↦ (hW_meas k) measurableSet_Ici
  have hτ_meas : Measurable τ := by
    refine measurable_to_countable' fun t ↦ ?_
    cases t with
    | top =>
      have heq : τ ⁻¹' {⊤} = (⋃ n : ℕ, {p | τ p ≤ (n : WithTop ℕ)})ᶜ := by
        ext p; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion,
          Set.mem_ofPred_eq, not_exists, not_le]
        exact ⟨fun h n ↦ h ▸ WithTop.coe_lt_top n,
          fun h ↦ WithTop.eq_top_iff_forall_gt.mpr fun n ↦ h n⟩
      exact heq ▸ (MeasurableSet.iUnion hle_meas).compl
    | coe n =>
      cases n with
      | zero =>
        have heq : τ ⁻¹' {((0 : ℕ) : WithTop ℕ)} = ∅ := by
          ext p; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
          intro hp
          have h1 := ProbabilityTheory.one_le_headCusumStoppingTime
            (fun t (u : ℕ → ℝ) ↦ u t) p.1 b p.2
          change ((1 : ℕ) : WithTop ℕ) ≤ τ p at h1
          rw [hp] at h1; exact absurd (WithTop.coe_le_coe.mp h1) (by omega)
        exact heq ▸ MeasurableSet.empty
      | succ n =>
        have heq : τ ⁻¹' {((n + 1 : ℕ) : WithTop ℕ)} =
            {p | τ p ≤ ((n + 1 : ℕ) : WithTop ℕ)} \ {p | τ p ≤ (n : WithTop ℕ)} := by
          ext p
          simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq, not_le]
          refine ⟨fun hp ↦ ⟨hp.le, ?_⟩, fun ⟨hle, hlt⟩ ↦ ?_⟩
          · rw [hp]; exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)
          · have hne : τ p ≠ ⊤ := fun htop ↦ by
              rw [htop] at hle; exact not_le_of_gt (WithTop.coe_lt_top _) hle
            lift τ p to ℕ using hne with r hr
            have h1 : r ≤ n + 1 := WithTop.coe_le_coe.mp hle
            have h2 : n < r := WithTop.coe_lt_coe.mp hlt
            have : r = n + 1 := by omega
            subst this; rfl
        exact heq ▸ (hle_meas (n + 1)).diff (hle_meas n)
  exact measurable_toENNReal hτ_meas

private lemma headCusumStoppingTime_traj_eq {Ω : Type*} (Z : ℕ → Ω → ℝ) (u : Ω → ℕ → ℝ)
    (hu : ∀ t ω, u ω t = Z t ω) (x b : ℝ) (ω : Ω) :
    ProbabilityTheory.headCusumStoppingTime (fun t (v : ℕ → ℝ) ↦ v t) x b (u ω) =
      ProbabilityTheory.headCusumStoppingTime Z x b ω := by
  simp only [ProbabilityTheory.headCusumStoppingTime_def]
  congr 2; ext n; refine and_congr_right fun _ ↦ ?_
  have hp : ∀ r, ProbabilityTheory.headCusumProcess (fun t (v : ℕ → ℝ) ↦ v t) x r (u ω) =
      ProbabilityTheory.headCusumProcess Z x r ω := fun r ↦ by
    induction r with
    | zero => simp only [ProbabilityTheory.headCusumProcess_zero]
    | succ r ih => simp [ih, hu]
  rw [hp n]

end Helpers

section LowerBoundIntegrable

/-- Integrability of `lowerBoundAux f g lam X P_inf P_cp j i (Z ω) b` for `[0, b]`-bounded
measurable `Z` under any finite measure `μ`. -/
theorem integrable_lowerBoundAux_clip {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_inf : Measure Ω)
    (P_cp : ℕ → ι → Measure Ω) (j i : ι) {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ_i_pos : 0 < lam i * InformationTheory.fisherDivergence (f i) (g i))
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) {b : ℝ}
    (hZ0 : ∀ ω, 0 ≤ Z ω) (hZb : ∀ ω, Z ω ≤ b) :
    Integrable (fun ω ↦ lowerBoundAux f g lam X P_inf P_cp j i (Z ω) b) μ := by
  let L₀ : ℝ := headExpectedStoppingTime f g lam X P_cp j i 0 b
  let B_l : ℝ := (b + |supOvershoot f g lam X P_inf i + b|) /
      (lam i * InformationTheory.fisherDivergence (f i) (g i)) + |L₀|
  have hl_cont : Continuous (fun z : ℝ ↦ lowerBoundAux f g lam X P_inf P_cp j i z b) := by
    have hexp : Continuous (fun z : ℝ ↦ Real.exp (-(b - z))) :=
      Real.continuous_exp.comp (continuous_const.sub continuous_id).neg
    simp_rw [lowerBoundAux_def]
    exact ((continuous_id.sub (hexp.mul continuous_const)).div_const _).add
      ((continuous_const.sub hexp).mul continuous_const)
  refine Integrable.of_bound (hl_cont.measurable.comp hZ_meas).aestronglyMeasurable B_l
    (Eventually.of_forall fun ω ↦ ?_)
  have hexp_pos : 0 ≤ Real.exp (-(b - Z ω)) := (Real.exp_pos _).le
  have hexp_le1 : Real.exp (-(b - Z ω)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr (hZb ω)))
  have h1_le1 : |1 - Real.exp (-(b - Z ω))| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs, lowerBoundAux_def]
  calc |((Z ω - Real.exp (-(b - Z ω)) * (supOvershoot f g lam X P_inf i + b)) /
          (lam i * InformationTheory.fisherDivergence (f i) (g i))) +
        (1 - Real.exp (-(b - Z ω))) * L₀|
      ≤ |(Z ω - Real.exp (-(b - Z ω)) * (supOvershoot f g lam X P_inf i + b)) /
          (lam i * InformationTheory.fisherDivergence (f i) (g i))| +
        |(1 - Real.exp (-(b - Z ω))) * L₀| := abs_add_le _ _
    _ ≤ B_l := by
        refine add_le_add ?_ (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h1_le1)
        rw [abs_div, abs_of_pos hμ_i_pos]
        refine div_le_div_of_nonneg_right ?_ hμ_i_pos.le
        calc |Z ω - Real.exp (-(b - Z ω)) * (supOvershoot f g lam X P_inf i + b)|
            ≤ |Z ω| +
              |Real.exp (-(b - Z ω)) * (supOvershoot f g lam X P_inf i + b)| := abs_sub _ _
          _ = Z ω + Real.exp (-(b - Z ω)) * |supOvershoot f g lam X P_inf i + b| := by
              rw [abs_of_nonneg (hZ0 ω), abs_mul, abs_of_nonneg hexp_pos]
          _ ≤ b + 1 * |supOvershoot f g lam X P_inf i + b| :=
              add_le_add (hZb ω) (mul_le_mul_of_nonneg_right hexp_le1 (abs_nonneg _))
          _ = b + |supOvershoot f g lam X P_inf i + b| := by rw [one_mul]

end LowerBoundIntegrable

/-! ### Stepwise decomposition of Theorem 3 without division by zero -/

section Theorem3Decomposition

/-- Step 1 of `proof:prob_upperbound`: on `IsMinScusumDiagnosis`,
`P_{ν,j}(D = i ∣ T(b) > ν) ≤ P_{ν,j}(T_i(b) ≤ T_j(b) ∣ T(b) > ν)`. -/
theorem cond_measureReal_diagnosis_eq_le_channelStoppingTime
    {ι Ω : Type*} [Finite ι] [Nonempty ι] [MeasurableSpace Ω] {m : ℕ}
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} (P_cp : ℕ → ι → Measure Ω)
    (ν : ℕ) (i j : ι) (b : ℝ) {D : Ω → ι}
    (hD : IsMinScusumDiagnosis f g lam X b D) :
    ((P_cp ν j)[|{ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}]).real
        {ω | D ω = i} ≤
      ((P_cp ν j)[|{ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}]).real
        {ω | channelStoppingTime f g lam X i b ω ≤ channelStoppingTime f g lam X j b ω} := by
  refine measureReal_mono fun ω hDi ↦ ?_
  by_cases htop : minScusumStoppingTime f g lam X b ω = ⊤
  · have hTi : channelStoppingTime f g lam X i b ω = ⊤ :=
      top_le_iff.mp (htop ▸ minScusumStoppingTime_le_channelStoppingTime f g lam X i b ω)
    have hTj : channelStoppingTime f g lam X j b ω = ⊤ :=
      top_le_iff.mp (htop ▸ minScusumStoppingTime_le_channelStoppingTime f g lam X j b ω)
    change channelStoppingTime f g lam X i b ω ≤ channelStoppingTime f g lam X j b ω
    rw [hTi, hTj]
  · exact hD.channelStoppingTime_le_of_eq htop hDi j

/-- Step 2 of `proof:prob_upperbound` without division by `P_{ν,j}(T_i > T_j ∣ T > ν)`:
`E_{ν,j}[T_i - T_j ∧ T_i ∣ T > ν] ≤ P_{ν,j}(T_j < T_i ∣ T > ν) * L_{ij}(0; b)`. -/
theorem cond_expect_channelStoppingTime_sub_min_le
    {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {i j : ι} (hij : i ≠ j)
    (hff_i : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg_i : InformationTheory.HasHyvarinenRegularity (f i) (g i))
    (hDF_i : 0 < InformationTheory.fisherDivergence (f i) (g i)) (hlam_i : 0 < lam i)
    (hmgf_i : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1)
    (hgf_j : InformationTheory.HasHyvarinenRegularity (g j) (f j))
    (hgg_j : InformationTheory.HasHyvarinenRegularity (g j) (g j))
    (hDF_j : 0 < InformationTheory.fisherDivergence (g j) (f j)) (hlam_j : 0 < lam j)
    {b : ℝ} (hb : 0 < b) (ν : ℕ) :
    ∫ ω, (((channelStoppingTime f g lam X i b ω).untopA : ℕ) : ℝ) -
        (((min (channelStoppingTime f g lam X j b ω)
          (channelStoppingTime f g lam X i b ω)).untopA : ℕ) : ℝ)
      ∂((P_cp ν j)[|{ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}]) ≤
      ((P_cp ν j)[|{ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}]).real
          {ω | channelStoppingTime f g lam X j b ω < channelStoppingTime f g lam X i b ω} *
        headExpectedStoppingTime f g lam X P_cp j i 0 b := by
  have := hM.prob_cp ν j; have := hM.prob_postChange j
  let Pνj := P_cp ν j
  let S : Set Ω := {ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}
  by_cases hS0 : Pνj S = 0
  · rw [cond_eq_zero_of_meas_eq_zero hS0, integral_zero_measure]
    simp only [measureReal_def, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, zero_mul,
      le_refl]
  · have : Nonempty ι := ⟨i⟩
    have hS_fil : MeasurableSet[obsFiltration X hM.measurable_obs ν] S :=
      (isStoppingTime_minScusumStoppingTime f g lam X hM.measurable_obs b).measurableSet_gt ν
    have hS_meas : MeasurableSet S := (obsFiltration X hM.measurable_obs).le ν _ hS_fil
    have hS_pos_real : 0 < Pνj.real S := by
      rw [measureReal_def, ENNReal.toReal_pos_iff]
      exact ⟨pos_iff_ne_zero.mpr hS0, measure_lt_top _ _⟩
    have hTi_st := isStoppingTime_channelStoppingTime f g lam X hM.measurable_obs i b
    have hTj_st := isStoppingTime_channelStoppingTime f g lam X hM.measurable_obs j b
    have hfin_i := lintegral_channelStoppingTime_cp_ne_top_of_ne
      hM hij hff_i hfg_i hDF_i hlam_i hmgf_i hb ν
    have hfin_j := lintegral_channelStoppingTime_cp_self_ne_top hM hgf_j hgg_j hlam_j hDF_j hb ν
    have hint_i := (integrable_untopA_of_lintegral_ne_top hTi_st hfin_i).1
    have hint_j := (integrable_untopA_of_lintegral_ne_top hTj_st hfin_j).1
    have hae_fin_i := hTi_st.ae_ne_top_of_lintegral_toENNReal_ne_top hfin_i
    have hae_fin_j := hTj_st.ae_ne_top_of_lintegral_toENNReal_ne_top hfin_j
    let φ : Ω → ℝ := fun ω ↦ (((channelStoppingTime f g lam X i b ω).untopA : ℕ) : ℝ) -
      (((min (channelStoppingTime f g lam X j b ω)
        (channelStoppingTime f g lam X i b ω)).untopA : ℕ) : ℝ)
    have hint_φ : Integrable φ Pνj :=
      hint_i.sub (integrable_min_untopA hTj_st.measurable' hTi_st.measurable' hint_j hae_fin_j)
    let E_lt : Set Ω := S ∩ {ω | channelStoppingTime f g lam X j b ω <
      channelStoppingTime f g lam X i b ω}
    have hE_lt_meas : MeasurableSet E_lt :=
      hS_meas.inter (measurableSet_lt hTj_st.measurable' hTi_st.measurable')
    have hφ_eq_E : ∫ ω in S, φ ω ∂Pνj = ∫ ω in E_lt, φ ω ∂Pνj := by
      rw [← integral_indicator hS_meas, ← integral_indicator hE_lt_meas]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hSω : ω ∈ S
      · by_cases hlt : channelStoppingTime f g lam X j b ω < channelStoppingTime f g lam X i b ω
        · simp [E_lt, hSω, hlt]
        · have hmin : min (channelStoppingTime f g lam X j b ω)
              (channelStoppingTime f g lam X i b ω) = channelStoppingTime f g lam X i b ω :=
            min_eq_right (not_lt.mp hlt)
          simp [E_lt, hSω, hlt, φ, hmin]
      · simp [E_lt, hSω]
    let A : ℕ → Set Ω := fun k ↦ S ∩ {ω | channelStoppingTime f g lam X j b ω = (k : WithTop ℕ) ∧
      (k : WithTop ℕ) < channelStoppingTime f g lam X i b ω}
    have hA_empty : ∀ {k}, k < ν → A k = ∅ := fun {k} hk ↦ by
      ext ω
      simp only [A, mem_inter_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hSω hjk _
      have h1 : (ν : WithTop ℕ) < channelStoppingTime f g lam X j b ω :=
        lt_of_lt_of_le hSω (minScusumStoppingTime_le_channelStoppingTime f g lam X j b ω)
      rw [hjk] at h1; exact not_lt.mpr (WithTop.coe_lt_coe.mp h1).le hk
    have hA_fil : ∀ k, MeasurableSet[obsFiltration X hM.measurable_obs k] (A k) := fun k ↦ by
      by_cases hk : ν ≤ k
      · exact ((obsFiltration X hM.measurable_obs).mono hk _ hS_fil).inter
          ((hTj_st.measurableSet_eq k).inter (hTi_st.measurableSet_gt k))
      · rw [hA_empty (not_le.mp hk)]
        exact @MeasurableSet.empty _ (obsFiltration X hM.measurable_obs k)
    have hA_meas : ∀ k, MeasurableSet (A k) :=
      fun k ↦ (obsFiltration X hM.measurable_obs).le k _ (hA_fil k)
    have hA_disj : Pairwise (Disjoint on A) := fun m n hmn ↦
      Set.disjoint_left.mpr fun ω hm hn ↦ hmn (WithTop.coe_inj.mp (hm.2.1.symm.trans hn.2.1))
    have hUnion_ae : (⋃ k : ℕ, A k : Set Ω) =ᵐ[Pνj] E_lt := by
      filter_upwards [hae_fin_j] with ω hω
      simp only [mem_iUnion, A, E_lt, mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨k, hSω, hjk, hki⟩ ↦ ⟨hSω, hjk ▸ hki⟩, fun ⟨hSω, hji⟩ ↦ ?_⟩
      lift channelStoppingTime f g lam X j b ω to ℕ using hω with k hk
      exact ⟨k, hSω, rfl, hji⟩
    have hsum_lhs : HasSum (fun k : ℕ ↦ ∫ ω in A k, φ ω ∂Pνj) (∫ ω in E_lt, φ ω ∂Pνj) := by
      have hs := hasSum_integral_iUnion hA_meas hA_disj hint_φ.integrableOn
      rwa [setIntegral_congr_set hUnion_ae] at hs
    have hsum_rhs : HasSum (fun k : ℕ ↦ Pνj.real (A k) *
        headExpectedStoppingTime f g lam X P_cp j i 0 b)
        (Pνj.real E_lt * headExpectedStoppingTime f g lam X P_cp j i 0 b) := by
      have hs := (hasSum_integral_iUnion hA_meas hA_disj
        (integrable_const (μ := Pνj) (1 : ℝ)).integrableOn).mul_right
        (headExpectedStoppingTime f g lam X P_cp j i 0 b)
      rw [setIntegral_congr_set hUnion_ae, setIntegral_const, smul_eq_mul, mul_one] at hs
      exact hs.congr_fun fun k ↦ by rw [setIntegral_const (μ := Pνj), smul_eq_mul, mul_one]
    have hfin_post_i : ∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X i b ω)
        ∂(postChangeMeasure P_cp j) ≠ ⊤ := by
      rw [← headChannelStoppingTime_zero_headStart_of_pos f g lam X i hb]
      exact lintegral_headChannelStoppingTime_ne_top_postChange_of_ne
        hM hij hff_i hfg_i hDF_i hlam_i hmgf_i 0 b
    have hint_post_i := (integrable_untopA_of_lintegral_ne_top hTi_st hfin_post_i).1
    have hL0_eq := headExpectedStoppingTime_zero f g lam X P_cp j i hb
    have hstep : ∀ k : ℕ, ∫ ω in A k, φ ω ∂Pνj ≤
        Pνj.real (A k) * headExpectedStoppingTime f g lam X P_cp j i 0 b := fun k ↦ by
      rcases lt_or_ge k ν with hk_lt | hνk
      · simp [hA_empty hk_lt]
      · obtain ⟨hint_ψ, hae_fin_sh, hsplit⟩ :=
          shift_channelStoppingTime_props hM hνk j i b hfin_post_i hint_post_i
        have hpt_le : ∫ ω in A k, φ ω ∂Pνj ≤ ∫ ω in A k,
            (((channelStoppingTime f g lam (fun r t ω' ↦ X r (k + t) ω') i b ω).untopA : ℕ) :
              ℝ) ∂Pνj := by
          refine setIntegral_mono_ae_restrict hint_φ.integrableOn hint_ψ.integrableOn ?_
          change ∀ᵐ ω ∂(Pνj.restrict (A k)), _
          rw [ae_restrict_iff' (hA_meas k)]
          filter_upwards [hae_fin_i, hae_fin_sh] with ω hfi hfsh hAω
          rcases hAω with ⟨_, hjk, hki⟩
          have hmin_eq : min (channelStoppingTime f g lam X j b ω)
              (channelStoppingTime f g lam X i b ω) = (k : WithTop ℕ) :=
            (min_eq_left (hjk.symm ▸ hki.le)).trans hjk
          have h_untop_min : (min (channelStoppingTime f g lam X j b ω)
              (channelStoppingTime f g lam X i b ω)).untopA = k := by
            rw [hmin_eq]; rfl
          dsimp only [φ]; rw [h_untop_min]
          exact sub_untopA_le_of_le_add hfi hfsh
            (channelStoppingTime_le_add_shift f g lam X i hb k ω)
        exact hpt_le.trans_eq ((hsplit (hA_fil k)).trans (by rw [← hL0_eq]))
    have hE_bound : ∫ ω in E_lt, φ ω ∂Pνj ≤
        Pνj.real E_lt * headExpectedStoppingTime f g lam X P_cp j i 0 b :=
      hsum_lhs.tsum_eq ▸ hsum_rhs.tsum_eq ▸
        hsum_lhs.summable.tsum_le_tsum hstep hsum_rhs.summable
    have hcond_lhs : ∫ ω, φ ω ∂(Pνj[|S]) = (Pνj.real S)⁻¹ * ∫ ω in S, φ ω ∂Pνj := by
      rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
        ← measureReal_def]
    rw [hcond_lhs, hφ_eq_E, cond_measureReal_eq_div Pνj hS_meas, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hE_bound (inv_nonneg.mpr hS_pos_real.le)

/-- Step 3 of `proof:prob_upperbound` (`eq:ratio_a`):
`E_{ν,j}[(T_j ∧ T_i) - ν ∣ T > ν] ≤ E_j[T_j]`. -/
theorem cond_expect_min_sub_nu_le
    {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) (i j : ι)
    (hgf_j : InformationTheory.HasHyvarinenRegularity (g j) (f j))
    (hgg_j : InformationTheory.HasHyvarinenRegularity (g j) (g j))
    (hDF_j : 0 < InformationTheory.fisherDivergence (g j) (f j)) (hlam_j : 0 < lam j)
    {b : ℝ} (hb : 0 < b) (ν : ℕ) :
    ∫ ω, (((min (channelStoppingTime f g lam X j b ω)
        (channelStoppingTime f g lam X i b ω)).untopA : ℕ) : ℝ) - (ν : ℝ)
      ∂((P_cp ν j)[|{ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}]) ≤
      ∫ ω, (((channelStoppingTime f g lam X j b ω).untopA : ℕ) : ℝ)
        ∂(postChangeMeasure P_cp j) := by
  have := hM.prob_cp ν j; have := hM.prob_postChange j
  let Pνj := P_cp ν j
  let S : Set Ω := {ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}
  by_cases hS0 : Pνj S = 0
  · rw [cond_eq_zero_of_meas_eq_zero hS0, integral_zero_measure]
    exact integral_nonneg fun _ ↦ Nat.cast_nonneg _
  · have : Nonempty ι := ⟨j⟩
    have hS_fil : MeasurableSet[obsFiltration X hM.measurable_obs ν] S :=
      (isStoppingTime_minScusumStoppingTime f g lam X hM.measurable_obs b).measurableSet_gt ν
    have hS_meas : MeasurableSet S := (obsFiltration X hM.measurable_obs).le ν _ hS_fil
    have hS_pos_real : 0 < Pνj.real S := by
      rw [measureReal_def, ENNReal.toReal_pos_iff]
      exact ⟨pos_iff_ne_zero.mpr hS0, measure_lt_top _ _⟩
    have hTi_st := isStoppingTime_channelStoppingTime f g lam X hM.measurable_obs i b
    have hTj_st := isStoppingTime_channelStoppingTime f g lam X hM.measurable_obs j b
    have hfin_j := lintegral_channelStoppingTime_cp_self_ne_top hM hgf_j hgg_j hlam_j hDF_j hb ν
    have hae_fin_j := hTj_st.ae_ne_top_of_lintegral_toENNReal_ne_top hfin_j
    have hfin_post_j := lintegral_channelStoppingTime_postChange_self_ne_top hM hgf_j hgg_j hlam_j
      hDF_j b
    have hint_post_j := integrable_untopA_channelStoppingTime_postChange_self
      hM hgf_j hgg_j hlam_j hDF_j b
    obtain ⟨hint_ψ, hae_fin_sh, hsplit⟩ :=
      shift_channelStoppingTime_props hM le_rfl j j b hfin_post_j hint_post_j
    have hint_j := (integrable_untopA_of_lintegral_ne_top hTj_st hfin_j).1
    have hint_min := integrable_min_untopA hTj_st.measurable' hTi_st.measurable' hint_j hae_fin_j
    have hpt : ∫ ω in S, ((((min (channelStoppingTime f g lam X j b ω)
          (channelStoppingTime f g lam X i b ω)).untopA : ℕ) : ℝ) - (ν : ℝ)) ∂Pνj ≤
        ∫ ω in S, (((channelStoppingTime f g lam (fun r t ω' ↦ X r (ν + t) ω') j b
          ω).untopA : ℕ) : ℝ) ∂Pνj := by
      refine setIntegral_mono_ae_restrict (hint_min.sub (integrable_const _)).integrableOn
        hint_ψ.integrableOn ?_
      change ∀ᵐ ω ∂(Pνj.restrict S), _
      rw [ae_restrict_iff' hS_meas]
      filter_upwards [hae_fin_j, hae_fin_sh] with ω hfj hfsh _
      have hmin_ne : min (channelStoppingTime f g lam X j b ω)
          (channelStoppingTime f g lam X i b ω) ≠ ⊤ :=
        ne_top_of_le_ne_top hfj (min_le_left _ _)
      exact sub_untopA_le_of_le_add hmin_ne hfsh
        ((min_le_left _ _).trans (channelStoppingTime_le_add_shift f g lam X j hb ν ω))
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← measureReal_def]
    calc (Pνj.real S)⁻¹ * ∫ ω in S, _ ∂Pνj
        ≤ (Pνj.real S)⁻¹ * (Pνj.real S * ∫ ω, _ ∂(postChangeMeasure P_cp j)) :=
          mul_le_mul_of_nonneg_left (hpt.trans_eq (hsplit hS_fil)) (inv_nonneg.mpr hS_pos_real.le)
      _ = _ := inv_mul_cancel_left₀ hS_pos_real.ne' _

/-- Step 4 of `proof:prob_upperbound` (`eq:T_i_nu`) via Tonelli `lintegral_prod`:
`E_∞[L_{ij}(Z_i(ν) ∧ b; b) ∣ T > ν] ≤ E_{ν,j}[T_i - ν ∣ T > ν]`. -/
theorem cond_expect_self_sub_nu_ge
    {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {i j : ι} (hij : i ≠ j)
    (hff_i : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg_i : InformationTheory.HasHyvarinenRegularity (f i) (g i))
    (hDF_i : 0 < InformationTheory.fisherDivergence (f i) (g i)) (hlam_i : 0 < lam i)
    (hmgf_i : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1)
    {b : ℝ} (hb : 0 < b) (ν : ℕ) :
    ∫ ω, headExpectedStoppingTime f g lam X P_cp j i
        (min (channelScusum f g lam X i ν ω) b) b
      ∂((P_inf)[|{ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}]) ≤
      ∫ ω, (((channelStoppingTime f g lam X i b ω).untopA : ℕ) : ℝ) - (ν : ℝ)
        ∂((P_cp ν j)[|{ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}]) := by
  have := hM.prob_inf; have := hM.prob_cp ν j; have := hM.prob_postChange j
  let Pνj := P_cp ν j
  let Pj := postChangeMeasure P_cp j
  let S : Set Ω := {ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}
  have : Nonempty ι := ⟨i⟩
  have hS_fil : MeasurableSet[obsFiltration X hM.measurable_obs ν] S :=
    (isStoppingTime_minScusumStoppingTime f g lam X hM.measurable_obs b).measurableSet_gt ν
  have hS_eq : Pνj S = P_inf S := hM.measure_eq_on_obsFiltration ν j hS_fil
  by_cases hS0 : P_inf S = 0
  · have hS0' : Pνj S = 0 := hS_eq.trans hS0
    rw [cond_eq_zero_of_meas_eq_zero hS0, cond_eq_zero_of_meas_eq_zero hS0',
      integral_zero_measure, integral_zero_measure]
  · have hS_meas : MeasurableSet S := (obsFiltration X hM.measurable_obs).le ν _ hS_fil
    let Zclip : Ω → ℝ := fun ω ↦ min (channelScusum f g lam X i ν ω) b
    have hZ_fil : Measurable[obsFiltration X hM.measurable_obs ν] (channelScusum f g lam X i ν) :=
      (stronglyAdapted_channelScusum f g lam X hM.measurable_obs i ν).measurable
    have hZclip_fil : Measurable[obsFiltration X hM.measurable_obs ν] Zclip :=
      hZ_fil.min measurable_const
    have hL_anti : Antitone (fun x : ℝ ↦ headExpectedStoppingTime f g lam X P_cp j i x b) :=
      fun _ _ hxy ↦ headExpectedStoppingTime_antitone hM hij hff_i hfg_i hDF_i hlam_i hmgf_i hxy b
    let φ : Ω → ℝ := fun ω ↦ headExpectedStoppingTime f g lam X P_cp j i (Zclip ω) b
    have hφ_fil : Measurable[obsFiltration X hM.measurable_obs ν] φ :=
      hL_anti.measurable.comp hZclip_fil
    have hφ_meas : Measurable φ := hφ_fil.mono ((obsFiltration X hM.measurable_obs).le ν) le_rfl
    have hφ_nn : ∀ ω, 0 ≤ φ ω := fun ω ↦ headExpectedStoppingTime_nonneg _ _ _ _ _ _ _ _ _
    have htrim_eq : ∫ ω in S, φ ω ∂P_inf = ∫ ω in S, φ ω ∂Pνj := by
      have h1 := integral_eq_lintegral_of_nonneg_ae (μ := P_inf.restrict S)
        (ae_restrict_of_ae (Eventually.of_forall hφ_nn)) hφ_meas.aestronglyMeasurable
      have h2 := integral_eq_lintegral_of_nonneg_ae (μ := Pνj.restrict S)
        (ae_restrict_of_ae (Eventually.of_forall hφ_nn)) hφ_meas.aestronglyMeasurable
      have htr : ∫⁻ ω in S, ENNReal.ofReal (φ ω) ∂P_inf =
          ∫⁻ ω in S, ENNReal.ofReal (φ ω) ∂Pνj := by
        rw [← setLIntegral_trim ((obsFiltration X hM.measurable_obs).le ν)
            hφ_fil.ennreal_ofReal hS_fil,
          ← hM.trim_obsFiltration_eq ν j,
          setLIntegral_trim ((obsFiltration X hM.measurable_obs).le ν)
            hφ_fil.ennreal_ofReal hS_fil]
      rw [h1, h2, htr]
    let U_traj : Ω → (ℕ → ℝ) := fun ω t ↦ channelIncrement f g lam X i (ν + t) ω
    let X_sh := fun c t ω ↦ X c (ν + t) ω
    have hch_inc_meas : ∀ s, Measurable (channelIncrement f g lam X i s) := fun s ↦ by
      have heq : channelIncrement f g lam X i s = scusumIncrement f g lam i ∘ X i s := by
        ext ω; simp [channelIncrement_apply]
      rw [heq]; exact (measurable_scusumIncrement f g lam i).comp (hM.measurable_obs i s)
    have hU_comap : Measurable[MeasurableSpace.comap (fun ω t c ↦ X c (ν + t) ω) inferInstance]
        U_traj := by
      have heq : U_traj = (fun (u : ℕ → ι → EuclideanSpace ℝ (Fin m)) t ↦
          scusumIncrement f g lam i (u t i)) ∘ (fun ω t c ↦ X c (ν + t) ω) := by
        ext ω t; simp [U_traj, channelIncrement_apply]
      rw [heq]
      refine (measurable_pi_iff.mpr fun t ↦ (measurable_scusumIncrement f g lam i).comp
        ((measurable_pi_apply i).comp (measurable_pi_apply t))).comp (comap_measurable _)
    have hU_meas : Measurable U_traj := measurable_pi_iff.mpr fun t ↦ hch_inc_meas (ν + t)
    have hZclip_meas : Measurable Zclip :=
      hZclip_fil.mono ((obsFiltration X hM.measurable_obs).le ν) le_rfl
    have : IsFiniteMeasure (Pνj.restrict S) := inferInstance
    have hprod_law : ((Pνj.restrict S).map (fun ω ↦ (Zclip ω, U_traj ω))) =
        ((Pνj.restrict S).map Zclip).prod (Pνj.map U_traj) := by
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      rw [Measure.map_apply (hZclip_meas.prodMk hU_meas) (hs.prod ht),
        Measure.map_apply hZclip_meas hs, Measure.map_apply hU_meas ht,
        Measure.restrict_apply' hS_meas, Measure.restrict_apply' hS_meas]
      have hinter : (fun ω ↦ (Zclip ω, U_traj ω)) ⁻¹' (s ×ˢ t) ∩ S =
          (S ∩ Zclip ⁻¹' s) ∩ U_traj ⁻¹' t := by
        ext ω; simp only [mem_inter_iff, mem_preimage, mem_prod]; tauto
      rw [hinter, Set.inter_comm (Zclip ⁻¹' s) S]
      exact (Indep_iff _ _ Pνj).mp (hM.indep_obsFiltration_shiftedTrajectory ν j)
        (S ∩ Zclip ⁻¹' s) (U_traj ⁻¹' t) (hS_fil.inter (hZclip_fil hs)) (hU_comap ht)
    let F : ℝ × (ℕ → ℝ) → ℝ≥0∞ := fun p ↦ ENat.toENNReal
      (ProbabilityTheory.headCusumStoppingTime (fun t (u : ℕ → ℝ) ↦ u t) p.1 b p.2)
    have hF_meas : Measurable F := measurable_jointHeadStoppingTime b
    have hF_eq : ∀ ω, F (Zclip ω, U_traj ω) = ENat.toENNReal
        (headChannelStoppingTime f g lam X_sh i (Zclip ω) b ω) := fun ω ↦ by
      dsimp only [F]; rw [headChannelStoppingTime_def]
      exact congrArg ENat.toENNReal (headCusumStoppingTime_traj_eq (channelIncrement f g lam X_sh i)
        U_traj (fun t ω' ↦ by simp [U_traj, X_sh, channelIncrement_apply]) (Zclip ω) b ω)
    have hU_map : Pνj.map U_traj = Pj.map (fun ω t ↦ channelIncrement f g lam X i t ω) := by
      have hid_tr := hM.identDistrib_shiftedTrajectory_postChange ν j
      let Ψ : (ℕ → ι → EuclideanSpace ℝ (Fin m)) → (ℕ → ℝ) :=
        fun u t ↦ scusumIncrement f g lam i (u t i)
      have hΨ_meas : Measurable Ψ := measurable_pi_iff.mpr fun t ↦
        (measurable_scusumIncrement f g lam i).comp ((measurable_pi_apply i).comp
          (measurable_pi_apply t))
      have hU1 : U_traj = Ψ ∘ fun ω t c ↦ X c (ν + t) ω := by
        ext ω t; simp [U_traj, Ψ, channelIncrement_apply]
      have hU2 : (fun ω t ↦ channelIncrement f g lam X i t ω) = Ψ ∘ fun ω t c ↦ X c t ω := by
        ext ω t; simp [Ψ, channelIncrement_apply]
      rw [hU1, hU2]; exact (hid_tr.comp hΨ_meas).map_eq
    have htonelli : ∫⁻ ω in S, ENat.toENNReal
          (headChannelStoppingTime f g lam X_sh i (Zclip ω) b ω) ∂Pνj =
        ∫⁻ ω in S, ENNReal.ofReal (φ ω) ∂Pνj := by
      calc ∫⁻ ω in S, ENat.toENNReal
            (headChannelStoppingTime f g lam X_sh i (Zclip ω) b ω) ∂Pνj
          = ∫⁻ ω in S, F (Zclip ω, U_traj ω) ∂Pνj := lintegral_congr fun ω ↦ (hF_eq ω).symm
        _ = ∫⁻ p, F p ∂((Pνj.restrict S).map (fun ω ↦ (Zclip ω, U_traj ω))) :=
            (lintegral_map hF_meas (hZclip_meas.prodMk hU_meas)).symm
        _ = ∫⁻ p, F p ∂(((Pνj.restrict S).map Zclip).prod (Pνj.map U_traj)) := by rw [hprod_law]
        _ = ∫⁻ x, (∫⁻ u, F (x, u) ∂(Pνj.map U_traj)) ∂((Pνj.restrict S).map Zclip) :=
            MeasureTheory.lintegral_prod F hF_meas.aemeasurable
        _ = ∫⁻ ω in S, (∫⁻ u, F (Zclip ω, u) ∂(Pνj.map U_traj)) ∂Pνj :=
            lintegral_map (Measurable.lintegral_prod_right' hF_meas) hZclip_meas
        _ = ∫⁻ ω in S, ENNReal.ofReal (φ ω) ∂Pνj := by
            refine setLIntegral_congr_fun hS_meas fun ω _ ↦ ?_
            have hF_x : Measurable (fun u ↦ F (Zclip ω, u)) :=
              hF_meas.comp (measurable_const.prodMk measurable_id)
            rw [hU_map, lintegral_map hF_x (measurable_pi_iff.mpr hch_inc_meas)]
            have hFu : (fun ω' ↦ F (Zclip ω, fun t ↦ channelIncrement f g lam X i t ω')) =
                fun ω' ↦ ENat.toENNReal (headChannelStoppingTime f g lam X i (Zclip ω) b ω') := by
              ext ω'; dsimp only [F]; rw [headChannelStoppingTime_def]
              exact congrArg ENat.toENNReal (headCusumStoppingTime_traj_eq
                (channelIncrement f g lam X i) (fun ω' t ↦ channelIncrement f g lam X i t ω')
                (fun _ _ ↦ rfl) (Zclip ω) b ω')
            rw [hFu]
            have hfin_x := lintegral_headChannelStoppingTime_ne_top_postChange_of_ne
              hM hij hff_i hfg_i hDF_i hlam_i hmgf_i (Zclip ω) b
            rw [headChannelStoppingTime_def] at hfin_x
            have hZ_sm : ∀ t, StronglyMeasurable[prefixFiltration (channelIncrement f g lam X i)
                hch_inc_meas (t + 1)] (channelIncrement f g lam X i t) := fun t ↦
              (measurable_prefixFiltration_succ _ _ t).stronglyMeasurable
            have hst := ProbabilityTheory.isStoppingTime_headCusumStoppingTime hZ_sm (Zclip ω) b
            have heq := (integrable_untopA_of_lintegral_ne_top (P := Pj) hst hfin_x).2
            dsimp only [φ]
            rw [headExpectedStoppingTime_def, headChannelStoppingTime_def]
            exact heq.symm
    have hTi_st := isStoppingTime_channelStoppingTime f g lam X hM.measurable_obs i b
    have hfin_i := lintegral_channelStoppingTime_cp_ne_top_of_ne
      hM hij hff_i hfg_i hDF_i hlam_i hmgf_i hb ν
    have hae_fin_i := hTi_st.ae_ne_top_of_lintegral_toENNReal_ne_top hfin_i
    have hint_i := (integrable_untopA_of_lintegral_ne_top hTi_st hfin_i).1
    have hadd_enn : ∫⁻ ω in S, ENNReal.ofReal (φ ω) ∂Pνj + (ν : ℝ≥0∞) * Pνj S =
        ∫⁻ ω in S, ENNReal.ofReal
          ((((channelStoppingTime f g lam X i b ω).untopA : ℕ) : ℝ)) ∂Pνj := by
      rw [← htonelli, ← setLIntegral_const (μ := Pνj) S (ν : ℝ≥0∞),
        ← lintegral_add_right _ measurable_const]
      refine lintegral_congr_ae ?_
      change ∀ᵐ ω ∂(Pνj.restrict S), _
      rw [ae_restrict_iff' hS_meas]
      filter_upwards [hae_fin_i] with ω hfi hSω
      have h1 : (ν : WithTop ℕ) < channelStoppingTime f g lam X i b ω :=
        lt_of_lt_of_le hSω (minScusumStoppingTime_le_channelStoppingTime f g lam X i b ω)
      have hZ_lt := channelScusum_lt_of_lt_channelStoppingTime hb h1
      have hadd := channelStoppingTime_eq_add_shift hb h1
      rw [← min_eq_left hZ_lt.le] at hadd
      have h_enn : ENat.toENNReal (channelStoppingTime f g lam X i b ω) =
          ENat.toENNReal (headChannelStoppingTime f g lam X_sh i (Zclip ω) b ω) +
            (ν : ℝ≥0∞) := by
        rw [hadd]
        exact (ENat.toENNReal_add (ν : WithTop ℕ) _).trans
          ((congrArg (· + _) (ENat.toENNReal_coe ν)).trans (add_comm _ _))
      exact ((ofReal_untopA_eq_toENNReal hfi).trans h_enn).symm
    have hfin_Ti_S : ∫⁻ ω in S, ENNReal.ofReal
        ((((channelStoppingTime f g lam X i b ω).untopA : ℕ) : ℝ)) ∂Pνj ≠ ⊤ := by
      have hof_eq : ∫⁻ ω, ENNReal.ofReal
            ((((channelStoppingTime f g lam X i b ω).untopA : ℕ) : ℝ)) ∂Pνj =
          ∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X i b ω) ∂Pνj :=
        lintegral_congr_ae (hae_fin_i.mono fun _ ↦ ofReal_untopA_eq_toENNReal)
      exact ne_top_of_le_ne_top (hof_eq.symm ▸ hfin_i) (setLIntegral_le_lintegral _ _)
    have hfin_φ_S : ∫⁻ ω in S, ENNReal.ofReal (φ ω) ∂Pνj ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_Ti_S (hadd_enn ▸ le_self_add)
    have hadd_real : ∫ ω in S, φ ω ∂Pνj + (ν : ℝ) * Pνj.real S =
        ∫ ω in S, (((channelStoppingTime f g lam X i b ω).untopA : ℕ) : ℝ) ∂Pνj := by
      have h1 := integral_eq_lintegral_of_nonneg_ae (μ := Pνj.restrict S)
        (ae_restrict_of_ae (Eventually.of_forall hφ_nn)) hφ_meas.aestronglyMeasurable
      have h2 := integral_eq_lintegral_of_nonneg_ae (μ := Pνj.restrict S)
        (ae_restrict_of_ae (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _))
        hint_i.integrableOn.aestronglyMeasurable
      rw [h1, h2, ← hadd_enn, ENNReal.toReal_add hfin_φ_S
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top ν) (measure_ne_top Pνj S)),
        ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def]
    have hsub_real : ∫ ω in S, φ ω ∂Pνj =
        ∫ ω in S, ((((channelStoppingTime f g lam X i b ω).untopA : ℕ) : ℝ) - (ν : ℝ)) ∂Pνj := by
      rw [integral_sub hint_i.integrableOn (integrable_const (ν : ℝ)).integrableOn,
        setIntegral_const, smul_eq_mul, mul_comm (Pνj.real S)]
      linarith
    have hcond_inf : ∫ ω, φ ω ∂((P_inf)[|S]) = (P_inf.real S)⁻¹ * ∫ ω in S, φ ω ∂P_inf := by
      rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
        ← measureReal_def]
    have hcond_cp : ∫ ω, ((((channelStoppingTime f g lam X i b ω).untopA : ℕ) : ℝ) - (ν : ℝ))
        ∂(Pνj[|S]) = (Pνj.real S)⁻¹ * ∫ ω in S,
          ((((channelStoppingTime f g lam X i b ω).untopA : ℕ) : ℝ) - (ν : ℝ)) ∂Pνj := by
      rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
        ← measureReal_def]
    rw [hcond_inf, hcond_cp, htrim_eq, hsub_real,
      show P_inf.real S = Pνj.real S by rw [measureReal_def, ← hS_eq, ← measureReal_def]]

/-- Step 5 of `proof:prob_upperbound` (`eq:l_ij_diff_a`–`eq:l_ij_diff_d`), applying FTC
(`lowerBoundAux_zero_sub_eq_intervalIntegral`) and `neg_deriv_lowerBoundAux_le` before Fubini
under `hbdd_i` (Erratum 6 in `README.md#formalization-notes`) to bound
`E_∞[l_{ij}(0; b) - l_{ij}(Z_i(ν) ∧ b; b) ∣ T > ν]`:
`≤ b * exp(-b) * ((ω_i + b) / (λ_i D_F(f_i ‖ g_i)) + L_{ij}(0; b))`. -/
theorem cond_expect_lowerBoundAux_diff_le
    {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) (j i : ι)
    (hff_i : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg_i : InformationTheory.HasHyvarinenRegularity (f i) (g i))
    (hDF_i : 0 < InformationTheory.fisherDivergence (f i) (g i)) (hlam_i : 0 < lam i)
    (hmgf : ∀ k, ∫ ω, Real.exp (channelIncrement f g lam X k 0 ω) ∂P_inf = 1)
    (hbdd_i : BddAbove ((fun t : ℝ ↦
      ∫ ω, (channelIncrement f g lam X i 0 ω - t)
        ∂(P_inf[|{ω | t ≤ channelIncrement f g lam X i 0 ω}])) ''
      {t : ℝ | 0 < t ∧ 0 < P_inf {ω | t ≤ channelIncrement f g lam X i 0 ω}}))
    {b : ℝ} (hb : 0 < b) (ν : ℕ) :
    ∫ ω, (lowerBoundAux f g lam X P_inf P_cp j i 0 b -
        lowerBoundAux f g lam X P_inf P_cp j i (min (channelScusum f g lam X i ν ω) b) b)
      ∂((P_inf)[|{ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}]) ≤
      b * Real.exp (-b) *
        ((supOvershoot f g lam X P_inf i + b) /
            (lam i * InformationTheory.fisherDivergence (f i) (g i)) +
          headExpectedStoppingTime f g lam X P_cp j i 0 b) := by
  have := hM.prob_inf
  let S : Set Ω := {ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}
  let μ := (P_inf)[|S]
  let M : ℝ := (supOvershoot f g lam X P_inf i + b) /
      (lam i * InformationTheory.fisherDivergence (f i) (g i)) +
    headExpectedStoppingTime f g lam X P_cp j i 0 b
  have hω_nn : 0 ≤ supOvershoot f g lam X P_inf i :=
    supOvershoot_nonneg (hM.measurable_obs i 0)
      (prob_pos_channelIncrement_inf_of_mgf_eq hM hff_i hfg_i hDF_i hlam_i (hmgf i)) hbdd_i
  have hμ_i_pos : 0 < lam i * InformationTheory.fisherDivergence (f i) (g i) :=
    mul_pos hlam_i hDF_i
  have hM_nn : 0 ≤ M := add_nonneg (div_nonneg (add_nonneg hω_nn hb.le) hμ_i_pos.le)
    (headExpectedStoppingTime_nonneg _ _ _ _ _ _ _ _ _)
  by_cases hS0 : P_inf S = 0
  · rw [cond_eq_zero_of_meas_eq_zero hS0, integral_zero_measure]
    exact mul_nonneg (mul_nonneg hb.le (Real.exp_pos _).le) hM_nn
  · have : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure hS0
    let Zclip : Ω → ℝ := fun ω ↦ min (channelScusum f g lam X i ν ω) b
    have hZ_meas : Measurable (channelScusum f g lam X i ν) :=
      ((stronglyAdapted_channelScusum f g lam X hM.measurable_obs i ν).mono
        ((obsFiltration X hM.measurable_obs).le ν)).measurable
    have hZclip_meas : Measurable Zclip := hZ_meas.min measurable_const
    let K : Ω × ℝ → ℝ := fun p ↦
      if 0 < p.2 ∧ p.2 ≤ b ∧ p.2 ≤ channelScusum f g lam X i ν p.1 then
        M * Real.exp (-(b - p.2))
      else 0
    have hK_meas : Measurable K := Measurable.ite
      ((measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_le measurable_snd measurable_const).inter
          (measurableSet_le measurable_snd (hZ_meas.comp measurable_fst))))
      (measurable_const.mul (Real.continuous_exp.measurable.comp
        ((measurable_const.sub measurable_snd).neg)))
      measurable_const
    let νIoc : Measure ℝ := volume.restrict (Set.Ioc 0 b)
    have hνIoc_fin : IsFiniteMeasure νIoc :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hK_int : Integrable K (μ.prod νIoc) := by
      refine Integrable.of_bound hK_meas.aestronglyMeasurable M (Eventually.of_forall fun p ↦ ?_)
      dsimp only [K]; split_ifs with hp
      · have hexp_le1 : Real.exp (-(b - p.2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hp.2.1))
        rw [Real.norm_of_nonneg (mul_nonneg hM_nn (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right hM_nn hexp_le1
      · simp [hM_nn]
    have hl_int : Integrable (fun ω ↦
        lowerBoundAux f g lam X P_inf P_cp j i 0 b -
          lowerBoundAux f g lam X P_inf P_cp j i (Zclip ω) b) μ :=
      (integrable_const _).sub (integrable_lowerBoundAux_clip f g lam X P_inf P_cp j i hμ_i_pos
        hZclip_meas (fun ω ↦ le_min (channelScusum_nonneg f g lam X i ν ω) hb.le)
        (fun ω ↦ min_le_right _ _))
    have hpt_le : ∀ ω, lowerBoundAux f g lam X P_inf P_cp j i 0 b -
          lowerBoundAux f g lam X P_inf P_cp j i (Zclip ω) b ≤
        ∫ x, K (ω, x) ∂νIoc := by
      intro ω
      have hz0 : 0 ≤ Zclip ω := le_min (channelScusum_nonneg f g lam X i ν ω) hb.le
      have hzb : Zclip ω ≤ b := min_le_right _ _
      rw [lowerBoundAux_zero_sub_eq_intervalIntegral]
      have hmono : ∫ x in (0 : ℝ)..(Zclip ω),
            -(deriv (fun t ↦ lowerBoundAux f g lam X P_inf P_cp j i t b) x) ≤
          ∫ x in (0 : ℝ)..(Zclip ω), M * Real.exp (-(b - x)) := by
        refine intervalIntegral.integral_mono_on hz0
          ((continuous_deriv_lowerBoundAux f g lam X P_inf P_cp j i b).neg.intervalIntegrable
            0 (Zclip ω))
          ((Continuous.const_mul (Real.continuous_exp.comp
            (continuous_const.sub continuous_id).neg) M).intervalIntegrable 0 (Zclip ω))
          fun x _ ↦ ?_
        rw [mul_comm]; exact neg_deriv_lowerBoundAux_le hDF_i hlam_i x b
      refine hmono.trans_eq ?_
      rw [intervalIntegral.integral_of_le hz0, ← integral_indicator measurableSet_Ioc]
      have heq_Ioc : Set.indicator (Set.Ioc 0 (Zclip ω)) (fun x ↦ M * Real.exp (-(b - x))) =
          Set.indicator (Set.Ioc 0 b) (fun x ↦ K (ω, x)) := by
        ext x; by_cases hx : x ∈ Set.Ioc 0 b
        · rw [Set.indicator_of_mem hx]
          by_cases hxz : x ≤ Zclip ω
          · have hxz' : x ≤ channelScusum f g lam X i ν ω := hxz.trans (min_le_left _ _)
            have hmem : x ∈ Set.Ioc 0 (Zclip ω) := ⟨hx.1, hxz⟩
            rw [Set.indicator_of_mem hmem]; dsimp only [K]; symm
            exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, hx.2, hxz'⟩ h
          · have hxz' : ¬ (x ≤ channelScusum f g lam X i ν ω) := fun h ↦ hxz (le_min h hx.2)
            have hnotmem : x ∉ Set.Ioc 0 (Zclip ω) := fun h ↦ hxz h.2
            rw [Set.indicator_of_notMem hnotmem]; dsimp only [K]; symm
            exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hxz'
        · have hnotmem : x ∉ Set.Ioc 0 (Zclip ω) := fun h ↦ hx ⟨h.1, h.2.trans hzb⟩
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnotmem]
      rw [heq_Ioc, integral_indicator measurableSet_Ioc]
    calc ∫ ω, (lowerBoundAux f g lam X P_inf P_cp j i 0 b -
            lowerBoundAux f g lam X P_inf P_cp j i (Zclip ω) b) ∂μ
        ≤ ∫ ω, (∫ x, K (ω, x) ∂νIoc) ∂μ :=
          integral_mono hl_int hK_int.integral_prod_left hpt_le
      _ = ∫ x, (∫ ω, K (ω, x) ∂μ) ∂νIoc :=
          (integral_prod K hK_int).symm.trans (integral_prod_symm K hK_int)
      _ = ∫ x in Set.Ioc 0 b, (∫ ω, K (ω, x) ∂μ) := rfl
      _ ≤ ∫ _ in Set.Ioc 0 b, M * Real.exp (-b) := by
          refine setIntegral_mono_on
            (show IntegrableOn (fun x ↦ ∫ ω, K (ω, x) ∂μ) (Set.Ioc 0 b) volume from
              hK_int.integral_prod_right)
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
            measurableSet_Ioc fun x hx ↦ ?_
          have hK_x : (fun ω ↦ K (ω, x)) =
              ({ω | x ≤ channelScusum f g lam X i ν ω}).indicator
                (fun _ ↦ M * Real.exp (-(b - x))) := by
            ext ω; dsimp only [K]
            by_cases hω : x ≤ channelScusum f g lam X i ν ω
            · rw [Set.indicator_of_mem hω]
              exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, hx.2, hω⟩ h
            · rw [Set.indicator_of_notMem hω]
              exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hω
          have hs_meas : MeasurableSet {ω | x ≤ channelScusum f g lam X i ν ω} :=
            hZ_meas measurableSet_Ici
          rw [hK_x, integral_indicator hs_meas, setIntegral_const, smul_eq_mul]
          have hC1 := cond_measureReal_channelScusum_ge_le_exp_neg hM
            (fun k ↦ integrable_of_integral_exp_eq_one (hmgf k)) (fun k ↦ (hmgf k).le) i hb ν x
          calc μ.real {ω | x ≤ channelScusum f g lam X i ν ω} * (M * Real.exp (-(b - x)))
              ≤ Real.exp (-x) * (M * Real.exp (-(b - x))) :=
                mul_le_mul_of_nonneg_right hC1 (mul_nonneg hM_nn (Real.exp_pos _).le)
            _ = M * Real.exp (-b) := by rw [mul_left_comm, ← Real.exp_add]; ring_nf
      _ = b * Real.exp (-b) * M := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hb.le, sub_zero, smul_eq_mul]; ring

end Theorem3Decomposition

end Papers.arxiv_2511_03967
