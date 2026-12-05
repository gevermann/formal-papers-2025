module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato,
"Hamilton-Jacobi equations involving a Caputo time-fractional derivative",
arXiv:2501.05804 (v1), https://arxiv.org/abs/2501.05804.
Original paper copyright (c) 2025 Daniela Di Donato, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2501.05804/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinatorPath
public import Mathlib.MeasureTheory.Integral.Gamma

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Inverse Stable Subordinator Process and Fractional Moments

This module formalizes Section 2.2 (definition, pathwise properties, Proposition 2.1(i), and
Proposition 2.1(ii)) of `arXiv:2501.05804v1` on the inverse `β`-stable subordinator
`E_t = inf {τ > 0 : D_τ > t}` (`0 < β < 1`) built on the canonical pathwise stable subordinator
`ProbabilityTheory.subordinatorEval` and density `ProbabilityTheory.stableSubDensity` from
`PaperLib.Probability.JumpDirichletHeatKernel`. The weak Caputo density PDE (`Proposition 2.2`)
is proved in `InverseSubordinatorPDE.lean`.

## Main declarations

* **Pathwise inverse `β`-stable subordinator**: `inverseStableSubordinator`
  (`inverseStableSubordinator_def`, `inverseStableSubordinator_nonneg`,
  `inverseStableSubordinator_mono_of_nonempty`, `inverseStableSubordinator_eq_iInf_rat`,
  `measurable_inverseStableSubordinator`, `inverseStableSubordinator_zero_ae`,
  `tendsto_inverseStableSubordinator_atTop_ae`, `strictMono_subordinatorEval_ae`,
  `continuous_inverseStableSubordinator_ae`).
* **Inverse subordinator PDF (`Proposition 2.1(ii)`)**: `inverseStableDensity`
  (`inverseStableDensity_def`, `inverseStableDensity_nonneg`,
  `inverseStableDensity_of_nonpos_left`, `inverseStableDensity_of_nonpos_right`,
  `measurable_inverseStableDensity`, `setIntegral_mul_inverseStableDensity`,
  `integrableOn_inverseStableDensity`, `setIntegral_inverseStableDensity_Ioi`,
  `prob_inverseStableSubordinator_le_eq_integral`).
* **Fractional moments (`Proposition 2.1(i)`)**: `inverseStableMomentConst`
  (`inverseStableMomentConst_def`, `inverseStableMomentConst_nonneg`,
  `inverseStableMomentConst_pos`, `inverseStableMomentConst_one`),
  `integral_rpow_neg_mul_stableSubDensity_one`, `integrableOn_rpow_mul_inverseStableDensity`,
  `integral_rpow_mul_inverseStableDensity`, `integral_id_mul_inverseStableDensity`,
  `expectation_rpow_inverseStableSubordinator`.

## Source correspondence

* `main.tex` (`arXiv:2501.05804v1`, Section 2.2):
  * First-passage inverse subordinator definition and path continuity (lines 240–243):
    `inverseStableSubordinator`, `inverseStableSubordinator_mono_of_nonempty`,
    `inverseStableSubordinator_zero_ae`, `tendsto_inverseStableSubordinator_atTop_ae`,
    `strictMono_subordinatorEval_ae`, `continuous_inverseStableSubordinator_ae`.
  * Proposition 2.1(ii) (`\label{equationPDF}`, lines 253–258): `inverseStableDensity`,
    `setIntegral_inverseStableDensity_Ioi`, `prob_inverseStableSubordinator_le_eq_integral`.
  * Proposition 2.1(i) (`\label{equ2.1}`, lines 248–252): `inverseStableMomentConst`,
    `integral_rpow_mul_inverseStableDensity`, `expectation_rpow_inverseStableSubordinator`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_05804

/-! ### Part 1: Pathwise inverse `β`-stable subordinator -/

section PathwiseInverseSubordinator

/-- Pathwise inverse `β`-stable subordinator `E_t(ω) = inf {τ > 0 : D_τ(ω) > t}` defined from the
canonical pathwise stable subordinator `ProbabilityTheory.subordinatorEval`. -/
noncomputable def inverseStableSubordinator (t : ℝ) (ω : ℚ → ℝ) : ℝ :=
  sInf {τ : ℝ | 0 < τ ∧ t < (subordinatorEval (Real.toNNReal τ) ω : ℝ)}

/-- Unfolding identity for `inverseStableSubordinator`. -/
theorem inverseStableSubordinator_def (t : ℝ) (ω : ℚ → ℝ) :
    inverseStableSubordinator t ω =
      sInf {τ : ℝ | 0 < τ ∧ t < (subordinatorEval (Real.toNNReal τ) ω : ℝ)} := rfl

/-- Nonnegativity of `inverseStableSubordinator t ω`. -/
theorem inverseStableSubordinator_nonneg (t : ℝ) (ω : ℚ → ℝ) :
    0 ≤ inverseStableSubordinator t ω :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

/-- Monotonicity of `t ↦ inverseStableSubordinator t ω` when the upper level set is nonempty. -/
theorem inverseStableSubordinator_mono_of_nonempty {s t : ℝ} (hst : s ≤ t) {ω : ℚ → ℝ}
    (hne : {τ : ℝ | 0 < τ ∧ t < (subordinatorEval (Real.toNNReal τ) ω : ℝ)}.Nonempty) :
    inverseStableSubordinator s ω ≤ inverseStableSubordinator t ω := by
  refine csInf_le_csInf ⟨0, fun _ h ↦ h.1.le⟩ hne ?_
  intro τ hτ
  exact ⟨hτ.1, lt_of_le_of_lt hst hτ.2⟩

/-- Level-set bound: if the upper level set `{τ > 0 : D_τ > t}` is nonempty and
`inverseStableSubordinator t ω < r`, then `t ≤ subordinatorEval (Real.toNNReal r) ω`. -/
theorem le_subordinatorEval_of_inverseStableSubordinator_lt {t r : ℝ} {ω : ℚ → ℝ}
    (hne : {τ : ℝ | 0 < τ ∧ t < (subordinatorEval (Real.toNNReal τ) ω : ℝ)}.Nonempty)
    (hlt : inverseStableSubordinator t ω < r) :
    t ≤ (subordinatorEval (Real.toNNReal r) ω : ℝ) := by
  by_contra hlt_sub
  rw [not_le] at hlt_sub
  have hbdd : BddBelow {τ : ℝ | 0 < τ ∧ t < (subordinatorEval (Real.toNNReal τ) ω : ℝ)} :=
    ⟨0, fun _ h ↦ h.1.le⟩
  obtain ⟨τ, hτ, hτr⟩ := (csInf_lt_iff hbdd hne).mp hlt
  have hmono : (subordinatorEval (Real.toNNReal τ) ω : ℝ) ≤
      (subordinatorEval (Real.toNNReal r) ω : ℝ) := by
    exact_mod_cast subordinatorEval_monotone ω (Real.toNNReal_le_toNNReal hτr.le)
  exact not_lt_of_ge hmono (lt_trans hlt_sub hτ.2)

/-- Converse level-set bound: if `0 < r` and `t < subordinatorEval (Real.toNNReal r) ω`, then
`inverseStableSubordinator t ω ≤ r`. -/
theorem inverseStableSubordinator_le_of_lt_subordinatorEval {t r : ℝ} (hr : 0 < r) {ω : ℚ → ℝ}
    (hlt : t < (subordinatorEval (Real.toNNReal r) ω : ℝ)) :
    inverseStableSubordinator t ω ≤ r :=
  csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hr, hlt⟩

/-- Countable rational infimum representation of `inverseStableSubordinator t ω` via right-monotone
evaluation of `subordinatorEval` on positive rationals. -/
theorem inverseStableSubordinator_eq_iInf_rat (t : ℝ) (ω : ℚ → ℝ) :
    inverseStableSubordinator t ω =
      ENNReal.toReal
        (⨅ q : {q : ℚ // 0 < q},
          if t < (subordinatorEval (Real.toNNReal (q.1 : ℝ)) ω : ℝ) then
            ENNReal.ofReal (q.1 : ℝ)
          else ⊤) := by
  let S : Set ℝ := {τ : ℝ | 0 < τ ∧ t < (subordinatorEval (Real.toNNReal τ) ω : ℝ)}
  let F : {q : ℚ // 0 < q} → ℝ≥0∞ := fun q ↦
    if t < (subordinatorEval (Real.toNNReal (q.1 : ℝ)) ω : ℝ) then
      ENNReal.ofReal (q.1 : ℝ)
    else ⊤
  by_cases hS : S.Nonempty
  · have hF_ne_top : (⨅ q, F q) ≠ ⊤ := by
      obtain ⟨τ, hτ0, hτt⟩ := hS
      obtain ⟨q, hτq⟩ := exists_rat_gt τ
      have hq0 : 0 < q := by exact_mod_cast lt_trans hτ0 hτq
      have hmono : (subordinatorEval (Real.toNNReal τ) ω : ℝ) ≤
          (subordinatorEval (Real.toNNReal (q : ℝ)) ω : ℝ) := by
        exact_mod_cast subordinatorEval_monotone ω (Real.toNNReal_le_toNNReal hτq.le)
      have hqt : t < (subordinatorEval (Real.toNNReal (q : ℝ)) ω : ℝ) := lt_of_lt_of_le hτt hmono
      have hle : (⨅ r, F r) ≤ ENNReal.ofReal (q : ℝ) := by
        refine (iInf_le F ⟨q, hq0⟩).trans_eq ?_
        simp [F, hqt]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have h1 : sInf S ≤ ENNReal.toReal (⨅ q, F q) := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hF_ne_top, le_iInf_iff]
      intro q
      dsimp [F]
      split_ifs with hqt
      · exact ENNReal.ofReal_le_ofReal (csInf_le ⟨0, fun _ h ↦ h.1.le⟩
          ⟨by exact_mod_cast q.2, hqt⟩)
      · exact le_top
    have h2 : ENNReal.toReal (⨅ q, F q) ≤ sInf S := by
      refine le_csInf hS ?_
      rintro τ ⟨hτ0, hτt⟩
      rw [← ENNReal.le_ofReal_iff_toReal_le hF_ne_top hτ0.le]
      refine le_of_forall_gt_imp_ge_of_dense fun u hu ↦ ?_
      have hlt_u : ENNReal.ofReal τ < u := hu
      by_cases hu_top : u = ⊤
      · subst hu_top; exact le_top
      have hu_pos : 0 < u.toReal :=
        ENNReal.toReal_pos (lt_of_le_of_lt bot_le hlt_u).ne' hu_top
      have hu_lt_real : τ < u.toReal := by
        rw [← ENNReal.ofReal_toReal hu_top] at hlt_u
        exact (ENNReal.ofReal_lt_ofReal_iff hu_pos).mp hlt_u
      obtain ⟨q, hτq, hqu⟩ := exists_rat_btwn hu_lt_real
      have hq0 : 0 < q := by exact_mod_cast lt_trans hτ0 hτq
      have hmono : (subordinatorEval (Real.toNNReal τ) ω : ℝ) ≤
          (subordinatorEval (Real.toNNReal (q : ℝ)) ω : ℝ) := by
        exact_mod_cast subordinatorEval_monotone ω (Real.toNNReal_le_toNNReal hτq.le)
      have hqt : t < (subordinatorEval (Real.toNNReal (q : ℝ)) ω : ℝ) := lt_of_lt_of_le hτt hmono
      calc
        (⨅ r, F r) ≤ F ⟨q, hq0⟩ := iInf_le F ⟨q, hq0⟩
        _ = ENNReal.ofReal (q : ℝ) := by simp [F, hqt]
        _ ≤ ENNReal.ofReal u.toReal := ENNReal.ofReal_le_ofReal hqu.le
        _ = u := ENNReal.ofReal_toReal hu_top
    exact le_antisymm h1 h2
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    have hAll : ∀ q : {q : ℚ // 0 < q},
        ¬ t < (subordinatorEval (Real.toNNReal (q.1 : ℝ)) ω : ℝ) := by
      intro q hqt
      have hmem : (q.1 : ℝ) ∈ S := ⟨by exact_mod_cast q.2, hqt⟩
      rw [hS] at hmem
      exact hmem
    have hInf : (⨅ q, F q) = ⊤ := by
      refine iInf_eq_top.mpr fun q ↦ ?_
      simp [F, hAll q]
    simp [inverseStableSubordinator, S, hS, F, hInf]

/-- Borel measurability of `ω ↦ inverseStableSubordinator t ω` for every `t : ℝ`. -/
theorem measurable_inverseStableSubordinator (t : ℝ) :
    Measurable (inverseStableSubordinator t) := by
  have heq : inverseStableSubordinator t = fun ω ↦
      ENNReal.toReal
        (⨅ q : {q : ℚ // 0 < q},
          if t < (subordinatorEval (Real.toNNReal (q.1 : ℝ)) ω : ℝ) then
            ENNReal.ofReal (q.1 : ℝ)
          else ⊤) := funext (inverseStableSubordinator_eq_iInf_rat t)
  rw [heq]
  refine ENNReal.measurable_toReal.comp (Measurable.iInf fun q ↦ ?_)
  have hmeas_q : Measurable (fun ω : ℚ → ℝ ↦ (subordinatorEval (Real.toNNReal (q.1 : ℝ)) ω : ℝ)) :=
    measurable_coe_nnreal_real.comp (measurable_subordinatorEval _)
  exact Measurable.ite (measurableSet_lt measurable_const hmeas_q) measurable_const measurable_const

/-- For `0 < β < 1`, almost surely under `stableSubPathLaw (2 * β)` the subordinator diverges to
`+∞` along `ℕ`, so every level `t ≥ 0` is crossed in finite time. -/
theorem tendsto_subordinatorEval_nat_atTop_ae {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ᵐ ω ∂(stableSubPathLaw (2 * β)),
      Tendsto (fun n : ℕ ↦ (subordinatorEval (n : ℝ≥0) ω : ℝ)) atTop atTop := by
  have hα0 : 0 < 2 * β := by linarith
  have hα2 : 2 * β < 2 := by linarith
  have hpos1 : ∀ᵐ ω ∂(stableSubPathLaw (2 * β)), 0 < (subordinatorEval 1 ω : ℝ) := by
    filter_upwards [subordinatorEval_pos_ae hα0 hα2 (t := 1) zero_lt_one] with ω hω
    exact NNReal.coe_pos.mpr hω
  let B : Set (ℚ → ℝ) :=
    {ω | ¬ Tendsto (fun n : ℕ ↦ (subordinatorEval (n : ℝ≥0) ω : ℝ)) atTop atTop}
  suffices hB : stableSubPathLaw (2 * β) B = 0 by
    rwa [ae_iff]
  have hB_sub : B ⊆ ⋃ M : ℕ, ⋂ n : ℕ,
      {ω | (subordinatorEval (n : ℝ≥0) ω : ℝ) ≤ (M : ℝ)} := by
    intro ω hω
    have hnot : ¬ ∀ b : ℝ, ∃ i : ℕ, ∀ a : ℕ, i ≤ a → b ≤ (subordinatorEval (a : ℝ≥0) ω : ℝ) := by
      simpa [B, tendsto_atTop] using hω
    push Not at hnot
    obtain ⟨b, hb⟩ := hnot
    obtain ⟨M, hM⟩ := exists_nat_ge b
    refine mem_iUnion.mpr ⟨M, mem_iInter.mpr fun n ↦ ?_⟩
    obtain ⟨m, hnm, hm⟩ := hb n
    have hmono : (subordinatorEval (n : ℝ≥0) ω : ℝ) ≤ (subordinatorEval (m : ℝ≥0) ω : ℝ) := by
      exact_mod_cast subordinatorEval_monotone ω (Nat.cast_le.mpr hnm)
    exact le_trans hmono (hm.le.trans hM)
  refine measure_mono_null hB_sub (measure_iUnion_null fun M ↦ ?_)
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε0 _ ↦ ?_
  rw [zero_add]
  have hzero_atom : stableSubPathLaw (2 * β) {ω | (subordinatorEval 1 ω : ℝ) ≤ 0} = 0 := by
    rw [ae_iff] at hpos1
    convert hpos1 using 2
    ext ω
    simp only [mem_ofPred_eq, NNReal.coe_pos, not_lt]
    exact (NNReal.coe_le_coe (r₁ := subordinatorEval 1 ω) (r₂ := 0)).symm
  have htendsto_Iic : Tendsto (fun k : ℕ ↦
      stableSubPathLaw (2 * β) {ω | (subordinatorEval 1 ω : ℝ) ≤ (1 : ℝ) / (k + 1 : ℕ)})
      atTop (𝓝 (stableSubPathLaw (2 * β) {ω | (subordinatorEval 1 ω : ℝ) ≤ 0})) := by
    have heq_inter : {ω | (subordinatorEval 1 ω : ℝ) ≤ 0} =
        ⋂ k : ℕ, {ω | (subordinatorEval 1 ω : ℝ) ≤ (1 : ℝ) / (k + 1 : ℕ)} := by
      ext ω; simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun h k ↦ h.trans (by positivity), fun h ↦ ?_⟩
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
        fun k ↦ by simpa using h k
    rw [heq_inter]
    refine tendsto_measure_iInter_atTop (fun k ↦ ((measurable_coe_nnreal_real.comp
        (measurable_subordinatorEval 1)) measurableSet_Iic).nullMeasurableSet)
      ?_ ⟨0, measure_ne_top _ _⟩
    intro i j hij ω hω
    have hij' : (1 : ℝ) / (j + 1 : ℕ) ≤ (1 : ℝ) / (i + 1 : ℕ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    exact hω.trans hij'
  rw [hzero_atom] at htendsto_Iic
  have hε0' : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := ENNReal.coe_pos.mpr hε0
  obtain ⟨k, hk⟩ := eventually_atTop.mp (htendsto_Iic.eventually_lt_const hε0')
  specialize hk k le_rfl
  refine (le_of_lt (lt_of_le_of_lt ?_ hk))
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 / (2 * β))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_ge_atTop ((M : ℝ) * (k + 1 : ℕ)))
  let n := max N 1
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hMn : (M : ℝ) ≤ ((1 : ℝ) / (k + 1 : ℕ)) * (n : ℝ) ^ (2 / (2 * β)) := by
    have h1 := hN n (le_max_left _ _)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact h1
  calc
    stableSubPathLaw (2 * β) (⋂ m : ℕ, {ω | (subordinatorEval (m : ℝ≥0) ω : ℝ) ≤ (M : ℝ)}) ≤
        stableSubPathLaw (2 * β) {ω | (subordinatorEval (n : ℝ≥0) ω : ℝ) ≤ (M : ℝ)} :=
      measure_mono (iInter_subset _ n)
    _ ≤ stableSubPathLaw (2 * β)
        {ω | (subordinatorEval (n : ℝ≥0) ω : ℝ) ≤
          ((1 : ℝ) / (k + 1 : ℕ)) * (n : ℝ) ^ (2 / (2 * β))} :=
      measure_mono fun ω hω ↦ hω.trans hMn
    _ = stableSubPathLaw (2 * β) {ω | (subordinatorEval 1 ω : ℝ) ≤ (1 : ℝ) / (k + 1 : ℕ)} := by
      have hmap_n := map_subordinatorEval_stableSubPathLaw hα0 hα2 (n : ℝ≥0)
      have hmap_1 := map_subordinatorEval_stableSubPathLaw hα0 hα2 1
      have hmeas_n : Measurable (fun ω : ℚ → ℝ ↦ (subordinatorEval (n : ℝ≥0) ω : ℝ)) :=
        measurable_coe_nnreal_real.comp (measurable_subordinatorEval (n : ℝ≥0))
      have hmeas_1 : Measurable (fun ω : ℚ → ℝ ↦ (subordinatorEval 1 ω : ℝ)) :=
        measurable_coe_nnreal_real.comp (measurable_subordinatorEval 1)
      have h1 : (stableSubPathLaw (2 * β))
          {ω | (subordinatorEval (n : ℝ≥0) ω : ℝ) ≤
            ((1 : ℝ) / (k + 1 : ℕ)) * (n : ℝ) ^ (2 / (2 * β))} =
          stableSubMeasure (2 * β) (n : ℝ)
            (Iic (((1 : ℝ) / (k + 1 : ℕ)) * (n : ℝ) ^ (2 / (2 * β)))) := by
        have hc : ((n : ℝ≥0) : ℝ) = (n : ℝ) := by simp
        rw [← hc, ← hmap_n, Measure.map_apply hmeas_n measurableSet_Iic]
        rfl
      have h2 : (stableSubPathLaw (2 * β))
          {ω | (subordinatorEval 1 ω : ℝ) ≤ (1 : ℝ) / (k + 1 : ℕ)} =
          stableSubMeasure (2 * β) 1 (Iic ((1 : ℝ) / (k + 1 : ℕ))) := by
        have hc : ((1 : ℝ≥0) : ℝ) = (1 : ℝ) := by simp
        rw [← hc, ← hmap_1, Measure.map_apply hmeas_1 measurableSet_Iic]
        rfl
      rw [h1, h2, ← stableSubMeasure_map_scale hα0 hα2 hn_pos,
        Measure.map_apply (measurable_const_mul _) measurableSet_Iic]
      congr 1; ext s
      have hpow_pos : 0 < (n : ℝ) ^ (2 / (2 * β)) := Real.rpow_pos_of_pos hn_pos _
      simp only [mem_preimage, mem_Iic]
      rw [mul_comm (((1 : ℝ) / (k + 1 : ℕ))), mul_le_mul_iff_of_pos_left hpow_pos]

/-- Almost surely under `stableSubPathLaw (2 * β)`, `inverseStableSubordinator 0 ω = 0`. -/
theorem inverseStableSubordinator_zero_ae {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ᵐ ω ∂(stableSubPathLaw (2 * β)), inverseStableSubordinator 0 ω = 0 := by
  have hα0 : 0 < 2 * β := by linarith
  have hα2 : 2 * β < 2 := by linarith
  have hpos : ∀ q : ℚ, ∀ hq : 0 < q, ∀ᵐ ω ∂(stableSubPathLaw (2 * β)),
      0 < (subordinatorEval ⟨(q : ℝ), Rat.cast_nonneg.mpr hq.le⟩ ω : ℝ) := by
    intro q hq
    have hq_nn : (0 : ℝ≥0) < ⟨(q : ℝ), Rat.cast_nonneg.mpr hq.le⟩ :=
      Subtype.mk_lt_mk.mpr (Rat.cast_pos.mpr hq)
    filter_upwards [subordinatorEval_pos_ae hα0 hα2 hq_nn] with ω hω
    exact NNReal.coe_pos.mpr hω
  have hall : ∀ᵐ ω ∂(stableSubPathLaw (2 * β)), ∀ n : ℕ,
      0 < (subordinatorEval ⟨(1 : ℝ) / (n + 1 : ℕ), by positivity⟩ ω : ℝ) := by
    rw [ae_all_iff]
    intro n
    have hq : (0 : ℚ) < (1 : ℚ) / (n + 1 : ℕ) := by positivity
    filter_upwards [hpos ((1 : ℚ) / (n + 1 : ℕ)) hq] with ω hω
    convert hω using 2
    ext; push_cast; rfl
  filter_upwards [hall] with ω hω
  refine le_antisymm ?_ (inverseStableSubordinator_nonneg 0 ω)
  have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ ?_
  have hr : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  refine inverseStableSubordinator_le_of_lt_subordinatorEval hr ?_
  have hnn_eq : Real.toNNReal ((1 : ℝ) / ((n : ℝ) + 1)) =
      ⟨(1 : ℝ) / (n + 1 : ℕ), by positivity⟩ := by
    ext
    rw [Real.coe_toNNReal _ hr.le]
    push_cast
    rfl
  rw [hnn_eq]
  exact hω n

/-- Almost surely under `stableSubPathLaw (2 * β)`, `inverseStableSubordinator t ω → +∞` as
`t → +∞`. -/
theorem tendsto_inverseStableSubordinator_atTop_ae {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ᵐ ω ∂(stableSubPathLaw (2 * β)),
      Tendsto (fun t : ℝ ↦ inverseStableSubordinator t ω) atTop atTop := by
  filter_upwards [tendsto_subordinatorEval_nat_atTop_ae hβ0 hβ1] with ω hω
  rw [tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_ge b
  filter_upwards [eventually_gt_atTop (subordinatorEval ((N + 1 : ℕ) : ℝ≥0) ω : ℝ)] with t ht
  have hle : (N + 1 : ℝ) ≤ inverseStableSubordinator t ω := by
    refine le_csInf ?_ ?_
    · obtain ⟨M, hM⟩ := eventually_atTop.mp (hω.eventually_gt_atTop t)
      refine ⟨max M 1, by positivity, ?_⟩
      have hmono : (subordinatorEval (M : ℝ≥0) ω : ℝ) ≤
          (subordinatorEval (Real.toNNReal (max (M : ℝ) 1)) ω : ℝ) := by
        refine NNReal.coe_le_coe.mpr (subordinatorEval_monotone ω ?_)
        rw [Real.le_toNNReal_iff_coe_le (by positivity)]
        exact le_max_left _ _
      exact lt_of_lt_of_le (hM M le_rfl) hmono
    · intro τ hτ
      by_contra hlt
      push Not at hlt
      have hmono : (subordinatorEval (Real.toNNReal τ) ω : ℝ) ≤
          (subordinatorEval ((N + 1 : ℕ) : ℝ≥0) ω : ℝ) := by
        refine NNReal.coe_le_coe.mpr (subordinatorEval_monotone ω ?_)
        rw [Real.toNNReal_le_iff_le_coe]
        exact_mod_cast hlt.le
      linarith [hτ.2]
  have hNb : b ≤ (N + 1 : ℝ) := by linarith
  exact hNb.trans hle

private lemma stableSubPathLaw_rat_inc_nonpos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {q₁ q₂ : ℚ} (hq1 : 0 ≤ q₁) (hq12 : q₁ < q₂) :
    stableSubPathLaw (2 * β)
      {ω | subordinatorEval ⟨(q₂ : ℝ), Rat.cast_nonneg.mpr (hq1.trans hq12.le)⟩ ω ≤
        subordinatorEval ⟨(q₁ : ℝ), Rat.cast_nonneg.mpr hq1⟩ ω} = 0 := by
  have hα0 : 0 < 2 * β := by linarith
  have hα2 : 2 * β < 2 := by linarith
  let r₁ : ℝ≥0 := ⟨(q₁ : ℝ), Rat.cast_nonneg.mpr hq1⟩
  let r₂ : ℝ≥0 := ⟨(q₂ : ℝ), Rat.cast_nonneg.mpr (hq1.trans hq12.le)⟩
  let tv : Fin 2 → ℝ≥0 := ![r₁, r₂]
  have htv : Monotone tv := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact Subtype.mk_le_mk.mpr (Rat.cast_le.mpr hq12.le)
    · exact False.elim (by exact absurd hij (by decide))
    · exact le_rfl
  let B : Set (Fin 2 → ℝ) := Set.univ.pi fun k : Fin 2 ↦ if k = 1 then Iic 0 else Set.univ
  have hB_meas : MeasurableSet B :=
    MeasurableSet.univ_pi fun k ↦ by
      split_ifs <;> [exact measurableSet_Iic; exact MeasurableSet.univ]
  have hpre : {ω | subordinatorEval r₂ ω ≤ subordinatorEval r₁ ω} = subIncVec tv ⁻¹' B := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, Set.mem_pi, B]
    constructor
    · intro h k _
      fin_cases k
      · simp
      · simpa [subIncVec_def, tv] using sub_nonpos.mpr (NNReal.coe_le_coe.mpr h)
    · intro h
      have h1 := h 1 (mem_univ 1)
      simp only [↓reduceIte, mem_Iic, subIncVec_def, tv] at h1
      exact NNReal.coe_le_coe.mp (sub_nonpos.mp (by simpa using h1))
  have hlaw := map_subIncVec_stableSubPathLaw hα0 hα2 htv
  have : ∀ k : Fin 2, IsProbabilityMeasure (stableSubMeasure (2 * β) (subTimeStep tv k)) :=
    fun k ↦ isProbabilityMeasure_stableSubMeasure hα0 hα2 (subTimeStep tv k)
  have hmeas_vec : Measurable (subIncVec tv) := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    simp only [subIncVec_def]
    split_ifs
    · exact (measurable_coe_nnreal_real.comp (measurable_subordinatorEval _)).sub
        (measurable_coe_nnreal_real.comp (measurable_subordinatorEval _))
    · exact measurable_coe_nnreal_real.comp (measurable_subordinatorEval _)
  rw [hpre, ← Measure.map_apply hmeas_vec hB_meas, hlaw, Measure.pi_pi]
  have hstep1 : 0 < subTimeStep tv 1 := by
    have hlt : (q₁ : ℝ) < (q₂ : ℝ) := Rat.cast_lt.mpr hq12
    change 0 < (r₂ : ℝ) - (r₁ : ℝ)
    exact sub_pos.mpr hlt
  have hnull : stableSubMeasure (2 * β) (subTimeStep tv 1) (Iic 0) = 0 := by
    rw [stableSubMeasure_eq_withDensity hα0 hα2 hstep1, withDensity_apply _ measurableSet_Iic,
      setLIntegral_eq_zero_iff measurableSet_Iic
        (measurable_stableSubDensity (2 * β) (subTimeStep tv 1)).ennreal_ofReal]
    filter_upwards with s hs
    simp [stableSubDensity_of_nonpos_right hα0 hα2 (subTimeStep tv 1) hs]
  rw [Fin.prod_univ_two]
  simp [hnull]

/-- Almost surely under `stableSubPathLaw (2 * β)`, the sample path
`t ↦ subordinatorEval t ω` is strictly increasing on `ℝ≥0`. -/
theorem strictMono_subordinatorEval_ae {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ᵐ ω ∂(stableSubPathLaw (2 * β)), StrictMono (fun t : ℝ≥0 ↦ subordinatorEval t ω) := by
  have hall_rat : ∀ᵐ ω ∂(stableSubPathLaw (2 * β)),
      ∀ p : {p : ℚ × ℚ // 0 ≤ p.1 ∧ p.1 < p.2},
        subordinatorEval ⟨(p.1.1 : ℝ), Rat.cast_nonneg.mpr p.2.1⟩ ω <
          subordinatorEval ⟨(p.1.2 : ℝ), Rat.cast_nonneg.mpr (p.2.1.trans p.2.2.le)⟩ ω := by
    rw [ae_all_iff]
    rintro ⟨⟨q₁, q₂⟩, hq1, hq12⟩
    have hnull := stableSubPathLaw_rat_inc_nonpos hβ0 hβ1 hq1 hq12
    rw [ae_iff]
    convert hnull using 2
    ext ω
    simp [not_lt]
  filter_upwards [hall_rat] with ω hω
  intro t₁ t₂ ht₁₂
  obtain ⟨q₁, hq1_lo, hq1_hi⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr ht₁₂)
  obtain ⟨q₂, hq2_lo, hq2_hi⟩ := exists_rat_btwn hq1_hi
  have hq1_nn : 0 ≤ q₁ := Rat.cast_nonneg.mp ((NNReal.coe_nonneg t₁).trans hq1_lo.le)
  have hq12 : q₁ < q₂ := Rat.cast_lt.mp hq2_lo
  let r₁ : ℝ≥0 := ⟨(q₁ : ℝ), Rat.cast_nonneg.mpr hq1_nn⟩
  let r₂ : ℝ≥0 := ⟨(q₂ : ℝ), Rat.cast_nonneg.mpr (hq1_nn.trans hq12.le)⟩
  have h1 : subordinatorEval t₁ ω ≤ subordinatorEval r₁ ω :=
    subordinatorEval_monotone ω (Subtype.mk_le_mk.mpr hq1_lo.le)
  have h2 : subordinatorEval r₁ ω < subordinatorEval r₂ ω :=
    hω ⟨(q₁, q₂), hq1_nn, hq12⟩
  have h3 : subordinatorEval r₂ ω ≤ subordinatorEval t₂ ω :=
    subordinatorEval_monotone ω (Subtype.mk_le_mk.mpr hq2_hi.le)
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)

/-- Almost surely under `stableSubPathLaw (2 * β)`, the inverse `β`-stable subordinator sample
path `t ↦ inverseStableSubordinator t ω` is continuous everywhere on `ℝ` (`main.tex` line 242). -/
theorem continuous_inverseStableSubordinator_ae {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ᵐ ω ∂(stableSubPathLaw (2 * β)),
      Continuous (fun t : ℝ ↦ inverseStableSubordinator t ω) := by
  have hα0 : 0 < 2 * β := by linarith
  have hα2 : 2 * β < 2 := by linarith
  filter_upwards [subordinatorEval_zero_ae hα0 hα2, strictMono_subordinatorEval_ae hβ0 hβ1,
    tendsto_subordinatorEval_nat_atTop_ae hβ0 hβ1] with ω h0 hstrict htop
  let D : ℝ → ℝ := fun τ ↦ (subordinatorEval (Real.toNNReal τ) ω : ℝ)
  have hne : ∀ t : ℝ, {τ : ℝ | 0 < τ ∧ t < D τ}.Nonempty := fun t ↦ by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (htop.eventually_gt_atTop t)
    refine ⟨max M 1, by positivity, ?_⟩
    have hmono : (subordinatorEval (M : ℝ≥0) ω : ℝ) ≤ D (max M 1) := by
      refine NNReal.coe_le_coe.mpr (subordinatorEval_monotone ω ?_)
      rw [Real.le_toNNReal_iff_coe_le (by positivity)]
      exact le_max_left _ _
    exact lt_of_lt_of_le (hM M le_rfl) hmono
  have hnonpos : ∀ {t : ℝ}, t ≤ 0 → inverseStableSubordinator t ω = 0 := by
    intro t ht
    refine le_antisymm ?_ (inverseStableSubordinator_nonneg t ω)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    refine inverseStableSubordinator_le_of_lt_subordinatorEval hε ?_
    have hD_pos : 0 < D ε := by
      have h0_lt : (0 : ℝ≥0) < Real.toNNReal ε := Real.toNNReal_pos.mpr hε
      have h1 := NNReal.coe_lt_coe.mpr (hstrict h0_lt)
      simpa [D, h0] using h1
    exact lt_of_le_of_lt ht hD_pos
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hbdd : BddBelow {τ : ℝ | 0 < τ ∧ t₀ < D τ} := ⟨0, fun _ h ↦ h.1.le⟩
  obtain ⟨τR, hτR_mem, hτR_lt⟩ := (csInf_lt_iff hbdd (hne t₀)).mp (lt_add_of_pos_right _ hε)
  have hδR : 0 < D τR - t₀ := sub_pos.mpr hτR_mem.2
  have h_upper : ∀ {t : ℝ}, t < D τR → inverseStableSubordinator t ω <
      inverseStableSubordinator t₀ ω + ε := fun ht ↦
    lt_of_le_of_lt (inverseStableSubordinator_le_of_lt_subordinatorEval hτR_mem.1 ht) hτR_lt
  by_cases ht0_pos : 0 < t₀
  · by_cases hE_pos : 0 < inverseStableSubordinator t₀ ω
    · let τL : ℝ := max (inverseStableSubordinator t₀ ω / 2)
        (inverseStableSubordinator t₀ ω - ε / 2)
      let τM : ℝ := (τL + inverseStableSubordinator t₀ ω) / 2
      have hτL_pos : 0 < τL := lt_max_of_lt_left (half_pos hE_pos)
      have hτL_lt : τL < inverseStableSubordinator t₀ ω :=
        max_lt (half_lt_self hE_pos) (sub_lt_self _ (half_pos hε))
      have hτM_pos : 0 < τM := by dsimp only [τM]; linarith
      have hτL_lt_M : τL < τM := by dsimp only [τM]; linarith
      have hτM_lt_E : τM < inverseStableSubordinator t₀ ω := by dsimp only [τM]; linarith
      have hDM_le : D τM ≤ t₀ := by
        by_contra hlt
        push Not at hlt
        exact not_lt_of_ge (inverseStableSubordinator_le_of_lt_subordinatorEval hτM_pos hlt)
          hτM_lt_E
      have hDL_lt_DM : D τL < D τM := by
        refine NNReal.coe_lt_coe.mpr (hstrict ?_)
        rwa [Real.toNNReal_lt_toNNReal_iff hτM_pos]
      have hδL : 0 < t₀ - D τL := sub_pos.mpr (lt_of_lt_of_le hDL_lt_DM hDM_le)
      refine ⟨min (t₀ - D τL) (D τR - t₀), lt_min hδL hδR, fun {t} ht ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at ht ⊢
      have ht_R : t < D τR := by linarith [min_le_right (t₀ - D τL) (D τR - t₀)]
      have ht_L : D τL < t := by linarith [min_le_left (t₀ - D τL) (D τR - t₀)]
      have h_lo : τL ≤ inverseStableSubordinator t ω := by
        refine le_csInf (hne t) ?_
        rintro τ ⟨hτ0, hτt⟩
        by_contra hnot
        push Not at hnot
        have hmono : D τ ≤ D τL :=
          NNReal.coe_le_coe.mpr (subordinatorEval_monotone ω (Real.toNNReal_le_toNNReal hnot.le))
        exact not_lt_of_ge hmono (lt_trans ht_L hτt)
      have hE_lo : inverseStableSubordinator t₀ ω - ε < inverseStableSubordinator t ω := by
        have h1 : inverseStableSubordinator t₀ ω - ε < τL :=
          lt_max_of_lt_right (by linarith)
        exact lt_of_lt_of_le h1 h_lo
      exact ⟨by linarith, by linarith [h_upper ht_R]⟩
    · have hE0 : inverseStableSubordinator t₀ ω = 0 :=
        le_antisymm (not_lt.mp hE_pos) (inverseStableSubordinator_nonneg t₀ ω)
      refine ⟨D τR - t₀, hδR, fun {t} ht ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at ht ⊢
      have ht_R : t < D τR := by linarith
      have h_nn : 0 ≤ inverseStableSubordinator t ω := inverseStableSubordinator_nonneg t ω
      exact ⟨by linarith, by linarith [h_upper ht_R]⟩
  · have hE0 : inverseStableSubordinator t₀ ω = 0 := hnonpos (not_lt.mp ht0_pos)
    refine ⟨D τR - t₀, hδR, fun {t} ht ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at ht ⊢
    have ht_R : t < D τR := by linarith
    have h_nn : 0 ≤ inverseStableSubordinator t ω := inverseStableSubordinator_nonneg t ω
    exact ⟨by linarith, by linarith [h_upper ht_R]⟩

end PathwiseInverseSubordinator

/-! ### Part 2: Inverse stable subordinator PDF (`Proposition 2.1(ii)`) -/

section InverseStableDensity

/-- Probability density function `ℰ_β(s, t) = (t / β) s ^ (-1 - 1 / β) 𝒟_β(t s ^ (-1 / β))`
of the inverse `β`-stable subordinator `E_t` for `0 < β < 1`, `s > 0`, `t > 0`, zero elsewhere. -/
noncomputable def inverseStableDensity (β s t : ℝ) : ℝ :=
  if 0 < s ∧ 0 < t then
    (t / β) * s ^ (-1 - 1 / β) * stableSubDensity (2 * β) 1 (t * s ^ (-1 / β))
  else 0

/-- Unfolding identity for `inverseStableDensity`. -/
theorem inverseStableDensity_def (β s t : ℝ) :
    inverseStableDensity β s t =
      if 0 < s ∧ 0 < t then
        (t / β) * s ^ (-1 - 1 / β) * stableSubDensity (2 * β) 1 (t * s ^ (-1 / β))
      else 0 := rfl

/-- Evaluation of `inverseStableDensity β s t` for `0 < s` and `0 < t`. -/
theorem inverseStableDensity_of_pos {β s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    inverseStableDensity β s t =
      (t / β) * s ^ (-1 - 1 / β) * stableSubDensity (2 * β) 1 (t * s ^ (-1 / β)) := by
  simp [inverseStableDensity, hs, ht]

/-- `inverseStableDensity β s t = 0` for `s ≤ 0`. -/
theorem inverseStableDensity_of_nonpos_left (β : ℝ) {s : ℝ} (hs : s ≤ 0) (t : ℝ) :
    inverseStableDensity β s t = 0 := by
  simp [inverseStableDensity, not_lt.mpr hs]

/-- `inverseStableDensity β s t = 0` for `t ≤ 0`. -/
theorem inverseStableDensity_of_nonpos_right (β s : ℝ) {t : ℝ} (ht : t ≤ 0) :
    inverseStableDensity β s t = 0 := by
  simp [inverseStableDensity, not_lt.mpr ht]

/-- Nonnegativity of `inverseStableDensity β s t` for `0 < β`. -/
theorem inverseStableDensity_nonneg {β : ℝ} (hβ : 0 < β) (s t : ℝ) :
    0 ≤ inverseStableDensity β s t := by
  unfold inverseStableDensity
  split_ifs with h
  · exact mul_nonneg (mul_nonneg (div_nonneg h.2.le hβ.le) (Real.rpow_nonneg h.1.le _))
      (stableSubDensity_nonneg (2 * β) 1 _)
  · exact le_rfl

/-- Measurability of `s ↦ inverseStableDensity β s t`. -/
theorem measurable_inverseStableDensity (β t : ℝ) :
    Measurable (fun s : ℝ ↦ inverseStableDensity β s t) := by
  unfold inverseStableDensity
  by_cases ht : 0 < t
  · simp only [ht, and_true]
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact ((measurable_const.mul (measurable_id.pow_const (-1 - 1 / β))).mul
      ((measurable_stableSubDensity (2 * β) 1).comp
        (measurable_const.mul (measurable_id.pow_const (-1 / β)))))
  · simp [ht]

/-- Master change-of-variables identity `u = t s ^ (-1 / β)` (with inverse `s = t ^ β u ^ (-β)`)
transforming integrals against `inverseStableDensity β · t` into integrals against the `1`-time
stable subordinator density `stableSubDensity (2 * β) 1`. -/
theorem setIntegral_mul_inverseStableDensity {β t : ℝ} (hβ0 : 0 < β) (ht : 0 < t)
    (Φ : ℝ → ℝ) :
    (∫ r in Ioi (0 : ℝ), Φ r * inverseStableDensity β r t) =
      ∫ u in Ioi (0 : ℝ), Φ (t ^ β * u ^ (-β)) * stableSubDensity (2 * β) 1 u := by
  let g : ℝ → ℝ := fun u ↦ t ^ β * u ^ (-β)
  let g' : ℝ → ℝ := fun u ↦ -β * t ^ β * u ^ (-β - 1)
  have hg_img : g '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext r
    simp only [g, mem_image, mem_Ioi]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩
      exact mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hu _)
    · intro hr
      refine ⟨t * r ^ (-1 / β), mul_pos ht (Real.rpow_pos_of_pos hr _), ?_⟩
      rw [Real.mul_rpow ht.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
      have hexp : (-1 / β) * (-β) = 1 := by field_simp [hβ0.ne']
      rw [hexp, Real.rpow_one, ← mul_assoc, ← Real.rpow_add ht, add_neg_cancel,
        Real.rpow_zero, one_mul]
  have hg_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt g (g' u) (Ioi 0) u := by
    intro u hu
    have hd : HasDerivAt g (g' u) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (-β)) (-β * u ^ (-β - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inl hu.ne')
      simpa [g, g', mul_assoc, mul_left_comm] using h1.const_mul (t ^ β)
    exact hd.hasDerivWithinAt
  have hg_inj : InjOn g (Ioi (0 : ℝ)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    dsimp [g] at heq
    have hpow : u₁ ^ (-β) = u₂ ^ (-β) :=
      mul_left_cancel₀ (Real.rpow_pos_of_pos ht _).ne' heq
    have hback := congrArg (fun z : ℝ ↦ z ^ (-1 / β)) hpow
    rw [← Real.rpow_mul hu₁.le, ← Real.rpow_mul hu₂.le] at hback
    have hexp : (-β) * (-1 / β) = 1 := by field_simp [hβ0.ne']
    simpa [hexp] using hback
  have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (F := ℝ) (s := Ioi (0 : ℝ)) (f := g) (f' := g')
    measurableSet_Ioi hg_deriv hg_inj (fun r ↦ Φ r * inverseStableDensity β r t)
  conv_lhs => rw [← hg_img, himg]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hgu_pos : 0 < g u := mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hu _)
  have habs : |g' u| = β * t ^ β * u ^ (-β - 1) := by
    have hpos : 0 < β * t ^ β * u ^ (-β - 1) :=
      mul_pos (mul_pos hβ0 (Real.rpow_pos_of_pos ht _)) (Real.rpow_pos_of_pos hu _)
    have heq : g' u = -(β * t ^ β * u ^ (-β - 1)) := by dsimp [g']; ring
    rw [heq, abs_neg, abs_of_pos hpos]
  have hinv_u : t * (g u) ^ (-1 / β) = u := by
    dsimp [g]
    rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hu.le _),
      ← Real.rpow_mul ht.le, ← Real.rpow_mul hu.le]
    have hexp1 : β * (-1 / β) = -1 := by field_simp [hβ0.ne']
    have hexp2 : (-β) * (-1 / β) = 1 := by field_simp [hβ0.ne']
    rw [hexp1, hexp2, Real.rpow_one, Real.rpow_neg_one, mul_inv_cancel_left₀ ht.ne']
  have hpow_g : (g u) ^ (-1 - 1 / β) = t ^ (-β - 1) * u ^ (β + 1) := by
    dsimp [g]
    rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hu.le _),
      ← Real.rpow_mul ht.le, ← Real.rpow_mul hu.le]
    have hexp1 : β * (-1 - 1 / β) = -β - 1 := by field_simp [hβ0.ne']
    have hexp2 : (-β) * (-1 - 1 / β) = β + 1 := by field_simp [hβ0.ne']; ring
    rw [hexp1, hexp2]
  rw [smul_eq_mul, habs, inverseStableDensity_of_pos hgu_pos ht, hinv_u, hpow_g]
  have hcancel :
      (β * t ^ β * u ^ (-β - 1)) * ((t / β) * (t ^ (-β - 1) * u ^ (β + 1))) = 1 := by
    have ht_prod : t ^ β * (t * t ^ (-β - 1)) = 1 := by
      have : t * t ^ (-β - 1) = t ^ (-β) := by
        conv_lhs => arg 1; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht]; congr 1; ring
      rw [this, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
    have hu_prod : u ^ (-β - 1) * u ^ (β + 1) = 1 := by
      rw [← Real.rpow_add hu]; have : (-β - 1) + (β + 1) = 0 := by ring
      rw [this, Real.rpow_zero]
    have hβ_ne : β ≠ 0 := hβ0.ne'
    calc
      (β * t ^ β * u ^ (-β - 1)) * ((t / β) * (t ^ (-β - 1) * u ^ (β + 1))) =
          (β * (t / β) / t) * (t ^ β * (t * t ^ (-β - 1))) * (u ^ (-β - 1) * u ^ (β + 1)) := by
        field_simp [hβ_ne, ht.ne']
      _ = 1 * 1 * 1 := by rw [ht_prod, hu_prod]; field_simp [hβ_ne, ht.ne']
      _ = 1 := by ring
  calc
    (β * t ^ β * u ^ (-β - 1)) *
        (Φ (g u) * ((t / β) * (t ^ (-β - 1) * u ^ (β + 1)) * stableSubDensity (2 * β) 1 u)) =
      ((β * t ^ β * u ^ (-β - 1)) * ((t / β) * (t ^ (-β - 1) * u ^ (β + 1)))) *
        (Φ (g u) * stableSubDensity (2 * β) 1 u) := by ring
    _ = Φ (g u) * stableSubDensity (2 * β) 1 u := by rw [hcancel, one_mul]

/-- Total probability mass of `inverseStableDensity β · t` on `(0, ∞)` equals `1`
(`Proposition 2.1(ii)` normalization). -/
theorem setIntegral_inverseStableDensity_Ioi {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) :
    ∫ r in Ioi (0 : ℝ), inverseStableDensity β r t = 1 := by
  have h1 := setIntegral_mul_inverseStableDensity hβ0 ht (fun _ ↦ (1 : ℝ))
  simp only [one_mul] at h1
  rw [h1, setIntegral_stableSubDensity_Ioi (by linarith) (by linarith) one_pos]

/-- Integrability of `inverseStableDensity β · t` on `(0, ∞)` for `0 < β < 1` and `0 < t`. -/
theorem integrableOn_inverseStableDensity {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) :
    IntegrableOn (fun r : ℝ ↦ inverseStableDensity β r t) (Ioi 0) volume := by
  refine ⟨(measurable_inverseStableDensity β t).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnn : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ inverseStableDensity β r t :=
    ae_of_all _ fun r ↦ inverseStableDensity_nonneg hβ0 r t
  have hlint_eq : (∫⁻ r in Ioi (0 : ℝ), ‖inverseStableDensity β r t‖ₑ) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (inverseStableDensity β r t) :=
    lintegral_congr fun r ↦ Real.eNorm_eq_ofReal (inverseStableDensity_nonneg hβ0 r t)
  rw [hlint_eq]
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  have h0 : (∫ r in Ioi (0 : ℝ), inverseStableDensity β r t) = 0 := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn
        (measurable_inverseStableDensity β t).aestronglyMeasurable, htop, ENNReal.toReal_top]
  rw [setIntegral_inverseStableDensity_Ioi hβ0 hβ1 ht] at h0
  norm_num at h0

/-- **Proposition 2.1(ii)** (`\label{equationPDF}`): for `0 < β < 1`, `t > 0`, and `x > 0`, the
cumulative distribution function of `inverseStableSubordinator t` has density
`inverseStableDensity β · t` on `(0, ∞)`:
`P(E_t ≤ x) = ∫ r in Ioc 0 x, inverseStableDensity β r t`. -/
theorem prob_inverseStableSubordinator_le_eq_integral {β t x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) (hx : 0 < x) :
    (stableSubPathLaw (2 * β)).real {ω | inverseStableSubordinator t ω ≤ x} =
      ∫ r in Ioc (0 : ℝ) x, inverseStableDensity β r t := by
  have hα0 : 0 < 2 * β := by linarith
  have hα2 : 2 * β < 2 := by linarith
  have hrhs : ∫ r in Ioc (0 : ℝ) x, inverseStableDensity β r t =
      ∫ u in Ici (t * x ^ (-1 / β)), stableSubDensity (2 * β) 1 u := by
    rw [← integral_indicator measurableSet_Ioc]
    have hcov := setIntegral_mul_inverseStableDensity hβ0 ht ((Ioc (0 : ℝ) x).indicator 1)
    have hleft : (∫ r in Ioi (0 : ℝ), (Ioc (0 : ℝ) x).indicator 1 r * inverseStableDensity β r t) =
        ∫ r in Ioi (0 : ℝ), (Ioc (0 : ℝ) x).indicator (fun s ↦ inverseStableDensity β s t) r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      by_cases hr : r ∈ Ioc 0 x <;> simp [hr]
    have hIoi_eq : (∫ r in Ioi (0 : ℝ),
        (Ioc (0 : ℝ) x).indicator (fun s ↦ inverseStableDensity β s t) r) =
        ∫ r, (Ioc (0 : ℝ) x).indicator (fun s ↦ inverseStableDensity β s t) r := by
      rw [← integral_indicator measurableSet_Ioi]
      congr 1; ext r
      by_cases hr : r ∈ Ioc 0 x
      · simp [hr, Ioc_subset_Ioi_self hr]
      · simp [hr]
    rw [hleft, hIoi_eq] at hcov
    rw [hcov, ← integral_indicator measurableSet_Ici]
    have hIoi_rhs : (∫ u in Ioi (0 : ℝ),
        (Ioc (0 : ℝ) x).indicator 1 (t ^ β * u ^ (-β)) * stableSubDensity (2 * β) 1 u) =
        ∫ u, (Ioc (0 : ℝ) x).indicator 1 (t ^ β * u ^ (-β)) * stableSubDensity (2 * β) 1 u := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      by_cases hu : 0 < u
      · simp [hu]
      · have hu_le : u ≤ 0 := le_of_not_gt hu
        have hsd : stableSubDensity (2 * β) 1 u = 0 :=
          stableSubDensity_of_nonpos_right hα0 hα2 1 hu_le
        simp [hu, hsd]
    rw [hIoi_rhs]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : 0 < u
    · have hgu_pos : 0 < t ^ β * u ^ (-β) :=
        mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hu _)
      have hiff : t ^ β * u ^ (-β) ≤ x ↔ t * x ^ (-1 / β) ≤ u := by
        constructor
        · intro hle
          have h1 : u ^ (-β) ≤ x * t ^ (-β) := by
            have : t ^ (-β) * (t ^ β * u ^ (-β)) ≤ t ^ (-β) * x :=
              mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht.le _)
            rwa [← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul,
              mul_comm] at this
          have hexp1 : (-β) * (-1 / β) = 1 := by field_simp [hβ0.ne']
          have h2 : (x * t ^ (-β)) ^ (-1 / β) ≤ (u ^ (-β)) ^ (-1 / β) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hu _) h1
              (div_nonpos_of_nonpos_of_nonneg (by norm_num) hβ0.le)
          rw [Real.mul_rpow hx.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
            ← Real.rpow_mul hu.le, hexp1, Real.rpow_one, Real.rpow_one, mul_comm] at h2
          exact h2
        · intro hge
          have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos ht (Real.rpow_pos_of_pos hx _)) hge
            (by linarith : -β ≤ 0)
          rw [Real.mul_rpow ht.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le] at h1
          have hexp : (-1 / β) * (-β) = 1 := by field_simp [hβ0.ne']
          rw [hexp, Real.rpow_one] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.le β)
          rwa [← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul] at h2
      by_cases hmem : t * x ^ (-1 / β) ≤ u
      · have hmem' : t ^ β * u ^ (-β) ∈ Ioc 0 x := ⟨hgu_pos, hiff.mpr hmem⟩
        simp [hmem, hmem']
      · have hmem' : t ^ β * u ^ (-β) ∉ Ioc 0 x := fun h ↦ hmem (hiff.mp h.2)
        simp [hmem, hmem']
    · have hu_le : u ≤ 0 := le_of_not_gt hu
      have hsd : stableSubDensity (2 * β) 1 u = 0 :=
        stableSubDensity_of_nonpos_right hα0 hα2 1 hu_le
      have hnot_ici : u ∉ Ici (t * x ^ (-1 / β)) := by
        simp only [mem_Ici, not_le]
        exact lt_of_le_of_lt hu_le (mul_pos ht (Real.rpow_pos_of_pos hx _))
      simp [hsd, hnot_ici]
  rw [hrhs]
  have hae_eq : {ω | inverseStableSubordinator t ω ≤ x} =ᵐ[stableSubPathLaw (2 * β)]
      {ω | t ≤ (subordinatorEval (Real.toNNReal x) ω : ℝ)} := by
    have hatom :
        (stableSubPathLaw (2 * β)) {ω | (subordinatorEval (Real.toNNReal x) ω : ℝ) = t} = 0 := by
      have hmap := map_subordinatorEval_stableSubPathLaw hα0 hα2 (Real.toNNReal x)
      have hmeas : Measurable (fun ω : ℚ → ℝ ↦ (subordinatorEval (Real.toNNReal x) ω : ℝ)) :=
        measurable_coe_nnreal_real.comp (measurable_subordinatorEval _)
      have h1 : (stableSubPathLaw (2 * β)) {ω | (subordinatorEval (Real.toNNReal x) ω : ℝ) = t} =
          stableSubMeasure (2 * β) (Real.toNNReal x : ℝ) {t} := by
        rw [← hmap, Measure.map_apply hmeas (measurableSet_singleton t)]; rfl
      rw [h1, stableSubMeasure_eq_withDensity hα0 hα2
        (by simpa [Real.coe_toNNReal _ hx.le] using hx)]
      simp
    filter_upwards [tendsto_subordinatorEval_nat_atTop_ae hβ0 hβ1,
      compl_mem_ae_iff.mpr hatom] with ω hω_top hne_t
    simp only [mem_compl_iff, mem_ofPred_eq] at hne_t
    constructor
    · intro hEx
      have hne : {τ : ℝ | 0 < τ ∧ t < (subordinatorEval (Real.toNNReal τ) ω : ℝ)}.Nonempty := by
        obtain ⟨M, hM⟩ := eventually_atTop.mp (hω_top.eventually_gt_atTop t)
        refine ⟨max M 1, by positivity, ?_⟩
        have hmono : (subordinatorEval (M : ℝ≥0) ω : ℝ) ≤
            (subordinatorEval (Real.toNNReal (max (M : ℝ) 1)) ω : ℝ) := by
          refine NNReal.coe_le_coe.mpr (subordinatorEval_monotone ω ?_)
          rw [Real.le_toNNReal_iff_coe_le (by positivity)]
          exact le_max_left _ _
        exact lt_of_lt_of_le (hM M le_rfl) hmono
      have hcont : ContinuousWithinAt
          (fun r : ℝ ↦ (subordinatorEval (Real.toNNReal r) ω : ℝ)) (Ici x) x := by
        have hc1 := NNReal.continuous_coe.continuousAt.comp_continuousWithinAt
          (continuousWithinAt_subordinatorEval ω (Real.toNNReal x))
        have hc2 : ContinuousWithinAt Real.toNNReal (Ici x) x :=
          continuous_real_toNNReal.continuousWithinAt
        exact hc1.comp hc2 fun r hr ↦ Real.toNNReal_le_toNNReal hr
      have htend_seq : Tendsto (fun n : ℕ ↦
          (subordinatorEval (Real.toNNReal (x + (1 : ℝ) / (n + 1 : ℕ))) ω : ℝ))
          atTop (𝓝 (subordinatorEval (Real.toNNReal x) ω : ℝ)) := by
        refine hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
        · have h_add : Tendsto (fun n : ℕ ↦ x + (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (x + 0)) :=
            tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using h_add
        · exact Eventually.of_forall fun n ↦ by
            simp only [Nat.cast_add, Nat.cast_one, one_div, mem_Ici, le_add_iff_nonneg_right]
            positivity
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend_seq fun n ↦ ?_
      have hlt_n : inverseStableSubordinator t ω < x + (1 : ℝ) / (n + 1 : ℕ) :=
        lt_of_le_of_lt hEx (by linarith [show (0 : ℝ) < (1 : ℝ) / (n + 1 : ℕ) by positivity])
      exact le_subordinatorEval_of_inverseStableSubordinator_lt hne hlt_n
    · intro htx
      have hgt : t < (subordinatorEval (Real.toNNReal x) ω : ℝ) :=
        lt_of_le_of_ne htx (Ne.symm hne_t)
      exact inverseStableSubordinator_le_of_lt_subordinatorEval hx hgt
  rw [measureReal_congr hae_eq]
  have hmap_x := map_subordinatorEval_stableSubPathLaw hα0 hα2 (Real.toNNReal x)
  have hmeas_x : Measurable (fun ω : ℚ → ℝ ↦ (subordinatorEval (Real.toNNReal x) ω : ℝ)) :=
    measurable_coe_nnreal_real.comp (measurable_subordinatorEval _)
  have hx_coe : (Real.toNNReal x : ℝ) = x := Real.coe_toNNReal x hx.le
  have hprob_x :
      (stableSubPathLaw (2 * β)).real {ω | t ≤ (subordinatorEval (Real.toNNReal x) ω : ℝ)} =
        (stableSubMeasure (2 * β) x).real (Ici t) := by
    rw [measureReal_def, measureReal_def]
    conv_rhs => rw [← hx_coe, ← hmap_x, Measure.map_apply hmeas_x measurableSet_Ici]
    rfl
  rw [hprob_x, ← stableSubMeasure_map_scale hα0 hα2 hx, measureReal_def,
    Measure.map_apply (measurable_const_mul _) measurableSet_Ici]
  have hpre : (fun s : ℝ ↦ x ^ (2 / (2 * β)) * s) ⁻¹' Ici t = Ici (t * x ^ (-1 / β)) := by
    ext s
    simp only [mem_preimage, mem_Ici]
    have hpow_pos : 0 < x ^ (2 / (2 * β)) := Real.rpow_pos_of_pos hx _
    have hinv : (x ^ (2 / (2 * β)))⁻¹ = x ^ (-1 / β) := by
      rw [← Real.rpow_neg hx.le]; congr 1; field_simp [hβ0.ne']
    constructor
    · intro hs
      have h1 := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hpow_pos.le)
      rw [inv_mul_cancel_left₀ hpow_pos.ne', hinv, mul_comm] at h1
      exact h1
    · intro hs
      have h1 := mul_le_mul_of_nonneg_left hs hpow_pos.le
      have hmul_id : t * (x ^ (2 / (2 * β)) * (x ^ (2 / (2 * β)))⁻¹) ≤ x ^ (2 / (2 * β)) * s := by
        calc t * (x ^ (2 / (2 * β)) * (x ^ (2 / (2 * β)))⁻¹)
            = x ^ (2 / (2 * β)) * (t * x ^ (-1 / β)) := by rw [← hinv]; ring
          _ ≤ x ^ (2 / (2 * β)) * s := h1
      rwa [mul_inv_cancel₀ hpow_pos.ne', mul_one] at hmul_id
  rw [hpre, stableSubMeasure_eq_withDensity hα0 hα2 one_pos,
    withDensity_apply _ measurableSet_Ici,
    ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun u ↦ stableSubDensity_nonneg (2 * β) 1 u)
      (measurable_stableSubDensity (2 * β) 1).aestronglyMeasurable]

end InverseStableDensity

/-! ### Part 3: Fractional moments (`Proposition 2.1(i)`) -/

section FractionalMoments

/-- Moment prefactor `C(λ, β) = Γ(λ + 1) / Γ(λ * β + 1)` from `Proposition 2.1(i)`. -/
noncomputable def inverseStableMomentConst (lam β : ℝ) : ℝ :=
  Real.Gamma (lam + 1) / Real.Gamma (lam * β + 1)

/-- Unfolding identity for `inverseStableMomentConst`. -/
theorem inverseStableMomentConst_def (lam β : ℝ) :
    inverseStableMomentConst lam β = Real.Gamma (lam + 1) / Real.Gamma (lam * β + 1) := rfl

/-- Nonnegativity of `inverseStableMomentConst lam β` for `0 ≤ lam` and `0 ≤ β`. -/
theorem inverseStableMomentConst_nonneg {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 ≤ β) :
    0 ≤ inverseStableMomentConst lam β :=
  div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
    (Real.Gamma_pos_of_pos (by nlinarith)).le

/-- Strict positivity of `inverseStableMomentConst lam β` for `0 ≤ lam` and `0 ≤ β`. -/
theorem inverseStableMomentConst_pos {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 ≤ β) :
    0 < inverseStableMomentConst lam β :=
  div_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by nlinarith))

/-- Evaluation `C(1, β) = 1 / Γ(β + 1)` at `λ = 1`. -/
@[simp]
theorem inverseStableMomentConst_one (β : ℝ) :
    inverseStableMomentConst 1 β = 1 / Real.Gamma (β + 1) := by
  simp [inverseStableMomentConst, Real.Gamma_add_one one_ne_zero]

/-- Negative moment formula `∫ u in Ioi 0, u ^ (-r) * 𝒟_β(u) = Γ(r / β) / (β * Γ(r))` for
`0 < β < 1` and `0 < r`. -/
theorem integral_rpow_neg_mul_stableSubDensity_one {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hr : 0 < r) :
    (∫ u in Ioi (0 : ℝ), u ^ (-r) * stableSubDensity (2 * β) 1 u) =
      Real.Gamma (r / β) / (β * Real.Gamma r) := by
  have hα0 : 0 < 2 * β := by linarith
  have hα2 : 2 * β < 2 := by linarith
  have hΓr : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  have hΓ_eq : Real.Gamma r = ∫ z in Ioi (0 : ℝ), z ^ (r - 1) * Real.exp (-z) := by
    rw [Real.Gamma_eq_integral hr]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ mul_comm _ _
  have hrpow_id : ∀ u ∈ Ioi (0 : ℝ),
      u ^ (-r) = (Real.Gamma r)⁻¹ * ∫ z in Ioi (0 : ℝ), z ^ (r - 1) * Real.exp (-(z * u)) := by
    intro u hu
    have hchg := MeasureTheory.integral_comp_mul_right_Ioi
      (fun w : ℝ ↦ w ^ (r - 1) * Real.exp (-w)) 0 hu
    simp only [zero_mul, smul_eq_mul] at hchg
    have hpull : ∫ z in Ioi (0 : ℝ), (z * u) ^ (r - 1) * Real.exp (-(z * u)) =
        u ^ (r - 1) * ∫ z in Ioi (0 : ℝ), z ^ (r - 1) * Real.exp (-(z * u)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      rw [Real.mul_rpow hz.le hu.le]; ring
    rw [hpull, ← hΓ_eq] at hchg
    have hur : u ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
    have hu_pow : u ^ (-r) = u⁻¹ * (u ^ (r - 1))⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_neg hu.le, ← Real.rpow_add hu]; congr 1; ring
    rw [hu_pow]
    have hval : ∫ z in Ioi (0 : ℝ), z ^ (r - 1) * Real.exp (-(z * u)) =
        (u ^ (r - 1))⁻¹ * (u⁻¹ * Real.Gamma r) := by
      rw [← hchg, inv_mul_cancel_left₀ hur]
    rw [hval]
    field_simp [hΓr.ne', hu.ne', hur]
  have hint_lhs := integrableOn_rpow_neg_mul_stableSubDensity hα0 hα2 one_pos hr
  have hnn_lhs : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ u ^ (-r) * stableSubDensity (2 * β) 1 u :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
      mul_nonneg (Real.rpow_nonneg hu.le _) (stableSubDensity_nonneg (2 * β) 1 u)
  have hmeas2 : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal
        (p.2 ^ (r - 1) * Real.exp (-(p.2 * p.1)) * stableSubDensity (2 * β) 1 p.1)) := by
    refine Measurable.ennreal_ofReal ?_
    exact ((measurable_snd.pow_const (r - 1)).mul
      (Real.measurable_exp.comp (measurable_snd.mul measurable_fst).neg)).mul
      ((measurable_stableSubDensity (2 * β) 1).comp measurable_fst)
  have hmeas_inner : Measurable (fun u : ℝ ↦ ∫⁻ z in Ioi (0 : ℝ),
      ENNReal.ofReal (z ^ (r - 1) * Real.exp (-(z * u)) * stableSubDensity (2 * β) 1 u)) :=
    hmeas2.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
  have hlint_lhs :
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-r) * stableSubDensity (2 * β) 1 u) =
        ENNReal.ofReal (Real.Gamma r)⁻¹ *
          ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z ^ (r - 1) * Real.exp (-z ^ β)) := by
    have hstep1 :
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-r) * stableSubDensity (2 * β) 1 u) =
          ENNReal.ofReal (Real.Gamma r)⁻¹ *
            ∫⁻ u in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ),
              ENNReal.ofReal
                (z ^ (r - 1) * Real.exp (-(z * u)) * stableSubDensity (2 * β) 1 u) := by
      rw [← lintegral_const_mul _ hmeas_inner]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [hrpow_id u hu]
      have hint_z :
          IntegrableOn (fun z : ℝ ↦ z ^ (r - 1) * Real.exp (-(z * u))) (Ioi 0) volume := by
        have h0 : IntegrableOn (fun w : ℝ ↦ w ^ (r - 1) * Real.exp (-w)) (Ioi 0) volume := by
          simpa [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := r - 1)
            (by linarith) one_pos
        have h1 :
            IntegrableOn (fun z : ℝ ↦ (z * u) ^ (r - 1) * Real.exp (-(z * u)))
              (Ioi 0) volume := by
          have hind : Integrable (fun z : ℝ ↦ (Ioi (0 : ℝ)).indicator
              (fun w : ℝ ↦ w ^ (r - 1) * Real.exp (-w)) (z * u)) volume :=
            ((integrable_indicator_iff measurableSet_Ioi).mpr h0).comp_mul_right' hu.ne'
          rw [← integrable_indicator_iff measurableSet_Ioi]
          refine hind.congr (ae_of_all _ fun z ↦ ?_)
          by_cases hz : 0 < z
          · simp [hz, mul_pos hz hu]
          · have hzu : ¬ 0 < z * u := fun h ↦ hz ((mul_pos_iff_of_pos_right hu).mp h)
            simp [hz, hzu]
        refine IntegrableOn.congr_fun (h1.const_mul (u ^ (r - 1))⁻¹)
          (fun z hz ↦ ?_) measurableSet_Ioi
        rw [Real.mul_rpow hz.le hu.le]
        have hur : u ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
        field_simp [hur]
      have hmul_int := hint_z.mul_const (stableSubDensity (2 * β) 1 u)
      rw [mul_assoc, ← integral_mul_const,
        ENNReal.ofReal_mul (inv_nonneg.mpr hΓr.le),
        ofReal_integral_eq_lintegral_ofReal hmul_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦
            mul_nonneg (mul_nonneg (Real.rpow_nonneg hz.le _) (Real.exp_pos _).le)
              (stableSubDensity_nonneg (2 * β) 1 u))]
    rw [hstep1, lintegral_lintegral_swap hmeas2.aemeasurable]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have hm_u : Measurable (fun u : ℝ ↦ Real.exp (-(z * u)) * stableSubDensity (2 * β) 1 u) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
        (measurable_stableSubDensity (2 * β) 1)
    have hint_u : IntegrableOn (fun u : ℝ ↦ Real.exp (-(z * u)) * stableSubDensity (2 * β) 1 u)
        (Ioi 0) volume := by
      refine (integrableOn_stableSubDensity (2 * β) 1).mono' hm_u.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg
        (mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg (2 * β) 1 u))]
      exact mul_le_of_le_one_left (stableSubDensity_nonneg (2 * β) 1 u)
        (Real.exp_le_one_iff.mpr (by nlinarith [hz.le, hu.le]))
    have hmul : ∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal (z ^ (r - 1) * Real.exp (-(z * u)) * stableSubDensity (2 * β) 1 u) =
        ENNReal.ofReal (z ^ (r - 1)) * ∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(z * u)) * stableSubDensity (2 * β) 1 u) := by
      rw [← lintegral_const_mul _ hm_u.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hz.le _)]
    have hlap := laplace_stableSubDensity hα0 hα2 one_pos hz.le
    have hα_half : (2 * β) / 2 = β := by ring
    rw [hα_half, one_mul] at hlap
    rw [hmul, ← ofReal_integral_eq_lintegral_ofReal hint_u
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦
          mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg (2 * β) 1 u)),
      hlap, ← ENNReal.ofReal_mul (Real.rpow_nonneg hz.le _)]
  have hint_rhs : IntegrableOn (fun z : ℝ ↦ z ^ (r - 1) * Real.exp (-z ^ β)) (Ioi 0) volume :=
    integrableOn_rpow_mul_exp_neg_rpow (by linarith) hβ0
  have hnn_rhs : ∀ᵐ z ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ z ^ (r - 1) * Real.exp (-z ^ β) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦
      mul_nonneg (Real.rpow_nonneg hz.le _) (Real.exp_pos _).le
  have hreal_eq :
      (∫ u in Ioi (0 : ℝ), u ^ (-r) * stableSubDensity (2 * β) 1 u) =
        (Real.Gamma r)⁻¹ * ∫ z in Ioi (0 : ℝ), z ^ (r - 1) * Real.exp (-z ^ β) := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn_lhs hint_lhs.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hnn_rhs hint_rhs.aestronglyMeasurable,
      hlint_lhs, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hΓr.le)]
  rw [hreal_eq, integral_rpow_mul_exp_neg_rpow hβ0 (by linarith)]
  have hr_sub : (r - 1 + 1) / β = r / β := by ring
  rw [hr_sub]
  field_simp [hβ0.ne', hΓr.ne']

/-- Integrability of `r ^ lam * inverseStableDensity β r t` on `(0, ∞)` for `0 < β < 1`,
`0 < t`, and `0 < lam`. -/
theorem integrableOn_rpow_mul_inverseStableDensity {β t lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) (hlam : 0 < lam) :
    IntegrableOn (fun r : ℝ ↦ r ^ lam * inverseStableDensity β r t) (Ioi 0) volume := by
  have hmeas : Measurable (fun r : ℝ ↦ r ^ lam * inverseStableDensity β r t) :=
    (measurable_id.pow_const lam).mul (measurable_inverseStableDensity β t)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnn : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ r ^ lam * inverseStableDensity β r t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
      mul_nonneg (Real.rpow_nonneg hr.le _) (inverseStableDensity_nonneg hβ0 r t)
  have hcov := setIntegral_mul_inverseStableDensity hβ0 ht (fun r : ℝ ↦ r ^ lam)
  have hlint_eq : ∫⁻ r in Ioi (0 : ℝ), ‖r ^ lam * inverseStableDensity β r t‖ₑ =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ lam * inverseStableDensity β r t) :=
    lintegral_congr_ae (hnn.mono fun r hr ↦ Real.eNorm_eq_ofReal hr)
  rw [hlint_eq]
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  have hzero : (∫ r in Ioi (0 : ℝ), r ^ lam * inverseStableDensity β r t) = 0 := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable, htop, ENNReal.toReal_top]
  have hpos : 0 < ∫ r in Ioi (0 : ℝ), r ^ lam * inverseStableDensity β r t := by
    rw [hcov]
    have hpull :
        (∫ u in Ioi (0 : ℝ), (t ^ β * u ^ (-β)) ^ lam * stableSubDensity (2 * β) 1 u) =
          t ^ (lam * β) * ∫ u in Ioi (0 : ℝ), u ^ (-(lam * β)) * stableSubDensity (2 * β) 1 u := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hu.le _),
        ← Real.rpow_mul ht.le, ← Real.rpow_mul hu.le]
      have hexp1 : β * lam = lam * β := mul_comm _ _
      have hexp2 : (-β) * lam = -(lam * β) := by ring
      rw [hexp1, hexp2]; ring
    rw [hpull, integral_rpow_neg_mul_stableSubDensity_one hβ0 hβ1 (mul_pos hlam hβ0)]
    exact mul_pos (Real.rpow_pos_of_pos ht _)
      (div_pos (Real.Gamma_pos_of_pos (by positivity))
        (mul_pos hβ0 (Real.Gamma_pos_of_pos (by positivity))))
  linarith

/-- **Proposition 2.1(i)** (`\label{equ2.1}`): for `0 < β < 1`, `0 < t`, and `0 < lam`,
`∫ r in Ioi 0, r ^ lam * inverseStableDensity β r t =
  inverseStableMomentConst lam β * t ^ (lam * β)`,
with `inverseStableMomentConst lam β = Γ(lam + 1) / Γ(lam * β + 1)`. -/
theorem integral_rpow_mul_inverseStableDensity {β t lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) (hlam : 0 < lam) :
    (∫ r in Ioi (0 : ℝ), r ^ lam * inverseStableDensity β r t) =
      inverseStableMomentConst lam β * t ^ (lam * β) := by
  rw [setIntegral_mul_inverseStableDensity hβ0 ht (fun r : ℝ ↦ r ^ lam)]
  have hpull :
      (∫ u in Ioi (0 : ℝ), (t ^ β * u ^ (-β)) ^ lam * stableSubDensity (2 * β) 1 u) =
        t ^ (lam * β) * ∫ u in Ioi (0 : ℝ), u ^ (-(lam * β)) * stableSubDensity (2 * β) 1 u := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hu.le _),
      ← Real.rpow_mul ht.le, ← Real.rpow_mul hu.le]
    have hexp1 : β * lam = lam * β := mul_comm _ _
    have hexp2 : (-β) * lam = -(lam * β) := by ring
    rw [hexp1, hexp2]; ring
  rw [hpull, integral_rpow_neg_mul_stableSubDensity_one hβ0 hβ1 (mul_pos hlam hβ0)]
  have hdiv : (lam * β) / β = lam := by field_simp [hβ0.ne']
  rw [hdiv, inverseStableMomentConst_def]
  have hΓ1 : Real.Gamma (lam + 1) = lam * Real.Gamma lam := Real.Gamma_add_one hlam.ne'
  have hΓ2 : Real.Gamma (lam * β + 1) = (lam * β) * Real.Gamma (lam * β) :=
    Real.Gamma_add_one (mul_pos hlam hβ0).ne'
  rw [hΓ1, hΓ2]
  have hβ_ne : β ≠ 0 := hβ0.ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hΓ_ne : Real.Gamma (lam * β) ≠ 0 := (Real.Gamma_pos_of_pos (mul_pos hlam hβ0)).ne'
  field_simp [hβ_ne, hlam_ne, hΓ_ne]

/-- First moment (`λ = 1`) of the inverse `β`-stable subordinator:
`∫ r in Ioi 0, r * inverseStableDensity β r t = inverseStableMomentConst 1 β * t ^ β`. -/
theorem integral_id_mul_inverseStableDensity {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) :
    (∫ r in Ioi (0 : ℝ), r * inverseStableDensity β r t) =
      inverseStableMomentConst 1 β * t ^ β := by
  simpa using integral_rpow_mul_inverseStableDensity hβ0 hβ1 ht one_pos

/-- Pathwise expectation formula for **Proposition 2.1(i)**: under `stableSubPathLaw (2 * β)`,
`∫ ω, (inverseStableSubordinator t ω) ^ lam ∂(stableSubPathLaw (2 * β)) =
  inverseStableMomentConst lam β * t ^ (lam * β)` for `0 < β < 1`, `0 < t`, and `0 < lam`. -/
theorem expectation_rpow_inverseStableSubordinator {β t lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) (hlam : 0 < lam) :
    (∫ ω, (inverseStableSubordinator t ω) ^ lam ∂(stableSubPathLaw (2 * β))) =
      inverseStableMomentConst lam β * t ^ (lam * β) := by
  rw [← integral_rpow_mul_inverseStableDensity hβ0 hβ1 ht hlam]
  let P := stableSubPathLaw (2 * β)
  have hmeas_E : Measurable (inverseStableSubordinator t) := measurable_inverseStableSubordinator t
  have hmeas_pow : Measurable (fun ω : ℚ → ℝ ↦ (inverseStableSubordinator t ω) ^ lam) :=
    hmeas_E.pow_const lam
  have hnn_omega : ∀ ω, 0 ≤ (inverseStableSubordinator t ω) ^ lam :=
    fun ω ↦ Real.rpow_nonneg (inverseStableSubordinator_nonneg t ω) _
  have hnn_r : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ r ^ lam * inverseStableDensity β r t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
      mul_nonneg (Real.rpow_nonneg hr.le _) (inverseStableDensity_nonneg hβ0 r t)
  have hint_r := integrableOn_rpow_mul_inverseStableDensity hβ0 hβ1 ht hlam
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn_omega) hmeas_pow.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnn_r hint_r.aestronglyMeasurable]
  congr 1
  rw [lintegral_eq_lintegral_meas_lt P (ae_of_all _ hnn_omega) hmeas_pow.aemeasurable]
  have hfin_oi : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (inverseStableDensity β r t)) ≠ ⊤ := by
    have hint_top := (integrableOn_inverseStableDensity hβ0 hβ1 ht).2
    rw [HasFiniteIntegral] at hint_top
    have heq_norm : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (inverseStableDensity β r t)) =
        ∫⁻ r in Ioi (0 : ℝ), ‖inverseStableDensity β r t‖ₑ :=
      lintegral_congr fun r ↦ (Real.eNorm_eq_ofReal (inverseStableDensity_nonneg hβ0 r t)).symm
    rw [heq_norm]
    exact hint_top.ne
  have htail : ∀ u ∈ Ioi (0 : ℝ),
      P {ω | u < (inverseStableSubordinator t ω) ^ lam} =
        ∫⁻ r in Ioi (u ^ (1 / lam)), ENNReal.ofReal (inverseStableDensity β r t) := by
    intro u hu
    have hux : 0 < u ^ (1 / lam) := Real.rpow_pos_of_pos hu _
    have hset : {ω | u < (inverseStableSubordinator t ω) ^ lam} =
        {ω | u ^ (1 / lam) < inverseStableSubordinator t ω} := by
      ext ω
      simp only [mem_ofPred_eq]
      constructor
      · intro h
        have h1 := Real.rpow_lt_rpow hu.le h (by positivity : 0 < 1 / lam)
        rw [← Real.rpow_mul (inverseStableSubordinator_nonneg t ω),
          mul_one_div_cancel hlam.ne', Real.rpow_one] at h1
        exact h1
      · intro h
        have h1 := Real.rpow_lt_rpow hux.le h hlam
        rw [← Real.rpow_mul hu.le, one_div_mul_cancel hlam.ne', Real.rpow_one] at h1
        exact h1
    rw [hset]
    have hcompl : P {ω | u ^ (1 / lam) < inverseStableSubordinator t ω} +
        P {ω | inverseStableSubordinator t ω ≤ u ^ (1 / lam)} = 1 := by
      have hdisj : Disjoint {ω | u ^ (1 / lam) < inverseStableSubordinator t ω}
          {ω | inverseStableSubordinator t ω ≤ u ^ (1 / lam)} := by
        refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
        simp only [mem_ofPred_eq] at h1 h2
        exact not_lt_of_ge h2 h1
      have hunion : {ω | u ^ (1 / lam) < inverseStableSubordinator t ω} ∪
          {ω | inverseStableSubordinator t ω ≤ u ^ (1 / lam)} = univ := by
        ext ω; simp [lt_or_ge]
      rw [← measure_union hdisj (hmeas_E measurableSet_Iic), hunion, measure_univ]
    have hfin : (∫⁻ r in Ioc (0 : ℝ) (u ^ (1 / lam)),
        ENNReal.ofReal (inverseStableDensity β r t)) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_oi (lintegral_mono_set Ioc_subset_Ioi_self)
    have hle_meas : P {ω | inverseStableSubordinator t ω ≤ u ^ (1 / lam)} =
        ∫⁻ r in Ioc (0 : ℝ) (u ^ (1 / lam)), ENNReal.ofReal (inverseStableDensity β r t) := by
      have hreal := prob_inverseStableSubordinator_le_eq_integral hβ0 hβ1 ht hux
      rw [measureReal_def,
        integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun r ↦ inverseStableDensity_nonneg hβ0 r t)
          (measurable_inverseStableDensity β t).aestronglyMeasurable] at hreal
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) hfin).mp hreal
    have hsplit :
        (∫⁻ r in Ioc (0 : ℝ) (u ^ (1 / lam)), ENNReal.ofReal (inverseStableDensity β r t)) +
          (∫⁻ r in Ioi (u ^ (1 / lam)), ENNReal.ofReal (inverseStableDensity β r t)) = 1 := by
      rw [← lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same, Ioc_union_Ioi_eq_Ioi hux.le]
      have h1 := setIntegral_inverseStableDensity_Ioi hβ0 hβ1 ht
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun r ↦ inverseStableDensity_nonneg hβ0 r t)
        (measurable_inverseStableDensity β t).aestronglyMeasurable] at h1
      exact (ENNReal.toReal_eq_toReal_iff' hfin_oi ENNReal.one_ne_top).mp (by simpa using h1)
    rw [hle_meas, add_comm] at hcompl
    exact (ENNReal.add_right_inj hfin).mp (hcompl.trans hsplit.symm)
  rw [setLIntegral_congr_fun measurableSet_Ioi htail]
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2 ^ lam}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_fst (measurable_snd.pow_const lam)
  have htonelli := lintegral_lintegral_swap
    (f := fun u r : ℝ ↦ S.indicator (fun _ ↦ ENNReal.ofReal (inverseStableDensity β r t)) (u, r))
    (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume.restrict (Ioi (0 : ℝ)))
    ((Measurable.ennreal_ofReal
      ((measurable_inverseStableDensity β t).comp measurable_snd)).indicator
      hS_meas).aemeasurable
  have hlhs_eq :
      (∫⁻ u in Ioi (0 : ℝ), ∫⁻ r in Ioi (u ^ (1 / lam)),
        ENNReal.ofReal (inverseStableDensity β r t)) =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ),
        S.indicator (fun _ ↦ ENNReal.ofReal (inverseStableDensity β r t)) (u, r) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hux : 0 < u ^ (1 / lam) := Real.rpow_pos_of_pos hu _
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr0 : (0 : ℝ) < r
    · have hiff : r ∈ Ioi (u ^ (1 / lam)) ↔ (u, r) ∈ S := by
        simp only [S, mem_Ioi, mem_ofPred_eq]
        constructor
        · intro h
          have h1 := Real.rpow_lt_rpow hux.le h hlam
          rw [← Real.rpow_mul hu.le, one_div_mul_cancel hlam.ne', Real.rpow_one] at h1
          exact h1
        · intro h
          have h1 := Real.rpow_lt_rpow hu.le h (by positivity : 0 < 1 / lam)
          rw [← Real.rpow_mul hr0.le, mul_one_div_cancel hlam.ne', Real.rpow_one] at h1
          exact h1
      by_cases hmem : r ∈ Ioi (u ^ (1 / lam))
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (mem_Ioi.mpr hr0),
          Set.indicator_of_mem (hiff.mp hmem)]
      · have hnot : (u, r) ∉ S := fun h ↦ hmem (hiff.mpr h)
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_mem (mem_Ioi.mpr hr0),
          Set.indicator_of_notMem hnot]
    · have hnot1 : r ∉ Ioi (u ^ (1 / lam)) := fun h ↦ hr0 (lt_trans hux h)
      have hnot2 : r ∉ Ioi (0 : ℝ) := hr0
      rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
  have hrhs_eq :
      (∫⁻ r in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
        S.indicator (fun _ ↦ ENNReal.ofReal (inverseStableDensity β r t)) (u, r)) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ lam * inverseStableDensity β r t) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hrlam_pos : 0 < r ^ lam := Real.rpow_pos_of_pos hr _
    have hinner :
        (∫⁻ u in Ioi (0 : ℝ),
          S.indicator (fun _ ↦ ENNReal.ofReal (inverseStableDensity β r t)) (u, r)) =
        ∫⁻ u in Ioo (0 : ℝ) (r ^ lam), ENNReal.ofReal (inverseStableDensity β r t) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu0 : (0 : ℝ) < u
      · have hiff : u ∈ Ioo (0 : ℝ) (r ^ lam) ↔ (u, r) ∈ S := by
          simp [S, hu0]
        by_cases hmem : u ∈ Ioo (0 : ℝ) (r ^ lam)
        · rw [Set.indicator_of_mem (mem_Ioi.mpr hu0), Set.indicator_of_mem (hiff.mp hmem),
            Set.indicator_of_mem hmem]
        · have hnot : (u, r) ∉ S := fun h ↦ hmem (hiff.mpr h)
          rw [Set.indicator_of_mem (mem_Ioi.mpr hu0), Set.indicator_of_notMem hnot,
            Set.indicator_of_notMem hmem]
      · have hnot1 : u ∉ Ioi (0 : ℝ) := hu0
        have hnot2 : u ∉ Ioo (0 : ℝ) (r ^ lam) := fun h ↦ hu0 h.1
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
    rw [hinner, setLIntegral_const, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_mul hrlam_pos.le, mul_comm]
  rw [hlhs_eq, htonelli, hrhs_eq]

end FractionalMoments

end Papers.arxiv_2501_05804
