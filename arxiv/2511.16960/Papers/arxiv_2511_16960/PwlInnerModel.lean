module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibshankar Dey, Sanjay Mehrotra, Anirudh
   Subramanyam, "On Solving Chance-Constrained Models with Gaussian Mixture Distribution",
   arXiv:2511.16960, https://arxiv.org/abs/2511.16960v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16960.PwlInnerApprox
public import PaperLib.Optimization.BigM.SOS2

import PaperLib.Probability.GaussianTail.NormalCdfCurvature
import PaperLib.Probability.GaussianTail.SzarekWerner
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Inner Mixed-Integer Reformulation, PWL-I Model, and Remark L858–860

This module formalizes the inner mixed-integer reformulation (Proposition 3), the PWL-I
chance-constrained optimization model, and Remark L858–860 from Section 3.2 of Dey, Mehrotra,
and Subramanyam, *On Solving Chance-Constrained Models with Gaussian Mixture Distribution*
(`arXiv:2511.16960v1`), together with compiling counterexamples for the literal source typos in
Section 3.2 and Proposition 3.

## Main declarations

- `Papers.arxiv_2511_16960.prop3_source_zPos_typo_counterexample`,
  `Papers.arxiv_2511_16960.SourceInnerG`,
  `Papers.arxiv_2511_16960.prop3_source_omitted_hL_counterexample`,
  `Papers.arxiv_2511_16960.prop3_source_tail_nonneg_counterexample`: literal source
  `\mathcal{G}(\check{z})` and counterexamples for Section 3.2 and Proposition 3 errata.
- `Papers.arxiv_2511_16960.InnerReformG`, `Papers.arxiv_2511_16960.innerReformG_iff`,
  `Papers.arxiv_2511_16960.exists_underPhi_ge_iff_nonempty_innerReformG`: repaired Proposition 3
  exact MIP reformulation (`prop:phi_pwl_inner_reformulation`).
- `Papers.arxiv_2511_16960.PwlInnerFeasible`,
  `Papers.arxiv_2511_16960.pwlInnerFeasibleSet`, `Papers.arxiv_2511_16960.pwlInnerOptVal`,
  `Papers.arxiv_2511_16960.pwlInnerFeasibleSet_subset_feasibleSet`,
  `Papers.arxiv_2511_16960.pwlInner_oversatisfies_chanceProb`,
  `Papers.arxiv_2511_16960.optVal_le_pwlInnerOptVal`: PWL-I model (`eq:ccp_pwl-inner`) and
  inner restriction containment / upper bound.
- `Papers.arxiv_2511_16960.exists_feasible_pwlInner_infeasible_witness`: Remark L858–860 witness
  where `(1)` is feasible while PWL-I is infeasible.

## Source correspondence

Anchored to `INFORMS-IJOC-Template.tex` (`arXiv:2511.16960v1`):
- Proposition 3 `\label{prop:phi_pwl_inner_reformulation}` / `\label{eq:reform-inner-sub}`
  (L811–L840, proof L1641–L1660).
- PWL-I `\label{eq:ccp_pwl-inner}` (L843–L856) and Remark (L858–L860).

## Formalization Notes

- Section 3.2 (L803) writes `h_i := \phi(\check{z}_i)` instead of `\phi(\check{z}_{-i})`
  (`prop3_source_zPos_typo_counterexample`), and Proposition 3 (`eq:reform-inner-sub`, L820–L833)
  omits `h_L` from the `t_2` union (`prop3_source_omitted_hL_counterexample`), flips the sign of
  `\underline{z}` (`-\underline{z} t_1 ≤ y_1`), imposes `h_L y_1 + h_L^0 t_1 ≥ 0` on the left
  tail (`prop3_source_tail_nonneg_counterexample`), and declares `y ∈ ℝ^3` while using `y_4`.
  Splitting the left tail into flat `0` (`t_0`) and linear `h_L` (`t_1`), including all `L + 1`
  tangents under `t_2`, and repairing the sign restores exactness (`innerReformG_iff`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_16960

/-! ### Private Helpers -/

private lemma sum_eq_zero_of_nonneg {m : ℕ} {α : Fin m → ℝ} (hnn : ∀ i, 0 ≤ α i)
    (hs : ∑ i : Fin m, α i = 0) : ∀ i, α i = 0 := fun i ↦
  (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp hs i (Finset.mem_univ i)

private lemma binary_fin4_cases {t : Fin 4 → ℝ}
    (hb : ∀ j : Fin 4, Optimization.IsBinary (t j)) (hs : t 0 + t 1 + t 2 + t 3 = 1) :
    (t 0 = 1 ∧ t 1 = 0 ∧ t 2 = 0 ∧ t 3 = 0) ∨ (t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 0 ∧ t 3 = 0) ∨
    (t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 1 ∧ t 3 = 0) ∨ (t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 0 ∧ t 3 = 1) := by
  rcases hb 0 with h0 | h0 <;> rcases hb 1 with h1 | h1 <;> rcases hb 2 with h2 | h2 <;>
    rcases hb 3 with h3 | h3 <;> simp_all
  linarith

private lemma binary_fin5_cases {t : Fin 5 → ℝ}
    (hb : ∀ j : Fin 5, Optimization.IsBinary (t j)) (hs : t 0 + t 1 + t 2 + t 3 + t 4 = 1) :
    (t 0 = 1 ∧ t 1 = 0 ∧ t 2 = 0 ∧ t 3 = 0 ∧ t 4 = 0) ∨
    (t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 0 ∧ t 3 = 0 ∧ t 4 = 0) ∨
    (t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 1 ∧ t 3 = 0 ∧ t 4 = 0) ∨
    (t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 4 = 0) ∨
    (t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 0 ∧ t 3 = 0 ∧ t 4 = 1) := by
  rcases hb 0 with h0 | h0 <;> rcases hb 1 with h1 | h1 <;> rcases hb 2 with h2 | h2 <;>
    rcases hb 3 with h3 | h3 <;> rcases hb 4 with h4 | h4 <;> simp_all
  all_goals linarith

private lemma binary_sum_one_exists_eq_one {m : ℕ} {α : Fin m → ℝ}
    (hb : ∀ i : Fin m, Optimization.IsBinary (α i)) (hs : ∑ i : Fin m, α i = 1) :
    ∃ i₀ : Fin m, α i₀ = 1 ∧ ∀ i : Fin m, i ≠ i₀ → α i = 0 := by
  have hne : ∃ i₀ : Fin m, α i₀ ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hs
  obtain ⟨i₀, hi₀⟩ := hne
  have hi₀1 : α i₀ = 1 := (hb i₀).eq_one_of_ne_zero hi₀
  have herase : ∑ i ∈ Finset.univ.erase i₀, α i = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i₀)
    linarith
  refine ⟨i₀, hi₀1, fun i hi ↦ ?_⟩
  have hle : α i ≤ ∑ j ∈ Finset.univ.erase i₀, α j :=
    Finset.single_le_sum (fun j _ ↦ (hb j).nonneg) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  linarith [(hb i).nonneg]

private noncomputable def bpSymmTwo : ValidBreakpoints 1 1 where
  hL := one_pos
  hR := one_pos
  zNeg := ![0, -2]
  zPos := ![0, 2]
  zNeg_zero := rfl
  zPos_zero := rfl
  strictAnti_zNeg := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  strictMono_zPos := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-! ### 1. Proposition 3: Exact Inner MIP Reformulation (`prop:phi_pwl_inner_reformulation`) -/

/-- Counterexample to the literal index typo `h_i := \phi(\check{z}_i)` in Section 3.2 (L803):
evaluating `\phi(\check{z}_1) z + (\Phi(\check{z}_1) - \phi(\check{z}_1) \check{z}_1)` at `z = -1`
with `\check{z}_1 = 2` strictly exceeds `\Phi(-1)`, violating `\underline{\Phi}(z) ≤ \Phi(z)`. -/
theorem prop3_source_zPos_typo_counterexample :
    ∃ B : ValidBreakpoints 1 1, B.zNeg (Fin.last 1) = -2 ∧ B.zPos (Fin.last 1) = 2 ∧
      cdf (gaussianReal 0 1) (-1) <
        gaussianPDFReal 0 1 (B.zPos 1) * (-1) +
          (cdf (gaussianReal 0 1) (B.zPos 1) -
            gaussianPDFReal 0 1 (B.zPos 1) * B.zPos 1) := by
  refine ⟨bpSymmTwo, rfl, rfl, ?_⟩
  have hz1 : bpSymmTwo.zPos 1 = 2 := rfl
  rw [hz1]
  have hcdf_neg1 : cdf (gaussianReal 0 1) (-1) < 1 / 2 := by
    rw [← gaussianQ_eq_cdf_neg 1, ← gaussianQ_zero]
    exact strictAnti_gaussianQ zero_lt_one
  have hQ2 : 2 * gaussianQ 2 < gaussianPDFReal 0 1 2 := mul_gaussianQ_lt_gaussianPDFReal 2
  have hexp : Real.exp (-2 : ℝ) < 1 / 4 := by
    have he1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    rw [Real.exp_neg]
    exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)).mpr (by linarith)
  have hsqpi : (2 : ℝ) < Real.sqrt (2 * Real.pi) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  have hφ2 : gaussianPDFReal 0 1 2 < 1 / 8 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ < 1 / 2 :=
      (inv_lt_iff_one_lt_mul₀ (Real.sqrt_pos.mpr (by positivity))).mpr (by linarith)
    nlinarith [Real.exp_pos (-2 : ℝ)]
  have hcdf_2 : cdf (gaussianReal 0 1) 2 = 1 - gaussianQ 2 := by
    rw [gaussianQ_eq_one_sub_cdf]; ring
  linarith

/-- Literal source formulation `\mathcal{G}(\check{z})` from `eq:reform-inner-sub` (L814–L836)
with `y : Fin 4 → ℝ` (so `y_4` parses) and intended `zNeg` coefficients, preserving the
`-zLo t_0 ≤ y_0` sign typo, the omission of `h_L` from `t_1`, and `h_L y_0 + h_L^0 t_0 ≥ 0`. -/
def SourceInnerG {L R : ℕ} (B : ValidBreakpoints L R) (zLo zHi : ℝ)
    (α : Fin L → ℝ) (t y : Fin 4 → ℝ) (zfrak : Fin L → ℝ) (z ζ : ℝ) : Prop :=
  (∀ i : Fin R, t 0 + t 1 + innerSlopeRight B i * y 2 + innerInterceptRight B i * t 2 +
      cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) * t 3 ≥ ζ) ∧
    (innerSlopeLeft B (Fin.last L) * y 0 + innerInterceptLeft B (Fin.last L) * t 0 +
      (∑ i : Fin L, (innerSlopeLeft B i.castSucc * zfrak i +
        innerInterceptLeft B i.castSucc * α i)) +
      t 2 + cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) * t 3 ≥ ζ) ∧
    innerSlopeLeft B (Fin.last L) * y 0 + innerInterceptLeft B (Fin.last L) * t 0 ≥ 0 ∧
    (∀ i : Fin L, Optimization.IsBinary (α i)) ∧
    (∀ j : Fin 4, Optimization.IsBinary (t j)) ∧
    t 0 + t 1 + t 2 + t 3 = 1 ∧
    z = y 0 + y 1 + y 2 + y 3 ∧
    (-zLo * t 0 ≤ y 0 ∧ y 0 ≤ B.zNeg (Fin.last L) * t 0) ∧
    t 1 = ∑ i : Fin L, α i ∧
    (∀ i : Fin L, B.zNeg i.succ * α i ≤ zfrak i ∧ zfrak i ≤ 0) ∧
    y 1 = ∑ i : Fin L, zfrak i ∧
    (0 ≤ y 2 ∧ y 2 ≤ B.zPos (Fin.last R) * t 2) ∧
    (B.zPos (Fin.last R) * t 3 ≤ y 3 ∧ y 3 ≤ zHi * t 3)

theorem sourceInnerG_def {L R : ℕ} (B : ValidBreakpoints L R) (zLo zHi : ℝ)
    (α : Fin L → ℝ) (t y : Fin 4 → ℝ) (zfrak : Fin L → ℝ) (z ζ : ℝ) :
    SourceInnerG B zLo zHi α t y zfrak z ζ =
      ((∀ i : Fin R, t 0 + t 1 + innerSlopeRight B i * y 2 + innerInterceptRight B i * t 2 +
          cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) * t 3 ≥ ζ) ∧
        (innerSlopeLeft B (Fin.last L) * y 0 + innerInterceptLeft B (Fin.last L) * t 0 +
          (∑ i : Fin L, (innerSlopeLeft B i.castSucc * zfrak i +
            innerInterceptLeft B i.castSucc * α i)) +
          t 2 + cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) * t 3 ≥ ζ) ∧
        innerSlopeLeft B (Fin.last L) * y 0 + innerInterceptLeft B (Fin.last L) * t 0 ≥ 0 ∧
        (∀ i : Fin L, Optimization.IsBinary (α i)) ∧
        (∀ j : Fin 4, Optimization.IsBinary (t j)) ∧
        t 0 + t 1 + t 2 + t 3 = 1 ∧
        z = y 0 + y 1 + y 2 + y 3 ∧
        (-zLo * t 0 ≤ y 0 ∧ y 0 ≤ B.zNeg (Fin.last L) * t 0) ∧
        t 1 = ∑ i : Fin L, α i ∧
        (∀ i : Fin L, B.zNeg i.succ * α i ≤ zfrak i ∧ zfrak i ≤ 0) ∧
        y 1 = ∑ i : Fin L, zfrak i ∧
        (0 ≤ y 2 ∧ y 2 ≤ B.zPos (Fin.last R) * t 2) ∧
        (B.zPos (Fin.last R) * t 3 ≤ y 3 ∧ y 3 ≤ zHi * t 3)) := by rfl

/-- Counterexample showing that omitting `h_L` from the `t_2` union in `eq:reform-inner-sub`
(L828) makes `(z, ζ) = (-3/2, \Phi(-2))` infeasible for `SourceInnerG` even though
`ζ ≤ \underline{\Phi}(z)`. -/
theorem prop3_source_omitted_hL_counterexample :
    ∃ B : ValidBreakpoints 1 1, B.zNeg (Fin.last 1) = -2 ∧ B.zPos (Fin.last 1) = 2 ∧
      let z : ℝ := -3 / 2
      let ζ : ℝ := cdf (gaussianReal 0 1) (-2)
      ζ ≤ underPhi B z ∧ ¬ ∃ α t y zfrak, SourceInnerG B (-10) 10 α t y zfrak z ζ := by
  refine ⟨bpSymmTwo, rfl, rfl, ?_, ?_⟩
  · have hmem : (-3 / 2 : ℝ) ∈ Set.Icc (bpSymmTwo.zNeg (Fin.last 1)) 0 := by
      change (-3 / 2 : ℝ) ∈ Set.Icc (-2) 0; norm_num
    rw [underPhi_eq_sup_tangent_of_Icc bpSymmTwo hmem]
    refine le_trans ?_ (Finset.le_sup' (fun i : Fin 2 ↦
      innerSlopeLeft bpSymmTwo i * (-3 / 2) + innerInterceptLeft bpSymmTwo i)
      (Finset.mem_univ (Fin.last 1)))
    have hpos : 0 < innerSlopeLeft bpSymmTwo (Fin.last 1) := innerSlopeLeft_pos _ _
    have hlast : bpSymmTwo.zNeg (Fin.last 1) = -2 := rfl
    rw [innerInterceptLeft_def, hlast]
    nlinarith
  · rintro ⟨α, t, y, zfrak, _, hL_ineq, _, _, htb, htsum, hyz, hy0, ht1, hzf, hy1, hy2, hy3⟩
    rcases binary_fin4_cases htb htsum with
      ⟨ht0, ht1', ht2, ht3⟩ | ⟨ht0, ht1', ht2, ht3⟩ |
      ⟨ht0, ht1', ht2, ht3⟩ | ⟨ht0, ht1', ht2, ht3⟩
    · have hzL : bpSymmTwo.zNeg (Fin.last 1) = -2 := rfl
      rw [ht0, hzL, mul_one] at hy0; linarith [hy0.1, hy0.2]
    · simp only [ht0, ht2, ht3, mul_zero] at hy0 hy2 hy3
      have hy0_0 : y 0 = 0 := by linarith
      have hy2_0 : y 2 = 0 := by linarith
      have hy3_0 : y 3 = 0 := by linarith
      have hα0 : α 0 = 1 := by rw [Fin.sum_univ_one] at ht1; linarith
      have hzf0 : zfrak 0 = -3 / 2 := by rw [Fin.sum_univ_one] at hy1; linarith
      have h0neg : bpSymmTwo.zNeg 0 = 0 := rfl
      have hslope0 : innerSlopeLeft bpSymmTwo 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
        rw [innerSlopeLeft_def, h0neg, TauCeti.Probability.gaussianPDFReal_zero_one]; norm_num
      have hinter0 : innerInterceptLeft bpSymmTwo 0 = 1 / 2 := by
        rw [innerInterceptLeft_def, h0neg, mul_zero, sub_zero,
          TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      have hsq : Real.sqrt (2 * Real.pi) < 3 :=
        Real.sqrt_lt' (by norm_num) |>.mpr (by linarith [Real.pi_lt_four])
      have hinv : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
        rw [one_div, inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity))]
        exact hsq
      have hcdf_pos : 0 < cdf (gaussianReal 0 1) (-2) :=
        TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-2)
      rw [Fin.sum_univ_one, Fin.castSucc_zero, hα0, hzf0, hslope0, hinter0,
        ht0, ht2, ht3, hy0_0] at hL_ineq
      linarith
    · simp only [ht0, ht1', ht3, mul_zero] at hy0 ht1 hy3
      have hα0 : α 0 = 0 := by rw [Fin.sum_univ_one] at ht1; linarith
      have hzf0 : zfrak 0 = 0 := by have := hzf 0; simp only [hα0, mul_zero] at this; linarith
      have hy1_0 : y 1 = 0 := by rw [Fin.sum_univ_one] at hy1; linarith
      have hy0_0 : y 0 = 0 := by linarith
      have hy3_0 : y 3 = 0 := by linarith
      linarith [hy2.1]
    · simp only [ht0, ht1', ht2, mul_zero] at hy0 ht1 hy2
      have hα0 : α 0 = 0 := by rw [Fin.sum_univ_one] at ht1; linarith
      have hzf0 : zfrak 0 = 0 := by have := hzf 0; simp only [hα0, mul_zero] at this; linarith
      have hy1_0 : y 1 = 0 := by rw [Fin.sum_univ_one] at hy1; linarith
      have hy0_0 : y 0 = 0 := by linarith
      have hy2_0 : y 2 = 0 := by linarith
      have hzR : bpSymmTwo.zPos (Fin.last 1) = 2 := rfl
      rw [ht3, hzR, mul_one] at hy3; linarith [hy3.1]

/-- Counterexample showing that imposing `h_L y_1 + h_L^0 t_1 ≥ 0` on the left tail in
`eq:reform-inner-sub` (L829) excludes `(z, ζ) = (-10, 0)` where `\underline{\Phi}(-10) = 0 ≥ 0`. -/
theorem prop3_source_tail_nonneg_counterexample :
    ∃ B : ValidBreakpoints 1 1, B.zNeg (Fin.last 1) = -2 ∧ B.zPos (Fin.last 1) = 2 ∧
      (0 : ℝ) ≤ underPhi B (-10) ∧
        ¬ ∃ α t y zfrak, SourceInnerG B (-15) 15 α t y zfrak (-10) 0 := by
  refine ⟨bpSymmTwo, rfl, rfl, zero_le_underPhi bpSymmTwo (-10), ?_⟩
  rintro ⟨α, t, y, zfrak, _, _, htail_nn, _, htb, htsum, hyz, hy0, ht1, hzf, hy1, hy2, hy3⟩
  rcases binary_fin4_cases htb htsum with
    ⟨ht0, ht1', ht2, ht3⟩ | ⟨ht0, ht1', ht2, ht3⟩ |
    ⟨ht0, ht1', ht2, ht3⟩ | ⟨ht0, ht1', ht2, ht3⟩
  · simp only [ht1', ht2, ht3, mul_zero] at ht1 hy2 hy3
    have hα0 : α 0 = 0 := by rw [Fin.sum_univ_one] at ht1; linarith
    have hzf0 : zfrak 0 = 0 := by have := hzf 0; simp only [hα0, mul_zero] at this; linarith
    have hy1_0 : y 1 = 0 := by rw [Fin.sum_univ_one] at hy1; linarith
    have hy2_0 : y 2 = 0 := by linarith
    have hy3_0 : y 3 = 0 := by linarith
    have hy0_eq : y 0 = -10 := by linarith
    have hzL : bpSymmTwo.zNeg (Fin.last 1) = -2 := rfl
    rw [ht0, hy0_eq, mul_one, innerInterceptLeft_def, innerSlopeLeft_def, hzL] at htail_nn
    have hQ2 := mul_gaussianQ_lt_gaussianPDFReal 2
    rw [gaussianQ_eq_cdf_neg] at hQ2
    have hsym : gaussianPDFReal 0 1 (-2) = gaussianPDFReal 0 1 2 :=
      TauCeti.Probability.gaussianPDFReal_zero_neg 1 2
    linarith [gaussianPDFReal_pos 0 1 2 one_ne_zero]
  · simp only [ht0, ht2, ht3, mul_zero] at hy0 hy2 hy3
    have hy0_0 : y 0 = 0 := by linarith
    have hy2_0 : y 2 = 0 := by linarith
    have hy3_0 : y 3 = 0 := by linarith
    have hα0 : α 0 = 1 := by rw [Fin.sum_univ_one] at ht1; linarith
    have hzf0 : zfrak 0 = -10 := by rw [Fin.sum_univ_one] at hy1; linarith
    have h1 := (hzf 0).1
    have hz1 : bpSymmTwo.zNeg (0 : Fin 1).succ = -2 := rfl
    rw [hz1, hα0, mul_one, hzf0] at h1; linarith
  · simp only [ht0, ht1', ht3, mul_zero] at hy0 ht1 hy3
    have hα0 : α 0 = 0 := by rw [Fin.sum_univ_one] at ht1; linarith
    have hzf0 : zfrak 0 = 0 := by have := hzf 0; simp only [hα0, mul_zero] at this; linarith
    have hy1_0 : y 1 = 0 := by rw [Fin.sum_univ_one] at hy1; linarith
    linarith [hy2.1]
  · simp only [ht0, ht1', ht2, mul_zero] at hy0 ht1 hy2
    have hα0 : α 0 = 0 := by rw [Fin.sum_univ_one] at ht1; linarith
    have hzf0 : zfrak 0 = 0 := by have := hzf 0; simp only [hα0, mul_zero] at this; linarith
    have hy1_0 : y 1 = 0 := by rw [Fin.sum_univ_one] at hy1; linarith
    have hzR : bpSymmTwo.zPos (Fin.last 1) = 2 := rfl
    rw [ht3, hzR, mul_one] at hy3; linarith [hy3.1]

/-- Repaired inner MIP reformulation `\mathcal{G}(\check{z})` of Proposition 3, splitting the
left tail `[zLo, \check{z}_{-L}]` into flat `0` (`t_0`) and linear `h_L` (`t_1`), including all
`L + 1` tangents under `t_2`, fixing the `-zLo` sign, and using `y : Fin 5 → ℝ`. -/
def InnerReformG {L R : ℕ} (B : ValidBreakpoints L R) (zLo zHi : ℝ)
    (α : Fin (L + 1) → ℝ) (t y : Fin 5 → ℝ) (zfrak : Fin (L + 1) → ℝ) (z ζ : ℝ) : Prop :=
  (∀ i : Fin R, t 0 + t 1 + t 2 +
      (innerSlopeRight B i * y 3 + innerInterceptRight B i * t 3) +
      cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) * t 4 ≥ ζ) ∧
    (innerSlopeLeft B (Fin.last L) * y 1 + innerInterceptLeft B (Fin.last L) * t 1 +
      (∑ i : Fin (L + 1), (innerSlopeLeft B i * zfrak i + innerInterceptLeft B i * α i)) +
      t 3 + cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) * t 4 ≥ ζ) ∧
    (∀ i : Fin (L + 1), Optimization.IsBinary (α i)) ∧
    (∀ j : Fin 5, Optimization.IsBinary (t j)) ∧
    t 0 + t 1 + t 2 + t 3 + t 4 = 1 ∧
    z = y 0 + y 1 + y 2 + y 3 + y 4 ∧
    (t 0 * zLo ≤ y 0 ∧ y 0 ≤ t 0 * B.zNeg (Fin.last L)) ∧
    (t 1 * zLo ≤ y 1 ∧ y 1 ≤ t 1 * B.zNeg (Fin.last L)) ∧
    t 2 = ∑ i : Fin (L + 1), α i ∧
    (∀ i : Fin (L + 1), B.zNeg (Fin.last L) * α i ≤ zfrak i ∧ zfrak i ≤ 0) ∧
    y 2 = ∑ i : Fin (L + 1), zfrak i ∧
    (0 ≤ y 3 ∧ y 3 ≤ B.zPos (Fin.last R) * t 3) ∧
    (B.zPos (Fin.last R) * t 4 ≤ y 4 ∧ y 4 ≤ zHi * t 4)

theorem innerReformG_def {L R : ℕ} (B : ValidBreakpoints L R) (zLo zHi : ℝ)
    (α : Fin (L + 1) → ℝ) (t y : Fin 5 → ℝ) (zfrak : Fin (L + 1) → ℝ) (z ζ : ℝ) :
    InnerReformG B zLo zHi α t y zfrak z ζ =
      ((∀ i : Fin R, t 0 + t 1 + t 2 +
          (innerSlopeRight B i * y 3 + innerInterceptRight B i * t 3) +
          cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) * t 4 ≥ ζ) ∧
        (innerSlopeLeft B (Fin.last L) * y 1 + innerInterceptLeft B (Fin.last L) * t 1 +
          (∑ i : Fin (L + 1), (innerSlopeLeft B i * zfrak i + innerInterceptLeft B i * α i)) +
          t 3 + cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) * t 4 ≥ ζ) ∧
        (∀ i : Fin (L + 1), Optimization.IsBinary (α i)) ∧
        (∀ j : Fin 5, Optimization.IsBinary (t j)) ∧
        t 0 + t 1 + t 2 + t 3 + t 4 = 1 ∧
        z = y 0 + y 1 + y 2 + y 3 + y 4 ∧
        (t 0 * zLo ≤ y 0 ∧ y 0 ≤ t 0 * B.zNeg (Fin.last L)) ∧
        (t 1 * zLo ≤ y 1 ∧ y 1 ≤ t 1 * B.zNeg (Fin.last L)) ∧
        t 2 = ∑ i : Fin (L + 1), α i ∧
        (∀ i : Fin (L + 1), B.zNeg (Fin.last L) * α i ≤ zfrak i ∧ zfrak i ≤ 0) ∧
        y 2 = ∑ i : Fin (L + 1), zfrak i ∧
        (0 ≤ y 3 ∧ y 3 ≤ B.zPos (Fin.last R) * t 3) ∧
        (B.zPos (Fin.last R) * t 4 ≤ y 4 ∧ y 4 ≤ zHi * t 4)) := by rfl

theorem InnerReformG.mem_Icc {L R : ℕ} {B : ValidBreakpoints L R} {zLo zHi : ℝ}
    (hzLo : zLo ≤ B.zNeg (Fin.last L)) (hzHi : B.zPos (Fin.last R) ≤ zHi)
    {α : Fin (L + 1) → ℝ} {t y : Fin 5 → ℝ} {zfrak : Fin (L + 1) → ℝ} {z ζ : ℝ}
    (h : InnerReformG B zLo zHi α t y zfrak z ζ) : z ∈ Set.Icc zLo zHi := by
  rcases h with ⟨_, _, hαb, htb, htsum, hyz, hy0, hy1, ht2, hzf, hy2, hy3, hy4⟩
  have hlt_neg_pos := B.zNeg_last_lt_zPos_last
  have hα_zero : ∑ i : Fin (L + 1), α i = 0 → ∀ i, zfrak i = 0 := fun h i ↦ by
    have ha := sum_eq_zero_of_nonneg (fun j ↦ (hαb j).nonneg) h i
    have hz := hzf i; simp only [ha, mul_zero] at hz; linarith
  rcases binary_fin5_cases htb htsum with
    ⟨ht0, ht1, ht2', ht3, ht4⟩ | ⟨ht0, ht1, ht2', ht3, ht4⟩ |
    ⟨ht0, ht1, ht2', ht3, ht4⟩ | ⟨ht0, ht1, ht2', ht3, ht4⟩ |
    ⟨ht0, ht1, ht2', ht3, ht4⟩
  · have hzf0 := hα_zero (by simpa [ht2'] using ht2.symm)
    simp only [ht1, ht3, ht4, zero_mul] at hy1 hy3 hy4
    simp only [ht0, one_mul] at hy0
    have hy2_0 : y 2 = 0 := by simp [hy2, hzf0]
    constructor <;> linarith [hy0.1, hy0.2, hlt_neg_pos, hzHi]
  · have hzf0 := hα_zero (by simpa [ht2'] using ht2.symm)
    simp only [ht0, ht3, ht4, zero_mul] at hy0 hy3 hy4
    simp only [ht1, one_mul] at hy1
    have hy2_0 : y 2 = 0 := by simp [hy2, hzf0]
    constructor <;> linarith [hy1.1, hy1.2, hlt_neg_pos, hzHi]
  · obtain ⟨i₀, hi₀1, hi₀0⟩ := binary_sum_one_exists_eq_one hαb (by simpa [ht2'] using ht2.symm)
    have hzf_ne : ∀ i ≠ i₀, zfrak i = 0 := fun i hi ↦ by
      have hz := hzf i; simp only [hi₀0 i hi, mul_zero] at hz; linarith
    have hy2_eq : y 2 = zfrak i₀ := by
      rw [hy2, Finset.sum_eq_single i₀ (fun i _ hi ↦ hzf_ne i hi)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hzi₀ := hzf i₀; rw [hi₀1, mul_one] at hzi₀
    simp only [ht0, ht1, ht3, ht4, zero_mul] at hy0 hy1 hy3 hy4
    constructor <;> linarith [hzi₀.1, hzi₀.2, hzLo, hzHi, B.zPos_last_pos]
  · have hzf0 := hα_zero (by simpa [ht2'] using ht2.symm)
    simp only [ht0, ht1, ht4, zero_mul] at hy0 hy1 hy4
    simp only [ht3, mul_one] at hy3
    have hy2_0 : y 2 = 0 := by simp [hy2, hzf0]
    constructor <;> linarith [hy3.1, hy3.2, hzLo, hzHi, B.zNeg_last_neg]
  · have hzf0 := hα_zero (by simpa [ht2'] using ht2.symm)
    simp only [ht0, ht1, ht3, zero_mul] at hy0 hy1 hy3
    simp only [ht4, mul_one] at hy4
    have hy2_0 : y 2 = 0 := by simp [hy2, hzf0]
    constructor <;> linarith [hy4.1, hy4.2, hzLo, hlt_neg_pos]

theorem InnerReformG.le_underPhi {L R : ℕ} {B : ValidBreakpoints L R} {zLo zHi : ℝ}
    {α : Fin (L + 1) → ℝ} {t y : Fin 5 → ℝ} {zfrak : Fin (L + 1) → ℝ} {z ζ : ℝ}
    (h : InnerReformG B zLo zHi α t y zfrak z ζ) : ζ ≤ underPhi B z := by
  rcases h with ⟨hR_ineq, hL_ineq, hαb, htb, htsum, hyz, hy0, hy1, ht2, hzf, hy2, hy3, hy4⟩
  have hα_zero : ∑ i : Fin (L + 1), α i = 0 → ∀ i, α i = 0 ∧ zfrak i = 0 := fun hs i ↦ by
    have ha := sum_eq_zero_of_nonneg (fun j ↦ (hαb j).nonneg) hs i
    have hz := hzf i; simp only [ha, mul_zero] at hz
    exact ⟨ha, by linarith⟩
  rcases binary_fin5_cases htb htsum with
    ⟨ht0, ht1, ht2', ht3, ht4⟩ | ⟨ht0, ht1, ht2', ht3, ht4⟩ |
    ⟨ht0, ht1, ht2', ht3, ht4⟩ | ⟨ht0, ht1, ht2', ht3, ht4⟩ |
    ⟨ht0, ht1, ht2', ht3, ht4⟩
  · have h0 := hα_zero (by simpa [ht2'] using ht2.symm)
    simp only [ht1, ht3, ht4, zero_mul] at hy1 hy3 hy4
    have hy1_0 : y 1 = 0 := by linarith
    have hsum0 : ∑ i, (innerSlopeLeft B i * zfrak i + innerInterceptLeft B i * α i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [(h0 i).1, (h0 i).2]
    simp only [ht1, ht3, ht4, hy1_0, hsum0, mul_zero, add_zero] at hL_ineq
    exact hL_ineq.trans (zero_le_underPhi B z)
  · have h0 := hα_zero (by simpa [ht2'] using ht2.symm)
    simp only [ht0, ht3, ht4, zero_mul] at hy0 hy3 hy4
    simp only [ht1, one_mul] at hy1
    have hy2_0 : y 2 = 0 := by simp [hy2, fun i ↦ (h0 i).2]
    have hz_eq : y 1 = z := by linarith
    have hz_le : z ≤ B.zNeg (Fin.last L) := by linarith [hy1.2]
    have hsum0 : ∑ i, (innerSlopeLeft B i * zfrak i + innerInterceptLeft B i * α i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [(h0 i).1, (h0 i).2]
    simp only [ht1, ht3, ht4, hz_eq, hsum0, mul_one, mul_zero, add_zero] at hL_ineq
    rw [underPhi_eq_max_zero_tangent_last_of_le B hz_le]
    exact le_trans hL_ineq (le_max_right _ _)
  · obtain ⟨i₀, hi₀1, hi₀0⟩ := binary_sum_one_exists_eq_one hαb (by simpa [ht2'] using ht2.symm)
    simp only [ht0, ht1, ht3, ht4, zero_mul] at hy0 hy1 hy3 hy4
    have hzf_ne : ∀ i ≠ i₀, zfrak i = 0 := fun i hi ↦ by
      have hz := hzf i; simp only [hi₀0 i hi, mul_zero] at hz; linarith
    have hy2_eq : y 2 = zfrak i₀ := by
      rw [hy2, Finset.sum_eq_single i₀ (fun i _ hi ↦ hzf_ne i hi)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hz_eq : zfrak i₀ = z := by linarith
    have hzi₀ := hzf i₀; rw [hi₀1, mul_one, hz_eq] at hzi₀
    have hsum_eq : ∑ i, (innerSlopeLeft B i * zfrak i + innerInterceptLeft B i * α i) =
        innerSlopeLeft B i₀ * z + innerInterceptLeft B i₀ := by
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi₀0 i hi, hzf_ne i hi])
        (fun h ↦ absurd (Finset.mem_univ _) h), hz_eq, hi₀1, mul_one]
    have hy1_0 : y 1 = 0 := by linarith
    simp only [ht1, ht3, ht4, hy1_0, hsum_eq, mul_zero, add_zero, zero_add] at hL_ineq
    rw [underPhi_eq_sup_tangent_of_Icc B hzi₀]
    exact hL_ineq.trans (Finset.le_sup' (fun i : Fin (L + 1) ↦
      innerSlopeLeft B i * z + innerInterceptLeft B i) (Finset.mem_univ i₀))
  · have h0 := hα_zero (by simpa [ht2'] using ht2.symm)
    simp only [ht0, ht1, ht4, zero_mul] at hy0 hy1 hy4
    simp only [ht3, mul_one] at hy3
    have hy2_0 : y 2 = 0 := by simp [hy2, fun i ↦ (h0 i).2]
    have hz_eq : y 3 = z := by linarith
    have hz_mem : z ∈ Set.Icc 0 (B.zPos (Fin.last R)) := ⟨by linarith [hy3.1], by linarith [hy3.2]⟩
    rw [underPhi_eq_secant_of_Icc B hz_mem]
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    have hi := hR_ineq i
    simp only [ht0, ht1, ht2', ht3, ht4, mul_zero, add_zero, zero_add, mul_one, hz_eq] at hi
    exact hi
  · have h0 := hα_zero (by simpa [ht2'] using ht2.symm)
    simp only [ht0, ht1, ht3, zero_mul] at hy0 hy1 hy3
    simp only [ht4, mul_one] at hy4
    have hy2_0 : y 2 = 0 := by simp [hy2, fun i ↦ (h0 i).2]
    have hz_ge : B.zPos (Fin.last R) ≤ z := by linarith [hy4.1]
    have hy1_0 : y 1 = 0 := by linarith
    have hsum0 : ∑ i, (innerSlopeLeft B i * zfrak i + innerInterceptLeft B i * α i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [(h0 i).1, (h0 i).2]
    simp only [ht1, ht3, ht4, hy1_0, hsum0, mul_zero, add_zero, zero_add, mul_one] at hL_ineq
    rw [underPhi_eq_cdf_zPos_last_of_ge B hz_ge]
    exact hL_ineq

/-- Exact pointwise Proposition 3: for
`z ∈ [zLo, zHi]`, `\underline{\Phi}(z) ≥ ζ` iff `(z, ζ)` extends to a point in `InnerReformG`. -/
theorem innerReformG_iff {L R : ℕ} (B : ValidBreakpoints L R) {zLo zHi z ζ : ℝ}
    (hz : z ∈ Set.Icc zLo zHi) :
    ζ ≤ underPhi B z ↔ ∃ α t y zfrak, InnerReformG B zLo zHi α t y zfrak z ζ := by
  refine ⟨fun hζ ↦ ?_, fun ⟨_, _, _, _, h⟩ ↦ h.le_underPhi⟩
  by_cases hzR : B.zPos (Fin.last R) ≤ z
  · have hund := underPhi_eq_cdf_zPos_last_of_ge B hzR
    refine ⟨0, ![0, 0, 0, 0, 1], ![0, 0, 0, 0, z], 0, fun _ ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · simp; linarith
    · simp; linarith
    · intro _; simp
    · intro j; fin_cases j <;> simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · intro _; simp
    · simp
    · simp
    · simp [hzR, hz.2]
  · by_cases hz0 : 0 ≤ z
    · have hz_mem : z ∈ Set.Icc 0 (B.zPos (Fin.last R)) := ⟨hz0, (lt_of_not_ge hzR).le⟩
      have hund := underPhi_eq_secant_of_Icc B hz_mem
      refine ⟨0, ![0, 0, 0, 1, 0], ![0, 0, 0, z, 0], 0, fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩
      · have hle : underPhi B z ≤ innerSlopeRight B i * z + innerInterceptRight B i := by
          rw [hund]; exact Finset.inf'_le (fun j : Fin R ↦
            innerSlopeRight B j * z + innerInterceptRight B j) (Finset.mem_univ i)
        simp; linarith
      · simp; linarith [underPhi_le_one B z]
      · intro _; simp
      · intro j; fin_cases j <;> simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · intro _; simp
      · simp
      · simp [hz0, hz_mem.2]
      · simp
    · by_cases hzL : B.zNeg (Fin.last L) ≤ z
      · have hz_mem : z ∈ Set.Icc (B.zNeg (Fin.last L)) 0 := ⟨hzL, (lt_of_not_ge hz0).le⟩
        rw [underPhi_eq_sup_tangent_of_Icc B hz_mem] at hζ
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun i : Fin (L + 1) ↦ innerSlopeLeft B i * z + innerInterceptLeft B i)
        let α : Fin (L + 1) → ℝ := fun i ↦ if i = i₀ then 1 else 0
        let zfrak : Fin (L + 1) → ℝ := fun i ↦ if i = i₀ then z else 0
        have hund_le_one : innerSlopeLeft B i₀ * z + innerInterceptLeft B i₀ ≤ 1 := by
          rw [← hi₀, ← underPhi_eq_sup_tangent_of_Icc B hz_mem]; exact underPhi_le_one B z
        refine ⟨α, ![0, 0, 1, 0, 0], ![0, 0, z, 0, 0], zfrak, fun _ ↦ ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp; linarith
        · have hsum : ∑ i, (innerSlopeLeft B i * zfrak i + innerInterceptLeft B i * α i) =
              innerSlopeLeft B i₀ * z + innerInterceptLeft B i₀ := by
            rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [α, zfrak, hi])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp [α, zfrak]
          rw [hsum]; simp; linarith
        · intro i; dsimp [α]; split_ifs <;> simp
        · intro j; fin_cases j <;> simp
        · simp
        · simp
        · simp
        · simp
        · simp [α]
        · intro i; dsimp [α, zfrak]; split_ifs with h
          · exact ⟨by simpa using hzL, hz_mem.2⟩
          · simp
        · simp [zfrak]
        · simp
        · simp
      · have hz_ltL : z < B.zNeg (Fin.last L) := lt_of_not_ge hzL
        have hund := underPhi_eq_max_zero_tangent_last_of_le B hz_ltL.le
        by_cases htan : 0 ≤ innerSlopeLeft B (Fin.last L) * z + innerInterceptLeft B (Fin.last L)
        · have hund_eq : underPhi B z =
              innerSlopeLeft B (Fin.last L) * z + innerInterceptLeft B (Fin.last L) := by
            rw [hund, max_eq_right htan]
          refine ⟨0, ![0, 1, 0, 0, 0], ![0, z, 0, 0, 0], 0, fun _ ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp; linarith [underPhi_le_one B z]
          · simp; linarith
          · intro _; simp
          · intro j; fin_cases j <;> simp
          · simp
          · simp
          · simp
          · simp [hz.1, hz_ltL.le]
          · simp
          · intro _; simp
          · simp
          · simp
          · simp
        · have hund_eq : underPhi B z = 0 := by rw [hund, max_eq_left (lt_of_not_ge htan).le]
          refine ⟨0, ![1, 0, 0, 0, 0], ![z, 0, 0, 0, 0], 0, fun _ ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp; linarith [underPhi_le_one B z]
          · simp; linarith
          · intro _; simp
          · intro j; fin_cases j <;> simp
          · simp
          · simp
          · simp [hz.1, hz_ltL.le]
          · simp
          · simp
          · intro _; simp
          · simp
          · simp
          · simp

/-- Existential Proposition 3 (`\label{prop:phi_pwl_inner_reformulation}`, L811–L813). -/
theorem exists_underPhi_ge_iff_nonempty_innerReformG {L R : ℕ} (B : ValidBreakpoints L R)
    {zLo zHi : ℝ} (hzLo : zLo ≤ B.zNeg (Fin.last L)) (hzHi : B.zPos (Fin.last R) ≤ zHi) :
    (∃ z ∈ Set.Icc zLo zHi, ∃ ζ : ℝ, ζ ≤ underPhi B z) ↔
      ∃ α t y zfrak z ζ, InnerReformG B zLo zHi α t y zfrak z ζ := by
  constructor
  · rintro ⟨z, hz, ζ, hζ⟩
    obtain ⟨α, t, y, zfrak, h⟩ := (innerReformG_iff B hz).mp hζ
    exact ⟨α, t, y, zfrak, z, ζ, h⟩
  · rintro ⟨α, t, y, zfrak, z, ζ, h⟩
    exact ⟨z, h.mem_Icc hzLo hzHi, ζ, h.le_underPhi⟩

/-! ### 2. PWL-I Model, Feasibility Restriction, and Remark L858–860 -/

/-- Feasible tuple predicate for the PWL-I model (`\label{eq:ccp_pwl-inner}`, L845–L855). -/
def PwlInnerFeasible {n K L R : ℕ} (P : GmmChanceConstrainedProblem n K)
    (B : ValidBreakpoints L R) (zLo zHi θ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (z ζ lam : Fin K → ℝ) (α : Fin K → Fin (L + 1) → ℝ) (t y : Fin K → Fin 5 → ℝ)
    (zfrak : Fin K → Fin (L + 1) → ℝ) : Prop :=
  x ∈ P.X ∧
    (∑ k : Fin K, (P.weights.weights k : ℝ) * ζ k) ≥ θ ∧
    (∀ k : Fin K, ζ k ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ k : Fin K, 0 ≤ lam k) ∧
    (∀ k : Fin K, InnerReformG B zLo zHi (α k) (t k) (y k) (zfrak k) (z k) (ζ k)) ∧
    (∀ k : Fin K, z k * lam k ≤ P.b - ⟪P.mu k, x⟫_ℝ) ∧
    (∀ k : Fin K, quadForm (P.Sigma k) x = (lam k) ^ 2)

theorem pwlInnerFeasible_def {n K L R : ℕ} (P : GmmChanceConstrainedProblem n K)
    (B : ValidBreakpoints L R) (zLo zHi θ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (z ζ lam : Fin K → ℝ) (α : Fin K → Fin (L + 1) → ℝ) (t y : Fin K → Fin 5 → ℝ)
    (zfrak : Fin K → Fin (L + 1) → ℝ) :
    PwlInnerFeasible P B zLo zHi θ x z ζ lam α t y zfrak =
      (x ∈ P.X ∧
        (∑ k : Fin K, (P.weights.weights k : ℝ) * ζ k) ≥ θ ∧
        (∀ k : Fin K, ζ k ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ k : Fin K, 0 ≤ lam k) ∧
        (∀ k : Fin K, InnerReformG B zLo zHi (α k) (t k) (y k) (zfrak k) (z k) (ζ k)) ∧
        (∀ k : Fin K, z k * lam k ≤ P.b - ⟪P.mu k, x⟫_ℝ) ∧
        (∀ k : Fin K, quadForm (P.Sigma k) x = (lam k) ^ 2)) := by rfl

/-- Decision-variable feasible set of the PWL-I model. -/
def pwlInnerFeasibleSet {n K L R : ℕ} (P : GmmChanceConstrainedProblem n K)
    (B : ValidBreakpoints L R) (zLo zHi θ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ z ζ lam α t y zfrak, PwlInnerFeasible P B zLo zHi θ x z ζ lam α t y zfrak}

theorem pwlInnerFeasibleSet_def {n K L R : ℕ} (P : GmmChanceConstrainedProblem n K)
    (B : ValidBreakpoints L R) (zLo zHi θ : ℝ) :
    pwlInnerFeasibleSet P B zLo zHi θ =
      {x | ∃ z ζ lam α t y zfrak, PwlInnerFeasible P B zLo zHi θ x z ζ lam α t y zfrak} := by rfl

theorem mem_pwlInnerFeasibleSet_iff {n K L R : ℕ} (P : GmmChanceConstrainedProblem n K)
    (B : ValidBreakpoints L R) (zLo zHi θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ pwlInnerFeasibleSet P B zLo zHi θ ↔
      ∃ z ζ lam α t y zfrak, PwlInnerFeasible P B zLo zHi θ x z ζ lam α t y zfrak := by rfl

/-- Optimal objective value `inf {⟪c, x⟫ | x ∈ pwlInnerFeasibleSet}` of PWL-I. -/
def pwlInnerOptVal {n K L R : ℕ} (P : GmmChanceConstrainedProblem n K)
    (B : ValidBreakpoints L R) (zLo zHi θ : ℝ) : ℝ :=
  sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪P.c, x⟫_ℝ) '' pwlInnerFeasibleSet P B zLo zHi θ)

theorem pwlInnerOptVal_def {n K L R : ℕ} (P : GmmChanceConstrainedProblem n K)
    (B : ValidBreakpoints L R) (zLo zHi θ : ℝ) :
    pwlInnerOptVal P B zLo zHi θ =
      sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪P.c, x⟫_ℝ) ''
        pwlInnerFeasibleSet P B zLo zHi θ) := by rfl

theorem mem_pwlInnerFeasibleSet_iff_exists_underPhi {n K L R : ℕ}
    (P : GmmChanceConstrainedProblem n K) (B : ValidBreakpoints L R) {zLo zHi : ℝ}
    (hzLo : zLo ≤ B.zNeg (Fin.last L)) (hzHi : B.zPos (Fin.last R) ≤ zHi)
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ pwlInnerFeasibleSet P B zLo zHi θ ↔
      ∃ z ζ lam : Fin K → ℝ, x ∈ P.X ∧ (∑ k : Fin K, (P.weights.weights k : ℝ) * ζ k) ≥ θ ∧
        (∀ k : Fin K, ζ k ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k : Fin K, 0 ≤ lam k) ∧
        (∀ k : Fin K, z k ∈ Set.Icc zLo zHi) ∧ (∀ k : Fin K, ζ k ≤ underPhi B (z k)) ∧
        (∀ k : Fin K, z k * lam k ≤ P.b - ⟪P.mu k, x⟫_ℝ) ∧
        (∀ k : Fin K, quadForm (P.Sigma k) x = (lam k) ^ 2) := by
  classical
  constructor
  · rintro ⟨z, ζ, lam, α, t, y, zfrak, hxX, hsum, hζ01, hlam, hG, hbil, hquad⟩
    exact ⟨z, ζ, lam, hxX, hsum, hζ01, hlam,
      fun k ↦ (hG k).mem_Icc hzLo hzHi, fun k ↦ (hG k).le_underPhi, hbil, hquad⟩
  · rintro ⟨z, ζ, lam, hxX, hsum, hζ01, hlam, hz_mem, hund, hbil, hquad⟩
    have hex : ∀ k : Fin K, ∃ αk tk yk zfk, InnerReformG B zLo zHi αk tk yk zfk (z k) (ζ k) :=
      fun k ↦ (innerReformG_iff B (hz_mem k)).mp (hund k)
    choose α t y zfrak hG using hex
    exact ⟨z, ζ, lam, α, t, y, zfrak, hxX, hsum, hζ01, hlam, hG, hbil, hquad⟩

theorem pwlInnerFeasibleSet_subset_feasibleSet {n K L R : ℕ}
    (P : GmmChanceConstrainedProblem n K) (B : ValidBreakpoints L R)
    (hpos : AssumptionPosDef P) {zLo zHi θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    pwlInnerFeasibleSet P B zLo zHi θ ⊆ feasibleSet P θ := by
  rintro x ⟨z, ζ, lam, α, t, y, zfrak, hxX, hsum, hζ01, hlam, hG, hbil, hquad⟩
  refine (intermediate_feasible_iff P hpos hθ0 hθ1 x).mpr ⟨z, ζ, lam, ?_⟩
  rw [intermediateFeasible_iff]
  exact ⟨hxX, hsum, hζ01, hlam, fun k ↦ (hG k).le_underPhi.trans (underPhi_le_cdf B _),
    hbil, hquad⟩

theorem pwlInner_oversatisfies_chanceProb {n K L R : ℕ}
    (P : GmmChanceConstrainedProblem n K) (B : ValidBreakpoints L R)
    (hpos : AssumptionPosDef P) {zLo zHi θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ pwlInnerFeasibleSet P B zLo zHi θ) :
    θ ≤ chanceProb P x := by
  rw [chanceProb_eq_gmmProb P hpos x]
  exact ((mem_feasibleSet_iff P θ x).mp
    (pwlInnerFeasibleSet_subset_feasibleSet P B hpos hθ0 hθ1 hx)).2

theorem optVal_le_pwlInnerOptVal {n K L R : ℕ}
    (P : GmmChanceConstrainedProblem n K) (B : ValidBreakpoints L R)
    (hpos : AssumptionPosDef P) (hX_bdd : Bornology.IsBounded P.X)
    {zLo zHi θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hne : (pwlInnerFeasibleSet P B zLo zHi θ).Nonempty) :
    optVal P θ ≤ pwlInnerOptVal P B zLo zHi θ := by
  obtain ⟨R₀, hR₀⟩ := hX_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hbdd : BddBelow ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪P.c, x⟫_ℝ) '' feasibleSet P θ) := by
    refine ⟨-‖P.c‖ * R₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxX := ((mem_feasibleSet_iff P θ x).mp hx).1
    have hxR : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hxX
    nlinarith [(abs_le.mp (abs_real_inner_le_norm P.c x)).1, norm_nonneg P.c]
  rw [optVal_def, pwlInnerOptVal_def]
  exact csInf_le_csInf hbdd (hne.image _)
    (Set.image_mono (pwlInnerFeasibleSet_subset_feasibleSet P B hpos hθ0 hθ1))

/-- Witness for Remark L858–860: there exists a positive-definite Gaussian mixture problem with
compact `X` and valid breakpoints `B` + `[zLo, zHi]` such that `feasibleSet P θ` is nonempty while
`pwlInnerFeasibleSet P B zLo zHi θ = ∅`. -/
theorem exists_feasible_pwlInner_infeasible_witness :
    ∃ (P : GmmChanceConstrainedProblem 1 1) (B : ValidBreakpoints 1 1) (zLo zHi θ : ℝ),
      AssumptionPosDef P ∧ IsCompact P.X ∧ 0 < θ ∧ θ < 1 ∧
      zLo ≤ B.zNeg (Fin.last 1) ∧ B.zPos (Fin.last 1) ≤ zHi ∧
      (feasibleSet P θ).Nonempty ∧ pwlInnerFeasibleSet P B zLo zHi θ = ∅ := by
  let P : GmmChanceConstrainedProblem 1 1 :=
    { X := Metric.closedBall 0 1
      c := 0
      b := 3
      weights := Convexity.StdSimplex.single 0
      mu := fun _ ↦ 0
      Sigma := fun _ ↦ 1 }
  let B : ValidBreakpoints 1 1 :=
    ⟨one_pos, one_pos, ![0, -1], ![0, 1], rfl, rfl,
      by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all,
      by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
  refine ⟨P, B, -10, 10, 15 / 16, (assumptionPosDef_iff P).mpr fun _ ↦ Matrix.PosDef.one,
    isCompact_closedBall 0 1, by norm_num, by norm_num, by norm_num [B], by norm_num [B],
    ⟨0, ?_⟩, ?_⟩
  · rw [mem_feasibleSet_iff]
    refine ⟨Metric.mem_closedBall_self zero_le_one, ?_⟩
    simp [P, gmmProb_def, compProb_zero, Convexity.StdSimplex.single]
    norm_num
  · ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨z, ζ, lam, α, t, y, zfrak, _, hsum, _, _, hG, _, _⟩
    have hw0 : (P.weights.weights 0 : ℝ) = 1 := by simp [P, Convexity.StdSimplex.single]
    have hζ_ge : (15 : ℝ) / 16 ≤ ζ 0 := by simpa [hw0] using hsum
    have hcdf_le : (15 : ℝ) / 16 ≤ cdf (gaussianReal 0 1) 1 :=
      hζ_ge.trans ((hG 0).le_underPhi.trans (underPhi_le_cdf_zPos_last B (z 0)))
    have hQ := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ 1
    have hsq5 : Real.sqrt ((1 : ℝ) ^ 2 + 4) < 3 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hsq2pi : Real.sqrt (2 * Real.pi) < 3 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by linarith [Real.pi_lt_four])
    have hexp_half : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      have he1 : Real.exp (1 : ℝ) < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he_neg1 : (1 / 4 : ℝ) < Real.exp (-1 : ℝ) := by
        rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
        exact he1
      have hsq_exp : (Real.exp (-(1 / 2 : ℝ))) ^ 2 = Real.exp (-1 : ℝ) := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]
    have hφ1 : (1 / 6 : ℝ) < gaussianPDFReal 0 1 1 := by
      rw [gaussianPDFReal_zero_one_one_eq]
      exact lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) |>.mpr (by nlinarith)
    have hQ_gt : (1 / 12 : ℝ) < gaussianQ 1 := by
      have hden : Real.sqrt ((1 : ℝ) ^ 2 + 4) + 1 < 4 := by linarith
      have hden_pos : 0 < Real.sqrt ((1 : ℝ) ^ 2 + 4) + 1 := by positivity
      have hfrac : (1 / 12 : ℝ) * (Real.sqrt ((1 : ℝ) ^ 2 + 4) + 1) <
          2 * gaussianPDFReal 0 1 1 := by
        calc (1 / 12 : ℝ) * (Real.sqrt ((1 : ℝ) ^ 2 + 4) + 1)
            < (1 / 12 : ℝ) * 4 := by gcongr
          _ = 2 * (1 / 6 : ℝ) := by norm_num
          _ < 2 * gaussianPDFReal 0 1 1 := by gcongr
      exact ((lt_div_iff₀ hden_pos).mpr hfrac).trans hQ
    rw [gaussianQ_eq_one_sub_cdf] at hQ_gt
    linarith

end Papers.arxiv_2511_16960
