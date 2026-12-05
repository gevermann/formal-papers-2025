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

public import Papers.arxiv_2511_16960.PwlApprox
public import PaperLib.Optimization.BigM.SOS2

import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Outer Mixed-Integer SOS2 Reformulation and PWL-O Model

This module formalizes the outer mixed-integer SOS2 reformulation (Proposition 2) and the PWL-O
chance-constrained optimization model from Section 3.1 of Dey, Mehrotra, and Subramanyam,
*On Solving Chance-Constrained Models with Gaussian Mixture Distribution* (`arXiv:2511.16960v1`),
with a compiling counterexample for the literal source sign typo `-t_1 \underline{z} ≤ y_1`.

## Main declarations

- `Papers.arxiv_2511_16960.SourceOuterH`,
  `Papers.arxiv_2511_16960.prop2_source_sign_typo_counterexample`: literal source
  `\mathcal{H}(\check{z})` and counterexample on `[\underline{z}, \check{z}_{-L})`.
- `Papers.arxiv_2511_16960.OuterReformH`, `Papers.arxiv_2511_16960.outerReformH_iff`,
  `Papers.arxiv_2511_16960.exists_barPhi_ge_iff_nonempty_outerReformH`: repaired Proposition 2
  exact MIP-SOS2 reformulation (`prop:phi_pwl_outer_reformulation`).
- `Papers.arxiv_2511_16960.PwlOuterFeasible`,
  `Papers.arxiv_2511_16960.pwlOuterFeasibleSet`, `Papers.arxiv_2511_16960.pwlOuterOptVal`,
  `Papers.arxiv_2511_16960.feasibleSet_subset_pwlOuterFeasibleSet`,
  `Papers.arxiv_2511_16960.pwlOuterOptVal_le_optVal`: PWL-O model (`eq:ccp_pwl-outer`) and
  outer relaxation containment / lower bound.

## Source correspondence

Anchored to `INFORMS-IJOC-Template.tex` (`arXiv:2511.16960v1`):
- Proposition 2 `\label{prop:phi_pwl_outer_reformulation}` / `\label{eq:reform-outer-sub}`
  (L618–L651, proof L1421–L1435).
- PWL-O `\label{eq:ccp_pwl-outer}` (L652–L664).

## Formalization Notes

- Proposition 2 (`eq:reform-outer-sub`, L638) writes `-t_1 \underline{z} ≤ y_1`, which makes the
  left tail `[\underline{z}, \check{z}_{-L})` infeasible (`prop2_source_sign_typo_counterexample`);
  repairing to `t_1 \underline{z} ≤ y_1` restores exactness (`outerReformH_iff`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_16960

/-! ### Private Helpers -/

private lemma binary_fin3_cases {t : Fin 3 → ℝ}
    (hb : ∀ j : Fin 3, Optimization.IsBinary (t j)) (hs : t 0 + t 1 + t 2 = 1) :
    (t 0 = 1 ∧ t 1 = 0 ∧ t 2 = 0) ∨ (t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 0) ∨
      (t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 1) := by
  rcases hb 0 with h0 | h0 <;> rcases hb 1 with h1 | h1 <;> rcases hb 2 with h2 | h2 <;>
    simp_all

private lemma sum_eq_zero_of_nonneg {m : ℕ} {α : Fin m → ℝ} (hnn : ∀ i, 0 ≤ α i)
    (hs : ∑ i : Fin m, α i = 0) : ∀ i, α i = 0 := fun i ↦
  (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp hs i (Finset.mem_univ i)

private lemma outerLeft_line_eq_local {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin L) (z : ℝ) :
    outerSlopeLeft B i * z + outerInterceptLeft B i =
      cdf (gaussianReal 0 1) (B.zNeg i.succ) +
        (cdf (gaussianReal 0 1) (B.zNeg i.castSucc) - cdf (gaussianReal 0 1) (B.zNeg i.succ)) /
          (B.zNeg i.castSucc - B.zNeg i.succ) * (z - B.zNeg i.succ) := by
  rw [outerInterceptLeft_def, outerSlopeLeft_def]; ring

private lemma sos2_weights_secant {L R : ℕ} (B : ValidBreakpoints L R) {α : Fin (L + 1) → ℝ}
    (hSOS : Optimization.IsSOS2Weights
      (fun j : Fin ((L - 1) + 2) ↦ α (j.cast (by have := B.hL; omega)))) :
    ∃ i : Fin L, ∃ s ∈ Set.Icc (0 : ℝ) 1,
      (∑ d : Fin (L + 1), α d * B.zNeg d) = (1 - s) * B.zNeg i.castSucc + s * B.zNeg i.succ ∧
      (∑ d : Fin (L + 1), α d * cdf (gaussianReal 0 1) (B.zNeg d)) =
        (1 - s) * cdf (gaussianReal 0 1) (B.zNeg i.castSucc) +
          s * cdf (gaussianReal 0 1) (B.zNeg i.succ) := by
  have heq : (L - 1) + 2 = L + 1 := by have := B.hL; omega
  obtain ⟨k, s, hs, hlam⟩ := Optimization.isSOS2Weights_iff_exists_sos2SegmentWeight.mp hSOS
  have hk_lt : k.1 < L := by have := k.2; have := B.hL; omega
  let i : Fin L := ⟨k.1, hk_lt⟩
  have hcs : k.castSucc.cast heq = i.castSucc := Fin.ext rfl
  have hsc : k.succ.cast heq = i.succ := Fin.ext rfl
  have hsum_eq : ∀ f : Fin (L + 1) → ℝ, (∑ d : Fin (L + 1), α d * f d) =
      Optimization.sos2Interp (fun j : Fin ((L - 1) + 2) ↦ f (j.cast heq))
        (Optimization.sos2SegmentWeight k s) := fun f ↦ by
    rw [← hlam, Optimization.sos2Interp_def]
    symm
    refine Fintype.sum_equiv (finCongr heq) _ _ fun j ↦ ?_
    simp [finCongr_apply, smul_eq_mul]
  refine ⟨i, s, hs, ?_, ?_⟩
  · rw [hsum_eq, Optimization.sos2Interp_sos2SegmentWeight]; simp only [smul_eq_mul, hcs, hsc]
  · rw [hsum_eq, Optimization.sos2Interp_sos2SegmentWeight]; simp only [smul_eq_mul, hcs, hsc]

/-! ### 1. Proposition 2: Exact Outer MIP-SOS2 Reformulation (`prop:phi_pwl_outer_reformulation`) -/

/-- Literal source formulation `\mathcal{H}(\check{z})` from `eq:reform-outer-sub` (L622–L642),
preserving the sign typo `-t_0 zLo ≤ y_0` (paper `-t_1 \underline{z} ≤ y_1`). -/
def SourceOuterH {L R : ℕ} (B : ValidBreakpoints L R) (zLo zHi : ℝ)
    (α : Fin (L + 1) → ℝ) (t y : Fin 3 → ℝ) (z ζ : ℝ) : Prop :=
  (∀ i : Fin (R + 1), cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)) * t 0 + t 1 +
      outerSlopeRight B i * y 2 + outerInterceptRight B i * t 2 ≥ ζ) ∧
    (cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)) * t 0 +
      (∑ i : Fin (L + 1), α i * cdf (gaussianReal 0 1) (B.zNeg i)) + t 2 ≥ ζ) ∧
    (∀ j : Fin 3, Optimization.IsBinary (t j)) ∧
    t 0 + t 1 + t 2 = 1 ∧
    z = y 0 + y 1 + y 2 ∧
    (-t 0 * zLo ≤ y 0 ∧ y 0 ≤ t 0 * B.zNeg (Fin.last L)) ∧
    (0 ≤ y 2 ∧ y 2 ≤ t 2 * zHi) ∧
    (∀ i : Fin (L + 1), 0 ≤ α i) ∧
    y 1 = ∑ i : Fin (L + 1), α i * B.zNeg i ∧
    t 1 = ∑ i : Fin (L + 1), α i ∧
    (t 1 = 1 → Optimization.IsSOS2Weights
      (fun j : Fin ((L - 1) + 2) ↦ α (j.cast (by have := B.hL; omega))))

theorem sourceOuterH_def {L R : ℕ} (B : ValidBreakpoints L R) (zLo zHi : ℝ)
    (α : Fin (L + 1) → ℝ) (t y : Fin 3 → ℝ) (z ζ : ℝ) :
    SourceOuterH B zLo zHi α t y z ζ =
      ((∀ i : Fin (R + 1), cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)) * t 0 + t 1 +
          outerSlopeRight B i * y 2 + outerInterceptRight B i * t 2 ≥ ζ) ∧
        (cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)) * t 0 +
          (∑ i : Fin (L + 1), α i * cdf (gaussianReal 0 1) (B.zNeg i)) + t 2 ≥ ζ) ∧
        (∀ j : Fin 3, Optimization.IsBinary (t j)) ∧
        t 0 + t 1 + t 2 = 1 ∧
        z = y 0 + y 1 + y 2 ∧
        (-t 0 * zLo ≤ y 0 ∧ y 0 ≤ t 0 * B.zNeg (Fin.last L)) ∧
        (0 ≤ y 2 ∧ y 2 ≤ t 2 * zHi) ∧
        (∀ i : Fin (L + 1), 0 ≤ α i) ∧
        y 1 = ∑ i : Fin (L + 1), α i * B.zNeg i ∧
        t 1 = ∑ i : Fin (L + 1), α i ∧
        (t 1 = 1 → Optimization.IsSOS2Weights
          (fun j : Fin ((L - 1) + 2) ↦ α (j.cast (by have := B.hL; omega))))) := by rfl

/-- Counterexample showing that the literal `-t_1 \underline{z} ≤ y_1` constraint in
`eq:reform-outer-sub` (L638) renders every point `z ∈ [zLo, z_{-L})` with
`ζ = \Phi(\check{z}_{-L})` infeasible for `SourceOuterH` even though `ζ ≤ \bar{\Phi}(z)`. -/
theorem prop2_source_sign_typo_counterexample {L R : ℕ} (B : ValidBreakpoints L R)
    {zLo zHi z : ℝ} (hzLo : zLo < B.zNeg (Fin.last L))
    (hz : z ∈ Set.Ico zLo (B.zNeg (Fin.last L))) :
    let ζ : ℝ := cdf (gaussianReal 0 1) (B.zNeg (Fin.last L))
    ζ ≤ barPhi B z ∧ ¬ ∃ α t y, SourceOuterH B zLo zHi α t y z ζ := by
  refine ⟨(barPhi_eq_cdf_zNeg_last_of_le B hz.2.le).ge, ?_⟩
  rintro ⟨α, t, y, _, _, hbin, htsum, hyz, hy0, hy2, hα_nn, hy1, ht1, _⟩
  rcases binary_fin3_cases hbin htsum with ⟨ht0, ht1', ht2⟩ | ⟨ht0, ht1', ht2⟩ | ⟨ht0, ht1', ht2⟩
  · have hα0 := sum_eq_zero_of_nonneg hα_nn (by simpa [ht1'] using ht1.symm)
    have hy1_0 : y 1 = 0 := by simp [hy1, hα0]
    have hy2_0 : y 2 = 0 := by simp [ht2] at hy2; linarith
    have hy0_eq : y 0 = z := by linarith
    have hz_neg := B.zNeg_last_neg
    simp only [ht0] at hy0
    linarith [hy0.1, hzLo, hz.2]
  · simp only [ht0, ht2, neg_zero, zero_mul] at hy0 hy2
    have hy0_0 : y 0 = 0 := by linarith
    have hy2_0 : y 2 = 0 := by linarith
    have hsum_le : B.zNeg (Fin.last L) ≤ ∑ i : Fin (L + 1), α i * B.zNeg i := by
      calc B.zNeg (Fin.last L)
          = (∑ i : Fin (L + 1), α i) * B.zNeg (Fin.last L) := by rw [← ht1, ht1', one_mul]
        _ = ∑ i : Fin (L + 1), α i * B.zNeg (Fin.last L) := Finset.sum_mul _ _ _
        _ ≤ ∑ i : Fin (L + 1), α i * B.zNeg i := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (B.zNeg_last_le_zNeg i) (hα_nn i)
    linarith [hz.2]
  · have hα0 := sum_eq_zero_of_nonneg hα_nn (by simpa [ht1'] using ht1.symm)
    have hy1_0 : y 1 = 0 := by simp [hy1, hα0]
    simp only [ht0, neg_zero, zero_mul] at hy0
    have hy0_0 : y 0 = 0 := by linarith
    linarith [hy2.1, hz.2.trans B.zNeg_last_neg]

/-- Repaired outer MIP-SOS2 reformulation `\mathcal{H}(\check{z})` of Proposition 2, replacing
`-t_0 zLo ≤ y_0` by `t_0 zLo ≤ y_0`. -/
def OuterReformH {L R : ℕ} (B : ValidBreakpoints L R) (zLo zHi : ℝ)
    (α : Fin (L + 1) → ℝ) (t y : Fin 3 → ℝ) (z ζ : ℝ) : Prop :=
  (∀ i : Fin (R + 1), cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)) * t 0 + t 1 +
      outerSlopeRight B i * y 2 + outerInterceptRight B i * t 2 ≥ ζ) ∧
    (cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)) * t 0 +
      (∑ i : Fin (L + 1), α i * cdf (gaussianReal 0 1) (B.zNeg i)) + t 2 ≥ ζ) ∧
    (∀ j : Fin 3, Optimization.IsBinary (t j)) ∧
    t 0 + t 1 + t 2 = 1 ∧
    z = y 0 + y 1 + y 2 ∧
    (t 0 * zLo ≤ y 0 ∧ y 0 ≤ t 0 * B.zNeg (Fin.last L)) ∧
    (0 ≤ y 2 ∧ y 2 ≤ t 2 * zHi) ∧
    (∀ i : Fin (L + 1), 0 ≤ α i) ∧
    y 1 = ∑ i : Fin (L + 1), α i * B.zNeg i ∧
    t 1 = ∑ i : Fin (L + 1), α i ∧
    (t 1 = 1 → Optimization.IsSOS2Weights
      (fun j : Fin ((L - 1) + 2) ↦ α (j.cast (by have := B.hL; omega))))

theorem outerReformH_def {L R : ℕ} (B : ValidBreakpoints L R) (zLo zHi : ℝ)
    (α : Fin (L + 1) → ℝ) (t y : Fin 3 → ℝ) (z ζ : ℝ) :
    OuterReformH B zLo zHi α t y z ζ =
      ((∀ i : Fin (R + 1), cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)) * t 0 + t 1 +
          outerSlopeRight B i * y 2 + outerInterceptRight B i * t 2 ≥ ζ) ∧
        (cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)) * t 0 +
          (∑ i : Fin (L + 1), α i * cdf (gaussianReal 0 1) (B.zNeg i)) + t 2 ≥ ζ) ∧
        (∀ j : Fin 3, Optimization.IsBinary (t j)) ∧
        t 0 + t 1 + t 2 = 1 ∧
        z = y 0 + y 1 + y 2 ∧
        (t 0 * zLo ≤ y 0 ∧ y 0 ≤ t 0 * B.zNeg (Fin.last L)) ∧
        (0 ≤ y 2 ∧ y 2 ≤ t 2 * zHi) ∧
        (∀ i : Fin (L + 1), 0 ≤ α i) ∧
        y 1 = ∑ i : Fin (L + 1), α i * B.zNeg i ∧
        t 1 = ∑ i : Fin (L + 1), α i ∧
        (t 1 = 1 → Optimization.IsSOS2Weights
          (fun j : Fin ((L - 1) + 2) ↦ α (j.cast (by have := B.hL; omega))))) := by rfl

theorem OuterReformH.mem_Icc {L R : ℕ} {B : ValidBreakpoints L R} {zLo zHi : ℝ}
    (hzLo : zLo ≤ B.zNeg (Fin.last L)) (hzHi : 0 ≤ zHi)
    {α : Fin (L + 1) → ℝ} {t y : Fin 3 → ℝ} {z ζ : ℝ}
    (h : OuterReformH B zLo zHi α t y z ζ) : z ∈ Set.Icc zLo zHi := by
  rcases h with ⟨_, _, hbin, htsum, hyz, hy0, hy2, hα_nn, hy1, ht1, hSOS⟩
  have hneg_le : B.zNeg (Fin.last L) ≤ zHi := B.zNeg_last_neg.le.trans hzHi
  rcases binary_fin3_cases hbin htsum with ⟨ht0, ht1', ht2⟩ | ⟨ht0, ht1', ht2⟩ | ⟨ht0, ht1', ht2⟩
  · have hα0 := sum_eq_zero_of_nonneg hα_nn (by simpa [ht1'] using ht1.symm)
    have hy1_0 : y 1 = 0 := by simp [hy1, hα0]
    simp only [ht2, zero_mul] at hy2
    have hy2_0 : y 2 = 0 := by linarith
    simp only [ht0, one_mul] at hy0
    constructor <;> linarith [hy0.1, hy0.2, hneg_le]
  · obtain ⟨i, s, hs, hz_eq, _⟩ := sos2_weights_secant B (hSOS ht1')
    simp only [ht0, ht2, zero_mul] at hy0 hy2
    have hy0_0 : y 0 = 0 := by linarith
    have hy2_0 : y 2 = 0 := by linarith
    have hlow : B.zNeg (Fin.last L) ≤ z := by
      have hi1 := B.zNeg_last_le_zNeg i.castSucc
      have hi2 := B.zNeg_last_le_zNeg i.succ
      nlinarith [hs.1, hs.2, hyz, hy1, hz_eq]
    have hup : z ≤ 0 := by
      have hi1 := B.zNeg_nonpos i.castSucc
      have hi2 := B.zNeg_nonpos i.succ
      nlinarith [hs.1, hs.2, hyz, hy1, hz_eq]
    exact ⟨hzLo.trans hlow, hup.trans hzHi⟩
  · have hα0 := sum_eq_zero_of_nonneg hα_nn (by simpa [ht1'] using ht1.symm)
    have hy1_0 : y 1 = 0 := by simp [hy1, hα0]
    simp only [ht0, zero_mul] at hy0
    have hy0_0 : y 0 = 0 := by linarith
    simp only [ht2, one_mul] at hy2
    exact ⟨hzLo.trans (B.zNeg_last_neg.le.trans (by linarith [hy2.1])), by linarith [hy2.2]⟩

theorem OuterReformH.le_barPhi {L R : ℕ} {B : ValidBreakpoints L R} {zLo zHi : ℝ}
    {α : Fin (L + 1) → ℝ} {t y : Fin 3 → ℝ} {z ζ : ℝ}
    (h : OuterReformH B zLo zHi α t y z ζ) : ζ ≤ barPhi B z := by
  rcases h with ⟨hR_ineq, hL_ineq, hbin, htsum, hyz, hy0, hy2, hα_nn, hy1, ht1, hSOS⟩
  rcases binary_fin3_cases hbin htsum with ⟨ht0, ht1', ht2⟩ | ⟨ht0, ht1', ht2⟩ | ⟨ht0, ht1', ht2⟩
  · have hα0 := sum_eq_zero_of_nonneg hα_nn (by simpa [ht1'] using ht1.symm)
    have hy1_0 : y 1 = 0 := by simp [hy1, hα0]
    simp only [ht2, zero_mul] at hy2
    have hy2_0 : y 2 = 0 := by linarith
    simp only [ht0, one_mul] at hy0
    have hz_le : z ≤ B.zNeg (Fin.last L) := by linarith [hy0.2]
    rw [barPhi_eq_cdf_zNeg_last_of_le B hz_le]
    simpa [ht0, ht2, hα0] using hL_ineq
  · simp only [ht0, ht2, zero_mul] at hy0 hy2
    have hy0_0 : y 0 = 0 := by linarith
    have hy2_0 : y 2 = 0 := by linarith
    obtain ⟨i, s, hs, hz_sum, hcdf_sum⟩ := sos2_weights_secant B (hSOS ht1')
    have hz_eq : z = (1 - s) * B.zNeg i.castSucc + s * B.zNeg i.succ := by
      rw [hyz, hy0_0, hy2_0, hy1, hz_sum]; ring
    have hz_mem : z ∈ Set.Icc (B.zNeg i.succ) (B.zNeg i.castSucc) := by
      have hlt := (B.zNeg_succ_lt_castSucc i).le
      constructor <;> nlinarith [hs.1, hs.2]
    rw [barPhi_eq_secant_on B i hz_mem]
    have hline : outerSlopeLeft B i * z + outerInterceptLeft B i =
        (1 - s) * cdf (gaussianReal 0 1) (B.zNeg i.castSucc) +
          s * cdf (gaussianReal 0 1) (B.zNeg i.succ) := by
      have hne : B.zNeg i.castSucc - B.zNeg i.succ ≠ 0 :=
        (sub_pos.mpr (B.zNeg_succ_lt_castSucc i)).ne'
      rw [outerLeft_line_eq_local, hz_eq]; field_simp [hne]; ring
    rw [hline, ← hcdf_sum]
    simpa [ht0, ht2] using hL_ineq
  · have hα0 := sum_eq_zero_of_nonneg hα_nn (by simpa [ht1'] using ht1.symm)
    have hy1_0 : y 1 = 0 := by simp [hy1, hα0]
    simp only [ht0, zero_mul] at hy0
    have hy0_0 : y 0 = 0 := by linarith
    have hz_nn : 0 ≤ z := by linarith [hy2.1]
    have hy2_eq : y 2 = z := by linarith
    rw [barPhi_def, ite_eq_left_iff.mpr fun h ↦ absurd hz_nn h]
    refine le_min (by simpa [ht0, ht2, hα0] using hL_ineq) (Finset.le_inf' _ _ fun i _ ↦ ?_)
    have hi := hR_ineq i
    simp only [ht0, ht1', ht2, mul_zero, add_zero, zero_add, mul_one, hy2_eq] at hi
    exact hi

/-- Exact pointwise Proposition 2: for
`z ∈ [zLo, zHi]`, `\bar{\Phi}(z) ≥ ζ` iff `(z, ζ)` extends to a point in `OuterReformH`. -/
theorem outerReformH_iff {L R : ℕ} (B : ValidBreakpoints L R) {zLo zHi z ζ : ℝ}
    (hz : z ∈ Set.Icc zLo zHi) :
    ζ ≤ barPhi B z ↔ ∃ α t y, OuterReformH B zLo zHi α t y z ζ := by
  refine ⟨fun hζ ↦ ?_, fun ⟨_, _, _, h⟩ ↦ h.le_barPhi⟩
  by_cases hz0 : 0 ≤ z
  · refine ⟨0, ![0, 0, 1], ![0, 0, z], fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hinf : barPhi B z ≤ outerSlopeRight B i * z + outerInterceptRight B i := by
        rw [barPhi_def, ite_eq_left_iff.mpr fun h ↦ absurd hz0 h]
        exact (min_le_right _ _).trans (Finset.inf'_le (fun j : Fin (R + 1) ↦
          outerSlopeRight B j * z + outerInterceptRight B j) (Finset.mem_univ i))
      simp; linarith
    · simp; linarith [barPhi_le_one B z]
    · intro j; fin_cases j <;> simp
    · simp
    · simp
    · simp
    · simp [hz0, hz.2]
    · intro _; rfl
    · simp
    · simp
    · intro h; simp at h
  · have hz_lt0 : z < 0 := lt_of_not_ge hz0
    by_cases htail : z < B.zNeg (Fin.last L)
    · refine ⟨0, ![1, 0, 0], ![z, 0, 0], fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hbar := barPhi_eq_cdf_zNeg_last_of_le B htail.le
        simp; linarith
      · have hbar := barPhi_eq_cdf_zNeg_last_of_le B htail.le
        simp; linarith
      · intro j; fin_cases j <;> simp
      · simp
      · simp
      · simp [hz.1, htail.le]
      · simp
      · intro _; rfl
      · simp
      · simp
      · intro h; simp at h
    · obtain ⟨i, hi⟩ := B.exists_zNeg_Icc (le_of_not_gt htail) hz_lt0.le
      have heq : (L - 1) + 2 = L + 1 := by have := B.hL; omega
      let s : ℝ := (B.zNeg i.castSucc - z) / (B.zNeg i.castSucc - B.zNeg i.succ)
      have hden : 0 < B.zNeg i.castSucc - B.zNeg i.succ := sub_pos.mpr (B.zNeg_succ_lt_castSucc i)
      have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hi.2) hden.le, (div_le_one hden).mpr (by linarith [hi.1])⟩
      let k : Fin ((L - 1) + 1) := i.cast (by have := B.hL; omega)
      let α : Fin (L + 1) → ℝ := fun d ↦ Optimization.sos2SegmentWeight k s (d.cast heq.symm)
      have hSOS_w : Optimization.IsSOS2Weights
          (fun j : Fin ((L - 1) + 2) ↦ α (j.cast heq)) := by
        simpa [α] using Optimization.isSOS2Weights_sos2SegmentWeight k hs
      have hα_sum : ∑ d : Fin (L + 1), α d = 1 := by
        calc ∑ d : Fin (L + 1), α d
            = ∑ j : Fin ((L - 1) + 2), Optimization.sos2SegmentWeight k s j :=
              Fintype.sum_equiv (finCongr heq.symm) _ _ fun d ↦ by simp [α, finCongr_apply]
          _ = 1 := Optimization.sum_sos2SegmentWeight k s
      have hα_z : ∑ d : Fin (L + 1), α d * B.zNeg d = z := by
        have hcs : (k.castSucc).cast heq = i.castSucc := Fin.ext rfl
        have hsc : (k.succ).cast heq = i.succ := Fin.ext rfl
        have hinterp : ∑ d : Fin (L + 1), α d * B.zNeg d =
            Optimization.sos2Interp (fun j : Fin ((L - 1) + 2) ↦ B.zNeg (j.cast heq))
              (Optimization.sos2SegmentWeight k s) := by
          rw [Optimization.sos2Interp_def]
          exact Fintype.sum_equiv (finCongr heq.symm) _ _ fun d ↦ by
            simp [α, finCongr_apply, smul_eq_mul]
        rw [hinterp, Optimization.sos2Interp_sos2SegmentWeight]
        simp only [smul_eq_mul, hcs, hsc, s]
        field_simp [hden.ne']; ring
      have hα_cdf : ∑ d : Fin (L + 1), α d * cdf (gaussianReal 0 1) (B.zNeg d) = barPhi B z := by
        have hcs : (k.castSucc).cast heq = i.castSucc := Fin.ext rfl
        have hsc : (k.succ).cast heq = i.succ := Fin.ext rfl
        have hinterp : ∑ d : Fin (L + 1), α d * cdf (gaussianReal 0 1) (B.zNeg d) =
            Optimization.sos2Interp
              (fun j : Fin ((L - 1) + 2) ↦ cdf (gaussianReal 0 1) (B.zNeg (j.cast heq)))
              (Optimization.sos2SegmentWeight k s) := by
          rw [Optimization.sos2Interp_def]
          exact Fintype.sum_equiv (finCongr heq.symm) _ _ fun d ↦ by
            simp [α, finCongr_apply, smul_eq_mul]
        rw [hinterp, Optimization.sos2Interp_sos2SegmentWeight, barPhi_eq_secant_on B i hi,
          outerLeft_line_eq_local]
        simp only [smul_eq_mul, hcs, hsc, s]
        field_simp [hden.ne']; ring
      refine ⟨α, ![0, 1, 0], ![0, z, 0], fun _ ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp; linarith [barPhi_le_one B z]
      · simp [hα_cdf]; linarith
      · intro j; fin_cases j <;> simp
      · simp
      · simp
      · simp
      · simp
      · intro d; exact (Optimization.isSOS2Weights_sos2SegmentWeight k hs).lam_nonneg _
      · simpa using hα_z.symm
      · simpa using hα_sum.symm
      · intro _; exact hSOS_w

/-- Existential Proposition 2 (`\label{prop:phi_pwl_outer_reformulation}`, L618–L620). -/
theorem exists_barPhi_ge_iff_nonempty_outerReformH {L R : ℕ} (B : ValidBreakpoints L R)
    {zLo zHi : ℝ} (hzLo : zLo ≤ B.zNeg (Fin.last L)) (hzHi : B.zPos (Fin.last R) ≤ zHi) :
    (∃ z ∈ Set.Icc zLo zHi, ∃ ζ : ℝ, ζ ≤ barPhi B z) ↔
      ∃ α t y z ζ, OuterReformH B zLo zHi α t y z ζ := by
  constructor
  · rintro ⟨z, hz, ζ, hζ⟩
    obtain ⟨α, t, y, h⟩ := (outerReformH_iff B hz).mp hζ
    exact ⟨α, t, y, z, ζ, h⟩
  · rintro ⟨α, t, y, z, ζ, h⟩
    exact ⟨z, h.mem_Icc hzLo (B.zPos_last_pos.le.trans hzHi), ζ, h.le_barPhi⟩

/-! ### 2. PWL-O Model, Feasibility Inclusion, and Objective Lower Bound -/

/-- Feasible tuple predicate for the PWL-O model (`\label{eq:ccp_pwl-outer}`, L653–L664). -/
def PwlOuterFeasible {n K L R : ℕ} (P : GmmChanceConstrainedProblem n K)
    (B : ValidBreakpoints L R) (zLo zHi θ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (z ζ lam : Fin K → ℝ) (α : Fin K → Fin (L + 1) → ℝ) (t y : Fin K → Fin 3 → ℝ) : Prop :=
  x ∈ P.X ∧
    (∑ k : Fin K, (P.weights.weights k : ℝ) * ζ k) ≥ θ ∧
    (∀ k : Fin K, ζ k ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ k : Fin K, 0 ≤ lam k) ∧
    (∀ k : Fin K, OuterReformH B zLo zHi (α k) (t k) (y k) (z k) (ζ k)) ∧
    (∀ k : Fin K, z k * lam k ≤ P.b - ⟪P.mu k, x⟫_ℝ) ∧
    (∀ k : Fin K, quadForm (P.Sigma k) x = (lam k) ^ 2)

theorem pwlOuterFeasible_def {n K L R : ℕ} (P : GmmChanceConstrainedProblem n K)
    (B : ValidBreakpoints L R) (zLo zHi θ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (z ζ lam : Fin K → ℝ) (α : Fin K → Fin (L + 1) → ℝ) (t y : Fin K → Fin 3 → ℝ) :
    PwlOuterFeasible P B zLo zHi θ x z ζ lam α t y =
      (x ∈ P.X ∧
        (∑ k : Fin K, (P.weights.weights k : ℝ) * ζ k) ≥ θ ∧
        (∀ k : Fin K, ζ k ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ k : Fin K, 0 ≤ lam k) ∧
        (∀ k : Fin K, OuterReformH B zLo zHi (α k) (t k) (y k) (z k) (ζ k)) ∧
        (∀ k : Fin K, z k * lam k ≤ P.b - ⟪P.mu k, x⟫_ℝ) ∧
        (∀ k : Fin K, quadForm (P.Sigma k) x = (lam k) ^ 2)) := by rfl

/-- Decision-variable feasible set of the PWL-O model. -/
def pwlOuterFeasibleSet {n K L R : ℕ} (P : GmmChanceConstrainedProblem n K)
    (B : ValidBreakpoints L R) (zLo zHi θ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ z ζ lam α t y, PwlOuterFeasible P B zLo zHi θ x z ζ lam α t y}

theorem pwlOuterFeasibleSet_def {n K L R : ℕ} (P : GmmChanceConstrainedProblem n K)
    (B : ValidBreakpoints L R) (zLo zHi θ : ℝ) :
    pwlOuterFeasibleSet P B zLo zHi θ =
      {x | ∃ z ζ lam α t y, PwlOuterFeasible P B zLo zHi θ x z ζ lam α t y} := by rfl

theorem mem_pwlOuterFeasibleSet_iff {n K L R : ℕ} (P : GmmChanceConstrainedProblem n K)
    (B : ValidBreakpoints L R) (zLo zHi θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ pwlOuterFeasibleSet P B zLo zHi θ ↔
      ∃ z ζ lam α t y, PwlOuterFeasible P B zLo zHi θ x z ζ lam α t y := by rfl

/-- Optimal objective value `inf {⟪c, x⟫ | x ∈ pwlOuterFeasibleSet}` of PWL-O. -/
def pwlOuterOptVal {n K L R : ℕ} (P : GmmChanceConstrainedProblem n K)
    (B : ValidBreakpoints L R) (zLo zHi θ : ℝ) : ℝ :=
  sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪P.c, x⟫_ℝ) '' pwlOuterFeasibleSet P B zLo zHi θ)

theorem pwlOuterOptVal_def {n K L R : ℕ} (P : GmmChanceConstrainedProblem n K)
    (B : ValidBreakpoints L R) (zLo zHi θ : ℝ) :
    pwlOuterOptVal P B zLo zHi θ =
      sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪P.c, x⟫_ℝ) ''
        pwlOuterFeasibleSet P B zLo zHi θ) := by rfl

theorem mem_pwlOuterFeasibleSet_iff_exists_barPhi {n K L R : ℕ}
    (P : GmmChanceConstrainedProblem n K) (B : ValidBreakpoints L R) {zLo zHi : ℝ}
    (hzLo : zLo ≤ B.zNeg (Fin.last L)) (hzHi : B.zPos (Fin.last R) ≤ zHi)
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ pwlOuterFeasibleSet P B zLo zHi θ ↔
      ∃ z ζ lam : Fin K → ℝ, x ∈ P.X ∧ (∑ k : Fin K, (P.weights.weights k : ℝ) * ζ k) ≥ θ ∧
        (∀ k : Fin K, ζ k ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k : Fin K, 0 ≤ lam k) ∧
        (∀ k : Fin K, z k ∈ Set.Icc zLo zHi) ∧ (∀ k : Fin K, ζ k ≤ barPhi B (z k)) ∧
        (∀ k : Fin K, z k * lam k ≤ P.b - ⟪P.mu k, x⟫_ℝ) ∧
        (∀ k : Fin K, quadForm (P.Sigma k) x = (lam k) ^ 2) := by
  classical
  constructor
  · rintro ⟨z, ζ, lam, α, t, y, hxX, hsum, hζ01, hlam, hH, hbil, hquad⟩
    exact ⟨z, ζ, lam, hxX, hsum, hζ01, hlam,
      fun k ↦ (hH k).mem_Icc hzLo (B.zPos_last_pos.le.trans hzHi),
      fun k ↦ (hH k).le_barPhi, hbil, hquad⟩
  · rintro ⟨z, ζ, lam, hxX, hsum, hζ01, hlam, hz_mem, hbar, hbil, hquad⟩
    have hex : ∀ k : Fin K, ∃ αk tk yk, OuterReformH B zLo zHi αk tk yk (z k) (ζ k) :=
      fun k ↦ (outerReformH_iff B (hz_mem k)).mp (hbar k)
    choose α t y hH using hex
    exact ⟨z, ζ, lam, α, t, y, hxX, hsum, hζ01, hlam, hH, hbil, hquad⟩

theorem feasibleSet_subset_pwlOuterFeasibleSet {n K L R : ℕ}
    (P : GmmChanceConstrainedProblem n K) (B : ValidBreakpoints L R)
    (hpos : AssumptionPosDef P) {zLo zHi θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hq : (gaussianReal 0 1).quantile θ ∈ Set.Icc zLo zHi)
    (hz_box : ∀ x ∈ feasibleSet P θ, x ≠ 0 → ∀ k : Fin K,
      (P.b - ⟪P.mu k, x⟫_ℝ) / quadStd (P.Sigma k) x ∈ Set.Icc zLo zHi) :
    feasibleSet P θ ⊆ pwlOuterFeasibleSet P B zLo zHi θ := by
  classical
  intro x hx
  have hpos' := (assumptionPosDef_iff P).mp hpos
  obtain ⟨hxX, hxP⟩ := (mem_feasibleSet_iff P θ x).mp hx
  have hw_sum : ∑ k : Fin K, (P.weights.weights k : ℝ) = 1 := by
    exact_mod_cast P.weights.total_of_fintype
  by_cases hx0 : x = 0
  · subst hx0
    have hb_nn : 0 ≤ P.b := by
      by_contra hb_neg
      have hzero : gmmProb P 0 = 0 := by simp [gmmProb_def, compProb_zero, not_le.mp hb_neg]
      linarith
    let qθ : ℝ := (gaussianReal 0 1).quantile θ
    have hcdf_q : cdf (gaussianReal 0 1) qθ = θ :=
      Measure.cdf_quantile (gaussianReal 0 1)
        (TauCeti.Probability.contDiff_cdf_gaussianReal 0 (n := 1) one_ne_zero).continuous
        hθ0 hθ1
    have hq_le : θ ≤ barPhi B qθ := by rw [← hcdf_q]; exact cdf_le_barPhi B qθ
    have hex : ∀ k : Fin K, ∃ αk tk yk, OuterReformH B zLo zHi αk tk yk qθ θ := fun _ ↦
      (outerReformH_iff B hq).mp hq_le
    choose α t y hH using hex
    refine ⟨fun _ ↦ qθ, fun _ ↦ θ, fun _ ↦ 0, α, t, y, hxX, ?_,
      fun _ ↦ ⟨hθ0.le, hθ1.le⟩, fun _ ↦ le_rfl, hH, fun _ ↦ by simp [hb_nn], fun _ ↦ by simp⟩
    exact ge_of_eq <| by rw [← Finset.sum_mul, hw_sum, one_mul]
  · let z : Fin K → ℝ := fun k ↦ (P.b - ⟪P.mu k, x⟫_ℝ) / quadStd (P.Sigma k) x
    let ζ : Fin K → ℝ := fun k ↦ cdf (gaussianReal 0 1) (z k)
    let lam : Fin K → ℝ := fun k ↦ quadStd (P.Sigma k) x
    have hex : ∀ k : Fin K, ∃ αk tk yk, OuterReformH B zLo zHi αk tk yk (z k) (ζ k) := fun k ↦
      (outerReformH_iff B (hz_box x hx hx0 k)).mp (cdf_le_barPhi B (z k))
    choose α t y hH using hex
    have hbil : ∀ k : Fin K, z k * lam k ≤ P.b - ⟪P.mu k, x⟫_ℝ := fun k ↦ by
      have hlam_pos : 0 < lam k := quadStd_pos_of_posDef (hpos' k) hx0
      simp only [z, lam, div_mul_cancel₀ _ hlam_pos.ne', le_rfl]
    have hquad : ∀ k : Fin K, quadForm (P.Sigma k) x = (lam k) ^ 2 := fun k ↦
      (quadStd_sq_of_posSemidef (hpos' k).posSemidef x).symm
    refine ⟨z, ζ, lam, α, t, y, hxX, ?_, fun k ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩,
      fun k ↦ quadStd_nonneg _ _, hH, hbil, hquad⟩
    simpa [gmmProb_def, compProb_of_ne_zero _ _ _ hx0, z, ζ] using hxP

theorem pwlOuterOptVal_le_optVal {n K L R : ℕ}
    (P : GmmChanceConstrainedProblem n K) (B : ValidBreakpoints L R)
    (hpos : AssumptionPosDef P) (hX_bdd : Bornology.IsBounded P.X)
    {zLo zHi θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hq : (gaussianReal 0 1).quantile θ ∈ Set.Icc zLo zHi)
    (hz_box : ∀ x ∈ feasibleSet P θ, x ≠ 0 → ∀ k : Fin K,
      (P.b - ⟪P.mu k, x⟫_ℝ) / quadStd (P.Sigma k) x ∈ Set.Icc zLo zHi)
    (hne : (feasibleSet P θ).Nonempty) :
    pwlOuterOptVal P B zLo zHi θ ≤ optVal P θ := by
  obtain ⟨R₀, hR₀⟩ := hX_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hbdd : BddBelow ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪P.c, x⟫_ℝ) ''
      pwlOuterFeasibleSet P B zLo zHi θ) := by
    refine ⟨-‖P.c‖ * R₀, ?_⟩
    rintro _ ⟨x, ⟨_, _, _, _, _, _, hxX, _⟩, rfl⟩
    have hxR : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hxX
    nlinarith [(abs_le.mp (abs_real_inner_le_norm P.c x)).1, norm_nonneg P.c]
  rw [pwlOuterOptVal_def, optVal_def]
  exact csInf_le_csInf hbdd (hne.image _)
    (Set.image_mono (feasibleSet_subset_pwlOuterFeasibleSet P B hpos hθ0 hθ1 hq hz_box))

end Papers.arxiv_2511_16960
