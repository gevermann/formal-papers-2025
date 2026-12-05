module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankitha E Bangera, "Corrections to Friis
   noise factor formulas for cascade networks", arXiv:2506.09900 (v1),
   https://arxiv.org/abs/2506.09900v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09900.Basic
public import Papers.arxiv_2506_09900.CascadeNoiseFactor
public import Papers.arxiv_2506_09900.StaircaseAPD
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Comparison of Corrected and Classical Friis Cascade Noise Factors

This module formalizes the comparisons between the corrected cascade noise factor formulas
(`bangStageNoiseFactor`, `bangTotalNoiseFactor`) and the classical Friis formulas
(`friisStageNoiseFactor`, `friisTotalNoiseFactor`) from `Section 3.1` (`Fig. 2`), `Appendix C`
(`Eqs. (C.1)–(C.2)`), and `Section 3.2` (`Fig. 3`) of `arXiv:2506.09900v1`, together with the
amplitude-gain signal identity (`Section 2`) and the internal noise ratio `δ_{int(x)}`
(`Table 1`).

## Main declarations

- `stageSignal_ratio_eq_gain`, `stageSignal_eq_mul_prod_sq`: Stage signal ratio and amplitude-gain
  expansion `G_x = M_x ^ 2` (`Section 2`).
- `bangStageNoiseFactor_zero_eq_friis`, `bangStageNoiseFactor_one_eq`: First-stage equality
  (`Eq. (C.1)`) and second-stage formula (`Eq. (C.2)`).
- `bangStageNoiseFactor_le_friis`, `bangStageNoiseFactor_lt_friis_of_gain_gt_one`,
  `bangStageNoiseFactor_lt_friis_of_noise_pos`: Stage-wise comparison when `Nint = 0`
  (`Section 3.1`, `Eq. (C.2)`).
- `bangStageNoiseFactor_eq_friis_iff`,
  `sec3_1_equality_with_nonzero_external_noise_counterexample`:
  Sharp equality characterization and concrete witness repairing the boundary-condition claim in
  `Section 3.1`.
- `stageNoiseFactor_eq_one_of_zero_noise`, `friisStageNoiseFactor_const_eq`,
  `bangStageNoiseFactor_strictAnti_of_const_ext`,
  `bangTotalNoiseFactor_eq_friisTotalNoiseFactor_of_internal_zero`,
  `bangTotalNoiseFactor_strictMono_of_const_ext`: Behavior illustrated in `Fig. 2a–c`.
- `internalNoiseRatio`, `bangStageNoiseFactor_eq_one_add_internalNoiseRatio`: Internal noise ratio
  `δ_{int(x)}` (`Table 1`).
- `friisStageNoiseFactor_eq_one_of_ext_zero`, `friisTotalNoiseFactor_eq_one_of_ext_zero`,
  `friisStageNoiseFactor_lt_bang_of_ext_zero`, `friisTotalNoiseFactor_lt_bang_of_ext_zero`,
  `bangTotalNoiseFactor_lt_succ_of_int_pos`: Comparison when `Next = 0` (`Section 3.2`).
- `constRatioInternalNoise`, `bangStageNoiseFactor_eq_of_const_ratio`,
  `bangTotalNoiseFactor_eq_of_const_ratio`,
  `bangTotalNoiseFactor_sub_friis_strictMono_of_const_ratio`: Constant internal-to-input noise
  ratio regime `N_{int(x)} / N_{i(x)} = k₂ > 0` (`Section 3.2`, `Fig. 3a–b`).
- `staircaseInternalNoise`, `bangStageNoiseFactor_eq_staircaseStepExcessNoiseFactor`,
  `bangTotalNoiseFactor_eq_staircaseTotalExcessNoiseFactor`: Direct structural correlation between
  a cascade network (`Next = 0`) and an `n`-step staircase APD (`Section 3.3`, `Table 1`).

## Source correspondence

- `Section 2`: `stageSignal_ratio_eq_gain`, `stageSignal_eq_mul_prod_sq`.
- `Section 3.1`: `bangStageNoiseFactor_le_friis`,
  `bangStageNoiseFactor_eq_friis_iff`, `bangStageNoiseFactor_lt_friis_of_gain_gt_one`,
  `bangStageNoiseFactor_lt_friis_of_noise_pos`,
  `bangTotalNoiseFactor_eq_friisTotalNoiseFactor_of_internal_zero`.
- `Fig. 2`: `stageNoiseFactor_eq_one_of_zero_noise` (`Fig. 2a`),
  `friisStageNoiseFactor_const_eq`, `bangStageNoiseFactor_succ_lt_of_const_ext`,
  `bangStageNoiseFactor_strictAnti_of_const_ext`, `bangStageNoiseFactor_const_lt_friis`
  (`Fig. 2b`), `bangTotalNoiseFactor_lt_succ_of_const_ext`,
  `bangTotalNoiseFactor_strictMono_of_const_ext` (`Fig. 2c`).
- `Appendix C`: `bangStageNoiseFactor_zero_eq_friis` (`Eq. (C.1)`),
  `bangStageNoiseFactor_one_eq` (`Eq. (C.2)`).
- `Section 3.2`, `Fig. 3`, `Table 1`:
  `internalNoiseRatio`, `bangStageNoiseFactor_eq_one_add_internalNoiseRatio`,
  `friisStageNoiseFactor_eq_one_of_ext_zero`, `friisTotalNoiseFactor_eq_one_of_ext_zero`,
  `friisStageNoiseFactor_lt_bang_of_ext_zero`, `friisTotalNoiseFactor_lt_bang_of_ext_zero`,
  `bangTotalNoiseFactor_lt_succ_of_int_pos`, `constRatioInternalNoise`,
  `bangStageNoiseFactor_eq_of_const_ratio` (`Fig. 3a`),
  `bangTotalNoiseFactor_eq_of_const_ratio`,
  `bangTotalNoiseFactor_sub_friis_strictMono_of_const_ratio` (`Fig. 3b`).
- `Section 3.3`, `Table 1`:
  `staircaseInternalNoise`, `internalNoiseRatio_staircaseInternalNoise`,
  `bangStageNoiseFactor_eq_staircaseStepExcessNoiseFactor`,
  `bangTotalNoiseFactor_eq_staircaseTotalExcessNoiseFactor`.

## Formalization Notes

In `Section 3.1` (`arXiv:2506.09900v1`), the manuscript asserts that for `x ≥ 2` (1-indexed) and
`Nint = 0`, `F_x^{Bang} ≠ F_x^{Friis}` except when all stage noises vanish (`F_x = 1`).
In fact, equality `F_x^{Bang} = F_x^{Friis}` holds if and only if `Next x = 0` or all preceding
stages satisfy `G_j = 1 ∧ Next j = 0`, as established in `bangStageNoiseFactor_eq_friis_iff` and
witnessed by `sec3_1_equality_with_nonzero_external_noise_counterexample`.
-/

public section

namespace Papers.arxiv_2506_09900

/-! ### Section 2: Stage signal ratio and amplitude-gain representation -/

/-- The ratio of stage `x` output signal power to input signal power equals the stage power gain
`G x`, provided `Sᵢ ≠ 0` and all preceding power gains are nonzero. -/
theorem stageSignal_ratio_eq_gain {Sᵢ : ℝ} {G : ℕ → ℝ} {x : ℕ}
    (hS : Sᵢ ≠ 0) (hG : ∀ j < x, G j ≠ 0) :
    stageSignal Sᵢ G (x + 1) / stageSignal Sᵢ G x = G x := by
  have hSig : stageSignal Sᵢ G x ≠ 0 := by
    rw [stageSignal_eq_mul_prod]
    exact mul_ne_zero hS (Finset.prod_ne_zero_iff.mpr fun j hj ↦ hG j (Finset.mem_range.mp hj))
  rw [stageSignal_succ, mul_div_cancel_right₀ _ hSig]

/-- Signal power at boundary `k` expressed in terms of stage amplitude gains `M_j` where
`G_j = M_j ^ 2`. -/
theorem stageSignal_eq_mul_prod_sq {Sᵢ : ℝ} {G M : ℕ → ℝ} {k : ℕ}
    (hG : ∀ j < k, G j = M j ^ 2) :
    stageSignal Sᵢ G k = Sᵢ * ∏ j ∈ Finset.range k, M j ^ 2 := by
  rw [stageSignal_eq_mul_prod]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ hG j (Finset.mem_range.mp hj)

/-! ### Section 3.1 & Appendix C: Comparison neglecting internally generated stage noises -/

/-- First-stage equivalence (`Appendix C`, `Eq. (C.1)`): when `Nint 0 = 0`, the corrected and
Friis first-stage noise factors coincide. -/
theorem bangStageNoiseFactor_zero_eq_friis {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ}
    (hInt : Nint 0 = 0) :
    bangStageNoiseFactor Nᵢ G Nint Next 0 = friisStageNoiseFactor Nᵢ G Next 0 := by
  rw [bangStageNoiseFactor_def, friisStageNoiseFactor_def, stageNoise_zero, hInt, zero_add]

/-- Explicit second-stage noise factor formula (`Appendix C`, `Eq. (C.2)`) when internal noises at
the first two stages vanish (`Nint 0 = 0`, `Nint 1 = 0`). -/
theorem bangStageNoiseFactor_one_eq {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ}
    (hInt0 : Nint 0 = 0) (hInt1 : Nint 1 = 0) :
    bangStageNoiseFactor Nᵢ G Nint Next 1 = 1 + Next 1 / ((Nᵢ * G 0 + Next 0) * G 1) := by
  rw [bangStageNoiseFactor_def, stageNoise_succ, stageNoise_zero, hInt0, hInt1, add_zero,
    zero_add, mul_comm (G 0) Nᵢ]

/-- When both internal and external stage noises vanish at stage `x`, both the corrected and
Friis stage-wise noise factors equal `1` (`Fig. 2a`). -/
theorem stageNoiseFactor_eq_one_of_zero_noise {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {x : ℕ}
    (hInt : Nint x = 0) (hExt : Next x = 0) :
    bangStageNoiseFactor Nᵢ G Nint Next x = 1 ∧ friisStageNoiseFactor Nᵢ G Next x = 1 := by
  rw [bangStageNoiseFactor_def, friisStageNoiseFactor_def, hInt, hExt]
  simp

/-- Stage-wise upper bound (`Section 3.1`): when internal noises vanish and preceding stage power
gains satisfy `1 ≤ G j`, the corrected stage-wise noise factor never exceeds Friis' estimate. -/
theorem bangStageNoiseFactor_le_friis {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {x : ℕ}
    (hN : 0 < Nᵢ) (hG : ∀ j < x, 1 ≤ G j) (hGx : 0 < G x)
    (hInt : ∀ j ≤ x, Nint j = 0) (hExt : ∀ j ≤ x, 0 ≤ Next j) :
    bangStageNoiseFactor Nᵢ G Nint Next x ≤ friisStageNoiseFactor Nᵢ G Next x := by
  rw [bangStageNoiseFactor_def, friisStageNoiseFactor_def, hInt x le_rfl, zero_add]
  have hNoise_ge : Nᵢ ≤ stageNoise Nᵢ G Nint Next x :=
    stageNoise_ge_init hN.le hG (fun j hj ↦ (hInt j hj.le).ge) (fun j hj ↦ hExt j hj.le)
  have hden_pos : 0 < Nᵢ * G x := mul_pos hN hGx
  have hden_le : Nᵢ * G x ≤ stageNoise Nᵢ G Nint Next x * G x :=
    mul_le_mul_of_nonneg_right hNoise_ge hGx.le
  linarith [div_le_div_of_nonneg_left (hExt x le_rfl) hden_pos hden_le]

private lemma bangStageNoiseFactor_lt_friis_of_noise_gt_init
    {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {x : ℕ}
    (hN : 0 < Nᵢ) (hGx : 0 < G x) (hInt_x : Nint x = 0) (hExt_x : 0 < Next x)
    (hNoise_gt : Nᵢ < stageNoise Nᵢ G Nint Next x) :
    bangStageNoiseFactor Nᵢ G Nint Next x < friisStageNoiseFactor Nᵢ G Next x := by
  rw [bangStageNoiseFactor_def, friisStageNoiseFactor_def, hInt_x, zero_add]
  have hden_pos : 0 < Nᵢ * G x := mul_pos hN hGx
  have hden_lt : Nᵢ * G x < stageNoise Nᵢ G Nint Next x * G x :=
    mul_lt_mul_of_pos_right hNoise_gt hGx
  linarith [div_lt_div_of_pos_left hExt_x hden_pos hden_lt]

/-- Strict inequality `F_x^{Bang} < F_x^{Friis}` (`Section 3.1`, `Eq. (C.2)`) when `Nint = 0`,
`0 < Next x`, and some preceding stage has power gain strictly greater than `1`. -/
theorem bangStageNoiseFactor_lt_friis_of_gain_gt_one {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {x j₀ : ℕ}
    (hN : 0 < Nᵢ) (hG : ∀ j < x, 1 ≤ G j) (hGx : 0 < G x)
    (hInt : ∀ j ≤ x, Nint j = 0) (hExt : ∀ j < x, 0 ≤ Next j) (hExt_x : 0 < Next x)
    (hj₀ : j₀ < x) (hG₀ : 1 < G j₀) :
    bangStageNoiseFactor Nᵢ G Nint Next x < friisStageNoiseFactor Nᵢ G Next x := by
  have hNoise_gt : Nᵢ < stageNoise Nᵢ G Nint Next x :=
    stageNoise_gt_init_of_gain_gt_one hN hG hj₀ hG₀ (fun j hj ↦ (hInt j hj.le).ge) hExt
  exact bangStageNoiseFactor_lt_friis_of_noise_gt_init hN hGx (hInt x le_rfl) hExt_x hNoise_gt

/-- Strict inequality `F_x^{Bang} < F_x^{Friis}` (`Section 3.1`, `Eq. (C.2)`) when `Nint = 0`,
`0 < Next x`, and some preceding stage adds strictly positive external noise. -/
theorem bangStageNoiseFactor_lt_friis_of_noise_pos {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {x m₀ : ℕ}
    (hN : 0 < Nᵢ) (hG : ∀ j < x, 1 ≤ G j) (hGx : 0 < G x)
    (hInt : ∀ j ≤ x, Nint j = 0) (hExt : ∀ j < x, 0 ≤ Next j) (hExt_x : 0 < Next x)
    (hm₀ : m₀ < x) (hExt₀ : 0 < Next m₀) :
    bangStageNoiseFactor Nᵢ G Nint Next x < friisStageNoiseFactor Nᵢ G Next x := by
  have hpos : 0 < Nint m₀ + Next m₀ := by rw [hInt m₀ hm₀.le, zero_add]; exact hExt₀
  have hNoise_gt : Nᵢ < stageNoise Nᵢ G Nint Next x :=
    stageNoise_gt_init_of_noise_pos hN.le hG (fun j hj ↦ (hInt j hj.le).ge) hExt hm₀ hpos
  exact bangStageNoiseFactor_lt_friis_of_noise_gt_init hN hGx (hInt x le_rfl) hExt_x hNoise_gt

/-- Sharp characterization of stage-wise equality (`Section 3.1` erratum repair): under
`Nint = 0`, `0 < Nᵢ`, `0 < G x`, `1 ≤ G j` for `j < x`, and `0 ≤ Next j` for `j ≤ x`, equality
`F_x^{Bang} = F_x^{Friis}` holds if and only if `Next x = 0` or every preceding stage has unit
gain and zero external noise (`∀ j < x, G j = 1 ∧ Next j = 0`). -/
theorem bangStageNoiseFactor_eq_friis_iff {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {x : ℕ}
    (hN : 0 < Nᵢ) (hG : ∀ j < x, 1 ≤ G j) (hGx : 0 < G x)
    (hInt : ∀ j ≤ x, Nint j = 0) (hExt : ∀ j ≤ x, 0 ≤ Next j) :
    bangStageNoiseFactor Nᵢ G Nint Next x = friisStageNoiseFactor Nᵢ G Next x ↔
      Next x = 0 ∨ ∀ j < x, G j = 1 ∧ Next j = 0 := by
  constructor
  · intro heq
    by_cases hExt_x : Next x = 0
    · exact Or.inl hExt_x
    · right
      rw [bangStageNoiseFactor_def, friisStageNoiseFactor_def, hInt x le_rfl, zero_add] at heq
      have hdiv : Next x / (stageNoise Nᵢ G Nint Next x * G x) = Next x / (Nᵢ * G x) :=
        add_left_cancel heq
      have hNoise_pos : 0 < stageNoise Nᵢ G Nint Next x :=
        stageNoise_pos hN (fun j hj ↦ zero_lt_one.trans_le (hG j hj))
          (fun j hj ↦ (hInt j hj.le).ge) (fun j hj ↦ hExt j hj.le)
      have hden_eq : stageNoise Nᵢ G Nint Next x * G x = Nᵢ * G x := by
        have h1 : Next x * (Nᵢ * G x) = Next x * (stageNoise Nᵢ G Nint Next x * G x) :=
          (div_eq_div_iff (mul_pos hNoise_pos hGx).ne' (mul_pos hN hGx).ne').mp hdiv
        exact (mul_left_cancel₀ hExt_x h1).symm
      have hNoise_eq : stageNoise Nᵢ G Nint Next x = Nᵢ := mul_right_cancel₀ hGx.ne' hden_eq
      intro j hj
      refine ⟨le_antisymm ?_ (hG j hj), le_antisymm ?_ (hExt j hj.le)⟩
      · by_contra hnot
        have hgt : 1 < G j := lt_of_not_ge hnot
        have hlt := stageNoise_gt_init_of_gain_gt_one hN hG hj hgt
          (fun i hi ↦ (hInt i hi.le).ge) (fun i hi ↦ hExt i hi.le)
        linarith
      · by_contra hnot
        have hgt : 0 < Next j := lt_of_not_ge hnot
        have hpos : 0 < Nint j + Next j := by rw [hInt j hj.le, zero_add]; exact hgt
        have hlt := stageNoise_gt_init_of_noise_pos hN.le hG
          (fun i hi ↦ (hInt i hi.le).ge) (fun i hi ↦ hExt i hi.le) hj hpos
        linarith
  · rintro (hExt_x | hPrev)
    · have h1 := stageNoiseFactor_eq_one_of_zero_noise (Nᵢ := Nᵢ) (G := G) (hInt x le_rfl) hExt_x
      exact h1.1.trans h1.2.symm
    · have hNoise_eq : stageNoise Nᵢ G Nint Next x = Nᵢ := by
        rw [stageNoise_eq_closed]
        have hprod : ∏ j ∈ Finset.range x, G j = 1 :=
          Finset.prod_eq_one fun j hj ↦ (hPrev j (Finset.mem_range.mp hj)).1
        have hsum :
            ∑ m ∈ Finset.range x, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) x, G l = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hmx : m < x := Finset.mem_range.mp hm
          rw [hInt m hmx.le, (hPrev m hmx).2, zero_add, zero_mul]
        rw [hprod, hsum, mul_one, add_zero]
      rw [bangStageNoiseFactor_def, friisStageNoiseFactor_def, hInt x le_rfl, zero_add, hNoise_eq]

/-- Concrete witness refuting the overbroad `Section 3.1` claim that `F_x^{Bang} ≠ F_x^{Friis}`
for all higher stages (`x ≥ 1`, i.e., 1-indexed stage `≥ 2`) whenever external noise is nonzero:
with `Nᵢ = 1`, `G 0 = 1`, `G 1 = 2`, `Nint = 0`, `Next 0 = 0`, and `Next 1 = 1 > 0`, both noise
factors equal `3 / 2 ≠ 1` at the second stage (`x = 1`). -/
theorem sec3_1_equality_with_nonzero_external_noise_counterexample :
    let Nᵢ : ℝ := 1
    let G : ℕ → ℝ := fun x ↦ if x = 0 then 1 else 2
    let Nint : ℕ → ℝ := fun _ ↦ 0
    let Next : ℕ → ℝ := fun x ↦ if x = 0 then 0 else 1
    0 < Nᵢ ∧ (∀ j, 1 ≤ G j) ∧ (∀ j, Nint j = 0) ∧ (∀ j, 0 ≤ Next j) ∧ 0 < Next 1 ∧
      bangStageNoiseFactor Nᵢ G Nint Next 1 = friisStageNoiseFactor Nᵢ G Next 1 ∧
      bangStageNoiseFactor Nᵢ G Nint Next 1 = 3 / 2 ∧
      bangStageNoiseFactor Nᵢ G Nint Next 1 ≠ 1 := by
  dsimp only
  refine ⟨by norm_num, fun j ↦ by split_ifs <;> norm_num, fun _ ↦ rfl,
    fun j ↦ by split_ifs <;> norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [bangStageNoiseFactor_one_eq rfl rfl, friisStageNoiseFactor_def]
    norm_num
  · rw [bangStageNoiseFactor_one_eq rfl rfl]
    norm_num
  · rw [bangStageNoiseFactor_one_eq rfl rfl]
    norm_num

/-- Under constant stage gain `G_x = g` and constant external noise `Next_x = k₁`, the Friis
stage-wise noise factor is constant across all stages (`Fig. 2b`). -/
theorem friisStageNoiseFactor_const_eq (Nᵢ g k₁ : ℝ) (x : ℕ) :
    friisStageNoiseFactor Nᵢ (fun _ ↦ g) (fun _ ↦ k₁) x = 1 + k₁ / (Nᵢ * g) := by
  rw [friisStageNoiseFactor_def]

/-- Under constant stage gain `1 ≤ g`, `Nint = 0`, and constant positive external noise `0 < k₁`,
the corrected stage-wise noise factor strictly decreases at each step `x → x + 1` (`Fig. 2b`). -/
theorem bangStageNoiseFactor_succ_lt_of_const_ext {Nᵢ g k₁ : ℝ}
    (hN : 0 < Nᵢ) (hg : 1 ≤ g) (hk₁ : 0 < k₁) (x : ℕ) :
    bangStageNoiseFactor Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (fun _ ↦ k₁) (x + 1) <
      bangStageNoiseFactor Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (fun _ ↦ k₁) x := by
  have hg_pos : 0 < g := zero_lt_one.trans_le hg
  have hNoise_pos : 0 < stageNoise Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (fun _ ↦ k₁) x :=
    stageNoise_pos hN (fun _ _ ↦ hg_pos) (fun _ _ ↦ le_rfl) (fun _ _ ↦ hk₁.le)
  have hNoise_lt :
      stageNoise Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (fun _ ↦ k₁) x <
        stageNoise Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (fun _ ↦ k₁) (x + 1) := by
    rw [stageNoise_succ, add_zero]
    have hmul :
        stageNoise Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (fun _ ↦ k₁) x ≤
          g * stageNoise Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (fun _ ↦ k₁) x :=
      le_mul_of_one_le_left hNoise_pos.le hg
    linarith
  rw [bangStageNoiseFactor_def, bangStageNoiseFactor_def, zero_add]
  have hden_pos : 0 < stageNoise Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (fun _ ↦ k₁) x * g :=
    mul_pos hNoise_pos hg_pos
  have hden_lt :
      stageNoise Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (fun _ ↦ k₁) x * g <
        stageNoise Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (fun _ ↦ k₁) (x + 1) * g :=
    mul_lt_mul_of_pos_right hNoise_lt hg_pos
  linarith [div_lt_div_of_pos_left hk₁ hden_pos hden_lt]

/-- Strict anti-monotonicity of the corrected stage-wise noise factor under constant stage gain
`1 ≤ g`, `Nint = 0`, and constant positive external noise `0 < k₁` (`Fig. 2b`). -/
theorem bangStageNoiseFactor_strictAnti_of_const_ext {Nᵢ g k₁ : ℝ}
    (hN : 0 < Nᵢ) (hg : 1 ≤ g) (hk₁ : 0 < k₁) :
    StrictAnti (bangStageNoiseFactor Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (fun _ ↦ k₁)) :=
  strictAnti_nat_of_succ_lt (bangStageNoiseFactor_succ_lt_of_const_ext hN hg hk₁)

/-- For every higher stage `1 ≤ x` under constant gain `1 ≤ g`, `Nint = 0`, and constant positive
external noise `0 < k₁`, the corrected stage-wise noise factor is strictly smaller than Friis'
constant stage-wise noise factor (`Fig. 2b`). -/
theorem bangStageNoiseFactor_const_lt_friis {Nᵢ g k₁ : ℝ}
    (hN : 0 < Nᵢ) (hg : 1 ≤ g) (hk₁ : 0 < k₁) {x : ℕ} (hx : 1 ≤ x) :
    bangStageNoiseFactor Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (fun _ ↦ k₁) x <
      friisStageNoiseFactor Nᵢ (fun _ ↦ g) (fun _ ↦ k₁) x := by
  calc
    bangStageNoiseFactor Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (fun _ ↦ k₁) x
      < bangStageNoiseFactor Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (fun _ ↦ k₁) 0 :=
        bangStageNoiseFactor_strictAnti_of_const_ext hN hg hk₁ hx
    _ = friisStageNoiseFactor Nᵢ (fun _ ↦ g) (fun _ ↦ k₁) 0 :=
        bangStageNoiseFactor_zero_eq_friis rfl
    _ = friisStageNoiseFactor Nᵢ (fun _ ↦ g) (fun _ ↦ k₁) x := by
        rw [friisStageNoiseFactor_const_eq, friisStageNoiseFactor_const_eq]

/-- Total noise factor equivalence (`Section 3.1`, `Fig. 2c`): when internal stage noises vanish
(`Nint x = 0` for all `x < n`), the corrected total noise factor equals Friis' total noise factor
for every `n`-stage cascade. -/
theorem bangTotalNoiseFactor_eq_friisTotalNoiseFactor_of_internal_zero
    {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} (n : ℕ)
    (hN : 0 < Nᵢ) (hG : ∀ x < n, 0 < G x) (hInt : ∀ x < n, Nint x = 0)
    (hExt : ∀ x < n, 0 ≤ Next x) :
    bangTotalNoiseFactor Nᵢ G Nint Next n = friisTotalNoiseFactor Nᵢ G Next n := by
  rw [bangTotalNoiseFactor_eq_closed n hN hG (fun x hx ↦ (hInt x hx).ge) hExt,
    friisTotalNoiseFactor_eq_closed n hN.ne' (fun x hx ↦ (hG x hx).ne'),
    bangTotalNoiseFactorClosed_def, friisTotalNoiseFactorClosed_def]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [hInt x (Finset.mem_range.mp hx), zero_add]

/-- Under constant positive stage gain `0 < g`, `Nint = 0`, and constant positive external noise
`0 < k₁`, adding a stage strictly increases the corrected (and hence Friis) total noise factor
(`Fig. 2c`). -/
theorem bangTotalNoiseFactor_lt_succ_of_const_ext {Nᵢ g k₁ : ℝ}
    (hN : 0 < Nᵢ) (hg : 0 < g) (hk₁ : 0 < k₁) (n : ℕ) :
    bangTotalNoiseFactor Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (fun _ ↦ k₁) n <
      bangTotalNoiseFactor Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (fun _ ↦ k₁) (n + 1) := by
  rw [bangTotalNoiseFactor_succ]
  have hpos : 0 < bangTotalNoiseFactor Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (fun _ ↦ k₁) n := by
    rw [bangTotalNoiseFactor_def]
    exact Finset.prod_pos fun _ _ ↦
      bangStageNoiseFactor_pos hN (fun _ _ ↦ hg) (fun _ _ ↦ le_rfl) (fun _ _ ↦ hk₁.le)
  have hgt1 : 1 < bangStageNoiseFactor Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (fun _ ↦ k₁) n :=
    one_lt_bangStageNoiseFactor hN (fun _ _ ↦ hg) (fun _ _ ↦ le_rfl) (fun _ _ ↦ hk₁.le)
      (by linarith)
  exact lt_mul_of_one_lt_right hpos hgt1

/-- Strict monotonicity of the total noise factor in the stage count `n` under constant positive
stage gain `0 < g`, `Nint = 0`, and constant positive external noise `0 < k₁` (`Fig. 2c`). -/
theorem bangTotalNoiseFactor_strictMono_of_const_ext {Nᵢ g k₁ : ℝ}
    (hN : 0 < Nᵢ) (hg : 0 < g) (hk₁ : 0 < k₁) :
    StrictMono (bangTotalNoiseFactor Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (fun _ ↦ k₁)) :=
  strictMono_nat_of_lt_succ (bangTotalNoiseFactor_lt_succ_of_const_ext hN hg hk₁)

/-! ### Section 3.2, Table 1, & Fig. 3: Comparison neglecting externally added stage noises -/

/-- Relative internal noise excess `δ_{int(x)} = N_{int(x)} / (N_{i(x)} G_x)` at stage `x`
(`Table 1`). -/
noncomputable def internalNoiseRatio (Nᵢ : ℝ) (G Nint Next : ℕ → ℝ) (x : ℕ) : ℝ :=
  Nint x / (stageNoise Nᵢ G Nint Next x * G x)

theorem internalNoiseRatio_def (Nᵢ : ℝ) (G Nint Next : ℕ → ℝ) (x : ℕ) :
    internalNoiseRatio Nᵢ G Nint Next x = Nint x / (stageNoise Nᵢ G Nint Next x * G x) := by
  simp [internalNoiseRatio]

/-- Nonnegativity of `internalNoiseRatio` under positive input noise, positive stage gains, and
nonnegative internal and external stage noises. -/
theorem internalNoiseRatio_nonneg {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {x : ℕ}
    (hN : 0 < Nᵢ) (hG : ∀ j ≤ x, 0 < G j) (hInt : ∀ j ≤ x, 0 ≤ Nint j)
    (hExt : ∀ j < x, 0 ≤ Next j) :
    0 ≤ internalNoiseRatio Nᵢ G Nint Next x := by
  rw [internalNoiseRatio_def]
  have hNoise : 0 < stageNoise Nᵢ G Nint Next x :=
    stageNoise_pos hN (fun j hj ↦ hG j hj.le) (fun j hj ↦ hInt j hj.le) hExt
  exact div_nonneg (hInt x le_rfl) (mul_pos hNoise (hG x le_rfl)).le

/-- Table 1 identity (`Result 2`): when external noise at stage `x` vanishes (`Next x = 0`),
`F_x^{Bang} = 1 + δ_{int(x)}`. -/
theorem bangStageNoiseFactor_eq_one_add_internalNoiseRatio {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {x : ℕ}
    (hExt : Next x = 0) :
    bangStageNoiseFactor Nᵢ G Nint Next x = 1 + internalNoiseRatio Nᵢ G Nint Next x := by
  rw [bangStageNoiseFactor_def, internalNoiseRatio_def, hExt, add_zero]

/-- When external noise vanishes at stage `x`, Friis' stage-wise noise factor equals `1`
(`Section 3.2`, `Fig. 3a`). -/
theorem friisStageNoiseFactor_eq_one_of_ext_zero (Nᵢ : ℝ) (G Next : ℕ → ℝ) (x : ℕ)
    (hExt : Next x = 0) :
    friisStageNoiseFactor Nᵢ G Next x = 1 := by
  rw [friisStageNoiseFactor_def, hExt, zero_div, add_zero]

/-- When external noises vanish at all stages `x < n`, Friis' total noise factor equals `1`
(`Section 3.2`, `Fig. 3b`). -/
theorem friisTotalNoiseFactor_eq_one_of_ext_zero (Nᵢ : ℝ) (G Next : ℕ → ℝ) (n : ℕ)
    (hExt : ∀ x < n, Next x = 0) :
    friisTotalNoiseFactor Nᵢ G Next n = 1 := by
  rw [friisTotalNoiseFactor_eq_one_add_sum]
  have hsum :
      ∑ x ∈ Finset.range n, (friisStageNoiseFactor Nᵢ G Next x - 1) / ∏ y ∈ Finset.range x, G y =
        0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [friisStageNoiseFactor_eq_one_of_ext_zero Nᵢ G Next x (hExt x (Finset.mem_range.mp hx)),
      sub_self, zero_div]
  rw [hsum, add_zero]

/-- When external noises vanish and stage `x` has strictly positive internal noise (`0 < Nint x`),
`1 = F_x^{Friis} < F_x^{Bang}` (`Section 3.2`). -/
theorem friisStageNoiseFactor_lt_bang_of_ext_zero {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {x : ℕ}
    (hN : 0 < Nᵢ) (hG : ∀ j ≤ x, 0 < G j) (hInt : ∀ j < x, 0 ≤ Nint j)
    (hInt_x : 0 < Nint x) (hExt : ∀ j ≤ x, Next j = 0) :
    friisStageNoiseFactor Nᵢ G Next x < bangStageNoiseFactor Nᵢ G Nint Next x := by
  rw [friisStageNoiseFactor_eq_one_of_ext_zero Nᵢ G Next x (hExt x le_rfl)]
  have hpos : 0 < Nint x + Next x := by rw [hExt x le_rfl, add_zero]; exact hInt_x
  exact one_lt_bangStageNoiseFactor hN hG hInt (fun j hj ↦ (hExt j hj.le).ge) hpos

/-- When external noises vanish and some stage `x₀ < n` has strictly positive internal noise
(`0 < Nint x₀`), `1 = F_{T_n}^{Friis} < F_{T_n}^{Bang}` (`Section 3.2`). -/
theorem friisTotalNoiseFactor_lt_bang_of_ext_zero {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {n x₀ : ℕ}
    (hN : 0 < Nᵢ) (hG : ∀ x < n, 0 < G x) (hInt : ∀ x < n, 0 ≤ Nint x)
    (hExt : ∀ x < n, Next x = 0) (hx₀ : x₀ < n) (hInt₀ : 0 < Nint x₀) :
    friisTotalNoiseFactor Nᵢ G Next n < bangTotalNoiseFactor Nᵢ G Nint Next n := by
  rw [friisTotalNoiseFactor_eq_one_of_ext_zero Nᵢ G Next n hExt,
    bangTotalNoiseFactor_eq_closed n hN hG hInt (fun x hx ↦ (hExt x hx).ge),
    bangTotalNoiseFactorClosed_def]
  refine lt_add_of_pos_right 1 ?_
  refine Finset.sum_pos' (fun x hx ↦ ?_) ⟨x₀, Finset.mem_range.mpr hx₀, ?_⟩
  · have hxn : x < n := Finset.mem_range.mp hx
    have hprod_pos : 0 < ∏ y ∈ Finset.range (x + 1), G y :=
      Finset.prod_pos fun y hy ↦ hG y ((Finset.mem_range.mp hy).trans_le (Nat.succ_le_of_lt hxn))
    exact div_nonneg (add_nonneg (hInt x hxn) (hExt x hxn).ge) (mul_pos hN hprod_pos).le
  · have hprod_pos : 0 < ∏ y ∈ Finset.range (x₀ + 1), G y :=
      Finset.prod_pos fun y hy ↦ hG y ((Finset.mem_range.mp hy).trans_le (Nat.succ_le_of_lt hx₀))
    have hnum_pos : 0 < Nint x₀ + Next x₀ := by rw [hExt x₀ hx₀, add_zero]; exact hInt₀
    exact div_pos hnum_pos (mul_pos hN hprod_pos)

/-- Adding a stage with strictly positive internal noise `0 < Nint n` strictly increases the
corrected total noise factor (`Section 3.2`). -/
theorem bangTotalNoiseFactor_lt_succ_of_int_pos {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {n : ℕ}
    (hN : 0 < Nᵢ) (hG : ∀ j ≤ n, 0 < G j) (hInt : ∀ j < n, 0 ≤ Nint j)
    (hInt_n : 0 < Nint n) (hExt : ∀ j ≤ n, 0 ≤ Next j) :
    bangTotalNoiseFactor Nᵢ G Nint Next n < bangTotalNoiseFactor Nᵢ G Nint Next (n + 1) := by
  rw [bangTotalNoiseFactor_succ]
  have hpos : 0 < bangTotalNoiseFactor Nᵢ G Nint Next n := by
    rw [bangTotalNoiseFactor_def]
    refine Finset.prod_pos fun x hx ↦ ?_
    have hxn : x < n := Finset.mem_range.mp hx
    exact bangStageNoiseFactor_pos hN (fun j hj ↦ hG j (hj.trans hxn.le))
      (fun j hj ↦ hInt j (hj.trans_lt hxn)) (fun j hj ↦ hExt j (hj.trans hxn.le))
  have hgt1 : 1 < bangStageNoiseFactor Nᵢ G Nint Next n :=
    one_lt_bangStageNoiseFactor hN hG hInt (fun j hj ↦ hExt j hj.le)
      (add_pos_of_pos_of_nonneg hInt_n (hExt n le_rfl))
  exact lt_mul_of_one_lt_right hpos hgt1

private noncomputable def constRatioState (Nᵢ g k₂ : ℝ) : ℕ → ℝ × ℝ :=
  Nat.rec (Nᵢ, k₂ * Nᵢ) fun _ p ↦ (g * p.1 + p.2, k₂ * (g * p.1 + p.2))

private lemma constRatioState_zero (Nᵢ g k₂ : ℝ) :
    constRatioState Nᵢ g k₂ 0 = (Nᵢ, k₂ * Nᵢ) := rfl

private lemma constRatioState_succ (Nᵢ g k₂ : ℝ) (x : ℕ) :
    constRatioState Nᵢ g k₂ (x + 1) =
      (g * (constRatioState Nᵢ g k₂ x).1 + (constRatioState Nᵢ g k₂ x).2,
        k₂ * (g * (constRatioState Nᵢ g k₂ x).1 + (constRatioState Nᵢ g k₂ x).2)) := rfl

/-- Canonical internal stage noise sequence satisfying `N_{int(x)} = k₂ * N_{i(x)}` at every stage
`x` under constant power gain `g` and zero external noise (`Section 3.2`, `Fig. 3`). -/
noncomputable def constRatioInternalNoise (Nᵢ g k₂ : ℝ) (x : ℕ) : ℝ :=
  (constRatioState Nᵢ g k₂ x).2

@[simp]
theorem constRatioInternalNoise_zero (Nᵢ g k₂ : ℝ) :
    constRatioInternalNoise Nᵢ g k₂ 0 = k₂ * Nᵢ := by
  simp [constRatioInternalNoise, constRatioState_zero]

private lemma constRatioState_fst_eq_stageNoise (Nᵢ g k₂ : ℝ) (x : ℕ) :
    (constRatioState Nᵢ g k₂ x).1 =
      stageNoise Nᵢ (fun _ ↦ g) (constRatioInternalNoise Nᵢ g k₂) (fun _ ↦ 0) x := by
  induction x with
  | zero => rw [constRatioState_zero, stageNoise_zero]
  | succ x ih =>
    rw [constRatioState_succ, stageNoise_succ, add_zero, ih, constRatioInternalNoise]

private lemma constRatioState_snd_eq (Nᵢ g k₂ : ℝ) (x : ℕ) :
    (constRatioState Nᵢ g k₂ x).2 = k₂ * (constRatioState Nᵢ g k₂ x).1 := by
  cases x with
  | zero => rw [constRatioState_zero]
  | succ x => rw [constRatioState_succ]

/-- Defining fixed-point relation: `constRatioInternalNoise Nᵢ g k₂ x` equals `k₂` times the
noise power entering stage `x`. -/
theorem constRatioInternalNoise_eq (Nᵢ g k₂ : ℝ) (x : ℕ) :
    constRatioInternalNoise Nᵢ g k₂ x =
      k₂ * stageNoise Nᵢ (fun _ ↦ g) (constRatioInternalNoise Nᵢ g k₂) (fun _ ↦ 0) x := by
  rw [constRatioInternalNoise, constRatioState_snd_eq, constRatioState_fst_eq_stageNoise]

/-- One-step geometric recurrence `N_{int(x+1)} = (g + k₂) * N_{int(x)}`. -/
theorem constRatioInternalNoise_succ (Nᵢ g k₂ : ℝ) (x : ℕ) :
    constRatioInternalNoise Nᵢ g k₂ (x + 1) = (g + k₂) * constRatioInternalNoise Nᵢ g k₂ x := by
  rw [constRatioInternalNoise_eq, stageNoise_succ, add_zero]
  have hprev := constRatioInternalNoise_eq Nᵢ g k₂ x
  calc
    k₂ * (g * stageNoise Nᵢ (fun _ ↦ g) (constRatioInternalNoise Nᵢ g k₂) (fun _ ↦ 0) x +
        constRatioInternalNoise Nᵢ g k₂ x)
      = g * (k₂ * stageNoise Nᵢ (fun _ ↦ g) (constRatioInternalNoise Nᵢ g k₂) (fun _ ↦ 0) x) +
          k₂ * constRatioInternalNoise Nᵢ g k₂ x := by ring
    _ = g * constRatioInternalNoise Nᵢ g k₂ x + k₂ * constRatioInternalNoise Nᵢ g k₂ x := by
        rw [← hprev]
    _ = (g + k₂) * constRatioInternalNoise Nᵢ g k₂ x := by ring

/-- Positivity of `constRatioInternalNoise` when `0 < Nᵢ`, `0 < g`, and `0 < k₂`. -/
theorem constRatioInternalNoise_pos {Nᵢ g k₂ : ℝ}
    (hN : 0 < Nᵢ) (hg : 0 < g) (hk₂ : 0 < k₂) (x : ℕ) :
    0 < constRatioInternalNoise Nᵢ g k₂ x := by
  induction x with
  | zero => rw [constRatioInternalNoise_zero]; exact mul_pos hk₂ hN
  | succ x ih => rw [constRatioInternalNoise_succ]; exact mul_pos (add_pos hg hk₂) ih

/-- Nonnegativity of `constRatioInternalNoise` when `0 ≤ Nᵢ`, `0 ≤ g`, and `0 ≤ k₂`. -/
theorem constRatioInternalNoise_nonneg {Nᵢ g k₂ : ℝ}
    (hN : 0 ≤ Nᵢ) (hg : 0 ≤ g) (hk₂ : 0 ≤ k₂) (x : ℕ) :
    0 ≤ constRatioInternalNoise Nᵢ g k₂ x := by
  induction x with
  | zero => rw [constRatioInternalNoise_zero]; exact mul_nonneg hk₂ hN
  | succ x ih => rw [constRatioInternalNoise_succ]; exact mul_nonneg (add_nonneg hg hk₂) ih

private lemma stageNoise_pos_and_int_nonneg_of_const_ratio {Nᵢ g k₂ : ℝ} {Nint : ℕ → ℝ}
    (hN : 0 < Nᵢ) (hg : 0 < g) (hk₂ : 0 ≤ k₂)
    (hRatio : ∀ x, Nint x = k₂ * stageNoise Nᵢ (fun _ ↦ g) Nint (fun _ ↦ 0) x) (x : ℕ) :
    0 < stageNoise Nᵢ (fun _ ↦ g) Nint (fun _ ↦ 0) x ∧ 0 ≤ Nint x := by
  induction x with
  | zero =>
    rw [stageNoise_zero, hRatio 0, stageNoise_zero]
    exact ⟨hN, mul_nonneg hk₂ hN.le⟩
  | succ x ih =>
    have hNoise_succ : 0 < stageNoise Nᵢ (fun _ ↦ g) Nint (fun _ ↦ 0) (x + 1) := by
      rw [stageNoise_succ, add_zero]
      exact add_pos_of_pos_of_nonneg (mul_pos hg ih.1) ih.2
    rw [hRatio (x + 1)]
    exact ⟨hNoise_succ, mul_nonneg hk₂ hNoise_succ.le⟩

/-- Constant stage-wise noise factor (`Section 3.2`, `Fig. 3a`): for any internal noise sequence
satisfying `N_{int(x)} = k₂ * N_{i(x)}` under constant gain `0 < g` and `Next = 0`, every stage
has constant corrected noise factor `1 + k₂ / g`. -/
theorem bangStageNoiseFactor_eq_of_const_ratio {Nᵢ g k₂ : ℝ} {Nint : ℕ → ℝ}
    (hN : 0 < Nᵢ) (hg : 0 < g) (hk₂ : 0 ≤ k₂)
    (hRatio : ∀ x, Nint x = k₂ * stageNoise Nᵢ (fun _ ↦ g) Nint (fun _ ↦ 0) x) (x : ℕ) :
    bangStageNoiseFactor Nᵢ (fun _ ↦ g) Nint (fun _ ↦ 0) x = 1 + k₂ / g := by
  have hNoise_pos : 0 < stageNoise Nᵢ (fun _ ↦ g) Nint (fun _ ↦ 0) x :=
    (stageNoise_pos_and_int_nonneg_of_const_ratio hN hg hk₂ hRatio x).1
  have hNoise_ne : stageNoise Nᵢ (fun _ ↦ g) Nint (fun _ ↦ 0) x ≠ 0 := hNoise_pos.ne'
  have hg_ne : g ≠ 0 := hg.ne'
  rw [bangStageNoiseFactor_def, hRatio x, add_zero]
  field_simp

/-- When `0 < k₂` and `0 < g`, every stage-wise noise factor in the constant-ratio regime strictly
exceeds `1` (`Fig. 3a`). -/
theorem one_lt_bangStageNoiseFactor_of_const_ratio {Nᵢ g k₂ : ℝ} {Nint : ℕ → ℝ}
    (hN : 0 < Nᵢ) (hg : 0 < g) (hk₂ : 0 < k₂)
    (hRatio : ∀ x, Nint x = k₂ * stageNoise Nᵢ (fun _ ↦ g) Nint (fun _ ↦ 0) x) (x : ℕ) :
    1 < bangStageNoiseFactor Nᵢ (fun _ ↦ g) Nint (fun _ ↦ 0) x := by
  rw [bangStageNoiseFactor_eq_of_const_ratio hN hg hk₂.le hRatio x]
  exact lt_add_of_pos_right 1 (div_pos hk₂ hg)

/-- Geometric growth of the corrected total noise factor (`Section 3.2`, `Fig. 3b`): in the
constant-ratio regime `N_{int(x)} = k₂ * N_{i(x)}` with `Next = 0`,
`F_{T_n}^{Bang} = (1 + k₂ / g) ^ n`. -/
theorem bangTotalNoiseFactor_eq_of_const_ratio {Nᵢ g k₂ : ℝ} {Nint : ℕ → ℝ}
    (hN : 0 < Nᵢ) (hg : 0 < g) (hk₂ : 0 ≤ k₂)
    (hRatio : ∀ x, Nint x = k₂ * stageNoise Nᵢ (fun _ ↦ g) Nint (fun _ ↦ 0) x) (n : ℕ) :
    bangTotalNoiseFactor Nᵢ (fun _ ↦ g) Nint (fun _ ↦ 0) n = (1 + k₂ / g) ^ n := by
  rw [bangTotalNoiseFactor_def]
  rw [Finset.prod_congr rfl fun x _ ↦ bangStageNoiseFactor_eq_of_const_ratio hN hg hk₂ hRatio x]
  simp

/-- In the constant-ratio regime with `0 < k₂` and `Next = 0`, the gap
`F_{T_n}^{Bang} - F_{T_n}^{Friis}` strictly increases at each stage `n → n + 1` (`Fig. 3b`). -/
theorem bangTotalNoiseFactor_sub_friis_lt_succ_of_const_ratio {Nᵢ g k₂ : ℝ} {Nint : ℕ → ℝ}
    (hN : 0 < Nᵢ) (hg : 0 < g) (hk₂ : 0 < k₂)
    (hRatio : ∀ x, Nint x = k₂ * stageNoise Nᵢ (fun _ ↦ g) Nint (fun _ ↦ 0) x) (n : ℕ) :
    bangTotalNoiseFactor Nᵢ (fun _ ↦ g) Nint (fun _ ↦ 0) n -
        friisTotalNoiseFactor Nᵢ (fun _ ↦ g) (fun _ ↦ 0) n <
      bangTotalNoiseFactor Nᵢ (fun _ ↦ g) Nint (fun _ ↦ 0) (n + 1) -
        friisTotalNoiseFactor Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (n + 1) := by
  rw [bangTotalNoiseFactor_eq_of_const_ratio hN hg hk₂.le hRatio n,
    bangTotalNoiseFactor_eq_of_const_ratio hN hg hk₂.le hRatio (n + 1),
    friisTotalNoiseFactor_eq_one_of_ext_zero Nᵢ (fun _ ↦ g) (fun _ ↦ 0) n (fun _ _ ↦ rfl),
    friisTotalNoiseFactor_eq_one_of_ext_zero Nᵢ (fun _ ↦ g) (fun _ ↦ 0) (n + 1) (fun _ _ ↦ rfl)]
  have hbase : 1 < 1 + k₂ / g := lt_add_of_pos_right 1 (div_pos hk₂ hg)
  have hpow : (1 + k₂ / g) ^ n < (1 + k₂ / g) ^ (n + 1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans hbase) n) hbase
  linarith

/-- Strict monotonicity of the total noise factor discrepancy `F_{T_n}^{Bang} - F_{T_n}^{Friis}`
in the stage count `n` under a constant internal-to-input noise ratio `0 < k₂` (`Fig. 3b`). -/
theorem bangTotalNoiseFactor_sub_friis_strictMono_of_const_ratio {Nᵢ g k₂ : ℝ} {Nint : ℕ → ℝ}
    (hN : 0 < Nᵢ) (hg : 0 < g) (hk₂ : 0 < k₂)
    (hRatio : ∀ x, Nint x = k₂ * stageNoise Nᵢ (fun _ ↦ g) Nint (fun _ ↦ 0) x) :
    StrictMono (fun n ↦
      bangTotalNoiseFactor Nᵢ (fun _ ↦ g) Nint (fun _ ↦ 0) n -
        friisTotalNoiseFactor Nᵢ (fun _ ↦ g) (fun _ ↦ 0) n) :=
  strictMono_nat_of_lt_succ
    (bangTotalNoiseFactor_sub_friis_lt_succ_of_const_ratio hN hg hk₂ hRatio)

/-- Instantiation of `bangStageNoiseFactor_eq_of_const_ratio` on `constRatioInternalNoise`
(`Fig. 3a`). -/
theorem bangStageNoiseFactor_constRatioInternalNoise {Nᵢ g k₂ : ℝ}
    (hN : 0 < Nᵢ) (hg : 0 < g) (hk₂ : 0 ≤ k₂) (x : ℕ) :
    bangStageNoiseFactor Nᵢ (fun _ ↦ g) (constRatioInternalNoise Nᵢ g k₂) (fun _ ↦ 0) x =
      1 + k₂ / g :=
  bangStageNoiseFactor_eq_of_const_ratio hN hg hk₂ (constRatioInternalNoise_eq Nᵢ g k₂) x

/-- Instantiation of `one_lt_bangStageNoiseFactor_of_const_ratio` on `constRatioInternalNoise`
(`Fig. 3a`). -/
theorem one_lt_bangStageNoiseFactor_constRatioInternalNoise {Nᵢ g k₂ : ℝ}
    (hN : 0 < Nᵢ) (hg : 0 < g) (hk₂ : 0 < k₂) (x : ℕ) :
    1 < bangStageNoiseFactor Nᵢ (fun _ ↦ g) (constRatioInternalNoise Nᵢ g k₂) (fun _ ↦ 0) x :=
  one_lt_bangStageNoiseFactor_of_const_ratio hN hg hk₂ (constRatioInternalNoise_eq Nᵢ g k₂) x

/-- Instantiation of `bangTotalNoiseFactor_eq_of_const_ratio` on `constRatioInternalNoise`
(`Fig. 3b`). -/
theorem bangTotalNoiseFactor_constRatioInternalNoise {Nᵢ g k₂ : ℝ}
    (hN : 0 < Nᵢ) (hg : 0 < g) (hk₂ : 0 ≤ k₂) (n : ℕ) :
    bangTotalNoiseFactor Nᵢ (fun _ ↦ g) (constRatioInternalNoise Nᵢ g k₂) (fun _ ↦ 0) n =
      (1 + k₂ / g) ^ n :=
  bangTotalNoiseFactor_eq_of_const_ratio hN hg hk₂ (constRatioInternalNoise_eq Nᵢ g k₂) n

/-- Instantiation of `bangTotalNoiseFactor_sub_friis_strictMono_of_const_ratio` on
`constRatioInternalNoise` (`Fig. 3b`). -/
theorem bangTotalNoiseFactor_sub_friis_strictMono_constRatioInternalNoise {Nᵢ g k₂ : ℝ}
    (hN : 0 < Nᵢ) (hg : 0 < g) (hk₂ : 0 < k₂) :
    StrictMono (fun n ↦
      bangTotalNoiseFactor Nᵢ (fun _ ↦ g) (constRatioInternalNoise Nᵢ g k₂) (fun _ ↦ 0) n -
        friisTotalNoiseFactor Nᵢ (fun _ ↦ g) (fun _ ↦ 0) n) :=
  bangTotalNoiseFactor_sub_friis_strictMono_of_const_ratio hN hg hk₂
    (constRatioInternalNoise_eq Nᵢ g k₂)

/-! ### Section 3.3 & Table 1: Structural correlation with staircase APD excess noise factors -/

section StaircaseCorrelation

open MeasureTheory ProbabilityTheory
open scoped unitInterval

private noncomputable def staircaseNoiseState (Nᵢ : ℝ) (p : ℕ → unitInterval) : ℕ → ℝ × ℝ :=
  Nat.rec (Nᵢ, (p 0 : ℝ) * (1 - (p 0 : ℝ)) * Nᵢ) fun x st ↦
    let Nnext := (1 + (p x : ℝ)) ^ 2 * st.1 + st.2
    (Nnext, (p (x + 1) : ℝ) * (1 - (p (x + 1) : ℝ)) * Nnext)

private lemma staircaseNoiseState_zero (Nᵢ : ℝ) (p : ℕ → unitInterval) :
    staircaseNoiseState Nᵢ p 0 = (Nᵢ, (p 0 : ℝ) * (1 - (p 0 : ℝ)) * Nᵢ) := rfl

private lemma staircaseNoiseState_succ (Nᵢ : ℝ) (p : ℕ → unitInterval) (x : ℕ) :
    staircaseNoiseState Nᵢ p (x + 1) =
      ((1 + (p x : ℝ)) ^ 2 * (staircaseNoiseState Nᵢ p x).1 + (staircaseNoiseState Nᵢ p x).2,
        (p (x + 1) : ℝ) * (1 - (p (x + 1) : ℝ)) *
          ((1 + (p x : ℝ)) ^ 2 * (staircaseNoiseState Nᵢ p x).1 +
            (staircaseNoiseState Nᵢ p x).2)) := rfl

/-- Stage-wise internal noise sequence `N_{int(x)} = p_x (1 - p_x) N_{i(x)}` corresponding to a
staircase APD with stepwise ionization probabilities `p : ℕ → unitInterval`, mean-square power
gains `G_x = ⟨M_x⟩^2 = (1 + p_x)^2`, and zero external noise (`Section 3.3`, `Table 1`). -/
noncomputable def staircaseInternalNoise (Nᵢ : ℝ) (p : ℕ → unitInterval) (x : ℕ) : ℝ :=
  (staircaseNoiseState Nᵢ p x).2

@[simp]
theorem staircaseInternalNoise_zero (Nᵢ : ℝ) (p : ℕ → unitInterval) :
    staircaseInternalNoise Nᵢ p 0 = (p 0 : ℝ) * (1 - (p 0 : ℝ)) * Nᵢ := by
  simp [staircaseInternalNoise, staircaseNoiseState_zero]

private lemma staircaseNoiseState_fst_eq_stageNoise (Nᵢ : ℝ) (p : ℕ → unitInterval) (x : ℕ) :
    (staircaseNoiseState Nᵢ p x).1 =
      stageNoise Nᵢ (fun y ↦ (1 + (p y : ℝ)) ^ 2) (staircaseInternalNoise Nᵢ p) (fun _ ↦ 0) x := by
  induction x with
  | zero => rw [staircaseNoiseState_zero, stageNoise_zero]
  | succ x ih =>
    rw [staircaseNoiseState_succ, stageNoise_succ, add_zero, ih, staircaseInternalNoise]

private lemma staircaseNoiseState_snd_eq (Nᵢ : ℝ) (p : ℕ → unitInterval) (x : ℕ) :
    (staircaseNoiseState Nᵢ p x).2 =
      (p x : ℝ) * (1 - (p x : ℝ)) * (staircaseNoiseState Nᵢ p x).1 := by
  cases x with
  | zero => rw [staircaseNoiseState_zero]
  | succ x => rw [staircaseNoiseState_succ]

/-- Defining relation `N_{int(x)} = var(M_x) * N_{i(x)} = p_x (1 - p_x) * N_{i(x)}` of
`staircaseInternalNoise` (`Table 1`, `Result 2`). -/
theorem staircaseInternalNoise_eq (Nᵢ : ℝ) (p : ℕ → unitInterval) (x : ℕ) :
    staircaseInternalNoise Nᵢ p x =
      (p x : ℝ) * (1 - (p x : ℝ)) *
        stageNoise Nᵢ (fun y ↦ (1 + (p y : ℝ)) ^ 2) (staircaseInternalNoise Nᵢ p)
          (fun _ ↦ 0) x := by
  rw [staircaseInternalNoise, staircaseNoiseState_snd_eq, staircaseNoiseState_fst_eq_stageNoise]

/-- Nonnegativity of `staircaseInternalNoise` when `0 ≤ Nᵢ`. -/
theorem staircaseInternalNoise_nonneg {Nᵢ : ℝ} (hN : 0 ≤ Nᵢ) (p : ℕ → unitInterval) (x : ℕ) :
    0 ≤ staircaseInternalNoise Nᵢ p x := by
  have haux : ∀ k,
      0 ≤ stageNoise Nᵢ (fun y ↦ (1 + (p y : ℝ)) ^ 2) (staircaseInternalNoise Nᵢ p)
            (fun _ ↦ 0) k ∧
        0 ≤ staircaseInternalNoise Nᵢ p k := by
    intro k
    induction k with
    | zero =>
      rw [stageNoise_zero, staircaseInternalNoise_zero]
      exact ⟨hN, mul_nonneg (mul_nonneg (p 0).2.1 (sub_nonneg.mpr (p 0).2.2)) hN⟩
    | succ k ih =>
      have hNsucc :
          0 ≤ stageNoise Nᵢ (fun y ↦ (1 + (p y : ℝ)) ^ 2) (staircaseInternalNoise Nᵢ p)
                (fun _ ↦ 0) (k + 1) := by
        rw [stageNoise_succ, add_zero]
        exact add_nonneg (mul_nonneg (sq_nonneg _) ih.1) ih.2
      refine ⟨hNsucc, ?_⟩
      rw [staircaseInternalNoise_eq]
      exact mul_nonneg (mul_nonneg (p (k + 1)).2.1 (sub_nonneg.mpr (p (k + 1)).2.2)) hNsucc
  exact (haux x).2

/-- Identification of the cascade relative internal noise excess `δ_{int(x)}` with the staircase
APD normalized gain variance `var(M_x) / ⟨M_x⟩^2 = p_x (1 - p_x) / (1 + p_x)^2` (`Table 1`,
`Result 2`). -/
theorem internalNoiseRatio_staircaseInternalNoise {Nᵢ : ℝ} (hN : 0 < Nᵢ)
    (p : ℕ → unitInterval) (x : ℕ) :
    internalNoiseRatio Nᵢ (fun y ↦ (1 + (p y : ℝ)) ^ 2) (staircaseInternalNoise Nᵢ p)
        (fun _ ↦ 0) x =
      (p x : ℝ) * (1 - (p x : ℝ)) / (1 + (p x : ℝ)) ^ 2 := by
  have hGpos : ∀ j < x, 0 < (1 + (p j : ℝ)) ^ 2 := fun j _ ↦ by
    have hp : 0 < 1 + (p j : ℝ) := by linarith [(p j).2.1]
    exact sq_pos_of_pos hp
  have hNoise_pos :
      0 < stageNoise Nᵢ (fun y ↦ (1 + (p y : ℝ)) ^ 2) (staircaseInternalNoise Nᵢ p)
            (fun _ ↦ 0) x :=
    stageNoise_pos hN hGpos (fun j _ ↦ staircaseInternalNoise_nonneg hN.le p j)
      (fun _ _ ↦ le_rfl)
  have hGx_pos : 0 < (1 + (p x : ℝ)) ^ 2 := by
    have hp : 0 < 1 + (p x : ℝ) := by linarith [(p x).2.1]
    exact sq_pos_of_pos hp
  have hNoise_ne := hNoise_pos.ne'
  have hGx_ne := hGx_pos.ne'
  rw [internalNoiseRatio_def, staircaseInternalNoise_eq]
  field_simp

/-- Table 1 `Result 2` correlation: under `Next = 0`, `G_x = (1 + p_x)^2`, and
`N_{int} = staircaseInternalNoise Nᵢ p`, the corrected stage-wise cascade noise factor `F_x^{Bang}`
coincides with the stepwise staircase APD excess noise factor `F_x^{S-APD}`. -/
theorem bangStageNoiseFactor_eq_staircaseStepExcessNoiseFactor {Nᵢ : ℝ} (hN : 0 < Nᵢ)
    (p : ℕ → unitInterval) (x : ℕ) :
    bangStageNoiseFactor Nᵢ (fun y ↦ (1 + (p y : ℝ)) ^ 2) (staircaseInternalNoise Nᵢ p)
        (fun _ ↦ 0) x =
      staircaseStepExcessNoiseFactor (p x) := by
  rw [bangStageNoiseFactor_eq_one_add_internalNoiseRatio rfl,
    internalNoiseRatio_staircaseInternalNoise hN p x,
    staircaseStepExcessNoiseFactor_eq_one_add_prob]

/-- Table 1 `Result 1` correlation: for any `n`-step staircase APD with independent stepwise gains
`M : Fin n → Ω → ℝ` distributed as `staircaseStepMeasure (p x)`, the corrected total noise factor
`F_{T_n}^{Bang} = ∏_{x < n} F_x^{Bang}` of the corresponding `n`-stage cascade network (`Next = 0`)
equals the statistical total excess noise factor `F_{T_n}^{S-APD} = ⟨M^2⟩ / ⟨M⟩^2`. -/
theorem bangTotalNoiseFactor_eq_staircaseTotalExcessNoiseFactor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Nᵢ : ℝ} (hN : 0 < Nᵢ) (n : ℕ) (p : ℕ → unitInterval)
    {M : Fin n → Ω → ℝ} (hIndep : iIndepFun M P)
    (hLaw : ∀ x : Fin n, HasLaw (M x) (staircaseStepMeasure (p x)) P) :
    bangTotalNoiseFactor Nᵢ (fun y ↦ (1 + (p y : ℝ)) ^ 2) (staircaseInternalNoise Nᵢ p)
        (fun _ ↦ 0) n =
      staircaseTotalExcessNoiseFactor P n M := by
  rw [bangTotalNoiseFactor_def, staircaseTotalExcessNoiseFactor_eq_prod hIndep hLaw,
    ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun x _ ↦
    bangStageNoiseFactor_eq_staircaseStepExcessNoiseFactor hN p x

end StaircaseCorrelation

end Papers.arxiv_2506_09900
