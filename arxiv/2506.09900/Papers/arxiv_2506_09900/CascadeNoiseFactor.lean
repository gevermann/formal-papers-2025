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
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Corrected Cascade Network Stage-Wise and Total Noise Factors

This module formalizes the stage-wise and total cascade noise factor formulas incorporating both
internally generated stage noises `Nint` and externally added output noises `Next` from
`Section 2.2` (`Eq. (5)–(9)`) and `Appendix B` (`Eq. (B.1)–(B.3)`) of `arXiv:2506.09900v1`.
Unlike the classical Friis stage-wise formula (`Eq. (3)`), which normalizes by the initial input
noise `Nᵢ`, the corrected stage-wise noise factor `bangStageNoiseFactor` (`Eq. (6)`) normalizes
by the actual noise power `stageNoise Nᵢ G Nint Next x` entering stage `x`, yielding a total
noise factor equal to the product of the stage-wise noise factors (`Eq. (9)`).

## Main declarations

- `bangStageNoiseFactor`: Corrected stage-wise noise factor `F_x^{Bang}` (`Eq. (6)`, `Eq. (B.1)`).
- `bangStageNoiseFactor_eq_noise_ratio`: Ratio identity `F_x^{Bang} = Nₒ(x) / (Nᵢ(x) * G_x)`
  (`Eq. (6)`).
- `bangStageNoiseFactor_eq_snr_ratio`: Ratio identity `F_x^{Bang} = SNRᵢ(x) / SNRₒ(x)`
  (`Eq. (5)–(6)`).
- `one_le_bangStageNoiseFactor`, `one_lt_bangStageNoiseFactor`: Lower bounds `1 ≤ F_x^{Bang}` and
  strict inequality `1 < F_x^{Bang}` when positive internal or external noise is added.
- `bangTotalNoiseFactor`: Product formula `F_{T_n}^{Bang} = ∏_{x < n} F_x^{Bang}` (`Eq. (9)`).
- `bangTotalNoiseFactorClosed`: Closed-form total noise factor `F_{T_n}` (`Eq. (8)`).
- `stageNoise_eq_mul_prod_gain_prod_bang`, `bangStageNoiseFactor_eq_rec`,
  `bangTerm_eq_sub_one_mul_prod`: Recursive derivation of `F_x^{Bang}` and telescoping summands
  (`Appendix B`, `Eq. (B.2)–(B.3)`).
- `bangTotalNoiseFactor_eq_closed`, `bangTotalNoiseFactor_eq_snr_ratio`: Equivalence of the
  product formula (`Eq. (9)`), closed form (`Eq. (8)`), and overall SNR ratio `SNRᵢ / SNRₒ`.
- `nondegenerateTwoStage_bang_example`: Concrete two-stage witness verifying simultaneous
  satisfiability of all positivity hypotheses and evaluating `F_{T_2}^{Bang}`.

## Source correspondence

- `Section 2.2`, `Eq. (5)–(6)`:
  `bangStageNoiseFactor`, `bangStageNoiseFactor_eq_noise_ratio`,
  `bangStageNoiseFactor_eq_snr_ratio`, `one_le_bangStageNoiseFactor`,
  `one_lt_bangStageNoiseFactor`.
- `Section 2.2`, `Eq. (8)`: `bangTotalNoiseFactorClosed`,
  `bangTotalNoiseFactorClosed_eq_snr_ratio`.
- `Section 2.2`, `Eq. (9)`: `bangTotalNoiseFactor`,
  `bangTotalNoiseFactor_eq_closed`, `bangTotalNoiseFactor_eq_snr_ratio`.
- `Appendix B`, `Eq. (B.1)–(B.3)`:
  `stageNoise_eq_mul_prod_gain_prod_bang`, `bangStageNoiseFactor_eq_rec`,
  `bangTerm_eq_sub_one_mul_prod`, `bangTotalNoiseFactor_eq_closed`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for a boundary-condition
discrepancy in `Section 3.1`.
-/

public section

namespace Papers.arxiv_2506_09900

/-- Corrected stage-wise noise factor `F_x^{Bang} = 1 + (N_{int(x)} + N_{ext(x)}) / (N_{i(x)} G_x)`
at stage `x` (`Eq. (6)`, `Eq. (B.1)`), using the actual noise power entering stage `x`. -/
noncomputable def bangStageNoiseFactor (Nᵢ : ℝ) (G Nint Next : ℕ → ℝ) (x : ℕ) : ℝ :=
  1 + (Nint x + Next x) / (stageNoise Nᵢ G Nint Next x * G x)

theorem bangStageNoiseFactor_def (Nᵢ : ℝ) (G Nint Next : ℕ → ℝ) (x : ℕ) :
    bangStageNoiseFactor Nᵢ G Nint Next x =
      1 + (Nint x + Next x) / (stageNoise Nᵢ G Nint Next x * G x) := by
  simp [bangStageNoiseFactor]

/-- Expression of `bangStageNoiseFactor` as the output-to-amplified-input noise ratio
`N_{o(x)} / (N_{i(x)} * G_x)` (`Eq. (6)`). -/
theorem bangStageNoiseFactor_eq_noise_ratio {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} (x : ℕ)
    (hNoiseIn : stageNoise Nᵢ G Nint Next x ≠ 0) (hG : G x ≠ 0) :
    bangStageNoiseFactor Nᵢ G Nint Next x =
      stageNoise Nᵢ G Nint Next (x + 1) / (stageNoise Nᵢ G Nint Next x * G x) := by
  rw [bangStageNoiseFactor_def, stageNoise_succ]
  field_simp
  ring

/-- Expression of `bangStageNoiseFactor` as the stage input-to-output SNR ratio
`SNR_{i(x)} / SNR_{o(x)}` (`Eq. (5)–(6)`). -/
theorem bangStageNoiseFactor_eq_snr_ratio {Sᵢ Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} (x : ℕ)
    (hSig : stageSignal Sᵢ G x ≠ 0) (hNoiseIn : stageNoise Nᵢ G Nint Next x ≠ 0)
    (hG : G x ≠ 0) :
    bangStageNoiseFactor Nᵢ G Nint Next x =
      stageSNR Sᵢ Nᵢ G Nint Next x / stageSNR Sᵢ Nᵢ G Nint Next (x + 1) := by
  rw [bangStageNoiseFactor_eq_noise_ratio x hNoiseIn hG,
    stageSNR_div_stageSNR_succ x hSig hNoiseIn hG]

/-- Every stage-wise noise factor satisfies `1 ≤ F_x^{Bang}` when input noise and stage gains
are positive and internal and external noise powers are nonnegative. -/
theorem one_le_bangStageNoiseFactor {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {x : ℕ}
    (hN : 0 < Nᵢ) (hG : ∀ j ≤ x, 0 < G j) (hInt : ∀ j ≤ x, 0 ≤ Nint j)
    (hExt : ∀ j ≤ x, 0 ≤ Next j) :
    1 ≤ bangStageNoiseFactor Nᵢ G Nint Next x := by
  rw [bangStageNoiseFactor_def]
  have hNoise : 0 < stageNoise Nᵢ G Nint Next x :=
    stageNoise_pos hN (fun j hj ↦ hG j hj.le) (fun j hj ↦ hInt j hj.le) (fun j hj ↦ hExt j hj.le)
  have hden : 0 < stageNoise Nᵢ G Nint Next x * G x := mul_pos hNoise (hG x le_rfl)
  have hnum : 0 ≤ Nint x + Next x := add_nonneg (hInt x le_rfl) (hExt x le_rfl)
  exact le_add_of_nonneg_right (div_nonneg hnum hden.le)

/-- Positivity of `bangStageNoiseFactor` under positive input noise, positive stage gains, and
nonnegative noise powers. -/
theorem bangStageNoiseFactor_pos {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {x : ℕ}
    (hN : 0 < Nᵢ) (hG : ∀ j ≤ x, 0 < G j) (hInt : ∀ j ≤ x, 0 ≤ Nint j)
    (hExt : ∀ j ≤ x, 0 ≤ Next j) :
    0 < bangStageNoiseFactor Nᵢ G Nint Next x :=
  zero_lt_one.trans_le (one_le_bangStageNoiseFactor hN hG hInt hExt)

/-- Strict inequality `1 < F_x^{Bang}` when stage `x` adds strictly positive internal or
external noise (`0 < N_{int(x)} + N_{ext(x)}`). -/
theorem one_lt_bangStageNoiseFactor {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {x : ℕ}
    (hN : 0 < Nᵢ) (hG : ∀ j ≤ x, 0 < G j) (hInt : ∀ j < x, 0 ≤ Nint j)
    (hExt : ∀ j < x, 0 ≤ Next j) (hpos : 0 < Nint x + Next x) :
    1 < bangStageNoiseFactor Nᵢ G Nint Next x := by
  rw [bangStageNoiseFactor_def]
  have hNoise : 0 < stageNoise Nᵢ G Nint Next x :=
    stageNoise_pos hN (fun j hj ↦ hG j hj.le) hInt hExt
  have hden : 0 < stageNoise Nᵢ G Nint Next x * G x := mul_pos hNoise (hG x le_rfl)
  exact lt_add_of_pos_right 1 (div_pos hpos hden)

/-- Corrected total noise factor `F_{T_n}^{Bang} = ∏_{x=1}^n F_x^{Bang}` of an `n`-stage cascade
network as the product of its stage-wise noise factors (`Eq. (9)`). -/
noncomputable def bangTotalNoiseFactor (Nᵢ : ℝ) (G Nint Next : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ x ∈ Finset.range n, bangStageNoiseFactor Nᵢ G Nint Next x

theorem bangTotalNoiseFactor_def (Nᵢ : ℝ) (G Nint Next : ℕ → ℝ) (n : ℕ) :
    bangTotalNoiseFactor Nᵢ G Nint Next n =
      ∏ x ∈ Finset.range n, bangStageNoiseFactor Nᵢ G Nint Next x := by
  simp [bangTotalNoiseFactor]

@[simp]
theorem bangTotalNoiseFactor_zero (Nᵢ : ℝ) (G Nint Next : ℕ → ℝ) :
    bangTotalNoiseFactor Nᵢ G Nint Next 0 = 1 := by
  simp [bangTotalNoiseFactor]

theorem bangTotalNoiseFactor_succ (Nᵢ : ℝ) (G Nint Next : ℕ → ℝ) (n : ℕ) :
    bangTotalNoiseFactor Nᵢ G Nint Next (n + 1) =
      bangTotalNoiseFactor Nᵢ G Nint Next n * bangStageNoiseFactor Nᵢ G Nint Next n := by
  rw [bangTotalNoiseFactor_def, bangTotalNoiseFactor_def, Finset.prod_range_succ]

/-- Closed-form total noise factor `F_{T_n} = 1 + ∑_{x=1}^n (N_{int(x)} + N_{ext(x)}) /
(Nᵢ ∏_{y=1}^x G_y)` including both internal and external stage noises (`Eq. (8)`). -/
noncomputable def bangTotalNoiseFactorClosed (Nᵢ : ℝ) (G Nint Next : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 + ∑ x ∈ Finset.range n, (Nint x + Next x) / (Nᵢ * ∏ y ∈ Finset.range (x + 1), G y)

theorem bangTotalNoiseFactorClosed_def (Nᵢ : ℝ) (G Nint Next : ℕ → ℝ) (n : ℕ) :
    bangTotalNoiseFactorClosed Nᵢ G Nint Next n =
      1 + ∑ x ∈ Finset.range n, (Nint x + Next x) / (Nᵢ * ∏ y ∈ Finset.range (x + 1), G y) := by
  simp [bangTotalNoiseFactorClosed]

@[simp]
theorem bangTotalNoiseFactorClosed_zero (Nᵢ : ℝ) (G Nint Next : ℕ → ℝ) :
    bangTotalNoiseFactorClosed Nᵢ G Nint Next 0 = 1 := by
  simp [bangTotalNoiseFactorClosed]

/-- The closed-form total noise factor (`Eq. (8)`) equals the overall input-to-output
signal-to-noise ratio `SNRᵢ / SNRₒ` of the `n`-stage cascade. -/
theorem bangTotalNoiseFactorClosed_eq_snr_ratio {Sᵢ Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} (n : ℕ)
    (hS : Sᵢ ≠ 0) (hN : 0 < Nᵢ) (hG : ∀ x < n, 0 < G x) (hInt : ∀ x < n, 0 ≤ Nint x)
    (hExt : ∀ x < n, 0 ≤ Next x) :
    bangTotalNoiseFactorClosed Nᵢ G Nint Next n =
      stageSNR Sᵢ Nᵢ G Nint Next 0 / stageSNR Sᵢ Nᵢ G Nint Next n := by
  rw [bangTotalNoiseFactorClosed_def, stageSNR_zero, stageSNR_def, stageSignal_eq_mul_prod,
    stageNoise_eq_closed]
  have hprod_pos : 0 < ∏ j ∈ Finset.range n, G j :=
    Finset.prod_pos fun j hj ↦ hG j (Finset.mem_range.mp hj)
  have hNoise_pos : 0 < Nᵢ * (∏ j ∈ Finset.range n, G j) +
      ∑ m ∈ Finset.range n, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) n, G l := by
    rw [← stageNoise_eq_closed]
    exact stageNoise_pos hN hG hInt hExt
  have hsum :
      (∑ m ∈ Finset.range n, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) n, G l) /
          (Nᵢ * ∏ j ∈ Finset.range n, G j) =
        ∑ x ∈ Finset.range n, (Nint x + Next x) / (Nᵢ * ∏ y ∈ Finset.range (x + 1), G y) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m < n := Finset.mem_range.mp hm
    have hsplit : ∏ j ∈ Finset.range n, G j =
        (∏ y ∈ Finset.range (m + 1), G y) * ∏ l ∈ Finset.Ico (m + 1) n, G l :=
      (Finset.prod_range_mul_prod_Ico G (Nat.succ_le_of_lt hmn)).symm
    have hIco_ne : (∏ l ∈ Finset.Ico (m + 1) n, G l) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l hl ↦ (hG l (Finset.mem_Ico.mp hl).2).ne'
    have hpref_ne : (∏ y ∈ Finset.range (m + 1), G y) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun y hy ↦ (hG y ((Finset.mem_range.mp hy).trans_le
        (Nat.succ_le_of_lt hmn))).ne'
    rw [hsplit]
    field_simp
  calc
    1 + ∑ x ∈ Finset.range n, (Nint x + Next x) / (Nᵢ * ∏ y ∈ Finset.range (x + 1), G y)
      = 1 + (∑ m ∈ Finset.range n, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) n, G l) /
          (Nᵢ * ∏ j ∈ Finset.range n, G j) := by rw [hsum]
    _ = (Nᵢ * (∏ j ∈ Finset.range n, G j) +
          ∑ m ∈ Finset.range n, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) n, G l) /
          (Nᵢ * ∏ j ∈ Finset.range n, G j) := by
        have hden : Nᵢ * ∏ j ∈ Finset.range n, G j ≠ 0 := mul_ne_zero hN.ne' hprod_pos.ne'
        field_simp
    _ = (Sᵢ / Nᵢ) / ((Sᵢ * ∏ j ∈ Finset.range n, G j) /
          (Nᵢ * (∏ j ∈ Finset.range n, G j) +
            ∑ m ∈ Finset.range n, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) n, G l)) := by
        have hden : Nᵢ * (∏ j ∈ Finset.range n, G j) +
            ∑ m ∈ Finset.range n, (Nint m + Next m) * ∏ l ∈ Finset.Ico (m + 1) n, G l ≠ 0 :=
          hNoise_pos.ne'
        have hprod_ne : (∏ j ∈ Finset.range n, G j) ≠ 0 := hprod_pos.ne'
        field_simp

/-- Product factorization of the noise power entering stage `x` (`Appendix B`):
`N_{i(x)} = Nᵢ * (∏_{j < x} G_j) * ∏_{k < x} F_k^{Bang}`. -/
theorem stageNoise_eq_mul_prod_gain_prod_bang {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} {x : ℕ}
    (hN : 0 < Nᵢ) (hG : ∀ j < x, 0 < G j) (hInt : ∀ j < x, 0 ≤ Nint j)
    (hExt : ∀ j < x, 0 ≤ Next j) :
    stageNoise Nᵢ G Nint Next x =
      Nᵢ * (∏ j ∈ Finset.range x, G j) *
        ∏ k ∈ Finset.range x, bangStageNoiseFactor Nᵢ G Nint Next k := by
  induction x with
  | zero => simp
  | succ x ih =>
    have hGx : ∀ j < x, 0 < G j := fun j hj ↦ hG j (Nat.lt_succ_of_lt hj)
    have hIntx : ∀ j < x, 0 ≤ Nint j := fun j hj ↦ hInt j (Nat.lt_succ_of_lt hj)
    have hExtx : ∀ j < x, 0 ≤ Next j := fun j hj ↦ hExt j (Nat.lt_succ_of_lt hj)
    have hNoise_ne : stageNoise Nᵢ G Nint Next x ≠ 0 :=
      (stageNoise_pos hN hGx hIntx hExtx).ne'
    have hG_step : G x ≠ 0 := (hG x (Nat.lt_succ_self x)).ne'
    have hfac :
        bangStageNoiseFactor Nᵢ G Nint Next x =
          stageNoise Nᵢ G Nint Next (x + 1) / (stageNoise Nᵢ G Nint Next x * G x) :=
      bangStageNoiseFactor_eq_noise_ratio x hNoise_ne hG_step
    have hstep :
        stageNoise Nᵢ G Nint Next (x + 1) =
          stageNoise Nᵢ G Nint Next x * G x * bangStageNoiseFactor Nᵢ G Nint Next x := by
      rw [hfac]
      field_simp
    rw [hstep, ih hGx hIntx hExtx, Finset.prod_range_succ, Finset.prod_range_succ]
    ring

/-- Recursive representation (`Appendix B`, `Eq. (B.2)`) of the `x`-th stage-wise noise factor
in terms of all preceding stage-wise noise factors:
`F_x^{Bang} = 1 + (N_{int(x)} + N_{ext(x)}) / (Nᵢ (∏_{j ≤ x} G_j) (∏_{k < x} F_k^{Bang}))`. -/
theorem bangStageNoiseFactor_eq_rec {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} (x : ℕ)
    (hN : 0 < Nᵢ) (hG : ∀ j < x, 0 < G j) (hInt : ∀ j < x, 0 ≤ Nint j)
    (hExt : ∀ j < x, 0 ≤ Next j) :
    bangStageNoiseFactor Nᵢ G Nint Next x =
      1 + (Nint x + Next x) /
        (Nᵢ * (∏ j ∈ Finset.range (x + 1), G j) *
          ∏ k ∈ Finset.range x, bangStageNoiseFactor Nᵢ G Nint Next k) := by
  rw [bangStageNoiseFactor_def, stageNoise_eq_mul_prod_gain_prod_bang hN hG hInt hExt,
    Finset.prod_range_succ]
  ring

/-- Telescoping summand identity (`Appendix B`, `Eq. (B.3)`):
`(N_{int(x)} + N_{ext(x)}) / (Nᵢ ∏_{j ≤ x} G_j) = (F_x^{Bang} - 1) * ∏_{k < x} F_k^{Bang}`. -/
theorem bangTerm_eq_sub_one_mul_prod {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} (x : ℕ)
    (hN : 0 < Nᵢ) (hG : ∀ j ≤ x, 0 < G j) (hInt : ∀ j < x, 0 ≤ Nint j)
    (hExt : ∀ j < x, 0 ≤ Next j) :
    (Nint x + Next x) / (Nᵢ * ∏ j ∈ Finset.range (x + 1), G j) =
      (bangStageNoiseFactor Nᵢ G Nint Next x - 1) *
        ∏ k ∈ Finset.range x, bangStageNoiseFactor Nᵢ G Nint Next k := by
  rw [bangStageNoiseFactor_eq_rec x hN (fun j hj ↦ hG j hj.le) hInt hExt]
  have hGprod : (∏ j ∈ Finset.range (x + 1), G j) ≠ 0 :=
    (Finset.prod_pos fun j hj ↦ hG j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).ne'
  have hFprod : (∏ k ∈ Finset.range x, bangStageNoiseFactor Nᵢ G Nint Next k) ≠ 0 := by
    refine (Finset.prod_pos fun k hk ↦ ?_).ne'
    have hkx : k < x := Finset.mem_range.mp hk
    exact bangStageNoiseFactor_pos hN (fun j hj ↦ hG j (hj.trans hkx.le))
      (fun j hj ↦ hInt j (hj.trans_lt hkx)) (fun j hj ↦ hExt j (hj.trans_lt hkx))
  have hden1 : Nᵢ * ∏ j ∈ Finset.range (x + 1), G j ≠ 0 := mul_ne_zero hN.ne' hGprod
  have hden2 :
      Nᵢ * (∏ j ∈ Finset.range (x + 1), G j) *
        ∏ k ∈ Finset.range x, bangStageNoiseFactor Nᵢ G Nint Next k ≠ 0 :=
    mul_ne_zero hden1 hFprod
  field_simp
  ring

/-- Derivation of the corrected total noise factor product formula (`Eq. (9)`, `Appendix B`):
`∏_{x < n} F_x^{Bang} = 1 + ∑_{x < n} (N_{int(x)} + N_{ext(x)}) / (Nᵢ ∏_{y ≤ x} G_y)`. -/
theorem bangTotalNoiseFactor_eq_closed {Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} (n : ℕ)
    (hN : 0 < Nᵢ) (hG : ∀ x < n, 0 < G x) (hInt : ∀ x < n, 0 ≤ Nint x)
    (hExt : ∀ x < n, 0 ≤ Next x) :
    bangTotalNoiseFactor Nᵢ G Nint Next n = bangTotalNoiseFactorClosed Nᵢ G Nint Next n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hGn : ∀ x < n, 0 < G x := fun x hx ↦ hG x (Nat.lt_succ_of_lt hx)
    have hIntn : ∀ x < n, 0 ≤ Nint x := fun x hx ↦ hInt x (Nat.lt_succ_of_lt hx)
    have hExtn : ∀ x < n, 0 ≤ Next x := fun x hx ↦ hExt x (Nat.lt_succ_of_lt hx)
    have hprod_eq :
        (∏ k ∈ Finset.range n, bangStageNoiseFactor Nᵢ G Nint Next k) =
          1 + ∑ x ∈ Finset.range n,
            (Nint x + Next x) / (Nᵢ * ∏ y ∈ Finset.range (x + 1), G y) := by
      rw [← bangTotalNoiseFactor_def, ← bangTotalNoiseFactorClosed_def, ih hGn hIntn hExtn]
    rw [bangTotalNoiseFactor_succ, bangTotalNoiseFactor_def, bangTotalNoiseFactorClosed_def,
      Finset.sum_range_succ, bangTerm_eq_sub_one_mul_prod n hN
        (fun j hj ↦ hG j (Nat.lt_succ_of_le hj)) hIntn hExtn, hprod_eq]
    ring

/-- The product of the corrected stage-wise noise factors (`Eq. (9)`) equals the overall
input-to-output signal-to-noise ratio `SNRᵢ / SNRₒ` of the `n`-stage cascade. -/
theorem bangTotalNoiseFactor_eq_snr_ratio {Sᵢ Nᵢ : ℝ} {G Nint Next : ℕ → ℝ} (n : ℕ)
    (hS : Sᵢ ≠ 0) (hN : 0 < Nᵢ) (hG : ∀ x < n, 0 < G x) (hInt : ∀ x < n, 0 ≤ Nint x)
    (hExt : ∀ x < n, 0 ≤ Next x) :
    bangTotalNoiseFactor Nᵢ G Nint Next n =
      stageSNR Sᵢ Nᵢ G Nint Next 0 / stageSNR Sᵢ Nᵢ G Nint Next n := by
  rw [bangTotalNoiseFactor_eq_closed n hN hG hInt hExt,
    bangTotalNoiseFactorClosed_eq_snr_ratio n hS hN hG hInt hExt]

/-- Non-vacuity witness on a concrete two-stage cascade (`Sᵢ = 10`, `Nᵢ = 1`, `G_x = 2`,
`N_{int(x)} = 1/2`, `N_{ext(x)} = 1/2`), demonstrating simultaneous satisfiability of all
positivity hypotheses and evaluating `F_{T_2}^{Bang} = SNRᵢ / SNRₒ = 7 / 4`. -/
theorem nondegenerateTwoStage_bang_example :
    let Sᵢ : ℝ := 10
    let Nᵢ : ℝ := 1
    let G : ℕ → ℝ := fun _ ↦ 2
    let Nint : ℕ → ℝ := fun _ ↦ 1 / 2
    let Next : ℕ → ℝ := fun _ ↦ 1 / 2
    Sᵢ ≠ 0 ∧ 0 < Nᵢ ∧ (∀ x < 2, 0 < G x) ∧ (∀ x < 2, 0 ≤ Nint x) ∧ (∀ x < 2, 0 ≤ Next x) ∧
      bangTotalNoiseFactor Nᵢ G Nint Next 2 = 7 / 4 ∧
      stageSNR Sᵢ Nᵢ G Nint Next 0 / stageSNR Sᵢ Nᵢ G Nint Next 2 = 7 / 4 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    fun _ _ ↦ by norm_num, ?_, ?_⟩
  · rw [bangTotalNoiseFactor_eq_closed 2 (by norm_num) (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num), bangTotalNoiseFactorClosed_def]
    simp [Finset.sum_range_succ]
    norm_num
  · rw [← bangTotalNoiseFactor_eq_snr_ratio 2 (by norm_num) (by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num),
      bangTotalNoiseFactor_eq_closed 2 (by norm_num) (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num), bangTotalNoiseFactorClosed_def]
    simp [Finset.sum_range_succ]
    norm_num

end Papers.arxiv_2506_09900
