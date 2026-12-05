module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Habib, Remi Chou, Taejoon Kim,
   "Stabilization of Perturbed Loss Function: Differential Privacy without Gradient Noise",
   arXiv:2508.15523 (v1), https://arxiv.org/abs/2508.15523. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15523.Defs
public import Papers.arxiv_2508_15523.TaylorAndNoiselessSPOF

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Loss Stabilization via Decoder Weight Modification (`arXiv:2508.15523v1`)

This module formalizes Section V (`sec:DA_lossStab`) and Appendix D (`app:loss_const`) of
Habib, Chou, and Kim, *Stabilization of Perturbed Loss Function: Differential Privacy without
Gradient Noise*, `arXiv:2508.15523v1` (`main.tex:334-392, 719-761`):

1. **Stabilized logits and algebraic shift (`main.tex:725-736`)**:
   `stabilizedDecoderSubCol`, `stabilizedLogit`, `stabilizedLogit_eq`, constant-vector reduction
   `dotProduct_const_daHidden`, data-dependence of `c_j(x_j) = c_j^T h_j(x_j)`, the true
   shifted quadratic expansion `lossStabTrueShiftedSum_eq`, and the concrete counterexample
   `erratum_lossStab_poly_identity_false` refuting `main.tex:733-734`.
2. **Proposition 3 and Appendix D DP guarantee for data-independent `c_j >= 0`
   (`main.tex:338-347, 738-761`)**:
   Appendix D coefficients `hatAlpha1`, `hatAlpha2`, `hatAlpha3`, the query `lossStabPaperQuery`,
   the sensitivity reduction `lossStabSensitivity_zero`, the `2 * ∑ max` bound
   `lossStab_eq_hatfm_bound` / `lossStab_sup_bound_eq`, `lossStabPaperQuery_l1_sensitivity_le`,
   `prop_lossStab_pdf_ratio`, `prop_lossStab_isDifferentiallyPrivate`
   (Proposition 3), and the corresponding DP guarantees
   `lossStabTrueQuery_isDifferentiallyPrivate` for the genuine shifted non-constant coefficients
   `(α₂ + 2 c α₃) + α₃ = α₂ (1 - c) + α₃`.
3. **Errata for negative `c_j` and data-dependent `c_j(x_j)` (`main.tex:338-341, 358, 729`)**:
   `erratum_lossStab_negative_c` showing `lossStabSensitivity n (-2) = -n / 2 < 0` for `n >= 1`,
   and `erratum_lossStab_data_dependent_c_fails_dp` /
   `erratum_lossStab_data_dependent_c_fails_isDifferentiallyPrivate` showing that when the
   stabilization scalar `c(D) = c_j^T h_j(x_j)` varies with `x_j`, the resulting
   data-dependent-scale Laplace PDF ratio is unbounded as `q_0 -> +∞` and violates `ε`-DP for
   every `ε > 0`.

## Main declarations

- `Papers.arxiv_2508_15523.stabilizedDecoderSubCol`,
  `Papers.arxiv_2508_15523.stabilizedLogit`,
  `Papers.arxiv_2508_15523.stabilizedLogit_eq`,
  `Papers.arxiv_2508_15523.lossStabTrueShiftedSum`,
  `Papers.arxiv_2508_15523.lossStabTrueShiftedSum_eq`,
  `Papers.arxiv_2508_15523.erratum_lossStab_poly_identity_false`.
- `Papers.arxiv_2508_15523.hatAlpha1`, `Papers.arxiv_2508_15523.hatAlpha2`,
  `Papers.arxiv_2508_15523.hatAlpha3`, `Papers.arxiv_2508_15523.lossStabPaperQuery`,
  `Papers.arxiv_2508_15523.lossStabSensitivity_zero`,
  `Papers.arxiv_2508_15523.lossStab_eq_hatfm_bound`,
  `Papers.arxiv_2508_15523.lossStab_sup_bound_eq`,
  `Papers.arxiv_2508_15523.lossStabPaperQuery_l1_sensitivity_le`,
  `Papers.arxiv_2508_15523.prop_lossStab_pdf_ratio`,
  `Papers.arxiv_2508_15523.prop_lossStab_isDifferentiallyPrivate`,
  `Papers.arxiv_2508_15523.lossStabTrueQuery`,
  `Papers.arxiv_2508_15523.lossStabTrueQuery_isDifferentiallyPrivate`.
- `Papers.arxiv_2508_15523.erratum_lossStab_negative_c`,
  `Papers.arxiv_2508_15523.erratum_lossStab_data_dependent_c_fails_dp`,
  `Papers.arxiv_2508_15523.erratum_lossStab_data_dependent_c_fails_isDifferentiallyPrivate`.

## Source correspondence

- `main.tex:725-736`: `stabilizedDecoderSubCol`, `stabilizedLogit`,
  `stabilizedLogit_eq`, `dotProduct_const_daHidden`, `lossStabTrueShiftedSum`,
  `lossStabTrueShiftedSum_eq`, `lossStabPaperExpandedSum`, `erratum_lossStab_poly_identity_false`.
- `main.tex:338-347, 738-761` (Proposition 3):
  `hatAlpha1`, `hatAlpha2`, `hatAlpha3`, `lossStabPaperQuery`, `lossStabSensitivity_zero`,
  `lossStab_eq_hatfm_bound`, `lossStab_eq_hatfm_bound_sharp`, `lossStab_sup_bound_eq`,
  `lossStabPaperQuery_l1_diff_le`, `lossStabPaperQuery_l1_sensitivity_le`,
  `prop_lossStab_pdf_ratio`, `prop_lossStab_pdf_div_le_exp`,
  `prop_lossStab_isDifferentiallyPrivate`, `lossStabTrueQuery`,
  `lossStabTrueQuery_l1_sensitivity_le`, `lossStabTrueQuery_isDifferentiallyPrivate`.
- `main.tex:338-341, 358, 729`: `erratum_lossStab_negative_c`,
  `laplaceVecPDF_ratio_tendsto_atTop_of_scale_lt`, `erratum_lossStab_data_dependent_c_fails_dp`,
  `erratum_lossStab_data_dependent_c_fails_isDifferentiallyPrivate`.

## Formalization Notes

1. `main.tex:733-734`: Expanding
   `\sum_i (\alpha_{j,i,2} (z_{j,i} + c_j) + \alpha_{j,i,3} (z_{j,i} + c_j)^2)` drops the
   linear-in-`c_j` constant term `\sum_i \alpha_{j,i,2} c_j` and replaces
   `2 c_j \alpha_{j,i,3} z_{j,i}` by `2 c_j \alpha_{j,i,2} z_{j,i}`. In `main.tex:757`,
   `|\alpha_{j,i,2} c_j|` similarly omits a factor of `2` relative to `main.tex:756`.
2. `main.tex:338-341`: Proposition 3 states `\hat{\Delta}_{SPOF}` without requiring `c_j >= 0`;
   for `c_j = -2`, `\hat{\Delta}_{SPOF} = -n / 2 < 0` when `n >= 1`.
3. `main.tex:358, 729`: Defining the scalar `c_j = c_j^T h_j(x_j)` as a function of the private
   hidden activation `h_j(x_j)` makes the Laplace scale data-dependent; whenever
   `0 <= c(D') < c(D)`, the PDF ratio blows up as `q_0 -> +∞` and `ε`-DP fails for every
   `ε > 0`. Proposition 3 holds only when `c_j >= 0` is fixed independently of the dataset.
-/

public section

namespace Papers.arxiv_2508_15523

open InformationTheory MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators

/-! ### Stabilized logits, true polynomial shift, and polynomial identity erratum -/

section StabilizedLogit

/-- The `j`-th user's loss-stabilized decoder sub-column
`\hat{W}_{(:i[j])} + c_j` in `ℝ^l`. -/
def stabilizedDecoderSubCol {m n l : ℕ} (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ)
    (cVec : Fin l → ℝ) (j : Fin m) (i : Fin n) (r : Fin l) : ℝ :=
  decoderSubCol W_hat j i r + cVec r

/-- Unfolding formula for `stabilizedDecoderSubCol`. -/
lemma stabilizedDecoderSubCol_def {m n l : ℕ} (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ)
    (cVec : Fin l → ℝ) (j : Fin m) (i : Fin n) (r : Fin l) :
    stabilizedDecoderSubCol W_hat cVec j i r = decoderSubCol W_hat j i r + cVec r := by rfl

/-- Evaluation lemma for `stabilizedDecoderSubCol`. -/
@[simp] lemma stabilizedDecoderSubCol_apply {m n l : ℕ}
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (cVec : Fin l → ℝ) (j : Fin m) (i : Fin n)
    (r : Fin l) :
    stabilizedDecoderSubCol W_hat cVec j i r = decoderSubCol W_hat j i r + cVec r := by rfl

/-- Stabilized decoder logit `\hat{z}_{j,i} = (\hat{W}_{(:i[j])}^T + c_j^T) h_j`. -/
noncomputable def stabilizedLogit {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (cVec : Fin l → ℝ) (x : Fin m → Fin n → ℝ)
    (j : Fin m) (i : Fin n) : ℝ :=
  dotProduct (stabilizedDecoderSubCol W_hat cVec j i) (daHidden W x j)

/-- Unfolding formula for `stabilizedLogit`. -/
lemma stabilizedLogit_def {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (cVec : Fin l → ℝ) (x : Fin m → Fin n → ℝ)
    (j : Fin m) (i : Fin n) :
    stabilizedLogit W W_hat cVec x j i =
      ∑ r : Fin l, stabilizedDecoderSubCol W_hat cVec j i r * daHidden W x j r := by rfl

/-- Stabilization shifts the decoder logit by `c_j^T h_j`:
`\hat{z}_{j,i} = z_{j,i} + c_j^T h_j`. -/
theorem stabilizedLogit_eq {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (cVec : Fin l → ℝ) (x : Fin m → Fin n → ℝ)
    (j : Fin m) (i : Fin n) :
    stabilizedLogit W W_hat cVec x j i =
      daLogit W W_hat x j i + dotProduct cVec (daHidden W x j) := by
  rw [stabilizedLogit_def, daLogit_def, dotProduct]
  simp only [stabilizedDecoderSubCol_apply, add_mul, Finset.sum_add_distrib]

/-- When the stabilization vector has constant entries `c`, `c_j^T h_j = c * ∑ r, h_{j,r}`. -/
lemma dotProduct_const_daHidden {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (x : Fin m → Fin n → ℝ) (j : Fin m) (c : ℝ) :
    dotProduct (fun _ : Fin l ↦ c) (daHidden W x j) = c * ∑ r : Fin l, daHidden W x j r := by
  rw [dotProduct, ← Finset.mul_sum]

/-- Stabilized logit identity for a constant-entry vector `fun _ ↦ c`. -/
lemma stabilizedLogit_const_eq {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ) (j : Fin m)
    (i : Fin n) (c : ℝ) :
    stabilizedLogit W W_hat (fun _ ↦ c) x j i =
      daLogit W W_hat x j i + c * ∑ r : Fin l, daHidden W x j r := by
  rw [stabilizedLogit_eq, dotProduct_const_daHidden]

/-- Data-dependent stabilization scalar `c_j(D) = c_j^T h_j(x_j)`. -/
noncomputable def dataDepStabScalar {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (cVec : Fin l → ℝ) (D : Fin m → Fin n → ℝ) (j : Fin m) : ℝ :=
  dotProduct cVec (daHidden W D j)

/-- Unfolding formula for `dataDepStabScalar`. -/
lemma dataDepStabScalar_def {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (cVec : Fin l → ℝ) (D : Fin m → Fin n → ℝ) (j : Fin m) :
    dataDepStabScalar W cVec D j = dotProduct cVec (daHidden W D j) := by rfl

/-- Evaluation lemma for `dataDepStabScalar`. -/
@[simp] lemma dataDepStabScalar_apply {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (cVec : Fin l → ℝ) (D : Fin m → Fin n → ℝ) (j : Fin m) :
    dataDepStabScalar W cVec D j = dotProduct cVec (daHidden W D j) := by rfl

/-- In general, `c_j(D) = c_j^T h_j(x_j)` strictly depends on the private dataset `D`, even
for a constant vector `cVec = fun _ ↦ 1` on neighboring normalized datasets. -/
lemma dataDepStabScalar_depends_on_dataset {m n l : ℕ} (hn : 0 < n) (hl : 0 < l) (j : Fin m) :
    let W : Fin m → Matrix (Fin n) (Fin l) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let D : Fin m → Fin n → ℝ := fun _ _ ↦ 1
    let D' : Fin m → Fin n → ℝ := Function.update D j (fun _ ↦ 0)
    IsNormalizedDataset D ∧ IsNormalizedDataset D' ∧ HammingDistOne D D' ∧
      0 < dataDepStabScalar W (fun _ ↦ 1) D' j ∧
      dataDepStabScalar W (fun _ ↦ 1) D' j < dataDepStabScalar W (fun _ ↦ 1) D j := by
  intro W D D'
  have hD : IsNormalizedDataset D :=
    (isNormalizedDataset_iff D).mpr fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
  have hD' : IsNormalizedDataset D' := by
    rw [isNormalizedDataset_iff]
    intro r i
    by_cases hr : r = j
    · subst hr; simp [D']
    · simp [D', hr, D]
  have hAdj : HammingDistOne D D' := by
    rw [InformationTheory.hammingDistOne_iff]
    refine ⟨j, ?_, fun r hr ↦ by simp [D', hr]⟩
    intro hEq
    have h0 := congrFun hEq ⟨0, hn⟩
    simp [D, D'] at h0
  have hD'_eq : dataDepStabScalar W (fun _ ↦ 1) D' j = (l : ℝ) * Real.sigmoid 0 := by
    rw [dataDepStabScalar_apply, dotProduct_const_daHidden, one_mul]
    have hterm : ∀ r : Fin l, daHidden W D' j r = Real.sigmoid 0 := by
      intro r
      rw [daHidden_eq_sigmoid_sum]
      simp [D']
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hD_eq : dataDepStabScalar W (fun _ ↦ 1) D j = (l : ℝ) * Real.sigmoid (n : ℝ) := by
    rw [dataDepStabScalar_apply, dotProduct_const_daHidden, one_mul]
    have hterm : ∀ r : Fin l, daHidden W D j r = Real.sigmoid (n : ℝ) := by
      intro r
      rw [daHidden_eq_sigmoid_sum]
      simp [W, D]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : 0 < dataDepStabScalar W (fun _ ↦ 1) D' j := by
    rw [hD'_eq]
    exact mul_pos (Nat.cast_pos.mpr hl) (Real.sigmoid_pos 0)
  have hlt : dataDepStabScalar W (fun _ ↦ 1) D' j < dataDepStabScalar W (fun _ ↦ 1) D j := by
    rw [hD'_eq, hD_eq]
    exact mul_lt_mul_of_pos_left (Real.sigmoid_strictMono (Nat.cast_pos.mpr hn))
      (Nat.cast_pos.mpr hl)
  exact ⟨hD, hD', hAdj, hpos, hlt⟩

/-- Non-constant part of the shifted SPOF polynomial
`∑ i, (α_{j,i,2} (z_i + c) + α_{j,i,3} (z_i + c)^2)`. -/
noncomputable def lossStabTrueShiftedSum {n : ℕ} (x z : Fin n → ℝ) (c : ℝ) : ℝ :=
  ∑ i : Fin n, (spofAlpha2 (x i) * (z i + c) + spofAlpha3 (x i) * (z i + c) ^ 2)

/-- Unfolding formula for `lossStabTrueShiftedSum`. -/
lemma lossStabTrueShiftedSum_def {n : ℕ} (x z : Fin n → ℝ) (c : ℝ) :
    lossStabTrueShiftedSum x z c =
      ∑ i : Fin n, (spofAlpha2 (x i) * (z i + c) + spofAlpha3 (x i) * (z i + c) ^ 2) := by rfl

/-- Exact algebraic expansion of `lossStabTrueShiftedSum`:
`∑ i, ((α_2 c + α_3 c^2) + (α_2 + 2 c α_3) z_i + α_3 z_i^2)`. -/
theorem lossStabTrueShiftedSum_eq {n : ℕ} (x z : Fin n → ℝ) (c : ℝ) :
    lossStabTrueShiftedSum x z c =
      ∑ i : Fin n, ((spofAlpha2 (x i) * c + spofAlpha3 (x i) * c ^ 2) +
        (spofAlpha2 (x i) + 2 * c * spofAlpha3 (x i)) * z i +
        spofAlpha3 (x i) * z i ^ 2) := by
  rw [lossStabTrueShiftedSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The paper's claimed expanded sum `c^2 ∑ α_3 + ∑ (α_2 (1 + 2 c) z_i + α_3 z_i^2)`. -/
noncomputable def lossStabPaperExpandedSum {n : ℕ} (x z : Fin n → ℝ) (c : ℝ) : ℝ :=
  c ^ 2 * (∑ i : Fin n, spofAlpha3 (x i)) +
    ∑ i : Fin n, (spofAlpha2 (x i) * (1 + 2 * c) * z i + spofAlpha3 (x i) * z i ^ 2)

/-- Unfolding formula for `lossStabPaperExpandedSum`. -/
lemma lossStabPaperExpandedSum_def {n : ℕ} (x z : Fin n → ℝ) (c : ℝ) :
    lossStabPaperExpandedSum x z c =
      c ^ 2 * (∑ i : Fin n, spofAlpha3 (x i)) +
        ∑ i : Fin n,
          (spofAlpha2 (x i) * (1 + 2 * c) * z i + spofAlpha3 (x i) * z i ^ 2) := by rfl

/-- Erratum counterexample for the shifted polynomial identity at `n = 1`, `x = 0`, `c = 1`:
the claimed expansion differs from the true shifted sum at both `z_0 = 0` (missing `α_2 c`) and
`z_0 = 1` (wrong cross term `2 c α_2` instead of `2 c α_3`), with or without `n α_1`. -/
theorem erratum_lossStab_poly_identity_false :
    let x : Fin 1 → ℝ := fun _ ↦ 0
    let z0 : Fin 1 → ℝ := fun _ ↦ 0
    let z1 : Fin 1 → ℝ := fun _ ↦ 1
    lossStabTrueShiftedSum x z0 1 ≠ lossStabPaperExpandedSum x z0 1 ∧
      lossStabTrueShiftedSum x z1 1 ≠ lossStabPaperExpandedSum x z1 1 ∧
      (1 : ℝ) * spofAlpha1 + lossStabTrueShiftedSum x z0 1 ≠
        (1 : ℝ) * spofAlpha1 + lossStabPaperExpandedSum x z0 1 ∧
      (1 : ℝ) * spofAlpha1 + lossStabTrueShiftedSum x z1 1 ≠
        (1 : ℝ) * spofAlpha1 + lossStabPaperExpandedSum x z1 1 := by
  intro x z0 z1
  have h0_true : lossStabTrueShiftedSum x z0 1 = 1 / 4 := by
    rw [lossStabTrueShiftedSum_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, x, z0,
      spofAlpha2_apply, spofAlpha3_apply]
    norm_num
  have h0_paper : lossStabPaperExpandedSum x z0 1 = -1 / 4 := by
    rw [lossStabPaperExpandedSum_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, x, z0,
      spofAlpha2_apply, spofAlpha3_apply]
    norm_num
  have h1_true : lossStabTrueShiftedSum x z1 1 = 0 := by
    rw [lossStabTrueShiftedSum_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, x, z1,
      spofAlpha2_apply, spofAlpha3_apply]
    norm_num
  have h1_paper : lossStabPaperExpandedSum x z1 1 = 1 := by
    rw [lossStabPaperExpandedSum_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, x, z1,
      spofAlpha2_apply, spofAlpha3_apply]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0_true, h0_paper]; norm_num
  · rw [h1_true, h1_paper]; norm_num
  · rw [h0_true, h0_paper]; intro h; linarith
  · rw [h1_true, h1_paper]; intro h; linarith

/-- Realizable distributed-autoencoder counterexample for the shifted polynomial identity using
genuine decoder logits `daLogit W W_hat D 0` and stabilized logits `stabilizedLogit`. -/
theorem erratum_lossStab_poly_identity_daLogit_false :
    ∃ (D : Fin 1 → Fin 1 → ℝ) (W : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (W_hat : Matrix (Fin (1 * 1)) (Fin 1) ℝ) (cVec : Fin 1 → ℝ),
      IsNormalizedDataset D ∧
      dotProduct cVec (daHidden W D 0) = 1 ∧
      stabilizedLogit W W_hat cVec D 0 0 = daLogit W W_hat D 0 0 + 1 ∧
      (1 : ℝ) * spofAlpha1 + lossStabTrueShiftedSum (D 0) (daLogit W W_hat D 0) 1 ≠
        (1 : ℝ) * spofAlpha1 + lossStabPaperExpandedSum (D 0) (daLogit W W_hat D 0) 1 := by
  let D : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let W : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 0
  let W_hat : Matrix (Fin (1 * 1)) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  let cVec : Fin 1 → ℝ := fun _ ↦ 2
  have hD : IsNormalizedDataset D :=
    (isNormalizedDataset_iff D).mpr fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hshift : dotProduct cVec (daHidden W D 0) = 1 := by
    rw [dotProduct_const_daHidden]
    simp [W, D, daHidden_eq_sigmoid_sum, Real.sigmoid_zero]
  have hstab : stabilizedLogit W W_hat cVec D 0 0 = daLogit W W_hat D 0 0 + 1 := by
    rw [stabilizedLogit_eq, hshift]
  have hlogit : daLogit W W_hat D 0 = fun _ ↦ 1 := by
    ext i
    rw [daLogit_def]
    simp [W, W_hat, D, daHidden_eq_sigmoid_sum, Real.sigmoid_zero]
  refine ⟨D, W, W_hat, cVec, hD, hshift, hstab, ?_⟩
  rw [hlogit]
  have hD0 : D 0 = fun _ ↦ 0 := rfl
  rw [hD0]
  exact erratum_lossStab_poly_identity_false.2.2.2

end StabilizedLogit

/-! ### Proposition 3 and Appendix D DP guarantee for data-independent `c >= 0` -/

section LossStabilizationDP

/-- Appendix D constant coefficient
`\hat{\alpha}_{j,i,1} = \alpha_{j,i,1} + c^2 \alpha_{j,i,3}`. -/
noncomputable def hatAlpha1 (c x : ℝ) : ℝ :=
  spofAlpha1 + c ^ 2 * spofAlpha3 x

/-- Unfolding formula for `hatAlpha1`. -/
lemma hatAlpha1_def (c x : ℝ) : hatAlpha1 c x = spofAlpha1 + c ^ 2 * spofAlpha3 x := by rfl

/-- Evaluation lemma for `hatAlpha1`. -/
@[simp] lemma hatAlpha1_apply (c x : ℝ) :
    hatAlpha1 c x = spofAlpha1 + c ^ 2 * spofAlpha3 x := by rfl

/-- Appendix D linear coefficient `\hat{\alpha}_{j,i,2} = \alpha_{j,i,2} (1 + 2 c)`. -/
noncomputable def hatAlpha2 (c x : ℝ) : ℝ :=
  spofAlpha2 x * (1 + 2 * c)

/-- Unfolding formula for `hatAlpha2`. -/
lemma hatAlpha2_def (c x : ℝ) : hatAlpha2 c x = spofAlpha2 x * (1 + 2 * c) := by rfl

/-- Evaluation lemma for `hatAlpha2`. -/
@[simp] lemma hatAlpha2_apply (c x : ℝ) :
    hatAlpha2 c x = spofAlpha2 x * (1 + 2 * c) := by rfl

/-- Appendix D quadratic coefficient `\hat{\alpha}_{j,i,3} = \alpha_{j,i,3}`. -/
noncomputable def hatAlpha3 (x : ℝ) : ℝ :=
  spofAlpha3 x

/-- Unfolding formula for `hatAlpha3`. -/
lemma hatAlpha3_def (x : ℝ) : hatAlpha3 x = spofAlpha3 x := by rfl

/-- Evaluation lemma for `hatAlpha3`. -/
@[simp] lemma hatAlpha3_apply (x : ℝ) : hatAlpha3 x = spofAlpha3 x := by rfl

/-- Appendix D stabilized query
`f(D)_i = \hat{\alpha}_{j,i,2} + \hat{\alpha}_{j,i,3} + c^2 \alpha_{j,i,3}`. -/
noncomputable def lossStabPaperQuery {m n : ℕ} (j : Fin m) (c : ℝ) (D : Fin m → Fin n → ℝ)
    (i : Fin n) : ℝ :=
  hatAlpha2 c (D j i) + hatAlpha3 (D j i) + c ^ 2 * spofAlpha3 (D j i)

/-- Unfolding formula for `lossStabPaperQuery`. -/
lemma lossStabPaperQuery_def {m n : ℕ} (j : Fin m) (c : ℝ) (D : Fin m → Fin n → ℝ) :
    lossStabPaperQuery j c D =
      fun i ↦ hatAlpha2 c (D j i) + hatAlpha3 (D j i) + c ^ 2 * spofAlpha3 (D j i) := by rfl

/-- Evaluation lemma for `lossStabPaperQuery`. -/
@[simp] lemma lossStabPaperQuery_apply {m n : ℕ} (j : Fin m) (c : ℝ) (D : Fin m → Fin n → ℝ)
    (i : Fin n) :
    lossStabPaperQuery j c D i =
      hatAlpha2 c (D j i) + hatAlpha3 (D j i) + c ^ 2 * spofAlpha3 (D j i) := by rfl

/-- Algebraic simplification of `lossStabPaperQuery`. -/
lemma lossStabPaperQuery_eq {m n : ℕ} (j : Fin m) (c : ℝ) (D : Fin m → Fin n → ℝ) (i : Fin n) :
    lossStabPaperQuery j c D i = (1 / 2 - D j i) * (1 / 2 + 2 * c - c ^ 2 / 2) := by
  rw [lossStabPaperQuery_apply, hatAlpha2_apply, hatAlpha3_apply, spofAlpha2_apply,
    spofAlpha3_apply]
  ring

/-- At `c = 0`, `lossStabSensitivity n 0` reduces to `spofSensitivityBound n`. -/
lemma lossStabSensitivity_zero (n : ℕ) :
    lossStabSensitivity n 0 = spofSensitivityBound n := by
  simp [lossStabSensitivity_apply]

/-- Positivity of `lossStabSensitivity n c` for `n >= 1` and `c >= 0`. -/
lemma lossStabSensitivity_pos {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    0 < lossStabSensitivity n c := by
  rw [lossStabSensitivity_apply]
  have h1 : 0 < spofSensitivityBound n := spofSensitivityBound_pos hn
  have h2 : 0 ≤ (n : ℝ) * c * (c / 2 + 2) := by positivity
  linarith

/-- Strict monotonicity of `lossStabSensitivity n` on `[0, ∞)` when `n >= 1`. -/
lemma lossStabSensitivity_strictMono {n : ℕ} (hn : 0 < n) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (h : c₁ < c₂) : lossStabSensitivity n c₁ < lossStabSensitivity n c₂ := by
  rw [lossStabSensitivity_apply, lossStabSensitivity_apply]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc₂ : 0 < c₂ := lt_of_le_of_lt hc₁ h
  have hdiff : (n : ℝ) * c₂ * (c₂ / 2 + 2) - (n : ℝ) * c₁ * (c₁ / 2 + 2) =
      (n : ℝ) * (c₂ - c₁) * ((c₂ + c₁) / 2 + 2) := by ring
  have hpos : 0 < (n : ℝ) * (c₂ - c₁) * ((c₂ + c₁) / 2 + 2) := by
    refine mul_pos (mul_pos hn_pos (sub_pos.mpr h)) ?_
    linarith
  linarith

private lemma abs_half_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : |1 / 2 - x| ≤ 1 / 2 :=
  abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_spofAlpha3_eq {x : ℝ} : |spofAlpha3 x| = |1 / 2 - x| / 2 := by
  rw [spofAlpha3_apply]
  have hrewrite : x / 2 - 1 / 4 = -(1 / 2 - x) / 2 := by ring
  rw [hrewrite, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2)]

/-- Pointwise Appendix D coefficient bound for `c >= 0` and `x ∈ [0, 1]`. -/
lemma abs_hatAlpha_sum_le {c x : ℝ} (hc : 0 ≤ c) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |hatAlpha2 c x| + |hatAlpha3 x| + c ^ 2 * |spofAlpha3 x| ≤ 3 / 4 + c + c ^ 2 / 4 := by
  rw [hatAlpha2_apply, hatAlpha3_apply, spofAlpha2_apply, abs_mul,
    abs_of_pos (by linarith : 0 < 1 + 2 * c), abs_spofAlpha3_eq]
  have habs := abs_half_sub_le hx.1 hx.2
  have h1 : |1 / 2 - x| * (1 + 2 * c) ≤ (1 / 2) * (1 + 2 * c) :=
    mul_le_mul_of_nonneg_right habs (by linarith)
  have h2 : c ^ 2 * (|1 / 2 - x| / 2) ≤ c ^ 2 * (1 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg c)
  linarith

/-- Appendix D upper bound: for `c >= 0` and any normalized dataset `D`,
`2 * ∑ i, (|\hat{\alpha}_{j,i,2}| + |\hat{\alpha}_{j,i,3}| + c^2 |\alpha_{j,i,3}|)` is at most
`lossStabSensitivity n c`. -/
theorem lossStab_eq_hatfm_bound {m n : ℕ} (j : Fin m) {c : ℝ} (hc : 0 ≤ c)
    {D : Fin m → Fin n → ℝ} (hD : IsNormalizedDataset D) :
    2 * ∑ i : Fin n, (|hatAlpha2 c (D j i)| + |hatAlpha3 (D j i)| +
        c ^ 2 * |spofAlpha3 (D j i)|) ≤
      lossStabSensitivity n c := by
  have hsum : ∑ i : Fin n, (|hatAlpha2 c (D j i)| + |hatAlpha3 (D j i)| +
      c ^ 2 * |spofAlpha3 (D j i)|) ≤ (n : ℝ) * (3 / 4 + c + c ^ 2 / 4) := by
    calc
      ∑ i : Fin n, (|hatAlpha2 c (D j i)| + |hatAlpha3 (D j i)| +
          c ^ 2 * |spofAlpha3 (D j i)|)
          ≤ ∑ _i : Fin n, (3 / 4 + c + c ^ 2 / 4) :=
        Finset.sum_le_sum fun i _ ↦ abs_hatAlpha_sum_le hc ((isNormalizedDataset_iff D).mp hD j i)
      _ = (n : ℝ) * (3 / 4 + c + c ^ 2 / 4) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
  rw [lossStabSensitivity_apply, spofSensitivityBound_apply]
  linarith

/-- Sharpness of `lossStab_eq_hatfm_bound`: equality is attained at `D = 0` for all `c >= 0`. -/
theorem lossStab_eq_hatfm_bound_sharp {m n : ℕ} (j : Fin m) {c : ℝ} (hc : 0 ≤ c) :
    2 * ∑ i : Fin n, (|hatAlpha2 c ((0 : Fin m → Fin n → ℝ) j i)| +
        |hatAlpha3 ((0 : Fin m → Fin n → ℝ) j i)| +
        c ^ 2 * |spofAlpha3 ((0 : Fin m → Fin n → ℝ) j i)|) =
      lossStabSensitivity n c := by
  have h0 : |hatAlpha2 c 0| + |hatAlpha3 0| + c ^ 2 * |spofAlpha3 0| = 3 / 4 + c + c ^ 2 / 4 := by
    rw [hatAlpha2_apply, hatAlpha3_apply, spofAlpha2_apply, spofAlpha3_apply]
    simp only [sub_zero, zero_div, zero_sub, abs_mul, abs_neg]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      abs_of_pos (by linarith : 0 < 1 + 2 * c)]
    ring
  rw [lossStabSensitivity_apply, spofSensitivityBound_apply]
  simp only [Pi.zero_apply, h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Exact Appendix D supremum identity: for `c >= 0`,
`2 * ∑ i, sSup { |hatAlpha2 c x| + |hatAlpha3 x| + c^2 |spofAlpha3 x| | x ∈ [0, 1] }`
equals `lossStabSensitivity n c`. -/
theorem lossStab_sup_bound_eq (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    2 * ∑ _i : Fin n, sSup ((fun x : ℝ ↦
        |hatAlpha2 c x| + |hatAlpha3 x| + c ^ 2 * |spofAlpha3 x|) '' Set.Icc (0 : ℝ) 1) =
      lossStabSensitivity n c := by
  let g : ℝ → ℝ := fun x ↦ |hatAlpha2 c x| + |hatAlpha3 x| + c ^ 2 * |spofAlpha3 x|
  have hsup : sSup (g '' Set.Icc (0 : ℝ) 1) = 3 / 4 + c + c ^ 2 / 4 := by
    refine le_antisymm ?_ ?_
    · refine Real.sSup_le ?_ (by positivity)
      rintro y ⟨x, hx, rfl⟩
      exact abs_hatAlpha_sum_le hc hx
    · refine le_csSup ⟨3 / 4 + c + c ^ 2 / 4, ?_⟩ ?_
      · rintro y ⟨x, hx, rfl⟩
        exact abs_hatAlpha_sum_le hc hx
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        rw [show g 0 = |hatAlpha2 c 0| + |hatAlpha3 0| + c ^ 2 * |spofAlpha3 0| from rfl]
        rw [hatAlpha2_apply, hatAlpha3_apply, spofAlpha2_apply, spofAlpha3_apply]
        simp only [sub_zero, zero_div, zero_sub, abs_mul, abs_neg]
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
          abs_of_pos (by linarith : 0 < 1 + 2 * c)]
        ring
  rw [show (fun x : ℝ ↦ |hatAlpha2 c x| + |hatAlpha3 x| + c ^ 2 * |spofAlpha3 x|) = g from rfl,
    hsup, lossStabSensitivity_apply, spofSensitivityBound_apply]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Pairwise `\ell_1`-difference bound for `lossStabPaperQuery j c` over normalized datasets when
`c >= 0`. -/
theorem lossStabPaperQuery_l1_diff_le {m n : ℕ} (j : Fin m) {c : ℝ} (hc : 0 ≤ c)
    {D D' : Fin m → Fin n → ℝ} (hD : IsNormalizedDataset D) (hD' : IsNormalizedDataset D') :
    ∑ i : Fin n, |lossStabPaperQuery j c D i - lossStabPaperQuery j c D' i| ≤
      lossStabSensitivity n c := by
  have h1 : ∑ i : Fin n, |lossStabPaperQuery j c D i| ≤
      (n : ℝ) * (3 / 4 + c + c ^ 2 / 4) := by
    calc
      ∑ i : Fin n, |lossStabPaperQuery j c D i|
          ≤ ∑ i : Fin n, (|hatAlpha2 c (D j i)| + |hatAlpha3 (D j i)| +
            c ^ 2 * |spofAlpha3 (D j i)|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [lossStabPaperQuery_apply]
        have htri1 := abs_add_le (hatAlpha2 c (D j i) + hatAlpha3 (D j i))
          (c ^ 2 * spofAlpha3 (D j i))
        have htri2 := abs_add_le (hatAlpha2 c (D j i)) (hatAlpha3 (D j i))
        rw [abs_mul, abs_sq] at htri1
        have hc2 : |c| ^ 2 = c ^ 2 := by rw [abs_of_nonneg hc]
        linarith
      _ ≤ lossStabSensitivity n c / 2 := by
        have hb := lossStab_eq_hatfm_bound j hc hD
        linarith
      _ = (n : ℝ) * (3 / 4 + c + c ^ 2 / 4) := by
        rw [lossStabSensitivity_apply, spofSensitivityBound_apply]
        ring
  have h2 : ∑ i : Fin n, |lossStabPaperQuery j c D' i| ≤
      (n : ℝ) * (3 / 4 + c + c ^ 2 / 4) := by
    calc
      ∑ i : Fin n, |lossStabPaperQuery j c D' i|
          ≤ ∑ i : Fin n, (|hatAlpha2 c (D' j i)| + |hatAlpha3 (D' j i)| +
            c ^ 2 * |spofAlpha3 (D' j i)|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [lossStabPaperQuery_apply]
        have htri1 := abs_add_le (hatAlpha2 c (D' j i) + hatAlpha3 (D' j i))
          (c ^ 2 * spofAlpha3 (D' j i))
        have htri2 := abs_add_le (hatAlpha2 c (D' j i)) (hatAlpha3 (D' j i))
        rw [abs_mul, abs_sq] at htri1
        have hc2 : |c| ^ 2 = c ^ 2 := by rw [abs_of_nonneg hc]
        linarith
      _ ≤ lossStabSensitivity n c / 2 := by
        have hb := lossStab_eq_hatfm_bound j hc hD'
        linarith
      _ = (n : ℝ) * (3 / 4 + c + c ^ 2 / 4) := by
        rw [lossStabSensitivity_apply, spofSensitivityBound_apply]
        ring
  calc
    ∑ i : Fin n, |lossStabPaperQuery j c D i - lossStabPaperQuery j c D' i|
        ≤ ∑ i : Fin n, (|lossStabPaperQuery j c D i| + |lossStabPaperQuery j c D' i|) :=
      Finset.sum_le_sum fun i _ ↦ abs_sub _ _
    _ = ∑ i : Fin n, |lossStabPaperQuery j c D i| +
        ∑ i : Fin n, |lossStabPaperQuery j c D' i| := Finset.sum_add_distrib
    _ ≤ (n : ℝ) * (3 / 4 + c + c ^ 2 / 4) + (n : ℝ) * (3 / 4 + c + c ^ 2 / 4) := add_le_add h1 h2
    _ = lossStabSensitivity n c := by
      rw [lossStabSensitivity_apply, spofSensitivityBound_apply]
      ring

/-- Global `\ell_1`-sensitivity bound for `lossStabPaperQuery j c` when `c >= 0`. -/
theorem lossStabPaperQuery_l1_sensitivity_le {m n : ℕ} (j : Fin m) {c : ℝ} (hc : 0 ≤ c) :
    l1Sensitivity (lossStabPaperQuery (n := n) j c) ≤ lossStabSensitivity n c := by
  refine l1Sensitivity_le ?_ fun D D' hD hD' _ ↦ lossStabPaperQuery_l1_diff_le j hc hD hD'
  rw [lossStabSensitivity_apply, spofSensitivityBound_apply]
  positivity

/-- Proposition 3 (PDF-ratio form): for fixed data-independent `c >= 0`, `n >= 1`, and `ε > 0`,
perturbing `lossStabPaperQuery j c` with Laplace scale `lossStabSensitivity n c / ε` satisfies
`HasPDFRatioDP ... ε`. -/
theorem prop_lossStab_pdf_ratio {m n : ℕ} (hn : 0 < n) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε)
    (j : Fin m) :
    HasPDFRatioDP
      (fun D q ↦ laplaceVecPDF (lossStabPaperQuery (n := n) j c D)
        (lossStabSensitivity n c / ε) q) ε :=
  hasPDFRatioDP_laplaceVecPDF (lossStabSensitivity_pos hn hc) hε fun _ _ hD hD' _ ↦
    lossStabPaperQuery_l1_diff_le j hc hD hD'

/-- Explicit PDF-ratio quotient inequality for Proposition 3. -/
theorem prop_lossStab_pdf_div_le_exp {m n : ℕ} (hn : 0 < n) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε)
    (j : Fin m) {D D' : Fin m → Fin n → ℝ} (hD : IsNormalizedDataset D)
    (hD' : IsNormalizedDataset D') (hAdj : HammingDistOne D D') (q : Fin n → ℝ) :
    laplaceVecPDF (lossStabPaperQuery j c D) (lossStabSensitivity n c / ε) q /
        laplaceVecPDF (lossStabPaperQuery j c D') (lossStabSensitivity n c / ε) q ≤
      Real.exp ε :=
  (prop_lossStab_pdf_ratio hn hc hε j).div_le_exp hD hD' hAdj q
    (laplaceVecPDF_pos _ (div_pos (lossStabSensitivity_pos hn hc) hε) q)

/-- Proposition 3 (measure-theoretic `ε`-DP): for fixed data-independent `c >= 0`, `n >= 1`, and
`ε > 0`, the product Laplace mechanism for `lossStabPaperQuery j c` with scale
`lossStabSensitivity n c / ε` is `(ε, 0)`-differentially private. -/
theorem prop_lossStab_isDifferentiallyPrivate {m n : ℕ} (hn : 0 < n) {c ε : ℝ} (hc : 0 ≤ c)
    (hε : 0 < ε) (j : Fin m) :
    IsDifferentiallyPrivate
      (laplaceVecMechanism (lossStabPaperQuery (n := n) j c) (lossStabSensitivity n c / ε))
      ε 0 :=
  isDifferentiallyPrivate_laplaceVecMechanism (lossStabSensitivity_pos hn hc) hε
    fun _ _ hD hD' _ ↦ lossStabPaperQuery_l1_diff_le j hc hD hD'

/-- True shifted constant-order coefficient `α_{j,i,1} + c α_{j,i,2} + c^2 α_{j,i,3}`. -/
noncomputable def trueStabAlpha1 (c x : ℝ) : ℝ :=
  spofAlpha1 + c * spofAlpha2 x + c ^ 2 * spofAlpha3 x

/-- Unfolding formula for `trueStabAlpha1`. -/
lemma trueStabAlpha1_def (c x : ℝ) :
    trueStabAlpha1 c x = spofAlpha1 + c * spofAlpha2 x + c ^ 2 * spofAlpha3 x := by rfl

/-- Evaluation lemma for `trueStabAlpha1`. -/
@[simp] lemma trueStabAlpha1_apply (c x : ℝ) :
    trueStabAlpha1 c x = spofAlpha1 + c * spofAlpha2 x + c ^ 2 * spofAlpha3 x := by rfl

/-- True shifted linear coefficient `α_{j,i,2} + 2 c α_{j,i,3}`. -/
noncomputable def trueStabAlpha2 (c x : ℝ) : ℝ :=
  spofAlpha2 x + 2 * c * spofAlpha3 x

/-- Unfolding formula for `trueStabAlpha2`. -/
lemma trueStabAlpha2_def (c x : ℝ) :
    trueStabAlpha2 c x = spofAlpha2 x + 2 * c * spofAlpha3 x := by rfl

/-- Evaluation lemma for `trueStabAlpha2`. -/
@[simp] lemma trueStabAlpha2_apply (c x : ℝ) :
    trueStabAlpha2 c x = spofAlpha2 x + 2 * c * spofAlpha3 x := by rfl

/-- Simplification of the true shifted linear coefficient:
`α_2 + 2 c α_3 = α_2 (1 - c)`. -/
lemma trueStabAlpha2_eq (c x : ℝ) : trueStabAlpha2 c x = spofAlpha2 x * (1 - c) := by
  rw [trueStabAlpha2_apply, spofAlpha2_apply, spofAlpha3_apply]
  ring

/-- True shifted non-constant query
`(α_{j,i,2} + 2 c α_{j,i,3}) + α_{j,i,3} = α_{j,i,2} (1 - c) + α_{j,i,3}`. -/
noncomputable def lossStabTrueQuery {m n : ℕ} (j : Fin m) (c : ℝ) (D : Fin m → Fin n → ℝ)
    (i : Fin n) : ℝ :=
  trueStabAlpha2 c (D j i) + spofAlpha3 (D j i)

/-- Unfolding formula for `lossStabTrueQuery`. -/
lemma lossStabTrueQuery_def {m n : ℕ} (j : Fin m) (c : ℝ) (D : Fin m → Fin n → ℝ) :
    lossStabTrueQuery j c D = fun i ↦ trueStabAlpha2 c (D j i) + spofAlpha3 (D j i) := by rfl

/-- Evaluation lemma for `lossStabTrueQuery`. -/
@[simp] lemma lossStabTrueQuery_apply {m n : ℕ} (j : Fin m) (c : ℝ) (D : Fin m → Fin n → ℝ)
    (i : Fin n) :
    lossStabTrueQuery j c D i = trueStabAlpha2 c (D j i) + spofAlpha3 (D j i) := by rfl

/-- Equivalent `α_2 (1 - c) + α_3` form of `lossStabTrueQuery`. -/
lemma lossStabTrueQuery_eq {m n : ℕ} (j : Fin m) (c : ℝ) (D : Fin m → Fin n → ℝ) (i : Fin n) :
    lossStabTrueQuery j c D i = spofAlpha2 (D j i) * (1 - c) + spofAlpha3 (D j i) := by
  rw [lossStabTrueQuery_apply, trueStabAlpha2_eq]

/-- Factored form `(1 / 2 - D j i) * (1 / 2 - c)` of `lossStabTrueQuery`. -/
lemma lossStabTrueQuery_eq_mul {m n : ℕ} (j : Fin m) (c : ℝ) (D : Fin m → Fin n → ℝ)
    (i : Fin n) : lossStabTrueQuery j c D i = (1 / 2 - D j i) * (1 / 2 - c) := by
  rw [lossStabTrueQuery_eq, spofAlpha2_apply, spofAlpha3_apply]
  ring

/-- Single-dataset coefficient magnitude bound for the true shifted non-constant query:
`∑ i, (|trueStabAlpha2 c (D j i)| + |spofAlpha3 (D j i)|) <= n * (|1 - c| / 2 + 1 / 4)`. -/
lemma lossStabTrueQuery_coeff_sum_le {m n : ℕ} (j : Fin m) (c : ℝ) {D : Fin m → Fin n → ℝ}
    (hD : IsNormalizedDataset D) :
    ∑ i : Fin n, (|trueStabAlpha2 c (D j i)| + |spofAlpha3 (D j i)|) ≤
      (n : ℝ) * (|1 - c| / 2 + 1 / 4) := by
  have hcoord : ∀ i : Fin n,
      |trueStabAlpha2 c (D j i)| + |spofAlpha3 (D j i)| ≤ |1 - c| / 2 + 1 / 4 := by
    intro i
    have hd := (isNormalizedDataset_iff D).mp hD j i
    have habs := abs_half_sub_le hd.1 hd.2
    rw [trueStabAlpha2_eq, spofAlpha2_apply, abs_mul, abs_spofAlpha3_eq]
    have h1 : |1 / 2 - D j i| * |1 - c| ≤ (1 / 2) * |1 - c| :=
      mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    linarith
  calc
    ∑ i : Fin n, (|trueStabAlpha2 c (D j i)| + |spofAlpha3 (D j i)|)
        ≤ ∑ _i : Fin n, (|1 - c| / 2 + 1 / 4) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (n : ℝ) * (|1 - c| / 2 + 1 / 4) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring

/-- Pairwise `\ell_1`-difference bounds for `lossStabTrueQuery j c`: sharp bound
`n * |1 / 2 - c|`, triangle-inequality bound `2 * n * (|1 - c| / 2 + 1 / 4)`, and for `c >= 0`
also `lossStabSensitivity n c`. -/
theorem lossStabTrueQuery_l1_diff_le {m n : ℕ} (j : Fin m) (c : ℝ)
    {D D' : Fin m → Fin n → ℝ} (hD : IsNormalizedDataset D) (hD' : IsNormalizedDataset D') :
    ∑ i : Fin n, |lossStabTrueQuery j c D i - lossStabTrueQuery j c D' i| ≤
        (n : ℝ) * |1 / 2 - c| ∧
      ∑ i : Fin n, |lossStabTrueQuery j c D i - lossStabTrueQuery j c D' i| ≤
        2 * (n : ℝ) * (|1 - c| / 2 + 1 / 4) := by
  have hcoord : ∀ i : Fin n,
      |lossStabTrueQuery j c D i - lossStabTrueQuery j c D' i| ≤ |1 / 2 - c| := by
    intro i
    have hd := (isNormalizedDataset_iff D).mp hD j i
    have hd' := (isNormalizedDataset_iff D').mp hD' j i
    rw [lossStabTrueQuery_eq_mul, lossStabTrueQuery_eq_mul]
    have hfac : (1 / 2 - D j i) * (1 / 2 - c) - (1 / 2 - D' j i) * (1 / 2 - c) =
        (D' j i - D j i) * (1 / 2 - c) := by ring
    rw [hfac, abs_mul]
    have hdiff : |D' j i - D j i| ≤ 1 := abs_le.mpr ⟨by linarith [hd.2, hd'.1],
      by linarith [hd.1, hd'.2]⟩
    calc
      |D' j i - D j i| * |1 / 2 - c| ≤ 1 * |1 / 2 - c| :=
        mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
      _ = |1 / 2 - c| := one_mul _
  have h1 : ∑ i : Fin n, |lossStabTrueQuery j c D i - lossStabTrueQuery j c D' i| ≤
      (n : ℝ) * |1 / 2 - c| := by
    calc
      ∑ i : Fin n, |lossStabTrueQuery j c D i - lossStabTrueQuery j c D' i|
          ≤ ∑ _i : Fin n, |1 / 2 - c| := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (n : ℝ) * |1 / 2 - c| := by simp [Finset.sum_const, nsmul_eq_mul]
  have htri : |1 / 2 - c| ≤ 2 * (|1 - c| / 2 + 1 / 4) := by
    have h12 : |(1 : ℝ) - c - 1 / 2| ≤ |1 - c| + |(1 / 2 : ℝ)| := abs_sub (1 - c) (1 / 2)
    rw [show (1 : ℝ) - c - 1 / 2 = 1 / 2 - c by ring] at h12
    norm_num at h12
    linarith
  have h2 : (n : ℝ) * |1 / 2 - c| ≤ 2 * (n : ℝ) * (|1 - c| / 2 + 1 / 4) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc
      (n : ℝ) * |1 / 2 - c| ≤ (n : ℝ) * (2 * (|1 - c| / 2 + 1 / 4)) :=
        mul_le_mul_of_nonneg_left htri hn0
      _ = 2 * (n : ℝ) * (|1 - c| / 2 + 1 / 4) := by ring
  exact ⟨h1, h1.trans h2⟩

/-- Comparison between the true shifted query bound and `lossStabSensitivity n c` for `c >= 0`. -/
lemma trueQuery_bound_le_lossStabSensitivity (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    2 * (n : ℝ) * (|1 - c| / 2 + 1 / 4) ≤ lossStabSensitivity n c := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1c : |1 - c| ≤ 1 + c := by
    have := abs_sub (1 : ℝ) c
    simpa [abs_of_nonneg hc] using this
  have hcore : 2 * (|1 - c| / 2 + 1 / 4) ≤ 3 / 2 + c * (c / 2 + 2) := by
    have hsq : 0 ≤ c ^ 2 / 2 := by positivity
    linarith
  calc
    2 * (n : ℝ) * (|1 - c| / 2 + 1 / 4) = (n : ℝ) * (2 * (|1 - c| / 2 + 1 / 4)) := by ring
    _ ≤ (n : ℝ) * (3 / 2 + c * (c / 2 + 2)) := mul_le_mul_of_nonneg_left hcore hn0
    _ = lossStabSensitivity n c := by
      rw [lossStabSensitivity_apply, spofSensitivityBound_apply]
      ring

/-- Global `\ell_1`-sensitivity bounds for `lossStabTrueQuery j c`. -/
theorem lossStabTrueQuery_l1_sensitivity_le {m n : ℕ} (j : Fin m) (c : ℝ) :
    l1Sensitivity (lossStabTrueQuery (n := n) j c) ≤ (n : ℝ) * |1 / 2 - c| ∧
      l1Sensitivity (lossStabTrueQuery (n := n) j c) ≤
        2 * (n : ℝ) * (|1 - c| / 2 + 1 / 4) := by
  refine ⟨l1Sensitivity_le (by positivity) fun D D' hD hD' _ ↦
      (lossStabTrueQuery_l1_diff_le j c hD hD').1,
    l1Sensitivity_le (by positivity) fun D D' hD hD' _ ↦
      (lossStabTrueQuery_l1_diff_le j c hD hD').2⟩

/-- When `c >= 0`, `l1Sensitivity (lossStabTrueQuery j c) ≤ lossStabSensitivity n c`. -/
lemma lossStabTrueQuery_l1_sensitivity_le_hat {m n : ℕ} (j : Fin m) {c : ℝ} (hc : 0 ≤ c) :
    l1Sensitivity (lossStabTrueQuery (n := n) j c) ≤ lossStabSensitivity n c :=
  (lossStabTrueQuery_l1_sensitivity_le j c).2.trans (trueQuery_bound_le_lossStabSensitivity n hc)

/-- PDF-ratio `ε`-DP guarantee for `lossStabTrueQuery j c` at scale
`lossStabSensitivity n c / ε` when `c >= 0`. -/
theorem lossStabTrueQuery_pdf_ratio {m n : ℕ} (hn : 0 < n) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε)
    (j : Fin m) :
    HasPDFRatioDP
      (fun D q ↦ laplaceVecPDF (lossStabTrueQuery (n := n) j c D)
        (lossStabSensitivity n c / ε) q) ε :=
  hasPDFRatioDP_laplaceVecPDF (lossStabSensitivity_pos hn hc) hε fun _ _ hD hD' _ ↦
    (lossStabTrueQuery_l1_diff_le j c hD hD').2.trans
      (trueQuery_bound_le_lossStabSensitivity n hc)

/-- Measure-theoretic `ε`-DP guarantee for `lossStabTrueQuery j c` at scale
`lossStabSensitivity n c / ε` when `c >= 0`. -/
theorem lossStabTrueQuery_isDifferentiallyPrivate {m n : ℕ} (hn : 0 < n) {c ε : ℝ} (hc : 0 ≤ c)
    (hε : 0 < ε) (j : Fin m) :
    IsDifferentiallyPrivate
      (laplaceVecMechanism (lossStabTrueQuery (n := n) j c) (lossStabSensitivity n c / ε))
      ε 0 :=
  isDifferentiallyPrivate_laplaceVecMechanism (lossStabSensitivity_pos hn hc) hε
    fun _ _ hD hD' _ ↦
      (lossStabTrueQuery_l1_diff_le j c hD hD').2.trans
        (trueQuery_bound_le_lossStabSensitivity n hc)

/-- Unconditional measure-theoretic `ε`-DP guarantee for `lossStabTrueQuery j c` at its
coefficient-derived scale `2 * n * (|1 - c| / 2 + 1 / 4) / ε` for arbitrary `c : ℝ`. -/
theorem lossStabTrueQuery_isDifferentiallyPrivate_tight {m n : ℕ} (hn : 0 < n) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) (j : Fin m) :
    IsDifferentiallyPrivate
      (laplaceVecMechanism (lossStabTrueQuery (n := n) j c)
        (2 * (n : ℝ) * (|1 - c| / 2 + 1 / 4) / ε)) ε 0 := by
  have hΔ : 0 < 2 * (n : ℝ) * (|1 - c| / 2 + 1 / 4) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpos : 0 < |1 - c| / 2 + 1 / 4 := by linarith [abs_nonneg (1 - c)]
    positivity
  exact isDifferentiallyPrivate_laplaceVecMechanism hΔ hε fun _ _ hD hD' _ ↦
    (lossStabTrueQuery_l1_diff_le j c hD hD').2

end LossStabilizationDP

/-! ### Errata for negative `c` and data-dependent `c(x_j)` -/

section LossStabilizationErrata

/-- Erratum for negative `c`: at `c = -2`, `lossStabSensitivity n (-2) = -n / 2 < 0` for all
`n >= 1`. -/
theorem erratum_lossStab_negative_c {n : ℕ} (hn : 0 < n) :
    lossStabSensitivity n (-2) = -(n : ℝ) / 2 ∧ lossStabSensitivity n (-2) < 0 := by
  have heq : lossStabSensitivity n (-2) = -(n : ℝ) / 2 := by
    rw [lossStabSensitivity_apply, spofSensitivityBound_apply]
    ring
  have hneg : lossStabSensitivity n (-2) < 0 := by
    rw [heq]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    linarith
  exact ⟨heq, hneg⟩

/-- More generally, `lossStabSensitivity n c < 0` on the entire open interval `(-3, -1)` when
`n >= 1`. -/
lemma lossStabSensitivity_neg_of_Ioo {n : ℕ} (hn : 0 < n) {c : ℝ} (hc1 : -3 < c)
    (hc2 : c < -1) : lossStabSensitivity n c < 0 := by
  rw [lossStabSensitivity_apply, spofSensitivityBound_apply]
  have hfac : 3 * (n : ℝ) / 2 + (n : ℝ) * c * (c / 2 + 2) =
      (n : ℝ) * ((c + 1) * (c + 3)) / 2 := by ring
  rw [hfac]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprod : (c + 1) * (c + 3) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  nlinarith

/-- Exact formula for the ratio of two product Laplace PDFs with distinct positive scales
`d₁, d₂ > 0`. -/
lemma laplaceVecPDF_div_distinct_scale_eq {n : ℕ} (μ₁ μ₂ : Fin n → ℝ) {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (q : Fin n → ℝ) :
    laplaceVecPDF μ₁ d₁ q / laplaceVecPDF μ₂ d₂ q =
      (d₂ / d₁) ^ n * Real.exp (∑ i : Fin n, (|q i - μ₂ i| / d₂ - |q i - μ₁ i| / d₁)) := by
  simp only [laplaceVecPDF_apply]
  rw [← Finset.prod_div_distrib, Real.exp_sum]
  have hpow : (d₂ / d₁) ^ n = ∏ _i : Fin n, (d₂ / d₁) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.laplacePDFReal_of_pos hd₁,
    TauCeti.Probability.laplacePDFReal_of_pos hd₂, mul_div_mul_comm, ← Real.exp_sub]
  have h1 : 2 * d₁ ≠ 0 := by positivity
  have h2 : 2 * d₂ ≠ 0 := by positivity
  have hcoef : (2 * d₁)⁻¹ / (2 * d₂)⁻¹ = d₂ / d₁ := by
    field_simp [h1, h2]
  rw [hcoef]
  congr 2
  ring

/-- Whenever `0 < d₂ < d₁` and `n >= 1`, the distinct-scale Laplace PDF ratio tends to `+∞` along
the ray `q = Function.update μ₁ ⟨0, hn⟩ t` as `t -> +∞`. -/
lemma laplaceVecPDF_ratio_tendsto_atTop_of_scale_lt {n : ℕ} (hn : 0 < n) (μ₁ μ₂ : Fin n → ℝ)
    {d₁ d₂ : ℝ} (hd₂ : 0 < d₂) (hd : d₂ < d₁) :
    let i0 : Fin n := ⟨0, hn⟩
    Tendsto (fun t : ℝ ↦
        laplaceVecPDF μ₁ d₁ (Function.update μ₁ i0 t) /
          laplaceVecPDF μ₂ d₂ (Function.update μ₁ i0 t))
      atTop atTop := by
  intro i0
  have hd₁ : 0 < d₁ := lt_trans hd₂ hd
  have hinv_pos : 0 < 1 / d₂ - 1 / d₁ := sub_pos.mpr (one_div_lt_one_div_of_lt hd₂ hd)
  have hlin : Tendsto (fun t : ℝ ↦ t * (1 / d₂ - 1 / d₁) + (μ₁ i0 / d₁ - μ₂ i0 / d₂))
      atTop atTop :=
    (Tendsto.atTop_mul_const hinv_pos tendsto_id).atTop_add tendsto_const_nhds
  have hexp_ev : ∀ᶠ t in atTop,
      Real.exp (t * (1 / d₂ - 1 / d₁) + (μ₁ i0 / d₁ - μ₂ i0 / d₂)) ≤
        Real.exp (∑ i : Fin n,
          (|Function.update μ₁ i0 t i - μ₂ i| / d₂ -
            |Function.update μ₁ i0 t i - μ₁ i| / d₁)) := by
    filter_upwards [eventually_ge_atTop (max (μ₁ i0) (μ₂ i0))] with t ht
    have ht1 : μ₁ i0 ≤ t := le_trans (le_max_left _ _) ht
    have ht2 : μ₂ i0 ≤ t := le_trans (le_max_right _ _) ht
    rw [Real.exp_le_exp]
    have hsum_split :
        ∑ i : Fin n, (|Function.update μ₁ i0 t i - μ₂ i| / d₂ -
            |Function.update μ₁ i0 t i - μ₁ i| / d₁) =
          (|t - μ₂ i0| / d₂ - |t - μ₁ i0| / d₁) +
            ∑ i ∈ Finset.univ.erase i0,
              (|Function.update μ₁ i0 t i - μ₂ i| / d₂ -
                |Function.update μ₁ i0 t i - μ₁ i| / d₁) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      simp only [Function.update_self]
    have hi0_eq : |t - μ₂ i0| / d₂ - |t - μ₁ i0| / d₁ =
        t * (1 / d₂ - 1 / d₁) + (μ₁ i0 / d₁ - μ₂ i0 / d₂) := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht2), abs_of_nonneg (sub_nonneg.mpr ht1)]
      ring
    have hrest_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase i0,
        (|Function.update μ₁ i0 t i - μ₂ i| / d₂ -
          |Function.update μ₁ i0 t i - μ₁ i| / d₁) := by
      refine Finset.sum_nonneg fun i hi ↦ ?_
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      rw [Function.update_of_ne hne, sub_self, abs_zero, zero_div, sub_zero]
      exact div_nonneg (abs_nonneg _) hd₂.le
    linarith
  have hexp_tend : Tendsto (fun t : ℝ ↦ Real.exp (∑ i : Fin n,
      (|Function.update μ₁ i0 t i - μ₂ i| / d₂ -
        |Function.update μ₁ i0 t i - μ₁ i| / d₁))) atTop atTop :=
    tendsto_atTop_mono' atTop hexp_ev (Real.tendsto_exp_atTop.comp hlin)
  have hcoef : 0 < (d₂ / d₁) ^ n := pow_pos (div_pos hd₂ hd₁) n
  have hfull := Tendsto.const_mul_atTop hcoef hexp_tend
  refine hfull.congr fun t ↦ ?_
  exact (laplaceVecPDF_div_distinct_scale_eq μ₁ μ₂ hd₁ hd₂ (Function.update μ₁ i0 t)).symm

/-- Whenever `0 < d₂ < d₁` and `n >= 1`, the distinct-scale Laplace PDF ratio exceeds every
real threshold `B`. -/
lemma laplaceVecPDF_ratio_unbounded_of_scale_lt {n : ℕ} (hn : 0 < n) (μ₁ μ₂ : Fin n → ℝ)
    {d₁ d₂ : ℝ} (hd₂ : 0 < d₂) (hd : d₂ < d₁) (B : ℝ) :
    ∃ q : Fin n → ℝ, B < laplaceVecPDF μ₁ d₁ q / laplaceVecPDF μ₂ d₂ q := by
  have htend := laplaceVecPDF_ratio_tendsto_atTop_of_scale_lt hn μ₁ μ₂ hd₂ hd
  obtain ⟨t, ht⟩ := (tendsto_atTop.mp htend (B + 1)).exists
  exact ⟨Function.update μ₁ ⟨0, hn⟩ t, by linarith⟩

/-- Abstract data-dependent stabilization failure: if two neighboring normalized datasets `D, D'`
yield `0 <= c(D') < c(D)` (or more generally `0 <= c(D), 0 <= c(D')` and `c(D) ≠ c(D')`), then
using `lossStabSensitivity n (c X) / ε` as the Laplace noise scale breaks `HasPDFRatioDP` for
every `n >= 1` and `ε > 0`. -/
theorem data_dependent_laplaceVecPDF_unbounded {m n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (query : (Fin m → Fin n → ℝ) → Fin n → ℝ) (c : (Fin m → Fin n → ℝ) → ℝ)
    {D D' : Fin m → Fin n → ℝ} (hD : IsNormalizedDataset D) (hD' : IsNormalizedDataset D')
    (hAdj : HammingDistOne D D') (hcD : 0 ≤ c D) (hcD' : 0 ≤ c D')
    (hne : lossStabSensitivity n (c D) ≠ lossStabSensitivity n (c D')) :
    ¬ HasPDFRatioDP (fun X q ↦
      laplaceVecPDF (query X) (lossStabSensitivity n (c X) / ε) q) ε := by
  intro hDP
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd₁ : 0 < lossStabSensitivity n (c D) / ε :=
      div_pos (lossStabSensitivity_pos hn hcD) hε
    have hd₂ : 0 < lossStabSensitivity n (c D') / ε :=
      div_pos (lossStabSensitivity_pos hn hcD') hε
    have hd : lossStabSensitivity n (c D) / ε < lossStabSensitivity n (c D') / ε :=
      div_lt_div_of_pos_right hlt hε
    obtain ⟨q, hq⟩ := laplaceVecPDF_ratio_unbounded_of_scale_lt hn (query D') (query D)
      hd₁ hd (Real.exp ε)
    have hle := hDP.div_le_exp hD' hD hAdj.symm q (laplaceVecPDF_pos _ hd₁ q)
    linarith
  · have hd₁ : 0 < lossStabSensitivity n (c D) / ε :=
      div_pos (lossStabSensitivity_pos hn hcD) hε
    have hd₂ : 0 < lossStabSensitivity n (c D') / ε :=
      div_pos (lossStabSensitivity_pos hn hcD') hε
    have hd : lossStabSensitivity n (c D') / ε < lossStabSensitivity n (c D) / ε :=
      div_lt_div_of_pos_right hgt hε
    obtain ⟨q, hq⟩ := laplaceVecPDF_ratio_unbounded_of_scale_lt hn (query D) (query D')
      hd₂ hd (Real.exp ε)
    have hle := hDP.div_le_exp hD hD' hAdj q (laplaceVecPDF_pos _ hd₂ q)
    linarith

/-- Erratum for data-dependent `c(x_j)`: taking `c(D) = c_j^T h_j(x_j)` with constant vector
`c_j = (1, ..., 1)` produces neighboring normalized datasets `D, D'` with `0 < c(D') < c(D)` on
which the data-dependent-scale Laplace PDF ratio blows up to `+∞` as `q_0 -> +∞` and violates
`HasPDFRatioDP` for every `ε > 0`. -/
theorem erratum_lossStab_data_dependent_c_fails_dp {m n l : ℕ} (hn : 0 < n) (hl : 0 < l)
    {ε : ℝ} (hε : 0 < ε) (j : Fin m) :
    let W : Fin m → Matrix (Fin n) (Fin l) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let c : (Fin m → Fin n → ℝ) → ℝ := fun D ↦ dataDepStabScalar W (fun _ ↦ 1) D j
    (∃ D D' : Fin m → Fin n → ℝ, IsNormalizedDataset D ∧ IsNormalizedDataset D' ∧
        HammingDistOne D D' ∧ 0 ≤ c D' ∧ c D' < c D ∧
        Tendsto (fun t : ℝ ↦
            laplaceVecPDF (lossStabPaperQuery j (c D) D) (lossStabSensitivity n (c D) / ε)
              (Function.update (lossStabPaperQuery j (c D) D) ⟨0, hn⟩ t) /
            laplaceVecPDF (lossStabPaperQuery j (c D') D') (lossStabSensitivity n (c D') / ε)
              (Function.update (lossStabPaperQuery j (c D) D) ⟨0, hn⟩ t))
          atTop atTop ∧
        ∀ B : ℝ, ∃ q : Fin n → ℝ,
          B < laplaceVecPDF (lossStabPaperQuery j (c D) D) (lossStabSensitivity n (c D) / ε) q /
            laplaceVecPDF (lossStabPaperQuery j (c D') D')
              (lossStabSensitivity n (c D') / ε) q) ∧
      ¬ HasPDFRatioDP (fun D q ↦
        laplaceVecPDF (lossStabPaperQuery (n := n) j (c D) D)
          (lossStabSensitivity n (c D) / ε) q) ε := by
  intro W c
  obtain ⟨hD, hD', hAdj, hcD'_pos, hc_lt⟩ := dataDepStabScalar_depends_on_dataset hn hl j
  let D : Fin m → Fin n → ℝ := fun _ _ ↦ 1
  let D' : Fin m → Fin n → ℝ := Function.update D j (fun _ ↦ 0)
  have hcD'_nonneg : 0 ≤ c D' := hcD'_pos.le
  have hcD_nonneg : 0 ≤ c D := le_trans hcD'_nonneg hc_lt.le
  have hΔ_lt : lossStabSensitivity n (c D') < lossStabSensitivity n (c D) :=
    lossStabSensitivity_strictMono hn hcD'_nonneg hc_lt
  have hd₂ : 0 < lossStabSensitivity n (c D') / ε :=
    div_pos (lossStabSensitivity_pos hn hcD'_nonneg) hε
  have hd_lt : lossStabSensitivity n (c D') / ε < lossStabSensitivity n (c D) / ε :=
    div_lt_div_of_pos_right hΔ_lt hε
  have htend := laplaceVecPDF_ratio_tendsto_atTop_of_scale_lt hn
    (lossStabPaperQuery j (c D) D) (lossStabPaperQuery j (c D') D') hd₂ hd_lt
  have hunb : ∀ B : ℝ, ∃ q : Fin n → ℝ,
      B < laplaceVecPDF (lossStabPaperQuery j (c D) D) (lossStabSensitivity n (c D) / ε) q /
        laplaceVecPDF (lossStabPaperQuery j (c D') D')
          (lossStabSensitivity n (c D') / ε) q :=
    fun B ↦ laplaceVecPDF_ratio_unbounded_of_scale_lt hn
      (lossStabPaperQuery j (c D) D) (lossStabPaperQuery j (c D') D') hd₂ hd_lt B
  refine ⟨⟨D, D', hD, hD', hAdj, hcD'_nonneg, hc_lt, htend, hunb⟩, ?_⟩
  exact data_dependent_laplaceVecPDF_unbounded hn hε
    (fun X ↦ lossStabPaperQuery j (c X) X) c hD hD' hAdj hcD_nonneg hcD'_nonneg hΔ_lt.ne'

private lemma laplacePiMeasure_distinct_scale_fails_approxIndist {n : ℕ} (hn : 0 < n)
    (μ₁ μ₂ : Fin n → ℝ) {d₁ d₂ : ℝ} (hd₂ : 0 < d₂) (hd : d₂ < d₁) (ε : ℝ) :
    ¬ IsApproxIndistinguishable ε 0 (laplacePiMeasure μ₁ d₁) (laplacePiMeasure μ₂ d₂) := by
  intro hInd
  have hd₁ : 0 < d₁ := lt_trans hd₂ hd
  let i0 : Fin n := ⟨0, hn⟩
  have hinv_pos : 0 < 1 / d₂ - 1 / d₁ := sub_pos.mpr (one_div_lt_one_div_of_lt hd₂ hd)
  let t : ℝ := max (max (μ₁ i0) (μ₂ i0))
    ((ε + 1 - (μ₁ i0 / d₁ - μ₂ i0 / d₂)) / (1 / d₂ - 1 / d₁))
  have ht1 : μ₁ i0 ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
  have ht2 : μ₂ i0 ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
  have ht_lin : ε + 1 ≤ t * (1 / d₂ - 1 / d₁) + (μ₁ i0 / d₁ - μ₂ i0 / d₂) := by
    have hle : (ε + 1 - (μ₁ i0 / d₁ - μ₂ i0 / d₂)) / (1 / d₂ - 1 / d₁) ≤ t := le_max_right _ _
    have hmul := (div_le_iff₀ hinv_pos).mp hle
    linarith
  let Scoord : Fin n → Set ℝ := Function.update (fun _ ↦ Set.univ) i0 (Set.Ioi t)
  let E : Set (Fin n → ℝ) := Set.univ.pi Scoord
  have hEm : MeasurableSet E := by
    refine MeasurableSet.univ_pi fun i ↦ ?_
    by_cases hi : i = i0
    · subst hi; simp [Scoord, measurableSet_Ioi]
    · simp [Scoord, hi, MeasurableSet.univ]
  have hreal1 : (laplacePiMeasure μ₁ d₁).real E = Real.exp (-(t - μ₁ i0) / d₁) / 2 := by
    have _ : ∀ i, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (μ₁ i) d₁) :=
      fun i ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hd₁ (μ₁ i)
    rw [measureReal_def, InformationTheory.laplacePiMeasure_pi, ENNReal.toReal_prod]
    have hprod : (∏ i : Fin n, (TauCeti.Probability.laplaceMeasure (μ₁ i) d₁ (Scoord i)).toReal) =
        (TauCeti.Probability.laplaceMeasure (μ₁ i0) d₁ (Set.Ioi t)).toReal := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
      have hother : ∏ i ∈ Finset.univ.erase i0,
          (TauCeti.Probability.laplaceMeasure (μ₁ i) d₁ (Scoord i)).toReal = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        simp [Scoord, hne, measure_univ]
      rw [hother, mul_one, show Scoord i0 = Set.Ioi t from Function.update_self _ _ _]
    rw [hprod, ← measureReal_def, TauCeti.Probability.measureReal_Ioi_laplaceMeasure hd₁ ht1]
  have hreal2 : (laplacePiMeasure μ₂ d₂).real E = Real.exp (-(t - μ₂ i0) / d₂) / 2 := by
    have _ : ∀ i, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (μ₂ i) d₂) :=
      fun i ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hd₂ (μ₂ i)
    rw [measureReal_def, InformationTheory.laplacePiMeasure_pi, ENNReal.toReal_prod]
    have hprod : (∏ i : Fin n, (TauCeti.Probability.laplaceMeasure (μ₂ i) d₂ (Scoord i)).toReal) =
        (TauCeti.Probability.laplaceMeasure (μ₂ i0) d₂ (Set.Ioi t)).toReal := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
      have hother : ∏ i ∈ Finset.univ.erase i0,
          (TauCeti.Probability.laplaceMeasure (μ₂ i) d₂ (Scoord i)).toReal = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        simp [Scoord, hne, measure_univ]
      rw [hother, mul_one, show Scoord i0 = Set.Ioi t from Function.update_self _ _ _]
    rw [hprod, ← measureReal_def, TauCeti.Probability.measureReal_Ioi_laplaceMeasure hd₂ ht2]
  have hle := (hInd.approxIndistinguishableReal hEm).1
  rw [hreal1, hreal2, add_zero] at hle
  have hpos2 : 0 < Real.exp (-(t - μ₂ i0) / d₂) / 2 := by positivity
  have hdiv : Real.exp (-(t - μ₁ i0) / d₁) / Real.exp (-(t - μ₂ i0) / d₂) ≤ Real.exp ε := by
    have hle' : Real.exp (-(t - μ₁ i0) / d₁) / 2 ≤
        Real.exp ε * (Real.exp (-(t - μ₂ i0) / d₂) / 2) := hle
    have hq : (Real.exp (-(t - μ₁ i0) / d₁) / 2) / (Real.exp (-(t - μ₂ i0) / d₂) / 2) =
        Real.exp (-(t - μ₁ i0) / d₁) / Real.exp (-(t - μ₂ i0) / d₂) := by ring
    rw [← hq]
    exact (div_le_iff₀ hpos2).mpr hle'
  rw [← Real.exp_sub, Real.exp_le_exp] at hdiv
  have hexp_eq : -(t - μ₁ i0) / d₁ - -(t - μ₂ i0) / d₂ =
      t * (1 / d₂ - 1 / d₁) + (μ₁ i0 / d₁ - μ₂ i0 / d₂) := by ring
  linarith

/-- Measure-theoretic refutation of data-dependent loss stabilization: using
`c(D) = c_j^T h_j(x_j)` to choose the Laplace scale `lossStabSensitivity n (c D) / ε` fails
`IsDifferentiallyPrivate` for every `m, n, l >= 1` and `ε > 0`. -/
theorem erratum_lossStab_data_dependent_c_fails_isDifferentiallyPrivate {m n l : ℕ} (hn : 0 < n)
    (hl : 0 < l) {ε : ℝ} (hε : 0 < ε) (j : Fin m) :
    let W : Fin m → Matrix (Fin n) (Fin l) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let c : (Fin m → Fin n → ℝ) → ℝ := fun D ↦ dataDepStabScalar W (fun _ ↦ 1) D j
    ¬ IsDifferentiallyPrivate (fun X : Fin m → NormalizedUserVec n ↦
        InformationTheory.laplacePiMeasure
          (lossStabPaperQuery (n := n) j (c (normalizedToRealDataset X))
            (normalizedToRealDataset X))
          (lossStabSensitivity n (c (normalizedToRealDataset X)) / ε))
      ε 0 := by
  intro W c hDP
  obtain ⟨hD, hD', hAdj, hcD'_pos, hc_lt⟩ := dataDepStabScalar_depends_on_dataset hn hl j
  let D₀ : Fin m → Fin n → ℝ := fun _ _ ↦ 1
  let D₀' : Fin m → Fin n → ℝ := Function.update D₀ j (fun _ ↦ 0)
  let D : Fin m → NormalizedUserVec n := fun r ↦ ⟨D₀ r, (isNormalizedDataset_iff D₀).mp hD r⟩
  let D' : Fin m → NormalizedUserVec n := fun r ↦ ⟨D₀' r, (isNormalizedDataset_iff D₀').mp hD' r⟩
  have hAdjN : AdjacentDatasets D D' := by
    rw [InformationTheory.adjacentDatasets_iff]
    refine ⟨j, fun r hr ↦ ?_⟩
    ext i
    simp [D, D', D₀', hr]
  have hnormD : normalizedToRealDataset D = D₀ := by ext r i; simp [D]
  have hnormD' : normalizedToRealDataset D' = D₀' := by ext r i; simp [D']
  have hcD'_nonneg : 0 ≤ c D₀' := hcD'_pos.le
  have hΔ_lt : lossStabSensitivity n (c D₀') < lossStabSensitivity n (c D₀) :=
    lossStabSensitivity_strictMono hn hcD'_nonneg hc_lt
  have hd₂ : 0 < lossStabSensitivity n (c D₀') / ε :=
    div_pos (lossStabSensitivity_pos hn hcD'_nonneg) hε
  have hd_lt : lossStabSensitivity n (c D₀') / ε < lossStabSensitivity n (c D₀) / ε :=
    div_lt_div_of_pos_right hΔ_lt hε
  have hInd := (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp hDP D D' hAdjN
  rw [hnormD, hnormD'] at hInd
  exact laplacePiMeasure_distinct_scale_fails_approxIndist hn
    (lossStabPaperQuery j (c D₀) D₀) (lossStabPaperQuery j (c D₀') D₀') hd₂ hd_lt ε hInd

end LossStabilizationErrata

end Papers.arxiv_2508_15523
