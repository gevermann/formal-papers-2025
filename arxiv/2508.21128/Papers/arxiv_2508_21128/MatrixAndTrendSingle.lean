module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyin Zhang, Florian Pein, Idris A. Eckley,
   "Detection of collective and point anomalies in the presence of trend and seasonality",
   arXiv:2508.21128 (v1), https://arxiv.org/abs/2508.21128. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21128.Model
public import Papers.arxiv_2508_21128.VarianceAndDiff
public import Papers.arxiv_2508_21128.SamplingAndDeterminant

import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Positivity

/-!
# Gram Matrix Determinant, Fitted Operator Trace, and Single-Sample Trend Estimation

Formalization of Lemma 4, Lemma 8, and
Lemma 9 of `arXiv:2508.21128v1` (Sections 8.3–8.4) under
standard Lean axioms, together with the uniform-in-`(l, mk, β, W)` trend estimation bounds
needed for uniform noise and cost bounds.

## Main declarations

- `Papers.arxiv_2508_21128.vandermondeGapConst`,
  `Papers.arxiv_2508_21128.vandermondeHalfGapConst`,
  `Papers.arxiv_2508_21128.detConstSettingA`, `Papers.arxiv_2508_21128.detConstSettingB`,
  `Papers.arxiv_2508_21128.lemma_determinant_settingA_bound`,
  `Papers.arxiv_2508_21128.isUnit_det_gramMatrix_restrictedDesign_trend`,
  `Papers.arxiv_2508_21128.lemma_determinant_settingA`,
  `Papers.arxiv_2508_21128.lemma_determinant_settingB_bound`,
  `Papers.arxiv_2508_21128.isUnit_det_gramMatrix_restrictedDesign_diff`,
  `Papers.arxiv_2508_21128.lemma_determinant_settingB`: Gram determinant lower bounds
  (Lemma 4) for polynomial trend and lag-differenced design matrices.
- `Papers.arxiv_2508_21128.olsHatOp`,
  `Papers.arxiv_2508_21128.olsHatOp_mulVec_eq_l2TrendEstimate`,
  `Papers.arxiv_2508_21128.olsHatOp_transpose_mul_self`,
  `Papers.arxiv_2508_21128.abs_adjugate_apply_le`,
  `Papers.arxiv_2508_21128.traceConstSettingA`, `Papers.arxiv_2508_21128.traceConstSettingB`,
  `Papers.arxiv_2508_21128.lemma_trace_settingA_bound`,
  `Papers.arxiv_2508_21128.sum_sq_olsHatOp_settingA_le`,
  `Papers.arxiv_2508_21128.lemma_trace_settingA`,
  `Papers.arxiv_2508_21128.lemma_trace_settingB_bound`,
  `Papers.arxiv_2508_21128.sum_sq_olsHatOp_settingB_le`,
  `Papers.arxiv_2508_21128.lemma_trace_settingB`: fitted-operator trace bounds (Lemma 8).
- `Papers.arxiv_2508_21128.l2TrendEstimate_sub_trend_eq`,
  `Papers.arxiv_2508_21128.sum_sq_l2TrendEstimate_sub_trend_le`,
  `Papers.arxiv_2508_21128.trendErrorConstSettingA`,
  `Papers.arxiv_2508_21128.trendErrorConstSettingB`,
  `Papers.arxiv_2508_21128.lemma_trendEstimation_settingA_bound`,
  `Papers.arxiv_2508_21128.lemma_trendEstimation_settingA`,
  `Papers.arxiv_2508_21128.lemma_trendEstimation_settingB_bound`,
  `Papers.arxiv_2508_21128.lemma_trendEstimation_settingB`,
  `Papers.arxiv_2508_21128.lemma_trendEstimation_uniform_settingA`,
  `Papers.arxiv_2508_21128.lemma_trendEstimation_uniform_settingB`: single-sample and
  uniform trend estimation concentration bounds (Lemma 9).
-/

public section

namespace Papers.arxiv_2508_21128

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### Part 1: Gram Matrix Determinant Lower Bounds (`Lemma 4`) -/

section DeterminantBounds

private def segIdx (B rQ : ℕ) (l : Bool) (mk : Fin (rQ + 1) → Fin B) (k : Fin (rQ + 1)) :
    Fin (B * 2 * (rQ + 1)) :=
  ⟨(2 * k.1 + if l then 1 else 0) * B + (mk k).1, by
    have hk : k.1 < rQ + 1 := k.2
    have hm : (mk k).1 < B := (mk k).2
    by_cases hl : l <;> simp [hl] <;> nlinarith⟩

private abbrev SubsegPick (m B rQ : ℕ) (l : Bool) (mk : Fin (rQ + 1) → Fin B) : Type :=
  (k : Fin (rQ + 1)) → subsegment m B rQ (segIdx B rQ l mk k)

private lemma segIdx_mem_samplingUnion {m B rQ : ℕ} (l : Bool) (mk : Fin (rQ + 1) → Fin B)
    (k : Fin (rQ + 1)) {i : Fin m} (hi : i ∈ subsegment m B rQ (segIdx B rQ l mk k)) :
    i ∈ samplingUnion m B rQ l mk :=
  (mem_samplingUnion m B rQ l mk i).mpr ⟨k, (segIdx B rQ l mk k).2, hi⟩

private def pickOrderEmb {m B rQ : ℕ} (hB : 0 < B) (l : Bool) (mk : Fin (rQ + 1) → Fin B)
    (p : SubsegPick m B rQ l mk) : Fin (rQ + 1) ↪o samplingUnion m B rQ l mk :=
  OrderEmbedding.ofStrictMono
    (fun k ↦ ⟨(p k).1, segIdx_mem_samplingUnion l mk k (p k).2⟩)
    (fun k₁ k₂ hk ↦ by
      change (p k₁).1 < (p k₂).1
      rw [← Fin.val_fin_lt, ← Nat.cast_lt (α := ℝ)]
      have hgap := subsegment_endpoint_gap_strict hB l hk (mk k₁) (mk k₂)
        (rfl : (segIdx B rQ l mk k₁).1 = _) (rfl : (segIdx B rQ l mk k₂).1 = _)
        (p k₁).2 (p k₂).2
      have hnonneg : (0 : ℝ) ≤ (m : ℝ) / ((2 * (rQ + 1) : ℕ) : ℝ) := by positivity
      linarith)

private lemma pickOrderEmb_apply {m B rQ : ℕ} (hB : 0 < B) (l : Bool) (mk : Fin (rQ + 1) → Fin B)
    (p : SubsegPick m B rQ l mk) (k : Fin (rQ + 1)) :
    pickOrderEmb hB l mk p k = ⟨(p k).1, segIdx_mem_samplingUnion l mk k (p k).2⟩ := rfl

private lemma pickOrderEmb_injective {m B rQ : ℕ} (hB : 0 < B) (l : Bool)
    (mk : Fin (rQ + 1) → Fin B) :
    Function.Injective (pickOrderEmb (m := m) hB l mk) := by
  intro p₁ p₂ h; funext k; exact Subtype.ext (congrArg (fun e ↦ (e k).1) h)

private lemma card_subsegPick_ge {m B rQ : ℕ} (hB : 0 < B) (hm : 4 * B * (rQ + 1) ≤ m)
    (l : Bool) (mk : Fin (rQ + 1) → Fin B) :
    ((m : ℝ) / (4 * (B : ℝ) * ((rQ + 1 : ℕ) : ℝ))) ^ (rQ + 1) ≤
      (Fintype.card (SubsegPick m B rQ l mk) : ℝ) := by
  have hm_half : ((B * 2 * (rQ + 1) : ℕ) : ℝ) / (1 - (1 / 2 : ℝ)) ≤ (m : ℝ) := by
    have h4 : (4 * (B : ℝ) * ((rQ + 1 : ℕ) : ℝ)) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [div_le_iff₀ (by norm_num)]
    push_cast at h4 ⊢
    linarith
  have hcard : Fintype.card (SubsegPick m B rQ l mk) =
      ∏ k : Fin (rQ + 1), (subsegment m B rQ (segIdx B rQ l mk k)).card := by
    simp only [SubsegPick, Fintype.card_pi, Fintype.card_coe]
  rw [hcard, Nat.cast_prod]
  have hterm : ∀ k : Fin (rQ + 1),
      (m : ℝ) / (4 * (B : ℝ) * ((rQ + 1 : ℕ) : ℝ)) ≤
        ((subsegment m B rQ (segIdx B rQ l mk k)).card : ℝ) := fun k ↦ by
    have hge := (subsegment_card_ge hB (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hm_half (segIdx B rQ l mk k)).2
    have heq : (1 / 2 : ℝ) * (m : ℝ) / ((B * 2 * (rQ + 1) : ℕ) : ℝ) =
        (m : ℝ) / (4 * (B : ℝ) * ((rQ + 1 : ℕ) : ℝ)) := by push_cast; field_simp; ring
    linarith
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ by positivity) fun k _ ↦ hterm k
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod; exact hprod

private lemma det_gramMatrix_eq_sum_sq_orderEmb {U : Type*} [Fintype U] [LinearOrder U]
    {d : ℕ} (M : Matrix U (Fin d) ℝ) :
    (gramMatrix M).det = ∑ e : Fin d ↪o U, ((M.submatrix e id).det) ^ 2 := by
  rw [gramMatrix_def, Matrix.det_mul_eq_sum_orderEmb]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hsub : Mᵀ.submatrix id e = (M.submatrix e id)ᵀ := by ext i j; rfl
  rw [hsub, Matrix.det_transpose, sq]

private lemma det_gramMatrix_ge_sum_pick {m B rQ : ℕ} (hB : 0 < B) (l : Bool)
    (mk : Fin (rQ + 1) → Fin B) (M : Matrix (samplingUnion m B rQ l mk) (Fin (rQ + 1)) ℝ) :
    ∑ p : SubsegPick m B rQ l mk, ((M.submatrix (pickOrderEmb hB l mk p) id).det) ^ 2 ≤
      (gramMatrix M).det := by
  classical
  rw [det_gramMatrix_eq_sum_sq_orderEmb]
  exact Finset.sum_le_sum_of_injOn (pickOrderEmb hB l mk)
    (fun _ _ _ _ h ↦ pickOrderEmb_injective hB l mk h) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ sq_nonneg _)

/-- Vandermonde determinant gap factor for step `1 / (2 d)` on `d` ordered nodes. -/
noncomputable def vandermondeGapConst (d : ℕ) : ℝ :=
  ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (((j.1 - i.1 : ℕ) : ℝ) / (2 * (d : ℝ)))

lemma vandermondeGapConst_def (d : ℕ) : vandermondeGapConst d =
    ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (((j.1 - i.1 : ℕ) : ℝ) / (2 * (d : ℝ))) := by rfl

lemma vandermondeGapConst_pos (d : ℕ) : 0 < vandermondeGapConst d := by
  rw [vandermondeGapConst_def]
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
  have hij : i < j := Finset.mem_Ioi.mp hj
  have hji : 0 < j.1 - i.1 := Nat.sub_pos_of_lt hij
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le j.1) j.2; positivity

private lemma vandermonde_det_ge_of_gap {d : ℕ} {v : Fin d → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hgap : ∀ i j : Fin d, i < j → ((j.1 - i.1 : ℕ) : ℝ) * c ≤ v j - v i) :
    ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (((j.1 - i.1 : ℕ) : ℝ) * c) ≤
      (Matrix.vandermonde v).det := by
  rw [Matrix.det_vandermonde]
  refine Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun j _ ↦ by positivity) fun i _ ↦ ?_
  exact Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j hj ↦ hgap i j (Finset.mem_Ioi.mp hj)

private lemma step_gap_implies_order_gap {d : ℕ} {v : Fin d → ℝ} {c : ℝ}
    (hstep : ∀ k : Fin (d - 1), c ≤ v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩)
    (i j : Fin d) (hij : i < j) :
    ((j.1 - i.1 : ℕ) : ℝ) * c ≤ v j - v i := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hij
  have hk_eq : j.1 - i.1 = k + 1 := by omega
  rw [hk_eq]
  have haux : ∀ (k : ℕ) (j : Fin d), j.1 = i.1 + k + 1 →
      ((k + 1 : ℕ) : ℝ) * c ≤ v j - v i := by
    intro k; induction k with
    | zero =>
      intro j hj; have hj_eq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by omega)
      rw [hj_eq]; simpa using hstep ⟨i.1, by omega⟩
    | succ k ih =>
      intro j hj; have hj_lt : j.1 < d := j.2; have hbound : i.1 + k + 1 < d := by omega
      let j' : Fin d := ⟨i.1 + k + 1, hbound⟩
      have hj'v : j'.1 = i.1 + k + 1 := rfl
      have h1 := ih j' hj'v
      have h2 : c ≤ v j - v j' := by
        have hj_eq : j = ⟨j'.1 + 1, by omega⟩ := Fin.ext (by omega)
        rw [hj_eq]; exact hstep ⟨j'.1, by omega⟩
      have hcast : ((k + 1 + 1 : ℕ) : ℝ) * c = ((k + 1 : ℕ) : ℝ) * c + c := by push_cast; ring
      linarith
  exact haux k j (by omega)

/-- Explicit positive constant `C₉ > 0` in Lemma 4 for
Setting 1(a). -/
noncomputable def detConstSettingA (B rQ : ℕ) : ℝ :=
  (vandermondeGapConst (rQ + 1)) ^ 2 / (4 * (B : ℝ) * ((rQ + 1 : ℕ) : ℝ)) ^ (rQ + 1)

lemma detConstSettingA_def (B rQ : ℕ) : detConstSettingA B rQ =
    (vandermondeGapConst (rQ + 1)) ^ 2 / (4 * (B : ℝ) * ((rQ + 1 : ℕ) : ℝ)) ^ (rQ + 1) := by rfl

lemma detConstSettingA_pos {B : ℕ} (hB : 0 < B) (rQ : ℕ) : 0 < detConstSettingA B rQ := by
  rw [detConstSettingA_def]; have hv := vandermondeGapConst_pos (rQ + 1); positivity

/-- Explicit determinant lower bound for Setting 1(a) of Lemma 4. -/
theorem lemma_determinant_settingA_bound {n B rQ : ℕ} (hB : 0 < B) (hn : 4 * B * (rQ + 1) ≤ n)
    (l : Bool) (mk : Fin (rQ + 1) → Fin B) :
    detConstSettingA B rQ * (n : ℝ) ^ (rQ + 1) ≤
      (gramMatrix (restrictedDesign (trendDesignMatrix n rQ) (samplingUnion n B rQ l mk))).det := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn)
  let U := samplingUnion n B rQ l mk
  let M := restrictedDesign (trendDesignMatrix n rQ) U
  have hv_bound : ∀ p : SubsegPick n B rQ l mk,
      vandermondeGapConst (rQ + 1) ≤ (M.submatrix (pickOrderEmb hB l mk p) id).det := fun p ↦ by
    let v : Fin (rQ + 1) → ℝ := fun k ↦ (((p k).1.1 + 1 : ℝ) / (n : ℝ))
    have hmat : M.submatrix (pickOrderEmb hB l mk p) id = Matrix.vandermonde v := by
      ext k j; simp [M, restrictedDesign_apply, trendDesignMatrix_apply, Matrix.vandermonde_apply,
        v, pickOrderEmb_apply]
    rw [hmat, vandermondeGapConst_def]
    refine vandermonde_det_ge_of_gap (by positivity) (step_gap_implies_order_gap fun k ↦ ?_)
    have hk_lt : (⟨k.1, by omega⟩ : Fin (rQ + 1)) < ⟨k.1 + 1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1)
    have hgap := subsegment_endpoint_gap_strict hB l hk_lt
      (mk ⟨k.1, by omega⟩) (mk ⟨k.1 + 1, by omega⟩) rfl rfl
      (p ⟨k.1, by omega⟩).2 (p ⟨k.1 + 1, by omega⟩).2
    dsimp only [v]; rw [← sub_div, le_div_iff₀ hn_pos]
    have h_eq : (((p ⟨k.1 + 1, by omega⟩).1.1 : ℝ) + 1) -
        (((p ⟨k.1, by omega⟩).1.1 : ℝ) + 1) =
        ((p ⟨k.1 + 1, by omega⟩).1.1 : ℝ) - ((p ⟨k.1, by omega⟩).1.1 : ℝ) := by ring
    have hdiv_eq : (2 * ((rQ + 1 : ℕ) : ℝ))⁻¹ * (n : ℝ) =
        (n : ℝ) / ((2 * (rQ + 1) : ℕ) : ℝ) := by push_cast; ring
    linarith
  have hsq_bound : ∀ p : SubsegPick n B rQ l mk,
      (vandermondeGapConst (rQ + 1)) ^ 2 ≤ ((M.submatrix (pickOrderEmb hB l mk p) id).det) ^ 2 :=
    fun p ↦ sq_le_sq.mpr (by
      rw [abs_of_pos (vandermondeGapConst_pos _),
        abs_of_nonneg ((vandermondeGapConst_pos _).le.trans (hv_bound p))]; exact hv_bound p)
  have hsum_ge : (Fintype.card (SubsegPick n B rQ l mk) : ℝ) * (vandermondeGapConst (rQ + 1)) ^ 2 ≤
      (gramMatrix M).det := by
    refine le_trans ?_ (det_gramMatrix_ge_sum_pick hB l mk M)
    have := Finset.sum_le_sum (s := Finset.univ) fun p _ ↦ hsq_bound p
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hmul_le : ((n : ℝ) / (4 * (B : ℝ) * ((rQ + 1 : ℕ) : ℝ))) ^ (rQ + 1) *
        (vandermondeGapConst (rQ + 1)) ^ 2 ≤
      (Fintype.card (SubsegPick n B rQ l mk) : ℝ) * (vandermondeGapConst (rQ + 1)) ^ 2 :=
    mul_le_mul_of_nonneg_right (card_subsegPick_ge hB hn l mk) (sq_nonneg _)
  have halg : detConstSettingA B rQ * (n : ℝ) ^ (rQ + 1) =
      ((n : ℝ) / (4 * (B : ℝ) * ((rQ + 1 : ℕ) : ℝ))) ^ (rQ + 1) *
        (vandermondeGapConst (rQ + 1)) ^ 2 := by
    rw [detConstSettingA_def, div_pow, div_mul_eq_mul_div,
      mul_comm (vandermondeGapConst (rQ + 1) ^ 2), ← div_mul_eq_mul_div]
  linarith

/-- Invertibility of the Gram matrix `X_Uᵀ X_U` in Setting 1(a). -/
lemma isUnit_det_gramMatrix_restrictedDesign_trend {n B rQ : ℕ} (hB : 0 < B)
    (hn : 4 * B * (rQ + 1) ≤ n) (l : Bool) (mk : Fin (rQ + 1) → Fin B) :
    IsUnit (gramMatrix
      (restrictedDesign (trendDesignMatrix n rQ) (samplingUnion n B rQ l mk))).det := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn)
  have hpos : 0 < detConstSettingA B rQ * (n : ℝ) ^ (rQ + 1) :=
    mul_pos (detConstSettingA_pos hB rQ) (pow_pos hn_pos _)
  exact IsUnit.mk0 _ (hpos.trans_le (lemma_determinant_settingA_bound hB hn l mk)).ne'

/-- Lemma 4 (`\label{lemma:determinant}`, Setting 1(a)): existential form. -/
theorem lemma_determinant_settingA {B rQ : ℕ} (hB : 0 < B) :
    ∃ C₉ > 0, ∀ (n : ℕ), 4 * B * (rQ + 1) ≤ n →
      ∀ (l : Bool) (mk : Fin (rQ + 1) → Fin B),
        C₉ * (n : ℝ) ^ (rQ + 1) ≤ (gramMatrix
          (restrictedDesign (trendDesignMatrix n rQ) (samplingUnion n B rQ l mk))).det :=
  ⟨detConstSettingA B rQ, detConstSettingA_pos hB rQ,
    fun _ hn l mk ↦ lemma_determinant_settingA_bound hB hn l mk⟩

/-- Vandermonde determinant gap factor for step `1 / (4 d)` on `d` ordered nodes. -/
noncomputable def vandermondeHalfGapConst (d : ℕ) : ℝ :=
  ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (((j.1 - i.1 : ℕ) : ℝ) / (4 * (d : ℝ)))

lemma vandermondeHalfGapConst_def (d : ℕ) : vandermondeHalfGapConst d =
    ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (((j.1 - i.1 : ℕ) : ℝ) / (4 * (d : ℝ))) := by rfl

lemma vandermondeHalfGapConst_pos (d : ℕ) : 0 < vandermondeHalfGapConst d := by
  rw [vandermondeHalfGapConst_def]
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
  have hij : i < j := Finset.mem_Ioi.mp hj
  have hji : 0 < j.1 - i.1 := Nat.sub_pos_of_lt hij
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le j.1) j.2; positivity

private lemma det_submatrix_diffDesign_eq (n D d : ℕ) (v : Fin (d + 1) → ℕ) :
    (Matrix.of fun k (q : Fin (d + 1)) ↦
        ((v k + 1 + D : ℝ) / (n : ℝ)) ^ (q.1 + 1) -
          ((v k + 1 : ℝ) / (n : ℝ)) ^ (q.1 + 1)).det =
      ((d + 1).factorial : ℝ) * ((D : ℝ) / (n : ℝ)) ^ (d + 1) *
        (Matrix.vandermonde fun k : Fin (d + 1) ↦ ((v k + 1 : ℝ) / (n : ℝ))).det := by
  let δ : ℝ := (D : ℝ) / (n : ℝ)
  let x : Fin (d + 1) → ℝ := fun k ↦ ((v k + 1 : ℝ) / (n : ℝ))
  let p : Fin (d + 1) → Polynomial ℝ :=
    fun j ↦ (Polynomial.X + Polynomial.C δ) ^ (j.1 + 1) - Polynomial.X ^ (j.1 + 1)
  have hdeg : ∀ j : Fin (d + 1), (p j).natDegree ≤ j.1 := fun j ↦
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      simp only [p, Polynomial.coeff_sub, Polynomial.coeff_X_add_C_pow, Polynomial.coeff_X_pow]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h | hlt
      · rw [← h]; simp [Nat.choose_self]
      · simp [Nat.choose_eq_zero_of_lt hlt, hlt.ne']
  have heq : (Matrix.of fun k (q : Fin (d + 1)) ↦
        ((v k + 1 + D : ℝ) / (n : ℝ)) ^ (q.1 + 1) -
          ((v k + 1 : ℝ) / (n : ℝ)) ^ (q.1 + 1)) = Matrix.of fun k j ↦ (p j).eval (x k) := by
    ext k j; have hadd : ((v k + 1 + D : ℝ) / (n : ℝ)) = x k + δ := by dsimp [x, δ]; ring
    simp [p, x, δ, hadd]
  rw [heq, Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials x p hdeg,
    Matrix.det_mul]
  let Cmat : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun i j ↦ (p j).coeff i.1
  have htri : Cmat.IsUpperTriangular := fun i j hij ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg j) hij)
  have hCdet : Cmat.det = ((d + 1).factorial : ℝ) * δ ^ (d + 1) := by
    rw [Matrix.det_of_isUpperTriangular htri]
    have hdiag : ∀ j : Fin (d + 1), Cmat j j = ((j.1 + 1 : ℕ) : ℝ) * δ := fun j ↦ by
      simp only [Cmat, Matrix.of_apply, p, Polynomial.coeff_sub, Polynomial.coeff_X_add_C_pow,
        Polynomial.coeff_X_pow, show j.1 ≠ j.1 + 1 by omega, ↓reduceIte, sub_zero,
        Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right]; ring
    simp_rw [hdiag, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; rw [Fin.prod_univ_eq_prod_range (fun k ↦ ((k + 1 : ℕ) : ℝ)) (d + 1), ← Nat.cast_prod,
      Finset.prod_range_add_one_eq_factorial]
  change (Matrix.vandermonde x).det * Cmat.det = _; rw [hCdet]; ring

/-- Explicit positive constant `C₉ > 0` in Lemma 4 for
Setting 1(b). -/
noncomputable def detConstSettingB (B d : ℕ) : ℝ :=
  (((d + 1).factorial : ℝ) * vandermondeHalfGapConst (d + 1)) ^ 2 /
    (8 * (B : ℝ) * ((d + 1 : ℕ) : ℝ)) ^ (d + 1)

lemma detConstSettingB_def (B d : ℕ) : detConstSettingB B d =
    (((d + 1).factorial : ℝ) * vandermondeHalfGapConst (d + 1)) ^ 2 /
      (8 * (B : ℝ) * ((d + 1 : ℕ) : ℝ)) ^ (d + 1) := by rfl

lemma detConstSettingB_pos {B : ℕ} (hB : 0 < B) (d : ℕ) : 0 < detConstSettingB B d := by
  rw [detConstSettingB_def]
  have hfac : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hv := vandermondeHalfGapConst_pos (d + 1)
  exact div_pos (sq_pos_of_pos (mul_pos hfac hv)) (pow_pos (by positivity) _)

/-- Explicit determinant lower bound for Setting 1(b) of Lemma 4. -/
theorem lemma_determinant_settingB_bound {n D B d : ℕ} (hB : 0 < B) (hD : 0 < D) (h2D : 2 * D ≤ n)
    (hn : 4 * B * (d + 1) ≤ n - D) (l : Bool) (mk : Fin (d + 1) → Fin B) :
    detConstSettingB B d * (((D : ℝ) ^ 2) / (n : ℝ)) ^ (d + 1) ≤ (gramMatrix
      (restrictedDesign (diffDesignMatrix n D (d + 1)) (samplingUnion (n - D) B d l mk))).det := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhalf_n : (n : ℝ) / 2 ≤ ((n - D : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : D ≤ n)]; have h2Dr : 2 * (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2D
    linarith
  let U := samplingUnion (n - D) B d l mk
  let M := restrictedDesign (diffDesignMatrix n D (d + 1)) U
  let baseConst : ℝ := ((d + 1).factorial : ℝ) * vandermondeHalfGapConst (d + 1)
  have hbase_pos : 0 < baseConst :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (vandermondeHalfGapConst_pos _)
  have hdet_pick : ∀ p : SubsegPick (n - D) B d l mk,
      baseConst * ((D : ℝ) / (n : ℝ)) ^ (d + 1) ≤
        (M.submatrix (pickOrderEmb hB l mk p) id).det := fun p ↦ by
    have hmat : M.submatrix (pickOrderEmb hB l mk p) id =
        Matrix.of fun k (q : Fin (d + 1)) ↦
          (((p k).1.1 + 1 + D : ℝ) / (n : ℝ)) ^ (q.1 + 1) -
            (((p k).1.1 + 1 : ℝ) / (n : ℝ)) ^ (q.1 + 1) := by
      ext k q; simp [M, restrictedDesign_apply, diffDesignMatrix_apply, pickOrderEmb_apply]
    rw [hmat, det_submatrix_diffDesign_eq]
    have hv_ge : vandermondeHalfGapConst (d + 1) ≤
        (Matrix.vandermonde fun k : Fin (d + 1) ↦ (((p k).1.1 + 1 : ℝ) / (n : ℝ))).det := by
      rw [vandermondeHalfGapConst_def]
      refine vandermonde_det_ge_of_gap (by positivity) (step_gap_implies_order_gap fun k ↦ ?_)
      have hk_lt : (⟨k.1, by omega⟩ : Fin (d + 1)) < ⟨k.1 + 1, by omega⟩ :=
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1)
      have hgap := subsegment_endpoint_gap_strict hB l hk_lt
        (mk ⟨k.1, by omega⟩) (mk ⟨k.1 + 1, by omega⟩) rfl rfl
        (p ⟨k.1, by omega⟩).2 (p ⟨k.1 + 1, by omega⟩).2
      rw [← sub_div, le_div_iff₀ hn_pos]
      have h_eq : (((p ⟨k.1 + 1, by omega⟩).1.1 : ℝ) + 1) -
          (((p ⟨k.1, by omega⟩).1.1 : ℝ) + 1) =
          ((p ⟨k.1 + 1, by omega⟩).1.1 : ℝ) - ((p ⟨k.1, by omega⟩).1.1 : ℝ) := by ring
      have hdiv_eq : (4 * ((d + 1 : ℕ) : ℝ))⁻¹ * (n : ℝ) =
          ((n : ℝ) / 2) / ((2 * (d + 1) : ℕ) : ℝ) := by push_cast; field_simp; ring
      have hdiv_mono : ((n : ℝ) / 2) / ((2 * (d + 1) : ℕ) : ℝ) ≤
          ((n - D : ℕ) : ℝ) / ((2 * (d + 1) : ℕ) : ℝ) := by gcongr
      linarith
    have hfac_nonneg : (0 : ℝ) ≤ ((d + 1).factorial : ℝ) * ((D : ℝ) / (n : ℝ)) ^ (d + 1) := by
      positivity
    calc baseConst * ((D : ℝ) / (n : ℝ)) ^ (d + 1)
        = (((d + 1).factorial : ℝ) * ((D : ℝ) / (n : ℝ)) ^ (d + 1)) *
            vandermondeHalfGapConst (d + 1) := by dsimp [baseConst]; ring
      _ ≤ (((d + 1).factorial : ℝ) * ((D : ℝ) / (n : ℝ)) ^ (d + 1)) *
            (Matrix.vandermonde fun k : Fin (d + 1) ↦ (((p k).1.1 + 1 : ℝ) / (n : ℝ))).det :=
          mul_le_mul_of_nonneg_left hv_ge hfac_nonneg
      _ = _ := by ring
  have hsq_pick : ∀ p : SubsegPick (n - D) B d l mk,
      baseConst ^ 2 * (((D : ℝ) / (n : ℝ)) ^ (d + 1)) ^ 2 ≤
        ((M.submatrix (pickOrderEmb hB l mk p) id).det) ^ 2 := fun p ↦ by
    have hnonneg : 0 ≤ baseConst * ((D : ℝ) / (n : ℝ)) ^ (d + 1) := by positivity
    rw [← mul_pow]; exact sq_le_sq.mpr (by
      rw [abs_of_nonneg hnonneg, abs_of_nonneg (hnonneg.trans (hdet_pick p))]; exact hdet_pick p)
  have hsum_ge : (Fintype.card (SubsegPick (n - D) B d l mk) : ℝ) *
        (baseConst ^ 2 * (((D : ℝ) / (n : ℝ)) ^ (d + 1)) ^ 2) ≤ (gramMatrix M).det := by
    refine le_trans ?_ (det_gramMatrix_ge_sum_pick hB l mk M)
    have := Finset.sum_le_sum (s := Finset.univ) fun p _ ↦ hsq_pick p
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hcard_ge : ((n : ℝ) / (8 * (B : ℝ) * ((d + 1 : ℕ) : ℝ))) ^ (d + 1) ≤
      (Fintype.card (SubsegPick (n - D) B d l mk) : ℝ) := by
    refine le_trans ?_ (card_subsegPick_ge hB hn l mk)
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have hdiv_eq : ((n : ℝ) / 2) / (4 * (B : ℝ) * ((d + 1 : ℕ) : ℝ)) =
        (n : ℝ) / (8 * (B : ℝ) * ((d + 1 : ℕ) : ℝ)) := by ring
    rw [← hdiv_eq]; gcongr
  have hmul_le : ((n : ℝ) / (8 * (B : ℝ) * ((d + 1 : ℕ) : ℝ))) ^ (d + 1) *
        (baseConst ^ 2 * (((D : ℝ) / (n : ℝ)) ^ (d + 1)) ^ 2) ≤
      (Fintype.card (SubsegPick (n - D) B d l mk) : ℝ) *
        (baseConst ^ 2 * (((D : ℝ) / (n : ℝ)) ^ (d + 1)) ^ 2) :=
    mul_le_mul_of_nonneg_right hcard_ge (by positivity)
  have halg : detConstSettingB B d * (((D : ℝ) ^ 2) / (n : ℝ)) ^ (d + 1) =
      ((n : ℝ) / (8 * (B : ℝ) * ((d + 1 : ℕ) : ℝ))) ^ (d + 1) *
        (baseConst ^ 2 * (((D : ℝ) / (n : ℝ)) ^ (d + 1)) ^ 2) := by
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hpow_alg : (n : ℝ) ^ (d + 1) * (((D : ℝ) / (n : ℝ)) ^ (d + 1)) ^ 2 =
        (((D : ℝ) ^ 2) / (n : ℝ)) ^ (d + 1) := by
      calc (n : ℝ) ^ (d + 1) * (((D : ℝ) / (n : ℝ)) ^ (d + 1)) ^ 2
          = (n : ℝ) ^ (d + 1) * (((D : ℝ) / (n : ℝ)) ^ 2) ^ (d + 1) := by
              rw [← pow_mul, mul_comm (d + 1) 2, pow_mul]
        _ = ((n : ℝ) * (((D : ℝ) / (n : ℝ)) ^ 2)) ^ (d + 1) := by rw [← mul_pow]
        _ = (((D : ℝ) ^ 2) / (n : ℝ)) ^ (d + 1) := by congr 1; rw [div_pow]; field_simp [hn0]
    calc detConstSettingB B d * (((D : ℝ) ^ 2) / (n : ℝ)) ^ (d + 1)
        = (baseConst ^ 2 / (8 * (B : ℝ) * ((d + 1 : ℕ) : ℝ)) ^ (d + 1)) *
            ((n : ℝ) ^ (d + 1) * (((D : ℝ) / (n : ℝ)) ^ (d + 1)) ^ 2) := by
            rw [detConstSettingB_def, hpow_alg]
      _ = ((n : ℝ) ^ (d + 1) / (8 * (B : ℝ) * ((d + 1 : ℕ) : ℝ)) ^ (d + 1)) *
            (baseConst ^ 2 * (((D : ℝ) / (n : ℝ)) ^ (d + 1)) ^ 2) := by ring
      _ = ((n : ℝ) / (8 * (B : ℝ) * ((d + 1 : ℕ) : ℝ))) ^ (d + 1) *
            (baseConst ^ 2 * (((D : ℝ) / (n : ℝ)) ^ (d + 1)) ^ 2) := by rw [← div_pow]
  linarith

/-- Invertibility of the Gram matrix `X_{D,U}ᵀ X_{D,U}` in Setting 1(b). -/
lemma isUnit_det_gramMatrix_restrictedDesign_diff {n D B d : ℕ} (hB : 0 < B) (hD : 0 < D)
    (h2D : 2 * D ≤ n) (hn : 4 * B * (d + 1) ≤ n - D) (l : Bool) (mk : Fin (d + 1) → Fin B) :
    IsUnit (gramMatrix
      (restrictedDesign (diffDesignMatrix n D (d + 1)) (samplingUnion (n - D) B d l mk))).det := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hpos : 0 < detConstSettingB B d * (((D : ℝ) ^ 2) / (n : ℝ)) ^ (d + 1) :=
    mul_pos (detConstSettingB_pos hB d) (pow_pos (by positivity) _)
  exact IsUnit.mk0 _ (hpos.trans_le (lemma_determinant_settingB_bound hB hD h2D hn l mk)).ne'

/-- Lemma 4 (`\label{lemma:determinant}`, Setting 1(b)): existential form. -/
theorem lemma_determinant_settingB {B d : ℕ} (hB : 0 < B) :
    ∃ C₉ > 0, ∀ (n D : ℕ), 0 < D → 2 * D ≤ n → 4 * B * (d + 1) ≤ n - D →
      ∀ (l : Bool) (mk : Fin (d + 1) → Fin B),
        C₉ * (((D : ℝ) ^ 2) / (n : ℝ)) ^ (d + 1) ≤
          (gramMatrix
            (restrictedDesign (diffDesignMatrix n D (d + 1))
              (samplingUnion (n - D) B d l mk))).det :=
  ⟨detConstSettingB B d, detConstSettingB_pos hB d,
    fun _ _ hD h2D hn l mk ↦ lemma_determinant_settingB_bound hB hD h2D hn l mk⟩

end DeterminantBounds

/-! ### Part 2: Fitted-Operator Trace Bounds (`Lemma 8`) -/

section TraceBounds

/-- Linear OLS trend projection matrix `X (X_Uᵀ X_U)⁻¹ X_Uᵀ : Matrix (Fin m) U ℝ` mapping a
subsampled response vector `z_U : U → ℝ` to the fitted trend `T̂_U : Fin m → ℝ`. -/
@[expose] noncomputable def olsHatOp {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin m) κ ℝ) (U : Finset (Fin m)) : Matrix (Fin m) U ℝ :=
  X * (gramMatrix (restrictedDesign X U))⁻¹ * (restrictedDesign X U)ᵀ

lemma olsHatOp_def {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin m) κ ℝ) (U : Finset (Fin m)) :
    olsHatOp X U = X * (gramMatrix (restrictedDesign X U))⁻¹ * (restrictedDesign X U)ᵀ := by rfl

@[simp, grind =]
lemma olsHatOp_apply {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin m) κ ℝ) (U : Finset (Fin m)) (i : Fin m) (u : U) :
    olsHatOp X U i u =
      (X * (gramMatrix (restrictedDesign X U))⁻¹ * (restrictedDesign X U)ᵀ) i u := by rfl

lemma olsHatOp_mulVec_eq_l2TrendEstimate {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin m) κ ℝ) (U : Finset (Fin m)) (z : Fin m → ℝ) :
    olsHatOp X U *ᵥ (fun u : U ↦ z u.1) = l2TrendEstimate X U z := by
  rw [olsHatOp_def, l2TrendEstimate_def, l2TrendParam_def, multipleOlsEstimate_def,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

lemma olsHatOp_transpose_mul_self {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin m) κ ℝ) (U : Finset (Fin m)) :
    (olsHatOp X U)ᵀ * olsHatOp X U =
      restrictedDesign X U * (gramMatrix (restrictedDesign X U))⁻¹ * (Xᵀ * X) *
        (gramMatrix (restrictedDesign X U))⁻¹ * (restrictedDesign X U)ᵀ := by
  have hsymm : ((gramMatrix (restrictedDesign X U))⁻¹)ᵀ =
      (gramMatrix (restrictedDesign X U))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gramMatrix_transpose]
  rw [olsHatOp_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hsymm]
  simp only [Matrix.mul_assoc]

lemma trace_olsHatOp_transpose_mul_self_eq_sum_sq {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin m) κ ℝ) (U : Finset (Fin m)) :
    ((olsHatOp X U)ᵀ * olsHatOp X U).trace =
      ∑ i : Fin m, ∑ u : U, (olsHatOp X U i u) ^ 2 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

lemma trace_olsHatOp_transpose_mul_self_eq_trace_inv_mul {m : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (X : Matrix (Fin m) κ ℝ) (U : Finset (Fin m))
    (hUnit : IsUnit (gramMatrix (restrictedDesign X U)).det) :
    ((olsHatOp X U)ᵀ * olsHatOp X U).trace =
      ((gramMatrix (restrictedDesign X U))⁻¹ * (Xᵀ * X)).trace := by
  let G := gramMatrix (restrictedDesign X U)
  let A := restrictedDesign X U * G⁻¹ * (Xᵀ * X) * G⁻¹
  have hmul : (olsHatOp X U)ᵀ * olsHatOp X U = A * (restrictedDesign X U)ᵀ := by
    rw [olsHatOp_transpose_mul_self]
  rw [hmul, Matrix.trace_mul_comm]
  have hrew : (restrictedDesign X U)ᵀ * A = (G * G⁻¹) * ((Xᵀ * X) * G⁻¹) := by
    dsimp [A, G]; rw [gramMatrix_def]; simp only [Matrix.mul_assoc]
  rw [hrew, Matrix.mul_nonsing_inv G hUnit, Matrix.one_mul, Matrix.trace_mul_comm]

/-- Entrywise cofactor/adjugate upper bound `|M.adjugate i j| ≤ (d - 1)! * B_max ^ (d - 1)` for
any `d × d` real matrix with entries bounded in magnitude by `B_max`. -/
theorem abs_adjugate_apply_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) {B_max : ℝ}
    (hM : ∀ i j, |M i j| ≤ B_max) (i j : Fin d) :
    |M.adjugate i j| ≤ ((d - 1).factorial : ℝ) * B_max ^ (d - 1) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ r =>
    rw [Nat.succ_sub_one, Matrix.adjugate_fin_succ_eq_det_submatrix, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, Matrix.det_apply]
    have hterm : ∀ σ : Equiv.Perm (Fin r),
        |Equiv.Perm.sign σ •
            ∏ k : Fin r, (M.submatrix j.succAbove i.succAbove) (σ k) k| ≤ B_max ^ r := fun σ ↦ by
      have hprod := Finset.prod_le_prod₀ (s := Finset.univ)
        (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hM (j.succAbove (σ k)) (i.succAbove k)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
      let P : ℝ := ∏ k : Fin r, (M.submatrix j.succAbove i.succAbove) (σ k) k
      have hP : |P| ≤ B_max ^ r := by dsimp [P]; rw [Finset.abs_prod]; exact hprod
      change |Equiv.Perm.sign σ • P| ≤ B_max ^ r
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
      · rw [hs, one_smul]; exact hP
      · rw [hs, Units.neg_smul, one_smul, abs_neg]; exact hP
    calc |∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ •
            ∏ k : Fin r, (M.submatrix j.succAbove i.succAbove) (σ k) k|
        ≤ ∑ σ : Equiv.Perm (Fin r),
            |Equiv.Perm.sign σ • ∏ k : Fin r, (M.submatrix j.succAbove i.succAbove) (σ k) k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin r), B_max ^ r := Finset.sum_le_sum fun σ _ ↦ hterm σ
      _ = (r.factorial : ℝ) * B_max ^ r := by
          simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]

private lemma trace_inv_gram_mul_le_of_bounds {m r : ℕ} (X : Matrix (Fin m) (Fin (r + 1)) ℝ)
    (U : Finset (Fin m)) {B_scale c_entry C_det : ℝ} (hBs : 0 < B_scale) (hc : 0 ≤ c_entry)
    (hC : 0 < C_det)
    (hG_full : ∀ j k : Fin (r + 1), |(Xᵀ * X) j k| ≤ c_entry * B_scale)
    (hG_sub : ∀ j k : Fin (r + 1), |gramMatrix (restrictedDesign X U) j k| ≤ c_entry * B_scale)
    (hdet : C_det * B_scale ^ (r + 1) ≤ (gramMatrix (restrictedDesign X U)).det) :
    ((gramMatrix (restrictedDesign X U))⁻¹ * (Xᵀ * X)).trace ≤
      ((r + 1 : ℕ) : ℝ) ^ 2 * ((r.factorial : ℝ) * c_entry ^ (r + 1) / C_det) := by
  let G := gramMatrix (restrictedDesign X U)
  have hdet_pos : 0 < G.det := lt_of_lt_of_le (mul_pos hC (pow_pos hBs _)) hdet
  have hadj : ∀ j k : Fin (r + 1),
      |G.adjugate j k| ≤ (r.factorial : ℝ) * (c_entry * B_scale) ^ r := fun j k ↦ by
    simpa using abs_adjugate_apply_le G hG_sub j k
  have hinv : ∀ j k : Fin (r + 1),
      |G⁻¹ j k| ≤ ((r.factorial : ℝ) * (c_entry * B_scale) ^ r) / (C_det * B_scale ^ (r + 1)) := by
    intro j k
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul, Ring.inverse_eq_inv', abs_inv,
      abs_of_pos hdet_pos, inv_mul_eq_div, div_le_div_iff₀ hdet_pos (by positivity)]
    exact mul_le_mul (hadj j k) hdet (by positivity) (by positivity)
  have hprod_entry : ∀ j k : Fin (r + 1),
      |(G⁻¹ * (Xᵀ * X)) j k| ≤
        ((r + 1 : ℕ) : ℝ) * ((r.factorial : ℝ) * c_entry ^ (r + 1) / C_det) := fun j k ↦ by
    rw [Matrix.mul_apply]
    have hterm : ∀ l : Fin (r + 1),
        |G⁻¹ j l * (Xᵀ * X) l k| ≤ (r.factorial : ℝ) * c_entry ^ (r + 1) / C_det := fun l ↦ by
      rw [abs_mul]
      have hmul := mul_le_mul (hinv j l) (hG_full l k) (abs_nonneg _) (by positivity)
      have halg : ((r.factorial : ℝ) * (c_entry * B_scale) ^ r) / (C_det * B_scale ^ (r + 1)) *
          (c_entry * B_scale) = (r.factorial : ℝ) * c_entry ^ (r + 1) / C_det := by
        have hBs0 : B_scale ≠ 0 := hBs.ne'; have hC0 : C_det ≠ 0 := hC.ne'
        rw [mul_pow, pow_succ B_scale r, pow_succ c_entry r]; field_simp [hBs0, hC0]
      linarith
    calc |∑ l : Fin (r + 1), G⁻¹ j l * (Xᵀ * X) l k|
        ≤ ∑ l : Fin (r + 1), |G⁻¹ j l * (Xᵀ * X) l k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin (r + 1), ((r.factorial : ℝ) * c_entry ^ (r + 1) / C_det) :=
          Finset.sum_le_sum fun l _ ↦ hterm l
      _ = ((r + 1 : ℕ) : ℝ) * ((r.factorial : ℝ) * c_entry ^ (r + 1) / C_det) := by
          simp [Finset.sum_const, Fintype.card_fin]
  rw [Matrix.trace]; simp only [Matrix.diag_apply]
  calc ∑ j : Fin (r + 1), (G⁻¹ * (Xᵀ * X)) j j
      ≤ ∑ j : Fin (r + 1), |(G⁻¹ * (Xᵀ * X)) j j| := Finset.sum_le_sum fun j _ ↦ le_abs_self _
    _ ≤ ∑ _j : Fin (r + 1), ((r + 1 : ℕ) : ℝ) * ((r.factorial : ℝ) * c_entry ^ (r + 1) / C_det) :=
        Finset.sum_le_sum fun j _ ↦ hprod_entry j j
    _ = ((r + 1 : ℕ) : ℝ) ^ 2 * ((r.factorial : ℝ) * c_entry ^ (r + 1) / C_det) := by
        simp [Finset.sum_const, Fintype.card_fin, sq, mul_assoc]

/-- Explicit positive trace bound constant `C₁₁ > 0` in Lemma 8 for
Setting 1(a). -/
noncomputable def traceConstSettingA (B rQ : ℕ) : ℝ :=
  ((rQ + 1 : ℕ) : ℝ) ^ 2 * ((rQ.factorial : ℝ) / detConstSettingA B rQ)

lemma traceConstSettingA_def (B rQ : ℕ) : traceConstSettingA B rQ =
    ((rQ + 1 : ℕ) : ℝ) ^ 2 * ((rQ.factorial : ℝ) / detConstSettingA B rQ) := by rfl

lemma traceConstSettingA_pos {B : ℕ} (hB : 0 < B) (rQ : ℕ) : 0 < traceConstSettingA B rQ := by
  rw [traceConstSettingA_def]
  have hfac : (0 : ℝ) < (rQ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hdet := detConstSettingA_pos hB rQ; positivity

private lemma trendDesignMatrix_entry_mem_Icc (n rQ : ℕ) (i : Fin n) (j : Fin (rQ + 1)) :
    0 ≤ trendDesignMatrix n rQ i j ∧ trendDesignMatrix n rQ i j ≤ 1 := by
  rw [trendDesignMatrix_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i.1) i.2)
  have hbase0 : 0 ≤ ((i.1 + 1 : ℝ) / (n : ℝ)) := by positivity
  have hbase1 : ((i.1 + 1 : ℝ) / (n : ℝ)) ≤ 1 := by
    rw [div_le_one hn_pos]; exact_mod_cast Nat.succ_le_of_lt i.2
  exact ⟨pow_nonneg hbase0 _, pow_le_one₀ hbase0 hbase1⟩

/-- Explicit trace bound for Setting 1(a) of Lemma 8. -/
theorem lemma_trace_settingA_bound {n B rQ : ℕ} (hB : 0 < B) (hn : 4 * B * (rQ + 1) ≤ n)
    (l : Bool) (mk : Fin (rQ + 1) → Fin B) :
    let X := trendDesignMatrix n rQ
    let U := samplingUnion n B rQ l mk
    (restrictedDesign X U * (gramMatrix (restrictedDesign X U))⁻¹ * (Xᵀ * X) *
      (gramMatrix (restrictedDesign X U))⁻¹ * (restrictedDesign X U)ᵀ).trace ≤
      traceConstSettingA B rQ := by
  intro X U
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn)
  have hUnit := isUnit_det_gramMatrix_restrictedDesign_trend hB hn l mk
  rw [← olsHatOp_transpose_mul_self, trace_olsHatOp_transpose_mul_self_eq_trace_inv_mul X U hUnit]
  have hG_full : ∀ j k : Fin (rQ + 1), |(Xᵀ * X) j k| ≤ 1 * (n : ℝ) := fun j k ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, one_mul]
    have hterm : ∀ i : Fin n, |X i j * X i k| ≤ 1 := fun i ↦ by
      have hj := trendDesignMatrix_entry_mem_Icc n rQ i j
      have hk := trendDesignMatrix_entry_mem_Icc n rQ i k
      rw [abs_mul, abs_of_nonneg hj.1, abs_of_nonneg hk.1]
      calc X i j * X i k ≤ 1 * 1 := mul_le_mul hj.2 hk.2 hk.1 zero_le_one
        _ = 1 := one_mul 1
    calc |∑ i : Fin n, X i j * X i k|
        ≤ ∑ i : Fin n, |X i j * X i k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n : ℝ) := by simp [Finset.sum_const]
  have hG_sub : ∀ j k : Fin (rQ + 1),
      |gramMatrix (restrictedDesign X U) j k| ≤ 1 * (n : ℝ) := fun j k ↦ by
    rw [gramMatrix_apply, one_mul]
    have hterm : ∀ u : U, |restrictedDesign X U u j * restrictedDesign X U u k| ≤ 1 := fun u ↦ by
      have hj := trendDesignMatrix_entry_mem_Icc n rQ u.1 j
      have hk := trendDesignMatrix_entry_mem_Icc n rQ u.1 k
      rw [restrictedDesign_apply, restrictedDesign_apply, abs_mul, abs_of_nonneg hj.1,
        abs_of_nonneg hk.1]
      calc X u.1 j * X u.1 k ≤ 1 * 1 := mul_le_mul hj.2 hk.2 hk.1 zero_le_one
        _ = 1 := one_mul 1
    have hcard_le : (U.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by simpa [Fintype.card_fin] using Finset.card_le_univ U : U.card ≤ n)
    calc |∑ u : U, restrictedDesign X U u j * restrictedDesign X U u k|
        ≤ ∑ u : U, |restrictedDesign X U u j * restrictedDesign X U u k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : U, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ hterm u
      _ = (U.card : ℝ) := by simp [Finset.sum_const]
      _ ≤ (n : ℝ) := hcard_le
  simpa [traceConstSettingA_def] using
    trace_inv_gram_mul_le_of_bounds X U hn_pos zero_le_one (detConstSettingA_pos hB rQ)
      hG_full hG_sub (lemma_determinant_settingA_bound hB hn l mk)

/-- Frobenius norm bound `∑ i, ∑ u, (olsHatOp X U i u)^2 ≤ traceConstSettingA B rQ` in
Setting 1(a). -/
lemma sum_sq_olsHatOp_settingA_le {n B rQ : ℕ} (hB : 0 < B) (hn : 4 * B * (rQ + 1) ≤ n)
    (l : Bool) (mk : Fin (rQ + 1) → Fin B) :
    ∑ i : Fin n, ∑ u : samplingUnion n B rQ l mk,
      (olsHatOp (trendDesignMatrix n rQ) (samplingUnion n B rQ l mk) i u) ^ 2 ≤
      traceConstSettingA B rQ := by
  rw [← trace_olsHatOp_transpose_mul_self_eq_sum_sq, olsHatOp_transpose_mul_self]
  exact lemma_trace_settingA_bound hB hn l mk

/-- Lemma 8 (`\label{lemma:trace}`, Setting 1(a)): existential form. -/
theorem lemma_trace_settingA {B rQ : ℕ} (hB : 0 < B) :
    ∃ C₁₁ > 0, ∀ (n : ℕ), 4 * B * (rQ + 1) ≤ n →
      ∀ (l : Bool) (mk : Fin (rQ + 1) → Fin B),
        let X := trendDesignMatrix n rQ
        let U := samplingUnion n B rQ l mk
        (restrictedDesign X U * (gramMatrix (restrictedDesign X U))⁻¹ * (Xᵀ * X) *
          (gramMatrix (restrictedDesign X U))⁻¹ * (restrictedDesign X U)ᵀ).trace ≤ C₁₁ :=
  ⟨traceConstSettingA B rQ, traceConstSettingA_pos hB rQ,
    fun _ hn l mk ↦ lemma_trace_settingA_bound hB hn l mk⟩

/-- Explicit positive trace bound constant `C₁₁ > 0` in Lemma 8 for
Setting 1(b). -/
noncomputable def traceConstSettingB (B d : ℕ) : ℝ :=
  ((d + 1 : ℕ) : ℝ) ^ 2 *
    ((d.factorial : ℝ) * (((d + 1 : ℕ) : ℝ) ^ 2) ^ (d + 1) / detConstSettingB B d)

lemma traceConstSettingB_def (B d : ℕ) :
    traceConstSettingB B d =
      ((d + 1 : ℕ) : ℝ) ^ 2 *
        ((d.factorial : ℝ) * (((d + 1 : ℕ) : ℝ) ^ 2) ^ (d + 1) / detConstSettingB B d) := by
  rfl

lemma traceConstSettingB_pos {B : ℕ} (hB : 0 < B) (d : ℕ) : 0 < traceConstSettingB B d := by
  rw [traceConstSettingB_def]
  have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hdet := detConstSettingB_pos hB d; positivity

private lemma pow_sub_pow_le_of_mem_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (k : ℕ) :
    0 ≤ b ^ (k + 1) - a ^ (k + 1) ∧ b ^ (k + 1) - a ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * (b - a) := by
  refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ ha hab _), ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hbk : b ^ (k + 1) ≤ 1 := pow_le_one₀ (ha.trans hab) hb
    have hid : b ^ (k + 2) - a ^ (k + 2) =
        b ^ (k + 1) * (b - a) + a * (b ^ (k + 1) - a ^ (k + 1)) := by ring
    have h1 : b ^ (k + 1) * (b - a) ≤ 1 * (b - a) :=
      mul_le_mul_of_nonneg_right hbk (sub_nonneg.mpr hab)
    have h2 : a * (b ^ (k + 1) - a ^ (k + 1)) ≤ 1 * (((k + 1 : ℕ) : ℝ) * (b - a)) :=
      mul_le_mul (hab.trans hb) ih (sub_nonneg.mpr (pow_le_pow_left₀ ha hab _)) zero_le_one
    have hcast : ((k + 1 + 1 : ℕ) : ℝ) * (b - a) =
        1 * (b - a) + 1 * (((k + 1 : ℕ) : ℝ) * (b - a)) := by push_cast; ring
    linarith

private lemma diffDesignMatrix_entry_mem_Icc {n D : ℕ} (h2D : 2 * D ≤ n) (d : ℕ)
    (i : Fin (n - D)) (q : Fin (d + 1)) :
    0 ≤ diffDesignMatrix n D (d + 1) i q ∧
      diffDesignMatrix n D (d + 1) i q ≤ ((d + 1 : ℕ) : ℝ) * ((D : ℝ) / (n : ℝ)) := by
  rw [diffDesignMatrix_apply]
  have hi_lt : i.1 < n - D := i.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let a : ℝ := ((i.1 + 1 : ℝ) / (n : ℝ))
  let b : ℝ := ((i.1 + 1 + D : ℝ) / (n : ℝ))
  have hab : a ≤ b := by
    dsimp [a, b]; rw [div_le_div_iff₀ hn_pos hn_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) D]
  have hb1 : b ≤ 1 := by
    dsimp [b]; rw [div_le_one hn_pos]; exact_mod_cast (by omega : i.1 + 1 + D ≤ n)
  have hba : b - a = (D : ℝ) / (n : ℝ) := by dsimp [a, b]; ring
  obtain ⟨hlo, hhi⟩ := pow_sub_pow_le_of_mem_Icc (by positivity) hab hb1 q.1
  refine ⟨hlo, hhi.trans ?_⟩
  rw [hba]
  have hq_le : ((q.1 + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt q.isLt
  exact mul_le_mul_of_nonneg_right hq_le (by positivity)

/-- Explicit trace bound for Setting 1(b) of Lemma 8. -/
theorem lemma_trace_settingB_bound {n D B d : ℕ} (hB : 0 < B) (hD : 0 < D) (h2D : 2 * D ≤ n)
    (hn : 4 * B * (d + 1) ≤ n - D) (l : Bool) (mk : Fin (d + 1) → Fin B) :
    let X := diffDesignMatrix n D (d + 1)
    let U := samplingUnion (n - D) B d l mk
    (restrictedDesign X U * (gramMatrix (restrictedDesign X U))⁻¹ * (Xᵀ * X) *
      (gramMatrix (restrictedDesign X U))⁻¹ * (restrictedDesign X U)ᵀ).trace ≤
      traceConstSettingB B d := by
  intro X U
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hUnit := isUnit_det_gramMatrix_restrictedDesign_diff hB hD h2D hn l mk
  rw [← olsHatOp_transpose_mul_self, trace_olsHatOp_transpose_mul_self_eq_trace_inv_mul X U hUnit]
  let B_scale : ℝ := (D : ℝ) ^ 2 / (n : ℝ)
  let c_entry : ℝ := ((d + 1 : ℕ) : ℝ) ^ 2
  have hBs : 0 < B_scale := by positivity
  have hnmD_le : ((n - D : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n D
  have hG_full : ∀ j k : Fin (d + 1), |(Xᵀ * X) j k| ≤ c_entry * B_scale := fun j k ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hterm : ∀ i : Fin (n - D),
        |X i j * X i k| ≤ c_entry * ((D : ℝ) / (n : ℝ)) ^ 2 := fun i ↦ by
      have hj := diffDesignMatrix_entry_mem_Icc h2D d i j
      have hk := diffDesignMatrix_entry_mem_Icc h2D d i k
      rw [abs_mul, abs_of_nonneg hj.1, abs_of_nonneg hk.1]
      calc X i j * X i k ≤ (((d + 1 : ℕ) : ℝ) * ((D : ℝ) / (n : ℝ))) *
              (((d + 1 : ℕ) : ℝ) * ((D : ℝ) / (n : ℝ))) :=
            mul_le_mul hj.2 hk.2 hk.1 (by positivity)
        _ = c_entry * ((D : ℝ) / (n : ℝ)) ^ 2 := by dsimp [c_entry]; ring
    calc |∑ i : Fin (n - D), X i j * X i k|
        ≤ ∑ i : Fin (n - D), |X i j * X i k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (n - D), (c_entry * ((D : ℝ) / (n : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((n - D : ℕ) : ℝ) * (c_entry * ((D : ℝ) / (n : ℝ)) ^ 2) := by simp [Finset.sum_const]
      _ ≤ (n : ℝ) * (c_entry * ((D : ℝ) / (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hnmD_le (by positivity)
      _ = c_entry * B_scale := by
          dsimp [B_scale]; have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp [hn0]
  have hG_sub : ∀ j k : Fin (d + 1),
      |gramMatrix (restrictedDesign X U) j k| ≤ c_entry * B_scale := fun j k ↦ by
    rw [gramMatrix_apply]
    have hterm : ∀ u : U,
        |restrictedDesign X U u j * restrictedDesign X U u k| ≤
          c_entry * ((D : ℝ) / (n : ℝ)) ^ 2 := fun u ↦ by
      have hj := diffDesignMatrix_entry_mem_Icc h2D d u.1 j
      have hk := diffDesignMatrix_entry_mem_Icc h2D d u.1 k
      rw [restrictedDesign_apply, restrictedDesign_apply, abs_mul, abs_of_nonneg hj.1,
        abs_of_nonneg hk.1]
      calc X u.1 j * X u.1 k ≤ (((d + 1 : ℕ) : ℝ) * ((D : ℝ) / (n : ℝ))) *
              (((d + 1 : ℕ) : ℝ) * ((D : ℝ) / (n : ℝ))) :=
            mul_le_mul hj.2 hk.2 hk.1 (by positivity)
        _ = c_entry * ((D : ℝ) / (n : ℝ)) ^ 2 := by dsimp [c_entry]; ring
    have hcard_nmD : (U.card : ℝ) ≤ ((n - D : ℕ) : ℝ) := by
      exact_mod_cast (by simpa [Fintype.card_fin] using Finset.card_le_univ U : U.card ≤ n - D)
    have hcard_le : (U.card : ℝ) ≤ (n : ℝ) := hcard_nmD.trans hnmD_le
    calc |∑ u : U, restrictedDesign X U u j * restrictedDesign X U u k|
        ≤ ∑ u : U, |restrictedDesign X U u j * restrictedDesign X U u k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : U, (c_entry * ((D : ℝ) / (n : ℝ)) ^ 2) := Finset.sum_le_sum fun u _ ↦ hterm u
      _ = (U.card : ℝ) * (c_entry * ((D : ℝ) / (n : ℝ)) ^ 2) := by simp [Finset.sum_const]
      _ ≤ (n : ℝ) * (c_entry * ((D : ℝ) / (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = c_entry * B_scale := by
          dsimp [B_scale]; have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp [hn0]
  simpa [traceConstSettingB_def, c_entry] using
    trace_inv_gram_mul_le_of_bounds X U hBs (by positivity) (detConstSettingB_pos hB d)
      hG_full hG_sub (lemma_determinant_settingB_bound hB hD h2D hn l mk)

/-- Frobenius norm bound `∑ i, ∑ u, (olsHatOp X U i u)^2 ≤ traceConstSettingB B d` in
Setting 1(b). -/
lemma sum_sq_olsHatOp_settingB_le {n D B d : ℕ} (hB : 0 < B) (hD : 0 < D) (h2D : 2 * D ≤ n)
    (hn : 4 * B * (d + 1) ≤ n - D) (l : Bool) (mk : Fin (d + 1) → Fin B) :
    ∑ i : Fin (n - D), ∑ u : samplingUnion (n - D) B d l mk,
      (olsHatOp (diffDesignMatrix n D (d + 1)) (samplingUnion (n - D) B d l mk) i u) ^ 2 ≤
      traceConstSettingB B d := by
  rw [← trace_olsHatOp_transpose_mul_self_eq_sum_sq, olsHatOp_transpose_mul_self]
  exact lemma_trace_settingB_bound hB hD h2D hn l mk

/-- Lemma 8 (`\label{lemma:trace}`, Setting 1(b)): existential form. -/
theorem lemma_trace_settingB {B d : ℕ} (hB : 0 < B) :
    ∃ C₁₁ > 0, ∀ (n D : ℕ), 0 < D → 2 * D ≤ n → 4 * B * (d + 1) ≤ n - D →
      ∀ (l : Bool) (mk : Fin (d + 1) → Fin B),
        let X := diffDesignMatrix n D (d + 1)
        let U := samplingUnion (n - D) B d l mk
        (restrictedDesign X U * (gramMatrix (restrictedDesign X U))⁻¹ * (Xᵀ * X) *
          (gramMatrix (restrictedDesign X U))⁻¹ * (restrictedDesign X U)ᵀ).trace ≤ C₁₁ :=
  ⟨traceConstSettingB B d, traceConstSettingB_pos hB d,
    fun _ _ hD h2D hn l mk ↦ lemma_trace_settingB_bound hB hD h2D hn l mk⟩

end TraceBounds

/-! ### Part 3: Single-Sample and Uniform Trend Estimation Bounds (`Lemma 9`) -/

section TrendEstimation

/-- Exact linear error decomposition `T̂_U - T = H_U W_U + H_U e_U` on any non-anomalous
subsample `U` with invertible Gram matrix. -/
theorem l2TrendEstimate_sub_trend_eq {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin m) κ ℝ) (U : Finset (Fin m))
    (hUnit : IsUnit (gramMatrix (restrictedDesign X U)).det)
    (A : AnomalyPartition m) (μ : Fin A.K → ℝ) (hU : ¬ IsAnomalousSet A U)
    (β : κ → ℝ) (W e : Fin m → ℝ) :
    l2TrendEstimate X U (A.signal μ + X *ᵥ β + W + e) - X *ᵥ β =
      olsHatOp X U *ᵥ (fun u : U ↦ W u.1) + olsHatOp X U *ᵥ (fun u : U ↦ e u.1) := by
  have hnot_mem : ∀ u : U, ¬ A.mem u.1 := fun u hmem ↦
    hU ((isAnomalousSet_iff A U).mpr ⟨u.1, u.2, hmem⟩)
  have hy_sub : (fun u : U ↦ (A.signal μ + X *ᵥ β + W + e) u.1) =
      (restrictedDesign X U *ᵥ β + fun u : U ↦ W u.1) + fun u : U ↦ e u.1 := by
    ext u; simp only [Pi.add_apply, A.signal_of_not_mem μ (hnot_mem u), zero_add, Matrix.mulVec,
      dotProduct, restrictedDesign_apply]
  rw [l2TrendEstimate_def, l2TrendParam_def, hy_sub, multipleOlsEstimate_add,
    multipleOlsEstimate_add, multipleOlsEstimate_mulVec hUnit β,
    Matrix.mulVec_add, Matrix.mulVec_add, add_assoc, add_sub_cancel_left,
    ← l2TrendParam_def, ← l2TrendEstimate_def, ← l2TrendParam_def, ← l2TrendEstimate_def,
    ← olsHatOp_mulVec_eq_l2TrendEstimate, ← olsHatOp_mulVec_eq_l2TrendEstimate]

/-- Deterministic squared-error decomposition separating the remainder `W` from noise `e`. -/
theorem sum_sq_l2TrendEstimate_sub_trend_le {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin m) κ ℝ) (U : Finset (Fin m))
    (hUnit : IsUnit (gramMatrix (restrictedDesign X U)).det)
    (A : AnomalyPartition m) (μ : Fin A.K → ℝ) (hU : ¬ IsAnomalousSet A U)
    (β : κ → ℝ) (W e : Fin m → ℝ) {C₁₁ : ℝ}
    (htrace : ∑ i : Fin m, ∑ u : U, (olsHatOp X U i u) ^ 2 ≤ C₁₁) :
    ∑ i : Fin m, (l2TrendEstimate X U (A.signal μ + X *ᵥ β + W + e) i - (X *ᵥ β) i) ^ 2 ≤
      2 * C₁₁ * (∑ i : Fin m, W i ^ 2) +
        2 * ∑ i : Fin m, ((olsHatOp X U *ᵥ fun u : U ↦ e u.1) i) ^ 2 := by
  have hdecomp := l2TrendEstimate_sub_trend_eq X U hUnit A μ hU β W e
  have hpoint : ∀ i : Fin m,
      (l2TrendEstimate X U (A.signal μ + X *ᵥ β + W + e) i - (X *ᵥ β) i) ^ 2 ≤
        2 * ((olsHatOp X U *ᵥ fun u : U ↦ W u.1) i) ^ 2 +
          2 * ((olsHatOp X U *ᵥ fun u : U ↦ e u.1) i) ^ 2 := fun i ↦ by
    have hi := congrFun hdecomp i; simp only [Pi.sub_apply, Pi.add_apply] at hi; rw [hi]
    nlinarith [sq_nonneg ((olsHatOp X U *ᵥ fun u : U ↦ W u.1) i -
      (olsHatOp X U *ᵥ fun u : U ↦ e u.1) i)]
  have hW_sub : ∑ u : U, (W u.1) ^ 2 ≤ ∑ i : Fin m, W i ^ 2 := by
    rw [Finset.sum_coe_sort U (fun x ↦ W x ^ 2)]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (W i)
  have hW_term : ∑ i : Fin m, ((olsHatOp X U *ᵥ fun u : U ↦ W u.1) i) ^ 2 ≤
      C₁₁ * (∑ i : Fin m, W i ^ 2) := by
    have hcs : ∀ i : Fin m, ((olsHatOp X U *ᵥ fun u : U ↦ W u.1) i) ^ 2 ≤
        (∑ u : U, (olsHatOp X U i u) ^ 2) * (∑ u : U, (W u.1) ^ 2) := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    calc ∑ i : Fin m, ((olsHatOp X U *ᵥ fun u : U ↦ W u.1) i) ^ 2
        ≤ ∑ i : Fin m, (∑ u : U, (olsHatOp X U i u) ^ 2) * (∑ u : U, (W u.1) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hcs i
      _ = (∑ i : Fin m, ∑ u : U, (olsHatOp X U i u) ^ 2) * (∑ u : U, (W u.1) ^ 2) := by
          rw [← Finset.sum_mul]
      _ ≤ C₁₁ * (∑ i : Fin m, W i ^ 2) :=
          mul_le_mul htrace hW_sub (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            ((Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans htrace)
  calc ∑ i : Fin m, (l2TrendEstimate X U (A.signal μ + X *ᵥ β + W + e) i - (X *ᵥ β) i) ^ 2
      ≤ ∑ i : Fin m, (2 * ((olsHatOp X U *ᵥ fun u : U ↦ W u.1) i) ^ 2 +
          2 * ((olsHatOp X U *ᵥ fun u : U ↦ e u.1) i) ^ 2) := Finset.sum_le_sum fun i _ ↦ hpoint i
    _ = 2 * ∑ i : Fin m, ((olsHatOp X U *ᵥ fun u : U ↦ W u.1) i) ^ 2 +
          2 * ∑ i : Fin m, ((olsHatOp X U *ᵥ fun u : U ↦ e u.1) i) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * C₁₁ * (∑ i : Fin m, W i ^ 2) +
          2 * ∑ i : Fin m, ((olsHatOp X U *ᵥ fun u : U ↦ e u.1) i) ^ 2 := by linarith

private lemma integrable_finset_sum' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun ω ↦ Finset.sum_insert ha
    rw [h1]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    P[fun ω ↦ ∑ i ∈ s, f i ω] = ∑ i ∈ s, P[f i] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun ω ↦ Finset.sum_insert ha
    rw [h1, integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma integrable_sum_sq_hatOp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {ι : Type*} [Fintype ι] (H : Matrix (Fin m) ι ℝ)
    {e : Ω → ι → ℝ} (hmem : ∀ u : ι, MemLp (fun ω ↦ e ω u) 2 P) :
    Integrable (fun ω ↦ ∑ i : Fin m, ((H *ᵥ e ω) i) ^ 2) P := by
  refine integrable_finset_sum' _ fun i _ ↦ ?_
  have hsq : ∀ ω : Ω, ((H *ᵥ e ω) i) ^ 2 =
      ∑ u : ι, ∑ v : ι, (H i u * H i v) * (e ω u * e ω v) := fun ω ↦ by
    simp only [Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  simp_rw [hsq]
  exact integrable_finset_sum' _ fun u _ ↦ integrable_finset_sum' _ fun v _ ↦
    ((hmem u).integrable_mul (hmem v)).const_mul _

private lemma integral_sum_sq_hatOp_mulVec_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {ι : Type*} [Fintype ι] (H : Matrix (Fin m) ι ℝ)
    {C_tr C_cov : ℝ} (hCcov : 0 ≤ C_cov)
    (htrace : ∑ i : Fin m, ∑ u : ι, (H i u) ^ 2 ≤ C_tr)
    {e : Ω → ι → ℝ} (hmem : ∀ u : ι, MemLp (fun ω ↦ e ω u) 2 P)
    (hzero : ∀ u : ι, P[fun ω ↦ e ω u] = 0)
    (hcov_row : ∀ u : ι, ∑ v : ι, |cov[fun ω ↦ e ω u, fun ω ↦ e ω v; P]| ≤ C_cov) :
    P[fun ω ↦ ∑ i : Fin m, ((H *ᵥ e ω) i) ^ 2] ≤ C_cov * C_tr := by
  let A : ι → ι → ℝ := fun u v ↦ ∑ i : Fin m, H i u * H i v
  have hexpand : ∀ ω : Ω,
      (∑ i : Fin m, ((H *ᵥ e ω) i) ^ 2) = ∑ u : ι, ∑ v : ι, A u v * (e ω u * e ω v) := fun ω ↦ by
    have h1 : ∀ i : Fin m,
        ((H *ᵥ e ω) i) ^ 2 = ∑ u : ι, ∑ v : ι, (H i u * H i v) * (e ω u * e ω v) := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_; dsimp [A]; rw [Finset.sum_mul]
  have hint_uv : ∀ u v : ι, Integrable (fun ω ↦ A u v * (e ω u * e ω v)) P := fun u v ↦
    ((hmem u).integrable_mul (hmem v)).const_mul (A u v)
  simp_rw [hexpand]
  rw [integral_finset_sum' _ fun u _ ↦ integrable_finset_sum' _ fun v _ ↦ hint_uv u v]
  simp_rw [integral_finset_sum' _ fun v _ ↦ hint_uv _ v, integral_const_mul]
  have hint_eq_cov : ∀ u v : ι,
      P[fun ω ↦ e ω u * e ω v] = cov[fun ω ↦ e ω u, fun ω ↦ e ω v; P] := fun u v ↦ by
    have h := ProbabilityTheory.covariance_eq_sub (hmem u) (hmem v)
    change cov[fun ω ↦ e ω u, fun ω ↦ e ω v; P] =
      P[fun ω ↦ e ω u * e ω v] - P[fun ω ↦ e ω u] * P[fun ω ↦ e ω v] at h
    rw [hzero u, hzero v] at h; linarith
  simp_rw [hint_eq_cov]
  have hA_amgm : ∀ u v : ι, 2 * |A u v| ≤ A u u + A v v := fun u v ↦ by
    dsimp [A]
    have hstep : ∀ i : Fin m, 2 * |H i u * H i v| ≤ H i u * H i u + H i v * H i v := fun i ↦ by
      rw [abs_mul]; nlinarith [sq_nonneg (|H i u| - |H i v|), sq_abs (H i u), sq_abs (H i v)]
    calc 2 * |∑ i : Fin m, H i u * H i v|
        ≤ 2 * ∑ i : Fin m, |H i u * H i v| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two
      _ = ∑ i : Fin m, 2 * |H i u * H i v| := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin m, (H i u * H i u + H i v * H i v) := Finset.sum_le_sum fun i _ ↦ hstep i
      _ = (∑ i : Fin m, H i u * H i u) + (∑ i : Fin m, H i v * H i v) := Finset.sum_add_distrib
  have hA_symm : ∀ u v : ι, A u v = A v u := fun u v ↦ by
    dsimp [A]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hdouble :
      2 * (∑ u : ι, ∑ v : ι, A u v * cov[fun ω ↦ e ω u, fun ω ↦ e ω v; P]) ≤
        2 * (C_cov * C_tr) := by
    calc 2 * (∑ u : ι, ∑ v : ι, A u v * cov[fun ω ↦ e ω u, fun ω ↦ e ω v; P])
        = (∑ u : ι, ∑ v : ι, A u v * cov[fun ω ↦ e ω u, fun ω ↦ e ω v; P]) +
            (∑ u : ι, ∑ v : ι, A v u * cov[fun ω ↦ e ω v, fun ω ↦ e ω u; P]) := by
          rw [two_mul]; congr 1; exact Finset.sum_comm
      _ = ∑ u : ι, ∑ v : ι, (A u v * cov[fun ω ↦ e ω u, fun ω ↦ e ω v; P] +
            A v u * cov[fun ω ↦ e ω v, fun ω ↦ e ω u; P]) := by simp_rw [← Finset.sum_add_distrib]
      _ ≤ ∑ u : ι, ∑ v : ι, (2 * |A u v|) * |cov[fun ω ↦ e ω u, fun ω ↦ e ω v; P]| := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          rw [hA_symm v u, covariance_comm (fun ω ↦ e ω v) (fun ω ↦ e ω u)]
          have hle : A u v * cov[fun ω ↦ e ω u, fun ω ↦ e ω v; P] ≤
              |A u v| * |cov[fun ω ↦ e ω u, fun ω ↦ e ω v; P]| :=
            (le_abs_self _).trans_eq (abs_mul _ _)
          linarith
      _ ≤ ∑ u : ι, ∑ v : ι, (A u u + A v v) * |cov[fun ω ↦ e ω u, fun ω ↦ e ω v; P]| := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
            mul_le_mul_of_nonneg_right (hA_amgm u v) (abs_nonneg _)
      _ = (∑ u : ι, A u u * ∑ v : ι, |cov[fun ω ↦ e ω u, fun ω ↦ e ω v; P]|) +
            (∑ v : ι, A v v * ∑ u : ι, |cov[fun ω ↦ e ω v, fun ω ↦ e ω u; P]|) := by
          simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
          · simp_rw [Finset.mul_sum]
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [covariance_comm (fun ω ↦ e ω u) (fun ω ↦ e ω v)]
      _ ≤ (∑ u : ι, A u u * C_cov) + (∑ v : ι, A v v * C_cov) := by
          have hA_nn : ∀ u : ι, 0 ≤ A u u := fun u ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
          exact add_le_add
            (Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hcov_row u) (hA_nn u))
            (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hcov_row v) (hA_nn v))
      _ = 2 * (C_cov * ∑ u : ι, A u u) := by rw [← Finset.sum_mul, mul_comm _ C_cov]; ring
      _ ≤ 2 * (C_cov * C_tr) := by
          have hsum_eq : ∑ u : ι, A u u = ∑ i : Fin m, ∑ u : ι, (H i u) ^ 2 := by
            dsimp [A]; simp_rw [← sq]; exact Finset.sum_comm
          rw [hsum_eq]; gcongr
  linarith

private lemma probReal_sum_sq_hatOp_mulVec_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {ι : Type*} [Fintype ι] (H : Matrix (Fin m) ι ℝ)
    {C_tr c_cov : ℝ} (hc_cov : 0 ≤ c_cov)
    (htrace : ∑ i : Fin m, ∑ u : ι, (H i u) ^ 2 ≤ C_tr)
    {n : ℕ} (hlog : 0 < Real.log n) (model : STADNoiseModel P n)
    {e : Ω → ι → ℝ} (hmem : ∀ u : ι, MemLp (fun ω ↦ e ω u) 2 P)
    (hzero : ∀ u : ι, P[fun ω ↦ e ω u] = 0)
    (hcov_row : ∀ u : ι, ∑ v : ι, |cov[fun ω ↦ e ω u, fun ω ↦ e ω v; P]| ≤ c_cov * model.σ₀ ^ 2) :
    P.real {ω | model.σ₀ ^ 2 * Real.log n < ∑ i : Fin m, ((H *ᵥ e ω) i) ^ 2} ≤
      (c_cov * C_tr) / Real.log n := by
  have hnonneg : 0 ≤ᵐ[P] fun ω ↦ ∑ i : Fin m, ((H *ᵥ e ω) i) ^ 2 :=
    Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg hnonneg
    (integrable_sum_sq_hatOp H hmem) (model.σ₀ ^ 2 * Real.log n)
  have hint_le := integral_sum_sq_hatOp_mulVec_le H (by positivity) htrace hmem hzero hcov_row
  have hsub : {ω | model.σ₀ ^ 2 * Real.log n < ∑ i : Fin m, ((H *ᵥ e ω) i) ^ 2} ⊆
      {ω | model.σ₀ ^ 2 * Real.log n ≤ ∑ i : Fin m, ((H *ᵥ e ω) i) ^ 2} := fun _ (h : _ < _) ↦ h.le
  have hσ₀ : 0 < model.σ₀ := model.hσ₀
  have hden_pos : 0 < model.σ₀ ^ 2 * Real.log n := by positivity
  have hle_div : P.real {ω | model.σ₀ ^ 2 * Real.log n ≤ ∑ i : Fin m, ((H *ᵥ e ω) i) ^ 2} ≤
      (c_cov * model.σ₀ ^ 2 * C_tr) / (model.σ₀ ^ 2 * Real.log n) := by
    rw [le_div_iff₀ hden_pos, mul_comm]; exact hmarkov.trans hint_le
  have hfrac : (c_cov * model.σ₀ ^ 2 * C_tr) / (model.σ₀ ^ 2 * Real.log n) =
      (c_cov * C_tr) / Real.log n := by
    have hσ0 : model.σ₀ ≠ 0 := hσ₀.ne'; have hlog0 : Real.log n ≠ 0 := hlog.ne'
    field_simp [hσ0, hlog0]
  exact (measureReal_mono hsub).trans (hle_div.trans_eq hfrac)

private lemma noise_coord_memLp_zero_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (model : STADNoiseModel P n) :
    (∀ i : Fin n, MemLp (fun ω ↦ model.ε ω i) 2 P) ∧
      (∀ i : Fin n, P[fun ω ↦ model.ε ω i] = 0) ∧
      (∀ i j : Fin n, cov[fun ω ↦ model.ε ω i, fun ω ↦ model.ε ω j; P] =
        if i = j then model.σ₀ ^ 2 else 0) := by
  have hmem : ∀ i : Fin n, MemLp (fun ω ↦ model.ε ω i) 2 P := fun i ↦
    (model.hlaw i).memLp (memLp_id_gaussianReal 2)
  have hzero : ∀ i : Fin n, P[fun ω ↦ model.ε ω i] = 0 := fun i ↦ by
    rw [(model.hlaw i).integral_eq]; exact integral_id_gaussianReal
  have hcov : ∀ i j : Fin n, cov[fun ω ↦ model.ε ω i, fun ω ↦ model.ε ω j; P] =
      if i = j then model.σ₀ ^ 2 else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        covariance_self (hmem i).aemeasurable, (model.hlaw i).variance_eq]
      exact (variance_id_gaussianReal
        (μ := 0) (v := NNReal.mk (model.σ₀ ^ 2) (sq_nonneg _))).trans (by simp)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      exact (model.hindep.indepFun hij).covariance_eq_zero (hmem i) (hmem j)
  exact ⟨hmem, hzero, hcov⟩

private lemma sum_ite_eq_const {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (c : ℝ) :
    (∑ x : ι, if x = a then c else 0) = c := by
  rw [Finset.sum_eq_single a]; · simp
  · intro b _ hba; simp [hba]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma diffCovMatrix_row_abs_sum_le (n D : ℕ) (hD : 0 < D) (σ₀ : ℝ) (i : Fin (n - D)) :
    ∑ j : Fin (n - D), |diffCovMatrix n D σ₀ i j| ≤ 4 * σ₀ ^ 2 := by
  have hpoint : ∀ j : Fin (n - D), |diffCovMatrix n D σ₀ i j| ≤
      (if j = i then 2 * σ₀ ^ 2 else 0) + (if j.1 = i.1 + D then σ₀ ^ 2 else 0) +
        (if i.1 = j.1 + D then σ₀ ^ 2 else 0) := fun j ↦ by
    rw [diffCovMatrix_apply]
    by_cases hji : j = i
    · subst hji; simp [abs_of_nonneg (sq_nonneg σ₀), hD.ne']
    · have hij : i ≠ j := Ne.symm hji; have hne_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      by_cases hdiff : Int.natAbs ((i.1 : ℤ) - j.1) = D
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdiff h, abs_neg, abs_of_nonneg (sq_nonneg σ₀)]
        split_ifs <;> first | omega | linarith [sq_nonneg σ₀]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdiff, abs_zero]
        split_ifs <;> first | omega | positivity
  have hsum2 : (∑ j : Fin (n - D), if j.1 = i.1 + D then σ₀ ^ 2 else 0) ≤ σ₀ ^ 2 := by
    by_cases h : i.1 + D < n - D
    · let target : Fin (n - D) := ⟨i.1 + D, h⟩
      have heq : (∑ j : Fin (n - D), if j.1 = i.1 + D then σ₀ ^ 2 else 0) =
          ∑ j : Fin (n - D), if j = target then σ₀ ^ 2 else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          by_cases hj : j = target
          · subst hj; simp [target]
          · have hv : j.1 ≠ i.1 + D := fun he ↦ hj (Fin.ext he)
            rw [ite_eq_right_iff.mpr (fun he ↦ absurd he hv),
              ite_eq_right_iff.mpr (fun he ↦ absurd he hj)]
      rw [heq, sum_ite_eq_const]
    · have h0 : (∑ j : Fin (n - D), if j.1 = i.1 + D then σ₀ ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun he ↦ absurd he (by have := j.2; omega)
      rw [h0]; positivity
  have hsum3 : (∑ j : Fin (n - D), if i.1 = j.1 + D then σ₀ ^ 2 else 0) ≤ σ₀ ^ 2 := by
    by_cases h : D ≤ i.1
    · have hlt : i.1 - D < n - D := by have := i.2; omega
      let target : Fin (n - D) := ⟨i.1 - D, hlt⟩
      have heq : (∑ j : Fin (n - D), if i.1 = j.1 + D then σ₀ ^ 2 else 0) =
          ∑ j : Fin (n - D), if j = target then σ₀ ^ 2 else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          by_cases hj : j = target
          · subst hj; have htv : target.1 = i.1 - D := rfl; simp [target, Nat.sub_add_cancel h]
          · have htv : target.1 = i.1 - D := rfl
            have hv : i.1 ≠ j.1 + D := fun he ↦ hj (Fin.ext (by omega))
            rw [ite_eq_right_iff.mpr (fun he ↦ absurd he hv),
              ite_eq_right_iff.mpr (fun he ↦ absurd he hj)]
      rw [heq, sum_ite_eq_const]
    · have h0 : (∑ j : Fin (n - D), if i.1 = j.1 + D then σ₀ ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun he ↦ absurd he (by omega)
      rw [h0]; positivity
  calc ∑ j : Fin (n - D), |diffCovMatrix n D σ₀ i j|
      ≤ ∑ j : Fin (n - D), ((if j = i then 2 * σ₀ ^ 2 else 0) +
          (if j.1 = i.1 + D then σ₀ ^ 2 else 0) + (if i.1 = j.1 + D then σ₀ ^ 2 else 0)) :=
        Finset.sum_le_sum fun j _ ↦ hpoint j
    _ = (∑ j : Fin (n - D), if j = i then 2 * σ₀ ^ 2 else 0) +
          (∑ j : Fin (n - D), if j.1 = i.1 + D then σ₀ ^ 2 else 0) +
          (∑ j : Fin (n - D), if i.1 = j.1 + D then σ₀ ^ 2 else 0) := by
        simp [Finset.sum_add_distrib]
    _ ≤ 2 * σ₀ ^ 2 + σ₀ ^ 2 + σ₀ ^ 2 := by rw [sum_ite_eq_const]; linarith
    _ = 4 * σ₀ ^ 2 := by ring

/-- Explicit error constant `C₈ = 2 * C₆ * C₁₁ + 2` in Lemma 9
for Setting 1(a). -/
noncomputable def trendErrorConstSettingA (C₆ : ℝ) (B rQ : ℕ) : ℝ :=
  2 * C₆ * traceConstSettingA B rQ + 2

lemma trendErrorConstSettingA_def (C₆ : ℝ) (B rQ : ℕ) :
    trendErrorConstSettingA C₆ B rQ = 2 * C₆ * traceConstSettingA B rQ + 2 := by rfl

lemma trendErrorConstSettingA_pos {C₆ : ℝ} (hC₆ : 0 < C₆) {B : ℕ} (hB : 0 < B) (rQ : ℕ) :
    0 < trendErrorConstSettingA C₆ B rQ := by
  rw [trendErrorConstSettingA_def]; have htr := traceConstSettingA_pos hB rQ; positivity

/-- Explicit error constant `C₈ = 2 * C₆ * C₁₁ + 2` in Lemma 9
for Setting 1(b). -/
noncomputable def trendErrorConstSettingB (C₆ : ℝ) (B d : ℕ) : ℝ :=
  2 * C₆ * traceConstSettingB B d + 2

lemma trendErrorConstSettingB_def (C₆ : ℝ) (B d : ℕ) :
    trendErrorConstSettingB C₆ B d = 2 * C₆ * traceConstSettingB B d + 2 := by rfl

lemma trendErrorConstSettingB_pos {C₆ : ℝ} (hC₆ : 0 < C₆) {B : ℕ} (hB : 0 < B) (d : ℕ) :
    0 < trendErrorConstSettingB C₆ B d := by
  rw [trendErrorConstSettingB_def]; have htr := traceConstSettingB_pos hB d; positivity

lemma measurable_sum_sq_hatOp {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {ι : Type*}
    [Fintype ι] (H : Matrix (Fin m) ι ℝ) {e : Ω → ι → ℝ}
    (hmeas : ∀ u : ι, Measurable (fun ω ↦ e ω u)) :
    Measurable (fun ω ↦ ∑ i : Fin m, ((H *ᵥ e ω) i) ^ 2) := by
  refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact (Finset.measurable_fun_sum _ fun u _ ↦ measurable_const.mul (hmeas u)).pow_const 2

lemma probReal_noise_hatOp_settingA_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B rQ : ℕ} (hB : 0 < B) (hn : 4 * B * (rQ + 1) ≤ n)
    (hlog : 0 < Real.log n) (model : STADNoiseModel P n) (l : Bool) (mk : Fin (rQ + 1) → Fin B) :
    let X := trendDesignMatrix n rQ
    let U := samplingUnion n B rQ l mk
    P.real {ω | model.σ₀ ^ 2 * Real.log n <
        ∑ i : Fin n, ((olsHatOp X U *ᵥ fun u : U ↦ model.ε ω u.1) i) ^ 2} ≤
      traceConstSettingA B rQ / Real.log n := by
  intro X U
  obtain ⟨hmem, hzero, hcov⟩ := noise_coord_memLp_zero_cov model
  have hcov_row : ∀ u : U,
      ∑ v : U, |cov[fun ω ↦ model.ε ω u.1, fun ω ↦ model.ε ω v.1; P]| ≤ 1 * model.σ₀ ^ 2 := by
    intro u; rw [one_mul]
    have heq : (∑ v : U, |cov[fun ω ↦ model.ε ω u.1, fun ω ↦ model.ε ω v.1; P]|) =
        ∑ v : U, if v = u then model.σ₀ ^ 2 else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by
        rw [hcov u.1 v.1]
        by_cases hvu : v = u
        · subst hvu; simp [abs_of_nonneg (sq_nonneg model.σ₀)]
        · have huv : u.1 ≠ v.1 := fun h ↦ hvu (Subtype.ext h.symm)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv), abs_zero,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hvu)]
    rw [heq, sum_ite_eq_const]
  simpa [one_mul] using
    probReal_sum_sq_hatOp_mulVec_gt_le (olsHatOp X U) zero_le_one
      (sum_sq_olsHatOp_settingA_le hB hn l mk) hlog model
      (fun u : U ↦ hmem u.1) (fun u : U ↦ hzero u.1) hcov_row

lemma probReal_noise_hatOp_settingB_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n D B d : ℕ} (hB : 0 < B) (hD : 0 < D) (h2D : 2 * D ≤ n)
    (hn : 4 * B * (d + 1) ≤ n - D) (hlog : 0 < Real.log n) (model : STADNoiseModel P n)
    (l : Bool) (mk : Fin (d + 1) → Fin B) :
    let X := diffDesignMatrix n D (d + 1)
    let U := samplingUnion (n - D) B d l mk
    P.real {ω | model.σ₀ ^ 2 * Real.log n <
        ∑ i : Fin (n - D),
          ((olsHatOp X U *ᵥ fun u : U ↦ diffVec n D (model.ε ω) u.1) i) ^ 2} ≤
      (4 * traceConstSettingB B d) / Real.log n := by
  intro X U
  have hmem : ∀ i : Fin (n - D), MemLp (fun ω ↦ diffVec n D (model.ε ω) i) 2 P := fun i ↦ by
    have h1 := (model.hlaw ⟨i.1 + D, by omega⟩).memLp (memLp_id_gaussianReal 2)
    have h2 := (model.hlaw ⟨i.1, by omega⟩).memLp (memLp_id_gaussianReal 2)
    have heq : (fun ω ↦ diffVec n D (model.ε ω) i) =
        (fun ω ↦ model.ε ω ⟨i.1 + D, by omega⟩) - (fun ω ↦ model.ε ω ⟨i.1, by omega⟩) :=
      funext fun ω ↦ diffVec_apply n D (model.ε ω) i
    rw [heq]; exact h1.sub h2
  have hcov_row : ∀ u : U,
      ∑ v : U, |cov[fun ω ↦ diffVec n D (model.ε ω) u.1,
        fun ω ↦ diffVec n D (model.ε ω) v.1; P]| ≤ 4 * model.σ₀ ^ 2 := fun u ↦ by
    simp_rw [diffVec_noise_covariance model hD]
    rw [Finset.sum_coe_sort U (fun x ↦ |diffCovMatrix n D model.σ₀ u.1 x|)]
    exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _).trans
      (diffCovMatrix_row_abs_sum_le n D hD model.σ₀ u.1)
  exact probReal_sum_sq_hatOp_mulVec_gt_le (olsHatOp X U) (by norm_num)
    (sum_sq_olsHatOp_settingB_le hB hD h2D hn l mk) hlog model
    (fun u : U ↦ hmem u.1) (fun u : U ↦ diffVec_noise_integral_eq_zero model D u.1) hcov_row

/-- Uniform single-sample trend estimation bound over ALL `(l, mk)`, `β`, and `W` in
Setting 1(a) (union bound across all `2 * B ^ (rQ + 1)` subsample choices). -/
theorem lemma_trendEstimation_uniform_settingA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B rQ : ℕ} (hB : 0 < B) (hn : 4 * B * (rQ + 1) ≤ n)
    (hlog : 0 < Real.log n) (model : STADNoiseModel P n)
    (A : AnomalyPartition n) (μ : Fin A.K → ℝ) (C₆ : ℝ) :
    1 - ((2 * (B : ℝ) ^ (rQ + 1)) * traceConstSettingA B rQ) / Real.log n ≤
      P.real {ω | ∀ (l : Bool) (mk : Fin (rQ + 1) → Fin B),
        ¬ IsAnomalousSet A (samplingUnion n B rQ l mk) →
        ∀ (β : Fin (rQ + 1) → ℝ) (W : Fin n → ℝ),
          ∑ i : Fin n, W i ^ 2 ≤ C₆ * model.σ₀ ^ 2 * Real.log n →
          ∑ i : Fin n,
            (l2TrendEstimate (trendDesignMatrix n rQ) (samplingUnion n B rQ l mk)
              (A.signal μ + trendDesignMatrix n rQ *ᵥ β + W + model.ε ω) i -
              (trendDesignMatrix n rQ *ᵥ β) i) ^ 2 ≤
            trendErrorConstSettingA C₆ B rQ * model.σ₀ ^ 2 * Real.log n} := by
  let X := trendDesignMatrix n rQ
  let Param := Bool × (Fin (rQ + 1) → Fin B)
  let badEvent : Param → Set Ω := fun p ↦
    let U := samplingUnion n B rQ p.1 p.2
    {ω | model.σ₀ ^ 2 * Real.log n <
      ∑ i : Fin n, ((olsHatOp X U *ᵥ fun u : U ↦ model.ε ω u.1) i) ^ 2}
  have hunion_meas : MeasurableSet (⋃ p : Param, badEvent p) :=
    MeasurableSet.iUnion fun p ↦ measurableSet_lt measurable_const
      (measurable_sum_sq_hatOp (olsHatOp X (samplingUnion n B rQ p.1 p.2))
        fun u ↦ model.hmeas u.1)
  have hsub_compl : (⋃ p : Param, badEvent p)ᶜ ⊆
      {ω | ∀ (l : Bool) (mk : Fin (rQ + 1) → Fin B),
        ¬ IsAnomalousSet A (samplingUnion n B rQ l mk) →
        ∀ (β : Fin (rQ + 1) → ℝ) (W : Fin n → ℝ),
          ∑ i : Fin n, W i ^ 2 ≤ C₆ * model.σ₀ ^ 2 * Real.log n →
          ∑ i : Fin n,
            (l2TrendEstimate X (samplingUnion n B rQ l mk)
              (A.signal μ + X *ᵥ β + W + model.ε ω) i - (X *ᵥ β) i) ^ 2 ≤
            trendErrorConstSettingA C₆ B rQ * model.σ₀ ^ 2 * Real.log n} := by
    intro ω hω l mk hU β W hW
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hω
    have hnoise_le : ∑ i : Fin n, ((olsHatOp X (samplingUnion n B rQ l mk) *ᵥ
        fun u : samplingUnion n B rQ l mk ↦ model.ε ω u.1) i) ^ 2 ≤
        model.σ₀ ^ 2 * Real.log n := not_lt.mp (hω (l, mk))
    have hdet := sum_sq_l2TrendEstimate_sub_trend_le X (samplingUnion n B rQ l mk)
      (isUnit_det_gramMatrix_restrictedDesign_trend hB hn l mk)
      A μ hU β W (model.ε ω) (sum_sq_olsHatOp_settingA_le hB hn l mk)
    have htr_pos := traceConstSettingA_pos hB rQ; rw [trendErrorConstSettingA_def]; nlinarith
  have hbad_sum : P.real (⋃ p : Param, badEvent p) ≤
      ((2 * (B : ℝ) ^ (rQ + 1)) * traceConstSettingA B rQ) / Real.log n := by
    calc P.real (⋃ p : Param, badEvent p)
        ≤ ∑ p : Param, P.real (badEvent p) := measureReal_iUnion_fintype_le badEvent
      _ ≤ ∑ _p : Param, (traceConstSettingA B rQ / Real.log n) :=
          Finset.sum_le_sum fun p _ ↦ probReal_noise_hatOp_settingA_gt_le hB hn hlog model p.1 p.2
      _ = (Fintype.card Param : ℝ) * (traceConstSettingA B rQ / Real.log n) := by
          simp [Finset.sum_const]
      _ = ((2 * (B : ℝ) ^ (rQ + 1)) * traceConstSettingA B rQ) / Real.log n := by
          have hcard : (Fintype.card Param : ℝ) = 2 * (B : ℝ) ^ (rQ + 1) := by
            simp [Param, Fintype.card_prod, Fintype.card_fin]
          rw [hcard]; ring
  calc 1 - ((2 * (B : ℝ) ^ (rQ + 1)) * traceConstSettingA B rQ) / Real.log n
      ≤ 1 - P.real (⋃ p : Param, badEvent p) := sub_le_sub_left hbad_sum 1
    _ = P.real (⋃ p : Param, badEvent p)ᶜ := (probReal_compl_eq_one_sub hunion_meas).symm
    _ ≤ _ := measureReal_mono hsub_compl

/-- Single-sample finite-sample trend estimation bound for Setting 1(a) of Lemma 9. -/
theorem lemma_trendEstimation_settingA_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B rQ : ℕ} (hB : 0 < B) (hn : 4 * B * (rQ + 1) ≤ n)
    (hlog : 0 < Real.log n) (model : STADNoiseModel P n)
    (A : AnomalyPartition n) (μ : Fin A.K → ℝ) (l : Bool) (mk : Fin (rQ + 1) → Fin B)
    (hU : ¬ IsAnomalousSet A (samplingUnion n B rQ l mk))
    (β : Fin (rQ + 1) → ℝ) (W : Fin n → ℝ) (C₆ : ℝ)
    (hW : ∑ i : Fin n, W i ^ 2 ≤ C₆ * model.σ₀ ^ 2 * Real.log n) :
    let X := trendDesignMatrix n rQ
    let U := samplingUnion n B rQ l mk
    P.real {ω | trendErrorConstSettingA C₆ B rQ * model.σ₀ ^ 2 * Real.log n <
        ∑ i : Fin n,
          (l2TrendEstimate X U (A.signal μ + X *ᵥ β + W + model.ε ω) i - (X *ᵥ β) i) ^ 2} ≤
      traceConstSettingA B rQ / Real.log n := by
  intro X U
  have hsub : {ω | trendErrorConstSettingA C₆ B rQ * model.σ₀ ^ 2 * Real.log n <
        ∑ i : Fin n,
          (l2TrendEstimate X U (A.signal μ + X *ᵥ β + W + model.ε ω) i - (X *ᵥ β) i) ^ 2} ⊆
      {ω | model.σ₀ ^ 2 * Real.log n <
        ∑ i : Fin n, ((olsHatOp X U *ᵥ fun u : U ↦ model.ε ω u.1) i) ^ 2} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra hle; push Not at hle
    have hdet := sum_sq_l2TrendEstimate_sub_trend_le X U
      (isUnit_det_gramMatrix_restrictedDesign_trend hB hn l mk)
      A μ hU β W (model.ε ω) (sum_sq_olsHatOp_settingA_le hB hn l mk)
    have htr_pos := traceConstSettingA_pos hB rQ; rw [trendErrorConstSettingA_def] at hω; nlinarith
  exact (measureReal_mono hsub).trans (probReal_noise_hatOp_settingA_gt_le hB hn hlog model l mk)

/-- Lemma 9 (`\label{lemma:trendEstimation}`, Setting 1(a)): single-sample asymptotic
consistency `P_n((T̂_U - T)ᵀ (T̂_U - T) > C₈ σ₀,n² log n) → 0` as `n → ∞`. -/
theorem lemma_trendEstimation_settingA {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (model : ∀ n, STADNoiseModel (P n) n)
    {B rQ : ℕ} (hB : 0 < B) {C₆ : ℝ} (hC₆ : 0 < C₆)
    (A : (m : ℕ) → AnomalyPartition m) (μ : (m : ℕ) → Fin (A m).K → ℝ)
    (l : ℕ → Bool) (mk : (m : ℕ) → Fin (rQ + 1) → Fin B)
    (hU : ∀ᶠ n in Filter.atTop, ¬ IsAnomalousSet (A n) (samplingUnion n B rQ (l n) (mk n)))
    (β : (m : ℕ) → Fin (rQ + 1) → ℝ) (W : (m : ℕ) → Fin m → ℝ)
    (hW : ∀ᶠ n in Filter.atTop, ∑ i : Fin n, W n i ^ 2 ≤ C₆ * (model n).σ₀ ^ 2 * Real.log n) :
    ∃ C₈ > 0, Filter.Tendsto
      (fun n ↦ (P n).real {ω | C₈ * (model n).σ₀ ^ 2 * Real.log n <
        ∑ i : Fin n,
          (l2TrendEstimate (trendDesignMatrix n rQ) (samplingUnion n B rQ (l n) (mk n))
            ((A n).signal (μ n) + trendDesignMatrix n rQ *ᵥ β n + W n + (model n).ε ω) i -
            (trendDesignMatrix n rQ *ᵥ β n) i) ^ 2})
      Filter.atTop (𝓝 0) := by
  refine ⟨trendErrorConstSettingA C₆ B rQ, trendErrorConstSettingA_pos hC₆ hB rQ, ?_⟩
  have hlog_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hupper : Filter.Tendsto (fun n : ℕ ↦ traceConstSettingA B rQ / Real.log n)
      Filter.atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hU, hW, Filter.eventually_ge_atTop (max 3 (4 * B * (rQ + 1)))] with n hnU hnW hn3
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact lemma_trendEstimation_settingA_bound hB (by omega) hlog_pos (model n)
    (A n) (μ n) (l n) (mk n) hnU (β n) (W n) C₆ hnW

/-- Uniform single-sample trend estimation bound over ALL `(l, mk)`, `β_D`, and `W_D` in
Setting 1(b) (union bound across all `2 * B ^ (d + 1)` subsample choices). -/
theorem lemma_trendEstimation_uniform_settingB {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n D B d : ℕ} (hB : 0 < B) (hD : 0 < D) (h2D : 2 * D ≤ n)
    (hn : 4 * B * (d + 1) ≤ n - D) (hlog : 0 < Real.log n) (model : STADNoiseModel P n)
    (A_D : AnomalyPartition (n - D)) (μ_D : Fin A_D.K → ℝ) (C₆ : ℝ) :
    1 - ((2 * (B : ℝ) ^ (d + 1)) * (4 * traceConstSettingB B d)) / Real.log n ≤
      P.real {ω | ∀ (l : Bool) (mk : Fin (d + 1) → Fin B),
        ¬ IsAnomalousSet A_D (samplingUnion (n - D) B d l mk) →
        ∀ (β_D : Fin (d + 1) → ℝ) (W_D : Fin (n - D) → ℝ),
          ∑ i : Fin (n - D), W_D i ^ 2 ≤ C₆ * model.σ₀ ^ 2 * Real.log n →
          ∑ i : Fin (n - D),
            (l2TrendEstimate (diffDesignMatrix n D (d + 1)) (samplingUnion (n - D) B d l mk)
              (A_D.signal μ_D + diffDesignMatrix n D (d + 1) *ᵥ β_D + W_D +
                diffVec n D (model.ε ω)) i -
              (diffDesignMatrix n D (d + 1) *ᵥ β_D) i) ^ 2 ≤
            trendErrorConstSettingB C₆ B d * model.σ₀ ^ 2 * Real.log n} := by
  let X := diffDesignMatrix n D (d + 1)
  let Param := Bool × (Fin (d + 1) → Fin B)
  let badEvent : Param → Set Ω := fun p ↦
    let U := samplingUnion (n - D) B d p.1 p.2
    {ω | model.σ₀ ^ 2 * Real.log n <
      ∑ i : Fin (n - D), ((olsHatOp X U *ᵥ fun u : U ↦ diffVec n D (model.ε ω) u.1) i) ^ 2}
  have hdiff_meas : ∀ i : Fin (n - D), Measurable (fun ω ↦ diffVec n D (model.ε ω) i) := fun i ↦ by
    simp_rw [diffVec_apply]; exact (model.hmeas _).sub (model.hmeas _)
  have hunion_meas : MeasurableSet (⋃ p : Param, badEvent p) :=
    MeasurableSet.iUnion fun p ↦ measurableSet_lt measurable_const
      (measurable_sum_sq_hatOp (olsHatOp X (samplingUnion (n - D) B d p.1 p.2))
        fun u ↦ hdiff_meas u.1)
  have hsub_compl : (⋃ p : Param, badEvent p)ᶜ ⊆
      {ω | ∀ (l : Bool) (mk : Fin (d + 1) → Fin B),
        ¬ IsAnomalousSet A_D (samplingUnion (n - D) B d l mk) →
        ∀ (β_D : Fin (d + 1) → ℝ) (W_D : Fin (n - D) → ℝ),
          ∑ i : Fin (n - D), W_D i ^ 2 ≤ C₆ * model.σ₀ ^ 2 * Real.log n →
          ∑ i : Fin (n - D),
            (l2TrendEstimate X (samplingUnion (n - D) B d l mk)
              (A_D.signal μ_D + X *ᵥ β_D + W_D + diffVec n D (model.ε ω)) i -
              (X *ᵥ β_D) i) ^ 2 ≤
            trendErrorConstSettingB C₆ B d * model.σ₀ ^ 2 * Real.log n} := by
    intro ω hω l mk hU β_D W_D hW
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hω
    have hnoise_le : ∑ i : Fin (n - D), ((olsHatOp X (samplingUnion (n - D) B d l mk) *ᵥ
        fun u : samplingUnion (n - D) B d l mk ↦ diffVec n D (model.ε ω) u.1) i) ^ 2 ≤
        model.σ₀ ^ 2 * Real.log n := not_lt.mp (hω (l, mk))
    have hdet := sum_sq_l2TrendEstimate_sub_trend_le X (samplingUnion (n - D) B d l mk)
      (isUnit_det_gramMatrix_restrictedDesign_diff hB hD h2D hn l mk)
      A_D μ_D hU β_D W_D (diffVec n D (model.ε ω)) (sum_sq_olsHatOp_settingB_le hB hD h2D hn l mk)
    have htr_pos := traceConstSettingB_pos hB d; rw [trendErrorConstSettingB_def]; nlinarith
  have hbad_sum : P.real (⋃ p : Param, badEvent p) ≤
      ((2 * (B : ℝ) ^ (d + 1)) * (4 * traceConstSettingB B d)) / Real.log n := by
    calc P.real (⋃ p : Param, badEvent p)
        ≤ ∑ p : Param, P.real (badEvent p) := measureReal_iUnion_fintype_le badEvent
      _ ≤ ∑ _p : Param, ((4 * traceConstSettingB B d) / Real.log n) :=
          Finset.sum_le_sum fun p _ ↦
            probReal_noise_hatOp_settingB_gt_le hB hD h2D hn hlog model p.1 p.2
      _ = (Fintype.card Param : ℝ) * ((4 * traceConstSettingB B d) / Real.log n) := by
          simp [Finset.sum_const]
      _ = ((2 * (B : ℝ) ^ (d + 1)) * (4 * traceConstSettingB B d)) / Real.log n := by
          have hcard : (Fintype.card Param : ℝ) = 2 * (B : ℝ) ^ (d + 1) := by
            simp [Param, Fintype.card_prod, Fintype.card_fin]
          rw [hcard]; ring
  calc 1 - ((2 * (B : ℝ) ^ (d + 1)) * (4 * traceConstSettingB B d)) / Real.log n
      ≤ 1 - P.real (⋃ p : Param, badEvent p) := sub_le_sub_left hbad_sum 1
    _ = P.real (⋃ p : Param, badEvent p)ᶜ := (probReal_compl_eq_one_sub hunion_meas).symm
    _ ≤ _ := measureReal_mono hsub_compl

/-- Single-sample finite-sample trend estimation bound for Setting 1(b) of Lemma 9. -/
theorem lemma_trendEstimation_settingB_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n D B d : ℕ} (hB : 0 < B) (hD : 0 < D) (h2D : 2 * D ≤ n)
    (hn : 4 * B * (d + 1) ≤ n - D) (hlog : 0 < Real.log n) (model : STADNoiseModel P n)
    (A_D : AnomalyPartition (n - D)) (μ_D : Fin A_D.K → ℝ) (l : Bool) (mk : Fin (d + 1) → Fin B)
    (hU : ¬ IsAnomalousSet A_D (samplingUnion (n - D) B d l mk))
    (β_D : Fin (d + 1) → ℝ) (W_D : Fin (n - D) → ℝ) (C₆ : ℝ)
    (hW : ∑ i : Fin (n - D), W_D i ^ 2 ≤ C₆ * model.σ₀ ^ 2 * Real.log n) :
    let X := diffDesignMatrix n D (d + 1)
    let U := samplingUnion (n - D) B d l mk
    P.real {ω | trendErrorConstSettingB C₆ B d * model.σ₀ ^ 2 * Real.log n <
        ∑ i : Fin (n - D),
          (l2TrendEstimate X U
            (A_D.signal μ_D + X *ᵥ β_D + W_D + diffVec n D (model.ε ω)) i - (X *ᵥ β_D) i) ^ 2} ≤
      (4 * traceConstSettingB B d) / Real.log n := by
  intro X U
  have hsub : {ω | trendErrorConstSettingB C₆ B d * model.σ₀ ^ 2 * Real.log n <
        ∑ i : Fin (n - D),
          (l2TrendEstimate X U
            (A_D.signal μ_D + X *ᵥ β_D + W_D + diffVec n D (model.ε ω)) i - (X *ᵥ β_D) i) ^ 2} ⊆
      {ω | model.σ₀ ^ 2 * Real.log n <
        ∑ i : Fin (n - D), ((olsHatOp X U *ᵥ fun u : U ↦ diffVec n D (model.ε ω) u.1) i) ^ 2} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra hle; push Not at hle
    have hdet := sum_sq_l2TrendEstimate_sub_trend_le X U
      (isUnit_det_gramMatrix_restrictedDesign_diff hB hD h2D hn l mk)
      A_D μ_D hU β_D W_D (diffVec n D (model.ε ω)) (sum_sq_olsHatOp_settingB_le hB hD h2D hn l mk)
    have htr_pos := traceConstSettingB_pos hB d; rw [trendErrorConstSettingB_def] at hω; nlinarith
  exact (measureReal_mono hsub).trans
    (probReal_noise_hatOp_settingB_gt_le hB hD h2D hn hlog model l mk)

/-- Lemma 9 (`\label{lemma:trendEstimation}`, Setting 1(b)): single-sample asymptotic
consistency `P_n((T̂_{D,U} - T_D)ᵀ (T̂_{D,U} - T_D) > C₈ σ₀,n² log n) → 0` as `n → ∞`. -/
theorem lemma_trendEstimation_settingB {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (model : ∀ n, STADNoiseModel (P n) n)
    {B d : ℕ} (hB : 0 < B) {C₆ : ℝ} (hC₆ : 0 < C₆)
    (D : ℕ → ℕ) (hD : ∀ᶠ n in Filter.atTop, 0 < D n)
    (h2D : ∀ᶠ n in Filter.atTop, 2 * D n ≤ n)
    (hn : ∀ᶠ n in Filter.atTop, 4 * B * (d + 1) ≤ n - D n)
    (A_D : (m : ℕ) → AnomalyPartition m) (μ_D : (m : ℕ) → Fin (A_D m).K → ℝ)
    (l : ℕ → Bool) (mk : (m : ℕ) → Fin (d + 1) → Fin B)
    (hU : ∀ᶠ n in Filter.atTop,
      ¬ IsAnomalousSet (A_D (n - D n)) (samplingUnion (n - D n) B d (l n) (mk n)))
    (β_D : (m : ℕ) → Fin (d + 1) → ℝ) (W_D : (m : ℕ) → Fin m → ℝ)
    (hW : ∀ᶠ n in Filter.atTop,
      ∑ i : Fin (n - D n), W_D (n - D n) i ^ 2 ≤ C₆ * (model n).σ₀ ^ 2 * Real.log n) :
    ∃ C₈ > 0, Filter.Tendsto
      (fun n ↦ (P n).real {ω | C₈ * (model n).σ₀ ^ 2 * Real.log n <
        ∑ i : Fin (n - D n),
          (l2TrendEstimate (diffDesignMatrix n (D n) (d + 1))
            (samplingUnion (n - D n) B d (l n) (mk n))
            ((A_D (n - D n)).signal (μ_D (n - D n)) +
              diffDesignMatrix n (D n) (d + 1) *ᵥ β_D (n - D n) + W_D (n - D n) +
              diffVec n (D n) ((model n).ε ω)) i -
            (diffDesignMatrix n (D n) (d + 1) *ᵥ β_D (n - D n)) i) ^ 2})
      Filter.atTop (𝓝 0) := by
  refine ⟨trendErrorConstSettingB C₆ B d, trendErrorConstSettingB_pos hC₆ hB d, ?_⟩
  have hlog_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hupper : Filter.Tendsto (fun n : ℕ ↦ (4 * traceConstSettingB B d) / Real.log n)
      Filter.atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hD, h2D, hn, hU, hW, Filter.eventually_ge_atTop 3] with n hnD hn2D hnm hnU hnW hn3
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact lemma_trendEstimation_settingB_bound hB hnD hn2D hnm hlog_pos (model n)
    (A_D (n - D n)) (μ_D (n - D n)) (l n) (mk n) hnU (β_D (n - D n)) (W_D (n - D n)) C₆ hnW

end TrendEstimation

end Papers.arxiv_2508_21128
