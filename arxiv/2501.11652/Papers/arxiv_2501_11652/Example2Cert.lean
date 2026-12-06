module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_11652.Defs
public import Papers.arxiv_2501_11652.KernelReduction
public import Papers.arxiv_2501_11652.PeriodicPiecewise
public import Papers.arxiv_2501_11652.ConstantSignGeneral
public import Papers.arxiv_2501_11652.ConstantSignGeneralMin
public import Papers.arxiv_2501_11652.ConstantSignGeneralAnalysis

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2501_11652.ReflectionGreen
import Papers.arxiv_2501_11652.ReflectionGreenSign
import Papers.arxiv_2501_11652.SecondOrderGreen

/-!
# Analytical Certification of Positivity of `\overline{H}_{0.21, 0.2}` for `T = 1.6`

Certification of `T = 8 / 5`, `m = 21 / 100`, `M = 1 / 5` from Example 6.6 of `arXiv:2501.11652v2`
(`Artigo-reflection-piecewise-periodico-v2.tex`, lines 2420–2429) under standard Lean axioms:
`nonEigenvalue_twenty_one_hundredths_eight_fifths`, `pieceMatrix_eight_fifths_bounds`,
`det_pieceMatrix_eight_fifths_mem_Icc`, `isUnit_det_pieceMatrix_eight_fifths`,
`pieceMatrix_inv_eight_fifths_bounds`, `reflPieceGreen_eight_fifths_pos`, and
`reflPieceGreenMinConjecture_eight_fifths`. Source discrepancies: none (`1.23` at line 2424 is
`1.2289...`).
-/

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2501_11652

public section

private lemma nonneg_on_Ici_of_deriv_cert {f df : ℝ → ℝ} (h0 : f 0 = 0)
    (hdf : ∀ t, HasDerivAt f (df t) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ df t) :
    ∀ t, 0 ≤ t → 0 ≤ f t := fun t ht ↦ by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun u _ ↦ (hdf u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hdf u).differentiableAt.differentiableWithinAt)
    fun u hu ↦ by rw [(hdf u).deriv]; exact hnn u (interior_Ici (α := ℝ) ▸ hu).le
  simpa [h0] using hm (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
private lemma sin_cos_poly_cert {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x ∧ Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 ∧
      x - x ^ 3 / 6 ≤ Real.sin x ∧ Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h1 : ∀ t, 0 ≤ t → 0 ≤ t - Real.sin t :=
    nonneg_on_Ici_of_deriv_cert (by simp) (fun t ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
      fun t _ ↦ by linarith [Real.cos_le_one t]
  have h2 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) :=
    nonneg_on_Ici_of_deriv_cert (by norm_num) (fun t ↦ ((Real.hasDerivAt_cos t).sub
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by ring))
      h1
  have h3 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) :=
    nonneg_on_Ici_of_deriv_cert (by norm_num) (fun t ↦ ((Real.hasDerivAt_sin t).sub
      ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring)) h2
  have h4 : ∀ t, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t :=
    nonneg_on_Ici_of_deriv_cert (by norm_num) (fun t ↦ ((((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
      (Real.hasDerivAt_cos t)).congr_deriv (by ring)) h3
  have h5 : ∀ t, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t :=
    nonneg_on_Ici_of_deriv_cert (by norm_num) (fun t ↦ ((((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
      (Real.hasDerivAt_sin t)).congr_deriv (by ring)) h4
  exact ⟨by linarith [h2 x hx], by linarith [h5 x hx], by linarith [h3 x hx], by linarith [h4 x hx]⟩
private lemma sin_mem_cert {u lo hi : ℝ} (hu : 0 ≤ u := by norm_num)
    (hlo : lo ≤ (21 / 100) * u - ((21 / 100) * u) ^ 3 / 6 := by norm_num)
    (hhi : (21 / 100) * u - ((21 / 100) * u) ^ 3 / 6 + ((21 / 100) * u) ^ 5 / 120 ≤ hi :=
      by norm_num) : Real.sin ((21 / 100) * u) ∈ Icc lo hi :=
  let hp := sin_cos_poly_cert (by linarith : 0 ≤ (21 / 100 : ℝ) * u)
  ⟨hlo.trans hp.2.2.1, hp.2.1.trans hhi⟩
private lemma cos_mem_cert {u lo hi : ℝ}
    (hlo : lo ≤ 1 - ((21 / 100) * |u|) ^ 2 / 2 := by norm_num)
    (hhi : 1 - ((21 / 100) * |u|) ^ 2 / 2 + ((21 / 100) * |u|) ^ 4 / 24 ≤ hi := by norm_num) :
    Real.cos ((21 / 100) * u) ∈ Icc lo hi := by
  have hp := sin_cos_poly_cert (by positivity : 0 ≤ (21 / 100 : ℝ) * |u|)
  have heq : Real.cos ((21 / 100) * |u|) = Real.cos ((21 / 100) * u) := by
    rcases le_or_gt 0 u with h | h; · rw [abs_of_nonneg h]
    rw [abs_of_neg h, mul_neg, Real.cos_neg]
  exact heq ▸ ⟨hlo.trans hp.1, hp.2.2.2.trans hhi⟩
private lemma trig_table_cert :
    Real.sin ((21 / 100) * (2 / 5)) ∈ Icc (839 / 10000) (21 / 250) ∧
    Real.cos ((21 / 100) * (2 / 5)) ∈ Icc (2491 / 2500) (1993 / 2000) ∧
    Real.sin ((21 / 100) * (3 / 5)) ∈ Icc (157 / 1250) (1257 / 10000) ∧
    Real.cos ((21 / 100) * (3 / 5)) ∈ Icc (124 / 125) (9921 / 10000) ∧
    Real.sin ((21 / 100) * 1) ∈ Icc (521 / 2500) (417 / 2000) ∧
    Real.cos ((21 / 100) * 1) ∈ Icc (9779 / 10000) (9781 / 10000) ∧
    Real.sin ((21 / 100) * (8 / 5)) ∈ Icc (206 / 625) (1649 / 5000) ∧
    Real.cos ((21 / 100) * (8 / 5)) ∈ Icc (1887 / 2000) (9441 / 10000) :=
  ⟨sin_mem_cert, cos_mem_cert, sin_mem_cert, cos_mem_cert,
   sin_mem_cert, cos_mem_cert, sin_mem_cert, cos_mem_cert⟩
private lemma div_mem_Icc_cert {num den nlo nhi dlo dhi lo hi : ℝ}
    (hnum : num ∈ Icc nlo nhi) (hden : den ∈ Icc dlo dhi) (hdlo : 0 < dlo := by norm_num)
    (hlo1 : lo * dlo ≤ nlo := by norm_num) (hlo2 : lo * dhi ≤ nlo := by norm_num)
    (hhi1 : nhi ≤ hi * dlo := by norm_num) (hhi2 : nhi ≤ hi * dhi := by norm_num) :
    num / den ∈ Icc lo hi := by
  have hden_pos : 0 < den := hdlo.trans_le hden.1
  refine ⟨(le_div_iff₀ hden_pos).mpr ?_, (div_le_iff₀ hden_pos).mpr ?_⟩
  · rcases le_or_gt 0 lo with h | h
    exacts [(mul_le_mul_of_nonneg_left hden.2 h).trans (hlo2.trans hnum.1),
      (mul_le_mul_of_nonpos_left hden.1 h.le).trans (hlo1.trans hnum.1)]
  · rcases le_or_gt 0 hi with h | h
    exacts [hnum.2.trans (hhi1.trans (mul_le_mul_of_nonneg_left hden.1 h)),
      hnum.2.trans (hhi2.trans (mul_le_mul_of_nonpos_left hden.2 h.le))]

/-- Non-eigenvalue verification `(21 / 100) ≠ k * π / (8 / 5)` for all `k : ℤ` (`T = 8 / 5`,
`m = 21 / 100`), since `0 < (21 / 100) * (8 / 5) < π / 4`. -/
theorem nonEigenvalue_twenty_one_hundredths_eight_fifths :
    ∀ k : ℤ, (21 / 100 : ℝ) ≠ k * Real.pi / (8 / 5) := by
  rw [nonEigenvalue_iff_ne_zero_and_sin_ne_zero (by norm_num : (0 : ℝ) < 8 / 5)]
  exact ⟨by norm_num,
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 206 / 625) trig_table_cert.2.2.2.2.2.2.1.1).ne'⟩

/-! ### 1. Exact antiderivative formulas on subintervals of `[-8/5, 8/5]` -/

private lemma floor_eight_fifths : ⌊(8 / 5 : ℝ)⌋ = 1 :=
  Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
/-- Index `-1` in `PieceIndex (8 / 5)`. -/
@[expose] noncomputable def idxM1 : PieceIndex (8 / 5) := ⟨-1, by
  change -1 ∈ Icc (-⌊(8 / 5 : ℝ)⌋) ⌊(8 / 5 : ℝ)⌋
  rw [show ⌊(8 / 5 : ℝ)⌋ = 1 from Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩]; decide⟩
/-- Definitional unfolding of `idxM1`. -/
theorem idxM1_def : idxM1.1 = -1 := rfl
/-- Index `0` in `PieceIndex (8 / 5)`. -/
@[expose] noncomputable def idxZ0 : PieceIndex (8 / 5) := ⟨0, by
  change 0 ∈ Icc (-⌊(8 / 5 : ℝ)⌋) ⌊(8 / 5 : ℝ)⌋
  rw [show ⌊(8 / 5 : ℝ)⌋ = 1 from Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩]; decide⟩
/-- Definitional unfolding of `idxZ0`. -/
theorem idxZ0_def : idxZ0.1 = 0 := rfl
/-- Index `1` in `PieceIndex (8 / 5)`. -/
@[expose] noncomputable def idxP1 : PieceIndex (8 / 5) := ⟨1, by
  change 1 ∈ Icc (-⌊(8 / 5 : ℝ)⌋) ⌊(8 / 5 : ℝ)⌋
  rw [show ⌊(8 / 5 : ℝ)⌋ = 1 from Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩]; decide⟩
/-- Definitional unfolding of `idxP1`. -/
theorem idxP1_def : idxP1.1 = 1 := rfl
private lemma case_pieceIndex (k : PieceIndex (8 / 5)) :
    k = idxM1 ∨ k = idxZ0 ∨ k = idxP1 := by
  have hk : k.1 ∈ Icc (-⌊(8 / 5 : ℝ)⌋) ⌊(8 / 5 : ℝ)⌋ := k.2
  rw [floor_eight_fifths, mem_Icc] at hk
  rcases (by omega : k.1 = -1 ∨ k.1 = 0 ∨ k.1 = 1) with h | h | h
  exacts [Or.inl (Subtype.ext h), Or.inr (Or.inl (Subtype.ext h)), Or.inr (Or.inr (Subtype.ext h))]
private lemma univ_pieceIndex_eight_fifths :
    (Finset.univ : Finset (PieceIndex (8 / 5))) = {idxM1, idxZ0, idxP1} := by
  ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact case_pieceIndex k
private lemma idx_ne_cert : idxM1 ≠ idxZ0 ∧ idxM1 ≠ idxP1 ∧ idxZ0 ≠ idxP1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    (have hv := congr_arg Subtype.val h; norm_num [idxM1_def, idxZ0_def, idxP1_def] at hv)
private lemma sum_pieceIndex_eight_fifths (f : PieceIndex (8 / 5) → ℝ) :
    ∑ k : PieceIndex (8 / 5), f k = f idxM1 + f idxZ0 + f idxP1 := by
  obtain ⟨hne01, hne02, hne12⟩ := idx_ne_cert
  rw [univ_pieceIndex_eight_fifths, Finset.sum_insert (by simp [hne01, hne02]),
    Finset.sum_insert (by simp [hne12]), Finset.sum_singleton, add_assoc]
private lemma setIntegral_pieceInterval_m1 (f : ℝ → ℝ) :
    ∫ r in pieceInterval (8 / 5) (-1), f r = ∫ r in (-(8 / 5 : ℝ))..(-1), f r := by
  have hp : pieceInterval (8 / 5) (-1) = Icc (-(8 / 5 : ℝ)) (-1) := by
    rw [pieceInterval_neg_eq (8 / 5) (by omega : (-1 : ℤ) < 0)]; ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Icc, Int.cast_neg, Int.cast_one]
    exact ⟨fun ⟨⟨_, h2⟩, h3, _⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, h1, by linarith⟩⟩
  rw [hp, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
private lemma setIntegral_pieceInterval_p1 (f : ℝ → ℝ) :
    ∫ r in pieceInterval (8 / 5) 1, f r = ∫ r in (1 : ℝ)..(8 / 5), f r := by
  have hp : pieceInterval (8 / 5) 1 = Icc (1 : ℝ) (8 / 5) := by
    rw [pieceInterval_pos_eq (8 / 5) (by omega : (0 : ℤ) < 1)]; ext x
    simp only [mem_inter_iff, mem_Ico, mem_Icc, Int.cast_one]
    exact ⟨fun ⟨⟨h1, _⟩, _, h4⟩ ↦ ⟨h1, h4⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith⟩, by linarith, h2⟩⟩
  rw [hp, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
private lemma setIntegral_pieceInterval_z0 {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-1 : ℝ) 1)) :
    ∫ r in pieceInterval (8 / 5) 0, f r = (∫ r in (-1 : ℝ)..0, f r) + ∫ r in (0 : ℝ)..1, f r := by
  have hp : pieceInterval (8 / 5) 0 = Ioo (-1 : ℝ) 1 := by
    rw [pieceInterval_zero_eq]; ext x; simp only [mem_inter_iff, mem_Ioo, mem_Icc]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, by linarith, by linarith⟩⟩
  rw [hp, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num) |>.mpr
      (hf.mono_set (Icc_subset_Icc_right (by norm_num))))
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num) |>.mpr
      (hf.mono_set (Icc_subset_Icc_left (by norm_num))))).symm
private lemma integral_reflGreen_branch (T m t a b α β ε₁ ε₂ : ℝ) (hab : a ≤ b) (hm : m ≠ 0)
    (hε₁ : ε₁ ^ 2 = 1) (hEq : ∀ r ∈ Ioo a b, reflGreen T m t r =
      (Real.cos (m * (α + ε₁ * r)) + ε₂ * Real.sin (m * (β + ε₂ * r))) / (2 * Real.sin (m * T))) :
    ∫ r in a..b, reflGreen T m t r =
      ((ε₁ * Real.sin (m * (α + ε₁ * b)) - Real.cos (m * (β + ε₂ * b))) -
        (ε₁ * Real.sin (m * (α + ε₁ * a)) - Real.cos (m * (β + ε₂ * a)))) /
        (2 * m * Real.sin (m * T)) := by
  let F : ℝ → ℝ := fun r ↦
    (ε₁ * Real.sin (m * (α + ε₁ * r)) - Real.cos (m * (β + ε₂ * r))) / (2 * m * Real.sin (m * T))
  let g : ℝ → ℝ := fun r ↦
    (Real.cos (m * (α + ε₁ * r)) + ε₂ * Real.sin (m * (β + ε₂ * r))) / (2 * Real.sin (m * T))
  have hd : ∀ r, HasDerivAt F (g r) r := fun r ↦ by
    have lin1 : HasDerivAt (fun x ↦ m * (α + ε₁ * x)) (m * ε₁) r := by
      simpa [mul_assoc] using
        ((hasDerivAt_const r α).add ((hasDerivAt_id r).const_mul ε₁)).const_mul m
    have lin2 : HasDerivAt (fun x ↦ m * (β + ε₂ * x)) (m * ε₂) r := by
      simpa [mul_assoc] using
        ((hasDerivAt_const r β).add ((hasDerivAt_id r).const_mul ε₂)).const_mul m
    refine (((((Real.hasDerivAt_sin _).comp r lin1).const_mul ε₁).sub
      ((Real.hasDerivAt_cos _).comp r lin2)).div_const (2 * m * Real.sin (m * T))).congr_deriv ?_
    dsimp [g]; rw [show ε₁ * (Real.cos (m * (α + ε₁ * r)) * (m * ε₁)) =
      m * ε₁ ^ 2 * Real.cos (m * (α + ε₁ * r)) by ring, hε₁]
    by_cases hsin : Real.sin (m * T) = 0; · simp [hsin]
    field_simp [hm, hsin]; ring
  have hcongr : ∫ r in a..b, reflGreen T m t r = ∫ r in a..b, g r := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ r : ℝ, r ≠ b by simp [ae_iff, measure_singleton]] with r hrb hr
    rw [Set.uIoc_of_le hab] at hr; exact hEq r ⟨hr.1, hr.2.lt_of_ne hrb⟩
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by dsimp [g]; fun_prop : Continuous g).intervalIntegrable a b)]; dsimp [F]; ring
private lemma integral_reflGreen_sub_lt_neg {T m t a b : ℝ} (hm : m ≠ 0)
    (hab : a ≤ b := by norm_num) (hbt : b ≤ t := by norm_num) (htb : t + b ≤ 0 := by norm_num) :
    ∫ r in a..b, reflGreen T m t r = ((Real.sin (m * (T + t + b)) - Real.cos (m * (T + b - t))) -
      (Real.sin (m * (T + t + a)) - Real.cos (m * (T + a - t)))) / (2 * m * Real.sin (m * T)) := by
  rw [integral_reflGreen_branch T m t a b (T + t) (T - t) 1 1 hab hm (by norm_num) fun r hr ↦ by
    rw [reflGreen_of_lt (hr.2.trans_le hbt), reflGreenLower_def, abs_of_nonpos (by linarith [hr.2])]
    congr 1; exact congr_arg₂ _ (by congr 1; ring) (by rw [one_mul]; congr 1; ring)]
  rw [show T + t + 1 * b = T + t + b by ring, show T - t + 1 * b = T + b - t by ring,
    show T + t + 1 * a = T + t + a by ring, show T - t + 1 * a = T + a - t by ring,
    one_mul, one_mul]
private lemma integral_reflGreen_sub_lt_pos {T m t a b : ℝ} (hm : m ≠ 0)
    (hab : a ≤ b := by norm_num) (hbt : b ≤ t := by norm_num) (hta : 0 ≤ t + a := by norm_num) :
    ∫ r in a..b, reflGreen T m t r = ((-Real.sin (m * (T - t - b)) - Real.cos (m * (T + b - t))) -
      (-Real.sin (m * (T - t - a)) - Real.cos (m * (T + a - t)))) / (2 * m * Real.sin (m * T)) := by
  rw [integral_reflGreen_branch T m t a b (T - t) (T - t) (-1) 1 hab hm (by norm_num) fun r hr ↦ by
    rw [reflGreen_of_lt (hr.2.trans_le hbt), reflGreenLower_def, abs_of_nonneg (by linarith [hr.1])]
    congr 1; exact congr_arg₂ _ (by congr 1; ring) (by rw [one_mul]; congr 1; ring)]
  rw [show T - t + -1 * b = T - t - b by ring, show T - t + 1 * b = T + b - t by ring,
    show T - t + -1 * a = T - t - a by ring, show T - t + 1 * a = T + a - t by ring,
    neg_one_mul, neg_one_mul]
private lemma integral_reflGreen_sub_ge_neg {T m t a b : ℝ} (hm : m ≠ 0)
    (hab : a ≤ b := by norm_num) (hat : t ≤ a := by norm_num) (htb : t + b ≤ 0 := by norm_num) :
    ∫ r in a..b, reflGreen T m t r = ((Real.sin (m * (T + t + b)) - Real.cos (m * (T - b + t))) -
      (Real.sin (m * (T + t + a)) - Real.cos (m * (T - a + t)))) / (2 * m * Real.sin (m * T)) := by
  rw [integral_reflGreen_branch T m t a b (T + t) (T + t) 1 (-1) hab hm (by norm_num) fun r hr ↦ by
    rw [reflGreen_of_le (hat.trans hr.1.le), reflGreenUpper_def,
      abs_of_nonpos (by linarith [hr.2]), sub_eq_add_neg]
    congr 1; exact congr_arg₂ _ (by congr 1; ring) (by rw [neg_one_mul]; congr 2; ring)]
  rw [show T + t + 1 * b = T + t + b by ring, show T + t + -1 * b = T - b + t by ring,
    show T + t + 1 * a = T + t + a by ring, show T + t + -1 * a = T - a + t by ring,
    one_mul, one_mul]
private lemma integral_reflGreen_sub_ge_pos {T m t a b : ℝ} (hm : m ≠ 0)
    (hab : a ≤ b := by norm_num) (hat : t ≤ a := by norm_num) (hta : 0 ≤ t + a := by norm_num) :
    ∫ r in a..b, reflGreen T m t r = ((-Real.sin (m * (T - t - b)) - Real.cos (m * (T - b + t))) -
      (-Real.sin (m * (T - t - a)) - Real.cos (m * (T - a + t)))) / (2 * m * Real.sin (m * T)) := by
  rw [integral_reflGreen_branch T m t a b (T - t) (T + t) (-1) (-1) hab hm (by norm_num)
    fun r hr ↦ by
      rw [reflGreen_of_le (hat.trans hr.1.le), reflGreenUpper_def,
        abs_of_nonneg (by linarith [hr.1]), sub_eq_add_neg]
      congr 1; exact congr_arg₂ _ (by congr 1; ring) (by rw [neg_one_mul]; congr 2; ring)]
  rw [show T - t + -1 * b = T - t - b by ring, show T + t + -1 * b = T - b + t by ring,
    show T - t + -1 * a = T - t - a by ring, show T + t + -1 * a = T - a + t by ring,
    neg_one_mul, neg_one_mul]

/-! ### 2. Interval enclosures of `E_{s, j}`, `pieceMatrix`, `det`, and `A⁻¹` -/

private lemma integrableOn_reflGreen_Icc_eight_fifths (t : ℝ) :
    IntegrableOn (reflGreen (8 / 5) (21 / 100) t) (Icc (-(8 / 5 : ℝ)) (8 / 5)) :=
  (integrableOn_const (C := 1 / |Real.sin ((21 / 100 : ℝ) * (8 / 5))|) measure_Icc_lt_top.ne).mono'
    ((measurable_reflGreen (8 / 5) (21 / 100)).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict
    (Eventually.of_forall fun r ↦ by
      rw [Real.norm_eq_abs]; exact abs_reflGreen_le (8 / 5) (21 / 100) t r)
private lemma integrableOn_reflGreen_eight_fifths (t : ℝ) :
    IntegrableOn (reflGreen (8 / 5) (21 / 100) t) (Icc (-1 : ℝ) 1) :=
  (integrableOn_reflGreen_Icc_eight_fifths t).mono_set (Icc_subset_Icc (by norm_num) (by norm_num))
private lemma pieceIntegrals_eight_fifths_bounds :
    let I := fun (k : ℤ) (t : ℝ) ↦ ∫ r in pieceInterval (8 / 5) k, reflGreen (8 / 5) (21 / 100) t r
    I (-1) (-1) ∈ Icc (571 / 500) (1151 / 1000) ∧ I 0 (-1) ∈ Icc (2601 / 1000) (2613 / 1000) ∧
    I 1 (-1) ∈ Icc (503 / 500) (253 / 250) ∧ I (-1) 0 ∈ Icc (963 / 1000) (483 / 500) ∧
    I 0 0 ∈ Icc (2939 / 1000) (739 / 250) ∧ I 1 0 ∈ Icc (106 / 125) (851 / 1000) ∧
    I (-1) 1 ∈ Icc (739 / 1000) (149 / 200) ∧ I 0 1 ∈ Icc (3361 / 1000) (1687 / 500) ∧
    I 1 1 ∈ Icc (81 / 125) (82 / 125) ∧ I (-1) (8 / 5) ∈ Icc (78 / 125) (633 / 1000) ∧
    I 0 (8 / 5) ∈ Icc (3007 / 1000) (1507 / 500) ∧ I 1 (8 / 5) ∈ Icc (559 / 500) (1127 / 1000) := by
  intro I; dsimp only [I]
  obtain ⟨hs25, hc25, hs35, hc35, hs1, hc1, hs85, hc85⟩ := trig_table_cert
  simp only [mem_Icc] at hs25 hc25 hs35 hc35 hs1 hc1 hs85 hc85
  have hm : (21 / 100 : ℝ) ≠ 0 := by norm_num
  have hden : 2 * (21 / 100 : ℝ) * Real.sin ((21 / 100) * (8 / 5)) ∈
      Icc (51912 / 375000) (34629 / 250000) := ⟨by linarith [hs85], by linarith [hs85]⟩
  norm_num only at hs25 hc25 hs35 hc35 hs1 hc1 hs85 hc85
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setIntegral_pieceInterval_m1, integral_reflGreen_sub_lt_neg hm]
    refine div_mem_Icc_cert (nlo := 791 / 5000) (nhi := 199 / 1250) ⟨?_, ?_⟩ hden <;>
      (norm_num [Real.sin_neg, Real.cos_neg]; linarith [hs25, hc85, hs1, hc1])
  · rw [setIntegral_pieceInterval_z0 (integrableOn_reflGreen_eight_fifths (-1)),
      integral_reflGreen_sub_ge_neg hm, integral_reflGreen_sub_ge_neg hm, ← add_div]
    refine div_mem_Icc_cert (nlo := 3603 / 10000) (nhi := 3617 / 10000) ⟨?_, ?_⟩ hden <;>
      (norm_num [Real.sin_neg, Real.cos_neg]; linarith [hs25, hc25, hs85, hc85])
  · rw [setIntegral_pieceInterval_p1, integral_reflGreen_sub_ge_pos hm]
    refine div_mem_Icc_cert (nlo := 697 / 5000) (nhi := 7 / 50) ⟨?_, ?_⟩ hden <;>
      (norm_num [Real.sin_neg, Real.cos_neg]; linarith [hs1, hc1, hs85, hc25])
  · rw [setIntegral_pieceInterval_m1, integral_reflGreen_sub_lt_neg hm]
    refine div_mem_Icc_cert (nlo := 267 / 2000) (nhi := 1337 / 10000) ⟨?_, ?_⟩ hden <;>
      (norm_num; linarith [hs35, hc35])
  · rw [setIntegral_pieceInterval_z0 (integrableOn_reflGreen_eight_fifths 0),
      integral_reflGreen_sub_lt_neg hm, integral_reflGreen_sub_ge_pos hm, ← add_div]
    refine div_mem_Icc_cert (nlo := 4071 / 10000) (nhi := 4091 / 10000) ⟨?_, ?_⟩ hden <;>
      (norm_num; linarith [hs85, hc85, hs35, hc35])
  · rw [setIntegral_pieceInterval_p1, integral_reflGreen_sub_ge_pos hm]
    refine div_mem_Icc_cert (nlo := 147 / 1250) (nhi := 589 / 5000) ⟨?_, ?_⟩ hden <;>
      (norm_num; linarith [hs35, hc35])
  · rw [setIntegral_pieceInterval_m1, integral_reflGreen_sub_lt_neg hm]
    refine div_mem_Icc_cert (nlo := 41 / 400) (nhi := 1031 / 10000) ⟨?_, ?_⟩ hden <;>
      (norm_num [Real.sin_neg, Real.cos_neg]; linarith [hs85, hc25, hs1, hc1])
  · rw [setIntegral_pieceInterval_z0 (integrableOn_reflGreen_eight_fifths 1),
      integral_reflGreen_sub_lt_pos hm, integral_reflGreen_sub_lt_pos hm, ← add_div]
    refine div_mem_Icc_cert (nlo := 2328 / 5000) (nhi := 467 / 1000) ⟨?_, ?_⟩ hden <;>
      (norm_num [Real.sin_neg, Real.cos_neg]; linarith [hs25, hc25, hs85, hc85])
  · rw [setIntegral_pieceInterval_p1, integral_reflGreen_sub_ge_pos hm]
    refine div_mem_Icc_cert (nlo := 449 / 5000) (nhi := 227 / 2500) ⟨?_, ?_⟩ hden <;>
      (norm_num [Real.sin_neg, Real.cos_neg]; linarith [hs1, hc1, hs25, hc85])
  · rw [setIntegral_pieceInterval_m1, integral_reflGreen_sub_lt_pos hm]
    refine div_mem_Icc_cert (nlo := 173 / 2000) (nhi := 219 / 2500) ⟨?_, ?_⟩ hden <;>
      (norm_num [Real.sin_neg, Real.cos_neg]; linarith [hs1, hc1, hs85, hc85])
  · rw [setIntegral_pieceInterval_z0 (integrableOn_reflGreen_eight_fifths (8 / 5)),
      integral_reflGreen_sub_lt_pos hm, integral_reflGreen_sub_lt_pos hm, ← add_div]
    refine div_mem_Icc_cert (nlo := 4166 / 10000) (nhi := 4172 / 10000) ⟨?_, ?_⟩ hden <;>
      (norm_num [Real.sin_neg, Real.cos_neg]; linarith [hs1, hc1])
  · rw [setIntegral_pieceInterval_p1, integral_reflGreen_sub_lt_pos hm]
    refine div_mem_Icc_cert (nlo := 1549 / 10000) (nhi := 39 / 250) ⟨?_, ?_⟩ hden <;>
      (norm_num [Real.sin_neg, Real.cos_neg]; linarith [hs85, hc85, hs1, hc1])

/-- Rational interval enclosures of all nine entries of
`pieceMatrix (8 / 5) (1 / 5) (reflGreen (8 / 5) (21 / 100))`. -/
theorem pieceMatrix_eight_fifths_bounds :
    let A := pieceMatrix (8 / 5) (1 / 5) (reflGreen (8 / 5) (21 / 100))
    A idxM1 idxM1 ∈ Icc (3071 / 2500) (6151 / 5000) ∧
    A idxM1 idxZ0 ∈ Icc (2601 / 5000) (2613 / 5000) ∧
    A idxM1 idxP1 ∈ Icc (503 / 2500) (253 / 1250) ∧
    A idxZ0 idxM1 ∈ Icc (963 / 5000) (483 / 2500) ∧
    A idxZ0 idxZ0 ∈ Icc (7939 / 5000) (1989 / 1250) ∧
    A idxZ0 idxP1 ∈ Icc (106 / 625) (851 / 5000) ∧
    A idxP1 idxM1 ∈ Icc (739 / 5000) (149 / 1000) ∧
    A idxP1 idxZ0 ∈ Icc (3361 / 5000) (1687 / 2500) ∧
    A idxP1 idxP1 ∈ Icc (706 / 625) (707 / 625) := by
  intro A; obtain ⟨e00, e01, e02, e10, e11, e12, e20, e21, e22, _, _, _⟩ :=
    pieceIntegrals_eight_fifths_bounds
  simp only [mem_Icc] at e00 e01 e02 e10 e11 e12 e20 e21 e22
  obtain ⟨hne01, hne02, hne12⟩ := idx_ne_cert; dsimp only [A]
  simp only [pieceMatrix_apply, ↓reduceIte, hne01, hne02, hne12, hne01.symm, hne02.symm,
    hne12.symm, idxM1_def, idxZ0_def, idxP1_def, Int.cast_neg, Int.cast_one, Int.cast_zero]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
private noncomputable def pieceIndexEquivFin3 : Fin 3 ≃ PieceIndex (8 / 5) where
  toFun | 0 => idxM1 | 1 => idxZ0 | 2 => idxP1
  invFun k := if k.1 = -1 then 0 else if k.1 = 0 then 1 else 2
  left_inv i := by fin_cases i <;> simp [idxM1_def, idxZ0_def, idxP1_def]
  right_inv k := by
    rcases case_pieceIndex k with rfl | rfl | rfl <;> simp [idxM1_def, idxZ0_def, idxP1_def]
private lemma det_pieceIndex_eight_fifths
    (M : Matrix (PieceIndex (8 / 5)) (PieceIndex (8 / 5)) ℝ) :
    M.det = M idxM1 idxM1 * (M idxZ0 idxZ0 * M idxP1 idxP1 - M idxZ0 idxP1 * M idxP1 idxZ0) -
      M idxM1 idxZ0 * (M idxZ0 idxM1 * M idxP1 idxP1 - M idxZ0 idxP1 * M idxP1 idxM1) +
      M idxM1 idxP1 * (M idxZ0 idxM1 * M idxP1 idxZ0 - M idxZ0 idxZ0 * M idxP1 idxM1) := by
  rw [← Matrix.det_submatrix_equiv_self pieceIndexEquivFin3 M, Matrix.det_fin_three]
  dsimp [Matrix.submatrix_apply, pieceIndexEquivFin3]; ring
private lemma mul_pos_mem_Icc {a g a₁ a₂ g₁ g₂ : ℝ} (haI : a ∈ Icc a₁ a₂) (hgI : g ∈ Icc g₁ g₂)
    (ha : 0 ≤ a₁ := by norm_num) (hg : 0 ≤ g₁ := by norm_num) :
    a₁ * g₁ ≤ a * g ∧ a * g ≤ a₂ * g₂ :=
  ⟨mul_le_mul haI.1 hgI.1 hg (ha.trans haI.1),
   mul_le_mul haI.2 hgI.2 (hg.trans hgI.1) (ha.trans (haI.1.trans haI.2))⟩
private lemma mul_neg_mem_Icc {a g a₁ a₂ g₁ g₂ : ℝ} (haI : a ∈ Icc a₁ a₂) (hgI : g ∈ Icc g₁ g₂)
    (ha : a₂ ≤ 0 := by norm_num) (hg : 0 ≤ g₁ := by norm_num) :
    a₁ * g₂ ≤ a * g ∧ a * g ≤ a₂ * g₁ := by
  have hn := mul_pos_mem_Icc ⟨neg_le_neg haI.2, neg_le_neg haI.1⟩ hgI (neg_nonneg.mpr ha) hg
  exact ⟨by linarith, by linarith⟩
private lemma sub_mul_mem_Icc_exact {x y u v x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : ℝ}
    (hx : x ∈ Icc x₁ x₂) (hy : y ∈ Icc y₁ y₂) (hu : u ∈ Icc u₁ u₂) (hv : v ∈ Icc v₁ v₂)
    (hx1 : 0 ≤ x₁ := by norm_num) (hy1 : 0 ≤ y₁ := by norm_num)
    (hu1 : 0 ≤ u₁ := by norm_num) (hv1 : 0 ≤ v₁ := by norm_num) :
    x * y - u * v ∈ Icc (x₁ * y₁ - u₂ * v₂) (x₂ * y₂ - u₁ * v₁) :=
  ⟨sub_le_sub (mul_pos_mem_Icc hx hy hx1 hy1).1 (mul_pos_mem_Icc hu hv hu1 hv1).2,
   sub_le_sub (mul_pos_mem_Icc hx hy hx1 hy1).2 (mul_pos_mem_Icc hu hv hu1 hv1).1⟩
private lemma det_pieceMatrix_eight_fifths_tight :
    (pieceMatrix (8 / 5) (1 / 5) (reflGreen (8 / 5) (21 / 100))).det ∈
      Icc (19392 / 10000) (19531 / 10000) := by
  obtain ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩ := pieceMatrix_eight_fifths_bounds
  rw [det_pieceIndex_eight_fifths]
  have p0 := mul_pos_mem_Icc a00 (sub_mul_mem_Icc_exact a11 a22 a12 a21)
  have p1 := mul_pos_mem_Icc a01 (sub_mul_mem_Icc_exact a10 a22 a12 a20)
  have p2 := mul_pos_mem_Icc a02 (sub_mul_mem_Icc_exact a11 a20 a10 a21)
  exact ⟨by linarith, by linarith⟩
/-- Rational interval enclosure of the determinant of
`pieceMatrix (8 / 5) (1 / 5) (reflGreen (8 / 5) (21 / 100))`. -/
theorem det_pieceMatrix_eight_fifths_mem_Icc :
    (pieceMatrix (8 / 5) (1 / 5) (reflGreen (8 / 5) (21 / 100))).det ∈
      Icc (193 / 100) (196 / 100) := by
  have h := mem_Icc.mp det_pieceMatrix_eight_fifths_tight; exact ⟨by linarith, by linarith⟩
/-- Nonsingularity of `pieceMatrix (8 / 5) (1 / 5) (reflGreen (8 / 5) (21 / 100))`. -/
theorem isUnit_det_pieceMatrix_eight_fifths :
    IsUnit (pieceMatrix (8 / 5) (1 / 5) (reflGreen (8 / 5) (21 / 100))).det :=
  isUnit_iff_ne_zero.mpr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 19392 / 10000)
    det_pieceMatrix_eight_fifths_tight.1).ne'
private noncomputable def inv3Formula
    (M : Matrix (PieceIndex (8 / 5)) (PieceIndex (8 / 5)) ℝ) :
    Matrix (PieceIndex (8 / 5)) (PieceIndex (8 / 5)) ℝ :=
  Matrix.of fun i j ↦ (if i = idxM1 then
      if j = idxM1 then M idxZ0 idxZ0 * M idxP1 idxP1 - M idxZ0 idxP1 * M idxP1 idxZ0
      else if j = idxZ0 then M idxM1 idxP1 * M idxP1 idxZ0 - M idxM1 idxZ0 * M idxP1 idxP1
      else M idxM1 idxZ0 * M idxZ0 idxP1 - M idxM1 idxP1 * M idxZ0 idxZ0
    else if i = idxZ0 then
      if j = idxM1 then M idxZ0 idxP1 * M idxP1 idxM1 - M idxZ0 idxM1 * M idxP1 idxP1
      else if j = idxZ0 then M idxM1 idxM1 * M idxP1 idxP1 - M idxM1 idxP1 * M idxP1 idxM1
      else M idxM1 idxP1 * M idxZ0 idxM1 - M idxM1 idxM1 * M idxZ0 idxP1
    else if j = idxM1 then M idxZ0 idxM1 * M idxP1 idxZ0 - M idxZ0 idxZ0 * M idxP1 idxM1
      else if j = idxZ0 then M idxM1 idxZ0 * M idxP1 idxM1 - M idxM1 idxM1 * M idxP1 idxZ0
      else M idxM1 idxM1 * M idxZ0 idxZ0 - M idxM1 idxZ0 * M idxZ0 idxM1) / M.det
private lemma nonsing_inv_eq_inv3Formula
    {M : Matrix (PieceIndex (8 / 5)) (PieceIndex (8 / 5)) ℝ} (hdet : IsUnit M.det) :
    M⁻¹ = inv3Formula M := by
  have hne : M.det ≠ 0 := isUnit_iff_ne_zero.mp hdet
  obtain ⟨hne01, hne02, hne12⟩ := idx_ne_cert
  have hMB : M * inv3Formula M = 1 := by
    ext i j; rw [Matrix.mul_apply, sum_pieceIndex_eight_fifths, Matrix.one_apply]
    rcases case_pieceIndex i with rfl | rfl | rfl <;>
      rcases case_pieceIndex j with rfl | rfl | rfl <;>
      simp only [inv3Formula, Matrix.of_apply, ↓reduceIte, hne01, hne02, hne12,
        hne01.symm, hne02.symm, hne12.symm] <;>
      field_simp [hne] <;> rw [det_pieceIndex_eight_fifths M] <;> ring
  calc M⁻¹ = M⁻¹ * (M * inv3Formula M) := by rw [hMB, Matrix.mul_one]
    _ = (M⁻¹ * M) * inv3Formula M := (Matrix.mul_assoc _ _ _).symm
    _ = inv3Formula M := by rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mul]
private lemma cofactor_div_mem_Icc {x y u v d x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ lo hi : ℝ}
    (hx : x ∈ Icc x₁ x₂) (hy : y ∈ Icc y₁ y₂) (hu : u ∈ Icc u₁ u₂) (hv : v ∈ Icc v₁ v₂)
    (hd : d ∈ Icc (19392 / 10000) (19531 / 10000)) (hx1 : 0 ≤ x₁ := by norm_num)
    (hy1 : 0 ≤ y₁ := by norm_num) (hu1 : 0 ≤ u₁ := by norm_num) (hv1 : 0 ≤ v₁ := by norm_num)
    (hlo1 : lo * (19392 / 10000) ≤ x₁ * y₁ - u₂ * v₂ := by norm_num)
    (hlo2 : lo * (19531 / 10000) ≤ x₁ * y₁ - u₂ * v₂ := by norm_num)
    (hhi1 : x₂ * y₂ - u₁ * v₁ ≤ hi * (19392 / 10000) := by norm_num)
    (hhi2 : x₂ * y₂ - u₁ * v₁ ≤ hi * (19531 / 10000) := by norm_num) :
    (x * y - u * v) / d ∈ Icc lo hi :=
  div_mem_Icc_cert (sub_mul_mem_Icc_exact hx hy hu hv hx1 hy1 hu1 hv1) hd (by norm_num)
    hlo1 hlo2 hhi1 hhi2
/-- Rational interval enclosures of all nine entries of
`(pieceMatrix (8 / 5) (1 / 5) (reflGreen (8 / 5) (21 / 100)))⁻¹`. -/
theorem pieceMatrix_inv_eight_fifths_bounds :
    let A := pieceMatrix (8 / 5) (1 / 5) (reflGreen (8 / 5) (21 / 100))
    A⁻¹ idxM1 idxM1 ∈ Icc (859 / 1000) (870 / 1000) ∧
    A⁻¹ idxM1 idxZ0 ∈ Icc (-236 / 1000) (-230 / 1000) ∧
    A⁻¹ idxM1 idxP1 ∈ Icc (-121 / 1000) (-118 / 1000) ∧
    A⁻¹ idxZ0 idxM1 ∈ Icc (-100 / 1000) (-98 / 1000) ∧
    A⁻¹ idxZ0 idxZ0 ∈ Icc (695 / 1000) (703 / 1000) ∧
    A⁻¹ idxZ0 idxP1 ∈ Icc (-88 / 1000) (-86 / 1000) ∧
    A⁻¹ idxP1 idxM1 ∈ Icc (-56 / 1000) (-53 / 1000) ∧
    A⁻¹ idxP1 idxZ0 ∈ Icc (-389 / 1000) (-382 / 1000) ∧
    A⁻¹ idxP1 idxP1 ∈ Icc (946 / 1000) (958 / 1000) := by
  intro A; obtain ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩ := pieceMatrix_eight_fifths_bounds
  obtain ⟨hne01, hne02, hne12⟩ := idx_ne_cert; have hd := det_pieceMatrix_eight_fifths_tight
  dsimp only [A]; rw [nonsing_inv_eq_inv3Formula isUnit_det_pieceMatrix_eight_fifths]
  simp only [inv3Formula, Matrix.of_apply, ↓reduceIte, hne01.symm, hne02.symm, hne12.symm]
  exact ⟨cofactor_div_mem_Icc a11 a22 a12 a21 hd, cofactor_div_mem_Icc a02 a21 a01 a22 hd,
    cofactor_div_mem_Icc a01 a12 a02 a11 hd, cofactor_div_mem_Icc a12 a20 a10 a22 hd,
    cofactor_div_mem_Icc a00 a22 a02 a20 hd, cofactor_div_mem_Icc a02 a10 a00 a12 hd,
    cofactor_div_mem_Icc a10 a21 a11 a20 hd, cofactor_div_mem_Icc a01 a20 a00 a21 hd,
    cofactor_div_mem_Icc a00 a11 a01 a10 hd⟩

/-! ### 3. Global nonnegativity and uniform strict positivity of `\overline{H}_{21/100, 1/5}` -/

private lemma sin_mono_cert {x y : ℝ} (hx : -(8 / 5) ≤ x) (hy : y ≤ 8 / 5) (hxy : x ≤ y) :
    Real.sin ((21 / 100) * x) ≤ Real.sin ((21 / 100) * y) :=
  Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three])
    (by linarith [Real.pi_gt_three]) (by linarith)
private lemma reflGreen_eight_fifths_global_bounds {t s : ℝ}
    (ht : t ∈ Icc (-(8 / 5 : ℝ)) (8 / 5)) (hs : s ∈ Icc (-(8 / 5 : ℝ)) (8 / 5)) :
    361 / 388 ≤ reflGreen (8 / 5) (21 / 100) t s ∧
      reflGreen (8 / 5) (21 / 100) t s ≤ 202 / 100 := by
  obtain ⟨_, _, _, _, _, _, hs85, hc85⟩ := trig_table_cert; simp only [mem_Icc] at hs85 hc85
  have hden_pos : 0 < 2 * Real.sin ((21 / 100 : ℝ) * (8 / 5)) := by linarith [hs85]
  have hpos := (reflGreen_pos_of_mem_Ioo_zero_pi_div_four (by norm_num : (0 : ℝ) < 8 / 5)
    (by norm_num : (0 : ℝ) < (21 / 100) * (8 / 5))
    (by linarith [Real.pi_gt_three] : (21 / 100 : ℝ) * (8 / 5) < Real.pi / 4)).2 t ht s hs
  simp only [mem_Icc] at ht hs
  refine ⟨((le_div_iff₀ hden_pos).mpr (by linarith [hc85, hs85])).trans hpos.1, ?_⟩
  have hnum_le : reflGreen (8 / 5) (21 / 100) t s ≤
      (1 + Real.sin ((21 / 100 : ℝ) * (8 / 5))) / (2 * Real.sin ((21 / 100) * (8 / 5))) := by
    rw [reflGreen_def]; split_ifs with hst
    · rw [reflGreenLower_def]; refine div_le_div_of_nonneg_right ?_ hden_pos.le
      have hsn := sin_mono_cert (x := 8 / 5 + s - t) (y := 8 / 5) (by linarith) le_rfl (by linarith)
      linarith [Real.cos_le_one ((21 / 100 : ℝ) * (8 / 5 - |t + s|))]
    · rw [reflGreenUpper_def]; refine div_le_div_of_nonneg_right ?_ hden_pos.le
      have hsn := sin_mono_cert (x := -(8 / 5)) (y := 8 / 5 - s + t) le_rfl (by linarith)
        (by linarith)
      rw [mul_neg, Real.sin_neg] at hsn
      linarith [Real.cos_le_one ((21 / 100 : ℝ) * (8 / 5 - |t + s|))]
  exact hnum_le.trans ((div_le_iff₀ hden_pos).mpr (by linarith [hs85]))
private lemma pieceWeights_eight_fifths_bounds {t : ℝ} (ht : t ∈ Icc (-(8 / 5 : ℝ)) (8 / 5)) :
    let A := pieceMatrix (8 / 5) (1 / 5) (reflGreen (8 / 5) (21 / 100))
    let w : PieceIndex (8 / 5) → ℝ := fun j ↦ ∑ i : PieceIndex (8 / 5),
      (∫ r in pieceInterval (8 / 5) i.1, reflGreen (8 / 5) (21 / 100) t r) * A⁻¹ i j
    2 / 25 ≤ w idxM1 ∧ 21 / 25 ≤ w idxZ0 ∧ 11 / 100 ≤ w idxP1 ∧
      w idxM1 + w idxZ0 + w idxP1 = 100 / 41 := by
  intro A w; let e : PieceIndex (8 / 5) → ℝ := fun i ↦
    ∫ r in pieceInterval (8 / 5) i.1, reflGreen (8 / 5) (21 / 100) t r
  have he_sum : ∀ u ∈ Icc (-(8 / 5 : ℝ)) (8 / 5), ∑ i : PieceIndex (8 / 5),
      (∫ r in pieceInterval (8 / 5) i.1, reflGreen (8 / 5) (21 / 100) u r) = 100 / 21 := by
    intro u hu; rw [← intervalIntegral_eq_sum_pieceInterval (by norm_num)
      (integrableOn_reflGreen_Icc_eight_fifths u),
      integral_reflGreen_eq_inv (by norm_num) nonEigenvalue_twenty_one_hundredths_eight_fifths hu]
    norm_num
  have hA_row : ∀ i : PieceIndex (8 / 5), ∑ k : PieceIndex (8 / 5), A i k = 41 / 21 := fun i ↦ by
    dsimp only [A]; simp_rw [pieceMatrix_apply]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h, ← Finset.mul_sum,
      he_sum i.1 (pieceIndex_coe_mem_Icc i)]; norm_num
  have hinv_row : ∀ l : PieceIndex (8 / 5), ∑ i : PieceIndex (8 / 5), A⁻¹ l i = 21 / 41 := by
    intro l; have h1 : ∑ k : PieceIndex (8 / 5), (A⁻¹ * A) l k = 1 := by
      rw [Matrix.nonsing_inv_mul A isUnit_det_pieceMatrix_eight_fifths]; simp [Matrix.one_apply]
    simp_rw [Matrix.mul_apply] at h1; rw [Finset.sum_comm] at h1
    simp_rw [← Finset.mul_sum, hA_row, ← Finset.sum_mul] at h1; linarith
  have he_sub : ∀ a b : ℝ, -(8 / 5) ≤ a → a ≤ b → b ≤ 8 / 5 → b - a = 3 / 5 →
      (∫ r in a..b, reflGreen (8 / 5) (21 / 100) t r) ∈ Icc (279 / 500) (303 / 250) := by
    intro a b ha hab hb hlen
    have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((integrableOn_reflGreen_Icc_eight_fifths t).mono_set (Icc_subset_Icc ha hb))
    have hlo := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun r hr ↦
      (by linarith [(reflGreen_eight_fifths_global_bounds ht ⟨ha.trans hr.1, hr.2.trans hb⟩).1] :
        (93 / 100 : ℝ) ≤ reflGreen (8 / 5) (21 / 100) t r)
    have hhi := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun r hr ↦
      (reflGreen_eight_fifths_global_bounds ht ⟨ha.trans hr.1, hr.2.trans hb⟩).2
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  have he0 : e idxM1 ∈ Icc (279 / 500) (303 / 250) := by
    dsimp [e]; rw [idxM1_def, setIntegral_pieceInterval_m1]
    exact he_sub _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he2 : e idxP1 ∈ Icc (279 / 500) (303 / 250) := by
    dsimp [e]; rw [idxP1_def, setIntegral_pieceInterval_p1]
    exact he_sub _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he012 : e idxM1 + e idxZ0 + e idxP1 = 100 / 21 := by
    simpa only [sum_pieceIndex_eight_fifths] using he_sum t ht
  obtain ⟨b00, b01, b02, b10, b11, b12, b20, b21, b22⟩ := pieceMatrix_inv_eight_fifths_bounds
  have hw_exp : ∀ j, w j = (100 / 21) * A⁻¹ idxZ0 j +
      e idxM1 * (A⁻¹ idxM1 j - A⁻¹ idxZ0 j) + e idxP1 * (A⁻¹ idxP1 j - A⁻¹ idxZ0 j) := fun j ↦ by
    dsimp only [w]; rw [sum_pieceIndex_eight_fifths]
    change e idxM1 * A⁻¹ idxM1 j + e idxZ0 * A⁻¹ idxZ0 j + e idxP1 * A⁻¹ idxP1 j = _
    linear_combination A⁻¹ idxZ0 j * he012
  have hw_sum : w idxM1 + w idxZ0 + w idxP1 = 100 / 41 := by
    rw [← sum_pieceIndex_eight_fifths]; dsimp only [w]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hinv_row, ← Finset.sum_mul]
    change (∑ i : PieceIndex (8 / 5), e i) * (21 / 41) = 100 / 41
    rw [sum_pieceIndex_eight_fifths, he012]; norm_num
  dsimp only [A] at hw_exp; simp only [mem_Icc] at he0 he2 b00 b01 b02 b10 b11 b12 b20 b21 b22
  exact ⟨by rw [hw_exp idxM1]; nlinarith [he0, he2, b00, b10, b20],
    by rw [hw_exp idxZ0]; nlinarith [he0, he2, b01, b11, b21],
    by rw [hw_exp idxP1]; nlinarith [he0, he2, b02, b12, b22], hw_sum⟩
private lemma reflGreen_lt_le_cert (hi : ℝ) {j s u su : ℝ} (hs : s < j)
    (hlo : -(8 / 5) ≤ 8 / 5 + s - j) (hu : 8 / 5 + s - j ≤ u) (hsu : Real.sin ((21 / 100) * u) ≤ su)
    (hu85 : u ≤ 8 / 5 := by norm_num) (hhi : 1 + su ≤ hi * (412 / 625) := by norm_num) :
    reflGreen (8 / 5) (21 / 100) j s ≤ hi := by
  have hs85 := mem_Icc.mp trig_table_cert.2.2.2.2.2.2.1
  rw [reflGreen_of_lt hs, reflGreenLower_def, div_le_iff₀ (by linarith [hs85])]
  have hhi_nn : 0 ≤ hi := by linarith [Real.neg_one_le_sin ((21 / 100) * u)]
  have hsn := (sin_mono_cert hlo hu85 hu).trans hsu
  nlinarith [Real.cos_le_one ((21 / 100 : ℝ) * (8 / 5 - |j + s|)), hs85]
private lemma reflGreen_ge_le_cert (hi : ℝ) {j s l sl : ℝ} (hs : j ≤ s)
    (hl : l ≤ 8 / 5 - s + j) (hhi_arg : 8 / 5 - s + j ≤ 8 / 5)
    (hsl : sl ≤ Real.sin ((21 / 100) * l)) (hl85 : -(8 / 5) ≤ l := by norm_num)
    (hhi : 1 - sl ≤ hi * (412 / 625) := by norm_num) :
    reflGreen (8 / 5) (21 / 100) j s ≤ hi := by
  have hs85 := mem_Icc.mp trig_table_cert.2.2.2.2.2.2.1
  rw [reflGreen_of_le hs, reflGreenUpper_def, div_le_iff₀ (by linarith [hs85])]
  have hhi_nn : 0 ≤ hi := by linarith [Real.sin_le_one ((21 / 100) * l)]
  have hsn := hsl.trans (sin_mono_cert hl85 hhi_arg hl)
  nlinarith [Real.cos_le_one ((21 / 100 : ℝ) * (8 / 5 - |j + s|)), hs85]
private lemma cos_add_sin_mono_cert {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    Real.cos x + Real.sin x ≤ Real.cos y + Real.sin y := by
  have hdf : ∀ u, HasDerivAt (fun u ↦ Real.cos u + Real.sin u) (-Real.sin u + Real.cos u) u :=
    fun u ↦ (Real.hasDerivAt_cos u).add (Real.hasDerivAt_sin u)
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    (fun u _ ↦ (hdf u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hdf u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
      rw [interior_Icc, mem_Ioo] at hu; rw [(hdf u).deriv]
      nlinarith [(sin_cos_poly_cert hu.1.le).1, Real.sin_le hu.1.le, hu]
  exact hm ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
private lemma weighted_sum_le_of_bounds (um : ℝ) {w₀ w₁ w₂ g₀ g₁ g₂ u₀ u₁ u₂ : ℝ}
    (hw₀ : 2 / 25 ≤ w₀) (hw₁ : 21 / 25 ≤ w₁) (hw₂ : 11 / 100 ≤ w₂)
    (hsum : w₀ + w₁ + w₂ = 100 / 41) (hg₀ : g₀ ≤ u₀) (hg₁ : g₁ ≤ u₁) (hg₂ : g₂ ≤ u₂)
    (hu₀ : u₀ ≤ um := by norm_num) (hu₁ : u₁ ≤ um := by norm_num) (hu₂ : u₂ ≤ um := by norm_num)
    (hbound : (1 / 5) * ((2 / 25) * u₀ + (21 / 25) * u₁ + (11 / 100) * u₂ +
      (100 / 41 - 103 / 100) * um) ≤ 361 / 388 := by norm_num) :
    (1 / 5) * (w₀ * g₀ + w₁ * g₁ + w₂ * g₂) ≤ 361 / 388 := by
  have h0 : w₀ * g₀ ≤ (2 / 25) * u₀ + (w₀ - 2 / 25) * um := by nlinarith
  have h1 : w₁ * g₁ ≤ (21 / 25) * u₁ + (w₁ - 21 / 25) * um := by nlinarith
  have h2 : w₂ * g₂ ≤ (11 / 100) * u₂ + (w₂ - 11 / 100) * um := by nlinarith
  have hsum_um : (w₀ - 2 / 25) * um + (w₁ - 21 / 25) * um + (w₂ - 11 / 100) * um =
      (100 / 41 - 103 / 100) * um := by linear_combination um * hsum
  linarith
private lemma reflPieceGreen_eight_fifths_nonneg {t s : ℝ}
    (ht : t ∈ Icc (-(8 / 5 : ℝ)) (8 / 5)) (hs : s ∈ Icc (-(8 / 5 : ℝ)) (8 / 5)) :
    0 ≤ reflPieceGreen (8 / 5) (21 / 100) (1 / 5) t s := by
  obtain ⟨hs25, _, hs35, _, hs1, _, hs85, hc85⟩ := trig_table_cert
  obtain ⟨hw0, hw1, hw2, hw_sum⟩ := pieceWeights_eight_fifths_bounds ht
  have hG_lo := (reflGreen_eight_fifths_global_bounds ht hs).1
  simp only [mem_Icc] at hs25 hs35 hs1 hs85 hc85 hs
  let G := reflGreen (8 / 5) (21 / 100); let A := pieceMatrix (8 / 5) (1 / 5) G
  let w : PieceIndex (8 / 5) → ℝ := fun j ↦
    ∑ i : PieceIndex (8 / 5), (∫ r in pieceInterval (8 / 5) i.1, G t r) * A⁻¹ i j
  have htail_eq : (∑ j : PieceIndex (8 / 5), ∑ i : PieceIndex (8 / 5),
      G j.1 s * A⁻¹ i j * ∫ r in pieceInterval (8 / 5) i.1, G t r) =
      w idxM1 * G (-1) s + w idxZ0 * G 0 s + w idxP1 * G 1 s := by
    dsimp only [w]; simp_rw [sum_pieceIndex_eight_fifths, idxM1_def, idxZ0_def, idxP1_def,
      Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  rw [reflPieceGreen_eq_sum_pieceInterval (by norm_num)]
  change 0 ≤ G t s - (1 / 5) * ∑ j : PieceIndex (8 / 5), ∑ i : PieceIndex (8 / 5),
    G j.1 s * A⁻¹ i j * ∫ r in pieceInterval (8 / 5) i.1, G t r
  rw [htail_eq]
  suffices htail : (1 / 5) * (w idxM1 * G (-1) s + w idxZ0 * G 0 s + w idxP1 * G 1 s) ≤
      361 / 388 by linarith
  rcases lt_or_ge s (-1) with hs_m1 | hs_m1
  · exact weighted_sum_le_of_bounds (202 / 100) hw0 hw1 hw2 hw_sum
      (reflGreen_lt_le_cert (202 / 100) hs_m1 (by linarith [hs]) (u := 8 / 5) (by linarith) hs85.2)
      (reflGreen_lt_le_cert (171 / 100) (by linarith) (by linarith [hs]) (u := 3 / 5)
        (by linarith) hs35.2)
      (reflGreen_lt_le_cert (139 / 100) (su := -(839 / 10000)) (by linarith) (by linarith [hs])
        (u := -(2 / 5)) (by linarith) (by rw [mul_neg, Real.sin_neg]; linarith [hs25]))
  · rcases lt_or_ge s 0 with hs_0 | hs_0
    · have hg0 : G 0 s ≤ 1933 / 1000 := by
        dsimp only [G]; rw [reflGreen_of_lt hs_0, reflGreenLower_def, zero_add, abs_of_neg hs_0,
          sub_neg_eq_add, sub_zero, div_le_iff₀ (by linarith [hs85])]
        have hcs := cos_add_sin_mono_cert (x := (21 / 100) * (8 / 5 + s))
          (y := (21 / 100) * (8 / 5)) (by linarith) (by linarith) (by norm_num)
        nlinarith [hc85, hs85]
      exact weighted_sum_le_of_bounds (1933 / 1000) hw0 hw1 hw2 hw_sum
        (reflGreen_ge_le_cert (133 / 100) hs_m1 (l := 3 / 5) (by linarith) (by linarith) hs35.1)
        hg0 (reflGreen_lt_le_cert (171 / 100) (by linarith) (by linarith) (u := 3 / 5)
          (by linarith) hs35.2)
    · rcases lt_or_ge s 1 with hs_1 | hs_1
      · exact weighted_sum_le_of_bounds (202 / 100) hw0 hw1 hw2 hw_sum
          (reflGreen_ge_le_cert (165 / 100) (sl := -(21 / 250)) (by linarith) (l := -(2 / 5))
            (by linarith) (by linarith) (by rw [mul_neg, Real.sin_neg]; linarith [hs25]))
          (reflGreen_ge_le_cert (133 / 100) hs_0 (l := 3 / 5) (by linarith) (by linarith) hs35.1)
          (reflGreen_lt_le_cert (202 / 100) hs_1 (by linarith) (u := 8 / 5) (by linarith) hs85.2)
      · exact weighted_sum_le_of_bounds (184 / 100) hw0 hw1 hw2 hw_sum
          (reflGreen_ge_le_cert (184 / 100) (sl := -(417 / 2000)) (by linarith) (l := -1)
            (by linarith [hs]) (by linarith) (by rw [mul_neg, Real.sin_neg]; linarith [hs1]))
          (reflGreen_ge_le_cert (152 / 100) (sl := 0) (by linarith) (l := 0) (by linarith [hs])
            (by linarith) (by simp))
          (reflGreen_ge_le_cert (121 / 100) hs_1 (l := 1) (by linarith [hs]) (by linarith) hs1.1)
private lemma qBarBreakLeft_eq_qBar_add_inv {T m M : ℝ} (hT : 0 ≤ T)
    (hsin : Real.sin (m * T) ≠ 0) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (n : PieceIndex T) :
    qBarBreakLeft T m M n = qBar T m M n.1 + (pieceMatrix T M (reflGreen T m))⁻¹ n n - 1 := by
  have hjump := reflPieceGreenSndBreakLeft_sub_at_index hT hsin hdet n n
  have hhead : reflPieceGreenSndBreakLeft T m M n.1 n - qBarBreakLeft T m M n = 1 := by
    rw [reflPieceGreenSndBreakLeft_def, qBarBreakLeft_def, qBarLeftLimit_def,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hij : ∀ j : PieceIndex T,
        (if j = n then reflGreenLower T m j.1 j.1 else reflGreen T m j.1 n.1) =
          if (j.1 : ℝ) = n.1 then reflGreenLower T m j.1 n.1 else reflGreen T m j.1 n.1 :=
      fun j ↦ by by_cases hj : j = n; · subst hj; simp
                 simp [hj, show (j.1 : ℝ) ≠ n.1 from fun h ↦ hj (Subtype.ext (Int.cast_inj.mp h))]
    simp_rw [hij]; linarith [reflGreenLower_sub_reflGreenUpper_diag hsin n.1]
  rw [← qBar_eq_reflPieceGreen_diag hT] at hjump; linarith
private lemma reflGreen_eight_fifths_grid_bounds :
    let G := reflGreen (8 / 5) (21 / 100)
    G (-1) (-1) ∈ Icc (101 / 100) (253 / 250) ∧ G 0 (-1) ∈ Icc (847 / 500) (212 / 125) ∧
    G (-1) 0 ∈ Icc (1313 / 1000) (263 / 200) ∧ G 1 (-1) ∈ Icc (1303 / 1000) (261 / 200) ∧
    G (-1) 1 ∈ Icc (1557 / 1000) (39 / 25) ∧ G 0 0 ∈ Icc (93 / 100) (933 / 1000) ∧
    G (-1) (8 / 5) ∈ Icc (899 / 500) (1801 / 1000) ∧ G 0 (8 / 5) ∈ Icc (379 / 250) (1517 / 1000) ∧
    G 1 (8 / 5) ∈ Icc (583 / 500) (146 / 125) ∧ G 1 1 = G (-1) (-1) ∧ G 1 0 = G 0 (-1) ∧
    G 0 1 = G (-1) 0 ∧ G (8 / 5) (8 / 5) = G 0 0 := by
  intro G; obtain ⟨hs25, hc25, hs35, hc35, hs1, hc1, hs85, hc85⟩ := trig_table_cert
  simp only [mem_Icc] at hs25 hc25 hs35 hc35 hs1 hc1 hs85 hc85
  have hd : 2 * Real.sin ((21 / 100 : ℝ) * (8 / 5)) ∈ Icc (412 / 625) (1649 / 2500) :=
    ⟨by linarith [hs85], by linarith [hs85]⟩
  norm_num only at hs25 hc25 hs35 hc35 hs1 hc1 hs85 hc85 hd; dsimp only [G]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by norm_num [reflGreen_def, reflGreenUpper_def, Real.cos_neg],
    by norm_num [reflGreen_def, reflGreenLower_def],
    by norm_num [reflGreen_def, reflGreenUpper_def],
    by norm_num [reflGreen_def, reflGreenUpper_def, Real.cos_neg]⟩
  · rw [reflGreen_of_le le_rfl, reflGreenUpper_def]; norm_num [Real.cos_neg]
    exact div_mem_Icc_cert (nlo := 3333 / 5000) (nhi := 6669 / 10000) ⟨by linarith, by linarith⟩ hd
  · rw [reflGreen_of_lt (by norm_num), reflGreenLower_def]; norm_num only
    exact div_mem_Icc_cert (nlo := 1397 / 1250) (nhi := 5589 / 5000) ⟨by linarith, by linarith⟩ hd
  · rw [reflGreen_of_le (by norm_num), reflGreenUpper_def]; norm_num only
    exact div_mem_Icc_cert (nlo := 8663 / 10000) (nhi := 8665 / 10000) ⟨by linarith, by linarith⟩ hd
  · rw [reflGreen_of_lt (by norm_num), reflGreenLower_def]; norm_num [Real.sin_neg]
    exact div_mem_Icc_cert (nlo := 1719 / 2000) (nhi := 4301 / 5000) ⟨by linarith, by linarith⟩ hd
  · rw [reflGreen_of_le (by norm_num), reflGreenUpper_def]; norm_num [Real.sin_neg]
    exact div_mem_Icc_cert (nlo := 5137 / 5000) (nhi := 10281 / 10000) ⟨by linarith, by linarith⟩ hd
  · rw [reflGreen_of_le le_rfl, reflGreenUpper_def]; norm_num only
    exact div_mem_Icc_cert (nlo := 6137 / 10000) (nhi := 1229 / 2000) ⟨by linarith, by linarith⟩ hd
  · rw [reflGreen_of_le (by norm_num), reflGreenUpper_def]; norm_num [Real.sin_neg]
    exact div_mem_Icc_cert (nlo := 11863 / 10000) (nhi := 5933 / 5000) ⟨by linarith, by linarith⟩ hd
  · rw [reflGreen_of_le (by norm_num), reflGreenUpper_def]; norm_num only
    simp only [Real.cos_zero, Real.sin_zero, sub_zero]; exact div_mem_Icc_cert ⟨le_rfl, le_rfl⟩ hd
  · rw [reflGreen_of_le (by norm_num), reflGreenUpper_def]; norm_num [Real.cos_neg]
    exact div_mem_Icc_cert (nlo := 3847 / 5000) (nhi := 7697 / 10000) ⟨by linarith, by linarith⟩ hd
private lemma isGLB_reflPieceGreen_eight_fifths :
    IsGLB (Function.uncurry (reflPieceGreen (8 / 5) (21 / 100) (1 / 5)) ''
        (Icc (-(8 / 5 : ℝ)) (8 / 5) ×ˢ Icc (-(8 / 5 : ℝ)) (8 / 5)))
      (qBarAtZeroLeft (8 / 5) (21 / 100) (1 / 5)) ∧
    qBarAtZeroLeft (8 / 5) (21 / 100) (1 / 5) ∈ Icc (3 / 50) (17 / 200) := by
  have hT : (0 : ℝ) < 8 / 5 := by norm_num
  have hdet := isUnit_det_pieceMatrix_eight_fifths
  have hm := nonEigenvalue_twenty_one_hundredths_eight_fifths
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  obtain ⟨hglb_c, _, _⟩ := reflPieceGreen_pos_iff_min_cands_pos_of_pos_params hT hm hdet
    (by norm_num) (by norm_num) fun t ht s hs _ ↦ reflPieceGreen_eight_fifths_nonneg ht hs
  obtain ⟨b00, b01, b02, b10, b11, b12, b20, b21, b22⟩ := pieceMatrix_inv_eight_fifths_bounds
  obtain ⟨gm1m1, g0m1, gm10, g1m1, gm11, g00, gm185, g085, g185, hg11, hg10, hg01, hg85⟩ :=
    reflGreen_eight_fifths_grid_bounds
  obtain ⟨_, _, _, _, _, _, _, _, _, e30, e31, e32⟩ := pieceIntegrals_eight_fifths_bounds
  dsimp only at e30 e31 e32
  let G := reflGreen (8 / 5) (21 / 100); let A := pieceMatrix (8 / 5) (1 / 5) G
  have hidx : ∀ (p : PieceIndex (8 / 5)) (s : ℝ), reflPieceGreen (8 / 5) (21 / 100) (1 / 5) p.1 s =
      A⁻¹ p idxM1 * G (-1) s + A⁻¹ p idxZ0 * G 0 s + A⁻¹ p idxP1 * G 1 s := fun p s ↦ by
    rw [reflPieceGreen_def, combinedKernel_apply_index hT.le hdet p s, sum_pieceIndex_eight_fifths,
      idxM1_def, idxZ0_def, idxP1_def, Int.cast_neg, Int.cast_one, Int.cast_zero]
  have hq_idx : ∀ p : PieceIndex (8 / 5), qBar (8 / 5) (21 / 100) (1 / 5) p.1 =
      A⁻¹ p idxM1 * G (-1) p.1 + A⁻¹ p idxZ0 * G 0 p.1 + A⁻¹ p idxP1 * G 1 p.1 := fun p ↦ by
    rw [qBar_eq_reflPieceGreen_diag hT.le, hidx p p.1]
  dsimp only [A, G] at hidx hq_idx
  have hqm1 : 16 / 100 ≤ qBar (8 / 5) (21 / 100) (1 / 5) idxM1.1 ∧
      16 / 100 ≤ qBarBreakLeft (8 / 5) (21 / 100) (1 / 5) idxM1 := by
    have hq := hq_idx idxM1; have hbl := qBarBreakLeft_eq_qBar_add_inv hT.le hsin hdet idxM1
    rw [idxM1_def, Int.cast_neg, Int.cast_one] at hq hbl ⊢
    have t1 := mul_pos_mem_Icc b00 gm1m1; have t2 := mul_neg_mem_Icc b01 g0m1
    have t3 := mul_neg_mem_Icc b02 g1m1; exact ⟨by linarith, by linarith [mem_Icc.mp b00]⟩
  have hqz0 : 16 / 100 ≤ qBar (8 / 5) (21 / 100) (1 / 5) idxZ0.1 ∧
      qBarBreakLeft (8 / 5) (21 / 100) (1 / 5) idxZ0 ∈ Icc (3 / 50) (17 / 200) := by
    have hq := hq_idx idxZ0; have hbl := qBarBreakLeft_eq_qBar_add_inv hT.le hsin hdet idxZ0
    rw [idxZ0_def, Int.cast_zero] at hq hbl ⊢; rw [hg10] at hq
    have t1 := mul_neg_mem_Icc b10 gm10; have t2 := mul_pos_mem_Icc b11 g00
    have t3 := mul_neg_mem_Icc b12 g0m1; have hb := mem_Icc.mp b11
    exact ⟨by linarith, ⟨by linarith, by linarith⟩⟩
  have hqp1 : 16 / 100 ≤ qBar (8 / 5) (21 / 100) (1 / 5) idxP1.1 ∧
      16 / 100 ≤ qBarBreakLeft (8 / 5) (21 / 100) (1 / 5) idxP1 := by
    have hq := hq_idx idxP1; have hbl := qBarBreakLeft_eq_qBar_add_inv hT.le hsin hdet idxP1
    rw [idxP1_def, Int.cast_one] at hq hbl ⊢; rw [hg01, hg11] at hq
    have t1 := mul_neg_mem_Icc b20 gm11; have t2 := mul_neg_mem_Icc b21 gm10
    have t3 := mul_pos_mem_Icc b22 gm1m1; exact ⟨by linarith, by linarith [mem_Icc.mp b22]⟩
  have hq85 : 16 / 100 ≤ qBar (8 / 5) (21 / 100) (1 / 5) (8 / 5) := by
    rw [qBar_eq_reflPieceGreen_diag hT.le, reflPieceGreen_eq_reflGreen_sub_integral hT.le hdet,
      intervalIntegral_mul_truncZero hT.le (v := fun k : ℤ ↦
        reflPieceGreen (8 / 5) (21 / 100) (1 / 5) k (8 / 5))
        (integrableOn_reflGreen_Icc_eight_fifths (8 / 5)), sum_pieceIndex_eight_fifths]
    have hub : ∀ (p : PieceIndex (8 / 5)) (hi : ℝ),
        A⁻¹ p idxM1 * G (-1) (8 / 5) + A⁻¹ p idxZ0 * G 0 (8 / 5) + A⁻¹ p idxP1 * G 1 (8 / 5) ≤ hi →
          reflPieceGreen (8 / 5) (21 / 100) (1 / 5) p.1 (8 / 5) ∈ Icc 0 hi := fun p hi hle ↦
      ⟨reflPieceGreen_eight_fifths_nonneg (pieceIndex_coe_mem_Icc p) ⟨by norm_num, le_rfl⟩,
        by rw [hidx p (8 / 5)]; exact hle⟩
    dsimp only [A, G] at hub
    have hh0 := hub idxM1 (1081 / 1000) <| by
      linarith [mul_pos_mem_Icc b00 gm185, mul_neg_mem_Icc b01 g085, mul_neg_mem_Icc b02 g185]
    have hh1 := hub idxZ0 (790 / 1000) <| by
      linarith [mul_neg_mem_Icc b10 gm185, mul_pos_mem_Icc b11 g085, mul_neg_mem_Icc b12 g185]
    have hh2 := hub idxP1 (445 / 1000) <| by
      linarith [mul_neg_mem_Icc b20 gm185, mul_neg_mem_Icc b21 g085, mul_pos_mem_Icc b22 g185]
    rw [idxM1_def] at hh0; rw [idxZ0_def] at hh1; rw [idxP1_def] at hh2
    rw [idxM1_def, idxZ0_def, idxP1_def, hg85]
    linarith [mem_Icc.mp g00, mul_pos_mem_Icc hh0 e30, mul_pos_mem_Icc hh1 e31,
      mul_pos_mem_Icc hh2 e32]
  have hzero_eq : qBarBreakLeft (8 / 5) (21 / 100) (1 / 5) idxZ0 =
      qBarAtZeroLeft (8 / 5) (21 / 100) (1 / 5) := by
    rw [qBarBreakLeft_def, qBarAtZeroLeft_def, idxZ0_def, Int.cast_zero]
  let cands : Finset ℝ := insert (qBar (8 / 5) (21 / 100) (1 / 5) (8 / 5))
    (Finset.image (fun n : PieceIndex (8 / 5) ↦ qBar (8 / 5) (21 / 100) (1 / 5) n.1) Finset.univ ∪
      Finset.image (qBarBreakLeft (8 / 5) (21 / 100) (1 / 5)) Finset.univ)
  have hne : cands.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  have hmem : qBarAtZeroLeft (8 / 5) (21 / 100) (1 / 5) ∈ cands := hzero_eq ▸
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨idxZ0, Finset.mem_univ _, rfl⟩))
  have hmin_eq : cands.min' hne = qBarAtZeroLeft (8 / 5) (21 / 100) (1 / 5) := by
    refine le_antisymm (Finset.min'_le cands _ hmem) (Finset.le_min' cands hne _ fun y hy ↦ ?_)
    rw [← hzero_eq]; rcases Finset.mem_insert.mp hy with rfl | hyu
    · linarith [mem_Icc.mp hqz0.2, hq85]
    · rcases Finset.mem_union.mp hyu with hy1 | hy2 <;>
        rcases Finset.mem_image.mp ‹_› with ⟨n, _, rfl⟩ <;>
        rcases case_pieceIndex n with rfl | rfl | rfl <;> linarith [mem_Icc.mp hqz0.2, hqm1, hqp1]
  rw [hmin_eq] at hglb_c; rw [hzero_eq] at hqz0; exact ⟨hglb_c, hqz0.2⟩
/-- Uniform strict positivity of `reflPieceGreen (8 / 5) (21 / 100) (1 / 5)` on
`[-8 / 5, 8 / 5]^2`: `1 / 20 ≤ \overline{H}_{21/100, 1/5}(t, s)` and
`0 < \overline{H}_{21/100, 1/5}(t, s)` for all `(t, s) ∈ [-8 / 5, 8 / 5]^2`. -/
theorem reflPieceGreen_eight_fifths_pos :
    ∀ t ∈ Icc (-(8 / 5 : ℝ)) (8 / 5), ∀ s ∈ Icc (-(8 / 5 : ℝ)) (8 / 5),
      1 / 20 ≤ reflPieceGreen (8 / 5) (21 / 100) (1 / 5) t s ∧
        0 < reflPieceGreen (8 / 5) (21 / 100) (1 / 5) t s := by
  obtain ⟨hglb, hbnd⟩ := isGLB_reflPieceGreen_eight_fifths
  intro t ht s hs; have hge := hglb.1 ⟨(t, s), ⟨ht, hs⟩, rfl⟩
  dsimp only [Function.uncurry] at hge; exact ⟨by linarith [hbnd.1], by linarith [hbnd.1]⟩
/-- Unconditional verification of `reflPieceGreenMinConjecture` at the parameters
`(T, m, M) = (8 / 5, 21 / 100, 1 / 5)`. -/
theorem reflPieceGreenMinConjecture_eight_fifths :
    reflPieceGreenMinConjecture (8 / 5) (21 / 100) (1 / 5) :=
  (reflPieceGreenMinConjecture_def (8 / 5) (21 / 100) (1 / 5)).mpr fun _ _ _ _ ↦
    ⟨fun _ ↦ isGLB_reflPieceGreen_eight_fifths.1, fun hneg ↦ absurd hneg (by norm_num)⟩
end
end Papers.arxiv_2501_11652
