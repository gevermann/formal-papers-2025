module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunfan Zhao, "Concentration Inequalities
   for Sub-Weibull Random Tensors", arXiv:2509.03439 (v2), https://arxiv.org/abs/2509.03439.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03439.Basic

import PaperLib.Probability.Concentration.HansonWright.Orlicz
import PaperLib.Probability.Concentration.SubWeibullSum
import PaperLib.Probability.Moments.SubWeibullMomentsExt
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Shared Hanson–Wright Infrastructure (`0 < α ≤ 2`)

This module factors shared Section 3 infrastructure (`def:2.4`, `thm:3.1`) of
*Concentration Inequalities for Sub-Weibull Random Tensors* (`arXiv:2509.03439v2`):
matrix norm bounds (`row_frob_le_opNorm`, `frobeniusNorm_transpose_mul_self_le`,
`l2_opNorm_transpose_mul_self`, `l2_opNorm_offDiagPart_le`, `l2_opNorm_blockRestrict_le`),
Orlicz and $L^p$ helpers (`sqMomentFactor`, `sqCenteredScale`, `memOrliczPsi_sq_half`,
`memOrliczPsi_sq_sub_integral`, `memLp_nat_of_memOrliczPsi`), the diagonal Hanson–Wright tail
for $0 < \alpha \le 2$,
the $\alpha = 2$ wrapper, $L^p$ ($p \ge 1$) Bourgain selector decoupling, and generic moment-to-tail
and diagonal/off-diagonal tail combiners.

## Main results

* `hanson_wright_diag_tail`: diagonal Hanson–Wright tail for all $0 < \alpha \le 2$.
* `hanson_wright_alpha_two`: full Hanson–Wright inequality at $\alpha = 2$ (`thm:3.1`).
* `selector_coupled_eq_decoupled_abs_pow`, `rpow_integral_quadForm_offDiag_le_decoupled`:
  Bourgain selector decoupling in $L^p$ ($p \ge 1$).
* `hanson_wright_offDiag_tail_of_moments`, `hanson_wright_of_diag_and_offDiag`:
  generic moment-to-tail and diagonal/off-diagonal combiners for all $0 < \alpha \le 2$.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator Matrix

namespace Papers.arxiv_2509_03439

/-! ### 1. Scalar, Matrix-Norm, Orlicz, and `L^p` Helpers -/

section Helpers

private lemma le_two_mul_exp_of_le_mul_exp {p C M c' : ℝ} (hp1 : p ≤ 1) (hC : 2 ≤ C)
    (hM : 0 ≤ M) (hc' : 0 < c') (hle : p ≤ C * Real.exp (-c' * M)) :
    p ≤ 2 * Real.exp (-(c' * Real.log 2 / (Real.log C + Real.log 2)) * M) := by
  have hlog2 := Real.log_pos one_lt_two; have hlogC := Real.log_le_log zero_lt_two hC
  have hden : 0 < Real.log C + Real.log 2 := by linarith
  rcases eq_or_lt_of_le hM with rfl | _
  · simp only [mul_zero, Real.exp_zero, mul_one]; linarith
  · by_cases hsmall : M ≤ (Real.log C + Real.log 2) / c'
    · have h2 : (c' * Real.log 2 / (Real.log C + Real.log 2)) * M ≤ Real.log 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith [(le_div_iff₀' hc').mp hsmall]
      exact hp1.trans ((by rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num :
          (1 : ℝ) = 2 * Real.exp (-Real.log 2)).trans_le (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg h2)) zero_le_two))
    · push Not at hsmall
      have hdiv : Real.log C - Real.log 2 ≤
          c' * M - (c' * Real.log 2 / (Real.log C + Real.log 2)) * M := by
        rw [show c' * M - c' * Real.log 2 / (Real.log C + Real.log 2) * M =
            c' * M * Real.log C / (Real.log C + Real.log 2) by field_simp [hden.ne']; ring,
          le_div_iff₀ hden]
        nlinarith [mul_le_mul_of_nonneg_right ((div_lt_iff₀' hc').mp hsmall).le
          (by linarith : 0 ≤ Real.log C)]
      calc p ≤ C * Real.exp (-c' * M) := hle
        _ = Real.exp (Real.log C + -c' * M) := by rw [Real.exp_add, Real.exp_log (by linarith)]
        _ ≤ Real.exp (Real.log 2 + -(c' * Real.log 2 / (Real.log C + Real.log 2)) * M) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = 2 * Real.exp (-(c' * Real.log 2 / (Real.log C + Real.log 2)) * M) := by
            rw [Real.exp_add, Real.exp_log zero_lt_two]

private lemma mul_pow_rpow_one_div {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) {q : ℕ} (hq : 0 < q) :
    (c ^ q * x) ^ (1 / (q : ℝ)) = c * x ^ (1 / (q : ℝ)) := by
  rw [Real.mul_rpow (pow_nonneg hc q) hx, ← Real.rpow_natCast c q, ← Real.rpow_mul hc,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_one]

private lemma le_pow_of_rpow_one_div_le {x b : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 0 < q)
    (h : x ^ (1 / (q : ℝ)) ≤ b) : x ≤ b ^ q :=
  (show (x ^ (1 / (q : ℝ))) ^ q = x by
    rw [← Real.rpow_natCast _ q, ← Real.rpow_mul hx,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_one]).symm.trans_le
    (pow_le_pow_left₀ (Real.rpow_nonneg hx _) h q)

private lemma rpow_half_mul_two_div {a x : ℝ} (ha : a ≠ 0) (hx : 0 ≤ x) :
    (x ^ (a / 2)) ^ (2 / a) = x := by
  rw [← Real.rpow_mul hx, show (a / 2) * (2 / a) = 1 by field_simp [ha], Real.rpow_one]

theorem sum_pow_le_card_pow_mul_sum_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (z : ι → ℝ) (hz : ∀ i ∈ s, 0 ≤ z i) {p : ℕ} (hp : 1 ≤ p) :
    (∑ i ∈ s, z i) ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, z i ^ p := by
  have hc : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hmean := Real.pow_arith_mean_le_arith_mean_pow s (fun _ ↦ (s.card : ℝ)⁻¹) z
    (fun _ _ ↦ by positivity) (by simp [hc.ne']) hz p
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow, inv_pow] at hmean
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hmul := mul_le_mul_of_nonneg_left hmean (pow_nonneg hc.le (k + 1))
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (k + 1) hc.ne'), one_mul, ← mul_assoc] at hmul
  exact hmul.trans_eq (by simp only [Nat.succ_sub_one, pow_succ']; field_simp [hc.ne'])

private lemma abs_sum_prod_pow_le {n p : ℕ} (hp : 1 ≤ p) (f : Fin n → Fin n → ℝ) (hn : 0 < n) :
    |∑ i : Fin n, ∑ j : Fin n, f i j| ^ p ≤
      (Fintype.card (Fin n × Fin n) : ℝ) ^ (p - 1) * ∑ q : Fin n × Fin n, |f q.1 q.2| ^ p := by
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  have h1 : |∑ i : Fin n, ∑ j : Fin n, f i j| ≤ ∑ q : Fin n × Fin n, |f q.1 q.2| :=
    (Fintype.sum_prod_type (fun q : Fin n × Fin n ↦ f q.1 q.2)).symm ▸
      Finset.abs_sum_le_sum_abs _ _
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 p).trans (sum_pow_le_card_pow_mul_sum_pow Finset.univ
    Finset.univ_nonempty (fun q : Fin n × Fin n ↦ |f q.1 q.2|) (fun _ _ ↦ abs_nonneg _) hp)

theorem row_frob_le_opNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Real.sqrt (∑ j : Fin n, M i j ^ 2) ≤ ‖M‖ := by
  set e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have he : ‖e‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e, Pi.single_apply]
  refine (le_trans (le_of_eq ?_) (Mᵀ.l2_opNorm_mulVec e)).trans_eq (by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial M, Matrix.l2_opNorm_conjTranspose, he,
      mul_one])
  rw [PiLp.norm_eq_of_L2]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by simp [e, Real.norm_eq_abs, sq_abs]

theorem frobeniusNorm_transpose_mul_self_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    QuadraticConc.frobeniusNorm (Mᵀ * M) ≤ ‖M‖ * QuadraticConc.frobeniusNorm M := by
  have hnorm_T : ‖Mᵀ‖ = ‖M‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial M, Matrix.l2_opNorm_conjTranspose]
  have hsq : QuadraticConc.frobeniusNormSq (Mᵀ * M) ≤
      (‖M‖ * QuadraticConc.frobeniusNorm M) ^ 2 := by
    rw [QuadraticConc.frobeniusNormSq_def, Finset.sum_comm]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by rw [← Finset.mul_sum, Finset.sum_comm,
      mul_pow, QuadraticConc.frobeniusNorm_sq, QuadraticConc.frobeniusNormSq_def])
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (Mᵀ.l2_opNorm_mulVec (WithLp.toLp 2 (fun k ↦ M k j))) 2
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, hnorm_T] at h1
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Real.norm_eq_abs,
      sq_abs] using h1
  rw [QuadraticConc.frobeniusNorm_def]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (norm_nonneg M) (QuadraticConc.frobeniusNorm_nonneg M)))

theorem l2_opNorm_transpose_mul_self {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖Mᵀ * M‖ = ‖M‖ ^ 2 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial M, Matrix.l2_opNorm_conjTranspose_mul_self, sq]

theorem l2_opNorm_offDiagPart_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A.offDiagPart‖ ≤ 2 * ‖A‖ := by
  rw [show A.offDiagPart = A - Matrix.diagonal A.diag by ext i j; by_cases h : i = j <;> simp [h]]
  have hdiag : ‖Matrix.diagonal A.diag‖ ≤ ‖A‖ := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (norm_nonneg A)]
    exact Matrix.abs_diag_le_l2_opNorm A
  linarith [norm_sub_le A (Matrix.diagonal A.diag)]

theorem l2_opNorm_blockRestrict_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Λ : Finset (Fin n)) :
    ‖Matrix.of (fun i j : Fin n ↦ if i ∈ Λ ∧ j ∈ Λᶜ then A i j else 0)‖ ≤ ‖A‖ := by
  let d (S : Finset (Fin n)) := Matrix.diagonal fun i : Fin n ↦ if i ∈ S then (1 : ℝ) else 0
  have hd (S : Finset (Fin n)) : ‖d S‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro _; split_ifs <;> norm_num
  rw [show Matrix.of (fun i j : Fin n ↦ if i ∈ Λ ∧ j ∈ Λᶜ then A i j else 0) = d Λ * A * d Λᶜ by
    ext i j; simp only [Matrix.of_apply, Matrix.mul_apply, d, Matrix.diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero,
      Finset.sum_ite_eq']; by_cases hi : i ∈ Λ <;> by_cases hj : j ∈ Λᶜ <;> simp [hi, hj]]
  exact ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
    (norm_nonneg _))).trans ((mul_le_mul (mul_le_mul_of_nonneg_right (hd Λ) (norm_nonneg _))
    (hd Λᶜ) (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))).trans_eq (by ring))

theorem memOrliczPsi_sq_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α K : ℝ} (hα : 0 < α) (hK : 0 < K) {X : Ω → ℝ}
    (hXm : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ)
    (hnorm : psiOrliczNorm α X μ ≤ K) :
    MemOrliczPsi (α / 2) (fun ω ↦ X ω ^ 2) μ ∧
      psiOrliczNorm (α / 2) (fun ω ↦ X ω ^ 2) μ ≤ K ^ 2 := by
  let K₀ : ℝ≥0 := ⟨K, hK.le⟩; let K₂ : ℝ≥0 := ⟨K ^ 2, sq_nonneg K⟩
  have he_le : eOrliczPsiNorm α X μ ≤ (K₀ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hmem,
      ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hnorm
  have hint2 : ∫⁻ ω, ENNReal.ofReal (psiOrlicz (α / 2) (|X ω ^ 2| / (K₂ : ℝ))) ∂μ ≤ 1 := by
    refine ((eOrliczPsiNorm_le_coe_iff hα hXm (show 0 < K₀ from hK)).mp he_le).trans_eq'
      (lintegral_congr fun ω ↦ ?_)
    congr 1; simp only [psiOrlicz_def]; congr 2
    have hbase : |X ω ^ 2| / (K₂ : ℝ) = (|X ω| / K) ^ (2 : ℝ) := by
      change |X ω ^ 2| / K ^ 2 = (|X ω| / K) ^ (2 : ℝ)
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (X ω), ← div_pow, Real.rpow_two]
    change (|X ω| / K) ^ α = (|X ω ^ 2| / (K₂ : ℝ)) ^ (α / 2)
    rw [hbase, ← Real.rpow_mul (div_nonneg (abs_nonneg _) hK.le), mul_div_cancel₀ α two_ne_zero]
  have he2 := (eOrliczPsiNorm_le_coe_iff (half_pos hα) (hXm.pow 2)
    (show 0 < K₂ from sq_pos_of_pos hK)).mpr hint2
  exact ⟨ne_top_of_le_ne_top ENNReal.coe_ne_top he2,
    ENNReal.toReal_le_of_le_ofReal (sq_nonneg K) (he2.trans_eq ENNReal.ofReal_coe_nnreal.symm)⟩

/-- Second-moment factor for unit-scale $\psi_\alpha$ random variables. -/
noncomputable def sqMomentFactor (α : ℝ) : ℝ := (2 * α ^ (-1 / α) * (2 : ℝ) ^ (1 / α)) ^ 2

theorem sqMomentFactor_pos {α : ℝ} (hα : 0 < α) : 0 < sqMomentFactor α := by
  dsimp [sqMomentFactor]; positivity

/-- Centered squared $\psi_{\alpha/2}$-Orlicz scale factor for $\psi_\alpha$ variables. -/
noncomputable def sqCenteredScale (α : ℝ) : ℝ :=
  2 ^ (2 / α - 1) * (1 + sqMomentFactor α / (Real.log 2) ^ (2 / α))

theorem sqCenteredScale_pos {α : ℝ} (hα : 0 < α) : 0 < sqCenteredScale α := by
  dsimp [sqCenteredScale]; have := sqMomentFactor_pos hα; have := Real.log_pos one_lt_two
  positivity

theorem integral_sq_le_sqMomentFactor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α K : ℝ} (hα : 0 < α) {X : Ω → ℝ}
    (hXm : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ)
    (hnorm : psiOrliczNorm α X μ ≤ K) :
    ∫ ω, X ω ^ 2 ∂μ ≤ sqMomentFactor α * K ^ 2 := by
  have hmom := rpow_integral_abs_rpow_le_of_memOrliczPsi (p := 2) hα one_le_two hXm hmem
  rw [show (∫ ω, |X ω| ^ (2 : ℝ) ∂μ) = ∫ ω, X ω ^ 2 ∂μ from
    integral_congr_ae (.of_forall fun _ ↦ by simp)] at hmom
  have hmom' : (∫ ω, X ω ^ 2 ∂μ) ^ (1 / (2 : ℝ)) ≤ 2 * α ^ (-1 / α) * (2 : ℝ) ^ (1 / α) * K :=
    hmom.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (by positivity))
      (by positivity)).trans_eq (by ring))
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _) hmom' 2
  rwa [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow] at hsq

theorem memOrliczPsi_sq_sub_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α K : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hK : 0 < K)
    {X : Ω → ℝ} (hXm : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ)
    (hnorm : psiOrliczNorm α X μ ≤ K) :
    MemOrliczPsi (α / 2) (fun ω ↦ X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂μ) μ ∧
      psiOrliczNorm (α / 2) (fun ω ↦ X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂μ) μ ≤
        sqCenteredScale α * K ^ 2 := by
  have hβ0 : 0 < α / 2 := half_pos hα0; have hβ1 : α / 2 ≤ 1 := div_le_one_of_le₀ hα2 zero_le_two
  obtain ⟨hmem_sq, hnorm_sq⟩ := memOrliczPsi_sq_half hα0 hK hXm hmem hnorm
  set c₀ : ℝ := ∫ ω', X ω' ^ 2 ∂μ
  have hmem_c : MemOrliczPsi (α / 2) (fun _ : Ω ↦ -c₀) μ := by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_const hβ0 (-c₀) μ]; exact ENNReal.ofReal_ne_top
  have hnorm_c : psiOrliczNorm (α / 2) (fun _ : Ω ↦ -c₀) μ ≤
      sqMomentFactor α * K ^ 2 / (Real.log 2) ^ (2 / α) := by
    rw [psiOrliczNorm_const hβ0 (-c₀) μ, abs_neg,
      abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), show (1 : ℝ) / (α / 2) = 2 / α by ring]
    exact div_le_div_of_nonneg_right (integral_sq_le_sqMomentFactor hα0 hXm hmem hnorm)
      (Real.rpow_nonneg (Real.log_pos one_lt_two).le _)
  have hsub_eq : (fun ω ↦ X ω ^ 2 - c₀) = (fun ω ↦ X ω ^ 2) + fun _ ↦ -c₀ :=
    funext fun _ ↦ sub_eq_add_neg _ _
  have hmc : AEStronglyMeasurable (fun _ : Ω ↦ -c₀) μ := aestronglyMeasurable_const
  have hsum_e := eOrliczPsiNorm_add_le hβ0 hβ1 (X := fun ω ↦ X ω ^ 2) (Y := fun _ ↦ -c₀)
    (hXm.pow 2) hmc
  have hsum_r := psiOrliczNorm_add_le hβ0 hβ1 (X := fun ω ↦ X ω ^ 2) (Y := fun _ ↦ -c₀)
    (hXm.pow 2) hmc hmem_sq hmem_c
  rw [← hsub_eq] at hsum_e hsum_r; rw [show (1 : ℝ) / (α / 2) = 2 / α by ring] at hsum_r
  exact ⟨memOrliczPsi_iff.mpr (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hmem_sq, hmem_c⟩)) hsum_e),
    hsum_r.trans ((mul_le_mul_of_nonneg_left (add_le_add hnorm_sq hnorm_c)
      (by positivity)).trans_eq (by dsimp [sqCenteredScale]; ring))⟩

theorem integrable_abs_pow_of_memOrliczPsi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {X : Ω → ℝ}
    (hXm : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ) (p : ℕ) :
    Integrable (fun ω ↦ |X ω| ^ p) μ :=
  (integrable_abs_rpow_of_memOrliczPsi hα (Nat.cast_nonneg p) hXm hmem).congr
    (.of_forall fun _ ↦ Real.rpow_natCast _ p)

theorem integrable_sq_of_memOrliczPsi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {X : Ω → ℝ}
    (hXm : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ) :
    Integrable (fun ω ↦ X ω ^ 2) μ :=
  (integrable_abs_pow_of_memOrliczPsi hα hXm hmem 2).congr (.of_forall fun _ ↦ sq_abs _)

theorem memLp_nat_of_memOrliczPsi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {X : Ω → ℝ}
    (hXm : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ) (p : ℕ) :
    MemLp X (p : ℝ≥0∞) μ := by
  simpa only [ENNReal.coe_natCast] using hmem.memLp hα hXm (p : ℝ≥0)

theorem integrable_abs_pow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} (hp : p ≠ 0) {f : Ω → ℝ} (hf : MemLp f (p : ℝ≥0∞) μ) :
    Integrable (fun ω ↦ |f ω| ^ p) μ :=
  (hf.integrable_norm_rpow (Nat.cast_ne_zero.mpr hp) (ENNReal.natCast_ne_top p)).congr
    (.of_forall fun _ ↦ by simp [ENNReal.toReal_natCast, Real.norm_eq_abs])

theorem memLp_of_integrable_abs_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℕ} (hq : q ≠ 0) {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hfq : Integrable (fun ω ↦ |f ω| ^ q) μ) : MemLp f (q : ℝ≥0∞) μ :=
  (integrable_norm_rpow_iff hf (Nat.cast_ne_zero.mpr hq) (ENNReal.natCast_ne_top q)).mp
    (hfq.congr (.of_forall fun _ ↦ by simp [ENNReal.toReal_natCast, Real.norm_eq_abs]))

theorem memLp_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (∑ i ∈ s, f i) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem integrable_row_sum_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {n q : ℕ} (hq : q ≠ 0) {V : Fin n → Ω → ℝ}
    (hVm : ∀ j, AEStronglyMeasurable (V j) μ) (hmem : ∀ j, MemOrliczPsi α (V j) μ)
    (a : Fin n → ℝ) : Integrable (fun ω ↦ |∑ j : Fin n, a j * V j ω| ^ q) μ :=
  integrable_abs_pow_of_memLp hq (by
    rw [show (fun ω ↦ ∑ j : Fin n, a j * V j ω) = ∑ j : Fin n, fun ω ↦ a j * V j ω by ext _; simp]
    exact memLp_sum_finset Finset.univ fun j _ ↦
      (memLp_nat_of_memOrliczPsi hα (hVm j) (hmem j) q).const_mul (a j))

theorem aestronglyMeasurable_quadForm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) {X : Fin n → Ω → ℝ}
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) :
    AEStronglyMeasurable (fun ω ↦ quadForm B X ω) μ := by
  simp_rw [quadForm_def]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      ((hXm i).const_mul (B i j)).mul (hXm j)

theorem integrable_quadForm_abs_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} (hm : 1 ≤ m) (B : Matrix (Fin n) (Fin n) ℝ)
    {V : Fin n → Ω → ℝ} (hVm : ∀ i, AEStronglyMeasurable (V i) μ)
    (hV2m : ∀ i, Integrable (fun ω ↦ |V i ω| ^ (2 * m)) μ) :
    Integrable (fun ω ↦ |quadForm B V ω| ^ m) μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [quadForm_def, zero_pow (by omega : m ≠ 0)]
  · have hprod (i j : Fin n) : Integrable (fun ω ↦ |V i ω * V j ω| ^ m) μ := by
      refine Integrable.mono' ((hV2m i).add (hV2m j)) (((hVm i).mul (hVm j)).norm.pow m)
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity), abs_mul, mul_pow]
      have hsq (k : Fin n) : (|V k ω| ^ m) ^ 2 = |V k ω| ^ (2 * m) := by
        rw [← pow_mul, mul_comm m 2]
      dsimp only [Pi.add_apply]; linarith [sq_nonneg (|V i ω| ^ m - |V j ω| ^ m), hsq i, hsq j,
        mul_nonneg (pow_nonneg (abs_nonneg (V i ω)) m) (pow_nonneg (abs_nonneg (V j ω)) m)]
    refine Integrable.mono' ((integrable_finsetSum (Finset.univ : Finset (Fin n × Fin n))
      fun q' _ ↦ (hprod q'.1 q'.2).const_mul (|B q'.1 q'.2| ^ m)).const_mul
      ((Fintype.card (Fin n × Fin n) : ℝ) ^ (m - 1)))
      ((aestronglyMeasurable_quadForm B hVm).norm.pow m) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), quadForm_def]
    refine (abs_sum_prod_pow_le hm (fun i j ↦ B i j * V i ω * V j ω) hn_pos).trans_eq ?_
    congr 1; exact Finset.sum_congr rfl fun q' _ ↦ by rw [mul_assoc, abs_mul, mul_pow]

theorem rpow_integral_abs_add_pow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℕ} (hq : 1 ≤ q) {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hfq : Integrable (fun ω ↦ |f ω| ^ q) μ) :
    (∫ ω, |f ω + g ω| ^ q ∂μ) ^ (1 / (q : ℝ)) ≤
      (∫ ω, |f ω| ^ q ∂μ) ^ (1 / (q : ℝ)) + (∫ ω, |g ω| ^ q ∂μ) ^ (1 / (q : ℝ)) := by
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hle := lpNorm_add_le (memLp_of_integrable_abs_pow (by omega) hf hfq)
    (by exact_mod_cast hq : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞)) (g := g)
  rw [lpNorm_eq_integral_norm_rpow_toReal hq0 (ENNReal.natCast_ne_top q) (hf.add hg),
    lpNorm_eq_integral_norm_rpow_toReal hq0 (ENNReal.natCast_ne_top q) hf,
    lpNorm_eq_integral_norm_rpow_toReal hq0 (ENNReal.natCast_ne_top q) hg] at hle
  simpa [ENNReal.toReal_natCast, Real.norm_eq_abs, Real.rpow_natCast, one_div] using hle

end Helpers

/-! ### 2. Diagonal Hanson–Wright Tail (`0 < α ≤ 2`) and `α = 2` Full Bound -/

section DiagonalAndAlphaTwo

/-- **Diagonal Hanson–Wright tail inequality for all `0 < α ≤ 2`**: for mutually independent
centered coordinates `X i` with `psiOrliczNorm α (X i) μ ≤ K` (`K > 0`), the centered diagonal
sum concentrates with rate `2 * exp (-c * min (t^2/(K^4*‖A‖_F^2)) ((t/(K^2*‖A‖))^(α/2)))`. -/
theorem hanson_wright_diag_tail {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ},
        iIndepFun X μ → (∀ i, AEStronglyMeasurable (X i) μ) →
        (∀ i, ∫ ω, X i ω ∂μ = 0) → ∀ {K : ℝ}, 0 < K →
          (∀ i, MemOrliczPsi α (X i) μ) → (∀ i, psiOrliczNorm α (X i) μ ≤ K) →
          ∀ (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}, 0 ≤ t →
            μ.real {ω | t ≤ |∑ i : Fin n, A i i * (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂μ)|} ≤
              2 * Real.exp (-c * min (t ^ 2 / (K ^ 4 * QuadraticConc.frobeniusNorm A ^ 2))
                ((t / (K ^ 2 * ‖A‖)) ^ (α / 2))) := by
  have hβ0 : 0 < α / 2 := half_pos hα0; have hβ1 : α / 2 ≤ 1 := div_le_one_of_le₀ hα2 zero_le_two
  set C₁ := subWeibullSumConst1 (α / 2); set C₂ := subWeibullSumConst2 (α / 2)
  set S₀ := sqCenteredScale α
  have hC₁ := subWeibullSumConst1_pos hβ0; have hC₂ := subWeibullSumConst2_pos hβ0
  have hS₀ := sqCenteredScale_pos hα0
  set c : ℝ := min ((1 / (2 * C₁ * S₀)) ^ 2) ((1 / (2 * C₂ * S₀)) ^ (α / 2))
  have hc : 0 < c := lt_min (sq_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos (by positivity) _)
  have hc1 : C₁ * S₀ * Real.sqrt c ≤ 1 / 2 := (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq (Real.sqrt_sq (by positivity)))
    (by positivity)).trans_eq (by rw [mul_one_div, div_eq_iff (by positivity)]; ring)
  have hc2 : C₂ * S₀ * c ^ (2 / α) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow hc.le (min_le_right _ _) (by positivity)).trans_eq
      (rpow_half_mul_two_div hα0.ne' (by positivity))) (by positivity)).trans_eq
    (by rw [mul_one_div, div_eq_iff (by positivity)]; ring)
  refine ⟨c, hc, fun {Ω} _ {μ} {n} {X} hindep hXm _ {K} hK hmem hnorm A {t} ht ↦ ?_⟩
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  rcases eq_or_ne A 0 with rfl | hA
  · simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, abs_zero,
      QuadraticConc.frobeniusNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, div_zero, norm_zero, Real.zero_rpow hβ0.ne', min_self, Real.exp_zero, mul_one]
    exact ((measureReal_mono (subset_univ _) (measure_ne_top μ _)).trans_eq
      (by rw [probReal_univ])).trans (by norm_num)
  · have hnorm_pos := norm_pos_iff.mpr hA
    have hfrob_pos := (QuadraticConc.frobeniusNorm_pos_iff A).mpr hA
    set M := min (t ^ 2 / (K ^ 4 * QuadraticConc.frobeniusNorm A ^ 2))
      ((t / (K ^ 2 * ‖A‖)) ^ (α / 2))
    set s : ℝ := c * M
    have hM0 : 0 ≤ M := le_min (by positivity) (Real.rpow_nonneg (by positivity) _)
    have hs0 : 0 ≤ s := mul_nonneg hc.le hM0
    let Z : Fin n → Ω → ℝ := fun i ω ↦ X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂μ
    have hZ_indep : iIndepFun Z μ := hindep.comp (fun _ u ↦ u ^ 2 - ∫ ω', X _ ω' ^ 2 ∂μ)
      fun _ ↦ (measurable_id.pow_const 2).sub measurable_const
    have hZ_meas (i : Fin n) : AEStronglyMeasurable (Z i) μ :=
      ((hXm i).pow 2).sub aestronglyMeasurable_const
    have hZ_mean (i : Fin n) : ∫ ω, Z i ω ∂μ = 0 := by
      dsimp [Z]; rw [integral_sub (integrable_sq_of_memOrliczPsi hα0 (hXm i) (hmem i))
        (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
    have hZ_orlicz := fun i ↦ memOrliczPsi_sq_sub_integral hα0 hα2 hK (hXm i) (hmem i) (hnorm i)
    have htail := measureReal_abs_sum_mul_subWeibull_ge_le hZ_indep hZ_meas hZ_mean hβ0 hβ1
      (by positivity : 0 < S₀ * K ^ 2) (fun i ↦ (hZ_orlicz i).1) (fun i ↦ (hZ_orlicz i).2)
      (fun i ↦ A i i) hnorm_pos (fun i ↦ Matrix.abs_diag_le_l2_opNorm A i) hs0
    have hdiag_frob : Real.sqrt (∑ i : Fin n, A i i ^ 2) ≤ QuadraticConc.frobeniusNorm A := by
      rw [QuadraticConc.frobeniusNorm_def, QuadraticConc.frobeniusNormSq_def]
      refine Real.sqrt_le_sqrt ?_; rw [← Matrix.sum_diag_sq_add_sum_offDiagPart_sq A]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _)
    have hsqrt_s : Real.sqrt s ≤ Real.sqrt c * (t / (K ^ 2 * QuadraticConc.frobeniusNorm A)) :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le)).trans_eq (by
        rw [Real.sqrt_mul hc.le, show t ^ 2 / (K ^ 4 * QuadraticConc.frobeniusNorm A ^ 2) =
          (t / (K ^ 2 * QuadraticConc.frobeniusNorm A)) ^ 2 by ring, Real.sqrt_sq (by positivity)])
    have hrpow_s : s ^ (2 / α) ≤ c ^ (2 / α) * (t / (K ^ 2 * ‖A‖)) :=
      (Real.rpow_le_rpow hs0 (mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le)
        (by positivity)).trans_eq (by rw [Real.mul_rpow hc.le (Real.rpow_nonneg (by positivity) _),
          rpow_half_mul_two_div hα0.ne' (by positivity)])
    have hT_le : C₁ * (S₀ * K ^ 2) * Real.sqrt (∑ i : Fin n, A i i ^ 2) * Real.sqrt s +
        C₂ * (S₀ * K ^ 2) * ‖A‖ * s ^ (1 / (α / 2)) ≤ t := by
      rw [show (1 : ℝ) / (α / 2) = 2 / α by ring]
      have h1 : C₁ * (S₀ * K ^ 2) * Real.sqrt (∑ i : Fin n, A i i ^ 2) * Real.sqrt s ≤ 1 / 2 * t :=
        (show _ ≤ C₁ * (S₀ * K ^ 2) * QuadraticConc.frobeniusNorm A *
          (Real.sqrt c * (t / (K ^ 2 * QuadraticConc.frobeniusNorm A))) by gcongr).trans
          ((by field_simp [hK.ne', hfrob_pos.ne'] : _ = (C₁ * S₀ * Real.sqrt c) * t).trans_le
            (mul_le_mul_of_nonneg_right hc1 ht))
      have h2 : C₂ * (S₀ * K ^ 2) * ‖A‖ * s ^ (2 / α) ≤ 1 / 2 * t :=
        (show _ ≤ C₂ * (S₀ * K ^ 2) * ‖A‖ * (c ^ (2 / α) * (t / (K ^ 2 * ‖A‖))) by gcongr).trans
          ((by field_simp [hK.ne', hnorm_pos.ne'] : _ = (C₂ * S₀ * c ^ (2 / α)) * t).trans_le
            (mul_le_mul_of_nonneg_right hc2 ht))
      linarith
    have hsub : {ω | t ≤ |∑ i : Fin n, A i i * Z i ω|} ⊆ {ω | C₁ * (S₀ * K ^ 2) *
        Real.sqrt (∑ i : Fin n, A i i ^ 2) * Real.sqrt s + C₂ * (S₀ * K ^ 2) * ‖A‖ *
        s ^ (1 / (α / 2)) ≤ |∑ i : Fin n, A i i * Z i ω|} := fun _ hω ↦ hT_le.trans hω
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans
      (by simpa [C₁, C₂, s, neg_mul] using htail)

/-- **Full Hanson–Wright inequality at `α = 2`** (`thm:3.1`, $\alpha = 2$, `def:2.4`
parameters): two-sided tail bound around `∫ quadForm A X` with universal constant `1 / 2048`. -/
theorem hanson_wright_alpha_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X μ)
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {K : ℝ} (hK : 0 < K) (hmem : ∀ i, MemOrliczPsi 2 (X i) μ)
    (hnorm : ∀ i, psiOrliczNorm 2 (X i) μ ≤ K) (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |quadForm A X ω - ∫ ω', quadForm A X ω' ∂μ|} ≤
      2 * Real.exp (-(1 / 2048 : ℝ) *
        min (t ^ 2 / (K ^ 4 * varianceProxy A)) (t / (K ^ 2 * operatorScale A))) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  rcases eq_or_ne A 0 with rfl | hA
  · simp only [quadForm_zero, integral_zero, sub_zero, abs_zero, varianceProxy_zero,
      mul_zero, div_zero, operatorScale_eq_norm, norm_zero, min_self, Real.exp_zero, mul_one]
    exact ((measureReal_mono (subset_univ _) (measure_ne_top μ _)).trans_eq
      (by rw [probReal_univ])).trans (by norm_num)
  · rw [varianceProxy_eq_frobeniusNormSq, QuadraticConc.frobeniusNormSq_def, operatorScale_eq_norm]
    exact hindep.measureReal_abs_quadForm_sub_integral_ge_le_of_eOrliczPsiNorm
      (fun i ↦ (hXm i).aemeasurable) hmean hK
      (fun i ↦ (eOrliczPsiNorm_le_ofReal_iff_memOrliczPsi hK.le).mpr ⟨hmem i, hnorm i⟩) hA ht

end DiagonalAndAlphaTwo

/-! ### 3. Bourgain Selector Decoupling in `L^p` (`p ≥ 1`) -/

section BourgainDecouplingLp

private lemma sum_ite_mem_compl {n : ℕ} (Λ : Finset (Fin n)) (f : Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (if i ∈ Λ ∧ j ∈ Λᶜ then f i j else 0) =
      ∑ i ∈ Λ, ∑ j ∈ Λᶜ, f i j := by
  simp_rw [show ∀ i, (∑ j : Fin n, if i ∈ Λ ∧ j ∈ Λᶜ then f i j else 0) =
      if i ∈ Λ then ∑ j ∈ Λᶜ, f i j else 0 from fun i ↦ by
    by_cases hi : i ∈ Λ
    · simp only [hi, true_and, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter]
    · simp [hi], Finset.sum_ite_mem, Finset.univ_inter]

private lemma four_mul_sum_selector_finset_eq_card {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    4 * (∑ Λ : Finset (Fin n), if i ∈ Λ ∧ j ∈ Λᶜ then (1 : ℝ) else 0) =
      (Fintype.card (Finset (Fin n)) : ℝ) := by
  let flip (k : Fin n) : Finset (Fin n) ≃ Finset (Fin n) :=
    ⟨(symmDiff · {k}), (symmDiff · {k}), fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hfl (p q : Finset (Fin n) → Prop) [DecidablePred p] [DecidablePred q] (k : Fin n)
      (h : ∀ Λ, p (flip k Λ) ↔ q Λ) :
      (∑ Λ : Finset (Fin n), if p Λ then (1 : ℝ) else 0) =
        ∑ Λ : Finset (Fin n), if q Λ then 1 else 0 :=
    (Equiv.sum_comp (flip k) _).symm.trans (Finset.sum_congr rfl fun _ _ ↦ by simp [h])
  have hff := hfl (fun Λ ↦ i ∉ Λ ∧ j ∉ Λ) (fun Λ ↦ i ∈ Λ ∧ j ∉ Λ) i
    fun _ ↦ by simp [flip, Finset.mem_symmDiff, hij.symm]
  have htt := hfl (fun Λ ↦ i ∈ Λ ∧ j ∈ Λ) (fun Λ ↦ i ∈ Λ ∧ j ∉ Λ) j
    fun _ ↦ by simp [flip, Finset.mem_symmDiff, hij]
  have hft := (hfl (fun Λ ↦ i ∉ Λ ∧ j ∈ Λ) (fun Λ ↦ i ∉ Λ ∧ j ∉ Λ) j
    fun _ ↦ by simp [flip, Finset.mem_symmDiff, hij]).trans hff
  simp only [Finset.mem_compl]
  have hpart : (∑ Λ : Finset (Fin n), ((if i ∈ Λ ∧ j ∉ Λ then (1 : ℝ) else 0) +
      (if i ∉ Λ ∧ j ∉ Λ then 1 else 0) + (if i ∈ Λ ∧ j ∈ Λ then 1 else 0) +
      (if i ∉ Λ ∧ j ∈ Λ then 1 else 0))) = (Fintype.card (Finset (Fin n)) : ℝ) := by
    rw [show (Fintype.card (Finset (Fin n)) : ℝ) = ∑ _Λ : Finset (Fin n), (1 : ℝ) by simp]
    exact Finset.sum_congr rfl fun Λ _ ↦ by
      by_cases hi : i ∈ Λ <;> by_cases hj : j ∈ Λ <;> simp [hi, hj]
  simp_rw [Finset.sum_add_distrib] at hpart; linarith

private lemma quadForm_offDiagPart_eq_avg {Ω : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → Ω → ℝ) (ω : Ω) :
    quadForm A.offDiagPart X ω = (Fintype.card (Finset (Fin n)) : ℝ)⁻¹ *
      ∑ Λ : Finset (Fin n), 4 * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A.offDiagPart i j * X i ω * X j ω := by
  have hc : (0 : ℝ) < (Fintype.card (Finset (Fin n)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [eq_inv_mul_iff_mul_eq₀ hc.ne', quadForm_def, Finset.mul_sum,
    show (∑ Λ : Finset (Fin n), 4 * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A.offDiagPart i j * X i ω * X j ω) =
        ∑ Λ : Finset (Fin n), ∑ i : Fin n, ∑ j : Fin n,
          4 * (if i ∈ Λ ∧ j ∈ Λᶜ then A.offDiagPart i j * X i ω * X j ω else 0)
      from Finset.sum_congr rfl fun Λ _ ↦ by
        rw [← sum_ite_mem_compl Λ (fun i j ↦ A.offDiagPart i j * X i ω * X j ω), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · rw [← four_mul_sum_selector_finset_eq_card hij, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun Λ _ ↦ by by_cases h : i ∈ Λ ∧ j ∈ Λᶜ <;> simp [h]

private lemma integrable_decoupled_abs_pow {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {n p : ℕ} (hp : 1 ≤ p) (B : Matrix (Fin n) (Fin n) ℝ)
    {U : Fin n → Ω₁ → ℝ} {V : Fin n → Ω₂ → ℝ} (hUm : ∀ i, AEStronglyMeasurable (U i) μ₁)
    (hVm : ∀ j, AEStronglyMeasurable (V j) μ₂) (hUp : ∀ i, Integrable (fun ω₁ ↦ |U i ω₁| ^ p) μ₁)
    (hVp : ∀ j, Integrable (fun ω₂ ↦ |V j ω₂| ^ p) μ₂) :
    Integrable (fun p' : Ω₁ × Ω₂ ↦ |∑ i : Fin n, ∑ j : Fin n, B i j * U i p'.1 * V j p'.2| ^ p)
      (μ₁.prod μ₂) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [zero_pow (by omega : p ≠ 0)]
  · have haes : AEStronglyMeasurable (fun p' : Ω₁ × Ω₂ ↦
        |∑ i : Fin n, ∑ j : Fin n, B i j * U i p'.1 * V j p'.2| ^ p) (μ₁.prod μ₂) :=
      ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          (((hUm i).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).const_mul (B i j)).mul
            ((hVm j).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).norm).pow p
    refine Integrable.mono' ((integrable_finsetSum (Finset.univ : Finset (Fin n × Fin n))
      fun q _ ↦ ((hUp q.1).mul_prod (hVp q.2)).const_mul (|B q.1 q.2| ^ p)).const_mul
      ((Fintype.card (Fin n × Fin n) : ℝ) ^ (p - 1))) haes (.of_forall fun p' ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)]
    refine (abs_sum_prod_pow_le hp (fun i j ↦ B i j * U i p'.1 * V j p'.2) hn_pos).trans_eq ?_
    congr 1; exact Finset.sum_congr rfl fun q _ ↦ by rw [abs_mul, abs_mul, mul_pow, mul_pow,
      mul_assoc]

/-- **Selector decoupling identity in `L^p` (`p ≥ 1`)**: for mutually independent coordinates
`X i` and any selector subset `Λ`, the coupled sum has the same `L^p` moment as the decoupled
block restriction over `μ.prod μ`. -/
theorem selector_coupled_eq_decoupled_abs_pow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n p : ℕ} (hp : 1 ≤ p) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X μ)
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (hXp : ∀ i, Integrable (fun ω ↦ |X i ω| ^ p) μ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Λ : Finset (Fin n)) :
    let B : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦ if i ∈ Λ ∧ j ∈ Λᶜ then A.offDiagPart i j else 0
    Integrable (fun ω ↦ |∑ i ∈ Λ, ∑ j ∈ Λᶜ, A.offDiagPart i j * X i ω * X j ω| ^ p) μ ∧
      ∫ ω, |∑ i ∈ Λ, ∑ j ∈ Λᶜ, A.offDiagPart i j * X i ω * X j ω| ^ p ∂μ =
        ∫ p' : Ω × Ω, |∑ i : Fin n, ∑ j : Fin n, B i j * X i p'.1 * X j p'.2| ^ p ∂(μ.prod μ) := by
  intro B; have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure; let Λ' := Λᶜ
  have hm (S : Finset (Fin n)) := AEMeasurable.of_eval fun i : S ↦ (hXm i.1).aemeasurable
  let φ (uv : (Λ → ℝ) × (Λ' → ℝ)) :=
    |∑ i : Λ, ∑ j : Λ', A.offDiagPart i.1 j.1 * uv.1 i * uv.2 j| ^ p
  have hid := IdentDistrib.comp (f := fun ω ↦ (fun i : Λ ↦ X i.1 ω, fun j : Λ' ↦ X j.1 ω))
    (g := fun p' : Ω × Ω ↦ (fun i : Λ ↦ X i.1 p'.1, fun j : Λ' ↦ X j.1 p'.2))
    ⟨(hm Λ).prodMk (hm Λ'),
      ((hm Λ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        ((hm Λ').comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd), by
      rw [(hindep.indepFun_finset₀ Λ Λ' disjoint_compl_right
        fun i ↦ (hXm i).aemeasurable).map_prod_eq_prod_map_map (hm Λ) (hm Λ'),
        Measure.map_prod_map_of_aemeasurable _ _ (hm Λ) (hm Λ')]; rfl⟩
    (show Measurable φ by fun_prop)
  have hsum (u v : Fin n → ℝ) : φ (fun i : Λ ↦ u i.1, fun j : Λ' ↦ v j.1) =
      |∑ i ∈ Λ, ∑ j ∈ Λᶜ, A.offDiagPart i j * u i * v j| ^ p := by
    change |∑ i : Λ, ∑ j : Λ', A.offDiagPart i.1 j.1 * u i.1 * v j.1| ^ p = _; congr 2
    rw [Finset.sum_coe_sort Λ (fun i ↦ ∑ j : Λ', A.offDiagPart i j.1 * u i * v j)]
    exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_coe_sort Λ' fun j ↦ A.offDiagPart i j * u i * v j
  rw [show (φ ∘ fun ω ↦ (fun i : Λ ↦ X i.1 ω, fun j : Λ' ↦ X j.1 ω)) = _ from
      funext fun ω ↦ hsum (X · ω) (X · ω),
    show (φ ∘ fun p' : Ω × Ω ↦ (fun i : Λ ↦ X i.1 p'.1, fun j : Λ' ↦ X j.1 p'.2)) = _ from
      funext fun p' ↦ hsum (X · p'.1) (X · p'.2),
    show (fun p' : Ω × Ω ↦ |∑ i ∈ Λ, ∑ j ∈ Λᶜ, A.offDiagPart i j * X i p'.1 * X j p'.2| ^ p) =
      fun p' : Ω × Ω ↦ |∑ i : Fin n, ∑ j : Fin n, B i j * X i p'.1 * X j p'.2| ^ p from
      funext fun p' ↦ congrArg (· ^ p) (congrArg abs (by simpa [B, ite_mul] using
        (sum_ite_mem_compl Λ (fun i j ↦ A.offDiagPart i j * X i p'.1 * X j p'.2)).symm))] at hid
  exact ⟨hid.integrable_iff.mpr (integrable_decoupled_abs_pow hp B hXm hXm hXp hXp),
    hid.integral_eq⟩

/-- **Bourgain selector decoupling in `L^p` (`p ≥ 1`)**: for mutually independent random
variables `X i` with `L^p`-integrable coordinates and any matrix `A`, there exists a selector
`Λ : Finset (Fin n)` giving the decoupled restriction `B` with `‖B‖ ≤ ‖A.offDiagPart‖ ≤ 2 * ‖A‖`,
`‖B‖_F^2 ≤ ‖A‖_F^2`, and `L^p` bound up to factor `4`. -/
theorem rpow_integral_quadForm_offDiag_le_decoupled {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X μ)
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (A : Matrix (Fin n) (Fin n) ℝ)
    {p : ℕ} (hp : 1 ≤ p) (hXp : ∀ i, Integrable (fun ω ↦ |X i ω| ^ p) μ) :
    ∃ Λ : Finset (Fin n),
      let B : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun i j ↦ if i ∈ Λ ∧ j ∈ Λᶜ then A.offDiagPart i j else 0
      ‖B‖ ≤ ‖A.offDiagPart‖ ∧ ‖A.offDiagPart‖ ≤ 2 * ‖A‖ ∧
        (∑ i : Fin n, ∑ j : Fin n, B i j ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2) ∧
        (∫ ω, |quadForm A.offDiagPart X ω| ^ p ∂μ) ^ (1 / (p : ℝ)) ≤
          4 * (∫ p' : Ω × Ω, |∑ i : Fin n, ∑ j : Fin n,
            B i j * X i p'.1 * X j p'.2| ^ p ∂(μ.prod μ)) ^ (1 / (p : ℝ)) := by
  have hc : (0 : ℝ) < (Fintype.card (Finset (Fin n)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let cpl (Λ : Finset (Fin n)) (ω : Ω) := ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A.offDiagPart i j * X i ω * X j ω
  let dec (Λ : Finset (Fin n)) (p' : Ω × Ω) := ∑ i : Fin n, ∑ j : Fin n,
    (Matrix.of fun i j ↦ if i ∈ Λ ∧ j ∈ Λᶜ then A.offDiagPart i j else 0) i j * X i p'.1 * X j p'.2
  have hpt (ω : Ω) : |quadForm A.offDiagPart X ω| ^ p ≤ (Fintype.card (Finset (Fin n)) : ℝ)⁻¹ *
      ∑ Λ : Finset (Fin n), (4 : ℝ) ^ p * |cpl Λ ω| ^ p := by
    have h1 : |quadForm A.offDiagPart X ω| ≤
        ∑ Λ : Finset (Fin n), (Fintype.card (Finset (Fin n)) : ℝ)⁻¹ * (4 * |cpl Λ ω|) := by
      rw [quadForm_offDiagPart_eq_avg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hc.le)]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (inv_nonneg.mpr hc.le)).trans_eq ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun Λ _ ↦ by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), mul_left_comm]
    refine ((pow_le_pow_left₀ (abs_nonneg _) h1 p).trans (Real.pow_arith_mean_le_arith_mean_pow
      Finset.univ (fun _ ↦ (Fintype.card (Finset (Fin n)) : ℝ)⁻¹) (fun Λ ↦ 4 * |cpl Λ ω|)
      (fun _ _ ↦ by positivity) (by simp) (fun _ _ ↦ by positivity) p)).trans_eq ?_
    rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_pow 4 _ p
  have hsel (Λ : Finset (Fin n)) := selector_coupled_eq_decoupled_abs_pow hp hindep hXm hXp A Λ
  have hsum_int : Integrable (fun ω ↦ (Fintype.card (Finset (Fin n)) : ℝ)⁻¹ *
      ∑ Λ : Finset (Fin n), (4 : ℝ) ^ p * |cpl Λ ω| ^ p) μ :=
    (integrable_finsetSum Finset.univ fun Λ _ ↦ (hsel Λ).1.const_mul ((4 : ℝ) ^ p)).const_mul _
  have hint_quad : Integrable (fun ω ↦ |quadForm A.offDiagPart X ω| ^ p) μ :=
    Integrable.mono' hsum_int ((aestronglyMeasurable_quadForm A.offDiagPart hXm).norm.pow p)
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)]; exact hpt ω)
  have havg_int : ∫ ω, |quadForm A.offDiagPart X ω| ^ p ∂μ ≤ (Fintype.card (Finset (Fin n)) : ℝ)⁻¹ *
      ∑ Λ : Finset (Fin n), (4 : ℝ) ^ p * ∫ p' : Ω × Ω, |dec Λ p'| ^ p ∂(μ.prod μ) := by
    refine (integral_mono hint_quad hsum_int hpt).trans_eq ?_
    rw [integral_const_mul,
      integral_finsetSum Finset.univ fun Λ _ ↦ (hsel Λ).1.const_mul ((4 : ℝ) ^ p)]
    congr 1; exact Finset.sum_congr rfl fun Λ _ ↦ by rw [integral_const_mul, (hsel Λ).2]
  obtain ⟨Λ₀, _, hΛ₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin n)))
    (fun Λ ↦ ∫ p' : Ω × Ω, |dec Λ p'| ^ p ∂(μ.prod μ)) Finset.univ_nonempty
  refine ⟨Λ₀, l2_opNorm_blockRestrict_le A.offDiagPart Λ₀, l2_opNorm_offDiagPart_le A, ?_, ?_⟩
  · refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_).trans
      (Matrix.sum_sq_offDiagPart_le A)
    dsimp; split_ifs <;> [exact le_rfl; exact (zero_pow two_ne_zero).trans_le (sq_nonneg _)]
  · refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) (havg_int.trans
      ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Λ _ ↦ mul_le_mul_of_nonneg_left
        (hΛ₀ Λ (Finset.mem_univ Λ)) (by positivity)) (inv_nonneg.mpr hc.le)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hc.ne', one_mul]))) (by positivity)).trans_eq
      (mul_pow_rpow_one_div (by norm_num) (integral_nonneg fun _ ↦ by positivity) hp)

end BourgainDecouplingLp

/-! ### 4. Generic Moment-to-Tail and Diagonal/Off-Diagonal Combiners (`0 < α ≤ 2`) -/

section TailCombiners

universe u

/-- **Generic off-diagonal Hanson–Wright moment-to-tail converter (`0 < α ≤ 2`)**: converts any
uniform `2^k`-moment bound for decoupled bilinear forms at unit scale into an exponential
two-regime tail bound for `|quadForm A.offDiagPart X ω|`. -/
theorem hanson_wright_offDiag_tail_of_moments {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {C_off : ℝ} (hC_off : 0 < C_off)
    (hmom : ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {U V : Fin n → Ω → ℝ},
      iIndepFun U μ → iIndepFun V μ → (∀ i, AEStronglyMeasurable (U i) μ) →
      (∀ j, AEStronglyMeasurable (V j) μ) → (∀ i, ∫ ω, U i ω ∂μ = 0) →
      (∀ j, ∫ ω, V j ω ∂μ = 0) → (∀ i, MemOrliczPsi α (U i) μ) → (∀ j, MemOrliczPsi α (V j) μ) →
      (∀ i, psiOrliczNorm α (U i) μ ≤ 1) → (∀ j, psiOrliczNorm α (V j) μ ≤ 1) →
      ∀ (M : Matrix (Fin n) (Fin n) ℝ) {k : ℕ}, 1 ≤ k →
        (∫ p' : Ω × Ω, |∑ i : Fin n, ∑ j : Fin n,
          M i j * U i p'.1 * V j p'.2| ^ (2 ^ k) ∂(μ.prod μ)) ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤
          C_off * (Real.sqrt ((2 ^ k : ℕ) : ℝ) * QuadraticConc.frobeniusNorm M +
            ((2 ^ k : ℕ) : ℝ) ^ (2 / α) * ‖M‖)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ},
        iIndepFun X μ → (∀ i, AEStronglyMeasurable (X i) μ) → (∀ i, ∫ ω, X i ω ∂μ = 0) →
        ∀ {K : ℝ}, 0 < K → (∀ i, MemOrliczPsi α (X i) μ) → (∀ i, psiOrliczNorm α (X i) μ ≤ K) →
          ∀ (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}, 0 ≤ t →
            μ.real {ω | t ≤ |quadForm A.offDiagPart X ω|} ≤
              2 * Real.exp (-c * min (t ^ 2 / (K ^ 4 * QuadraticConc.frobeniusNorm A ^ 2))
                ((t / (K ^ 2 * ‖A‖)) ^ (α / 2))) := by
  set C_tail : ℝ := 8 * C_off; have hC_tail : 0 < C_tail := mul_pos (by norm_num) hC_off
  set lam : ℝ := max 1 ((2 * Real.exp 1 * C_tail) ^ 2)
  have hlam_ge1 : 1 ≤ lam := le_max_left _ _; have hlam_pos : 0 < lam := by positivity
  set c' : ℝ := 1 / (2 * lam); have hc' : 0 < c' := by positivity
  set C_exp : ℝ := Real.exp 2; have hC_exp : 2 ≤ C_exp := by linarith [Real.add_one_le_exp (2 : ℝ)]
  set c : ℝ := c' * Real.log 2 / (Real.log C_exp + Real.log 2)
  have hlog2 := Real.log_pos one_lt_two; have hlogC := Real.log_le_log zero_lt_two hC_exp
  refine ⟨c, div_pos (mul_pos hc' hlog2) (by linarith),
    fun {Ω} _ {μ} {n} {X} hindep hXm hmean {K} hK hmem hnorm A {t} ht ↦ ?_⟩
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hprob_le1 : μ.real {ω | t ≤ |quadForm A.offDiagPart X ω|} ≤ 1 :=
    (measureReal_mono (subset_univ _) (measure_ne_top μ _)).trans_eq (by rw [probReal_univ])
  rcases eq_or_ne A 0 with rfl | hA
  · simp only [QuadraticConc.frobeniusNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, div_zero, norm_zero, Real.zero_rpow (half_pos hα0).ne', min_self,
      Real.exp_zero, mul_one]
    exact hprob_le1.trans (by norm_num)
  · set F : ℝ := QuadraticConc.frobeniusNorm A
    set M : ℝ := min (t ^ 2 / (K ^ 4 * F ^ 2)) ((t / (K ^ 2 * ‖A‖)) ^ (α / 2))
    have hM0 : 0 ≤ M := le_min (by positivity) (Real.rpow_nonneg (by positivity) _)
    refine le_two_mul_exp_of_le_mul_exp hprob_le1 hC_exp hM0 hc' ?_
    by_cases hu2 : M / lam < 2
    · have hexp_le : -2 ≤ -c' * M := by
        have hM_lt : M < 2 * lam := (div_lt_iff₀ hlam_pos).mp hu2
        dsimp [c']; rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, one_mul,
          div_le_iff₀ (by positivity)]; linarith
      refine hprob_le1.trans ((by dsimp [C_exp]; rw [← Real.exp_add, add_neg_cancel,
        Real.exp_zero] : (1 : ℝ) = C_exp * Real.exp (-2)).trans_le (by gcongr))
    · push Not at hu2
      have hnorm_pos := norm_pos_iff.mpr hA
      have hfrob_pos : 0 < F := (QuadraticConc.frobeniusNorm_pos_iff A).mpr hA
      have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) ((le_div_iff₀ hlam_pos).mp hu2)
      have ht_pos : 0 < t := lt_of_le_of_ne ht fun h ↦ by
        simp [M, ← h, Real.zero_rpow (half_pos hα0).ne'] at hM_pos
      set u : ℝ := M / lam; set k : ℕ := Nat.log 2 ⌊u⌋₊; set p : ℕ := 2 ^ k
      have hu2_fl : 2 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hu2)
      have hk1 : 1 ≤ k := Nat.log_pos one_lt_two hu2_fl
      have hp1 : 1 ≤ p := Nat.one_le_pow k 2 (by omega); have hp_pos : (0 : ℝ) < p := by positivity
      have hlam_u : lam * u = M := by dsimp [u]; field_simp [hlam_pos.ne']
      have hlam_p_le_M : lam * (p : ℝ) ≤ M := hlam_u ▸ mul_le_mul_of_nonneg_left
        ((Nat.cast_le (α := ℝ).mpr (Nat.pow_log_le_self 2 (x := ⌊u⌋₊) (by omega))).trans
          (Nat.floor_le (by linarith))) hlam_pos.le
      have hc'M_le_p : c' * M ≤ (p : ℝ) := by
        have h1 : (⌊u⌋₊ : ℝ) + 1 ≤ 2 * (p : ℝ) := by
          have hc0 := Nat.cast_le (α := ℝ).mpr
            (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self one_lt_two ⌊u⌋₊))
          rw [pow_succ'] at hc0; dsimp [p]; push_cast at hc0 ⊢; exact hc0
        have hM_lt : M < 2 * lam * (p : ℝ) := ((mul_lt_mul_of_pos_left
          ((Nat.lt_floor_add_one u).trans_le h1) hlam_pos).trans_eq' (by rw [hlam_u])).trans_eq
          (by ring)
        dsimp [c']; rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
      let Y : Fin n → Ω → ℝ := fun i ω ↦ K⁻¹ * X i ω
      have hY_indep : iIndepFun Y μ :=
        hindep.comp (fun _ x ↦ K⁻¹ * x) fun _ ↦ measurable_const.mul measurable_id
      have hY_meas (i : Fin n) : AEStronglyMeasurable (Y i) μ := (hXm i).const_mul K⁻¹
      have hY_mean (i : Fin n) : ∫ ω, Y i ω ∂μ = 0 := by
        dsimp [Y]; rw [integral_const_mul, hmean i, mul_zero]
      have hY_mem (i : Fin n) : MemOrliczPsi α (Y i) μ := memOrliczPsi_iff.mpr <| by
        rw [show Y i = fun ω ↦ K⁻¹ * X i ω from rfl, eOrliczPsiNorm_const_mul hα0 K⁻¹ (X i) μ]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memOrliczPsi_iff.mp (hmem i))
      have hY_norm (i : Fin n) : psiOrliczNorm α (Y i) μ ≤ 1 := by
        rw [show Y i = fun ω ↦ K⁻¹ * X i ω from rfl, psiOrliczNorm_const_mul hα0 K⁻¹ (X i) μ,
          abs_inv, abs_of_pos hK]
        exact (mul_le_mul_of_nonneg_left (hnorm i) (inv_nonneg.mpr hK.le)).trans_eq
          (inv_mul_cancel₀ hK.ne')
      obtain ⟨Λ, hB_op, hA_off, hB_frob, hdec⟩ := rpow_integral_quadForm_offDiag_le_decoupled
        hY_indep hY_meas A hp1
        (fun i ↦ integrable_abs_pow_of_memOrliczPsi hα0 (hY_meas i) (hY_mem i) p)
      let B : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun i j ↦ if i ∈ Λ ∧ j ∈ Λᶜ then A.offDiagPart i j else 0
      have hB_frob' : QuadraticConc.frobeniusNorm B ≤ F := by
        dsimp [F]; simp_rw [QuadraticConc.frobeniusNorm_def, QuadraticConc.frobeniusNormSq_def]
        exact Real.sqrt_le_sqrt hB_frob
      have hY_lp : (∫ ω, |quadForm A.offDiagPart Y ω| ^ p ∂μ) ^ (1 / (p : ℝ)) ≤
          C_tail * (Real.sqrt (p : ℝ) * F + (p : ℝ) ^ (2 / α) * ‖A‖) := by
        have hcomb := add_le_add (mul_le_mul_of_nonneg_left hB_frob' (Real.sqrt_nonneg (p : ℝ)))
          (mul_le_mul_of_nonneg_left (hB_op.trans hA_off) (Real.rpow_nonneg hp_pos.le (2 / α)))
        have hle_two : Real.sqrt (p : ℝ) * F + (p : ℝ) ^ (2 / α) * (2 * ‖A‖) ≤
            2 * (Real.sqrt (p : ℝ) * F + (p : ℝ) ^ (2 / α) * ‖A‖) := by
          linarith [show 0 ≤ Real.sqrt (p : ℝ) * F by positivity]
        refine hdec.trans ((mul_le_mul_of_nonneg_left ((hmom hY_indep hY_indep hY_meas hY_meas
          hY_mean hY_mean hY_mem hY_mem hY_norm hY_norm B hk1).trans
          (mul_le_mul_of_nonneg_left (hcomb.trans hle_two) hC_off.le)) zero_le_four).trans_eq ?_)
        dsimp [C_tail]; ring
      have hquad_scale (ω : Ω) :
          |quadForm A.offDiagPart X ω| = K ^ 2 * |quadForm A.offDiagPart Y ω| := by
        rw [show quadForm A.offDiagPart X ω = K ^ 2 * quadForm A.offDiagPart Y ω by
          simp_rw [quadForm_def, Y, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            field_simp [hK.ne'], abs_mul, abs_of_nonneg (sq_nonneg K)]
      set t' : ℝ := t / K ^ 2
      have ht' : 0 ≤ t' := div_nonneg ht (sq_nonneg K)
      have ht'_pos : 0 < t' := div_pos ht_pos (sq_pos_of_pos hK)
      have hlam_sq : 2 * Real.exp 1 * C_tail ≤ Real.sqrt lam :=
        Real.le_sqrt_of_sq_le (le_max_right 1 _)
      have hlam_rpow : 2 * Real.exp 1 * C_tail ≤ lam ^ (2 / α) := hlam_sq.trans (by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hlam_ge1 (by linarith [(one_le_div hα0).mpr hα2]))
      have hterm1 : Real.sqrt (p : ℝ) * F ≤ t' / (2 * Real.exp 1 * C_tail) := by
        have h1 := (le_div_iff₀ (by positivity : 0 < K ^ 4 * F ^ 2)).mp
          (hlam_p_le_M.trans (min_le_left _ _))
        have h2 : (Real.sqrt (p : ℝ) * F) ^ 2 ≤ (t' / Real.sqrt lam) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hp_pos.le, div_pow, Real.sq_sqrt hlam_pos.le,
            le_div_iff₀ hlam_pos]; dsimp [t']
          rw [div_pow, le_div_iff₀ (by positivity : 0 < (K ^ 2) ^ 2)]; exact h1.trans_eq' (by ring)
        exact (le_of_sq_le_sq h2 (by positivity)).trans
          (div_le_div_of_nonneg_left ht' (by positivity) hlam_sq)
      have hterm2 : (p : ℝ) ^ (2 / α) * ‖A‖ ≤ t' / (2 * Real.exp 1 * C_tail) := by
        have h2 := Real.rpow_le_rpow (by positivity) (hlam_p_le_M.trans (min_le_right _ _))
          (by positivity : 0 ≤ 2 / α)
        rw [rpow_half_mul_two_div hα0.ne' (by positivity), Real.mul_rpow hlam_pos.le hp_pos.le,
          le_div_iff₀ (by positivity : 0 < K ^ 2 * ‖A‖)] at h2
        exact ((le_div_iff₀ (Real.rpow_pos_of_pos hlam_pos _)).mpr (by
          dsimp [t']; rw [le_div_iff₀ (sq_pos_of_pos hK)]; exact h2.trans_eq' (by ring))).trans
          (div_le_div_of_nonneg_left ht' (by positivity) hlam_rpow)
      have hY_lp_t : (∫ ω, |quadForm A.offDiagPart Y ω| ^ p ∂μ) ^ (1 / (p : ℝ)) ≤ t' / Real.exp 1 :=
        hY_lp.trans ((mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2)
          hC_tail.le).trans_eq (by field_simp [hC_tail.ne', (Real.exp_pos 1).ne']; ring))
      have hY_int := integrable_quadForm_abs_pow hp1 A.offDiagPart hY_meas
        (fun i ↦ integrable_abs_pow_of_memOrliczPsi hα0 (hY_meas i) (hY_mem i) (2 * p))
      have hsub : {ω | t ≤ |quadForm A.offDiagPart X ω|} ⊆
          {ω | t' ^ p ≤ |quadForm A.offDiagPart Y ω| ^ p} := fun ω (hω : t ≤ _) ↦
        pow_le_pow_left₀ ht' ((div_le_iff₀ (sq_pos_of_pos hK)).mpr
          ((hquad_scale ω ▸ hω).trans_eq (mul_comm _ _))) p
      have htail_p : μ.real {ω | t ≤ |quadForm A.offDiagPart X ω|} ≤ Real.exp (-(p : ℝ)) :=
        le_of_mul_le_mul_left (((mul_le_mul_of_nonneg_left (measureReal_mono hsub
          (measure_ne_top μ _)) (pow_nonneg ht' p)).trans (mul_meas_ge_le_integral_of_nonneg
          (ae_of_all μ fun _ ↦ by positivity) hY_int (t' ^ p))).trans
          ((le_pow_of_rpow_one_div_le (integral_nonneg fun _ ↦ by positivity) hp1 hY_lp_t).trans_eq
            (by rw [div_pow, div_eq_mul_inv, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg])))
          (pow_pos ht'_pos p)
      exact (htail_p.trans (Real.exp_le_exp.mpr
        (by rw [neg_mul]; exact neg_le_neg hc'M_le_p))).trans
        (le_mul_of_one_le_left (Real.exp_nonneg _) (by linarith))

/-- **Generic diagonal-plus-off-diagonal Hanson–Wright combiner (`0 < α ≤ 2`)**: combines
`hanson_wright_diag_tail` with an off-diagonal tail bound to yield the full two-sided Hanson–Wright
concentration inequality with `def:2.4` parameters `varianceProxy A` and `operatorScale A`. -/
theorem hanson_wright_of_diag_and_offDiag {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hoffDiag : ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ},
        iIndepFun X μ → (∀ i, AEStronglyMeasurable (X i) μ) → (∀ i, ∫ ω, X i ω ∂μ = 0) →
        ∀ {K : ℝ}, 0 < K → (∀ i, MemOrliczPsi α (X i) μ) → (∀ i, psiOrliczNorm α (X i) μ ≤ K) →
          ∀ (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}, 0 ≤ t →
            μ.real {ω | t ≤ |quadForm A.offDiagPart X ω|} ≤
              2 * Real.exp (-c₂ * min (t ^ 2 / (K ^ 4 * QuadraticConc.frobeniusNorm A ^ 2))
                ((t / (K ^ 2 * ‖A‖)) ^ (α / 2)))) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ},
        iIndepFun X μ → (∀ i, AEStronglyMeasurable (X i) μ) → (∀ i, ∫ ω, X i ω ∂μ = 0) →
        ∀ {K : ℝ}, 0 < K → (∀ i, MemOrliczPsi α (X i) μ) → (∀ i, psiOrliczNorm α (X i) μ ≤ K) →
          ∀ (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}, 0 ≤ t →
            μ.real {ω | t ≤ |quadForm A X ω - ∫ ω', quadForm A X ω' ∂μ|} ≤
              2 * Real.exp (-c * min (t ^ 2 / (K ^ 4 * varianceProxy A))
                ((t / (K ^ 2 * operatorScale A)) ^ (α / 2))) := by
  obtain ⟨c₁, hc₁, hdiag⟩ := hanson_wright_diag_tail.{u} hα0 hα2
  obtain ⟨c₂, hc₂, hoff⟩ := hoffDiag
  set c' : ℝ := min (c₁ / 4) (c₂ / 4); have hc' : 0 < c' := lt_min (by positivity) (by positivity)
  set c : ℝ := c' * Real.log 2 / (Real.log 4 + Real.log 2)
  have hc : 0 < c := by
    have := Real.log_pos one_lt_two; have := Real.log_pos (by norm_num : (1 : ℝ) < 4); positivity
  refine ⟨c, hc, fun {Ω} _ {μ} {n} {X} hindep hXm hmean {K} hK hmem hnorm A {t} ht ↦ ?_⟩
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hprob_le1 : μ.real {ω | t ≤ |quadForm A X ω - ∫ ω', quadForm A X ω' ∂μ|} ≤ 1 :=
    (measureReal_mono (subset_univ _) (measure_ne_top μ _)).trans_eq (by rw [probReal_univ])
  rcases eq_or_ne A 0 with rfl | hA
  · simp only [varianceProxy_zero, mul_zero, div_zero, operatorScale_eq_norm, norm_zero,
      Real.zero_rpow (half_pos hα0).ne', min_self, Real.exp_zero, mul_one]
    exact hprob_le1.trans (by norm_num)
  · have hsplit (ω : Ω) : quadForm A X ω - ∫ ω', quadForm A X ω' ∂μ =
        (∑ i : Fin n, A i i * (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂μ)) + quadForm A.offDiagPart X ω := by
      rw [integral_quadForm_eq_sum_diag A hindep (fun i ↦ (hmem i).integrable hα0 (hXm i))
        (fun i ↦ integrable_sq_of_memOrliczPsi hα0 (hXm i) (hmem i)) hmean,
        quadForm_eq_diag_add_offDiag, ← sub_add_eq_add_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsub : {ω | t ≤ |quadForm A X ω - ∫ ω', quadForm A X ω' ∂μ|} ⊆
        {ω | t / 2 ≤ |∑ i : Fin n, A i i * (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂μ)|} ∪
          {ω | t / 2 ≤ |quadForm A.offDiagPart X ω|} := fun ω hω ↦ by
      change t ≤ |quadForm A X ω - ∫ ω', quadForm A X ω' ∂μ| at hω; rw [hsplit ω] at hω
      by_contra hnot; rw [Set.mem_union, not_or] at hnot
      change ¬(t / 2 ≤ _) ∧ ¬(t / 2 ≤ _) at hnot; push Not at hnot
      linarith [abs_add_le (∑ i : Fin n, A i i * (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂μ))
        (quadForm A.offDiagPart X ω)]
    have hunion := (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    have hvar := varianceProxy_eq_frobeniusNorm_sq A; have hop := operatorScale_eq_norm A
    set M : ℝ := min (t ^ 2 / (K ^ 4 * varianceProxy A)) ((t / (K ^ 2 * operatorScale A)) ^ (α / 2))
    have hM0 : 0 ≤ M := by
      dsimp only [M]; rw [hvar,
        hop]; exact le_min (by positivity) (Real.rpow_nonneg (by positivity) _)
    set Mhalf : ℝ := min ((t / 2) ^ 2 / (K ^ 4 * QuadraticConc.frobeniusNorm A ^ 2))
      (((t / 2) / (K ^ 2 * ‖A‖)) ^ (α / 2))
    have hMhalf_ge : (1 / 4 : ℝ) * M ≤ Mhalf := by
      have h1 : (1 / 4 : ℝ) * (t ^ 2 / (K ^ 4 * varianceProxy A)) =
          (t / 2) ^ 2 / (K ^ 4 * QuadraticConc.frobeniusNorm A ^ 2) := by rw [hvar]; ring
      have h2 : (1 / 4 : ℝ) * (t / (K ^ 2 * operatorScale A)) ^ (α / 2) ≤
          ((t / 2) / (K ^ 2 * ‖A‖)) ^ (α / 2) := by
        rw [hop, show (t / 2) / (K ^ 2 * ‖A‖) = (1 / 2) * (t / (K ^ 2 * ‖A‖)) by ring,
          Real.mul_rpow (by norm_num) (by positivity)]
        have hpow := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num) (by linarith : α / 2 ≤ 2)
        norm_num at hpow; exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by positivity) _)
      exact le_min (h1 ▸ mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans h2)
    have hbr (d : ℝ) (hd0 : 0 ≤ d) (hcd : c' ≤ d / 4) :
        2 * Real.exp (-d * Mhalf) ≤ 2 * Real.exp (-c' * M) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        rw [neg_mul, neg_mul, neg_le_neg_iff]
        exact (mul_le_mul_of_nonneg_right hcd hM0).trans ((by ring : (d / 4) * M =
          d * ((1 / 4 : ℝ) * M)).trans_le (mul_le_mul_of_nonneg_left hMhalf_ge hd0)))) zero_le_two
    refine le_two_mul_exp_of_le_mul_exp hprob_le1 (by norm_num : (2 : ℝ) ≤ 4) hM0 hc' ?_
    linarith [hunion, hdiag hindep hXm hmean hK hmem hnorm A (by linarith : 0 ≤ t / 2),
      hoff hindep hXm hmean hK hmem hnorm A (by linarith : 0 ≤ t / 2),
      hbr c₁ hc₁.le (min_le_left _ _), hbr c₂ hc₂.le (min_le_right _ _)]

end TailCombiners

end Papers.arxiv_2509_03439
