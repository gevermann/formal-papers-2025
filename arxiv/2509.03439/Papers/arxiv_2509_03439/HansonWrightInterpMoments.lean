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

import Papers.arxiv_2509_03439.HansonWrightBase
import Papers.arxiv_2509_03439.HansonWrightInterpPrep
import Papers.arxiv_2509_03439.HansonWrightInterpTrunc
import PaperLib.Probability.Moments.SubGaussianMoments
import PaperLib.Probability.Moments.SubWeibullMomentsExt
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.Basic

/-!
# Symmetric Moment Induction for Interpolation-Regime Hanson–Wright (`1 < α < 2`)

This module proves the `2^k`-moment induction for symmetric independent unit-scale $\psi_\alpha$
random vectors (`1 < α < 2`), serving as the core inductive engine for
`Papers.arxiv_2509_03439.HansonWrightInterp`.

## Main definitions

* `cInterpSymm`: explicit symmetric moment-induction constant (`1 < α < 2`).

## Main results

* `hanson_wright_offDiag_moments_interp_symm`: uniform `2^k`-moment bound for decoupled
  symmetric bilinear sub-Weibull forms (`1 < α < 2`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator Matrix Topology

namespace Papers.arxiv_2509_03439

/-! ### 1. Local Analytic and Moment Helpers -/

section Helpers

lemma le_pow_of_rpow_one_div_le {x b : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 0 < q)
    (h : x ^ (1 / (q : ℝ)) ≤ b) : x ≤ b ^ q :=
  (show (x ^ (1 / (q : ℝ))) ^ q = x by
    rw [← Real.rpow_natCast _ q, ← Real.rpow_mul hx,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_one]).symm.trans_le
    (pow_le_pow_left₀ (Real.rpow_nonneg hx _) h q)

lemma mul_pow_rpow_one_div {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) {q : ℕ} (hq : 0 < q) :
    (c ^ q * x) ^ (1 / (q : ℝ)) = c * x ^ (1 / (q : ℝ)) := by
  rw [Real.mul_rpow (pow_nonneg hc q) hx, ← Real.rpow_natCast c q, ← Real.rpow_mul hc,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_one]

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  refine Real.sqrt_le_sqrt ?_; rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma sqrt_add3_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  exact (sqrt_add_le (add_nonneg ha hb) hc).trans (by linarith [sqrt_add_le ha hb])

private lemma scale_diag_off_bound {α w q F No C S : ℝ} (hw : 0 ≤ w) (hq : 0 < q)
    (hF : 0 ≤ F) (hNo : 0 ≤ No) (hC : 0 ≤ C) (hD : 0 ≤ cDiagInterp α)
    (hcross : w * Real.sqrt (Real.sqrt q * No * F) ≤ S / 2)
    (hq_inv : w * (q ^ (1 / α) * No) ≤ S) :
    w * Real.sqrt (cDiagInterp α * (Real.sqrt q * No * F + q ^ (2 / α) * No ^ 2)) ≤
        2 * Real.sqrt (cDiagInterp α) * S ∧
      w * (2 * Real.sqrt (C * (Real.sqrt q * No * F + 2 * q ^ (2 / α) * No ^ 2))) ≤
        4 * Real.sqrt C * S := by
  have hS0 : 0 ≤ S := by
    have : 0 ≤ w * (q ^ (1 / α) * No) := mul_nonneg hw (mul_nonneg (Real.rpow_nonneg hq.le _) hNo)
    linarith
  have hq2 : q ^ (2 / α) * No ^ 2 = (q ^ (1 / α) * No) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (q ^ (1 / α)) 2, ← Real.rpow_mul hq.le]
    congr 1; norm_num; ring
  have hrt1 : Real.sqrt (Real.sqrt q * No * F + q ^ (2 / α) * No ^ 2) ≤
      Real.sqrt (Real.sqrt q * No * F) + q ^ (1 / α) * No := by
    rw [hq2]
    exact (sqrt_add_le (by positivity) (sq_nonneg _)).trans_eq (by
      rw [Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hq.le _) hNo)])
  have hrt2 : Real.sqrt (Real.sqrt q * No * F + 2 * q ^ (2 / α) * No ^ 2) ≤
      Real.sqrt (Real.sqrt q * No * F) + Real.sqrt 2 * (q ^ (1 / α) * No) := by
    rw [mul_assoc 2, hq2]
    refine (sqrt_add_le (by positivity) (by positivity)).trans_eq ?_
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hq.le _) hNo)]
  have hstep1 : w * Real.sqrt (cDiagInterp α * (Real.sqrt q * No * F + q ^ (2 / α) * No ^ 2)) ≤
      2 * Real.sqrt (cDiagInterp α) * S := by
    rw [Real.sqrt_mul hD]
    calc w * (Real.sqrt (cDiagInterp α) *
          Real.sqrt (Real.sqrt q * No * F + q ^ (2 / α) * No ^ 2))
        ≤ Real.sqrt (cDiagInterp α) *
            (w * (Real.sqrt (Real.sqrt q * No * F) + q ^ (1 / α) * No)) := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrt1 hw) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (cDiagInterp α) * (S / 2 + S) := by
          rw [mul_add]; exact mul_le_mul_of_nonneg_left (add_le_add hcross hq_inv)
            (Real.sqrt_nonneg _)
      _ ≤ 2 * Real.sqrt (cDiagInterp α) * S := by nlinarith [Real.sqrt_nonneg (cDiagInterp α)]
  have hstep2 : w * (2 * Real.sqrt (C * (Real.sqrt q * No * F + 2 * q ^ (2 / α) * No ^ 2))) ≤
      4 * Real.sqrt C * S := by
    rw [Real.sqrt_mul hC]
    have hrt2_bd : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
    calc w * (2 * (Real.sqrt C *
          Real.sqrt (Real.sqrt q * No * F + 2 * q ^ (2 / α) * No ^ 2)))
        ≤ 2 * Real.sqrt C *
            (w * (Real.sqrt (Real.sqrt q * No * F) + Real.sqrt 2 * (q ^ (1 / α) * No))) := by
          rw [show w * (2 * (Real.sqrt C *
            Real.sqrt (Real.sqrt q * No * F + 2 * q ^ (2 / α) * No ^ 2))) =
            2 * Real.sqrt C * (w * Real.sqrt (Real.sqrt q * No * F + 2 * q ^ (2 / α) * No ^ 2))
            by ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrt2 hw) (by positivity)
      _ ≤ 2 * Real.sqrt C * (S / 2 + Real.sqrt 2 * S) := by
          rw [mul_add, mul_left_comm w (Real.sqrt 2)]
          exact mul_le_mul_of_nonneg_left
            (add_le_add hcross (mul_le_mul_of_nonneg_left hq_inv (Real.sqrt_nonneg _)))
            (by positivity)
      _ ≤ 4 * Real.sqrt C * S := by nlinarith [mul_nonneg (Real.sqrt_nonneg C) hS0]
  exact ⟨hstep1, hstep2⟩

private noncomputable def cExpDecay (r β a : ℝ) : ℝ :=
  ((Nat.ceil (r / β)).factorial + 1 : ℝ) * a ^ (-(r / β))

private lemma cExpDecay_pos {r β a : ℝ} (ha : 0 < a) : 0 < cExpDecay r β a := by
  dsimp [cExpDecay]; positivity

private lemma rpow_mul_exp_neg_le {r β a : ℝ} (hr : 0 < r) (hβ : 0 < β) (ha : 0 < a)
    {q : ℝ} (hq : 1 ≤ q) : q ^ r * Real.exp (-a * q ^ β) ≤ cExpDecay r β a := by
  set t : ℝ := r / β; set N : ℕ := Nat.ceil t; set u : ℝ := a * q ^ β
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hu_pos : 0 < u := mul_pos ha (Real.rpow_pos_of_pos hq0 β)
  have hqr : q ^ r = a ^ (-t) * u ^ t := by
    rw [show u = a * q ^ β from rfl, Real.mul_rpow ha.le (Real.rpow_nonneg hq0.le β),
      ← Real.rpow_mul hq0.le, show β * t = r by dsimp [t]; exact mul_div_cancel₀ r hβ.ne',
      ← mul_assoc, Real.rpow_neg ha.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos ha t).ne', one_mul]
  rw [hqr, show -a * q ^ β = -u by dsimp [u]; ring, mul_assoc,
    show cExpDecay r β a = a ^ (-t) * ((N.factorial : ℝ) + 1) by dsimp [cExpDecay, t, N]; ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hu1 : u ≤ 1
  · have h1 : u ^ t ≤ 1 := Real.rpow_le_one hu_pos.le hu1 (div_pos hr hβ).le
    have h2 := Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)
    have h3 : (0 : ℝ) ≤ (N.factorial : ℝ) := by positivity
    exact (mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans (by linarith)
  · push Not at hu1
    have huN : u ^ t ≤ u ^ N := by
      rw [← Real.rpow_natCast u N]; exact Real.rpow_le_rpow_of_exponent_le hu1.le (Nat.le_ceil t)
    have hfac := ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))).mp
      (Real.pow_div_factorial_le_exp u hu_pos.le N)).trans_eq (mul_comm _ _)
    calc u ^ t * Real.exp (-u) ≤ ((N.factorial : ℝ) * Real.exp u) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right (huN.trans hfac) (Real.exp_pos _).le
      _ = (N.factorial : ℝ) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ (N.factorial : ℝ) + 1 := by linarith

private lemma integral_eq_zero_of_symm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hsym : IdentDistrib (-X) X μ μ) :
    ∫ ω, X ω ∂μ = 0 := by
  have h1 : ∫ ω, (-X) ω ∂μ = ∫ ω, X ω ∂μ := hsym.integral_eq
  simp only [Pi.neg_apply, integral_neg] at h1
  linarith

lemma integrable_decoupled_abs_pow {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {n p : ℕ} (hp : 1 ≤ p) (B : Matrix (Fin n) (Fin n) ℝ)
    {U : Fin n → Ω₁ → ℝ} {V : Fin n → Ω₂ → ℝ} (hUm : ∀ i, AEStronglyMeasurable (U i) μ₁)
    (hVm : ∀ j, AEStronglyMeasurable (V j) μ₂) (hUp : ∀ i, Integrable (fun ω₁ ↦ |U i ω₁| ^ p) μ₁)
    (hVp : ∀ j, Integrable (fun ω₂ ↦ |V j ω₂| ^ p) μ₂) :
    Integrable (fun p' : Ω₁ × Ω₂ ↦ |∑ i : Fin n, ∑ j : Fin n, B i j * U i p'.1 * V j p'.2| ^ p)
      (μ₁.prod μ₂) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [zero_pow (by omega : p ≠ 0)]
  · have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn_pos⟩, ⟨0, hn_pos⟩)⟩
    have haes : AEStronglyMeasurable (fun p' : Ω₁ × Ω₂ ↦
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
    exact ((pow_le_pow_left₀ (abs_nonneg _) ((Fintype.sum_prod_type (fun q : Fin n × Fin n ↦
        B q.1 q.2 * U q.1 p'.1 * V q.2 p'.2)).symm ▸ Finset.abs_sum_le_sum_abs _ _) p).trans
      (sum_pow_le_card_pow_mul_sum_pow Finset.univ Finset.univ_nonempty
        (fun q : Fin n × Fin n ↦ |B q.1 q.2 * U q.1 p'.1 * V q.2 p'.2|)
        (fun _ _ ↦ abs_nonneg _) hp)).trans_eq (by
      congr 1; exact Finset.sum_congr rfl fun q _ ↦ by
        rw [abs_mul, abs_mul, mul_pow, mul_pow, mul_assoc])

private lemma sum_mul_sq_expand {Ω : Type*} {n : ℕ} (a : Fin n → ℝ) (X : Fin n → Ω → ℝ) :
    (fun ω ↦ (∑ i : Fin n, a i * X i ω) ^ 2) =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, (a i * a j) * (X i ω * X j ω) := by
  ext ω; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integral_sum_mul_sq_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X μ)
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hint : ∀ i, Integrable (X i) μ) (hsq : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) μ)
    (a : Fin n → ℝ) :
    Integrable (fun ω ↦ (∑ i : Fin n, a i * X i ω) ^ 2) μ ∧
      ∫ ω, (∑ i : Fin n, a i * X i ω) ^ 2 ∂μ = ∑ i : Fin n, a i ^ 2 * ∫ ω, X i ω ^ 2 ∂μ := by
  have hint_ij (i j : Fin n) : Integrable (fun ω ↦ (a i * a j) * (X i ω * X j ω)) μ := by
    by_cases hij : i = j
    · subst hij; simpa [sq] using (hsq i).const_mul (a i * a i)
    · exact (IndepFun.integrable_mul (hindep.indepFun hij) (hint i) (hint j)).const_mul _
  rw [sum_mul_sq_expand]
  refine ⟨integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j,
    Finset.sum_eq_single i (fun j _ hij ↦ by
      rw [integral_const_mul, IndepFun.integral_fun_mul_eq_mul_integral
        (hindep.indepFun hij.symm) (hXm i) (hXm j), hmean i, zero_mul, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h), ← sq]
  simp_rw [← sq, integral_const_mul]

private lemma integral_sum_mul_sq_le_sqMomentFactor {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {α : ℝ} (hα0 : 0 < α) {n : ℕ} {X : Fin n → Ω → ℝ}
    (hind : iIndepFun X μ) (hXm : ∀ i, AEStronglyMeasurable (X i) μ)
    (hm : ∀ i, ∫ ω, X i ω ∂μ = 0) (hmem : ∀ i, MemOrliczPsi α (X i) μ)
    (hn : ∀ i, psiOrliczNorm α (X i) μ ≤ 1) (a : Fin n → ℝ) :
    ∫ ω, (∑ i : Fin n, a i * X i ω) ^ 2 ∂μ ≤ sqMomentFactor α * ∑ i : Fin n, a i ^ 2 := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  rw [(integral_sum_mul_sq_of_iIndepFun hind hXm hm (fun i ↦ (hmem i).integrable hα0 (hXm i))
    (fun i ↦ integrable_sq_of_memOrliczPsi hα0 (hXm i) (hmem i)) a).2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [mul_comm (sqMomentFactor α)]
  exact mul_le_mul_of_nonneg_left ((integral_sq_le_sqMomentFactor hα0 (hXm i) (hmem i)
    (hn i)).trans_eq (by rw [one_pow, mul_one])) (sq_nonneg _)

end Helpers

/-! ### 2. Symmetric `2^k`-Moment Induction (`1 < α < 2`) -/

section MomentInduction

private lemma sqrt_centered_G_bound {Ω₂ : Type*} [MeasurableSpace Ω₂] {μ₂ : Measure Ω₂}
    {n : ℕ} {W : Fin n → Ω₂ → ℝ} (hindW : iIndepFun W μ₂) (hWm : ∀ j, AEStronglyMeasurable (W j) μ₂)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hWmem : ∀ j, MemOrliczPsi α (W j) μ₂)
    (hWnorm : ∀ j, psiOrliczNorm α (W j) μ₂ ≤ 1) (M : Matrix (Fin n) (Fin n) ℝ)
    {k : ℕ} {E_bound C_ind : ℝ} (hE0 : 0 ≤ E_bound) (hC0 : 0 ≤ C_ind)
    (hEW : ∀ j, ∫ ω, W j ω ^ 2 ∂μ₂ ≤ E_bound)
    (hIH : ∀ B : Matrix (Fin n) (Fin n) ℝ,
      (∫ q : Ω₂ × Ω₂, |∑ i : Fin n, ∑ j : Fin n, B i j * W i q.1 * W j q.2| ^ (2 ^ k)
          ∂(μ₂.prod μ₂)) ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤
        C_ind * (Real.sqrt ((2 ^ k : ℕ) : ℝ) * QuadraticConc.frobeniusNorm B +
          ((2 ^ k : ℕ) : ℝ) ^ (2 / α) * ‖B‖)) :
    let p : ℕ := 2 ^ k
    (∫ ω, (Real.sqrt (∑ i : Fin n, (M *ᵥ (fun j ↦ W j ω)) i ^ 2)) ^ (2 * p) ∂μ₂) ^
        (1 / ((2 * p : ℕ) : ℝ)) ≤
      Real.sqrt E_bound * QuadraticConc.frobeniusNorm M +
        Real.sqrt (cDiagInterp α * (Real.sqrt (2 * (p : ℝ)) *
          (‖M‖ * QuadraticConc.frobeniusNorm M) + (2 * (p : ℝ)) ^ (2 / α) * ‖M‖ ^ 2)) +
        2 * Real.sqrt (C_ind * (Real.sqrt (p : ℝ) * (‖M‖ * QuadraticConc.frobeniusNorm M) +
          2 * (p : ℝ) ^ (2 / α) * ‖M‖ ^ 2)) := by
  intro p; have : IsProbabilityMeasure μ₂ := hindW.isProbabilityMeasure
  have hp1 : 1 ≤ p := Nat.one_le_pow k 2 zero_lt_two
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
  set G : Matrix (Fin n) (Fin n) ℝ := Mᵀ * M
  let S (ω : Ω₂) : ℝ := ∑ i : Fin n, (M *ᵥ (fun j ↦ W j ω)) i ^ 2
  have hS_nn (ω : Ω₂) : 0 ≤ S ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_eq_quad (ω : Ω₂) : S ω = quadForm G W ω := by
    simp only [S, Matrix.mulVec, dotProduct, sq, quadForm_def, G, Matrix.mul_apply,
      Matrix.transpose_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  let E_term : ℝ := ∑ j : Fin n, G j j * ∫ ω', W j ω' ^ 2 ∂μ₂
  let D (ω : Ω₂) : ℝ := ∑ j : Fin n, G j j * (W j ω ^ 2 - ∫ ω', W j ω' ^ 2 ∂μ₂)
  let Q (ω : Ω₂) : ℝ := quadForm G.offDiagPart W ω
  have hS_decomp (ω : Ω₂) : S ω = E_term + D ω + Q ω := by
    rw [hS_eq_quad, quadForm_eq_diag_add_offDiag]; simp only [E_term, D, Q]
    rw [← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hGjj_nn (j : Fin n) : 0 ≤ G j j := by
    dsimp [G]; rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun i _ ↦ by
      rw [Matrix.transpose_apply, ← sq]; exact sq_nonneg _
  have hGtr : ∑ j : Fin n, G j j = QuadraticConc.frobeniusNorm M ^ 2 := by
    rw [QuadraticConc.frobeniusNorm_sq, QuadraticConc.frobeniusNormSq_def]
    simp_rw [G, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    exact Finset.sum_comm
  have hEnn : 0 ≤ E_term := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hGjj_nn j) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hE_le : E_term ≤ E_bound * QuadraticConc.frobeniusNorm M ^ 2 := by
    calc ∑ j : Fin n, G j j * ∫ ω', W j ω' ^ 2 ∂μ₂
        ≤ ∑ j : Fin n, G j j * E_bound :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hEW j) (hGjj_nn j)
      _ = E_bound * QuadraticConc.frobeniusNorm M ^ 2 := by rw [← Finset.sum_mul, hGtr, mul_comm]
  obtain ⟨hD_mem, hD_le⟩ := diag_centered_lp_bound hindW hWm hα0 hα2 hWmem hWnorm G hp1
  have hWp (j : Fin n) : Integrable (fun ω ↦ |W j ω| ^ p) μ₂ :=
    integrable_abs_pow_of_memOrliczPsi hα0 (hWm j) (hWmem j) p
  have hW2p (j : Fin n) : Integrable (fun ω ↦ |W j ω| ^ (2 * p)) μ₂ :=
    integrable_abs_pow_of_memOrliczPsi hα0 (hWm j) (hWmem j) (2 * p)
  obtain ⟨Λ, hB_op, hG_off, hB_frob, hQ_dec⟩ :=
    rpow_integral_quadForm_offDiag_le_decoupled hindW hWm G hp1 hWp
  have hQ_aes : AEStronglyMeasurable Q μ₂ := aestronglyMeasurable_quadForm G.offDiagPart hWm
  have hQ_int : Integrable (fun ω ↦ |Q ω| ^ p) μ₂ :=
    integrable_quadForm_abs_pow hp1 G.offDiagPart hWm hW2p
  have hQ_mem : MemLp (fun ω ↦ |Q ω|) (ENNReal.ofReal (p : ℝ)) μ₂ := by
    rw [ENNReal.ofReal_natCast]
    exact (memLp_of_integrable_abs_pow (by omega) hQ_aes hQ_int).abs
  have hD_aes : AEStronglyMeasurable D μ₂ := hD_mem.aestronglyMeasurable
  have hS_aes : AEStronglyMeasurable S μ₂ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (hWm j).const_mul (M i j)).pow 2
  have hS_mem : MemLp S (ENNReal.ofReal (p : ℝ)) μ₂ := by
    have hE_mem : MemLp (fun _ : Ω₂ ↦ E_term) (ENNReal.ofReal (p : ℝ)) μ₂ := memLp_const E_term
    have hQ_mem' : MemLp Q (ENNReal.ofReal (p : ℝ)) μ₂ := by
      rw [ENNReal.ofReal_natCast]; exact memLp_of_integrable_abs_pow (by omega) hQ_aes hQ_int
    have hS_eq : S = (fun _ : Ω₂ ↦ E_term) + D + Q := funext hS_decomp
    rw [hS_eq]
    exact (hE_mem.add hD_mem).add hQ_mem'
  have hS_pow_eq (ω : Ω₂) : (Real.sqrt (S ω)) ^ (2 * p) = S ω ^ (p : ℝ) := by
    rw [pow_mul, Real.sq_sqrt (hS_nn ω), Real.rpow_natCast]
  have hS_int : Integrable (fun ω ↦ S ω ^ (p : ℝ)) μ₂ := by
    refine (integrable_rpow_of_memLp hp_pos hS_mem).congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [abs_of_nonneg (hS_nn ω)]
  have hRHS_mem : MemLp (fun ω ↦ E_term + |D ω| + |Q ω|) (ENNReal.ofReal (p : ℝ)) μ₂ :=
    ((memLp_const E_term).add hD_mem.abs).add hQ_mem
  have hRHS_int : Integrable (fun ω ↦ (E_term + |D ω| + |Q ω|) ^ (p : ℝ)) μ₂ := by
    refine (integrable_rpow_of_memLp hp_pos hRHS_mem).congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [abs_of_nonneg (add_nonneg (add_nonneg hEnn (abs_nonneg _)) (abs_nonneg _))]
  have hS_le_RHS (ω : Ω₂) : S ω ^ (p : ℝ) ≤ (E_term + |D ω| + |Q ω|) ^ (p : ℝ) := by
    refine Real.rpow_le_rpow (hS_nn ω) ?_ hp_pos.le
    rw [hS_decomp ω]
    linarith [le_abs_self (D ω), le_abs_self (Q ω)]
  have hmink : (∫ ω, (Real.sqrt (S ω)) ^ (2 * p) ∂μ₂) ^ (1 / (p : ℝ)) ≤
      E_term + (∫ ω, |D ω| ^ p ∂μ₂) ^ (1 / (p : ℝ)) + (∫ ω, |Q ω| ^ p ∂μ₂) ^ (1 / (p : ℝ)) := by
    simp_rw [hS_pow_eq]
    have hmono := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (hS_nn _) _)
      (integral_mono hS_int hRHS_int hS_le_RHS) (one_div_pos.mpr hp_pos).le
    have hr3 := rpow_integral_add3_le (by exact_mod_cast hp1 : (1 : ℝ) ≤ (p : ℝ))
      (fun _ ↦ hEnn) (fun ω ↦ abs_nonneg (D ω)) (fun ω ↦ abs_nonneg (Q ω))
      (memLp_const E_term) hD_mem.abs hQ_mem
    have hE_eq : (∫ _ : Ω₂, E_term ^ (p : ℝ) ∂μ₂) ^ (1 / (p : ℝ)) = E_term := by
      rw [integral_const, probReal_univ, one_smul, ← Real.rpow_mul hEnn,
        mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    rw [hE_eq] at hr3
    simp_rw [Real.rpow_natCast] at hmono hr3 ⊢
    exact hmono.trans hr3
  have hD_fin : (∫ ω, |D ω| ^ p ∂μ₂) ^ (1 / (p : ℝ)) ≤
      cDiagInterp α * (Real.sqrt (2 * (p : ℝ)) * (‖M‖ * QuadraticConc.frobeniusNorm M) +
        (2 * (p : ℝ)) ^ (2 / α) * ‖M‖ ^ 2) := by
    refine hD_le.trans ?_
    have hfrobG := frobeniusNorm_transpose_mul_self_le M
    have hopG := l2_opNorm_transpose_mul_self M
    have hcD := (cDiagInterp_pos hα0).le
    dsimp [G] at hfrobG hopG ⊢
    rw [hopG]
    gcongr
  have hQ_fin : (∫ ω, |Q ω| ^ p ∂μ₂) ^ (1 / (p : ℝ)) ≤
      4 * (C_ind * (Real.sqrt (p : ℝ) * (‖M‖ * QuadraticConc.frobeniusNorm M) +
        2 * (p : ℝ) ^ (2 / α) * ‖M‖ ^ 2)) := by
    let B : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦ if i ∈ Λ ∧ j ∈ Λᶜ then G.offDiagPart i j else 0
    have hB_frob' : QuadraticConc.frobeniusNorm B ≤ ‖M‖ * QuadraticConc.frobeniusNorm M := by
      have h1 : QuadraticConc.frobeniusNorm B ≤ QuadraticConc.frobeniusNorm G := by
        simp_rw [QuadraticConc.frobeniusNorm_def, QuadraticConc.frobeniusNormSq_def]
        exact Real.sqrt_le_sqrt hB_frob
      exact h1.trans (frobeniusNorm_transpose_mul_self_le M)
    have hB_op' : ‖B‖ ≤ 2 * ‖M‖ ^ 2 :=
      (hB_op.trans hG_off).trans_eq (by rw [l2_opNorm_transpose_mul_self M])
    have h1 := hQ_dec.trans (mul_le_mul_of_nonneg_left (hIH B) zero_le_four)
    refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC0) zero_le_four)
    have h2 : Real.sqrt (p : ℝ) * QuadraticConc.frobeniusNorm B ≤
        Real.sqrt (p : ℝ) * (‖M‖ * QuadraticConc.frobeniusNorm M) :=
      mul_le_mul_of_nonneg_left hB_frob' (Real.sqrt_nonneg _)
    have h3 : (p : ℝ) ^ (2 / α) * ‖B‖ ≤ 2 * (p : ℝ) ^ (2 / α) * ‖M‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hB_op' (Real.rpow_nonneg hp_pos.le _)).trans_eq (by ring)
    exact add_le_add h2 h3
  have hrpow_sqrt :
      (∫ ω, (Real.sqrt (S ω)) ^ (2 * p) ∂μ₂) ^ (1 / ((2 * p : ℕ) : ℝ)) =
        Real.sqrt ((∫ ω, (Real.sqrt (S ω)) ^ (2 * p) ∂μ₂) ^ (1 / (p : ℝ))) := by
    rw [show (1 / ((2 * p : ℕ) : ℝ)) = (1 / (p : ℝ)) * (1 / 2 : ℝ) by push_cast; ring,
      Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (Real.sqrt_nonneg _) _),
      ← Real.sqrt_eq_rpow]
  rw [hrpow_sqrt]
  refine (Real.sqrt_le_sqrt hmink).trans ?_
  refine (sqrt_add3_le hEnn (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)).trans ?_
  have hrtE : Real.sqrt E_term ≤ Real.sqrt E_bound * QuadraticConc.frobeniusNorm M :=
    (Real.sqrt_le_sqrt hE_le).trans_eq (by
      rw [Real.sqrt_mul hE0, Real.sqrt_sq (QuadraticConc.frobeniusNorm_nonneg M)])
  have hrtD := Real.sqrt_le_sqrt hD_fin
  have hrtQ : Real.sqrt ((∫ ω, |Q ω| ^ p ∂μ₂) ^ (1 / (p : ℝ))) ≤
      2 * Real.sqrt (C_ind * (Real.sqrt (p : ℝ) * (‖M‖ * QuadraticConc.frobeniusNorm M) +
        2 * (p : ℝ) ^ (2 / α) * ‖M‖ ^ 2)) :=
    (Real.sqrt_le_sqrt hQ_fin).trans_eq (by
      rw [Real.sqrt_mul zero_le_four, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])
  exact add_le_add (add_le_add hrtE hrtD) hrtQ

private noncomputable def cInterpA0 (α : ℝ) : ℝ :=
  cLinInterp α * (Real.sqrt (sqMomentFactor α) + 4 * Real.sqrt (cDiagInterp α) + cExpY α +
    2 * Real.exp (1 / 2) +
    Real.sqrt (cTailZ α) * cExpDecay (1 / α - 1 / 2) (1 - α / 2) (1 / 4))

private lemma cInterpA0_pos {α : ℝ} (hα0 : 0 < α) (hα1 : 1 < α) : 0 < cInterpA0 α := by
  have := cLinInterp_pos (α := α); have := sqMomentFactor_pos hα0
  have := cDiagInterp_pos hα0; have := cExpY_pos hα1
  have := cTailZ_pos hα0
  have := cExpDecay_pos (r := 1 / α - 1 / 2) (β := 1 - α / 2) (by norm_num : (0 : ℝ) < 1 / 4)
  dsimp [cInterpA0]; positivity

private noncomputable def cInterpB0 (α : ℝ) : ℝ := 8 * cLinInterp α

private lemma cInterpB0_pos {α : ℝ} : 0 < cInterpB0 α := by
  have := cLinInterp_pos (α := α); dsimp [cInterpB0]; positivity

/-- Explicit constant in the symmetric decoupled $2^k$-moment bound for `1 < α < 2`. -/
noncomputable def cInterpSymm (α : ℝ) : ℝ :=
  max (sqMomentFactor α / Real.sqrt 2) (max (4 * cInterpB0 α ^ 2) (2 * cInterpA0 α))

lemma cInterpSymm_pos {α : ℝ} (hα0 : 0 < α) : 0 < cInterpSymm α := by
  have := sqMomentFactor_pos hα0
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

private lemma base_moment_bound_interp {α : ℝ} (hα0 : 0 < α) {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {n : ℕ}
    {U : Fin n → Ω₁ → ℝ} {V : Fin n → Ω₂ → ℝ}
    (hind₁ : iIndepFun U μ₁) (hind₂ : iIndepFun V μ₂)
    (hUm : ∀ i, AEStronglyMeasurable (U i) μ₁) (hVm : ∀ j, AEStronglyMeasurable (V j) μ₂)
    (hsym₁ : ∀ i, IdentDistrib (-U i) (U i) μ₁ μ₁)
    (hsym₂ : ∀ j, IdentDistrib (-V j) (V j) μ₂ μ₂)
    (hmem₁ : ∀ i, MemOrliczPsi α (U i) μ₁) (hmem₂ : ∀ j, MemOrliczPsi α (V j) μ₂)
    (hn₁ : ∀ i, psiOrliczNorm α (U i) μ₁ ≤ 1) (hn₂ : ∀ j, psiOrliczNorm α (V j) μ₂ ≤ 1)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    (∫ p' : Ω₁ × Ω₂,
        |∑ i : Fin n, ∑ j : Fin n, M i j * U i p'.1 * V j p'.2| ^ (2 ^ 1) ∂(μ₁.prod μ₂)) ^
        (1 / ((2 ^ 1 : ℕ) : ℝ)) ≤
      cInterpSymm α * (Real.sqrt ((2 ^ 1 : ℕ) : ℝ) * QuadraticConc.frobeniusNorm M +
        ((2 ^ 1 : ℕ) : ℝ) ^ (2 / α) * ‖M‖) := by
  have : IsProbabilityMeasure μ₁ := hind₁.isProbabilityMeasure
  have : IsProbabilityMeasure μ₂ := hind₂.isProbabilityMeasure
  have hm₁ (i : Fin n) : ∫ ω₁, U i ω₁ ∂μ₁ = 0 := integral_eq_zero_of_symm (hsym₁ i)
  have hm₂ (j : Fin n) : ∫ ω₂, V j ω₂ ∂μ₂ = 0 := integral_eq_zero_of_symm (hsym₂ j)
  have hsq_eq (p' : Ω₁ × Ω₂) : |∑ i : Fin n, ∑ j : Fin n, M i j * U i p'.1 * V j p'.2| ^ 2 =
      (∑ i : Fin n, (∑ j : Fin n, M i j * V j p'.2) * U i p'.1) ^ 2 := by
    rw [sq_abs]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hprod_int' : Integrable (fun p' : Ω₁ × Ω₂ ↦
      (∑ i : Fin n, (∑ j : Fin n, M i j * V j p'.2) * U i p'.1) ^ 2) (μ₁.prod μ₂) :=
    (integrable_decoupled_abs_pow one_le_two M hUm hVm
      (fun i ↦ integrable_abs_pow_of_memOrliczPsi hα0 (hUm i) (hmem₁ i) 2)
      (fun j ↦ integrable_abs_pow_of_memOrliczPsi hα0 (hVm j) (hmem₂ j) 2)).congr
      (.of_forall hsq_eq)
  have hinner_int (i : Fin n) : Integrable (fun ω₂ ↦ (∑ j : Fin n, M i j * V j ω₂) ^ 2) μ₂ :=
    (integral_sum_mul_sq_of_iIndepFun hind₂ hVm hm₂ (fun j ↦ (hmem₂ j).integrable hα0 (hVm j))
      (fun j ↦ integrable_sq_of_memOrliczPsi hα0 (hVm j) (hmem₂ j)) (M i)).1
  have hint_tot : ∫ p' : Ω₁ × Ω₂,
      |∑ i : Fin n, ∑ j : Fin n, M i j * U i p'.1 * V j p'.2| ^ (2 ^ 1) ∂(μ₁.prod μ₂) ≤
      (sqMomentFactor α * QuadraticConc.frobeniusNorm M) ^ 2 := by
    rw [pow_one]; simp_rw [hsq_eq]; rw [integral_prod_symm _ hprod_int']
    calc ∫ ω₂, ∫ ω₁, (∑ i : Fin n, (∑ j : Fin n, M i j * V j ω₂) * U i ω₁) ^ 2 ∂μ₁ ∂μ₂
        ≤ ∫ ω₂, sqMomentFactor α * ∑ i : Fin n, (∑ j : Fin n, M i j * V j ω₂) ^ 2 ∂μ₂ :=
          integral_mono hprod_int'.integral_prod_right
            ((integrable_finsetSum Finset.univ fun i _ ↦ hinner_int i).const_mul _)
            (fun ω₂ ↦ integral_sum_mul_sq_le_sqMomentFactor hα0 hind₁ hUm hm₁ hmem₁ hn₁ _)
      _ = sqMomentFactor α * ∑ i : Fin n, ∫ ω₂, (∑ j : Fin n, M i j * V j ω₂) ^ 2 ∂μ₂ := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hinner_int i]
      _ ≤ sqMomentFactor α * ∑ i : Fin n, sqMomentFactor α * ∑ j : Fin n, M i j ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            integral_sum_mul_sq_le_sqMomentFactor hα0 hind₂ hVm hm₂ hmem₂ hn₂ (M i))
            (sqMomentFactor_pos hα0).le
      _ = (sqMomentFactor α * QuadraticConc.frobeniusNorm M) ^ 2 := by
          rw [← Finset.mul_sum, mul_pow, QuadraticConc.frobeniusNorm_sq,
            QuadraticConc.frobeniusNormSq_def]; ring
  have hrpow : (∫ p' : Ω₁ × Ω₂,
      |∑ i : Fin n, ∑ j : Fin n, M i j * U i p'.1 * V j p'.2| ^ (2 ^ 1) ∂(μ₁.prod μ₂)) ^
      (1 / ((2 ^ 1 : ℕ) : ℝ)) ≤ sqMomentFactor α * QuadraticConc.frobeniusNorm M := by
    rw [show (1 / ((2 ^ 1 : ℕ) : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt hint_tot).trans_eq (Real.sqrt_sq
      (mul_nonneg (sqMomentFactor_pos hα0).le (QuadraticConc.frobeniusNorm_nonneg M)))
  have hsq2 : sqMomentFactor α ≤ cInterpSymm α * Real.sqrt ((2 ^ 1 : ℕ) : ℝ) := by
    rw [show ((2 ^ 1 : ℕ) : ℝ) = 2 by norm_num]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _ : sqMomentFactor α / Real.sqrt 2 ≤
      cInterpSymm α) (Real.sqrt_nonneg 2)).trans_eq'
      (div_mul_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne')
  refine hrpow.trans ((mul_le_mul_of_nonneg_right hsq2
    (QuadraticConc.frobeniusNorm_nonneg M)).trans ?_)
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (cInterpSymm_pos hα0).le

private lemma integrable_l2_mulVec_pow {Ω₂ : Type*} [MeasurableSpace Ω₂] {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₂] {α : ℝ} (hα0 : 0 < α) {n p : ℕ} (hp : 1 ≤ p)
    {V : Fin n → Ω₂ → ℝ} (hVm : ∀ j, AEStronglyMeasurable (V j) μ₂)
    (hmem : ∀ j, MemOrliczPsi α (V j) μ₂) (M : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun ω₂ ↦ (Real.sqrt (∑ i : Fin n, (M *ᵥ (fun j ↦ V j ω₂)) i ^ 2)) ^ (2 * p))
      μ₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [zero_pow (by omega : 2 * p ≠ 0)]
  · have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    let v : Fin n → Ω₂ → ℝ := fun i ω₂ ↦ (M *ᵥ (fun j ↦ V j ω₂)) i
    have hvm (i : Fin n) : AEStronglyMeasurable (v i) μ₂ :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hVm j).const_mul (M i j)
    have hv_int (i : Fin n) : Integrable (fun ω₂ ↦ |v i ω₂| ^ (2 * p)) μ₂ :=
      integrable_abs_pow_of_memLp (by omega) (by
        rw [show v i = ∑ j : Fin n, fun ω₂ ↦ M i j * V j ω₂ by
          ext ω₂; simp [v, Matrix.mulVec, dotProduct]]
        exact memLp_sum_finset Finset.univ fun j _ ↦
          (memLp_nat_of_memOrliczPsi hα0 (hVm j) (hmem j) (2 * p)).const_mul (M i j))
    have haes : AEStronglyMeasurable
        (fun ω₂ ↦ (Real.sqrt (∑ i : Fin n, v i ω₂ ^ 2)) ^ (2 * p)) μ₂ :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hvm i).pow 2)).pow (2 * p)
    refine Integrable.mono' ((integrable_finsetSum Finset.univ fun i _ ↦ hv_int i).const_mul
      ((n : ℝ) ^ (p - 1))) haes (.of_forall fun ω₂ ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _), pow_mul,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hs := sum_pow_le_card_pow_mul_sum_pow (Finset.univ : Finset (Fin n))
      Finset.univ_nonempty (fun i ↦ v i ω₂ ^ 2) (fun _ _ ↦ sq_nonneg _) hp
    simp only [Finset.card_univ, Fintype.card_fin] at hs
    exact hs.trans_eq (congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [pow_mul, sq_abs]))

private lemma offDiag_moments_step_interp {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {n : ℕ}
    {U : Fin n → Ω₁ → ℝ} {V : Fin n → Ω₂ → ℝ}
    (hind₁ : iIndepFun U μ₁) (hind₂ : iIndepFun V μ₂)
    (hUm : ∀ i, AEStronglyMeasurable (U i) μ₁) (hVm : ∀ j, AEStronglyMeasurable (V j) μ₂)
    (hsym₁ : ∀ i, IdentDistrib (-U i) (U i) μ₁ μ₁)
    (hsym₂ : ∀ j, IdentDistrib (-V j) (V j) μ₂ μ₂)
    (hmem₁ : ∀ i, MemOrliczPsi α (U i) μ₁) (hmem₂ : ∀ j, MemOrliczPsi α (V j) μ₂)
    (hn₁ : ∀ i, psiOrliczNorm α (U i) μ₁ ≤ 1) (hn₂ : ∀ j, psiOrliczNorm α (V j) μ₂ ≤ 1)
    (M : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (_hk : 1 ≤ k)
    (ih : ∀ {W : Fin n → Ω₂ → ℝ}, iIndepFun W μ₂ → (∀ j, AEStronglyMeasurable (W j) μ₂) →
      (∀ j, IdentDistrib (-W j) (W j) μ₂ μ₂) → (∀ j, MemOrliczPsi α (W j) μ₂) →
      (∀ j, psiOrliczNorm α (W j) μ₂ ≤ 1) →
      ∀ B : Matrix (Fin n) (Fin n) ℝ,
        (∫ q' : Ω₂ × Ω₂, |∑ i : Fin n, ∑ j : Fin n, B i j * W i q'.1 * W j q'.2| ^ (2 ^ k)
            ∂(μ₂.prod μ₂)) ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤
          cInterpSymm α * (Real.sqrt ((2 ^ k : ℕ) : ℝ) * QuadraticConc.frobeniusNorm B +
            ((2 ^ k : ℕ) : ℝ) ^ (2 / α) * ‖B‖)) :
    (∫ p' : Ω₁ × Ω₂, |∑ i : Fin n, ∑ j : Fin n,
        M i j * U i p'.1 * V j p'.2| ^ (2 ^ (k + 1)) ∂(μ₁.prod μ₂)) ^
        (1 / ((2 ^ (k + 1) : ℕ) : ℝ)) ≤
      cInterpSymm α * (Real.sqrt ((2 ^ (k + 1) : ℕ) : ℝ) * QuadraticConc.frobeniusNorm M +
        ((2 ^ (k + 1) : ℕ) : ℝ) ^ (2 / α) * ‖M‖) := by
  have : IsProbabilityMeasure μ₁ := hind₁.isProbabilityMeasure
  have : IsProbabilityMeasure μ₂ := hind₂.isProbabilityMeasure
  have hα0 : 0 < α := zero_lt_one.trans hα1
  set p : ℕ := 2 ^ k; set q : ℕ := 2 ^ (k + 1)
  have hp1 : 1 ≤ p := Nat.one_le_pow k 2 zero_lt_two
  have hq_eq : q = 2 * p := by dsimp [p, q]; rw [pow_succ']
  have hq1 : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hp_le_q : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : p ≤ q)
  set F : ℝ := QuadraticConc.frobeniusNorm M; set No : ℝ := ‖M‖
  set S : ℝ := Real.sqrt (q : ℝ) * F + (q : ℝ) ^ (2 / α) * No
  have hF0 : 0 ≤ F := QuadraticConc.frobeniusNorm_nonneg M
  have hNo0 : 0 ≤ No := norm_nonneg M
  have hS0 : 0 ≤ S := by positivity
  set C : ℝ := cInterpSymm α; have hC0 : 0 < C := cInterpSymm_pos hα0
  have hcL : 0 < cLinInterp α := cLinInterp_pos
  have hprod_int : Integrable (fun p' : Ω₁ × Ω₂ ↦
      |∑ i : Fin n, ∑ j : Fin n, M i j * U i p'.1 * V j p'.2| ^ q) (μ₁.prod μ₂) :=
    integrable_decoupled_abs_pow hq1 M hUm hVm
      (fun i ↦ integrable_abs_pow_of_memOrliczPsi hα0 (hUm i) (hmem₁ i) q)
      (fun j ↦ integrable_abs_pow_of_memOrliczPsi hα0 (hVm j) (hmem₂ j) q)
  set M₀ : ℝ := (q : ℝ) ^ (1 / α - 1 / 2)
  have hM₀_pos : 0 < M₀ := Real.rpow_pos_of_pos hq_pos _
  let Y : Fin n → Ω₂ → ℝ := fun j ω₂ ↦ truncY M₀ (V j ω₂)
  let Z : Fin n → Ω₂ → ℝ := fun j ω₂ ↦ truncZ M₀ (V j ω₂)
  obtain ⟨hindY, hYm, hsymY, hmemY, hnY⟩ := trunc_properties hind₂ hVm hsym₂ hα0 hmem₂ hn₂
    (measurable_truncY M₀) (truncY_odd M₀) (abs_truncY_le_abs M₀)
  obtain ⟨hindZ, hZm, hsymZ, hmemZ, hnZ⟩ := trunc_properties hind₂ hVm hsym₂ hα0 hmem₂ hn₂
    (measurable_truncZ M₀) (truncZ_odd M₀) (abs_truncZ_le_abs M₀)
  have hr2 : 2 < alphaConj α := two_lt_alphaConj hα1 hα2
  have hcs1 : 1 ≤ alphaConj α := by linarith
  let v (W : Fin n → Ω₂ → ℝ) (ω₂ : Ω₂) : Fin n → ℝ := M *ᵥ (fun j ↦ W j ω₂)
  let L2 (W : Fin n → Ω₂ → ℝ) (ω₂ : Ω₂) : ℝ := Real.sqrt (∑ i : Fin n, (v W ω₂) i ^ 2)
  let Lr (W : Fin n → Ω₂ → ℝ) (ω₂ : Ω₂) : ℝ := lpVecNorm (alphaConj α) (v W ω₂)
  have hL2_aes (W : Fin n → Ω₂ → ℝ) (hWm : ∀ j, AEStronglyMeasurable (W j) μ₂) :
      AEStronglyMeasurable (L2 W) μ₂ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          (hWm j).const_mul (M i j)).pow 2)
  have hLr_aes (W : Fin n → Ω₂ → ℝ) (hWm : ∀ j, AEStronglyMeasurable (W j) μ₂) :
      AEStronglyMeasurable (Lr W) μ₂ :=
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (hWm j).const_mul (M i j)).norm.aemeasurable.pow_const
          (alphaConj α)).aestronglyMeasurable).aemeasurable.pow_const
        (1 / alphaConj α) |>.aestronglyMeasurable
  have hL2_int (W : Fin n → Ω₂ → ℝ) (hWm : ∀ j, AEStronglyMeasurable (W j) μ₂)
      (hWmem : ∀ j, MemOrliczPsi α (W j) μ₂) : Integrable (fun ω₂ ↦ |L2 W ω₂| ^ q) μ₂ := by
    have hi := integrable_l2_mulVec_pow hα0 hp1 hWm hWmem M
    rw [hq_eq]
    exact hi.congr (.of_forall fun ω₂ ↦ by
      dsimp only [L2]; rw [abs_of_nonneg (Real.sqrt_nonneg _)])
  have hLr_int (W : Fin n → Ω₂ → ℝ) (hWm : ∀ j, AEStronglyMeasurable (W j) μ₂)
      (hWmem : ∀ j, MemOrliczPsi α (W j) μ₂) : Integrable (fun ω₂ ↦ |Lr W ω₂| ^ q) μ₂ := by
    refine (hL2_int W hWm hWmem).mono' ((hLr_aes W hWm).norm.pow q) (.of_forall fun ω₂ ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) q),
      abs_of_nonneg (lpVecNorm_nonneg _ _), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact pow_le_pow_left₀ (lpVecNorm_nonneg _ _) (lpVecNorm_le_l2 hr2.le _) q
  have hL2_V_int := hL2_int V hVm hmem₂
  have hLr_V_int := hLr_int V hVm hmem₂
  have hL2_Z_int := hL2_int Z hZm hmemZ
  have hLr_Y_int := hLr_int Y hYm hmemY
  have hLr_Z_int := hLr_int Z hZm hmemZ
  let A_fn (ω₂ : Ω₂) : ℝ := cLinInterp α * (Real.sqrt (q : ℝ) * L2 V ω₂)
  let B_fn (ω₂ : Ω₂) : ℝ := cLinInterp α * ((q : ℝ) ^ (1 / α) * Lr V ω₂)
  have hA_aes : AEStronglyMeasurable A_fn μ₂ := ((hL2_aes V hVm).const_mul _).const_mul _
  have hB_aes : AEStronglyMeasurable B_fn μ₂ := ((hLr_aes V hVm).const_mul _).const_mul _
  have hA_int : Integrable (fun ω₂ ↦ |A_fn ω₂| ^ q) μ₂ := by
    simpa only [A_fn, abs_mul, mul_pow] using
      (hL2_V_int.const_mul _).const_mul _
  have hB_int : Integrable (fun ω₂ ↦ |B_fn ω₂| ^ q) μ₂ := by
    simpa only [B_fn, abs_mul, mul_pow] using
      (hLr_V_int.const_mul _).const_mul _
  have hAB_int : Integrable (fun ω₂ ↦ |A_fn ω₂ + B_fn ω₂| ^ q) μ₂ :=
    integrable_abs_pow_of_memLp (by omega)
      ((memLp_of_integrable_abs_pow (by omega) hA_aes hA_int).add
        (memLp_of_integrable_abs_pow (by omega) hB_aes hB_int))
  have hpt_cond (ω₂ : Ω₂) :
      ∫ ω₁, |∑ i : Fin n, ∑ j : Fin n, M i j * U i ω₁ * V j ω₂| ^ q ∂μ₁ ≤
        |A_fn ω₂ + B_fn ω₂| ^ q := by
    have hsum_eq : (fun ω₁ ↦ |∑ i : Fin n, ∑ j : Fin n, M i j * U i ω₁ * V j ω₂| ^ q) =
        fun ω₁ ↦ |∑ i : Fin n, (v V ω₂) i * U i ω₁| ^ q := by
      ext ω₁; congr 2; exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [v, Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq]
    have hlin := linear_lp_moment_bound_interp hind₁ hUm hsym₁ hα1 hmem₁ hn₁ (v V ω₂) hq1
    have hAB_nn : 0 ≤ A_fn ω₂ + B_fn ω₂ :=
      add_nonneg (mul_nonneg hcL.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        (mul_nonneg hcL.le (mul_nonneg (by positivity) (lpVecNorm_nonneg _ _)))
    rw [abs_of_nonneg hAB_nn]
    exact le_pow_of_rpow_one_div_le (integral_nonneg fun _ ↦ by positivity) hq1
      (hlin.trans_eq (by dsimp [A_fn, B_fn, L2, Lr]; ring))
  have hprod_le : (∫ p' : Ω₁ × Ω₂,
      |∑ i : Fin n, ∑ j : Fin n, M i j * U i p'.1 * V j p'.2| ^ q ∂(μ₁.prod μ₂)) ^
      (1 / (q : ℝ)) ≤
      cLinInterp α * (Real.sqrt (q : ℝ) * (∫ ω₂, |L2 V ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) +
        (q : ℝ) ^ (1 / α) * (∫ ω₂, |Lr V ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ))) := by
    have h1 : (∫ p' : Ω₁ × Ω₂,
        |∑ i : Fin n, ∑ j : Fin n, M i j * U i p'.1 * V j p'.2| ^ q ∂(μ₁.prod μ₂)) ^
        (1 / (q : ℝ)) ≤
        (∫ ω₂, |A_fn ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) +
          (∫ ω₂, |B_fn ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) :=
      (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
        (by rw [integral_prod_symm _ hprod_int]
            exact integral_mono hprod_int.integral_prod_right hAB_int hpt_cond)
        (by positivity)).trans (rpow_integral_abs_add_pow_le hq1 hA_aes hB_aes hA_int)
    have hA_pull : (∫ ω₂, |A_fn ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) =
        cLinInterp α * Real.sqrt (q : ℝ) * (∫ ω₂, |L2 V ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) := by
      have h_eq : (fun ω₂ ↦ |A_fn ω₂| ^ q) = fun ω₂ ↦
          (cLinInterp α * Real.sqrt (q : ℝ)) ^ q * |L2 V ω₂| ^ q := by
        ext ω₂; dsimp only [A_fn]
        rw [← mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg hcL.le (Real.sqrt_nonneg _)), mul_pow]
      rw [h_eq, integral_const_mul]
      exact mul_pow_rpow_one_div (by positivity) (integral_nonneg fun _ ↦ by positivity) hq1
    have hB_pull : (∫ ω₂, |B_fn ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) =
        cLinInterp α * (q : ℝ) ^ (1 / α) * (∫ ω₂, |Lr V ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) := by
      have h_eq : (fun ω₂ ↦ |B_fn ω₂| ^ q) = fun ω₂ ↦
          (cLinInterp α * (q : ℝ) ^ (1 / α)) ^ q * |Lr V ω₂| ^ q := by
        ext ω₂; dsimp only [B_fn]
        rw [← mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg hcL.le (by positivity)), mul_pow]
      rw [h_eq, integral_const_mul]
      exact mul_pow_rpow_one_div (by positivity) (integral_nonneg fun _ ↦ by positivity) hq1
    rw [hA_pull, hB_pull] at h1
    exact h1.trans_eq (by ring)
  -- Helper inequalities combining `√q`, `q^(1/α)`, `‖M‖`, `‖M‖_F` into `S`
  have hcross_L2 : Real.sqrt (q : ℝ) * Real.sqrt (Real.sqrt (q : ℝ) * No * F) ≤ S / 2 := by
    have hsq : Real.sqrt (Real.sqrt (q : ℝ) * No * F) ≤ (F + Real.sqrt (q : ℝ) * No) / 2 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (F + Real.sqrt (q : ℝ) * No) / 2)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (F - Real.sqrt (q : ℝ) * No)])
    have hq_exp : (1 : ℝ) ≤ 2 / α := (le_div_iff₀ hα0).mpr (by linarith)
    have hq_le : (q : ℝ) ≤ (q : ℝ) ^ (2 / α) :=
      (Real.rpow_one (q : ℝ)).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hq_ge1 hq_exp)
    calc Real.sqrt (q : ℝ) * Real.sqrt (Real.sqrt (q : ℝ) * No * F)
        ≤ Real.sqrt (q : ℝ) * ((F + Real.sqrt (q : ℝ) * No) / 2) :=
          mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = (Real.sqrt (q : ℝ) * F + (Real.sqrt (q : ℝ) ^ 2) * No) / 2 := by ring
      _ = (Real.sqrt (q : ℝ) * F + (q : ℝ) * No) / 2 := by rw [Real.sq_sqrt hq_pos.le]
      _ ≤ S / 2 := by dsimp [S]; gcongr
  have hq_half_inv : Real.sqrt (q : ℝ) * (q : ℝ) ^ (1 / α) * No ≤ S := by
    have hexp : 1 / 2 + 1 / α ≤ 2 / α := by
      have : 1 / 2 ≤ 1 / α := (div_le_div_iff₀ zero_lt_two hα0).mpr (by linarith)
      linarith [show 2 / α = 1 / α + 1 / α by ring]
    have hq_prod : Real.sqrt (q : ℝ) * (q : ℝ) ^ (1 / α) ≤ (q : ℝ) ^ (2 / α) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq_pos]
      exact Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp
    exact (mul_le_mul_of_nonneg_right hq_prod hNo0).trans (le_add_of_nonneg_left (by positivity))
  have hcross_Lr : (q : ℝ) ^ (1 / α) * Real.sqrt (Real.sqrt (q : ℝ) * No * F) ≤ S / 2 := by
    have hprod : ((q : ℝ) ^ (1 / α) * Real.sqrt (Real.sqrt (q : ℝ) * No * F)) ^ 2 =
        (Real.sqrt (q : ℝ) * F) * ((q : ℝ) ^ (2 / α) * No) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((q : ℝ) ^ (1 / α)) 2,
        ← Real.rpow_mul hq_pos.le, show (1 / α) * (2 : ℕ) = 2 / α by norm_num; ring]
      ring
    have hgm : ((q : ℝ) ^ (1 / α) * Real.sqrt (Real.sqrt (q : ℝ) * No * F)) ^ 2 ≤ (S / 2) ^ 2 := by
      rw [hprod]; dsimp [S]
      linarith [sq_nonneg (Real.sqrt (q : ℝ) * F - (q : ℝ) ^ (2 / α) * No)]
    exact le_of_sq_le_sq hgm (by positivity)
  have hG_step (E_bd : ℝ) (hE0 : 0 ≤ E_bd) (W : Fin n → Ω₂ → ℝ) (hindW : iIndepFun W μ₂)
      (hWm : ∀ j, AEStronglyMeasurable (W j) μ₂) (hWmem : ∀ j, MemOrliczPsi α (W j) μ₂)
      (hWnorm : ∀ j, psiOrliczNorm α (W j) μ₂ ≤ 1)
      (hEW : ∀ j, ∫ ω₂, W j ω₂ ^ 2 ∂μ₂ ≤ E_bd)
      (hIH : ∀ B : Matrix (Fin n) (Fin n) ℝ,
        (∫ q' : Ω₂ × Ω₂, |∑ i : Fin n, ∑ j : Fin n, B i j * W i q'.1 * W j q'.2| ^ p
            ∂(μ₂.prod μ₂)) ^ (1 / (p : ℝ)) ≤
          C * (Real.sqrt (p : ℝ) * QuadraticConc.frobeniusNorm B +
            (p : ℝ) ^ (2 / α) * ‖B‖)) :
      (∫ ω₂, |L2 W ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) ≤
        Real.sqrt E_bd * F +
          Real.sqrt (cDiagInterp α * (Real.sqrt (q : ℝ) * No * F + (q : ℝ) ^ (2 / α) * No ^ 2)) +
          2 * Real.sqrt (C * (Real.sqrt (q : ℝ) * No * F + 2 * (q : ℝ) ^ (2 / α) * No ^ 2)) := by
    have hg := sqrt_centered_G_bound hindW hWm hα0 hα2 hWmem hWnorm M hE0 hC0.le hEW hIH
    simp only at hg
    have hL2_eq : (∫ ω₂, |L2 W ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) =
        (∫ ω₂, (Real.sqrt (∑ i : Fin n, (M *ᵥ (fun j ↦ W j ω₂)) i ^ 2)) ^ (2 * p) ∂μ₂) ^
          (1 / ((2 * p : ℕ) : ℝ)) := by
      rw [hq_eq]; congr 1; exact integral_congr_ae (.of_forall fun ω₂ ↦ by
        dsimp only [L2]; rw [abs_of_nonneg (Real.sqrt_nonneg _)])
    have hq_real : 2 * (p : ℝ) = (q : ℝ) := by rw [hq_eq]; push_cast; ring
    rw [hL2_eq]
    refine hg.trans ?_
    rw [hq_real]; simp only [F, No, ← mul_assoc]
    have hp_rpow : (p : ℝ) ^ (2 / α) ≤ (q : ℝ) ^ (2 / α) :=
      Real.rpow_le_rpow (Nat.cast_nonneg p) hp_le_q (by positivity)
    have hp_sqrt : Real.sqrt (p : ℝ) ≤ Real.sqrt (q : ℝ) := Real.sqrt_le_sqrt hp_le_q
    gcongr
  -- Term 1: `√q * ‖L2 V‖_q`
  have hT1 : Real.sqrt (q : ℝ) * (∫ ω₂, |L2 V ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) ≤
      (Real.sqrt (sqMomentFactor α) + 2 * Real.sqrt (cDiagInterp α) + 4 * Real.sqrt C) * S := by
    have hEW_V (j : Fin n) : ∫ ω₂, V j ω₂ ^ 2 ∂μ₂ ≤ sqMomentFactor α := by
      simpa using integral_sq_le_sqMomentFactor hα0 (hVm j) (hmem₂ j) (hn₂ j)
    have hgV := hG_step (sqMomentFactor α) (sqMomentFactor_pos hα0).le V hind₂ hVm hmem₂ hn₂
      hEW_V (ih hind₂ hVm hsym₂ hmem₂ hn₂)
    have hrt1 : Real.sqrt (q : ℝ) * (Real.sqrt (sqMomentFactor α) * F) ≤
        Real.sqrt (sqMomentFactor α) * S := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _)
    obtain ⟨hrtD, hrtO⟩ := scale_diag_off_bound (Real.sqrt_nonneg _) hq_pos hF0 hNo0 hC0.le
      (cDiagInterp_pos hα0).le hcross_L2 (by rw [← mul_assoc]; exact hq_half_inv)
    calc Real.sqrt (q : ℝ) * (∫ ω₂, |L2 V ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ))
        ≤ Real.sqrt (q : ℝ) * (Real.sqrt (sqMomentFactor α) * F +
            Real.sqrt (cDiagInterp α * (Real.sqrt (q : ℝ) * No * F + (q : ℝ) ^ (2 / α) * No ^ 2)) +
            2 * Real.sqrt (C * (Real.sqrt (q : ℝ) * No * F + 2 * (q : ℝ) ^ (2 / α) * No ^ 2))) :=
          mul_le_mul_of_nonneg_left hgV (Real.sqrt_nonneg _)
      _ = Real.sqrt (q : ℝ) * (Real.sqrt (sqMomentFactor α) * F) +
          Real.sqrt (q : ℝ) *
            Real.sqrt (cDiagInterp α * (Real.sqrt (q : ℝ) * No * F + (q : ℝ) ^ (2 / α) * No ^ 2)) +
          Real.sqrt (q : ℝ) *
            (2 * Real.sqrt (C * (Real.sqrt (q : ℝ) * No * F +
              2 * (q : ℝ) ^ (2 / α) * No ^ 2))) := by
          ring
      _ ≤ (Real.sqrt (sqMomentFactor α) + 2 * Real.sqrt (cDiagInterp α) + 4 * Real.sqrt C) * S := by
          linarith
  -- Term 2: `q^(1/α) * ‖Lr V‖_q` via `V = Y + Z`
  let EY : ℝ := ∫ ω', Lr Y ω' ∂μ₂
  let DY (ω₂ : Ω₂) : ℝ := max (Lr Y ω₂ - EY) 0
  have hEY0 : 0 ≤ EY := integral_nonneg fun _ ↦ lpVecNorm_nonneg _ _
  have hDY0 (ω₂ : Ω₂) : 0 ≤ DY ω₂ := le_max_right _ _
  have hDY_aes : AEStronglyMeasurable DY μ₂ :=
    continuous_max.comp_aestronglyMeasurable
      (((hLr_aes Y hYm).sub aestronglyMeasurable_const).prodMk aestronglyMeasurable_const)
  have hDY_int : Integrable (fun ω₂ ↦ |DY ω₂| ^ q) μ₂ := by
    refine hLr_Y_int.mono' (hDY_aes.norm.pow q) (.of_forall fun ω₂ ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) q),
      abs_of_nonneg (hDY0 ω₂), abs_of_nonneg (lpVecNorm_nonneg _ _)]
    refine pow_le_pow_left₀ (hDY0 ω₂) (max_le ?_ (lpVecNorm_nonneg _ _)) q
    linarith [hEY0]
  have hLr_split (ω₂ : Ω₂) : |Lr V ω₂| ≤ EY + DY ω₂ + L2 Z ω₂ := by
    rw [abs_of_nonneg (lpVecNorm_nonneg _ _)]
    have hv_eq : v V ω₂ = v Y ω₂ + v Z ω₂ := by
      ext i; simp only [v, Pi.add_apply, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        dsimp [Y, Z]; rw [← mul_add, truncY_add_truncZ]
    have htri := (congrArg (lpVecNorm (alphaConj α)) hv_eq).trans_le
      (lpVecNorm_add_le hcs1 (v Y ω₂) (v Z ω₂))
    have hDY_ge : Lr Y ω₂ ≤ EY + DY ω₂ := by linarith [le_max_left (Lr Y ω₂ - EY) 0]
    have hZ_l2 : Lr Z ω₂ ≤ L2 Z ω₂ := lpVecNorm_le_l2 hr2.le _
    exact htri.trans (add_le_add hDY_ge hZ_l2)
  have hLr_split_lp : (∫ ω₂, |Lr V ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) ≤
      EY + (∫ ω₂, |DY ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) +
        (∫ ω₂, |L2 Z ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) := by
    have hEY_mem : MemLp (fun _ : Ω₂ ↦ EY) (ENNReal.ofReal (q : ℝ)) μ₂ := memLp_const EY
    have hDY_mem : MemLp DY (ENNReal.ofReal (q : ℝ)) μ₂ := by
      rw [ENNReal.ofReal_natCast]; exact memLp_of_integrable_abs_pow (by omega) hDY_aes hDY_int
    have hLZ_mem : MemLp (L2 Z) (ENNReal.ofReal (q : ℝ)) μ₂ := by
      rw [ENNReal.ofReal_natCast]
      exact memLp_of_integrable_abs_pow (by omega) (hL2_aes Z hZm) hL2_Z_int
    have hRHS_mem : MemLp (fun ω₂ ↦ EY + DY ω₂ + L2 Z ω₂) (ENNReal.ofReal (q : ℝ)) μ₂ :=
      (hEY_mem.add hDY_mem).add hLZ_mem
    have hRHS_int : Integrable (fun ω₂ ↦ (EY + DY ω₂ + L2 Z ω₂) ^ (q : ℝ)) μ₂ := by
      refine (integrable_rpow_of_memLp hq_pos hRHS_mem).congr (.of_forall fun ω₂ ↦ ?_)
      dsimp only
      rw [abs_of_nonneg (add_nonneg (add_nonneg hEY0 (hDY0 ω₂)) (Real.sqrt_nonneg _))]
    have hLr_V_int' : Integrable (fun ω₂ ↦ |Lr V ω₂| ^ (q : ℝ)) μ₂ := by
      simpa only [Real.rpow_natCast] using hLr_V_int
    have hmono := Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
      (integral_mono hLr_V_int' hRHS_int (fun ω₂ ↦
        Real.rpow_le_rpow (abs_nonneg _) (hLr_split ω₂) hq_pos.le))
      (one_div_pos.mpr hq_pos).le
    have hr3 := rpow_integral_add3_le (by exact_mod_cast hq1 : (1 : ℝ) ≤ (q : ℝ))
      (fun _ ↦ hEY0) hDY0 (fun ω₂ ↦ Real.sqrt_nonneg _) hEY_mem hDY_mem hLZ_mem
    have hEY_eq : (∫ _ : Ω₂, EY ^ (q : ℝ) ∂μ₂) ^ (1 / (q : ℝ)) = EY := by
      rw [integral_const, probReal_univ, one_smul, ← Real.rpow_mul hEY0,
        mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    rw [hEY_eq] at hr3
    simp_rw [Real.rpow_natCast] at hmono hr3
    have hDY_eq : ∫ ω₂, DY ω₂ ^ q ∂μ₂ = ∫ ω₂, |DY ω₂| ^ q ∂μ₂ :=
      integral_congr_ae (.of_forall fun ω₂ ↦ by dsimp only; rw [abs_of_nonneg (hDY0 ω₂)])
    have hLZ_eq : ∫ ω₂, L2 Z ω₂ ^ q ∂μ₂ = ∫ ω₂, |L2 Z ω₂| ^ q ∂μ₂ :=
      integral_congr_ae (.of_forall fun ω₂ ↦ by
        dsimp only; rw [abs_of_nonneg (Real.sqrt_nonneg _)])
    rw [hDY_eq, hLZ_eq] at hr3
    exact hmono.trans hr3
  have hT2_EY : (q : ℝ) ^ (1 / α) * EY ≤ cExpY α * S := by
    have hexpY := expected_lpVecNorm_truncY_le hindY hYm hsymY hα1 hα2 hmemY hnY M
    have hw1_pos : 0 < 2 - 2 / α := by
      have : 2 / α < 2 := (div_lt_iff₀ hα0).mpr (by linarith)
      linarith
    have hw2_pos : 0 < 2 / α - 1 := by
      have : 1 < 2 / α := (one_lt_div hα0).mpr hα2
      linarith
    have hq_exp_le : (q : ℝ) ^ (1 / α) ≤
        (Real.sqrt (q : ℝ)) ^ (2 - 2 / α) * ((q : ℝ) ^ (2 / α)) ^ (2 / α - 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le,
        ← Real.rpow_add hq_pos]
      refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
      have hsq_nn : 0 ≤ (1 - 2 / α) ^ 2 := sq_nonneg _
      have hid : (1 / 2 : ℝ) * (2 - 2 / α) + 2 / α * (2 / α - 1) - 1 / α = (1 - 2 / α) ^ 2 := by
        field_simp [hα0.ne']; ring
      linarith
    have hprod_le_gm : (q : ℝ) ^ (1 / α) * (F ^ (2 - 2 / α) * No ^ (2 / α - 1)) ≤ S := by
      calc (q : ℝ) ^ (1 / α) * (F ^ (2 - 2 / α) * No ^ (2 / α - 1))
          ≤ ((Real.sqrt (q : ℝ)) ^ (2 - 2 / α) * ((q : ℝ) ^ (2 / α)) ^ (2 / α - 1)) *
              (F ^ (2 - 2 / α) * No ^ (2 / α - 1)) :=
            mul_le_mul_of_nonneg_right hq_exp_le (by positivity)
        _ = (Real.sqrt (q : ℝ) * F) ^ (2 - 2 / α) * ((q : ℝ) ^ (2 / α) * No) ^ (2 / α - 1) := by
            rw [Real.mul_rpow (Real.sqrt_nonneg _) hF0,
              Real.mul_rpow (Real.rpow_nonneg hq_pos.le _) hNo0]; ring
        _ ≤ (2 - 2 / α) * (Real.sqrt (q : ℝ) * F) + (2 / α - 1) * ((q : ℝ) ^ (2 / α) * No) :=
            Real.geom_mean_le_arith_mean2_weighted hw1_pos.le hw2_pos.le
              (mul_nonneg (Real.sqrt_nonneg _) hF0)
              (mul_nonneg (Real.rpow_nonneg hq_pos.le _) hNo0) (by ring)
        _ ≤ (2 - 2 / α) * S + (2 / α - 1) * S := by
            dsimp [S]
            exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
              hw1_pos.le) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
              hw2_pos.le)
        _ = S := by ring
    exact (mul_le_mul_of_nonneg_left hexpY (by positivity)).trans
      ((by ring : (q : ℝ) ^ (1 / α) * (cExpY α * F ^ (2 - 2 / α) * No ^ (2 / α - 1)) =
        cExpY α * ((q : ℝ) ^ (1 / α) * (F ^ (2 - 2 / α) * No ^ (2 / α - 1)))).trans_le
        (mul_le_mul_of_nonneg_left hprod_le_gm (cExpY_pos hα1).le))
  have hT2_DY : (q : ℝ) ^ (1 / α) * (∫ ω₂, |DY ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) ≤
      2 * Real.exp (1 / 2) * S := by
    have hherb := herbst_lp_truncY_le hindY hYm hα1 hα2 hM₀_pos
      (fun j ω₂ ↦ abs_truncY_le hM₀_pos.le (V j ω₂)) M hq1
    have hDY_eq : ∫ ω₂, |DY ω₂| ^ q ∂μ₂ =
        ∫ ω₂, (max (Lr Y ω₂ - EY) 0) ^ q ∂μ₂ :=
      integral_congr_ae (.of_forall fun ω₂ ↦ by
        dsimp only [DY]; rw [abs_of_nonneg (le_max_right _ _)])
    rw [hDY_eq]
    refine (mul_le_mul_of_nonneg_left hherb (by positivity)).trans ?_
    have hq_exp : (q : ℝ) ^ (1 / α) * (Real.sqrt (q : ℝ) * M₀) = (q : ℝ) ^ (2 / α) := by
      dsimp [M₀]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
      congr 1; ring
    calc (q : ℝ) ^ (1 / α) * (2 * Real.exp (1 / 2) * Real.sqrt (q : ℝ) * M₀ * No)
        = 2 * Real.exp (1 / 2) * (((q : ℝ) ^ (1 / α) * (Real.sqrt (q : ℝ) * M₀)) * No) := by ring
      _ = 2 * Real.exp (1 / 2) * ((q : ℝ) ^ (2 / α) * No) := by rw [hq_exp]
      _ ≤ 2 * Real.exp (1 / 2) * S :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  have hT2_LZ : (q : ℝ) ^ (1 / α) * (∫ ω₂, |L2 Z ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) ≤
      (Real.sqrt (cTailZ α) * cExpDecay (1 / α - 1 / 2) (1 - α / 2) (1 / 4) +
        2 * Real.sqrt (cDiagInterp α) + 4 * Real.sqrt C) * S := by
    have hEW_Z (j : Fin n) : ∫ ω₂, Z j ω₂ ^ 2 ∂μ₂ ≤ cTailZ α * Real.exp (-M₀ ^ α / 2) :=
      tail_truncZ_expected_sq_le hα0 hM₀_pos.le (hVm j) (hmem₂ j) (hn₂ j)
    have hE_bd0 : 0 ≤ cTailZ α * Real.exp (-M₀ ^ α / 2) :=
      mul_nonneg (cTailZ_pos hα0).le (Real.exp_pos _).le
    have hgZ := hG_step (cTailZ α * Real.exp (-M₀ ^ α / 2)) hE_bd0 Z hindZ hZm hmemZ hnZ
      hEW_Z (ih hindZ hZm hsymZ hmemZ hnZ)
    have hrt1 : (q : ℝ) ^ (1 / α) *
        (Real.sqrt (cTailZ α * Real.exp (-M₀ ^ α / 2)) * F) ≤
        Real.sqrt (cTailZ α) * cExpDecay (1 / α - 1 / 2) (1 - α / 2) (1 / 4) * S := by
      have hM_rpow : M₀ ^ α = (q : ℝ) ^ (1 - α / 2) := by
        dsimp [M₀]; rw [← Real.rpow_mul hq_pos.le]
        congr 1; field_simp [hα0.ne']
      have hexp_rt : Real.sqrt (Real.exp (-M₀ ^ α / 2)) =
          Real.exp (-(1 / 4 : ℝ) * (q : ℝ) ^ (1 - α / 2)) := by
        rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _), ← Real.exp_add, hM_rpow]
        congr 1; ring
      have hr_pos : 0 < 1 / α - 1 / 2 := by
        have : 1 / 2 < 1 / α := (div_lt_div_iff₀ zero_lt_two hα0).mpr (by linarith)
        linarith
      have hβ_pos : 0 < 1 - α / 2 := by linarith
      have hdec := rpow_mul_exp_neg_le hr_pos hβ_pos (by norm_num : (0 : ℝ) < 1 / 4) hq_ge1
      have hq_split : (q : ℝ) ^ (1 / α) = (q : ℝ) ^ (1 / α - 1 / 2) * Real.sqrt (q : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq_pos]; congr 1; ring
      calc (q : ℝ) ^ (1 / α) * (Real.sqrt (cTailZ α * Real.exp (-M₀ ^ α / 2)) * F)
          = Real.sqrt (cTailZ α) *
              ((q : ℝ) ^ (1 / α - 1 / 2) * Real.exp (-(1 / 4 : ℝ) * (q : ℝ) ^ (1 - α / 2))) *
              (Real.sqrt (q : ℝ) * F) := by
            rw [Real.sqrt_mul (cTailZ_pos hα0).le, hexp_rt, hq_split]; ring
        _ ≤ Real.sqrt (cTailZ α) * cExpDecay (1 / α - 1 / 2) (1 - α / 2) (1 / 4) *
              (Real.sqrt (q : ℝ) * F) := by
            gcongr
        _ ≤ Real.sqrt (cTailZ α) * cExpDecay (1 / α - 1 / 2) (1 - α / 2) (1 / 4) * S :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
              (mul_nonneg (Real.sqrt_nonneg _) (cExpDecay_pos (by norm_num)).le)
    have hq_two_inv : (q : ℝ) ^ (1 / α) * ((q : ℝ) ^ (1 / α) * No) ≤ S := by
      rw [← mul_assoc, ← Real.rpow_add hq_pos, show 1 / α + 1 / α = 2 / α by ring]
      exact le_add_of_nonneg_left (by positivity)
    obtain ⟨hrtD, hrtO⟩ := scale_diag_off_bound (by positivity) hq_pos hF0 hNo0 hC0.le
      (cDiagInterp_pos hα0).le hcross_Lr hq_two_inv
    calc (q : ℝ) ^ (1 / α) * (∫ ω₂, |L2 Z ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ))
        ≤ (q : ℝ) ^ (1 / α) * (Real.sqrt (cTailZ α * Real.exp (-M₀ ^ α / 2)) * F +
            Real.sqrt (cDiagInterp α * (Real.sqrt (q : ℝ) * No * F + (q : ℝ) ^ (2 / α) * No ^ 2)) +
            2 * Real.sqrt (C * (Real.sqrt (q : ℝ) * No * F + 2 * (q : ℝ) ^ (2 / α) * No ^ 2))) :=
          mul_le_mul_of_nonneg_left hgZ (by positivity)
      _ = (q : ℝ) ^ (1 / α) * (Real.sqrt (cTailZ α * Real.exp (-M₀ ^ α / 2)) * F) +
          (q : ℝ) ^ (1 / α) *
            Real.sqrt (cDiagInterp α * (Real.sqrt (q : ℝ) * No * F + (q : ℝ) ^ (2 / α) * No ^ 2)) +
          (q : ℝ) ^ (1 / α) *
            (2 * Real.sqrt (C * (Real.sqrt (q : ℝ) * No * F +
              2 * (q : ℝ) ^ (2 / α) * No ^ 2))) := by
          ring
      _ ≤ (Real.sqrt (cTailZ α) * cExpDecay (1 / α - 1 / 2) (1 - α / 2) (1 / 4) +
            2 * Real.sqrt (cDiagInterp α) + 4 * Real.sqrt C) * S := by linarith
  have hT2 : (q : ℝ) ^ (1 / α) * (∫ ω₂, |Lr V ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) ≤
      (cExpY α + 2 * Real.exp (1 / 2) +
        Real.sqrt (cTailZ α) * cExpDecay (1 / α - 1 / 2) (1 - α / 2) (1 / 4) +
        2 * Real.sqrt (cDiagInterp α) + 4 * Real.sqrt C) * S := by
    calc (q : ℝ) ^ (1 / α) * (∫ ω₂, |Lr V ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ))
        ≤ (q : ℝ) ^ (1 / α) * (EY + (∫ ω₂, |DY ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) +
            (∫ ω₂, |L2 Z ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ))) :=
          mul_le_mul_of_nonneg_left hLr_split_lp (by positivity)
      _ = (q : ℝ) ^ (1 / α) * EY +
          (q : ℝ) ^ (1 / α) * (∫ ω₂, |DY ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) +
          (q : ℝ) ^ (1 / α) * (∫ ω₂, |L2 Z ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) := by ring
      _ ≤ _ := by linarith [hT2_EY, hT2_DY, hT2_LZ]
  have hconst_le : cInterpA0 α + cInterpB0 α * Real.sqrt C ≤ C := by
    have hA0 : 2 * cInterpA0 α ≤ C := by
      dsimp [C, cInterpSymm]; exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hB0 : 4 * cInterpB0 α ^ 2 ≤ C := by
      dsimp [C, cInterpSymm]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hsq_le : (2 * cInterpB0 α) ^ 2 ≤ C := by
      have hsq_eq : (2 * cInterpB0 α) ^ 2 = 4 * cInterpB0 α ^ 2 := by ring
      linarith
    have h1 : (2 * cInterpB0 α) * Real.sqrt C ≤ Real.sqrt C * Real.sqrt C :=
      mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hsq_le) (Real.sqrt_nonneg C)
    rw [Real.mul_self_sqrt hC0.le] at h1
    linarith
  calc (∫ p' : Ω₁ × Ω₂, |∑ i : Fin n, ∑ j : Fin n,
          M i j * U i p'.1 * V j p'.2| ^ q ∂(μ₁.prod μ₂)) ^ (1 / (q : ℝ))
      ≤ cLinInterp α * ((Real.sqrt (sqMomentFactor α) + 2 * Real.sqrt (cDiagInterp α) +
            4 * Real.sqrt C) * S +
          (cExpY α + 2 * Real.exp (1 / 2) +
            Real.sqrt (cTailZ α) * cExpDecay (1 / α - 1 / 2) (1 - α / 2) (1 / 4) +
            2 * Real.sqrt (cDiagInterp α) + 4 * Real.sqrt C) * S) :=
        hprod_le.trans (mul_le_mul_of_nonneg_left (add_le_add hT1 hT2) hcL.le)
    _ = (cInterpA0 α + cInterpB0 α * Real.sqrt C) * S := by
        dsimp [cInterpA0, cInterpB0]; ring
    _ ≤ C * S := mul_le_mul_of_nonneg_right hconst_le hS0

private lemma offDiag_moments_symm_interp {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} :
    ∀ k : ℕ, 1 ≤ k →
      ∀ {V : Fin n → Ω → ℝ}, iIndepFun V μ → (∀ j, AEStronglyMeasurable (V j) μ) →
      (∀ j, IdentDistrib (-V j) (V j) μ μ) → (∀ j, MemOrliczPsi α (V j) μ) →
      (∀ j, psiOrliczNorm α (V j) μ ≤ 1) →
      ∀ M : Matrix (Fin n) (Fin n) ℝ,
        (∫ p' : Ω × Ω, |∑ i : Fin n, ∑ j : Fin n,
            M i j * V i p'.1 * V j p'.2| ^ (2 ^ k) ∂(μ.prod μ)) ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤
          cInterpSymm α * (Real.sqrt ((2 ^ k : ℕ) : ℝ) * QuadraticConc.frobeniusNorm M +
            ((2 ^ k : ℕ) : ℝ) ^ (2 / α) * ‖M‖) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro V hind hVm hsym hmem hn M
    exact base_moment_bound_interp hα0 hind hind hVm hVm hsym hsym hmem hmem hn hn M
  | succ k hk ih =>
    intro V hind hVm hsym hmem hn M
    exact offDiag_moments_step_interp hα1 hα2 hind hind hVm hVm hsym hsym hmem hmem hn hn M hk
      (fun hindW hWm hsymW hWmem hWnorm B ↦ ih hindW hWm hsymW hWmem hWnorm B)

theorem hanson_wright_offDiag_moments_interp_symm {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {n : ℕ}
    {U : Fin n → Ω₁ → ℝ} {V : Fin n → Ω₂ → ℝ}
    (hind₁ : iIndepFun U μ₁) (hind₂ : iIndepFun V μ₂)
    (hUm : ∀ i, AEStronglyMeasurable (U i) μ₁) (hVm : ∀ j, AEStronglyMeasurable (V j) μ₂)
    (hsym₁ : ∀ i, IdentDistrib (-U i) (U i) μ₁ μ₁)
    (hsym₂ : ∀ j, IdentDistrib (-V j) (V j) μ₂ μ₂)
    (hmem₁ : ∀ i, MemOrliczPsi α (U i) μ₁) (hmem₂ : ∀ j, MemOrliczPsi α (V j) μ₂)
    (hn₁ : ∀ i, psiOrliczNorm α (U i) μ₁ ≤ 1) (hn₂ : ∀ j, psiOrliczNorm α (V j) μ₂ ≤ 1)
    (M : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∫ p' : Ω₁ × Ω₂,
        |∑ i : Fin n, ∑ j : Fin n, M i j * U i p'.1 * V j p'.2| ^ (2 ^ k) ∂(μ₁.prod μ₂)) ^
        (1 / ((2 ^ k : ℕ) : ℝ)) ≤
      cInterpSymm α * (Real.sqrt ((2 ^ k : ℕ) : ℝ) * QuadraticConc.frobeniusNorm M +
        ((2 ^ k : ℕ) : ℝ) ^ (2 / α) * ‖M‖) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases k' with _ | k'
  · exact base_moment_bound_interp hα0 hind₁ hind₂ hUm hVm hsym₁ hsym₂ hmem₁ hmem₂ hn₁ hn₂ M
  · exact offDiag_moments_step_interp hα1 hα2 hind₁ hind₂ hUm hVm hsym₁ hsym₂ hmem₁ hmem₂ hn₁ hn₂
      M (by omega : 1 ≤ k' + 1)
      (fun hindW hWm hsymW hWmem hWnorm B ↦
        offDiag_moments_symm_interp hα1 hα2 (k' + 1) (by omega) hindW hWm hsymW hWmem hWnorm B)

end MomentInduction

end Papers.arxiv_2509_03439
