module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Nicodeme, "Bounded Discrete
   Bridges", arXiv:2506.02982 (v3), https://arxiv.org/abs/2506.02982v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02982.UnboundedBridges
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Full All-Orders Asymptotic Expansion for Aperiodic Unbounded Bridges (Theorem 1)

This module proves the complete all-orders asymptotic expansion in Theorem 1
(`theo:BaFlaaperunb`, Banderier–Flajolet 2002 Theorem 3) for aperiodic directed walks from
Pierre Nicodème, *Bounded Discrete Bridges* (`arXiv:2506.02982v3`):
`V_n * √(2πn) / P(τ)^n = λ₀ (1 + a₁ / n + a₂ / n² + ...)` to every polynomial order `O(n^{-K})`,
together with the explicit leading-order corollary `theorem_BaFlaaperunb_leading_of_expansion`.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2506_02982

public section

/-! ### Section 1: Elementary Asymptotic and Integral Helpers -/

private lemma isBigO_inv_pow_of_tendsto {E : Type*} [NormedAddCommGroup E] (K : ℕ) {u : ℕ → E}
    (hu : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ K * ‖u n‖) Filter.atTop (nhds 0)) :
    u =O[Filter.atTop] (fun n : ℕ => ((n : ℝ) ^ K)⁻¹) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [hu.eventually (gt_mem_nhds zero_lt_one), Filter.eventually_ge_atTop 1]
    with n hn _
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ K := pow_pos (by positivity) K
  rw [one_mul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), ← one_div, le_div_iff₀' hn_pos]
  exact hn.le

private lemma isBigO_pow_mul_exp_neg_inv_pow (m K : ℕ) {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ => (n : ℝ) ^ m * Real.exp (-c * (n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ => ((n : ℝ) ^ K)⁻¹) := by
  refine isBigO_inv_pow_of_tendsto K <| (tendsto_pow_const_mul_const_pow_of_lt_one (K + m)
    (Real.exp_pos (-c)).le (Real.exp_lt_one_iff.mpr (by linarith))).congr fun n => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg n.cast_nonneg m) (Real.exp_pos _).le),
    ← Real.exp_nat_mul, pow_add, mul_assoc]; congr 2; ring

private lemma intervalIntegrable_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b :=
  (IntervalIntegrable.sum s hf).congr_ae
    (Filter.Eventually.of_forall fun t => Finset.sum_apply t s f)

private lemma intervalIntegral_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]; have hs := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
      (intervalIntegrable_finset_sum_c s f hs), ih hs]

/-! ### Section 2: Gaussian Moments and Tail Bounds -/

private noncomputable def stdGaussMoment (d : ℕ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * ∫ s : ℝ, s ^ d * Real.exp (-s ^ 2 / 2)

private lemma stdGaussMoment_zero : stdGaussMoment 0 = 1 := by
  rw [stdGaussMoment, show (fun s : ℝ => s ^ 0 * Real.exp (-s ^ 2 / 2)) = fun s : ℝ =>
      Real.exp (-(1 / 2 : ℝ) * s ^ 2) by ext s; simp only [pow_zero, one_mul]; congr 1; ring,
    integral_gaussian (1 / 2), div_div_eq_mul_div, div_one, mul_comm Real.pi 2,
    one_div_mul_cancel (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))]

private lemma complex_pow_exp_eq_ofReal (d : ℕ) (s : ℝ) : (s : ℂ) ^ d *
    Complex.exp (-((s : ℂ) ^ 2 / 2)) = ((s ^ d * Real.exp (-s ^ 2 / 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]; congr 2; push_cast; ring

private lemma norm_exp_neg_quad (n : ℕ) (a₀ t : ℝ) :
    ‖Complex.exp (-((n : ℂ) * (a₀ : ℂ) * (t : ℂ) ^ 2))‖ = Real.exp (-(n : ℝ) * a₀ * t ^ 2) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, pow_two]

private lemma integrable_abs_pow_mul_exp_neg_sq (d : ℕ) {c : ℝ} (hc : 0 < c) :
    MeasureTheory.Integrable (fun s : ℝ => |s| ^ d * Real.exp (-c * s ^ 2)) := by
  have hint_Ioi : MeasureTheory.IntegrableOn
      (fun s : ℝ => |s| ^ d * Real.exp (-c * s ^ 2)) (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq hc (by linarith : (-1 : ℝ) < d)).congr_fun
      (fun s hs => by dsimp only; rw [abs_of_pos (Set.mem_Ioi.mp hs), Real.rpow_natCast])
      measurableSet_Ioi
  have hint_Iic : MeasureTheory.IntegrableOn
      (fun s : ℝ => |s| ^ d * Real.exp (-c * s ^ 2)) (Set.Iic 0) := by
    have hme : MeasurableEmbedding (fun s : ℝ => -s) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [← MeasureTheory.Measure.map_neg_eq_self (MeasureTheory.volume : MeasureTheory.Measure ℝ),
      hme.integrableOn_map_iff]
    simpa only [Function.comp_def, abs_neg, neg_sq, Set.neg_preimage, Set.neg_Iic, neg_zero]
      using (integrableOn_Ici_iff_integrableOn_Ioi).mpr hint_Ioi
  rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    MeasureTheory.integrableOn_union]; exact ⟨hint_Iic, hint_Ioi⟩

private lemma integrable_pow_mul_exp_neg_sq (d : ℕ) {c : ℝ} (hc : 0 < c) :
    MeasureTheory.Integrable (fun s : ℝ => s ^ d * Real.exp (-c * s ^ 2)) :=
  (integrable_abs_pow_mul_exp_neg_sq d hc).mono' (by fun_prop) (Filter.Eventually.of_forall
    fun s => by rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)])

private lemma integrable_complex_pow_mul_exp_neg_half (d : ℕ) :
    MeasureTheory.Integrable (fun s : ℝ => (s : ℂ) ^ d * Complex.exp (-((s : ℂ) ^ 2 / 2))) := by
  simp_rw [complex_pow_exp_eq_ofReal]
  exact ((integrable_pow_mul_exp_neg_sq d (by norm_num : (0 : ℝ) < 1 / 2)).congr
    (Filter.Eventually.of_forall fun s => by dsimp only; congr 2; ring)).ofReal

private lemma stdGaussMoment_odd {d : ℕ} (hd : Odd d) : stdGaussMoment d = 0 := by
  rw [stdGaussMoment]; set f : ℝ → ℝ := fun s => s ^ d * Real.exp (-s ^ 2 / 2)
  have hint : MeasureTheory.Integrable f := (integrable_pow_mul_exp_neg_sq d
    (by norm_num : (0 : ℝ) < 1 / 2)).congr (Filter.Eventually.of_forall fun s => by
      simp only [f]; congr 2; ring)
  have hcomp := integral_comp_neg_Iic (0 : ℝ) f; rw [neg_zero] at hcomp
  have hIic : ∫ s in Set.Iic (0 : ℝ), f s = -∫ s in Set.Ioi (0 : ℝ), f s := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iic (fun s _ => show f s = -(f (-s)) by
      simp only [f, hd.neg_pow, neg_sq]; ring), MeasureTheory.integral_neg, hcomp]
  have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint
  rw [Set.compl_Ioi, hIic, add_neg_cancel] at hsplit
  change (1 / Real.sqrt (2 * Real.pi)) * ∫ s : ℝ, f s = 0; rw [← hsplit, mul_zero]

private lemma gaussian_tail_bound_integral (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ‖(∫ s : ℝ, (s : ℂ) ^ d * Complex.exp (-((s : ℂ) ^ 2 / 2))) -
        ∫ s in (-L)..L, (s : ℂ) ^ d * Complex.exp (-((s : ℂ) ^ 2 / 2))‖ ≤
      Real.exp (-L ^ 2 / 4) * ∫ s : ℝ, |s| ^ d * Real.exp (-s ^ 2 / 4) := by
  set h : ℝ → ℂ := fun s => (s : ℂ) ^ d * Complex.exp (-((s : ℂ) ^ 2 / 2))
  have hint_full := integrable_complex_pow_mul_exp_neg_half d
  have hint_ind : MeasureTheory.Integrable (Set.indicator (Set.Ioc (-L) L) h) :=
    hint_full.indicator measurableSet_Ioc
  rw [intervalIntegral.integral_of_le (by linarith : -L ≤ L), ← MeasureTheory.integral_indicator
    measurableSet_Ioc, ← MeasureTheory.integral_sub hint_full hint_ind]
  have hsub_bd : ∀ s : ℝ, ‖h s - Set.indicator (Set.Ioc (-L) L) h s‖ ≤
      Real.exp (-L ^ 2 / 4) * (|s| ^ d * Real.exp (-s ^ 2 / 4)) := fun s => by
    by_cases hs : s ∈ Set.Ioc (-L) L
    · rw [Set.indicator_of_mem hs, sub_self, norm_zero]; positivity
    · simp only [Set.indicator_of_notMem hs, sub_zero, h, complex_pow_exp_eq_ofReal,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      have hLs : L ^ 2 ≤ s ^ 2 := by
        rw [← sq_abs s]; refine pow_le_pow_left₀ hL ?_ 2
        by_contra hlt; push Not at hlt; exact hs ⟨(abs_lt.mp hlt).1, le_of_lt (abs_lt.mp hlt).2⟩
      rw [show (-s ^ 2 / 2 : ℝ) = -s ^ 2 / 4 + -s ^ 2 / 4 by ring, Real.exp_add]
      have hexp := Real.exp_le_exp.mpr (by linarith : -s ^ 2 / 4 ≤ -L ^ 2 / 4)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le)
        (pow_nonneg (abs_nonneg s) d)).trans_eq (by ring)
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  rw [← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_mono (hint_full.sub hint_ind).norm
    (((integrable_abs_pow_mul_exp_neg_sq d (by norm_num : (0 : ℝ) < 1 / 4)).congr
      (Filter.Eventually.of_forall fun s => by dsimp only; congr 2; ring)).const_mul _) hsub_bd

private lemma integral_sub_interval_pow_exp_isBigO (m d K : ℕ) {a₀ δ : ℝ}
    (ha₀ : 0 < a₀) (hδ : 0 < δ) :
    (fun n : ℕ => ((n : ℂ) ^ m * (Real.sqrt (2 * a₀ * (n : ℝ)) : ℂ)⁻¹ ^ d) *
      ((∫ s : ℝ, (s : ℂ) ^ d * Complex.exp (-((s : ℂ) ^ 2 / 2))) -
        ∫ s in (-(δ * Real.sqrt (2 * a₀ * (n : ℝ))))..(δ * Real.sqrt (2 * a₀ * (n : ℝ))),
          (s : ℂ) ^ d * Complex.exp (-((s : ℂ) ^ 2 / 2))))
      =O[Filter.atTop] (fun n : ℕ => ((n : ℝ) ^ K)⁻¹) := by
  set I_tail := ∫ s : ℝ, |s| ^ d * Real.exp (-s ^ 2 / 4); set c := δ ^ 2 * a₀ / 2
  refine (Asymptotics.isBigO_iff.mpr ⟨(Real.sqrt (2 * a₀))⁻¹ ^ d * I_tail, ?_⟩).trans
    (isBigO_pow_mul_exp_neg_inv_pow m K (by positivity : 0 < c))
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set σ := Real.sqrt (2 * a₀ * n); have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have htail := gaussian_tail_bound_integral d (mul_nonneg hδ.le hσ_pos.le)
  rw [show -(δ * σ) ^ 2 / 4 = -c * n by rw [show -(δ * σ) ^ 2 / 4 = -(δ ^ 2 * σ ^ 2) / 4 by
    ring, Real.sq_sqrt (by positivity)]; simp only [c]; ring] at htail
  have hinv_pow : (σ⁻¹) ^ d ≤ (Real.sqrt (2 * a₀))⁻¹ ^ d := pow_le_pow_left₀
    (inv_nonneg.mpr hσ_pos.le) (inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (by
      rw [show σ = Real.sqrt (2 * a₀) * Real.sqrt n from Real.sqrt_mul (by positivity) _]
      exact le_mul_of_one_le_right (Real.sqrt_nonneg _)
        (Real.one_le_sqrt.mpr (by exact_mod_cast hn)))) d
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, Complex.norm_natCast,
    Complex.norm_of_nonneg hσ_pos.le,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg hn_pos.le m) (Real.exp_pos _).le)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hinv_pow (pow_nonneg hn_pos.le m)) htail
    (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [I_tail]; ring)

private lemma scaled_gaussian_pow_integral_le {a₀ δ C : ℝ} (ha₀ : 0 < a₀) (hδ : 0 < δ)
    (hC : 0 ≤ C) (r m K n : ℕ) (hn : 1 ≤ n) (hmk : m + K ≤ r) :
    Real.sqrt (2 * a₀ * n) * ∫ t in (-δ)..δ,
        (n : ℝ) ^ m * C * (t ^ 2) ^ r * Real.exp (-(n : ℝ) * (a₀ / 2) * t ^ 2) ≤
      (C / (2 * a₀) ^ r * ∫ s : ℝ, s ^ (2 * r) * Real.exp (-s ^ 2 / 4)) * ((n : ℝ) ^ K)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set σ := Real.sqrt (2 * a₀ * n); have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ2 : σ ^ 2 = 2 * a₀ * n := Real.sq_sqrt (by positivity)
  have hcomp := intervalIntegral.integral_comp_div
    (f := fun t : ℝ => (n : ℝ) ^ m * C * (t ^ 2) ^ r * Real.exp (-(n : ℝ) * (a₀ / 2) * t ^ 2))
    (a := -(δ * σ)) (b := δ * σ) (ne_of_gt hσ_pos)
  rw [neg_div, mul_div_cancel_right₀ δ (ne_of_gt hσ_pos), smul_eq_mul] at hcomp
  have hmono : ∫ s in (-(δ * σ))..(δ * σ), (n : ℝ) ^ m * C * ((s / σ) ^ 2) ^ r *
      Real.exp (-(n : ℝ) * (a₀ / 2) * (s / σ) ^ 2) ≤ ∫ s in (-(δ * σ))..(δ * σ),
        C / (2 * a₀) ^ r * ((n : ℝ) ^ K)⁻¹ * (s ^ (2 * r) * Real.exp (-s ^ 2 / 4)) := by
    refine intervalIntegral.integral_mono_on (by linarith [mul_pos hδ hσ_pos])
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s _ => ?_
    have hn_le : (n : ℝ) ^ m / (n : ℝ) ^ r ≤ ((n : ℝ) ^ K)⁻¹ := by
      rw [div_le_iff₀ (pow_pos hn_pos r), inv_mul_eq_div, le_div_iff₀ (pow_pos hn_pos K), ← pow_add]
      exact pow_le_pow_right₀ (by exact_mod_cast hn) hmk
    rw [show -(n : ℝ) * (a₀ / 2) * (s / σ) ^ 2 = -s ^ 2 / 4 by
        rw [div_pow, hσ2]; field_simp [ha₀.ne', hn_pos.ne']; ring,
      show ((s / σ) ^ 2) ^ r = s ^ (2 * r) / ((2 * a₀) ^ r * (n : ℝ) ^ r) by
        rw [div_pow, hσ2, div_pow, mul_pow, pow_mul],
      show (n : ℝ) ^ m * C * (s ^ (2 * r) / ((2 * a₀) ^ r * (n : ℝ) ^ r)) * Real.exp (-s ^ 2 / 4) =
        C / (2 * a₀) ^ r * ((n : ℝ) ^ m / (n : ℝ) ^ r) * (s ^ (2 * r) * Real.exp (-s ^ 2 / 4)) by
        ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_le (by positivity))
      (mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_pos _).le)
  rw [← hcomp]; refine hmono.trans ?_
  rw [intervalIntegral.integral_of_le (by linarith [mul_pos hδ hσ_pos]),
    show (C / (2 * a₀) ^ r * ∫ s : ℝ, s ^ (2 * r) * Real.exp (-s ^ 2 / 4)) * ((n : ℝ) ^ K)⁻¹ =
      ∫ s : ℝ, C / (2 * a₀) ^ r * ((n : ℝ) ^ K)⁻¹ * (s ^ (2 * r) * Real.exp (-s ^ 2 / 4)) by
      rw [MeasureTheory.integral_const_mul]; ring]
  exact MeasureTheory.setIntegral_le_integral (((integrable_pow_mul_exp_neg_sq (2 * r)
    (by norm_num : (0 : ℝ) < 1 / 4)).congr (Filter.Eventually.of_forall fun s => by
      dsimp only; congr 2; ring)).const_mul _) (Filter.Eventually.of_forall fun s =>
        mul_nonneg (by positivity) (mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_pos _).le))

/-! ### Section 3: Local Analytic Structure and Taylor Expansion of `log(f₀(t)) + a₀ t²` -/

private noncomputable def saddleQuadConst (W : DirectedWalk) : ℝ :=
  W.structuralConst ^ 2 * W.deriv2PReal W.structuralConst / (2 * W.evalPReal W.structuralConst)

private lemma saddleQuadConst_pos (W : DirectedWalk) : 0 < saddleQuadConst W :=
  div_pos (mul_pos (sq_pos_of_pos W.structuralConst_pos) (W.deriv2PReal_pos W.structuralConst_pos))
    (by linarith [W.evalPReal_pos W.structuralConst_pos])

private lemma bridgeAsymptoticConst_mul_sqrt_two_mul_saddleQuadConst (W : DirectedWalk) :
    W.bridgeAsymptoticConst * Real.sqrt (2 * saddleQuadConst W) = 1 := by
  set τ := W.structuralConst; have hτ := W.structuralConst_pos
  have hPτ := W.evalPReal_pos hτ; have hP''τ := W.deriv2PReal_pos hτ
  have hnn : 0 ≤ W.bridgeAsymptoticConst * Real.sqrt (2 * saddleQuadConst W) := by
    rw [W.bridgeAsymptoticConst_def]; positivity
  rw [← Real.sqrt_sq hnn, mul_pow, W.bridgeAsymptoticConst_def, mul_pow, saddleQuadConst,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    show (1 / τ) ^ 2 * (W.evalPReal τ / W.deriv2PReal τ) *
        (2 * (τ ^ 2 * W.deriv2PReal τ / (2 * W.evalPReal τ))) = 1 by
      field_simp [hτ.ne', hPτ.ne', hP''τ.ne']; exact div_self (by positivity), Real.sqrt_one]

private noncomputable def circleRatio (W : DirectedWalk) (t : ℝ) : ℂ :=
  W.evalP ((W.structuralConst : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
    (W.evalPReal W.structuralConst : ℂ)

private noncomputable def logRemainder (W : DirectedWalk) (t : ℝ) : ℂ :=
  Complex.log (circleRatio W t) + (saddleQuadConst W : ℂ) * (t : ℂ) ^ 2

private noncomputable def logTaylorCoeff (W : DirectedWalk) (j : ℕ) : ℂ :=
  iteratedDeriv j (logRemainder W) 0 / (j.factorial : ℂ)

private noncomputable def logTruncPoly (W : DirectedWalk) (N : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.Icc 3 N, Polynomial.C (logTaylorCoeff W j) * Polynomial.X ^ j

private lemma logTruncPoly_eval (W : DirectedWalk) (N : ℕ) (z : ℂ) :
    (logTruncPoly W N).eval z = ∑ j ∈ Finset.Icc 3 N, logTaylorCoeff W j * z ^ j := by
  change (Polynomial.evalRingHom z) (∑ j ∈ Finset.Icc 3 N, _) = _
  rw [map_sum]; simp [Polynomial.coe_evalRingHom]

private lemma logTruncPoly_coeff (W : DirectedWalk) (N k : ℕ) :
    (logTruncPoly W N).coeff k =
      ∑ j ∈ Finset.Icc 3 N, (Polynomial.C (logTaylorCoeff W j) * Polynomial.X ^ j).coeff k :=
  map_sum (Polynomial.lcoeff ℂ k) _ _

private lemma circleRatio_eq_sum (W : DirectedWalk) (t : ℝ) : circleRatio W t = ∑ j ∈ W.jumpRange,
    (((W.weight j : ℝ) * W.structuralConst ^ j / W.evalPReal W.structuralConst : ℝ) : ℂ) *
      Complex.exp (Complex.I * (j : ℂ) * (t : ℂ)) := by
  simp only [circleRatio, W.evalP_def, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_zpow, ← Complex.exp_int_mul, show (j : ℂ) * (Complex.I * (t : ℂ)) =
    Complex.I * (j : ℂ) * (t : ℂ) by ring, ← mul_assoc]; push_cast; ring

private lemma circleRatio_zero (W : DirectedWalk) : circleRatio W 0 = 1 := by
  simp only [circleRatio, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, W.evalP_ofReal]
  exact div_self (Complex.ofReal_ne_zero.mpr (W.evalPReal_pos W.structuralConst_pos).ne')

private lemma contDiff_circleRatio (W : DirectedWalk) : ContDiff ℝ ⊤ (circleRatio W) := by
  rw [show circleRatio W = _ from funext (circleRatio_eq_sum W)]
  have hexp : ContDiff ℝ (⊤ : WithTop ℕ∞) Complex.exp :=
    (Complex.contDiff_exp (n := ⊤) : ContDiff ℂ ⊤ Complex.exp).restrict_scalars ℝ
  exact ContDiff.sum fun j _ =>
    contDiff_const.mul (hexp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))

private lemma exists_slitPlane_delta (W : DirectedWalk) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < Real.pi ∧ ∀ t ∈ Set.Ioo (-δ₀) δ₀,
      1 / 2 < (circleRatio W t).re ∧ circleRatio W t ∈ Complex.slitPlane := by
  have hcont : ContinuousAt (fun t : ℝ => (circleRatio W t).re) 0 :=
    Complex.continuous_re.continuousAt.comp (contDiff_circleRatio W).continuous.continuousAt
  have h0 : (1 / 2 : ℝ) < (circleRatio W 0).re := by rw [circleRatio_zero, Complex.one_re]; norm_num
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp (hcont.eventually (lt_mem_nhds h0))
  refine ⟨min r (Real.pi / 2), lt_min hr_pos (by positivity),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self Real.pi_pos), fun t ht => ?_⟩
  have hre : 1 / 2 < (circleRatio W t).re := hr (Metric.mem_ball.mpr (by
    rw [dist_zero_right, Real.norm_eq_abs]
    exact lt_of_lt_of_le (abs_lt.mpr ht) (min_le_left _ _)))
  exact ⟨hre, Or.inl (by linarith)⟩

private lemma contDiffOn_logRemainder (W : DirectedWalk) {δ₀ : ℝ}
    (hslit : ∀ t ∈ Set.Ioo (-δ₀) δ₀, circleRatio W t ∈ Complex.slitPlane) :
    ContDiffOn ℝ ⊤ (logRemainder W) (Set.Ioo (-δ₀) δ₀) := fun t ht =>
  ((((Complex.contDiffAt_log (hslit t ht)).restrict_scalars ℝ).comp t
    (contDiff_circleRatio W).contDiffAt).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2)).contDiffAt).contDiffWithinAt

private lemma logRemainder_deriv_zero_to_two (W : DirectedWalk) {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hslit : ∀ t ∈ Set.Ioo (-δ₀) δ₀, circleRatio W t ∈ Complex.slitPlane) : logRemainder W 0 = 0 ∧
      iteratedDeriv 1 (logRemainder W) 0 = 0 ∧ iteratedDeriv 2 (logRemainder W) 0 = 0 := by
  set τ := W.structuralConst; set Pτ := W.evalPReal τ; set a₀ := saddleQuadConst W
  have hτ_ne : (τ : ℂ) ≠ 0 := mod_cast W.structuralConst_pos.ne'
  have hPτ_ne : (Pτ : ℂ) ≠ 0 := mod_cast (W.evalPReal_pos W.structuralConst_pos).ne'
  let u : ℝ → ℂ := fun t => (τ : ℂ) * Complex.exp (Complex.I * (t : ℂ))
  have hu0 : u 0 = (τ : ℂ) := by simp [u]
  have hu_ne : ∀ t : ℝ, u t ≠ 0 := fun t => mul_ne_zero hτ_ne (Complex.exp_ne_zero _)
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (Complex.I * u t) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    convert h1.cexp.const_mul (τ : ℂ) using 1; simp only [u]; ring
  let D₁ : ℝ → ℂ := fun t => W.derivP (u t) * (Complex.I * u t) / (Pτ : ℂ)
  have hcr_deriv : ∀ t : ℝ, HasDerivAt (circleRatio W) (D₁ t) t := fun t =>
    ((W.hasDerivAt_evalP (hu_ne t)).comp t (hu_deriv t)).div_const (Pτ : ℂ)
  have hlog_deriv : ∀ t ∈ Set.Ioo (-δ₀) δ₀,
      HasDerivAt (logRemainder W) (D₁ t / circleRatio W t + 2 * (a₀ : ℂ) * (t : ℂ)) t :=
    fun t ht => ((hcr_deriv t).clog_real (hslit t ht)).add (by
      have ht_d : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simp_rw [sq]; convert (ht_d.fun_mul ht_d).const_mul (a₀ : ℂ) using 1; ring)
  have hdp0 : W.derivP (u 0) = 0 := by
    rw [hu0, W.derivP_ofReal, W.derivPReal_structuralConst, Complex.ofReal_zero]
  have hD₁0 : D₁ 0 = 0 := by simp only [D₁, hdp0, zero_mul, zero_div]
  have hD₁_deriv : HasDerivAt D₁ (-(2 * (a₀ : ℂ))) 0 := by
    have hdp : HasDerivAt (fun t : ℝ => W.derivP (u t))
        (W.deriv2P (τ : ℂ) * (Complex.I * (τ : ℂ))) 0 := by
      change HasDerivAt (W.derivP ∘ u) _ 0
      simpa only [hu0] using (W.hasDerivAt_derivP (u := u 0) (hu_ne 0)).comp 0 (hu_deriv 0)
    have hmul := (hdp.mul ((hu_deriv 0).const_mul Complex.I)).div_const (Pτ : ℂ)
    rw [hdp0, zero_mul, add_zero] at hmul; convert hmul using 1
    rw [hu0, W.deriv2P_ofReal, show (W.deriv2PReal τ : ℂ) * (Complex.I * (τ : ℂ)) *
        (Complex.I * (τ : ℂ)) = (W.deriv2PReal τ : ℂ) * (τ : ℂ) ^ 2 * Complex.I ^ 2 by ring,
      Complex.I_sq]; simp only [a₀, saddleQuadConst, τ, Pτ]; push_cast; field_simp [hPτ_ne]
  have hnum_deriv : HasDerivAt (fun t : ℝ => D₁ t / circleRatio W t) (-(2 * (a₀ : ℂ))) 0 := by
    have hdiv := hD₁_deriv.fun_div (hcr_deriv 0) (by rw [circleRatio_zero]; exact one_ne_zero)
    rwa [circleRatio_zero, hD₁0, zero_mul, sub_zero, one_pow, div_one, mul_one] at hdiv
  have hderiv_ev : (fun t : ℝ => D₁ t / circleRatio W t + 2 * (a₀ : ℂ) * (t : ℂ)) =ᶠ[nhds 0]
      deriv (logRemainder W) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ₀_pos, hδ₀_pos⟩)
      fun t ht => (hlog_deriv t ht).deriv.symm
  have hlin_deriv : HasDerivAt (fun t : ℝ => 2 * (a₀ : ℂ) * (t : ℂ)) (2 * (a₀ : ℂ)) 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (2 * (a₀ : ℂ))
  have h2_has : HasDerivAt (deriv (logRemainder W)) 0 0 := by
    simpa only [neg_add_cancel] using
      (hnum_deriv.add hlin_deriv).congr_of_eventuallyEq hderiv_ev.symm
  exact ⟨by simp [logRemainder, circleRatio_zero],
    by rw [iteratedDeriv_one, (hlog_deriv 0 ⟨neg_lt_zero.mpr hδ₀_pos, hδ₀_pos⟩).deriv, hD₁0]
       simp, by rw [iteratedDeriv_succ, iteratedDeriv_one, h2_has.deriv]⟩

private lemma exists_taylor_bound_nonneg (f : ℝ → ℂ) {δ : ℝ} (hδ_pos : 0 < δ)
    (hf_on : ContDiffOn ℝ ⊤ f (Set.Icc 0 δ)) (hf_at0 : ContDiffAt ℝ ⊤ f 0) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc 0 δ, ‖f x - ∑ j ∈ Finset.range (N + 1),
      (iteratedDeriv j f 0 / (j.factorial : ℂ)) * (x : ℂ) ^ j‖ ≤ C * x ^ (N + 1) := by
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound
    (hf_on.of_le le_top : ContDiffOn ℝ ((N + 1 : ℕ) : WithTop ℕ∞) f (Set.Icc 0 δ))
  refine ⟨max 0 C, le_max_left _ _, fun x hx => ?_⟩
  have hteq : taylorWithinEval f N (Set.Icc 0 δ) 0 x =
      ∑ j ∈ Finset.range (N + 1), (iteratedDeriv j f 0 / (j.factorial : ℂ)) * (x : ℂ) ^ j := by
    rw [taylor_within_apply]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_zero, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ_pos)
      (hf_at0.of_le le_top) (Set.left_mem_Icc.mpr hδ_pos.le), Complex.real_smul]; push_cast; ring
  have hrem := hC x hx; rw [hteq, sub_zero] at hrem
  exact hrem.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hx.1 _))

private lemma exists_logRemainder_taylor_bound (W : DirectedWalk) {δ₀ : ℝ}
    (hδ₀_pos : 0 < δ₀) (hslit : ∀ t ∈ Set.Ioo (-δ₀) δ₀, circleRatio W t ∈ Complex.slitPlane)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < δ₀) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (-δ) δ,
      ‖logRemainder W t - (logTruncPoly W N).eval (t : ℂ)‖ ≤ C * |t| ^ (N + 1) := by
  have hg_on := contDiffOn_logRemainder W hslit
  have hg_at0 : ContDiffAt ℝ ⊤ (logRemainder W) 0 :=
    hg_on.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  have hsub_zero := logRemainder_deriv_zero_to_two W hδ₀_pos hslit
  have heval_eq : ∀ t : ℝ, (logTruncPoly W N).eval (t : ℂ) =
      ∑ j ∈ Finset.range (N + 1), logTaylorCoeff W j * (t : ℂ) ^ j := fun t => by
    rw [logTruncPoly_eval]; refine Finset.sum_subset (fun j hj => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)) fun j hj hn => ?_
    simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hj hn
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      simp [logTaylorCoeff, hsub_zero.1, hsub_zero.2.1, hsub_zero.2.2]
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_taylor_bound_nonneg (logRemainder W) hδ_pos (hg_on.mono fun t
    (ht : t ∈ Set.Icc 0 δ) => ⟨by linarith [ht.1, hδ_lt], lt_of_le_of_lt ht.2 hδ_lt⟩) hg_at0 N
  let g_neg : ℝ → ℂ := fun y => logRemainder W (-y)
  obtain ⟨C₂, _, hC₂⟩ := exists_taylor_bound_nonneg g_neg hδ_pos (hg_on.comp contDiff_neg.contDiffOn
    fun y (hy : y ∈ Set.Icc 0 δ) => ⟨by linarith [hy.2, hδ_lt], by linarith [hy.1, hδ_lt]⟩)
    (ContDiffAt.comp (0 : ℝ) (by simpa using hg_at0) contDiff_neg.contDiffAt) N
  refine ⟨max C₁ C₂, le_trans hC₁_nn (le_max_left _ _), fun t ht => ?_⟩
  rcases le_total 0 t with ht0 | ht0
  · rw [heval_eq t, abs_of_nonneg ht0]; exact (hC₁ t ⟨ht0, ht.2⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht0 _))
  · set y := -t
    have hsum_neg : ∑ j ∈ Finset.range (N + 1), (iteratedDeriv j g_neg 0 / (j.factorial : ℂ)) *
        (y : ℂ) ^ j = (logTruncPoly W N).eval (t : ℂ) := by
      rw [heval_eq t]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [show g_neg = (fun u => logRemainder W (-u)) from rfl,
        iteratedDeriv_comp_neg j (logRemainder W) 0, neg_zero, Complex.real_smul,
        Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, logTaylorCoeff,
        ← show (-1 : ℂ) ^ j * (y : ℂ) ^ j = (t : ℂ) ^ j by
          rw [← mul_pow]; congr 1; simp only [y]; push_cast; ring]; ring
    have hrem := hC₂ y ⟨by linarith, by linarith [ht.1]⟩
    rw [hsum_neg, show g_neg y = logRemainder W t by simp [g_neg, y],
      show y = |t| from (abs_of_nonpos ht0).symm] at hrem
    exact hrem.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (abs_nonneg t) _))

/-! ### Section 4: Polynomial Power Stabilization and Expansion Coefficients -/

private lemma logTruncPoly_coeff_lt (W : DirectedWalk) (N j : ℕ) (hj : j < 3) :
    (logTruncPoly W N).coeff j = 0 := by
  rw [logTruncPoly_coeff]; refine Finset.sum_eq_zero fun i hi => ?_
  have := (Finset.mem_Icc.mp hi).1; simp [show j ≠ i by omega]

private lemma logTruncPoly_coeff_eq_of_le (W : DirectedWalk) {N₁ N₂ j : ℕ}
    (h₁ : j ≤ N₁) (h₂ : j ≤ N₂) : (logTruncPoly W N₁).coeff j = (logTruncPoly W N₂).coeff j := by
  simp only [logTruncPoly_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hj3 : 3 ≤ j
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_Icc.mpr ⟨hj3, h₁⟩) (fun i _ hij => by
        simp [Ne.symm hij]), Finset.sum_eq_single_of_mem j (Finset.mem_Icc.mpr ⟨hj3, h₂⟩)
        (fun i _ hij => by simp [Ne.symm hij])]
  · have hz : ∀ N, ∑ i ∈ Finset.Icc 3 N, (if j = i then logTaylorCoeff W i else 0) = 0 :=
      fun N => Finset.sum_eq_zero fun i hi => by
        have := (Finset.mem_Icc.mp hi).1; simp [show j ≠ i by omega]
    rw [hz N₁, hz N₂]

private lemma logTruncPoly_natDegree_le (W : DirectedWalk) (N : ℕ) :
    (logTruncPoly W N).natDegree ≤ N :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hi =>
    le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Finset.mem_Icc.mp hi).2

private lemma logTruncPoly_pow_coeff_eq_zero_of_lt (W : DirectedWalk) (N m d : ℕ)
    (hd : d < 3 * m) : ((logTruncPoly W N) ^ m).coeff d = 0 := by
  induction m generalizing d with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
    rcases lt_or_ge p.1 (3 * m) with hp1 | hp1
    · rw [ih p.1 hp1, zero_mul]
    · rw [logTruncPoly_coeff_lt W N p.2 (by omega), mul_zero]

private lemma logTruncPoly_pow_coeff_stabilizes (W : DirectedWalk) :
    ∀ (m : ℕ) {N₁ N₂ d : ℕ}, (m = 0 ∨ d - 3 * m + 3 ≤ N₁ ∧ d - 3 * m + 3 ≤ N₂) →
      ((logTruncPoly W N₁) ^ m).coeff d = ((logTruncPoly W N₂) ^ m).coeff d
  | 0, _, _, _, _ => by simp
  | m + 1, N₁, N₂, d, h => by
    rcases h.resolve_left (Nat.succ_ne_zero m) with ⟨hN₁, hN₂⟩
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
    rcases lt_or_ge p.1 (3 * m) with hp1 | hp1
    · rw [logTruncPoly_pow_coeff_eq_zero_of_lt W N₁ m p.1 hp1,
        logTruncPoly_pow_coeff_eq_zero_of_lt W N₂ m p.1 hp1, zero_mul, zero_mul]
    · rcases lt_or_ge p.2 3 with hp2 | hp2
      · rw [logTruncPoly_coeff_lt W N₁ p.2 hp2, logTruncPoly_coeff_lt W N₂ p.2 hp2,
          mul_zero, mul_zero]
      · rw [logTruncPoly_pow_coeff_stabilizes W m (N₁ := N₁) (N₂ := N₂) (d := p.1)
            (Or.inr ⟨by omega, by omega⟩),
          logTruncPoly_coeff_eq_of_le W (N₁ := N₁) (N₂ := N₂) (by omega) (by omega)]

private noncomputable def expansionCoeffComplex (W : DirectedWalk) (k : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (2 * k + 1), (((logTruncPoly W (2 * k + 2)) ^ m).coeff (2 * m + 2 * k) /
    ((m.factorial : ℂ) * ((2 * saddleQuadConst W : ℝ) : ℂ) ^ (m + k))) *
      (stdGaussMoment (2 * m + 2 * k) : ℂ)

private noncomputable def expansionCoeff (W : DirectedWalk) (k : ℕ) : ℝ :=
  (expansionCoeffComplex W k).re

private lemma expansionCoeff_zero (W : DirectedWalk) : expansionCoeff W 0 = 1 := by
  simp [expansionCoeff, expansionCoeffComplex, stdGaussMoment_zero]

/-! ### Section 5: Outer/Inner Error Bounds and All-Orders Expansion -/

private lemma outer_integral_isBigO (W : DirectedWalk) (haper : W.IsAperiodic)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < Real.pi) (K : ℕ) :
    (fun n : ℕ => (Real.sqrt (2 * saddleQuadConst W * n) : ℂ) *
      ((∫ t in (-Real.pi)..(-δ), (circleRatio W t) ^ n) + ∫ t in δ..Real.pi, (circleRatio W t) ^ n))
      =O[Filter.atTop] (fun n : ℕ => ((n : ℝ) ^ K)⁻¹) := by
  set τ := W.structuralConst; have hτ := W.structuralConst_pos
  have hPτ := W.evalPReal_pos hτ; have ha₀ := saddleQuadConst_pos W
  set K_set : Set ℝ := Set.Icc (-Real.pi) (-δ) ∪ Set.Icc δ Real.pi
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    (isCompact_Icc.union isCompact_Icc : IsCompact K_set).exists_isMaxOn
      ⟨δ, Or.inr ⟨le_rfl, hδ_lt.le⟩⟩ (contDiff_circleRatio W).continuous.norm.continuousOn
  set θ := ‖circleRatio W t₀‖; have hθ_nn : 0 ≤ θ := norm_nonneg _
  have hθ_lt : θ < 1 := by
    have ht₀_abs_pos : 0 < |t₀| := abs_pos.mpr fun h0 => by
      rcases ht₀_mem with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
    have ht₀_abs_le : |t₀| ≤ Real.pi := abs_le.mpr
      (by rcases ht₀_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩)
    have hnot : ∀ k : ℤ, t₀ ≠ 2 * Real.pi * k := fun k hk => by
      have hk_ne : k ≠ 0 := fun h0 => by
        rw [h0, Int.cast_zero, mul_zero] at hk; rw [hk, abs_zero] at ht₀_abs_pos
        exact lt_irrefl 0 ht₀_abs_pos
      have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
      rw [hk, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos] at ht₀_abs_le
      nlinarith [Real.pi_pos]
    simp only [θ, circleRatio, norm_div, Complex.norm_real, Real.norm_of_nonneg hPτ.le]
    exact (div_lt_one hPτ).mpr (W.norm_evalP_lt_of_aperiodic haper hτ hnot)
  have hdom := isBigO_inv_pow_of_tendsto K (u := fun n : ℕ => (n : ℝ) * θ ^ n) <|
    (tendsto_pow_const_mul_const_pow_of_lt_one (K + 1) hθ_nn hθ_lt).congr fun n => by
      rw [Real.norm_of_nonneg (mul_nonneg n.cast_nonneg (pow_nonneg hθ_nn n)),
        pow_add, pow_one, mul_assoc]
  refine (Asymptotics.isBigO_iff.mpr
    ⟨2 * (Real.pi - δ) * Real.sqrt (2 * saddleQuadConst W), ?_⟩).trans hdom
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hint_bd : ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ K_set →
      ‖∫ t in a..b, (circleRatio W t) ^ n‖ ≤ (b - a) * θ ^ n := fun a b hab hsub => by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun t => (circleRatio W t) ^ n) (C := θ ^ n) fun t ht => by
        rw [Set.uIoc_of_le hab] at ht; rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (ht₀_max (hsub ⟨ht.1.le, ht.2⟩)) n
    rwa [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] at hle
  have hsq_le : Real.sqrt (2 * saddleQuadConst W * n) ≤ Real.sqrt (2 * saddleQuadConst W) * n := by
    rw [Real.sqrt_mul (mul_nonneg zero_le_two ha₀.le)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n)]⟩) (Real.sqrt_nonneg _)
  rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (mul_nonneg n.cast_nonneg (pow_nonneg hθ_nn n))]
  have hsum_bd : ‖(∫ t in (-Real.pi)..(-δ), (circleRatio W t) ^ n) +
      ∫ t in δ..Real.pi, (circleRatio W t) ^ n‖ ≤ 2 * ((Real.pi - δ) * θ ^ n) := by
    have h1 := hint_bd (-Real.pi) (-δ) (by linarith) Set.subset_union_left
    have h2 := hint_bd δ Real.pi hδ_lt.le Set.subset_union_right
    exact (norm_add_le _ _).trans (by linarith)
  exact (mul_le_mul hsq_le hsum_bd (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) n.cast_nonneg)).trans_eq (by ring)

private lemma scaled_gaussian_dominated_isBigO (W : DirectedWalk) (K r m : ℕ) {δ C : ℝ}
    (hδ_pos : 0 < δ) (hC : 0 ≤ C) (hmk : m + K ≤ r) (G : ℕ → ℝ → ℂ)
    (hpt : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Icc (-δ) δ, ‖G n t‖ ≤
      (n : ℝ) ^ m * C * (t ^ 2) ^ r * Real.exp (-(n : ℝ) * (saddleQuadConst W / 2) * t ^ 2)) :
    (fun n : ℕ => (Real.sqrt (2 * saddleQuadConst W * n) : ℂ) * ∫ t in (-δ)..δ, G n t)
      =O[Filter.atTop] (fun n : ℕ => ((n : ℝ) ^ K)⁻¹) := by
  set a₀ := saddleQuadConst W; have ha₀ := saddleQuadConst_pos W
  refine Asymptotics.isBigO_iff.mpr
    ⟨C / (2 * a₀) ^ r * ∫ s : ℝ, s ^ (2 * r) * Real.exp (-s ^ 2 / 4), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hint_le : ‖∫ t in (-δ)..δ, G n t‖ ≤ ∫ t in (-δ)..δ, (n : ℝ) ^ m * C * (t ^ 2) ^ r *
      Real.exp (-(n : ℝ) * (a₀ / 2) * t ^ 2) :=
    intervalIntegral.norm_integral_le_of_norm_le (by linarith : -δ ≤ δ)
      (Filter.Eventually.of_forall fun t ht => hpt n hn t ⟨ht.1.le, ht.2⟩)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (by positivity) K))]
  exact (mul_le_mul_of_nonneg_left hint_le (Real.sqrt_nonneg _)).trans
    (scaled_gaussian_pow_integral_le ha₀ hδ_pos hC r m K n hn hmk)

private lemma inner_error_exp_taylor_isBigO (W : DirectedWalk) (K : ℕ) {δ C_R : ℝ}
    (hδ_pos : 0 < δ) (hδ_one : δ ≤ 1) (hC_R : 0 ≤ C_R)
    (hR_bound : ∀ t ∈ Set.Icc (-δ) δ,
      ‖logRemainder W t - (logTruncPoly W (2 * K + 2)).eval (t : ℂ)‖ ≤ C_R * |t| ^ (2 * K + 3))
    (hT_quad : ∀ t ∈ Set.Icc (-δ) δ,
      ‖(logTruncPoly W (2 * K + 2)).eval (t : ℂ)‖ ≤ (saddleQuadConst W / 4) * t ^ 2)
    (hR_quad : ∀ t ∈ Set.Icc (-δ) δ, ‖logRemainder W t -
      (logTruncPoly W (2 * K + 2)).eval (t : ℂ)‖ ≤ (saddleQuadConst W / 4) * t ^ 2) :
    (fun n : ℕ => (Real.sqrt (2 * saddleQuadConst W * n) : ℂ) * ∫ t in (-δ)..δ,
      Complex.exp (-((n : ℂ) * (saddleQuadConst W : ℂ) * (t : ℂ) ^ 2)) *
        (Complex.exp ((n : ℂ) * logRemainder W t) -
          Complex.exp ((n : ℂ) * (logTruncPoly W (2 * K + 2)).eval (t : ℂ))))
      =O[Filter.atTop] (fun n : ℕ => ((n : ℝ) ^ K)⁻¹) := by
  set a₀ := saddleQuadConst W
  refine scaled_gaussian_dominated_isBigO W K (K + 1) 1 hδ_pos hC_R (by omega) _ fun n hn t ht => ?_
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set T := (logTruncPoly W (2 * K + 2)).eval (t : ℂ); set R := logRemainder W t - T
  rw [show logRemainder W t = T + R by simp [R], mul_add, Complex.exp_add,
    show Complex.exp ((n : ℂ) * T) * Complex.exp ((n : ℂ) * R) - Complex.exp ((n : ℂ) * T) =
      Complex.exp ((n : ℂ) * T) * (Complex.exp ((n : ℂ) * R) - 1) by ring,
    norm_mul, norm_mul, norm_exp_neg_quad]
  have hnorm_T : ‖Complex.exp ((n : ℂ) * T)‖ ≤ Real.exp (n * (a₀ / 4) * t ^ 2) := by
    rw [Complex.norm_exp, Real.exp_le_exp, show ((n : ℂ) * T).re = n * T.re by
      simp [Complex.mul_re]]
    linarith [mul_le_mul_of_nonneg_left ((Complex.re_le_norm T).trans (hT_quad t ht)) hn_pos.le]
  have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp ((n : ℂ) * R) 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one, norm_mul, Complex.norm_natCast] at h1
  have ht_pow : |t| ^ (2 * K + 3) ≤ (t ^ 2) ^ (K + 1) := by
    rw [show 2 * K + 3 = 1 + 2 * (K + 1) by ring, pow_add, pow_one, pow_mul, sq_abs]
    exact mul_le_of_le_one_left (pow_nonneg (sq_nonneg t) _) ((abs_le.mpr ht).trans hδ_one)
  have hR1 : (n : ℝ) * ‖R‖ ≤ (n : ℝ) ^ 1 * C_R * (t ^ 2) ^ (K + 1) := by
    rw [pow_one, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hR_bound t ht) hn_pos.le).trans (by gcongr)
  have hR_exp : Real.exp (n * ‖R‖) ≤ Real.exp (n * (a₀ / 4) * t ^ 2) := by
    rw [Real.exp_le_exp]; linarith [mul_le_mul_of_nonneg_left (hR_quad t ht) hn_pos.le]
  have hexp : Real.exp (-(n : ℝ) * a₀ * t ^ 2) * (Real.exp (n * (a₀ / 4) * t ^ 2) *
      Real.exp (n * (a₀ / 4) * t ^ 2)) = Real.exp (-(n : ℝ) * (a₀ / 2) * t ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hnorm_T (h1.trans (mul_le_mul hR1 hR_exp
    (Real.exp_pos _).le (by positivity))) (norm_nonneg _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq
    (by linear_combination (n : ℝ) ^ 1 * C_R * (t ^ 2) ^ (K + 1) * hexp)

private lemma inner_error_exp_trunc_isBigO (W : DirectedWalk) (K : ℕ) {δ C_T : ℝ}
    (hδ_pos : 0 < δ) (hC_T : 0 ≤ C_T)
    (hT_bound : ∀ t ∈ Set.Icc (-δ) δ,
      ‖(logTruncPoly W (2 * K + 2)).eval (t : ℂ)‖ ≤ C_T * |t| ^ 3)
    (hT_quad : ∀ t ∈ Set.Icc (-δ) δ,
      ‖(logTruncPoly W (2 * K + 2)).eval (t : ℂ)‖ ≤ (saddleQuadConst W / 4) * t ^ 2) :
    (fun n : ℕ => (Real.sqrt (2 * saddleQuadConst W * n) : ℂ) * ∫ t in (-δ)..δ,
      Complex.exp (-((n : ℂ) * (saddleQuadConst W : ℂ) * (t : ℂ) ^ 2)) *
        (Complex.exp ((n : ℂ) * (logTruncPoly W (2 * K + 2)).eval (t : ℂ)) -
          ∑ m ∈ Finset.range (2 * K + 2),
            ((n : ℂ) * (logTruncPoly W (2 * K + 2)).eval (t : ℂ)) ^ m / (m.factorial : ℂ)))
      =O[Filter.atTop] (fun n : ℕ => ((n : ℝ) ^ K)⁻¹) := by
  set a₀ := saddleQuadConst W; have ha₀ := saddleQuadConst_pos W; set M := 2 * K + 2
  refine scaled_gaussian_dominated_isBigO W K (3 * K + 3) M hδ_pos (pow_nonneg hC_T M)
    (by simp only [M]; omega) _ fun n hn t ht => ?_
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set T := (logTruncPoly W M).eval (t : ℂ); rw [norm_mul, norm_exp_neg_quad]
  have htrunc := Complex.norm_exp_sub_sum_le_norm_mul_exp ((n : ℂ) * T) M
  rw [norm_mul, Complex.norm_natCast] at htrunc
  have ht_pow : (|t| ^ 3) ^ M = (t ^ 2) ^ (3 * K + 3) := by
    rw [← pow_mul, show 3 * M = 2 * (3 * K + 3) by simp only [M]; ring, pow_mul, sq_abs]
  have hpow_le : ((n : ℝ) * ‖T‖) ^ M ≤ (n : ℝ) ^ M * C_T ^ M * (t ^ 2) ^ (3 * K + 3) := by
    rw [mul_pow, ← ht_pow, mul_assoc, ← mul_pow C_T]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg T) (hT_bound t ht) M)
      (pow_nonneg hn_pos.le M)
  have hexp_le : Real.exp (n * ‖T‖) ≤ Real.exp (n * (a₀ / 2) * t ^ 2) := by
    rw [Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (hT_quad t ht) hn_pos.le,
      mul_nonneg hn_pos.le (mul_nonneg ha₀.le (sq_nonneg t))]
  have hexp : Real.exp (-(n : ℝ) * a₀ * t ^ 2) * Real.exp (n * (a₀ / 2) * t ^ 2) =
      Real.exp (-(n : ℝ) * (a₀ / 2) * t ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  exact (mul_le_mul_of_nonneg_left (htrunc.trans (mul_le_mul hpow_le hexp_le
    (Real.exp_pos _).le (by positivity))) (Real.exp_pos _).le).trans_eq
    (by linear_combination (n : ℝ) ^ M * C_T ^ M * (t ^ 2) ^ (3 * K + 3) * hexp)

private lemma inner_poly_integral_eq_sum (W : DirectedWalk) (K n : ℕ) (hn : 1 ≤ n) {δ : ℝ} :
    (1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
      ((Real.sqrt (2 * saddleQuadConst W * n) : ℂ) * ∫ t in (-δ)..δ,
        Complex.exp (-((n : ℂ) * (saddleQuadConst W : ℂ) * (t : ℂ) ^ 2)) *
          ∑ m ∈ Finset.range (2 * K + 2),
            ((n : ℂ) * (logTruncPoly W (2 * K + 2)).eval (t : ℂ)) ^ m / (m.factorial : ℂ)) =
      ∑ m ∈ Finset.range (2 * K + 2), ∑ d ∈ Finset.range ((2 * K + 2) * (2 * K + 2) + 1),
        ((1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
          (((logTruncPoly W (2 * K + 2)) ^ m).coeff d / (m.factorial : ℂ))) *
        (((n : ℂ) ^ m * (Real.sqrt (2 * saddleQuadConst W * n) : ℂ)⁻¹ ^ d) *
          ∫ s in (-(δ * Real.sqrt (2 * saddleQuadConst W * n)))..
            (δ * Real.sqrt (2 * saddleQuadConst W * n)),
            (s : ℂ) ^ d * Complex.exp (-((s : ℂ) ^ 2 / 2))) := by
  set a₀ := saddleQuadConst W; have ha₀ := saddleQuadConst_pos W
  set σ := Real.sqrt (2 * a₀ * n); have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos; set N := 2 * K + 2; set D := N * N + 1
  have hterm_eq : ∀ t : ℝ, Complex.exp (-((n : ℂ) * (a₀ : ℂ) * (t : ℂ) ^ 2)) *
        ∑ m ∈ Finset.range N, ((n : ℂ) * (logTruncPoly W N).eval (t : ℂ)) ^ m / (m.factorial : ℂ) =
      ∑ m ∈ Finset.range N, ∑ d ∈ Finset.range D,
        ((((logTruncPoly W N) ^ m).coeff d / (m.factorial : ℂ)) * (n : ℂ) ^ m) *
          ((t : ℂ) ^ d * Complex.exp (-((n : ℂ) * (a₀ : ℂ) * (t : ℂ) ^ 2))) := fun t => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg_lt : ((logTruncPoly W N) ^ m).natDegree < D := Nat.lt_succ_of_le <|
      (Polynomial.natDegree_pow_le_of_le m (logTruncPoly_natDegree_le W N)).trans
        (Nat.mul_le_mul_right N (Finset.mem_range.mp hm).le)
    rw [mul_pow, ← Polynomial.eval_pow, Polynomial.eval_eq_sum_range' hdeg_lt,
      Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  simp_rw [hterm_eq]
  have hint_d : ∀ m d : ℕ, IntervalIntegrable (fun t : ℝ =>
      ((((logTruncPoly W N) ^ m).coeff d / (m.factorial : ℂ)) * (n : ℂ) ^ m) * ((t : ℂ) ^ d *
        Complex.exp (-((n : ℂ) * (a₀ : ℂ) * (t : ℂ) ^ 2)))) MeasureTheory.volume (-δ) δ :=
    fun m d => Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral_finset_sum_c _ _ (fun m _ =>
    intervalIntegrable_finset_sum_c _ _ fun d _ => hint_d m d), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intervalIntegral_finset_sum_c _ _ (fun d _ => hint_d m d), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_; rw [intervalIntegral.integral_const_mul]
  have hsubst := intervalIntegral.integral_comp_div
    (f := fun t : ℝ => (t : ℂ) ^ d * Complex.exp (-((n : ℂ) * (a₀ : ℂ) * (t : ℂ) ^ 2)))
    (a := -(δ * σ)) (b := δ * σ) hσ_ne
  rw [neg_div, mul_div_cancel_right₀ δ hσ_ne, Complex.real_smul] at hsubst
  have hσ2 : (σ : ℂ) ^ 2 = 2 * (a₀ : ℂ) * n := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2 * a₀ * n)
  have hna_ne : (n : ℂ) * (a₀ : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Complex.ofReal_ne_zero.mpr ha₀.ne')
  have heq_fn : (fun s : ℝ => ((s / σ : ℝ) : ℂ) ^ d *
        Complex.exp (-((n : ℂ) * (a₀ : ℂ) * ((s / σ : ℝ) : ℂ) ^ 2))) =
      fun s : ℝ => (σ : ℂ)⁻¹ ^ d * ((s : ℂ) ^ d * Complex.exp (-((s : ℂ) ^ 2 / 2))) := by
    ext s; rw [Complex.ofReal_div, div_pow, div_pow, hσ2, show -((n : ℂ) * (a₀ : ℂ) *
      ((s : ℂ) ^ 2 / (2 * (a₀ : ℂ) * n))) = -(((n : ℂ) * (a₀ : ℂ)) / ((n : ℂ) * (a₀ : ℂ)) *
        ((s : ℂ) ^ 2 / 2)) by ring, div_self hna_ne, one_mul, div_eq_mul_inv, ← inv_pow]; ring
  rw [heq_fn, intervalIntegral.integral_const_mul] at hsubst
  rw [show (1 / (Real.sqrt (2 * Real.pi) : ℂ)) * ((σ : ℂ) * ((((logTruncPoly W N) ^ m).coeff d /
      (m.factorial : ℂ)) * (n : ℂ) ^ m * ∫ x in (-δ)..δ, (x : ℂ) ^ d *
        Complex.exp (-((n : ℂ) * (a₀ : ℂ) * (x : ℂ) ^ 2)))) =
      ((1 / (Real.sqrt (2 * Real.pi) : ℂ)) * (((logTruncPoly W N) ^ m).coeff d /
        (m.factorial : ℂ))) * ((n : ℂ) ^ m * ((σ : ℂ) * ∫ x in (-δ)..δ, (x : ℂ) ^ d *
          Complex.exp (-((n : ℂ) * (a₀ : ℂ) * (x : ℂ) ^ 2)))) by ring, ← hsubst]; ring

private lemma inner_poly_expansion_isBigO (W : DirectedWalk) (K : ℕ) {δ : ℝ} (hδ_pos : 0 < δ) :
    (fun n : ℕ => (1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
      ((Real.sqrt (2 * saddleQuadConst W * n) : ℂ) * ∫ t in (-δ)..δ,
        Complex.exp (-((n : ℂ) * (saddleQuadConst W : ℂ) * (t : ℂ) ^ 2)) *
          ∑ m ∈ Finset.range (2 * K + 2),
            ((n : ℂ) * (logTruncPoly W (2 * K + 2)).eval (t : ℂ)) ^ m / (m.factorial : ℂ)) -
      ∑ k ∈ Finset.range K, expansionCoeffComplex W k / (n : ℂ) ^ k)
      =O[Filter.atTop] (fun n : ℕ => ((n : ℝ) ^ K)⁻¹) := by
  set a₀ := saddleQuadConst W; have ha₀ := saddleQuadConst_pos W
  set N := 2 * K + 2; set D := N * N + 1
  let F_int : ℕ → ℕ → ℕ → ℂ := fun m d n => ((1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
    (((logTruncPoly W N) ^ m).coeff d / (m.factorial : ℂ))) * (((n : ℂ) ^ m *
    (Real.sqrt (2 * a₀ * n) : ℂ)⁻¹ ^ d) * ∫ s in (-(δ * Real.sqrt (2 * a₀ * n)))..
      (δ * Real.sqrt (2 * a₀ * n)), (s : ℂ) ^ d * Complex.exp (-((s : ℂ) ^ 2 / 2)))
  let F_full : ℕ → ℕ → ℕ → ℂ := fun m d n => ((1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
    (((logTruncPoly W N) ^ m).coeff d / (m.factorial : ℂ))) * (((n : ℂ) ^ m *
    (Real.sqrt (2 * a₀ * n) : ℂ)⁻¹ ^ d) * ∫ s : ℝ, (s : ℂ) ^ d * Complex.exp (-((s : ℂ) ^ 2 / 2)))
  have htail_sum : (fun n : ℕ => ∑ m ∈ Finset.range N, ∑ d ∈ Finset.range D, F_int m d n -
        ∑ m ∈ Finset.range N, ∑ d ∈ Finset.range D, F_full m d n) =O[Filter.atTop]
      (fun n : ℕ => ((n : ℝ) ^ K)⁻¹) :=
    (Asymptotics.IsBigO.sum (s := Finset.range N ×ˢ Finset.range D)
      (A := fun p n => F_int p.1 p.2 n - F_full p.1 p.2 n) fun p _ =>
      ((integral_sub_interval_pow_exp_isBigO p.1 p.2 K ha₀ hδ_pos).const_mul_left
        (-((1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
          (((logTruncPoly W N) ^ p.1).coeff p.2 / (p.1.factorial : ℂ))))).congr_left
        fun n => by simp only [F_int, F_full]; ring).congr_left
      fun n => by simp [Finset.sum_product, Finset.sum_sub_distrib]
  have hF_full_eval : ∀ (m d n : ℕ), 1 ≤ n → F_full m d n = (((logTruncPoly W N) ^ m).coeff d /
      (m.factorial : ℂ)) * ((n : ℂ) ^ m * (Real.sqrt (2 * a₀ * n) : ℂ)⁻¹ ^ d) *
      (stdGaussMoment d : ℂ) := fun m d n _ => by
    have hint_real : ∫ s : ℝ, (s : ℂ) ^ d * Complex.exp (-((s : ℂ) ^ 2 / 2)) =
        ((∫ s : ℝ, s ^ d * Real.exp (-s ^ 2 / 2) : ℝ) : ℂ) := by
      simp_rw [complex_pow_exp_eq_ofReal]
      exact Complex.ofRealCLM.integral_comp_comm ((integrable_pow_mul_exp_neg_sq d
        (by norm_num : (0 : ℝ) < 1 / 2)).congr (Filter.Eventually.of_forall fun s => by
          dsimp only; congr 2; ring))
    simp only [F_full, hint_real, stdGaussMoment]; push_cast; ring
  have hσ_even : ∀ r n : ℕ, (Real.sqrt (2 * a₀ * n) : ℂ)⁻¹ ^ (r + r) =
      ((2 * a₀ : ℝ) : ℂ)⁻¹ ^ r * (n : ℂ)⁻¹ ^ r := fun r n => by
    have hsq_r : (Real.sqrt (2 * a₀ * n) : ℂ) ^ 2 = ((2 * a₀ : ℝ) : ℂ) * n := by
      exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2 * a₀ * n)
    rw [show r + r = 2 * r by ring, pow_mul, inv_pow, hsq_r, mul_inv, mul_pow]
  have hn_pow : ∀ m k n : ℕ, 1 ≤ n →
      (n : ℂ) ^ m * (((2 * a₀ : ℝ) : ℂ)⁻¹ ^ (m + k) * (n : ℂ)⁻¹ ^ (m + k)) =
        ((2 * a₀ : ℝ) : ℂ)⁻¹ ^ (m + k) * (n : ℂ)⁻¹ ^ k := fun m k n hn => by
    rw [pow_add (n : ℂ)⁻¹ m k, inv_pow, inv_pow, inv_pow]
    field_simp [(Nat.cast_ne_zero.mpr (by omega : n ≠ 0) : (n : ℂ) ≠ 0)]
  let isKept : ℕ × ℕ → Prop := fun p => Even p.2 ∧ 3 * p.1 ≤ p.2 ∧ p.2 / 2 - p.1 < K
  have hdisc : ∀ p ∈ Finset.range N ×ˢ Finset.range D, ¬ isKept p →
      (fun n : ℕ => F_full p.1 p.2 n) =O[Filter.atTop] (fun n : ℕ => ((n : ℝ) ^ K)⁻¹) := by
    rintro ⟨m, d⟩ _ hnot
    by_cases hev : Even d
    · by_cases h3m : 3 * m ≤ d
      · have hk_ge : K ≤ d / 2 - m := not_lt.mp fun hlt => hnot ⟨hev, h3m, hlt⟩
        rcases hev with ⟨r, rfl⟩; rw [show (r + r) / 2 = r by omega] at hk_ge
        set k := r - m; have hr_eq : r = m + k := by omega
        refine Asymptotics.isBigO_iff.mpr
          ⟨‖((logTruncPoly W N) ^ m).coeff (r + r) / (m.factorial : ℂ) *
            ((2 * a₀ : ℝ) : ℂ)⁻¹ ^ r * (stdGaussMoment (r + r) : ℂ)‖, ?_⟩
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        rw [hF_full_eval m (r + r) n hn, hσ_even r n, hr_eq, hn_pow m k n hn,
          ← mul_assoc _ (((2 * a₀ : ℝ) : ℂ)⁻¹ ^ (m + k)), mul_right_comm _ ((n : ℂ)⁻¹ ^ k),
          norm_mul, norm_pow, norm_inv, Complex.norm_natCast,
          Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hn_pos.le K)), ← inv_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (inv_nonneg.mpr hn_pos.le)
          (inv_le_one_of_one_le₀ (by exact_mod_cast hn)) hk_ge) (norm_nonneg _)
      · exact Asymptotics.isBigO_iff.mpr ⟨0, Filter.eventually_ge_atTop 1 |>.mono fun n hn => by
          rw [hF_full_eval m d n hn, logTruncPoly_pow_coeff_eq_zero_of_lt W N m d (not_le.mp h3m)]
          simp⟩
    · exact Asymptotics.isBigO_iff.mpr ⟨0, Filter.eventually_ge_atTop 1 |>.mono fun n hn => by
        rw [hF_full_eval m d n hn, stdGaussMoment_odd (Nat.not_even_iff_odd.mp hev)]; simp⟩
  have hkept_eq : ∀ n : ℕ, 1 ≤ n →
      ∑ p ∈ (Finset.range N ×ˢ Finset.range D).filter isKept, F_full p.1 p.2 n =
      ∑ k ∈ Finset.range K, expansionCoeffComplex W k / (n : ℂ) ^ k := by
    intro n hn
    classical
    simp_rw [expansionCoeffComplex, Finset.sum_div]
    rw [Finset.sum_sigma' (Finset.range K) (fun k => Finset.range (2 * k + 1))]
    refine Finset.sum_bij (fun p _ => ⟨p.2 / 2 - p.1, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨m, d⟩ hp; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_sigma, isKept] at hp ⊢; rcases hp with ⟨_, ⟨r, rfl⟩, h3m, hk⟩; omega
    · rintro ⟨m₁, d₁⟩ hp₁ ⟨m₂, d₂⟩ hp₂ h; simp only [Finset.mem_filter, isKept] at hp₁ hp₂
      have hm : m₁ = m₂ := by simpa using congrArg Sigma.snd h
      have hk : d₁ / 2 - m₁ = d₂ / 2 - m₂ := congrArg Sigma.fst h
      rcases hp₁.2.1 with ⟨r₁, rfl⟩; rcases hp₂.2.1 with ⟨r₂, rfl⟩; exact Prod.ext hm (by omega)
    · rintro ⟨k, m⟩ hk; simp only [Finset.mem_sigma, Finset.mem_range] at hk
      refine ⟨(m, 2 * m + 2 * k), ?_, by dsimp only; rw [show (2 * m + 2 * k) / 2 - m = k by omega]⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, isKept]
      have hNK : 6 * K ≤ N * N := by simp only [N]; nlinarith
      exact ⟨⟨by omega, by omega⟩, ⟨m + k, by ring⟩, by omega, by omega⟩
    · rintro ⟨m, d⟩ hp; simp only [Finset.mem_filter, isKept] at hp
      rcases hp with ⟨_, ⟨r, rfl⟩, h3m, hk⟩; set k := r - m; have hr_eq : r = m + k := by omega
      have hstab : ((logTruncPoly W N) ^ m).coeff (2 * m + 2 * k) =
          ((logTruncPoly W (2 * k + 2)) ^ m).coeff (2 * m + 2 * k) :=
        logTruncPoly_pow_coeff_stabilizes W m
          (if hm0 : m = 0 then Or.inl hm0 else Or.inr ⟨by simp only [N]; omega, by omega⟩)
      rw [show (r + r) / 2 - m = k by omega, hF_full_eval m (r + r) n hn, hr_eq,
        show m + k + (m + k) = 2 * m + 2 * k by ring, hstab,
        show 2 * m + 2 * k = (m + k) + (m + k) by ring, hσ_even (m + k) n,
        show (m + k) + (m + k) = 2 * m + 2 * k by ring, hn_pow m k n hn, inv_pow]; ring
  have hfull_diff : (fun n : ℕ => ∑ m ∈ Finset.range N, ∑ d ∈ Finset.range D, F_full m d n -
        ∑ k ∈ Finset.range K, expansionCoeffComplex W k / (n : ℂ) ^ k) =O[Filter.atTop]
      (fun n : ℕ => ((n : ℝ) ^ K)⁻¹) := by
    refine (Asymptotics.IsBigO.sum (s := (Finset.range N ×ˢ Finset.range D).filter fun p =>
        ¬ isKept p) (A := fun p n => F_full p.1 p.2 n) fun p hp =>
        hdisc p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2).congr'
      ?_ Filter.EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    classical
    rw [Finset.sum_apply, ← Finset.sum_product (Finset.range N) (Finset.range D)
        (fun p => F_full p.1 p.2 n), ← Finset.sum_filter_add_sum_filter_not
        (Finset.range N ×ˢ Finset.range D) isKept (fun p => F_full p.1 p.2 n), hkept_eq n hn]; ring
  refine (htail_sum.add hfull_diff).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [inner_poly_integral_eq_sum W K n hn]; dsimp only [F_int, F_full]; ring

private lemma bridgeCount_re_eq (W : DirectedWalk) (n : ℕ) (hn : 1 ≤ n) :
    (W.unboundedBridgeCount n : ℝ) * Real.sqrt (2 * Real.pi * n) /
        (W.evalPReal W.structuralConst) ^ n =
      W.bridgeAsymptoticConst * ((1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
        ((Real.sqrt (2 * saddleQuadConst W * n) : ℂ) *
          ∫ t in (-Real.pi)..Real.pi, (circleRatio W t) ^ n)).re := by
  set τ := W.structuralConst; have hτ := W.structuralConst_pos
  set Pτ := W.evalPReal τ; have hPτ := W.evalPReal_pos hτ
  set a₀ := saddleQuadConst W; have ha₀ := saddleQuadConst_pos W
  have hdiv_re : (W.unboundedBridgeCount n : ℝ) / Pτ ^ n =
      (1 / (2 * Real.pi)) * (∫ t in (-Real.pi)..Real.pi, (circleRatio W t) ^ n).re := by
    have hpow_ne : (Pτ : ℂ) ^ n ≠ 0 := pow_ne_zero _ (mod_cast hPτ.ne')
    have hdiv : ((W.unboundedBridgeCount n : ℂ) / (Pτ : ℂ) ^ n) =
        (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-Real.pi)..Real.pi, (circleRatio W t) ^ n := by
      rw [W.unboundedBridgeCount_eq_integral n hτ, show ∫ t in (-Real.pi)..Real.pi,
          (circleRatio W t) ^ n = ((Pτ : ℂ) ^ n)⁻¹ * ∫ t in (-Real.pi)..Real.pi,
            (W.evalP ((W.structuralConst : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) ^ n by
          rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr
            fun t _ => by simp only [circleRatio, div_pow]; ring]; field_simp [hpow_ne]
    have h := congrArg Complex.re hdiv
    rwa [show ((W.unboundedBridgeCount n : ℂ) / (Pτ : ℂ) ^ n) = (((W.unboundedBridgeCount n : ℝ) /
        Pτ ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re, show (1 / (2 * (Real.pi : ℂ))) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h
  have hpref : W.bridgeAsymptoticConst * (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (2 * a₀ * n) =
      Real.sqrt (2 * Real.pi * n) / (2 * Real.pi) := by
    have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * a₀), show W.bridgeAsymptoticConst *
        (1 / Real.sqrt (2 * Real.pi)) * (Real.sqrt (2 * a₀) * Real.sqrt n) =
        (W.bridgeAsymptoticConst * Real.sqrt (2 * a₀)) * (Real.sqrt n / Real.sqrt (2 * Real.pi)) by
        ring, bridgeAsymptoticConst_mul_sqrt_two_mul_saddleQuadConst W, one_mul,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
    field_simp [h2pi_ne]; rw [Real.sq_sqrt (by positivity)]
  rw [show (1 / (Real.sqrt (2 * Real.pi) : ℂ)) = ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) by
      push_cast; rfl, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    show (W.unboundedBridgeCount n : ℝ) * Real.sqrt (2 * Real.pi * n) / Pτ ^ n =
      ((W.unboundedBridgeCount n : ℝ) / Pτ ^ n) * Real.sqrt (2 * Real.pi * n) by ring, hdiv_re,
    ← mul_assoc (1 / Real.sqrt (2 * Real.pi)), ← mul_assoc W.bridgeAsymptoticConst,
    ← mul_assoc W.bridgeAsymptoticConst, hpref]; ring

/-- Theorem 1 (`theo:BaFlaaperunb`, Banderier–Flajolet 2002 Theorem 3): for every aperiodic
directed walk `W`, the weighted count `V_n` of unbounded bridges of length `n` admits a
complete all-orders asymptotic expansion in powers of `1 / n` around `λ₀ P(τ)^n / √(2πn)`
with leading coefficient `a 0 = 1`. -/
theorem theorem_BaFlaaperunb (W : DirectedWalk) (haper : W.IsAperiodic) :
    ∃ a : ℕ → ℝ, a 0 = 1 ∧ ∀ K : ℕ,
      (fun n : ℕ => (W.unboundedBridgeCount n : ℝ) * Real.sqrt (2 * Real.pi * (n : ℝ)) /
        (W.evalPReal W.structuralConst) ^ n - W.bridgeAsymptoticConst *
        ∑ k ∈ Finset.range K, a k / (n : ℝ) ^ k)
      =O[Filter.atTop] (fun n : ℕ => ((n : ℝ) ^ K)⁻¹) := by
  refine ⟨expansionCoeff W, expansionCoeff_zero W, fun K => ?_⟩
  set a₀ := saddleQuadConst W; have ha₀ := saddleQuadConst_pos W; set N := 2 * K + 2
  obtain ⟨δ₀, hδ₀_pos, hδ₀_pi, hprop⟩ := exists_slitPlane_delta W
  obtain ⟨C_R, hC_R_nn, hC_R⟩ := exists_logRemainder_taylor_bound W hδ₀_pos
    (fun t ht => (hprop t ht).2) (half_pos hδ₀_pos) (half_lt_self hδ₀_pos) N
  set C_T : ℝ := ∑ j ∈ Finset.Icc 3 N, ‖logTaylorCoeff W j‖ * (δ₀ / 2) ^ (j - 3)
  have hC_T_nn : 0 ≤ C_T :=
    Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) _)
  set δ := min (δ₀ / 2) (min 1 (min (a₀ / (4 * (C_T + 1))) (a₀ / (4 * (C_R + 1)))))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (lt_min one_pos
    (lt_min (div_pos ha₀ (by linarith)) (div_pos ha₀ (by linarith))))
  have hδ_half : δ ≤ δ₀ / 2 := min_le_left _ _
  have hδ_lt_pi : δ < Real.pi := (hδ_half.trans (half_le_self hδ₀_pos.le)).trans_lt hδ₀_pi
  have hδ_one : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hIcc_sub : Set.Icc (-δ) δ ⊆ Set.Icc (-(δ₀ / 2)) (δ₀ / 2) := fun t ht =>
    ⟨by linarith [ht.1, hδ_half], by linarith [ht.2, hδ_half]⟩
  have hIcc_open : Set.Icc (-δ) δ ⊆ Set.Ioo (-δ₀) δ₀ := fun t ht =>
    ⟨by linarith [(hIcc_sub ht).1], by linarith [(hIcc_sub ht).2]⟩
  have hR_bound : ∀ t ∈ Set.Icc (-δ) δ, ‖logRemainder W t - (logTruncPoly W N).eval (t : ℂ)‖ ≤
      C_R * |t| ^ (2 * K + 3) := fun t ht => hC_R t (hIcc_sub ht)
  have hT_bound : ∀ t ∈ Set.Icc (-δ) δ, ‖(logTruncPoly W N).eval (t : ℂ)‖ ≤ C_T * |t| ^ 3 :=
    fun t ht => by
      rw [logTruncPoly_eval]
      have hsum_bd : ∑ j ∈ Finset.Icc 3 N, ‖logTaylorCoeff W j * (t : ℂ) ^ j‖ ≤
          ∑ j ∈ Finset.Icc 3 N, ‖logTaylorCoeff W j‖ * ((δ₀ / 2) ^ (j - 3) * |t| ^ 3) := by
        refine Finset.sum_le_sum fun j hj => ?_; have hj3 : 3 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, show j = j - 3 + 3 by omega,
          pow_add]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t)
          (abs_le.mpr (hIcc_sub ht)) (j - 3)) (pow_nonneg (abs_nonneg t) 3)) (norm_nonneg _)
      exact (norm_sum_le _ _).trans
        (hsum_bd.trans_eq (by simp only [C_T, Finset.sum_mul, mul_assoc]))
  have hquad_of : ∀ M : ℝ, 0 ≤ M → δ ≤ a₀ / (4 * (M + 1)) →
      ∀ t ∈ Set.Icc (-δ) δ, M * |t| ^ 3 ≤ (a₀ / 4) * t ^ 2 := fun M hM hδM t ht => by
    have hMδ : M * δ ≤ a₀ / 4 :=
      calc M * δ ≤ (M + 1) * (a₀ / (4 * (M + 1))) :=
            mul_le_mul (by linarith) hδM hδ_pos.le (by linarith)
        _ = a₀ / 4 := by field_simp [show M + 1 ≠ 0 by linarith]
    rw [show M * |t| ^ 3 = (M * |t|) * t ^ 2 by rw [← sq_abs t]; ring]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (abs_le.mpr ht) hM).trans hMδ) (sq_nonneg t)
  have hT_quad : ∀ t ∈ Set.Icc (-δ) δ, ‖(logTruncPoly W N).eval (t : ℂ)‖ ≤ (a₀ / 4) * t ^ 2 :=
    fun t ht => (hT_bound t ht).trans (hquad_of C_T hC_T_nn
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) t ht)
  have hR_quad : ∀ t ∈ Set.Icc (-δ) δ,
      ‖logRemainder W t - (logTruncPoly W N).eval (t : ℂ)‖ ≤ (a₀ / 4) * t ^ 2 := fun t ht =>
    (hR_bound t ht).trans <| (mul_le_mul_of_nonneg_left (by
      rw [show 2 * K + 3 = 3 + 2 * K by ring, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) 3)
        (pow_le_one₀ (abs_nonneg t) ((abs_le.mpr ht).trans hδ_one))) hC_R_nn).trans
      (hquad_of C_R hC_R_nn
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) t ht)
  set invSqrt2Pi : ℂ := 1 / (Real.sqrt (2 * Real.pi) : ℂ)
  have htot := (((outer_integral_isBigO W haper hδ_pos hδ_lt_pi K).const_mul_left invSqrt2Pi).add
    ((inner_error_exp_taylor_isBigO W K hδ_pos hδ_one hC_R_nn hR_bound hT_quad
      hR_quad).const_mul_left invSqrt2Pi)).add ((inner_error_exp_trunc_isBigO W K hδ_pos hC_T_nn
        hT_bound hT_quad).const_mul_left invSqrt2Pi) |>.add (inner_poly_expansion_isBigO W K hδ_pos)
  have hZ : (fun n : ℕ => invSqrt2Pi * ((Real.sqrt (2 * a₀ * n) : ℂ) *
      ∫ t in (-Real.pi)..Real.pi, (circleRatio W t) ^ n) -
      ∑ k ∈ Finset.range K, expansionCoeffComplex W k / (n : ℂ) ^ k)
      =O[Filter.atTop] (fun n : ℕ => ((n : ℝ) ^ K)⁻¹) := by
    refine htot.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    have hint_cr : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => (circleRatio W t) ^ n)
        MeasureTheory.volume a b := fun a b =>
      ((contDiff_circleRatio W).continuous.pow n).intervalIntegrable a b
    have hsplit_pi : ∫ t in (-Real.pi)..Real.pi, (circleRatio W t) ^ n =
        (∫ t in (-Real.pi)..(-δ), (circleRatio W t) ^ n) + (∫ t in (-δ)..δ, (circleRatio W t) ^ n) +
          ∫ t in δ..Real.pi, (circleRatio W t) ^ n := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_cr (-Real.pi) δ)
        (hint_cr δ Real.pi), ← intervalIntegral.integral_add_adjacent_intervals
        (hint_cr (-Real.pi) (-δ)) (hint_cr (-δ) δ)]
    let g_e : ℝ → ℂ := fun t => Complex.exp (-((n : ℂ) * (a₀ : ℂ) * (t : ℂ) ^ 2)) *
      Complex.exp ((n : ℂ) * logRemainder W t)
    let T_e : ℝ → ℂ := fun t => Complex.exp (-((n : ℂ) * (a₀ : ℂ) * (t : ℂ) ^ 2)) *
      Complex.exp ((n : ℂ) * (logTruncPoly W N).eval (t : ℂ))
    let P_e : ℝ → ℂ := fun t => Complex.exp (-((n : ℂ) * (a₀ : ℂ) * (t : ℂ) ^ 2)) *
      ∑ m ∈ Finset.range (2 * K + 2),
        ((n : ℂ) * (logTruncPoly W N).eval (t : ℂ)) ^ m / (m.factorial : ℂ)
    have hinner_eq_pt : ∀ t ∈ Set.Icc (-δ) δ, (circleRatio W t) ^ n = g_e t := fun t ht => by
      have hre := (hprop t (hIcc_open ht)).1
      have hne : circleRatio W t ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre; linarith
      rw [← Complex.exp_log hne, ← Complex.exp_nat_mul,
        show (n : ℂ) * Complex.log (circleRatio W t) = -((n : ℂ) * (a₀ : ℂ) * (t : ℂ) ^ 2) +
          (n : ℂ) * logRemainder W t by simp only [logRemainder]; ring, Complex.exp_add]
    have hg_int : IntervalIntegrable g_e MeasureTheory.volume (-δ) δ :=
      (hint_cr (-δ) δ).congr_uIoo fun t ht => by
        rw [Set.uIoo, min_eq_left (by linarith), max_eq_right (by linarith)] at ht
        exact hinner_eq_pt t (Set.Ioo_subset_Icc_self ht)
    have hT_int : IntervalIntegrable T_e MeasureTheory.volume (-δ) δ :=
      (by simp_rw [T_e, logTruncPoly_eval]; fun_prop : Continuous T_e).intervalIntegrable (-δ) δ
    have hP_int : IntervalIntegrable P_e MeasureTheory.volume (-δ) δ :=
      (by simp_rw [P_e, logTruncPoly_eval]; fun_prop : Continuous P_e).intervalIntegrable (-δ) δ
    rw [hsplit_pi, intervalIntegral.integral_congr fun t ht =>
        hinner_eq_pt t (Set.uIcc_of_le (by linarith : -δ ≤ δ) ▸ ht),
      show ∫ t in (-δ)..δ, g_e t = (∫ t in (-δ)..δ, g_e t - T_e t) +
        (∫ t in (-δ)..δ, T_e t - P_e t) + ∫ t in (-δ)..δ, P_e t by
          rw [intervalIntegral.integral_sub hg_int hT_int,
            intervalIntegral.integral_sub hT_int hP_int]; ring]
    simp only [g_e, T_e, P_e, ← mul_sub]; dsimp only [invSqrt2Pi, a₀, N]; ring
  refine ((Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun n => by
      rw [one_mul, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _⟩).trans hZ |>.const_mul_left
    W.bridgeAsymptoticConst).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hsum_re : (∑ k ∈ Finset.range K, expansionCoeffComplex W k / (n : ℂ) ^ k).re =
      ∑ k ∈ Finset.range K, expansionCoeff W k / (n : ℝ) ^ k := by
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (n : ℂ) ^ k = (((n : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re, expansionCoeff]
  rw [Complex.sub_re, mul_sub, hsum_re, ← bridgeCount_re_eq W n hn]

/-- Leading-order Theorem 1 (`theo:BaFlaaperunb`) obtained directly from `K = 1` of the
all-orders asymptotic expansion `theorem_BaFlaaperunb`, matching
`theorem_BaFlaaperunb_leading`. -/
theorem theorem_BaFlaaperunb_leading_of_expansion (W : DirectedWalk) (haper : W.IsAperiodic) :
    Filter.Tendsto (fun n : ℕ => (W.unboundedBridgeCount n : ℝ) *
      Real.sqrt (2 * Real.pi * (n : ℝ)) / (W.evalPReal W.structuralConst) ^ n)
      Filter.atTop (nhds W.bridgeAsymptoticConst) := by
  obtain ⟨a, ha0, hexp⟩ := theorem_BaFlaaperunb W haper; have h1 := hexp 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, div_one, ha0, mul_one,
    pow_one] at h1
  simpa using (h1.trans_tendsto
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).add_const W.bridgeAsymptoticConst

end

end Papers.arxiv_2506_02982
