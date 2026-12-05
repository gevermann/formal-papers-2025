module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Luis Fredes, Eméric
   Gbaguidi, "An hybrid stochastic Newton algorithm for logistic regression", arXiv:2512.01790
   (v1), https://arxiv.org/abs/2512.01790. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01790.MartingalePrep

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Excess-Risk Coercivity, One-Step Drift, and Trace-Inverse Summability

This module formalizes the analytic and Robbins–Siegmund drift estimates in Appendix A of Bernard
Bercu, Luis Fredes, and Eméric Gbaguidi, *"An hybrid stochastic Newton algorithm for logistic
regression"* (`arXiv:2512.01790v1`):

1. **Positive-definite trace-inverse bound and harmonic divergence**:
   - `inner_matInv_ge_div_trace`: for any symmetric positive-definite
     $S \in \mathbb{R}^{d \times d}$ with inverse $S^{-1}$ and $v \in \mathbb{R}^d$,
     $\|v\|^2 \le \mathrm{Tr}(S) \langle v, S^{-1} v \rangle$.
   - `not_summable_of_one_le_linear_mul`: no nonnegative summable sequence $u_n$ satisfies
     $1 \le (a + b n) u_n$ for $a, b > 0$.
2. **Regularity and excess-risk coercivity**:
   - `LogisticRegressionModel.norm_gradG_le`, `LogisticRegressionModel.continuous_gradG`,
     `LogisticRegressionModel.continuous_riskG`,
     `LogisticRegressionModel.integrable_riskG_thetaHat_sub`, and
     `LogisticRegressionModel.tendsto_of_tendsto_riskG_sub` ($G(x_n) - G(\theta) \to 0 \implies
     x_n \to \theta$).
3. **One-step excess-risk drift and trace-inverse summability**:
   - `LogisticRegressionModel.driftB`, `LogisticRegressionModel.driftA`,
     `LogisticRegressionModel.one_step_risk_bound`, and
     `LogisticRegressionModel.condExp_risk_drift_ae` (Appendix A, Equations (20)–(34)).
   - `LogisticRegressionModel.ae_summable_driftA`: $\sum_{n=0}^\infty \mathcal{A}_n < \infty$ a.s.
     via telescoping $\mathrm{Tr}(S_n^{-1}) - \mathrm{Tr}(S_{n+1}^{-1})$ (Appendix A, Equations
     (35)–(40)).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2512_01790

/-! ### 1. Positive-Definite Inverse Quadratic Form Bound & Harmonic Divergence -/

section DeterministicHelpers

/-- For any symmetric positive-definite matrix $S \in \mathbb{R}^{d \times d}$ with inverse
$S^{-1}$ ($S S^{-1} = I_d$) and any $v \in \mathbb{R}^d$,
$\|v\|^2 \le \mathrm{Tr}(S) \langle v, S^{-1} v \rangle$. -/
theorem inner_matInv_ge_div_trace {d : ℕ} {S SInv : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hInv : S * SInv = 1) (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 ≤ S.trace * ⟪v, SInv.toEuclideanLin v⟫ := by
  have hH : S.IsHermitian := hS.isHermitian
  let b := hH.eigenvectorBasis
  let ev := hH.eigenvalues
  have hInvL : SInv * S = 1 := by
    rw [← Matrix.inv_eq_right_inv hInv]
    exact Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have heig_S : ∀ i : Fin d, S.toEuclideanLin (b i) = ev i • b i := fun i ↦ by
    apply WithLp.ofLp_injective 2
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul] using
      hH.mulVec_eigenvectorBasis i
  have heig_SInv : ∀ i : Fin d, SInv.toEuclideanLin (b i) = (ev i)⁻¹ • b i := fun i ↦ by
    have hpos : ev i ≠ 0 := (hS.eigenvalues_pos i).ne'
    have hcomp : SInv.toEuclideanLin (S.toEuclideanLin (b i)) = b i := by
      apply WithLp.ofLp_injective 2
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hInvL,
        Matrix.one_mulVec]
    rw [heig_S i, map_smul] at hcomp
    calc SInv.toEuclideanLin (b i) = (ev i)⁻¹ • (ev i • SInv.toEuclideanLin (b i)) := by
          rw [smul_smul, inv_mul_cancel₀ hpos, one_smul]
      _ = (ev i)⁻¹ • b i := by rw [hcomp]
  have hv_exp : v = ∑ i : Fin d, b.repr v i • b i := (b.sum_repr v).symm
  have hlin_exp : SInv.toEuclideanLin v = ∑ i : Fin d, ((ev i)⁻¹ * b.repr v i) • b i := by
    conv_lhs => rw [hv_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, heig_SInv i, smul_smul, mul_comm]
  have hrepr_lin : ∀ i : Fin d, b.repr (SInv.toEuclideanLin v) i = (ev i)⁻¹ * b.repr v i := by
    intro i
    rw [hlin_exp, map_sum]
    simp only [map_smul, OrthonormalBasis.repr_self, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hinner_eq : ⟪v, SInv.toEuclideanLin v⟫ = ∑ i : Fin d, (ev i)⁻¹ * (b.repr v i) ^ 2 := by
    rw [← b.repr.inner_map_map v (SInv.toEuclideanLin v)]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hrepr_lin]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm_eq : ‖v‖ ^ 2 = ∑ i : Fin d, (b.repr v i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.repr.inner_map_map v v]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have htr : S.trace = ∑ i : Fin d, ev i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hH.trace_eq_sum_eigenvalues
  rw [hnorm_eq, hinner_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hev_pos : 0 < ev i := hS.eigenvalues_pos i
  have hev_le : ev i ≤ S.trace := by
    rw [htr]
    exact Finset.single_le_sum (fun j _ ↦ (hS.eigenvalues_pos j).le) (Finset.mem_univ i)
  have hratio : 1 ≤ S.trace * (ev i)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hev_pos]
    exact hev_le
  calc (b.repr v i) ^ 2 = 1 * (b.repr v i) ^ 2 := (one_mul _).symm
    _ ≤ (S.trace * (ev i)⁻¹) * (b.repr v i) ^ 2 :=
        mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
    _ = S.trace * ((ev i)⁻¹ * (b.repr v i) ^ 2) := by ring

/-- Divergent harmonic-type series $\sum_{n=0}^\infty \frac{1}{a + b n} = \infty$ for $a > 0$,
$b > 0$: no summable nonnegative sequence `(u n)` can satisfy `1 ≤ (a + b * n) * u n` for all
`n`. -/
theorem not_summable_of_one_le_linear_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℕ → ℝ} (hu_nn : ∀ n : ℕ, 0 ≤ u n) (hu_lb : ∀ n : ℕ, 1 ≤ (a + b * (n : ℝ)) * u n) :
    ¬ Summable u := by
  intro hsum
  obtain ⟨K, hK⟩ := exists_nat_ge (∑' n : ℕ, u n)
  let R : ℕ := Nat.ceil (2 * (a + b) * ((K : ℝ) + 1))
  have hblock : ∀ k : ℕ, 1 / (2 * (a + b)) ≤ ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), u n := by
    intro k
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hterm : ∀ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        1 / (2 * (a + b) * (2 : ℝ) ^ k) ≤ u n := fun n hn ↦ by
      have hn_lt : n < 2 ^ (k + 1) := (Finset.mem_Ico.mp hn).2
      have hden_pos : 0 < a + b * (n : ℝ) := by positivity
      have hden_le : a + b * (n : ℝ) ≤ 2 * (a + b) * (2 : ℝ) ^ k := by
        have hn_cast : (n : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
          have : (n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hn_lt.le
          simpa [pow_succ, mul_comm] using this
        nlinarith
      have h1 : 1 / (a + b * (n : ℝ)) ≤ u n := by
        rw [div_le_iff₀ hden_pos, mul_comm]
        exact hu_lb n
      exact (one_div_le_one_div_of_le hden_pos hden_le).trans h1
    have hcard : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k := by
      rw [Nat.card_Ico, pow_succ]
      omega
    calc 1 / (2 * (a + b))
        = (2 : ℝ) ^ k * (1 / (2 * (a + b) * (2 : ℝ) ^ k)) := by
            field_simp [hpow_pos.ne']
      _ = ∑ _ ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (1 / (2 * (a + b) * (2 : ℝ) ^ k)) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), u n := Finset.sum_le_sum hterm
  have hsum_blocks : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), u n =
        ∑ n ∈ Finset.Ico 1 (2 ^ m), u n := fun m ↦ by
    induction m with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Ico_consecutive u (Nat.one_le_two_pow)
        (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ j))]
  have hR_le : (R : ℝ) * (1 / (2 * (a + b))) ≤ (K : ℝ) := by
    calc (R : ℝ) * (1 / (2 * (a + b)))
        = ∑ _ ∈ Finset.range R, (1 / (2 * (a + b))) := by simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range R, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), u n :=
          Finset.sum_le_sum fun k _ ↦ hblock k
      _ = ∑ n ∈ Finset.Ico 1 (2 ^ R), u n := hsum_blocks R
      _ ≤ (K : ℝ) := (hsum.sum_le_tsum (Finset.Ico 1 (2 ^ R)) fun n _ ↦ hu_nn n).trans hK
  have hR_ge : 2 * (a + b) * ((K : ℝ) + 1) ≤ (R : ℝ) := Nat.le_ceil _
  have h1 : (R : ℝ) ≤ 2 * (a + b) * (K : ℝ) := by
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hR_le
    linarith
  linarith

theorem continuous_logisticVar : Continuous logisticVar := by
  rw [funext logisticVar_def]
  fun_prop

private lemma continuous_toEuclideanLin_apply (d : ℕ) :
    Continuous
      (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
        p.1.toEuclideanLin p.2) := by
  have heq : (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      p.1.toEuclideanLin p.2) =
      fun p ↦ WithLp.toLp 2 (fun i : Fin d ↦ ∑ j : Fin d, p.1 i j * p.2.ofLp j) := by
    ext ⟨A, v⟩ i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply_apply i j).comp continuous_fst).mul
        ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))

private lemma stronglyMeasurable_toEuclideanLin_apply {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : Ω → Matrix (Fin d) (Fin d) ℝ} (hS : StronglyMeasurable S)
    {v : Ω → EuclideanSpace ℝ (Fin d)} (hv : StronglyMeasurable v) :
    StronglyMeasurable (fun ω ↦ (S ω).toEuclideanLin (v ω)) := by
  have hmS : Measurable S := hS.measurable
  have hmv : Measurable v := hv.measurable
  have hm_out : Measurable (fun ω ↦ (S ω).toEuclideanLin (v ω)) := by
    have heq : (fun ω ↦ (S ω).toEuclideanLin (v ω)) =
        fun ω ↦ WithLp.toLp 2 (fun i : Fin d ↦ ∑ j : Fin d, S ω i j * (v ω).ofLp j) := by
      ext ω i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    refine ((PiLp.continuous_toLp 2 _).measurable).comp (Measurable.of_eval fun i ↦ ?_)
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hmS)).mul
      ((measurable_pi_apply j).comp (((PiLp.continuous_ofLp 2 _).measurable).comp hmv))
  exact hm_out.stronglyMeasurable

end DeterministicHelpers

namespace LogisticRegressionModel

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)

/-! ### 2. Regularity, Boundedness & Excess-Risk Coercivity -/

/-- Uniform bound $\|\nabla G(h)\| \le 2 d_\Phi$ for every $h \in \mathbb{R}^d$. -/
theorem norm_gradG_le (h : EuclideanSpace ℝ (Fin d)) : ‖M.gradG h‖ ≤ 2 * M.d_Φ := by
  rw [gradG_def]
  calc ‖∫ ω', (Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - M.Y 1 ω') • M.Φ 1 ω' ∂M.μ‖
      ≤ ∫ ω', ‖(Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - M.Y 1 ω') • M.Φ 1 ω'‖ ∂M.μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _, (2 * M.d_Φ) ∂M.μ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) ?_
        filter_upwards [M.norm_Φ_le] with ω' hω'
        rw [norm_smul, Real.norm_eq_abs]
        have hy' := M.Y_mem_Icc 0 ω'
        have habs' : |Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - M.Y 1 ω'| ≤ 2 := by
          rw [abs_le]
          constructor <;> linarith [Real.sigmoid_pos ⟪h, M.Φ 1 ω'⟫,
            Real.sigmoid_lt_one ⟪h, M.Φ 1 ω'⟫, hy'.1, hy'.2]
        exact mul_le_mul habs' hω' (norm_nonneg _) zero_le_two
    _ = 2 * M.d_Φ := by simp [integral_const]

/-- Continuity of the gradient $\nabla G : \mathbb{R}^d \to \mathbb{R}^d$. -/
theorem continuous_gradG : Continuous M.gradG := by
  rw [continuous_iff_continuousAt]
  intro h₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C_lip : ℝ := (1 / 4 : ℝ) * M.d_Φ ^ 2 + 1
  refine ⟨ε / C_lip, by dsimp only [C_lip]; positivity, fun h hh ↦ ?_⟩
  rw [dist_eq_norm] at hh ⊢
  rw [M.gradG_sub_eq_integral h₀ h]
  calc ‖∫ s in (0 : ℝ)..1, (M.hessianG (h₀ + s • (h - h₀))).toEuclideanLin (h - h₀)‖
      ≤ ∫ _ in (0 : ℝ)..1, ((1 / 4 : ℝ) * M.d_Φ ^ 2 * ‖h - h₀‖) := by
        refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (.of_forall fun s _ ↦ ?_) (continuous_const.intervalIntegrable 0 1)
        have hop : ‖(M.hessianG (h₀ + s • (h - h₀))).toEuclideanLin (h - h₀)‖ ≤
            ‖M.hessianG (h₀ + s • (h - h₀))‖ * ‖h - h₀‖ := by
          change ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
            (M.hessianG (h₀ + s • (h - h₀))) (h - h₀)‖ ≤ _
          exact ContinuousLinearMap.le_opNorm _ _
        have hH_norm : ‖M.hessianG (h₀ + s • (h - h₀))‖ ≤ (1 / 4 : ℝ) * M.d_Φ ^ 2 := by
          rw [hessianG_def]
          calc ‖∫ ω', logisticVar ⟪h₀ + s • (h - h₀), M.Φ 1 ω'⟫ •
                outerSelf (M.Φ 1 ω') ∂M.μ‖
              ≤ ∫ ω', ‖logisticVar ⟪h₀ + s • (h - h₀), M.Φ 1 ω'⟫ •
                  outerSelf (M.Φ 1 ω')‖ ∂M.μ := norm_integral_le_integral_norm _
            _ ≤ ∫ _, ((1 / 4 : ℝ) * M.d_Φ ^ 2) ∂M.μ := by
                refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                  (integrable_const _) ?_
                filter_upwards [M.norm_Φ_le] with ω' hω'
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (logisticVar_nonneg _)]
                exact mul_le_mul (logisticVar_le_quarter _)
                  ((norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hω' 2))
                  (norm_nonneg _) (by norm_num)
            _ = (1 / 4 : ℝ) * M.d_Φ ^ 2 := by simp [integral_const]
        exact hop.trans (mul_le_mul_of_nonneg_right hH_norm (norm_nonneg _))
    _ = (1 / 4 : ℝ) * M.d_Φ ^ 2 * ‖h - h₀‖ := by simp
    _ < C_lip * (ε / C_lip) := by
        have h1 : (1 / 4 : ℝ) * M.d_Φ ^ 2 * ‖h - h₀‖ ≤ C_lip * ‖h - h₀‖ :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_lip]; linarith) (norm_nonneg _)
        exact h1.trans_lt (mul_lt_mul_of_pos_left hh (by dsimp only [C_lip]; positivity))
    _ = ε := mul_div_cancel₀ ε (by dsimp only [C_lip]; positivity)

/-- Continuity of the expected logistic risk $G : \mathbb{R}^d \to \mathbb{R}$. -/
theorem continuous_riskG : Continuous M.riskG := by
  rw [continuous_iff_continuousAt]
  intro h₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let L : ℝ := 2 * M.d_Φ + (1 / 8 : ℝ) * M.d_Φ ^ 2 + 1
  have hL_pos : 0 < L := by
    have hd : 0 < M.d_Φ := M.d_Φ_pos
    change 0 < 2 * M.d_Φ + (1 / 8 : ℝ) * M.d_Φ ^ 2 + 1
    positivity
  refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL_pos), fun h hh ↦ ?_⟩
  rw [dist_eq_norm] at hh
  have hh1 : ‖h - h₀‖ ≤ 1 := hh.le.trans (min_le_left _ _)
  have hhε : ‖h - h₀‖ < ε / L := hh.trans_le (min_le_right _ _)
  have hsub := M.riskG_sub_eq_integral h₀ h
  have hquad_le : ‖∫ s in (0 : ℝ)..1,
      (1 - s) * ⟪h - h₀, (M.hessianG (h₀ + s • (h - h₀))).toEuclideanLin (h - h₀)⟫‖ ≤
      (1 / 8 : ℝ) * M.d_Φ ^ 2 * ‖h - h₀‖ ^ 2 := by
    calc ‖∫ s in (0 : ℝ)..1,
          (1 - s) * ⟪h - h₀, (M.hessianG (h₀ + s • (h - h₀))).toEuclideanLin (h - h₀)⟫‖
        ≤ ∫ s in (0 : ℝ)..1, (1 - s) * ((1 / 4 : ℝ) * M.d_Φ ^ 2 * ‖h - h₀‖ ^ 2) := by
          refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (.of_forall fun s hs ↦ ?_)
            ((continuous_const.sub continuous_id).mul continuous_const |>.intervalIntegrable 0 1)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
          refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hs.2)
          have hop : ‖(M.hessianG (h₀ + s • (h - h₀))).toEuclideanLin (h - h₀)‖ ≤
              ‖M.hessianG (h₀ + s • (h - h₀))‖ * ‖h - h₀‖ := by
            change ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
              (M.hessianG (h₀ + s • (h - h₀))) (h - h₀)‖ ≤ _
            exact ContinuousLinearMap.le_opNorm _ _
          have hH_norm : ‖M.hessianG (h₀ + s • (h - h₀))‖ ≤ (1 / 4 : ℝ) * M.d_Φ ^ 2 := by
            rw [hessianG_def]
            calc ‖∫ ω', logisticVar ⟪h₀ + s • (h - h₀), M.Φ 1 ω'⟫ •
                  outerSelf (M.Φ 1 ω') ∂M.μ‖
                ≤ ∫ ω', ‖logisticVar ⟪h₀ + s • (h - h₀), M.Φ 1 ω'⟫ •
                    outerSelf (M.Φ 1 ω')‖ ∂M.μ := norm_integral_le_integral_norm _
              _ ≤ ∫ _, ((1 / 4 : ℝ) * M.d_Φ ^ 2) ∂M.μ := by
                  refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                    (integrable_const _) ?_
                  filter_upwards [M.norm_Φ_le] with ω' hω'
                  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (logisticVar_nonneg _)]
                  exact mul_le_mul (logisticVar_le_quarter _)
                    ((norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hω' 2))
                    (norm_nonneg _) (by norm_num)
              _ = (1 / 4 : ℝ) * M.d_Φ ^ 2 := by simp [integral_const]
          calc |⟪h - h₀, (M.hessianG (h₀ + s • (h - h₀))).toEuclideanLin (h - h₀)⟫|
              ≤ ‖h - h₀‖ * ‖(M.hessianG (h₀ + s • (h - h₀))).toEuclideanLin (h - h₀)‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ ‖h - h₀‖ * (((1 / 4 : ℝ) * M.d_Φ ^ 2) * ‖h - h₀‖) :=
                mul_le_mul_of_nonneg_left
                  (hop.trans (mul_le_mul_of_nonneg_right hH_norm (norm_nonneg _))) (norm_nonneg _)
            _ = (1 / 4 : ℝ) * M.d_Φ ^ 2 * ‖h - h₀‖ ^ 2 := by ring
      _ = (1 / 8 : ℝ) * M.d_Φ ^ 2 * ‖h - h₀‖ ^ 2 := by
          rw [intervalIntegral.integral_mul_const]
          have hint1 : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
            have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
                HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := fun s _ ↦ by
              have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
                simpa using HasDerivAt.fun_pow (hasDerivAt_id s) 2
              convert hp.div_const 2 using 1
              ring
            rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun s : ℝ ↦ s)
              intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
              intervalIntegral.integral_const,
              intervalIntegral.integral_eq_sub_of_hasDerivAt hd
                (continuous_id.intervalIntegrable 0 1)]
            simp
            norm_num
          rw [hint1]
          ring
  rw [Real.dist_eq, hsub]
  calc |⟪M.gradG h₀, h - h₀⟫ + ∫ s in (0 : ℝ)..1,
          (1 - s) * ⟪h - h₀, (M.hessianG (h₀ + s • (h - h₀))).toEuclideanLin (h - h₀)⟫|
      ≤ |⟪M.gradG h₀, h - h₀⟫| + ‖∫ s in (0 : ℝ)..1,
          (1 - s) * ⟪h - h₀, (M.hessianG (h₀ + s • (h - h₀))).toEuclideanLin (h - h₀)⟫‖ :=
        abs_add_le _ _
    _ ≤ 2 * M.d_Φ * ‖h - h₀‖ + (1 / 8 : ℝ) * M.d_Φ ^ 2 * ‖h - h₀‖ ^ 2 :=
        add_le_add ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (M.norm_gradG_le h₀) (norm_nonneg _))) hquad_le
    _ ≤ 2 * M.d_Φ * ‖h - h₀‖ + (1 / 8 : ℝ) * M.d_Φ ^ 2 * ‖h - h₀‖ := by
        have hsq : ‖h - h₀‖ ^ 2 ≤ ‖h - h₀‖ := by nlinarith [norm_nonneg (h - h₀)]
        linarith [mul_le_mul_of_nonneg_left hsq
          (by positivity : 0 ≤ (1 / 8 : ℝ) * M.d_Φ ^ 2)]
    _ ≤ L * ‖h - h₀‖ := by
        have h1 : 2 * M.d_Φ + (1 / 8 : ℝ) * M.d_Φ ^ 2 ≤ L := by dsimp only [L]; linarith
        nlinarith [norm_nonneg (h - h₀)]
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hhε hL_pos
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

/-- Integrability of the excess risk $T_k = G(\widehat{\theta}_k) - G(\theta)$. -/
theorem integrable_riskG_thetaHat_sub {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Integrable (fun ω ↦ M.riskG (thetaHat M α β θ₀ k ω) - M.riskG M.θ) M.μ := by
  have hsm : StronglyMeasurable (fun ω ↦ M.riskG (thetaHat M α β θ₀ k ω) - M.riskG M.θ) :=
    ((M.continuous_riskG.comp_stronglyMeasurable
      ((stronglyAdapted_iterates M θ₀ α β).1 k)).sub stronglyMeasurable_const).mono (M.ℱ.le k)
  have htheta_bdd : ∀ m : ℕ, ∃ Cm : ℝ, ∀ᵐ ω ∂M.μ, ‖thetaHat M α β θ₀ m ω‖ ≤ Cm := fun m ↦ by
    induction m with
    | zero => exact ⟨‖θ₀‖, .of_forall fun ω ↦ by simp [thetaHat_zero]⟩
    | succ j ih =>
      obtain ⟨Cj, hCj⟩ := ih
      refine ⟨Cj + 2 * M.d_Φ, ?_⟩
      filter_upwards [hCj, M.norm_Φ_le_at j] with ω hCjω hΦω
      rw [thetaHat_succ]
      have hop : ‖(matSInv M α β θ₀ (j + 1) ω).toEuclideanLin (stochGradZ M α β θ₀ j ω)‖ ≤
          ‖matSInv M α β θ₀ (j + 1) ω‖ * ‖stochGradZ M α β θ₀ j ω‖ := by
        change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matSInv M α β θ₀ (j + 1) ω)
          (stochGradZ M α β θ₀ j ω)‖ ≤ _
        exact ContinuousLinearMap.le_opNorm _ _
      have hZ : ‖stochGradZ M α β θ₀ j ω‖ ≤ 2 * M.d_Φ := by
        rw [stochGradZ_def, norm_smul, Real.norm_eq_abs]
        have hy := M.Y_mem_Icc j ω
        have habs : |Real.sigmoid ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫ - M.Y (j + 1) ω| ≤ 2 := by
          rw [abs_le]
          constructor <;> linarith [Real.sigmoid_pos ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫,
            Real.sigmoid_lt_one ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫, hy.1, hy.2]
        exact mul_le_mul habs hΦω (norm_nonneg _) zero_le_two
      have hstep : ‖(matSInv M α β θ₀ (j + 1) ω).toEuclideanLin (stochGradZ M α β θ₀ j ω)‖ ≤
          2 * M.d_Φ :=
        hop.trans ((mul_le_mul (norm_matSInv_le_one M θ₀ hα hβ (j + 1) ω) hZ
          (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
      exact (norm_sub_le _ _).trans (add_le_add hCjω hstep)
  obtain ⟨Ck, hCk⟩ := htheta_bdd k
  refine Integrable.of_bound hsm.aestronglyMeasurable
    (|M.riskG M.θ| + Real.log 2 + 2 * M.d_Φ * max Ck 0) ?_
  filter_upwards [hCk] with ω hCkω
  rw [Real.norm_eq_abs]
  have h1 : |M.riskG (thetaHat M α β θ₀ k ω)| ≤
      Real.log 2 + 2 * M.d_Φ * ‖thetaHat M α β θ₀ k ω‖ := by
    calc |M.riskG (thetaHat M α β θ₀ k ω)|
        ≤ ∫ ω', |sampleLogisticLoss (M.Φ 1 ω') (M.Y 1 ω') (thetaHat M α β θ₀ k ω)| ∂M.μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _, (Real.log 2 + 2 * M.d_Φ * ‖thetaHat M α β θ₀ k ω‖) ∂M.μ := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (integrable_const _) ?_
          filter_upwards [M.norm_Φ_le] with ω' hphi
          refine (abs_sampleLogisticLoss_le _ _ _).trans ?_
          have hy1 : 1 + |M.Y 1 ω'| ≤ 2 := by
            have hy := M.Y_mem_Icc 0 ω'
            rw [abs_of_nonneg hy.1]
            linarith [hy.2]
          have hprod : (1 + |M.Y 1 ω'|) * (‖thetaHat M α β θ₀ k ω‖ * ‖M.Φ 1 ω'‖) ≤
              2 * M.d_Φ * ‖thetaHat M α β θ₀ k ω‖ := by
            calc (1 + |M.Y 1 ω'|) * (‖thetaHat M α β θ₀ k ω‖ * ‖M.Φ 1 ω'‖)
                ≤ 2 * (‖thetaHat M α β θ₀ k ω‖ * M.d_Φ) :=
                  mul_le_mul hy1
                    (mul_le_mul_of_nonneg_left hphi (norm_nonneg _))
                    (by positivity) zero_le_two
              _ = 2 * M.d_Φ * ‖thetaHat M α β θ₀ k ω‖ := by ring
          linarith
      _ = Real.log 2 + 2 * M.d_Φ * ‖thetaHat M α β θ₀ k ω‖ := by simp [integral_const]
  calc |M.riskG (thetaHat M α β θ₀ k ω) - M.riskG M.θ|
      ≤ |M.riskG (thetaHat M α β θ₀ k ω)| + |M.riskG M.θ| := abs_sub _ _
    _ ≤ |M.riskG M.θ| + Real.log 2 + 2 * M.d_Φ * max Ck 0 := by
        have h2 : 2 * M.d_Φ * ‖thetaHat M α β θ₀ k ω‖ ≤ 2 * M.d_Φ * max Ck 0 :=
          mul_le_mul_of_nonneg_left (hCkω.trans (le_max_left Ck 0))
            (mul_nonneg zero_le_two M.d_Φ_pos.le)
        linarith

/-- **Excess-risk convergence implies parameter convergence**: if $G(x_n) - G(\theta) \to 0$,
then $x_n \to \theta$. -/
theorem tendsto_of_tendsto_riskG_sub {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hx : Tendsto (fun n ↦ M.riskG (x n) - M.riskG M.θ) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 M.θ) := by
  have hcont_apply := continuous_toEuclideanLin_apply d
  have hexists_eig : ∃ lamMin : ℝ, 0 < lamMin ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        lamMin * ‖v‖ ^ 2 ≤ ⟪v, (M.hessianG M.θ).toEuclideanLin v⟫ := by
    by_cases hs : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty
    · have hcont : Continuous
          (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, (M.hessianG M.θ).toEuclideanLin v⟫) :=
        continuous_id.inner (hcont_apply.comp (continuous_const.prodMk continuous_id))
      obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn hs hcont.continuousOn
      rw [mem_sphere_zero_iff_norm] at hv₀_mem
      have hv₀_ne : v₀.ofLp ≠ 0 := fun h0 ↦ by
        have : v₀ = 0 := WithLp.ofLp_injective 2 h0
        simp [this] at hv₀_mem
      have hpos := M.hessianG_θ_posDef.re_dotProduct_pos hv₀_ne
      simp only [RCLike.re_to_real, star_trivial] at hpos
      let lamMin := ⟪v₀, (M.hessianG M.θ).toEuclideanLin v₀⟫
      have hlam_pos : 0 < lamMin := by
        dsimp only [lamMin]
        simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using hpos
      refine ⟨lamMin, hlam_pos, fun v ↦ ?_⟩
      by_cases hv : v = 0
      · simp [hv]
      · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
        have hu_mem : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)), inv_mul_cancel₀ hnv]
        have hmin := hv₀_min hu_mem
        rw [Set.mem_ofPred_eq] at hmin
        simp only [real_inner_smul_left, map_smul, real_inner_smul_right] at hmin
        have hsq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
        have hmul : lamMin * ‖v‖ ^ 2 ≤
            (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪v, (M.hessianG M.θ).toEuclideanLin v⟫)) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmin hsq_pos.le
        have hsimp : (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪v, (M.hessianG M.θ).toEuclideanLin v⟫)) * ‖v‖ ^ 2 =
            ⟪v, (M.hessianG M.θ).toEuclideanLin v⟫ := by
          field_simp [hnv]
        rwa [hsimp] at hmul
    · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
      have hv0 : v = 0 := by
        by_contra hne
        exact hs ⟨‖v‖⁻¹ • v, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩
      simp [hv0]
  obtain ⟨lamMin, hlam_pos, hlam_bound⟩ := hexists_eig
  let C3 : ℝ := M.d_Φ ^ 3 / (36 * Real.sqrt 3) + 1
  have hC3_pos : 0 < C3 := by
    have hd : 0 < M.d_Φ := M.d_Φ_pos
    change 0 < M.d_Φ ^ 3 / (36 * Real.sqrt 3) + 1
    positivity
  let r : ℝ := min 1 (lamMin / (4 * C3))
  have hr_pos : 0 < r := lt_min zero_lt_one (by positivity)
  have hlocal : ∀ h : EuclideanSpace ℝ (Fin d), ‖h - M.θ‖ ≤ r →
      (lamMin / 4) * ‖h - M.θ‖ ^ 2 ≤ M.riskG h - M.riskG M.θ := by
    intro h hh
    have hquad := (abs_le.mp (M.abs_riskG_sub_quadratic_le h)).1
    have hq := hlam_bound (h - M.θ)
    have hcub : (M.d_Φ ^ 3 / (36 * Real.sqrt 3)) * ‖h - M.θ‖ ^ 3 ≤
        (lamMin / 4) * ‖h - M.θ‖ ^ 2 := by
      have h1 : M.d_Φ ^ 3 / (36 * Real.sqrt 3) ≤ C3 := by dsimp only [C3]; linarith
      have h2 : ‖h - M.θ‖ ≤ lamMin / (4 * C3) := hh.trans (min_le_right 1 _)
      have h3 : C3 * ‖h - M.θ‖ ≤ lamMin / 4 := by
        rw [le_div_iff₀ (by positivity)] at h2
        linarith
      calc (M.d_Φ ^ 3 / (36 * Real.sqrt 3)) * ‖h - M.θ‖ ^ 3
          = ((M.d_Φ ^ 3 / (36 * Real.sqrt 3)) * ‖h - M.θ‖) * ‖h - M.θ‖ ^ 2 := by ring
        _ ≤ (C3 * ‖h - M.θ‖) * ‖h - M.θ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (sq_nonneg _)
        _ ≤ (lamMin / 4) * ‖h - M.θ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    linarith
  have hglobal : ∀ h : EuclideanSpace ℝ (Fin d), r < ‖h - M.θ‖ →
      (lamMin / 4) * r ^ 2 ≤ M.riskG h - M.riskG M.θ := by
    intro h hh
    have hnv_pos : 0 < ‖h - M.θ‖ := hr_pos.trans hh
    let t : ℝ := r / ‖h - M.θ‖
    have ht0 : 0 < t := div_pos hr_pos hnv_pos
    have ht1 : t < 1 := (div_lt_one hnv_pos).mpr hh
    let u : EuclideanSpace ℝ (Fin d) := M.θ + t • (h - M.θ)
    have hu_norm : ‖u - M.θ‖ = r := by
      simp only [u, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      dsimp only [t]
      field_simp [hnv_pos.ne']
    have hu_lb : (lamMin / 4) * r ^ 2 ≤ M.riskG u - M.riskG M.θ := by
      simpa only [hu_norm] using hlocal u hu_norm.le
    have hconv : M.riskG u - M.riskG M.θ ≤ t * (M.riskG h - M.riskG M.θ) := by
      have hdiff_h := M.riskG_sub_eq_integral M.θ h
      rw [M.gradG_theta_eq_zero, inner_zero_left, zero_add] at hdiff_h
      have hdiff_u := M.riskG_sub_eq_integral M.θ u
      rw [M.gradG_theta_eq_zero, inner_zero_left, zero_add] at hdiff_u
      have hlin_app : Continuous
          (fun s : ℝ ↦ (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)) :=
        hcont_apply.comp ((M.continuous_hessianG_line M.θ h).prodMk continuous_const)
      have hcont_h : Continuous
          (fun s : ℝ ↦
            (1 - s) * ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫) :=
        (continuous_const.sub continuous_id).mul (continuous_const.inner hlin_app)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont_h.intervalIntegrable 0 t) (hcont_h.intervalIntegrable t 1)
      have hpart2_nn : 0 ≤ ∫ s in t..1,
          (1 - s) * ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫ := by
        refine intervalIntegral.integral_nonneg ht1.le fun s hs ↦ ?_
        refine mul_nonneg (sub_nonneg.mpr hs.2) ?_
        have hq := (M.hessianG_posSemidef (M.θ + s • (h - M.θ))).re_dotProduct_nonneg (h - M.θ).ofLp
        simpa only [RCLike.re_to_real, star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using hq
      have hchange : M.riskG u - M.riskG M.θ =
          ∫ s in (0 : ℝ)..t,
            (t - s) * ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫ := by
        rw [hdiff_u]
        have hsub_u : u - M.θ = t • (h - M.θ) := add_sub_cancel_left M.θ (t • (h - M.θ))
        have hint_scale : (∫ y in (0 : ℝ)..1,
            (1 - y) * ⟪u - M.θ, (M.hessianG (M.θ + y • (u - M.θ))).toEuclideanLin (u - M.θ)⟫) =
            t ^ 2 * ∫ y in (0 : ℝ)..1,
              (1 - y) * ⟪h - M.θ,
                (M.hessianG (M.θ + (t * y) • (h - M.θ))).toEuclideanLin (h - M.θ)⟫ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          simp only [hsub_u, real_inner_smul_left, map_smul, real_inner_smul_right, smul_smul]
          rw [mul_comm y t]
          ring
        rw [hint_scale]
        have hcomp := intervalIntegral.integral_comp_mul_left
          (fun s : ℝ ↦
            (t - s) * ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫)
          ht0.ne' (a := 0) (b := 1)
        simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
        have hmul_comp : t *
            (∫ x in (0 : ℝ)..1,
              (t - t * x) *
                ⟪h - M.θ, (M.hessianG (M.θ + (t * x) • (h - M.θ))).toEuclideanLin (h - M.θ)⟫) =
            ∫ x in (0 : ℝ)..t,
              (t - x) * ⟪h - M.θ, (M.hessianG (M.θ + x • (h - M.θ))).toEuclideanLin (h - M.θ)⟫ := by
          rw [hcomp, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
        rw [← hmul_comp]
        have hfactor : (∫ x in (0 : ℝ)..1,
            (t - t * x) *
              ⟪h - M.θ, (M.hessianG (M.θ + (t * x) • (h - M.θ))).toEuclideanLin (h - M.θ)⟫) =
            t * ∫ y in (0 : ℝ)..1,
              (1 - y) *
                ⟪h - M.θ, (M.hessianG (M.θ + (t * y) • (h - M.θ))).toEuclideanLin (h - M.θ)⟫ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          ring
        rw [hfactor]
        ring
      have hle_part1 : (∫ s in (0 : ℝ)..t,
          (t - s) * ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫) ≤
          t * ∫ s in (0 : ℝ)..t,
            (1 - s) * ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫ := by
        have hcont_t : Continuous
            (fun s : ℝ ↦
              (t - s) * ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫) :=
          (continuous_const.sub continuous_id).mul (continuous_const.inner hlin_app)
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on ht0.le
          (hcont_t.intervalIntegrable 0 t)
          ((hcont_h.const_mul t).intervalIntegrable 0 t) fun s hs ↦ ?_
        have hq_nn :
            0 ≤ ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫ := by
          have hq := (M.hessianG_posSemidef (M.θ + s • (h - M.θ))).re_dotProduct_nonneg
            (h - M.θ).ofLp
          simpa only [RCLike.re_to_real, star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using hq
        have hlin_le : t - s ≤ t * (1 - s) := by nlinarith [hs.1, ht1]
        calc (t - s) * ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫
            ≤ (t * (1 - s)) *
                ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫ :=
              mul_le_mul_of_nonneg_right hlin_le hq_nn
          _ = t * ((1 - s) *
                ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫) := by ring
      calc M.riskG u - M.riskG M.θ
          = ∫ s in (0 : ℝ)..t,
              (t - s) * ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫ :=
            hchange
        _ ≤ t * ∫ s in (0 : ℝ)..t,
              (1 - s) * ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫ :=
            hle_part1
        _ ≤ t * ((∫ s in (0 : ℝ)..t,
              (1 - s) * ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫) +
            ∫ s in t..1,
              (1 - s) * ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hpart2_nn) ht0.le
        _ = t * (M.riskG h - M.riskG M.θ) := by rw [hsplit, ← hdiff_h]
    have hrisk_nn : 0 ≤ M.riskG h - M.riskG M.θ := sub_nonneg.mpr (M.riskG_theta_le h)
    calc (lamMin / 4) * r ^ 2 ≤ M.riskG u - M.riskG M.θ := hu_lb
      _ ≤ t * (M.riskG h - M.riskG M.θ) := hconv
      _ ≤ 1 * (M.riskG h - M.riskG M.θ) := mul_le_mul_of_nonneg_right ht1.le hrisk_nn
      _ = M.riskG h - M.riskG M.θ := one_mul _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε
  let δ : ℝ := (lamMin / 4) * (min (r / 2) (ε / 2)) ^ 2
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := hx δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdiff_lt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (M.riskG_theta_le (x n)))] at hdiff_lt
  have hle_r : ‖x n - M.θ‖ ≤ r := by
    by_contra hgt
    push Not at hgt
    have h1 := hglobal (x n) hgt
    have h2 : (min (r / 2) (ε / 2)) ^ 2 < r ^ 2 :=
      sq_lt_sq.mpr (by
        rw [abs_of_nonneg (by positivity), abs_of_pos hr_pos]
        exact (min_le_left _ _).trans_lt (by linarith))
    have h3 : δ < (lamMin / 4) * r ^ 2 := mul_lt_mul_of_pos_left h2 (by positivity)
    linarith
  have hloc := hlocal (x n) hle_r
  have hsq_lt : ‖x n - M.θ‖ ^ 2 < (min (r / 2) (ε / 2)) ^ 2 :=
    lt_of_mul_lt_mul_left (hloc.trans_lt hdiff_lt) (by positivity)
  have hnorm_lt : ‖x n - M.θ‖ < min (r / 2) (ε / 2) := by
    have hmin_nn : (0 : ℝ) ≤ min (r / 2) (ε / 2) := le_min (by positivity) (by positivity)
    nlinarith [norm_nonneg (x n - M.θ)]
  have hlt_half : ‖x n - M.θ‖ < ε / 2 := hnorm_lt.trans_le (min_le_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith

/-! ### 3. One-Step Excess-Risk Drift & Trace-Inverse Summability -/

/-- The descent term
$\mathcal{B}_n = \langle \nabla G(\widehat{\theta}_n),
S_n^{-1} \nabla G(\widehat{\theta}_n) \rangle$
in the Robbins–Siegmund drift for $T_n = G(\widehat{\theta}_n) - G(\theta)$. -/
def driftB (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : ℝ :=
  ⟪M.gradG (thetaHat M α β θ₀ n ω),
    (matSInv M α β θ₀ n ω).toEuclideanLin (M.gradG (thetaHat M α β θ₀ n ω))⟫

theorem driftB_def (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    driftB M α β θ₀ n ω =
      ⟪M.gradG (thetaHat M α β θ₀ n ω),
        (matSInv M α β θ₀ n ω).toEuclideanLin (M.gradG (thetaHat M α β θ₀ n ω))⟫ := rfl

/-- The summable positive perturbation term
$\mathcal{A}_n = \left(4 + \frac{1}{8\beta}\right) d_\Phi^2
\mathbb{E}\!\left[\frac{c_{n+1}}{1 + g_{n+1}}\|S_n^{-1}\Phi_{n+1}\|^2
\,\middle|\, \mathcal{F}_n\right]$
in the Robbins–Siegmund drift. -/
def driftA (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : ℝ :=
  (4 + 1 / (8 * β)) * M.d_Φ ^ 2 *
    M.μ[fun ω' ↦ stepWeightC M α β θ₀ n ω' / (1 + stepGainG M α β θ₀ n ω') *
      ‖(matSInv M α β θ₀ n ω').toEuclideanLin (M.Φ (n + 1) ω')‖ ^ 2 | M.ℱ n] ω

theorem driftA_def (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    driftA M α β θ₀ n ω =
      (4 + 1 / (8 * β)) * M.d_Φ ^ 2 *
        M.μ[fun ω' ↦ stepWeightC M α β θ₀ n ω' / (1 + stepGainG M α β θ₀ n ω') *
          ‖(matSInv M α β θ₀ n ω').toEuclideanLin (M.Φ (n + 1) ω')‖ ^ 2 | M.ℱ n] ω := rfl

/-- **Pathwise one-step excess-risk inequality**
(`main.tex`, Appendix A, Equations (20)–(33)):
$T_{n+1} \le T_n - \langle \nabla G(\widehat{\theta}_n), S_n^{-1} Z_{n+1} \rangle +
\left(4 + \frac{1}{8\beta}\right) d_\Phi^2 \frac{c_{n+1}}{1 + g_{n+1}} \|S_n^{-1}\Phi_{n+1}\|^2$. -/
theorem one_step_risk_bound {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) (hφ : ‖M.Φ (n + 1) ω‖ ≤ M.d_Φ) :
    M.riskG (thetaHat M α β θ₀ (n + 1) ω) - M.riskG M.θ ≤
      (M.riskG (thetaHat M α β θ₀ n ω) - M.riskG M.θ) -
        ⟪M.gradG (thetaHat M α β θ₀ n ω),
          (matSInv M α β θ₀ n ω).toEuclideanLin (stochGradZ M α β θ₀ n ω)⟫ +
        (4 + 1 / (8 * β)) * M.d_Φ ^ 2 *
          (stepWeightC M α β θ₀ n ω / (1 + stepGainG M α β θ₀ n ω) *
            ‖(matSInv M α β θ₀ n ω).toEuclideanLin (M.Φ (n + 1) ω)‖ ^ 2) := by
  let θn := thetaHat M α β θ₀ n ω
  let SInv := matSInv M α β θ₀ n ω
  let φ := M.Φ (n + 1) ω
  let y := M.Y (n + 1) ω
  let c := stepWeightC M α β θ₀ n ω
  let g := stepGainG M α β θ₀ n ω
  let r := Real.sigmoid ⟪θn, φ⟫ - y
  have hSInv_pd : SInv.PosDef := matSInv_posDef M θ₀ hα hβ.le n ω
  have hc_nn : 0 ≤ c := stepWeightC_nonneg M θ₀ hα hβ.le n ω
  have hg_nn : 0 ≤ g := shermanMorrisonGain_nonneg hSInv_pd hc_nn φ
  have h1g_pos : 0 < 1 + g := by linarith
  have h1g_ge1 : 1 ≤ 1 + g := by linarith
  have hstep : thetaHat M α β θ₀ (n + 1) ω - θn =
      -((r / (1 + g)) • SInv.toEuclideanLin φ) := by
    rw [thetaHat_succ, sub_sub_cancel_left, matSInv_succ, stochGradZ_def]
    have hsm := shermanMorrisonInv_toEuclideanLin_self SInv c φ
      (by change 1 + g ≠ 0; exact h1g_pos.ne')
    calc -(shermanMorrisonInv SInv c φ).toEuclideanLin (r • φ)
        = -(r • (shermanMorrisonInv SInv c φ).toEuclideanLin φ) := by rw [map_smul]
      _ = -(r • ((1 / (1 + g)) • SInv.toEuclideanLin φ)) := by
          change -(r • (shermanMorrisonInv SInv c φ).toEuclideanLin φ) =
            -(r • ((1 / (1 + shermanMorrisonGain SInv c φ)) • SInv.toEuclideanLin φ))
          rw [hsm]
      _ = -((r / (1 + g)) • SInv.toEuclideanLin φ) := by rw [smul_smul]; ring_nf
  have htaylor := M.riskG_sub_le_expected_norm_sq θn (thetaHat M α β θ₀ (n + 1) ω)
  have hr_abs : |r| ≤ 2 := by
    have hy := M.Y_mem_Icc n ω
    rw [abs_le]
    constructor <;> linarith [Real.sigmoid_pos ⟪θn, φ⟫, Real.sigmoid_lt_one ⟪θn, φ⟫, hy.1, hy.2]
  have hlin_split : ⟪M.gradG θn, thetaHat M α β θ₀ (n + 1) ω - θn⟫ =
      -⟪M.gradG θn, SInv.toEuclideanLin (stochGradZ M α β θ₀ n ω)⟫ +
        (g / (1 + g)) * ⟪M.gradG θn, SInv.toEuclideanLin (stochGradZ M α β θ₀ n ω)⟫ := by
    rw [hstep, inner_neg_right, real_inner_smul_right]
    have hZ : SInv.toEuclideanLin (stochGradZ M α β θ₀ n ω) = r • SInv.toEuclideanLin φ := by
      rw [stochGradZ_def, map_smul]
    rw [hZ, real_inner_smul_right]
    have hfrac : r / (1 + g) = r - (g / (1 + g)) * r := by
      field_simp [h1g_pos.ne']
      ring
    rw [hfrac]
    ring
  have hg_le : g ≤ c * M.d_Φ * ‖SInv.toEuclideanLin φ‖ := by
    calc g = c * ⟪φ, SInv.toEuclideanLin φ⟫ := rfl
      _ ≤ c * (‖φ‖ * ‖SInv.toEuclideanLin φ‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hc_nn
      _ ≤ c * (M.d_Φ * ‖SInv.toEuclideanLin φ‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hφ (norm_nonneg _)) hc_nn
      _ = c * M.d_Φ * ‖SInv.toEuclideanLin φ‖ := by ring
  have hlin_err : (g / (1 + g)) * ⟪M.gradG θn, SInv.toEuclideanLin (stochGradZ M α β θ₀ n ω)⟫ ≤
      4 * M.d_Φ ^ 2 * (c / (1 + g) * ‖SInv.toEuclideanLin φ‖ ^ 2) := by
    have hZ_abs : |⟪M.gradG θn, SInv.toEuclideanLin (stochGradZ M α β θ₀ n ω)⟫| ≤
        4 * M.d_Φ * ‖SInv.toEuclideanLin φ‖ := by
      have hZ : SInv.toEuclideanLin (stochGradZ M α β θ₀ n ω) = r • SInv.toEuclideanLin φ := by
        rw [stochGradZ_def, map_smul]
      rw [hZ, real_inner_smul_right, abs_mul]
      calc |r| * |⟪M.gradG θn, SInv.toEuclideanLin φ⟫|
          ≤ 2 * (‖M.gradG θn‖ * ‖SInv.toEuclideanLin φ‖) :=
            mul_le_mul hr_abs (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_two
        _ ≤ 2 * ((2 * M.d_Φ) * ‖SInv.toEuclideanLin φ‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (M.norm_gradG_le θn) (norm_nonneg _)) zero_le_two
        _ = 4 * M.d_Φ * ‖SInv.toEuclideanLin φ‖ := by ring
    calc (g / (1 + g)) * ⟪M.gradG θn, SInv.toEuclideanLin (stochGradZ M α β θ₀ n ω)⟫
        ≤ (g / (1 + g)) * |⟪M.gradG θn, SInv.toEuclideanLin (stochGradZ M α β θ₀ n ω)⟫| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg hg_nn h1g_pos.le)
      _ ≤ ((c * M.d_Φ * ‖SInv.toEuclideanLin φ‖) / (1 + g)) *
            (4 * M.d_Φ * ‖SInv.toEuclideanLin φ‖) :=
          mul_le_mul (div_le_div_of_nonneg_right hg_le h1g_pos.le) hZ_abs
            (abs_nonneg _)
            (div_nonneg (mul_nonneg (mul_nonneg hc_nn M.d_Φ_pos.le) (norm_nonneg _)) h1g_pos.le)
      _ = 4 * M.d_Φ ^ 2 * (c / (1 + g) * ‖SInv.toEuclideanLin φ‖ ^ 2) := by ring
  have hquad_err : (1 / 8 : ℝ) * (∫ ω', ‖M.Φ 1 ω'‖ ^ 2 ∂M.μ) *
      ‖thetaHat M α β θ₀ (n + 1) ω - θn‖ ^ 2 ≤
      (1 / (8 * β)) * M.d_Φ ^ 2 * (c / (1 + g) * ‖SInv.toEuclideanLin φ‖ ^ 2) := by
    have hnorm_sq : ‖thetaHat M α β θ₀ (n + 1) ω - θn‖ ^ 2 =
        stepWeightB M α β θ₀ n ω / (1 + g) ^ 2 * ‖SInv.toEuclideanLin φ‖ ^ 2 := by
      rw [hstep, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
      dsimp only [r]; rw [stepWeightB_def]
    have hb_le : stepWeightB M α β θ₀ n ω ≤ c / β := by
      rw [le_div_iff₀ hβ, mul_comm]
      dsimp only [c]; rw [stepWeightC_def]
      nlinarith [stepWeightA_nonneg M (α := α) (β := β) θ₀ n ω]
    have hfrac_le : stepWeightB M α β θ₀ n ω / (1 + g) ^ 2 ≤ (c / (1 + g)) / β := by
      have h1 : stepWeightB M α β θ₀ n ω / (1 + g) ^ 2 ≤
          stepWeightB M α β θ₀ n ω / (1 + g) := by
        rw [sq, ← div_div]
        exact div_le_self (div_nonneg (stepWeightB_nonneg M θ₀ n ω) h1g_pos.le) h1g_ge1
      calc stepWeightB M α β θ₀ n ω / (1 + g) ^ 2
          ≤ stepWeightB M α β θ₀ n ω / (1 + g) := h1
        _ ≤ (c / β) / (1 + g) := div_le_div_of_nonneg_right hb_le h1g_pos.le
        _ = (c / (1 + g)) / β := by ring
    calc (1 / 8 : ℝ) * (∫ ω', ‖M.Φ 1 ω'‖ ^ 2 ∂M.μ) *
          ‖thetaHat M α β θ₀ (n + 1) ω - θn‖ ^ 2
        ≤ (1 / 8 : ℝ) * M.d_Φ ^ 2 *
            (stepWeightB M α β θ₀ n ω / (1 + g) ^ 2 * ‖SInv.toEuclideanLin φ‖ ^ 2) := by
          rw [hnorm_sq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left M.expected_norm_Φ_sq_le (by norm_num))
            (mul_nonneg (div_nonneg (stepWeightB_nonneg M θ₀ n ω) (sq_nonneg _)) (sq_nonneg _))
      _ ≤ (1 / 8 : ℝ) * M.d_Φ ^ 2 *
            (((c / (1 + g)) / β) * ‖SInv.toEuclideanLin φ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hfrac_le (sq_nonneg _)) (by positivity)
      _ = (1 / (8 * β)) * M.d_Φ ^ 2 * (c / (1 + g) * ‖SInv.toEuclideanLin φ‖ ^ 2) := by ring
  linarith [htaylor]

/-- **Conditional expectation drift for $T_n = G(\widehat{\theta}_n) - G(\theta)$**
(`main.tex`, Appendix A, Equation (34), `\label{hsna_conv_ps_eq15}`):
$\mathbb{E}[T_{n+1} \mid \mathcal{F}_n] \le T_n - \mathcal{B}_n + \mathcal{A}_n$ a.s. -/
theorem condExp_risk_drift_ae {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    M.μ[fun ω ↦ M.riskG (thetaHat M α β θ₀ (n + 1) ω) - M.riskG M.θ | M.ℱ n] ≤ᵐ[M.μ]
      fun ω ↦ (M.riskG (thetaHat M α β θ₀ n ω) - M.riskG M.θ) -
        driftB M α β θ₀ n ω + driftA M α β θ₀ n ω := by
  let T : ℕ → Ω → ℝ := fun k ω ↦ M.riskG (thetaHat M α β θ₀ k ω) - M.riskG M.θ
  let L : Ω → ℝ := fun ω ↦
    ⟪M.gradG (thetaHat M α β θ₀ n ω),
      (matSInv M α β θ₀ n ω).toEuclideanLin (stochGradZ M α β θ₀ n ω)⟫
  let Q : Ω → ℝ := fun ω ↦
    stepWeightC M α β θ₀ n ω / (1 + stepGainG M α β θ₀ n ω) *
      ‖(matSInv M α β θ₀ n ω).toEuclideanLin (M.Φ (n + 1) ω)‖ ^ 2
  let K : ℝ := (4 + 1 / (8 * β)) * M.d_Φ ^ 2
  have hT_adapt : ∀ k, StronglyMeasurable[M.ℱ k] (T k) := fun k ↦
    (M.continuous_riskG.comp_stronglyMeasurable
      ((stronglyAdapted_iterates M θ₀ α β).1 k)).sub stronglyMeasurable_const
  have hT_int : ∀ k, Integrable (T k) M.μ := fun k ↦
    M.integrable_riskG_thetaHat_sub hα hβ.le θ₀ k
  have hsm_SInv : StronglyMeasurable (matSInv M α β θ₀ n) :=
    ((stronglyAdapted_iterates M θ₀ α β).2.2.1 n).mono (M.ℱ.le n)
  have hsm_θ : StronglyMeasurable (thetaHat M α β θ₀ n) :=
    ((stronglyAdapted_iterates M θ₀ α β).1 n).mono (M.ℱ.le n)
  have hQ_int : Integrable Q M.μ := by
    have hsm_c : StronglyMeasurable (stepWeightC M α β θ₀ n) := by
      have ha : StronglyMeasurable (stepWeightA M α β θ₀ n) :=
        continuous_logisticVar.comp_stronglyMeasurable
          (hsm_θ.inner (M.stronglyMeasurable_Φ_ambient n))
      have hb : StronglyMeasurable (stepWeightB M α β θ₀ n) :=
        (((by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable
          (hsm_θ.inner (M.stronglyMeasurable_Φ_ambient n))).sub
          (M.stronglyMeasurable_Y_ambient n)).pow 2
      exact (ha.const_mul α).add (hb.const_mul β)
    have hsm_vec : StronglyMeasurable
        (fun ω ↦ (matSInv M α β θ₀ n ω).toEuclideanLin (M.Φ (n + 1) ω)) :=
      stronglyMeasurable_toEuclideanLin_apply hsm_SInv (M.stronglyMeasurable_Φ_ambient n)
    have hsm_g : StronglyMeasurable (stepGainG M α β θ₀ n) :=
      hsm_c.mul ((M.stronglyMeasurable_Φ_ambient n).inner hsm_vec)
    have hsm_Q : StronglyMeasurable Q :=
      (hsm_c.div (stronglyMeasurable_const.add hsm_g)).mul (hsm_vec.norm.pow 2)
    refine Integrable.of_bound hsm_Q.aestronglyMeasurable ((α + β) * M.d_Φ ^ 2) ?_
    filter_upwards [M.norm_Φ_le_at n] with ω hω
    have hSInv_pd := matSInv_posDef M θ₀ hα hβ.le n ω
    have hc_nn := stepWeightC_nonneg M θ₀ hα hβ.le n ω
    have hg_nn := shermanMorrisonGain_nonneg hSInv_pd hc_nn (M.Φ (n + 1) ω)
    have h1g : 1 ≤ 1 + stepGainG M α β θ₀ n ω := by
      change 1 ≤ 1 + shermanMorrisonGain _ _ _
      linarith
    have hv_norm : ‖(matSInv M α β θ₀ n ω).toEuclideanLin (M.Φ (n + 1) ω)‖ ≤ M.d_Φ := by
      have hop : ‖(matSInv M α β θ₀ n ω).toEuclideanLin (M.Φ (n + 1) ω)‖ ≤
          ‖matSInv M α β θ₀ n ω‖ * ‖M.Φ (n + 1) ω‖ := by
        change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matSInv M α β θ₀ n ω) (M.Φ (n + 1) ω)‖ ≤ _
        exact ContinuousLinearMap.le_opNorm _ _
      exact hop.trans ((mul_le_mul (norm_matSInv_le_one M θ₀ hα hβ.le n ω)
        hω (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg hc_nn (by linarith)) (sq_nonneg _))]
    calc Q ω ≤ stepWeightC M α β θ₀ n ω * M.d_Φ ^ 2 :=
          mul_le_mul (div_le_self hc_nn h1g)
            (pow_le_pow_left₀ (norm_nonneg _) hv_norm 2) (sq_nonneg _) hc_nn
      _ ≤ (α + β) * M.d_Φ ^ 2 :=
          mul_le_mul_of_nonneg_right (stepWeightC_le_add M θ₀ hα hβ.le n ω) (sq_nonneg _)
  have hsm_Z : StronglyMeasurable (stochGradZ M α β θ₀ n) :=
    (((by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable
      (hsm_θ.inner (M.stronglyMeasurable_Φ_ambient n))).sub
      (M.stronglyMeasurable_Y_ambient n)).smul (M.stronglyMeasurable_Φ_ambient n)
  have hL_int : Integrable L M.μ := by
    have hsm_L : StronglyMeasurable L :=
      (M.continuous_gradG.comp_stronglyMeasurable hsm_θ).inner
        (stronglyMeasurable_toEuclideanLin_apply hsm_SInv hsm_Z)
    refine Integrable.of_bound hsm_L.aestronglyMeasurable (4 * M.d_Φ ^ 2) ?_
    filter_upwards [M.norm_Φ_le_at n] with ω hω
    rw [Real.norm_eq_abs]
    have hop : ‖(matSInv M α β θ₀ n ω).toEuclideanLin (stochGradZ M α β θ₀ n ω)‖ ≤
        ‖matSInv M α β θ₀ n ω‖ * ‖stochGradZ M α β θ₀ n ω‖ := by
      change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matSInv M α β θ₀ n ω)
        (stochGradZ M α β θ₀ n ω)‖ ≤ _
      exact ContinuousLinearMap.le_opNorm _ _
    have hZ : ‖stochGradZ M α β θ₀ n ω‖ ≤ 2 * M.d_Φ := by
      rw [stochGradZ_def, norm_smul, Real.norm_eq_abs]
      have hy := M.Y_mem_Icc n ω
      have habs : |Real.sigmoid ⟪thetaHat M α β θ₀ n ω, M.Φ (n + 1) ω⟫ - M.Y (n + 1) ω| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [Real.sigmoid_pos ⟪thetaHat M α β θ₀ n ω, M.Φ (n + 1) ω⟫,
          Real.sigmoid_lt_one ⟪thetaHat M α β θ₀ n ω, M.Φ (n + 1) ω⟫, hy.1, hy.2]
      exact mul_le_mul habs hω (norm_nonneg _) zero_le_two
    have hZ_n : ‖(matSInv M α β θ₀ n ω).toEuclideanLin (stochGradZ M α β θ₀ n ω)‖ ≤ 2 * M.d_Φ :=
      hop.trans ((mul_le_mul (norm_matSInv_le_one M θ₀ hα hβ.le n ω) hZ
        (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
    calc |L ω| ≤ ‖M.gradG (thetaHat M α β θ₀ n ω)‖ *
          ‖(matSInv M α β θ₀ n ω).toEuclideanLin (stochGradZ M α β θ₀ n ω)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (2 * M.d_Φ) * (2 * M.d_Φ) :=
          mul_le_mul (M.norm_gradG_le _) hZ_n (norm_nonneg _)
            (mul_nonneg zero_le_two M.d_Φ_pos.le)
      _ = 4 * M.d_Φ ^ 2 := by ring
  have hmono := condExp_mono (m := M.ℱ n) (hT_int (n + 1))
    (((hT_int n).sub hL_int).add (hQ_int.const_mul K))
    (by
      filter_upwards [M.norm_Φ_le_at n] with ω hω
      exact M.one_step_risk_bound hα hβ θ₀ n ω hω)
  have hce_T := condExp_of_stronglyMeasurable (M.ℱ.le n) (hT_adapt n) (hT_int n)
  have hce_add := condExp_add ((hT_int n).sub hL_int) (hQ_int.const_mul K) (M.ℱ n)
  have hce_sub := condExp_sub (hT_int n) hL_int (M.ℱ n)
  have hce_smul := condExp_smul (μ := M.μ) K Q (M.ℱ n)
  have hL_pull : M.μ[L | M.ℱ n] =ᵐ[M.μ] driftB M α β θ₀ n := by
    have hL_coord : L = ∑ i : Fin d, fun ω ↦
        ((matSInv M α β θ₀ n ω).transpose.toEuclideanLin
          (M.gradG (thetaHat M α β θ₀ n ω))).ofLp i * (stochGradZ M α β θ₀ n ω).ofLp i := by
      ext ω
      have hsymm : (matSInv M α β θ₀ n ω).IsSymm :=
        (matSInv_posDef M θ₀ hα hβ.le n ω).isHermitian.isSymm
      have hadj : L ω = ⟪(matSInv M α β θ₀ n ω).toEuclideanLin
          (M.gradG (thetaHat M α β θ₀ n ω)), stochGradZ M α β θ₀ n ω⟫ := by
        dsimp only [L]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hij := congr_fun (congr_fun hsymm i) j
        simp only [Matrix.transpose_apply] at hij
        rw [hij]
        ring
      rw [hadj]
      simp only [hsymm.eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_apply,
        mul_comm]
    have hZ_int : Integrable (stochGradZ M α β θ₀ n) M.μ := by
      refine Integrable.of_bound hsm_Z.aestronglyMeasurable (2 * M.d_Φ) ?_
      filter_upwards [M.norm_Φ_le_at n] with ω hω
      rw [stochGradZ_def, norm_smul, Real.norm_eq_abs]
      have hy := M.Y_mem_Icc n ω
      have habs : |Real.sigmoid ⟪thetaHat M α β θ₀ n ω, M.Φ (n + 1) ω⟫ - M.Y (n + 1) ω| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [Real.sigmoid_pos ⟪thetaHat M α β θ₀ n ω, M.Φ (n + 1) ω⟫,
          Real.sigmoid_lt_one ⟪thetaHat M α β θ₀ n ω, M.Φ (n + 1) ω⟫, hy.1, hy.2]
      exact mul_le_mul habs hω (norm_nonneg _) zero_le_two
    have hZ_ce := M.condExp_stochGradZ_ae_eq α β θ₀ n
    have hsm_coeff : ∀ i : Fin d, StronglyMeasurable[M.ℱ n]
        (fun ω ↦ ((matSInv M α β θ₀ n ω).transpose.toEuclideanLin
          (M.gradG (thetaHat M α β θ₀ n ω))).ofLp i) := fun i ↦ by
      have hmS : Measurable[M.ℱ n] (matSInv M α β θ₀ n) :=
        ((stronglyAdapted_iterates M θ₀ α β).2.2.1 n).measurable
      have hmG : Measurable[M.ℱ n] (fun ω ↦ M.gradG (thetaHat M α β θ₀ n ω)) :=
        (M.continuous_gradG.comp_stronglyMeasurable
          ((stronglyAdapted_iterates M θ₀ α β).1 n)).measurable
      have hm_c : Measurable[M.ℱ n]
          (fun ω ↦ ((matSInv M α β θ₀ n ω).transpose.toEuclideanLin
            (M.gradG (thetaHat M α β θ₀ n ω))).ofLp i) := by
        have heq : (fun ω ↦ ((matSInv M α β θ₀ n ω).transpose.toEuclideanLin
            (M.gradG (thetaHat M α β θ₀ n ω))).ofLp i) =
            fun ω ↦ ∑ j : Fin d, matSInv M α β θ₀ n ω j i *
              (M.gradG (thetaHat M α β θ₀ n ω)).ofLp j := by
          ext ω
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        rw [heq]
        refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        exact ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp hmS)).mul
          ((measurable_pi_apply j).comp (((PiLp.continuous_ofLp 2 _).measurable).comp hmG))
      exact hm_c.stronglyMeasurable
    have hbdd_coeff : ∀ (i : Fin d) (ω : Ω),
        |((matSInv M α β θ₀ n ω).transpose.toEuclideanLin
          (M.gradG (thetaHat M α β θ₀ n ω))).ofLp i| ≤ 2 * M.d_Φ := fun i ω ↦ by
      have hsymm : (matSInv M α β θ₀ n ω).IsSymm :=
        (matSInv_posDef M θ₀ hα hβ.le n ω).isHermitian.isSymm
      rw [hsymm.eq]
      have hop : ‖(matSInv M α β θ₀ n ω).toEuclideanLin (M.gradG (thetaHat M α β θ₀ n ω))‖ ≤
          ‖matSInv M α β θ₀ n ω‖ * ‖M.gradG (thetaHat M α β θ₀ n ω)‖ := by
        change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matSInv M α β θ₀ n ω)
          (M.gradG (thetaHat M α β θ₀ n ω))‖ ≤ _
        exact ContinuousLinearMap.le_opNorm _ _
      have hcoord_le := PiLp.norm_apply_le
        ((matSInv M α β θ₀ n ω).toEuclideanLin (M.gradG (thetaHat M α β θ₀ n ω))) i
      rw [Real.norm_eq_abs] at hcoord_le
      exact hcoord_le.trans
        (hop.trans ((mul_le_mul (norm_matSInv_le_one M θ₀ hα hβ.le n ω) (M.norm_gradG_le _)
          (norm_nonneg _) zero_le_one).trans (by rw [one_mul])))
    have hprod_int : ∀ i : Fin d, Integrable (fun ω ↦
        ((matSInv M α β θ₀ n ω).transpose.toEuclideanLin
          (M.gradG (thetaHat M α β θ₀ n ω))).ofLp i * (stochGradZ M α β θ₀ n ω).ofLp i) M.μ :=
      fun i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hZ_int).bdd_mul
        ((hsm_coeff i).mono (M.ℱ.le n)).aestronglyMeasurable
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hbdd_coeff i ω)
    have hce_sum : M.μ[∑ i : Fin d, fun ω ↦
        ((matSInv M α β θ₀ n ω).transpose.toEuclideanLin
          (M.gradG (thetaHat M α β θ₀ n ω))).ofLp i *
          (stochGradZ M α β θ₀ n ω).ofLp i | M.ℱ n] =ᵐ[M.μ]
        ∑ i : Fin d, M.μ[fun ω ↦
          ((matSInv M α β θ₀ n ω).transpose.toEuclideanLin
            (M.gradG (thetaHat M α β θ₀ n ω))).ofLp i *
            (stochGradZ M α β θ₀ n ω).ofLp i | M.ℱ n] := by
      suffices h : ∀ s : Finset (Fin d),
          Integrable (∑ i ∈ s, fun ω ↦
            ((matSInv M α β θ₀ n ω).transpose.toEuclideanLin
              (M.gradG (thetaHat M α β θ₀ n ω))).ofLp i *
              (stochGradZ M α β θ₀ n ω).ofLp i) M.μ ∧
          M.μ[∑ i ∈ s, fun ω ↦
            ((matSInv M α β θ₀ n ω).transpose.toEuclideanLin
              (M.gradG (thetaHat M α β θ₀ n ω))).ofLp i *
              (stochGradZ M α β θ₀ n ω).ofLp i | M.ℱ n] =ᵐ[M.μ]
            ∑ i ∈ s, M.μ[fun ω ↦
              ((matSInv M α β θ₀ n ω).transpose.toEuclideanLin
                (M.gradG (thetaHat M α β θ₀ n ω))).ofLp i *
                (stochGradZ M α β θ₀ n ω).ofLp i | M.ℱ n] from
        (h Finset.univ).2
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
          refine ⟨integrable_zero _ _ _, ?_⟩
          simp only [Finset.sum_empty, condExp_zero, EventuallyEq.rfl]
      | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          refine ⟨(hprod_int a).add ih.1, ?_⟩
          filter_upwards [condExp_add (hprod_int a) ih.1 (M.ℱ n), ih.2] with ω h1 h2
          simp only [Finset.sum_apply, Pi.add_apply] at h1 h2 ⊢
          rw [h1, h2]
    have hcoord_pull : ∀ i : Fin d,
        M.μ[fun ω ↦
            ((matSInv M α β θ₀ n ω).transpose.toEuclideanLin
              (M.gradG (thetaHat M α β θ₀ n ω))).ofLp i *
              (stochGradZ M α β θ₀ n ω).ofLp i | M.ℱ n] =ᵐ[M.μ]
          fun ω ↦ ((matSInv M α β θ₀ n ω).transpose.toEuclideanLin
              (M.gradG (thetaHat M α β θ₀ n ω))).ofLp i *
            (M.gradG (thetaHat M α β θ₀ n ω)).ofLp i := fun i ↦ by
      have hi_int : Integrable (fun ω ↦ (stochGradZ M α β θ₀ n ω).ofLp i) M.μ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hZ_int
      have hZ_i_ce : M.μ[fun ω ↦ (stochGradZ M α β θ₀ n ω).ofLp i | M.ℱ n] =ᵐ[M.μ]
          fun ω ↦ (M.gradG (thetaHat M α β θ₀ n ω)).ofLp i := by
        let Fi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
          fun a φ y ↦ (Real.sigmoid ⟪a, φ⟫ - max (-1) (min 1 y)) *
            if ‖φ‖ ≤ M.d_Φ then φ.ofLp i else 0
        have hFi_meas : Measurable
            (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
              Fi p.1 p.2.1 p.2.2) := by
          have h1 : Measurable
              (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
                Real.sigmoid ⟪p.1, p.2.1⟫ - max (-1) (min 1 p.2.2)) :=
            ((by fun_prop : Continuous Real.sigmoid).measurable.comp
              (continuous_fst.inner (continuous_fst.comp continuous_snd)).measurable).sub
              ((measurable_const :
                  Measurable fun _ : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
                    (-1 : ℝ)).max
                ((measurable_const :
                    Measurable fun _ : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
                      (1 : ℝ)).min (measurable_snd.comp measurable_snd)))
          have h2 : Measurable
              (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
                if ‖p.2.1‖ ≤ M.d_Φ then p.2.1.ofLp i else 0) :=
            Measurable.ite (measurableSet_le
              (continuous_norm.comp (continuous_fst.comp continuous_snd)).measurable
              measurable_const)
              ((measurable_pi_apply i).comp
                (((PiLp.continuous_ofLp 2 _).measurable).comp
                  (measurable_fst.comp measurable_snd)))
              measurable_const
          exact h1.smul h2
        have hFi_bdd : ∀ a φ y, ‖Fi a φ y‖ ≤ 2 * M.d_Φ := fun a φ y ↦ by
          dsimp only [Fi]
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |Real.sigmoid ⟪a, φ⟫ - max (-1) (min 1 y)| ≤ 2 := by
            rw [abs_le]
            constructor
            · linarith [Real.sigmoid_pos ⟪a, φ⟫,
                max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left (1 : ℝ) y)]
            · linarith [Real.sigmoid_lt_one ⟪a, φ⟫, le_max_left (-1 : ℝ) (min 1 y)]
          have h2 : |if ‖φ‖ ≤ M.d_Φ then φ.ofLp i else 0| ≤ M.d_Φ := by
            split_ifs with hφ
            · have hc := PiLp.norm_apply_le φ i
              rw [Real.norm_eq_abs] at hc
              exact hc.trans hφ
            · simp [M.d_Φ_pos.le]
          exact mul_le_mul h1 h2 (abs_nonneg _) zero_le_two
        have hclip : ∀ (k : ℕ) (a : EuclideanSpace ℝ (Fin d)), ∀ᵐ ω ∂M.μ,
            Fi a (M.Φ (k + 1) ω) (M.Y (k + 1) ω) =
              (Real.sigmoid ⟪a, M.Φ (k + 1) ω⟫ - M.Y (k + 1) ω) * (M.Φ (k + 1) ω).ofLp i := by
          intro k a
          filter_upwards [M.norm_Φ_le_at k] with ω hω
          have hy := M.Y_mem_Icc k ω
          have hmy : max (-1 : ℝ) (min 1 (M.Y (k + 1) ω)) = M.Y (k + 1) ω := by
            rw [min_eq_right hy.2, max_eq_right (by linarith [hy.1])]
          simp [Fi, hmy, hω]
        have hce := M.condExp_comp_indep_ae_eq n
          ((stronglyAdapted_iterates M θ₀ α β).1 n).measurable hFi_meas hFi_bdd
        have hlhs : (fun ω ↦ (stochGradZ M α β θ₀ n ω).ofLp i) =ᵐ[M.μ]
            fun ω ↦ Fi (thetaHat M α β θ₀ n ω) (M.Φ (n + 1) ω) (M.Y (n + 1) ω) := by
          filter_upwards [M.norm_Φ_le_at n] with ω hω
          have hy := M.Y_mem_Icc n ω
          have hmy : max (-1 : ℝ) (min 1 (M.Y (n + 1) ω)) = M.Y (n + 1) ω := by
            rw [min_eq_right hy.2, max_eq_right (by linarith [hy.1])]
          simp [Fi, stochGradZ_def, hmy, hω]
        refine (condExp_congr_ae hlhs).trans ?_
        filter_upwards [hce] with ω hω
        rw [hω]
        have hint_proj :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
            (M.integrable_gradG_integrand (thetaHat M α β θ₀ n ω))
        change _ = (M.gradG (thetaHat M α β θ₀ n ω)).ofLp i at hint_proj
        rw [← hint_proj]
        refine integral_congr_ae ?_
        filter_upwards [hclip 0 (thetaHat M α β θ₀ n ω)] with ω' hω'
        simpa [WithLp.ofLp_smul] using hω'
      have hpull := condExp_mul_of_stronglyMeasurable_left (hsm_coeff i) (hprod_int i) hi_int
      filter_upwards [hpull, hZ_i_ce] with ω h1 h2
      change M.μ[(fun ω' ↦ ((matSInv M α β θ₀ n ω').transpose.toEuclideanLin
          (M.gradG (thetaHat M α β θ₀ n ω'))).ofLp i) *
        (fun ω' ↦ (stochGradZ M α β θ₀ n ω').ofLp i) | M.ℱ n] ω = _
      rw [h1]
      simp only [Pi.mul_apply]
      rw [h2]
    rw [hL_coord]
    filter_upwards [hce_sum, ae_all_iff.mpr hcoord_pull] with ω hs hc
    simp only [Finset.sum_apply] at hs
    rw [hs]
    simp only [hc, driftB]
    have hsymm : (matSInv M α β θ₀ n ω).IsSymm :=
      (matSInv_posDef M θ₀ hα hβ.le n ω).isHermitian.isSymm
    rw [hsymm.eq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  filter_upwards [hmono, hce_add, hce_sub, hce_smul, hL_pull] with ω hm ha hs hsm hL
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hm ha hs hsm
  change M.μ[fun x ↦ K * Q x | M.ℱ n] ω = K * M.μ[Q | M.ℱ n] ω at hsm
  rw [hce_T] at hs
  dsimp only [driftA, T, K] at hm ha hs hsm ⊢
  linarith

/-- **Summability of the Robbins–Siegmund perturbation series**
(`main.tex`, Appendix A, Equations (37)–(40),
`\label{hsna_conv_ps_eq20}`):
$\sum_{n=0}^\infty \mathcal{A}_n < \infty$ almost surely. -/
theorem ae_summable_driftA {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ, Summable (fun n ↦ driftA M α β θ₀ n ω) := by
  let K : ℝ := (4 + 1 / (8 * β)) * M.d_Φ ^ 2
  have hK_pos : 0 < K := by
    have hd : 0 < M.d_Φ := M.d_Φ_pos
    change 0 < (4 + 1 / (8 * β)) * M.d_Φ ^ 2
    positivity
  have hA_nn : ∀ n, ∀ᵐ ω ∂M.μ, 0 ≤ driftA M α β θ₀ n ω := fun n ↦ by
    let fQ : Ω → ℝ := fun ω' ↦ stepWeightC M α β θ₀ n ω' / (1 + stepGainG M α β θ₀ n ω') *
      ‖(matSInv M α β θ₀ n ω').toEuclideanLin (M.Φ (n + 1) ω')‖ ^ 2
    have hce_nn : 0 ≤ᵐ[M.μ] M.μ[fQ | M.ℱ n] :=
      condExp_nonneg (ae_of_all M.μ fun ω' ↦ by
        have hSInv_pd := matSInv_posDef M θ₀ hα hβ.le n ω'
        have hc_nn := stepWeightC_nonneg M θ₀ hα hβ.le n ω'
        have hg_nn := shermanMorrisonGain_nonneg hSInv_pd hc_nn (M.Φ (n + 1) ω')
        exact mul_nonneg (div_nonneg hc_nn (add_nonneg zero_le_one hg_nn)) (sq_nonneg _))
    filter_upwards [hce_nn] with ω hω
    exact mul_nonneg hK_pos.le hω
  have hA_int : ∀ n, Integrable (driftA M α β θ₀ n) M.μ := fun n ↦
    integrable_condExp.const_mul K
  have htr_nn : ∀ (k : ℕ) (ω : Ω), 0 ≤ (matSInv M α β θ₀ k ω).trace := fun k ω ↦ by
    have hpd := matSInv_posDef M θ₀ hα hβ.le k ω
    rw [Matrix.trace]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have h := hpd.posSemidef.re_dotProduct_nonneg (Pi.single i 1)
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
  have htr_le : ∀ (k : ℕ) (ω : Ω), (matSInv M α β θ₀ k ω).trace ≤ (d : ℝ) := fun k ω ↦ by
    rw [Matrix.trace]
    calc ∑ i : Fin d, matSInv M α β θ₀ k ω i i
        ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ ?_
      _ = (d : ℝ) := by simp
    have hbasis : ‖(matSInv M α β θ₀ k ω).toEuclideanLin (EuclideanSpace.single i 1)‖ ≤
        ‖matSInv M α β θ₀ k ω‖ *
          ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ := by
      change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matSInv M α β θ₀ k ω)
        (EuclideanSpace.single i 1)‖ ≤ _
      exact ContinuousLinearMap.le_opNorm _ _
    have hsing_norm : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
      simp [EuclideanSpace.single, PiLp.norm_single]
    have hentry : |matSInv M α β θ₀ k ω i i| ≤
        ‖(matSInv M α β θ₀ k ω).toEuclideanLin (EuclideanSpace.single i 1)‖ := by
      have hle := PiLp.norm_apply_le
        ((matSInv M α β θ₀ k ω).toEuclideanLin (EuclideanSpace.single i 1)) i
      rw [Real.norm_eq_abs] at hle
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        EuclideanSpace.single, PiLp.single_apply] using hle
    rw [hsing_norm, mul_one] at hbasis
    exact (le_abs_self _).trans
      (hentry.trans (hbasis.trans (norm_matSInv_le_one M θ₀ hα hβ.le k ω)))
  have htr_int : ∀ k : ℕ, Integrable (fun ω ↦ (matSInv M α β θ₀ k ω).trace) M.μ := fun k ↦ by
    have hcont_tr : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.trace) :=
      continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply_apply i i
    have hsm : StronglyMeasurable (fun ω ↦ (matSInv M α β θ₀ k ω).trace) :=
      hcont_tr.comp_stronglyMeasurable
        (((stronglyAdapted_iterates M θ₀ α β).2.2.1 k).mono (M.ℱ.le k))
    refine Integrable.of_bound hsm.aestronglyMeasurable (d : ℝ) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (htr_nn k ω)]
    exact htr_le k ω
  have hsum_A_int : ∀ N : ℕ, Integrable (fun ω ↦ ∑ n ∈ Finset.range N, driftA M α β θ₀ n ω) M.μ :=
    fun N ↦ by
      induction N with
      | zero => simp
      | succ m ih =>
        have hrew : (fun ω ↦ ∑ n ∈ Finset.range (m + 1), driftA M α β θ₀ n ω) =
            (fun ω ↦ ∑ n ∈ Finset.range m, driftA M α β θ₀ n ω) + driftA M α β θ₀ m := by
          ext ω; simp [Finset.sum_range_succ]
        rw [hrew]
        exact ih.add (hA_int m)
  have hint_range : ∀ N : ℕ,
      ∫ ω, ∑ n ∈ Finset.range N, driftA M α β θ₀ n ω ∂M.μ =
        ∑ n ∈ Finset.range N, ∫ ω, driftA M α β θ₀ n ω ∂M.μ := fun N ↦ by
    induction N with
    | zero => simp
    | succ m ih =>
      have hrew : (fun ω ↦ ∑ n ∈ Finset.range (m + 1), driftA M α β θ₀ n ω) =
          (fun ω ↦ ∑ n ∈ Finset.range m, driftA M α β θ₀ n ω) + driftA M α β θ₀ m := by
        ext ω; simp [Finset.sum_range_succ]
      rw [hrew]
      refine (integral_add (hsum_A_int m) (hA_int m)).trans ?_
      rw [Finset.sum_range_succ, ih]
  have hpartial_int : ∀ N : ℕ,
      ∫ ω, ∑ n ∈ Finset.range N, driftA M α β θ₀ n ω ∂M.μ ≤ K * (d : ℝ) := fun N ↦ by
    rw [hint_range N]
    have hterm : ∀ n : ℕ, ∫ ω, driftA M α β θ₀ n ω ∂M.μ =
        K * (∫ ω, (matSInv M α β θ₀ n ω).trace ∂M.μ -
          ∫ ω, (matSInv M α β θ₀ (n + 1) ω).trace ∂M.μ) := fun n ↦ by
      dsimp only [driftA]
      rw [integral_const_mul, integral_condExp (M.ℱ.le n)]
      have htr_step : ∀ ω,
          stepWeightC M α β θ₀ n ω / (1 + stepGainG M α β θ₀ n ω) *
            ‖(matSInv M α β θ₀ n ω).toEuclideanLin (M.Φ (n + 1) ω)‖ ^ 2 =
          (matSInv M α β θ₀ n ω).trace - (matSInv M α β θ₀ (n + 1) ω).trace := fun ω ↦ by
        have hsymm : (matSInv M α β θ₀ n ω).IsSymm :=
          (matSInv_posDef M θ₀ hα hβ.le n ω).isHermitian.isSymm
        rw [matSInv_succ, trace_shermanMorrisonInv hsymm (stepWeightC M α β θ₀ n ω) (M.Φ (n + 1) ω)]
        rw [stepGainG_def]
        ring
      rw [integral_congr_ae (.of_forall htr_step), integral_sub (htr_int n) (htr_int (n + 1))]
    simp only [hterm]
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ ∫ ω, (matSInv M α β θ₀ k ω).trace ∂M.μ) N]
    have htr0 : ∫ ω, (matSInv M α β θ₀ 0 ω).trace ∂M.μ = (d : ℝ) := by
      simp [matSInv_zero, integral_const]
    have htrN_nn : 0 ≤ ∫ ω, (matSInv M α β θ₀ N ω).trace ∂M.μ :=
      integral_nonneg fun ω ↦ htr_nn N ω
    rw [htr0]
    exact mul_le_mul_of_nonneg_left (by linarith) hK_pos.le
  have h_ae_nn : ∀ᵐ ω ∂M.μ, ∀ n : ℕ, 0 ≤ driftA M α β θ₀ n ω := ae_all_iff.mpr hA_nn
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (driftA M α β θ₀ n ω)
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    ENNReal.measurable_ofReal.comp
      ((stronglyMeasurable_condExp.mono (M.ℱ.le n)).const_mul K).measurable
  have htsum_lint : ∫⁻ ω, ∑' n : ℕ, g n ω ∂M.μ ≤ ENNReal.ofReal (K * (d : ℝ)) := by
    rw [lintegral_tsum fun n ↦ (hg_meas n).aemeasurable, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    have hsum_eq : ∑ n ∈ Finset.range N, ∫⁻ ω, g n ω ∂M.μ =
        ENNReal.ofReal (∫ ω, ∑ n ∈ Finset.range N, driftA M α β θ₀ n ω ∂M.μ) := by
      rw [hint_range N, ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [ofReal_integral_eq_lintegral_ofReal (hA_int n) (hA_nn n)]
      · intro n _
        exact integral_nonneg_of_ae (hA_nn n)
    rw [hsum_eq]
    exact ENNReal.ofReal_le_ofReal (hpartial_int N)
  have htsum_lt_top : ∀ᵐ ω ∂M.μ, ∑' n : ℕ, g n ω < ⊤ :=
    ae_lt_top (Measurable.tsum hg_meas) (htsum_lint.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [h_ae_nn, htsum_lt_top] with ω hnn hlt
  let f : ℕ → ℝ≥0 := fun n ↦ ⟨driftA M α β θ₀ n ω, hnn n⟩
  have h_eq : (fun n ↦ (f n : ℝ≥0∞)) = (fun n ↦ g n ω) :=
    funext fun _ ↦ ENNReal.ofReal_coe_nnreal.symm
  have hf_top : (∑' n : ℕ, (f n : ℝ≥0∞)) ≠ ⊤ := by
    rw [h_eq]
    exact hlt.ne
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hf_top)

end LogisticRegressionModel

end Papers.arxiv_2512_01790

end
