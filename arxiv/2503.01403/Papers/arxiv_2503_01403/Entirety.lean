module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import «Papers».arxiv_2503_01403.FundamentalSolution

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Entirety of $\psi(x, \mu)$ and the Characteristic Function $\Delta(\mu)$

Proves holomorphicity (entirety) in $\mu \in \mathbb{C}$ of the gauge-transformed Volterra
solution, the fundamental solution $\psi(x, \mu) = (\psi_1(x, \mu), \psi_2(x, \mu))^T$ for every
$x \in [0, \pi]$, and the characteristic function
$$\Delta(\mu) = \sin\beta\,\psi_1(\pi, \mu) + \cos\beta\,\psi_2(\pi, \mu)$$
(equation (13)), and establishes that the zeros of $\Delta(\mu)$ coincide with the eigenvalues
of the boundary value problem $L$.

## Main declarations

- `Papers.arxiv_2503_01403.differentiable_gaugeVolterraSol`: entirety of the gauge-transformed
  Volterra solution in $\mu \in \mathbb{C}$.
- `Papers.arxiv_2503_01403.differentiable_psiLeft`,
  `Papers.arxiv_2503_01403.differentiable_psiRight`,
  `Papers.arxiv_2503_01403.differentiable_psi`: entirety of $\psi_1(x, \mu)$ and
  $\psi_2(x, \mu)$ in $\mu \in \mathbb{C}$.
- `Papers.arxiv_2503_01403.characteristicFunction`: the characteristic function $\Delta(\mu)$
  of equation (13).
- `Papers.arxiv_2503_01403.differentiable_characteristicFunction`: entirety of $\Delta(\mu)$ in
  the spectral parameter $\mu \in \mathbb{C}$ (see `README.md#formalization-notes`).
- `Papers.arxiv_2503_01403.characteristicFunction_eq_zero_iff_isEigenvalue`: characterization
  of eigenvalues of $L$ as zeros of $\Delta(\mu)$.

## Source correspondence

- Entirety of $\psi(x, \mu)$ in $\mu$ and characteristic function $\Delta(\mu)$ (equation (13)):
  `main.tex`, lines 157–159 and 439–451.
-/

@[expose] public section

open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology NNReal

namespace Papers.arxiv_2503_01403

private lemma continuous_parametric_int_joint {a : ℝ} {G : ℂ → ℝ → ℂ}
    (hGc : Continuous (Function.uncurry G)) :
    Continuous fun p : ℂ × ℝ ↦ ∫ t in a..p.2, G p.1 t := by
  rw [continuous_iff_continuousAt]
  rintro ⟨μ₀, x₀⟩
  change Tendsto (fun p : ℂ × ℝ ↦ ∫ t in a..p.2, G p.1 t) (𝓝 (μ₀, x₀))
    (𝓝 (∫ t in a..x₀, G μ₀ t))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let B_x := max (|a - x₀| + 1) 1
  have hBx : 0 < B_x := by positivity
  let lo := min a (x₀ - 1)
  let hi := max a (x₀ + 1)
  let K_box : Set (ℂ × ℝ) := Metric.closedBall μ₀ 1 ×ˢ Icc lo hi
  have hKbox : IsCompact K_box := (isCompact_closedBall μ₀ 1).prod isCompact_Icc
  have huc := hKbox.uniformContinuousOn_of_continuous hGc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * B_x)) (div_pos hε (mul_pos two_pos hBx))
  have hprim : Continuous fun x : ℝ ↦ ∫ t in a..x, G μ₀ t :=
    continuous_primitive (a := a) fun y₁ y₂ ↦
      (hGc.comp (Continuous.prodMk_right μ₀)).intervalIntegrable y₁ y₂
  have hnear0 := Metric.tendsto_nhds.mp (hprim.tendsto x₀) (ε / 2) (half_pos hε)
  have hball_μ : Metric.ball μ₀ (min δ 1) ∈ 𝓝 μ₀ :=
    Metric.ball_mem_nhds μ₀ (lt_min hδ_pos zero_lt_one)
  have hball_x : Metric.ball x₀ 1 ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ zero_lt_one
  filter_upwards [(nhds_prod_eq (x := μ₀) (y := x₀)) ▸
      Filter.prod_mem_prod hball_μ (Filter.inter_mem hball_x hnear0)]
    with ⟨μ, x⟩ ⟨hμ, hx1, hx2⟩
  simp only [Metric.mem_ball, Set.mem_ofPred_eq, dist_eq_norm] at hμ hx1 hx2 ⊢
  have hμ1 : ‖μ - μ₀‖ < 1 := lt_of_lt_of_le hμ (min_le_right _ _)
  have hμδ : ‖μ - μ₀‖ < δ := lt_of_lt_of_le hμ (min_le_left _ _)
  have hx_abs : |x - x₀| < 1 := by simpa [Real.norm_eq_abs] using hx1
  have hxa_le : |x - a| ≤ B_x := by
    calc |x - a| = |(x - x₀) - (a - x₀)| := by ring_nf
      _ ≤ |x - x₀| + |a - x₀| := abs_sub _ _
      _ ≤ 1 + |a - x₀| := by linarith
      _ ≤ B_x := by
        have h1 : |a - x₀| + 1 ≤ B_x := le_max_left (|a - x₀| + 1) 1
        linarith
  have hint1 : IntervalIntegrable (G μ) volume a x :=
    (hGc.comp (Continuous.prodMk_right μ)).intervalIntegrable a x
  have hint0 : IntervalIntegrable (G μ₀) volume a x :=
    (hGc.comp (Continuous.prodMk_right μ₀)).intervalIntegrable a x
  have hsplit : (∫ t in a..x, G μ t) - (∫ t in a..x₀, G μ₀ t) =
      (∫ t in a..x, (G μ t - G μ₀ t)) + ((∫ t in a..x, G μ₀ t) - (∫ t in a..x₀, G μ₀ t)) := by
    rw [intervalIntegral.integral_sub hint1 hint0]; ring
  rw [hsplit]
  have hdiff_le : ‖∫ t in a..x, (G μ t - G μ₀ t)‖ ≤ (ε / (2 * B_x)) * |x - a| := by
    refine norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    have ht_box : t ∈ Icc lo hi := by
      have ht' := uIoc_subset_uIcc ht
      rw [mem_uIcc] at ht'
      rcases ht' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(min_le_left _ _).trans h1,
          h2.trans (le_trans (by linarith [abs_lt.mp hx_abs]) (le_max_right _ _))⟩
      · exact ⟨le_trans (min_le_right _ _) (by linarith [abs_lt.mp hx_abs]),
          h2.trans (le_max_left _ _)⟩
    have hp1 : (μ, t) ∈ K_box :=
      ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hμ1.le), ht_box⟩
    have hp0 : (μ₀, t) ∈ K_box := ⟨Metric.mem_closedBall_self zero_le_one, ht_box⟩
    have hdist : dist (μ, t) (μ₀, t) < δ := by
      rw [Prod.dist_eq, dist_eq_norm, dist_self]
      exact max_lt hμδ hδ_pos
    rw [← dist_eq_norm]
    exact (hδ (μ, t) hp1 (μ₀, t) hp0 hdist).le
  calc ‖(∫ t in a..x, (G μ t - G μ₀ t)) +
          ((∫ t in a..x, G μ₀ t) - (∫ t in a..x₀, G μ₀ t))‖
      ≤ ‖∫ t in a..x, (G μ t - G μ₀ t)‖ + ‖(∫ t in a..x, G μ₀ t) - (∫ t in a..x₀, G μ₀ t)‖ :=
        norm_add_le _ _
    _ < (ε / (2 * B_x)) * B_x + ε / 2 := by
        have h1 : (ε / (2 * B_x)) * |x - a| ≤ (ε / (2 * B_x)) * B_x :=
          mul_le_mul_of_nonneg_left hxa_le (by positivity)
        linarith
    _ = ε := by field_simp [hBx.ne']; ring

private lemma continuous_gaugePicardIter_joint (m : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    (a : ℝ) {w₁₀ w₂₀ : ℂ → ℂ} (hw₁c : Continuous w₁₀) (hw₂c : Continuous w₂₀) (k : ℕ) :
    Continuous fun p : ℂ × ℝ ↦ gaugePicardIter m V p.1 a (w₁₀ p.1) (w₂₀ p.1) k p.2 := by
  have hrho : Continuous (rho V) := continuous_rho hV
  induction k with
  | zero => exact hw₁c.fst'.prodMk hw₂c.fst'
  | succ k ih =>
    have hc_int : ∀ (s : ℝ) (g : ℂ → ℝ → ℂ), Continuous (Function.uncurry g) →
        Continuous fun p : ℂ × ℝ ↦ ∫ t in a..p.2,
          Complex.exp ((s : ℂ) * I * p.1 * ((p.2 - t : ℝ) : ℂ)) *
            Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) * g p.1 t := by
      intro s g hg
      have hrew : (fun p : ℂ × ℝ ↦ ∫ t in a..p.2,
          Complex.exp ((s : ℂ) * I * p.1 * ((p.2 - t : ℝ) : ℂ)) *
            Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) * g p.1 t) =
          fun p : ℂ × ℝ ↦ Complex.exp ((s : ℂ) * I * p.1 * (p.2 : ℂ)) * ∫ t in a..p.2,
            Complex.exp (-(s : ℂ) * I * p.1 * (t : ℂ)) *
              Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) * g p.1 t := by
        ext p
        rw [← intervalIntegral.integral_const_mul]
        refine integral_congr fun t _ ↦ ?_
        have hexp : Complex.exp ((s : ℂ) * I * p.1 * ((p.2 - t : ℝ) : ℂ)) =
            Complex.exp ((s : ℂ) * I * p.1 * (p.2 : ℂ)) *
              Complex.exp (-(s : ℂ) * I * p.1 * (t : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      rw [hrew]
      refine (by fun_prop : Continuous fun p : ℂ × ℝ ↦
        Complex.exp ((s : ℂ) * I * p.1 * (p.2 : ℂ))).mul ?_
      refine continuous_parametric_int_joint (a := a) (G := fun μ t ↦
        Complex.exp (-(s : ℂ) * I * μ * (t : ℂ)) *
          Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) * g μ t) ?_
      fun_prop (disch := exact hg)
    have hc1 := hc_int (-1) (fun μ t ↦ (gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) k t).2)
      (continuous_snd.comp ih)
    have hc2 := hc_int 1 (fun μ t ↦ (gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) k t).1)
      (continuous_fst.comp ih)
    have heq1 : (fun p : ℂ × ℝ ↦ ∫ t in a..p.2,
        Complex.exp (-I * p.1 * ((p.2 - t : ℝ) : ℂ)) *
          Complex.exp (-2 * I * (rho V t : ℂ)) *
          (gaugePicardIter m V p.1 a (w₁₀ p.1) (w₂₀ p.1) k t).2) =
        fun p : ℂ × ℝ ↦ ∫ t in a..p.2,
          Complex.exp (((-1 : ℝ) : ℂ) * I * p.1 * ((p.2 - t : ℝ) : ℂ)) *
            Complex.exp (((-1 : ℝ) : ℂ) * 2 * I * (rho V t : ℂ)) *
            (gaugePicardIter m V p.1 a (w₁₀ p.1) (w₂₀ p.1) k t).2 := by
      ext p; refine integral_congr fun t _ ↦ ?_
      simp only [Complex.ofReal_neg, Complex.ofReal_one]; ring_nf
    have heq2 : (fun p : ℂ × ℝ ↦ ∫ t in a..p.2,
        Complex.exp (I * p.1 * ((p.2 - t : ℝ) : ℂ)) *
          Complex.exp (2 * I * (rho V t : ℂ)) *
          (gaugePicardIter m V p.1 a (w₁₀ p.1) (w₂₀ p.1) k t).1) =
        fun p : ℂ × ℝ ↦ ∫ t in a..p.2,
          Complex.exp (((1 : ℝ) : ℂ) * I * p.1 * ((p.2 - t : ℝ) : ℂ)) *
            Complex.exp (((1 : ℝ) : ℂ) * 2 * I * (rho V t : ℂ)) *
            (gaugePicardIter m V p.1 a (w₁₀ p.1) (w₂₀ p.1) k t).1 := by
      ext p; refine integral_congr fun t _ ↦ ?_
      simp only [Complex.ofReal_one]; ring_nf
    have h1_full : Continuous fun p : ℂ × ℝ ↦
        Complex.exp (-I * p.1 * ((p.2 - a : ℝ) : ℂ)) * w₁₀ p.1 +
          I * (m : ℂ) * ∫ t in a..p.2,
            Complex.exp (-I * p.1 * ((p.2 - t : ℝ) : ℂ)) *
              Complex.exp (-2 * I * (rho V t : ℂ)) *
              (gaugePicardIter m V p.1 a (w₁₀ p.1) (w₂₀ p.1) k t).2 := by
      have hterm1 : Continuous fun p : ℂ × ℝ ↦
          Complex.exp (-I * p.1 * ((p.2 - a : ℝ) : ℂ)) * w₁₀ p.1 := by fun_prop
      exact hterm1.add (continuous_const.mul (heq1 ▸ hc1))
    have h2_full : Continuous fun p : ℂ × ℝ ↦
        Complex.exp (I * p.1 * ((p.2 - a : ℝ) : ℂ)) * w₂₀ p.1 -
          I * (m : ℂ) * ∫ t in a..p.2,
            Complex.exp (I * p.1 * ((p.2 - t : ℝ) : ℂ)) *
              Complex.exp (2 * I * (rho V t : ℂ)) *
              (gaugePicardIter m V p.1 a (w₁₀ p.1) (w₂₀ p.1) k t).1 := by
      have hterm1 : Continuous fun p : ℂ × ℝ ↦
          Complex.exp (I * p.1 * ((p.2 - a : ℝ) : ℂ)) * w₂₀ p.1 := by fun_prop
      exact hterm1.sub (continuous_const.mul (heq2 ▸ hc2))
    exact h1_full.prodMk h2_full

private lemma gaugePicardIter_joint_diff (m : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    (a : ℝ) {w₁₀ w₂₀ : ℂ → ℂ} (hw₁d : Differentiable ℂ w₁₀) (hw₂d : Differentiable ℂ w₂₀) :
    ∀ k : ℕ, ∃ df₁ df₂ : ℂ → ℝ → ℂ,
      Continuous (Function.uncurry df₁) ∧
      Continuous (Function.uncurry df₂) ∧
      ∀ (μ : ℂ) (x : ℝ),
        HasDerivAt (fun z ↦ (gaugePicardIter m V z a (w₁₀ z) (w₂₀ z) k x).1) (df₁ μ x) μ ∧
        HasDerivAt (fun z ↦ (gaugePicardIter m V z a (w₁₀ z) (w₂₀ z) k x).2) (df₂ μ x) μ := by
  have hrho : Continuous (rho V) := continuous_rho hV
  intro k
  induction k with
  | zero =>
    refine ⟨fun μ _ ↦ deriv w₁₀ μ, fun μ _ ↦ deriv w₂₀ μ,
      (hw₁d.contDiff.continuous_deriv le_rfl).comp continuous_fst,
      (hw₂d.contDiff.continuous_deriv le_rfl).comp continuous_fst,
      fun μ _ ↦ ⟨(hw₁d μ).hasDerivAt, (hw₂d μ).hasDerivAt⟩⟩
  | succ k ih =>
    obtain ⟨df₁, df₂, hdf₁c, hdf₂c, hdf⟩ := ih
    have hj := continuous_gaugePicardIter_joint m hV a hw₁d.continuous hw₂d.continuous k
    have hstep_diff : ∀ (s sgn : ℝ) (w₀ : ℂ → ℂ) (hw₀d : Differentiable ℂ w₀)
        (g dg : ℂ → ℝ → ℂ) (hgc : Continuous (Function.uncurry g))
        (hdgc : Continuous (Function.uncurry dg))
        (hdg : ∀ (μ : ℂ) (t : ℝ), HasDerivAt (fun z ↦ g z t) (dg μ t) μ),
        ∃ df : ℂ → ℝ → ℂ, Continuous (Function.uncurry df) ∧
          ∀ (μ : ℂ) (x : ℝ), HasDerivAt (fun z ↦
            Complex.exp ((s : ℂ) * I * z * ((x - a : ℝ) : ℂ)) * w₀ z +
              (sgn : ℂ) * I * (m : ℂ) * ∫ t in a..x,
                Complex.exp ((s : ℂ) * I * z * ((x - t : ℝ) : ℂ)) *
                  Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) * g z t) (df μ x) μ := by
      intro s sgn w₀ hw₀d g dg hgc hdgc hdg
      let F : ℂ → ℝ → ℝ → ℂ := fun μ x t ↦
        Complex.exp ((s : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) * g μ t
      let F' : ℂ → ℝ → ℝ → ℂ := fun μ x t ↦
        ((s : ℂ) * I * ((x - t : ℝ) : ℂ) *
          Complex.exp ((s : ℂ) * I * μ * ((x - t : ℝ) : ℂ))) *
          Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) * g μ t +
        Complex.exp ((s : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) * dg μ t
      have hFc : Continuous fun q : (ℂ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2 := by
        dsimp only [F]
        fun_prop (disch := exact hgc.comp (continuous_fst.fst'.prodMk continuous_snd))
      have hF'c : Continuous fun q : (ℂ × ℝ) × ℝ ↦ F' q.1.1 q.1.2 q.2 := by
        dsimp only [F']
        fun_prop (disch := first
          | exact hgc.comp (continuous_fst.fst'.prodMk continuous_snd)
          | exact hdgc.comp (continuous_fst.fst'.prodMk continuous_snd))
      refine ⟨fun μ x ↦
        ((s : ℂ) * I * ((x - a : ℝ) : ℂ) *
          Complex.exp ((s : ℂ) * I * μ * ((x - a : ℝ) : ℂ))) * w₀ μ +
        Complex.exp ((s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) * deriv w₀ μ +
        (sgn : ℂ) * I * (m : ℂ) * ∫ t in a..x, F' μ x t, ?_, fun μ x ↦ ?_⟩
      · let G₁ : ℂ → ℝ → ℂ := fun μ t ↦
          Complex.exp (-(s : ℂ) * I * μ * (t : ℂ)) *
            Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) * g μ t
        let G₂ : ℂ → ℝ → ℂ := fun μ t ↦
          ((-(s : ℂ) * I * (t : ℂ) * Complex.exp (-(s : ℂ) * I * μ * (t : ℂ))) *
            Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) * g μ t +
          Complex.exp (-(s : ℂ) * I * μ * (t : ℂ)) *
            Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) * dg μ t)
        have hG₁c : Continuous (Function.uncurry G₁) := by
          dsimp only [Function.uncurry, G₁]; fun_prop (disch := exact hgc)
        have hG₂c : Continuous (Function.uncurry G₂) := by
          dsimp only [Function.uncurry, G₂]
          fun_prop (disch := first | exact hgc | exact hdgc)
        have hint_c : Continuous fun p : ℂ × ℝ ↦ ∫ t in a..p.2, F' p.1 p.2 t := by
          have hrew : (fun p : ℂ × ℝ ↦ ∫ t in a..p.2, F' p.1 p.2 t) =
              fun p : ℂ × ℝ ↦ Complex.exp ((s : ℂ) * I * p.1 * (p.2 : ℂ)) *
                (((s : ℂ) * I * (p.2 : ℂ)) * (∫ t in a..p.2, G₁ p.1 t) +
                  (∫ t in a..p.2, G₂ p.1 t)) := by
            ext p
            have hi1 : IntervalIntegrable (G₁ p.1) volume a p.2 :=
              (hG₁c.comp (Continuous.prodMk_right p.1)).intervalIntegrable a p.2
            have hi2 : IntervalIntegrable (G₂ p.1) volume a p.2 :=
              (hG₂c.comp (Continuous.prodMk_right p.1)).intervalIntegrable a p.2
            rw [← intervalIntegral.integral_const_mul,
              ← intervalIntegral.integral_add (hi1.const_mul _) hi2,
              ← intervalIntegral.integral_const_mul]
            refine integral_congr fun t _ ↦ ?_
            have hexp : Complex.exp ((s : ℂ) * I * p.1 * ((p.2 - t : ℝ) : ℂ)) =
                Complex.exp ((s : ℂ) * I * p.1 * (p.2 : ℂ)) *
                  Complex.exp (-(s : ℂ) * I * p.1 * (t : ℂ)) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            dsimp only [F', G₁, G₂]; rw [hexp]; push_cast; ring
          rw [hrew]
          have hJ1 := continuous_parametric_int_joint (a := a) hG₁c
          have hJ2 := continuous_parametric_int_joint (a := a) hG₂c
          fun_prop (disch := first | exact hJ1 | exact hJ2)
        have hdw : Continuous (deriv w₀) := hw₀d.contDiff.continuous_deriv le_rfl
        have hw₀c : Continuous fun p : ℂ × ℝ ↦ w₀ p.1 := hw₀d.continuous.comp continuous_fst
        have ht1 : Continuous fun p : ℂ × ℝ ↦
            ((s : ℂ) * I * ((p.2 - a : ℝ) : ℂ) *
              Complex.exp ((s : ℂ) * I * p.1 * ((p.2 - a : ℝ) : ℂ))) * w₀ p.1 := by
          have ha : Continuous fun p : ℂ × ℝ ↦ (s : ℂ) * I * ((p.2 - a : ℝ) : ℂ) :=
            continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_snd.sub continuous_const))
          have hb : Continuous fun p : ℂ × ℝ ↦
              Complex.exp ((s : ℂ) * I * p.1 * ((p.2 - a : ℝ) : ℂ)) := by fun_prop
          exact (ha.mul hb).mul hw₀c
        have ht2 : Continuous fun p : ℂ × ℝ ↦
            Complex.exp ((s : ℂ) * I * p.1 * ((p.2 - a : ℝ) : ℂ)) * deriv w₀ p.1 := by
          fun_prop (disch := exact hdw.comp continuous_fst)
        exact (ht1.add ht2).add (continuous_const.mul hint_c)
      · have hd_exp : HasDerivAt (fun z : ℂ ↦ Complex.exp ((s : ℂ) * I * z * ((x - a : ℝ) : ℂ)))
            ((s : ℂ) * I * ((x - a : ℝ) : ℂ) *
              Complex.exp ((s : ℂ) * I * μ * ((x - a : ℝ) : ℂ))) μ := by
          have hlin : HasDerivAt (fun z : ℂ ↦ (s : ℂ) * I * z * ((x - a : ℝ) : ℂ))
              ((s : ℂ) * I * ((x - a : ℝ) : ℂ)) μ := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using
              ((hasDerivAt_id μ).const_mul ((s : ℂ) * I * ((x - a : ℝ) : ℂ)))
          simpa [mul_comm, mul_left_comm, mul_assoc] using hlin.cexp
        have hd_int : HasDerivAt (fun z ↦ ∫ t in a..x, F z x t) (∫ t in a..x, F' μ x t) μ := by
          have hfderiv : ∀ (z : ℂ) (t : ℝ),
              HasFDerivAt (fun w ↦ F w x t)
                (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (F' z x t)) z := by
            intro z t
            dsimp only [F, F']
            have hlin : HasDerivAt (fun w : ℂ ↦ (s : ℂ) * I * w * ((x - t : ℝ) : ℂ))
                ((s : ℂ) * I * ((x - t : ℝ) : ℂ)) z := by
              simpa [mul_comm, mul_left_comm, mul_assoc] using
                ((hasDerivAt_id z).const_mul ((s : ℂ) * I * ((x - t : ℝ) : ℂ)))
            have hde : HasDerivAt (fun w : ℂ ↦
                Complex.exp ((s : ℂ) * I * w * ((x - t : ℝ) : ℂ)) *
                  Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)))
                (((s : ℂ) * I * ((x - t : ℝ) : ℂ) *
                  Complex.exp ((s : ℂ) * I * z * ((x - t : ℝ) : ℂ))) *
                  Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ))) z := by
              convert (hlin.cexp).mul_const (Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ))) using 1
              ring
            exact (hde.mul (hdg z t)).hasFDerivAt
          have hF'_clm : Continuous fun p : ℂ × ℝ ↦ fderiv ℂ (fun w ↦ F w x p.2) p.1 := by
            have heq : (fun p : ℂ × ℝ ↦ fderiv ℂ (fun w ↦ F w x p.2) p.1) =
                fun p : ℂ × ℝ ↦
                  ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (F' p.1 x p.2) := by
              ext p : 1; exact (hfderiv p.1 p.2).fderiv
            rw [heq]
            exact (ContinuousLinearMap.smulRightL ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)).continuous.comp
              (hF'c.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
          have hFc_x : Continuous fun p : ℂ × ℝ ↦ F p.1 x p.2 :=
            hFc.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
          have hfd := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
            (μ := volume) (a := a) (b := x) (f := fun w t ↦ F w x t)
            (Metric.ball_mem_nhds μ zero_lt_one)
            hFc_x.continuousOn
            (fun t _ z _ ↦ (hfderiv z t).differentiableAt.differentiableWithinAt)
            hF'_clm.continuousOn
          have hval : (∫ t in a..x, fderiv ℂ (fun w ↦ F w x t) μ) (1 : ℂ) =
              ∫ t in a..x, F' μ x t := by
            have hF'_int : IntervalIntegrable (fun t ↦ F' μ x t) volume a x :=
              Continuous.intervalIntegrable
                (hF'c.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)) a x
            have heq_int : (∫ t in a..x, fderiv ℂ (fun w ↦ F w x t) μ) =
                (ContinuousLinearMap.smulRightL ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ))
                  (∫ t in a..x, F' μ x t) := by
              have hfun : (fun t ↦ fderiv ℂ (fun w ↦ F w x t) μ) =
                  fun t ↦ (ContinuousLinearMap.smulRightL ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)) (F' μ x t) :=
                funext fun t ↦ (hfderiv μ t).fderiv
              rw [hfun,
                ← (ContinuousLinearMap.smulRightL ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)).intervalIntegral_comp_comm
                  hF'_int]
            rw [heq_int]
            simp
          simpa [hval] using hfd.hasDerivAt
        exact (hd_exp.mul (hw₀d μ).hasDerivAt).add (hd_int.const_mul ((sgn : ℂ) * I * (m : ℂ)))
    obtain ⟨df₁', hdf₁'c, hdf₁'⟩ := hstep_diff (-1) 1 w₁₀ hw₁d
      (fun μ t ↦ (gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) k t).2) df₂
      (continuous_snd.comp hj) hdf₂c (fun μ t ↦ (hdf μ t).2)
    obtain ⟨df₂', hdf₂'c, hdf₂'⟩ := hstep_diff 1 (-1) w₂₀ hw₂d
      (fun μ t ↦ (gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) k t).1) df₁
      (continuous_fst.comp hj) hdf₁c (fun μ t ↦ (hdf μ t).1)
    refine ⟨df₁', df₂', hdf₁'c, hdf₂'c, fun μ x ↦ ⟨?_, ?_⟩⟩
    · have hrew1 : (fun z ↦ (gaugePicardIter m V z a (w₁₀ z) (w₂₀ z) (k + 1) x).1) =
          fun z ↦ Complex.exp (((-1 : ℝ) : ℂ) * I * z * ((x - a : ℝ) : ℂ)) * w₁₀ z +
            ((1 : ℝ) : ℂ) * I * (m : ℂ) * ∫ t in a..x,
              Complex.exp (((-1 : ℝ) : ℂ) * I * z * ((x - t : ℝ) : ℂ)) *
                Complex.exp (((-1 : ℝ) : ℂ) * 2 * I * (rho V t : ℂ)) *
                (gaugePicardIter m V z a (w₁₀ z) (w₂₀ z) k t).2 := by
        ext z; simp only [gaugePicardIter, gaugePicardStep]
        simp only [Complex.ofReal_neg, Complex.ofReal_one]; ring_nf
      rw [hrew1]; exact hdf₁' μ x
    · have hrew2 : (fun z ↦ (gaugePicardIter m V z a (w₁₀ z) (w₂₀ z) (k + 1) x).2) =
          fun z ↦ Complex.exp (((1 : ℝ) : ℂ) * I * z * ((x - a : ℝ) : ℂ)) * w₂₀ z +
            ((-1 : ℝ) : ℂ) * I * (m : ℂ) * ∫ t in a..x,
              Complex.exp (((1 : ℝ) : ℂ) * I * z * ((x - t : ℝ) : ℂ)) *
                Complex.exp (((1 : ℝ) : ℂ) * 2 * I * (rho V t : ℂ)) *
                (gaugePicardIter m V z a (w₁₀ z) (w₂₀ z) k t).1 := by
        ext z; simp only [gaugePicardIter, gaugePicardStep]
        simp only [Complex.ofReal_neg, Complex.ofReal_one]; ring_nf
      rw [hrew2]; exact hdf₂' μ x

/-- Holomorphicity (entirety) of the gauge-transformed Volterra solution in $\mu \in \mathbb{C}$. -/
theorem differentiable_gaugeVolterraSol (m : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    {a b : ℝ} (hab : a ≤ b) {w₁₀ w₂₀ : ℂ → ℂ}
    (hw₁d : Differentiable ℂ w₁₀) (hw₂d : Differentiable ℂ w₂₀)
    {x : ℝ} (hx : x ∈ Icc a b) :
    Differentiable ℂ (fun μ ↦ (gaugeVolterraSol m V μ a (w₁₀ μ) (w₂₀ μ) x).1) ∧
    Differentiable ℂ (fun μ ↦ (gaugeVolterraSol m V μ a (w₁₀ μ) (w₂₀ μ) x).2) := by
  have hj0 := continuous_gaugePicardIter_joint m hV a hw₁d.continuous hw₂d.continuous 0
  have hj1 := continuous_gaugePicardIter_joint m hV a hw₁d.continuous hw₂d.continuous 1
  have hdiff_cont : Continuous fun p : ℂ × ℝ ↦
      ‖gaugePicardIter m V p.1 a (w₁₀ p.1) (w₂₀ p.1) 1 p.2 -
        gaugePicardIter m V p.1 a (w₁₀ p.1) (w₂₀ p.1) 0 p.2‖ :=
    (hj1.sub hj0).norm
  have hdiff_iter : ∀ k : ℕ,
      Differentiable ℂ (fun μ ↦ (gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) k x).1) ∧
      Differentiable ℂ (fun μ ↦ (gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) k x).2) := by
    intro k
    obtain ⟨df₁, df₂, _, _, hdf⟩ := gaugePicardIter_joint_diff m hV a hw₁d hw₂d k
    exact ⟨fun μ ↦ (hdf μ x).1.differentiableAt, fun μ ↦ (hdf μ x).2.differentiableAt⟩
  have hball_diff : ∀ μ₀ : ℂ,
      DifferentiableOn ℂ (fun μ ↦ (gaugeVolterraSol m V μ a (w₁₀ μ) (w₂₀ μ) x).1)
        (Metric.ball μ₀ 1) ∧
      DifferentiableOn ℂ (fun μ ↦ (gaugeVolterraSol m V μ a (w₁₀ μ) (w₂₀ μ) x).2)
        (Metric.ball μ₀ 1) := by
    intro μ₀
    let K_c : Set (ℂ × ℝ) := Metric.closedBall μ₀ 1 ×ˢ Icc a b
    have hKc : IsCompact K_c := (isCompact_closedBall μ₀ 1).prod isCompact_Icc
    obtain ⟨⟨μ₁, t₁⟩, _, hmax⟩ := hKc.exists_isMaxOn
      ⟨⟨μ₀, a⟩, Metric.mem_closedBall_self zero_le_one, left_mem_Icc.mpr hab⟩
      hdiff_cont.continuousOn
    set C := max ‖gaugePicardIter m V μ₁ a (w₁₀ μ₁) (w₂₀ μ₁) 1 t₁ -
      gaugePicardIter m V μ₁ a (w₁₀ μ₁) (w₂₀ μ₁) 0 t₁‖ 0
    have hC : 0 ≤ C := le_max_right _ _
    set R := |m| * Real.exp ((‖μ₀‖ + 1) * (b - a)) * (b - a)
    have hsum : Summable fun k : ℕ ↦ C * (R ^ k / (k.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial R).mul_left C
    have hterm_bound : ∀ (k : ℕ) (μ : ℂ), μ ∈ Metric.ball μ₀ 1 →
        ‖gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) (k + 1) x -
          gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) k x‖ ≤
          C * (R ^ k / (k.factorial : ℝ)) := by
      intro k μ hμ
      have hμ_im : |μ.im| ≤ ‖μ₀‖ + 1 := by
        have h1 : |μ.im| ≤ ‖μ‖ := Complex.abs_im_le_norm μ
        have h2 : ‖μ‖ ≤ ‖μ₀‖ + 1 := by
          have hd : dist μ μ₀ < 1 := Metric.mem_ball.mp hμ
          rw [dist_eq_norm] at hd
          linarith [norm_sub_norm_le μ μ₀]
        linarith
      have hK_le : |m| * Real.exp (|μ.im| * (b - a)) * (b - a) ≤ R := by
        have hba : 0 ≤ b - a := sub_nonneg.mpr hab
        dsimp only [R]; gcongr
      have hind : ∀ (j : ℕ) (t : ℝ), t ∈ Icc a b →
          ‖gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) (j + 1) t -
            gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) j t‖ ≤
            C * (|m| * Real.exp (|μ.im| * (b - a))) ^ j * (t - a) ^ j / (j.factorial : ℝ) := by
        intro j
        induction j with
        | zero =>
          intro t ht
          have hmem : (μ, t) ∈ K_c := ⟨Metric.ball_subset_closedBall hμ, ht⟩
          calc ‖gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) 1 t -
                  gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) 0 t‖
              ≤ ‖gaugePicardIter m V μ₁ a (w₁₀ μ₁) (w₂₀ μ₁) 1 t₁ -
                  gaugePicardIter m V μ₁ a (w₁₀ μ₁) (w₂₀ μ₁) 0 t₁‖ := hmax hmem
            _ ≤ C := le_max_left _ 0
            _ = C * (|m| * Real.exp (|μ.im| * (b - a))) ^ 0 *
                  (t - a) ^ 0 / ((0 : ℕ).factorial : ℝ) := by simp
        | succ j ihj =>
          intro t ht
          simp only [gaugePicardIter]
          have hstep := gaugePicardStep_sub_bound m hV μ (w₁₀ μ) (w₂₀ μ)
            (continuous_gaugePicardIter m hV μ a (w₁₀ μ) (w₂₀ μ) (j + 1))
            (continuous_gaugePicardIter m hV μ a (w₁₀ μ) (w₂₀ μ) j)
            (fun s hs ↦ by
              calc ‖gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) (j + 1) s -
                      gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) j s‖
                  ≤ C * (|m| * Real.exp (|μ.im| * (b - a))) ^ j *
                      (s - a) ^ j / (j.factorial : ℝ) := ihj s hs
                _ = (C * (|m| * Real.exp (|μ.im| * (b - a))) ^ j) *
                      (s - a) ^ j / (j.factorial : ℝ) := by ring) ht
          calc ‖gaugePicardStep m V μ a (w₁₀ μ) (w₂₀ μ)
                  (gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) (j + 1)) t -
                gaugePicardStep m V μ a (w₁₀ μ) (w₂₀ μ)
                  (gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) j) t‖
              ≤ (|m| * Real.exp (|μ.im| * (b - a)) *
                  (C * (|m| * Real.exp (|μ.im| * (b - a))) ^ j)) *
                  (t - a) ^ (j + 1) / ((j + 1).factorial : ℝ) := hstep
            _ = C * (|m| * Real.exp (|μ.im| * (b - a))) ^ (j + 1) *
                  (t - a) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
                rw [pow_succ']; ring
      have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
      have hxa_le : x - a ≤ b - a := sub_le_sub_right hx.2 a
      calc ‖gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) (k + 1) x -
              gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) k x‖
          ≤ C * (|m| * Real.exp (|μ.im| * (b - a))) ^ k * (x - a) ^ k / (k.factorial : ℝ) :=
            hind k x hx
        _ ≤ C * (|m| * Real.exp (|μ.im| * (b - a))) ^ k * (b - a) ^ k / (k.factorial : ℝ) := by
            gcongr
        _ = C * ((|m| * Real.exp (|μ.im| * (b - a)) * (b - a)) ^ k / (k.factorial : ℝ)) := by
            rw [mul_assoc, mul_div_assoc, ← mul_pow]
        _ ≤ C * (R ^ k / (k.factorial : ℝ)) := by gcongr
    have hsum_point : ∀ μ : ℂ, Summable fun k : ℕ ↦
        gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) (k + 1) x -
          gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) k x := by
      intro μ
      obtain ⟨Cμ, _, hbμ⟩ := gaugePicardIter_diff_bound m hV μ hab (w₁₀ μ) (w₂₀ μ)
      exact Summable.of_norm_bounded
        ((Real.summable_pow_div_factorial
          (|m| * Real.exp (|μ.im| * (b - a)) * (b - a))).mul_left Cμ)
        (fun k ↦ hbμ k x hx)
    have htsum1 : DifferentiableOn ℂ (fun μ ↦ ∑' k : ℕ,
        (gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) (k + 1) x -
          gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) k x).1) (Metric.ball μ₀ 1) :=
      Complex.differentiableOn_tsum_of_summable_norm hsum
        (fun k ↦ ((hdiff_iter (k + 1)).1.sub (hdiff_iter k).1).differentiableOn)
        Metric.isOpen_ball
        (fun k μ hμ ↦ (norm_fst_le _).trans (hterm_bound k μ hμ))
    have htsum2 : DifferentiableOn ℂ (fun μ ↦ ∑' k : ℕ,
        (gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) (k + 1) x -
          gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) k x).2) (Metric.ball μ₀ 1) :=
      Complex.differentiableOn_tsum_of_summable_norm hsum
        (fun k ↦ ((hdiff_iter (k + 1)).2.sub (hdiff_iter k).2).differentiableOn)
        Metric.isOpen_ball
        (fun k μ hμ ↦ (norm_snd_le _).trans (hterm_bound k μ hμ))
    refine ⟨?_, ?_⟩
    · have heq1 : (fun μ ↦ (gaugeVolterraSol m V μ a (w₁₀ μ) (w₂₀ μ) x).1) =
          fun μ ↦ w₁₀ μ + ∑' k : ℕ,
            (gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) (k + 1) x -
              gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) k x).1 := by
        ext μ; simp only [gaugeVolterraSol, Prod.fst_add]; congr 1
        exact (ContinuousLinearMap.fst ℂ ℂ ℂ).map_tsum (hsum_point μ)
      rw [heq1]; exact hw₁d.differentiableOn.add htsum1
    · have heq2 : (fun μ ↦ (gaugeVolterraSol m V μ a (w₁₀ μ) (w₂₀ μ) x).2) =
          fun μ ↦ w₂₀ μ + ∑' k : ℕ,
            (gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) (k + 1) x -
              gaugePicardIter m V μ a (w₁₀ μ) (w₂₀ μ) k x).2 := by
        ext μ; simp only [gaugeVolterraSol, Prod.snd_add]; congr 1
        exact (ContinuousLinearMap.snd ℂ ℂ ℂ).map_tsum (hsum_point μ)
      rw [heq2]; exact hw₂d.differentiableOn.add htsum2
  refine ⟨fun μ₀ ↦ (hball_diff μ₀).1.differentiableAt (Metric.ball_mem_nhds μ₀ zero_lt_one),
    fun μ₀ ↦ (hball_diff μ₀).2.differentiableAt (Metric.ball_mem_nhds μ₀ zero_lt_one)⟩

/-- Entirety of $\psi_1^-(x, \mu)$ and $\psi_2^-(x, \mu)$ in $\mu \in \mathbb{C}$ for every
fixed $x \in [0, \pi / 2]$. -/
theorem differentiable_psiLeft (L : DiscontinuousDiracProblem)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    Differentiable ℂ (fun μ ↦ psi₁Left L μ x) ∧
    Differentiable ℂ (fun μ ↦ psi₂Left L μ x) := by
  have hpi1 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨hd1, hd2⟩ := differentiable_gaugeVolterraSol L.m L.hV_cont hpi1
    (differentiable_const _) (differentiable_const _) hx
  refine ⟨?_, ?_⟩
  · exact ((hd1.const_mul _).add (hd2.const_mul _)).div_const 2
  · exact (((hd1.const_mul _).sub (hd2.const_mul _)).const_mul I).div_const 2

/-- Entirety of $\psi_1^+(x, \mu)$ and $\psi_2^+(x, \mu)$ in $\mu \in \mathbb{C}$ for every
fixed $x \in [\pi / 2, \pi]$. -/
theorem differentiable_psiRight (L : DiscontinuousDiracProblem)
    {x : ℝ} (hx : x ∈ Icc (Real.pi / 2) Real.pi) :
    Differentiable ℂ (fun μ ↦ psi₁Right L μ x) ∧
    Differentiable ℂ (fun μ ↦ psi₂Right L μ x) := by
  have hpi1 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hpi2 : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  obtain ⟨hdL1, hdL2⟩ := differentiable_gaugeVolterraSol L.m L.hV_cont hpi1
    (differentiable_const _) (differentiable_const _) (right_mem_Icc.mpr hpi1)
  obtain ⟨hd1, hd2⟩ := differentiable_gaugeVolterraSol L.m L.hV_cont hpi2
    ((hdL1.const_mul _).add (hdL2.const_mul _))
    ((hdL1.const_mul _).add (hdL2.const_mul _)) hx
  refine ⟨?_, ?_⟩
  · exact ((hd1.const_mul _).add (hd2.const_mul _)).div_const 2
  · exact (((hd1.const_mul _).sub (hd2.const_mul _)).const_mul I).div_const 2

/-- Entirety of $\psi_1(x, \mu)$ and $\psi_2(x, \mu)$ in $\mu \in \mathbb{C}$ for every
fixed $x \in [0, \pi]$. -/
theorem differentiable_psi (L : DiscontinuousDiracProblem)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) Real.pi) :
    Differentiable ℂ (fun μ ↦ psi₁ L μ x) ∧
    Differentiable ℂ (fun μ ↦ psi₂ L μ x) := by
  by_cases hlt : x < Real.pi / 2
  · simpa [psi₁, psi₂, hlt] using differentiable_psiLeft L ⟨hx.1, hlt.le⟩
  · have hge : Real.pi / 2 ≤ x := not_lt.mp hlt
    simpa [psi₁, psi₂, hlt] using differentiable_psiRight L ⟨hge, hx.2⟩

/-! ### Characteristic Function $\Delta(\mu)$ (Equation (13)) -/

/-- Characteristic function $\Delta(\mu) = \sin\beta\,\psi_1(\pi, \mu) +
\cos\beta\,\psi_2(\pi, \mu)$ of the discontinuous Dirac boundary value problem $L$
(equation (13)). -/
noncomputable def characteristicFunction (L : DiscontinuousDiracProblem) (μ : ℂ) : ℂ :=
  (Real.sin L.β : ℂ) * psi₁ L μ Real.pi + (Real.cos L.β : ℂ) * psi₂ L μ Real.pi

lemma characteristicFunction_eq_right (L : DiscontinuousDiracProblem) (μ : ℂ) :
    characteristicFunction L μ =
      (Real.sin L.β : ℂ) * psi₁Right L μ Real.pi +
        (Real.cos L.β : ℂ) * psi₂Right L μ Real.pi := by
  simp [characteristicFunction]

/-- Entirety of the characteristic function $\Delta(\mu)$ in $\mu \in \mathbb{C}$. -/
theorem differentiable_characteristicFunction (L : DiscontinuousDiracProblem) :
    Differentiable ℂ (characteristicFunction L) := by
  obtain ⟨hd1, hd2⟩ := differentiable_psi L ⟨Real.pi_pos.le, le_rfl⟩
  exact (hd1.const_mul _).add (hd2.const_mul _)

/-- The zeros of $\Delta(\mu)$ coincide with the eigenvalues of the discontinuous Dirac
boundary value problem $L$. -/
theorem characteristicFunction_eq_zero_iff_isEigenvalue (L : DiscontinuousDiracProblem) (μ : ℂ) :
    characteristicFunction L μ = 0 ↔ IsEigenvalue L μ := by
  constructor
  · intro hΔ
    refine ⟨psi₁Left L μ, psi₂Left L μ, psi₁Right L μ, psi₂Right L μ,
      psi_isDiracSolution L μ, ?_, ?_, ?_⟩
    · simp only [psi₁Left_zero, psi₂Left_zero]
      ring
    · simp only [characteristicFunction_eq_right] at hΔ
      linear_combination hΔ
    · by_contra hzero
      push Not at hzero
      simp only [psi₁Left_zero, psi₂Left_zero, Complex.ofReal_eq_zero, neg_eq_zero] at hzero
      have h1 := Real.sin_sq_add_cos_sq L.θ
      rw [hzero.1, hzero.2] at h1
      norm_num at h1
  · rintro ⟨y₁L, y₂L, y₁R, y₂R, hsol, hbc0, hbcπ, hnt⟩
    let c : ℂ := y₁L 0 * (Real.cos L.θ : ℂ) - y₂L 0 * (Real.sin L.θ : ℂ)
    have hsc : (Real.sin L.θ : ℂ) ^ 2 + (Real.cos L.θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq L.θ
    have hy₁₀ : y₁L 0 = c * (Real.cos L.θ : ℂ) := by
      dsimp only [c]
      linear_combination -y₁L 0 * hsc + (Real.sin L.θ : ℂ) * hbc0
    have hy₂₀ : y₂L 0 = c * (-(Real.sin L.θ : ℂ)) := by
      dsimp only [c]
      linear_combination -y₂L 0 * hsc + (Real.cos L.θ : ℂ) * hbc0
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_mul] at hy₁₀ hy₂₀
      exact hnt.elim (fun h ↦ h hy₁₀) (fun h ↦ h hy₂₀)
    obtain ⟨hc₁L, hc₂L, hc₁R, hc₂R, hodeL, hodeR, hj₁, hj₂⟩ := hsol
    have hinv_sol : IsDiracSolution L μ
        (fun x ↦ c⁻¹ * y₁L x) (fun x ↦ c⁻¹ * y₂L x)
        (fun x ↦ c⁻¹ * y₁R x) (fun x ↦ c⁻¹ * y₂R x) := by
      refine ⟨continuousOn_const.mul hc₁L, continuousOn_const.mul hc₂L,
        continuousOn_const.mul hc₁R, continuousOn_const.mul hc₂R,
        fun x hx ↦ ⟨?_, ?_⟩, fun x hx ↦ ⟨?_, ?_⟩, ?_, ?_⟩
      · convert (hodeL x hx).1.const_mul c⁻¹ using 1; ring
      · convert (hodeL x hx).2.const_mul c⁻¹ using 1; ring
      · convert (hodeR x hx).1.const_mul c⁻¹ using 1; ring
      · convert (hodeR x hx).2.const_mul c⁻¹ using 1; ring
      · dsimp only; rw [hj₁]; ring
      · dsimp only; rw [hj₂]; ring
    have hinv_y₁₀ : (fun x ↦ c⁻¹ * y₁L x) 0 = (Real.cos L.θ : ℂ) := by
      dsimp only; rw [hy₁₀, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    have hinv_y₂₀ : (fun x ↦ c⁻¹ * y₂L x) 0 = -(Real.sin L.θ : ℂ) := by
      dsimp only; rw [hy₂₀, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    have huniq := psi_unique L μ hinv_sol hinv_y₁₀ hinv_y₂₀
    have hpi_mem : Real.pi ∈ Icc (Real.pi / 2) Real.pi :=
      ⟨by linarith [Real.pi_pos], le_rfl⟩
    have hy₁π : y₁R Real.pi = c * psi₁Right L μ Real.pi := by
      have h1 : c⁻¹ * y₁R Real.pi = psi₁Right L μ Real.pi := (huniq.2 Real.pi hpi_mem).1
      rw [← h1, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
    have hy₂π : y₂R Real.pi = c * psi₂Right L μ Real.pi := by
      have h2 : c⁻¹ * y₂R Real.pi = psi₂Right L μ Real.pi := (huniq.2 Real.pi hpi_mem).2
      rw [← h2, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
    have hprod : c * characteristicFunction L μ = 0 := by
      simp only [characteristicFunction_eq_right]
      rw [hy₁π, hy₂π] at hbcπ
      linear_combination hbcπ
    exact (mul_eq_zero.mp hprod).resolve_left hc_ne

end Papers.arxiv_2503_01403
