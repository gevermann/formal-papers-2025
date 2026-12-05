module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenzi Odani, "Repeated Eigenvalues Imply
   Nodes? A Problem of Planar Differential Equations", arXiv:2503.04109,
   https://arxiv.org/abs/2503.04109v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04109.Definitions
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.MonotoneConvergence
import Papers.arxiv_2503_04109.DistinctNodeFocus
import Papers.arxiv_2503_04109.NormalForms

/-!
# Attracting Node Criterion for Non-Diagonalizable `C^{1,α}` Jordan Systems

Attractor and asymptotic-angle analysis for non-diagonalizable repeated-eigenvalue planar systems
of class $C^{1,\alpha}$ ($\alpha > 0$) in Kenzi Odani's preprint *"Repeated Eigenvalues Imply
Nodes? A Problem of Planar Differential Equations"* (`arXiv:2503.04109v1`).

When the Jacobian at an equilibrium is conjugated to the real Jordan normal form
$\begin{bmatrix} l & 0 \\ -l & l \end{bmatrix}$ with $l < 0$, the radial decay estimate
$r(t) \le r_0 e^{-k t}$ ($k = |l| / 4$) combines with the $O(r^{1 + \alpha})$ remainder bound to
trap the polar angular velocity between $a \cos^2 \theta(t) \mp b e^{-\mu t}$ ($a = |l|$,
$\mu = \alpha k$). Analyzing the barrier $h(t) = a \cos^2 \theta(t) - b e^{-\mu t}$ shows that
either $h(t) < 0$ eventually (forcing $\cos \theta(t) \to 0$ and $\theta(t) \to (n + 1/2)\pi$) or
$h(t) \ge 0$ persists forward from some large time $t_1$ (forcing $\theta(t)$ to be monotone
increasing and bounded away from $(n + 1/2)\pi$), yielding convergence of $\theta(t)$ and hence an
attracting node under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_04109.isAttractingNode_of_c1Alpha_jordan_neg`: a $C^{1,\alpha}$
  ($\alpha > 0$) planar vector field vanishing at $0 \in V$ with Jordan linearization
  $\begin{bmatrix} l & 0 \\ -l & l \end{bmatrix}$ ($l < 0$) has an attracting node at $0$.

## Source correspondence

- `main.tex` (`arXiv:2503.04109v1`, Section 2, Case 2 of the proof
  of the $C^{1,\alpha}$ criterion, lines 428–570, `\label{eqn:10}`–`\label{eqn:20}`).

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_04109

/-! ### 1. Linearization Dissipation and Polar Coordinate Formulas -/

private lemma jordan_apply_zero (l : ℝ) (v : E2) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) !![l, 0; -l, l] v 0 = l * v 0 := by
  rw [Matrix.toEuclideanCLM_apply_apply]
  simp [Fin.sum_univ_two]

private lemma jordan_apply_one (l : ℝ) (v : E2) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) !![l, 0; -l, l] v 1 = -l * v 0 + l * v 1 := by
  rw [Matrix.toEuclideanCLM_apply_apply]
  simp [Fin.sum_univ_two]

private lemma det_jordan_eq_sq (l : ℝ) :
    (!![l, 0; -l, l] : Matrix (Fin 2) (Fin 2) ℝ).det = l ^ 2 := by
  rw [Matrix.det_fin_two_of]; ring

private lemma inner_jordan_le {l : ℝ} (hl : l < 0) (v : E2) :
    inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) !![l, 0; -l, l] v) ≤ -(-l / 2) * ‖v‖ ^ 2 := by
  rw [inner_e2_eq, jordan_apply_zero, jordan_apply_one, norm_sq_e2]
  nlinarith [sq_nonneg (v 0 - v 1)]

private lemma isAngleLiftOn_coords {γ : ℝ → E2} {θ : ℝ → ℝ} {s : Set ℝ}
    (hθ : IsAngleLiftOn γ θ s) {t : ℝ} (ht : t ∈ s) :
    γ t 0 = ‖γ t‖ * Real.cos (θ t) ∧ γ t 1 = ‖γ t‖ * Real.sin (θ t) := by
  have hexp : e2EquivComplex (γ t) = (‖γ t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) :=
    (e2EquivComplex_unitDir_eq_exp_iff (hθ.ne_zero ht) (θ t)).mp (hθ.exp_eq ht)
  rw [Complex.exp_mul_I] at hexp
  have hre := congrArg Complex.re hexp
  have him := congrArg Complex.im hexp
  simp only [e2EquivComplex_apply_re, e2EquivComplex_apply_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
    Complex.I_im] at hre him
  exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_angle_jordan {g : E2 → E2} {V : Set E2} {l : ℝ} {x₀ : E2}
    {x : ℝ → E2} {θ : ℝ → ℝ}
    (hx : ODE.IsGlobalForwardODESol g V x₀ x) (hθ : IsAngleLiftOn x θ (Set.Ici 0))
    {t : ℝ} (ht : 0 < t) :
    let L : E2 →L[ℝ] E2 := Matrix.toEuclideanCLM (𝕜 := ℝ) !![l, 0; -l, l]
    HasDerivAt θ
      ((-l) * Real.cos (θ t) ^ 2 +
        (x t 0 * (g (x t) - L (x t)) 1 - x t 1 * (g (x t) - L (x t)) 0) / ‖x t‖ ^ 2) t := by
  intro L
  have hraw := hasDerivAt_isAngleLiftOn (γ' := fun s ↦ g (x s)) hθ ht (hx.hasDerivAt ht)
  obtain ⟨hx0_eq, _⟩ := isAngleLiftOn_coords hθ ht.le
  have hnorm_ne : ‖x t‖ ≠ 0 := norm_ne_zero_iff.mpr (hθ.ne_zero ht.le)
  have hg0_eq : g (x t) 0 = l * x t 0 + (g (x t) - L (x t)) 0 := by
    have hL0 : L (x t) 0 = l * x t 0 := jordan_apply_zero l (x t)
    simp only [PiLp.sub_apply]; linarith
  have hg1_eq : g (x t) 1 = -l * x t 0 + l * x t 1 + (g (x t) - L (x t)) 1 := by
    have hL1 : L (x t) 1 = -l * x t 0 + l * x t 1 := jordan_apply_one l (x t)
    simp only [PiLp.sub_apply]; linarith
  refine hraw.congr_deriv ?_
  simp only [e2EquivComplex_apply_re, e2EquivComplex_apply_im]
  rw [hg0_eq, hg1_eq, hx0_eq]
  field_simp [hnorm_ne]; ring

/-! ### 2. Radial Exponential Decay and Angular Differential Inequality -/

private lemma exists_radius_holder_jordan {g : E2 → E2} {l α r_attr c M : ℝ}
    (hl : l < 0) (hα : 0 < α) (hr_attr : 0 < r_attr) (hc : 0 < c) (hM : 0 < M)
    (hrem : ∀ u ∈ Metric.ball (0 : E2) c,
      ‖g u - Matrix.toEuclideanCLM (𝕜 := ℝ) !![l, 0; -l, l] u‖ ≤ M * ‖u‖ ^ (1 + α)) :
    ∃ d > 0, d < r_attr ∧ d < c ∧ M * d ^ α < (-l) / 4 ∧
      ∀ u : E2, ‖u‖ ≤ d → inner ℝ u (g u) ≤ -((-l) / 4) * ‖u‖ ^ 2 := by
  let δ₁ : ℝ := ((-l) / (8 * M)) ^ (1 / α)
  have hbase_pos : 0 < (-l) / (8 * M) := div_pos (neg_pos.mpr hl) (by positivity)
  have hδ₁_pos : 0 < δ₁ := Real.rpow_pos_of_pos hbase_pos (1 / α)
  let r₀ : ℝ := min r_attr c / 2
  have hr₀_pos : 0 < r₀ := half_pos (lt_min hr_attr hc)
  let d : ℝ := min r₀ δ₁
  have hd_pos : 0 < d := lt_min hr₀_pos hδ₁_pos
  have hd_lt_min : d < min r_attr c :=
    (min_le_left r₀ δ₁).trans_lt (half_lt_self (lt_min hr_attr hc))
  have hd_rpow : d ^ α ≤ (-l) / (8 * M) := by
    calc d ^ α ≤ δ₁ ^ α := Real.rpow_le_rpow hd_pos.le (min_le_right r₀ δ₁) hα.le
      _ = ((-l) / (8 * M)) ^ ((1 / α) * α) := (Real.rpow_mul hbase_pos.le (1 / α) α).symm
      _ = (-l) / (8 * M) := by rw [one_div_mul_cancel hα.ne', Real.rpow_one]
  have hMd : M * d ^ α < (-l) / 4 := by
    have hle : M * d ^ α ≤ (-l) / 8 := by
      calc M * d ^ α ≤ M * ((-l) / (8 * M)) := mul_le_mul_of_nonneg_left hd_rpow hM.le
        _ = (-l) / 8 := by field_simp [hM.ne']
    linarith
  refine ⟨d, hd_pos, hd_lt_min.trans_le (min_le_left r_attr c),
    hd_lt_min.trans_le (min_le_right r_attr c), hMd, fun u hu ↦ ?_⟩
  let L : E2 →L[ℝ] E2 := Matrix.toEuclideanCLM (𝕜 := ℝ) !![l, 0; -l, l]
  have hu_ball : u ∈ Metric.ball (0 : E2) c := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hu.trans_lt (hd_lt_min.trans_le (min_le_right r_attr c))
  have hrem_u : ‖g u - L u‖ ≤ ((-l) / 4) * ‖u‖ := by
    have hpow : ‖u‖ ^ (1 + α) = ‖u‖ * ‖u‖ ^ α := by
      rw [Real.rpow_add' (norm_nonneg u) (by linarith), Real.rpow_one]
    have hu_rpow : ‖u‖ ^ α ≤ d ^ α := Real.rpow_le_rpow (norm_nonneg u) hu hα.le
    calc ‖g u - L u‖ ≤ M * ‖u‖ ^ (1 + α) := hrem u hu_ball
      _ = (M * ‖u‖ ^ α) * ‖u‖ := by rw [hpow]; ring
      _ ≤ (M * d ^ α) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_rpow hM.le) (norm_nonneg u)
      _ ≤ ((-l) / 4) * ‖u‖ := mul_le_mul_of_nonneg_right hMd.le (norm_nonneg u)
  have hcs : inner ℝ u (g u - L u) ≤ ((-l) / 4) * ‖u‖ ^ 2 :=
    (real_inner_le_norm u (g u - L u)).trans
      ((mul_le_mul_of_nonneg_left hrem_u (norm_nonneg u)).trans_eq (by ring))
  have hsplit : inner ℝ u (g u) = inner ℝ u (L u) + inner ℝ u (g u - L u) := by
    rw [← inner_add_right, add_sub_cancel]
  have hlin : inner ℝ u (L u) ≤ -(-l / 2) * ‖u‖ ^ 2 := inner_jordan_le hl u
  linarith

private lemma norm_traj_le_mul_exp_jordan {g : E2 → E2} {V : Set E2} {k d : ℝ}
    {x₀ : E2} {x : ℝ → E2}
    (hk : 0 < k) (hd : 0 < d)
    (hdiss : ∀ u : E2, ‖u‖ ≤ d → inner ℝ u (g u) ≤ -k * ‖u‖ ^ 2)
    (hx₀ : x₀ ∈ Metric.ball (0 : E2) d)
    (hx : ODE.IsGlobalForwardODESol g V x₀ x) :
    ∀ t ≥ 0, ‖x t‖ ≤ d ∧ ‖x t‖ ≤ ‖x₀‖ * Real.exp (-k * t) := by
  intro t ht
  have hx₀_le : ‖x₀‖ ≤ d := by rw [Metric.mem_ball, dist_zero_right] at hx₀; exact hx₀.le
  have hbar := ODE.le_of_hasDerivWithinAt_le_neg_below_barrier
    (V := fun s ↦ ‖x s‖ ^ 2) (V' := fun s ↦ 2 * inner ℝ (x s) (g (x s)))
    (a := 0) (B := d ^ 2) (μ := 2 * k)
    (by positivity) (pow_pos hd 2) (hx.continuousOn.norm.fun_pow 2)
    (fun s hs ↦ ODE.hasDerivWithinAt_norm_sq (hx.hasDerivWithinAt_Ici hs))
    (by rw [hx.apply_zero]; exact pow_le_pow_left₀ (norm_nonneg x₀) hx₀_le 2)
    (fun s _ hWs ↦ by
      have hxs_le : ‖x s‖ ≤ d := by nlinarith [norm_nonneg (x s)]
      linarith [hdiss (x s) hxs_le])
    ht
  rw [hx.apply_zero, sub_zero] at hbar
  have hsq_exp : ‖x₀‖ ^ 2 * Real.exp (-(2 * k) * t) = (‖x₀‖ * Real.exp (-k * t)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  rw [hsq_exp] at hbar
  have hrhs_nn : 0 ≤ ‖x₀‖ * Real.exp (-k * t) :=
    mul_nonneg (norm_nonneg x₀) (Real.exp_nonneg (-k * t))
  exact ⟨by nlinarith [hbar.1, norm_nonneg (x t)], by nlinarith [hbar.2, norm_nonneg (x t)]⟩

private lemma angle_deriv_bounds_jordan {g : E2 → E2} {V : Set E2} {l α c M d : ℝ}
    {x₀ : E2} {x : ℝ → E2} {θ : ℝ → ℝ}
    (hα : 0 < α) (hM : 0 < M) (hdc : d < c)
    (hrem : ∀ u ∈ Metric.ball (0 : E2) c,
      ‖g u - Matrix.toEuclideanCLM (𝕜 := ℝ) !![l, 0; -l, l] u‖ ≤ M * ‖u‖ ^ (1 + α))
    (hx : ODE.IsGlobalForwardODESol g V x₀ x)
    (hθ : IsAngleLiftOn x θ (Set.Ici 0))
    (hx_bd : ∀ t ≥ 0, ‖x t‖ ≤ d ∧ ‖x t‖ ≤ ‖x₀‖ * Real.exp (-((-l) / 4) * t)) :
    ∃ θ' : ℝ → ℝ, (∀ t > 0, HasDerivAt θ (θ' t) t) ∧
      ∀ t > 0,
        (-l) * Real.cos (θ t) ^ 2 -
            (M * ‖x₀‖ ^ α) * Real.exp (-(α * ((-l) / 4)) * t) ≤ θ' t ∧
          θ' t ≤ (-l) * Real.cos (θ t) ^ 2 +
            (M * ‖x₀‖ ^ α) * Real.exp (-(α * ((-l) / 4)) * t) := by
  let L : E2 →L[ℝ] E2 := Matrix.toEuclideanCLM (𝕜 := ℝ) !![l, 0; -l, l]
  let ψ : ℝ → ℝ := fun t ↦
    (x t 0 * (g (x t) - L (x t)) 1 - x t 1 * (g (x t) - L (x t)) 0) / ‖x t‖ ^ 2
  let θ' : ℝ → ℝ := fun t ↦ (-l) * Real.cos (θ t) ^ 2 + ψ t
  refine ⟨θ', fun t ht ↦ hasDerivAt_angle_jordan hx hθ ht, fun t ht ↦ ?_⟩
  have hnorm_pos : 0 < ‖x t‖ := norm_pos_iff.mpr (hθ.ne_zero ht.le)
  obtain ⟨hxt_d, hxt_exp⟩ := hx_bd t ht.le
  have hxt_ball : x t ∈ Metric.ball (0 : E2) c := by
    rw [Metric.mem_ball, dist_zero_right]; exact hxt_d.trans_lt hdc
  have hrem_t : ‖g (x t) - L (x t)‖ ≤ M * (‖x t‖ * ‖x t‖ ^ α) := by
    have hpow : ‖x t‖ ^ (1 + α) = ‖x t‖ * ‖x t‖ ^ α := by
      rw [Real.rpow_add' hnorm_pos.le (by linarith), Real.rpow_one]
    exact (hrem (x t) hxt_ball).trans_eq (by rw [hpow])
  have hψ_abs : |ψ t| ≤ (M * ‖x₀‖ ^ α) * Real.exp (-(α * ((-l) / 4)) * t) := by
    have hcross : |x t 0 * (g (x t) - L (x t)) 1 - x t 1 * (g (x t) - L (x t)) 0| ≤
        ‖x t‖ * ‖g (x t) - L (x t)‖ := abs_cross_le_mul_norm (x t) (g (x t) - L (x t))
    have hrpow_le : ‖x t‖ ^ α ≤ ‖x₀‖ ^ α * Real.exp (-(α * ((-l) / 4)) * t) := by
      calc ‖x t‖ ^ α
          ≤ (‖x₀‖ * Real.exp (-((-l) / 4) * t)) ^ α :=
            Real.rpow_le_rpow hnorm_pos.le hxt_exp hα.le
        _ = ‖x₀‖ ^ α * (Real.exp (-((-l) / 4) * t)) ^ α :=
            Real.mul_rpow (norm_nonneg x₀) (Real.exp_nonneg _)
        _ = ‖x₀‖ ^ α * Real.exp (-(α * ((-l) / 4)) * t) := by
            rw [← Real.exp_mul]; congr 2; ring
    calc |ψ t|
        = |x t 0 * (g (x t) - L (x t)) 1 - x t 1 * (g (x t) - L (x t)) 0| / ‖x t‖ ^ 2 := by
          dsimp [ψ]; rw [abs_div, abs_of_pos (pow_pos hnorm_pos 2)]
      _ ≤ (‖x t‖ * ‖g (x t) - L (x t)‖) / ‖x t‖ ^ 2 :=
          div_le_div_of_nonneg_right hcross (sq_nonneg ‖x t‖)
      _ = ‖g (x t) - L (x t)‖ / ‖x t‖ := by field_simp [hnorm_pos.ne']
      _ ≤ (M * (‖x t‖ * ‖x t‖ ^ α)) / ‖x t‖ :=
          div_le_div_of_nonneg_right hrem_t hnorm_pos.le
      _ = M * ‖x t‖ ^ α := by field_simp [hnorm_pos.ne']
      _ ≤ M * (‖x₀‖ ^ α * Real.exp (-(α * ((-l) / 4)) * t)) :=
          mul_le_mul_of_nonneg_left hrpow_le hM.le
      _ = (M * ‖x₀‖ ^ α) * Real.exp (-(α * ((-l) / 4)) * t) := by ring
  obtain ⟨hψ_lo, hψ_hi⟩ := abs_le.mp hψ_abs
  dsimp [θ']; exact ⟨by linarith, by linarith⟩

/-! ### 3. Barrier Analysis for `h(t) = a cos² θ(t) - b e^{-μ t}` -/

private lemma tendsto_angle_of_cos_tendsto_zero {θ : ℝ → ℝ} {t₀ : ℝ}
    (hθ_cont : ContinuousOn θ (Set.Ici t₀))
    (hcos : Filter.Tendsto (fun t ↦ Real.cos (θ t)) Filter.atTop (𝓝 0)) :
    ∃ n : ℤ, Filter.Tendsto θ Filter.atTop (𝓝 (((n : ℝ) + 1 / 2) * Real.pi)) := by
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hcos (1 / 2) (by norm_num)
  let T₁ : ℝ := max T₀ t₀
  have hT₁_ge : t₀ ≤ T₁ := le_max_right T₀ t₀
  have hcos_lt : ∀ t ≥ T₁, |Real.cos (θ t)| < 1 / 2 := fun t ht ↦ by
    simpa [Real.dist_eq, sub_zero] using hT₀ t ((le_max_left T₀ t₀).trans ht)
  have hne_mul_pi : ∀ t ≥ T₁, ∀ k : ℤ, θ t ≠ (k : ℝ) * Real.pi := fun t ht k heq ↦ by
    have habs : |Real.cos (θ t)| = 1 := by rw [heq, Real.abs_cos_int_mul_pi]
    linarith [hcos_lt t ht]
  let n : ℤ := ⌊θ T₁ / Real.pi⌋
  have hT₁_lo : (n : ℝ) * Real.pi < θ T₁ :=
    lt_of_le_of_ne ((le_div_iff₀ Real.pi_pos).mp (Int.floor_le (θ T₁ / Real.pi)))
      (hne_mul_pi T₁ le_rfl n).symm
  have hT₁_hi : θ T₁ < ((n : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (θ T₁ / Real.pi))
  have hband : ∀ t ≥ T₁, (n : ℝ) * Real.pi < θ t ∧ θ t < ((n : ℝ) + 1) * Real.pi := by
    intro t ht
    have hcont_Icc : ContinuousOn θ (Set.Icc T₁ t) :=
      hθ_cont.mono fun u hu ↦ hT₁_ge.trans hu.1
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc' ht hcont_Icc ⟨hle, hT₁_lo.le⟩
      exact hne_mul_pi s hs.1 n hs_eq
    · by_contra hge; push Not at hge
      obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc ht hcont_Icc ⟨hT₁_hi.le, hge⟩
      have hs_eq' : θ s = ((n + 1 : ℤ) : ℝ) * Real.pi := by push_cast; exact hs_eq
      exact hne_mul_pi s hs.1 (n + 1) hs_eq'
  let φ : ℝ → ℝ := fun t ↦ θ t - (n : ℝ) * Real.pi
  have hcos_φ : Filter.Tendsto (fun t ↦ Real.cos (φ t)) Filter.atTop (𝓝 0) := by
    have hmul : Filter.Tendsto (fun t ↦ Real.cos (θ t) * Real.cos ((n : ℝ) * Real.pi))
        Filter.atTop (𝓝 0) := by
      simpa only [zero_mul] using hcos.mul_const (Real.cos ((n : ℝ) * Real.pi))
    refine hmul.congr fun t ↦ ?_
    dsimp [φ]; rw [Real.cos_sub, Real.sin_int_mul_pi, mul_zero, add_zero]
  have hφ_tend : Filter.Tendsto φ Filter.atTop (𝓝 (Real.pi / 2)) := by
    have harc := (Real.continuous_arccos.tendsto 0).comp hcos_φ
    rw [Real.arccos_zero] at harc
    refine harc.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop T₁] with t ht
    obtain ⟨hlo, hhi⟩ := hband t ht
    exact Real.arccos_cos (by dsimp [φ]; linarith) (by dsimp [φ]; linarith)
  refine ⟨n, ?_⟩
  have hsum := hφ_tend.add_const ((n : ℝ) * Real.pi)
  rw [show Real.pi / 2 + (n : ℝ) * Real.pi = ((n : ℝ) + 1 / 2) * Real.pi by ring] at hsum
  exact hsum.congr fun t ↦ by dsimp [φ]; ring

private lemma tendsto_angle_of_barrier_neg {θ : ℝ → ℝ} {a b μ t₀ : ℝ}
    (ha : 0 < a) (hμ : 0 < μ) (ht₀ : 0 ≤ t₀)
    (hθ_cont : ContinuousOn θ (Set.Ici 0))
    (hneg : ∀ t ≥ t₀, a * Real.cos (θ t) ^ 2 - b * Real.exp (-μ * t) < 0) :
    ∃ θstar : ℝ, Filter.Tendsto θ Filter.atTop (𝓝 θstar) := by
  have hexp_tend : Filter.Tendsto (fun t : ℝ ↦ (b / a) * Real.exp (-μ * t))
      Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero, neg_mul] using
      tendsto_const_nhds.mul
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ))
  have hsq_tend : Filter.Tendsto (fun t ↦ Real.cos (θ t) ^ 2) Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
      (Eventually.of_forall fun t ↦ sq_nonneg (Real.cos (θ t)))
      (by
        filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
        have hlt : a * Real.cos (θ t) ^ 2 < b * Real.exp (-μ * t) := by linarith [hneg t ht]
        rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm]
        exact hlt.le)
  have hcos_tend : Filter.Tendsto (fun t ↦ Real.cos (θ t)) Filter.atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      simpa only [Function.comp_def, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  obtain ⟨n, hn⟩ := tendsto_angle_of_cos_tendsto_zero
    (hθ_cont.mono (Ici_subset_Ici.mpr ht₀)) hcos_tend
  exact ⟨((n : ℝ) + 1 / 2) * Real.pi, hn⟩

private lemma hasDerivAt_barrier_jordan {θ : ℝ → ℝ} {a b μ s θ's : ℝ}
    (hθ_d : HasDerivAt θ θ's s) :
    HasDerivAt (fun t ↦ a * Real.cos (θ t) ^ 2 - b * Real.exp (-μ * t))
      (-2 * a * Real.cos (θ s) * Real.sin (θ s) * θ's + μ * b * Real.exp (-μ * s)) s := by
  have hcos : HasDerivAt (fun t ↦ Real.cos (θ t)) (-Real.sin (θ s) * θ's) s :=
    (Real.hasDerivAt_cos (θ s)).comp s hθ_d
  have hcos_sq : HasDerivAt (fun t ↦ a * Real.cos (θ t) ^ 2)
      (a * (2 * Real.cos (θ s) ^ (2 - 1) * (-Real.sin (θ s) * θ's))) s :=
    (hcos.pow 2).const_mul a
  have hexp : HasDerivAt (fun t ↦ b * Real.exp (-μ * t))
      (b * (Real.exp (-μ * s) * (-μ * 1))) s :=
    ((Real.hasDerivAt_exp (-μ * s)).comp s ((hasDerivAt_id s).const_mul (-μ))).const_mul b
  exact (hcos_sq.sub hexp).congr_deriv (by norm_num; ring)

private lemma barrier_deriv_pos_at_zero_crossing {a b μ s θs θ's h's : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ)
    (hexp_gt : 16 * a * b / μ ^ 2 < Real.exp (μ * s))
    (hs_zero : a * Real.cos θs ^ 2 - b * Real.exp (-μ * s) = 0)
    (hθ'_lo : a * Real.cos θs ^ 2 - b * Real.exp (-μ * s) ≤ θ's)
    (hθ'_hi : θ's ≤ a * Real.cos θs ^ 2 + b * Real.exp (-μ * s))
    (hh'_eq : h's = -2 * a * Real.cos θs * Real.sin θs * θ's + μ * b * Real.exp (-μ * s))
    (hh'_nonpos : h's ≤ 0) : False := by
  let E : ℝ := Real.exp (-μ * s)
  have hE_pos : 0 < E := Real.exp_pos (-μ * s)
  have hcos_sq : a * Real.cos θs ^ 2 = b * E := by dsimp [E]; linarith
  have hθ'_nonneg : 0 ≤ θ's := by linarith
  have hθ'_le_sum : θ's ≤ a * Real.cos θs ^ 2 + b * E := by dsimp [E]; exact hθ'_hi
  -- Eq. (17): cos(θ(s)) sin(θ(s)) θ'(s) = (μ b e^{-μ s} - h'(s)) / (2 a) > 0
  have hprod_pos : 0 < Real.cos θs * Real.sin θs * θ's := by
    have h2a_prod : 2 * a * (Real.cos θs * Real.sin θs * θ's) = μ * b * E - h's := by
      dsimp [E]; linarith
    have hrhs_pos : 0 < μ * b * E - h's := by
      have hμbE : 0 < μ * b * E := by positivity
      linarith
    nlinarith
  -- Eq. (18): cos(θ(s)) sin(θ(s)) > 0 and θ'(s) > 0
  have hθ'_pos : 0 < θ's := lt_of_le_of_ne hθ'_nonneg fun h0 ↦ by
    rw [← h0, mul_zero] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  have hcs_pos : 0 < Real.cos θs * Real.sin θs := by
    by_contra hle
    push Not at hle
    have hnp : Real.cos θs * Real.sin θs * θ's ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hθ'_pos.le
    linarith
  -- Eq. (19): lower bound on h'(s)
  let A_term : ℝ := μ * b * E
  let B_term : ℝ := 2 * a * Real.cos θs * Real.sin θs * (a * Real.cos θs ^ 2 + b * E)
  have h2acs_pos : 0 < 2 * a * Real.cos θs * Real.sin θs := by
    rw [mul_assoc (2 * a) (Real.cos θs) (Real.sin θs)]
    exact mul_pos (by positivity) hcs_pos
  have hh'_ge : A_term - B_term ≤ h's := by
    have hmul_le : 2 * a * Real.cos θs * Real.sin θs * θ's ≤ B_term :=
      mul_le_mul_of_nonneg_left hθ'_le_sum h2acs_pos.le
    dsimp [A_term, B_term, E] at hmul_le ⊢
    linarith
  -- Eq. (20): exact difference-of-squares identity and positivity
  have hsin_sq : a * Real.sin θs ^ 2 = a - b * E := by
    nlinarith [Real.sin_sq_add_cos_sq θs]
  have hE_inv : E * Real.exp (μ * s) = 1 := by
    dsimp [E]; rw [← Real.exp_add]; simp
  have hE3 : E ^ 3 = Real.exp (-3 * μ * s) := by
    dsimp [E]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hE4 : E ^ 4 = Real.exp (-4 * μ * s) := by
    dsimp [E]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hsq_id : A_term ^ 2 - B_term ^ 2 =
      μ ^ 2 * b ^ 2 * Real.exp (-3 * μ * s) * (Real.exp (μ * s) - 16 * a * b / μ ^ 2) +
        16 * b ^ 4 * Real.exp (-4 * μ * s) := by
    have hB_sq : B_term ^ 2 = 16 * a * b ^ 3 * E ^ 3 - 16 * b ^ 4 * E ^ 4 := by
      calc B_term ^ 2
          = 4 * (a * Real.cos θs ^ 2) * (a * Real.sin θs ^ 2) *
              (a * Real.cos θs ^ 2 + b * E) ^ 2 := by dsimp [B_term]; ring
        _ = 4 * (b * E) * (a - b * E) * (b * E + b * E) ^ 2 := by rw [hcos_sq, hsin_sq]
        _ = 16 * a * b ^ 3 * E ^ 3 - 16 * b ^ 4 * E ^ 4 := by ring
    have hA_sq : A_term ^ 2 = μ ^ 2 * b ^ 2 * E ^ 3 * Real.exp (μ * s) := by
      calc A_term ^ 2 = μ ^ 2 * b ^ 2 * E ^ 2 * 1 := by dsimp [A_term]; ring
        _ = μ ^ 2 * b ^ 2 * E ^ 2 * (E * Real.exp (μ * s)) := by rw [hE_inv]
        _ = μ ^ 2 * b ^ 2 * E ^ 3 * Real.exp (μ * s) := by ring
    rw [hA_sq, hB_sq, ← hE3, ← hE4]
    field_simp [hμ.ne']; ring
  have hdiff_sq_pos : 0 < A_term ^ 2 - B_term ^ 2 := by
    rw [hsq_id]
    have hgap_pos : 0 < Real.exp (μ * s) - 16 * a * b / μ ^ 2 := sub_pos.mpr hexp_gt
    have he3_pos : 0 < Real.exp (-3 * μ * s) := Real.exp_pos _
    have he4_pos : 0 < Real.exp (-4 * μ * s) := Real.exp_pos _
    positivity
  have hsum_pos : 0 < A_term + B_term := by
    have hA_pos : 0 < A_term := by positivity
    have hB_pos : 0 < B_term := by
      dsimp [B_term]; rw [hcos_sq]
      exact mul_pos h2acs_pos (by positivity)
    linarith
  have hh'_pos : 0 < h's := by nlinarith [sq_sub_sq A_term B_term]
  linarith

private lemma barrier_nonneg_of_ge {θ θ' : ℝ → ℝ} {a b μ t₀ t₁ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (ht₀_pos : 0 < t₀)
    (hexp_t₀ : 16 * a * b / μ ^ 2 < Real.exp (μ * t₀))
    (hθ_cont : ContinuousOn θ (Set.Ici 0))
    (hθ_deriv : ∀ t > 0, HasDerivAt θ (θ' t) t)
    (hθ_bounds : ∀ t > 0,
      a * Real.cos (θ t) ^ 2 - b * Real.exp (-μ * t) ≤ θ' t ∧
        θ' t ≤ a * Real.cos (θ t) ^ 2 + b * Real.exp (-μ * t))
    (ht₁_ge : t₀ ≤ t₁)
    (ht₁_nonneg : 0 ≤ a * Real.cos (θ t₁) ^ 2 - b * Real.exp (-μ * t₁)) :
    ∀ t ≥ t₁, 0 ≤ a * Real.cos (θ t) ^ 2 - b * Real.exp (-μ * t) := by
  let h : ℝ → ℝ := fun t ↦ a * Real.cos (θ t) ^ 2 - b * Real.exp (-μ * t)
  change ∀ t ≥ t₁, 0 ≤ h t
  have hh_cont : ContinuousOn h (Set.Ici 0) :=
    (continuousOn_const.mul ((Real.continuous_cos.comp_continuousOn hθ_cont).pow 2)).sub
      (continuousOn_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  intro t₂ ht₂
  by_contra hh_neg; push Not at hh_neg
  have ht₁₂ : t₁ < t₂ := lt_of_le_of_ne ht₂ fun heq ↦ by
    rw [← heq] at hh_neg; linarith [ht₁_nonneg]
  let S : Set ℝ := {u ∈ Set.Icc t₁ t₂ | 0 ≤ h u}
  have hh_Icc : ContinuousOn h (Set.Icc t₁ t₂) :=
    hh_cont.mono fun u hu ↦ (ht₀_pos.le.trans ht₁_ge).trans hu.1
  have hS_closed : IsClosed S :=
    hh_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let s : ℝ := sSup S
  have hs_mem : s ∈ S :=
    hS_closed.csSup_mem ⟨t₁, ⟨le_rfl, ht₁₂.le⟩, ht₁_nonneg⟩ ⟨t₂, fun _ hu ↦ hu.1.2⟩
  have hs_lt : s < t₂ := lt_of_le_of_ne hs_mem.1.2 fun heq ↦ by
    rw [heq] at hs_mem; linarith [hs_mem.2]
  have hneg_after : ∀ u ∈ Set.Ioc s t₂, h u < 0 := fun u hu ↦ by
    by_contra hge; push Not at hge
    exact not_le_of_gt hu.1
      (le_csSup ⟨t₂, fun _ hr ↦ hr.1.2⟩ ⟨⟨hs_mem.1.1.trans hu.1.le, hu.2⟩, hge⟩)
  have hs_pos : 0 < s := ht₀_pos.trans_le (ht₁_ge.trans hs_mem.1.1)
  have hs_zero : h s = 0 := by
    have hcont_r : ContinuousWithinAt h (Set.Ioc s t₂) s :=
      (hh_cont s hs_pos.le).mono fun _ hu ↦ hs_pos.le.trans hu.1.le
    have hne : (𝓝[Set.Ioc s t₂] s).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hs_lt]; infer_instance
    exact le_antisymm
      (le_of_tendsto hcont_r (eventually_nhdsWithin_of_forall fun u hu ↦ (hneg_after u hu).le))
      hs_mem.2
  let h's : ℝ := -2 * a * Real.cos (θ s) * Real.sin (θ s) * θ' s + μ * b * Real.exp (-μ * s)
  have hh_deriv : HasDerivAt h h's s := hasDerivAt_barrier_jordan (hθ_deriv s hs_pos)
  -- Eq. (14): h'(s) = lim_{u → s+0} (h(u) - h(s)) / (u - s) ≤ 0
  have hh'_nonpos : h's ≤ 0 := by
    refine le_of_tendsto hh_deriv.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs_lt)] with δ hδ
    have hu_mem : s + δ ∈ Set.Ioc s t₂ := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    have hlt0 : h (s + δ) - h s < 0 := by rw [hs_zero, sub_zero]; exact hneg_after (s + δ) hu_mem
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hδ.1.le) hlt0.le
  have hexp_s : 16 * a * b / μ ^ 2 < Real.exp (μ * s) :=
    hexp_t₀.trans_le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht₁_ge.trans hs_mem.1.1) hμ.le))
  obtain ⟨hθ'_lo, hθ'_hi⟩ := hθ_bounds s hs_pos
  exact barrier_deriv_pos_at_zero_crossing ha hb hμ hexp_s hs_zero hθ'_lo hθ'_hi rfl hh'_nonpos

private lemma tendsto_angle_of_barrier_nonneg {θ θ' : ℝ → ℝ} {a b μ t₁ : ℝ}
    (hb : 0 < b) (ht₁_pos : 0 < t₁)
    (hθ_cont : ContinuousOn θ (Set.Ici 0))
    (hθ_deriv : ∀ t > 0, HasDerivAt θ (θ' t) t)
    (hθ_lo : ∀ t > 0, a * Real.cos (θ t) ^ 2 - b * Real.exp (-μ * t) ≤ θ' t)
    (hnonneg : ∀ t ≥ t₁, 0 ≤ a * Real.cos (θ t) ^ 2 - b * Real.exp (-μ * t)) :
    ∃ θstar : ℝ, Filter.Tendsto θ Filter.atTop (𝓝 θstar) := by
  have hmono : MonotoneOn θ (Set.Ici t₁) := by
    intro u hu v hv huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope θ θ' hlt
        (hθ_cont.mono fun w hw ↦ ht₁_pos.le.trans (hu.trans hw.1))
        (fun w hw ↦ hθ_deriv w (ht₁_pos.trans_le (hu.trans hw.1.le)))
      have hξ_ge : t₁ ≤ ξ := hu.trans hξ.1.le
      have hθ'ξ : 0 ≤ θ' ξ := (hnonneg ξ hξ_ge).trans (hθ_lo ξ (ht₁_pos.trans_le hξ_ge))
      have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).mp (hξ_eq ▸ hθ'ξ)
      linarith
  have hne_half_pi : ∀ t ≥ t₁, ∀ n : ℤ, θ t ≠ ((n : ℝ) + 1 / 2) * Real.pi := by
    intro t ht n heq
    have hcos_zero : Real.cos (θ t) = 0 := by
      rw [heq, show ((n : ℝ) + 1 / 2) * Real.pi = Real.pi / 2 + (n : ℝ) * Real.pi by ring,
        Real.cos_add, Real.cos_pi_div_two, zero_mul, Real.sin_int_mul_pi, mul_zero, sub_zero]
    have hge := hnonneg t ht
    rw [hcos_zero, sq, mul_zero, mul_zero, zero_sub] at hge
    linarith [mul_pos hb (Real.exp_pos (-μ * t))]
  let n : ℤ := ⌊θ t₁ / Real.pi⌋ + 1
  have ht₁_lt : θ t₁ < ((n : ℝ) + 1 / 2) * Real.pi := by
    have h1 : θ t₁ < ((⌊θ t₁ / Real.pi⌋ : ℝ) + 1) * Real.pi :=
      (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (θ t₁ / Real.pi))
    have hn_eq : (n : ℝ) = (⌊θ t₁ / Real.pi⌋ : ℝ) + 1 := by push_cast [n]; ring
    nlinarith [Real.pi_pos]
  have hbdd : ∀ t ≥ t₁, θ t < ((n : ℝ) + 1 / 2) * Real.pi := by
    intro t ht
    by_contra hge; push Not at hge
    obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc ht
      (hθ_cont.mono fun w hw ↦ ht₁_pos.le.trans hw.1) ⟨ht₁_lt.le, hge⟩
    exact hne_half_pi u hu.1 n hu_eq
  let θ_ext : ℝ → ℝ := fun t ↦ θ (max t t₁)
  have hmono_ext : Monotone θ_ext := fun u v huv ↦
    hmono (le_max_right u t₁) (le_max_right v t₁) (max_le_max_right t₁ huv)
  have hbdd_ext : BddAbove (Set.range θ_ext) := by
    refine ⟨((n : ℝ) + 1 / 2) * Real.pi, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (hbdd (max t t₁) (le_max_right t t₁)).le
  refine ⟨⨆ t, θ_ext t, (tendsto_atTop_ciSup hmono_ext hbdd_ext).congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop t₁] with t ht
  exact congrArg θ (max_eq_left ht)

/-! ### 4. Non-Diagonalizable Repeated-Eigenvalue Node Criterion -/

/-- **Non-diagonalizable Jordan-block attracting node criterion**: for a `C^{1,α}` (`α > 0`) planar
system at `0 ∈ V` whose linearization at `0` has matrix `!![l, 0; -l, l]` with `l < 0`, `0` is an
attracting node. -/
theorem isAttractingNode_of_c1Alpha_jordan_neg {g : E2 → E2} {V : Set E2} {l α : ℝ}
    (hV : IsOpen V) (h0V : (0 : E2) ∈ V) (hα : 0 < α) (hg_c1a : IsC1AlphaAt g V 0 α)
    (hg0 : g 0 = 0)
    (hg' : HasFDerivAt g (Matrix.toEuclideanCLM (𝕜 := ℝ) !![l, 0; -l, l]) 0)
    (hl : l < 0) :
    IsAttractingNode g V 0 := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![l, 0; -l, l]
  let L : E2 →L[ℝ] E2 := Matrix.toEuclideanCLM (𝕜 := ℝ) D
  have hattr : IsAttractingEquilibrium g V 0 :=
    isAttractingEquilibrium_of_inner_le hV h0V hg_c1a.1 hg0 hg' (by linarith : 0 < -l / 2)
      (inner_jordan_le hl)
  refine ⟨hattr, ?_⟩
  rcases hattr with ⟨_, _, _, r_attr, hr_attr, hr_attr_sub, hglobal⟩
  obtain ⟨c, hc, M, hM, _, hrem_raw⟩ := exists_norm_remainder_le_rpow_of_isC1AlphaAt hα hg_c1a
  have hrem : ∀ u ∈ Metric.ball (0 : E2) c, ‖g u - L u‖ ≤ M * ‖u‖ ^ (1 + α) := by
    intro u hu
    have hraw := hrem_raw u hu
    rwa [zero_add, hg0, sub_zero, hg'.fderiv] at hraw
  obtain ⟨d, hd, hd_r, hd_c, _, hdiss⟩ :=
    exists_radius_holder_jordan hl hα hr_attr hc hM hrem
  refine ⟨d, hd, (Metric.ball_subset_ball hd_r.le).trans hr_attr_sub, fun x₀ hx₀ hx₀_ne x hx ↦ ?_⟩
  have hx₀_attr : x₀ ∈ Metric.ball (0 : E2) r_attr := Metric.ball_subset_ball hd_r.le hx₀
  obtain ⟨htend, hne_all⟩ := (hglobal x₀ hx₀_attr).2 x hx
  have hx_ne : ∀ t ≥ 0, x t ≠ 0 := fun t ht ↦ (hne_all hx₀_ne t ht).1
  have hk_pos : 0 < (-l) / 4 := by linarith
  have hx_bd : ∀ t ≥ 0, ‖x t‖ ≤ d ∧ ‖x t‖ ≤ ‖x₀‖ * Real.exp (-((-l) / 4) * t) :=
    norm_traj_le_mul_exp_jordan hk_pos hd hdiss hx₀ hx
  obtain ⟨θ, hθ⟩ := exists_isAngleLiftOn_Ici hx.continuousOn hx_ne
  obtain ⟨θ', hθ_deriv, hθ_bounds⟩ :=
    angle_deriv_bounds_jordan hα hM hd_c hrem hx hθ hx_bd
  let a : ℝ := -l
  let b : ℝ := M * ‖x₀‖ ^ α
  let μ : ℝ := α * ((-l) / 4)
  have ha : 0 < a := neg_pos.mpr hl
  have hb : 0 < b := mul_pos hM (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx₀_ne) α)
  have hμ : 0 < μ := mul_pos hα hk_pos
  let t₀ : ℝ := max 1 ((16 * a * b / μ ^ 2) / μ)
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hexp_t₀ : 16 * a * b / μ ^ 2 < Real.exp (μ * t₀) := by
    have hmul_le : 16 * a * b / μ ^ 2 ≤ μ * t₀ := by
      have h1 := (div_le_iff₀ hμ).mp (le_max_right 1 ((16 * a * b / μ ^ 2) / μ))
      dsimp [t₀]; linarith
    calc 16 * a * b / μ ^ 2
        < 16 * a * b / μ ^ 2 + 1 := lt_add_one _
      _ ≤ Real.exp (16 * a * b / μ ^ 2) := Real.add_one_le_exp _
      _ ≤ Real.exp (μ * t₀) := Real.exp_le_exp.mpr hmul_le
  have hθ_tend_ex : ∃ θstar : ℝ, Filter.Tendsto θ Filter.atTop (𝓝 θstar) := by
    by_cases h_all_neg : ∀ t ≥ t₀, a * Real.cos (θ t) ^ 2 - b * Real.exp (-μ * t) < 0
    · exact tendsto_angle_of_barrier_neg ha hμ ht₀_pos.le hθ.continuousOn h_all_neg
    · push Not at h_all_neg
      obtain ⟨t₁, ht₁_ge, ht₁_nonneg⟩ := h_all_neg
      have hnonneg : ∀ t ≥ t₁, 0 ≤ a * Real.cos (θ t) ^ 2 - b * Real.exp (-μ * t) :=
        barrier_nonneg_of_ge ha hb hμ ht₀_pos hexp_t₀ hθ.continuousOn hθ_deriv hθ_bounds
          ht₁_ge ht₁_nonneg
      exact tendsto_angle_of_barrier_nonneg hb (ht₀_pos.trans_le ht₁_ge) hθ.continuousOn
        hθ_deriv (fun t ht ↦ (hθ_bounds t ht).1) hnonneg
  obtain ⟨θstar, hθ_tend⟩ := hθ_tend_ex
  have hD_det : D.det ≠ 0 := by rw [det_jordan_eq_sq]; exact pow_ne_zero 2 hl.ne
  exact exists_unitDir_tendsto_of_fderiv_inv hD_det hg0 hg' htend hx_ne hθ hθ_tend

end Papers.arxiv_2503_04109

end
