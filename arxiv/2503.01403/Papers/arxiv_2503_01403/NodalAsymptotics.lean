module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2503_01403.Nodes
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform $O(1/n^2)$ Asymptotic Expansions of Nodes (Lemma 1)

This module proves the uniform $o(1/n^2)$ asymptotic expansions of the zeros $x_n^j$ of
$\psi_1(x, \mu_n)$ on $[0, \pi/2]$ and $[\pi/2, \pi]$ in Lemma 1 of Keskin
(`arXiv:2503.01403v1`, Section 3):

- `node_left_asymp`: for any node $x \in [0, \pi/2]$ in the $j$-th phase branch
  $|(\mu_n x - \rho(x) - \theta + \pi/2) - j\pi| \le \pi/2$, one has
  $x = \mathrm{nodeLeftAsymp}(L, n, j, x) + o(1/n^2)$ uniformly in $j$ and $x$.
- `node_right_asymp`: for any `n` with $T_1^*(n) \ne 0$ and any node $x \in [\pi/2, \pi]$ in the
  $j$-th phase branch $|(\mu_n x - \rho(x)) - (j\pi + \arctan(C_1^*(n)/T_1^*(n)))| \le \pi/2$,
  one has $x = \mathrm{nodeRightAsymp}(L, n, j, x) + o(1/n^2)$ uniformly in $j$ and $x$
  (`node_right_asymp_even` specializes to even `n` under `nodalT1Star L 0 ≠ 0`).

## Source correspondence

- Lemma 1 (asymptotic formulas for $x_n^j$ on $x < \pi/2$ and $x > \pi/2$):
  `main.tex`, lines 495–674.
-/

open Complex MeasureTheory Set Filter

namespace Papers.arxiv_2503_01403

public section

private lemma psi₁Left_eq_zero_of_psi₁_eq_zero (L : DiscontinuousDiracProblem) (μ : ℂ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (Real.pi / 2)) (h0 : psi₁ L μ x = 0) :
    psi₁Left L μ x = 0 := by
  rcases lt_or_eq_of_le hx.2 with hlt | heq
  · rwa [psi₁_of_lt_half_pi L μ hlt] at h0
  · subst heq
    rw [psi₁_of_half_pi_le L μ le_rfl, (psi_jump_half_pi L μ).1] at h0
    have hσ : (L.σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hσ.ne'
    exact (mul_eq_zero.mp h0).resolve_left hσ

private lemma psi₁Right_eq_zero_of_psi₁_eq_zero (L : DiscontinuousDiracProblem) (μ : ℂ)
    {x : ℝ} (hx : x ∈ Icc (Real.pi / 2) Real.pi) (h0 : psi₁ L μ x = 0) :
    psi₁Right L μ x = 0 := by
  rwa [psi₁_of_half_pi_le L μ hx.1] at h0

private lemma rho_abs_bound (L : DiscontinuousDiracProblem) :
    ∃ Mρ : ℝ, 0 ≤ Mρ ∧ ∀ x ∈ Icc (0 : ℝ) Real.pi, |rho L.V x| ≤ Mρ := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩ : (Icc (0 : ℝ) Real.pi).Nonempty)
    L.hV_cont.norm.continuousOn
  refine ⟨‖L.V x₀‖ * Real.pi, mul_nonneg (norm_nonneg _) Real.pi_pos.le, fun x hx ↦ ?_⟩
  dsimp only [rho]
  calc |∫ t in (0 : ℝ)..x, L.V t|
      = ‖∫ t in (0 : ℝ)..x, L.V t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖L.V x₀‖ * |x - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [uIoc_of_le hx.1] at ht
        exact hx₀ ⟨ht.1.le, ht.2.trans hx.2⟩
    _ ≤ ‖L.V x₀‖ * Real.pi := by
        rw [sub_zero, abs_of_nonneg hx.1]
        exact mul_le_mul_of_nonneg_left hx.2 (norm_nonneg _)

private lemma psi₁LeftAsymp_real_re (L : DiscontinuousDiracProblem) (μ x : ℝ) :
    let φ : ℝ := μ * x - rho L.V x - L.θ + Real.pi / 2
    (psi₁LeftAsymp L (μ : ℂ) x).re =
      Real.sin φ * (1 + (L.m * Real.sin L.θ ^ 2) / μ) -
        Real.cos φ * ((L.m * Real.sin L.θ * Real.cos L.θ + L.m ^ 2 * x / 2) / μ) := by
  intro φ
  dsimp only [psi₁LeftAsymp]
  have harg1 : (μ : ℂ) * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ) =
      ((φ - Real.pi / 2 : ℝ) : ℂ) := by
    dsimp only [φ]; push_cast; ring
  have harg2 : (μ : ℂ) * (x : ℂ) - (rho L.V x : ℂ) =
      ((φ + L.θ - Real.pi / 2 : ℝ) : ℂ) := by
    dsimp only [φ]; push_cast; ring
  rw [harg1, harg2, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin]
  have hc1 : ((L.m : ℂ) * (Real.sin L.θ : ℂ) / (μ : ℂ)) *
      (Real.sin (φ + L.θ - Real.pi / 2) : ℂ) =
      (((L.m * Real.sin L.θ / μ) * Real.sin (φ + L.θ - Real.pi / 2) : ℝ) : ℂ) := by
    push_cast; ring
  have hc2 : ((L.m : ℂ) ^ 2 * (x : ℂ) / (2 * (μ : ℂ))) *
      (Real.sin (φ - Real.pi / 2) : ℂ) =
      (((L.m ^ 2 * x / (2 * μ)) * Real.sin (φ - Real.pi / 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hc1, hc2, ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.ofReal_re]
  rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.cos_add]
  ring

private lemma psi₁RightAsymp_real_re (L : DiscontinuousDiracProblem) (μ x : ℝ) :
    let φ : ℝ := μ * x - rho L.V x
    (psi₁RightAsymp L (μ : ℂ) x).re =
      sigmaPlus L.σ * Real.cos (φ - L.θ) +
      sigmaMinus L.σ *
        Real.cos (φ - μ * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ) +
      (sigmaPlus L.σ * L.m * Real.sin L.θ / μ) * Real.sin φ -
      (sigmaMinus L.σ * L.m * Real.sin L.θ / μ) *
        Real.sin (φ - μ * Real.pi + 2 * rho L.V (Real.pi / 2)) +
      (sigmaPlus L.σ * L.m ^ 2 * x / (2 * μ)) * Real.sin (φ - L.θ) -
      (sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) / (2 * μ)) *
        Real.sin (φ - μ * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ) := by
  intro φ
  dsimp only [psi₁RightAsymp]
  have h1 : (μ : ℂ) * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ) = ((φ - L.θ : ℝ) : ℂ) := by
    dsimp only [φ]; push_cast; ring
  have h2 : (μ : ℂ) * (x : ℂ) - (rho L.V x : ℂ) - (μ : ℂ) * (Real.pi : ℂ) +
      2 * (rho L.V (Real.pi / 2) : ℂ) + (L.θ : ℂ) =
      ((φ - μ * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ : ℝ) : ℂ) := by
    dsimp only [φ]; push_cast; ring
  have h3 : (μ : ℂ) * (x : ℂ) - (rho L.V x : ℂ) = (φ : ℂ) := by dsimp only [φ]; push_cast; ring
  have h4 : (μ : ℂ) * (x : ℂ) - (rho L.V x : ℂ) - (μ : ℂ) * (Real.pi : ℂ) +
      2 * (rho L.V (Real.pi / 2) : ℂ) =
      ((φ - μ * Real.pi + 2 * rho L.V (Real.pi / 2) : ℝ) : ℂ) := by
    dsimp only [φ]; push_cast; ring
  rw [h1, h2, h4, h3, ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_sin, ← Complex.ofReal_sin, ← Complex.ofReal_sin]
  have htwo : (2 : ℂ) = ((2 : ℝ) : ℂ) := rfl
  rw [htwo]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.ofReal_re]

private lemma gammaShift_abs_bound (L : DiscontinuousDiracProblem) :
    ∀ n : ℕ, |gammaShift L n| ≤ |L.β| + |L.θ| + Real.pi / 2 := by
  intro n
  rw [gammaShift_def]
  have harc : |Real.arcsin (gammaParam L)| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  calc |L.β - L.θ - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L)|
      ≤ |L.β - L.θ| + |(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)| := abs_sub _ _
    _ ≤ (|L.β| + |L.θ|) + Real.pi / 2 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact add_le_add (abs_sub _ _) harc
    _ = |L.β| + |L.θ| + Real.pi / 2 := by ring

private lemma eigenvalueShiftLimit_abs_bound (L : DiscontinuousDiracProblem) :
    ∃ M_E : ℝ, 0 < M_E ∧ ∀ n : ℕ, |eigenvalueShiftLimit L n| ≤ M_E := by
  have hγ := abs_gammaParam_lt_one L
  have hsp_pos : 0 < sigmaPlus L.σ := sigmaPlus_pos L.hσ
  have hden_pos : 0 < sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2) := by
    refine mul_pos hsp_pos (Real.sqrt_pos.mpr ?_)
    nlinarith [sq_abs (gammaParam L), abs_nonneg (gammaParam L)]
  let B_K : ℝ := sigmaPlus L.σ * |L.m| + |sigmaMinus L.σ| * |L.m| +
    sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 + 1
  have hBK_pos : 0 < B_K := by
    dsimp only [B_K]
    have hsp_nn : 0 ≤ sigmaPlus L.σ := hsp_pos.le
    positivity
  refine ⟨B_K / (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)), div_pos hBK_pos hden_pos,
    fun n ↦ ?_⟩
  rw [eigenvalueShiftLimit_def, abs_div, abs_of_pos hden_pos]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  have h1 : |sigmaPlus L.σ * L.m * Real.cos (L.θ + L.β) *
      Real.sin (L.θ - L.β + (-1 : ℝ) ^ n * Real.arcsin (gammaParam L))| ≤
      sigmaPlus L.σ * |L.m| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hsp_pos]
    have hm_nn : 0 ≤ sigmaPlus L.σ * |L.m| := mul_nonneg hsp_pos.le (abs_nonneg _)
    calc sigmaPlus L.σ * |L.m| * |Real.cos (L.θ + L.β)| *
          |Real.sin (L.θ - L.β + (-1 : ℝ) ^ n * Real.arcsin (gammaParam L))|
        ≤ sigmaPlus L.σ * |L.m| * 1 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hm_nn)
            (Real.abs_sin_le_one _) (abs_nonneg _) (mul_nonneg hm_nn zero_le_one)
      _ = sigmaPlus L.σ * |L.m| := by ring
  have h2 : |(-1 : ℝ) ^ n * sigmaMinus L.σ * L.m * Real.cos (L.β - L.θ) *
      Real.sin (2 * rho L.V (Real.pi / 2))| ≤ |sigmaMinus L.σ| * |L.m| := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hm_nn : 0 ≤ |sigmaMinus L.σ| * |L.m| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    calc |sigmaMinus L.σ| * |L.m| * |Real.cos (L.β - L.θ)| *
          |Real.sin (2 * rho L.V (Real.pi / 2))|
        ≤ |sigmaMinus L.σ| * |L.m| * 1 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hm_nn)
            (Real.abs_sin_le_one _) (abs_nonneg _) (mul_nonneg hm_nn zero_le_one)
      _ = |sigmaMinus L.σ| * |L.m| := by ring
  have h3 : |sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 *
      Real.cos (Real.arcsin (gammaParam L))| ≤
      sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 := by
    have hnn : 0 ≤ sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg hsp_pos.le (sq_nonneg _)) Real.pi_pos.le) zero_le_two
    rw [abs_mul, abs_div, abs_of_nonneg (mul_nonneg (mul_nonneg hsp_pos.le (sq_nonneg _))
      Real.pi_pos.le), abs_two]
    calc sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 * |Real.cos (Real.arcsin (gammaParam L))|
        ≤ sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hnn
      _ = sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 := mul_one _
  calc |sigmaPlus L.σ * L.m * Real.cos (L.θ + L.β) *
          Real.sin (L.θ - L.β + (-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) +
        (-1 : ℝ) ^ n * sigmaMinus L.σ * L.m * Real.cos (L.β - L.θ) *
          Real.sin (2 * rho L.V (Real.pi / 2)) +
        sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 * Real.cos (Real.arcsin (gammaParam L))|
      ≤ |sigmaPlus L.σ * L.m * Real.cos (L.θ + L.β) *
          Real.sin (L.θ - L.β + (-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) +
        (-1 : ℝ) ^ n * sigmaMinus L.σ * L.m * Real.cos (L.β - L.θ) *
          Real.sin (2 * rho L.V (Real.pi / 2))| +
        |sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 *
          Real.cos (Real.arcsin (gammaParam L))| := abs_add_le _ _
    _ ≤ (|sigmaPlus L.σ * L.m * Real.cos (L.θ + L.β) *
          Real.sin (L.θ - L.β + (-1 : ℝ) ^ n * Real.arcsin (gammaParam L))| +
        |(-1 : ℝ) ^ n * sigmaMinus L.σ * L.m * Real.cos (L.β - L.θ) *
          Real.sin (2 * rho L.V (Real.pi / 2))|) +
        |sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 *
          Real.cos (Real.arcsin (gammaParam L))| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ B_K := by dsimp only [B_K]; linarith

private lemma nodal_div_mu_asymp {M_γ M_E M_S B C_j C_μ : ℝ}
    (hM_γ : 1 ≤ M_γ) (hM_E : 0 < M_E) (hM_S : 0 < M_S) (hB : 1 ≤ B)
    (hC_j : 1 ≤ C_j) (hC_μ : 1 ≤ C_μ) :
    ∃ A_rem : ℝ, 0 < A_rem ∧ ∀ {ε n μ_n x j_pi γ_n E_n S₁ P₁ r₁ r₂ : ℝ},
      0 < ε → 1 ≤ n →
      max (max (2 * C_μ) (8 * A_rem / ε)) (4 * (C_j + 1) / Real.pi) ≤ n →
      n / 2 ≤ μ_n → |μ_n - n| ≤ C_μ →
      |γ_n| ≤ M_γ → |E_n| ≤ M_E → |S₁| ≤ M_S → |P₁| ≤ B → |j_pi / n| ≤ C_j →
      |r₁| ≤ ε / (8 * n) → |r₂| ≤ min 1 (ε * Real.pi / (8 * (C_j + 1))) →
      μ_n = n - γ_n / Real.pi + (E_n + r₂) / (n * Real.pi) →
      μ_n * x = j_pi + S₁ + P₁ / μ_n + r₁ →
      |x - (j_pi / n + γ_n / (n * Real.pi) * (j_pi / n) +
        γ_n ^ 2 / (n ^ 2 * Real.pi ^ 2) * (j_pi / n) + S₁ / n +
        γ_n * S₁ / (n ^ 2 * Real.pi) + P₁ / n ^ 2 -
        E_n / (n ^ 2 * Real.pi) * (j_pi / n))| ≤ ε / n ^ 2 := by
  let A₁ : ℝ := M_γ ^ 3 * C_j / Real.pi ^ 3 + M_γ ^ 2 * M_S / Real.pi ^ 2 + M_γ * B / Real.pi +
    2 * M_γ * M_E * C_j / Real.pi ^ 2 + M_E * M_S / Real.pi +
    (M_γ * C_j / Real.pi ^ 2 + M_S / Real.pi)
  let A₂ : ℝ := M_E * M_γ ^ 2 * C_j / Real.pi ^ 3 + M_E * M_γ * M_S / Real.pi ^ 2 +
    M_E * B / Real.pi + M_E ^ 2 * C_j / Real.pi ^ 2 +
    (M_γ ^ 2 * C_j / Real.pi ^ 3 + M_γ * M_S / Real.pi ^ 2 + B / Real.pi +
      M_E * C_j / Real.pi ^ 2)
  let A_rem : ℝ := A₁ + A₂ + 2 * B * C_μ + 1
  have hA₁_nn : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have hA₂_nn : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  have hA_pos : 0 < A_rem := by dsimp only [A_rem]; positivity
  refine ⟨A_rem, hA_pos, ?_⟩
  intro ε n μ_n x j_pi γ_n E_n S₁ P₁ r₁ r₂ hε hn1 hn_ge hμ_half hμ_n
    hγ_b hE_b hS_b hP_b hj_b hr₁_b hr₂_b hμ_exp hμx_exp
  have hn_pos : 0 < n := by linarith
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hμ_pos : 0 < μ_n := by linarith
  have hμ_ne : μ_n ≠ 0 := hμ_pos.ne'
  have hr₂_1 : |r₂| ≤ 1 := le_trans hr₂_b (min_le_left _ _)
  let A_nodal : ℝ := j_pi / n + γ_n / (n * Real.pi) * (j_pi / n) +
    γ_n ^ 2 / (n ^ 2 * Real.pi ^ 2) * (j_pi / n) + S₁ / n +
    γ_n * S₁ / (n ^ 2 * Real.pi) + P₁ / n ^ 2 -
    E_n / (n ^ 2 * Real.pi) * (j_pi / n)
  let N₁ : ℝ := γ_n ^ 3 * (j_pi / n) / Real.pi ^ 3 +
    γ_n ^ 2 * S₁ / Real.pi ^ 2 + γ_n * P₁ / Real.pi -
    2 * γ_n * E_n * (j_pi / n) / Real.pi ^ 2 -
    E_n * S₁ / Real.pi - (r₂ / Real.pi) * (γ_n * (j_pi / n) / Real.pi + S₁)
  let N₂ : ℝ := -E_n * γ_n ^ 2 * (j_pi / n) / Real.pi ^ 3 - E_n * γ_n * S₁ / Real.pi ^ 2 -
    E_n * P₁ / Real.pi + E_n ^ 2 * (j_pi / n) / Real.pi ^ 2 -
    (r₂ / Real.pi) * (γ_n ^ 2 * (j_pi / n) / Real.pi ^ 2 +
      γ_n * S₁ / Real.pi + P₁ - E_n * (j_pi / n) / Real.pi)
  let N_quad : ℝ := N₁ + N₂ / n
  have hprod_id : μ_n * (x - A_nodal) =
      r₁ + (P₁ / μ_n - P₁ / n) - (r₂ / (n * Real.pi)) * (j_pi / n) + N_quad / n ^ 2 := by
    rw [mul_sub, hμx_exp]
    conv_lhs => rhs; rw [hμ_exp]
    dsimp only [A_nodal, N_quad, N₁, N₂]
    field_simp [hn_ne, Real.pi_ne_zero]
    ring
  have hP_diff : |P₁ / μ_n - P₁ / n| ≤ 2 * B * C_μ / n ^ 2 := by
    have heq : P₁ / μ_n - P₁ / n = P₁ * (n - μ_n) / (μ_n * n) := by
      field_simp [hμ_ne, hn_ne]
    rw [heq, abs_div, abs_mul, abs_mul, abs_of_pos hμ_pos, abs_of_pos hn_pos, abs_sub_comm]
    calc |P₁| * |μ_n - n| / (μ_n * n)
        ≤ B * C_μ / ((n / 2) * n) := by gcongr
      _ = 2 * B * C_μ / n ^ 2 := by field_simp [hn_ne]
  have hN₁_b : |N₁| ≤ A₁ := by
    have ht1 : |γ_n ^ 3 * (j_pi / n) / Real.pi ^ 3| ≤ M_γ ^ 3 * C_j / Real.pi ^ 3 := by
      rw [abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos Real.pi_pos]; gcongr
    have ht2 : |γ_n ^ 2 * S₁ / Real.pi ^ 2| ≤ M_γ ^ 2 * M_S / Real.pi ^ 2 := by
      rw [abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos Real.pi_pos]; gcongr
    have ht3 : |γ_n * P₁ / Real.pi| ≤ M_γ * B / Real.pi := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]; gcongr
    have ht45 : |2 * γ_n * E_n * (j_pi / n) / Real.pi ^ 2| ≤
        2 * M_γ * M_E * C_j / Real.pi ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_two, abs_pow, abs_of_pos Real.pi_pos]
      gcongr
    have ht6 : |E_n * S₁ / Real.pi| ≤ M_E * M_S / Real.pi := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]; gcongr
    have ht7 : |(r₂ / Real.pi) * (γ_n * (j_pi / n) / Real.pi + S₁)| ≤
        M_γ * C_j / Real.pi ^ 2 + M_S / Real.pi := by
      rw [abs_mul, abs_div, abs_of_pos Real.pi_pos]
      have hfac : |γ_n * (j_pi / n) / Real.pi + S₁| ≤ M_γ * C_j / Real.pi + M_S := by
        calc |γ_n * (j_pi / n) / Real.pi + S₁|
            ≤ |γ_n * (j_pi / n) / Real.pi| + |S₁| := abs_add_le _ _
          _ ≤ M_γ * C_j / Real.pi + M_S := by
              rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]; gcongr
      calc |r₂| / Real.pi * |γ_n * (j_pi / n) / Real.pi + S₁|
          ≤ 1 / Real.pi * (M_γ * C_j / Real.pi + M_S) := by gcongr
        _ = M_γ * C_j / Real.pi ^ 2 + M_S / Real.pi := by field_simp [Real.pi_ne_zero]
    dsimp only [N₁, A₁]
    refine le_trans (abs_sub _ _) (add_le_add ?_ ht7)
    refine le_trans (abs_sub _ _) (add_le_add ?_ ht6)
    refine le_trans (abs_sub _ _) (add_le_add ?_ ht45)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ht3)
    exact le_trans (abs_add_le _ _) (add_le_add ht1 ht2)
  have hN₂_b : |N₂| ≤ A₂ := by
    have s1 : |-E_n * γ_n ^ 2 * (j_pi / n) / Real.pi ^ 3| ≤
        M_E * M_γ ^ 2 * C_j / Real.pi ^ 3 := by
      rw [abs_div, abs_mul, abs_mul, abs_neg, abs_pow, abs_pow,
        abs_of_pos Real.pi_pos]
      gcongr
    have s2 : |E_n * γ_n * S₁ / Real.pi ^ 2| ≤ M_E * M_γ * M_S / Real.pi ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos Real.pi_pos]; gcongr
    have s3 : |E_n * P₁ / Real.pi| ≤ M_E * B / Real.pi := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]; gcongr
    have s4 : |E_n ^ 2 * (j_pi / n) / Real.pi ^ 2| ≤ M_E ^ 2 * C_j / Real.pi ^ 2 := by
      rw [abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos Real.pi_pos]; gcongr
    have s5 : |(r₂ / Real.pi) * (γ_n ^ 2 * (j_pi / n) / Real.pi ^ 2 +
        γ_n * S₁ / Real.pi + P₁ - E_n * (j_pi / n) / Real.pi)| ≤
        M_γ ^ 2 * C_j / Real.pi ^ 3 + M_γ * M_S / Real.pi ^ 2 + B / Real.pi +
        M_E * C_j / Real.pi ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos Real.pi_pos]
      have hf : |γ_n ^ 2 * (j_pi / n) / Real.pi ^ 2 +
          γ_n * S₁ / Real.pi + P₁ - E_n * (j_pi / n) / Real.pi| ≤
          M_γ ^ 2 * C_j / Real.pi ^ 2 + M_γ * M_S / Real.pi + B + M_E * C_j / Real.pi := by
        have a1 : |γ_n ^ 2 * (j_pi / n) / Real.pi ^ 2| ≤ M_γ ^ 2 * C_j / Real.pi ^ 2 := by
          rw [abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos Real.pi_pos]; gcongr
        have a2 : |γ_n * S₁ / Real.pi| ≤ M_γ * M_S / Real.pi := by
          rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]; gcongr
        have a3 : |E_n * (j_pi / n) / Real.pi| ≤ M_E * C_j / Real.pi := by
          rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]; gcongr
        refine le_trans (abs_sub _ _) (add_le_add ?_ a3)
        refine le_trans (abs_add_le _ _) (add_le_add ?_ hP_b)
        exact le_trans (abs_add_le _ _) (add_le_add a1 a2)
      calc |r₂| / Real.pi * _ ≤ 1 / Real.pi *
            (M_γ ^ 2 * C_j / Real.pi ^ 2 + M_γ * M_S / Real.pi + B + M_E * C_j / Real.pi) := by
            gcongr
        _ = M_γ ^ 2 * C_j / Real.pi ^ 3 + M_γ * M_S / Real.pi ^ 2 + B / Real.pi +
            M_E * C_j / Real.pi ^ 2 := by field_simp [Real.pi_ne_zero]
    dsimp only [N₂, A₂]
    refine le_trans (abs_sub _ _) (add_le_add ?_ s5)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ s4)
    refine le_trans (abs_sub _ _) (add_le_add ?_ s3)
    exact le_trans (abs_sub _ _) (add_le_add s1 s2)
  have hN_quad_b : |N_quad| ≤ A₁ + A₂ := by
    have hdiv_n : |N₂ / n| ≤ A₂ := by
      rw [abs_div, abs_of_pos hn_pos]
      exact le_trans (div_le_self (abs_nonneg _) hn1) hN₂_b
    dsimp only [N_quad]
    exact le_trans (abs_add_le _ _) (add_le_add hN₁_b hdiv_n)
  have h8A : 8 * A_rem ≤ ε * n := by
    have h1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge
    rw [mul_comm ε n]
    exact (div_le_iff₀ hε).mp h1
  have ht_b : |P₁ / μ_n - P₁ / n| + |N_quad / n ^ 2| ≤ ε / (4 * n) := by
    rw [abs_div, abs_pow, abs_of_pos hn_pos]
    have hnum : 2 * B * C_μ + |N_quad| ≤ A_rem := by
      dsimp only [A_rem]; linarith [hN_quad_b]
    calc |P₁ / μ_n - P₁ / n| + |N_quad| / n ^ 2
        ≤ 2 * B * C_μ / n ^ 2 + (A₁ + A₂) / n ^ 2 := add_le_add hP_diff (by gcongr)
      _ = (2 * B * C_μ + (A₁ + A₂)) / n ^ 2 := by ring
      _ ≤ A_rem / n ^ 2 := by gcongr; dsimp only [A_rem]; linarith
      _ ≤ (2 * A_rem) / n ^ 2 := by gcongr; linarith
      _ ≤ (ε * n / 4) / n ^ 2 := by gcongr; linarith
      _ = ε / (4 * n) := by field_simp [hn_ne]
  have hr2_term : |(r₂ / (n * Real.pi)) * (j_pi / n)| ≤ ε / (8 * n) := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hn_pos, abs_of_pos Real.pi_pos]
    have hr2_ε : |r₂| ≤ ε * Real.pi / (8 * (C_j + 1)) := le_trans hr₂_b (min_le_right _ _)
    calc |r₂| / (n * Real.pi) * |j_pi / n|
        ≤ (ε * Real.pi / (8 * (C_j + 1))) / (n * Real.pi) * C_j := by gcongr
      _ = (ε / (8 * n)) * (C_j / (C_j + 1)) := by field_simp [hn_ne, Real.pi_ne_zero]
      _ ≤ (ε / (8 * n)) * 1 := by
          gcongr; rw [div_le_one (by positivity)]; linarith
      _ = ε / (8 * n) := mul_one _
  have hprod_b : |μ_n * (x - A_nodal)| ≤ ε / (2 * n) := by
    rw [hprod_id]
    have h1 : |r₁ + (P₁ / μ_n - P₁ / n) - (r₂ / (n * Real.pi)) * (j_pi / n) + N_quad / n ^ 2| ≤
        |r₁| + (|P₁ / μ_n - P₁ / n| + |N_quad / n ^ 2|) + |(r₂ / (n * Real.pi)) * (j_pi / n)| := by
      have s1 := abs_add_le (r₁ + (P₁ / μ_n - P₁ / n) - (r₂ / (n * Real.pi)) * (j_pi / n))
        (N_quad / n ^ 2)
      have s2 := abs_sub (r₁ + (P₁ / μ_n - P₁ / n)) ((r₂ / (n * Real.pi)) * (j_pi / n))
      have s3 := abs_add_le r₁ (P₁ / μ_n - P₁ / n)
      linarith
    have hsum : ε / (8 * n) + ε / (4 * n) + ε / (8 * n) = ε / (2 * n) := by ring
    linarith
  have hmul_eq : |μ_n| * |x - A_nodal| = |μ_n * (x - A_nodal)| := (abs_mul _ _).symm
  rw [abs_of_pos hμ_pos] at hmul_eq
  calc |x - A_nodal|
      ≤ |μ_n * (x - A_nodal)| / (n / 2) := by
        rw [le_div_iff₀ (by positivity), mul_comm _ (n / 2), ← hmul_eq]
        exact mul_le_mul_of_nonneg_right hμ_half (abs_nonneg _)
    _ ≤ (ε / (2 * n)) / (n / 2) := by gcongr
    _ = ε / n ^ 2 := by field_simp [hn_ne]

/-- Uniform $o(1/n^2)$ asymptotic expansion of nodes $x \in [0, \pi/2]$ in Lemma 1. -/
theorem node_left_asymp (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ)
    {N₀ : ℕ} {C_eig : ℝ} (hC_eig : 0 ≤ C_eig)
    (hμ_asymp : ∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
      |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (j : ℕ) (x : ℝ),
      x ∈ Icc (0 : ℝ) (Real.pi / 2) →
      psi₁ L (μ n : ℂ) x = 0 →
      |(μ n * x - rho L.V x - L.θ + Real.pi / 2) - (j : ℝ) * Real.pi| ≤ Real.pi / 2 →
      |x - nodeLeftAsymp L n j x| ≤ ε / (n : ℝ) ^ 2 := by
  intro ε hε
  obtain ⟨Mρ, hMρ, hρ_b⟩ := rho_abs_bound L
  obtain ⟨M_E, hM_E, hE_b⟩ := eigenvalueShiftLimit_abs_bound L
  let M_γ : ℝ := |L.β| + |L.θ| + Real.pi / 2 + 1
  have hM_γ1 : 1 ≤ M_γ := by
    dsimp only [M_γ]; linarith [Real.pi_gt_three, abs_nonneg L.β, abs_nonneg L.θ]
  let M_S : ℝ := Mρ + |L.θ| + Real.pi / 2 + 1
  have hM_S_pos : 0 < M_S := by dsimp only [M_S]; positivity
  let B : ℝ := max 1 (|L.m| + L.m ^ 2 * Real.pi / 2 + 1)
  have hB1 : 1 ≤ B := le_max_left _ _
  let C_μ : ℝ := C_eig + M_γ / Real.pi + 1
  have hC_μ1 : 1 ≤ C_μ := by
    dsimp only [C_μ]; linarith [show 0 ≤ M_γ / Real.pi by positivity, hC_eig]
  let C_j : ℝ := 2 * Real.pi + M_S + 2
  have hC_j1 : 1 ≤ C_j := by dsimp only [C_j]; linarith [Real.pi_gt_three]
  obtain ⟨R₀, C₀, hR₀, hC₀, hphase⟩ := phase_perturbation_asymp zero_lt_one hB1
  obtain ⟨A_rem, hA_rem, hdiv⟩ := nodal_div_mu_asymp hM_γ1 hM_E hM_S_pos hB1 hC_j1 hC_μ1
  let ε₁ : ℝ := min 1 (ε / (16 * C₀))
  have hε₁ : 0 < ε₁ := lt_min zero_lt_one (by positivity)
  have hε₁1 : ε₁ ≤ 1 := min_le_left _ _
  let ε₂ : ℝ := min 1 (ε * Real.pi / (8 * (C_j + 1)))
  have hε₂ : 0 < ε₂ := lt_min zero_lt_one (by positivity)
  obtain ⟨R₁, hR₁, hthm1⟩ := theorem1_left L ε₁ hε₁
  obtain ⟨N_eig2, hN_eig2⟩ := eigenvalue_second_order_asymp L (N₀ := N₀) (C_eig := C_eig)
    hC_eig hμ_asymp ε₂ hε₂
  let N_bound : ℝ := max (max (2 * R₁) (2 * R₀ / ε₁))
    (max (max (2 * C_μ) (8 * A_rem / ε)) (max (4 * (C_j + 1) / Real.pi) (max (2 * B) (max ε 2))))
  obtain ⟨N_arch, hN_arch⟩ := exists_nat_gt N_bound
  refine ⟨max (max N₀ N_eig2) N_arch + 1, fun n hn j x hx hpsi0 hbranch ↦ ?_⟩
  have hn_Nμ0 : N₀ ≤ n :=
    le_trans (le_trans (le_max_left N₀ N_eig2) (le_max_left _ N_arch)) (by omega)
  have hn_Neig2 : N_eig2 ≤ n :=
    le_trans (le_trans (le_max_right N₀ N_eig2) (le_max_left _ N_arch)) (by omega)
  have hn_Narch : N_arch < n :=
    lt_of_le_of_lt (le_max_right (max N₀ N_eig2) N_arch) (by omega)
  have hn_gt : N_bound < (n : ℝ) := lt_trans hN_arch (Nat.cast_lt.mpr hn_Narch)
  have hnb1 : max (2 * C_μ) (8 * A_rem / ε) ≤ N_bound :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hnb2 : max (4 * (C_j + 1) / Real.pi) (max (2 * B) (max ε 2)) ≤ N_bound :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hnb3 : max (2 * B) (max ε 2) ≤ N_bound := le_trans (le_max_right _ _) hnb2
  have hnb4 : max ε 2 ≤ N_bound := le_trans (le_max_right _ _) hnb3
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by dsimp only [N_bound]; positivity) hn_gt.le
  have hn_2R₁ : 2 * R₁ ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_gt.le
  have hn_2R₀ : 2 * R₀ / ε₁ ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_gt.le
  have hn_2Cμ : 2 * C_μ ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) hnb1) hn_gt.le
  have hn_8A : 8 * A_rem / ε ≤ (n : ℝ) := le_trans (le_trans (le_max_right _ _) hnb1) hn_gt.le
  have hn_Cj : 4 * (C_j + 1) / Real.pi ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) hnb2) hn_gt.le
  have hn_2B : 2 * B ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) hnb3) hn_gt.le
  have hn_ε : ε ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) hnb4) hn_gt.le
  have hn_2 : (2 : ℝ) ≤ (n : ℝ) := le_trans (le_trans (le_max_right _ _) hnb4) hn_gt.le
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hμ_diff0 : |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ) :=
    (hμ_asymp n hn_Nμ0).2
  have hμ_sub_n : |μ n - (n : ℝ)| ≤ C_μ := by
    have hμ₀ : unperturbedEigenvalue L n - (n : ℝ) = -gammaShift L n / Real.pi := by
      rw [unperturbedEigenvalue_def, gammaShift_def]; norm_cast; ring
    calc |μ n - (n : ℝ)|
        ≤ |μ n - unperturbedEigenvalue L n| + |unperturbedEigenvalue L n - (n : ℝ)| :=
          abs_sub_le _ _ _
      _ ≤ C_eig + M_γ / Real.pi := by
          rw [hμ₀, abs_div, abs_neg, abs_of_pos Real.pi_pos]
          have h1 : C_eig / (n : ℝ) ≤ C_eig := div_le_self hC_eig hn1
          refine add_le_add (le_trans hμ_diff0 h1) (div_le_div_of_nonneg_right ?_ Real.pi_pos.le)
          dsimp only [M_γ]; linarith [gammaShift_abs_bound L n]
      _ ≤ C_μ := by dsimp only [C_μ]; linarith
  have hμ_half : (n : ℝ) / 2 ≤ μ n := by
    linarith [(abs_le.mp hμ_sub_n).1]
  have hμ_pos : 0 < μ n := by linarith
  have hμ_abs : |μ n| = μ n := abs_of_pos hμ_pos
  have hμ_ge_R₁ : R₁ ≤ ‖(μ n : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, hμ_abs]
    linarith
  have hμ_ge_R₀ : R₀ / ε₁ ≤ |μ n| := by
    rw [hμ_abs]
    have hdiv2 : 2 * (R₀ / ε₁) = 2 * R₀ / ε₁ := by ring
    linarith
  have hx_pi : x ∈ Icc (0 : ℝ) Real.pi := ⟨hx.1, hx.2.trans (by linarith [Real.pi_pos])⟩
  have hψL0 : psi₁Left L (μ n : ℂ) x = 0 :=
    psi₁Left_eq_zero_of_psi₁_eq_zero L (μ n : ℂ) hx hpsi0
  obtain ⟨hb1, _⟩ := hthm1 (μ n : ℂ) hμ_ge_R₁ x hx
  rw [hψL0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, hμ_abs] at hb1
  have hre_b : |(psi₁LeftAsymp L (μ n : ℂ) x).re| ≤ ε₁ / |μ n| := by
    rw [hμ_abs]
    calc |(psi₁LeftAsymp L (μ n : ℂ) x).re|
        ≤ ‖psi₁LeftAsymp L (μ n : ℂ) x‖ := Complex.abs_re_le_norm _
      _ ≤ ε₁ * (Real.exp (|(μ n : ℂ).im| * x) / μ n) := hb1
      _ = ε₁ / μ n := by simp [div_eq_mul_inv]
  let T₂ : ℝ := L.m * Real.sin L.θ ^ 2
  let P₁ : ℝ := L.m * Real.sin L.θ * Real.cos L.θ + L.m ^ 2 * x / 2
  have hT₂_b : |T₂| ≤ B := by
    dsimp only [T₂, B]
    have hsq_pi : 0 ≤ L.m ^ 2 * Real.pi / 2 := by positivity
    calc |L.m * Real.sin L.θ ^ 2| = |L.m| * |Real.sin L.θ| ^ 2 := by rw [abs_mul, abs_pow]
      _ ≤ |L.m| * 1 ^ 2 := by gcongr; exact Real.abs_sin_le_one _
      _ ≤ _ := by
          rw [one_pow, mul_one]
          refine le_max_of_le_right ?_
          linarith
  have hP₁_b : |P₁| ≤ B := by
    dsimp only [P₁, B]
    calc |L.m * Real.sin L.θ * Real.cos L.θ + L.m ^ 2 * x / 2|
        ≤ |L.m * Real.sin L.θ * Real.cos L.θ| + |L.m ^ 2 * x / 2| := abs_add_le _ _
      _ = |L.m| * |Real.sin L.θ| * |Real.cos L.θ| + L.m ^ 2 * x / 2 := by
          rw [abs_mul, abs_mul, abs_div, abs_mul, abs_sq, abs_of_nonneg hx.1, abs_two]
      _ ≤ |L.m| * 1 * 1 + L.m ^ 2 * Real.pi / 2 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
          · exact hx_pi.2
      _ ≤ _ := le_max_of_le_right (by linarith)
  let φ : ℝ := μ n * x - rho L.V x - L.θ + Real.pi / 2
  have hre_eq : (psi₁LeftAsymp L (μ n : ℂ) x).re =
      Real.sin φ * (1 + T₂ / μ n) - Real.cos φ * (0 + P₁ / μ n) := by
    simpa only [φ, T₂, P₁, zero_add] using psi₁LeftAsymp_real_re L (μ n) x
  have hphase_app := hphase (T₁ := 1) (C₁ := 0) (T₂ := T₂) (M := P₁)
    (by simp) (by simpa using hB1) (by simp only [abs_zero]; positivity) hT₂_b hP₁_b
    hε₁ hε₁1 (μ := μ n) (φ := φ) (j := (j : ℤ)) hμ_ge_R₀
    (by rwa [← hre_eq]) (by simpa [φ] using hbranch)
  simp only [zero_div, Real.arctan_zero, add_zero, mul_one, one_mul, zero_mul, sub_zero, one_pow,
    zero_pow two_ne_zero, Int.cast_natCast] at hphase_app
  let r₁ : ℝ := φ - ((j : ℝ) * Real.pi + P₁ / μ n)
  have hr₁_b : |r₁| ≤ ε / (8 * (n : ℝ)) := by
    calc |r₁| ≤ C₀ * ε₁ / |μ n| := hphase_app
      _ ≤ C₀ * (ε / (16 * C₀)) / ((n : ℝ) / 2) := by
          rw [hμ_abs]; gcongr; exact min_le_right _ _
      _ = ε / (8 * (n : ℝ)) := by field_simp [hC₀.ne', hn_pos.ne']; ring
  let S₁ : ℝ := rho L.V x + L.θ - Real.pi / 2
  have hS₁_b : |S₁| ≤ M_S := by
    dsimp only [S₁, M_S]
    calc |rho L.V x + L.θ - Real.pi / 2|
        ≤ |rho L.V x + L.θ| + |Real.pi / 2| := abs_sub _ _
      _ ≤ |rho L.V x| + |L.θ| + Real.pi / 2 := by
          rw [abs_of_pos (by positivity : 0 < Real.pi / 2)]
          exact add_le_add (abs_add_le _ _) le_rfl
      _ ≤ Mρ + |L.θ| + Real.pi / 2 + 1 := by linarith [hρ_b x hx_pi]
  have hj_div_n : |(j : ℝ) * Real.pi / (n : ℝ)| ≤ C_j := by
    have h1 : |r₁| ≤ 1 := by
      calc |r₁| ≤ ε / (8 * (n : ℝ)) := hr₁_b
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : |P₁ / μ n| ≤ 1 := by
      rw [abs_div, hμ_abs]
      calc |P₁| / μ n ≤ B / ((n : ℝ) / 2) := by gcongr
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have heq_j : (j : ℝ) * Real.pi = μ n * x - S₁ - P₁ / μ n - r₁ := by
      dsimp only [r₁, φ, S₁]; ring
    have hμx : |μ n * x| ≤ 2 * Real.pi * (n : ℝ) := by
      rw [abs_mul, hμ_abs, abs_of_nonneg hx.1]
      have hμ_le : μ n ≤ 2 * (n : ℝ) := by linarith [(abs_le.mp hμ_sub_n).2]
      calc μ n * x ≤ (2 * (n : ℝ)) * Real.pi :=
            mul_le_mul hμ_le hx_pi.2 hx.1 (by positivity)
        _ = 2 * Real.pi * (n : ℝ) := by ring
    rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos, heq_j]
    have htri1 := abs_sub (μ n * x - S₁ - P₁ / μ n) r₁
    have htri2 := abs_sub (μ n * x - S₁) (P₁ / μ n)
    have htri3 := abs_sub (μ n * x) S₁
    have hfin : |μ n * x - S₁ - P₁ / μ n - r₁| ≤ 2 * Real.pi * (n : ℝ) + M_S + 2 := by
      linarith
    have hMS_le : M_S + 2 ≤ (M_S + 2) * (n : ℝ) := le_mul_of_one_le_right (by positivity) hn1
    have hCj : 2 * Real.pi * (n : ℝ) + (M_S + 2) * (n : ℝ) = C_j * (n : ℝ) := by
      dsimp only [C_j]; ring
    linarith
  let r₂ : ℝ := (n : ℝ) * Real.pi * (μ n - unperturbedEigenvalue L n) - eigenvalueShiftLimit L n
  have hr₂_b : |r₂| ≤ ε₂ := hN_eig2.2 n hn_Neig2
  have hμ_exp : μ n = (n : ℝ) - gammaShift L n / Real.pi +
      (eigenvalueShiftLimit L n + r₂) / ((n : ℝ) * Real.pi) := by
    dsimp only [r₂]
    rw [unperturbedEigenvalue_def, gammaShift_def]
    have hpow : (-1 : ℝ) ^ (n : ℤ) = (-1 : ℝ) ^ n := zpow_natCast _ _
    have hnz : ((n : ℤ) : ℝ) = (n : ℝ) := Int.cast_natCast n
    rw [hpow, hnz]
    field_simp [hn_pos.ne', Real.pi_ne_zero]; ring
  have hμx_exp : μ n * x = (j : ℝ) * Real.pi + S₁ + P₁ / μ n + r₁ := by
    dsimp only [r₁, φ, S₁]; ring
  have hn_ge_div : max (max (2 * C_μ) (8 * A_rem / ε)) (4 * (C_j + 1) / Real.pi) ≤ (n : ℝ) :=
    max_le (max_le hn_2Cμ hn_8A) hn_Cj
  have hγ_le_M : |gammaShift L n| ≤ M_γ := by
    dsimp only [M_γ]; linarith [gammaShift_abs_bound L n]
  have hdiv_res := hdiv hε hn1 hn_ge_div hμ_half hμ_sub_n hγ_le_M
    (hE_b n) hS₁_b hP₁_b hj_div_n hr₁_b hr₂_b hμ_exp hμx_exp
  have hnodal_eq : nodeLeftAsymp L n j x =
      ((j : ℝ) * Real.pi / (n : ℝ) +
        gammaShift L n / ((n : ℝ) * Real.pi) * ((j : ℝ) * Real.pi / (n : ℝ)) +
        gammaShift L n ^ 2 / ((n : ℝ) ^ 2 * Real.pi ^ 2) * ((j : ℝ) * Real.pi / (n : ℝ)) +
        S₁ / (n : ℝ) + gammaShift L n * S₁ / ((n : ℝ) * (n : ℝ) * Real.pi) +
        P₁ / (n : ℝ) ^ 2 -
        eigenvalueShiftLimit L n / ((n : ℝ) ^ 2 * Real.pi) * ((j : ℝ) * Real.pi / (n : ℝ))) := by
    rw [nodeLeftAsymp_def]; dsimp only [S₁, P₁]; ring
  rw [hnodal_eq]
  simpa only [sq] using hdiv_res

private lemma right_trig_diff_bound
    {L : DiscontinuousDiracProblem} {n : ℕ} {ε₁ M_E C_μ C_trig x μ_n r₂ : ℝ}
    (hε₁ : 0 < ε₁) (hM_E : 0 < M_E) (hC_μ : 0 ≤ C_μ)
    (hx_nn : 0 ≤ x) (hx_le : x ≤ Real.pi)
    (hn_pos : 0 < (n : ℝ)) (hμ_half : (n : ℝ) / 2 ≤ μ_n) (hμ_le_2n : μ_n ≤ 2 * (n : ℝ))
    (hμ_sub_n : |μ_n - (n : ℝ)| ≤ C_μ)
    (hE_b : |eigenvalueShiftLimit L n| ≤ M_E)
    (hr₂_1 : |r₂| ≤ 1) (hr₂_ε₁ : |r₂| ≤ ε₁ / (8 * (|sigmaMinus L.σ| + 1)))
    (hn_ME2 : M_E + 2 ≤ (n : ℝ)) (hn_Ctrig : 8 * C_trig / ε₁ ≤ (n : ℝ))
    (hC_trig_ge : |sigmaMinus L.σ| * (2 * (M_E + 1) ^ 2 + 2 * M_E * C_μ +
      2 * |L.m| * (M_E + 1) + L.m ^ 2 * Real.pi * (M_E + 1)) ≤ C_trig)
    (hr₂_eq : (n : ℝ) * Real.pi * (μ_n - unperturbedEigenvalue L n) -
      eigenvalueShiftLimit L n = r₂) :
    |(psi₁RightAsymp L (μ_n : ℂ) x).re -
      (Real.sin (μ_n * x - rho L.V x) * (nodalT1Star L n + nodalT2Star L n x / μ_n) -
        Real.cos (μ_n * x - rho L.V x) * (nodalC1Star L n + nodalMStar L n x / μ_n))| ≤
      (ε₁ / 2) / μ_n := by
  have hμ_pos : 0 < μ_n := by linarith
  have hμ_abs : |μ_n| = μ_n := abs_of_pos hμ_pos
  have hpix_nn : 0 ≤ Real.pi - x := sub_nonneg.mpr hx_le
  have hpix_le : Real.pi - x ≤ Real.pi := by linarith
  let φ : ℝ := μ_n * x - rho L.V x
  let A : ℝ := L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)
  let B_arg : ℝ := gammaShift L n + 2 * rho L.V (Real.pi / 2)
  let E_n : ℝ := eigenvalueShiftLimit L n
  let T₁ : ℝ := nodalT1Star L n
  let C₁ : ℝ := nodalC1Star L n
  let T₂ : ℝ := nodalT2Star L n x
  let M : ℝ := nodalMStar L n x
  let Δ : ℝ := (E_n + r₂) / (n : ℝ)
  have hΔ_b : |Δ| ≤ (M_E + 1) / (n : ℝ) := by
    dsimp only [Δ, E_n]; rw [abs_div, abs_of_pos hn_pos]
    gcongr; linarith [abs_add_le (eigenvalueShiftLimit L n) r₂, hE_b]
  have hΔ_le1 : |Δ| ≤ 1 := by
    refine le_trans hΔ_b ?_
    rw [div_le_one hn_pos]
    linarith
  have hφ₂_eq : φ - μ_n * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ =
      (φ + A - Δ) - (n : ℝ) * Real.pi := by
    dsimp only [Δ, A, φ, E_n]
    rw [← hr₂_eq, unperturbedEigenvalue_def]
    have hpow : (-1 : ℝ) ^ (n : ℤ) = (-1 : ℝ) ^ n := zpow_natCast _ _
    have hnz : ((n : ℤ) : ℝ) = (n : ℝ) := Int.cast_natCast n
    rw [hpow, hnz]
    field_simp [hn_pos.ne', Real.pi_ne_zero]; ring
  have hφ₃_eq : φ - μ_n * Real.pi + 2 * rho L.V (Real.pi / 2) =
      (φ + B_arg - Δ) - (n : ℝ) * Real.pi := by
    dsimp only [Δ, B_arg, φ, E_n]
    rw [← hr₂_eq, gammaShift_def, unperturbedEigenvalue_def]
    have hpow : (-1 : ℝ) ^ (n : ℤ) = (-1 : ℝ) ^ n := zpow_natCast _ _
    have hnz : ((n : ℤ) : ℝ) = (n : ℝ) := Int.cast_natCast n
    rw [hpow, hnz]
    field_simp [hn_pos.ne', Real.pi_ne_zero]; ring
  have hcos_φ₂ : Real.cos (φ - μ_n * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ) =
      (-1 : ℝ) ^ n * (Real.cos (φ + A) * Real.cos Δ + Real.sin (φ + A) * Real.sin Δ) := by
    rw [hφ₂_eq, Real.cos_sub_nat_mul_pi, Real.cos_sub]
  have hsin_φ₂ : Real.sin (φ - μ_n * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ) =
      (-1 : ℝ) ^ n * Real.sin (φ + A - Δ) := by
    rw [hφ₂_eq, Real.sin_sub_nat_mul_pi]
  have hsin_φ₃ : Real.sin (φ - μ_n * Real.pi + 2 * rho L.V (Real.pi / 2)) =
      (-1 : ℝ) ^ n * Real.sin (φ + B_arg - Δ) := by
    rw [hφ₃_eq, Real.sin_sub_nat_mul_pi]
  have hmodel_eq : Real.sin φ * (T₁ + T₂ / μ_n) - Real.cos φ * (C₁ + M / μ_n) =
      sigmaPlus L.σ * Real.cos (φ - L.θ) +
      sigmaMinus L.σ * (-1 : ℝ) ^ n * (Real.cos (φ + A) + (E_n / μ_n) * Real.sin (φ + A)) +
      (sigmaPlus L.σ * L.m * Real.sin L.θ / μ_n) * Real.sin φ -
      (sigmaMinus L.σ * L.m * Real.sin L.θ / μ_n) * ((-1 : ℝ) ^ n * Real.sin (φ + B_arg)) +
      (sigmaPlus L.σ * L.m ^ 2 * x / (2 * μ_n)) * Real.sin (φ - L.θ) -
      (sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) / (2 * μ_n)) *
        ((-1 : ℝ) ^ n * Real.sin (φ + A)) := by
    have hsplit : Real.sin φ * (T₁ + T₂ / μ_n) - Real.cos φ * (C₁ + M / μ_n) =
        (Real.sin φ * T₁ - Real.cos φ * C₁) +
        (Real.sin φ * T₂ - Real.cos φ * M) / μ_n := by ring
    have hlead : Real.sin φ * T₁ - Real.cos φ * C₁ =
        sigmaPlus L.σ * Real.cos (φ - L.θ) +
        sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.cos (φ + A) := by
      dsimp only [T₁, C₁]; rw [nodalT1Star_def, nodalC1Star_def]
      change Real.sin φ *
          (sigmaPlus L.σ * Real.sin L.θ - sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin A) -
        Real.cos φ *
          (-sigmaPlus L.σ * Real.cos L.θ - sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.cos A) = _
      rw [Real.cos_sub φ L.θ, Real.cos_add φ A]; ring
    have hg1 : Real.sin φ * (sigmaPlus L.σ * L.m * Real.sin L.θ) =
        (sigmaPlus L.σ * L.m * Real.sin L.θ) * Real.sin φ := by ring
    have hg2 : Real.sin φ * (-sigmaMinus L.σ * L.m * Real.sin L.θ * (-1 : ℝ) ^ n * Real.cos B_arg) -
        Real.cos φ * ((-1 : ℝ) ^ n * sigmaMinus L.σ * L.m * Real.sin L.θ * Real.sin B_arg) =
        -(sigmaMinus L.σ * L.m * Real.sin L.θ) * ((-1 : ℝ) ^ n * Real.sin (φ + B_arg)) := by
      rw [Real.sin_add φ B_arg]; ring
    have hg3 : Real.sin φ * (1 / 2 * sigmaPlus L.σ * L.m ^ 2 * x * Real.cos L.θ) -
        Real.cos φ * (sigmaPlus L.σ * L.m ^ 2 / 2 * x * Real.sin L.θ) =
        (sigmaPlus L.σ * L.m ^ 2 * x / 2) * Real.sin (φ - L.θ) := by
      rw [Real.sin_sub φ L.θ]; ring
    have hg4 : Real.sin φ *
          (-1 / 2 * sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) * (-1 : ℝ) ^ n * Real.cos A) -
        Real.cos φ * ((-1 : ℝ) ^ n * sigmaMinus L.σ * L.m ^ 2 / 2 * (Real.pi - x) * Real.sin A) =
        -(sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) / 2) * ((-1 : ℝ) ^ n * Real.sin (φ + A)) := by
      rw [Real.sin_add φ A]; ring
    have hg5 : Real.sin φ * (sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.cos A * E_n) +
        Real.cos φ * (sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin A * E_n) =
        sigmaMinus L.σ * (-1 : ℝ) ^ n * E_n * Real.sin (φ + A) := by
      rw [Real.sin_add φ A]; ring
    have hsub : Real.sin φ * T₂ - Real.cos φ * M =
        (sigmaPlus L.σ * L.m * Real.sin L.θ) * Real.sin φ -
        (sigmaMinus L.σ * L.m * Real.sin L.θ) * ((-1 : ℝ) ^ n * Real.sin (φ + B_arg)) +
        (sigmaPlus L.σ * L.m ^ 2 * x / 2) * Real.sin (φ - L.θ) -
        (sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) / 2) * ((-1 : ℝ) ^ n * Real.sin (φ + A)) +
        sigmaMinus L.σ * (-1 : ℝ) ^ n * E_n * Real.sin (φ + A) := by
      dsimp only [T₂, M, E_n]; rw [nodalT2Star_def, nodalMStar_def]
      change Real.sin φ * (sigmaPlus L.σ * L.m * Real.sin L.θ -
          sigmaMinus L.σ * L.m * Real.sin L.θ * (-1 : ℝ) ^ n * Real.cos B_arg +
          1 / 2 * sigmaPlus L.σ * L.m ^ 2 * x * Real.cos L.θ -
          1 / 2 * sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) * (-1 : ℝ) ^ n * Real.cos A +
          sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.cos A * eigenvalueShiftLimit L n) -
        Real.cos φ * ((-1 : ℝ) ^ n * sigmaMinus L.σ * L.m * Real.sin L.θ * Real.sin B_arg +
          sigmaPlus L.σ * L.m ^ 2 / 2 * x * Real.sin L.θ +
          (-1 : ℝ) ^ n * sigmaMinus L.σ * L.m ^ 2 / 2 * (Real.pi - x) * Real.sin A -
          sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin A * eigenvalueShiftLimit L n) = _
      linear_combination hg1 + hg2 + hg3 + hg4 + hg5
    rw [hsplit, hlead, hsub]
    ring
  have hre_r := psi₁RightAsymp_real_re L μ_n x
  dsimp only at hre_r
  have heq_d : (psi₁RightAsymp L (μ_n : ℂ) x).re -
      (Real.sin φ * (T₁ + T₂ / μ_n) - Real.cos φ * (C₁ + M / μ_n)) =
      sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.cos (φ + A) * (Real.cos Δ - 1) +
      sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin (φ + A) * (Real.sin Δ - E_n / μ_n) -
      (sigmaMinus L.σ * L.m * Real.sin L.θ / μ_n) * (-1 : ℝ) ^ n *
        (Real.sin (φ + B_arg - Δ) - Real.sin (φ + B_arg)) -
      (sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) / (2 * μ_n)) * (-1 : ℝ) ^ n *
        (Real.sin (φ + A - Δ) - Real.sin (φ + A)) := by
    rw [hre_r, hmodel_eq, hcos_φ₂, hsin_φ₂, hsin_φ₃]
    ring
  have hcos_b : |Real.cos Δ - 1| ≤ (M_E + 1) ^ 2 / (n : ℝ) ^ 2 := by
    have h1 : |Real.cos Δ - 1| ≤ Δ ^ 2 := by
      have hsin_b : |Real.sin (Δ / 2)| ≤ |Δ| / 2 := by
        have h := Real.abs_sin_le_abs (x := Δ / 2); rwa [abs_div, abs_two] at h
      have hid : Real.cos Δ - 1 = -2 * Real.sin (Δ / 2) ^ 2 := by
        have h := Real.cos_two_mul (Δ / 2)
        have h2 : 2 * (Δ / 2) = Δ := by ring
        rw [h2] at h; linarith [Real.sin_sq_add_cos_sq (Δ / 2)]
      rw [hid, abs_mul, abs_neg, abs_two, abs_pow]
      have hsq : |Real.sin (Δ / 2)| ^ 2 ≤ (|Δ| / 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hsin_b 2
      calc 2 * |Real.sin (Δ / 2)| ^ 2 ≤ 2 * (|Δ| / 2) ^ 2 := by gcongr
        _ = Δ ^ 2 / 2 := by rw [div_pow, sq_abs]; ring
        _ ≤ Δ ^ 2 := by linarith [sq_nonneg Δ]
    have h2 : Δ ^ 2 ≤ ((M_E + 1) / (n : ℝ)) ^ 2 := by
      rw [← sq_abs Δ]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ_b 2
    calc |Real.cos Δ - 1| ≤ Δ ^ 2 := h1
      _ ≤ ((M_E + 1) / (n : ℝ)) ^ 2 := h2
      _ = (M_E + 1) ^ 2 / (n : ℝ) ^ 2 := by ring
  have hsin_Δ_b : |Real.sin Δ - Δ| ≤ (M_E + 1) ^ 2 / (n : ℝ) ^ 2 := by
    have h1 : |Real.sin Δ - Δ| ≤ Δ ^ 2 := by
      rcases lt_trichotomy Δ 0 with hneg | hzero | hpos
      · have hpos' : 0 < -Δ := neg_pos.mpr hneg
        have hs1 : -Δ - (-Δ) ^ 3 / 6 < Real.sin (-Δ) := Real.sin_gt_sub_cube hpos'
        have hs2 : Real.sin (-Δ) ≤ -Δ := Real.sin_le hpos'.le
        rw [Real.sin_neg] at hs1 hs2
        rw [abs_of_nonneg (by linarith)]
        have hneg1 : -Δ ≤ 1 := by rwa [abs_of_neg hneg] at hΔ_le1
        have hpow : (-Δ) ^ 3 / 6 ≤ Δ ^ 2 := by
          have hcube : (-Δ) ^ 3 ≤ (-Δ) ^ 2 := by
            calc (-Δ) ^ 3 = (-Δ) ^ 2 * (-Δ) := by ring
              _ ≤ (-Δ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hneg1 (sq_nonneg _)
              _ = (-Δ) ^ 2 := mul_one _
          have hsq_nn : 0 ≤ (-Δ) ^ 2 := sq_nonneg _
          linarith [show (-Δ) ^ 2 = Δ ^ 2 by ring]
        linarith
      · rw [hzero]; simp
      · have hs1 : Real.sin Δ ≤ Δ := Real.sin_le hpos.le
        have hs2 : Δ - Δ ^ 3 / 6 < Real.sin Δ := Real.sin_gt_sub_cube hpos
        have hpos1 : Δ ≤ 1 := by rwa [abs_of_pos hpos] at hΔ_le1
        rw [abs_of_nonpos (by linarith)]
        have hpow : Δ ^ 3 / 6 ≤ Δ ^ 2 := by
          have hcube : Δ ^ 3 ≤ Δ ^ 2 := by
            calc Δ ^ 3 = Δ ^ 2 * Δ := by ring
              _ ≤ Δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hpos1 (sq_nonneg _)
              _ = Δ ^ 2 := mul_one _
          have hsq_nn : 0 ≤ Δ ^ 2 := sq_nonneg _
          linarith
        linarith
    have h2 : Δ ^ 2 ≤ ((M_E + 1) / (n : ℝ)) ^ 2 := by
      rw [← sq_abs Δ]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ_b 2
    calc |Real.sin Δ - Δ| ≤ Δ ^ 2 := h1
      _ ≤ ((M_E + 1) / (n : ℝ)) ^ 2 := h2
      _ = (M_E + 1) ^ 2 / (n : ℝ) ^ 2 := by ring
  have hE_diff : |E_n / (n : ℝ) - E_n / μ_n| ≤ 2 * M_E * C_μ / (n : ℝ) ^ 2 := by
    have heq : E_n / (n : ℝ) - E_n / μ_n = E_n * (μ_n - (n : ℝ)) / ((n : ℝ) * μ_n) := by
      field_simp [hn_pos.ne', hμ_pos.ne']
    rw [heq, abs_div, abs_mul, abs_mul, abs_of_pos hn_pos, hμ_abs]
    have hnum : |E_n| * |μ_n - (n : ℝ)| ≤ M_E * C_μ :=
      mul_le_mul hE_b hμ_sub_n (abs_nonneg _) hM_E.le
    have hden : (n : ℝ) * ((n : ℝ) / 2) ≤ (n : ℝ) * μ_n :=
      mul_le_mul_of_nonneg_left hμ_half hn_pos.le
    calc |E_n| * |μ_n - (n : ℝ)| / ((n : ℝ) * μ_n)
        ≤ M_E * C_μ / ((n : ℝ) * ((n : ℝ) / 2)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 * M_E * C_μ / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
  have hsin_lip1 : |Real.sin (φ + B_arg - Δ) - Real.sin (φ + B_arg)| ≤ (M_E + 1) / (n : ℝ) := by
    have hsub := Real.abs_sin_sub_sin_le (φ + B_arg - Δ) (φ + B_arg)
    have hid : |(φ + B_arg - Δ) - (φ + B_arg)| = |Δ| := by rw [sub_sub_cancel_left, abs_neg]
    exact le_trans hsub (by rw [hid]; exact hΔ_b)
  have hsin_lip2 : |Real.sin (φ + A - Δ) - Real.sin (φ + A)| ≤ (M_E + 1) / (n : ℝ) := by
    have hsub := Real.abs_sin_sub_sin_le (φ + A - Δ) (φ + A)
    have hid : |(φ + A - Δ) - (φ + A)| = |Δ| := by rw [sub_sub_cancel_left, abs_neg]
    exact le_trans hsub (by rw [hid]; exact hΔ_b)
  have hT1 : |sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.cos (φ + A) * (Real.cos Δ - 1)| ≤
      |sigmaMinus L.σ| * (M_E + 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    calc |sigmaMinus L.σ| * |Real.cos (φ + A)| * |Real.cos Δ - 1|
        ≤ |sigmaMinus L.σ| * 1 * ((M_E + 1) ^ 2 / (n : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            hcos_b (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
      _ = |sigmaMinus L.σ| * (M_E + 1) ^ 2 / (n : ℝ) ^ 2 := by ring
  have hT2 : |sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin (φ + A) * (Real.sin Δ - E_n / μ_n)| ≤
      |sigmaMinus L.σ| * ((M_E + 1) ^ 2 + 2 * M_E * C_μ) / (n : ℝ) ^ 2 +
      |sigmaMinus L.σ| * |r₂| / (n : ℝ) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    have hsd : |Real.sin Δ - E_n / μ_n| ≤
        ((M_E + 1) ^ 2 + 2 * M_E * C_μ) / (n : ℝ) ^ 2 + |r₂| / (n : ℝ) := by
      have hid : Real.sin Δ - E_n / μ_n =
          (Real.sin Δ - Δ) + (E_n / (n : ℝ) - E_n / μ_n) + r₂ / (n : ℝ) := by
        dsimp only [Δ]; ring
      rw [hid]
      calc _ ≤ |Real.sin Δ - Δ| + |E_n / (n : ℝ) - E_n / μ_n| + |r₂ / (n : ℝ)| :=
            le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (M_E + 1) ^ 2 / (n : ℝ) ^ 2 + 2 * M_E * C_μ / (n : ℝ) ^ 2 + |r₂| / (n : ℝ) := by
            rw [abs_div, abs_of_pos hn_pos]
            exact add_le_add (add_le_add hsin_Δ_b hE_diff) le_rfl
        _ = ((M_E + 1) ^ 2 + 2 * M_E * C_μ) / (n : ℝ) ^ 2 + |r₂| / (n : ℝ) := by ring
    calc |sigmaMinus L.σ| * |Real.sin (φ + A)| * |Real.sin Δ - E_n / μ_n|
        ≤ |sigmaMinus L.σ| * 1 *
            (((M_E + 1) ^ 2 + 2 * M_E * C_μ) / (n : ℝ) ^ 2 + |r₂| / (n : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
            hsd (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
      _ = |sigmaMinus L.σ| * ((M_E + 1) ^ 2 + 2 * M_E * C_μ) / (n : ℝ) ^ 2 +
            |sigmaMinus L.σ| * |r₂| / (n : ℝ) := by ring
  have hT3 : |(sigmaMinus L.σ * L.m * Real.sin L.θ / μ_n) * (-1 : ℝ) ^ n *
      (Real.sin (φ + B_arg - Δ) - Real.sin (φ + B_arg))| ≤
      2 * |sigmaMinus L.σ| * |L.m| * (M_E + 1) / (n : ℝ) ^ 2 := by
    rw [abs_mul, abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      mul_one, hμ_abs]
    have hnum : |sigmaMinus L.σ| * |L.m| * |Real.sin L.θ| ≤ |sigmaMinus L.σ| * |L.m| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
    have hdiv1 : |sigmaMinus L.σ| * |L.m| * |Real.sin L.θ| / μ_n ≤
        |sigmaMinus L.σ| * |L.m| * 1 / ((n : ℝ) / 2) :=
      div_le_div₀ (by positivity) hnum (by positivity) hμ_half
    calc |sigmaMinus L.σ| * |L.m| * |Real.sin L.θ| / μ_n *
          |Real.sin (φ + B_arg - Δ) - Real.sin (φ + B_arg)|
        ≤ |sigmaMinus L.σ| * |L.m| * 1 / ((n : ℝ) / 2) * ((M_E + 1) / (n : ℝ)) :=
          mul_le_mul hdiv1 hsin_lip1 (abs_nonneg _) (by positivity)
      _ = 2 * |sigmaMinus L.σ| * |L.m| * (M_E + 1) / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
  have hT4 : |(sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) / (2 * μ_n)) * (-1 : ℝ) ^ n *
      (Real.sin (φ + A - Δ) - Real.sin (φ + A))| ≤
      |sigmaMinus L.σ| * L.m ^ 2 * Real.pi * (M_E + 1) / (n : ℝ) ^ 2 := by
    rw [abs_mul, abs_mul, abs_div, abs_mul, abs_mul, abs_mul, abs_sq, abs_of_nonneg hpix_nn,
      abs_two, hμ_abs, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    have hnum : |sigmaMinus L.σ| * L.m ^ 2 * (Real.pi - x) ≤
        |sigmaMinus L.σ| * L.m ^ 2 * Real.pi :=
      mul_le_mul_of_nonneg_left hpix_le (by positivity)
    have hden : 2 * ((n : ℝ) / 2) ≤ 2 * μ_n := mul_le_mul_of_nonneg_left hμ_half zero_le_two
    have hdiv1 : |sigmaMinus L.σ| * L.m ^ 2 * (Real.pi - x) / (2 * μ_n) ≤
        |sigmaMinus L.σ| * L.m ^ 2 * Real.pi / (2 * ((n : ℝ) / 2)) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    calc |sigmaMinus L.σ| * L.m ^ 2 * (Real.pi - x) / (2 * μ_n) *
          |Real.sin (φ + A - Δ) - Real.sin (φ + A)|
        ≤ |sigmaMinus L.σ| * L.m ^ 2 * Real.pi / (2 * ((n : ℝ) / 2)) * ((M_E + 1) / (n : ℝ)) :=
          mul_le_mul hdiv1 hsin_lip2 (abs_nonneg _) (by positivity)
      _ = |sigmaMinus L.σ| * L.m ^ 2 * Real.pi * (M_E + 1) / (n : ℝ) ^ 2 := by
          field_simp [hn_pos.ne']
  have htot : |(psi₁RightAsymp L (μ_n : ℂ) x).re -
      (Real.sin φ * (T₁ + T₂ / μ_n) - Real.cos φ * (C₁ + M / μ_n))| ≤
      C_trig / (n : ℝ) ^ 2 + |sigmaMinus L.σ| * |r₂| / (n : ℝ) := by
    rw [heq_d]
    have hadd0 := abs_add_le
      (sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.cos (φ + A) * (Real.cos Δ - 1))
      (sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin (φ + A) * (Real.sin Δ - E_n / μ_n))
    have h1 : |sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.cos (φ + A) * (Real.cos Δ - 1) +
          sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin (φ + A) * (Real.sin Δ - E_n / μ_n) -
          (sigmaMinus L.σ * L.m * Real.sin L.θ / μ_n) * (-1 : ℝ) ^ n *
            (Real.sin (φ + B_arg - Δ) - Real.sin (φ + B_arg)) -
          (sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) / (2 * μ_n)) * (-1 : ℝ) ^ n *
            (Real.sin (φ + A - Δ) - Real.sin (φ + A))| ≤
        (|sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.cos (φ + A) * (Real.cos Δ - 1)| +
          |sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin (φ + A) * (Real.sin Δ - E_n / μ_n)|) +
        |(sigmaMinus L.σ * L.m * Real.sin L.θ / μ_n) * (-1 : ℝ) ^ n *
            (Real.sin (φ + B_arg - Δ) - Real.sin (φ + B_arg))| +
        |(sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) / (2 * μ_n)) * (-1 : ℝ) ^ n *
            (Real.sin (φ + A - Δ) - Real.sin (φ + A))| := by
      refine le_trans (abs_sub _ _) (add_le_add ?_ le_rfl)
      exact le_trans (abs_sub _ _) (add_le_add hadd0 le_rfl)
    have h2 : (|sigmaMinus L.σ| * (M_E + 1) ^ 2 / (n : ℝ) ^ 2 +
          (|sigmaMinus L.σ| * ((M_E + 1) ^ 2 + 2 * M_E * C_μ) / (n : ℝ) ^ 2 +
            |sigmaMinus L.σ| * |r₂| / (n : ℝ))) +
          2 * |sigmaMinus L.σ| * |L.m| * (M_E + 1) / (n : ℝ) ^ 2 +
          |sigmaMinus L.σ| * L.m ^ 2 * Real.pi * (M_E + 1) / (n : ℝ) ^ 2 =
        (|sigmaMinus L.σ| * (2 * (M_E + 1) ^ 2 + 2 * M_E * C_μ +
          2 * |L.m| * (M_E + 1) + L.m ^ 2 * Real.pi * (M_E + 1))) / (n : ℝ) ^ 2 +
          |sigmaMinus L.σ| * |r₂| / (n : ℝ) := by ring
    have h4 : (|sigmaMinus L.σ| * (2 * (M_E + 1) ^ 2 + 2 * M_E * C_μ +
          2 * |L.m| * (M_E + 1) + L.m ^ 2 * Real.pi * (M_E + 1))) / (n : ℝ) ^ 2 ≤
        C_trig / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hC_trig_ge (sq_nonneg _)
    linarith
  have hp1 : C_trig / (n : ℝ) ^ 2 ≤ (ε₁ / 4) / μ_n := by
    have hC_nn : 0 ≤ C_trig := le_trans (by positivity) hC_trig_ge
    have hmul : 8 * C_trig ≤ (n : ℝ) * ε₁ := (div_le_iff₀ hε₁).mp hn_Ctrig
    have hmul_n : 8 * C_trig * (n : ℝ) ≤ (n : ℝ) * ε₁ * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hmul hn_pos.le
    have hdiv4 : C_trig * (2 * (n : ℝ)) ≤ (ε₁ / 4) * (n : ℝ) ^ 2 := by
      have hid1 : C_trig * (2 * (n : ℝ)) = (8 * C_trig * (n : ℝ)) / 4 := by ring
      have hid2 : (ε₁ / 4) * (n : ℝ) ^ 2 = ((n : ℝ) * ε₁ * (n : ℝ)) / 4 := by ring
      linarith
    rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hμ_pos]
    exact le_trans (mul_le_mul_of_nonneg_left hμ_le_2n hC_nn) hdiv4
  have hp2 : |sigmaMinus L.σ| * |r₂| / (n : ℝ) ≤ (ε₁ / 4) / μ_n := by
    have hnum2 : |sigmaMinus L.σ| * |r₂| * μ_n ≤ (ε₁ / 4) * (n : ℝ) := by
      have hsm_mul : |sigmaMinus L.σ| * |r₂| ≤ ε₁ / 8 := by
        have hle : |sigmaMinus L.σ| / (|sigmaMinus L.σ| + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        have hden_ne : |sigmaMinus L.σ| + 1 ≠ 0 := by positivity
        calc |sigmaMinus L.σ| * |r₂|
            ≤ |sigmaMinus L.σ| * (ε₁ / (8 * (|sigmaMinus L.σ| + 1))) :=
              mul_le_mul_of_nonneg_left hr₂_ε₁ (abs_nonneg _)
          _ = (|sigmaMinus L.σ| / (|sigmaMinus L.σ| + 1)) * (ε₁ / 8) := by
              field_simp [hden_ne]
          _ ≤ 1 * (ε₁ / 8) := mul_le_mul_of_nonneg_right hle (by positivity)
          _ = ε₁ / 8 := one_mul _
      calc |sigmaMinus L.σ| * |r₂| * μ_n ≤ (ε₁ / 8) * (2 * (n : ℝ)) :=
            mul_le_mul hsm_mul hμ_le_2n hμ_pos.le (by positivity)
        _ = (ε₁ / 4) * (n : ℝ) := by ring
    rwa [div_le_div_iff₀ hn_pos hμ_pos]
  have hsum : (ε₁ / 4) / μ_n + (ε₁ / 4) / μ_n = (ε₁ / 2) / μ_n := by ring
  dsimp only [φ, T₁, C₁, T₂, M] at htot
  exact le_trans htot (le_trans (add_le_add hp1 hp2) hsum.le)

private lemma node_right_asymp_parity (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ)
    {N₀ : ℕ} {C_eig : ℝ} (hC_eig : 0 ≤ C_eig)
    (hμ_asymp : ∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
      |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ))
    {T₁_min : ℝ} (hT₁_min : 0 < T₁_min)
    (p : ℕ → Prop)
    (hT₁_low : ∀ n : ℕ, p n → T₁_min ≤ |nodalT1Star L n|) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, p n → ∀ (j : ℕ) (x : ℝ),
      x ∈ Icc (Real.pi / 2) Real.pi →
      psi₁ L (μ n : ℂ) x = 0 →
      |(μ n * x - rho L.V x) -
        ((j : ℝ) * Real.pi + Real.arctan (nodalC1Star L n / nodalT1Star L n))| ≤ Real.pi / 2 →
      |x - nodeRightAsymp L n j x| ≤ ε / (n : ℝ) ^ 2 := by
  intro ε hε
  obtain ⟨Mρ, hMρ, hρ_b⟩ := rho_abs_bound L
  obtain ⟨M_E, hM_E, hE_b⟩ := eigenvalueShiftLimit_abs_bound L
  let M_γ : ℝ := |L.β| + |L.θ| + Real.pi / 2 + 1
  have hM_γ1 : 1 ≤ M_γ := by
    dsimp only [M_γ]; linarith [Real.pi_gt_three, abs_nonneg L.β, abs_nonneg L.θ]
  let M_S : ℝ := Mρ + Real.pi / 2 + 1
  have hM_S_pos : 0 < M_S := by dsimp only [M_S]; positivity
  have hsp_nn : 0 ≤ sigmaPlus L.σ := (sigmaPlus_pos L.hσ).le
  let B₀ : ℝ := max T₁_min (sigmaPlus L.σ + |sigmaMinus L.σ| +
    (sigmaPlus L.σ + |sigmaMinus L.σ|) * |L.m| +
    (sigmaPlus L.σ + |sigmaMinus L.σ|) * L.m ^ 2 * Real.pi / 2 +
    |sigmaMinus L.σ| * M_E + 1)
  have hB₀_ge : T₁_min ≤ B₀ := le_max_left _ _
  let B : ℝ := max 1 (2 * B₀ ^ 2 / T₁_min ^ 2 + 1)
  have hB1 : 1 ≤ B := le_max_left _ _
  let C_μ : ℝ := C_eig + M_γ / Real.pi + 1
  have hC_μ1 : 1 ≤ C_μ := by
    dsimp only [C_μ]; linarith [show 0 ≤ M_γ / Real.pi by positivity, hC_eig]
  let C_j : ℝ := 2 * Real.pi + M_S + 2
  have hC_j1 : 1 ≤ C_j := by dsimp only [C_j]; linarith [Real.pi_gt_three]
  obtain ⟨R₀, C₀, hR₀, hC₀, hphase⟩ := phase_perturbation_asymp hT₁_min hB₀_ge
  obtain ⟨A_rem, hA_rem, hdiv⟩ := nodal_div_mu_asymp hM_γ1 hM_E hM_S_pos hB1 hC_j1 hC_μ1
  let ε₁ : ℝ := min 1 (ε / (16 * C₀))
  have hε₁ : 0 < ε₁ := lt_min zero_lt_one (by positivity)
  have hε₁1 : ε₁ ≤ 1 := min_le_left _ _
  let C_trig : ℝ := |sigmaMinus L.σ| * (4 * (M_E + 1) ^ 2 + 4 * M_E * C_μ +
    2 * |L.m| * (M_E + 1) + L.m ^ 2 * Real.pi * (M_E + 1) + 1)
  let ε₂ : ℝ := min (min 1 (ε * Real.pi / (8 * (C_j + 1))))
    (ε₁ / (8 * (|sigmaMinus L.σ| + 1)))
  have hε₂ : 0 < ε₂ := lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
  obtain ⟨R₁, hR₁, hthm1⟩ := theorem1_right L (ε₁ / 2) (half_pos hε₁)
  obtain ⟨N_eig2, hN_eig2⟩ := eigenvalue_second_order_asymp L (N₀ := N₀) (C_eig := C_eig)
    hC_eig hμ_asymp ε₂ hε₂
  let N_bound : ℝ := max (max (2 * R₁) (2 * R₀ / ε₁))
    (max (max (2 * C_μ) (8 * A_rem / ε)) (max (4 * (C_j + 1) / Real.pi)
      (max (8 * C_trig / ε₁) (max (M_E + 2) (max (2 * B) ε)))))
  obtain ⟨N_arch, hN_arch⟩ := exists_nat_gt N_bound
  refine ⟨max (max N₀ N_eig2) N_arch + 1, fun n hn hpn j x hx hpsi0 hbranch ↦ ?_⟩
  have hn_Nμ0 : N₀ ≤ n :=
    le_trans (le_trans (le_max_left N₀ N_eig2) (le_max_left _ N_arch)) (by omega)
  have hn_Neig2 : N_eig2 ≤ n :=
    le_trans (le_trans (le_max_right N₀ N_eig2) (le_max_left _ N_arch)) (by omega)
  have hn_Narch : N_arch < n :=
    lt_of_le_of_lt (le_max_right (max N₀ N_eig2) N_arch) (by omega)
  have hn_gt : N_bound < (n : ℝ) := lt_trans hN_arch (Nat.cast_lt.mpr hn_Narch)
  have hnb1 : max (2 * C_μ) (8 * A_rem / ε) ≤ N_bound :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hnb2 : max (4 * (C_j + 1) / Real.pi)
      (max (8 * C_trig / ε₁) (max (M_E + 2) (max (2 * B) ε))) ≤ N_bound :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hnb3 : max (8 * C_trig / ε₁) (max (M_E + 2) (max (2 * B) ε)) ≤ N_bound :=
    le_trans (le_max_right _ _) hnb2
  have hnb4 : max (M_E + 2) (max (2 * B) ε) ≤ N_bound := le_trans (le_max_right _ _) hnb3
  have hnb5 : max (2 * B) ε ≤ N_bound := le_trans (le_max_right _ _) hnb4
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by dsimp only [N_bound]; positivity) hn_gt.le
  have hn_2R₁ : 2 * R₁ ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_gt.le
  have hn_2R₀ : 2 * R₀ / ε₁ ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_gt.le
  have hn_2Cμ : 2 * C_μ ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) hnb1) hn_gt.le
  have hn_8A : 8 * A_rem / ε ≤ (n : ℝ) := le_trans (le_trans (le_max_right _ _) hnb1) hn_gt.le
  have hn_Cj : 4 * (C_j + 1) / Real.pi ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) hnb2) hn_gt.le
  have hn_Ctrig : 8 * C_trig / ε₁ ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) hnb3) hn_gt.le
  have hn_ME2 : M_E + 2 ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) hnb4) hn_gt.le
  have hn_2B : 2 * B ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) hnb5) hn_gt.le
  have hn_ε : ε ≤ (n : ℝ) := le_trans (le_trans (le_max_right _ _) hnb5) hn_gt.le
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hμ_diff0 : |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ) :=
    (hμ_asymp n hn_Nμ0).2
  have hμ_sub_n : |μ n - (n : ℝ)| ≤ C_μ := by
    have hμ₀ : unperturbedEigenvalue L n - (n : ℝ) = -gammaShift L n / Real.pi := by
      rw [unperturbedEigenvalue_def, gammaShift_def]; norm_cast; ring
    calc |μ n - (n : ℝ)|
        ≤ |μ n - unperturbedEigenvalue L n| + |unperturbedEigenvalue L n - (n : ℝ)| :=
          abs_sub_le _ _ _
      _ ≤ C_eig + M_γ / Real.pi := by
          rw [hμ₀, abs_div, abs_neg, abs_of_pos Real.pi_pos]
          have h1 : C_eig / (n : ℝ) ≤ C_eig := div_le_self hC_eig hn1
          refine add_le_add (le_trans hμ_diff0 h1) (div_le_div_of_nonneg_right ?_ Real.pi_pos.le)
          dsimp only [M_γ]; linarith [gammaShift_abs_bound L n]
      _ ≤ C_μ := by dsimp only [C_μ]; linarith
  have hμ_half : (n : ℝ) / 2 ≤ μ n := by
    linarith [(abs_le.mp hμ_sub_n).1]
  have hμ_pos : 0 < μ n := by linarith
  have hμ_abs : |μ n| = μ n := abs_of_pos hμ_pos
  have hμ_le_2n : μ n ≤ 2 * (n : ℝ) := by
    linarith [(abs_le.mp hμ_sub_n).2]
  have hμ_ge_R₁ : R₁ ≤ ‖(μ n : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, hμ_abs]
    linarith
  have hμ_ge_R₀ : R₀ / ε₁ ≤ |μ n| := by
    rw [hμ_abs]
    have hdiv2 : 2 * (R₀ / ε₁) = 2 * R₀ / ε₁ := by ring
    linarith
  have hx_pi : x ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
  have hψR0 : psi₁Right L (μ n : ℂ) x = 0 :=
    psi₁Right_eq_zero_of_psi₁_eq_zero L (μ n : ℂ) hx hpsi0
  obtain ⟨hb1, _⟩ := hthm1 (μ n : ℂ) hμ_ge_R₁ x hx
  rw [hψR0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, hμ_abs] at hb1
  have hre_b : |(psi₁RightAsymp L (μ n : ℂ) x).re| ≤ (ε₁ / 2) / μ n := by
    calc |(psi₁RightAsymp L (μ n : ℂ) x).re|
        ≤ ‖psi₁RightAsymp L (μ n : ℂ) x‖ := Complex.abs_re_le_norm _
      _ ≤ (ε₁ / 2) * (Real.exp (|(μ n : ℂ).im| * x) / μ n) := hb1
      _ = (ε₁ / 2) / μ n := by simp [div_eq_mul_inv]
  let T₁ : ℝ := nodalT1Star L n
  let C₁ : ℝ := nodalC1Star L n
  let T₂ : ℝ := nodalT2Star L n x
  let M : ℝ := nodalMStar L n x
  have hsm_nn : 0 ≤ (sigmaPlus L.σ + |sigmaMinus L.σ|) * |L.m| :=
    mul_nonneg (add_nonneg hsp_nn (abs_nonneg _)) (abs_nonneg _)
  have hsm2_nn : 0 ≤ (sigmaPlus L.σ + |sigmaMinus L.σ|) * L.m ^ 2 * Real.pi / 2 := by positivity
  have hsme_nn : 0 ≤ |sigmaMinus L.σ| * M_E := mul_nonneg (abs_nonneg _) hM_E.le
  have hT₁_B : |T₁| ≤ B₀ := by
    dsimp only [T₁, B₀]; rw [nodalT1Star_def]
    refine le_max_of_le_right ?_
    calc |sigmaPlus L.σ * Real.sin L.θ - sigmaMinus L.σ * (-1 : ℝ) ^ n *
            Real.sin (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2))|
        ≤ |sigmaPlus L.σ * Real.sin L.θ| + |sigmaMinus L.σ * (-1 : ℝ) ^ n *
            Real.sin (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) +
              2 * rho L.V (Real.pi / 2))| := abs_sub _ _
      _ ≤ sigmaPlus L.σ * 1 + |sigmaMinus L.σ| * 1 * 1 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (sigmaPlus_pos L.hσ), abs_pow, abs_neg,
            abs_one, one_pow]
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_sin_le_one _
      _ ≤ _ := by linarith [hsm_nn, hsm2_nn, hsme_nn]
  have hC₁_B : |C₁| ≤ B₀ := by
    dsimp only [C₁, B₀]; rw [nodalC1Star_def]
    refine le_max_of_le_right ?_
    calc |-sigmaPlus L.σ * Real.cos L.θ - sigmaMinus L.σ * (-1 : ℝ) ^ n *
            Real.cos (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2))|
        ≤ |-sigmaPlus L.σ * Real.cos L.θ| + |sigmaMinus L.σ * (-1 : ℝ) ^ n *
            Real.cos (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) +
              2 * rho L.V (Real.pi / 2))| := abs_sub _ _
      _ ≤ sigmaPlus L.σ * 1 + |sigmaMinus L.σ| * 1 * 1 := by
          rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (sigmaPlus_pos L.hσ), abs_pow,
            abs_neg, abs_one, one_pow]
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ ≤ _ := by linarith [hsm_nn, hsm2_nn, hsme_nn]
  have hx_nonneg : 0 ≤ x := hx_pi.1
  have hpix_nonneg : 0 ≤ Real.pi - x := sub_nonneg.mpr hx.2
  have hpix_le : Real.pi - x ≤ Real.pi := by linarith
  have hT₂_B : |T₂| ≤ B₀ := by
    dsimp only [T₂, B₀]; rw [nodalT2Star_def]
    refine le_max_of_le_right ?_
    set A := L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)
    have a1 : |sigmaPlus L.σ * L.m * Real.sin L.θ| ≤ sigmaPlus L.σ * |L.m| := by
      rw [abs_mul, abs_mul, abs_of_pos (sigmaPlus_pos L.hσ)]
      calc sigmaPlus L.σ * |L.m| * |Real.sin L.θ| ≤ sigmaPlus L.σ * |L.m| * 1 := by
            gcongr; exact Real.abs_sin_le_one _
        _ = sigmaPlus L.σ * |L.m| := mul_one _
    have a2 : |sigmaMinus L.σ * L.m * Real.sin L.θ * (-1 : ℝ) ^ n *
        Real.cos (gammaShift L n + 2 * rho L.V (Real.pi / 2))| ≤ |sigmaMinus L.σ| * |L.m| := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      calc |sigmaMinus L.σ| * |L.m| * |Real.sin L.θ| *
            |Real.cos (gammaShift L n + 2 * rho L.V (Real.pi / 2))|
          ≤ |sigmaMinus L.σ| * |L.m| * 1 * 1 := by
            gcongr
            · exact Real.abs_sin_le_one _
            · exact Real.abs_cos_le_one _
        _ = |sigmaMinus L.σ| * |L.m| := by ring
    have a3 : |1 / 2 * sigmaPlus L.σ * L.m ^ 2 * x * Real.cos L.θ| ≤
        sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (sigmaPlus_pos L.hσ), abs_sq, abs_of_nonneg hx_nonneg]
      calc 1 / 2 * sigmaPlus L.σ * L.m ^ 2 * x * |Real.cos L.θ|
          ≤ 1 / 2 * sigmaPlus L.σ * L.m ^ 2 * Real.pi * 1 := by
            gcongr
            · exact hx_pi.2
            · exact Real.abs_cos_le_one _
        _ = sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 := by ring
    have a4 : |1 / 2 * sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) * (-1 : ℝ) ^ n * Real.cos A| ≤
        |sigmaMinus L.σ| * L.m ^ 2 * Real.pi / 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_sq, abs_of_nonneg hpix_nonneg, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      calc 1 / 2 * |sigmaMinus L.σ| * L.m ^ 2 * (Real.pi - x) * |Real.cos A|
          ≤ 1 / 2 * |sigmaMinus L.σ| * L.m ^ 2 * Real.pi * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hpix_le (by positivity))
              (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = |sigmaMinus L.σ| * L.m ^ 2 * Real.pi / 2 := by ring
    have a5 : |sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.cos A * eigenvalueShiftLimit L n| ≤
        |sigmaMinus L.σ| * M_E := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      calc |sigmaMinus L.σ| * |Real.cos A| * |eigenvalueShiftLimit L n|
          ≤ |sigmaMinus L.σ| * 1 * M_E := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact hE_b n
        _ = |sigmaMinus L.σ| * M_E := by ring
    have htri1 := abs_sub (sigmaPlus L.σ * L.m * Real.sin L.θ)
      (sigmaMinus L.σ * L.m * Real.sin L.θ * (-1 : ℝ) ^ n *
        Real.cos (gammaShift L n + 2 * rho L.V (Real.pi / 2)))
    have htri2 := abs_add_le (sigmaPlus L.σ * L.m * Real.sin L.θ -
      sigmaMinus L.σ * L.m * Real.sin L.θ * (-1 : ℝ) ^ n *
        Real.cos (gammaShift L n + 2 * rho L.V (Real.pi / 2)))
      (1 / 2 * sigmaPlus L.σ * L.m ^ 2 * x * Real.cos L.θ)
    have htri3 := abs_sub (sigmaPlus L.σ * L.m * Real.sin L.θ -
      sigmaMinus L.σ * L.m * Real.sin L.θ * (-1 : ℝ) ^ n *
        Real.cos (gammaShift L n + 2 * rho L.V (Real.pi / 2)) +
      1 / 2 * sigmaPlus L.σ * L.m ^ 2 * x * Real.cos L.θ)
      (1 / 2 * sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) * (-1 : ℝ) ^ n * Real.cos A)
    have htri4 := abs_add_le (sigmaPlus L.σ * L.m * Real.sin L.θ -
      sigmaMinus L.σ * L.m * Real.sin L.θ * (-1 : ℝ) ^ n *
        Real.cos (gammaShift L n + 2 * rho L.V (Real.pi / 2)) +
      1 / 2 * sigmaPlus L.σ * L.m ^ 2 * x * Real.cos L.θ -
      1 / 2 * sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) * (-1 : ℝ) ^ n * Real.cos A)
      (sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.cos A * eigenvalueShiftLimit L n)
    linarith [sigmaPlus_pos L.hσ, abs_nonneg (sigmaMinus L.σ), a1, a2, a3, a4, a5,
      htri1, htri2, htri3, htri4]
  have hM_B : |M| ≤ B₀ := by
    dsimp only [M, B₀]; rw [nodalMStar_def]
    refine le_max_of_le_right ?_
    set A := L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)
    have b1 : |(-1 : ℝ) ^ n * sigmaMinus L.σ * L.m * Real.sin L.θ *
        Real.sin (gammaShift L n + 2 * rho L.V (Real.pi / 2))| ≤ |sigmaMinus L.σ| * |L.m| := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      calc |sigmaMinus L.σ| * |L.m| * |Real.sin L.θ| *
            |Real.sin (gammaShift L n + 2 * rho L.V (Real.pi / 2))|
          ≤ |sigmaMinus L.σ| * |L.m| * 1 * 1 := by
            gcongr
            · exact Real.abs_sin_le_one _
            · exact Real.abs_sin_le_one _
        _ = |sigmaMinus L.σ| * |L.m| := by ring
    have b2 : |sigmaPlus L.σ * L.m ^ 2 / 2 * x * Real.sin L.θ| ≤
        sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 := by
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos (sigmaPlus_pos L.hσ), abs_sq,
        abs_two, abs_of_nonneg hx_nonneg]
      calc sigmaPlus L.σ * L.m ^ 2 / 2 * x * |Real.sin L.θ|
          ≤ sigmaPlus L.σ * L.m ^ 2 / 2 * Real.pi * 1 := by
            gcongr
            · exact hx_pi.2
            · exact Real.abs_sin_le_one _
        _ = sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 := by ring
    have b3 : |(-1 : ℝ) ^ n * sigmaMinus L.σ * L.m ^ 2 / 2 * (Real.pi - x) * Real.sin A| ≤
        |sigmaMinus L.σ| * L.m ^ 2 * Real.pi / 2 := by
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_sq, abs_two, abs_of_nonneg hpix_nonneg]
      calc |sigmaMinus L.σ| * L.m ^ 2 / 2 * (Real.pi - x) * |Real.sin A|
          ≤ |sigmaMinus L.σ| * L.m ^ 2 / 2 * Real.pi * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hpix_le (by positivity))
              (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
        _ = |sigmaMinus L.σ| * L.m ^ 2 * Real.pi / 2 := by ring
    have b4 : |sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin A * eigenvalueShiftLimit L n| ≤
        |sigmaMinus L.σ| * M_E := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      calc |sigmaMinus L.σ| * |Real.sin A| * |eigenvalueShiftLimit L n|
          ≤ |sigmaMinus L.σ| * 1 * M_E := by
            gcongr
            · exact Real.abs_sin_le_one _
            · exact hE_b n
        _ = |sigmaMinus L.σ| * M_E := by ring
    have hadd1 := abs_add_le ((-1 : ℝ) ^ n * sigmaMinus L.σ * L.m * Real.sin L.θ *
      Real.sin (gammaShift L n + 2 * rho L.V (Real.pi / 2)))
      (sigmaPlus L.σ * L.m ^ 2 / 2 * x * Real.sin L.θ)
    have hadd2 := abs_add_le ((-1 : ℝ) ^ n * sigmaMinus L.σ * L.m * Real.sin L.θ *
      Real.sin (gammaShift L n + 2 * rho L.V (Real.pi / 2)) +
      sigmaPlus L.σ * L.m ^ 2 / 2 * x * Real.sin L.θ)
      ((-1 : ℝ) ^ n * sigmaMinus L.σ * L.m ^ 2 / 2 * (Real.pi - x) * Real.sin A)
    have hsub3 := abs_sub ((-1 : ℝ) ^ n * sigmaMinus L.σ * L.m * Real.sin L.θ *
      Real.sin (gammaShift L n + 2 * rho L.V (Real.pi / 2)) +
      sigmaPlus L.σ * L.m ^ 2 / 2 * x * Real.sin L.θ +
      (-1 : ℝ) ^ n * sigmaMinus L.σ * L.m ^ 2 / 2 * (Real.pi - x) * Real.sin A)
      (sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin A * eigenvalueShiftLimit L n)
    linarith [sigmaPlus_pos L.hσ, abs_nonneg (sigmaMinus L.σ),
      mul_nonneg (sigmaPlus_pos L.hσ).le (abs_nonneg L.m), b1, b2, b3, b4, hadd1, hadd2, hsub3]
  let r₂ : ℝ := (n : ℝ) * Real.pi * (μ n - unperturbedEigenvalue L n) - eigenvalueShiftLimit L n
  have hr₂_b : |r₂| ≤ ε₂ := hN_eig2.2 n hn_Neig2
  have hr₂_1 : |r₂| ≤ 1 := le_trans hr₂_b (le_trans (min_le_left _ _) (min_le_left _ _))
  let φ : ℝ := μ n * x - rho L.V x
  have hC_trig_ge : |sigmaMinus L.σ| * (2 * (M_E + 1) ^ 2 + 2 * M_E * C_μ +
      2 * |L.m| * (M_E + 1) + L.m ^ 2 * Real.pi * (M_E + 1)) ≤ C_trig := by
    dsimp only [C_trig]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : 0 ≤ (M_E + 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ M_E * C_μ := mul_nonneg hM_E.le (by dsimp only [C_μ]; positivity)
    linarith
  have htrig_diff : |(psi₁RightAsymp L (μ n : ℂ) x).re -
      (Real.sin φ * (T₁ + T₂ / μ n) - Real.cos φ * (C₁ + M / μ n))| ≤ (ε₁ / 2) / μ n :=
    right_trig_diff_bound hε₁ hM_E (by dsimp only [C_μ]; positivity) hx_nonneg hx.2 hn_pos
      hμ_half hμ_le_2n hμ_sub_n (hE_b n) hr₂_1 (le_trans hr₂_b (min_le_right _ _))
      hn_ME2 hn_Ctrig hC_trig_ge rfl
  have hF_b : |Real.sin φ * (T₁ + T₂ / μ n) - Real.cos φ * (C₁ + M / μ n)| ≤ ε₁ / |μ n| := by
    rw [hμ_abs]
    have h1 := abs_sub_le (Real.sin φ * (T₁ + T₂ / μ n) - Real.cos φ * (C₁ + M / μ n))
      (psi₁RightAsymp L (μ n : ℂ) x).re 0
    rw [sub_zero, sub_zero, abs_sub_comm _ (psi₁RightAsymp L (μ n : ℂ) x).re] at h1
    have hsum : (ε₁ / 2) / μ n + (ε₁ / 2) / μ n = ε₁ / μ n := by ring
    exact le_trans h1 (le_trans (add_le_add htrig_diff hre_b) hsum.le)
  let α_n : ℝ := Real.arctan (C₁ / T₁)
  let P_R : ℝ := (M * T₁ - C₁ * T₂) / (T₁ ^ 2 + C₁ ^ 2)
  have hden_pos : 0 < T₁ ^ 2 + C₁ ^ 2 := by
    have ht0 : T₁ ≠ 0 := abs_pos.mp (lt_of_lt_of_le hT₁_min (hT₁_low n hpn))
    positivity
  have hPR_B : |P_R| ≤ B := by
    dsimp only [P_R, B]
    refine le_max_of_le_right ?_
    rw [abs_div, abs_of_pos hden_pos]
    have hnum : |M * T₁ - C₁ * T₂| ≤ 2 * B₀ ^ 2 := by
      calc |M * T₁ - C₁ * T₂| ≤ |M * T₁| + |C₁ * T₂| := abs_sub _ _
        _ = |M| * |T₁| + |C₁| * |T₂| := by rw [abs_mul, abs_mul]
        _ ≤ B₀ * B₀ + B₀ * B₀ := add_le_add (mul_le_mul hM_B hT₁_B (abs_nonneg _) (by positivity))
            (mul_le_mul hC₁_B hT₂_B (abs_nonneg _) (by positivity))
        _ = 2 * B₀ ^ 2 := by ring
    have hden_ge : T₁_min ^ 2 ≤ T₁ ^ 2 + C₁ ^ 2 := by
      have h1 : T₁_min ^ 2 ≤ T₁ ^ 2 := by
        rw [← sq_abs T₁]; gcongr; exact hT₁_low n hpn
      linarith [sq_nonneg C₁]
    calc |M * T₁ - C₁ * T₂| / (T₁ ^ 2 + C₁ ^ 2)
        ≤ (2 * B₀ ^ 2) / T₁_min ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos hT₁_min) hden_ge
      _ ≤ 2 * B₀ ^ 2 / T₁_min ^ 2 + 1 := by linarith
  have hphase_app := hphase (T₁ := T₁) (C₁ := C₁) (T₂ := T₂) (M := M)
    (hT₁_low n hpn) hT₁_B hC₁_B hT₂_B hM_B hε₁ hε₁1 (μ := μ n) (φ := φ) (j := (j : ℤ))
    hμ_ge_R₀ hF_b (by simpa [φ, T₁, C₁] using hbranch)
  simp only [Int.cast_natCast] at hphase_app
  let r₁ : ℝ := φ - ((j : ℝ) * Real.pi + α_n + P_R / μ n)
  have hr₁_b : |r₁| ≤ ε / (8 * (n : ℝ)) := by
    have hpa : |r₁| ≤ C₀ * ε₁ / |μ n| := by
      dsimp only [r₁, α_n, P_R]
      simpa only [mul_comm (T₁ ^ 2 + C₁ ^ 2) (μ n), div_div] using hphase_app
    calc |r₁| ≤ C₀ * ε₁ / |μ n| := hpa
      _ ≤ C₀ * (ε / (16 * C₀)) / ((n : ℝ) / 2) := by
          rw [hμ_abs]; gcongr; exact min_le_right _ _
      _ = ε / (8 * (n : ℝ)) := by field_simp [hC₀.ne', hn_pos.ne']; ring
  let S₁ : ℝ := rho L.V x + α_n
  have hS₁_b : |S₁| ≤ M_S := by
    dsimp only [S₁, M_S, α_n]
    calc |rho L.V x + Real.arctan (C₁ / T₁)|
        ≤ |rho L.V x| + |Real.arctan (C₁ / T₁)| := abs_add_le _ _
      _ ≤ Mρ + Real.pi / 2 + 1 := by
          have harc : |Real.arctan (C₁ / T₁)| ≤ Real.pi / 2 := abs_le.mpr
            ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
          linarith [hρ_b x hx_pi, harc]
  have hj_div_n : |(j : ℝ) * Real.pi / (n : ℝ)| ≤ C_j := by
    have h1 : |r₁| ≤ 1 := by
      calc |r₁| ≤ ε / (8 * (n : ℝ)) := hr₁_b
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : |P_R / μ n| ≤ 1 := by
      rw [abs_div, hμ_abs]
      calc |P_R| / μ n ≤ B / ((n : ℝ) / 2) := by gcongr
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have heq_j : (j : ℝ) * Real.pi = μ n * x - S₁ - P_R / μ n - r₁ := by
      dsimp only [r₁, φ, S₁]; ring
    have hμx : |μ n * x| ≤ 2 * Real.pi * (n : ℝ) := by
      rw [abs_mul, hμ_abs, abs_of_nonneg hx_nonneg]
      calc μ n * x ≤ (2 * (n : ℝ)) * Real.pi :=
            mul_le_mul hμ_le_2n hx_pi.2 hx_nonneg (by positivity)
        _ = 2 * Real.pi * (n : ℝ) := by ring
    rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos, heq_j]
    have htri1 := abs_sub (μ n * x - S₁ - P_R / μ n) r₁
    have htri2 := abs_sub (μ n * x - S₁) (P_R / μ n)
    have htri3 := abs_sub (μ n * x) S₁
    have hfin : |μ n * x - S₁ - P_R / μ n - r₁| ≤ 2 * Real.pi * (n : ℝ) + M_S + 2 := by
      linarith
    have hMS_le : M_S + 2 ≤ (M_S + 2) * (n : ℝ) := le_mul_of_one_le_right (by positivity) hn1
    have hCj : 2 * Real.pi * (n : ℝ) + (M_S + 2) * (n : ℝ) = C_j * (n : ℝ) := by
      dsimp only [C_j]; ring
    linarith
  have hμ_exp : μ n = (n : ℝ) - gammaShift L n / Real.pi +
      (eigenvalueShiftLimit L n + r₂) / ((n : ℝ) * Real.pi) := by
    dsimp only [r₂]
    rw [unperturbedEigenvalue_def, gammaShift_def]
    have hpow : (-1 : ℝ) ^ (n : ℤ) = (-1 : ℝ) ^ n := zpow_natCast _ _
    have hnz : ((n : ℤ) : ℝ) = (n : ℝ) := Int.cast_natCast n
    rw [hpow, hnz]
    field_simp [hn_pos.ne', Real.pi_ne_zero]; ring
  have hμx_exp : μ n * x = (j : ℝ) * Real.pi + S₁ + P_R / μ n + r₁ := by
    dsimp only [r₁, φ, S₁]; ring
  have hn_ge_div : max (max (2 * C_μ) (8 * A_rem / ε)) (4 * (C_j + 1) / Real.pi) ≤ (n : ℝ) :=
    max_le (max_le hn_2Cμ hn_8A) hn_Cj
  have hγ_le_M : |gammaShift L n| ≤ M_γ := by
    dsimp only [M_γ]; linarith [gammaShift_abs_bound L n]
  have hdiv_res := hdiv hε hn1 hn_ge_div hμ_half hμ_sub_n hγ_le_M
    (hE_b n) hS₁_b hPR_B hj_div_n hr₁_b (le_trans hr₂_b (min_le_left _ _)) hμ_exp hμx_exp
  have hnodal_eq : nodeRightAsymp L n j x =
      ((j : ℝ) * Real.pi / (n : ℝ) +
        gammaShift L n / ((n : ℝ) * Real.pi) * ((j : ℝ) * Real.pi / (n : ℝ)) +
        gammaShift L n ^ 2 / ((n : ℝ) ^ 2 * Real.pi ^ 2) * ((j : ℝ) * Real.pi / (n : ℝ)) +
        S₁ / (n : ℝ) + gammaShift L n * S₁ / ((n : ℝ) * (n : ℝ) * Real.pi) +
        P_R / (n : ℝ) ^ 2 -
        eigenvalueShiftLimit L n / ((n : ℝ) ^ 2 * Real.pi) * ((j : ℝ) * Real.pi / (n : ℝ))) := by
    rw [nodeRightAsymp_def]
    dsimp only [S₁, α_n, P_R]
    change _ + (M * T₁ - C₁ * T₂) / ((n : ℝ) ^ 2 * (T₁ ^ 2 + C₁ ^ 2)) - _ =
      _ + ((M * T₁ - C₁ * T₂) / (T₁ ^ 2 + C₁ ^ 2)) / (n : ℝ) ^ 2 - _
    field_simp [hn_pos.ne', hden_pos.ne']
    ring
  rw [hnodal_eq]
  simpa only [sq] using hdiv_res

/-- Uniform $o(1/n^2)$ asymptotic expansion of nodes $x \in [\pi/2, \pi]$ in Lemma 1. -/
theorem node_right_asymp (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ)
    {N₀ : ℕ} {C_eig : ℝ} (hC_eig : 0 ≤ C_eig)
    (hμ_asymp : ∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
      |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, nodalT1Star L n ≠ 0 → ∀ (j : ℕ) (x : ℝ),
      x ∈ Icc (Real.pi / 2) Real.pi →
      psi₁ L (μ n : ℂ) x = 0 →
      |(μ n * x - rho L.V x) -
        ((j : ℝ) * Real.pi + Real.arctan (nodalC1Star L n / nodalT1Star L n))| ≤ Real.pi / 2 →
      |x - nodeRightAsymp L n j x| ≤ ε / (n : ℝ) ^ 2 := by
  intro ε hε
  let T₁_min : ℝ := min
    (if nodalT1Star L 0 = 0 then 1 else |nodalT1Star L 0|)
    (if nodalT1Star L 1 = 0 then 1 else |nodalT1Star L 1|)
  have hT₁_min : 0 < T₁_min := by
    dsimp only [T₁_min]
    refine lt_min ?_ ?_
    · split_ifs with h0
      · exact zero_lt_one
      · exact abs_pos.mpr h0
    · split_ifs with h1
      · exact zero_lt_one
      · exact abs_pos.mpr h1
  refine node_right_asymp_parity L μ hC_eig hμ_asymp hT₁_min
    (fun n ↦ nodalT1Star L n ≠ 0) (fun n hn ↦ ?_) ε hε
  rcases Nat.even_or_odd n with he | ho
  · have hpar : nodalT1Star L n = nodalT1Star L 0 := by
      rw [nodalT1Star_def, nodalT1Star_def]; simp [he.neg_one_pow]
    have h0 : nodalT1Star L 0 ≠ 0 := hpar ▸ hn
    rw [hpar]
    calc T₁_min ≤ if nodalT1Star L 0 = 0 then 1 else |nodalT1Star L 0| := min_le_left _ _
      _ = |nodalT1Star L 0| := ite_eq_right_iff.mpr fun h ↦ absurd h h0
  · have hpar : nodalT1Star L n = nodalT1Star L 1 := by
      rw [nodalT1Star_def, nodalT1Star_def]; simp [ho.neg_one_pow]
    have h1 : nodalT1Star L 1 ≠ 0 := hpar ▸ hn
    rw [hpar]
    calc T₁_min ≤ if nodalT1Star L 1 = 0 then 1 else |nodalT1Star L 1| := min_le_right _ _
      _ = |nodalT1Star L 1| := ite_eq_right_iff.mpr fun h ↦ absurd h h1

/-- Even-index specialization of `node_right_asymp`, requiring only `nodalT1Star L 0 ≠ 0`. -/
theorem node_right_asymp_even (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ)
    {N₀ : ℕ} {C_eig : ℝ} (hC_eig : 0 ≤ C_eig)
    (hμ_asymp : ∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
      |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ))
    (hT₁₀ : nodalT1Star L 0 ≠ 0) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ (j : ℕ) (x : ℝ),
      x ∈ Icc (Real.pi / 2) Real.pi →
      psi₁ L (μ n : ℂ) x = 0 →
      |(μ n * x - rho L.V x) -
        ((j : ℝ) * Real.pi + Real.arctan (nodalC1Star L n / nodalT1Star L n))| ≤ Real.pi / 2 →
      |x - nodeRightAsymp L n j x| ≤ ε / (n : ℝ) ^ 2 := by
  intro ε hε
  obtain ⟨N, hN⟩ := node_right_asymp L μ hC_eig hμ_asymp ε hε
  refine ⟨N, fun n hn he j x hx hpsi0 hbr ↦ hN n hn ?_ j x hx hpsi0 hbr⟩
  have hpar : nodalT1Star L n = nodalT1Star L 0 := by
    rw [nodalT1Star_def, nodalT1Star_def]; simp [he.neg_one_pow]
  rwa [hpar]

end

end Papers.arxiv_2503_01403
