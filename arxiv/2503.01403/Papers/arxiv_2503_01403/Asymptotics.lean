module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import «Papers».arxiv_2503_01403.RightJumpAsymptotics

/-!
# Uniform Asymptotic Representations of $\psi_1(x, \mu)$ and $\psi_2(x, \mu)$ (Theorem 1)

Establishes the uniform $o(e^{|\mathrm{Im}\mu| x} / \mu)$ asymptotic expansions (9)–(12) of the
fundamental solution $\psi(x, \mu) = (\psi_1(x, \mu), \psi_2(x, \mu))^T$ as $|\mu| \to \infty$
on $[0, \pi / 2]$ and $[\pi / 2, \pi]$ (Theorem 1 of arXiv:2503.01403v1).

## Main declarations

- `Papers.arxiv_2503_01403.theorem1_left`: Theorem 1 on $[0, \pi / 2]$ (equations (9)–(10)).
- `Papers.arxiv_2503_01403.theorem1_right`: Theorem 1 on $[\pi / 2, \pi]$ (equations (11)–(12),
  with the corrected $-\frac{\sigma^- m \cos\theta}{\mu}$ coefficient; see
  `README.md#formalization-notes`).
- `Papers.arxiv_2503_01403.theorem1`: combined Theorem 1 on $[0, \pi]$.

## Source correspondence

- Theorem 1, equations (9)–(12): `main.tex`, lines 211–257.
-/

@[expose] public section

open Complex Set
open scoped Topology

namespace Papers.arxiv_2503_01403

/-- Theorem 1 (left branch, equations (9)–(10)): for $|\mu| \to \infty$, uniformly for
$x \in [0, \pi / 2]$, $\psi_1^-(x, \mu)$ and $\psi_2^-(x, \mu)$ satisfy the asymptotic expansions
(9)–(10) up to $o(e^{|\mathrm{Im}\mu| x} / \mu)$. -/
theorem theorem1_left (L : DiscontinuousDiracProblem) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ (μ : ℂ), R ≤ ‖μ‖ → ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2),
      ‖psi₁Left L μ x - psi₁LeftAsymp L μ x‖ ≤ ε * (Real.exp (|μ.im| * x) / ‖μ‖) ∧
      ‖psi₂Left L μ x - psi₂LeftAsymp L μ x‖ ≤ ε * (Real.exp (|μ.im| * x) / ‖μ‖) := by
  intro ε hε
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨R, hR, hasymp⟩ := gaugeVolterraSol_asymp L.m L.hV_cont hpi ε hε
  refine ⟨R, hR, fun μ hμ x hx ↦ ?_⟩
  let w₁₀ := Complex.exp (I * (L.θ : ℂ))
  let w₂₀ := Complex.exp (-I * (L.θ : ℂ))
  have hM₀ : max ‖w₁₀‖ ‖w₂₀‖ = 1 := by
    have h1 : ‖w₁₀‖ = 1 := by dsimp only [w₁₀]; rw [Complex.norm_exp]; simp
    have h2 : ‖w₂₀‖ = 1 := by dsimp only [w₂₀]; rw [Complex.norm_exp]; simp
    simp [h1, h2]
  obtain ⟨hb1, hb2⟩ := hasymp μ hμ w₁₀ w₂₀ x hx
  rw [hM₀, mul_one, sub_zero] at hb1 hb2
  set d₁ : ℂ := (wLeft L μ x).1 - (gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ x).1
  set d₂ : ℂ := (wLeft L μ x).2 - (gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ x).2
  have hμ_pos : 0 < ‖μ‖ := lt_of_lt_of_le hR hμ
  have hμ_ne : μ ≠ 0 := norm_ne_zero_iff.mp hμ_pos.ne'
  obtain ⟨hbt1, hbt2⟩ := backTransform_gaugeAsympApprox_eq L.m L.V μ hμ_ne 0 x w₁₀ w₂₀
  have hA : (Complex.exp (I * (rho L.V 0 : ℂ)) * w₁₀ +
      Complex.exp (-I * (rho L.V 0 : ℂ)) * w₂₀) / 2 = (Real.cos L.θ : ℂ) := by
    simp only [rho_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, w₁₀, w₂₀]
    have hneg : -I * (L.θ : ℂ) = -(I * (L.θ : ℂ)) := by ring
    rw [hneg, ← complex_cos_real_exp]
  have hB : I * (Complex.exp (I * (rho L.V 0 : ℂ)) * w₁₀ -
      Complex.exp (-I * (rho L.V 0 : ℂ)) * w₂₀) / 2 = -(Real.sin L.θ : ℂ) := by
    simp only [rho_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, w₁₀, w₂₀]
    rw [complex_sin_real_exp]
    have hneg : -I * (L.θ : ℂ) = -(I * (L.θ : ℂ)) := by ring
    rw [hneg]
    field_simp [Complex.I_ne_zero]
    ring_nf; simp only [Complex.I_sq]; ring
  have hα : μ * ((x - 0 : ℝ) : ℂ) - (rho L.V x : ℂ) + (rho L.V 0 : ℂ) =
      μ * (x : ℂ) - (rho L.V x : ℂ) := by simp
  have heq₁ : psi₁LeftAsymp L μ x =
      (Complex.exp (I * (rho L.V x : ℂ)) * (gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ x).1 +
        Complex.exp (-I * (rho L.V x : ℂ)) * (gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ x).2) / 2 := by
    rw [hbt1, hA, hB, hα]
    dsimp only [psi₁LeftAsymp]
    have hcos_sub : (Real.cos L.θ : ℂ) * Complex.cos (μ * (x : ℂ) - (rho L.V x : ℂ)) +
        (Real.sin L.θ : ℂ) * Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ)) =
        Complex.cos (μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)) := by
      rw [Complex.cos_sub (μ * (x : ℂ) - (rho L.V x : ℂ)) (L.θ : ℂ),
        Complex.ofReal_cos, Complex.ofReal_sin]; ring
    have hsin_sub : (Real.cos L.θ : ℂ) * Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ)) -
        (Real.sin L.θ : ℂ) * Complex.cos (μ * (x : ℂ) - (rho L.V x : ℂ)) =
        Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)) := by
      rw [Complex.sin_sub (μ * (x : ℂ) - (rho L.V x : ℂ)) (L.θ : ℂ),
        Complex.ofReal_cos, Complex.ofReal_sin]; ring
    simp only [sub_zero]
    linear_combination -hcos_sub - ((L.m : ℂ) ^ 2 * (x : ℂ) / (2 * μ)) * hsin_sub
  have heq₂ : psi₂LeftAsymp L μ x =
      I * (Complex.exp (I * (rho L.V x : ℂ)) * (gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ x).1 -
        Complex.exp (-I * (rho L.V x : ℂ)) * (gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ x).2) / 2 := by
    rw [hbt2, hA, hB, hα]
    dsimp only [psi₂LeftAsymp]
    have hcos_sub : (Real.cos L.θ : ℂ) * Complex.cos (μ * (x : ℂ) - (rho L.V x : ℂ)) +
        (Real.sin L.θ : ℂ) * Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ)) =
        Complex.cos (μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)) := by
      rw [Complex.cos_sub (μ * (x : ℂ) - (rho L.V x : ℂ)) (L.θ : ℂ),
        Complex.ofReal_cos, Complex.ofReal_sin]; ring
    have hsin_sub : (Real.cos L.θ : ℂ) * Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ)) -
        (Real.sin L.θ : ℂ) * Complex.cos (μ * (x : ℂ) - (rho L.V x : ℂ)) =
        Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)) := by
      rw [Complex.sin_sub (μ * (x : ℂ) - (rho L.V x : ℂ)) (L.θ : ℂ),
        Complex.ofReal_cos, Complex.ofReal_sin]; ring
    simp only [sub_zero]
    linear_combination -hsin_sub + ((L.m : ℂ) ^ 2 * (x : ℂ) / (2 * μ)) * hcos_sub
  have he1 : ‖Complex.exp (I * (rho L.V x : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
  have he2 : ‖Complex.exp (-I * (rho L.V x : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
  have hd1 : ‖d₁‖ ≤ ε * (Real.exp (|μ.im| * x) / ‖μ‖) := by
    simpa only [d₁, wLeft, w₁₀, w₂₀] using hb1
  have hd2 : ‖d₂‖ ≤ ε * (Real.exp (|μ.im| * x) / ‖μ‖) := by
    simpa only [d₂, wLeft, w₁₀, w₂₀] using hb2
  refine ⟨?_, ?_⟩
  · have hdiff : psi₁Left L μ x - psi₁LeftAsymp L μ x =
        (Complex.exp (I * (rho L.V x : ℂ)) * d₁ + Complex.exp (-I * (rho L.V x : ℂ)) * d₂) / 2 := by
      rw [heq₁]; dsimp only [psi₁Left, d₁, d₂]; ring
    rw [hdiff, norm_div, Complex.norm_ofNat]
    calc ‖Complex.exp (I * (rho L.V x : ℂ)) * d₁ + Complex.exp (-I * (rho L.V x : ℂ)) * d₂‖ / 2
        ≤ (‖Complex.exp (I * (rho L.V x : ℂ)) * d₁‖ +
            ‖Complex.exp (-I * (rho L.V x : ℂ)) * d₂‖) / 2 :=
          div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
      _ = (‖d₁‖ + ‖d₂‖) / 2 := by rw [norm_mul, norm_mul, he1, he2, one_mul, one_mul]
      _ ≤ (ε * (Real.exp (|μ.im| * x) / ‖μ‖) + ε * (Real.exp (|μ.im| * x) / ‖μ‖)) / 2 :=
          div_le_div_of_nonneg_right (add_le_add hd1 hd2) zero_le_two
      _ = ε * (Real.exp (|μ.im| * x) / ‖μ‖) := by ring
  · have hdiff : psi₂Left L μ x - psi₂LeftAsymp L μ x =
        I * (Complex.exp (I * (rho L.V x : ℂ)) * d₁ -
          Complex.exp (-I * (rho L.V x : ℂ)) * d₂) / 2 := by
      rw [heq₂]; dsimp only [psi₂Left, d₁, d₂]; ring
    rw [hdiff, norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_I, one_mul]
    calc ‖Complex.exp (I * (rho L.V x : ℂ)) * d₁ - Complex.exp (-I * (rho L.V x : ℂ)) * d₂‖ / 2
        ≤ (‖Complex.exp (I * (rho L.V x : ℂ)) * d₁‖ +
            ‖Complex.exp (-I * (rho L.V x : ℂ)) * d₂‖) / 2 :=
          div_le_div_of_nonneg_right (norm_sub_le _ _) zero_le_two
      _ = (‖d₁‖ + ‖d₂‖) / 2 := by rw [norm_mul, norm_mul, he1, he2, one_mul, one_mul]
      _ ≤ (ε * (Real.exp (|μ.im| * x) / ‖μ‖) + ε * (Real.exp (|μ.im| * x) / ‖μ‖)) / 2 :=
          div_le_div_of_nonneg_right (add_le_add hd1 hd2) zero_le_two
      _ = ε * (Real.exp (|μ.im| * x) / ‖μ‖) := by ring


/-- Theorem 1 (right branch, equations (11)–(12)): for $|\mu| \to \infty$, uniformly for
$x \in [\pi / 2, \pi]$, $\psi_1^+(x, \mu)$ and $\psi_2^+(x, \mu)$ satisfy the asymptotic expansions
(11)–(12) up to $o(e^{|\mathrm{Im}\mu| x} / \mu)$ (with the corrected
$-\frac{\sigma^- m \cos\theta}{\mu}$ coefficient in equation (12)). -/
theorem theorem1_right (L : DiscontinuousDiracProblem) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ (μ : ℂ), R ≤ ‖μ‖ → ∀ x ∈ Icc (Real.pi / 2) Real.pi,
      ‖psi₁Right L μ x - psi₁RightAsymp L μ x‖ ≤ ε * (Real.exp (|μ.im| * x) / ‖μ‖) ∧
      ‖psi₂Right L μ x - psi₂RightAsymp L μ x‖ ≤ ε * (Real.exp (|μ.im| * x) / ‖μ‖) := by
  intro ε hε
  have hpi1 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hpi2 : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  let S_sig : ℝ := |sigmaPlus L.σ| + |sigmaMinus L.σ|
  let M_half : ℝ := 1 + |L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2
  let C_linR : ℝ := 1 + |L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2
  let C_jump : ℝ := S_sig * C_linR + 1
  have hC_jump : 0 < C_jump := by positivity
  let εL : ℝ := ε / (3 * C_jump)
  have hεL : 0 < εL := div_pos hε (by positivity)
  let εR : ℝ := ε / (3 * (S_sig * (M_half + 1) + 1))
  have hεR : 0 < εR := div_pos hε (by positivity)
  let Cq : ℝ := (|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
    ((|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2) * (|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2))
  obtain ⟨RL, hRL_pos, hL_asymp⟩ := gaugeVolterraSol_asymp L.m L.hV_cont hpi1 εL hεL
  obtain ⟨RR, hRR_pos, hR_asymp⟩ := gaugeVolterraSol_asymp L.m L.hV_cont hpi2 εR hεR
  let R := max (max RL RR) (max (max 1 (ε / 3 + 1)) (3 * (Cq + 1) / ε + 1))
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity)
    (((le_max_left 1 _).trans (le_max_left _ _)).trans (le_max_right _ _))
  refine ⟨R, hR_pos, fun μ hμ x hx ↦ ?_⟩
  have hμ_ge1 : 1 ≤ ‖μ‖ :=
    (((le_max_left 1 _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hμ
  have hμ_eps3 : ε / 3 ≤ ‖μ‖ :=
    (show ε / 3 ≤ ε / 3 + 1 by linarith).trans
      ((((le_max_right 1 _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hμ)
  have hμ_pos : 0 < ‖μ‖ := lt_of_lt_of_le zero_lt_one hμ_ge1
  have hμ_ne : μ ≠ 0 := norm_ne_zero_iff.mp hμ_pos.ne'
  have hμ_RL : RL ≤ ‖μ‖ := ((le_max_left RL RR).trans (le_max_left _ _)).trans hμ
  have hμ_RR : RR ≤ ‖μ‖ := ((le_max_right RL RR).trans (le_max_left _ _)).trans hμ
  have hμ_cq : 3 * (Cq + 1) / ε ≤ ‖μ‖ :=
    (show 3 * (Cq + 1) / ε ≤ 3 * (Cq + 1) / ε + 1 by linarith).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans hμ)
  let w₁₀ := Complex.exp (I * (L.θ : ℂ))
  let w₂₀ := Complex.exp (-I * (L.θ : ℂ))
  have hM₀_L : max ‖w₁₀‖ ‖w₂₀‖ = 1 := by
    have h1 : ‖w₁₀‖ = 1 := by dsimp only [w₁₀]; rw [Complex.norm_exp]; simp
    have h2 : ‖w₂₀‖ = 1 := by dsimp only [w₂₀]; rw [Complex.norm_exp]; simp
    simp [h1, h2]
  have hhalf_mem : Real.pi / 2 ∈ Icc (0 : ℝ) (Real.pi / 2) := right_mem_Icc.mpr hpi1
  obtain ⟨hbL1, hbL2⟩ := hL_asymp μ hμ_RL w₁₀ w₂₀ (Real.pi / 2) hhalf_mem
  rw [hM₀_L, mul_one, sub_zero] at hbL1 hbL2
  set rhalf : ℂ := (rho L.V (Real.pi / 2) : ℂ)
  set w₁m : ℂ := (wLeft L μ (Real.pi / 2)).1
  set w₂m : ℂ := (wLeft L μ (Real.pi / 2)).2
  set wh := gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ (Real.pi / 2)
  set w₁p : ℂ := (sigmaPlus L.σ : ℂ) * w₁m +
    (sigmaMinus L.σ : ℂ) * Complex.exp (-2 * I * rhalf) * w₂m
  set w₂p : ℂ := (sigmaMinus L.σ : ℂ) * Complex.exp (2 * I * rhalf) * w₁m +
    (sigmaPlus L.σ : ℂ) * w₂m
  set u₁p : ℂ := (sigmaPlus L.σ : ℂ) * wh.1 +
    (sigmaMinus L.σ : ℂ) * Complex.exp (-2 * I * rhalf) * wh.2
  set u₂p : ℂ := (sigmaMinus L.σ : ℂ) * Complex.exp (2 * I * rhalf) * wh.1 +
    (sigmaPlus L.σ : ℂ) * wh.2
  have her1 : ‖Complex.exp (-2 * I * rhalf)‖ = 1 := by rw [Complex.norm_exp]; simp [rhalf]
  have her2 : ‖Complex.exp (2 * I * rhalf)‖ = 1 := by rw [Complex.norm_exp]; simp [rhalf]
  -- Bound `‖wh.1‖, ‖wh.2‖ ≤ M_half * exp(|Im μ| π/2)`
  have hwh_bound : max ‖wh.1‖ ‖wh.2‖ ≤ M_half * Real.exp (|μ.im| * (Real.pi / 2)) := by
    have h0 := norm_gaugeAsympApprox_sub L.m L.V μ hμ_ne 0 (Real.pi / 2) (Real.pi / 2) hpi1 le_rfl
      w₁₀ w₂₀ 0 0
    simp only [sub_zero, hM₀_L] at h0
    have hzero : gaugeAsympApprox L.m L.V μ 0 0 0 (Real.pi / 2) = (0, 0) := by
      simp [gaugeAsympApprox]
    rw [hzero] at h0
    simp only [sub_zero] at h0
    have hcl : 1 + |L.m| / ‖μ‖ + |L.m| ^ 2 * (Real.pi / 2 - 0) / (2 * ‖μ‖) ≤ M_half := by
      simp only [sub_zero]
      have h1 : |L.m| / ‖μ‖ ≤ |L.m| := div_le_self (abs_nonneg _) hμ_ge1
      have h2 : |L.m| ^ 2 * (Real.pi / 2) / (2 * ‖μ‖) ≤ |L.m| ^ 2 * (Real.pi / 2) / 2 := by
        rw [← div_div]; exact div_le_self (by positivity) hμ_ge1
      dsimp only [M_half]; linarith
    have hcl' : (1 + |L.m| / ‖μ‖ + |L.m| ^ 2 * (Real.pi / 2) / (2 * ‖μ‖)) * 1 ≤ M_half := by
      rw [mul_one]; simpa only [sub_zero] using hcl
    refine max_le ?_ ?_
    · exact h0.1.trans (mul_le_mul_of_nonneg_right hcl' (Real.exp_pos _).le)
    · exact h0.2.trans (mul_le_mul_of_nonneg_right hcl' (Real.exp_pos _).le)
  -- Bound `max ‖w₁p - u₁p‖ ‖w₂p - u₂p‖ ≤ S_sig * εL * (exp(|Im μ| π/2) / ‖μ‖)`
  have hwm1 : ‖w₁m - wh.1‖ ≤ εL * (Real.exp (|μ.im| * (Real.pi / 2)) / ‖μ‖) := by
    simpa only [w₁m, wLeft, w₁₀, w₂₀] using hbL1
  have hwm2 : ‖w₂m - wh.2‖ ≤ εL * (Real.exp (|μ.im| * (Real.pi / 2)) / ‖μ‖) := by
    simpa only [w₂m, wLeft, w₁₀, w₂₀] using hbL2
  have hdu_bound : max ‖w₁p - u₁p‖ ‖w₂p - u₂p‖ ≤
      S_sig * εL * (Real.exp (|μ.im| * (Real.pi / 2)) / ‖μ‖) := by
    have hd1 : ‖w₁p - u₁p‖ ≤ S_sig * εL * (Real.exp (|μ.im| * (Real.pi / 2)) / ‖μ‖) := by
      have heq : w₁p - u₁p = (sigmaPlus L.σ : ℂ) * (w₁m - wh.1) +
          (sigmaMinus L.σ : ℂ) * Complex.exp (-2 * I * rhalf) * (w₂m - wh.2) := by
        dsimp only [w₁p, u₁p]; ring
      rw [heq]
      calc ‖_‖ ≤ ‖(sigmaPlus L.σ : ℂ) * (w₁m - wh.1)‖ +
              ‖(sigmaMinus L.σ : ℂ) * Complex.exp (-2 * I * rhalf) * (w₂m - wh.2)‖ :=
            norm_add_le _ _
        _ = |sigmaPlus L.σ| * ‖w₁m - wh.1‖ + |sigmaMinus L.σ| * ‖w₂m - wh.2‖ := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_real, Real.norm_eq_abs, her1, mul_one]
        _ ≤ |sigmaPlus L.σ| * (εL * (Real.exp (|μ.im| * (Real.pi / 2)) / ‖μ‖)) +
              |sigmaMinus L.σ| * (εL * (Real.exp (|μ.im| * (Real.pi / 2)) / ‖μ‖)) :=
            add_le_add (mul_le_mul_of_nonneg_left hwm1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hwm2 (abs_nonneg _))
        _ = _ := by dsimp only [S_sig]; ring
    have hd2 : ‖w₂p - u₂p‖ ≤ S_sig * εL * (Real.exp (|μ.im| * (Real.pi / 2)) / ‖μ‖) := by
      have heq : w₂p - u₂p = (sigmaMinus L.σ : ℂ) * Complex.exp (2 * I * rhalf) * (w₁m - wh.1) +
          (sigmaPlus L.σ : ℂ) * (w₂m - wh.2) := by
        dsimp only [w₂p, u₂p]; ring
      rw [heq]
      calc ‖_‖ ≤ ‖(sigmaMinus L.σ : ℂ) * Complex.exp (2 * I * rhalf) * (w₁m - wh.1)‖ +
              ‖(sigmaPlus L.σ : ℂ) * (w₂m - wh.2)‖ := norm_add_le _ _
        _ = |sigmaMinus L.σ| * ‖w₁m - wh.1‖ + |sigmaPlus L.σ| * ‖w₂m - wh.2‖ := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_real, Real.norm_eq_abs, her2, mul_one]
        _ ≤ |sigmaMinus L.σ| * (εL * (Real.exp (|μ.im| * (Real.pi / 2)) / ‖μ‖)) +
              |sigmaPlus L.σ| * (εL * (Real.exp (|μ.im| * (Real.pi / 2)) / ‖μ‖)) :=
            add_le_add (mul_le_mul_of_nonneg_left hwm1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hwm2 (abs_nonneg _))
        _ = _ := by dsimp only [S_sig]; ring
    exact max_le hd1 hd2
  -- Bound `max ‖w₁p‖ ‖w₂p‖ ≤ S_sig * (M_half + 1) * exp(|Im μ| π/2)`
  have hu_bound : max ‖u₁p‖ ‖u₂p‖ ≤ S_sig * M_half * Real.exp (|μ.im| * (Real.pi / 2)) := by
    have h1 : ‖u₁p‖ ≤ S_sig * M_half * Real.exp (|μ.im| * (Real.pi / 2)) := by
      dsimp only [u₁p]
      calc ‖_‖ ≤ ‖(sigmaPlus L.σ : ℂ) * wh.1‖ +
              ‖(sigmaMinus L.σ : ℂ) * Complex.exp (-2 * I * rhalf) * wh.2‖ := norm_add_le _ _
        _ = |sigmaPlus L.σ| * ‖wh.1‖ + |sigmaMinus L.σ| * ‖wh.2‖ := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_real, Real.norm_eq_abs, her1, mul_one]
        _ ≤ |sigmaPlus L.σ| * (M_half * Real.exp (|μ.im| * (Real.pi / 2))) +
              |sigmaMinus L.σ| * (M_half * Real.exp (|μ.im| * (Real.pi / 2))) := by
            gcongr
            · exact (le_max_left _ _).trans hwh_bound
            · exact (le_max_right _ _).trans hwh_bound
        _ = _ := by dsimp only [S_sig]; ring
    have h2 : ‖u₂p‖ ≤ S_sig * M_half * Real.exp (|μ.im| * (Real.pi / 2)) := by
      dsimp only [u₂p]
      calc ‖_‖ ≤ ‖(sigmaMinus L.σ : ℂ) * Complex.exp (2 * I * rhalf) * wh.1‖ +
              ‖(sigmaPlus L.σ : ℂ) * wh.2‖ := norm_add_le _ _
        _ = |sigmaMinus L.σ| * ‖wh.1‖ + |sigmaPlus L.σ| * ‖wh.2‖ := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_real, Real.norm_eq_abs, her2, mul_one]
        _ ≤ |sigmaMinus L.σ| * (M_half * Real.exp (|μ.im| * (Real.pi / 2))) +
              |sigmaPlus L.σ| * (M_half * Real.exp (|μ.im| * (Real.pi / 2))) := by
            gcongr
            · exact (le_max_left _ _).trans hwh_bound
            · exact (le_max_right _ _).trans hwh_bound
        _ = _ := by dsimp only [S_sig]; ring
    exact max_le h1 h2
  have hwp_bound : max ‖w₁p‖ ‖w₂p‖ ≤
      S_sig * (M_half + 1) * Real.exp (|μ.im| * (Real.pi / 2)) := by
    have hεL_le : εL / ‖μ‖ ≤ 1 := by
      have h1 : εL ≤ ‖μ‖ := by
        have hC_jump_ge1 : 1 ≤ C_jump := by
          dsimp only [C_jump]; linarith [show 0 ≤ S_sig * C_linR by positivity]
        have hle : εL ≤ ε / 3 := by
          dsimp only [εL]
          exact div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
        exact hle.trans hμ_eps3
      exact (div_le_one hμ_pos).mpr h1
    have hstep : S_sig * εL * (Real.exp (|μ.im| * (Real.pi / 2)) / ‖μ‖) ≤
        S_sig * Real.exp (|μ.im| * (Real.pi / 2)) := by
      calc _ = S_sig * (εL / ‖μ‖) * Real.exp (|μ.im| * (Real.pi / 2)) := by ring
        _ ≤ S_sig * 1 * Real.exp (|μ.im| * (Real.pi / 2)) := by gcongr
        _ = _ := by ring
    refine max_le ?_ ?_
    · calc ‖w₁p‖ = ‖u₁p + (w₁p - u₁p)‖ := by ring_nf
        _ ≤ ‖u₁p‖ + ‖w₁p - u₁p‖ := norm_add_le _ _
        _ ≤ S_sig * M_half * Real.exp (|μ.im| * (Real.pi / 2)) +
              S_sig * εL * (Real.exp (|μ.im| * (Real.pi / 2)) / ‖μ‖) :=
            add_le_add ((le_max_left _ _).trans hu_bound) ((le_max_left _ _).trans hdu_bound)
        _ ≤ S_sig * M_half * Real.exp (|μ.im| * (Real.pi / 2)) +
              S_sig * Real.exp (|μ.im| * (Real.pi / 2)) := by linarith [hstep]
        _ = _ := by ring
    · calc ‖w₂p‖ = ‖u₂p + (w₂p - u₂p)‖ := by ring_nf
        _ ≤ ‖u₂p‖ + ‖w₂p - u₂p‖ := norm_add_le _ _
        _ ≤ S_sig * M_half * Real.exp (|μ.im| * (Real.pi / 2)) +
              S_sig * εL * (Real.exp (|μ.im| * (Real.pi / 2)) / ‖μ‖) :=
            add_le_add ((le_max_right _ _).trans hu_bound) ((le_max_right _ _).trans hdu_bound)
        _ ≤ S_sig * M_half * Real.exp (|μ.im| * (Real.pi / 2)) +
              S_sig * Real.exp (|μ.im| * (Real.pi / 2)) := by linarith [hstep]
        _ = _ := by ring
  obtain ⟨hbR1, hbR2⟩ := hR_asymp μ hμ_RR w₁p w₂p x hx
  have hlin_diff := norm_gaugeAsympApprox_sub L.m L.V μ hμ_ne (Real.pi / 2) x Real.pi hx.1 hx.2
    w₁p w₂p u₁p u₂p
  obtain ⟨hbt_b1, hbt_b2⟩ := backTransform_right_asymp_bound L μ hμ_ne hx
  have hexp_prod : Real.exp (|μ.im| * (x - Real.pi / 2)) * Real.exp (|μ.im| * (Real.pi / 2)) =
      Real.exp (|μ.im| * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hterm1 : εR * max ‖w₁p‖ ‖w₂p‖ * (Real.exp (|μ.im| * (x - Real.pi / 2)) / ‖μ‖) ≤
      (ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) := by
    calc _ ≤ εR * (S_sig * (M_half + 1) * Real.exp (|μ.im| * (Real.pi / 2))) *
            (Real.exp (|μ.im| * (x - Real.pi / 2)) / ‖μ‖) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hwp_bound hεR.le) (by positivity)
      _ = (εR * (S_sig * (M_half + 1))) *
            ((Real.exp (|μ.im| * (x - Real.pi / 2)) *
              Real.exp (|μ.im| * (Real.pi / 2))) / ‖μ‖) := by
          ring
      _ = (εR * (S_sig * (M_half + 1))) * (Real.exp (|μ.im| * x) / ‖μ‖) := by rw [hexp_prod]
      _ ≤ (ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hden1 : S_sig * (M_half + 1) + 1 ≠ 0 := by positivity
          calc εR * (S_sig * (M_half + 1))
              ≤ εR * (S_sig * (M_half + 1) + 1) :=
                mul_le_mul_of_nonneg_left (by linarith only) hεR.le
            _ = ε / 3 := by dsimp only [εR]; field_simp [hden1]
  have hterm2 : (1 + |L.m| / ‖μ‖ + |L.m| ^ 2 * (Real.pi - Real.pi / 2) / (2 * ‖μ‖)) *
      max ‖w₁p - u₁p‖ ‖w₂p - u₂p‖ * Real.exp (|μ.im| * (x - Real.pi / 2)) ≤
      (ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) := by
    have hcl : 1 + |L.m| / ‖μ‖ + |L.m| ^ 2 * (Real.pi - Real.pi / 2) / (2 * ‖μ‖) ≤ C_linR := by
      have h1 : |L.m| / ‖μ‖ ≤ |L.m| := div_le_self (abs_nonneg _) hμ_ge1
      have h2 : |L.m| ^ 2 * (Real.pi - Real.pi / 2) / (2 * ‖μ‖) ≤
          |L.m| ^ 2 * (Real.pi / 2) / 2 := by
        have hpi_eq : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
        rw [hpi_eq, ← div_div]; exact div_le_self (by positivity) hμ_ge1
      dsimp only [C_linR]; linarith only [h1, h2]
    calc _ ≤ C_linR * (S_sig * εL * (Real.exp (|μ.im| * (Real.pi / 2)) / ‖μ‖)) *
            Real.exp (|μ.im| * (x - Real.pi / 2)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hcl hdu_bound (by positivity) (by positivity))
            (Real.exp_pos _).le
      _ = (εL * (S_sig * C_linR)) *
            ((Real.exp (|μ.im| * (x - Real.pi / 2)) *
              Real.exp (|μ.im| * (Real.pi / 2))) / ‖μ‖) := by
          ring
      _ = (εL * (S_sig * C_linR)) * (Real.exp (|μ.im| * x) / ‖μ‖) := by rw [hexp_prod]
      _ ≤ (ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc εL * (S_sig * C_linR)
              ≤ εL * C_jump :=
                mul_le_mul_of_nonneg_left (by dsimp only [C_jump]; linarith only) hεL.le
            _ = ε / 3 := by dsimp only [εL]; field_simp [hC_jump.ne']
  have hterm3 : Cq * (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2) ≤
      (ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) := by
    have hcq : Cq / ‖μ‖ ≤ ε / 3 := by
      rw [div_le_div_iff₀ hμ_pos three_pos]
      have hmul := (div_le_iff₀ hε).mp hμ_cq
      nlinarith only [hmul, show 0 ≤ Cq by positivity]
    calc Cq * (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2)
        = (Cq / ‖μ‖) * (Real.exp (|μ.im| * x) / ‖μ‖) := by
          field_simp [hμ_pos.ne']
      _ ≤ (ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) :=
          mul_le_mul_of_nonneg_right hcq (by positivity)
  let whR : ℂ × ℂ := gaugeAsympApprox L.m L.V μ (Real.pi / 2) u₁p u₂p x
  have hwR_diff1 : ‖(wRight L μ x).1 - whR.1‖ ≤ (2 * ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) := by
    have heq : (wRight L μ x).1 - whR.1 =
        ((wRight L μ x).1 - (gaugeAsympApprox L.m L.V μ (Real.pi / 2) w₁p w₂p x).1) +
        ((gaugeAsympApprox L.m L.V μ (Real.pi / 2) w₁p w₂p x).1 - whR.1) := by ring
    rw [heq]
    have hbR1' : ‖(wRight L μ x).1 - (gaugeAsympApprox L.m L.V μ (Real.pi / 2) w₁p w₂p x).1‖ ≤
        εR * max ‖w₁p‖ ‖w₂p‖ * (Real.exp (|μ.im| * (x - Real.pi / 2)) / ‖μ‖) := hbR1
    calc ‖_‖ ≤ ‖(wRight L μ x).1 - (gaugeAsympApprox L.m L.V μ (Real.pi / 2) w₁p w₂p x).1‖ +
            ‖(gaugeAsympApprox L.m L.V μ (Real.pi / 2) w₁p w₂p x).1 - whR.1‖ := norm_add_le _ _
      _ ≤ εR * max ‖w₁p‖ ‖w₂p‖ * (Real.exp (|μ.im| * (x - Real.pi / 2)) / ‖μ‖) +
            (1 + |L.m| / ‖μ‖ + |L.m| ^ 2 * (Real.pi - Real.pi / 2) / (2 * ‖μ‖)) *
              max ‖w₁p - u₁p‖ ‖w₂p - u₂p‖ * Real.exp (|μ.im| * (x - Real.pi / 2)) :=
          add_le_add hbR1' hlin_diff.1
      _ ≤ (ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) + (ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) :=
          add_le_add hterm1 hterm2
      _ = _ := by ring
  have hwR_diff2 : ‖(wRight L μ x).2 - whR.2‖ ≤ (2 * ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) := by
    have heq : (wRight L μ x).2 - whR.2 =
        ((wRight L μ x).2 - (gaugeAsympApprox L.m L.V μ (Real.pi / 2) w₁p w₂p x).2) +
        ((gaugeAsympApprox L.m L.V μ (Real.pi / 2) w₁p w₂p x).2 - whR.2) := by ring
    rw [heq]
    have hbR2' : ‖(wRight L μ x).2 - (gaugeAsympApprox L.m L.V μ (Real.pi / 2) w₁p w₂p x).2‖ ≤
        εR * max ‖w₁p‖ ‖w₂p‖ * (Real.exp (|μ.im| * (x - Real.pi / 2)) / ‖μ‖) := hbR2
    calc ‖_‖ ≤ ‖(wRight L μ x).2 - (gaugeAsympApprox L.m L.V μ (Real.pi / 2) w₁p w₂p x).2‖ +
            ‖(gaugeAsympApprox L.m L.V μ (Real.pi / 2) w₁p w₂p x).2 - whR.2‖ := norm_add_le _ _
      _ ≤ εR * max ‖w₁p‖ ‖w₂p‖ * (Real.exp (|μ.im| * (x - Real.pi / 2)) / ‖μ‖) +
            (1 + |L.m| / ‖μ‖ + |L.m| ^ 2 * (Real.pi - Real.pi / 2) / (2 * ‖μ‖)) *
              max ‖w₁p - u₁p‖ ‖w₂p - u₂p‖ * Real.exp (|μ.im| * (x - Real.pi / 2)) :=
          add_le_add hbR2' hlin_diff.2
      _ ≤ (ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) + (ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) :=
          add_le_add hterm1 hterm2
      _ = _ := by ring
  have hr1_n : ‖Complex.exp (I * (rho L.V x : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
  have hr2_n : ‖Complex.exp (-I * (rho L.V x : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
  refine ⟨?_, ?_⟩
  · have hsplit : psi₁Right L μ x - psi₁RightAsymp L μ x =
        (Complex.exp (I * (rho L.V x : ℂ)) * ((wRight L μ x).1 - whR.1) +
          Complex.exp (-I * (rho L.V x : ℂ)) * ((wRight L μ x).2 - whR.2)) / 2 +
        ((Complex.exp (I * (rho L.V x : ℂ)) * whR.1 +
          Complex.exp (-I * (rho L.V x : ℂ)) * whR.2) / 2 - psi₁RightAsymp L μ x) := by
      dsimp only [psi₁Right]; ring
    rw [hsplit]
    have h1 : ‖(Complex.exp (I * (rho L.V x : ℂ)) * ((wRight L μ x).1 - whR.1) +
        Complex.exp (-I * (rho L.V x : ℂ)) * ((wRight L μ x).2 - whR.2)) / 2‖ ≤
        (2 * ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) := by
      rw [norm_div, Complex.norm_ofNat]
      calc _ ≤ (‖Complex.exp (I * (rho L.V x : ℂ)) * ((wRight L μ x).1 - whR.1)‖ +
              ‖Complex.exp (-I * (rho L.V x : ℂ)) * ((wRight L μ x).2 - whR.2)‖) / 2 :=
            div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
        _ = (‖(wRight L μ x).1 - whR.1‖ + ‖(wRight L μ x).2 - whR.2‖) / 2 := by
            rw [norm_mul, norm_mul, hr1_n, hr2_n, one_mul, one_mul]
        _ ≤ ((2 * ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) +
              (2 * ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖)) / 2 :=
            div_le_div_of_nonneg_right (add_le_add hwR_diff1 hwR_diff2) zero_le_two
        _ = (2 * ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) := by ring
    calc ‖_‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (2 * ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) +
            Cq * (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2) := add_le_add h1 hbt_b1
      _ ≤ (2 * ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) +
            (ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) := add_le_add_right hterm3 _
      _ = _ := by ring
  · have hsplit : psi₂Right L μ x - psi₂RightAsymp L μ x =
        I * (Complex.exp (I * (rho L.V x : ℂ)) * ((wRight L μ x).1 - whR.1) -
          Complex.exp (-I * (rho L.V x : ℂ)) * ((wRight L μ x).2 - whR.2)) / 2 +
        (I * (Complex.exp (I * (rho L.V x : ℂ)) * whR.1 -
          Complex.exp (-I * (rho L.V x : ℂ)) * whR.2) / 2 - psi₂RightAsymp L μ x) := by
      dsimp only [psi₂Right]; ring
    rw [hsplit]
    have h1 : ‖I * (Complex.exp (I * (rho L.V x : ℂ)) * ((wRight L μ x).1 - whR.1) -
        Complex.exp (-I * (rho L.V x : ℂ)) * ((wRight L μ x).2 - whR.2)) / 2‖ ≤
        (2 * ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) := by
      rw [norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_I, one_mul]
      calc _ ≤ (‖Complex.exp (I * (rho L.V x : ℂ)) * ((wRight L μ x).1 - whR.1)‖ +
              ‖Complex.exp (-I * (rho L.V x : ℂ)) * ((wRight L μ x).2 - whR.2)‖) / 2 :=
            div_le_div_of_nonneg_right (norm_sub_le _ _) zero_le_two
        _ = (‖(wRight L μ x).1 - whR.1‖ + ‖(wRight L μ x).2 - whR.2‖) / 2 := by
            rw [norm_mul, norm_mul, hr1_n, hr2_n, one_mul, one_mul]
        _ ≤ ((2 * ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) +
              (2 * ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖)) / 2 :=
            div_le_div_of_nonneg_right (add_le_add hwR_diff1 hwR_diff2) zero_le_two
        _ = (2 * ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) := by ring
    calc ‖_‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (2 * ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) +
            Cq * (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2) := add_le_add h1 hbt_b2
      _ ≤ (2 * ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) +
            (ε / 3) * (Real.exp (|μ.im| * x) / ‖μ‖) := add_le_add_right hterm3 _
      _ = _ := by ring

/-- Theorem 1 (combined): for $|\mu| \to \infty$, uniformly for $x \in [0, \pi]$, $\psi_1(x, \mu)$
and $\psi_2(x, \mu)$ agree with `psi₁LeftAsymp`/`psi₂LeftAsymp` on $[0, \pi / 2)$ and
`psi₁RightAsymp`/`psi₂RightAsymp` on $[\pi / 2, \pi]$ up to $o(e^{|\mathrm{Im}\mu| x} / \mu)$. -/
theorem theorem1 (L : DiscontinuousDiracProblem) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ (μ : ℂ), R ≤ ‖μ‖ → ∀ x ∈ Icc (0 : ℝ) Real.pi,
      (x < Real.pi / 2 →
        ‖psi₁ L μ x - psi₁LeftAsymp L μ x‖ ≤ ε * (Real.exp (|μ.im| * x) / ‖μ‖) ∧
        ‖psi₂ L μ x - psi₂LeftAsymp L μ x‖ ≤ ε * (Real.exp (|μ.im| * x) / ‖μ‖)) ∧
      (Real.pi / 2 ≤ x →
        ‖psi₁ L μ x - psi₁RightAsymp L μ x‖ ≤ ε * (Real.exp (|μ.im| * x) / ‖μ‖) ∧
        ‖psi₂ L μ x - psi₂RightAsymp L μ x‖ ≤ ε * (Real.exp (|μ.im| * x) / ‖μ‖)) := by
  intro ε hε
  obtain ⟨RL, hRL_pos, hL⟩ := theorem1_left L ε hε
  obtain ⟨RR, hRR_pos, hR⟩ := theorem1_right L ε hε
  refine ⟨max RL RR, lt_of_lt_of_le hRL_pos (le_max_left _ _), fun μ hμ x hx ↦ ⟨?_, ?_⟩⟩
  · intro hlt
    rw [psi₁_of_lt_half_pi L μ hlt, psi₂_of_lt_half_pi L μ hlt]
    exact hL μ ((le_max_left _ _).trans hμ) x ⟨hx.1, hlt.le⟩
  · intro hge
    rw [psi₁_of_half_pi_le L μ hge, psi₂_of_half_pi_le L μ hge]
    exact hR μ ((le_max_right _ _).trans hμ) x ⟨hge, hx.2⟩

end Papers.arxiv_2503_01403
