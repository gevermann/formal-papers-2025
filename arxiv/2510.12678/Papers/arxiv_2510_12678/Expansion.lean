module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Spohn, "The Popkov-Schütz two-lane
   lattice gas: Universality for general jump rates", arXiv:2510.12678 (v2),
   https://arxiv.org/abs/2510.12678. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2510_12678.Model

/-!
# Second-Order Expansion of the Steady-State Current around Half-Filling

Formalizes Section 3 of Herbert Spohn, *The Popkov-Schütz two-lane lattice gas: Universality for
general jump rates* (`arXiv:2510.12678v2`): the quadratic Taylor expansions of the rung pair
occupancy `\Omega` and of the steady-state lane currents around half-filling
`(u, v) = (1/2 + \epsilon, 1/2 + \kappa)`, rigorous `O((|\epsilon| + |\kappa|)^3)` remainder
estimates, and the stationarity cancellation reducing the quadratic current to the cyclic-TASEP
normal form parameterized solely by the time scale `a` and correlation parameter `q`.

## Main declarations

- `Papers.arxiv_2510_12678.omegaQuad`, `Papers.arxiv_2510_12678.term1Quad`,
  `Papers.arxiv_2510_12678.term2Quad`: Quadratic Taylor polynomials around half-filling.
- `Papers.arxiv_2510_12678.currentEtaQuadUnreduced`,
  `Papers.arxiv_2510_12678.currentEtaQuad`, `Papers.arxiv_2510_12678.currentZetaQuad`:
  Unreduced and stationarity-reduced second-order steady-state currents.
- `Papers.arxiv_2510_12678.omega_taylor2`, `Papers.arxiv_2510_12678.term1_taylor2`,
  `Papers.arxiv_2510_12678.term2_taylor2`,
  `Papers.arxiv_2510_12678.currentEta_taylor2_unreduced`: Rigorous
  `O((|\epsilon| + |\kappa|)^3)` second-order Taylor remainder bounds in `nhds (0 : ℝ × ℝ)`.
- `Papers.arxiv_2510_12678.stationary_coupling_relation`,
  `Papers.arxiv_2510_12678.currentEtaQuadUnreduced_eq_currentEtaQuad`,
  `Papers.arxiv_2510_12678.currentEta_taylor2_stationary`,
  `Papers.arxiv_2510_12678.currentEtaQuadUnreduced_tasepCyclic`: Stationarity reduction and
  cyclic TASEP specialization.

## Source correspondence

- Equation `(13)`: `omegaQuad`, `omega_taylor2`.
- Equation `(14)`: `term1Quad`, `term1_taylor2`.
- Equation `(15)`: `term2Quad`, `term2_taylor2`.
- Equation `(16)`: `currentEtaQuadUnreduced`, `currentEta_taylor2_unreduced`.
- Equations `(17)`–`(19)`: `stationary_cross_bias_relation`, `stationary_coupling_relation`.
- Equation `(20)`: `currentEtaQuad`, `currentZetaQuad`, `currentEtaQuadUnreduced_eq_currentEtaQuad`,
  `currentEta_taylor2_stationary`, `currentEtaQuadUnreduced_tasepCyclic`.

Expanding `(u - \Omega)(v - \Omega)` around half-filling `(u, v) = (1/2 + \epsilon, 1/2 + \kappa)`
yields the `\epsilon\kappa` cross-term coefficient
`1 + q^{-1} - \tfrac{1}{2}\sqrt{1+q} - q^{-1}\sqrt{1+q}` used in equation `(16)`, formalized in
`term1Quad` and verified to `O((|\epsilon| + |\kappa|)^3)` by `term1_taylor2`.
-/

namespace Papers.arxiv_2510_12678

public section

/-! ### Quadratic Taylor polynomials around half-filling -/

/-- Second-order Taylor polynomial of `\Omega(q, \frac{1}{2} + \epsilon, \frac{1}{2} + \kappa)`
around `(\epsilon, \kappa) = (0, 0)` for `q > -1`. -/
@[nolint defsWithUnderscore]
noncomputable def omegaQuad (q ε κ : ℝ) : ℝ :=
  1 / (2 * (Real.sqrt (1 + q) + 1)) + (ε + κ) / 2 +
    (q * (ε + κ) ^ 2 + 4 * ε * κ) / (4 * Real.sqrt (1 + q))

lemma omegaQuad_def (q ε κ : ℝ) :
    omegaQuad q ε κ =
      1 / (2 * (Real.sqrt (1 + q) + 1)) + (ε + κ) / 2 +
        (q * (ε + κ) ^ 2 + 4 * ε * κ) / (4 * Real.sqrt (1 + q)) := by
  unfold omegaQuad; rfl

lemma omegaQuad_zero_zero {q : ℝ} (hq : -1 < q) :
    omegaQuad q 0 0 = omega q (1 / 2) (1 / 2) := by
  rw [omegaQuad_def, omega_half_half hq]
  ring

lemma omegaQuad_symm (q ε κ : ℝ) : omegaQuad q ε κ = omegaQuad q κ ε := by
  simp only [omegaQuad_def]
  ring

/-- Equivalent difference-quotient form of `omegaQuad` for `q > -1` with `q \ne 0`. -/
lemma omegaQuad_eq_sub_form {q : ℝ} (hq : -1 < q) (hq0 : q ≠ 0) (ε κ : ℝ) :
    omegaQuad q ε κ =
      (Real.sqrt (1 + q) - 1) / (2 * q) + (ε + κ) / 2 +
        (q * (ε + κ) ^ 2 + 4 * ε * κ) / (4 * Real.sqrt (1 + q)) := by
  rw [omegaQuad_def]
  have h1q : 0 < 1 + q := by linarith
  have hs_sq : Real.sqrt (1 + q) ^ 2 = 1 + q := Real.sq_sqrt h1q.le
  have hs_pos : 0 < Real.sqrt (1 + q) := Real.sqrt_pos.mpr h1q
  have hden : Real.sqrt (1 + q) + 1 ≠ 0 := by linarith
  congr 2
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero hden) (mul_ne_zero two_ne_zero hq0)]
  linear_combination -2 * hs_sq

/-- Second-order Taylor approximation of `(u - \Omega)(v - \Omega)` at
`u = \frac{1}{2} + \epsilon`, `v = \frac{1}{2} + \kappa` (`q \ne 0`, with the corrected
`-\frac{1}{2}\sqrt{1+q}` sign in the `\epsilon\kappa` coefficient). -/
noncomputable def term1Quad (q ε κ : ℝ) : ℝ :=
  ((1 + q - Real.sqrt (1 + q)) ^ 2) / (4 * q ^ 2) -
    (1 / 4) * Real.sqrt (1 + q) * (ε ^ 2 + κ ^ 2) +
    ε * κ * (1 + q⁻¹ - (1 / 2) * Real.sqrt (1 + q) - q⁻¹ * Real.sqrt (1 + q))

lemma term1Quad_def (q ε κ : ℝ) :
    term1Quad q ε κ =
      ((1 + q - Real.sqrt (1 + q)) ^ 2) / (4 * q ^ 2) -
        (1 / 4) * Real.sqrt (1 + q) * (ε ^ 2 + κ ^ 2) +
        ε * κ * (1 + q⁻¹ - (1 / 2) * Real.sqrt (1 + q) - q⁻¹ * Real.sqrt (1 + q)) := by
  unfold term1Quad; rfl

private lemma sqrt_one_add_props {q : ℝ} (hq : -1 < q) (hq0 : q ≠ 0) :
    Real.sqrt (1 + q) ≠ 0 ∧ Real.sqrt (1 + q) + 1 ≠ 0 ∧
      q = Real.sqrt (1 + q) ^ 2 - 1 ∧ Real.sqrt (1 + q) ^ 2 - 1 ≠ 0 := by
  have h1q : 0 < 1 + q := by linarith
  have hs_pos : 0 < Real.sqrt (1 + q) := Real.sqrt_pos.mpr h1q
  have hs_sq : Real.sqrt (1 + q) ^ 2 = 1 + q := Real.sq_sqrt h1q.le
  have hq_sub : q = Real.sqrt (1 + q) ^ 2 - 1 := by linarith
  exact ⟨hs_pos.ne', by linarith, hq_sub, hq_sub ▸ hq0⟩

/-- Equivalent form of `term1Quad` free of negative powers of `q`, valid for all `q > -1` with
`q \ne 0`. -/
lemma term1Quad_eq_nonsingular {q : ℝ} (hq : -1 < q) (hq0 : q ≠ 0) (ε κ : ℝ) :
    term1Quad q ε κ =
      (1 + q) / (4 * (Real.sqrt (1 + q) + 1) ^ 2) -
        (1 / 4) * Real.sqrt (1 + q) * (ε ^ 2 + κ ^ 2) +
        ε * κ * (1 - (1 / 2) * Real.sqrt (1 + q) - 1 / (Real.sqrt (1 + q) + 1)) := by
  rw [term1Quad_def]
  obtain ⟨_, hden, hq_sub, hq_ne⟩ := sqrt_one_add_props hq hq0
  set s := Real.sqrt (1 + q)
  have hc0 :
      ((1 + q - s) ^ 2) / (4 * q ^ 2) =
        (1 + q) / (4 * (s + 1) ^ 2) := by
    rw [hq_sub]; field_simp [hq_ne, hden]; ring
  have hcross :
      1 + q⁻¹ - (1 / 2) * s - q⁻¹ * s =
        1 - (1 / 2) * s - 1 / (s + 1) := by
    rw [hq_sub]; field_simp [hq_ne, hden]; ring
  rw [hc0, hcross]

/-- Second-order Taylor approximation of `(1 - u - v + \Omega)\Omega` at
`u = \frac{1}{2} + \epsilon`, `v = \frac{1}{2} + \kappa` (`q \ne 0`). -/
noncomputable def term2Quad (q ε κ : ℝ) : ℝ :=
  ((Real.sqrt (1 + q) - 1) ^ 2) / (4 * q ^ 2) -
    (1 / (4 * Real.sqrt (1 + q))) * (ε ^ 2 + κ ^ 2) +
    ε * κ * (1 / q - 1 / (q * Real.sqrt (1 + q)) - 1 / (2 * Real.sqrt (1 + q)))

lemma term2Quad_def (q ε κ : ℝ) :
    term2Quad q ε κ =
      ((Real.sqrt (1 + q) - 1) ^ 2) / (4 * q ^ 2) -
        (1 / (4 * Real.sqrt (1 + q))) * (ε ^ 2 + κ ^ 2) +
        ε * κ * (1 / q - 1 / (q * Real.sqrt (1 + q)) - 1 / (2 * Real.sqrt (1 + q))) := by
  unfold term2Quad; rfl

/-- Equivalent form of `term2Quad` free of negative powers of `q`, valid for all `q > -1` with
`q \ne 0`. -/
lemma term2Quad_eq_nonsingular {q : ℝ} (hq : -1 < q) (hq0 : q ≠ 0) (ε κ : ℝ) :
    term2Quad q ε κ =
      1 / (4 * (Real.sqrt (1 + q) + 1) ^ 2) -
        (1 / (4 * Real.sqrt (1 + q))) * (ε ^ 2 + κ ^ 2) +
        ε * κ * (1 / (Real.sqrt (1 + q) * (Real.sqrt (1 + q) + 1)) -
          1 / (2 * Real.sqrt (1 + q))) := by
  rw [term2Quad_def]
  obtain ⟨hs_ne, hden, hq_sub, hq_ne⟩ := sqrt_one_add_props hq hq0
  set s := Real.sqrt (1 + q)
  have hc0 :
      ((s - 1) ^ 2) / (4 * q ^ 2) =
        1 / (4 * (s + 1) ^ 2) := by
    rw [hq_sub]; field_simp [hq_ne, hden]; ring
  have hcross :
      1 / q - 1 / (q * s) - 1 / (2 * s) =
        1 / (s * (s + 1)) - 1 / (2 * s) := by
    rw [hq_sub]; field_simp [hq_ne, hs_ne, hden]; ring
  rw [hc0, hcross]

/-- Unreduced second-order steady-state current `j_{\eta,2}(\epsilon, \kappa)` before imposing
stationarity (`q \ne 0`). -/
@[nolint defsWithUnderscore]
noncomputable def currentEtaQuadUnreduced (r : JumpRates) (q ε κ : ℝ) : ℝ :=
  - aRate r * ε ^ 2 +
    (dRate r - aRate r) * (-(1 / 4) * Real.sqrt (1 + q) * (ε ^ 2 + κ ^ 2) +
      ε * κ * (1 + q⁻¹ - (1 / 2) * Real.sqrt (1 + q) - q⁻¹ * Real.sqrt (1 + q))) +
    (cRate r - aRate r) * (-(1 / (4 * Real.sqrt (1 + q))) * (ε ^ 2 + κ ^ 2) +
      ε * κ * (1 / q - 1 / (q * Real.sqrt (1 + q)) - 1 / (2 * Real.sqrt (1 + q))))

lemma currentEtaQuadUnreduced_def (r : JumpRates) (q ε κ : ℝ) :
    currentEtaQuadUnreduced r q ε κ =
      - aRate r * ε ^ 2 +
        (dRate r - aRate r) * (-(1 / 4) * Real.sqrt (1 + q) * (ε ^ 2 + κ ^ 2) +
          ε * κ * (1 + q⁻¹ - (1 / 2) * Real.sqrt (1 + q) - q⁻¹ * Real.sqrt (1 + q))) +
        (cRate r - aRate r) * (-(1 / (4 * Real.sqrt (1 + q))) * (ε ^ 2 + κ ^ 2) +
          ε * κ * (1 / q - 1 / (q * Real.sqrt (1 + q)) - 1 / (2 * Real.sqrt (1 + q)))) := by
  unfold currentEtaQuadUnreduced; rfl

@[simp]
lemma currentEtaQuadUnreduced_zero_zero (r : JumpRates) (q : ℝ) :
    currentEtaQuadUnreduced r q 0 0 = 0 := by
  rw [currentEtaQuadUnreduced_def]
  ring

/-- Quadratic homogeneity of `currentEtaQuadUnreduced` in `(\epsilon, \kappa)`, reflecting the
vanishing of all first-order derivatives at half-filling. -/
lemma currentEtaQuadUnreduced_scale (r : JumpRates) (q t ε κ : ℝ) :
    currentEtaQuadUnreduced r q (t * ε) (t * κ) = t ^ 2 * currentEtaQuadUnreduced r q ε κ := by
  rw [currentEtaQuadUnreduced_def, currentEtaQuadUnreduced_def]
  ring

/-- Reduced stationary second-order current `j_{\eta,2}(\epsilon, \kappa)` on lane 1, depending
only on the overall time scale `a` and correlation parameter `q > -1`. -/
@[nolint defsWithUnderscore]
noncomputable def currentEtaQuad (a q ε κ : ℝ) : ℝ :=
  a * (- ε ^ 2 - (q / (4 * Real.sqrt (1 + q))) * (ε ^ 2 + κ ^ 2) +
    ((2 * Real.sqrt (1 + q) - 2 - q) / (2 * Real.sqrt (1 + q))) * ε * κ)

lemma currentEtaQuad_def (a q ε κ : ℝ) :
    currentEtaQuad a q ε κ =
      a * (- ε ^ 2 - (q / (4 * Real.sqrt (1 + q))) * (ε ^ 2 + κ ^ 2) +
        ((2 * Real.sqrt (1 + q) - 2 - q) / (2 * Real.sqrt (1 + q))) * ε * κ) := by
  unfold currentEtaQuad; rfl

@[simp]
lemma currentEtaQuad_zero_zero (a q : ℝ) : currentEtaQuad a q 0 0 = 0 := by
  rw [currentEtaQuad_def]
  ring

lemma currentEtaQuad_scale (a q t ε κ : ℝ) :
    currentEtaQuad a q (t * ε) (t * κ) = t ^ 2 * currentEtaQuad a q ε κ := by
  rw [currentEtaQuad_def, currentEtaQuad_def]
  ring

/-- Reduced stationary second-order current
`j_{\zeta,2}(\epsilon, \kappa) = -j_{\eta,2}(\kappa, \epsilon)` on lane 2. -/
@[nolint defsWithUnderscore]
noncomputable def currentZetaQuad (a q ε κ : ℝ) : ℝ :=
  - currentEtaQuad a q κ ε

lemma currentZetaQuad_def (a q ε κ : ℝ) :
    currentZetaQuad a q ε κ = - currentEtaQuad a q κ ε := by
  unfold currentZetaQuad; rfl

/-! ### Rigorous second-order Taylor remainder bounds -/

/-- Algebraic remainder bound `|\sqrt{s^2 + \delta} - (s + \delta / (2s))| \le \delta^2 / (3 s^3)`
for `s > 0` and `|\delta| \le s^2 / 2`. -/
private lemma sqrt_taylor1_bound {s δ : ℝ} (hs : 0 < s) (hδ : |δ| ≤ s ^ 2 / 2) :
    |Real.sqrt (s ^ 2 + δ) - (s + δ / (2 * s))| ≤ δ ^ 2 / (3 * s ^ 3) := by
  have hδ_lo : -(s ^ 2 / 2) ≤ δ := (abs_le.mp hδ).1
  have harg : 0 < s ^ 2 + δ := by nlinarith
  have hδ_div : -(s / 4) ≤ δ / (2 * s) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hlin : 3 * s / 4 ≤ s + δ / (2 * s) := by linarith
  set D := Real.sqrt (s ^ 2 + δ) + (s + δ / (2 * s))
  have hD_lo : 3 * s / 4 ≤ D := by
    dsimp [D]
    linarith [Real.sqrt_nonneg (s ^ 2 + δ)]
  have hD_pos : 0 < D := by linarith
  have hsq : Real.sqrt (s ^ 2 + δ) ^ 2 = s ^ 2 + δ := Real.sq_sqrt harg.le
  have hprod :
      (Real.sqrt (s ^ 2 + δ) - (s + δ / (2 * s))) * D = -(δ ^ 2 / (4 * s ^ 2)) := by
    dsimp [D]
    have hdiff :
        (Real.sqrt (s ^ 2 + δ) - (s + δ / (2 * s))) *
            (Real.sqrt (s ^ 2 + δ) + (s + δ / (2 * s))) =
          Real.sqrt (s ^ 2 + δ) ^ 2 - (s + δ / (2 * s)) ^ 2 := by ring
    rw [hdiff, hsq]
    field_simp [hs.ne']
    ring
  have hrem :
      Real.sqrt (s ^ 2 + δ) - (s + δ / (2 * s)) = -(δ ^ 2 / (4 * s ^ 2 * D)) := by
    apply mul_right_cancel₀ hD_pos.ne'
    rw [hprod]
    field_simp [hs.ne', hD_pos.ne']
  rw [hrem, abs_neg, abs_of_nonneg (by positivity)]
  have hden_le : 3 * s ^ 3 ≤ 4 * s ^ 2 * D := by
    have : 4 * s ^ 2 * (3 * s / 4) = 3 * s ^ 3 := by ring
    nlinarith [sq_nonneg s]
  exact div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) hden_le

/-- Discriminant perturbation `\delta = q^2(\epsilon + \kappa)^2 + 4 q \epsilon \kappa` around
half-filling. -/
private def discDelta (q ε κ : ℝ) : ℝ :=
  q ^ 2 * (ε + κ) ^ 2 + 4 * q * ε * κ

private lemma omegaDiscriminant_half_add_of_gt {q : ℝ} (hq : -1 < q) (ε κ : ℝ) :
    omegaDiscriminant q (1 / 2 + ε) (1 / 2 + κ) =
      Real.sqrt (1 + q) ^ 2 + discDelta q ε κ := by
  rw [omegaDiscriminant_def, discDelta, Real.sq_sqrt (by linarith)]
  ring

private lemma abs_discDelta_le (q ε κ : ℝ) :
    |discDelta q ε κ| ≤ (q ^ 2 + 4 * |q| + 1) * (|ε| + |κ|) ^ 2 := by
  dsimp [discDelta]
  have hsum : (ε + κ) ^ 2 ≤ (|ε| + |κ|) ^ 2 := by
    have h1 : |ε + κ| ≤ |ε| + |κ| := abs_add_le ε κ
    calc
      (ε + κ) ^ 2 = |ε + κ| ^ 2 := (sq_abs _).symm
      _ ≤ (|ε| + |κ|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hprod : |ε * κ| ≤ (|ε| + |κ|) ^ 2 := by
    rw [abs_mul]
    nlinarith [abs_nonneg ε, abs_nonneg κ]
  calc
    |q ^ 2 * (ε + κ) ^ 2 + 4 * q * ε * κ|
        ≤ |q ^ 2 * (ε + κ) ^ 2| + |4 * q * ε * κ| := abs_add_le _ _
    _ = q ^ 2 * (ε + κ) ^ 2 + 4 * |q| * |ε * κ| := by
        rw [abs_mul, abs_pow, sq_abs, abs_pow, sq_abs,
          show 4 * q * ε * κ = 4 * q * (ε * κ) by ring, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ ≤ q ^ 2 * (|ε| + |κ|) ^ 2 + 4 * |q| * (|ε| + |κ|) ^ 2 := by gcongr
    _ ≤ (q ^ 2 + 4 * |q| + 1) * (|ε| + |κ|) ^ 2 := by
        nlinarith [sq_nonneg (|ε| + |κ|)]

private lemma eventually_l1_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : ℝ × ℝ in nhds 0, |p.1| + |p.2| < δ := by
  have hball : Metric.ball (0 : ℝ × ℝ) (δ / 2) ∈ nhds (0 : ℝ × ℝ) :=
    Metric.ball_mem_nhds 0 (by positivity)
  filter_upwards [hball] with p hp
  rw [Metric.mem_ball, dist_zero_right] at hp
  have h1 : |p.1| < δ / 2 := (norm_fst_le p).trans_lt hp
  have h2 : |p.2| < δ / 2 := (norm_snd_le p).trans_lt hp
  linarith

private lemma omega_sub_omegaQuad_bound {q : ℝ} (hq : -1 < q) :
    ∃ C > 0, ∀ᶠ p : ℝ × ℝ in nhds 0,
      |omega q (1 / 2 + p.1) (1 / 2 + p.2) - omegaQuad q p.1 p.2| ≤
        C * (|p.1| + |p.2|) ^ 3 := by
  by_cases hq0 : q = 0
  · subst hq0
    refine ⟨1, zero_lt_one, Filter.Eventually.of_forall fun p => ?_⟩
    have hzero : omega 0 (1 / 2 + p.1) (1 / 2 + p.2) - omegaQuad 0 p.1 p.2 = 0 := by
      rw [omega_zero, omegaQuad_def]
      norm_num
      ring
    rw [hzero, abs_zero]
    positivity
  · have h1q : 0 < 1 + q := by linarith
    set s := Real.sqrt (1 + q)
    have hs : 0 < s := Real.sqrt_pos.mpr h1q
    have hs_sq : s ^ 2 = 1 + q := Real.sq_sqrt h1q.le
    set K := q ^ 2 + 4 * |q| + 1
    have hK : 0 < K := by positivity
    set r := min 1 (Real.sqrt ((1 + q) / (2 * K)))
    have hr : 0 < r := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
    set C := K ^ 2 / (6 * |q| * s ^ 3) + 1
    refine ⟨C, by positivity, ?_⟩
    filter_upwards [eventually_l1_lt hr] with p hp
    set m := |p.1| + |p.2|
    have hm_nonneg : 0 ≤ m := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hm1 : m ≤ 1 := (hp.trans_le (min_le_left _ _)).le
    have hmr : m ≤ Real.sqrt ((1 + q) / (2 * K)) := (hp.trans_le (min_le_right _ _)).le
    have hm_sq : m ^ 2 ≤ (1 + q) / (2 * K) := by
      calc
        m ^ 2 ≤ Real.sqrt ((1 + q) / (2 * K)) ^ 2 := pow_le_pow_left₀ hm_nonneg hmr 2
        _ = (1 + q) / (2 * K) := Real.sq_sqrt (by positivity)
    have hδ_le : |discDelta q p.1 p.2| ≤ s ^ 2 / 2 := by
      calc
        |discDelta q p.1 p.2| ≤ K * m ^ 2 := abs_discDelta_le q p.1 p.2
        _ ≤ K * ((1 + q) / (2 * K)) := by gcongr
        _ = s ^ 2 / 2 := by rw [hs_sq]; field_simp [hK.ne']
    have hsqrt_rem := sqrt_taylor1_bound hs hδ_le
    have hident :
        omega q (1 / 2 + p.1) (1 / 2 + p.2) - omegaQuad q p.1 p.2 =
          (Real.sqrt (s ^ 2 + discDelta q p.1 p.2) - (s + discDelta q p.1 p.2 / (2 * s))) /
            (2 * q) := by
      rw [omega_eq_of_ne_zero hq0, omegaQuad_eq_sub_form hq hq0,
        omegaDiscriminant_half_add_of_gt hq]
      dsimp [s, discDelta]
      field_simp [hq0, hs.ne']
      ring
    rw [hident, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hδ_sq : discDelta q p.1 p.2 ^ 2 ≤ K ^ 2 * m ^ 4 := by
      calc
        discDelta q p.1 p.2 ^ 2 = |discDelta q p.1 p.2| ^ 2 := (sq_abs _).symm
        _ ≤ (K * m ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_discDelta_le q p.1 p.2) 2
        _ = K ^ 2 * m ^ 4 := by ring
    have hm4 : m ^ 4 ≤ m ^ 3 := by
      calc
        m ^ 4 = m ^ 3 * m := by ring
        _ ≤ m ^ 3 * 1 := by gcongr
        _ = m ^ 3 := mul_one _
    calc
      |Real.sqrt (s ^ 2 + discDelta q p.1 p.2) - (s + discDelta q p.1 p.2 / (2 * s))| /
          (2 * |q|)
          ≤ (discDelta q p.1 p.2 ^ 2 / (3 * s ^ 3)) / (2 * |q|) := by gcongr
      _ = discDelta q p.1 p.2 ^ 2 / (6 * |q| * s ^ 3) := by ring
      _ ≤ (K ^ 2 * m ^ 4) / (6 * |q| * s ^ 3) := by gcongr
      _ ≤ (K ^ 2 * m ^ 3) / (6 * |q| * s ^ 3) := by gcongr
      _ = (K ^ 2 / (6 * |q| * s ^ 3)) * m ^ 3 := by ring
      _ ≤ C * m ^ 3 := by
          dsimp [C]
          nlinarith [pow_nonneg hm_nonneg 3]

/-- Second-order Taylor expansion of `\Omega(q, \frac{1}{2} + \epsilon, \frac{1}{2} + \kappa)`
around `(0, 0)` with `O((|\epsilon| + |\kappa|)^3)` remainder for all `q > -1`. -/
theorem omega_taylor2 {q : ℝ} (hq : -1 < q) :
    (fun p : ℝ × ℝ => omega q (1 / 2 + p.1) (1 / 2 + p.2) - omegaQuad q p.1 p.2)
      =O[nhds (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => (|p.1| + |p.2|) ^ 3) := by
  obtain ⟨C, hC, hbound⟩ := omega_sub_omegaQuad_bound hq
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hbound] with p hp
  have hm : 0 ≤ (|p.1| + |p.2|) ^ 3 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hm]
  exact hp

/-- Quadratic part of `\Omega` in `(\epsilon, \kappa)`. -/
private noncomputable def omegaQuad2 (q ε κ : ℝ) : ℝ :=
  (q * (ε + κ) ^ 2 + 4 * ε * κ) / (4 * Real.sqrt (1 + q))

private lemma abs_omegaQuad2_le {q : ℝ} (hq : -1 < q) (ε κ : ℝ) :
    |omegaQuad2 q ε κ| ≤ ((|q| + 4) / (4 * Real.sqrt (1 + q))) * (|ε| + |κ|) ^ 2 := by
  have hs : 0 < Real.sqrt (1 + q) := Real.sqrt_pos.mpr (by linarith)
  dsimp [omegaQuad2]
  rw [abs_div, abs_of_pos (by positivity : 0 < 4 * Real.sqrt (1 + q))]
  have hsum : (ε + κ) ^ 2 ≤ (|ε| + |κ|) ^ 2 := by
    calc
      (ε + κ) ^ 2 = |ε + κ| ^ 2 := (sq_abs _).symm
      _ ≤ (|ε| + |κ|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le ε κ) 2
  have hprod : |ε * κ| ≤ (|ε| + |κ|) ^ 2 := by
    rw [abs_mul]
    nlinarith [abs_nonneg ε, abs_nonneg κ]
  have hnum : |q * (ε + κ) ^ 2 + 4 * ε * κ| ≤ (|q| + 4) * (|ε| + |κ|) ^ 2 := by
    calc
      |q * (ε + κ) ^ 2 + 4 * ε * κ| ≤ |q * (ε + κ) ^ 2| + |4 * ε * κ| := abs_add_le _ _
      _ = |q| * (ε + κ) ^ 2 + 4 * |ε * κ| := by
          rw [abs_mul, abs_pow, sq_abs, show 4 * ε * κ = 4 * (ε * κ) by ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ |q| * (|ε| + |κ|) ^ 2 + 4 * (|ε| + |κ|) ^ 2 := by gcongr
      _ = (|q| + 4) * (|ε| + |κ|) ^ 2 := by ring
  calc
    |q * (ε + κ) ^ 2 + 4 * ε * κ| / (4 * Real.sqrt (1 + q))
        ≤ ((|q| + 4) * (|ε| + |κ|) ^ 2) / (4 * Real.sqrt (1 + q)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
    _ = ((|q| + 4) / (4 * Real.sqrt (1 + q))) * (|ε| + |κ|) ^ 2 := by ring

private lemma term1_quad_exact {q : ℝ} (hq : -1 < q) (hq0 : q ≠ 0) (ε κ : ℝ) :
    (1 / 2 + ε - omegaQuad q ε κ) * (1 / 2 + κ - omegaQuad q ε κ) =
      term1Quad q ε κ + omegaQuad2 q ε κ ^ 2 := by
  rw [term1Quad_eq_nonsingular hq hq0, omegaQuad_def, omegaQuad2]
  obtain ⟨hs_ne, hden, hq_sub, _⟩ := sqrt_one_add_props hq hq0
  set s := Real.sqrt (1 + q)
  rw [hq_sub]
  field_simp [hs_ne, hden]
  ring

private lemma term2_quad_exact {q : ℝ} (hq : -1 < q) (hq0 : q ≠ 0) (ε κ : ℝ) :
    (1 - (1 / 2 + ε) - (1 / 2 + κ) + omegaQuad q ε κ) * omegaQuad q ε κ =
      term2Quad q ε κ + omegaQuad2 q ε κ ^ 2 := by
  rw [term2Quad_eq_nonsingular hq hq0, omegaQuad_def, omegaQuad2]
  obtain ⟨hs_ne, hden, hq_sub, _⟩ := sqrt_one_add_props hq hq0
  set s := Real.sqrt (1 + q)
  rw [hq_sub]
  field_simp [hs_ne, hden]
  ring

private lemma abs_omegaQuad_le_on_unit {q ε κ : ℝ} (hq : -1 < q) (hm1 : |ε| + |κ| ≤ 1) :
    |omegaQuad q ε κ| ≤
      1 / (2 * (Real.sqrt (1 + q) + 1)) + 1 / 2 +
        (|q| + 4) / (4 * Real.sqrt (1 + q)) := by
  have hs : 0 < Real.sqrt (1 + q) := Real.sqrt_pos.mpr (by linarith)
  set CQ := (|q| + 4) / (4 * Real.sqrt (1 + q))
  have hCQ : 0 ≤ CQ := by positivity
  have h1 : |ε + κ| / 2 ≤ 1 / 2 := by
    have : |ε + κ| ≤ |ε| + |κ| := abs_add_le ε κ
    linarith
  have h2 : |omegaQuad2 q ε κ| ≤ CQ := by
    have hm_nonneg : 0 ≤ |ε| + |κ| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hm_sq : (|ε| + |κ|) ^ 2 ≤ 1 := by nlinarith
    calc
      |omegaQuad2 q ε κ| ≤ CQ * (|ε| + |κ|) ^ 2 := abs_omegaQuad2_le hq ε κ
      _ ≤ CQ * 1 := by gcongr
      _ = CQ := mul_one _
  have hdef :
      omegaQuad q ε κ =
        1 / (2 * (Real.sqrt (1 + q) + 1)) + (ε + κ) / 2 + omegaQuad2 q ε κ := by
    dsimp [omegaQuad2]; rw [omegaQuad_def]
  rw [hdef]
  calc
    |1 / (2 * (Real.sqrt (1 + q) + 1)) + (ε + κ) / 2 + omegaQuad2 q ε κ|
        ≤ |1 / (2 * (Real.sqrt (1 + q) + 1)) + (ε + κ) / 2| + |omegaQuad2 q ε κ| :=
          abs_add_le _ _
    _ ≤ |1 / (2 * (Real.sqrt (1 + q) + 1))| + |(ε + κ) / 2| + |omegaQuad2 q ε κ| := by
          gcongr; exact abs_add_le _ _
    _ = 1 / (2 * (Real.sqrt (1 + q) + 1)) + |ε + κ| / 2 + |omegaQuad2 q ε κ| := by
          rw [abs_of_pos (by positivity), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 1 / (2 * (Real.sqrt (1 + q) + 1)) + 1 / 2 + CQ := by linarith

private lemma cubic_rem_bound {m CQ C₀ M Q2 E S : ℝ}
    (hm_nonneg : 0 ≤ m) (hm1 : m ≤ 1) (hC₀ : 0 ≤ C₀)
    (hQ2 : |Q2| ≤ CQ * m ^ 2) (hE : |E| ≤ C₀ * m ^ 3) (hS : |S| ≤ 2 * M) :
    |Q2 ^ 2 + E * S + E ^ 2| ≤ (2 * M * C₀ + C₀ ^ 2 + CQ ^ 2 + 1) * m ^ 3 := by
  have hm3_le_one : m ^ 3 ≤ 1 := by nlinarith
  have hm4 : m ^ 4 ≤ m ^ 3 := by
    calc
      m ^ 4 = m ^ 3 * m := by ring
      _ ≤ m ^ 3 * 1 := by gcongr
      _ = m ^ 3 := mul_one _
  have hm6 : m ^ 6 ≤ m ^ 3 := by
    calc
      m ^ 6 = m ^ 3 * m ^ 3 := by ring
      _ ≤ m ^ 3 * 1 := by gcongr
      _ = m ^ 3 := mul_one _
  have hq2_sq : |Q2 ^ 2| ≤ CQ ^ 2 * m ^ 3 := by
    calc
      |Q2 ^ 2| = |Q2| ^ 2 := abs_pow _ 2
      _ ≤ (CQ * m ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hQ2 2
      _ = CQ ^ 2 * m ^ 4 := by ring
      _ ≤ CQ ^ 2 * m ^ 3 := by gcongr
  have hES : |E * S| ≤ 2 * M * C₀ * m ^ 3 := by
    rw [abs_mul]
    calc
      |E| * |S| ≤ (C₀ * m ^ 3) * (2 * M) :=
        mul_le_mul hE hS (abs_nonneg _) (by positivity)
      _ = 2 * M * C₀ * m ^ 3 := by ring
  have hE2 : |E ^ 2| ≤ C₀ ^ 2 * m ^ 3 := by
    calc
      |E ^ 2| = |E| ^ 2 := abs_pow _ 2
      _ ≤ (C₀ * m ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hE 2
      _ = C₀ ^ 2 * m ^ 6 := by ring
      _ ≤ C₀ ^ 2 * m ^ 3 := by gcongr
  calc
    |Q2 ^ 2 + E * S + E ^ 2|
        ≤ |Q2 ^ 2 + E * S| + |E ^ 2| := abs_add_le _ _
    _ ≤ |Q2 ^ 2| + |E * S| + |E ^ 2| := by gcongr; exact abs_add_le _ _
    _ ≤ CQ ^ 2 * m ^ 3 + 2 * M * C₀ * m ^ 3 + C₀ ^ 2 * m ^ 3 := by linarith
    _ ≤ (2 * M * C₀ + C₀ ^ 2 + CQ ^ 2 + 1) * m ^ 3 := by nlinarith [pow_nonneg hm_nonneg 3]

/-- Second-order Taylor expansion of `(u - \Omega)(v - \Omega)` at
`u = \frac{1}{2} + \epsilon`, `v = \frac{1}{2} + \kappa` with `O((|\epsilon| + |\kappa|)^3)`
remainder for `q > -1`, `q \ne 0`. -/
theorem term1_taylor2 {q : ℝ} (hq : -1 < q) (hq0 : q ≠ 0) :
    (fun p : ℝ × ℝ =>
      (1 / 2 + p.1 - omega q (1 / 2 + p.1) (1 / 2 + p.2)) *
        (1 / 2 + p.2 - omega q (1 / 2 + p.1) (1 / 2 + p.2)) - term1Quad q p.1 p.2)
      =O[nhds (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => (|p.1| + |p.2|) ^ 3) := by
  obtain ⟨C₀, hC₀, hOm⟩ := omega_sub_omegaQuad_bound hq
  set CQ := (|q| + 4) / (4 * Real.sqrt (1 + q))
  set M := 3 + 1 / (2 * (Real.sqrt (1 + q) + 1)) + CQ
  refine Asymptotics.IsBigO.of_bound (2 * M * C₀ + C₀ ^ 2 + CQ ^ 2 + 1) ?_
  filter_upwards [hOm, eventually_l1_lt zero_lt_one] with p hpOm hp1
  set m := |p.1| + |p.2|
  have hm_nonneg : 0 ≤ m := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hΩQ_bound := abs_omegaQuad_le_on_unit hq hp1.le
  set Ω := omega q (1 / 2 + p.1) (1 / 2 + p.2)
  set ΩQ := omegaQuad q p.1 p.2
  set E := Ω - ΩQ
  set A := 1 / 2 + p.1 - ΩQ
  set B := 1 / 2 + p.2 - ΩQ
  have hS : |-(A + B)| ≤ 2 * M := by
    rw [abs_neg]
    have huΩ : |A| ≤ M := by
      have hp1_le : |p.1| ≤ 1 := by linarith [abs_nonneg p.2, hp1.le]
      calc
        |1 / 2 + p.1 - ΩQ| ≤ |1 / 2 + p.1| + |ΩQ| := abs_sub _ _
        _ ≤ |1 / 2| + |p.1| + |ΩQ| := by gcongr; exact abs_add_le _ _
        _ ≤ 1 / 2 + 1 + (1 / (2 * (Real.sqrt (1 + q) + 1)) + 1 / 2 + CQ) := by
              rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
        _ ≤ M := by dsimp [M]; linarith
    have hvΩ : |B| ≤ M := by
      have hp2_le : |p.2| ≤ 1 := by linarith [abs_nonneg p.1, hp1.le]
      calc
        |1 / 2 + p.2 - ΩQ| ≤ |1 / 2 + p.2| + |ΩQ| := abs_sub _ _
        _ ≤ |1 / 2| + |p.2| + |ΩQ| := by gcongr; exact abs_add_le _ _
        _ ≤ 1 / 2 + 1 + (1 / (2 * (Real.sqrt (1 + q) + 1)) + 1 / 2 + CQ) := by
              rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
        _ ≤ M := by dsimp [M]; linarith
    calc
      |A + B| ≤ |A| + |B| := abs_add_le A B
      _ ≤ M + M := add_le_add huΩ hvΩ
      _ = 2 * M := by ring
  have hsplit :
      (1 / 2 + p.1 - Ω) * (1 / 2 + p.2 - Ω) - term1Quad q p.1 p.2 =
        omegaQuad2 q p.1 p.2 ^ 2 + E * (-(A + B)) + E ^ 2 := by
    have hAB : (1 / 2 + p.1 - Ω) * (1 / 2 + p.2 - Ω) = A * B - E * (A + B) + E ^ 2 := by
      dsimp [A, B, E]; ring
    rw [hAB, term1_quad_exact hq hq0]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ m ^ 3), hsplit]
  exact cubic_rem_bound hm_nonneg hp1.le hC₀.le (abs_omegaQuad2_le hq p.1 p.2) hpOm hS

/-- Second-order Taylor expansion of `(1 - u - v + \Omega)\Omega` at
`u = \frac{1}{2} + \epsilon`, `v = \frac{1}{2} + \kappa` with `O((|\epsilon| + |\kappa|)^3)`
remainder for `q > -1`, `q \ne 0`. -/
theorem term2_taylor2 {q : ℝ} (hq : -1 < q) (hq0 : q ≠ 0) :
    (fun p : ℝ × ℝ =>
      (1 - (1 / 2 + p.1) - (1 / 2 + p.2) + omega q (1 / 2 + p.1) (1 / 2 + p.2)) *
        omega q (1 / 2 + p.1) (1 / 2 + p.2) - term2Quad q p.1 p.2)
      =O[nhds (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => (|p.1| + |p.2|) ^ 3) := by
  obtain ⟨C₀, hC₀, hOm⟩ := omega_sub_omegaQuad_bound hq
  have hs : 0 < Real.sqrt (1 + q) := Real.sqrt_pos.mpr (by linarith)
  set CQ := (|q| + 4) / (4 * Real.sqrt (1 + q))
  have hCQ : 0 ≤ CQ := by positivity
  set M := 3 + 1 / (2 * (Real.sqrt (1 + q) + 1)) + CQ
  refine Asymptotics.IsBigO.of_bound (2 * M * C₀ + C₀ ^ 2 + CQ ^ 2 + 1) ?_
  filter_upwards [hOm, eventually_l1_lt zero_lt_one] with p hpOm hp1
  set m := |p.1| + |p.2|
  have hm_nonneg : 0 ≤ m := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hΩQ_bound := abs_omegaQuad_le_on_unit hq hp1.le
  set Ω := omega q (1 / 2 + p.1) (1 / 2 + p.2)
  set ΩQ := omegaQuad q p.1 p.2
  set E := Ω - ΩQ
  set A := 1 - (1 / 2 + p.1) - (1 / 2 + p.2) + ΩQ
  have hS : |A + ΩQ| ≤ 2 * M := by
    have hA_le : |A| ≤ M := by
      have hA_eq : A = ΩQ - (p.1 + p.2) := by dsimp [A]; ring
      rw [hA_eq]
      calc
        |ΩQ - (p.1 + p.2)| ≤ |ΩQ| + |p.1 + p.2| := abs_sub _ _
        _ ≤ (1 / (2 * (Real.sqrt (1 + q) + 1)) + 1 / 2 + CQ) + m :=
              add_le_add hΩQ_bound (abs_add_le p.1 p.2)
        _ ≤ M := by dsimp [M]; linarith [hp1.le]
    have hB_le : |ΩQ| ≤ M := by
      have : 0 ≤ 1 / (2 * (Real.sqrt (1 + q) + 1)) := by positivity
      dsimp [M]; linarith
    calc
      |A + ΩQ| ≤ |A| + |ΩQ| := abs_add_le A ΩQ
      _ ≤ M + M := add_le_add hA_le hB_le
      _ = 2 * M := by ring
  have hsplit :
      (1 - (1 / 2 + p.1) - (1 / 2 + p.2) + Ω) * Ω - term2Quad q p.1 p.2 =
        omegaQuad2 q p.1 p.2 ^ 2 + E * (A + ΩQ) + E ^ 2 := by
    have hAB :
        (1 - (1 / 2 + p.1) - (1 / 2 + p.2) + Ω) * Ω = A * ΩQ + E * (A + ΩQ) + E ^ 2 := by
      dsimp [A, E]; ring
    rw [hAB, term2_quad_exact hq hq0]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ m ^ 3), hsplit]
  exact cubic_rem_bound hm_nonneg hp1.le hC₀.le (abs_omegaQuad2_le hq p.1 p.2) hpOm hS

/-- Exact algebraic decomposition of the unreduced second-order remainder of `j_\eta` around
half-filling in terms of the remainders of `(u - \Omega)(v - \Omega)` and
`(1 - u - v + \Omega)\Omega`. -/
private lemma currentEta_sub_half_sub_quad_eq {q : ℝ} (hq : -1 < q) (hq0 : q ≠ 0)
    (r : JumpRates) (ε κ : ℝ) :
    currentEta r q (1 / 2 + ε) (1 / 2 + κ) - currentEta r q (1 / 2) (1 / 2) -
        currentEtaQuadUnreduced r q ε κ =
      (dRate r - aRate r) *
        ((1 / 2 + ε - omega q (1 / 2 + ε) (1 / 2 + κ)) *
          (1 / 2 + κ - omega q (1 / 2 + ε) (1 / 2 + κ)) - term1Quad q ε κ) +
      (cRate r - aRate r) *
        ((1 - (1 / 2 + ε) - (1 / 2 + κ) + omega q (1 / 2 + ε) (1 / 2 + κ)) *
          omega q (1 / 2 + ε) (1 / 2 + κ) - term2Quad q ε κ) := by
  have hOm0 : omega q (1 / 2) (1 / 2) = (Real.sqrt (1 + q) - 1) / (2 * q) := by
    have h0 := omegaQuad_eq_sub_form hq hq0 0 0
    rw [omegaQuad_zero_zero hq] at h0
    linarith [show ((Real.sqrt (1 + q) - 1) / (2 * q) + (0 + 0) / 2 +
        (q * (0 + 0) ^ 2 + 4 * 0 * 0) / (4 * Real.sqrt (1 + q))) =
      (Real.sqrt (1 + q) - 1) / (2 * q) by ring]
  simp only [currentEta_def, currentEtaQuadUnreduced_def, term1Quad_def, term2Quad_def, hOm0]
  field_simp [hq0]
  ring

/-- Second-order Taylor expansion `(16)` of `j_\eta(\tfrac{1}{2} + \epsilon, \tfrac{1}{2} + \kappa)`
around half-filling with `O((|\epsilon| + |\kappa|)^3)` remainder (`q > -1`, `q \ne 0`). -/
theorem currentEta_taylor2_unreduced {q : ℝ} (hq : -1 < q) (hq0 : q ≠ 0) (r : JumpRates) :
    (fun p : ℝ × ℝ =>
      currentEta r q (1 / 2 + p.1) (1 / 2 + p.2) - currentEta r q (1 / 2) (1 / 2) -
        currentEtaQuadUnreduced r q p.1 p.2)
      =O[nhds (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => (|p.1| + |p.2|) ^ 3) := by
  have h1 := (term1_taylor2 hq hq0).const_mul_left (dRate r - aRate r)
  have h2 := (term2_taylor2 hq hq0).const_mul_left (cRate r - aRate r)
  have hsum := h1.add h2
  refine hsum.congr' ?_ Filter.EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun p => (currentEta_sub_half_sub_quad_eq hq hq0 r p.1 p.2).symm

/-- Vanishing of the first-order terms of `j_\eta` at half-filling (`(u, v) = (1/2, 1/2)`):
`j_\eta(\tfrac{1}{2} + \epsilon, \tfrac{1}{2} + \kappa) - j_\eta(\tfrac{1}{2}, \tfrac{1}{2})` is
`O((|\epsilon| + |\kappa|)^2)` for all `q > -1`. -/
theorem currentEta_sub_half_isBigO_sq {q : ℝ} (hq : -1 < q) (r : JumpRates) :
    (fun p : ℝ × ℝ =>
      currentEta r q (1 / 2 + p.1) (1 / 2 + p.2) - currentEta r q (1 / 2) (1 / 2))
      =O[nhds (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => (|p.1| + |p.2|) ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    set C := |aRate r| + |dRate r - aRate r + cRate r - aRate r| * (5 / 4)
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_l1_lt zero_lt_one] with p hp
    set m := |p.1| + |p.2|
    have hm_nonneg : 0 ≤ m := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hm1 : m ≤ 1 := hp.le
    have hp1_sq : p.1 ^ 2 ≤ m ^ 2 := by
      have : |p.1| ≤ m := by dsimp [m]; linarith [abs_nonneg p.2]
      calc
        p.1 ^ 2 = |p.1| ^ 2 := (sq_abs _).symm
        _ ≤ m ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
    have hsum_sq : p.1 ^ 2 + p.2 ^ 2 ≤ m ^ 2 := by
      dsimp [m]; nlinarith [abs_nonneg p.1, abs_nonneg p.2, sq_abs p.1, sq_abs p.2]
    have hprod_sq : p.1 ^ 2 * p.2 ^ 2 ≤ m ^ 2 := by
      have hle : p.1 ^ 2 * p.2 ^ 2 ≤ m ^ 4 := by
        dsimp [m]
        nlinarith [sq_nonneg p.1, sq_nonneg p.2, abs_nonneg p.1, abs_nonneg p.2,
          sq_abs p.1, sq_abs p.2]
      have hm4 : m ^ 4 ≤ m ^ 2 := by
        calc
          m ^ 4 = m ^ 2 * m ^ 2 := by ring
          _ ≤ m ^ 2 * 1 ^ 2 := by gcongr
          _ = m ^ 2 := by ring
      exact hle.trans hm4
    have hdiff :
        currentEta r 0 (1 / 2 + p.1) (1 / 2 + p.2) - currentEta r 0 (1 / 2) (1 / 2) =
          -aRate r * p.1 ^ 2 +
            (dRate r - aRate r + cRate r - aRate r) *
              (-(1 / 4) * (p.1 ^ 2 + p.2 ^ 2) + p.1 ^ 2 * p.2 ^ 2) := by
      simp only [currentEta_def, omega_zero]
      ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg m), hdiff]
    have h1 : |-aRate r * p.1 ^ 2| ≤ |aRate r| * m ^ 2 := by
      rw [abs_mul, abs_neg, abs_pow, sq_abs]
      gcongr
    have h2 :
        |-(1 / 4) * (p.1 ^ 2 + p.2 ^ 2) + p.1 ^ 2 * p.2 ^ 2| ≤ (5 / 4 : ℝ) * m ^ 2 := by
      calc
        |-(1 / 4) * (p.1 ^ 2 + p.2 ^ 2) + p.1 ^ 2 * p.2 ^ 2|
            ≤ |-(1 / 4) * (p.1 ^ 2 + p.2 ^ 2)| + |p.1 ^ 2 * p.2 ^ 2| := abs_add_le _ _
        _ = (1 / 4) * (p.1 ^ 2 + p.2 ^ 2) + p.1 ^ 2 * p.2 ^ 2 := by
              rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
                abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        _ ≤ (1 / 4) * m ^ 2 + m ^ 2 := by linarith
        _ = (5 / 4 : ℝ) * m ^ 2 := by ring
    calc
      |-aRate r * p.1 ^ 2 +
          (dRate r - aRate r + cRate r - aRate r) *
            (-(1 / 4) * (p.1 ^ 2 + p.2 ^ 2) + p.1 ^ 2 * p.2 ^ 2)|
          ≤ |-aRate r * p.1 ^ 2| +
              |(dRate r - aRate r + cRate r - aRate r) *
                (-(1 / 4) * (p.1 ^ 2 + p.2 ^ 2) + p.1 ^ 2 * p.2 ^ 2)| := abs_add_le _ _
      _ = |-aRate r * p.1 ^ 2| +
            |dRate r - aRate r + cRate r - aRate r| *
              |-(1 / 4) * (p.1 ^ 2 + p.2 ^ 2) + p.1 ^ 2 * p.2 ^ 2| := by
            congr 1
            rw [abs_mul]
      _ ≤ |aRate r| * m ^ 2 +
            |dRate r - aRate r + cRate r - aRate r| * ((5 / 4 : ℝ) * m ^ 2) := by gcongr
      _ = C * m ^ 2 := by dsimp [C]; ring
  · have hrem := currentEta_taylor2_unreduced hq hq0 r
    have hcub :
        (fun p : ℝ × ℝ => (|p.1| + |p.2|) ^ 3)
          =O[nhds (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => (|p.1| + |p.2|) ^ 2) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_l1_lt zero_lt_one] with p hp
      set m := |p.1| + |p.2|
      have hm0 : 0 ≤ m := add_nonneg (abs_nonneg _) (abs_nonneg _)
      have hm1 : m ≤ 1 := hp.le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity), one_mul]
      calc
        m ^ 3 = m ^ 2 * m := by ring
        _ ≤ m ^ 2 * 1 := by gcongr
        _ = m ^ 2 := mul_one _
    have hquad :
        (fun p : ℝ × ℝ => currentEtaQuadUnreduced r q p.1 p.2)
          =O[nhds (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => (|p.1| + |p.2|) ^ 2) := by
      set K1 := 1 + q⁻¹ - (1 / 2) * Real.sqrt (1 + q) - q⁻¹ * Real.sqrt (1 + q)
      set K2 := 1 / q - 1 / (q * Real.sqrt (1 + q)) - 1 / (2 * Real.sqrt (1 + q))
      set C1 := |aRate r|
      set C2 := |dRate r - aRate r| * ((1 / 4) * Real.sqrt (1 + q) + |K1|)
      set C3 := |cRate r - aRate r| * (1 / (4 * Real.sqrt (1 + q)) + |K2|)
      refine Asymptotics.IsBigO.of_bound (C1 + C2 + C3) ?_
      refine Filter.Eventually.of_forall fun p => ?_
      set m := |p.1| + |p.2|
      have hm2_nonneg : 0 ≤ m ^ 2 := sq_nonneg m
      have hp1_sq : p.1 ^ 2 ≤ m ^ 2 := by
        have : |p.1| ≤ m := by dsimp [m]; linarith [abs_nonneg p.2]
        calc
          p.1 ^ 2 = |p.1| ^ 2 := (sq_abs _).symm
          _ ≤ m ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      have hsum_sq : p.1 ^ 2 + p.2 ^ 2 ≤ m ^ 2 := by
        dsimp [m]; nlinarith [abs_nonneg p.1, abs_nonneg p.2, sq_abs p.1, sq_abs p.2]
      have hsum_sq_nonneg : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
      have hprod : |p.1 * p.2| ≤ m ^ 2 := by
        rw [abs_mul]; dsimp [m]; nlinarith [abs_nonneg p.1, abs_nonneg p.2]
      have hs_nonneg : 0 ≤ Real.sqrt (1 + q) := Real.sqrt_nonneg _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hm2_nonneg]
      have hdef :
          currentEtaQuadUnreduced r q p.1 p.2 =
            -aRate r * p.1 ^ 2 +
              (dRate r - aRate r) * (-(1 / 4) * Real.sqrt (1 + q) * (p.1 ^ 2 + p.2 ^ 2) +
                p.1 * p.2 * K1) +
              (cRate r - aRate r) * (-(1 / (4 * Real.sqrt (1 + q))) * (p.1 ^ 2 + p.2 ^ 2) +
                p.1 * p.2 * K2) := by
        rw [currentEtaQuadUnreduced_def]
      rw [hdef]
      have ht1 : |-aRate r * p.1 ^ 2| ≤ C1 * m ^ 2 := by
        rw [abs_mul, abs_neg, abs_pow, sq_abs]
        dsimp [C1]; gcongr
      have ht2 :
          |(dRate r - aRate r) * (-(1 / 4) * Real.sqrt (1 + q) * (p.1 ^ 2 + p.2 ^ 2) +
            p.1 * p.2 * K1)| ≤ C2 * m ^ 2 := by
        rw [abs_mul]
        have hin :
            |-(1 / 4) * Real.sqrt (1 + q) * (p.1 ^ 2 + p.2 ^ 2) + p.1 * p.2 * K1| ≤
              ((1 / 4) * Real.sqrt (1 + q) + |K1|) * m ^ 2 := by
          calc
            |-(1 / 4) * Real.sqrt (1 + q) * (p.1 ^ 2 + p.2 ^ 2) + p.1 * p.2 * K1|
                ≤ |-(1 / 4) * Real.sqrt (1 + q) * (p.1 ^ 2 + p.2 ^ 2)| + |p.1 * p.2 * K1| :=
                  abs_add_le _ _
            _ = (1 / 4) * Real.sqrt (1 + q) * (p.1 ^ 2 + p.2 ^ 2) + |p.1 * p.2| * |K1| := by
                  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity),
                    abs_of_nonneg hs_nonneg, abs_of_nonneg hsum_sq_nonneg, abs_mul]
            _ ≤ (1 / 4) * Real.sqrt (1 + q) * m ^ 2 + m ^ 2 * |K1| := by gcongr
            _ = ((1 / 4) * Real.sqrt (1 + q) + |K1|) * m ^ 2 := by ring
        calc
          |dRate r - aRate r| *
              |-(1 / 4) * Real.sqrt (1 + q) * (p.1 ^ 2 + p.2 ^ 2) + p.1 * p.2 * K1|
              ≤ |dRate r - aRate r| * (((1 / 4) * Real.sqrt (1 + q) + |K1|) * m ^ 2) :=
                mul_le_mul_of_nonneg_left hin (abs_nonneg _)
          _ = C2 * m ^ 2 := by dsimp [C2]; ring
      have ht3 :
          |(cRate r - aRate r) * (-(1 / (4 * Real.sqrt (1 + q))) * (p.1 ^ 2 + p.2 ^ 2) +
            p.1 * p.2 * K2)| ≤ C3 * m ^ 2 := by
        rw [abs_mul]
        have hin :
            |-(1 / (4 * Real.sqrt (1 + q))) * (p.1 ^ 2 + p.2 ^ 2) + p.1 * p.2 * K2| ≤
              (1 / (4 * Real.sqrt (1 + q)) + |K2|) * m ^ 2 := by
          calc
            |-(1 / (4 * Real.sqrt (1 + q))) * (p.1 ^ 2 + p.2 ^ 2) + p.1 * p.2 * K2|
                ≤ |-(1 / (4 * Real.sqrt (1 + q))) * (p.1 ^ 2 + p.2 ^ 2)| + |p.1 * p.2 * K2| :=
                  abs_add_le _ _
            _ = (1 / (4 * Real.sqrt (1 + q))) * (p.1 ^ 2 + p.2 ^ 2) + |p.1 * p.2| * |K2| := by
                  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity),
                    abs_of_nonneg hsum_sq_nonneg, abs_mul]
            _ ≤ (1 / (4 * Real.sqrt (1 + q))) * m ^ 2 + m ^ 2 * |K2| := by gcongr
            _ = (1 / (4 * Real.sqrt (1 + q)) + |K2|) * m ^ 2 := by ring
        calc
          |cRate r - aRate r| *
              |-(1 / (4 * Real.sqrt (1 + q))) * (p.1 ^ 2 + p.2 ^ 2) + p.1 * p.2 * K2|
              ≤ |cRate r - aRate r| * ((1 / (4 * Real.sqrt (1 + q)) + |K2|) * m ^ 2) :=
                mul_le_mul_of_nonneg_left hin (abs_nonneg _)
          _ = C3 * m ^ 2 := by dsimp [C3]; ring
      calc
        |-aRate r * p.1 ^ 2 +
            (dRate r - aRate r) * (-(1 / 4) * Real.sqrt (1 + q) * (p.1 ^ 2 + p.2 ^ 2) +
              p.1 * p.2 * K1) +
            (cRate r - aRate r) * (-(1 / (4 * Real.sqrt (1 + q))) * (p.1 ^ 2 + p.2 ^ 2) +
              p.1 * p.2 * K2)|
            ≤ |-aRate r * p.1 ^ 2 +
                (dRate r - aRate r) * (-(1 / 4) * Real.sqrt (1 + q) * (p.1 ^ 2 + p.2 ^ 2) +
                  p.1 * p.2 * K1)| +
              |(cRate r - aRate r) * (-(1 / (4 * Real.sqrt (1 + q))) * (p.1 ^ 2 + p.2 ^ 2) +
                p.1 * p.2 * K2)| := abs_add_le _ _
        _ ≤ |-aRate r * p.1 ^ 2| +
              |(dRate r - aRate r) * (-(1 / 4) * Real.sqrt (1 + q) * (p.1 ^ 2 + p.2 ^ 2) +
                p.1 * p.2 * K1)| +
              |(cRate r - aRate r) * (-(1 / (4 * Real.sqrt (1 + q))) * (p.1 ^ 2 + p.2 ^ 2) +
                p.1 * p.2 * K2)| := by gcongr; exact abs_add_le _ _
        _ ≤ C1 * m ^ 2 + C2 * m ^ 2 + C3 * m ^ 2 := by linarith
        _ = (C1 + C2 + C3) * m ^ 2 := by ring
    have htot := (hrem.trans hcub).add hquad
    refine htot.congr' ?_ Filter.EventuallyEq.rfl
    exact Filter.Eventually.of_forall fun p => by ring

/-- Vanishing of the first-order terms of `j_\zeta` at half-filling (`(u, v) = (1/2, 1/2)`):
`j_\zeta(\tfrac{1}{2} + \epsilon, \tfrac{1}{2} + \kappa) - j_\zeta(\tfrac{1}{2}, \tfrac{1}{2})` is
`O((|\epsilon| + |\kappa|)^2)` for all `q > -1`. -/
theorem currentZeta_sub_half_isBigO_sq {q : ℝ} (hq : -1 < q) (r : JumpRates) :
    (fun p : ℝ × ℝ =>
      currentZeta r q (1 / 2 + p.1) (1 / 2 + p.2) - currentZeta r q (1 / 2) (1 / 2))
      =O[nhds (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => (|p.1| + |p.2|) ^ 2) := by
  have hswap : ContinuousAt (fun p : ℝ × ℝ => (p.2, p.1)) 0 := continuous_swap.continuousAt
  have h0 : (fun p : ℝ × ℝ => (p.2, p.1)) 0 = 0 := rfl
  have hcomp := (currentEta_sub_half_isBigO_sq hq r).comp_tendsto
    (h0 ▸ hswap.tendsto)
  have hneg := hcomp.neg_left
  refine hneg.congr' ?_ ?_
  · refine Filter.Eventually.of_forall fun p => ?_
    simp only [Function.comp_apply, currentZeta_def]
    ring
  · refine Filter.Eventually.of_forall fun p => ?_
    simp only [Function.comp_apply]
    ring

/-! ### Stationarity cancellation and universal second-order current -/

/-- General cross-bias stationarity relation `(c - a) = q a - (1 + q)(d - a)` implied by
`IsStationary r \nu` with `q = \mathrm{e}^\nu - 1`. -/
theorem stationary_cross_bias_relation (r : JumpRates) (ν : ℝ) (hstat : IsStationary r ν) :
    cRate r - aRate r =
      qParam ν * aRate r - (1 + qParam ν) * (dRate r - aRate r) := by
  rcases (isStationary_def r ν).mp hstat with ⟨_, hγ, hδ⟩
  have heν : Real.exp ν * Real.exp (-ν) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hγ_eq : r.γ = Real.exp ν * (aRate r + r.γTilde) := by
    have h1 : r.γ * Real.exp (-ν) = aRate r + r.γTilde := by linarith
    calc
      r.γ = r.γ * (Real.exp (-ν) * Real.exp ν) := by
            rw [mul_comm (Real.exp (-ν)), heν, mul_one]
      _ = (r.γ * Real.exp (-ν)) * Real.exp ν := by ring
      _ = Real.exp ν * (aRate r + r.γTilde) := by rw [h1]; ring
  have hδT_eq : r.δTilde = Real.exp ν * (r.δ - aRate r) := by
    have h1 : r.δTilde * Real.exp (-ν) = r.δ - aRate r := by linarith
    calc
      r.δTilde = r.δTilde * (Real.exp (-ν) * Real.exp ν) := by
            rw [mul_comm (Real.exp (-ν)), heν, mul_one]
      _ = (r.δTilde * Real.exp (-ν)) * Real.exp ν := by ring
      _ = Real.exp ν * (r.δ - aRate r) := by rw [h1]; ring
  rw [cRate_def, dRate_def, one_add_qParam, qParam_def, hγ_eq, hδT_eq]
  ring

/-- Normalized coupling relation `x = q - (1 + q) y` (`(17)`–`(19)`) for `x = c - 1`, `y = d - 1`
when the time scale is normalized to `a = 1`. -/
theorem stationary_coupling_relation (r : JumpRates) (ν : ℝ) (hstat : IsStationary r ν)
    (ha : aRate r = 1) :
    cRate r - 1 = qParam ν - (1 + qParam ν) * (dRate r - 1) := by
  have h := stationary_cross_bias_relation r ν hstat
  rw [ha] at h
  linarith

/-- Cancellation of the independent cross-coupling parameter under stationarity (`(20)`):
for any `r` satisfying `IsStationary r \nu` with `q = \mathrm{e}^\nu - 1 \ne 0`, the unreduced
second-order current reduces identically to `currentEtaQuad (aRate r) q \epsilon \kappa`. -/
theorem currentEtaQuadUnreduced_eq_currentEtaQuad (r : JumpRates) (ν : ℝ)
    (hstat : IsStationary r ν) (hq0 : qParam ν ≠ 0) (ε κ : ℝ) :
    currentEtaQuadUnreduced r (qParam ν) ε κ =
      currentEtaQuad (aRate r) (qParam ν) ε κ := by
  set q := qParam ν
  have h1q : 0 < 1 + q := by linarith [neg_one_lt_qParam ν]
  set s := Real.sqrt (1 + q)
  have hs_sq : s ^ 2 = 1 + q := Real.sq_sqrt h1q.le
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr h1q).ne'
  have hrel : cRate r - aRate r = q * aRate r - (1 + q) * (dRate r - aRate r) :=
    stationary_cross_bias_relation r ν hstat
  rw [currentEtaQuadUnreduced_def, currentEtaQuad_def, hrel]
  change -aRate r * ε ^ 2 +
        (dRate r - aRate r) * (-(1 / 4) * s * (ε ^ 2 + κ ^ 2) +
          ε * κ * (1 + q⁻¹ - (1 / 2) * s - q⁻¹ * s)) +
        (q * aRate r - (1 + q) * (dRate r - aRate r)) *
          (-(1 / (4 * s)) * (ε ^ 2 + κ ^ 2) +
            ε * κ * (1 / q - 1 / (q * s) - 1 / (2 * s))) =
      aRate r * (-ε ^ 2 - (q / (4 * s)) * (ε ^ 2 + κ ^ 2) +
        ((2 * s - 2 - q) / (2 * s)) * ε * κ)
  have hq_sub : q = s ^ 2 - 1 := by linarith
  have hq_ne : s ^ 2 - 1 ≠ 0 := hq_sub ▸ hq0
  rw [hq_sub]
  field_simp [hq_ne, hs_ne]
  ring

/-- Second-order Taylor expansion `(20)` of `j_\eta` around half-filling for any stationary rate
tuple `r` (`IsStationary r \nu`, all `\nu \in \mathbb{R}` including `\nu = 0`). -/
theorem currentEta_taylor2_stationary (r : JumpRates) (ν : ℝ)
    (hstat : IsStationary r ν) :
    (fun p : ℝ × ℝ =>
      currentEta r (qParam ν) (1 / 2 + p.1) (1 / 2 + p.2) -
        currentEta r (qParam ν) (1 / 2) (1 / 2) -
        currentEtaQuad (aRate r) (qParam ν) p.1 p.2)
      =O[nhds (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => (|p.1| + |p.2|) ^ 3) := by
  by_cases hq0 : qParam ν = 0
  · have hrel : cRate r - aRate r = -(dRate r - aRate r) := by
      have h := stationary_cross_bias_relation r ν hstat
      rw [hq0] at h
      linarith
    have hzero : ∀ p : ℝ × ℝ,
        currentEta r (qParam ν) (1 / 2 + p.1) (1 / 2 + p.2) -
          currentEta r (qParam ν) (1 / 2) (1 / 2) -
          currentEtaQuad (aRate r) (qParam ν) p.1 p.2 = 0 := by
      intro p
      simp only [hq0, currentEta_def, currentEtaQuad_def, omega_zero, add_zero, Real.sqrt_one]
      linear_combination (-(1 / 4) * (p.1 ^ 2 + p.2 ^ 2) + p.1 ^ 2 * p.2 ^ 2) * hrel
    exact (Asymptotics.isBigO_zero _ _).congr'
      (Filter.Eventually.of_forall fun p => (hzero p).symm) Filter.EventuallyEq.rfl
  · have h := currentEta_taylor2_unreduced (neg_one_lt_qParam ν) hq0 r
    refine h.congr' ?_ Filter.EventuallyEq.rfl
    refine Filter.Eventually.of_forall fun p => ?_
    dsimp only
    rw [currentEtaQuadUnreduced_eq_currentEtaQuad r ν hstat hq0]

/-- Second-order Taylor expansion of `j_\zeta` around half-filling for any stationary rate tuple `r`
(`IsStationary r \nu`, all `\nu \in \mathbb{R}` including `\nu = 0`). -/
theorem currentZeta_taylor2_stationary (r : JumpRates) (ν : ℝ)
    (hstat : IsStationary r ν) :
    (fun p : ℝ × ℝ =>
      currentZeta r (qParam ν) (1 / 2 + p.1) (1 / 2 + p.2) -
        currentZeta r (qParam ν) (1 / 2) (1 / 2) -
        currentZetaQuad (aRate r) (qParam ν) p.1 p.2)
      =O[nhds (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => (|p.1| + |p.2|) ^ 3) := by
  have hswap : ContinuousAt (fun p : ℝ × ℝ => (p.2, p.1)) 0 := continuous_swap.continuousAt
  have h0 : (fun p : ℝ × ℝ => (p.2, p.1)) 0 = 0 := rfl
  have hcomp := (currentEta_taylor2_stationary r ν hstat).comp_tendsto
    (h0 ▸ hswap.tendsto)
  have hneg := hcomp.neg_left
  refine hneg.congr' ?_ ?_
  · refine Filter.Eventually.of_forall fun p => ?_
    simp only [Function.comp_apply, currentZeta_def, currentZetaQuad_def]
    ring
  · refine Filter.Eventually.of_forall fun p => ?_
    simp only [Function.comp_apply]
    ring

/-- TASEP consistency check (Section 3, end): when the backward rates vanish,
`a = \alpha = \beta = \delta = 1`, and `\gamma = 1 + q`, the unreduced second-order current
matches `currentEtaQuad 1 q \epsilon \kappa` for all `q > -1`. -/
theorem currentEtaQuadUnreduced_tasepCyclic {q : ℝ} (hq : -1 < q) (ε κ : ℝ) :
    currentEtaQuadUnreduced (tasepCyclicRates q hq) q ε κ =
      currentEtaQuad 1 q ε κ := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [currentEtaQuadUnreduced_def, currentEtaQuad_def,
      tasepCyclicRates_aRate, tasepCyclicRates_cRate, tasepCyclicRates_dRate]
    simp only [add_zero, Real.sqrt_one]
    ring
  · have h1q : 0 < 1 + q := by linarith
    have hq_eq : qParam (Real.log (1 + q)) = q := by
      rw [qParam_def, Real.exp_log h1q]
      ring
    have hq0' : qParam (Real.log (1 + q)) ≠ 0 := by
      rw [hq_eq]; exact hq0
    have hstat := tasepCyclicRates_isStationary q hq
    have ha := tasepCyclicRates_aRate q hq
    have h := currentEtaQuadUnreduced_eq_currentEtaQuad (tasepCyclicRates q hq)
      (Real.log (1 + q)) hstat hq0' ε κ
    rw [hq_eq, ha] at h
    exact h

end

end Papers.arxiv_2510_12678
