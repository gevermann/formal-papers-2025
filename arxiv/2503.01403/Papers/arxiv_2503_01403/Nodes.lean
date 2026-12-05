module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2503_01403.Eigenvalues
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nodal Asymptotics and Nodal Count (Lemma 1)

This module formalizes Lemma 1 of Keskin (`arXiv:2503.01403v1`, Section 3):

- `psi_im_eq_zero_of_real`: for every real spectral parameter $\mu \in \mathbb{R}$, the
  fundamental solution $(\psi_1(x, \mu), \psi_2(x, \mu))$ is real-valued on $[0, \pi]$.
- `gammaShift`, `eigenvalueShiftLimit`, `nodalT1Star`, `nodalC1Star`, `nodalT2Star`, `nodalMStar`,
  `nodeLeftAsymp`, and `nodeRightAsymp`: the coefficients and $O(1/n^2)$ asymptotic expansions of
  the nodes $x_n^j$ on $[0, \pi/2)$ and $(\pi/2, \pi]$ (with exact $\arctan$ phase shifts, the
  corrected $-(-1)^n \sigma^-$ sign in $T_1^*$, the $\gamma_n + 2\rho(\pi/2)$ argument in the
  $\sigma^- m \sin\theta$ terms, and the $O(1/n)$ eigenvalue shift contribution).
- `node_left_asymp` and `node_right_asymp`: uniform $o(1/n^2)$ asymptotic expansions of the
  zeros of $\psi_1(x, \mu_n)$ on $[0, \pi/2)$ and $(\pi/2, \pi]$.
- `nodal_count_and_ordering`: for sufficiently large $n \ge 1$ (under standard non-vanishing
  conditions), $\psi_1(x, \mu_n)$ has exact $n$ simple nodes $0 < x_n^0 < x_n^1 < \dots <
  x_n^{n-1} < \pi$ with $x_n^j \ne \pi/2$.
-/

open Complex MeasureTheory Set Filter

namespace Papers.arxiv_2503_01403

@[expose] public section

/-! ### Reality of $\psi(x, \mu)$ for Real Spectral Parameter $\mu$ -/

/-- For every real spectral parameter $\mu \in \mathbb{R}$, both components of the fundamental
solution $\psi(x, \mu)$ are real-valued on $[0, \pi]$. -/
theorem psi_im_eq_zero_of_real (L : DiscontinuousDiracProblem) (μ : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) Real.pi) :
    (psi₁ L (μ : ℂ) x).im = 0 ∧ (psi₂ L (μ : ℂ) x).im = 0 := by
  let y₁L' : ℝ → ℂ := fun t ↦ star (psi₁Left L (μ : ℂ) t)
  let y₂L' : ℝ → ℂ := fun t ↦ star (psi₂Left L (μ : ℂ) t)
  let y₁R' : ℝ → ℂ := fun t ↦ star (psi₁Right L (μ : ℂ) t)
  let y₂R' : ℝ → ℂ := fun t ↦ star (psi₂Right L (μ : ℂ) t)
  obtain ⟨hc₁L, hc₂L, hc₁R, hc₂R, hodeL, hodeR, hj₁, hj₂⟩ := psi_isDiracSolution L (μ : ℂ)
  have hsol' : IsDiracSolution L (μ : ℂ) y₁L' y₂L' y₁R' y₂R' := by
    refine ⟨Complex.continuous_conj.comp_continuousOn hc₁L,
      Complex.continuous_conj.comp_continuousOn hc₂L,
      Complex.continuous_conj.comp_continuousOn hc₁R,
      Complex.continuous_conj.comp_continuousOn hc₂R,
      fun t ht ↦ ⟨?_, ?_⟩, fun t ht ↦ ⟨?_, ?_⟩, ?_, ?_⟩
    · convert Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t (hodeL t ht).1 using 1
      · ext z; simp [y₁L']
      · simp [y₂L', map_sub, map_mul, Complex.conj_ofReal]
    · convert Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t (hodeL t ht).2 using 1
      · ext z; simp [y₂L']
      · simp [y₁L', map_sub, map_mul, Complex.conj_ofReal]
    · convert Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t (hodeR t ht).1 using 1
      · ext z; simp [y₁R']
      · simp [y₂R', map_sub, map_mul, Complex.conj_ofReal]
    · convert Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t (hodeR t ht).2 using 1
      · ext z; simp [y₂R']
      · simp [y₁R', map_sub, map_mul, Complex.conj_ofReal]
    · dsimp only [y₁R', y₁L']
      rw [hj₁, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
    · dsimp only [y₂R', y₂L']
      rw [hj₂, star_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal, mul_comm]
  have hy₁₀ : y₁L' 0 = (Real.cos L.θ : ℂ) := by
    dsimp only [y₁L']; rw [psi₁Left_zero, Complex.star_def, Complex.conj_ofReal]
  have hy₂₀ : y₂L' 0 = -(Real.sin L.θ : ℂ) := by
    dsimp only [y₂L']; rw [psi₂Left_zero, star_neg, Complex.star_def, Complex.conj_ofReal]
  obtain ⟨huniqL, huniqR⟩ := psi_unique L (μ : ℂ) hsol' hy₁₀ hy₂₀
  by_cases hlt : x < Real.pi / 2
  · have hxL : x ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨hx.1, hlt.le⟩
    obtain ⟨h1, h2⟩ := huniqL x hxL
    dsimp only [y₁L', y₂L'] at h1 h2
    have him1 := congrArg Complex.im h1
    have him2 := congrArg Complex.im h2
    simp only [Complex.star_def, Complex.conj_im] at him1 him2
    rw [psi₁_of_lt_half_pi L (μ : ℂ) hlt, psi₂_of_lt_half_pi L (μ : ℂ) hlt]
    exact ⟨by linarith, by linarith⟩
  · have hge : Real.pi / 2 ≤ x := not_lt.mp hlt
    have hxR : x ∈ Icc (Real.pi / 2) Real.pi := ⟨hge, hx.2⟩
    obtain ⟨h1, h2⟩ := huniqR x hxR
    dsimp only [y₁R', y₂R'] at h1 h2
    have him1 := congrArg Complex.im h1
    have him2 := congrArg Complex.im h2
    simp only [Complex.star_def, Complex.conj_im] at him1 him2
    rw [psi₁_of_half_pi_le L (μ : ℂ) hge, psi₂_of_half_pi_le L (μ : ℂ) hge]
    exact ⟨by linarith, by linarith⟩

/-! ### Nodal Asymptotic Coefficients and Expansions (Lemma 1) -/

/-- Spectral phase shift $\beta - \theta - (-1)^n \arcsin\gamma$ appearing in the eigenvalue
and nodal asymptotic expansions. -/
noncomputable def gammaShift (L : DiscontinuousDiracProblem) (n : ℕ) : ℝ :=
  L.β - L.θ - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L)

lemma gammaShift_def (L : DiscontinuousDiracProblem) (n : ℕ) :
    gammaShift L n = L.β - L.θ - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) := rfl

/-- Leading $O(1/n)$ eigenvalue-shift limit $\lim_{n\to\infty} n\pi(\mu_n - \mu_n^0)$ obtained
from the $O(1/\mu)$ term of equation (14). -/
noncomputable def eigenvalueShiftLimit (L : DiscontinuousDiracProblem) (n : ℕ) : ℝ :=
  let K := sigmaPlus L.σ * L.m * Real.cos (L.θ + L.β) *
      Real.sin (L.θ - L.β + (-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) +
    (-1 : ℝ) ^ n * sigmaMinus L.σ * L.m * Real.cos (L.β - L.θ) *
      Real.sin (2 * rho L.V (Real.pi / 2)) +
    sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 * Real.cos (Real.arcsin (gammaParam L))
  K / (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2))

lemma eigenvalueShiftLimit_def (L : DiscontinuousDiracProblem) (n : ℕ) :
    eigenvalueShiftLimit L n =
      (sigmaPlus L.σ * L.m * Real.cos (L.θ + L.β) *
          Real.sin (L.θ - L.β + (-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) +
        (-1 : ℝ) ^ n * sigmaMinus L.σ * L.m * Real.cos (L.β - L.θ) *
          Real.sin (2 * rho L.V (Real.pi / 2)) +
        sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 * Real.cos (Real.arcsin (gammaParam L))) /
        (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) := rfl

/-- Leading sine coefficient $T_1^*(n)$ on $(\pi/2, \pi]$ in Lemma 1 (with the corrected
$-(-1)^n\sigma^-$ sign from $\sin(n\pi - A) = -(-1)^n \sin A$). -/
noncomputable def nodalT1Star (L : DiscontinuousDiracProblem) (n : ℕ) : ℝ :=
  sigmaPlus L.σ * Real.sin L.θ -
    sigmaMinus L.σ * (-1 : ℝ) ^ n *
      Real.sin (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2))

lemma nodalT1Star_def (L : DiscontinuousDiracProblem) (n : ℕ) :
    nodalT1Star L n =
      sigmaPlus L.σ * Real.sin L.θ -
        sigmaMinus L.σ * (-1 : ℝ) ^ n *
          Real.sin (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) :=
  rfl

/-- Leading negative-cosine coefficient $C_1^*(n)$ on $(\pi/2, \pi]$ in Lemma 1. -/
noncomputable def nodalC1Star (L : DiscontinuousDiracProblem) (n : ℕ) : ℝ :=
  -sigmaPlus L.σ * Real.cos L.θ -
    sigmaMinus L.σ * (-1 : ℝ) ^ n *
      Real.cos (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2))

lemma nodalC1Star_def (L : DiscontinuousDiracProblem) (n : ℕ) :
    nodalC1Star L n =
      -sigmaPlus L.σ * Real.cos L.θ -
        sigmaMinus L.σ * (-1 : ℝ) ^ n *
          Real.cos (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) :=
  rfl

/-- First-order denominator correction $T_2^*(n, x)$ on $(\pi/2, \pi]$ in Lemma 1. -/
noncomputable def nodalT2Star (L : DiscontinuousDiracProblem) (n : ℕ) (x : ℝ) : ℝ :=
  let A := L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)
  sigmaPlus L.σ * L.m * Real.sin L.θ -
    sigmaMinus L.σ * L.m * Real.sin L.θ * (-1 : ℝ) ^ n *
      Real.cos (gammaShift L n + 2 * rho L.V (Real.pi / 2)) +
    1 / 2 * sigmaPlus L.σ * L.m ^ 2 * x * Real.cos L.θ -
    1 / 2 * sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) * (-1 : ℝ) ^ n * Real.cos A +
    sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.cos A * eigenvalueShiftLimit L n

lemma nodalT2Star_def (L : DiscontinuousDiracProblem) (n : ℕ) (x : ℝ) :
    nodalT2Star L n x =
      let A := L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)
      sigmaPlus L.σ * L.m * Real.sin L.θ -
        sigmaMinus L.σ * L.m * Real.sin L.θ * (-1 : ℝ) ^ n *
          Real.cos (gammaShift L n + 2 * rho L.V (Real.pi / 2)) +
        1 / 2 * sigmaPlus L.σ * L.m ^ 2 * x * Real.cos L.θ -
        1 / 2 * sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) * (-1 : ℝ) ^ n * Real.cos A +
        sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.cos A * eigenvalueShiftLimit L n := rfl

/-- First-order numerator correction $M^*(n, x)$ on $(\pi/2, \pi]$ in Lemma 1. -/
noncomputable def nodalMStar (L : DiscontinuousDiracProblem) (n : ℕ) (x : ℝ) : ℝ :=
  let A := L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)
  (-1 : ℝ) ^ n * sigmaMinus L.σ * L.m * Real.sin L.θ *
      Real.sin (gammaShift L n + 2 * rho L.V (Real.pi / 2)) +
    sigmaPlus L.σ * L.m ^ 2 / 2 * x * Real.sin L.θ +
    (-1 : ℝ) ^ n * sigmaMinus L.σ * L.m ^ 2 / 2 * (Real.pi - x) * Real.sin A -
    sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin A * eigenvalueShiftLimit L n

lemma nodalMStar_def (L : DiscontinuousDiracProblem) (n : ℕ) (x : ℝ) :
    nodalMStar L n x =
      let A := L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)
      (-1 : ℝ) ^ n * sigmaMinus L.σ * L.m * Real.sin L.θ *
          Real.sin (gammaShift L n + 2 * rho L.V (Real.pi / 2)) +
        sigmaPlus L.σ * L.m ^ 2 / 2 * x * Real.sin L.θ +
        (-1 : ℝ) ^ n * sigmaMinus L.σ * L.m ^ 2 / 2 * (Real.pi - x) * Real.sin A -
        sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin A * eigenvalueShiftLimit L n := rfl

/-- Explicit $O(1/n^2)$ asymptotic expression for nodes $x_n^j < \pi/2$ in Lemma 1
(with the exact $\arctan(-\cot\theta) = \theta - \pi/2$ phase shift). -/
noncomputable def nodeLeftAsymp (L : DiscontinuousDiracProblem) (n j : ℕ) (x : ℝ) : ℝ :=
  (j : ℝ) * Real.pi / n +
    gammaShift L n / (n * Real.pi) * ((j : ℝ) * Real.pi / n) +
    gammaShift L n ^ 2 / ((n : ℝ) ^ 2 * Real.pi ^ 2) * ((j : ℝ) * Real.pi / n) +
    rho L.V x / n +
    (L.θ - Real.pi / 2) / n +
    gammaShift L n * (rho L.V x + L.θ - Real.pi / 2) / ((n : ℝ) ^ 2 * Real.pi) +
    L.m * Real.sin L.θ * Real.cos L.θ / (n : ℝ) ^ 2 +
    L.m ^ 2 * x / (2 * (n : ℝ) ^ 2) -
    eigenvalueShiftLimit L n / ((n : ℝ) ^ 2 * Real.pi) * ((j : ℝ) * Real.pi / n)

lemma nodeLeftAsymp_def (L : DiscontinuousDiracProblem) (n j : ℕ) (x : ℝ) :
    nodeLeftAsymp L n j x =
      (j : ℝ) * Real.pi / n +
        gammaShift L n / (n * Real.pi) * ((j : ℝ) * Real.pi / n) +
        gammaShift L n ^ 2 / ((n : ℝ) ^ 2 * Real.pi ^ 2) * ((j : ℝ) * Real.pi / n) +
        rho L.V x / n +
        (L.θ - Real.pi / 2) / n +
        gammaShift L n * (rho L.V x + L.θ - Real.pi / 2) / ((n : ℝ) ^ 2 * Real.pi) +
        L.m * Real.sin L.θ * Real.cos L.θ / (n : ℝ) ^ 2 +
        L.m ^ 2 * x / (2 * (n : ℝ) ^ 2) -
        eigenvalueShiftLimit L n / ((n : ℝ) ^ 2 * Real.pi) * ((j : ℝ) * Real.pi / n) := rfl

/-- Explicit $O(1/n^2)$ asymptotic expression for nodes $x_n^j > \pi/2$ in Lemma 1
(with the exact $\arctan(C_1^*/T_1^*)$ phase shift). -/
noncomputable def nodeRightAsymp (L : DiscontinuousDiracProblem) (n j : ℕ) (x : ℝ) : ℝ :=
  (j : ℝ) * Real.pi / n +
    gammaShift L n / (n * Real.pi) * ((j : ℝ) * Real.pi / n) +
    gammaShift L n ^ 2 / ((n : ℝ) ^ 2 * Real.pi ^ 2) * ((j : ℝ) * Real.pi / n) +
    rho L.V x / n +
    Real.arctan (nodalC1Star L n / nodalT1Star L n) / n +
    gammaShift L n *
      (rho L.V x + Real.arctan (nodalC1Star L n / nodalT1Star L n)) / ((n : ℝ) ^ 2 * Real.pi) +
    (nodalMStar L n x * nodalT1Star L n - nodalC1Star L n * nodalT2Star L n x) /
      ((n : ℝ) ^ 2 * (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2)) -
    eigenvalueShiftLimit L n / ((n : ℝ) ^ 2 * Real.pi) * ((j : ℝ) * Real.pi / n)

lemma nodeRightAsymp_def (L : DiscontinuousDiracProblem) (n j : ℕ) (x : ℝ) :
    nodeRightAsymp L n j x =
      (j : ℝ) * Real.pi / n +
        gammaShift L n / (n * Real.pi) * ((j : ℝ) * Real.pi / n) +
        gammaShift L n ^ 2 / ((n : ℝ) ^ 2 * Real.pi ^ 2) * ((j : ℝ) * Real.pi / n) +
        rho L.V x / n +
        Real.arctan (nodalC1Star L n / nodalT1Star L n) / n +
        gammaShift L n *
          (rho L.V x + Real.arctan (nodalC1Star L n / nodalT1Star L n)) / ((n : ℝ) ^ 2 * Real.pi) +
        (nodalMStar L n x * nodalT1Star L n - nodalC1Star L n * nodalT2Star L n x) /
          ((n : ℝ) ^ 2 * (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2)) -
        eigenvalueShiftLimit L n / ((n : ℝ) ^ 2 * Real.pi) * ((j : ℝ) * Real.pi / n) := rfl

private lemma sin_sub_id_real_bound {δ : ℝ} (hδ : |δ| ≤ 1) :
    |Real.sin δ - δ| ≤ δ ^ 2 := by
  have h1 := (abs_le.mp hδ).1
  have h2 := (abs_le.mp hδ).2
  rcases lt_trichotomy δ 0 with hneg | rfl | hpos
  · have hpos' : 0 < -δ := neg_pos.mpr hneg
    have hs1 : -δ - (-δ) ^ 3 / 6 < Real.sin (-δ) := Real.sin_gt_sub_cube hpos'
    have hs2 : Real.sin (-δ) ≤ -δ := Real.sin_le hpos'.le
    rw [Real.sin_neg] at hs1 hs2
    rw [abs_of_nonneg (by linarith)]
    nlinarith [sq_nonneg δ]
  · simp
  · have hs1 : Real.sin δ ≤ δ := Real.sin_le hpos.le
    have hs2 : δ - δ ^ 3 / 6 < Real.sin δ := Real.sin_gt_sub_cube hpos
    rw [abs_of_nonpos (by linarith)]
    nlinarith [sq_nonneg δ]

private lemma cos_sub_one_real_bound {δ : ℝ} :
    |Real.cos δ - 1| ≤ δ ^ 2 := by
  have hsin_b : |Real.sin (δ / 2)| ≤ |δ / 2| := Real.abs_sin_le_abs
  have hid : Real.cos δ - 1 = -2 * Real.sin (δ / 2) ^ 2 := by
    have h := Real.cos_two_mul (δ / 2)
    have h2 : 2 * (δ / 2) = δ := by ring
    rw [h2] at h
    linarith [Real.sin_sq_add_cos_sq (δ / 2)]
  rw [hid, abs_mul, abs_neg, abs_two, abs_pow]
  have hsq : |Real.sin (δ / 2)| ^ 2 ≤ (|δ| / 2) ^ 2 := by
    have h1 : |Real.sin (δ / 2)| ≤ |δ| / 2 := by rwa [abs_div, abs_two] at hsin_b
    nlinarith [abs_nonneg (Real.sin (δ / 2)), abs_nonneg δ]
  nlinarith [sq_abs δ]

private lemma abs_sin_ge_two_div_pi {u : ℝ} (hu : |u| ≤ Real.pi / 2) :
    (2 / Real.pi) * |u| ≤ |Real.sin u| := by
  rcases le_total 0 u with h0 | h0
  · have hpi : u ≤ Real.pi / 2 := by rwa [abs_of_nonneg h0] at hu
    rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith))]
    exact Real.mul_le_sin h0 hpi
  · have hu' : 0 ≤ -u := neg_nonneg.mpr h0
    have hu_pi : -u ≤ Real.pi / 2 := by rwa [abs_of_nonpos h0] at hu
    have hsin_nn : 0 ≤ Real.sin (-u) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hu' (by linarith)
    rw [abs_of_nonpos h0, ← abs_neg (Real.sin u), ← Real.sin_neg, abs_of_nonneg hsin_nn]
    exact Real.mul_le_sin hu' hu_pi

lemma phase_perturbation_asymp {T₁_min B : ℝ}
    (hT₁_min : 0 < T₁_min) (hB : T₁_min ≤ B) :
    ∃ R₀ C₀ : ℝ, 0 < R₀ ∧ 0 < C₀ ∧ ∀ {T₁ C₁ T₂ M : ℝ},
      T₁_min ≤ |T₁| → |T₁| ≤ B → |C₁| ≤ B → |T₂| ≤ B → |M| ≤ B →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∀ {μ φ : ℝ} (j : ℤ), R₀ / ε ≤ |μ| →
          |Real.sin φ * (T₁ + T₂ / μ) - Real.cos φ * (C₁ + M / μ)| ≤ ε / |μ| →
          |φ - ((j : ℝ) * Real.pi + Real.arctan (C₁ / T₁))| ≤ Real.pi / 2 →
          |φ - ((j : ℝ) * Real.pi + Real.arctan (C₁ / T₁) +
            (M * T₁ - C₁ * T₂) / ((T₁ ^ 2 + C₁ ^ 2) * μ))| ≤ C₀ * ε / |μ| := by
  let C_rem : ℝ := 16 * B ^ 5 / T₁_min ^ 4 + 4 * B ^ 3 / T₁_min ^ 2
  let R₀ : ℝ := max (8 * B ^ 2 / T₁_min ^ 2) (max C_rem (4 * Real.pi * B / T₁_min)) + 1
  let C₀ : ℝ := 4 * Real.pi / T₁_min
  have hB_pos : 0 < B := lt_of_lt_of_le hT₁_min hB
  refine ⟨R₀, C₀, by positivity, by positivity, ?_⟩
  intro T₁ C₁ T₂ M hT₁_low hT₁B hC₁B hT₂B hMB ε hε hε1 μ φ j hμ_ge hF_eq hφ_loc
  have hR₀_ge1 : 1 ≤ R₀ := by
    dsimp only [R₀]
    have h0 : 0 ≤ max (8 * B ^ 2 / T₁_min ^ 2) (max C_rem (4 * Real.pi * B / T₁_min)) := by
      positivity
    linarith
  have hμ_ge_R₀ : R₀ ≤ |μ| := le_trans (le_div_self (by linarith) hε hε1) hμ_ge
  have hμ_pos : 0 < |μ| := by linarith
  have hμ_ge1 : 1 ≤ |μ| := by linarith
  have hμ_ne : μ ≠ 0 := abs_pos.mp hμ_pos
  have hT₁_ne : T₁ ≠ 0 := abs_pos.mp (lt_of_lt_of_le hT₁_min hT₁_low)
  let R : ℝ := Real.sqrt (T₁ ^ 2 + C₁ ^ 2)
  have hR_ge : T₁_min ≤ R := by
    calc T₁_min ≤ |T₁| := hT₁_low
      _ = Real.sqrt (T₁ ^ 2) := (Real.sqrt_sq_eq_abs T₁).symm
      _ ≤ Real.sqrt (T₁ ^ 2 + C₁ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg C₁])
  have hR_pos : 0 < R := lt_of_lt_of_le hT₁_min hR_ge
  have hR_sq : R ^ 2 = T₁ ^ 2 + C₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hR_le : R ≤ 2 * B := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : T₁ ^ 2 ≤ B ^ 2 := by nlinarith [sq_abs T₁, abs_nonneg T₁]
    have h2 : C₁ ^ 2 ≤ B ^ 2 := by nlinarith [sq_abs C₁, abs_nonneg C₁]
    nlinarith [sq_nonneg B]
  let s : ℝ := if 0 < T₁ then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hs_T₁ : s * T₁ = |T₁| := by
    dsimp only [s]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_nonpos (not_lt.mp h)]
  let α₀ : ℝ := Real.arctan (C₁ / T₁)
  have hsqrt_id : Real.sqrt (1 + (C₁ / T₁) ^ 2) = R / |T₁| := by
    have h1 : 1 + (C₁ / T₁) ^ 2 = (T₁ ^ 2 + C₁ ^ 2) / T₁ ^ 2 := by field_simp [hT₁_ne]
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]
  have hsin_α₀ : Real.sin α₀ = s * C₁ / R := by
    dsimp only [α₀]; rw [Real.sin_arctan, hsqrt_id]
    have h1 : C₁ / T₁ / (R / |T₁|) = C₁ * |T₁| / (T₁ * R) := by
      field_simp [hT₁_ne, hR_pos.ne']
    rw [h1, ← hs_T₁]; field_simp [hT₁_ne, hR_pos.ne']
  have hcos_α₀ : Real.cos α₀ = s * T₁ / R := by
    dsimp only [α₀]; rw [Real.cos_arctan, hsqrt_id, ← hs_T₁]
    field_simp [hT₁_ne, hR_pos.ne']
  have horth1 : T₁ * Real.sin α₀ - C₁ * Real.cos α₀ = 0 := by rw [hsin_α₀, hcos_α₀]; ring
  have horth2 : T₁ * Real.cos α₀ + C₁ * Real.sin α₀ = s * R := by
    rw [hsin_α₀, hcos_α₀]
    have h1 : T₁ * (s * T₁ / R) + C₁ * (s * C₁ / R) = s * (T₁ ^ 2 + C₁ ^ 2) / R := by ring
    rw [h1, ← hR_sq]; field_simp [hR_pos.ne']
  let δ : ℝ := (M * T₁ - C₁ * T₂) / (R ^ 2 * μ)
  have hδ_bound : |δ| ≤ 2 * B ^ 2 / (T₁_min ^ 2 * |μ|) := by
    dsimp only [δ]; rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hR_pos)]
    have hnum : |M * T₁ - C₁ * T₂| ≤ 2 * B ^ 2 := by
      calc |M * T₁ - C₁ * T₂| ≤ |M * T₁| + |C₁ * T₂| := abs_sub _ _
        _ = |M| * |T₁| + |C₁| * |T₂| := by rw [abs_mul, abs_mul]
        _ ≤ B * B + B * B := add_le_add
            (mul_le_mul hMB hT₁B (abs_nonneg _) hB_pos.le)
            (mul_le_mul hC₁B hT₂B (abs_nonneg _) hB_pos.le)
        _ = 2 * B ^ 2 := by ring
    have hden_le : T₁_min ^ 2 * |μ| ≤ R ^ 2 * |μ| :=
      mul_le_mul_of_nonneg_right (by nlinarith [hR_ge]) hμ_pos.le
    exact div_le_div₀ (by positivity) hnum (by positivity) hden_le
  have hδ_le_quarter : |δ| ≤ 1 / 4 := by
    have h1 : 8 * B ^ 2 / T₁_min ^ 2 ≤ |μ| :=
      le_trans (le_trans (le_max_left _ _) (by dsimp only [R₀]; linarith)) hμ_ge_R₀
    have h2 : 8 * B ^ 2 ≤ T₁_min ^ 2 * |μ| := by
      have h := (div_le_iff₀ (sq_pos_of_pos hT₁_min)).mp h1; linarith
    have h3 : 2 * B ^ 2 / (T₁_min ^ 2 * |μ|) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact le_trans hδ_bound h3
  have hδ_le_one : |δ| ≤ 1 := by linarith
  let g : ℝ → ℝ := fun ψ ↦ (-1 : ℝ) ^ j * (Real.sin ψ * (T₁ + T₂ / μ) - Real.cos ψ * (C₁ + M / μ))
  have hg_id : ∀ ϑ : ℝ, g ((j : ℝ) * Real.pi + α₀ + ϑ) =
      s * R * Real.sin ϑ + (1 / μ) * (Real.sin (α₀ + ϑ) * T₂ - Real.cos (α₀ + ϑ) * M) := by
    intro ϑ; dsimp only [g]
    have harg : (j : ℝ) * Real.pi + α₀ + ϑ = (α₀ + ϑ) + (j : ℝ) * Real.pi := by ring
    rw [harg, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi]
    have hneg_sq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_zpow]; norm_num
    have hmul : (-1 : ℝ) ^ j * (((-1 : ℝ) ^ j * Real.sin (α₀ + ϑ)) * (T₁ + T₂ / μ) -
        ((-1 : ℝ) ^ j * Real.cos (α₀ + ϑ)) * (C₁ + M / μ)) =
        Real.sin (α₀ + ϑ) * (T₁ + T₂ / μ) - Real.cos (α₀ + ϑ) * (C₁ + M / μ) := by
      calc _ = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) *
              (Real.sin (α₀ + ϑ) * (T₁ + T₂ / μ) - Real.cos (α₀ + ϑ) * (C₁ + M / μ)) := by ring
        _ = _ := by rw [hneg_sq, one_mul]
    rw [hmul]
    have hlead : Real.sin (α₀ + ϑ) * T₁ - Real.cos (α₀ + ϑ) * C₁ = s * R * Real.sin ϑ := by
      rw [Real.sin_add, Real.cos_add]
      linear_combination Real.cos ϑ * horth1 + Real.sin ϑ * horth2
    linear_combination hlead
  let φ₁ : ℝ := (j : ℝ) * Real.pi + α₀ + δ
  have hg_φ₁ : |g φ₁| ≤ ε / |μ| := by
    have h1 : g φ₁ = s * R * (Real.sin δ - δ) +
        (1 / μ) * ((T₂ * Real.sin α₀ - M * Real.cos α₀) * (Real.cos δ - 1) +
          (T₂ * Real.cos α₀ + M * Real.sin α₀) * Real.sin δ) := by
      rw [hg_id δ]
      have hcancel : s * R * δ + (1 / μ) * (T₂ * Real.sin α₀ - M * Real.cos α₀) = 0 := by
        dsimp only [δ]; rw [hsin_α₀, hcos_α₀]
        have ha : s * R * ((M * T₁ - C₁ * T₂) / (R ^ 2 * μ)) =
            s * (M * T₁ - C₁ * T₂) / (R * μ) := by field_simp [hR_pos.ne', hμ_ne]
        have hb : (1 / μ) * (T₂ * (s * C₁ / R) - M * (s * T₁ / R)) =
            -(s * (M * T₁ - C₁ * T₂) / (R * μ)) := by field_simp [hR_pos.ne', hμ_ne]; ring
        linarith
      rw [Real.sin_add, Real.cos_add]; linear_combination hcancel
    have hsin_α₀_b : |Real.sin α₀| ≤ 1 := Real.abs_sin_le_one _
    have hcos_α₀_b : |Real.cos α₀| ≤ 1 := Real.abs_cos_le_one _
    have ht1 : |s * R * (Real.sin δ - δ)| ≤ (8 * B ^ 5 / T₁_min ^ 4) / |μ| ^ 2 := by
      rw [abs_mul, abs_mul, hs_abs, one_mul, abs_of_pos hR_pos]
      have hδ2 : |δ| ^ 2 ≤ (2 * B ^ 2 / (T₁_min ^ 2 * |μ|)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hδ_bound 2
      calc R * |Real.sin δ - δ| ≤ (2 * B) * δ ^ 2 :=
            mul_le_mul hR_le (sin_sub_id_real_bound hδ_le_one) (abs_nonneg _) (by positivity)
        _ = (2 * B) * |δ| ^ 2 := by rw [sq_abs]
        _ ≤ (2 * B) * (2 * B ^ 2 / (T₁_min ^ 2 * |μ|)) ^ 2 :=
            mul_le_mul_of_nonneg_left hδ2 (by positivity)
        _ = (8 * B ^ 5 / T₁_min ^ 4) / |μ| ^ 2 := by ring
    have ht2 : |(1 / μ) * ((T₂ * Real.sin α₀ - M * Real.cos α₀) * (Real.cos δ - 1))| ≤
        (8 * B ^ 5 / T₁_min ^ 4) / |μ| ^ 2 := by
      rw [abs_mul, abs_mul, one_div, abs_inv]
      have hlin : |T₂ * Real.sin α₀ - M * Real.cos α₀| ≤ 2 * B := by
        calc _ ≤ |T₂| * |Real.sin α₀| + |M| * |Real.cos α₀| := by
              rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
          _ ≤ B * 1 + B * 1 := add_le_add
              (mul_le_mul hT₂B hsin_α₀_b (abs_nonneg _) hB_pos.le)
              (mul_le_mul hMB hcos_α₀_b (abs_nonneg _) hB_pos.le)
          _ = 2 * B := by ring
      have hδ2 : |δ| ^ 2 ≤ (2 * B ^ 2 / (T₁_min ^ 2 * |μ|)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hδ_bound 2
      have hcos_b : |Real.cos δ - 1| ≤ |δ| ^ 2 := by
        rw [sq_abs]; exact cos_sub_one_real_bound
      have h2Bδ : 2 * B * |δ| ^ 2 ≤ (8 * B ^ 5 / T₁_min ^ 4) / |μ| ^ 2 := by
        calc 2 * B * |δ| ^ 2 ≤ 2 * B * (2 * B ^ 2 / (T₁_min ^ 2 * |μ|)) ^ 2 :=
              mul_le_mul_of_nonneg_left hδ2 (by positivity)
          _ = (8 * B ^ 5 / T₁_min ^ 4) / |μ| ^ 2 := by ring
      have hinv1 : |μ|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ_ge1
      calc |μ|⁻¹ * (|T₂ * Real.sin α₀ - M * Real.cos α₀| * |Real.cos δ - 1|)
          ≤ |μ|⁻¹ * ((2 * B) * |δ| ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hlin hcos_b (abs_nonneg _) (by positivity)
        _ ≤ 1 * ((8 * B ^ 5 / T₁_min ^ 4) / |μ| ^ 2) :=
            mul_le_mul hinv1 h2Bδ (by positivity) zero_le_one
        _ = (8 * B ^ 5 / T₁_min ^ 4) / |μ| ^ 2 := one_mul _
    have ht3 : |(1 / μ) * ((T₂ * Real.cos α₀ + M * Real.sin α₀) * Real.sin δ)| ≤
        (4 * B ^ 3 / T₁_min ^ 2) / |μ| ^ 2 := by
      rw [abs_mul, abs_mul, one_div, abs_inv]
      have hlin : |T₂ * Real.cos α₀ + M * Real.sin α₀| ≤ 2 * B := by
        calc _ ≤ |T₂| * |Real.cos α₀| + |M| * |Real.sin α₀| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ B * 1 + B * 1 := add_le_add
              (mul_le_mul hT₂B hcos_α₀_b (abs_nonneg _) hB_pos.le)
              (mul_le_mul hMB hsin_α₀_b (abs_nonneg _) hB_pos.le)
          _ = 2 * B := by ring
      calc |μ|⁻¹ * (|T₂ * Real.cos α₀ + M * Real.sin α₀| * |Real.sin δ|)
          ≤ |μ|⁻¹ * ((2 * B) * |δ|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hlin Real.abs_sin_le_abs (abs_nonneg _) (by positivity)) (by positivity)
        _ ≤ |μ|⁻¹ * ((2 * B) * (2 * B ^ 2 / (T₁_min ^ 2 * |μ|))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hδ_bound (by positivity)) (by positivity)
        _ = (4 * B ^ 3 / T₁_min ^ 2) / |μ| ^ 2 := by ring
    have hcrem_le : C_rem ≤ ε * |μ| := by
      have h0 : C_rem ≤ R₀ := by
        dsimp only [R₀]
        linarith [le_trans (le_max_left C_rem (4 * Real.pi * B / T₁_min))
          (le_max_right (8 * B ^ 2 / T₁_min ^ 2) _)]
      have hdiv_le : C_rem / ε ≤ R₀ / ε := div_le_div_of_nonneg_right h0 hε.le
      have hm1 : C_rem ≤ |μ| * ε := (div_le_iff₀ hε).mp (le_trans hdiv_le hμ_ge)
      linarith
    have hsum_rem : (8 * B ^ 5 / T₁_min ^ 4) / |μ| ^ 2 + (8 * B ^ 5 / T₁_min ^ 4) / |μ| ^ 2 +
        (4 * B ^ 3 / T₁_min ^ 2) / |μ| ^ 2 = C_rem / |μ| ^ 2 := by
      dsimp only [C_rem]; ring
    have hsplit : |(1 / μ) * ((T₂ * Real.sin α₀ - M * Real.cos α₀) * (Real.cos δ - 1) +
        (T₂ * Real.cos α₀ + M * Real.sin α₀) * Real.sin δ)| ≤
        |(1 / μ) * ((T₂ * Real.sin α₀ - M * Real.cos α₀) * (Real.cos δ - 1))| +
        |(1 / μ) * ((T₂ * Real.cos α₀ + M * Real.sin α₀) * Real.sin δ)| := by
      rw [mul_add]; exact abs_add_le _ _
    have hμ_sq_eq : ε * |μ| / |μ| ^ 2 = ε / |μ| := by field_simp [hμ_ne]
    rw [h1]
    calc _ ≤ |s * R * (Real.sin δ - δ)| +
            |(1 / μ) * ((T₂ * Real.sin α₀ - M * Real.cos α₀) * (Real.cos δ - 1) +
              (T₂ * Real.cos α₀ + M * Real.sin α₀) * Real.sin δ)| := abs_add_le _ _
      _ ≤ |s * R * (Real.sin δ - δ)| +
            (|(1 / μ) * ((T₂ * Real.sin α₀ - M * Real.cos α₀) * (Real.cos δ - 1))| +
              |(1 / μ) * ((T₂ * Real.cos α₀ + M * Real.sin α₀) * Real.sin δ)|) := by
          gcongr
      _ ≤ C_rem / |μ| ^ 2 := by linarith [ht1, ht2, ht3, hsum_rem]
      _ ≤ (ε * |μ|) / |μ| ^ 2 := div_le_div_of_nonneg_right hcrem_le (sq_nonneg _)
      _ = ε / |μ| := hμ_sq_eq
  have hg_φ : |g φ| ≤ ε / |μ| := by
    dsimp only [g]; rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]; exact hF_eq
  let θ₀ : ℝ := φ - ((j : ℝ) * Real.pi + α₀)
  have hφ_eq : φ = (j : ℝ) * Real.pi + α₀ + θ₀ := by dsimp only [θ₀]; ring
  have hdiff_id : s * R * (Real.sin θ₀ - Real.sin δ) =
      (g φ - g φ₁) - (1 / μ) * ((Real.sin (α₀ + θ₀) - Real.sin (α₀ + δ)) * T₂ -
        (Real.cos (α₀ + θ₀) - Real.cos (α₀ + δ)) * M) := by
    have h1 := hg_id θ₀; rw [← hφ_eq] at h1
    have h2 := hg_id δ
    dsimp only [φ₁] at h2 ⊢; linarith
  have hub : R * |Real.sin θ₀ - Real.sin δ| ≤ 2 * ε / |μ| + (2 * B / |μ|) * |θ₀ - δ| := by
    have lhs_eq : |s * R * (Real.sin θ₀ - Real.sin δ)| = R * |Real.sin θ₀ - Real.sin δ| := by
      rw [abs_mul, abs_mul, hs_abs, one_mul, abs_of_pos hR_pos]
    rw [← lhs_eq, hdiff_id]
    have hlip : |(1 / μ) * ((Real.sin (α₀ + θ₀) - Real.sin (α₀ + δ)) * T₂ -
        (Real.cos (α₀ + θ₀) - Real.cos (α₀ + δ)) * M)| ≤ (2 * B / |μ|) * |θ₀ - δ| := by
      rw [abs_mul, one_div, abs_inv]
      have hs_lip : |Real.sin (α₀ + θ₀) - Real.sin (α₀ + δ)| ≤ |θ₀ - δ| := by
        simpa [add_sub_add_left_eq_sub] using Real.abs_sin_sub_sin_le (α₀ + θ₀) (α₀ + δ)
      have hc_lip : |Real.cos (α₀ + θ₀) - Real.cos (α₀ + δ)| ≤ |θ₀ - δ| := by
        simpa [add_sub_add_left_eq_sub] using Real.abs_cos_sub_cos_le (α₀ + θ₀) (α₀ + δ)
      have hmid : |(Real.sin (α₀ + θ₀) - Real.sin (α₀ + δ)) * T₂ -
            (Real.cos (α₀ + θ₀) - Real.cos (α₀ + δ)) * M| ≤ |θ₀ - δ| * B + |θ₀ - δ| * B := by
        calc _ ≤ |Real.sin (α₀ + θ₀) - Real.sin (α₀ + δ)| * |T₂| +
                |Real.cos (α₀ + θ₀) - Real.cos (α₀ + δ)| * |M| := by
              rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
          _ ≤ |θ₀ - δ| * B + |θ₀ - δ| * B := add_le_add
              (mul_le_mul hs_lip hT₂B (abs_nonneg _) (abs_nonneg _))
              (mul_le_mul hc_lip hMB (abs_nonneg _) (abs_nonneg _))
      calc |μ|⁻¹ * |(Real.sin (α₀ + θ₀) - Real.sin (α₀ + δ)) * T₂ -
              (Real.cos (α₀ + θ₀) - Real.cos (α₀ + δ)) * M|
          ≤ |μ|⁻¹ * (|θ₀ - δ| * B + |θ₀ - δ| * B) :=
            mul_le_mul_of_nonneg_left hmid (inv_nonneg.mpr (abs_nonneg _))
        _ = (2 * B / |μ|) * |θ₀ - δ| := by ring
    have hadd_g : |g φ - g φ₁| ≤ 2 * ε / |μ| := by
      have h2 : 2 * (ε / |μ|) = 2 * ε / |μ| := by ring
      linarith [abs_sub (g φ) (g φ₁), hg_φ, hg_φ₁, h2]
    calc _ ≤ |g φ - g φ₁| + |(1 / μ) * ((Real.sin (α₀ + θ₀) - Real.sin (α₀ + δ)) * T₂ -
            (Real.cos (α₀ + θ₀) - Real.cos (α₀ + δ)) * M)| := abs_sub _ _
      _ ≤ 2 * ε / |μ| + (2 * B / |μ|) * |θ₀ - δ| := add_le_add hadd_g hlip
  have hlb : (T₁_min / Real.pi) * |θ₀ - δ| ≤ R * |Real.sin θ₀ - Real.sin δ| := by
    rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
    have hθ₀_b : |θ₀| ≤ Real.pi / 2 := hφ_loc
    have hhalf1 : |(θ₀ - δ) / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_two]
      have h1 : |θ₀ - δ| ≤ |θ₀| + |δ| := abs_sub _ _
      linarith [Real.pi_gt_three]
    have hsin_low : (2 / Real.pi) * |(θ₀ - δ) / 2| ≤ |Real.sin ((θ₀ - δ) / 2)| :=
      abs_sin_ge_two_div_pi hhalf1
    have hhalf2_nn : 0 ≤ |(θ₀ + δ) / 2| := abs_nonneg _
    have hhalf2_le : |(θ₀ + δ) / 2| ≤ Real.pi / 3 := by
      rw [abs_div, abs_two]
      have h1 : |θ₀ + δ| ≤ |θ₀| + |δ| := abs_add_le _ _
      linarith [Real.pi_gt_three]
    have hcos_low : 1 / 2 ≤ Real.cos ((θ₀ + δ) / 2) := by
      rw [← Real.cos_pi_div_three, ← Real.cos_abs ((θ₀ + δ) / 2)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hhalf2_nn (by linarith [Real.pi_pos]) hhalf2_le
    have hcos_abs_low : 1 / 2 ≤ |Real.cos ((θ₀ + δ) / 2)| :=
      le_trans hcos_low (le_abs_self _)
    have hprod : (1 / Real.pi) * |θ₀ - δ| ≤
        2 * |Real.sin ((θ₀ - δ) / 2)| * |Real.cos ((θ₀ + δ) / 2)| := by
      have h2s : (1 / Real.pi) * |θ₀ - δ| ≤ |Real.sin ((θ₀ - δ) / 2)| := by
        have h1 : |(θ₀ - δ) / 2| = |θ₀ - δ| / 2 := by rw [abs_div, abs_two]
        rw [h1] at hsin_low
        have h2 : (2 / Real.pi) * (|θ₀ - δ| / 2) = (1 / Real.pi) * |θ₀ - δ| := by ring
        linarith
      have h2c : 1 ≤ 2 * |Real.cos ((θ₀ + δ) / 2)| := by linarith
      calc (1 / Real.pi) * |θ₀ - δ| = ((1 / Real.pi) * |θ₀ - δ|) * 1 := by ring
        _ ≤ |Real.sin ((θ₀ - δ) / 2)| * (2 * |Real.cos ((θ₀ + δ) / 2)|) :=
            mul_le_mul h2s h2c zero_le_one (abs_nonneg _)
        _ = 2 * |Real.sin ((θ₀ - δ) / 2)| * |Real.cos ((θ₀ + δ) / 2)| := by ring
    have hmul_prod : T₁_min * ((1 / Real.pi) * |θ₀ - δ|) ≤
        R * (2 * |Real.sin ((θ₀ - δ) / 2)| * |Real.cos ((θ₀ + δ) / 2)|) :=
      mul_le_mul hR_ge hprod (by positivity) hR_pos.le
    calc (T₁_min / Real.pi) * |θ₀ - δ| = T₁_min * ((1 / Real.pi) * |θ₀ - δ|) := by ring
      _ ≤ R * (2 * |Real.sin ((θ₀ - δ) / 2)| * |Real.cos ((θ₀ + δ) / 2)|) := hmul_prod
  have hB_le : 2 * B / |μ| ≤ T₁_min / (2 * Real.pi) := by
    have h1 : 4 * Real.pi * B / T₁_min ≤ |μ| :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (by dsimp only [R₀]; linarith) hμ_ge_R₀)
    have h2 : 4 * Real.pi * B ≤ |μ| * T₁_min := (div_le_iff₀ hT₁_min).mp h1
    rw [div_le_div_iff₀ hμ_pos (by positivity)]
    have hmul : (2 * B) * (2 * Real.pi) = 4 * Real.pi * B := by ring
    have hmul2 : T₁_min * |μ| = |μ| * T₁_min := mul_comm _ _
    linarith [hmul, hmul2, h2]
  have hθ_sub : |θ₀ - δ| = |φ - ((j : ℝ) * Real.pi + α₀ + δ)| := by
    dsimp only [θ₀]; ring_nf
  have hδ_eq' : (M * T₁ - C₁ * T₂) / ((T₁ ^ 2 + C₁ ^ 2) * μ) = δ := by
    dsimp only [δ]; rw [← hR_sq]
  rw [hδ_eq', ← hθ_sub]
  have hlin : (T₁_min / (2 * Real.pi)) * |θ₀ - δ| ≤ 2 * ε / |μ| := by
    have hmul : (2 * B / |μ|) * |θ₀ - δ| ≤ (T₁_min / (2 * Real.pi)) * |θ₀ - δ| :=
      mul_le_mul_of_nonneg_right hB_le (abs_nonneg _)
    have hsub_half : T₁_min / Real.pi - T₁_min / (2 * Real.pi) = T₁_min / (2 * Real.pi) := by
      field_simp [Real.pi_ne_zero]; ring
    calc (T₁_min / (2 * Real.pi)) * |θ₀ - δ|
        = (T₁_min / Real.pi) * |θ₀ - δ| - (T₁_min / (2 * Real.pi)) * |θ₀ - δ| := by
          rw [← sub_mul, hsub_half]
      _ ≤ R * |Real.sin θ₀ - Real.sin δ| - (2 * B / |μ|) * |θ₀ - δ| :=
          sub_le_sub hlb hmul
      _ ≤ 2 * ε / |μ| := by linarith [hub]
  have hdenom_pos : 0 < T₁_min / (2 * Real.pi) := by positivity
  have hdiv : |θ₀ - δ| ≤ (2 * ε / |μ|) / (T₁_min / (2 * Real.pi)) :=
    (le_div_iff₀ hdenom_pos).mpr (by rw [mul_comm]; exact hlin)
  have hC₀_eq : (2 * ε / |μ|) / (T₁_min / (2 * Real.pi)) = C₀ * ε / |μ| := by
    dsimp only [C₀]; field_simp [hT₁_min.ne', hμ_ne]; ring
  exact hdiv.trans_eq hC₀_eq

/-! ### Second-Order Eigenvalue Shift Asymptotic -/

/-- Second-order asymptotic for real eigenvalues $\mu_n$ near $\mu_n^0$:
$n\pi(\mu_n - \mu_n^0) \to \text{eigenvalueShiftLimit}(L, n)$ as $n \to \infty$. -/
theorem eigenvalue_second_order_asymp (L : DiscontinuousDiracProblem)
    {N₀ : ℕ} {C_eig : ℝ} (hC_eig : 0 ≤ C_eig) {μ : ℕ → ℝ}
    (hμ_eig : ∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
      |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, N₀ ≤ N ∧ ∀ n ≥ N,
      |(n : ℝ) * Real.pi * (μ n - unperturbedEigenvalue L n) -
        eigenvalueShiftLimit L n| ≤ ε := by
  intro ε hε
  have hγ := abs_gammaParam_lt_one L
  have hsq_pos : 0 < 1 - gammaParam L ^ 2 := by nlinarith [abs_lt.mp hγ]
  have hcos_γ : Real.cos (Real.arcsin (gammaParam L)) = Real.sqrt (1 - gammaParam L ^ 2) :=
    Real.cos_arcsin (gammaParam L)
  have hdenom_pos : 0 < sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2) :=
    mul_pos (sigmaPlus_pos L.hσ) (Real.sqrt_pos.mpr hsq_pos)
  let B_const : ℝ := |L.β - L.θ| / Real.pi + 1 + C_eig
  let C_rem : ℝ := 2 * sigmaPlus L.σ * (Real.pi * C_eig) ^ 2 +
    (2 * sigmaPlus L.σ * |L.m| * (Real.pi * C_eig) +
      sigmaPlus L.σ * L.m ^ 2 * Real.pi * (Real.pi * C_eig) +
      (sigmaPlus L.σ * |L.m| + |sigmaMinus L.σ| * |L.m| + sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) *
        (2 * B_const))
  let ε₁ : ℝ := min 1 (ε * (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) / (4 * Real.pi))
  obtain ⟨R₁, hR₁, hΔ_asymp⟩ := characteristicFunction_asymp L ε₁ (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (max (N₀ : ℝ) (R₁ + 2 * B_const + 2))
    (max (Real.pi * C_eig + 2)
      (4 * C_rem / (ε * (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2))) + 2)))
  refine ⟨N₁, ?_, ?_⟩
  · have : (N₀ : ℝ) < (N₁ : ℝ) := lt_of_le_of_lt
      (le_trans (le_max_left _ _) (le_max_left _ _)) hN₁
    exact Nat.cast_le.mp this.le
  · intro n hn
    have hn_gt : max (max (N₀ : ℝ) (R₁ + 2 * B_const + 2))
        (max (Real.pi * C_eig + 2)
          (4 * C_rem / (ε * (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2))) + 2)) < (n : ℝ) :=
      lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hn)
    have hnN₀ : N₀ ≤ n := Nat.cast_le.mp
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_gt.le)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have h0 : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg _
      have h1 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN₀
      have h2 : R₁ + 2 * B_const + 2 ≤ (n : ℝ) :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_gt.le
      have hB0 : 0 ≤ B_const := by dsimp only [B_const]; positivity
      linarith
    obtain ⟨heig, hdist⟩ := hμ_eig n hnN₀
    have hΔ0 : characteristicFunction L (μ n : ℂ) = 0 :=
      (characteristicFunction_eq_zero_iff_isEigenvalue L (μ n : ℂ)).mpr heig
    let μ₀ : ℝ := unperturbedEigenvalue L n
    have hμ₀_b : |μ₀ - (n : ℝ)| ≤ B_const := by
      dsimp only [μ₀, B_const]
      have h1 : |-(L.β - L.θ) / Real.pi + (-1 : ℝ) ^ n / Real.pi * Real.arcsin (gammaParam L)| ≤
          |L.β - L.θ| / Real.pi + 1 := by
        have ha : |-(L.β - L.θ) / Real.pi| = |L.β - L.θ| / Real.pi := by
          rw [abs_div, abs_neg, abs_of_pos Real.pi_pos]
        have hb : |(-1 : ℝ) ^ n / Real.pi * Real.arcsin (gammaParam L)| ≤ 1 := by
          rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos Real.pi_pos, one_div]
          have harc : |Real.arcsin (gammaParam L)| ≤ Real.pi / 2 :=
            abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
          nlinarith [Real.pi_pos, inv_mul_cancel₀ Real.pi_pos.ne']
        calc _ ≤ |-(L.β - L.θ) / Real.pi| +
                |(-1 : ℝ) ^ n / Real.pi * Real.arcsin (gammaParam L)| := abs_add_le _ _
          _ ≤ _ := by linarith
      have heq' : unperturbedEigenvalue L n - (n : ℝ) =
          -(L.β - L.θ) / Real.pi + (-1 : ℝ) ^ n / Real.pi * Real.arcsin (gammaParam L) := by
        rw [unperturbedEigenvalue_def]; norm_cast; ring
      rw [heq']; exact le_trans h1 (by linarith)
    have hμ_sub_n : |μ n - (n : ℝ)| ≤ B_const := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        have h2 : Real.pi * C_eig + 2 ≤ (n : ℝ) :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_gt.le
        have hpiC : 0 ≤ Real.pi * C_eig := mul_nonneg Real.pi_pos.le hC_eig
        linarith
      have h2 : |μ n - μ₀| ≤ C_eig := by
        calc |μ n - μ₀| ≤ C_eig / (n : ℝ) := hdist
          _ ≤ C_eig / 1 := div_le_div_of_nonneg_left hC_eig zero_lt_one hn1
          _ = C_eig := div_one _
      calc |μ n - (n : ℝ)| ≤ |μ n - μ₀| + |μ₀ - (n : ℝ)| := abs_sub_le _ _ _
        _ ≤ C_eig + (|L.β - L.θ| / Real.pi + 1) := by
            have h0 : |μ₀ - (n : ℝ)| ≤ |L.β - L.θ| / Real.pi + 1 := by
              dsimp only [μ₀]; rw [unperturbedEigenvalue_def]
              have ha : |-(L.β - L.θ) / Real.pi| = |L.β - L.θ| / Real.pi := by
                rw [abs_div, abs_neg, abs_of_pos Real.pi_pos]
              have hb : |(-1 : ℝ) ^ n / Real.pi * Real.arcsin (gammaParam L)| ≤ 1 := by
                rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
                  abs_of_pos Real.pi_pos, one_div]
                have harc : |Real.arcsin (gammaParam L)| ≤ Real.pi / 2 :=
                  abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
                nlinarith [Real.pi_pos, inv_mul_cancel₀ Real.pi_pos.ne']
              have heq' : ((n : ℤ) : ℝ) - (L.β - L.θ) / Real.pi +
                  (-1 : ℝ) ^ (n : ℤ) / Real.pi * Real.arcsin (gammaParam L) - (n : ℝ) =
                  -(L.β - L.θ) / Real.pi +
                  (-1 : ℝ) ^ n / Real.pi * Real.arcsin (gammaParam L) := by
                norm_cast; ring
              rw [heq']; exact le_trans (abs_add_le _ _) (by linarith)
            linarith
        _ = B_const := by dsimp only [B_const]; ring
    have hμ_ge_R₁ : R₁ ≤ ‖(μ n : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h1 : R₁ + 2 * B_const + 2 ≤ (n : ℝ) :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_gt.le
      have h2 : (n : ℝ) - B_const ≤ |μ n| := by
        have := abs_sub_abs_le_abs_sub (n : ℝ) (μ n)
        rw [abs_of_pos hn_pos, abs_sub_comm] at this; linarith
      have hB0 : 0 ≤ B_const := by dsimp only [B_const]; positivity
      linarith
    have hμ_ge_half_n : (n : ℝ) / 2 ≤ |μ n| := by
      have h1 : R₁ + 2 * B_const + 2 ≤ (n : ℝ) :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_gt.le
      have h2 : (n : ℝ) - B_const ≤ |μ n| := by
        have := abs_sub_abs_le_abs_sub (n : ℝ) (μ n)
        rw [abs_of_pos hn_pos, abs_sub_comm] at this; linarith
      have : 0 ≤ R₁ := hR₁.le
      linarith
    have hμ_ne : μ n ≠ 0 := abs_pos.mp (by linarith)
    have hΔ_re : |(characteristicFunctionAsymp L (μ n : ℂ)).re| ≤ ε₁ * Real.pi / |μ n| := by
      have hb := hΔ_asymp (μ n : ℂ) hμ_ge_R₁
      rw [hΔ0, zero_sub, norm_neg] at hb
      simp only [Complex.ofReal_im, abs_zero, zero_mul, Real.exp_zero, one_div,
        Complex.norm_real, Real.norm_eq_abs] at hb
      calc |(characteristicFunctionAsymp L (μ n : ℂ)).re|
          ≤ ‖characteristicFunctionAsymp L (μ n : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ ε₁ * |μ n|⁻¹ := hb
        _ ≤ ε₁ * Real.pi / |μ n| := by
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_right (by positivity) (by linarith [Real.pi_gt_three]))
              (inv_nonneg.mpr (abs_nonneg _))
    let δ : ℝ := (μ n - μ₀) * Real.pi
    have hδ_b : |δ| ≤ Real.pi * C_eig / (n : ℝ) := by
      dsimp only [δ]; rw [abs_mul, abs_of_pos Real.pi_pos]
      calc |μ n - μ₀| * Real.pi ≤ (C_eig / (n : ℝ)) * Real.pi :=
            mul_le_mul_of_nonneg_right hdist Real.pi_pos.le
        _ = Real.pi * C_eig / (n : ℝ) := by ring
    have hδ_le1 : |δ| ≤ 1 := by
      have h1 : Real.pi * C_eig + 2 ≤ (n : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_gt.le
      calc |δ| ≤ Real.pi * C_eig / (n : ℝ) := hδ_b
        _ ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
    let φ₀ : ℝ := (-1 : ℝ) ^ n * Real.arcsin (gammaParam L)
    have hcos_φ₀ : Real.cos φ₀ = Real.sqrt (1 - gammaParam L ^ 2) := by
      dsimp only [φ₀]
      rcases Nat.even_or_odd n with he | ho
      · rw [he.neg_one_pow, one_mul, hcos_γ]
      · rw [ho.neg_one_pow, neg_one_mul, Real.cos_neg, hcos_γ]
    have hΔ₀_vanish : sigmaPlus L.σ * ((-1 : ℝ) ^ n * Real.sin φ₀) +
        sigmaMinus L.σ * Real.sin (2 * rho L.V (Real.pi / 2) + L.θ + L.β) = 0 := by
      have h0 := congrArg Complex.re (auxCharacteristicFunction_unperturbedEigenvalue L n)
      rw [auxCharacteristicFunction_def] at h0
      have hp : unperturbedEigenvalue L n * Real.pi - L.θ + L.β =
          φ₀ + (n : ℝ) * Real.pi := by
        have := unperturbedEigenvalue_phase L (n : ℤ)
        have h1 : (n : ℝ) * Real.pi + φ₀ = φ₀ + (n : ℝ) * Real.pi := add_comm _ _
        simpa [φ₀, h1] using this
      simp only [← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_mul,
        ← Complex.ofReal_sin, Complex.ofReal_re, hp, Real.sin_add_nat_mul_pi] at h0
      exact h0
    have harg_μ : μ n * Real.pi - L.θ + L.β = (n : ℝ) * Real.pi + (φ₀ + δ) := by
      have hp : μ₀ * Real.pi - L.θ + L.β = (n : ℝ) * Real.pi + φ₀ := by
        have := unperturbedEigenvalue_phase L (n : ℤ)
        simpa [μ₀, φ₀] using this
      dsimp only [δ]; linarith
    let K : ℝ := sigmaPlus L.σ * L.m * Real.cos (L.θ + L.β) *
        Real.sin (L.θ - L.β + φ₀) +
      (-1 : ℝ) ^ n * sigmaMinus L.σ * L.m * Real.cos (L.β - L.θ) *
        Real.sin (2 * rho L.V (Real.pi / 2)) +
      sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 * Real.cos (Real.arcsin (gammaParam L))
    have hneg_sq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hΔ_re_eq : (characteristicFunctionAsymp L (μ n : ℂ)).re =
        sigmaPlus L.σ * Real.sin (μ n * Real.pi - L.θ + L.β) +
          sigmaMinus L.σ * Real.sin (2 * rho L.V (Real.pi / 2) + L.θ + L.β) -
          (sigmaPlus L.σ * L.m / μ n) * Real.cos (L.θ + L.β) * Real.sin (μ n * Real.pi) -
          (sigmaMinus L.σ * L.m / μ n) * Real.cos (L.β - L.θ) *
            Real.sin (2 * rho L.V (Real.pi / 2)) -
          (sigmaPlus L.σ * L.m ^ 2 * Real.pi / (2 * μ n)) *
            Real.cos (μ n * Real.pi - L.θ + L.β) := by
      rw [characteristicFunctionAsymp_def]
      simp only [← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_mul,
        ← Complex.ofReal_div, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
      norm_cast
    have hlead_eq : sigmaPlus L.σ * Real.sin (μ n * Real.pi - L.θ + L.β) +
        sigmaMinus L.σ * Real.sin (2 * rho L.V (Real.pi / 2) + L.θ + L.β) =
        (-1 : ℝ) ^ n * (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) * δ +
          sigmaPlus L.σ * (-1 : ℝ) ^ n *
            (Real.sin φ₀ * (Real.cos δ - 1) + Real.cos φ₀ * (Real.sin δ - δ)) := by
      have harg_μ' : μ n * Real.pi - L.θ + L.β = (φ₀ + δ) + (n : ℝ) * Real.pi := by
        linarith [harg_μ]
      rw [harg_μ', Real.sin_add_nat_mul_pi, Real.sin_add, hcos_φ₀]
      linear_combination hΔ₀_vanish
    have hcos_φ₀_arc : Real.cos (Real.arcsin (gammaParam L)) = Real.cos φ₀ := by
      rw [hcos_φ₀, hcos_γ]
    have hK_alg : (-1 : ℝ) ^ n * K * (1 / μ n) =
        (sigmaPlus L.σ * L.m / μ n) * Real.cos (L.θ + L.β) *
          ((-1 : ℝ) ^ n * Real.sin (L.θ - L.β + φ₀)) +
        (sigmaMinus L.σ * L.m / μ n) * Real.cos (L.β - L.θ) *
          Real.sin (2 * rho L.V (Real.pi / 2)) +
        (sigmaPlus L.σ * L.m ^ 2 * Real.pi / (2 * μ n)) * ((-1 : ℝ) ^ n * Real.cos φ₀) := by
      dsimp only [K]; rw [hcos_φ₀_arc]
      linear_combination
        ((sigmaMinus L.σ * L.m / μ n) * Real.cos (L.β - L.θ) *
          Real.sin (2 * rho L.V (Real.pi / 2))) * hneg_sq
    let err : ℝ := sigmaPlus L.σ * (-1 : ℝ) ^ n *
          (Real.sin φ₀ * (Real.cos δ - 1) + Real.cos φ₀ * (Real.sin δ - δ)) -
        (sigmaPlus L.σ * L.m / μ n) * Real.cos (L.θ + L.β) *
          (Real.sin (μ n * Real.pi) - (-1 : ℝ) ^ n * Real.sin (L.θ - L.β + φ₀)) -
        (sigmaPlus L.σ * L.m ^ 2 * Real.pi / (2 * μ n)) *
          (Real.cos (μ n * Real.pi - L.θ + L.β) - (-1 : ℝ) ^ n * Real.cos φ₀) -
        (-1 : ℝ) ^ n * K * (1 / μ n - 1 / (n : ℝ))
    have hΔ_split : (characteristicFunctionAsymp L (μ n : ℂ)).re =
        (-1 : ℝ) ^ n * ((sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) * δ - K / (n : ℝ)) +
          err := by
      dsimp only [err]
      rw [hΔ_re_eq, hlead_eq]
      have hK_sub : (-1 : ℝ) ^ n * (K / (n : ℝ)) =
          (-1 : ℝ) ^ n * K * (1 / μ n) - (-1 : ℝ) ^ n * K * (1 / μ n - 1 / (n : ℝ)) := by ring
      have hK_step : (-1 : ℝ) ^ n * (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2) * δ -
          K / (n : ℝ)) =
          (-1 : ℝ) ^ n * (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) * δ -
          (-1 : ℝ) ^ n * K * (1 / μ n) + (-1 : ℝ) ^ n * K * (1 / μ n - 1 / (n : ℝ)) := by
        rw [mul_sub, hK_sub]; ring
      rw [hK_step, hK_alg]
      ring
    have hsp_pos : 0 < sigmaPlus L.σ := sigmaPlus_pos L.hσ
    have herr1 : |sigmaPlus L.σ * (-1 : ℝ) ^ n *
        (Real.sin φ₀ * (Real.cos δ - 1) + Real.cos φ₀ * (Real.sin δ - δ))| ≤
        2 * sigmaPlus L.σ * (Real.pi * C_eig) ^ 2 / (n : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hsp_pos, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      have htri : |Real.sin φ₀ * (Real.cos δ - 1) + Real.cos φ₀ * (Real.sin δ - δ)| ≤
          2 * δ ^ 2 := by
        calc _ ≤ |Real.sin φ₀ * (Real.cos δ - 1)| + |Real.cos φ₀ * (Real.sin δ - δ)| :=
              abs_add_le _ _
          _ = |Real.sin φ₀| * |Real.cos δ - 1| + |Real.cos φ₀| * |Real.sin δ - δ| := by
              rw [abs_mul, abs_mul]
          _ ≤ 1 * δ ^ 2 + 1 * δ ^ 2 := add_le_add
              (mul_le_mul (Real.abs_sin_le_one _) cos_sub_one_real_bound (abs_nonneg _) zero_le_one)
              (mul_le_mul (Real.abs_cos_le_one _) (sin_sub_id_real_bound hδ_le1)
                (abs_nonneg _) zero_le_one)
          _ = 2 * δ ^ 2 := by ring
      have hδ_sq : δ ^ 2 ≤ (Real.pi * C_eig) ^ 2 / (n : ℝ) ^ 2 := by
        rw [← sq_abs]
        calc |δ| ^ 2 ≤ (Real.pi * C_eig / (n : ℝ)) ^ 2 := by gcongr
          _ = (Real.pi * C_eig) ^ 2 / (n : ℝ) ^ 2 := by ring
      calc sigmaPlus L.σ * |Real.sin φ₀ * (Real.cos δ - 1) + Real.cos φ₀ * (Real.sin δ - δ)|
          ≤ sigmaPlus L.σ * (2 * δ ^ 2) := mul_le_mul_of_nonneg_left htri hsp_pos.le
        _ ≤ sigmaPlus L.σ * (2 * ((Real.pi * C_eig) ^ 2 / (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_sq zero_le_two) hsp_pos.le
        _ = 2 * sigmaPlus L.σ * (Real.pi * C_eig) ^ 2 / (n : ℝ) ^ 2 := by ring
    have herr2 : |(sigmaPlus L.σ * L.m / μ n) * Real.cos (L.θ + L.β) *
        (Real.sin (μ n * Real.pi) - (-1 : ℝ) ^ n * Real.sin (L.θ - L.β + φ₀))| ≤
        2 * sigmaPlus L.σ * |L.m| * (Real.pi * C_eig) / (n : ℝ) ^ 2 := by
      have hsin_diff : |Real.sin (μ n * Real.pi) - (-1 : ℝ) ^ n * Real.sin (L.θ - L.β + φ₀)| ≤
          |δ| := by
        have harg2 : μ n * Real.pi = (L.θ - L.β + φ₀ + δ) + (n : ℝ) * Real.pi := by
          linarith [harg_μ]
        rw [harg2, Real.sin_add_nat_mul_pi, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul]
        simpa [add_sub_cancel_left] using
          Real.abs_sin_sub_sin_le (L.θ - L.β + φ₀ + δ) (L.θ - L.β + φ₀)
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos hsp_pos]
      have hinv : |μ n|⁻¹ ≤ 2 / (n : ℝ) := by
        rw [← one_div, div_le_div_iff₀ (abs_pos.mpr hμ_ne) hn_pos]; linarith
      have h1 : sigmaPlus L.σ * |L.m| / |μ n| ≤ sigmaPlus L.σ * |L.m| * (2 / (n : ℝ)) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv (mul_nonneg hsp_pos.le (abs_nonneg _))
      have h2 := le_trans hsin_diff hδ_b
      calc sigmaPlus L.σ * |L.m| / |μ n| * |Real.cos (L.θ + L.β)| *
            |Real.sin (μ n * Real.pi) - (-1 : ℝ) ^ n * Real.sin (L.θ - L.β + φ₀)|
          ≤ (sigmaPlus L.σ * |L.m| * (2 / (n : ℝ))) * 1 * (Real.pi * C_eig / (n : ℝ)) :=
            mul_le_mul (mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
              h2 (abs_nonneg _) (by positivity)
        _ = 2 * sigmaPlus L.σ * |L.m| * (Real.pi * C_eig) / (n : ℝ) ^ 2 := by ring
    have herr3 : |(sigmaPlus L.σ * L.m ^ 2 * Real.pi / (2 * μ n)) *
        (Real.cos (μ n * Real.pi - L.θ + L.β) - (-1 : ℝ) ^ n * Real.cos φ₀)| ≤
        sigmaPlus L.σ * L.m ^ 2 * Real.pi * (Real.pi * C_eig) / (n : ℝ) ^ 2 := by
      have hcos_diff : |Real.cos (μ n * Real.pi - L.θ + L.β) - (-1 : ℝ) ^ n * Real.cos φ₀| ≤
          |δ| := by
        have harg_μ' : μ n * Real.pi - L.θ + L.β = (φ₀ + δ) + (n : ℝ) * Real.pi := by
          linarith [harg_μ]
        rw [harg_μ', Real.cos_add_nat_mul_pi, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul]
        simpa [add_sub_cancel_left] using Real.abs_cos_sub_cos_le (φ₀ + δ) φ₀
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hsp_pos,
        abs_pow, sq_abs, abs_of_pos Real.pi_pos, abs_two]
      have hinv : (2 * |μ n|)⁻¹ ≤ 1 / (n : ℝ) := by
        rw [← one_div, div_le_div_iff₀ (by positivity) hn_pos]; linarith
      have h1 : sigmaPlus L.σ * L.m ^ 2 * Real.pi / (2 * |μ n|) ≤
          sigmaPlus L.σ * L.m ^ 2 * Real.pi * (1 / (n : ℝ)) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv
          (mul_nonneg (mul_nonneg hsp_pos.le (sq_nonneg _)) Real.pi_pos.le)
      calc sigmaPlus L.σ * L.m ^ 2 * Real.pi / (2 * |μ n|) *
            |Real.cos (μ n * Real.pi - L.θ + L.β) - (-1 : ℝ) ^ n * Real.cos φ₀|
          ≤ (sigmaPlus L.σ * L.m ^ 2 * Real.pi * (1 / (n : ℝ))) * (Real.pi * C_eig / (n : ℝ)) :=
            mul_le_mul h1 (le_trans hcos_diff hδ_b) (abs_nonneg _) (by positivity)
        _ = sigmaPlus L.σ * L.m ^ 2 * Real.pi * (Real.pi * C_eig) / (n : ℝ) ^ 2 := by ring
    have herr4 : |(-1 : ℝ) ^ n * K * (1 / μ n - 1 / (n : ℝ))| ≤
        (sigmaPlus L.σ * |L.m| + |sigmaMinus L.σ| * |L.m| + sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) *
          (2 * B_const) / (n : ℝ) ^ 2 := by
      have hK_b : |K| ≤ sigmaPlus L.σ * |L.m| + |sigmaMinus L.σ| * |L.m| +
          sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 := by
        dsimp only [K]
        have ht1 : |sigmaPlus L.σ * L.m * Real.cos (L.θ + L.β) * Real.sin (L.θ - L.β + φ₀)| ≤
            sigmaPlus L.σ * |L.m| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hsp_pos]
          calc sigmaPlus L.σ * |L.m| * |Real.cos (L.θ + L.β)| * |Real.sin (L.θ - L.β + φ₀)|
              ≤ sigmaPlus L.σ * |L.m| * 1 * 1 :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
                    (mul_nonneg hsp_pos.le (abs_nonneg _)))
                  (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
            _ = sigmaPlus L.σ * |L.m| := by ring
        have ht2 : |(-1 : ℝ) ^ n * sigmaMinus L.σ * L.m * Real.cos (L.β - L.θ) *
            Real.sin (2 * rho L.V (Real.pi / 2))| ≤ |sigmaMinus L.σ| * |L.m| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          calc |sigmaMinus L.σ| * |L.m| * |Real.cos (L.β - L.θ)| *
                |Real.sin (2 * rho L.V (Real.pi / 2))|
              ≤ |sigmaMinus L.σ| * |L.m| * 1 * 1 :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
                    (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
                  (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
            _ = |sigmaMinus L.σ| * |L.m| := by ring
        have ht3 : |sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 * Real.cos (Real.arcsin (gammaParam L))| ≤
            sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 := by
          rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos hsp_pos,
            abs_pow, sq_abs, abs_of_pos Real.pi_pos, abs_two]
          calc sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 * |Real.cos (Real.arcsin (gammaParam L))|
              ≤ sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
            _ = sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 := mul_one _
        calc _ ≤ |sigmaPlus L.σ * L.m * Real.cos (L.θ + L.β) * Real.sin (L.θ - L.β + φ₀) +
                  (-1 : ℝ) ^ n * sigmaMinus L.σ * L.m * Real.cos (L.β - L.θ) *
                    Real.sin (2 * rho L.V (Real.pi / 2))| +
                |sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 * Real.cos (Real.arcsin (gammaParam L))| :=
              abs_add_le _ _
          _ ≤ (|sigmaPlus L.σ * L.m * Real.cos (L.θ + L.β) * Real.sin (L.θ - L.β + φ₀)| +
                |(-1 : ℝ) ^ n * sigmaMinus L.σ * L.m * Real.cos (L.β - L.θ) *
                  Real.sin (2 * rho L.V (Real.pi / 2))|) +
              |sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 * Real.cos (Real.arcsin (gammaParam L))| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ ≤ _ := by linarith
      have hdiff_inv : |1 / μ n - 1 / (n : ℝ)| ≤ 2 * B_const / (n : ℝ) ^ 2 := by
        have hid : 1 / μ n - 1 / (n : ℝ) = ((n : ℝ) - μ n) / (μ n * (n : ℝ)) := by
          field_simp [hμ_ne, hn_pos.ne']
        rw [hid, abs_div, abs_mul, abs_sub_comm, abs_of_pos hn_pos]
        have hmul_pos : 0 < |μ n| * (n : ℝ) := mul_pos (abs_pos.mpr hμ_ne) hn_pos
        have hB0 : 0 ≤ B_const := by dsimp only [B_const]; positivity
        calc |μ n - (n : ℝ)| / (|μ n| * (n : ℝ))
            ≤ B_const / (((n : ℝ) / 2) * (n : ℝ)) :=
              div_le_div₀ hB0 hμ_sub_n (by positivity)
                (mul_le_mul_of_nonneg_right hμ_ge_half_n hn_pos.le)
          _ = 2 * B_const / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hB0 : 0 ≤ B_const := by dsimp only [B_const]; positivity
      calc |K| * |1 / μ n - 1 / (n : ℝ)|
          ≤ (sigmaPlus L.σ * |L.m| + |sigmaMinus L.σ| * |L.m| +
              sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) * (2 * B_const / (n : ℝ) ^ 2) :=
            mul_le_mul hK_b hdiff_inv (abs_nonneg _) (by positivity)
        _ = (sigmaPlus L.σ * |L.m| + |sigmaMinus L.σ| * |L.m| +
              sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) * (2 * B_const) / (n : ℝ) ^ 2 := by ring
    have herr_b : |err| ≤ C_rem / (n : ℝ) ^ 2 := by
      dsimp only [err, C_rem]
      have htri : |err| ≤
          |sigmaPlus L.σ * (-1 : ℝ) ^ n *
              (Real.sin φ₀ * (Real.cos δ - 1) + Real.cos φ₀ * (Real.sin δ - δ))| +
          |(sigmaPlus L.σ * L.m / μ n) * Real.cos (L.θ + L.β) *
              (Real.sin (μ n * Real.pi) - (-1 : ℝ) ^ n * Real.sin (L.θ - L.β + φ₀))| +
          |(sigmaPlus L.σ * L.m ^ 2 * Real.pi / (2 * μ n)) *
              (Real.cos (μ n * Real.pi - L.θ + L.β) - (-1 : ℝ) ^ n * Real.cos φ₀)| +
          |(-1 : ℝ) ^ n * K * (1 / μ n - 1 / (n : ℝ))| := by
        dsimp only [err]
        calc _ ≤ |sigmaPlus L.σ * (-1 : ℝ) ^ n *
                  (Real.sin φ₀ * (Real.cos δ - 1) + Real.cos φ₀ * (Real.sin δ - δ)) -
                (sigmaPlus L.σ * L.m / μ n) * Real.cos (L.θ + L.β) *
                  (Real.sin (μ n * Real.pi) - (-1 : ℝ) ^ n * Real.sin (L.θ - L.β + φ₀)) -
                (sigmaPlus L.σ * L.m ^ 2 * Real.pi / (2 * μ n)) *
                  (Real.cos (μ n * Real.pi - L.θ + L.β) - (-1 : ℝ) ^ n * Real.cos φ₀)| +
              |(-1 : ℝ) ^ n * K * (1 / μ n - 1 / (n : ℝ))| := abs_sub _ _
          _ ≤ (|sigmaPlus L.σ * (-1 : ℝ) ^ n *
                  (Real.sin φ₀ * (Real.cos δ - 1) + Real.cos φ₀ * (Real.sin δ - δ)) -
                (sigmaPlus L.σ * L.m / μ n) * Real.cos (L.θ + L.β) *
                  (Real.sin (μ n * Real.pi) - (-1 : ℝ) ^ n * Real.sin (L.θ - L.β + φ₀))| +
              |(sigmaPlus L.σ * L.m ^ 2 * Real.pi / (2 * μ n)) *
                  (Real.cos (μ n * Real.pi - L.θ + L.β) - (-1 : ℝ) ^ n * Real.cos φ₀)|) +
              |(-1 : ℝ) ^ n * K * (1 / μ n - 1 / (n : ℝ))| :=
              add_le_add (abs_sub _ _) le_rfl
          _ ≤ _ := add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
      have hsum :
          2 * sigmaPlus L.σ * (Real.pi * C_eig) ^ 2 / (n : ℝ) ^ 2 +
            2 * sigmaPlus L.σ * |L.m| * (Real.pi * C_eig) / (n : ℝ) ^ 2 +
            sigmaPlus L.σ * L.m ^ 2 * Real.pi * (Real.pi * C_eig) / (n : ℝ) ^ 2 +
            (sigmaPlus L.σ * |L.m| + |sigmaMinus L.σ| * |L.m| +
              sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) * (2 * B_const) / (n : ℝ) ^ 2 =
          (2 * sigmaPlus L.σ * (Real.pi * C_eig) ^ 2 +
            (2 * sigmaPlus L.σ * |L.m| * (Real.pi * C_eig) +
              sigmaPlus L.σ * L.m ^ 2 * Real.pi * (Real.pi * C_eig) +
              (sigmaPlus L.σ * |L.m| + |sigmaMinus L.σ| * |L.m| +
                sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) * (2 * B_const))) / (n : ℝ) ^ 2 := by
        ring
      dsimp only [err] at htri
      linarith [htri, herr1, herr2, herr3, herr4, hsum]
    have hmain_b : |(sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) * δ - K / (n : ℝ)| ≤
        |(characteristicFunctionAsymp L (μ n : ℂ)).re| + |err| := by
      have heq : (-1 : ℝ) ^ n * ((sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) * δ -
          K / (n : ℝ)) = (characteristicFunctionAsymp L (μ n : ℂ)).re - err := by
        linarith [hΔ_split]
      have habs := congrArg abs heq
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at habs
      rw [habs]
      exact abs_sub _ _
    have hscale : (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) *
        |(n : ℝ) * Real.pi * (μ n - unperturbedEigenvalue L n) - eigenvalueShiftLimit L n| ≤
        (n : ℝ) * (|(characteristicFunctionAsymp L (μ n : ℂ)).re| + |err|) := by
      have heq : (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) *
          ((n : ℝ) * Real.pi * (μ n - unperturbedEigenvalue L n) - eigenvalueShiftLimit L n) =
          (n : ℝ) * ((sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) * δ - K / (n : ℝ)) := by
        have hlim : eigenvalueShiftLimit L n =
            K / (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) := rfl
        dsimp only [δ, μ₀]
        rw [hlim]
        field_simp [sigmaPlus_ne_zero L.hσ, hsq_pos.ne', hn_pos.ne']
      have habs := congrArg abs heq
      rw [abs_mul, abs_of_pos hdenom_pos, abs_mul, abs_of_pos hn_pos] at habs
      rw [habs]
      exact mul_le_mul_of_nonneg_left hmain_b hn_pos.le
    have ht1 : (n : ℝ) * |(characteristicFunctionAsymp L (μ n : ℂ)).re| ≤
        (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) * (ε / 2) := by
      have hinv : (n : ℝ) / |μ n| ≤ 2 := by
        rw [div_le_iff₀ (abs_pos.mpr hμ_ne)]; linarith
      calc (n : ℝ) * |(characteristicFunctionAsymp L (μ n : ℂ)).re|
          ≤ (n : ℝ) * (ε₁ * Real.pi / |μ n|) :=
            mul_le_mul_of_nonneg_left hΔ_re hn_pos.le
        _ = ε₁ * Real.pi * ((n : ℝ) / |μ n|) := by ring
        _ ≤ (ε * (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) / (4 * Real.pi)) *
              Real.pi * 2 :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right (min_le_right _ _) Real.pi_pos.le)
              hinv (by positivity) (by positivity)
        _ = (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) * (ε / 2) := by
            field_simp [Real.pi_ne_zero]; ring
    have ht2 : (n : ℝ) * |err| ≤
        (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) * (ε / 2) := by
      have h4 : 4 * C_rem / (ε * (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2))) + 2 ≤
          (n : ℝ) :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_gt.le
      have hmul : 4 * C_rem ≤
          (n : ℝ) * (ε * (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2))) := by
        have h4' : 4 * C_rem / (ε * (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2))) ≤
            (n : ℝ) := by linarith
        exact (div_le_iff₀ (mul_pos hε hdenom_pos)).mp h4'
      have hC_half : C_rem / (n : ℝ) ≤
          (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) * (ε / 2) := by
        rw [div_le_iff₀ hn_pos]
        have h1 : C_rem ≤
            ((sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) * (ε / 2)) * (n : ℝ) := by
          have heq : ((sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) * (ε / 2)) * (n : ℝ) =
              ((n : ℝ) * (ε * (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)))) / 2 := by
            ring
          have hC0 : 0 ≤ C_rem := by dsimp only [C_rem, B_const]; positivity
          rw [heq]; linarith
        exact h1
      calc (n : ℝ) * |err| ≤ (n : ℝ) * (C_rem / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left herr_b hn_pos.le
        _ = C_rem / (n : ℝ) := by field_simp [hn_pos.ne']
        _ ≤ (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) * (ε / 2) := hC_half
    have hcomb : (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) *
        |(n : ℝ) * Real.pi * (μ n - unperturbedEigenvalue L n) - eigenvalueShiftLimit L n| ≤
        (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) * ε := by
      have hadd := add_le_add ht1 ht2
      have hmul_eq : (n : ℝ) * (|(characteristicFunctionAsymp L (μ n : ℂ)).re| + |err|) =
          (n : ℝ) * |(characteristicFunctionAsymp L (μ n : ℂ)).re| + (n : ℝ) * |err| :=
        mul_add _ _ _
      have hrhs_eq : (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) * (ε / 2) +
          (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) * (ε / 2) =
          (sigmaPlus L.σ * Real.sqrt (1 - gammaParam L ^ 2)) * ε := by ring
      exact le_trans hscale (by rw [hmul_eq]; exact hadd.trans_eq hrhs_eq)
    exact le_of_mul_le_mul_left hcomb hdenom_pos

end

end Papers.arxiv_2503_01403
