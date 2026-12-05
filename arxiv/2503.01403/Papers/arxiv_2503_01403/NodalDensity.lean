module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2503_01403.NodalCount
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Nodal Density and Asymptotic Limit Functions $\Phi$ and $\Psi$ (Theorem 2)

Formalizes the nodal sets, even-index nodal density, and first- and second-order nodal limit
functions $\Phi_1, \Phi_2, \Phi$ and $\Psi_1, \Psi_2, \Psi$ of Section 3 (Theorem 2, equations
(16)–(18)) of Baki Keskin, `arXiv:2503.01403v1`:

- `nodalSet`, `evenNodalSet`: the nodal set $E \subset (0, \pi)$ and the even-indexed nodal
  subset $E_0 = \{x_{2k}^j : k \ge 1\}$.
- `nodal_density_even`, `evenNodalSet_dense`, `nodalSet_dense`: direct proof that $E_0$ (and hence
  $E$) is dense in $[0, \pi]$, with branch-localized even-indexed nodes on every subinterval
  disjoint from $\pi / 2$.
- `phi1`, `phi2`, `phi`, `psi1Limit`, `psi2Limit`, `psiLimit`: exact limit functions $\Phi$ and
  $\Psi$ on $(0, \pi) \setminus \{\pi / 2\}$.

## Source correspondence

- Nodal sets $E$, $E_0$ and equations (16)–(18):
  `main.tex`, lines 676–759.

## Formalization notes

- Theorem 2 (`main.tex`, lines 688–759) omits the $-(\theta - \pi/2)$ shift in `phi1` (printing
  $-\cot\theta$), omits the $\arctan$ phase in `phi2` and the eigenvalue-shift contribution in
  `psi1Limit`/`psi2Limit`, prints wrong coefficients $m\cot\theta + m^2 x \csc^2\theta$ in
  `psi1Limit`, and omits $T_1^*(0) \ne 0$, $T_1^*(1) \ne 0$ (see
  `README.md#formalization-notes`).
-/

open Complex MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2503_01403

public section

/-! ### Nodal Sets, Limit Functions, and Density -/

/-- Set $E \subset (0, \pi)$ of all zeros of the first components $\psi_1(x, \mu_n)$ ($n \ge 1$)
along a given eigenvalue sequence $\mu : \mathbb{N} \to \mathbb{R}$. -/
@[expose] def nodalSet (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) Real.pi | ∃ n : ℕ, 1 ≤ n ∧ psi₁ L (μ n : ℂ) x = 0}

/-- Even-indexed nodal subset $E_0 = \{x \in (0, \pi) : \exists k \ge 1, \psi_1(x, \mu_{2k}) = 0\}$
used for reconstruction in Theorems 2 and 3. -/
@[expose] def evenNodalSet (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) Real.pi | ∃ k : ℕ, 1 ≤ k ∧ psi₁ L (μ (2 * k) : ℂ) x = 0}

lemma evenNodalSet_subset_nodalSet (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ) :
    evenNodalSet L μ ⊆ nodalSet L μ := by
  rintro x ⟨hx, k, hk, hpsi⟩
  exact ⟨hx, 2 * k, by omega, hpsi⟩

lemma mem_evenNodalSet_iff (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ) (x : ℝ) :
    x ∈ evenNodalSet L μ ↔
      x ∈ Ioo (0 : ℝ) Real.pi ∧ ∃ k : ℕ, 1 ≤ k ∧ psi₁ L (μ (2 * k) : ℂ) x = 0 :=
  Iff.rfl

/-- Even-index specialization $\gamma_0 = \beta - \theta - \arcsin\gamma$ of
`gammaShift L (2*k)`. -/
@[expose] noncomputable def gammaShiftEven (L : DiscontinuousDiracProblem) : ℝ :=
  gammaShift L 0

lemma gammaShiftEven_def (L : DiscontinuousDiracProblem) :
    gammaShiftEven L = gammaShift L 0 := rfl

lemma gammaShift_two_mul (L : DiscontinuousDiracProblem) (k : ℕ) :
    gammaShift L (2 * k) = gammaShiftEven L := by
  dsimp only [gammaShiftEven]
  rw [gammaShift_def, gammaShift_def, pow_zero, pow_mul]
  norm_num

/-- Limit function $\Phi_1(x)$ on $[0, \pi / 2]$ in equation (18) (with the exact
$\theta - \pi / 2$ offset from `nodeLeftAsymp`). -/
@[expose] noncomputable def phi1 (L : DiscontinuousDiracProblem) (x : ℝ) : ℝ :=
  rho L.V x + (gammaShiftEven L / Real.pi) * x + (L.θ - Real.pi / 2)

lemma phi1_def (L : DiscontinuousDiracProblem) (x : ℝ) :
    phi1 L x = rho L.V x + (gammaShiftEven L / Real.pi) * x + (L.θ - Real.pi / 2) := rfl

/-- Limit function $\Phi_2(x)$ on $[\pi / 2, \pi]$ in equation (18) (with the exact
$\arctan(C_1^*(0) / T_1^*(0))$ offset from `nodeRightAsymp`). -/
@[expose] noncomputable def phi2 (L : DiscontinuousDiracProblem) (x : ℝ) : ℝ :=
  rho L.V x + (gammaShiftEven L / Real.pi) * x +
    Real.arctan (nodalC1Star L 0 / nodalT1Star L 0)

lemma phi2_def (L : DiscontinuousDiracProblem) (x : ℝ) :
    phi2 L x = rho L.V x + (gammaShiftEven L / Real.pi) * x +
      Real.arctan (nodalC1Star L 0 / nodalT1Star L 0) := rfl

/-- Piecewise limit function $\Phi(x)$ on $(0, \pi) \setminus \{\pi / 2\}$. -/
@[expose] noncomputable def phi (L : DiscontinuousDiracProblem) (x : ℝ) : ℝ :=
  if x < Real.pi / 2 then phi1 L x else phi2 L x

lemma phi_of_lt_half_pi (L : DiscontinuousDiracProblem) {x : ℝ} (hx : x < Real.pi / 2) :
    phi L x = phi1 L x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

lemma phi_of_half_pi_lt (L : DiscontinuousDiracProblem) {x : ℝ} (hx : Real.pi / 2 < x) :
    phi L x = phi2 L x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.le)

/-- Even-index specialization of $T_2^*(2k, x)$ obtained from `nodalT2Star L 0 x`. -/
@[expose] noncomputable def nodalT2StarLimit (L : DiscontinuousDiracProblem) (x : ℝ) : ℝ :=
  nodalT2Star L 0 x

lemma nodalT2StarLimit_def (L : DiscontinuousDiracProblem) (x : ℝ) :
    nodalT2StarLimit L x = nodalT2Star L 0 x := rfl

lemma nodalT2Star_two_mul (L : DiscontinuousDiracProblem) (k : ℕ) (x : ℝ) :
    nodalT2Star L (2 * k) x = nodalT2StarLimit L x := by
  dsimp only [nodalT2StarLimit]
  rw [nodalT2Star_def, nodalT2Star_def, eigenvalueShiftLimit_def, eigenvalueShiftLimit_def,
    gammaShift_two_mul]
  have h1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have h2 : (-1 : ℝ) ^ (0 : ℕ) = 1 := pow_zero _
  simp only [h1, h2, gammaShiftEven, gammaShift_def]

/-- Even-index specialization of $M^*(2k, x)$ obtained from `nodalMStar L 0 x`. -/
@[expose] noncomputable def nodalMStarLimit (L : DiscontinuousDiracProblem) (x : ℝ) : ℝ :=
  nodalMStar L 0 x

lemma nodalMStarLimit_def (L : DiscontinuousDiracProblem) (x : ℝ) :
    nodalMStarLimit L x = nodalMStar L 0 x := rfl

lemma nodalMStar_two_mul (L : DiscontinuousDiracProblem) (k : ℕ) (x : ℝ) :
    nodalMStar L (2 * k) x = nodalMStarLimit L x := by
  dsimp only [nodalMStarLimit]
  rw [nodalMStar_def, nodalMStar_def, eigenvalueShiftLimit_def, eigenvalueShiftLimit_def,
    gammaShift_two_mul]
  have h1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have h2 : (-1 : ℝ) ^ (0 : ℕ) = 1 := pow_zero _
  simp only [h1, h2, gammaShiftEven, gammaShift_def]

/-- Second-order limit function $\Psi_1(x)$ on $[0, \pi / 2]$ in equation (18) (with the exact
coefficients from `nodeLeftAsymp`: linear $\gamma_0^2 / \pi^2 - E_0 / \pi$ shift,
$m \sin\theta \cos\theta$, and $\frac{1}{2} m^2 x$). -/
@[expose] noncomputable def psi1Limit (L : DiscontinuousDiracProblem) (x : ℝ) : ℝ :=
  (gammaShiftEven L ^ 2 / Real.pi ^ 2 - eigenvalueShiftLimit L 0 / Real.pi) * x +
    (gammaShiftEven L / Real.pi) * (rho L.V x + L.θ - Real.pi / 2) +
    L.m * Real.sin L.θ * Real.cos L.θ + L.m ^ 2 * x / 2

lemma psi1Limit_def (L : DiscontinuousDiracProblem) (x : ℝ) :
    psi1Limit L x =
      (gammaShiftEven L ^ 2 / Real.pi ^ 2 - eigenvalueShiftLimit L 0 / Real.pi) * x +
        (gammaShiftEven L / Real.pi) * (rho L.V x + L.θ - Real.pi / 2) +
        L.m * Real.sin L.θ * Real.cos L.θ + L.m ^ 2 * x / 2 := rfl

/-- Second-order limit function $\Psi_2(x)$ on $[\pi / 2, \pi]$ in equation (18) (with the
exact coefficients from `nodeRightAsymp`). -/
@[expose] noncomputable def psi2Limit (L : DiscontinuousDiracProblem) (x : ℝ) : ℝ :=
  (gammaShiftEven L ^ 2 / Real.pi ^ 2 - eigenvalueShiftLimit L 0 / Real.pi) * x +
    (gammaShiftEven L / Real.pi) *
      (rho L.V x + Real.arctan (nodalC1Star L 0 / nodalT1Star L 0)) +
    (nodalMStarLimit L x * nodalT1Star L 0 - nodalC1Star L 0 * nodalT2StarLimit L x) /
      (nodalT1Star L 0 ^ 2 + nodalC1Star L 0 ^ 2)

lemma psi2Limit_def (L : DiscontinuousDiracProblem) (x : ℝ) :
    psi2Limit L x =
      (gammaShiftEven L ^ 2 / Real.pi ^ 2 - eigenvalueShiftLimit L 0 / Real.pi) * x +
        (gammaShiftEven L / Real.pi) *
          (rho L.V x + Real.arctan (nodalC1Star L 0 / nodalT1Star L 0)) +
        (nodalMStarLimit L x * nodalT1Star L 0 - nodalC1Star L 0 * nodalT2StarLimit L x) /
          (nodalT1Star L 0 ^ 2 + nodalC1Star L 0 ^ 2) := rfl

/-- Piecewise second-order limit function $\Psi(x)$ on $(0, \pi) \setminus \{\pi / 2\}$. -/
@[expose] noncomputable def psiLimit (L : DiscontinuousDiracProblem) (x : ℝ) : ℝ :=
  if x < Real.pi / 2 then psi1Limit L x else psi2Limit L x

lemma nodal_even_coeffs (L : DiscontinuousDiracProblem) (k : ℕ) :
    nodalT1Star L (2 * k) = nodalT1Star L 0 ∧
    nodalC1Star L (2 * k) = nodalC1Star L 0 ∧
    eigenvalueShiftLimit L (2 * k) = eigenvalueShiftLimit L 0 ∧
    Real.cos ((2 * k : ℝ) * Real.pi / 2 - gammaShift L (2 * k) / 2 -
      rho L.V (Real.pi / 2) - L.θ) =
      (-1 : ℝ) ^ k * Real.cos (-gammaShiftEven L / 2 - rho L.V (Real.pi / 2) - L.θ) := by
  have h1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have h2 : (-1 : ℝ) ^ (0 : ℕ) = 1 := pow_zero _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nodalT1Star_def, nodalT1Star_def, h1, h2]
  · rw [nodalC1Star_def, nodalC1Star_def, h1, h2]
  · rw [eigenvalueShiftLimit_def, eigenvalueShiftLimit_def, h1, h2]
  · rw [gammaShift_two_mul]
    have heq : (2 * k : ℝ) * Real.pi / 2 - gammaShiftEven L / 2 -
        rho L.V (Real.pi / 2) - L.θ =
        (-gammaShiftEven L / 2 - rho L.V (Real.pi / 2) - L.θ) + (k : ℝ) * Real.pi := by ring
    rw [heq, Real.cos_add_nat_mul_pi]

lemma rho_abs_bound_and_lip (L : DiscontinuousDiracProblem) :
    ∃ MV Mρ : ℝ, 0 < MV ∧ 0 < Mρ ∧
      (∀ x ∈ Icc (0 : ℝ) Real.pi, |rho L.V x| ≤ Mρ) ∧
      (∀ x ∈ Icc (0 : ℝ) Real.pi, ∀ y ∈ Icc (0 : ℝ) Real.pi,
        |rho L.V x - rho L.V y| ≤ MV * |x - y|) := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩ : (Icc (0 : ℝ) Real.pi).Nonempty)
    L.hV_cont.norm.continuousOn
  let MV : ℝ := max ‖L.V x₀‖ 1
  let Mρ : ℝ := MV * Real.pi + 1
  refine ⟨MV, Mρ, by positivity, by positivity, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · dsimp only [rho]
    calc |∫ t in (0 : ℝ)..x, L.V t|
        = ‖∫ t in (0 : ℝ)..x, L.V t‖ := (Real.norm_eq_abs _).symm
      _ ≤ MV * |x - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
          rw [uIoc_of_le hx.1] at ht
          have hmem : t ∈ Icc (0 : ℝ) Real.pi := ⟨ht.1.le, ht.2.trans hx.2⟩
          exact (hx₀ hmem).trans (le_max_left ‖L.V x₀‖ 1)
      _ ≤ MV * Real.pi := by
          rw [sub_zero, abs_of_nonneg hx.1]
          exact mul_le_mul_of_nonneg_left hx.2 (by dsimp only [MV]; positivity)
      _ ≤ Mρ := by dsimp only [Mρ]; linarith
  · have hdiff : rho L.V x - rho L.V y = ∫ t in y..x, L.V t := by
      dsimp only [rho]
      have h0x := L.hV_cont.intervalIntegrable (μ := volume) 0 x
      have hyx := L.hV_cont.intervalIntegrable (μ := volume) y x
      have h0y := L.hV_cont.intervalIntegrable (μ := volume) 0 y
      linarith [intervalIntegral.integral_add_adjacent_intervals h0y hyx]
    rw [hdiff, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    have hsub : uIoc y x ⊆ Icc (0 : ℝ) Real.pi := by
      intro z hz
      rcases le_total y x with hyx | hxy
      · rw [uIoc_of_le hyx] at hz
        exact ⟨le_trans hy.1 hz.1.le, le_trans hz.2 hx.2⟩
      · rw [uIoc_of_ge hxy] at hz
        exact ⟨le_trans hx.1 hz.1.le, le_trans hz.2 hy.2⟩
    exact (hx₀ (hsub ht)).trans (le_max_left ‖L.V x₀‖ 1)

/-- Direct even-index nodal density and branch localization: on any open subinterval
`(a, b) ⊆ (0, π)` disjoint from `π/2`, for every sufficiently large `k` there exists an even-indexed
node `x ∈ (a, b)` of `ψ₁(·, μ_{2k})` localized in its asymptotic phase branch (`≤ π/4`). -/
theorem nodal_density_even (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ)
    {N₀ : ℕ} {C_eig : ℝ} (hC_eig : 0 ≤ C_eig)
    (hμ_asymp : ∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
      |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ)) :
    ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → b ≤ Real.pi →
      (b ≤ Real.pi / 2 ∨ Real.pi / 2 ≤ a) →
      ∃ K : ℕ, ∀ k ≥ K, ∃ x ∈ Ioo a b,
        psi₁ L (μ (2 * k) : ℂ) x = 0 ∧
        (b ≤ Real.pi / 2 → ∃ j : ℕ,
          |(μ (2 * k) * x - rho L.V x - L.θ + Real.pi / 2) - (j : ℝ) * Real.pi| ≤
            Real.pi / 4) ∧
        (Real.pi / 2 ≤ a → nodalT1Star L 0 ≠ 0 → ∃ j : ℕ,
          |(μ (2 * k) * x - rho L.V x) -
            ((j : ℝ) * Real.pi + Real.arctan (nodalC1Star L (2 * k) / nodalT1Star L (2 * k)))| ≤
            Real.pi / 4) := by
  intro a b ha0 hab hbpi hsplit
  obtain ⟨_, Mρ, _, hMρ, hρ_b, _⟩ := rho_abs_bound_and_lip L
  obtain ⟨xV, _, hxV⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩ : (Icc (0 : ℝ) Real.pi).Nonempty)
    L.hV_cont.norm.continuousOn
  let MV : ℝ := max ‖L.V xV‖ 1
  have hMV : 0 < MV := by dsimp only [MV]; positivity
  have hV_b : ∀ x ∈ Icc (0 : ℝ) Real.pi, |L.V x| ≤ MV := fun x hx ↦
    (hxV hx).trans (le_max_left ‖L.V xV‖ 1)
  let a₁ : ℝ := a + (b - a) / 4
  let b₁ : ℝ := b - (b - a) / 4
  have ha₁_gt : a < a₁ := by dsimp only [a₁]; linarith
  have hb₁_lt : b₁ < b := by dsimp only [b₁]; linarith
  have hab₁ : a₁ < b₁ := by dsimp only [a₁, b₁]; linarith
  have ha₁_pos : 0 < a₁ := lt_of_le_of_lt ha0 ha₁_gt
  have hb₁_lt_pi : b₁ < Real.pi := lt_of_lt_of_le hb₁_lt hbpi
  have hIcc_ab₁ : Icc a₁ b₁ ⊆ Icc (0 : ℝ) Real.pi :=
    fun x hx ↦ ⟨le_trans ha₁_pos.le hx.1, le_trans hx.2 hb₁_lt_pi.le⟩
  have hba_pos : 0 < b₁ - a₁ := sub_pos.mpr hab₁
  let M_γ : ℝ := |L.β| + |L.θ| + Real.pi / 2 + 1
  let R_min : ℝ := sigmaPlus L.σ - |sigmaMinus L.σ|
  have hR_min : 0 < R_min := sub_pos.mpr (abs_sigmaMinus_lt_sigmaPlus L.hσ)
  let R_max : ℝ := sigmaPlus L.σ + |sigmaMinus L.σ|
  have hR_max : 0 < R_max := by
    dsimp only [R_max]; linarith only [sigmaPlus_pos L.hσ, abs_nonneg (sigmaMinus L.σ)]
  let B_L : ℝ := 2 * |L.m| + L.m ^ 2 * Real.pi / 2 + 2
  let B_R : ℝ := R_max * |L.m| + R_max * L.m ^ 2 * Real.pi / 2 +
    |sigmaMinus L.σ| * 2 * C_eig * Real.pi + 2
  let η : ℝ := min (Real.pi / 4) (1 / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le_pi4 : η ≤ Real.pi / 4 := min_le_left _ _
  have hsin_η : (2 / Real.pi) * η ≤ Real.sin η :=
    Real.mul_le_sin hη_pos.le (by linarith [Real.pi_pos, hη_le_pi4])
  obtain ⟨R₁L, hR₁L, hthm1L⟩ := theorem1_left L 1 zero_lt_one
  obtain ⟨R₁R, hR₁R, hthm1R⟩ := theorem1_right L 1 zero_lt_one
  let C_μ : ℝ := C_eig + M_γ / Real.pi + 1
  let B_big : ℝ := max (max (2 * R₁L) (2 * R₁R))
    (max (max (4 * C_μ) (32 * (MV + |L.m| + 3)))
      (max ((16 * Real.pi + 4 * Mρ) / (b₁ - a₁))
        (max (max (64 * B_L) (8 * B_L / ((2 / Real.pi) * η)))
          (max (8 * B_R / (R_min * ((2 / Real.pi) * η)))
            (8 * (Mρ + Real.pi + |L.θ| + 4) / (Real.pi * a₁))))))
  obtain ⟨K_arch, hK_arch⟩ := exists_nat_gt (B_big / 2 + 1)
  refine ⟨max N₀ K_arch + 1, fun k hk ↦ ?_⟩
  let n : ℕ := 2 * k
  have hn_N₀ : N₀ ≤ n := by
    have hk_N₀ : N₀ ≤ k := le_trans (le_max_left N₀ K_arch) (Nat.le_of_lt (by omega))
    omega
  have hn_gt : B_big < (n : ℝ) := by
    have hk_K : K_arch < k := lt_of_le_of_lt (le_max_right N₀ K_arch) (by omega)
    have h1 : B_big / 2 + 1 < (K_arch : ℝ) := hK_arch
    have h2 : (K_arch : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk_K
    have h3 : (n : ℝ) = 2 * (k : ℝ) := by dsimp only [n]; push_cast; ring
    linarith
  have h4C : 4 * C_μ ≤ (n : ℝ) :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hn_gt.le
  have h32MV : 32 * (MV + |L.m| + 3) ≤ (n : ℝ) :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hn_gt.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hC0 : 0 < 4 * C_μ := by dsimp only [C_μ, M_γ]; positivity
    linarith
  obtain ⟨hμ_eig, hμ_diff⟩ := hμ_asymp n hn_N₀
  have hγ_b : |gammaShift L n| ≤ M_γ := by
    dsimp only [M_γ]; rw [gammaShift_def]
    have harc : |Real.arcsin (gammaParam L)| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    calc |L.β - L.θ - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L)|
        ≤ |L.β - L.θ| + |(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)| := abs_sub _ _
      _ ≤ (|L.β| + |L.θ|) + Real.pi / 2 := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact add_le_add (abs_sub _ _) harc
      _ ≤ _ := by linarith
  have hμ_sub_n : |μ n - (n : ℝ)| ≤ C_μ := by
    have hμ₀ : unperturbedEigenvalue L n - (n : ℝ) = -gammaShift L n / Real.pi := by
      rw [unperturbedEigenvalue_def, gammaShift_def]; norm_cast; ring
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith [abs_nonneg L.m]
    calc |μ n - (n : ℝ)|
        ≤ |μ n - unperturbedEigenvalue L n| + |unperturbedEigenvalue L n - (n : ℝ)| :=
          abs_sub_le _ _ _
      _ ≤ C_eig + M_γ / Real.pi := by
          rw [hμ₀, abs_div, abs_neg, abs_of_pos Real.pi_pos]
          exact add_le_add (hμ_diff.trans (div_le_self hC_eig hn1))
            (div_le_div_of_nonneg_right hγ_b Real.pi_pos.le)
      _ ≤ C_μ := by dsimp only [C_μ]; linarith
  have hμ_half : (n : ℝ) / 2 ≤ μ n := by linarith [(abs_le.mp hμ_sub_n).1]
  have hμ_le_32n : μ n ≤ 3 * (n : ℝ) / 2 := by linarith [(abs_le.mp hμ_sub_n).2]
  have hμ_le_2n : μ n ≤ 2 * (n : ℝ) := by linarith [hn_pos]
  have hμ_pos : 0 < μ n := by linarith
  have h4MV : 4 * MV + 4 ≤ (n : ℝ) := by linarith [abs_nonneg L.m]
  let φL : ℝ → ℝ := fun x ↦ μ n * x - rho L.V x - L.θ + Real.pi / 2
  let δ_half : ℝ := -(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)
  let φR : ℝ → ℝ := fun x ↦ φL x + δ_half
  have hφL_cont : ContinuousOn φL (Icc a₁ b₁) :=
    ((((continuous_const.mul continuous_id).sub L.continuous_rho).sub continuous_const).add
      continuous_const).continuousOn
  have hφR_cont : ContinuousOn φR (Icc a₁ b₁) :=
    hφL_cont.add continuousOn_const
  have hφL_mono : StrictMonoOn φL (Icc a₁ b₁) := by
    intro x hx y hy hxy
    have hderiv : ∀ z : ℝ, HasDerivAt φL (μ n - L.V z) z := fun z ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ μ n * t) (μ n) z := by
        simpa using ((hasDerivAt_id z).const_mul (μ n) :
          HasDerivAt (fun t : ℝ ↦ μ n * t) (μ n * 1) z)
      convert ((hd1.sub (hasDerivAt_rho L.hV_cont z)).sub_const L.θ).add_const (Real.pi / 2)
        using 1
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope φL (fun z ↦ μ n - L.V z) hxy
      (hφL_cont.mono (Icc_subset_Icc hx.1 hy.2)) (fun z _ ↦ hderiv z)
    have hc_mem : c ∈ Icc (0 : ℝ) Real.pi :=
      hIcc_ab₁ ⟨le_trans hx.1 hc.1.le, le_trans hc.2.le hy.2⟩
    have hVc := (abs_le.mp (hV_b c hc_mem)).2
    have hpos : 0 < μ n - L.V c := by linarith
    have hslope : 0 < (φL y - φL x) / (y - x) := by rw [← hc_eq]; exact hpos
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hslope)
  have hφR_mono : StrictMonoOn φR (Icc a₁ b₁) := by
    intro x hx y hy hxy
    have h1 := hφL_mono hx hy hxy
    dsimp only [φR]; linarith
  have hspan_L : 4 * Real.pi ≤ φL b₁ - φL a₁ := by
    have h16pi : (16 * Real.pi + 4 * Mρ) / (b₁ - a₁) ≤ (n : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn_gt.le
    have hmul : 16 * Real.pi + 4 * Mρ ≤ (n : ℝ) * (b₁ - a₁) := (div_le_iff₀ hba_pos).mp h16pi
    have hμ_ba : 8 * Real.pi + 2 * Mρ ≤ μ n * (b₁ - a₁) := by
      have h1 : (n : ℝ) / 2 * (b₁ - a₁) ≤ μ n * (b₁ - a₁) :=
        mul_le_mul_of_nonneg_right hμ_half hba_pos.le
      linarith
    have hρ_diff : |rho L.V b₁ - rho L.V a₁| ≤ 2 * Mρ := by
      have ha1_pi : a₁ ∈ Icc (0 : ℝ) Real.pi := ⟨ha₁_pos.le, (hab₁.trans hb₁_lt_pi).le⟩
      have hb1_pi : b₁ ∈ Icc (0 : ℝ) Real.pi := ⟨(ha₁_pos.trans hab₁).le, hb₁_lt_pi.le⟩
      calc |rho L.V b₁ - rho L.V a₁| ≤ |rho L.V b₁| + |rho L.V a₁| := abs_sub _ _
        _ ≤ Mρ + Mρ := add_le_add (hρ_b b₁ hb1_pi) (hρ_b a₁ ha1_pi)
        _ = 2 * Mρ := by ring
    have hdiff_id : φL b₁ - φL a₁ = μ n * (b₁ - a₁) - (rho L.V b₁ - rho L.V a₁) := by
      dsimp only [φL]; ring
    linarith [(abs_le.mp hρ_diff).2, Real.pi_pos]
  have hspan_R : 4 * Real.pi ≤ φR b₁ - φR a₁ := by
    have hdiff : φR b₁ - φR a₁ = φL b₁ - φL a₁ := by dsimp only [φR]; ring
    linarith
  have find_branch_iv : ∀ (φ : ℝ → ℝ), ContinuousOn φ (Icc a₁ b₁) → StrictMonoOn φ (Icc a₁ b₁) →
      4 * Real.pi ≤ φ b₁ - φ a₁ → 0 < φ a₁ →
      ∃ j : ℕ, (j : ℝ) * Real.pi - η ∈ Icc (φ a₁) (φ b₁) ∧
        (j : ℝ) * Real.pi + η ∈ Icc (φ a₁) (φ b₁) := by
    intro φ _ _ hspan hφa_pos
    let j_int : ℤ := ⌈(φ a₁ + η) / Real.pi⌉
    have hj_ge : (φ a₁ + η) / Real.pi ≤ (j_int : ℝ) := Int.le_ceil _
    have hj_lt : (j_int : ℝ) < (φ a₁ + η) / Real.pi + 1 := Int.ceil_lt_add_one _
    have hj_low : φ a₁ + η ≤ (j_int : ℝ) * Real.pi := (div_le_iff₀ Real.pi_pos).mp hj_ge
    have hj_hi : (j_int : ℝ) * Real.pi < φ a₁ + η + Real.pi := by
      calc (j_int : ℝ) * Real.pi < ((φ a₁ + η) / Real.pi + 1) * Real.pi :=
            mul_lt_mul_of_pos_right hj_lt Real.pi_pos
        _ = φ a₁ + η + Real.pi := by field_simp [Real.pi_ne_zero]
    have hj_nn : 0 ≤ j_int := by
      have hpos : 0 < (j_int : ℝ) * Real.pi := by linarith
      have : (0 : ℝ) < (j_int : ℝ) := (mul_pos_iff_of_pos_right Real.pi_pos).mp hpos
      exact (Int.cast_pos.mp this).le
    refine ⟨j_int.toNat, ?_, ?_⟩
    · have hcast : (j_int.toNat : ℝ) = (j_int : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hj_nn
      rw [hcast]
      exact ⟨by linarith, by linarith [Real.pi_pos]⟩
    · have hcast : (j_int.toNat : ℝ) = (j_int : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hj_nn
      rw [hcast]
      exact ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hμa_big : Mρ + Real.pi + |L.θ| + 4 ≤ μ n * a₁ := by
    have h8a : 8 * (Mρ + Real.pi + |L.θ| + 4) / (Real.pi * a₁) ≤ (n : ℝ) :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hn_gt.le
    have hmul : 8 * (Mρ + Real.pi + |L.θ| + 4) ≤ (n : ℝ) * (Real.pi * a₁) :=
      (div_le_iff₀ (mul_pos Real.pi_pos ha₁_pos)).mp h8a
    have h1 : (n : ℝ) * (Real.pi * a₁) ≤ (2 * μ n) * (4 * a₁) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right Real.pi_lt_four.le ha₁_pos.le)
        (mul_pos Real.pi_pos ha₁_pos).le (by linarith)
    linarith
  have hφLa₁_pos : 0 < φL a₁ := by
    have ha1_pi : a₁ ∈ Icc (0 : ℝ) Real.pi := ⟨ha₁_pos.le, (hab₁.trans hb₁_lt_pi).le⟩
    have hρ_a := (abs_le.mp (hρ_b a₁ ha1_pi)).2
    dsimp only [φL]
    linarith [Real.pi_pos, le_abs_self L.θ]
  have hφRa₁_pos : 0 < φR a₁ := by
    have hγ := abs_gammaParam_lt_one L
    have hδ_b : |δ_half| < Real.pi / 2 := by
      dsimp only [δ_half]
      rw [abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hγ).1,
        Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hγ).2⟩
    dsimp only [φR]
    have ha1_pi : a₁ ∈ Icc (0 : ℝ) Real.pi := ⟨ha₁_pos.le, (hab₁.trans hb₁_lt_pi).le⟩
    have hρ_a := (abs_le.mp (hρ_b a₁ ha1_pi)).2
    dsimp only [φL]
    linarith [(abs_lt.mp hδ_b).1, Real.pi_pos, le_abs_self L.θ]
  rcases hsplit with hb_left | ha_right
  · obtain ⟨j, hju_mem, hjv_mem⟩ := find_branch_iv φL hφL_cont hφL_mono hspan_L hφLa₁_pos
    obtain ⟨u, hu_mem, hφu⟩ := intermediate_value_Icc hab₁.le hφL_cont hju_mem
    obtain ⟨v, hv_mem, hφv⟩ := intermediate_value_Icc hab₁.le hφL_cont hjv_mem
    have huv : u < v := by
      by_contra hle
      have h1 := hφL_mono.monotoneOn hv_mem hu_mem (not_lt.mp hle)
      linarith
    have hBL_eq : 2 * |L.m| + L.m ^ 2 * Real.pi / 2 + 1 + 1 = B_L := by dsimp only [B_L]; ring
    have h64BL : 64 * B_L ≤ (n : ℝ) :=
      ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hn_gt.le
    have hBL_lt : B_L / μ n < Real.sin η := by
      have h8BL : 8 * B_L / ((2 / Real.pi) * η) ≤ (n : ℝ) :=
        ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))).trans hn_gt.le
      have hpos : 0 < (2 / Real.pi) * η := mul_pos (div_pos two_pos Real.pi_pos) hη_pos
      have hmul : 8 * B_L ≤ (n : ℝ) * ((2 / Real.pi) * η) := (div_le_iff₀ hpos).mp h8BL
      have h1 : B_L / μ n ≤ ((2 / Real.pi) * η) / 4 := by
        have h2 : (n : ℝ) * ((2 / Real.pi) * η) ≤ (2 * μ n) * ((2 / Real.pi) * η) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos.le
        rw [div_le_iff₀ hμ_pos]
        linarith
      linarith [hsin_η, hpos]
    have hμ_ge_R₁L : R₁L ≤ ‖(μ n : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ_pos]
      have h2R : 2 * R₁L ≤ (n : ℝ) :=
        ((le_max_left _ _).trans (le_max_left _ _)).trans hn_gt.le
      linarith
    have happrox : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2),
        |(psi₁Left L (μ n : ℂ) x).re - Real.sin (φL x)| ≤ B_L / μ n := by
      intro x hx
      have hBL1 : (2 * |L.m| + L.m ^ 2 * Real.pi / 2 + 1 + 1) / μ n ≤ 1 := by
        have : Real.sin η ≤ 1 := Real.sin_le_one _
        rw [hBL_eq]; linarith
      have hc := (left_branch_c1_approx L n hMV hV_b hμ_pos hμ_half hμ_le_32n h4MV
        (by norm_num : (0 : ℝ) < 1) (le_refl (1 : ℝ)) rfl hBL1
        (by rw [div_one, ← hBL_eq] at *; exact h64BL)
        (by linarith) (hthm1L (μ n : ℂ) hμ_ge_R₁L)).1 x hx
      simpa only [one_mul, hBL_eq] using hc
    have hu_left : u ∈ Icc (0 : ℝ) (Real.pi / 2) :=
      ⟨(hIcc_ab₁ hu_mem).1, le_trans (le_trans hu_mem.2 hb₁_lt.le) hb_left⟩
    have hv_left : v ∈ Icc (0 : ℝ) (Real.pi / 2) :=
      ⟨(hIcc_ab₁ hv_mem).1, le_trans (le_trans hv_mem.2 hb₁_lt.le) hb_left⟩
    have hgu_sin : Real.sin (φL u) = -(-1 : ℝ) ^ j * Real.sin η := by
      rw [hφu, show (j : ℝ) * Real.pi - η = (-η) + (j : ℝ) * Real.pi by ring,
        Real.sin_add_nat_mul_pi, Real.sin_neg]
      ring
    have hgv_sin : Real.sin (φL v) = (-1 : ℝ) ^ j * Real.sin η := by
      rw [hφv, add_comm ((j : ℝ) * Real.pi) η, Real.sin_add_nat_mul_pi]
    have hgu_b := happrox u hu_left
    have hgv_b := happrox v hv_left
    let gL : ℝ → ℝ := fun x ↦ (psi₁Left L (μ n : ℂ) x).re
    have hgL_cont : ContinuousOn gL (Icc u v) :=
      (Complex.continuous_re.comp_continuousOn (psi_isDiracSolution L (μ n : ℂ)).1).mono
        (fun x hx ↦ ⟨le_trans hu_left.1 hx.1, le_trans hx.2 hv_left.2⟩)
    obtain ⟨x₀, hx₀_mem, hgx₀⟩ : ∃ x₀ ∈ Icc u v, gL x₀ = 0 := by
      rcases Nat.even_or_odd j with he | ho
      · have h1 : (-1 : ℝ) ^ j = 1 := he.neg_one_pow
        rw [hgu_sin, h1] at hgu_b
        rw [hgv_sin, h1] at hgv_b
        have hgu_neg : gL u ≤ 0 := by dsimp only [gL]; linarith [(abs_le.mp hgu_b).2]
        have hgv_pos : 0 ≤ gL v := by dsimp only [gL]; linarith [(abs_le.mp hgv_b).1]
        exact intermediate_value_Icc huv.le hgL_cont ⟨hgu_neg, hgv_pos⟩
      · have h1 : (-1 : ℝ) ^ j = -1 := ho.neg_one_pow
        rw [hgu_sin, h1] at hgu_b
        rw [hgv_sin, h1] at hgv_b
        have hgu_pos : 0 ≤ gL u := by dsimp only [gL]; linarith [(abs_le.mp hgu_b).1]
        have hgv_neg : gL v ≤ 0 := by dsimp only [gL]; linarith [(abs_le.mp hgv_b).2]
        exact intermediate_value_Icc' huv.le hgL_cont ⟨hgv_neg, hgu_pos⟩
    have hx₀_ab₁ : x₀ ∈ Icc a₁ b₁ := ⟨le_trans hu_mem.1 hx₀_mem.1, le_trans hx₀_mem.2 hv_mem.2⟩
    have hx₀_ab : x₀ ∈ Ioo a b :=
      ⟨lt_of_lt_of_le ha₁_gt hx₀_ab₁.1, lt_of_le_of_lt hx₀_ab₁.2 hb₁_lt⟩
    have hx₀_lt_half : x₀ < Real.pi / 2 := lt_of_lt_of_le hx₀_ab.2 hb_left
    have hpsi0 : psi₁ L (μ (2 * k) : ℂ) x₀ = 0 := by
      rw [psi₁_of_lt_half_pi L (μ (2 * k) : ℂ) hx₀_lt_half]
      have him := (psi_im_eq_zero_of_real L (μ (2 * k))
        ⟨hx₀_ab.1.le.trans' ha0, hx₀_ab.2.le.trans hbpi⟩).1
      rw [psi₁_of_lt_half_pi L (μ (2 * k) : ℂ) hx₀_lt_half] at him
      exact Complex.ext hgx₀ him
    have hφx₀_loc : |φL x₀ - (j : ℝ) * Real.pi| ≤ Real.pi / 4 := by
      have h1 : (j : ℝ) * Real.pi - η ≤ φL x₀ := by
        rw [← hφu]; exact hφL_mono.monotoneOn hu_mem hx₀_ab₁ hx₀_mem.1
      have h2 : φL x₀ ≤ (j : ℝ) * Real.pi + η := by
        rw [← hφv]; exact hφL_mono.monotoneOn hx₀_ab₁ hv_mem hx₀_mem.2
      rw [abs_le]; constructor <;> linarith [hη_le_pi4]
    exact ⟨x₀, hx₀_ab, hpsi0, fun _ ↦ ⟨j, by simpa only [φL] using hφx₀_loc⟩,
      fun haR ↦ absurd (lt_of_lt_of_le (lt_of_le_of_lt haR hx₀_ab.1) hx₀_ab.2.le)
        (not_lt.mpr hb_left)⟩
  · obtain ⟨hR_low, hR_pos, hR_sin, _⟩ := right_polar_identity L n
    let T₁ := nodalT1Star L n
    let C₁ := nodalC1Star L n
    let R := Real.sqrt (T₁ ^ 2 + C₁ ^ 2)
    obtain ⟨j, hju_mem, hjv_mem⟩ := find_branch_iv φR hφR_cont hφR_mono hspan_R hφRa₁_pos
    obtain ⟨u, hu_mem, hφu⟩ := intermediate_value_Icc hab₁.le hφR_cont hju_mem
    obtain ⟨v, hv_mem, hφv⟩ := intermediate_value_Icc hab₁.le hφR_cont hjv_mem
    have huv : u < v := by
      by_contra hle
      have h1 := hφR_mono.monotoneOn hv_mem hu_mem (not_lt.mp hle)
      linarith
    have hBR_eq : R_max * |L.m| + R_max * L.m ^ 2 * Real.pi / 2 +
        |sigmaMinus L.σ| * 2 * C_eig * Real.pi + 1 + 1 = B_R := by dsimp only [B_R]; ring
    have hBR_lt : B_R / μ n < R * Real.sin η := by
      have h8BR : 8 * B_R / (R_min * ((2 / Real.pi) * η)) ≤ (n : ℝ) :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))).trans hn_gt.le
      have hpiη : 0 < (2 / Real.pi) * η := mul_pos (div_pos two_pos Real.pi_pos) hη_pos
      have hpos : 0 < R_min * ((2 / Real.pi) * η) := mul_pos hR_min hpiη
      have hmul : 8 * B_R ≤ (n : ℝ) * (R_min * ((2 / Real.pi) * η)) := (div_le_iff₀ hpos).mp h8BR
      have h1 : B_R / μ n ≤ (R_min * ((2 / Real.pi) * η)) / 4 := by
        have h2 : (n : ℝ) * (R_min * ((2 / Real.pi) * η)) ≤
            (2 * μ n) * (R_min * ((2 / Real.pi) * η)) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos.le
        rw [div_le_iff₀ hμ_pos]
        linarith
      have h2 : R_min * ((2 / Real.pi) * η) ≤ R * Real.sin η :=
        mul_le_mul hR_low hsin_η hpiη.le hR_pos.le
      linarith [hpos]
    have hμ_ge_R₁R : R₁R ≤ ‖(μ n : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ_pos]
      have h2R : 2 * R₁R ≤ (n : ℝ) :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans hn_gt.le
      linarith
    have happrox : ∀ x ∈ Icc (Real.pi / 2) Real.pi,
        |(psi₁Right L (μ n : ℂ) x).re - R * Real.sin (φR x)| ≤ B_R / μ n := by
      intro x hx
      have hc := right_branch_c0_approx L n hn_pos hμ_pos hμ_le_2n hC_eig hμ_diff rfl rfl
        (fun y hy ↦ (hthm1R (μ n : ℂ) hμ_ge_R₁R y hy).1) x hx
      simpa only [← hBR_eq] using hc
    have hu_right : u ∈ Icc (Real.pi / 2) Real.pi :=
      ⟨le_trans ha_right (le_trans ha₁_gt.le hu_mem.1), (hIcc_ab₁ hu_mem).2⟩
    have hv_right : v ∈ Icc (Real.pi / 2) Real.pi :=
      ⟨le_trans ha_right (le_trans ha₁_gt.le hv_mem.1), (hIcc_ab₁ hv_mem).2⟩
    have hgu_sin : Real.sin (φR u) = -(-1 : ℝ) ^ j * Real.sin η := by
      rw [hφu, show (j : ℝ) * Real.pi - η = (-η) + (j : ℝ) * Real.pi by ring,
        Real.sin_add_nat_mul_pi, Real.sin_neg]
      ring
    have hgv_sin : Real.sin (φR v) = (-1 : ℝ) ^ j * Real.sin η := by
      rw [hφv, add_comm ((j : ℝ) * Real.pi) η, Real.sin_add_nat_mul_pi]
    have hgu_b := happrox u hu_right
    have hgv_b := happrox v hv_right
    let gR : ℝ → ℝ := fun x ↦ (psi₁Right L (μ n : ℂ) x).re
    have hgR_cont : ContinuousOn gR (Icc u v) :=
      (Complex.continuous_re.comp_continuousOn (psi_isDiracSolution L (μ n : ℂ)).2.2.1).mono
        (fun x hx ↦ ⟨le_trans hu_right.1 hx.1, le_trans hx.2 hv_right.2⟩)
    obtain ⟨x₀, hx₀_mem, hgx₀⟩ : ∃ x₀ ∈ Icc u v, gR x₀ = 0 := by
      rcases Nat.even_or_odd j with he | ho
      · have h1 : (-1 : ℝ) ^ j = 1 := he.neg_one_pow
        rw [hgu_sin, h1] at hgu_b
        rw [hgv_sin, h1] at hgv_b
        have hgu_neg : gR u ≤ 0 := by dsimp only [gR]; linarith [(abs_le.mp hgu_b).2]
        have hgv_pos : 0 ≤ gR v := by dsimp only [gR]; linarith [(abs_le.mp hgv_b).1]
        exact intermediate_value_Icc huv.le hgR_cont ⟨hgu_neg, hgv_pos⟩
      · have h1 : (-1 : ℝ) ^ j = -1 := ho.neg_one_pow
        rw [hgu_sin, h1] at hgu_b
        rw [hgv_sin, h1] at hgv_b
        have hgu_pos : 0 ≤ gR u := by dsimp only [gR]; linarith [(abs_le.mp hgu_b).1]
        have hgv_neg : gR v ≤ 0 := by dsimp only [gR]; linarith [(abs_le.mp hgv_b).2]
        exact intermediate_value_Icc' huv.le hgR_cont ⟨hgv_neg, hgu_pos⟩
    have hx₀_ab₁ : x₀ ∈ Icc a₁ b₁ := ⟨le_trans hu_mem.1 hx₀_mem.1, le_trans hx₀_mem.2 hv_mem.2⟩
    have hx₀_ab : x₀ ∈ Ioo a b :=
      ⟨lt_of_lt_of_le ha₁_gt hx₀_ab₁.1, lt_of_le_of_lt hx₀_ab₁.2 hb₁_lt⟩
    have hx₀_gt_half : Real.pi / 2 < x₀ := lt_of_le_of_lt ha_right hx₀_ab.1
    have hpsi0 : psi₁ L (μ (2 * k) : ℂ) x₀ = 0 := by
      rw [psi₁_of_half_pi_le L (μ (2 * k) : ℂ) hx₀_gt_half.le]
      have him := (psi_im_eq_zero_of_real L (μ (2 * k))
        ⟨hx₀_ab.1.le.trans' ha0, hx₀_ab.2.le.trans hbpi⟩).1
      rw [psi₁_of_half_pi_le L (μ (2 * k) : ℂ) hx₀_gt_half.le] at him
      exact Complex.ext hgx₀ him
    have hφx₀_loc : |φR x₀ - (j : ℝ) * Real.pi| ≤ Real.pi / 4 := by
      have h1 : (j : ℝ) * Real.pi - η ≤ φR x₀ := by
        rw [← hφu]; exact hφR_mono.monotoneOn hu_mem hx₀_ab₁ hx₀_mem.1
      have h2 : φR x₀ ≤ (j : ℝ) * Real.pi + η := by
        rw [← hφv]; exact hφR_mono.monotoneOn hx₀_ab₁ hv_mem hx₀_mem.2
      rw [abs_le]; constructor <;> linarith [hη_le_pi4]
    refine ⟨x₀, hx₀_ab, hpsi0, fun hbL ↦ absurd (lt_of_le_of_lt ha_right hx₀_ab.1) (by linarith),
      fun _ hT₁₀ ↦ ?_⟩
    have hT₁_even : nodalT1Star L n ≠ 0 := by
      have h1 : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (0 : ℕ) := by
        dsimp only [n]; rw [pow_mul, pow_zero]; norm_num
      rw [nodalT1Star_def] at hT₁₀ ⊢
      simpa only [h1] using hT₁₀
    let s : ℝ := if 0 < T₁ then 1 else -1
    have hs_T₁ : s * T₁ = |T₁| := by
      dsimp only [s]; split_ifs with h
      · rw [one_mul, abs_of_pos h]
      · rw [neg_one_mul, abs_of_nonpos (not_lt.mp h)]
    have hsqrt : Real.sqrt (1 + (C₁ / T₁) ^ 2) = R / |T₁| := by
      have h1 : 1 + (C₁ / T₁) ^ 2 = (T₁ ^ 2 + C₁ ^ 2) / T₁ ^ 2 := by
        rw [div_pow, one_add_div (pow_ne_zero 2 hT₁_even)]
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]
    have hsin_α : Real.sin (Real.arctan (C₁ / T₁)) = s * C₁ / R := by
      rw [Real.sin_arctan, hsqrt]
      have h1 : C₁ / T₁ / (R / |T₁|) = C₁ * (|T₁| / T₁) / R := by
        field_simp [hT₁_even, hR_pos.ne']
      have h2 : |T₁| / T₁ = s := by rw [← hs_T₁, mul_div_cancel_right₀ s hT₁_even]
      rw [h1, h2]; ring
    have hcos_α : Real.cos (Real.arctan (C₁ / T₁)) = s * T₁ / R := by
      rw [Real.cos_arctan, hsqrt, ← hs_T₁]; field_simp [hT₁_even, hR_pos.ne']
    let d : ℝ := (-L.θ + Real.pi / 2 + δ_half) + Real.arctan (C₁ / T₁)
    have hsin_d0 : Real.sin d = 0 := by
      have h0 := hR_sin (Real.arctan (C₁ / T₁))
      have harg : (Real.arctan (C₁ / T₁) - L.θ + Real.pi / 2) + δ_half = d := by
        dsimp only [d]; ring
      rw [harg, hsin_α, hcos_α] at h0
      have hrhs : (s * C₁ / R) * T₁ - (s * T₁ / R) * C₁ = 0 := by ring
      rw [hrhs] at h0
      exact (mul_eq_zero.mp h0).resolve_left hR_pos.ne'
    obtain ⟨m_shift, hm_shift⟩ := Real.sin_eq_zero_iff.mp hsin_d0
    let j' : ℤ := (j : ℤ) + (-m_shift)
    have hsh : |(μ n * x₀ - rho L.V x₀) -
        ((j' : ℝ) * Real.pi + Real.arctan (C₁ / T₁))| ≤ Real.pi / 4 := by
      have heq_v : (μ n * x₀ - rho L.V x₀) - ((j' : ℝ) * Real.pi + Real.arctan (C₁ / T₁)) =
          φR x₀ - (j : ℝ) * Real.pi := by
        have hm' : (m_shift : ℝ) * Real.pi = d := hm_shift
        dsimp only [j', φR, φL, δ_half]
        dsimp only [d] at hm'
        push_cast
        linarith
      rwa [heq_v]
    have hj'_nn : 0 ≤ j' := by
      have hα_b : |Real.arctan (C₁ / T₁)| < Real.pi / 2 := Real.abs_arctan_lt_pi_div_two _
      have hx₀_pi : x₀ ∈ Icc (0 : ℝ) Real.pi := ⟨hx₀_ab.1.le.trans' ha0, hx₀_ab.2.le.trans hbpi⟩
      have hρ_x₀ : rho L.V x₀ ≤ Mρ := (abs_le.mp (hρ_b x₀ hx₀_pi)).2
      have hμx_gt : Mρ + Real.pi < μ n * x₀ := by
        have h1 : μ n * a₁ ≤ μ n * x₀ := mul_le_mul_of_nonneg_left hx₀_ab₁.1 hμ_pos.le
        linarith [hμa_big, abs_nonneg L.θ]
      have hsh_hi : (μ n * x₀ - rho L.V x₀) - ((j' : ℝ) * Real.pi + Real.arctan (C₁ / T₁)) ≤
          Real.pi / 4 := (abs_le.mp hsh).2
      have hj'_pos : 0 < (j' : ℝ) * Real.pi := by linarith [(abs_lt.mp hα_b).2, Real.pi_pos]
      have hj'_gt0 : (0 : ℤ) < j' := by
        by_contra hle
        have hle0 : (j' : ℝ) ≤ 0 := Int.cast_nonpos.mpr (not_lt.mp hle)
        exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hle0 Real.pi_pos.le) hj'_pos
      exact hj'_gt0.le
    refine ⟨j'.toNat, ?_⟩
    have htoNat : (j'.toNat : ℝ) = (j' : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj'_nn
    rw [htoNat]
    exact hsh

/-- Density of the even-indexed nodal set $E_0$ in $[0, \pi]$. -/
theorem evenNodalSet_dense (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ)
    {N₀ : ℕ} {C_eig : ℝ} (hC_eig : 0 ≤ C_eig)
    (hμ_asymp : ∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
      |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ)) :
    ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → b ≤ Real.pi →
      ∃ x ∈ Ioo a b, x ∈ evenNodalSet L μ := by
  intro a b ha0 hab hbpi
  obtain ⟨a', b', ha'0, ha'b', hb'pi, hsub, hsplit⟩ :
      ∃ a' b' : ℝ, 0 ≤ a' ∧ a' < b' ∧ b' ≤ Real.pi ∧ Ioo a' b' ⊆ Ioo a b ∧
        (b' ≤ Real.pi / 2 ∨ Real.pi / 2 ≤ a') := by
    by_cases hle : a < Real.pi / 2
    · refine ⟨a, min b (Real.pi / 2), ha0, lt_min hab hle, (min_le_left _ _).trans hbpi,
        fun x hx ↦ ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩, Or.inl (min_le_right _ _)⟩
    · refine ⟨a, b, ha0, hab, hbpi, Subset.rfl, Or.inr (not_lt.mp hle)⟩
  obtain ⟨K, hK⟩ := nodal_density_even L μ hC_eig hμ_asymp ha'0 ha'b' hb'pi hsplit
  let k := max K 1
  obtain ⟨x, hx_ab', hpsi0, _⟩ := hK k (le_max_left K 1)
  have hx_ab := hsub hx_ab'
  have hx_0pi : x ∈ Ioo (0 : ℝ) Real.pi := ⟨lt_of_le_of_lt ha0 hx_ab.1, lt_of_lt_of_le hx_ab.2 hbpi⟩
  exact ⟨x, hx_ab, hx_0pi, k, le_max_right K 1, hpsi0⟩

/-- Density of the full nodal set $E$ in $[0, \pi]$. -/
theorem nodalSet_dense (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ)
    {N₀ : ℕ} {C_eig : ℝ} (hC_eig : 0 ≤ C_eig)
    (hμ_asymp : ∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
      |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ)) :
    ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → b ≤ Real.pi →
      ∃ x ∈ Ioo a b, x ∈ nodalSet L μ := by
  intro a b ha0 hab hbpi
  obtain ⟨x, hx_ab, hxE₀⟩ := evenNodalSet_dense L μ hC_eig hμ_asymp ha0 hab hbpi
  exact ⟨x, hx_ab, evenNodalSet_subset_nodalSet L μ hxE₀⟩

end

end Papers.arxiv_2503_01403
