module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2503_01403.NodalCountBounds
import Papers.arxiv_2503_01403.NodalCountCases
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Node Count, Strict Ordering, and Branch Localization (Lemma 1)

This module proves the counting and ordering part of Lemma 1 of Keskin
(`arXiv:2503.01403v1`, Section 3):

- `nodal_count_and_ordering`: for $\theta, \beta \in [0, \pi)$ lying in the same half-interval
  $[0, \pi/2)$ or $(\pi/2, \pi)$, for all sufficiently large $n \ge 1$ the function
  $\psi_1(x, \mu_n)$ has **exact** $n$ simple nodes
  $0 < x_n^0 < x_n^1 < \dots < x_n^{n-1} < \pi$, each localized in its respective asymptotic phase
  branch (on $[0, \pi/2)$, and on $(\pi/2, \pi]$ whenever $T_1^*(n) \ne 0$) so that
  `node_left_asymp` and `node_right_asymp` apply.

## Source correspondence

- Lemma 1 (existence, count $n$, and ordering $0 < x_n^0 < x_n^1 < \dots < x_n^{n-1} < \pi$):
  `main.tex`, lines 495–501.
-/

open Complex MeasureTheory Set Filter

namespace Papers.arxiv_2503_01403

public section

private lemma sin_zpow_pos {k : ℤ} {u : ℝ} (hu1 : (k : ℝ) * Real.pi < u)
    (hu2 : u < ((k + 1 : ℤ) : ℝ) * Real.pi) : 0 < (-1 : ℝ) ^ k * Real.sin u := by
  have heq : u = (u - (k : ℝ) * Real.pi) + (k : ℝ) * Real.pi := by ring
  have hs : (-1 : ℝ) ^ k * Real.sin u = Real.sin (u - (k : ℝ) * Real.pi) := by
    conv_lhs => rw [heq, Real.sin_add_int_mul_pi, ← mul_assoc, ← mul_zpow, neg_one_mul,
      neg_neg, one_zpow, one_mul]
  rw [hs]
  push_cast at hu2
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private lemma sin_zpow_neg {k : ℤ} {u : ℝ} (hu1 : ((k - 1 : ℤ) : ℝ) * Real.pi < u)
    (hu2 : u < (k : ℝ) * Real.pi) : (-1 : ℝ) ^ k * Real.sin u < 0 := by
  have heq : u = (u - (k : ℝ) * Real.pi) + (k : ℝ) * Real.pi := by ring
  have hs : (-1 : ℝ) ^ k * Real.sin u = Real.sin (u - (k : ℝ) * Real.pi) := by
    conv_lhs => rw [heq, Real.sin_add_int_mul_pi, ← mul_assoc, ← mul_zpow, neg_one_mul,
      neg_neg, one_zpow, one_mul]
  rw [hs]
  push_cast at hu1
  have hpos : 0 < Real.sin ((k : ℝ) * Real.pi - u) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [show u - (k : ℝ) * Real.pi = -((k : ℝ) * Real.pi - u) by ring, Real.sin_neg]
  linarith

private lemma psi₁_eq_zero_iff_left_re (L : DiscontinuousDiracProblem) (μ_n : ℝ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (Real.pi / 2)) (hlt : x < Real.pi / 2) :
    psi₁ L (μ_n : ℂ) x = 0 ↔ (psi₁Left L (μ_n : ℂ) x).re = 0 := by
  have hhalf_pi_R : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  rw [psi₁_of_lt_half_pi L (μ_n : ℂ) hlt]
  have him := (psi_im_eq_zero_of_real L μ_n ⟨hx.1, hx.2.trans hhalf_pi_R.le⟩).1
  rw [psi₁_of_lt_half_pi L (μ_n : ℂ) hlt] at him
  constructor
  · intro h0; rw [h0, Complex.zero_re]
  · intro h0; exact Complex.ext h0 him

private lemma psi₁_eq_zero_iff_right_re (L : DiscontinuousDiracProblem) (μ_n : ℝ) {x : ℝ}
    (hx : x ∈ Icc (Real.pi / 2) Real.pi) :
    psi₁ L (μ_n : ℂ) x = 0 ↔ (psi₁Right L (μ_n : ℂ) x).re = 0 := by
  have hhalf_pi_L : (0 : ℝ) < Real.pi / 2 := by positivity
  rw [psi₁_of_half_pi_le L (μ_n : ℂ) hx.1]
  have him := (psi_im_eq_zero_of_real L μ_n ⟨hhalf_pi_L.le.trans hx.1, hx.2⟩).1
  rw [psi₁_of_half_pi_le L (μ_n : ℂ) hx.1] at him
  constructor
  · intro h0; rw [h0, Complex.zero_re]
  · intro h0; exact Complex.ext h0 him

private lemma nodal_right_range_of_win (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ) (n : ℕ)
    {k_R j₀ : ℤ}
    (hwinR_at_xR : |((μ n * (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) -
        rho L.V (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) - L.θ + Real.pi / 2) +
        (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))) - (k_R : ℝ) * Real.pi| ≤ Real.pi / 4)
    (hj_end_low : ((j₀ + (n : ℤ) - 1 : ℤ) : ℝ) * Real.pi <
      (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
        (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))) :
    ∀ j : ℤ, k_R + 1 ≤ j → j ≤ j₀ + (n : ℤ) - 1 →
      (μ n * (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) -
          rho L.V (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) < (j : ℝ) * Real.pi ∧
        (j : ℝ) * Real.pi <
          (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
            (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) := by
  intro j hj1 hj2
  have h1 : (μ n * (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) -
        rho L.V (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) - L.θ + Real.pi / 2) +
        (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) < ((k_R + 1 : ℤ) : ℝ) * Real.pi := by
    have hle := (abs_le.mp hwinR_at_xR).2
    push_cast; linarith only [hle, Real.pi_pos]
  exact ⟨lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj1) Real.pi_pos.le),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj2) Real.pi_pos.le) hj_end_low⟩

private lemma nodal_count_assemble (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ) (n : ℕ)
    {j₀ : ℤ} (hj₀_nonneg : 0 ≤ j₀)
    (hright_shift_step : ∀ (x_node_k : ℝ) (j_k : ℤ),
      x_node_k ∈ Icc (0 : ℝ) Real.pi →
      Real.pi / 2 < x_node_k →
      |((μ n * x_node_k - rho L.V x_node_k - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))) -
        (j_k : ℝ) * Real.pi| ≤ Real.pi / 4 →
      nodalT1Star L n ≠ 0 →
      ∃ j : ℕ, |(μ n * x_node_k - rho L.V x_node_k) -
        ((j : ℝ) * Real.pi + Real.arctan (nodalC1Star L n / nodalT1Star L n))| ≤ Real.pi / 2)
    (x_node : Fin n → ℝ) (hx_mono : StrictMono x_node)
    (hx_mem : ∀ k : Fin n, x_node k ∈ Ioo (0 : ℝ) Real.pi)
    (hx_zero : ∀ k : Fin n, psi₁ L (μ n : ℂ) (x_node k) = 0)
    (hx_all : ∀ x ∈ Icc (0 : ℝ) Real.pi, psi₁ L (μ n : ℂ) x = 0 → ∃ k : Fin n, x_node k = x)
    (hx_branch : ∀ k : Fin n,
      (x_node k < Real.pi / 2 ∧
        |(μ n * x_node k - rho L.V (x_node k) - L.θ + Real.pi / 2) -
          ((j₀ + (k : ℤ) : ℤ) : ℝ) * Real.pi| ≤ Real.pi / 4) ∨
      (Real.pi / 2 < x_node k ∧
        |((μ n * x_node k - rho L.V (x_node k) - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))) -
          ((j₀ + (k : ℤ) : ℤ) : ℝ) * Real.pi| ≤ Real.pi / 4)) :
    ∃ x_node' : Fin n → ℝ,
      StrictMono x_node' ∧
      (∀ k : Fin n, x_node' k ∈ Ioo (0 : ℝ) Real.pi) ∧
      (∀ x ∈ Icc (0 : ℝ) Real.pi, psi₁ L (μ n : ℂ) x = 0 ↔ ∃ k : Fin n, x_node' k = x) ∧
      (∀ k : Fin n, x_node' k < Real.pi / 2 →
        ∃ j : ℕ, |(μ n * x_node' k - rho L.V (x_node' k) - L.θ + Real.pi / 2) -
          (j : ℝ) * Real.pi| ≤ Real.pi / 2) ∧
      (nodalT1Star L n ≠ 0 → ∀ k : Fin n, Real.pi / 2 < x_node' k →
        ∃ j : ℕ, |(μ n * x_node' k - rho L.V (x_node' k)) -
          ((j : ℝ) * Real.pi + Real.arctan (nodalC1Star L n / nodalT1Star L n))| ≤
          Real.pi / 2) := by
  refine ⟨x_node, hx_mono, hx_mem, fun x hx ↦ ⟨hx_all x hx, ?_⟩, ?_, ?_⟩
  · rintro ⟨k, rfl⟩; exact hx_zero k
  · intro k hk_lt
    rcases hx_branch k with ⟨_, hφ_b⟩ | ⟨hgt, _⟩
    · have hj_nn : 0 ≤ j₀ + (k : ℤ) := by omega
      refine ⟨(j₀ + (k : ℤ)).toNat, ?_⟩
      have hcast : ((j₀ + (k : ℤ)).toNat : ℝ) = ((j₀ + (k : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hj_nn
      rw [hcast]
      exact le_trans hφ_b (by linarith only [Real.pi_pos])
    · linarith only [hk_lt, hgt]
  · intro hT₁_ne k hk_gt
    rcases hx_branch k with ⟨hlt, _⟩ | ⟨_, hφ_b⟩
    · linarith only [hk_gt, hlt]
    · exact hright_shift_step (x_node k) (j₀ + (k : ℤ))
        ⟨(hx_mem k).1.le, (hx_mem k).2.le⟩ hk_gt hφ_b hT₁_ne

private lemma nodal_left_index_of_zero (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ) (n : ℕ)
    {j₀ k_L : ℤ} {zL : ℤ → ℝ} {x : ℝ}
    (hx_ge : 0 ≤ x) (hx_lt : x < Real.pi / 2)
    (hpsi0 : psi₁ L (μ n : ℂ) x = 0)
    (hzL_all : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2), (psi₁Left L (μ n : ℂ) x).re = 0 →
      ∃ j : ℤ, μ n * 0 - rho L.V 0 - L.θ + Real.pi / 2 < (j : ℝ) * Real.pi ∧
        (j : ℝ) * Real.pi < μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2 ∧
        zL j = x)
    (hj₀_low : (j₀ : ℝ) * Real.pi - Real.pi < μ n * 0 - rho L.V 0 - L.θ + Real.pi / 2)
    (hkL_hi : μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2 <
      ((k_L + 1 : ℤ) : ℝ) * Real.pi)
    (hkL_le_end : k_L ≤ j₀ + (n : ℤ) - 1) :
    ∃ k : Fin n, j₀ + (k : ℤ) ≤ k_L ∧ zL (j₀ + (k : ℤ)) = x := by
  have hgx0 := (psi₁_eq_zero_iff_left_re L (μ n) ⟨hx_ge, hx_lt.le⟩ hx_lt).mp hpsi0
  obtain ⟨j, hja, hjb, hzx⟩ := hzL_all x ⟨hx_ge, hx_lt.le⟩ hgx0
  have hj_lo : j₀ ≤ j := by
    have : ((j₀ - 1 : ℤ) : ℝ) * Real.pi < (j : ℝ) * Real.pi := by
      push_cast; linarith only [hj₀_low, hja]
    have : j₀ - 1 < j := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp this)
    omega
  have hj_hi : j ≤ k_L := by
    have : (j : ℝ) * Real.pi < ((k_L + 1 : ℤ) : ℝ) * Real.pi := lt_trans hjb hkL_hi
    have : j < k_L + 1 := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp this)
    omega
  let k : Fin n := ⟨(j - j₀).toNat, by omega⟩
  have hjk_eq : j₀ + (k : ℤ) = j := by dsimp only [k]; omega
  exact ⟨k, by omega, hjk_eq ▸ hzx⟩

private lemma nodal_right_index_of_zero (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ) (n : ℕ)
    {j₀ k_R_min : ℤ} {x_lo : ℝ} {zR : ℤ → ℝ} {x : ℝ}
    (hx_lo : x_lo ≤ x) (hx_pi : x ≤ Real.pi) (hgx0 : (psi₁Right L (μ n : ℂ) x).re = 0)
    (hzR_all : ∀ x ∈ Icc x_lo Real.pi, (psi₁Right L (μ n : ℂ) x).re = 0 →
      ∃ j : ℤ,
        (μ n * x_lo - rho L.V x_lo - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) < (j : ℝ) * Real.pi ∧
        (j : ℝ) * Real.pi <
          (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
            (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) ∧
        zR j = x)
    (hkR_lo : ((k_R_min - 1 : ℤ) : ℝ) * Real.pi <
      (μ n * x_lo - rho L.V x_lo - L.θ + Real.pi / 2) +
        (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))
    (hj_end_hi : (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
        (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) < ((j₀ + (n : ℤ) : ℤ) : ℝ) * Real.pi)
    (hj₀_le : j₀ ≤ k_R_min) :
    ∃ k : Fin n, k_R_min ≤ j₀ + (k : ℤ) ∧ zR (j₀ + (k : ℤ)) = x := by
  obtain ⟨j, hja, hjb, hzx⟩ := hzR_all x ⟨hx_lo, hx_pi⟩ hgx0
  have hj_lo : k_R_min ≤ j := by
    have : ((k_R_min - 1 : ℤ) : ℝ) * Real.pi < (j : ℝ) * Real.pi := lt_trans hkR_lo hja
    have : k_R_min - 1 < j := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp this)
    omega
  have hj_hi : j ≤ j₀ + (n : ℤ) - 1 := by
    have : (j : ℝ) * Real.pi < ((j₀ + (n : ℤ) : ℤ) : ℝ) * Real.pi := lt_trans hjb hj_end_hi
    have : j < j₀ + (n : ℤ) := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp this)
    omega
  let k : Fin n := ⟨(j - j₀).toNat, by omega⟩
  have hjk_eq : j₀ + (k : ℤ) = j := by dsimp only [k]; omega
  exact ⟨k, by omega, hjk_eq ▸ hzx⟩

private lemma nodal_count_case1 (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ) (n : ℕ)
    {c_θ c_split c_Rmid B_L1 B_R1 : ℝ}
    (hc_θ : 0 < c_θ) (hc_split : 0 < c_split) (hc_Rmid : 0 < c_Rmid)
    (hR_pos : 0 < Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2))
    (hφL_mono : StrictMonoOn (fun x ↦ μ n * x - rho L.V x - L.θ + Real.pi / 2)
      (Icc (0 : ℝ) (Real.pi / 2)))
    (hφR_mono : StrictMonoOn
      (fun x ↦ (μ n * x - rho L.V x - L.θ + Real.pi / 2) +
        (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))
      (Icc (Real.pi / 2) Real.pi))
    (hφL'_pos : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < μ n - L.V x)
    (hφR'_pos : ∀ x ∈ Icc (Real.pi / 2) Real.pi, 0 < μ n - L.V x)
    (hgL_approx : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2),
      |(psi₁Left L (μ n : ℂ) x).re -
        1 * Real.sin (μ n * x - rho L.V x - L.θ + Real.pi / 2)| ≤ (B_L1 + 1) / μ n)
    (hgL'_approx : ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2),
      |(-(μ n - L.V x) * (psi₂Left L (μ n : ℂ) x).re -
          L.m * (psi₂Left L (μ n : ℂ) x).re) -
        (μ n - L.V x) * 1 * Real.cos (μ n * x - rho L.V x - L.θ + Real.pi / 2)| <
        (μ n - L.V x) * 1 / 2)
    (hgR_approx : ∀ x ∈ Icc (Real.pi / 2) Real.pi,
      |(psi₁Right L (μ n : ℂ) x).re -
        Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2) *
          Real.sin ((μ n * x - rho L.V x - L.θ + Real.pi / 2) +
            (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))| ≤ (B_R1 + 1) / μ n)
    (hgR'_approx : ∀ x ∈ Ioo (Real.pi / 2) Real.pi,
      |(-(μ n - L.V x) * (psi₂Right L (μ n : ℂ) x).re -
          L.m * (psi₂Right L (μ n : ℂ) x).re) -
        (μ n - L.V x) * Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2) *
          Real.cos ((μ n * x - rho L.V x - L.θ + Real.pi / 2) +
            (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))| <
        (μ n - L.V x) * Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2) / 2)
    (hsin_φL0 : min c_θ c_split ≤ |Real.sin (μ n * 0 - rho L.V 0 - L.θ + Real.pi / 2)|)
    (hsin_φR_pi : c_Rmid ≤ |Real.sin ((μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
      (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))|)
    (hδL : (B_L1 + 1) / μ n < 1 * ((2 / Real.pi) * min (min c_θ c_split) (Real.pi / 4)))
    (hδR : (B_R1 + 1) / μ n < Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2) *
      ((2 / Real.pi) * min c_Rmid (Real.pi / 4)))
    (hmidL_far : c_split ≤ |Real.sin (μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ +
        Real.pi / 2)| →
      (psi₁Left L (μ n : ℂ) (Real.pi / 2)).re ≠ 0 ∧
      0 < (psi₁Left L (μ n : ℂ) (Real.pi / 2)).re *
        Real.sin (μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2))
    (hmidR_far : c_Rmid ≤ |Real.sin ((μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ +
        Real.pi / 2) + (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))| →
      (psi₁Right L (μ n : ℂ) (Real.pi / 2)).re ≠ 0 ∧
      0 < (psi₁Right L (μ n : ℂ) (Real.pi / 2)).re *
        (Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2) *
          Real.sin ((μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2) +
            (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))))
    {j₀ : ℤ} (hj₀_nonneg : 0 ≤ j₀)
    (hj₀_low : (j₀ : ℝ) * Real.pi - Real.pi < μ n * 0 - rho L.V 0 - L.θ + Real.pi / 2)
    (hj₀_hi : μ n * 0 - rho L.V 0 - L.θ + Real.pi / 2 < (j₀ : ℝ) * Real.pi)
    (hj_end_low : ((j₀ + (n : ℤ) - 1 : ℤ) : ℝ) * Real.pi <
      (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
        (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))
    (hj_end_hi : (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
        (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) < ((j₀ + (n : ℤ) : ℤ) : ℝ) * Real.pi)
    (hright_shift_step : ∀ (x_node_k : ℝ) (j_k : ℤ),
      x_node_k ∈ Icc (0 : ℝ) Real.pi →
      Real.pi / 2 < x_node_k →
      |((μ n * x_node_k - rho L.V x_node_k - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))) -
        (j_k : ℝ) * Real.pi| ≤ Real.pi / 4 →
      nodalT1Star L n ≠ 0 →
      ∃ j : ℕ, |(μ n * x_node_k - rho L.V x_node_k) -
        ((j : ℝ) * Real.pi + Real.arctan (nodalC1Star L n / nodalT1Star L n))| ≤ Real.pi / 2)
    (hmidL : c_split ≤ |Real.sin (μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ +
      Real.pi / 2)|)
    (hmidR : c_Rmid ≤ |Real.sin ((μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ +
      Real.pi / 2) + (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))|) :
    ∃ x_node : Fin n → ℝ,
      StrictMono x_node ∧
      (∀ k : Fin n, x_node k ∈ Ioo (0 : ℝ) Real.pi) ∧
      (∀ x ∈ Icc (0 : ℝ) Real.pi, psi₁ L (μ n : ℂ) x = 0 ↔ ∃ k : Fin n, x_node k = x) ∧
      (∀ k : Fin n, x_node k < Real.pi / 2 →
        ∃ j : ℕ, |(μ n * x_node k - rho L.V (x_node k) - L.θ + Real.pi / 2) -
          (j : ℝ) * Real.pi| ≤ Real.pi / 2) ∧
      (nodalT1Star L n ≠ 0 → ∀ k : Fin n, Real.pi / 2 < x_node k →
        ∃ j : ℕ, |(μ n * x_node k - rho L.V (x_node k)) -
          ((j : ℝ) * Real.pi + Real.arctan (nodalC1Star L n / nodalT1Star L n))| ≤
          Real.pi / 2) := by
  set gL : ℝ → ℝ := fun x ↦ (psi₁Left L (μ n : ℂ) x).re
  set gR : ℝ → ℝ := fun x ↦ (psi₁Right L (μ n : ℂ) x).re
  set φL : ℝ → ℝ := fun x ↦ μ n * x - rho L.V x - L.θ + Real.pi / 2
  set δ_half : ℝ := -(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)
  set φR : ℝ → ℝ := fun x ↦ φL x + δ_half
  set R : ℝ := Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2)
  have hhalf_pi_L : (0 : ℝ) < Real.pi / 2 := by positivity
  have hhalf_pi_R : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hj₁_half : psi₁Right L (μ n : ℂ) (Real.pi / 2) =
      (L.σ : ℂ) * psi₁Left L (μ n : ℂ) (Real.pi / 2) :=
    (psi_isDiracSolution L (μ n : ℂ)).2.2.2.2.2.2.1
  have hg_half_eq : gR (Real.pi / 2) = L.σ * gL (Real.pi / 2) := by
    dsimp only [gR, gL]
    rw [hj₁_half, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hgL_cont : ContinuousOn gL (Icc (0 : ℝ) (Real.pi / 2)) :=
    Complex.continuous_re.comp_continuousOn (psi_isDiracSolution L (μ n : ℂ)).1
  have hgR_cont : ContinuousOn gR (Icc (Real.pi / 2) Real.pi) :=
    Complex.continuous_re.comp_continuousOn (psi_isDiracSolution L (μ n : ℂ)).2.2.1
  have hφL_cont : ContinuousOn φL (Icc (0 : ℝ) (Real.pi / 2)) := by
    change ContinuousOn (fun t ↦ μ n * t - rho L.V t - L.θ + Real.pi / 2)
      (Icc (0 : ℝ) (Real.pi / 2))
    exact ((((continuous_const.mul continuous_id).sub L.continuous_rho).sub
      continuous_const).add continuous_const).continuousOn
  have hφR_cont : ContinuousOn φR (Icc (Real.pi / 2) Real.pi) := by
    change ContinuousOn (fun t ↦ (μ n * t - rho L.V t - L.θ + Real.pi / 2) + δ_half)
      (Icc (Real.pi / 2) Real.pi)
    exact (((((continuous_const.mul continuous_id).sub L.continuous_rho).sub
      continuous_const).add continuous_const).add continuous_const).continuousOn
  have hγ := abs_gammaParam_lt_one L
  have hδ_b : |δ_half| < Real.pi / 2 := by
    dsimp only [δ_half]
    rw [abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hγ).1,
      Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hγ).2⟩
  have hpsi_eq_gL : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) (Real.pi / 2) → x < Real.pi / 2 →
      (psi₁ L (μ n : ℂ) x = 0 ↔ gL x = 0) :=
    fun hx hlt ↦ psi₁_eq_zero_iff_left_re L (μ n) hx hlt
  have hpsi_eq_gR : ∀ {x : ℝ}, x ∈ Icc (Real.pi / 2) Real.pi →
      (psi₁ L (μ n : ℂ) x = 0 ↔ gR x = 0) :=
    fun hx ↦ psi₁_eq_zero_iff_right_re L (μ n) hx
  obtain ⟨hgL_half_ne, hgL_sgn⟩ := hmidL_far hmidL
  obtain ⟨hgR_half_ne, hgR_sgn⟩ := hmidR_far hmidR
  have hsign_half : 0 < Real.sin (φL (Real.pi / 2)) * Real.sin (φR (Real.pi / 2)) := by
    have hg_prod : 0 < (L.σ * gL (Real.pi / 2) ^ 2 * R) *
        (Real.sin (φL (Real.pi / 2)) * Real.sin (φR (Real.pi / 2))) := by
      have hid : (L.σ * gL (Real.pi / 2) ^ 2 * R) *
          (Real.sin (φL (Real.pi / 2)) * Real.sin (φR (Real.pi / 2))) =
          (gL (Real.pi / 2) * Real.sin (φL (Real.pi / 2))) *
          (gR (Real.pi / 2) * (R * Real.sin (φR (Real.pi / 2)))) := by
        rw [hg_half_eq]; ring
      rw [hid]
      exact mul_pos hgL_sgn hgR_sgn
    have hpre : 0 < L.σ * gL (Real.pi / 2) ^ 2 * R :=
      mul_pos (mul_pos L.hσ (sq_pos_of_ne_zero hgL_half_ne)) hR_pos
    exact (mul_pos_iff_of_pos_left hpre).mp hg_prod
  obtain ⟨zL, hzL_mem, hzL_mono, hzL_all⟩ := count_zeros_sin_perturbed hhalf_pi_L zero_lt_one
    (lt_min hc_θ hc_split) hgL_cont
    (fun x hx ↦ psi₁_left_re_deriv L (μ n) hx) hφL_cont
    hφL_mono (fun x hx ↦ hφL'_pos x ⟨hx.1.le, hx.2.le⟩)
    hgL_approx hgL'_approx hsin_φL0 (le_trans (min_le_right _ _) hmidL) hδL
  obtain ⟨zR, hzR_mem, hzR_mono, hzR_all⟩ := count_zeros_sin_perturbed hhalf_pi_R hR_pos
    hc_Rmid hgR_cont
    (fun x hx ↦ psi₁_right_re_deriv L (μ n) hx) hφR_cont
    hφR_mono (fun x hx ↦ hφR'_pos x ⟨hx.1.le, hx.2.le⟩)
    hgR_approx hgR'_approx hmidR hsin_φR_pi hδR
  let k_half : ℤ := ⌊φL (Real.pi / 2) / Real.pi⌋
  have hkL1 : (k_half : ℝ) * Real.pi ≤ φL (Real.pi / 2) := by
    have := Int.floor_le (φL (Real.pi / 2) / Real.pi)
    rwa [le_div_iff₀ Real.pi_pos] at this
  have hk_L2 : φL (Real.pi / 2) < ((k_half + 1 : ℤ) : ℝ) * Real.pi := by
    have := Int.lt_floor_add_one (φL (Real.pi / 2) / Real.pi)
    push_cast; rwa [div_lt_iff₀ Real.pi_pos] at this
  have hk_L1 : (k_half : ℝ) * Real.pi < φL (Real.pi / 2) := by
    rcases eq_or_lt_of_le hkL1 with h | h
    · exfalso
      have hs0 : Real.sin (φL (Real.pi / 2)) = 0 := by rw [← h, Real.sin_int_mul_pi]
      rw [hs0, zero_mul] at hsign_half
      exact lt_irrefl _ hsign_half
    · exact h
  have hk_R1 : (k_half : ℝ) * Real.pi < φR (Real.pi / 2) := by
    by_contra hle
    have hge := not_lt.mp hle
    have hdiff_lo : ((k_half : ℝ) * Real.pi - Real.pi / 2) < φR (Real.pi / 2) := by
      dsimp only [φR]; linarith [(abs_lt.mp hδ_b).1]
    have hR_lt : φR (Real.pi / 2) < (k_half : ℝ) * Real.pi := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · exfalso
        have hs0 : Real.sin (φR (Real.pi / 2)) = 0 := by rw [heq, Real.sin_int_mul_pi]
        rw [hs0, mul_zero] at hsign_half; exact lt_irrefl _ hsign_half
      · exact hlt
    have hsL := sin_zpow_pos hk_L1 hk_L2
    have hsR := sin_zpow_neg (by push_cast; linarith) hR_lt
    have hneg_prod : ((-1 : ℝ) ^ k_half * Real.sin (φL (Real.pi / 2))) *
        ((-1 : ℝ) ^ k_half * Real.sin (φR (Real.pi / 2))) < 0 := mul_neg_of_pos_of_neg hsL hsR
    have hsq : ((-1 : ℝ) ^ k_half * Real.sin (φL (Real.pi / 2))) *
        ((-1 : ℝ) ^ k_half * Real.sin (φR (Real.pi / 2))) =
        Real.sin (φL (Real.pi / 2)) * Real.sin (φR (Real.pi / 2)) := by
      have : (-1 : ℝ) ^ k_half * (-1 : ℝ) ^ k_half = 1 := by rw [← mul_zpow]; norm_num
      linear_combination (Real.sin (φL (Real.pi / 2)) * Real.sin (φR (Real.pi / 2))) * this
    linarith
  have hk_R2 : φR (Real.pi / 2) < ((k_half + 1 : ℤ) : ℝ) * Real.pi := by
    by_contra hle
    have hge := not_lt.mp hle
    have hdiff_hi : φR (Real.pi / 2) < ((k_half + 1 + 1 : ℤ) : ℝ) * Real.pi := by
      dsimp only [φR]
      push_cast at hk_L2 ⊢
      linarith [(abs_lt.mp hδ_b).2, Real.pi_pos]
    have hR_gt : ((k_half + 1 : ℤ) : ℝ) * Real.pi < φR (Real.pi / 2) := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · exfalso
        have hs0 : Real.sin (φR (Real.pi / 2)) = 0 := by rw [← heq, Real.sin_int_mul_pi]
        rw [hs0, mul_zero] at hsign_half; exact lt_irrefl _ hsign_half
      · exact hlt
    have hsL := sin_zpow_pos hk_L1 hk_L2
    have hsR := sin_zpow_neg (k := k_half + 1 + 1)
      (by simpa [add_sub_cancel_right] using hR_gt) hdiff_hi
    have hpow_neg : (-1 : ℝ) ^ (k_half + 1 + 1) = (-1 : ℝ) ^ k_half := by
      rw [add_assoc, zpow_add₀ (by norm_num)]; norm_num
    rw [hpow_neg] at hsR
    have hneg_prod : ((-1 : ℝ) ^ k_half * Real.sin (φL (Real.pi / 2))) *
        ((-1 : ℝ) ^ k_half * Real.sin (φR (Real.pi / 2))) < 0 :=
      mul_neg_of_pos_of_neg hsL hsR
    have hsq : ((-1 : ℝ) ^ k_half * Real.sin (φL (Real.pi / 2))) *
        ((-1 : ℝ) ^ k_half * Real.sin (φR (Real.pi / 2))) =
        Real.sin (φL (Real.pi / 2)) * Real.sin (φR (Real.pi / 2)) := by
      have : (-1 : ℝ) ^ k_half * (-1 : ℝ) ^ k_half = 1 := by rw [← mul_zpow]; norm_num
      linear_combination (Real.sin (φL (Real.pi / 2)) * Real.sin (φR (Real.pi / 2))) * this
    linarith
  have hφL_mono_end := hφL_mono (left_mem_Icc.mpr hhalf_pi_L.le)
    (right_mem_Icc.mpr hhalf_pi_L.le) hhalf_pi_L
  have hφR_mono_end := hφR_mono (left_mem_Icc.mpr hhalf_pi_R.le)
    (right_mem_Icc.mpr hhalf_pi_R.le) hhalf_pi_R
  have hj₀_le_kh : j₀ ≤ k_half + 1 := by
    have hpi_lt : ((j₀ - 1 : ℤ) : ℝ) * Real.pi < ((k_half + 1 : ℤ) : ℝ) * Real.pi := by
      have h1 : ((j₀ - 1 : ℤ) : ℝ) * Real.pi = (j₀ : ℝ) * Real.pi - Real.pi := by
        push_cast; ring
      rw [h1]
      exact lt_trans (lt_trans hj₀_low hφL_mono_end) hk_L2
    have : (j₀ - 1 : ℤ) < k_half + 1 :=
      Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp hpi_lt)
    omega
  have hkh_le_end : k_half ≤ j₀ + (n : ℤ) - 1 := by
    have hpi_lt : (k_half : ℝ) * Real.pi < ((j₀ + (n : ℤ) : ℤ) : ℝ) * Real.pi :=
      lt_trans (lt_trans hk_R1 hφR_mono_end) hj_end_hi
    have : k_half < j₀ + (n : ℤ) :=
      Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp hpi_lt)
    omega
  let x_node : Fin n → ℝ := fun k ↦
    let j : ℤ := j₀ + (k : ℤ)
    if j ≤ k_half then zL j else zR j
  have hL_range : ∀ j : ℤ, j₀ ≤ j → j ≤ k_half →
      φL 0 < (j : ℝ) * Real.pi ∧ (j : ℝ) * Real.pi < φL (Real.pi / 2) := by
    intro j hj1 hj2
    have h1 : (j₀ : ℝ) * Real.pi ≤ (j : ℝ) * Real.pi :=
      mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj1) Real.pi_pos.le
    have h2 : (j : ℝ) * Real.pi ≤ (k_half : ℝ) * Real.pi :=
      mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj2) Real.pi_pos.le
    exact ⟨lt_of_lt_of_le hj₀_hi h1, lt_of_le_of_lt h2 hk_L1⟩
  have hR_range : ∀ j : ℤ, k_half + 1 ≤ j → j ≤ j₀ + (n : ℤ) - 1 →
      φR (Real.pi / 2) < (j : ℝ) * Real.pi ∧ (j : ℝ) * Real.pi < φR Real.pi := by
    intro j hj1 hj2
    have h1 : ((k_half + 1 : ℤ) : ℝ) * Real.pi ≤ (j : ℝ) * Real.pi :=
      mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj1) Real.pi_pos.le
    have h2 : (j : ℝ) * Real.pi ≤ ((j₀ + (n : ℤ) - 1 : ℤ) : ℝ) * Real.pi :=
      mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj2) Real.pi_pos.le
    exact ⟨lt_of_lt_of_le hk_R2 h1, lt_of_le_of_lt h2 hj_end_low⟩
  have hx_props : ∀ k : Fin n,
      x_node k ∈ Ioo (0 : ℝ) Real.pi ∧
      psi₁ L (μ n : ℂ) (x_node k) = 0 ∧
      ((j₀ + (k : ℤ) ≤ k_half ∧ x_node k < Real.pi / 2 ∧
          |φL (x_node k) - ((j₀ + (k : ℤ) : ℤ) : ℝ) * Real.pi| ≤ Real.pi / 4) ∨
        (k_half + 1 ≤ j₀ + (k : ℤ) ∧ Real.pi / 2 < x_node k ∧
          |φR (x_node k) - ((j₀ + (k : ℤ) : ℤ) : ℝ) * Real.pi| ≤ Real.pi / 4)) := by
    intro k
    dsimp only [x_node]
    set j : ℤ := j₀ + (k : ℤ)
    split_ifs with hjk
    · obtain ⟨hja, hjb⟩ := hL_range j (by dsimp only [j]; omega) hjk
      obtain ⟨hz_ioo, hgz, hφ_b⟩ := hzL_mem j hja hjb
      exact ⟨⟨hz_ioo.1, lt_trans hz_ioo.2 hhalf_pi_R⟩,
        (hpsi_eq_gL ⟨hz_ioo.1.le, hz_ioo.2.le⟩ hz_ioo.2).mpr hgz,
        Or.inl ⟨hjk, hz_ioo.2, hφ_b⟩⟩
    · have hj_ge : k_half + 1 ≤ j := by omega
      have hj_le : j ≤ j₀ + (n : ℤ) - 1 := by dsimp only [j]; omega
      obtain ⟨hja, hjb⟩ := hR_range j hj_ge hj_le
      obtain ⟨hz_ioo, hgz, hφ_b⟩ := hzR_mem j hja hjb
      exact ⟨⟨lt_trans hhalf_pi_L hz_ioo.1, hz_ioo.2⟩,
        (hpsi_eq_gR ⟨hz_ioo.1.le, hz_ioo.2.le⟩).mpr hgz,
        Or.inr ⟨hj_ge, hz_ioo.1, hφ_b⟩⟩
  refine nodal_count_assemble L μ n hj₀_nonneg hright_shift_step x_node ?_
    (fun k ↦ (hx_props k).1) (fun k ↦ (hx_props k).2.1) ?_
    (fun k ↦ (hx_props k).2.2.imp And.right And.right)
  · intro k₁ k₂ hk12
    have hj_lt : j₀ + (k₁ : ℤ) < j₀ + (k₂ : ℤ) := by omega
    rcases (hx_props k₁).2.2 with ⟨h1, hlt1, _⟩ | ⟨h1, hgt1, _⟩ <;>
    rcases (hx_props k₂).2.2 with ⟨h2, hlt2, _⟩ | ⟨h2, hgt2, _⟩
    · have hx1 : x_node k₁ = zL (j₀ + (k₁ : ℤ)) := by simp only [x_node, h1, ite_true]
      have hx2 : x_node k₂ = zL (j₀ + (k₂ : ℤ)) := by simp only [x_node, h2, ite_true]
      rw [hx1, hx2]
      exact hzL_mono (j₀ + (k₁ : ℤ)) (j₀ + (k₂ : ℤ))
        (hL_range (j₀ + (k₁ : ℤ)) (by omega) h1).1 hj_lt
        (hL_range (j₀ + (k₂ : ℤ)) (by omega) h2).2
    · exact lt_trans hlt1 hgt2
    · omega
    · have hx1 : x_node k₁ = zR (j₀ + (k₁ : ℤ)) := by
        simp only [x_node, show ¬ (j₀ + (k₁ : ℤ) ≤ k_half) by omega, ite_false]
      have hx2 : x_node k₂ = zR (j₀ + (k₂ : ℤ)) := by
        simp only [x_node, show ¬ (j₀ + (k₂ : ℤ) ≤ k_half) by omega, ite_false]
      rw [hx1, hx2]
      exact hzR_mono (j₀ + (k₁ : ℤ)) (j₀ + (k₂ : ℤ))
        (hR_range (j₀ + (k₁ : ℤ)) h1 (by omega)).1 hj_lt
        (hR_range (j₀ + (k₂ : ℤ)) h2 (by omega)).2
  · intro x hx hpsi0
    rcases lt_trichotomy x (Real.pi / 2) with hlt | rfl | hgt
    · obtain ⟨k, hjk, hzx⟩ := nodal_left_index_of_zero L μ n hx.1 hlt hpsi0 hzL_all
        hj₀_low hk_L2 hkh_le_end
      exact ⟨k, by simp only [x_node, hjk, ite_true]; exact hzx⟩
    · exfalso
      have h0 := (hpsi_eq_gR ⟨le_rfl, hhalf_pi_R.le⟩).mp hpsi0
      rw [hg_half_eq] at h0
      exact hgL_half_ne ((mul_eq_zero.mp h0).resolve_left L.hσ.ne')
    · have hgx0 : gR x = 0 := (hpsi_eq_gR ⟨hgt.le, hx.2⟩).mp hpsi0
      obtain ⟨k, hjk, hzx⟩ := nodal_right_index_of_zero L μ n (k_R_min := k_half + 1)
        hgt.le hx.2 hgx0 hzR_all
        (by
          dsimp only [φR, φL, δ_half] at hk_R1
          have hcast : ((k_half + 1 - 1 : ℤ) : ℝ) = (k_half : ℝ) := by push_cast; ring
          rwa [hcast])
        hj_end_hi hj₀_le_kh
      exact ⟨k, by
        simp only [x_node, show ¬ (j₀ + (k : ℤ) ≤ k_half) by omega, ite_false]
        exact hzx⟩

private lemma nodal_count_case2a (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ) (n : ℕ)
    {k_R j₀ : ℤ} (hj₀_nonneg : 0 ≤ j₀) (hj₀_le_kR : j₀ ≤ k_R)
    (hkR_le_end : k_R ≤ j₀ + (n : ℤ) - 1)
    (hxR_gt : Real.pi / 2 < Real.pi / 2 + Real.pi / (10 * (n : ℝ)))
    (hxR_lt : Real.pi / 2 + Real.pi / (10 * (n : ℝ)) < Real.pi)
    {zL zR : ℤ → ℝ}
    (hzL_mem : ∀ j : ℤ,
      μ n * 0 - rho L.V 0 - L.θ + Real.pi / 2 < (j : ℝ) * Real.pi →
      (j : ℝ) * Real.pi < μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2 →
      zL j ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧ (psi₁Left L (μ n : ℂ) (zL j)).re = 0 ∧
        |(μ n * zL j - rho L.V (zL j) - L.θ + Real.pi / 2) - (j : ℝ) * Real.pi| ≤ Real.pi / 4)
    (hzL_mono : ∀ j₁ j₂ : ℤ,
      μ n * 0 - rho L.V 0 - L.θ + Real.pi / 2 < (j₁ : ℝ) * Real.pi → j₁ < j₂ →
      (j₂ : ℝ) * Real.pi < μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2 →
      zL j₁ < zL j₂)
    (hzL_all : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2), (psi₁Left L (μ n : ℂ) x).re = 0 →
      ∃ j : ℤ, μ n * 0 - rho L.V 0 - L.θ + Real.pi / 2 < (j : ℝ) * Real.pi ∧
        (j : ℝ) * Real.pi < μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2 ∧
        zL j = x)
    (hzR_mem : ∀ j : ℤ,
      (μ n * (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) -
          rho L.V (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) < (j : ℝ) * Real.pi →
      (j : ℝ) * Real.pi <
        (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) →
      zR j ∈ Ioo (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) Real.pi ∧
        (psi₁Right L (μ n : ℂ) (zR j)).re = 0 ∧
        |((μ n * zR j - rho L.V (zR j) - L.θ + Real.pi / 2) +
            (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))) - (j : ℝ) * Real.pi| ≤ Real.pi / 4)
    (hzR_mono : ∀ j₁ j₂ : ℤ,
      (μ n * (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) -
          rho L.V (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) < (j₁ : ℝ) * Real.pi → j₁ < j₂ →
      (j₂ : ℝ) * Real.pi <
        (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) →
      zR j₁ < zR j₂)
    (hzR_all : ∀ x ∈ Icc (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) Real.pi,
      (psi₁Right L (μ n : ℂ) x).re = 0 →
      ∃ j : ℤ,
        (μ n * (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) -
            rho L.V (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) - L.θ + Real.pi / 2) +
            (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) < (j : ℝ) * Real.pi ∧
        (j : ℝ) * Real.pi <
          (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
            (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) ∧
        zR j = x)
    (hsinL_ne : Real.sin (μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2) ≠ 0)
    (hgR_half_ne : (psi₁Right L (μ n : ℂ) (Real.pi / 2)).re ≠ 0)
    (hgR_half_sgn : 0 < (psi₁Right L (μ n : ℂ) (Real.pi / 2)).re *
      Real.sin (μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2))
    (hφL_dist_kR : |(k_R : ℝ) * Real.pi -
      (μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2)| <
      Real.pi / 2 + Real.pi / 48)
    (hxR_ge : (k_R : ℝ) * Real.pi + Real.pi / 96 ≤
      (μ n * (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) -
        rho L.V (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) - L.θ + Real.pi / 2) +
        (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))
    (hgR_xR_pos : 0 < (-1 : ℝ) ^ k_R *
      (psi₁Right L (μ n : ℂ) (Real.pi / 2 + Real.pi / (10 * (n : ℝ)))).re)
    (hwinR_abs : ∀ x ∈ Icc (Real.pi / 2) (Real.pi / 2 + Real.pi / (10 * (n : ℝ))),
      |((μ n * x - rho L.V x - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))) - (k_R : ℝ) * Real.pi| ≤ Real.pi / 4)
    (hj₀_low : (j₀ : ℝ) * Real.pi - Real.pi < μ n * 0 - rho L.V 0 - L.θ + Real.pi / 2)
    (hj₀_hi : μ n * 0 - rho L.V 0 - L.θ + Real.pi / 2 < (j₀ : ℝ) * Real.pi)
    (hj_end_low : ((j₀ + (n : ℤ) - 1 : ℤ) : ℝ) * Real.pi <
      (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
        (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))
    (hj_end_hi : (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
        (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) < ((j₀ + (n : ℤ) : ℤ) : ℝ) * Real.pi)
    (hgR_cont : ContinuousOn (fun x ↦ (psi₁Right L (μ n : ℂ) x).re) (Icc (Real.pi / 2) Real.pi))
    (hgR_mono : ∀ ⦃x y : ℝ⦄,
      x ∈ Icc (Real.pi / 2) (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) →
      y ∈ Icc (Real.pi / 2) (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) →
      x < y → (-1 : ℝ) ^ k_R * (psi₁Right L (μ n : ℂ) x).re <
        (-1 : ℝ) ^ k_R * (psi₁Right L (μ n : ℂ) y).re)
    (hright_shift_step : ∀ (x_node_k : ℝ) (j_k : ℤ),
      x_node_k ∈ Icc (0 : ℝ) Real.pi →
      Real.pi / 2 < x_node_k →
      |((μ n * x_node_k - rho L.V x_node_k - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))) -
        (j_k : ℝ) * Real.pi| ≤ Real.pi / 4 →
      nodalT1Star L n ≠ 0 →
      ∃ j : ℕ, |(μ n * x_node_k - rho L.V x_node_k) -
        ((j : ℝ) * Real.pi + Real.arctan (nodalC1Star L n / nodalT1Star L n))| ≤ Real.pi / 2)
    (hgR_half_neg : (-1 : ℝ) ^ k_R * (psi₁Right L (μ n : ℂ) (Real.pi / 2)).re < 0) :
    ∃ x_node : Fin n → ℝ,
      StrictMono x_node ∧
      (∀ k : Fin n, x_node k ∈ Ioo (0 : ℝ) Real.pi) ∧
      (∀ x ∈ Icc (0 : ℝ) Real.pi, psi₁ L (μ n : ℂ) x = 0 ↔ ∃ k : Fin n, x_node k = x) ∧
      (∀ k : Fin n, x_node k < Real.pi / 2 →
        ∃ j : ℕ, |(μ n * x_node k - rho L.V (x_node k) - L.θ + Real.pi / 2) -
          (j : ℝ) * Real.pi| ≤ Real.pi / 2) ∧
      (nodalT1Star L n ≠ 0 → ∀ k : Fin n, Real.pi / 2 < x_node k →
        ∃ j : ℕ, |(μ n * x_node k - rho L.V (x_node k)) -
          ((j : ℝ) * Real.pi + Real.arctan (nodalC1Star L n / nodalT1Star L n))| ≤
          Real.pi / 2) := by
  set gR : ℝ → ℝ := fun x ↦ (psi₁Right L (μ n : ℂ) x).re
  set φL : ℝ → ℝ := fun x ↦ μ n * x - rho L.V x - L.θ + Real.pi / 2
  set φR : ℝ → ℝ := fun x ↦ φL x + (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))
  set x_R : ℝ := Real.pi / 2 + Real.pi / (10 * (n : ℝ))
  have hsinL_neg : (-1 : ℝ) ^ k_R * Real.sin (φL (Real.pi / 2)) < 0 := by
    have hid : (-1 : ℝ) ^ k_R * Real.sin (φL (Real.pi / 2)) *
        ((-1 : ℝ) ^ k_R * gR (Real.pi / 2)) =
        gR (Real.pi / 2) * Real.sin (φL (Real.pi / 2)) := by
      have : (-1 : ℝ) ^ k_R * (-1 : ℝ) ^ k_R = 1 := by rw [← mul_zpow]; norm_num
      linear_combination (gR (Real.pi / 2) * Real.sin (φL (Real.pi / 2))) * this
    exact neg_of_mul_pos_left (hid ▸ hgR_half_sgn) hgR_half_neg.le
  have hφL_lt_kR : φL (Real.pi / 2) < (k_R : ℝ) * Real.pi := by
    by_contra hle
    have hge := not_lt.mp hle
    have hgt : (k_R : ℝ) * Real.pi < φL (Real.pi / 2) := by
      rcases eq_or_lt_of_le hge with h | h
      · exfalso
        have hsin : Real.sin (φL (Real.pi / 2)) ≠ 0 := hsinL_ne
        rw [← h, Real.sin_int_mul_pi] at hsin
        exact hsin rfl
      · exact h
    have hs := sin_zpow_pos hgt
      (by
        have hdist : |(k_R : ℝ) * Real.pi - φL (Real.pi / 2)| <
            Real.pi / 2 + Real.pi / 48 := hφL_dist_kR
        push_cast; linarith only [(abs_lt.mp hdist).1, Real.pi_pos])
    linarith only [hsinL_neg, hs]
  have hkR_m1_lt_φL : ((k_R - 1 : ℤ) : ℝ) * Real.pi < φL (Real.pi / 2) := by
    have hdist : |(k_R : ℝ) * Real.pi - φL (Real.pi / 2)| <
        Real.pi / 2 + Real.pi / 48 := hφL_dist_kR
    push_cast; linarith only [(abs_lt.mp hdist).2, Real.pi_pos]
  have hcont_win : ContinuousOn (fun t ↦ (-1 : ℝ) ^ k_R * gR t) (Icc (Real.pi / 2) x_R) :=
    continuous_const.continuousOn.mul (hgR_cont.mono (Icc_subset_Icc_right hxR_lt.le))
  obtain ⟨x_mid, hx_mid_icc, hmid_zero⟩ := intermediate_value_Icc hxR_gt.le hcont_win
    ⟨hgR_half_neg.le, hgR_xR_pos.le⟩
  have hx_mid_ioo : x_mid ∈ Ioo (Real.pi / 2) x_R := by
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hx_mid_icc.1 with h | h
      · exfalso; rw [← h] at hmid_zero; exact absurd hmid_zero hgR_half_neg.ne
      · exact h
    · rcases eq_or_lt_of_le hx_mid_icc.2 with h | h
      · exfalso; rw [h] at hmid_zero; exact absurd hmid_zero hgR_xR_pos.ne'
      · exact h
  have hg_mid : gR x_mid = 0 :=
    (mul_eq_zero.mp hmid_zero).resolve_left (zpow_ne_zero k_R (by norm_num))
  have hx_mid_uniq : ∀ x ∈ Icc (Real.pi / 2) x_R, gR x = 0 → x = x_mid := by
    intro x hx hgx
    rcases lt_trichotomy x x_mid with hlt | rfl | hgt
    · have hlt' := hgR_mono hx hx_mid_icc hlt
      change (-1 : ℝ) ^ k_R * gR x < (-1 : ℝ) ^ k_R * gR x_mid at hlt'
      rw [hgx, hg_mid, mul_zero] at hlt'
      exact absurd hlt' (lt_irrefl 0)
    · rfl
    · have hlt' := hgR_mono hx_mid_icc hx hgt
      change (-1 : ℝ) ^ k_R * gR x_mid < (-1 : ℝ) ^ k_R * gR x at hlt'
      rw [hgx, hg_mid, mul_zero] at hlt'
      exact absurd hlt' (lt_irrefl 0)
  have hL_range : ∀ j : ℤ, j₀ ≤ j → j ≤ k_R - 1 →
      φL 0 < (j : ℝ) * Real.pi ∧ (j : ℝ) * Real.pi < φL (Real.pi / 2) :=
    fun j hj1 hj2 ↦
      ⟨lt_of_lt_of_le hj₀_hi
        (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj1) Real.pi_pos.le),
       lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj2) Real.pi_pos.le) hkR_m1_lt_φL⟩
  have hR_range : ∀ j : ℤ, k_R + 1 ≤ j → j ≤ j₀ + (n : ℤ) - 1 →
      φR x_R < (j : ℝ) * Real.pi ∧ (j : ℝ) * Real.pi < φR Real.pi :=
    nodal_right_range_of_win L μ n (hwinR_abs x_R ⟨hxR_gt.le, le_rfl⟩) hj_end_low
  let x_node : Fin n → ℝ := fun k ↦
    let j : ℤ := j₀ + (k : ℤ)
    if j ≤ k_R - 1 then zL j else if j = k_R then x_mid else zR j
  have hnode_eq_L : ∀ (k : Fin n), j₀ + (k : ℤ) ≤ k_R - 1 →
      x_node k = zL (j₀ + (k : ℤ)) := fun k h ↦ by
    dsimp only [x_node]
    exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
  have hnode_eq_M : ∀ (k : Fin n), j₀ + (k : ℤ) = k_R →
      x_node k = x_mid := fun k h ↦ by
    have hn1 : ¬ (j₀ + (k : ℤ) ≤ k_R - 1) := by omega
    dsimp only [x_node]
    rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hn1,
      ite_eq_left_iff.mpr fun hne ↦ absurd h hne]
  have hnode_eq_R : ∀ (k : Fin n), k_R + 1 ≤ j₀ + (k : ℤ) →
      x_node k = zR (j₀ + (k : ℤ)) := fun k h ↦ by
    have hn1 : ¬ (j₀ + (k : ℤ) ≤ k_R - 1) := by omega
    have hn2 : ¬ (j₀ + (k : ℤ) = k_R) := by omega
    dsimp only [x_node]
    rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hn1,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq hn2]
  have hx_props : ∀ k : Fin n,
      x_node k ∈ Ioo (0 : ℝ) Real.pi ∧
      psi₁ L (μ n : ℂ) (x_node k) = 0 ∧
      ((j₀ + (k : ℤ) ≤ k_R - 1 ∧ x_node k < Real.pi / 2 ∧
          |φL (x_node k) - ((j₀ + (k : ℤ) : ℤ) : ℝ) * Real.pi| ≤ Real.pi / 4) ∨
        (k_R ≤ j₀ + (k : ℤ) ∧ Real.pi / 2 < x_node k ∧
          |φR (x_node k) - ((j₀ + (k : ℤ) : ℤ) : ℝ) * Real.pi| ≤ Real.pi / 4)) := by
    intro k
    dsimp only [x_node]
    set j : ℤ := j₀ + (k : ℤ)
    split_ifs with hj1 hj2
    · obtain ⟨hja, hjb⟩ := hL_range j (by dsimp only [j]; omega) hj1
      obtain ⟨hz_ioo, hgz, hφ_b⟩ := hzL_mem j hja hjb
      exact ⟨⟨hz_ioo.1, lt_trans hz_ioo.2 (half_lt_self Real.pi_pos)⟩,
        (psi₁_eq_zero_iff_left_re L (μ n) ⟨hz_ioo.1.le, hz_ioo.2.le⟩ hz_ioo.2).mpr hgz,
        Or.inl ⟨hj1, hz_ioo.2, hφ_b⟩⟩
    · subst hj2
      exact ⟨⟨lt_trans (half_pos Real.pi_pos) hx_mid_ioo.1, lt_trans hx_mid_ioo.2 hxR_lt⟩,
        (psi₁_eq_zero_iff_right_re L (μ n)
          ⟨hx_mid_ioo.1.le, hx_mid_ioo.2.le.trans hxR_lt.le⟩).mpr hg_mid,
        Or.inr ⟨le_rfl, hx_mid_ioo.1, hwinR_abs x_mid ⟨hx_mid_ioo.1.le, hx_mid_ioo.2.le⟩⟩⟩
    · have hj_ge : k_R + 1 ≤ j := by omega
      have hj_le : j ≤ j₀ + (n : ℤ) - 1 := by dsimp only [j]; omega
      obtain ⟨hja, hjb⟩ := hR_range j hj_ge hj_le
      obtain ⟨hz_ioo, hgz, hφ_b⟩ := hzR_mem j hja hjb
      exact ⟨⟨lt_trans (lt_trans (half_pos Real.pi_pos) hxR_gt) hz_ioo.1, hz_ioo.2⟩,
        (psi₁_eq_zero_iff_right_re L (μ n) ⟨(hxR_gt.trans hz_ioo.1).le, hz_ioo.2.le⟩).mpr hgz,
        Or.inr ⟨by omega, lt_trans hxR_gt hz_ioo.1, hφ_b⟩⟩
  refine nodal_count_assemble L μ n hj₀_nonneg hright_shift_step x_node ?_
    (fun k ↦ (hx_props k).1) (fun k ↦ (hx_props k).2.1) ?_
    (fun k ↦ (hx_props k).2.2.imp And.right And.right)
  · intro k₁ k₂ hk12
    have hj_lt : j₀ + (k₁ : ℤ) < j₀ + (k₂ : ℤ) := by omega
    set j₁ : ℤ := j₀ + (k₁ : ℤ)
    set j₂ : ℤ := j₀ + (k₂ : ℤ)
    rcases lt_trichotomy j₁ k_R with h1L | h1M | h1R <;>
    rcases lt_trichotomy j₂ k_R with h2L | h2M | h2R
    · have h1 : j₁ ≤ k_R - 1 := by omega
      have h2 : j₂ ≤ k_R - 1 := by omega
      rw [hnode_eq_L k₁ h1, hnode_eq_L k₂ h2]
      exact hzL_mono j₁ j₂ (hL_range j₁ (by omega) h1).1 hj_lt
        (hL_range j₂ (by omega) h2).2
    · have h1 : j₁ ≤ k_R - 1 := by omega
      rw [hnode_eq_L k₁ h1, hnode_eq_M k₂ h2M]
      exact lt_trans (hzL_mem j₁ (hL_range j₁ (by omega) h1).1
        (hL_range j₁ (by omega) h1).2).1.2 hx_mid_ioo.1
    · have h1 : j₁ ≤ k_R - 1 := by omega
      have h2 : k_R + 1 ≤ j₂ := by omega
      rw [hnode_eq_L k₁ h1, hnode_eq_R k₂ h2]
      exact lt_trans (hzL_mem j₁ (hL_range j₁ (by omega) h1).1
        (hL_range j₁ (by omega) h1).2).1.2
        (lt_trans hxR_gt (hzR_mem j₂ (hR_range j₂ h2 (by dsimp only [j₂]; omega)).1
          (hR_range j₂ h2 (by dsimp only [j₂]; omega)).2).1.1)
    · omega
    · omega
    · have h2 : k_R + 1 ≤ j₂ := by omega
      rw [hnode_eq_M k₁ h1M, hnode_eq_R k₂ h2]
      exact lt_trans hx_mid_ioo.2
        (hzR_mem j₂ (hR_range j₂ h2 (by dsimp only [j₂]; omega)).1
          (hR_range j₂ h2 (by dsimp only [j₂]; omega)).2).1.1
    · omega
    · omega
    · have h1 : k_R + 1 ≤ j₁ := by omega
      have h2 : k_R + 1 ≤ j₂ := by omega
      rw [hnode_eq_R k₁ h1, hnode_eq_R k₂ h2]
      exact hzR_mono j₁ j₂
        (hR_range j₁ h1 (by dsimp only [j₁]; omega)).1 hj_lt
        (hR_range j₂ h2 (by dsimp only [j₂]; omega)).2
  · intro x hx hpsi0
    rcases lt_trichotomy x (Real.pi / 2) with hlt | rfl | hgt
    · obtain ⟨k, hjk, hzx⟩ := nodal_left_index_of_zero L μ n (k_L := k_R - 1)
        hx.1 hlt hpsi0 hzL_all hj₀_low
        (by
          dsimp only [φL] at hφL_lt_kR
          have hcast : ((k_R - 1 + 1 : ℤ) : ℝ) = (k_R : ℝ) := by push_cast; ring
          rwa [hcast])
        (by omega)
      exact ⟨k, by rw [hnode_eq_L k hjk]; exact hzx⟩
    · exfalso
      exact hgR_half_ne
        ((psi₁_eq_zero_iff_right_re L (μ n) ⟨le_rfl, (half_lt_self Real.pi_pos).le⟩).mp hpsi0)
    · have hgx0 := (psi₁_eq_zero_iff_right_re L (μ n) ⟨hgt.le, hx.2⟩).mp hpsi0
      by_cases hxr : x ≤ x_R
      · refine ⟨⟨(k_R - j₀).toNat, by omega⟩, ?_⟩
        rw [hnode_eq_M _ (by dsimp; omega)]
        exact (hx_mid_uniq x ⟨hgt.le, hxr⟩ hgx0).symm
      · obtain ⟨k, hjk, hzx⟩ := nodal_right_index_of_zero L μ n (k_R_min := k_R + 1)
          (not_le.mp hxr).le hx.2 hgx0 hzR_all
          (by
            have hcast : ((k_R + 1 - 1 : ℤ) : ℝ) = (k_R : ℝ) := by push_cast; ring
            rw [hcast]
            linarith only [hxR_ge, Real.pi_pos])
          hj_end_hi (by omega)
        exact ⟨k, by rw [hnode_eq_R k hjk]; exact hzx⟩

private lemma nodal_count_case2b (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ) (n : ℕ)
    {k_R j₀ : ℤ} (hj₀_nonneg : 0 ≤ j₀) (hj₀_le_kR : j₀ ≤ k_R)
    (hkR_le_end : k_R ≤ j₀ + (n : ℤ) - 1)
    (hxR_gt : Real.pi / 2 < Real.pi / 2 + Real.pi / (10 * (n : ℝ)))
    {zL zR : ℤ → ℝ}
    (hzL_mem : ∀ j : ℤ,
      μ n * 0 - rho L.V 0 - L.θ + Real.pi / 2 < (j : ℝ) * Real.pi →
      (j : ℝ) * Real.pi < μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2 →
      zL j ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧ (psi₁Left L (μ n : ℂ) (zL j)).re = 0 ∧
        |(μ n * zL j - rho L.V (zL j) - L.θ + Real.pi / 2) - (j : ℝ) * Real.pi| ≤ Real.pi / 4)
    (hzL_mono : ∀ j₁ j₂ : ℤ,
      μ n * 0 - rho L.V 0 - L.θ + Real.pi / 2 < (j₁ : ℝ) * Real.pi → j₁ < j₂ →
      (j₂ : ℝ) * Real.pi < μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2 →
      zL j₁ < zL j₂)
    (hzL_all : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2), (psi₁Left L (μ n : ℂ) x).re = 0 →
      ∃ j : ℤ, μ n * 0 - rho L.V 0 - L.θ + Real.pi / 2 < (j : ℝ) * Real.pi ∧
        (j : ℝ) * Real.pi < μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2 ∧
        zL j = x)
    (hzR_mem : ∀ j : ℤ,
      (μ n * (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) -
          rho L.V (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) < (j : ℝ) * Real.pi →
      (j : ℝ) * Real.pi <
        (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) →
      zR j ∈ Ioo (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) Real.pi ∧
        (psi₁Right L (μ n : ℂ) (zR j)).re = 0 ∧
        |((μ n * zR j - rho L.V (zR j) - L.θ + Real.pi / 2) +
            (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))) - (j : ℝ) * Real.pi| ≤ Real.pi / 4)
    (hzR_mono : ∀ j₁ j₂ : ℤ,
      (μ n * (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) -
          rho L.V (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) < (j₁ : ℝ) * Real.pi → j₁ < j₂ →
      (j₂ : ℝ) * Real.pi <
        (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) →
      zR j₁ < zR j₂)
    (hzR_all : ∀ x ∈ Icc (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) Real.pi,
      (psi₁Right L (μ n : ℂ) x).re = 0 →
      ∃ j : ℤ,
        (μ n * (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) -
            rho L.V (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) - L.θ + Real.pi / 2) +
            (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) < (j : ℝ) * Real.pi ∧
        (j : ℝ) * Real.pi <
          (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
            (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) ∧
        zR j = x)
    (hsinL_ne : Real.sin (μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2) ≠ 0)
    (hgR_half_ne : (psi₁Right L (μ n : ℂ) (Real.pi / 2)).re ≠ 0)
    (hgR_half_sgn : 0 < (psi₁Right L (μ n : ℂ) (Real.pi / 2)).re *
      Real.sin (μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2))
    (hφL_dist_kR : |(k_R : ℝ) * Real.pi -
      (μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2)| <
      Real.pi / 2 + Real.pi / 48)
    (hxR_ge : (k_R : ℝ) * Real.pi + Real.pi / 96 ≤
      (μ n * (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) -
        rho L.V (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) - L.θ + Real.pi / 2) +
        (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))
    (hwinR_abs : ∀ x ∈ Icc (Real.pi / 2) (Real.pi / 2 + Real.pi / (10 * (n : ℝ))),
      |((μ n * x - rho L.V x - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))) - (k_R : ℝ) * Real.pi| ≤ Real.pi / 4)
    (hj₀_low : (j₀ : ℝ) * Real.pi - Real.pi < μ n * 0 - rho L.V 0 - L.θ + Real.pi / 2)
    (hj₀_hi : μ n * 0 - rho L.V 0 - L.θ + Real.pi / 2 < (j₀ : ℝ) * Real.pi)
    (hj_end_low : ((j₀ + (n : ℤ) - 1 : ℤ) : ℝ) * Real.pi <
      (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
        (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))
    (hj_end_hi : (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
        (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) < ((j₀ + (n : ℤ) : ℤ) : ℝ) * Real.pi)
    (hgR_mono : ∀ ⦃x y : ℝ⦄,
      x ∈ Icc (Real.pi / 2) (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) →
      y ∈ Icc (Real.pi / 2) (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) →
      x < y → (-1 : ℝ) ^ k_R * (psi₁Right L (μ n : ℂ) x).re <
        (-1 : ℝ) ^ k_R * (psi₁Right L (μ n : ℂ) y).re)
    (hright_shift_step : ∀ (x_node_k : ℝ) (j_k : ℤ),
      x_node_k ∈ Icc (0 : ℝ) Real.pi →
      Real.pi / 2 < x_node_k →
      |((μ n * x_node_k - rho L.V x_node_k - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))) -
        (j_k : ℝ) * Real.pi| ≤ Real.pi / 4 →
      nodalT1Star L n ≠ 0 →
      ∃ j : ℕ, |(μ n * x_node_k - rho L.V x_node_k) -
        ((j : ℝ) * Real.pi + Real.arctan (nodalC1Star L n / nodalT1Star L n))| ≤ Real.pi / 2)
    (hgR_half_pos : 0 < (-1 : ℝ) ^ k_R * (psi₁Right L (μ n : ℂ) (Real.pi / 2)).re) :
    ∃ x_node : Fin n → ℝ,
      StrictMono x_node ∧
      (∀ k : Fin n, x_node k ∈ Ioo (0 : ℝ) Real.pi) ∧
      (∀ x ∈ Icc (0 : ℝ) Real.pi, psi₁ L (μ n : ℂ) x = 0 ↔ ∃ k : Fin n, x_node k = x) ∧
      (∀ k : Fin n, x_node k < Real.pi / 2 →
        ∃ j : ℕ, |(μ n * x_node k - rho L.V (x_node k) - L.θ + Real.pi / 2) -
          (j : ℝ) * Real.pi| ≤ Real.pi / 2) ∧
      (nodalT1Star L n ≠ 0 → ∀ k : Fin n, Real.pi / 2 < x_node k →
        ∃ j : ℕ, |(μ n * x_node k - rho L.V (x_node k)) -
          ((j : ℝ) * Real.pi + Real.arctan (nodalC1Star L n / nodalT1Star L n))| ≤
          Real.pi / 2) := by
  set gR : ℝ → ℝ := fun x ↦ (psi₁Right L (μ n : ℂ) x).re
  set φL : ℝ → ℝ := fun x ↦ μ n * x - rho L.V x - L.θ + Real.pi / 2
  set φR : ℝ → ℝ := fun x ↦ φL x + (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))
  set x_R : ℝ := Real.pi / 2 + Real.pi / (10 * (n : ℝ))
  have hsinL_pos : 0 < (-1 : ℝ) ^ k_R * Real.sin (φL (Real.pi / 2)) := by
    have hid : (-1 : ℝ) ^ k_R * Real.sin (φL (Real.pi / 2)) *
        ((-1 : ℝ) ^ k_R * gR (Real.pi / 2)) =
        gR (Real.pi / 2) * Real.sin (φL (Real.pi / 2)) := by
      have : (-1 : ℝ) ^ k_R * (-1 : ℝ) ^ k_R = 1 := by rw [← mul_zpow]; norm_num
      linear_combination (gR (Real.pi / 2) * Real.sin (φL (Real.pi / 2))) * this
    exact (mul_pos_iff_of_pos_right hgR_half_pos).mp (hid ▸ hgR_half_sgn)
  have hkR_lt_φL : (k_R : ℝ) * Real.pi < φL (Real.pi / 2) := by
    by_contra hle
    have hge := not_lt.mp hle
    have hlt : φL (Real.pi / 2) < (k_R : ℝ) * Real.pi := by
      rcases eq_or_lt_of_le hge with h | h
      · exfalso
        have hsin : Real.sin (φL (Real.pi / 2)) ≠ 0 := hsinL_ne
        rw [h, Real.sin_int_mul_pi] at hsin
        exact hsin rfl
      · exact h
    have hs := sin_zpow_neg
      (by
        have hdist : |(k_R : ℝ) * Real.pi - φL (Real.pi / 2)| <
            Real.pi / 2 + Real.pi / 48 := hφL_dist_kR
        push_cast; linarith only [(abs_lt.mp hdist).2, Real.pi_pos]) hlt
    linarith only [hsinL_pos, hs]
  have hφL_lt_kp1 : φL (Real.pi / 2) < ((k_R + 1 : ℤ) : ℝ) * Real.pi := by
    have hdist : |(k_R : ℝ) * Real.pi - φL (Real.pi / 2)| <
        Real.pi / 2 + Real.pi / 48 := hφL_dist_kR
    push_cast; linarith only [(abs_lt.mp hdist).1, Real.pi_pos]
  have hgR_win_pos : ∀ x ∈ Icc (Real.pi / 2) x_R, gR x ≠ 0 := by
    intro x hx hgx
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h] at hgx; exact hgR_half_ne hgx
    · have hlt := hgR_mono ⟨le_rfl, hxR_gt.le⟩ hx h
      have h0 : (-1 : ℝ) ^ k_R * gR x = 0 := by rw [hgx, mul_zero]
      linarith only [hgR_half_pos, hlt, h0]
  have hL_range : ∀ j : ℤ, j₀ ≤ j → j ≤ k_R →
      φL 0 < (j : ℝ) * Real.pi ∧ (j : ℝ) * Real.pi < φL (Real.pi / 2) :=
    fun j hj1 hj2 ↦
      ⟨lt_of_lt_of_le hj₀_hi
        (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj1) Real.pi_pos.le),
       lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj2) Real.pi_pos.le) hkR_lt_φL⟩
  have hR_range : ∀ j : ℤ, k_R + 1 ≤ j → j ≤ j₀ + (n : ℤ) - 1 →
      φR x_R < (j : ℝ) * Real.pi ∧ (j : ℝ) * Real.pi < φR Real.pi :=
    nodal_right_range_of_win L μ n (hwinR_abs x_R ⟨hxR_gt.le, le_rfl⟩) hj_end_low
  let x_node : Fin n → ℝ := fun k ↦
    let j : ℤ := j₀ + (k : ℤ)
    if j ≤ k_R then zL j else zR j
  have hnode_eq_L : ∀ (k : Fin n), j₀ + (k : ℤ) ≤ k_R →
      x_node k = zL (j₀ + (k : ℤ)) := fun k h ↦ by
    dsimp only [x_node]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
  have hnode_eq_R : ∀ (k : Fin n), ¬ (j₀ + (k : ℤ) ≤ k_R) →
      x_node k = zR (j₀ + (k : ℤ)) := fun k h ↦ by
    dsimp only [x_node]; exact ite_eq_right_iff.mpr fun hle ↦ absurd hle h
  have hx_props : ∀ k : Fin n,
      x_node k ∈ Ioo (0 : ℝ) Real.pi ∧
      psi₁ L (μ n : ℂ) (x_node k) = 0 ∧
      ((j₀ + (k : ℤ) ≤ k_R ∧ x_node k < Real.pi / 2 ∧
          |φL (x_node k) - ((j₀ + (k : ℤ) : ℤ) : ℝ) * Real.pi| ≤ Real.pi / 4) ∨
        (k_R + 1 ≤ j₀ + (k : ℤ) ∧ Real.pi / 2 < x_node k ∧
          |φR (x_node k) - ((j₀ + (k : ℤ) : ℤ) : ℝ) * Real.pi| ≤ Real.pi / 4)) := by
    intro k
    dsimp only [x_node]
    set j : ℤ := j₀ + (k : ℤ)
    split_ifs with hjk
    · obtain ⟨hja, hjb⟩ := hL_range j (by dsimp only [j]; omega) hjk
      obtain ⟨hz_ioo, hgz, hφ_b⟩ := hzL_mem j hja hjb
      exact ⟨⟨hz_ioo.1, lt_trans hz_ioo.2 (half_lt_self Real.pi_pos)⟩,
        (psi₁_eq_zero_iff_left_re L (μ n) ⟨hz_ioo.1.le, hz_ioo.2.le⟩ hz_ioo.2).mpr hgz,
        Or.inl ⟨hjk, hz_ioo.2, hφ_b⟩⟩
    · have hj_ge : k_R + 1 ≤ j := by omega
      have hj_le : j ≤ j₀ + (n : ℤ) - 1 := by dsimp only [j]; omega
      obtain ⟨hja, hjb⟩ := hR_range j hj_ge hj_le
      obtain ⟨hz_ioo, hgz, hφ_b⟩ := hzR_mem j hja hjb
      exact ⟨⟨lt_trans (lt_trans (half_pos Real.pi_pos) hxR_gt) hz_ioo.1, hz_ioo.2⟩,
        (psi₁_eq_zero_iff_right_re L (μ n) ⟨(hxR_gt.trans hz_ioo.1).le, hz_ioo.2.le⟩).mpr hgz,
        Or.inr ⟨hj_ge, lt_trans hxR_gt hz_ioo.1, hφ_b⟩⟩
  refine nodal_count_assemble L μ n hj₀_nonneg hright_shift_step x_node ?_
    (fun k ↦ (hx_props k).1) (fun k ↦ (hx_props k).2.1) ?_
    (fun k ↦ (hx_props k).2.2.imp And.right And.right)
  · intro k₁ k₂ hk12
    have hj_lt : j₀ + (k₁ : ℤ) < j₀ + (k₂ : ℤ) := by omega
    rcases (hx_props k₁).2.2 with ⟨h1, hlt1, _⟩ | ⟨h1, hgt1, _⟩ <;>
    rcases (hx_props k₂).2.2 with ⟨h2, hlt2, _⟩ | ⟨h2, hgt2, _⟩
    · rw [hnode_eq_L k₁ h1, hnode_eq_L k₂ h2]
      exact hzL_mono (j₀ + (k₁ : ℤ)) (j₀ + (k₂ : ℤ))
        (hL_range (j₀ + (k₁ : ℤ)) (by omega) h1).1 hj_lt
        (hL_range (j₀ + (k₂ : ℤ)) (by omega) h2).2
    · exact lt_trans hlt1 hgt2
    · omega
    · rw [hnode_eq_R k₁ (by omega), hnode_eq_R k₂ (by omega)]
      exact hzR_mono (j₀ + (k₁ : ℤ)) (j₀ + (k₂ : ℤ))
        (hR_range (j₀ + (k₁ : ℤ)) h1 (by omega)).1 hj_lt
        (hR_range (j₀ + (k₂ : ℤ)) h2 (by omega)).2
  · intro x hx hpsi0
    rcases lt_trichotomy x (Real.pi / 2) with hlt | rfl | hgt
    · obtain ⟨k, hjk, hzx⟩ := nodal_left_index_of_zero L μ n (k_L := k_R)
        hx.1 hlt hpsi0 hzL_all hj₀_low (by dsimp only [φL] at hφL_lt_kp1; exact hφL_lt_kp1)
        hkR_le_end
      exact ⟨k, by rw [hnode_eq_L k hjk]; exact hzx⟩
    · exfalso
      exact hgR_half_ne
        ((psi₁_eq_zero_iff_right_re L (μ n) ⟨le_rfl, (half_lt_self Real.pi_pos).le⟩).mp hpsi0)
    · have hgx0 := (psi₁_eq_zero_iff_right_re L (μ n) ⟨hgt.le, hx.2⟩).mp hpsi0
      by_cases hxr : x ≤ x_R
      · exfalso; exact hgR_win_pos x ⟨hgt.le, hxr⟩ hgx0
      · obtain ⟨k, hjk, hzx⟩ := nodal_right_index_of_zero L μ n (k_R_min := k_R + 1)
          (not_le.mp hxr).le hx.2 hgx0 hzR_all
          (by
            have hcast : ((k_R + 1 - 1 : ℤ) : ℝ) = (k_R : ℝ) := by push_cast; ring
            rw [hcast]
            linarith only [hxR_ge, Real.pi_pos])
          hj_end_hi (by omega)
        exact ⟨k, by rw [hnode_eq_R k (by omega)]; exact hzx⟩

/-- Lemma 1 (node count, strict ordering, and phase-branch localization): for
$\theta, \beta \in [0, \pi)$ in the same half-interval $[0, \pi/2)$ or $(\pi/2, \pi)$, for
sufficiently large $n \ge 1$, $\psi_1(x, \mu_n)$ has exact $n$ simple nodes
$0 < x_n^0 < x_n^1 < \dots < x_n^{n-1} < \pi$, localized in their respective asymptotic phase
branches. -/
theorem nodal_count_and_ordering (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ)
    {N₀ : ℕ} {C_eig : ℝ} (hC_eig : 0 ≤ C_eig)
    (hμ_asymp : ∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
      |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ))
    (hquad : (L.θ < Real.pi / 2 ∧ L.β < Real.pi / 2) ∨
      (Real.pi / 2 < L.θ ∧ Real.pi / 2 < L.β)) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∃ x_node : Fin n → ℝ,
        StrictMono x_node ∧
        (∀ k : Fin n, x_node k ∈ Ioo (0 : ℝ) Real.pi) ∧
        (∀ x ∈ Icc (0 : ℝ) Real.pi, psi₁ L (μ n : ℂ) x = 0 ↔ ∃ k : Fin n, x_node k = x) ∧
        (∀ k : Fin n, x_node k < Real.pi / 2 →
          ∃ j : ℕ, |(μ n * x_node k - rho L.V (x_node k) - L.θ + Real.pi / 2) -
            (j : ℝ) * Real.pi| ≤ Real.pi / 2) ∧
        (nodalT1Star L n ≠ 0 → ∀ k : Fin n, Real.pi / 2 < x_node k →
          ∃ j : ℕ, |(μ n * x_node k - rho L.V (x_node k)) -
            ((j : ℝ) * Real.pi + Real.arctan (nodalC1Star L n / nodalT1Star L n))| ≤
            Real.pi / 2) := by
  obtain ⟨N, MV, c_θ, c_split, c_Rmid, B_L1, B_R1,
      hMV_pos, hc_θ, hc_split, hc_Rmid, hBL1_pos, hBR1_pos, hc_cos_β, hc_Rmid_le_split,
      hc_Rmid_pi4, hMV_b, hbranch⟩ :=
    nodal_count_branch_data L μ hC_eig hμ_asymp hquad
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hμ_pos, hμ_half, h16MV, hxL_pos, hxL_lt, hxR_gt, hxR_lt, hR_pos, hB_R1_leR, hΔμ_β,
      hφL_mono, hφR_mono, hφL'_pos, hφR'_pos, hgL_approx, hgL'_approx, hgR_approx, hgR'_approx,
      hsin_φL0, hsin_φR_pi, hδL, hδR, hgapL_lo, hgapL_hi, hgapR_lo, hgapR_hi,
      hmidL_far, hmidR_far, hmidL_near, hmidR_near⟩ := hbranch n hn
  have h4MV : 4 * MV + 4 ≤ (n : ℝ) := by linarith only [h16MV, hMV_pos]
  set gL : ℝ → ℝ := fun x ↦ (psi₁Left L (μ n : ℂ) x).re
  set gL' : ℝ → ℝ := fun x ↦
    -(μ n - L.V x) * (psi₂Left L (μ n : ℂ) x).re - L.m * (psi₂Left L (μ n : ℂ) x).re
  set gR : ℝ → ℝ := fun x ↦ (psi₁Right L (μ n : ℂ) x).re
  set gR' : ℝ → ℝ := fun x ↦
    -(μ n - L.V x) * (psi₂Right L (μ n : ℂ) x).re - L.m * (psi₂Right L (μ n : ℂ) x).re
  set φL : ℝ → ℝ := fun x ↦ μ n * x - rho L.V x - L.θ + Real.pi / 2
  set φ' : ℝ → ℝ := fun x ↦ μ n - L.V x
  set δ_half : ℝ := -(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)
  set φR : ℝ → ℝ := fun x ↦ φL x + δ_half
  set R : ℝ := Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2)
  set h_step : ℝ := Real.pi / (10 * (n : ℝ))
  set x_L : ℝ := Real.pi / 2 - h_step
  set x_R : ℝ := Real.pi / 2 + h_step
  have hhalf_pi_L : (0 : ℝ) < Real.pi / 2 := by positivity
  have hhalf_pi_R : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hj₁_half : psi₁Right L (μ n : ℂ) (Real.pi / 2) =
      (L.σ : ℂ) * psi₁Left L (μ n : ℂ) (Real.pi / 2) :=
    (psi_isDiracSolution L (μ n : ℂ)).2.2.2.2.2.2.1
  have hg_half_eq : gR (Real.pi / 2) = L.σ * gL (Real.pi / 2) := by
    dsimp only [gR, gL]
    rw [hj₁_half, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hφL0 : φL 0 = Real.pi / 2 - L.θ := by
    dsimp only [φL]; rw [mul_zero, rho_zero, sub_zero, zero_sub]; ring
  have hφR_pi : φR Real.pi =
      (n : ℝ) * Real.pi + (Real.pi / 2 - L.β) + (μ n - unperturbedEigenvalue L n) * Real.pi := by
    dsimp only [φR, φL, δ_half]
    rw [unperturbedEigenvalue_def, L.rho_pi]
    have hpow : (-1 : ℝ) ^ (n : ℤ) = (-1 : ℝ) ^ n := zpow_natCast _ _
    have hcast : ((n : ℤ) : ℝ) = (n : ℝ) := Int.cast_natCast n
    rw [hpow, hcast]
    field_simp [Real.pi_ne_zero]; ring
  have hgL_cont : ContinuousOn gL (Icc (0 : ℝ) (Real.pi / 2)) :=
    Complex.continuous_re.comp_continuousOn (psi_isDiracSolution L (μ n : ℂ)).1
  have hgR_cont : ContinuousOn gR (Icc (Real.pi / 2) Real.pi) :=
    Complex.continuous_re.comp_continuousOn (psi_isDiracSolution L (μ n : ℂ)).2.2.1
  have hφL_cont : ContinuousOn φL (Icc (0 : ℝ) (Real.pi / 2)) := by
    change ContinuousOn (fun t ↦ μ n * t - rho L.V t - L.θ + Real.pi / 2)
      (Icc (0 : ℝ) (Real.pi / 2))
    exact ((((continuous_const.mul continuous_id).sub L.continuous_rho).sub
      continuous_const).add continuous_const).continuousOn
  have hφR_cont : ContinuousOn φR (Icc (Real.pi / 2) Real.pi) := by
    change ContinuousOn (fun t ↦ (μ n * t - rho L.V t - L.θ + Real.pi / 2) + δ_half)
      (Icc (Real.pi / 2) Real.pi)
    exact (((((continuous_const.mul continuous_id).sub L.continuous_rho).sub
      continuous_const).add continuous_const).add continuous_const).continuousOn
  have hc_dist_β : c_θ ≤ |Real.pi / 2 - L.β| := by
    calc c_θ ≤ |Real.cos L.β| := hc_cos_β
      _ = |Real.sin (Real.pi / 2 - L.β)| := by rw [Real.sin_pi_div_two_sub]
      _ ≤ |Real.pi / 2 - L.β| := Real.abs_sin_le_abs
  have hΔ_lo := (abs_le.mp hΔμ_β).1
  have hΔ_hi := (abs_le.mp hΔμ_β).2
  have hstep_branch : ∃ j₀ : ℤ,
      (j₀ : ℝ) * Real.pi - Real.pi < φL 0 ∧ φL 0 < (j₀ : ℝ) * Real.pi ∧
      ((j₀ + (n : ℤ) - 1 : ℤ) : ℝ) * Real.pi < φR Real.pi ∧
      φR Real.pi < ((j₀ + (n : ℤ) : ℤ) : ℝ) * Real.pi := by
    rcases hquad with ⟨hθ1, hβ1⟩ | ⟨hθ2, hβ2⟩
    · have hβ_dist : c_θ ≤ Real.pi / 2 - L.β := by
        rwa [abs_of_pos (sub_pos.mpr hβ1)] at hc_dist_β
      refine ⟨1, ?_, ?_, ?_, ?_⟩
      · push_cast; rw [hφL0]; linarith [L.hθ.2, Real.pi_pos]
      · push_cast; rw [hφL0]; linarith [hθ1, L.hθ.1, Real.pi_pos]
      · push_cast; rw [hφR_pi]; linarith [hc_θ]
      · push_cast; rw [hφR_pi]; linarith [L.hβ.1, hβ1]
    · have hβ_dist : c_θ ≤ L.β - Real.pi / 2 := by
        rw [abs_of_neg (sub_neg.mpr hβ2)] at hc_dist_β
        linarith
      refine ⟨0, ?_, ?_, ?_, ?_⟩
      · push_cast; rw [hφL0]; linarith [hθ2, L.hθ.2]
      · push_cast; rw [hφL0]; linarith [hθ2]
      · push_cast; rw [hφR_pi]; linarith [L.hβ.2, hβ2]
      · push_cast; rw [hφR_pi]; linarith [hc_θ]
  obtain ⟨j₀, hj₀_low, hj₀_hi, hj_end_low, hj_end_hi⟩ := hstep_branch
  have hj₀_nonneg : 0 ≤ j₀ := by
    have hj_ge_neg1 : (-1 : ℝ) * Real.pi < (j₀ : ℝ) * Real.pi := by
      have : -Real.pi < φL 0 := by rw [hφL0]; linarith [L.hθ.2, Real.pi_pos]
      linarith [Real.pi_pos]
    have : (-1 : ℤ) < j₀ := by
      by_contra hle
      have : (j₀ : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast not_lt.mp hle
      nlinarith [Real.pi_pos]
    omega
  have hρ_bound : ∀ x ∈ Icc (0 : ℝ) Real.pi, rho L.V x ≤ MV * Real.pi := fun x hx ↦ by
    have hρ_b : |rho L.V x| ≤ MV * Real.pi := by
      dsimp only [rho]
      calc |∫ t in (0 : ℝ)..x, L.V t|
          = ‖∫ t in (0 : ℝ)..x, L.V t‖ := (Real.norm_eq_abs _).symm
        _ ≤ MV * |x - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
            rw [uIoc_of_le hx.1] at ht
            exact hMV_b t ⟨ht.1.le, ht.2.trans hx.2⟩
        _ ≤ MV * Real.pi := by
            rw [sub_zero, abs_of_nonneg hx.1]
            exact mul_le_mul_of_nonneg_left hx.2 hMV_pos.le
    exact (abs_le.mp hρ_b).2
  have hright_shift_step : ∀ (x_node_k : ℝ) (j_k : ℤ),
      x_node_k ∈ Icc (0 : ℝ) Real.pi →
      Real.pi / 2 < x_node_k →
      |φR x_node_k - (j_k : ℝ) * Real.pi| ≤ Real.pi / 4 →
      nodalT1Star L n ≠ 0 →
      ∃ j : ℕ, |(μ n * x_node_k - rho L.V x_node_k) -
        ((j : ℝ) * Real.pi + Real.arctan (nodalC1Star L n / nodalT1Star L n))| ≤ Real.pi / 2 := by
    intro xk jk hxk_pi hxk_gt hφ_b hT₁_ne
    obtain ⟨m_shift, hm_shift⟩ := right_branch_shift L n hT₁_ne
    let j' : ℤ := jk + m_shift
    have heq_φR : (μ n * xk - rho L.V xk) - L.θ + Real.pi / 2 +
        (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) = φR xk := by
      dsimp only [φR, φL, δ_half]
    have hsh := hm_shift (μ n * xk - rho L.V xk) jk (by rw [heq_φR]; exact hφ_b)
    have hj'_nn : 0 ≤ j' := by
      have hα_b : |Real.arctan (nodalC1Star L n / nodalT1Star L n)| < Real.pi / 2 :=
        abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
      have hρ_pi := hρ_bound xk hxk_pi
      have h1 : 0 < μ n * xk - rho L.V xk -
          Real.arctan (nodalC1Star L n / nodalT1Star L n) - Real.pi / 2 := by
        have hμx_gt : (MV + 1) * Real.pi < μ n * xk := by
          have : MV + 1 ≤ μ n / 2 := by linarith only [hμ_half, h4MV]
          calc (MV + 1) * Real.pi ≤ (μ n / 2) * Real.pi := by gcongr
            _ = μ n * (Real.pi / 2) := by ring
            _ < μ n * xk := mul_lt_mul_of_pos_left hxk_gt hμ_pos
        linarith only [hμx_gt, hρ_pi, (abs_lt.mp hα_b).2]
      have hsh_hi : (μ n * xk - rho L.V xk) - (j' : ℝ) * Real.pi -
          Real.arctan (nodalC1Star L n / nodalT1Star L n) ≤ Real.pi / 2 :=
        (abs_le.mp hsh).2
      have hj'_pos : 0 < (j' : ℝ) * Real.pi := by linarith only [h1, hsh_hi]
      have hj'_gt0 : (0 : ℤ) < j' := by
        by_contra hle
        have hle0 : (j' : ℝ) ≤ 0 := Int.cast_nonpos.mpr (not_lt.mp hle)
        have hmul0 : (j' : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle0 Real.pi_pos.le
        exact not_lt_of_ge hmul0 hj'_pos
      exact hj'_gt0.le
    refine ⟨j'.toNat, ?_⟩
    have htoNat : ((j'.toNat : ℤ) : ℝ) = (j' : ℝ) := by rw [Int.toNat_of_nonneg hj'_nn]
    have hcast : (j'.toNat : ℝ) = ((jk + m_shift : ℤ) : ℝ) := by
      rw [← Int.cast_natCast (j'.toNat), htoNat]
    rw [hcast, sub_add_eq_sub_sub]
    exact hsh
  have hγ := abs_gammaParam_lt_one L
  have hδ_b : |δ_half| < Real.pi / 2 := by
    dsimp only [δ_half]
    rw [abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hγ).1,
      Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hγ).2⟩
  by_cases hmidL : c_split ≤ |Real.sin (φL (Real.pi / 2))|
  · by_cases hmidR : c_Rmid ≤ |Real.sin (φR (Real.pi / 2))|
    · exact nodal_count_case1 L μ n hc_θ hc_split hc_Rmid hR_pos hφL_mono hφR_mono hφL'_pos
        hφR'_pos hgL_approx hgL'_approx hgR_approx hgR'_approx hsin_φL0 hsin_φR_pi hδL hδR
        hmidL_far hmidR_far hj₀_nonneg hj₀_low hj₀_hi hj_end_low hj_end_hi hright_shift_step
        hmidL hmidR
    · -- Case 2: `|sin(φL(π/2))| ≥ c_split` and `|sin(φR(π/2))| < c_Rmid`.
      have hmidR_lt := not_le.mp hmidR
      obtain ⟨hgL_half_ne, hgL_sgn⟩ := hmidL_far hmidL
      obtain ⟨k_R, hkr_48, hxR_ge, hsin_xR, hgR_xR_pos, hgR'_pos, hwinR_abs⟩ :=
        hmidR_near hmidR_lt
      have hsinL_ne : Real.sin (φL (Real.pi / 2)) ≠ 0 := by
        intro hs0; rw [hs0, abs_zero] at hmidL; linarith only [hc_split, hmidL]
      have hgR_half_ne : gR (Real.pi / 2) ≠ 0 := by
        rw [hg_half_eq]; exact mul_ne_zero L.hσ.ne' hgL_half_ne
      obtain ⟨zL, hzL_mem, hzL_mono, hzL_all⟩ := count_zeros_sin_perturbed hhalf_pi_L zero_lt_one
        (lt_min hc_θ hc_split) hgL_cont
        (fun x hx ↦ psi₁_left_re_deriv L (μ n) hx) hφL_cont
        hφL_mono (fun x hx ↦ hφL'_pos x ⟨hx.1.le, hx.2.le⟩)
        hgL_approx hgL'_approx hsin_φL0 (le_trans (min_le_right _ _) hmidL) hδL
      obtain ⟨zR, hzR_mem, hzR_mono, hzR_all⟩ := count_zeros_sin_perturbed hxR_lt hR_pos
        hc_Rmid (hgR_cont.mono (Icc_subset_Icc_left hxR_gt.le))
        (fun x hx ↦ psi₁_right_re_deriv L (μ n) ⟨lt_trans hxR_gt hx.1, hx.2⟩)
        (hφR_cont.mono (Icc_subset_Icc_left hxR_gt.le))
        (hφR_mono.mono (Icc_subset_Icc_left hxR_gt.le))
        (fun x hx ↦ hφR'_pos x ⟨(lt_trans hxR_gt hx.1).le, hx.2.le⟩)
        (fun x hx ↦ hgR_approx x ⟨hxR_gt.le.trans hx.1, hx.2⟩)
        (fun x hx ↦ hgR'_approx x ⟨lt_trans hxR_gt hx.1, hx.2⟩)
        hsin_xR hsin_φR_pi hδR
      have hgR_half_sgn : 0 < gR (Real.pi / 2) * Real.sin (φL (Real.pi / 2)) := by
        rw [hg_half_eq]
        have : L.σ * gL (Real.pi / 2) * Real.sin (φL (Real.pi / 2)) =
            L.σ * (gL (Real.pi / 2) * Real.sin (φL (Real.pi / 2))) := by ring
        rw [this]; exact mul_pos L.hσ hgL_sgn
      have hφL_far : c_split ≤ |Real.sin (φL (Real.pi / 2))| := hmidL
      have hφL_dist_kR : |(k_R : ℝ) * Real.pi - φL (Real.pi / 2)| <
          Real.pi / 2 + Real.pi / 48 := by
        have hid : (k_R : ℝ) * Real.pi - φL (Real.pi / 2) =
            -((φR (Real.pi / 2) - (k_R : ℝ) * Real.pi) - δ_half) := by
          dsimp only [φR]; ring
        rw [hid, abs_neg]
        calc |φR (Real.pi / 2) - (k_R : ℝ) * Real.pi - δ_half|
            ≤ |φR (Real.pi / 2) - (k_R : ℝ) * Real.pi| + |δ_half| := abs_sub _ _
          _ < Real.pi / 48 + Real.pi / 2 := add_lt_add hkr_48 hδ_b
          _ = Real.pi / 2 + Real.pi / 48 := add_comm _ _
      have hj₀_le_kR : j₀ ≤ k_R := by
        by_contra hlt
        have hle : k_R + 1 ≤ j₀ := not_le.mp hlt
        have h0 : (k_R : ℝ) * Real.pi ≤ (j₀ : ℝ) * Real.pi - Real.pi := by
          have h0' : (k_R : ℝ) ≤ (j₀ - 1 : ℤ) := by exact_mod_cast (by omega : k_R ≤ j₀ - 1)
          have hmul := mul_le_mul_of_nonneg_right h0' Real.pi_pos.le
          simpa only [Int.cast_sub, Int.cast_one, sub_mul, one_mul] using hmul
        have hgap_big : 3 * Real.pi / 4 < φL (Real.pi / 2) - φL 0 := by
          have hid : φL (Real.pi / 2) - φL 0 =
              μ n * (Real.pi / 2) - ∫ t in (0 : ℝ)..(Real.pi / 2), L.V t := by
            dsimp only [φL]
            rw [mul_zero, rho_zero]
            dsimp only [rho]
            ring
          have hρb : |∫ t in (0 : ℝ)..(Real.pi / 2), L.V t| ≤ MV * (Real.pi / 2) := by
            rw [← Real.norm_eq_abs]
            have h1' := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
              (b := Real.pi / 2) (f := L.V) (C := MV) fun t ht ↦ by
                rw [uIoc_of_le hhalf_pi_L.le] at ht
                exact hMV_b t ⟨ht.1.le, ht.2.trans hhalf_pi_R.le⟩
            simpa [abs_of_pos hhalf_pi_L] using h1'
          have hn4 : (4 : ℝ) < (n : ℝ) := by linarith only [h16MV, hMV_pos]
          have h1 : MV * (Real.pi / 2) ≤ (n : ℝ) * Real.pi / 32 := by
            have : 16 * MV ≤ (n : ℝ) := by linarith only [h16MV]
            calc MV * (Real.pi / 2) = (16 * MV) * Real.pi / 32 := by ring
              _ ≤ (n : ℝ) * Real.pi / 32 := by gcongr
          have h2 : (n : ℝ) * Real.pi / 4 ≤ μ n * (Real.pi / 2) := by
            have := mul_le_mul_of_nonneg_right hμ_half hhalf_pi_L.le
            calc (n : ℝ) * Real.pi / 4 = ((n : ℝ) / 2) * (Real.pi / 2) := by ring
              _ ≤ μ n * (Real.pi / 2) := this
          have h4pi : 4 * Real.pi < (n : ℝ) * Real.pi :=
            mul_lt_mul_of_pos_right hn4 Real.pi_pos
          linarith only [hid, (abs_le.mp hρb).2, h1, h2, h4pi, Real.pi_pos]
        have hkR_lt : φL (Real.pi / 2) - (k_R : ℝ) * Real.pi < Real.pi / 2 + Real.pi / 48 := by
          rw [abs_sub_comm] at hφL_dist_kR
          exact (abs_lt.mp hφL_dist_kR).2
        linarith only [hkR_lt, hj₀_low, h0, hgap_big, Real.pi_pos]
      have hkR_le_end : k_R ≤ j₀ + (n : ℤ) - 1 := by
        have h1 : (k_R : ℝ) * Real.pi < φR (Real.pi / 2) + Real.pi / 48 := by
          have h1a : -(Real.pi / 48) < φR (Real.pi / 2) - (k_R : ℝ) * Real.pi :=
            (abs_lt.mp hkr_48).1
          linarith only [h1a]
        have hgap : Real.pi / 2 < φR Real.pi - φR (Real.pi / 2) := by
          have hid : φR Real.pi - φR (Real.pi / 2) =
              μ n * (Real.pi / 2) - ∫ t in (Real.pi / 2)..Real.pi, L.V t := by
            have h1' := L.hV_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2)
            have h2' := L.hV_cont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi
            have hadj := intervalIntegral.integral_add_adjacent_intervals h1' h2'
            have heq1 : φR Real.pi - φR (Real.pi / 2) =
                μ n * (Real.pi / 2) - (rho L.V Real.pi - rho L.V (Real.pi / 2)) := by
              dsimp only [φR, φL]; ring
            have heq2 : rho L.V Real.pi - rho L.V (Real.pi / 2) =
                ∫ t in (Real.pi / 2)..Real.pi, L.V t := by
              dsimp only [rho]; rw [← hadj, add_sub_cancel_left]
            rw [heq1, heq2]
          have hρb : |∫ t in (Real.pi / 2)..Real.pi, L.V t| ≤ MV * (Real.pi / 2) := by
            rw [← Real.norm_eq_abs]
            have h1' := intervalIntegral.norm_integral_le_of_norm_le_const (a := Real.pi / 2)
              (b := Real.pi) (f := L.V) (C := MV) fun t ht ↦ by
                rw [uIoc_of_le hhalf_pi_R.le] at ht
                exact hMV_b t ⟨hhalf_pi_L.le.trans ht.1.le, ht.2⟩
            have hsub : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
            rwa [hsub, abs_of_pos hhalf_pi_L] at h1'
          have hn4 : (4 : ℝ) < (n : ℝ) := by linarith only [h16MV, hMV_pos]
          have h2 : (n : ℝ) * Real.pi / 4 ≤ μ n * (Real.pi / 2) := by
            have := mul_le_mul_of_nonneg_right hμ_half hhalf_pi_L.le
            calc (n : ℝ) * Real.pi / 4 = ((n : ℝ) / 2) * (Real.pi / 2) := by ring
              _ ≤ μ n * (Real.pi / 2) := this
          have h1' : MV * (Real.pi / 2) ≤ (n : ℝ) * Real.pi / 32 := by
            have : 16 * MV ≤ (n : ℝ) := by linarith only [h16MV]
            calc MV * (Real.pi / 2) = (16 * MV) * Real.pi / 32 := by ring
              _ ≤ (n : ℝ) * Real.pi / 32 := by gcongr
          have h4pi : 4 * Real.pi < (n : ℝ) * Real.pi :=
            mul_lt_mul_of_pos_right hn4 Real.pi_pos
          linarith only [hid, (abs_le.mp hρb).2, h1', h2, h4pi, Real.pi_pos]
        have hlt_pi : (k_R : ℝ) * Real.pi < ((j₀ + (n : ℤ) : ℤ) : ℝ) * Real.pi := by
          have hj_end_hi' : φR Real.pi < ((j₀ : ℝ) + (n : ℝ)) * Real.pi := by
            exact_mod_cast hj_end_hi
          push_cast; linarith only [h1, hgap, hj_end_hi', Real.pi_pos]
        exact Int.le_sub_one_of_lt
          (Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp hlt_pi))
      have hgR_mono : ∀ ⦃x y : ℝ⦄, x ∈ Icc (Real.pi / 2) x_R → y ∈ Icc (Real.pi / 2) x_R →
          x < y → (-1 : ℝ) ^ k_R * gR x < (-1 : ℝ) ^ k_R * gR y := by
        intro x y hx hy hxy
        have hcont : ContinuousOn (fun t ↦ (-1 : ℝ) ^ k_R * gR t) (Icc x y) :=
          continuous_const.continuousOn.mul
            ((hgR_cont.mono (Icc_subset_Icc_right hxR_lt.le)).mono (Icc_subset_Icc hx.1 hy.2))
        obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (-1 : ℝ) ^ k_R * gR t)
          (fun t ↦ (-1 : ℝ) ^ k_R * gR' t) hxy hcont (fun z hz ↦ by
            have hz_ioo : z ∈ Ioo (Real.pi / 2) Real.pi :=
              ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 (hy.2.trans hxR_lt.le)⟩
            exact (psi₁_right_re_deriv L (μ n) hz_ioo).const_mul ((-1 : ℝ) ^ k_R))
        have hc_win : c ∈ Ioo (Real.pi / 2) x_R :=
          ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
        have hcp := hgR'_pos c hc_win
        have hpos_slope : 0 < ((-1 : ℝ) ^ k_R * gR y - (-1 : ℝ) ^ k_R * gR x) / (y - x) := by
          rw [← hc_eq]; exact hcp
        exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hpos_slope)
      have hgR_half_sgn_ne : (-1 : ℝ) ^ k_R * gR (Real.pi / 2) < 0 ∨
          0 < (-1 : ℝ) ^ k_R * gR (Real.pi / 2) :=
        lt_or_gt_of_ne (mul_ne_zero (zpow_ne_zero k_R (by norm_num)) hgR_half_ne)
      rcases hgR_half_sgn_ne with hgR_half_neg | hgR_half_pos
      · exact nodal_count_case2a L μ n hj₀_nonneg hj₀_le_kR hkR_le_end hxR_gt hxR_lt
          hzL_mem hzL_mono hzL_all hzR_mem hzR_mono hzR_all hsinL_ne hgR_half_ne hgR_half_sgn
          hφL_dist_kR hxR_ge hgR_xR_pos hwinR_abs hj₀_low hj₀_hi hj_end_low hj_end_hi hgR_cont
          hgR_mono hright_shift_step hgR_half_neg
      · exact nodal_count_case2b L μ n hj₀_nonneg hj₀_le_kR hkR_le_end hxR_gt
          hzL_mem hzL_mono hzL_all hzR_mem hzR_mono hzR_all hsinL_ne hgR_half_ne hgR_half_sgn
          hφL_dist_kR hxR_ge hwinR_abs hj₀_low hj₀_hi hj_end_low hj_end_hi hgR_mono
          hright_shift_step hgR_half_pos
  · exact nodal_count_case34 L μ n hc_θ hc_split hc_Rmid hR_pos hφL_mono hφR_mono hφL'_pos
      hφR'_pos hgL_approx hgL'_approx hgR_approx hgR'_approx hsin_φL0 hsin_φR_pi hδL hδR
      hmidR_far hmidL_near hmidR_near hxL_pos hxL_lt hxR_gt hxR_lt hj₀_nonneg hj₀_low hj₀_hi
      hj_end_low hj_end_hi hMV_b hMV_pos hμ_half h16MV hright_shift_step hmidL

end

end Papers.arxiv_2503_01403
