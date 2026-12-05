module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2503_01403.NodalCountBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Node Counting Case Analysis Across $x = \pi / 2$ (Lemma 1)

Internal case-split lemmas for `Papers.«arxiv-2503.01403».NodalCount`: handles the two-branch
partition and single-bridge-zero gluing across $x = \pi / 2$ when the left and/or right phase
at $x = \pi / 2$ lies close to $\pi \mathbb{Z}$.

## Source correspondence

- Lemma 1 (existence, count $n$, and ordering $0 < x_n^0 < x_n^1 < \dots < x_n^{n-1} < \pi$):
  `main.tex`, lines 495–501.
-/

open Complex MeasureTheory Set Filter

namespace Papers.arxiv_2503_01403

public section

private lemma nodal_count_case4 (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ) (n : ℕ)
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
    (hmidR_near : |Real.sin ((μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ +
        Real.pi / 2) + (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))| < c_Rmid →
      ∃ k_R : ℤ,
        |((μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2) +
            (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))) -
          (k_R : ℝ) * Real.pi| < Real.pi / 48 ∧
        (k_R : ℝ) * Real.pi + Real.pi / 96 ≤
          (μ n * (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) -
            rho L.V (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) - L.θ + Real.pi / 2) +
            (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) ∧
        c_Rmid ≤ |Real.sin ((μ n * (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) -
          rho L.V (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))| ∧
        0 < (-1 : ℝ) ^ k_R *
          (psi₁Right L (μ n : ℂ) (Real.pi / 2 + Real.pi / (10 * (n : ℝ)))).re ∧
        (∀ x ∈ Ioo (Real.pi / 2) (Real.pi / 2 + Real.pi / (10 * (n : ℝ))),
          0 < (-1 : ℝ) ^ k_R *
            (-(μ n - L.V x) * (psi₂Right L (μ n : ℂ) x).re -
              L.m * (psi₂Right L (μ n : ℂ) x).re)) ∧
        (∀ x ∈ Icc (Real.pi / 2) (Real.pi / 2 + Real.pi / (10 * (n : ℝ))),
          |((μ n * x - rho L.V x - L.θ + Real.pi / 2) +
              (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))) -
            (k_R : ℝ) * Real.pi| ≤ Real.pi / 4))
    (hxL_pos : 0 < Real.pi / 2 - Real.pi / (10 * (n : ℝ)))
    (hxL_lt : Real.pi / 2 - Real.pi / (10 * (n : ℝ)) < Real.pi / 2)
    (hxR_gt : Real.pi / 2 < Real.pi / 2 + Real.pi / (10 * (n : ℝ)))
    (hxR_lt : Real.pi / 2 + Real.pi / (10 * (n : ℝ)) < Real.pi)
    {j₀ k_L : ℤ}
    (hj₀_nonneg : 0 ≤ j₀)
    (hj₀_low : (j₀ : ℝ) * Real.pi - Real.pi < μ n * 0 - rho L.V 0 - L.θ + Real.pi / 2)
    (hj₀_hi : μ n * 0 - rho L.V 0 - L.θ + Real.pi / 2 < (j₀ : ℝ) * Real.pi)
    (hj_end_low : ((j₀ + (n : ℤ) - 1 : ℤ) : ℝ) * Real.pi <
      (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
        (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))
    (hj_end_hi : (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
        (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) < ((j₀ + (n : ℤ) : ℤ) : ℝ) * Real.pi)
    (hkL_ge_j0 : j₀ ≤ k_L) (hkL_le_end : k_L ≤ j₀ + (n : ℤ) - 1)
    (hkl_48 : |(μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2) -
      (k_L : ℝ) * Real.pi| < Real.pi / 48)
    (hxL_le : μ n * (Real.pi / 2 - Real.pi / (10 * (n : ℝ))) -
      rho L.V (Real.pi / 2 - Real.pi / (10 * (n : ℝ))) - L.θ + Real.pi / 2 ≤
      (k_L : ℝ) * Real.pi - Real.pi / 96)
    (hsin_xL : c_split ≤ |Real.sin (μ n * (Real.pi / 2 - Real.pi / (10 * (n : ℝ))) -
      rho L.V (Real.pi / 2 - Real.pi / (10 * (n : ℝ))) - L.θ + Real.pi / 2)|)
    (hgL_xL_neg : (-1 : ℝ) ^ k_L *
      (psi₁Left L (μ n : ℂ) (Real.pi / 2 - Real.pi / (10 * (n : ℝ)))).re < 0)
    (hwinL_abs : ∀ x ∈ Icc (Real.pi / 2 - Real.pi / (10 * (n : ℝ))) (Real.pi / 2),
      |(μ n * x - rho L.V x - L.θ + Real.pi / 2) - (k_L : ℝ) * Real.pi| ≤ Real.pi / 4)
    (hgL_mono : ∀ ⦃x y : ℝ⦄,
      x ∈ Icc (Real.pi / 2 - Real.pi / (10 * (n : ℝ))) (Real.pi / 2) →
      y ∈ Icc (Real.pi / 2 - Real.pi / (10 * (n : ℝ))) (Real.pi / 2) →
      x < y → (-1 : ℝ) ^ k_L * (psi₁Left L (μ n : ℂ) x).re <
        (-1 : ℝ) ^ k_L * (psi₁Left L (μ n : ℂ) y).re)
    (hright_shift_step : ∀ (x_node_k : ℝ) (j_k : ℤ),
      x_node_k ∈ Icc (0 : ℝ) Real.pi →
      Real.pi / 2 < x_node_k →
      |((μ n * x_node_k - rho L.V x_node_k - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))) -
        (j_k : ℝ) * Real.pi| ≤ Real.pi / 4 →
      nodalT1Star L n ≠ 0 →
      ∃ j : ℕ, |(μ n * x_node_k - rho L.V x_node_k) -
        ((j : ℝ) * Real.pi + Real.arctan (nodalC1Star L n / nodalT1Star L n))| ≤ Real.pi / 2)
    (hmidR : ¬ c_Rmid ≤ |Real.sin ((μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ +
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
  set gR' : ℝ → ℝ := fun x ↦
    -(μ n - L.V x) * (psi₂Right L (μ n : ℂ) x).re - L.m * (psi₂Right L (μ n : ℂ) x).re
  set φL : ℝ → ℝ := fun x ↦ μ n * x - rho L.V x - L.θ + Real.pi / 2
  set δ_half : ℝ := -(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)
  set φR : ℝ → ℝ := fun x ↦ φL x + δ_half
  set R : ℝ := Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2)
  set x_L : ℝ := Real.pi / 2 - Real.pi / (10 * (n : ℝ))
  set x_R : ℝ := Real.pi / 2 + Real.pi / (10 * (n : ℝ))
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
      (psi₁ L (μ n : ℂ) x = 0 ↔ gL x = 0) := fun hx hlt ↦ by
    dsimp only [gL]
    rw [psi₁_of_lt_half_pi L (μ n : ℂ) hlt]
    have him := (psi_im_eq_zero_of_real L (μ n) ⟨hx.1, hx.2.trans hhalf_pi_R.le⟩).1
    rw [psi₁_of_lt_half_pi L (μ n : ℂ) hlt] at him
    constructor
    · intro h0; rw [h0, Complex.zero_re]
    · intro h0; exact Complex.ext h0 him
  have hpsi_eq_gR : ∀ {x : ℝ}, x ∈ Icc (Real.pi / 2) Real.pi →
      (psi₁ L (μ n : ℂ) x = 0 ↔ gR x = 0) := fun hx ↦ by
    dsimp only [gR]
    rw [psi₁_of_half_pi_le L (μ n : ℂ) hx.1]
    have him := (psi_im_eq_zero_of_real L (μ n) ⟨hhalf_pi_L.le.trans hx.1, hx.2⟩).1
    rw [psi₁_of_half_pi_le L (μ n : ℂ) hx.1] at him
    constructor
    · intro h0; rw [h0, Complex.zero_re]
    · intro h0; exact Complex.ext h0 him
  have hmidR_lt := not_le.mp hmidR
  obtain ⟨k_R, hkr_48, hxR_ge, hsin_xR, hgR_xR_pos, hgR'_pos, hwinR_abs⟩ := hmidR_near hmidR_lt
  have hk_eq : k_R = k_L := by
    have hdiff : |(k_R : ℝ) * Real.pi - (k_L : ℝ) * Real.pi| < Real.pi / 2 + Real.pi / 24 := by
      have hid : (k_R : ℝ) * Real.pi - (k_L : ℝ) * Real.pi =
          ((k_R : ℝ) * Real.pi - φR (Real.pi / 2)) + δ_half +
          (φL (Real.pi / 2) - (k_L : ℝ) * Real.pi) := by
        dsimp only [φR]; ring
      rw [hid]
      have hkr' : |(k_R : ℝ) * Real.pi - φR (Real.pi / 2)| < Real.pi / 48 := by
        rw [abs_sub_comm]; exact hkr_48
      calc _ ≤ |((k_R : ℝ) * Real.pi - φR (Real.pi / 2)) + δ_half| +
            |φL (Real.pi / 2) - (k_L : ℝ) * Real.pi| := abs_add_le _ _
        _ ≤ |(k_R : ℝ) * Real.pi - φR (Real.pi / 2)| + |δ_half| +
            |φL (Real.pi / 2) - (k_L : ℝ) * Real.pi| := add_le_add (abs_add_le _ _) le_rfl
        _ < Real.pi / 48 + Real.pi / 2 + Real.pi / 48 :=
            add_lt_add (add_lt_add hkr' hδ_b) hkl_48
        _ = Real.pi / 2 + Real.pi / 24 := by ring
    by_contra hne
    have h1 : Real.pi ≤ |(k_R : ℝ) * Real.pi - (k_L : ℝ) * Real.pi| := by
      have hne' : (1 : ℤ) ≤ |k_R - k_L| := Int.one_le_abs (sub_ne_zero.mpr hne)
      have hid : (k_R : ℝ) * Real.pi - (k_L : ℝ) * Real.pi =
          ((k_R - k_L : ℤ) : ℝ) * Real.pi := by push_cast; ring
      rw [hid, abs_mul, abs_of_pos Real.pi_pos, ← Int.cast_abs]
      have hcast : (1 : ℝ) ≤ ((|k_R - k_L| : ℤ) : ℝ) := by exact_mod_cast hne'
      calc Real.pi = 1 * Real.pi := (one_mul _).symm
        _ ≤ ((|k_R - k_L| : ℤ) : ℝ) * Real.pi := mul_le_mul_of_nonneg_right hcast Real.pi_pos.le
    linarith only [Real.pi_pos, hdiff, h1]
  subst hk_eq
  obtain ⟨zL, hzL_mem, hzL_mono, hzL_all⟩ := count_zeros_sin_perturbed hxL_pos zero_lt_one
    (lt_min hc_θ hc_split) (hgL_cont.mono (Icc_subset_Icc_right hxL_lt.le))
    (fun x hx ↦ psi₁_left_re_deriv L (μ n) ⟨hx.1, lt_trans hx.2 hxL_lt⟩)
    (hφL_cont.mono (Icc_subset_Icc_right hxL_lt.le))
    (hφL_mono.mono (Icc_subset_Icc_right hxL_lt.le))
    (fun x hx ↦ hφL'_pos x ⟨hx.1.le, (lt_trans hx.2 hxL_lt).le⟩)
    (fun x hx ↦ hgL_approx x ⟨hx.1, hx.2.trans hxL_lt.le⟩)
    (fun x hx ↦ hgL'_approx x ⟨hx.1, lt_trans hx.2 hxL_lt⟩)
    hsin_φL0 (le_trans (min_le_right _ _) hsin_xL) hδL
  obtain ⟨zR, hzR_mem, hzR_mono, hzR_all⟩ := count_zeros_sin_perturbed hxR_lt hR_pos
    hc_Rmid (hgR_cont.mono (Icc_subset_Icc_left hxR_gt.le))
    (fun x hx ↦ psi₁_right_re_deriv L (μ n) ⟨lt_trans hxR_gt hx.1, hx.2⟩)
    (hφR_cont.mono (Icc_subset_Icc_left hxR_gt.le))
    (hφR_mono.mono (Icc_subset_Icc_left hxR_gt.le))
    (fun x hx ↦ hφR'_pos x ⟨(lt_trans hxR_gt hx.1).le, hx.2.le⟩)
    (fun x hx ↦ hgR_approx x ⟨hxR_gt.le.trans hx.1, hx.2⟩)
    (fun x hx ↦ hgR'_approx x ⟨lt_trans hxR_gt hx.1, hx.2⟩)
    hsin_xR hsin_φR_pi hδR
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
  let g_br : ℝ → ℝ := fun x ↦
    (-1 : ℝ) ^ k_R * (if x ≤ Real.pi / 2 then gL x else L.σ⁻¹ * gR x)
  have hg_br_le : ∀ x ≤ Real.pi / 2, g_br x = (-1 : ℝ) ^ k_R * gL x := fun x hx ↦ by
    dsimp only [g_br]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hx hn]
  have hg_br_ge : ∀ x, Real.pi / 2 ≤ x → g_br x = (-1 : ℝ) ^ k_R * (L.σ⁻¹ * gR x) :=
    fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hgt
      · dsimp only [g_br]
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd le_rfl hn, hg_half_eq,
          inv_mul_cancel_left₀ L.hσ.ne']
      · dsimp only [g_br]; rw [ite_eq_right_iff.mpr fun hle ↦ absurd hgt (not_lt.mpr hle)]
  have hg_br_cont : ContinuousOn g_br (Icc x_L x_R) := by
    have h1 : ContinuousOn (fun x ↦ (-1 : ℝ) ^ k_R * gL x) (Icc x_L (Real.pi / 2)) :=
      continuous_const.continuousOn.mul (hgL_cont.mono (Icc_subset_Icc_left hxL_pos.le))
    have h2 : ContinuousOn (fun x ↦ (-1 : ℝ) ^ k_R * (L.σ⁻¹ * gR x))
        (Icc (Real.pi / 2) x_R) :=
      continuous_const.continuousOn.mul
        (continuous_const.continuousOn.mul (hgR_cont.mono (Icc_subset_Icc_right hxR_lt.le)))
    have h_un : Icc x_L (Real.pi / 2) ∪ Icc (Real.pi / 2) x_R = Icc x_L x_R :=
      Icc_union_Icc_eq_Icc hxL_lt.le hxR_gt.le
    have h1' : ContinuousOn g_br (Icc x_L (Real.pi / 2)) :=
      h1.congr fun x hx ↦ hg_br_le x hx.2
    have h2' : ContinuousOn g_br (Icc (Real.pi / 2) x_R) :=
      h2.congr fun x hx ↦ hg_br_ge x hx.1
    rw [← h_un]
    exact h1'.union_of_isClosed h2' isClosed_Icc isClosed_Icc
  have hg_br_monoL : ∀ ⦃x y : ℝ⦄, x ∈ Icc x_L (Real.pi / 2) → y ∈ Icc x_L (Real.pi / 2) →
      x < y → g_br x < g_br y := fun x y hx hy hxy ↦ by
    rw [hg_br_le x hx.2, hg_br_le y hy.2]
    exact hgL_mono hx hy hxy
  have hg_br_monoR : ∀ ⦃x y : ℝ⦄, x ∈ Icc (Real.pi / 2) x_R → y ∈ Icc (Real.pi / 2) x_R →
      x < y → g_br x < g_br y := fun x y hx hy hxy ↦ by
    rw [hg_br_ge x hx.1, hg_br_ge y hy.1]
    have hlt := hgR_mono hx hy hxy
    have hmul : L.σ⁻¹ * ((-1 : ℝ) ^ k_R * gR x) < L.σ⁻¹ * ((-1 : ℝ) ^ k_R * gR y) :=
      mul_lt_mul_of_pos_left hlt (inv_pos.mpr L.hσ)
    linarith only [hmul]
  have hg_br_mono : StrictMonoOn g_br (Icc x_L x_R) := by
    intro x hx y hy hxy
    rcases le_or_gt x (Real.pi / 2) with hx1 | hx2
    · rcases le_or_gt y (Real.pi / 2) with hy1 | hy2
      · exact hg_br_monoL ⟨hx.1, hx1⟩ ⟨hy.1, hy1⟩ hxy
      · rcases eq_or_lt_of_le hx1 with rfl | hx1_lt
        · exact hg_br_monoR ⟨le_rfl, hxR_gt.le⟩ ⟨hy2.le, hy.2⟩ hxy
        · exact lt_trans (hg_br_monoL ⟨hx.1, hx1⟩ ⟨hxL_lt.le, le_rfl⟩ hx1_lt)
            (hg_br_monoR ⟨le_rfl, hxR_gt.le⟩ ⟨hy2.le, hy.2⟩ hy2)
    · exact hg_br_monoR ⟨hx2.le, hx.2⟩ ⟨(hx2.trans hxy).le, hy.2⟩ hxy
  have hg_br_xL : g_br x_L < 0 := by rw [hg_br_le x_L hxL_lt.le]; exact hgL_xL_neg
  have hg_br_xR : 0 < g_br x_R := by
    rw [hg_br_ge x_R hxR_gt.le]
    have hpos : 0 < L.σ⁻¹ * ((-1 : ℝ) ^ k_R * gR x_R) :=
      mul_pos (inv_pos.mpr L.hσ) hgR_xR_pos
    linarith only [hpos]
  obtain ⟨x_mid, hx_mid_icc, hg_br_mid⟩ := intermediate_value_Icc
    (hxL_lt.le.trans hxR_gt.le) hg_br_cont ⟨hg_br_xL.le, hg_br_xR.le⟩
  have hx_mid_ioo : x_mid ∈ Ioo x_L x_R := by
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hx_mid_icc.1 with h | h
      · exfalso; rw [← h] at hg_br_mid; exact absurd hg_br_mid hg_br_xL.ne
      · exact h
    · rcases eq_or_lt_of_le hx_mid_icc.2 with h | h
      · exfalso; rw [h] at hg_br_mid; exact absurd hg_br_mid hg_br_xR.ne'
      · exact h
  have hpsi_br_iff : ∀ x ∈ Icc x_L x_R, psi₁ L (μ n : ℂ) x = 0 ↔ g_br x = 0 := by
    intro x hx
    rcases lt_or_ge x (Real.pi / 2) with hlt | hge
    · rw [hpsi_eq_gL ⟨hxL_pos.le.trans hx.1, hlt.le⟩ hlt, hg_br_le x hlt.le]
      constructor
      · intro h0; rw [h0, mul_zero]
      · intro h0; exact (mul_eq_zero.mp h0).resolve_left (zpow_ne_zero k_R (by norm_num))
    · rw [hpsi_eq_gR ⟨hge, hx.2.trans hxR_lt.le⟩, hg_br_ge x hge]
      constructor
      · intro h0; rw [h0, mul_zero, mul_zero]
      · intro h0
        have h1 := (mul_eq_zero.mp h0).resolve_left (zpow_ne_zero k_R (by norm_num))
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero L.hσ.ne')
  have hpsi_mid : psi₁ L (μ n : ℂ) x_mid = 0 := (hpsi_br_iff x_mid hx_mid_icc).mpr hg_br_mid
  have hx_mid_uniq : ∀ x ∈ Icc x_L x_R, psi₁ L (μ n : ℂ) x = 0 → x = x_mid := by
    intro x hx hpsi0
    have hgx0 := (hpsi_br_iff x hx).mp hpsi0
    rcases lt_trichotomy x x_mid with hlt | rfl | hgt
    · have := hg_br_mono hx hx_mid_icc hlt; linarith only [this, hgx0, hg_br_mid]
    · rfl
    · have := hg_br_mono hx_mid_icc hx hgt; linarith only [this, hgx0, hg_br_mid]
  have hL_range : ∀ j : ℤ, j₀ ≤ j → j ≤ k_R - 1 →
      φL 0 < (j : ℝ) * Real.pi ∧ (j : ℝ) * Real.pi < φL x_L := fun j hj1 hj2 ↦
    ⟨lt_of_lt_of_le hj₀_hi (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj1) Real.pi_pos.le),
     by
      have hle1 : (j : ℝ) * Real.pi ≤ ((k_R - 1 : ℤ) : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj2) Real.pi_pos.le
      have hlo : (k_R : ℝ) * Real.pi - Real.pi / 4 ≤ φL x_L := by
        have h1 := (abs_le.mp (hwinL_abs x_L ⟨le_rfl, hxL_lt.le⟩)).1
        change _ ≤ μ n * x_L - rho L.V x_L - L.θ + Real.pi / 2
        linarith only [h1]
      push_cast at hle1; linarith only [hle1, hlo, Real.pi_pos]⟩
  have hR_range : ∀ j : ℤ, k_R + 1 ≤ j → j ≤ j₀ + (n : ℤ) - 1 →
      φR x_R < (j : ℝ) * Real.pi ∧ (j : ℝ) * Real.pi < φR Real.pi := by
    intro j hj1 hj2
    have h1 : φR x_R < ((k_R + 1 : ℤ) : ℝ) * Real.pi := by
      have hle := (abs_le.mp (hwinR_abs x_R ⟨hxR_gt.le, le_rfl⟩)).2
      change (μ n * x_R - rho L.V x_R - L.θ + Real.pi / 2) + δ_half < _
      push_cast; linarith only [hle, Real.pi_pos]
    exact ⟨lt_of_lt_of_le h1
        (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj1) Real.pi_pos.le),
      lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj2) Real.pi_pos.le) hj_end_low⟩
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
      (j₀ + (k : ℤ) ≤ k_R - 1 ∧ x_node k < x_L ∧
          |φL (x_node k) - ((j₀ + (k : ℤ) : ℤ) : ℝ) * Real.pi| ≤ Real.pi / 4 ∨
        j₀ + (k : ℤ) = k_R ∧ x_node k = x_mid ∨
        k_R + 1 ≤ j₀ + (k : ℤ) ∧ x_R < x_node k ∧
          |φR (x_node k) - ((j₀ + (k : ℤ) : ℤ) : ℝ) * Real.pi| ≤ Real.pi / 4) := by
    intro k
    dsimp only [x_node]
    set j : ℤ := j₀ + (k : ℤ)
    split_ifs with hj1 hj2
    · obtain ⟨hja, hjb⟩ := hL_range j (by dsimp only [j]; omega) hj1
      obtain ⟨hz_ioo, hgz, hφ_b⟩ := hzL_mem j hja hjb
      have hz_lt := lt_trans hz_ioo.2 hxL_lt
      exact ⟨⟨hz_ioo.1, lt_trans hz_lt hhalf_pi_R⟩,
        (hpsi_eq_gL ⟨hz_ioo.1.le, hz_lt.le⟩ hz_lt).mpr hgz,
        Or.inl ⟨hj1, hz_ioo.2, hφ_b⟩⟩
    · exact ⟨⟨lt_trans hxL_pos hx_mid_ioo.1, lt_trans hx_mid_ioo.2 hxR_lt⟩,
        hpsi_mid, Or.inr (Or.inl ⟨hj2, rfl⟩)⟩
    · have hj_ge : k_R + 1 ≤ j := by omega
      have hj_le : j ≤ j₀ + (n : ℤ) - 1 := by dsimp only [j]; omega
      obtain ⟨hja, hjb⟩ := hR_range j hj_ge hj_le
      obtain ⟨hz_ioo, hgz, hφ_b⟩ := hzR_mem j hja hjb
      exact ⟨⟨lt_trans (lt_trans hhalf_pi_L hxR_gt) hz_ioo.1, hz_ioo.2⟩,
        (hpsi_eq_gR ⟨(hxR_gt.trans hz_ioo.1).le, hz_ioo.2.le⟩).mpr hgz,
        Or.inr (Or.inr ⟨hj_ge, hz_ioo.1, hφ_b⟩)⟩
  refine ⟨x_node, ?_, fun k ↦ (hx_props k).1, ?_, ?_, ?_⟩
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
      exact lt_trans (lt_trans (hzL_mem j₁ (hL_range j₁ (by omega) h1).1
        (hL_range j₁ (by omega) h1).2).1.2 (hxL_lt.trans hxR_gt))
        (hzR_mem j₂ (hR_range j₂ h2 (by dsimp only [j₂]; omega)).1
          (hR_range j₂ h2 (by dsimp only [j₂]; omega)).2).1.1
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
  · intro x hx
    have hφx_lt : φL x_L < (k_R : ℝ) * Real.pi := by
      change μ n * x_L - rho L.V x_L - L.θ + Real.pi / 2 < _
      linarith only [hxL_le, Real.pi_pos]
    have hφx_gt : (k_R : ℝ) * Real.pi < φR x_R := by
      change _ < (μ n * x_R - rho L.V x_R - L.θ + Real.pi / 2) + δ_half
      linarith only [hxR_ge, Real.pi_pos]
    constructor
    · intro hpsi0
      rcases lt_or_ge x x_L with hx_ltL | hx_geL
      · have hx_lt_half := hx_ltL.trans hxL_lt
        have hgx0 := (hpsi_eq_gL ⟨hx.1, hx_lt_half.le⟩ hx_lt_half).mp hpsi0
        obtain ⟨j, hja, hjb, hzx⟩ := hzL_all x ⟨hx.1, hx_ltL.le⟩ hgx0
        have hj_lo : j₀ ≤ j := by
          have hja' : φL 0 < (j : ℝ) * Real.pi := hja
          have hlt1 : ((j₀ - 1 : ℤ) : ℝ) * Real.pi < (j : ℝ) * Real.pi := by
            have hφL0 : ((j₀ : ℝ) * Real.pi - Real.pi) < φL 0 := hj₀_low
            have hcast : ((j₀ - 1 : ℤ) : ℝ) * Real.pi = (j₀ : ℝ) * Real.pi - Real.pi := by
              push_cast; ring
            rw [hcast]
            exact lt_trans hφL0 hja'
          have : j₀ - 1 < j := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp hlt1)
          omega
        have hj_hi : j ≤ k_R - 1 := by
          have hjb' : (j : ℝ) * Real.pi < φL x_L := hjb
          have hlt1 : (j : ℝ) * Real.pi < (k_R : ℝ) * Real.pi := lt_trans hjb' hφx_lt
          have : j < k_R := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp hlt1)
          omega
        let k : Fin n := ⟨(j - j₀).toNat, by omega⟩
        have hjk_eq : j₀ + (k : ℤ) = j := by dsimp only [k]; omega
        refine ⟨k, ?_⟩
        rw [hnode_eq_L k (by omega), hjk_eq]
        exact hzx
      · rcases le_or_gt x x_R with hx_leR | hx_gtR
        · have hx_eq := hx_mid_uniq x ⟨hx_geL, hx_leR⟩ hpsi0
          let k : Fin n := ⟨(k_R - j₀).toNat, by omega⟩
          have hjk_eq : j₀ + (k : ℤ) = k_R := by dsimp only [k]; omega
          refine ⟨k, ?_⟩
          rw [hnode_eq_M k hjk_eq]
          exact hx_eq.symm
        · have hgx0 := (hpsi_eq_gR ⟨(hxR_gt.trans hx_gtR).le, hx.2⟩).mp hpsi0
          obtain ⟨j, hja, hjb, hzx⟩ := hzR_all x ⟨hx_gtR.le, hx.2⟩ hgx0
          have hj_lo : k_R + 1 ≤ j := by
            have hja' : φR x_R < (j : ℝ) * Real.pi := hja
            have hlt1 : (k_R : ℝ) * Real.pi < (j : ℝ) * Real.pi := lt_trans hφx_gt hja'
            have : k_R < j := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp hlt1)
            omega
          have hj_hi : j ≤ j₀ + (n : ℤ) - 1 := by
            have hlt1 : (j : ℝ) * Real.pi < ((j₀ + (n : ℤ) : ℤ) : ℝ) * Real.pi :=
              lt_trans hjb hj_end_hi
            have : j < j₀ + (n : ℤ) :=
              Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp hlt1)
            omega
          let k : Fin n := ⟨(j - j₀).toNat, by omega⟩
          have hjk_eq : j₀ + (k : ℤ) = j := by dsimp only [k]; omega
          refine ⟨k, ?_⟩
          rw [hnode_eq_R k (by omega), hjk_eq]
          exact hzx
    · rintro ⟨k, rfl⟩; exact (hx_props k).2.1
  · intro k hk_lt
    have hpi_le : Real.pi / 4 ≤ Real.pi / 2 := by linarith only [Real.pi_pos]
    rcases (hx_props k).2.2 with ⟨_, _, hφ_b⟩ | ⟨hj_eq, hx_eq⟩ | ⟨_, hgt, _⟩
    · have hj_nn : 0 ≤ j₀ + (k : ℤ) := by omega
      refine ⟨(j₀ + (k : ℤ)).toNat, ?_⟩
      have hcast : ((j₀ + (k : ℤ)).toNat : ℝ) = ((j₀ + (k : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hj_nn
      rw [hcast]; exact le_trans hφ_b hpi_le
    · have hj_nn : 0 ≤ j₀ + (k : ℤ) := by omega
      refine ⟨(j₀ + (k : ℤ)).toNat, ?_⟩
      have hcast : ((j₀ + (k : ℤ)).toNat : ℝ) = ((j₀ + (k : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hj_nn
      rw [hcast, hj_eq]
      have hx_mid_lt : x_mid < Real.pi / 2 := hx_eq ▸ hk_lt
      rw [hx_eq]
      exact le_trans (hwinL_abs x_mid ⟨hx_mid_ioo.1.le, hx_mid_lt.le⟩) hpi_le
    · exfalso; exact not_lt_of_gt (lt_trans hxR_gt hgt) hk_lt
  · intro hT₁_ne k hk_gt
    rcases (hx_props k).2.2 with ⟨_, hlt, _⟩ | ⟨hj_eq, hx_eq⟩ | ⟨_, _, hφ_b⟩
    · exfalso; exact not_lt_of_gt (lt_trans hlt hxL_lt) hk_gt
    · have hx_mid_gt : Real.pi / 2 < x_mid := hx_eq ▸ hk_gt
      have hmid_mem : x_mid ∈ Icc (0 : ℝ) Real.pi :=
        ⟨(hxL_pos.trans hx_mid_ioo.1).le, (hx_mid_ioo.2.trans hxR_lt).le⟩
      have hwinR_mid : |φR x_mid - ((j₀ + (k : ℤ) : ℤ) : ℝ) * Real.pi| ≤ Real.pi / 4 := by
        rw [hj_eq]
        exact hwinR_abs x_mid ⟨hx_mid_gt.le, hx_mid_ioo.2.le⟩
      have hres := hright_shift_step x_mid (j₀ + (k : ℤ)) hmid_mem hx_mid_gt hwinR_mid hT₁_ne
      simpa only [hx_eq] using hres
    · exact hright_shift_step (x_node k) (j₀ + (k : ℤ))
        ⟨(hx_props k).1.1.le, (hx_props k).1.2.le⟩ hk_gt hφ_b hT₁_ne

lemma nodal_count_case34 (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ) (n : ℕ)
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
    (hmidR_far : c_Rmid ≤ |Real.sin ((μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ +
        Real.pi / 2) + (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))| →
      (psi₁Right L (μ n : ℂ) (Real.pi / 2)).re ≠ 0 ∧
      0 < (psi₁Right L (μ n : ℂ) (Real.pi / 2)).re *
        (Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2) *
          Real.sin ((μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2) +
            (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))))
    (hmidL_near : |Real.sin (μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ +
        Real.pi / 2)| < c_split →
      ∃ k_L : ℤ,
        |(μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2) -
          (k_L : ℝ) * Real.pi| < Real.pi / 48 ∧
        μ n * (Real.pi / 2 - Real.pi / (10 * (n : ℝ))) -
          rho L.V (Real.pi / 2 - Real.pi / (10 * (n : ℝ))) - L.θ + Real.pi / 2 ≤
          (k_L : ℝ) * Real.pi - Real.pi / 96 ∧
        c_split ≤ |Real.sin (μ n * (Real.pi / 2 - Real.pi / (10 * (n : ℝ))) -
          rho L.V (Real.pi / 2 - Real.pi / (10 * (n : ℝ))) - L.θ + Real.pi / 2)| ∧
        (-1 : ℝ) ^ k_L * (psi₁Left L (μ n : ℂ) (Real.pi / 2 - Real.pi / (10 * (n : ℝ)))).re < 0 ∧
        (∀ x ∈ Ioo (Real.pi / 2 - Real.pi / (10 * (n : ℝ))) (Real.pi / 2),
          0 < (-1 : ℝ) ^ k_L *
            (-(μ n - L.V x) * (psi₂Left L (μ n : ℂ) x).re -
              L.m * (psi₂Left L (μ n : ℂ) x).re)) ∧
        (∀ x ∈ Icc (Real.pi / 2 - Real.pi / (10 * (n : ℝ))) (Real.pi / 2),
          |(μ n * x - rho L.V x - L.θ + Real.pi / 2) - (k_L : ℝ) * Real.pi| ≤ Real.pi / 4))
    (hmidR_near : |Real.sin ((μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ +
        Real.pi / 2) + (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))| < c_Rmid →
      ∃ k_R : ℤ,
        |((μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ + Real.pi / 2) +
            (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))) -
          (k_R : ℝ) * Real.pi| < Real.pi / 48 ∧
        (k_R : ℝ) * Real.pi + Real.pi / 96 ≤
          (μ n * (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) -
            rho L.V (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) - L.θ + Real.pi / 2) +
            (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) ∧
        c_Rmid ≤ |Real.sin ((μ n * (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) -
          rho L.V (Real.pi / 2 + Real.pi / (10 * (n : ℝ))) - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))| ∧
        0 < (-1 : ℝ) ^ k_R *
          (psi₁Right L (μ n : ℂ) (Real.pi / 2 + Real.pi / (10 * (n : ℝ)))).re ∧
        (∀ x ∈ Ioo (Real.pi / 2) (Real.pi / 2 + Real.pi / (10 * (n : ℝ))),
          0 < (-1 : ℝ) ^ k_R *
            (-(μ n - L.V x) * (psi₂Right L (μ n : ℂ) x).re -
              L.m * (psi₂Right L (μ n : ℂ) x).re)) ∧
        (∀ x ∈ Icc (Real.pi / 2) (Real.pi / 2 + Real.pi / (10 * (n : ℝ))),
          |((μ n * x - rho L.V x - L.θ + Real.pi / 2) +
              (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))) -
            (k_R : ℝ) * Real.pi| ≤ Real.pi / 4))
    (hxL_pos : 0 < Real.pi / 2 - Real.pi / (10 * (n : ℝ)))
    (hxL_lt : Real.pi / 2 - Real.pi / (10 * (n : ℝ)) < Real.pi / 2)
    (hxR_gt : Real.pi / 2 < Real.pi / 2 + Real.pi / (10 * (n : ℝ)))
    (hxR_lt : Real.pi / 2 + Real.pi / (10 * (n : ℝ)) < Real.pi)
    {j₀ : ℤ}
    (hj₀_nonneg : 0 ≤ j₀)
    (hj₀_low : (j₀ : ℝ) * Real.pi - Real.pi < μ n * 0 - rho L.V 0 - L.θ + Real.pi / 2)
    (hj₀_hi : μ n * 0 - rho L.V 0 - L.θ + Real.pi / 2 < (j₀ : ℝ) * Real.pi)
    (hj_end_low : ((j₀ + (n : ℤ) - 1 : ℤ) : ℝ) * Real.pi <
      (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
        (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)))
    (hj_end_hi : (μ n * Real.pi - rho L.V Real.pi - L.θ + Real.pi / 2) +
        (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) < ((j₀ + (n : ℤ) : ℤ) : ℝ) * Real.pi)
    {MV : ℝ} (hMV_b : ∀ x ∈ Icc (0 : ℝ) Real.pi, |L.V x| ≤ MV)
    (hMV_pos : 0 < MV) (hμ_half : (n : ℝ) / 2 ≤ μ n) (h16MV : 16 * MV + 4 ≤ (n : ℝ))
    (hright_shift_step : ∀ (x_node_k : ℝ) (j_k : ℤ),
      x_node_k ∈ Icc (0 : ℝ) Real.pi →
      Real.pi / 2 < x_node_k →
      |((μ n * x_node_k - rho L.V x_node_k - L.θ + Real.pi / 2) +
          (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))) -
        (j_k : ℝ) * Real.pi| ≤ Real.pi / 4 →
      nodalT1Star L n ≠ 0 →
      ∃ j : ℕ, |(μ n * x_node_k - rho L.V x_node_k) -
        ((j : ℝ) * Real.pi + Real.arctan (nodalC1Star L n / nodalT1Star L n))| ≤ Real.pi / 2)
    (hmidL : ¬ c_split ≤ |Real.sin (μ n * (Real.pi / 2) - rho L.V (Real.pi / 2) - L.θ +
      Real.pi / 2)|) :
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
  set gL' : ℝ → ℝ := fun x ↦
    -(μ n - L.V x) * (psi₂Left L (μ n : ℂ) x).re - L.m * (psi₂Left L (μ n : ℂ) x).re
  set gR : ℝ → ℝ := fun x ↦ (psi₁Right L (μ n : ℂ) x).re
  set φL : ℝ → ℝ := fun x ↦ μ n * x - rho L.V x - L.θ + Real.pi / 2
  set δ_half : ℝ := -(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)
  set φR : ℝ → ℝ := fun x ↦ φL x + δ_half
  set R : ℝ := Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2)
  set h_step : ℝ := Real.pi / (10 * (n : ℝ))
  set x_L : ℝ := Real.pi / 2 - h_step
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
  have hsin_zpow_pos : ∀ (k : ℤ) (u : ℝ), (k : ℝ) * Real.pi < u →
      u < ((k + 1 : ℤ) : ℝ) * Real.pi → 0 < (-1 : ℝ) ^ k * Real.sin u := by
    intro k u hu1 hu2
    have heq : u = (u - (k : ℝ) * Real.pi) + (k : ℝ) * Real.pi := by ring
    have hs : (-1 : ℝ) ^ k * Real.sin u = Real.sin (u - (k : ℝ) * Real.pi) := by
      conv_lhs => rw [heq, Real.sin_add_int_mul_pi, ← mul_assoc, ← mul_zpow, neg_one_mul,
        neg_neg, one_zpow, one_mul]
    rw [hs]
    push_cast at hu2
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_zpow_neg : ∀ (k : ℤ) (u : ℝ), ((k - 1 : ℤ) : ℝ) * Real.pi < u →
      u < (k : ℝ) * Real.pi → (-1 : ℝ) ^ k * Real.sin u < 0 := by
    intro k u hu1 hu2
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
  have hpsi_eq_gL : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) (Real.pi / 2) → x < Real.pi / 2 →
      (psi₁ L (μ n : ℂ) x = 0 ↔ gL x = 0) := fun hx hlt ↦ by
    dsimp only [gL]
    rw [psi₁_of_lt_half_pi L (μ n : ℂ) hlt]
    have him := (psi_im_eq_zero_of_real L (μ n) ⟨hx.1, hx.2.trans hhalf_pi_R.le⟩).1
    rw [psi₁_of_lt_half_pi L (μ n : ℂ) hlt] at him
    constructor
    · intro h0; rw [h0, Complex.zero_re]
    · intro h0; exact Complex.ext h0 him
  have hpsi_eq_gR : ∀ {x : ℝ}, x ∈ Icc (Real.pi / 2) Real.pi →
      (psi₁ L (μ n : ℂ) x = 0 ↔ gR x = 0) := fun hx ↦ by
    dsimp only [gR]
    rw [psi₁_of_half_pi_le L (μ n : ℂ) hx.1]
    have him := (psi_im_eq_zero_of_real L (μ n) ⟨hhalf_pi_L.le.trans hx.1, hx.2⟩).1
    rw [psi₁_of_half_pi_le L (μ n : ℂ) hx.1] at him
    constructor
    · intro h0; rw [h0, Complex.zero_re]
    · intro h0; exact Complex.ext h0 him
  have hmidL_lt := not_le.mp hmidL
  obtain ⟨k_L, hkl_48, hxL_le, hsin_xL, hgL_xL_neg, hgL'_pos, hwinL_abs⟩ := hmidL_near hmidL_lt
  obtain ⟨zL, hzL_mem, hzL_mono, hzL_all⟩ := count_zeros_sin_perturbed hxL_pos zero_lt_one
    (lt_min hc_θ hc_split) (hgL_cont.mono (Icc_subset_Icc_right hxL_lt.le))
    (fun x hx ↦ psi₁_left_re_deriv L (μ n) ⟨hx.1, lt_trans hx.2 hxL_lt⟩)
    (hφL_cont.mono (Icc_subset_Icc_right hxL_lt.le))
    (hφL_mono.mono (Icc_subset_Icc_right hxL_lt.le))
    (fun x hx ↦ hφL'_pos x ⟨hx.1.le, (lt_trans hx.2 hxL_lt).le⟩)
    (fun x hx ↦ hgL_approx x ⟨hx.1, hx.2.trans hxL_lt.le⟩)
    (fun x hx ↦ hgL'_approx x ⟨hx.1, lt_trans hx.2 hxL_lt⟩)
    hsin_φL0 (le_trans (min_le_right _ _) hsin_xL) hδL
  have hgL_mono : ∀ ⦃x y : ℝ⦄, x ∈ Icc x_L (Real.pi / 2) → y ∈ Icc x_L (Real.pi / 2) →
      x < y → (-1 : ℝ) ^ k_L * gL x < (-1 : ℝ) ^ k_L * gL y := by
    intro x y hx hy hxy
    have hcont : ContinuousOn (fun t ↦ (-1 : ℝ) ^ k_L * gL t) (Icc x y) :=
      continuous_const.continuousOn.mul
        ((hgL_cont.mono (Icc_subset_Icc_left hxL_pos.le)).mono (Icc_subset_Icc hx.1 hy.2))
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (-1 : ℝ) ^ k_L * gL t)
      (fun t ↦ (-1 : ℝ) ^ k_L * gL' t) hxy hcont (fun z hz ↦ by
        have hz_ioo : z ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
          ⟨lt_of_lt_of_le hxL_pos (le_trans hx.1 hz.1.le), lt_of_lt_of_le hz.2 hy.2⟩
        exact (psi₁_left_re_deriv L (μ n) hz_ioo).const_mul ((-1 : ℝ) ^ k_L))
    have hc_win : c ∈ Ioo x_L (Real.pi / 2) :=
      ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
    have hcp := hgL'_pos c hc_win
    have hpos_slope : 0 < ((-1 : ℝ) ^ k_L * gL y - (-1 : ℝ) ^ k_L * gL x) / (y - x) := by
      rw [← hc_eq]; exact hcp
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hpos_slope)
  have hn4 : (4 : ℝ) < (n : ℝ) := by linarith only [h16MV, hMV_pos]
  have h4pi : 4 * Real.pi < (n : ℝ) * Real.pi := mul_lt_mul_of_pos_right hn4 Real.pi_pos
  have hkL_ge_j0 : j₀ ≤ k_L := by
    have hgap_L : Real.pi < φL (Real.pi / 2) - φL 0 := by
      have hid : φL (Real.pi / 2) - φL 0 =
          μ n * (Real.pi / 2) - ∫ t in (0 : ℝ)..(Real.pi / 2), L.V t := by
        dsimp only [φL]; rw [mul_zero, rho_zero, rho_def]; ring
      have hρb : |∫ t in (0 : ℝ)..(Real.pi / 2), L.V t| ≤ MV * (Real.pi / 2) := by
        rw [← Real.norm_eq_abs]
        have h1' := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
          (b := Real.pi / 2) (f := L.V) (C := MV) fun t ht ↦ by
            rw [uIoc_of_le hhalf_pi_L.le] at ht
            exact hMV_b t ⟨ht.1.le, ht.2.trans hhalf_pi_R.le⟩
        simpa [abs_of_pos hhalf_pi_L] using h1'
      have h1 : MV * (Real.pi / 2) ≤ ((n : ℝ) * Real.pi - 4 * Real.pi) / 32 := by
        have h16 : 16 * MV ≤ (n : ℝ) - 4 := by linarith only [h16MV]
        calc MV * (Real.pi / 2) = (16 * MV) * Real.pi / 32 := by ring
          _ ≤ ((n : ℝ) - 4) * Real.pi / 32 := by gcongr
          _ = ((n : ℝ) * Real.pi - 4 * Real.pi) / 32 := by ring
      have h2 : (n : ℝ) * Real.pi / 4 ≤ μ n * (Real.pi / 2) := by
        have := mul_le_mul_of_nonneg_right hμ_half hhalf_pi_L.le; linarith only [this]
      have hV_ub : ∫ t in (0 : ℝ)..(Real.pi / 2), L.V t ≤ MV * (Real.pi / 2) := (abs_le.mp hρb).2
      linarith only [hid, hV_ub, h1, h2, h4pi]
    have hpi_lt : ((j₀ - 1 : ℤ) : ℝ) * Real.pi < (k_L : ℝ) * Real.pi := by
      have h1 : ((j₀ - 1 : ℤ) : ℝ) * Real.pi = (j₀ : ℝ) * Real.pi - Real.pi := by push_cast; ring
      have hkl_hi : φL (Real.pi / 2) - (k_L : ℝ) * Real.pi < Real.pi / 48 := (abs_lt.mp hkl_48).2
      have hj0' : (j₀ : ℝ) * Real.pi - Real.pi < φL 0 := hj₀_low
      linarith only [h1, hgap_L, hkl_hi, hj0', Real.pi_pos]
    have : j₀ - 1 < k_L := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp hpi_lt)
    omega
  have hkL_le_end : k_L ≤ j₀ + (n : ℤ) - 1 := by
    have hgap_R : Real.pi < φR Real.pi - φR (Real.pi / 2) := by
      have hid : φR Real.pi - φR (Real.pi / 2) =
          μ n * (Real.pi / 2) - ∫ t in (Real.pi / 2)..Real.pi, L.V t := by
        dsimp only [φR, φL, rho]
        have h1' := L.hV_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2)
        have h2' := L.hV_cont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi
        linarith [intervalIntegral.integral_add_adjacent_intervals h1' h2']
      have hρb : |∫ t in (Real.pi / 2)..Real.pi, L.V t| ≤ MV * (Real.pi / 2) := by
        rw [← Real.norm_eq_abs]
        have h1' := intervalIntegral.norm_integral_le_of_norm_le_const (a := Real.pi / 2)
          (b := Real.pi) (f := L.V) (C := MV) fun t ht ↦ by
            rw [uIoc_of_le hhalf_pi_R.le] at ht
            exact hMV_b t ⟨hhalf_pi_L.le.trans ht.1.le, ht.2⟩
        have hsub : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
        rwa [hsub, abs_of_pos hhalf_pi_L] at h1'
      have h1 : MV * (Real.pi / 2) ≤ ((n : ℝ) * Real.pi - 4 * Real.pi) / 32 := by
        have h16 : 16 * MV ≤ (n : ℝ) - 4 := by linarith only [h16MV]
        calc MV * (Real.pi / 2) = (16 * MV) * Real.pi / 32 := by ring
          _ ≤ ((n : ℝ) - 4) * Real.pi / 32 := by gcongr
          _ = ((n : ℝ) * Real.pi - 4 * Real.pi) / 32 := by ring
      have h2 : (n : ℝ) * Real.pi / 4 ≤ μ n * (Real.pi / 2) := by
        have := mul_le_mul_of_nonneg_right hμ_half hhalf_pi_L.le; linarith only [this]
      have hV_ub : ∫ t in (Real.pi / 2)..Real.pi, L.V t ≤ MV * (Real.pi / 2) := (abs_le.mp hρb).2
      linarith only [hid, hV_ub, h1, h2, h4pi]
    have hpi_lt : (k_L : ℝ) * Real.pi < ((j₀ + (n : ℤ) : ℤ) : ℝ) * Real.pi := by
      have hkl_lo : -(Real.pi / 48) < φL (Real.pi / 2) - (k_L : ℝ) * Real.pi :=
        (abs_lt.mp hkl_48).1
      have hδ_lo : -(Real.pi / 2) < δ_half := (abs_lt.mp hδ_b).1
      have hφR_def : φR (Real.pi / 2) = φL (Real.pi / 2) + δ_half := rfl
      have h_end' : φR Real.pi < ((j₀ + (n : ℤ) : ℤ) : ℝ) * Real.pi := hj_end_hi
      linarith only [hgap_R, hkl_lo, hδ_lo, hφR_def, h_end', Real.pi_pos]
    have : k_L < j₀ + (n : ℤ) := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp hpi_lt)
    omega
  by_cases hmidR : c_Rmid ≤ |Real.sin (φR (Real.pi / 2))|
  · -- Case 3: `|sin(φL(π/2))| < c_split` and `|sin(φR(π/2))| ≥ c_Rmid`.
    obtain ⟨hgR_half_ne, hgR_sgn⟩ := hmidR_far hmidR
    have hgL_half_ne : gL (Real.pi / 2) ≠ 0 := by
      intro h0
      apply hgR_half_ne
      change gR (Real.pi / 2) = 0
      rw [hg_half_eq, h0, mul_zero]
    have hsinR_ne : Real.sin (φR (Real.pi / 2)) ≠ 0 := by
      intro hs0; rw [hs0, abs_zero] at hmidR; linarith
    obtain ⟨zR, hzR_mem, hzR_mono, hzR_all⟩ := count_zeros_sin_perturbed hhalf_pi_R hR_pos
      hc_Rmid hgR_cont
      (fun x hx ↦ psi₁_right_re_deriv L (μ n) hx) hφR_cont
      hφR_mono (fun x hx ↦ hφR'_pos x ⟨hx.1.le, hx.2.le⟩)
      hgR_approx hgR'_approx hmidR hsin_φR_pi hδR
    have hφR_dist_kL : |φR (Real.pi / 2) - (k_L : ℝ) * Real.pi| <
        Real.pi / 2 + Real.pi / 48 := by
      dsimp only [φR]
      have heq : (φL (Real.pi / 2) + δ_half) - (k_L : ℝ) * Real.pi =
          (φL (Real.pi / 2) - (k_L : ℝ) * Real.pi) + δ_half := by ring
      rw [heq, add_comm (Real.pi / 2) (Real.pi / 48)]
      exact (abs_add_le _ _).trans_lt (add_lt_add hkl_48 hδ_b)
    have hgL_half_sgn : 0 < gL (Real.pi / 2) * Real.sin (φR (Real.pi / 2)) := by
      have hpos : 0 < (L.σ * R) * (gL (Real.pi / 2) * Real.sin (φR (Real.pi / 2))) := by
        have hid : (L.σ * R) * (gL (Real.pi / 2) * Real.sin (φR (Real.pi / 2))) =
            gR (Real.pi / 2) * (R * Real.sin (φR (Real.pi / 2))) := by
          rw [hg_half_eq]; ring
        rw [hid]; exact hgR_sgn
      exact (mul_pos_iff_of_pos_left (mul_pos L.hσ hR_pos)).mp hpos
    have hgL_half_sgn_ne : (-1 : ℝ) ^ k_L * gL (Real.pi / 2) < 0 ∨
        0 < (-1 : ℝ) ^ k_L * gL (Real.pi / 2) :=
      lt_or_gt_of_ne (mul_ne_zero (zpow_ne_zero k_L (by norm_num)) hgL_half_ne)
    rcases hgL_half_sgn_ne with hgL_half_neg | hgL_half_pos
    · -- Subcase 3a: `(-1)^k_L * gL(π/2) < 0`: zero bridge zeros in `[x_L, π/2]`.
      have hsinR_neg : (-1 : ℝ) ^ k_L * Real.sin (φR (Real.pi / 2)) < 0 := by
        have hid : (-1 : ℝ) ^ k_L * Real.sin (φR (Real.pi / 2)) *
            ((-1 : ℝ) ^ k_L * gL (Real.pi / 2)) =
            gL (Real.pi / 2) * Real.sin (φR (Real.pi / 2)) := by
          have : (-1 : ℝ) ^ k_L * (-1 : ℝ) ^ k_L = 1 := by rw [← mul_zpow]; norm_num
          linear_combination (gL (Real.pi / 2) * Real.sin (φR (Real.pi / 2))) * this
        nlinarith [hgL_half_sgn, hgL_half_neg]
      have hφR_lt_kL : φR (Real.pi / 2) < (k_L : ℝ) * Real.pi := by
        by_contra hle
        have hge := not_lt.mp hle
        have hgt : (k_L : ℝ) * Real.pi < φR (Real.pi / 2) := by
          rcases eq_or_lt_of_le hge with h | h
          · exfalso; rw [← h, Real.sin_int_mul_pi] at hsinR_ne; exact hsinR_ne rfl
          · exact h
        have hs := hsin_zpow_pos k_L (φR (Real.pi / 2)) hgt
          (by push_cast; linarith [(abs_lt.mp hφR_dist_kL).2, Real.pi_pos])
        linarith
      have hkm1_lt_φR : ((k_L - 1 : ℤ) : ℝ) * Real.pi < φR (Real.pi / 2) := by
        push_cast; linarith [(abs_lt.mp hφR_dist_kL).1, Real.pi_pos]
      have hgL_win_neg : ∀ x ∈ Icc x_L (Real.pi / 2), gL x ≠ 0 := by
        intro x hx hgx
        rcases eq_or_lt_of_le hx.2 with h | h
        · rw [h] at hgx; exact hgL_half_ne hgx
        · have hlt := hgL_mono hx ⟨hxL_lt.le, le_rfl⟩ h
          have h0 : (-1 : ℝ) ^ k_L * gL x = 0 := by rw [hgx, mul_zero]
          linarith
      have hL_range : ∀ j : ℤ, j₀ ≤ j → j ≤ k_L - 1 →
          φL 0 < (j : ℝ) * Real.pi ∧ (j : ℝ) * Real.pi < φL x_L := fun j hj1 hj2 ↦
        ⟨lt_of_lt_of_le hj₀_hi (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj1) Real.pi_pos.le),
         by
          have hle1 : (j : ℝ) * Real.pi ≤ ((k_L - 1 : ℤ) : ℝ) * Real.pi :=
            mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj2) Real.pi_pos.le
          have hlo : (k_L : ℝ) * Real.pi - Real.pi / 4 ≤ φL x_L := by
            have h1 := (abs_le.mp (hwinL_abs x_L ⟨le_rfl, hxL_lt.le⟩)).1
            change (k_L : ℝ) * Real.pi - Real.pi / 4 ≤
              μ n * x_L - rho L.V x_L - L.θ + Real.pi / 2
            linarith only [h1]
          push_cast at hle1; linarith only [hle1, hlo, Real.pi_pos]⟩
      have hR_range : ∀ j : ℤ, k_L ≤ j → j ≤ j₀ + (n : ℤ) - 1 →
          φR (Real.pi / 2) < (j : ℝ) * Real.pi ∧ (j : ℝ) * Real.pi < φR Real.pi :=
        fun j hj1 hj2 ↦
          ⟨lt_of_lt_of_le hφR_lt_kL
            (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj1) Real.pi_pos.le),
           lt_of_le_of_lt
            (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj2) Real.pi_pos.le) hj_end_low⟩
      let x_node : Fin n → ℝ := fun k ↦
        let j : ℤ := j₀ + (k : ℤ)
        if j ≤ k_L - 1 then zL j else zR j
      have hx_props : ∀ k : Fin n,
          x_node k ∈ Ioo (0 : ℝ) Real.pi ∧
          psi₁ L (μ n : ℂ) (x_node k) = 0 ∧
          ((j₀ + (k : ℤ) ≤ k_L - 1 ∧ x_node k < Real.pi / 2 ∧
              |φL (x_node k) - ((j₀ + (k : ℤ) : ℤ) : ℝ) * Real.pi| ≤ Real.pi / 4) ∨
            (k_L ≤ j₀ + (k : ℤ) ∧ Real.pi / 2 < x_node k ∧
              |φR (x_node k) - ((j₀ + (k : ℤ) : ℤ) : ℝ) * Real.pi| ≤ Real.pi / 4)) := by
        intro k
        dsimp only [x_node]
        set j : ℤ := j₀ + (k : ℤ)
        split_ifs with hjk
        · obtain ⟨hja, hjb⟩ := hL_range j (by dsimp only [j]; omega) hjk
          obtain ⟨hz_ioo, hgz, hφ_b⟩ := hzL_mem j hja hjb
          have hz_lt := lt_trans hz_ioo.2 hxL_lt
          exact ⟨⟨hz_ioo.1, lt_trans hz_lt hhalf_pi_R⟩,
            (hpsi_eq_gL ⟨hz_ioo.1.le, hz_lt.le⟩ hz_lt).mpr hgz,
            Or.inl ⟨hjk, hz_lt, hφ_b⟩⟩
        · have hj_ge : k_L ≤ j := by omega
          have hj_le : j ≤ j₀ + (n : ℤ) - 1 := by dsimp only [j]; omega
          obtain ⟨hja, hjb⟩ := hR_range j hj_ge hj_le
          obtain ⟨hz_ioo, hgz, hφ_b⟩ := hzR_mem j hja hjb
          exact ⟨⟨lt_trans hhalf_pi_L hz_ioo.1, hz_ioo.2⟩,
            (hpsi_eq_gR ⟨hz_ioo.1.le, hz_ioo.2.le⟩).mpr hgz,
            Or.inr ⟨hj_ge, hz_ioo.1, hφ_b⟩⟩
      refine ⟨x_node, ?_, fun k ↦ (hx_props k).1, ?_, ?_, ?_⟩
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
            simp only [x_node, show ¬ (j₀ + (k₁ : ℤ) ≤ k_L - 1) by omega, ite_false]
          have hx2 : x_node k₂ = zR (j₀ + (k₂ : ℤ)) := by
            simp only [x_node, show ¬ (j₀ + (k₂ : ℤ) ≤ k_L - 1) by omega, ite_false]
          rw [hx1, hx2]
          exact hzR_mono (j₀ + (k₁ : ℤ)) (j₀ + (k₂ : ℤ))
            (hR_range (j₀ + (k₁ : ℤ)) h1 (by omega)).1 hj_lt
            (hR_range (j₀ + (k₂ : ℤ)) h2 (by omega)).2
      · intro x hx
        constructor
        · intro hpsi0
          rcases lt_trichotomy x (Real.pi / 2) with hlt | rfl | hgt
          · have hgx0 := (hpsi_eq_gL ⟨hx.1, hlt.le⟩ hlt).mp hpsi0
            by_cases hxl : x_L ≤ x
            · exfalso; exact hgL_win_neg x ⟨hxl, hlt.le⟩ hgx0
            · have hxl_lt : x < x_L := not_le.mp hxl
              obtain ⟨j, hja, hjb, hzx⟩ := hzL_all x ⟨hx.1, hxl_lt.le⟩ hgx0
              have hj_lo : j₀ ≤ j := by
                have hlt1 : ((j₀ - 1 : ℤ) : ℝ) * Real.pi < (j : ℝ) * Real.pi := by
                  push_cast; dsimp only [φL] at hja; linarith only [hj₀_low, hja]
                have : j₀ - 1 < j := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp hlt1)
                omega
              have hj_hi : j ≤ k_L - 1 := by
                have hφx_lt : φL x_L < (k_L : ℝ) * Real.pi := by
                  have hφL_eq : φL x_L = μ n * x_L - rho L.V x_L - L.θ + Real.pi / 2 := rfl
                  rw [hφL_eq]
                  linarith only [hxL_le, Real.pi_pos]
                have hlt1 : (j : ℝ) * Real.pi < (k_L : ℝ) * Real.pi := lt_trans hjb hφx_lt
                have : j < k_L := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp hlt1)
                omega
              let k : Fin n := ⟨(j - j₀).toNat, by omega⟩
              have hjk_eq : j₀ + (k : ℤ) = j := by dsimp only [k]; omega
              refine ⟨k, ?_⟩
              simp only [x_node, hjk_eq, hj_hi, ite_true]
              exact hzx
          · exfalso; exact hgL_half_ne (by
              have h0 := (hpsi_eq_gR ⟨le_rfl, hhalf_pi_R.le⟩).mp hpsi0
              rw [hg_half_eq] at h0; exact (mul_eq_zero.mp h0).resolve_left L.hσ.ne')
          · have hgx0 := (hpsi_eq_gR ⟨hgt.le, hx.2⟩).mp hpsi0
            obtain ⟨j, hja, hjb, hzx⟩ := hzR_all x ⟨hgt.le, hx.2⟩ hgx0
            have hj_lo : k_L ≤ j := by
              have hlt1 : ((k_L - 1 : ℤ) : ℝ) * Real.pi < (j : ℝ) * Real.pi :=
                lt_trans hkm1_lt_φR hja
              have : k_L - 1 < j := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp hlt1)
              omega
            have hj_hi : j ≤ j₀ + (n : ℤ) - 1 := by
              have hlt1 : (j : ℝ) * Real.pi < ((j₀ + (n : ℤ) : ℤ) : ℝ) * Real.pi :=
                lt_trans hjb hj_end_hi
              have : j < j₀ + (n : ℤ) :=
                Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp hlt1)
              omega
            let k : Fin n := ⟨(j - j₀).toNat, by omega⟩
            have hjk_eq : j₀ + (k : ℤ) = j := by dsimp only [k]; omega
            refine ⟨k, ?_⟩
            simp only [x_node, hjk_eq, show ¬ (j ≤ k_L - 1) by omega, ite_false]
            exact hzx
        · rintro ⟨k, rfl⟩; exact (hx_props k).2.1
      · intro k hk_lt
        rcases (hx_props k).2.2 with ⟨_, _, hφ_b⟩ | ⟨_, hgt, _⟩
        · have hj_nn : 0 ≤ j₀ + (k : ℤ) := by omega
          refine ⟨(j₀ + (k : ℤ)).toNat, ?_⟩
          have hcast : ((j₀ + (k : ℤ)).toNat : ℝ) = ((j₀ + (k : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hj_nn
          rw [hcast]
          have hpi_le : Real.pi / 4 ≤ Real.pi / 2 := by linarith only [Real.pi_pos]
          exact le_trans hφ_b hpi_le
        · linarith only [hk_lt, hgt]
      · intro hT₁_ne k hk_gt
        rcases (hx_props k).2.2 with ⟨_, hlt, _⟩ | ⟨_, _, hφ_b⟩
        · linarith only [hk_gt, hlt]
        · exact hright_shift_step (x_node k) (j₀ + (k : ℤ))
            ⟨(hx_props k).1.1.le, (hx_props k).1.2.le⟩ hk_gt hφ_b hT₁_ne
    · -- Subcase 3b: `0 < (-1)^k_L * gL(π/2)`: unique bridge zero `x_mid ∈ (x_L, π/2)`
      have hsinR_pos : 0 < (-1 : ℝ) ^ k_L * Real.sin (φR (Real.pi / 2)) := by
        have hid : (-1 : ℝ) ^ k_L * Real.sin (φR (Real.pi / 2)) *
            ((-1 : ℝ) ^ k_L * gL (Real.pi / 2)) =
            gL (Real.pi / 2) * Real.sin (φR (Real.pi / 2)) := by
          have : (-1 : ℝ) ^ k_L * (-1 : ℝ) ^ k_L = 1 := by rw [← mul_zpow]; norm_num
          linear_combination (gL (Real.pi / 2) * Real.sin (φR (Real.pi / 2))) * this
        have hpos : 0 < ((-1 : ℝ) ^ k_L * Real.sin (φR (Real.pi / 2))) *
            ((-1 : ℝ) ^ k_L * gL (Real.pi / 2)) := by
          rw [hid]; exact hgL_half_sgn
        exact (mul_pos_iff_of_pos_right hgL_half_pos).mp hpos
      have hkL_lt_φR : (k_L : ℝ) * Real.pi < φR (Real.pi / 2) := by
        by_contra hle
        have hge := not_lt.mp hle
        have hlt : φR (Real.pi / 2) < (k_L : ℝ) * Real.pi := by
          rcases eq_or_lt_of_le hge with h | h
          · exfalso; rw [h, Real.sin_int_mul_pi] at hsinR_ne; exact hsinR_ne rfl
          · exact h
        have hs := hsin_zpow_neg k_L (φR (Real.pi / 2))
          (by push_cast; linarith only [(abs_lt.mp hφR_dist_kL).1, Real.pi_pos]) hlt
        linarith only [hsinR_pos, hs]
      have hφR_lt_kp1 : φR (Real.pi / 2) < ((k_L + 1 : ℤ) : ℝ) * Real.pi := by
        push_cast; linarith only [(abs_lt.mp hφR_dist_kL).2, Real.pi_pos]
      have hcont_win : ContinuousOn (fun t ↦ (-1 : ℝ) ^ k_L * gL t) (Icc x_L (Real.pi / 2)) :=
        continuous_const.continuousOn.mul (hgL_cont.mono (Icc_subset_Icc_left hxL_pos.le))
      obtain ⟨x_mid, hx_mid_icc, hmid_zero⟩ := intermediate_value_Icc hxL_lt.le hcont_win
        ⟨hgL_xL_neg.le, hgL_half_pos.le⟩
      have hx_mid_ioo : x_mid ∈ Ioo x_L (Real.pi / 2) := by
        refine ⟨?_, ?_⟩
        · rcases eq_or_lt_of_le hx_mid_icc.1 with h | h
          · exfalso; rw [← h] at hmid_zero; exact absurd hmid_zero hgL_xL_neg.ne
          · exact h
        · rcases eq_or_lt_of_le hx_mid_icc.2 with h | h
          · exfalso; rw [h] at hmid_zero; exact absurd hmid_zero hgL_half_pos.ne'
          · exact h
      have hg_mid : gL x_mid = 0 :=
        (mul_eq_zero.mp hmid_zero).resolve_left (zpow_ne_zero k_L (by norm_num))
      have hx_mid_uniq : ∀ x ∈ Icc x_L (Real.pi / 2), gL x = 0 → x = x_mid := by
        intro x hx hgx
        rcases lt_trichotomy x x_mid with hlt | rfl | hgt
        · have := hgL_mono hx hx_mid_icc hlt; simp [hgx, hg_mid] at this
        · rfl
        · have := hgL_mono hx_mid_icc hx hgt; simp [hgx, hg_mid] at this
      have hL_range : ∀ j : ℤ, j₀ ≤ j → j ≤ k_L - 1 →
          φL 0 < (j : ℝ) * Real.pi ∧ (j : ℝ) * Real.pi < φL x_L := fun j hj1 hj2 ↦
        ⟨lt_of_lt_of_le hj₀_hi (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj1) Real.pi_pos.le),
         by
          have hle1 : (j : ℝ) * Real.pi ≤ ((k_L - 1 : ℤ) : ℝ) * Real.pi :=
            mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj2) Real.pi_pos.le
          have hlo : (k_L : ℝ) * Real.pi - Real.pi / 4 ≤ φL x_L := by
            have h1 := (abs_le.mp (hwinL_abs x_L ⟨le_rfl, hxL_lt.le⟩)).1
            change (k_L : ℝ) * Real.pi - Real.pi / 4 ≤
              μ n * x_L - rho L.V x_L - L.θ + Real.pi / 2
            linarith only [h1]
          push_cast at hle1; linarith only [hle1, hlo, Real.pi_pos]⟩
      have hR_range : ∀ j : ℤ, k_L + 1 ≤ j → j ≤ j₀ + (n : ℤ) - 1 →
          φR (Real.pi / 2) < (j : ℝ) * Real.pi ∧ (j : ℝ) * Real.pi < φR Real.pi :=
        fun j hj1 hj2 ↦
          ⟨lt_of_lt_of_le hφR_lt_kp1
            (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj1) Real.pi_pos.le),
           lt_of_le_of_lt
            (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj2) Real.pi_pos.le) hj_end_low⟩
      let x_node : Fin n → ℝ := fun k ↦
        let j : ℤ := j₀ + (k : ℤ)
        if j ≤ k_L - 1 then zL j else if j = k_L then x_mid else zR j
      have hx_props : ∀ k : Fin n,
          x_node k ∈ Ioo (0 : ℝ) Real.pi ∧
          psi₁ L (μ n : ℂ) (x_node k) = 0 ∧
          ((j₀ + (k : ℤ) ≤ k_L ∧ x_node k < Real.pi / 2 ∧
              |φL (x_node k) - ((j₀ + (k : ℤ) : ℤ) : ℝ) * Real.pi| ≤ Real.pi / 4) ∨
            (k_L + 1 ≤ j₀ + (k : ℤ) ∧ Real.pi / 2 < x_node k ∧
              |φR (x_node k) - ((j₀ + (k : ℤ) : ℤ) : ℝ) * Real.pi| ≤ Real.pi / 4)) := by
        intro k
        dsimp only [x_node]
        set j : ℤ := j₀ + (k : ℤ)
        split_ifs with hj1 hj2
        · obtain ⟨hja, hjb⟩ := hL_range j (by dsimp only [j]; omega) hj1
          obtain ⟨hz_ioo, hgz, hφ_b⟩ := hzL_mem j hja hjb
          have hz_lt := lt_trans hz_ioo.2 hxL_lt
          exact ⟨⟨hz_ioo.1, lt_trans hz_lt hhalf_pi_R⟩,
            (hpsi_eq_gL ⟨hz_ioo.1.le, hz_lt.le⟩ hz_lt).mpr hgz,
            Or.inl ⟨by omega, hz_lt, hφ_b⟩⟩
        · subst hj2
          exact ⟨⟨lt_trans hxL_pos hx_mid_ioo.1, lt_trans hx_mid_ioo.2 hhalf_pi_R⟩,
            (hpsi_eq_gL ⟨(hxL_pos.trans hx_mid_ioo.1).le, hx_mid_ioo.2.le⟩ hx_mid_ioo.2).mpr
              hg_mid,
            Or.inl ⟨le_rfl, hx_mid_ioo.2, hwinL_abs x_mid ⟨hx_mid_ioo.1.le, hx_mid_ioo.2.le⟩⟩⟩
        · have hj_ge : k_L + 1 ≤ j := by omega
          have hj_le : j ≤ j₀ + (n : ℤ) - 1 := by dsimp only [j]; omega
          obtain ⟨hja, hjb⟩ := hR_range j hj_ge hj_le
          obtain ⟨hz_ioo, hgz, hφ_b⟩ := hzR_mem j hja hjb
          exact ⟨⟨lt_trans hhalf_pi_L hz_ioo.1, hz_ioo.2⟩,
            (hpsi_eq_gR ⟨hz_ioo.1.le, hz_ioo.2.le⟩).mpr hgz,
            Or.inr ⟨hj_ge, hz_ioo.1, hφ_b⟩⟩
      refine ⟨x_node, ?_, fun k ↦ (hx_props k).1, ?_, ?_, ?_⟩
      · intro k₁ k₂ hk12
        have hj_lt : j₀ + (k₁ : ℤ) < j₀ + (k₂ : ℤ) := by omega
        set j₁ : ℤ := j₀ + (k₁ : ℤ)
        set j₂ : ℤ := j₀ + (k₂ : ℤ)
        have hnode_eq_L : ∀ (k : Fin n), j₀ + (k : ℤ) ≤ k_L - 1 →
            x_node k = zL (j₀ + (k : ℤ)) := fun k h ↦ by simp only [x_node, h, ite_true]
        have hnode_eq_M : ∀ (k : Fin n), j₀ + (k : ℤ) = k_L →
            x_node k = x_mid := fun k h ↦ by
          simp only [x_node, h, show ¬ (k_L ≤ k_L - 1) by omega, ite_false, ite_true]
        have hnode_eq_R : ∀ (k : Fin n), k_L + 1 ≤ j₀ + (k : ℤ) →
            x_node k = zR (j₀ + (k : ℤ)) := fun k h ↦ by
          simp only [x_node, show ¬ (j₀ + (k : ℤ) ≤ k_L - 1) by omega,
            show ¬ (j₀ + (k : ℤ) = k_L) by omega, ite_false]
        rcases lt_trichotomy j₁ k_L with h1L | h1M | h1R <;>
        rcases lt_trichotomy j₂ k_L with h2L | h2M | h2R
        · have h1 : j₁ ≤ k_L - 1 := by omega
          have h2 : j₂ ≤ k_L - 1 := by omega
          rw [hnode_eq_L k₁ h1, hnode_eq_L k₂ h2]
          exact hzL_mono j₁ j₂ (hL_range j₁ (by omega) h1).1 hj_lt
            (hL_range j₂ (by omega) h2).2
        · have h1 : j₁ ≤ k_L - 1 := by omega
          rw [hnode_eq_L k₁ h1, hnode_eq_M k₂ h2M]
          exact lt_trans (hzL_mem j₁ (hL_range j₁ (by omega) h1).1
            (hL_range j₁ (by omega) h1).2).1.2 hx_mid_ioo.1
        · have h1 : j₁ ≤ k_L - 1 := by omega
          have h2 : k_L + 1 ≤ j₂ := by omega
          rw [hnode_eq_L k₁ h1, hnode_eq_R k₂ h2]
          exact lt_trans (lt_trans (hzL_mem j₁ (hL_range j₁ (by omega) h1).1
            (hL_range j₁ (by omega) h1).2).1.2 hxL_lt)
            (hzR_mem j₂ (hR_range j₂ h2 (by dsimp only [j₂]; omega)).1
              (hR_range j₂ h2 (by dsimp only [j₂]; omega)).2).1.1
        · omega
        · omega
        · have h2 : k_L + 1 ≤ j₂ := by omega
          rw [hnode_eq_M k₁ h1M, hnode_eq_R k₂ h2]
          exact lt_trans hx_mid_ioo.2
            (hzR_mem j₂ (hR_range j₂ h2 (by dsimp only [j₂]; omega)).1
              (hR_range j₂ h2 (by dsimp only [j₂]; omega)).2).1.1
        · omega
        · omega
        · have h1 : k_L + 1 ≤ j₁ := by omega
          have h2 : k_L + 1 ≤ j₂ := by omega
          rw [hnode_eq_R k₁ h1, hnode_eq_R k₂ h2]
          exact hzR_mono j₁ j₂
            (hR_range j₁ h1 (by dsimp only [j₁]; omega)).1 hj_lt
            (hR_range j₂ h2 (by dsimp only [j₂]; omega)).2
      · intro x hx
        constructor
        · intro hpsi0
          rcases lt_trichotomy x (Real.pi / 2) with hlt | rfl | hgt
          · have hgx0 := (hpsi_eq_gL ⟨hx.1, hlt.le⟩ hlt).mp hpsi0
            by_cases hxl : x_L ≤ x
            · have hx_eq := hx_mid_uniq x ⟨hxl, hlt.le⟩ hgx0
              let k : Fin n := ⟨(k_L - j₀).toNat, by omega⟩
              have hjk_eq : j₀ + (k : ℤ) = k_L := by dsimp only [k]; omega
              refine ⟨k, ?_⟩
              simp only [x_node, hjk_eq, show ¬ (k_L ≤ k_L - 1) by omega, ite_false, ite_true]
              exact hx_eq.symm
            · have hxl_lt : x < x_L := not_le.mp hxl
              obtain ⟨j, hja, hjb, hzx⟩ := hzL_all x ⟨hx.1, hxl_lt.le⟩ hgx0
              have hj_lo : j₀ ≤ j := by
                have hlt1 : ((j₀ - 1 : ℤ) : ℝ) * Real.pi < (j : ℝ) * Real.pi := by
                  push_cast; dsimp only [φL] at hja; linarith only [hj₀_low, hja]
                have : j₀ - 1 < j := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp hlt1)
                omega
              have hj_hi : j ≤ k_L - 1 := by
                have hφx_lt : φL x_L < (k_L : ℝ) * Real.pi := by
                  have hφL_eq : φL x_L = μ n * x_L - rho L.V x_L - L.θ + Real.pi / 2 := rfl
                  rw [hφL_eq]
                  linarith only [hxL_le, Real.pi_pos]
                have hlt1 : (j : ℝ) * Real.pi < (k_L : ℝ) * Real.pi := lt_trans hjb hφx_lt
                have : j < k_L := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp hlt1)
                omega
              let k : Fin n := ⟨(j - j₀).toNat, by omega⟩
              have hjk_eq : j₀ + (k : ℤ) = j := by dsimp only [k]; omega
              refine ⟨k, ?_⟩
              simp only [x_node, hjk_eq, hj_hi, ite_true]
              exact hzx
          · exfalso
            have h0 := (hpsi_eq_gR ⟨le_rfl, hhalf_pi_R.le⟩).mp hpsi0
            exact hgR_half_ne h0
          · have hgx0 := (hpsi_eq_gR ⟨hgt.le, hx.2⟩).mp hpsi0
            obtain ⟨j, hja, hjb, hzx⟩ := hzR_all x ⟨hgt.le, hx.2⟩ hgx0
            have hj_lo : k_L + 1 ≤ j := by
              have hlt1 : (k_L : ℝ) * Real.pi < (j : ℝ) * Real.pi := lt_trans hkL_lt_φR hja
              have : k_L < j := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp hlt1)
              omega
            have hj_hi : j ≤ j₀ + (n : ℤ) - 1 := by
              have hlt1 : (j : ℝ) * Real.pi < ((j₀ + (n : ℤ) : ℤ) : ℝ) * Real.pi :=
                lt_trans hjb hj_end_hi
              have : j < j₀ + (n : ℤ) :=
                Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp hlt1)
              omega
            let k : Fin n := ⟨(j - j₀).toNat, by omega⟩
            have hjk_eq : j₀ + (k : ℤ) = j := by dsimp only [k]; omega
            refine ⟨k, ?_⟩
            simp only [x_node, hjk_eq, show ¬ (j ≤ k_L - 1) by omega,
              show ¬ (j = k_L) by omega, ite_false]
            exact hzx
        · rintro ⟨k, rfl⟩; exact (hx_props k).2.1
      · intro k hk_lt
        rcases (hx_props k).2.2 with ⟨_, _, hφ_b⟩ | ⟨_, hgt, _⟩
        · have hj_nn : 0 ≤ j₀ + (k : ℤ) := by omega
          refine ⟨(j₀ + (k : ℤ)).toNat, ?_⟩
          have hcast : ((j₀ + (k : ℤ)).toNat : ℝ) = ((j₀ + (k : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hj_nn
          rw [hcast]
          have hpi_le : Real.pi / 4 ≤ Real.pi / 2 := by linarith only [Real.pi_pos]
          exact le_trans hφ_b hpi_le
        · linarith only [hk_lt, hgt]
      · intro hT₁_ne k hk_gt
        rcases (hx_props k).2.2 with ⟨_, hlt, _⟩ | ⟨_, _, hφ_b⟩
        · linarith only [hk_gt, hlt]
        · exact hright_shift_step (x_node k) (j₀ + (k : ℤ))
            ⟨(hx_props k).1.1.le, (hx_props k).1.2.le⟩ hk_gt hφ_b hT₁_ne
  · exact nodal_count_case4 L μ n hc_θ hc_split hc_Rmid hR_pos hφL_mono hφR_mono hφL'_pos
      hφR'_pos hgL_approx hgL'_approx hgR_approx hgR'_approx hsin_φL0 hsin_φR_pi hδL hδR
      hmidR_near hxL_pos hxL_lt hxR_gt hxR_lt hj₀_nonneg hj₀_low hj₀_hi hj_end_low hj_end_hi
      hkL_ge_j0 hkL_le_end hkl_48 hxL_le hsin_xL hgL_xL_neg hwinL_abs hgL_mono
      hright_shift_step hmidR

end

end Papers.arxiv_2503_01403
