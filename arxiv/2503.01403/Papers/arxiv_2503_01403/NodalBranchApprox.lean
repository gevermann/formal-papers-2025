module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2503_01403.NodalAsymptotics
public import Papers.arxiv_2503_01403.NodalBranchCounting
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform $C^1$ Trigonometric Branch Approximations for Nodal Counting

Provides the modular left- and right-interval uniform $C^0$/$C^1$ trigonometric approximations
and polar identities consumed by `nodal_count_branch_data` (Lemma 1 of Keskin,
`arXiv:2503.01403v1`, Section 3).

## Source correspondence

- Lemma 1 (uniform trigonometric approximations on $[0, \pi/2]$ and $[\pi/2, \pi]$):
  `main.tex`, lines 495–613.
-/

open Complex MeasureTheory Set Filter

namespace Papers.arxiv_2503_01403

public section

/-- Uniform $C^0$ and derivative-approximation bounds for $\mathrm{Re}\,\psi_1^-(x, \mu)$ on
$[0, \pi/2]$ relative to $\sin(\mu x - \rho(x) - \theta + \pi/2)$. -/
lemma left_branch_c1_approx (L : DiscontinuousDiracProblem) (n : ℕ)
    {μval MV c_half B_L1 : ℝ}
    (hMV_pos : 0 < MV) (hMV_b : ∀ x ∈ Icc (0 : ℝ) Real.pi, |L.V x| ≤ MV)
    (hμ_pos : 0 < μval) (hμ_half : (n : ℝ) / 2 ≤ μval) (hμ_le_32n : μval ≤ 3 * (n : ℝ) / 2)
    (h4MV : 4 * MV + 4 ≤ (n : ℝ))
    (hc_half : 0 < c_half) (hc1 : c_half ≤ 1)
    (hBL1_eq : B_L1 = 2 * |L.m| + L.m ^ 2 * Real.pi / 2 + 1)
    (hB_L1_le1 : (B_L1 + 1) / μval ≤ 1)
    (h64b : 64 * (B_L1 + 1) / c_half ≤ (n : ℝ))
    (h16d : 32 * (MV + |L.m| + 1 + 2) ≤ (n : ℝ))
    (hthm1L : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2),
      ‖psi₁Left L (μval : ℂ) x - psi₁LeftAsymp L (μval : ℂ) x‖ ≤
        1 * (Real.exp (|(μval : ℂ).im| * x) / ‖(μval : ℂ)‖) ∧
      ‖psi₂Left L (μval : ℂ) x - psi₂LeftAsymp L (μval : ℂ) x‖ ≤
        1 * (Real.exp (|(μval : ℂ).im| * x) / ‖(μval : ℂ)‖)) :
    let φL : ℝ → ℝ := fun x ↦ μval * x - rho L.V x - L.θ + Real.pi / 2
    let φ' : ℝ → ℝ := fun x ↦ μval - L.V x
    (∀ x ∈ Icc (0 : ℝ) (Real.pi / 2),
      |(psi₁Left L (μval : ℂ) x).re - 1 * Real.sin (φL x)| ≤ (B_L1 + 1) / μval) ∧
    (∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2),
      |(-(μval - L.V x) * (psi₂Left L (μval : ℂ) x).re -
          L.m * (psi₂Left L (μval : ℂ) x).re) - φ' x * 1 * Real.cos (φL x)| <
        φ' x * 1 / 2) := by
  intro φL φ'
  have hIccL : Icc (0 : ℝ) (Real.pi / 2) ⊆ Icc (0 : ℝ) Real.pi :=
    Icc_subset_Icc_right (by linarith [Real.pi_pos])
  have hμ_abs : |μval| = μval := abs_of_pos hμ_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hφ'_pos : ∀ x ∈ Icc (0 : ℝ) Real.pi, (n : ℝ) / 4 ≤ φ' x ∧ 0 < φ' x := by
    intro x hx
    have hVx := (abs_le.mp (hMV_b x hx)).2
    dsimp only [φ']
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hb1, _⟩ := hthm1L x hx
    rw [Complex.norm_real, Real.norm_eq_abs, hμ_abs] at hb1
    have hre1 : |(psi₁Left L (μval : ℂ) x).re - (psi₁LeftAsymp L (μval : ℂ) x).re| ≤
        1 / μval := by
      calc |(psi₁Left L (μval : ℂ) x).re - (psi₁LeftAsymp L (μval : ℂ) x).re|
          = |(psi₁Left L (μval : ℂ) x - psi₁LeftAsymp L (μval : ℂ) x).re| := rfl
        _ ≤ ‖psi₁Left L (μval : ℂ) x - psi₁LeftAsymp L (μval : ℂ) x‖ :=
            Complex.abs_re_le_norm _
        _ ≤ 1 * (Real.exp (|(μval : ℂ).im| * x) / μval) := hb1
        _ = 1 / μval := by rw [Complex.ofReal_im, abs_zero, zero_mul, Real.exp_zero, one_mul]
    have hre_L : (psi₁LeftAsymp L (μval : ℂ) x).re - Real.sin (φL x) =
        Real.sin (φL x) * (L.m * Real.sin L.θ ^ 2 / μval) -
        Real.cos (φL x) * ((L.m * Real.sin L.θ * Real.cos L.θ + L.m ^ 2 * x / 2) / μval) := by
      dsimp only [psi₁LeftAsymp, φL]
      have harg1 : (μval : ℂ) * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ) =
          (((μval * x - rho L.V x - L.θ + Real.pi / 2) - Real.pi / 2 : ℝ) : ℂ) := by
        push_cast; ring
      have harg2 : (μval : ℂ) * (x : ℂ) - (rho L.V x : ℂ) =
          (((μval * x - rho L.V x - L.θ + Real.pi / 2) + L.θ - Real.pi / 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg1, harg2, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin]
      have hc1' : ((L.m : ℂ) * (Real.sin L.θ : ℂ) / (μval : ℂ)) *
          ((Real.sin ((μval * x - rho L.V x - L.θ + Real.pi / 2) +
            L.θ - Real.pi / 2) : ℝ) : ℂ) =
          (((L.m * Real.sin L.θ / μval) *
            Real.sin ((μval * x - rho L.V x - L.θ + Real.pi / 2) +
              L.θ - Real.pi / 2) : ℝ) : ℂ) := by
        push_cast; ring
      have hc2' : ((L.m : ℂ) ^ 2 * (x : ℂ) / (2 * (μval : ℂ))) *
          ((Real.sin ((μval * x - rho L.V x - L.θ + Real.pi / 2) - Real.pi / 2) : ℝ) : ℂ) =
          (((L.m ^ 2 * x / (2 * μval)) *
            Real.sin ((μval * x - rho L.V x - L.θ + Real.pi / 2) - Real.pi / 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hc1', hc2', ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.ofReal_re]
      rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.cos_add]
      ring
    have hx_pi : x ≤ Real.pi := (hIccL hx).2
    have hterm_b : |(psi₁LeftAsymp L (μval : ℂ) x).re - Real.sin (φL x)| ≤ B_L1 / μval := by
      rw [hre_L]
      have h1 : |Real.sin (φL x) * (L.m * Real.sin L.θ ^ 2 / μval)| ≤ |L.m| / μval := by
        rw [abs_mul, abs_div, abs_mul, abs_pow, hμ_abs]
        calc |Real.sin (φL x)| * (|L.m| * |Real.sin L.θ| ^ 2 / μval)
            ≤ 1 * (|L.m| * 1 ^ 2 / μval) := by
              gcongr
              · exact Real.abs_sin_le_one _
              · exact Real.abs_sin_le_one _
          _ = |L.m| / μval := by ring
      have h2 : |Real.cos (φL x) *
          ((L.m * Real.sin L.θ * Real.cos L.θ + L.m ^ 2 * x / 2) / μval)| ≤
          (|L.m| + L.m ^ 2 * Real.pi / 2) / μval := by
        rw [abs_mul, abs_div, hμ_abs]
        have hm2 : |L.m * Real.sin L.θ * Real.cos L.θ + L.m ^ 2 * x / 2| ≤
            |L.m| + L.m ^ 2 * Real.pi / 2 := by
          calc _ ≤ |L.m * Real.sin L.θ * Real.cos L.θ| + |L.m ^ 2 * x / 2| := abs_add_le _ _
            _ = |L.m| * |Real.sin L.θ| * |Real.cos L.θ| + L.m ^ 2 * x / 2 := by
                rw [abs_mul, abs_mul, abs_div, abs_mul, abs_sq, abs_of_nonneg hx.1, abs_two]
            _ ≤ |L.m| * 1 * 1 + L.m ^ 2 * Real.pi / 2 := by
                gcongr
                · exact Real.abs_sin_le_one _
                · exact Real.abs_cos_le_one _
            _ = _ := by ring
        calc |Real.cos (φL x)| *
              (|L.m * Real.sin L.θ * Real.cos L.θ + L.m ^ 2 * x / 2| / μval)
            ≤ 1 * ((|L.m| + L.m ^ 2 * Real.pi / 2) / μval) :=
              mul_le_mul (Real.abs_cos_le_one _)
                (div_le_div_of_nonneg_right hm2 hμ_pos.le) (by positivity) zero_le_one
          _ = (|L.m| + L.m ^ 2 * Real.pi / 2) / μval := one_mul _
      calc _ ≤ |Real.sin (φL x) * (L.m * Real.sin L.θ ^ 2 / μval)| +
            |Real.cos (φL x) *
              ((L.m * Real.sin L.θ * Real.cos L.θ + L.m ^ 2 * x / 2) / μval)| :=
          abs_sub _ _
        _ ≤ (|L.m| + (|L.m| + L.m ^ 2 * Real.pi / 2)) / μval :=
            (add_le_add h1 h2).trans_eq (add_div _ _ _).symm
        _ ≤ B_L1 / μval := by
            refine div_le_div_of_nonneg_right ?_ hμ_pos.le
            linarith [hBL1_eq, abs_nonneg L.m]
    calc |(psi₁Left L (μval : ℂ) x).re - 1 * Real.sin (φL x)|
        ≤ |(psi₁Left L (μval : ℂ) x).re - (psi₁LeftAsymp L (μval : ℂ) x).re| +
          |(psi₁LeftAsymp L (μval : ℂ) x).re - 1 * Real.sin (φL x)| := abs_sub_le _ _ _
      _ ≤ 1 / μval + B_L1 / μval := by rw [one_mul]; exact add_le_add hre1 hterm_b
      _ = (B_L1 + 1) / μval := by ring
  · intro x hx
    have hx_c : x ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨hx.1.le, hx.2.le⟩
    obtain ⟨_, hb2⟩ := hthm1L x hx_c
    rw [Complex.norm_real, Real.norm_eq_abs, hμ_abs] at hb2
    have hψ₂_re : |(psi₂Left L (μval : ℂ) x).re - (psi₂LeftAsymp L (μval : ℂ) x).re| ≤
        1 / μval := by
      calc |(psi₂Left L (μval : ℂ) x).re - (psi₂LeftAsymp L (μval : ℂ) x).re|
          = |(psi₂Left L (μval : ℂ) x - psi₂LeftAsymp L (μval : ℂ) x).re| := rfl
        _ ≤ ‖psi₂Left L (μval : ℂ) x - psi₂LeftAsymp L (μval : ℂ) x‖ :=
            Complex.abs_re_le_norm _
        _ ≤ 1 * (Real.exp (|(μval : ℂ).im| * x) / μval) := hb2
        _ = 1 / μval := by rw [Complex.ofReal_im, abs_zero, zero_mul, Real.exp_zero, one_mul]
    have hψ₂_asy : |(psi₂LeftAsymp L (μval : ℂ) x).re + Real.cos (φL x)| ≤ B_L1 / μval := by
      have hid : (psi₂LeftAsymp L (μval : ℂ) x).re + Real.cos (φL x) =
          -(L.m * Real.cos L.θ / μval) * Real.sin (φL x + L.θ - Real.pi / 2) -
          (L.m ^ 2 * x / (2 * μval)) * Real.sin (φL x) := by
        dsimp only [psi₂LeftAsymp, φL]
        have harg1 : (μval : ℂ) * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ) =
            (((μval * x - rho L.V x - L.θ + Real.pi / 2) - Real.pi / 2 : ℝ) : ℂ) := by
          push_cast; ring
        have harg2 : (μval : ℂ) * (x : ℂ) - (rho L.V x : ℂ) =
            (((μval * x - rho L.V x - L.θ + Real.pi / 2) + L.θ - Real.pi / 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg1, harg2, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin]
        have htwo : (2 : ℂ) = ((2 : ℝ) : ℂ) := rfl
        rw [htwo]
        simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div,
          ← Complex.ofReal_sub, Complex.ofReal_re]
        rw [Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
        ring
      rw [hid]
      have h1 : |-(L.m * Real.cos L.θ / μval) * Real.sin (φL x + L.θ - Real.pi / 2)| ≤
          |L.m| / μval := by
        rw [abs_mul, abs_neg, abs_div, abs_mul, hμ_abs]
        calc |L.m| * |Real.cos L.θ| / μval * |Real.sin (φL x + L.θ - Real.pi / 2)|
            ≤ |L.m| * 1 / μval * 1 := by
              gcongr
              · exact Real.abs_cos_le_one _
              · exact Real.abs_sin_le_one _
          _ = |L.m| / μval := by ring
      have h2 : |(L.m ^ 2 * x / (2 * μval)) * Real.sin (φL x)| ≤
          (L.m ^ 2 * Real.pi / 2) / μval := by
        rw [abs_mul, abs_div, abs_mul, abs_mul, abs_sq, abs_of_nonneg hx_c.1, abs_two, hμ_abs]
        calc L.m ^ 2 * x / (2 * μval) * |Real.sin (φL x)|
            ≤ L.m ^ 2 * Real.pi / (2 * μval) * 1 := by
              gcongr
              · exact (hIccL hx_c).2
              · exact Real.abs_sin_le_one _
          _ = (L.m ^ 2 * Real.pi / 2) / μval := by ring
      calc _ ≤ |-(L.m * Real.cos L.θ / μval) * Real.sin (φL x + L.θ - Real.pi / 2)| +
            |(L.m ^ 2 * x / (2 * μval)) * Real.sin (φL x)| := abs_sub _ _
        _ ≤ (|L.m| + L.m ^ 2 * Real.pi / 2) / μval :=
            (add_le_add h1 h2).trans_eq (add_div _ _ _).symm
        _ ≤ B_L1 / μval := by
            refine div_le_div_of_nonneg_right ?_ hμ_pos.le
            linarith [hBL1_eq, abs_nonneg L.m]
    have hψ₂_b : |(psi₂Left L (μval : ℂ) x).re + Real.cos (φL x)| ≤ (B_L1 + 1) / μval := by
      have hsplit : (psi₂Left L (μval : ℂ) x).re + Real.cos (φL x) =
          ((psi₂Left L (μval : ℂ) x).re - (psi₂LeftAsymp L (μval : ℂ) x).re) +
            ((psi₂LeftAsymp L (μval : ℂ) x).re + Real.cos (φL x)) := by ring
      calc |(psi₂Left L (μval : ℂ) x).re + Real.cos (φL x)|
          ≤ |(psi₂Left L (μval : ℂ) x).re - (psi₂LeftAsymp L (μval : ℂ) x).re| +
              |(psi₂LeftAsymp L (μval : ℂ) x).re + Real.cos (φL x)| := by
            rw [hsplit]; exact abs_add_le _ _
        _ ≤ 1 / μval + B_L1 / μval := add_le_add hψ₂_re hψ₂_asy
        _ = (B_L1 + 1) / μval := by ring
    have hg_eq : (-(μval - L.V x) * (psi₂Left L (μval : ℂ) x).re -
          L.m * (psi₂Left L (μval : ℂ) x).re) - φ' x * 1 * Real.cos (φL x) =
        -φ' x * ((psi₂Left L (μval : ℂ) x).re + Real.cos (φL x)) -
          L.m * (psi₂Left L (μval : ℂ) x).re := by
      dsimp only [φ']; ring
    have hφ'p := (hφ'_pos x (hIccL hx_c)).2
    have hφ'_low := (hφ'_pos x (hIccL hx_c)).1
    have hφ'_le : φ' x ≤ 2 * (n : ℝ) := by
      have hV := (abs_le.mp (hMV_b x (hIccL hx_c))).1
      have hV_nn : -L.V x ≤ MV := by linarith only [hV]
      dsimp only [φ']
      linarith only [hμ_le_32n, hV_nn, h4MV]
    have ht1 : |φ' x * ((psi₂Left L (μval : ℂ) x).re + Real.cos (φL x))| ≤
        2 * (n : ℝ) * ((B_L1 + 1) / μval) := by
      rw [abs_mul, abs_of_pos hφ'p]
      exact mul_le_mul hφ'_le hψ₂_b (abs_nonneg _) (by positivity)
    have ht1' : 2 * (n : ℝ) * ((B_L1 + 1) / μval) ≤ 4 * (B_L1 + 1) := by
      have hmul : 2 * (n : ℝ) * ((B_L1 + 1) / μval) = 2 * (B_L1 + 1) * ((n : ℝ) / μval) := by ring
      rw [hmul]
      have hinv : (n : ℝ) / μval ≤ 2 := by rw [div_le_iff₀ hμ_pos]; linarith [hμ_half]
      have hBL1_pos : 0 ≤ B_L1 := by rw [hBL1_eq]; positivity
      exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)
    have hψ₂_re_b : |(psi₂Left L (μval : ℂ) x).re| ≤ 2 := by
      have hcos_b : |Real.cos (φL x)| ≤ 1 := Real.abs_cos_le_one _
      have hsplit : (psi₂Left L (μval : ℂ) x).re =
          ((psi₂Left L (μval : ℂ) x).re + Real.cos (φL x)) - Real.cos (φL x) := by ring
      calc |(psi₂Left L (μval : ℂ) x).re|
          = |((psi₂Left L (μval : ℂ) x).re + Real.cos (φL x)) - Real.cos (φL x)| := by
            conv_lhs => rw [hsplit]
        _ ≤ |(psi₂Left L (μval : ℂ) x).re + Real.cos (φL x)| + |Real.cos (φL x)| :=
            abs_sub ((psi₂Left L (μval : ℂ) x).re + Real.cos (φL x)) (Real.cos (φL x))
        _ ≤ (B_L1 + 1) / μval + 1 := add_le_add hψ₂_b hcos_b
        _ ≤ 2 := by linarith only [hB_L1_le1]
    have ht2 : |L.m * (psi₂Left L (μval : ℂ) x).re| ≤ 2 * |L.m| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hψ₂_re_b (abs_nonneg _)).trans_eq (by ring)
    have h64' : 64 * (B_L1 + 1) ≤ (n : ℝ) * c_half := (div_le_iff₀ hc_half).mp h64b
    have h64'' : 64 * (B_L1 + 1) ≤ (n : ℝ) :=
      h64'.trans (mul_le_of_le_one_right hn_pos.le hc1)
    have h4B : 4 * (B_L1 + 1) ≤ (n : ℝ) / 16 := by linarith only [h64'']
    have h2m : 2 * |L.m| ≤ (n : ℝ) / 16 - 1 / 4 := by linarith only [h16d, hMV_pos]
    rw [hg_eq]
    calc |-φ' x * ((psi₂Left L (μval : ℂ) x).re + Real.cos (φL x)) -
            L.m * (psi₂Left L (μval : ℂ) x).re|
        ≤ |-(φ' x * ((psi₂Left L (μval : ℂ) x).re + Real.cos (φL x)))| +
            |L.m * (psi₂Left L (μval : ℂ) x).re| := by
          have := abs_sub (-(φ' x * ((psi₂Left L (μval : ℂ) x).re + Real.cos (φL x))))
            (L.m * (psi₂Left L (μval : ℂ) x).re)
          simpa only [neg_mul] using this
      _ = |φ' x * ((psi₂Left L (μval : ℂ) x).re + Real.cos (φL x))| +
            |L.m * (psi₂Left L (μval : ℂ) x).re| := by rw [abs_neg]
      _ ≤ 4 * (B_L1 + 1) + 2 * |L.m| := add_le_add (ht1.trans ht1') ht2
      _ ≤ (n : ℝ) / 16 + ((n : ℝ) / 16 - 1 / 4) := add_le_add h4B h2m
      _ < φ' x * 1 / 2 := by linarith only [hφ'_low]

/-- Polar-form trig identities expressing the two leading terms of $\mathrm{Re}\,\psi_1^+$ and
$\mathrm{Re}\,\psi_2^+$ on $[\pi/2, \pi]$ via $R = \sqrt{(T_1^*)^2 + (C_1^*)^2}$ and
the perturbed phase $\varphi_R(x)$. -/
lemma right_polar_cos_sin_id (L : DiscontinuousDiracProblem) (n : ℕ) (μval x : ℝ) :
    let φL := μval * x - rho L.V x - L.θ + Real.pi / 2
    let δ_half := -(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)
    let φR := φL + δ_half
    let R := Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2)
    (sigmaPlus L.σ * Real.cos (μval * x - rho L.V x - L.θ) +
      sigmaMinus L.σ * Real.cos (μval * x - rho L.V x - μval * Real.pi +
        2 * rho L.V (Real.pi / 2) + L.θ) =
      R * Real.sin φR +
        sigmaMinus L.σ * (-1 : ℝ) ^ n *
          (Real.cos (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
            (μval - unperturbedEigenvalue L n) * Real.pi) -
           Real.cos (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2))))) ∧
    (sigmaPlus L.σ * Real.sin (μval * x - rho L.V x - L.θ) +
      sigmaMinus L.σ * Real.sin (μval * x - rho L.V x - μval * Real.pi +
        2 * rho L.V (Real.pi / 2) + L.θ) =
      -R * Real.cos φR +
        sigmaMinus L.σ * (-1 : ℝ) ^ n *
          (Real.sin (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
            (μval - unperturbedEigenvalue L n) * Real.pi) -
           Real.sin (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2))))) := by
  intro φL δ_half φR R
  obtain ⟨_, _, hR_sin, hR_cos⟩ := right_polar_identity L n
  set φ := μval * x - rho L.V x
  set A := L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)
  have hφ₂ : φ - μval * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ =
      (φ + A - (μval - unperturbedEigenvalue L n) * Real.pi) - (n : ℝ) * Real.pi := by
    dsimp only [A]; rw [unperturbedEigenvalue_def]
    norm_cast; field_simp [Real.pi_ne_zero]; ring
  have hφR_arg : φR = φ - L.θ + Real.pi / 2 + -(-1 : ℝ) ^ n * Real.arcsin (gammaParam L) := by
    dsimp only [φR, φL, δ_half, φ]
  constructor
  · have hcos_φ₂ : Real.cos (φ - μval * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ) =
        (-1 : ℝ) ^ n * Real.cos (φ + A - (μval - unperturbedEigenvalue L n) * Real.pi) := by
      rw [hφ₂, Real.cos_sub_nat_mul_pi]
    have hsin_eq' : R * Real.sin φR =
        sigmaPlus L.σ * Real.cos (φ - L.θ) + sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.cos (φ + A) := by
      calc R * Real.sin φR
          = Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2) *
              Real.sin (φ - L.θ + Real.pi / 2 + -(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) := by
            rw [hφR_arg]
        _ = Real.sin φ * nodalT1Star L n - Real.cos φ * nodalC1Star L n := hR_sin φ
        _ = sigmaPlus L.σ * Real.cos (φ - L.θ) +
              sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.cos (φ + A) := by
            rw [nodalT1Star_def, nodalC1Star_def, Real.cos_sub φ L.θ, Real.cos_add φ A]
            dsimp only [A]; ring
    rw [hsin_eq', hcos_φ₂]; ring
  · have hsin_φ₂ : Real.sin (φ - μval * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ) =
        (-1 : ℝ) ^ n * Real.sin (φ + A - (μval - unperturbedEigenvalue L n) * Real.pi) := by
      rw [hφ₂, Real.sin_sub_nat_mul_pi]
    have hcos_eq' : -R * Real.cos φR =
        sigmaPlus L.σ * Real.sin (φ - L.θ) + sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin (φ + A) := by
      calc -R * Real.cos φR
          = -Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2) *
              Real.cos (φ - L.θ + Real.pi / 2 + -(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)) := by
            rw [hφR_arg]
        _ = -Real.cos φ * nodalT1Star L n - Real.sin φ * nodalC1Star L n := hR_cos φ
        _ = sigmaPlus L.σ * Real.sin (φ - L.θ) +
              sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin (φ + A) := by
            rw [nodalT1Star_def, nodalC1Star_def, Real.sin_sub φ L.θ, Real.sin_add φ A]
            dsimp only [A]; ring
    rw [hcos_eq', hsin_φ₂]; ring

/-- Uniform $C^0$ approximation of $\mathrm{Re}\,\psi_1^+(x, \mu)$ on $[\pi/2, \pi]$ relative to
$R\sin\varphi_R(x)$. -/
lemma right_branch_c0_approx (L : DiscontinuousDiracProblem) (n : ℕ)
    {μval R_max B_R1 C_eig : ℝ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hμ_pos : 0 < μval) (hμ_le_2n : μval ≤ 2 * (n : ℝ))
    (hC_eig : 0 ≤ C_eig)
    (hμ_diff : |μval - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ))
    (hR_max_eq : R_max = sigmaPlus L.σ + |sigmaMinus L.σ|)
    (hBR1_eq : B_R1 = R_max * |L.m| + R_max * L.m ^ 2 * Real.pi / 2 +
      |sigmaMinus L.σ| * 2 * C_eig * Real.pi + 1)
    (hthm1R : ∀ x ∈ Icc (Real.pi / 2) Real.pi,
      ‖psi₁Right L (μval : ℂ) x - psi₁RightAsymp L (μval : ℂ) x‖ ≤
        1 * (Real.exp (|(μval : ℂ).im| * x) / ‖(μval : ℂ)‖)) :
    let φR : ℝ → ℝ := fun x ↦
      (μval * x - rho L.V x - L.θ + Real.pi / 2) + -(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)
    let R : ℝ := Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2)
    ∀ x ∈ Icc (Real.pi / 2) Real.pi,
      |(psi₁Right L (μval : ℂ) x).re - R * Real.sin (φR x)| ≤ (B_R1 + 1) / μval := by
  intro φR R x hx
  have hμ_abs : |μval| = μval := abs_of_pos hμ_pos
  have hb1 := hthm1R x hx
  rw [Complex.norm_real, Real.norm_eq_abs, hμ_abs] at hb1
  have hre1 : |(psi₁Right L (μval : ℂ) x).re - (psi₁RightAsymp L (μval : ℂ) x).re| ≤
      1 / μval := by
    calc |(psi₁Right L (μval : ℂ) x).re - (psi₁RightAsymp L (μval : ℂ) x).re|
        = |(psi₁Right L (μval : ℂ) x - psi₁RightAsymp L (μval : ℂ) x).re| := rfl
      _ ≤ ‖psi₁Right L (μval : ℂ) x - psi₁RightAsymp L (μval : ℂ) x‖ := Complex.abs_re_le_norm _
      _ ≤ 1 * (Real.exp (|(μval : ℂ).im| * x) / μval) := hb1
      _ = 1 / μval := by rw [Complex.ofReal_im, abs_zero, zero_mul, Real.exp_zero, one_mul]
  have hre_R : |(psi₁RightAsymp L (μval : ℂ) x).re - R * Real.sin (φR x)| ≤ B_R1 / μval := by
    have hid := (right_polar_cos_sin_id L n μval x).1
    have hre_r : (psi₁RightAsymp L (μval : ℂ) x).re =
        sigmaPlus L.σ * Real.cos (μval * x - rho L.V x - L.θ) +
        sigmaMinus L.σ * Real.cos (μval * x - rho L.V x - μval * Real.pi +
          2 * rho L.V (Real.pi / 2) + L.θ) +
        (sigmaPlus L.σ * L.m * Real.sin L.θ / μval) * Real.sin (μval * x - rho L.V x) -
        (sigmaMinus L.σ * L.m * Real.sin L.θ / μval) *
          Real.sin (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2)) +
        (sigmaPlus L.σ * L.m ^ 2 * x / (2 * μval)) *
          Real.sin (μval * x - rho L.V x - L.θ) -
        (sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) / (2 * μval)) *
          Real.sin (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ) := by
      dsimp only [psi₁RightAsymp]
      have h1 : (μval : ℂ) * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ) =
          ((μval * x - rho L.V x - L.θ : ℝ) : ℂ) := by push_cast; ring
      have h2 : (μval : ℂ) * (x : ℂ) - (rho L.V x : ℂ) - (μval : ℂ) * (Real.pi : ℂ) +
          2 * (rho L.V (Real.pi / 2) : ℂ) + (L.θ : ℂ) =
          ((μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ : ℝ) : ℂ) := by
        push_cast; ring
      have h3 : (μval : ℂ) * (x : ℂ) - (rho L.V x : ℂ) = ((μval * x - rho L.V x : ℝ) : ℂ) := by
        push_cast; ring
      have h4 : (μval : ℂ) * (x : ℂ) - (rho L.V x : ℂ) - (μval : ℂ) * (Real.pi : ℂ) +
          2 * (rho L.V (Real.pi / 2) : ℂ) =
          ((μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, h2, h4, h3, ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_sin, ← Complex.ofReal_sin, ← Complex.ofReal_sin]
      have htwo : (2 : ℂ) = ((2 : ℝ) : ℂ) := rfl
      rw [htwo]
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div,
        ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.ofReal_re]
    rw [hre_r]
    have hdiff_eq : (sigmaPlus L.σ * Real.cos (μval * x - rho L.V x - L.θ) +
          sigmaMinus L.σ * Real.cos (μval * x - rho L.V x - μval * Real.pi +
            2 * rho L.V (Real.pi / 2) + L.θ) +
          (sigmaPlus L.σ * L.m * Real.sin L.θ / μval) * Real.sin (μval * x - rho L.V x) -
          (sigmaMinus L.σ * L.m * Real.sin L.θ / μval) *
            Real.sin (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2)) +
          (sigmaPlus L.σ * L.m ^ 2 * x / (2 * μval)) *
            Real.sin (μval * x - rho L.V x - L.θ) -
          (sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) / (2 * μval)) *
            Real.sin (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ)) -
          R * Real.sin (φR x) =
        sigmaMinus L.σ * (-1 : ℝ) ^ n *
          (Real.cos (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
            (μval - unperturbedEigenvalue L n) * Real.pi) -
           Real.cos (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)))) +
        (sigmaPlus L.σ * L.m * Real.sin L.θ / μval) * Real.sin (μval * x - rho L.V x) -
        (sigmaMinus L.σ * L.m * Real.sin L.θ / μval) *
          Real.sin (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2)) +
        (sigmaPlus L.σ * L.m ^ 2 * x / (2 * μval)) *
          Real.sin (μval * x - rho L.V x - L.θ) -
        (sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) / (2 * μval)) *
          Real.sin (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ) := by
      change _ - √(nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2) * Real.sin (φR x) = _
      linarith [hid]
    rw [hdiff_eq]
    have hx0 : 0 ≤ x := by linarith [Real.pi_pos, hx.1]
    have hpix0 : 0 ≤ Real.pi - x := sub_nonneg.mpr hx.2
    have hc_lip : |sigmaMinus L.σ * (-1 : ℝ) ^ n *
        (Real.cos (μval * x - rho L.V x +
          (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
          (μval - unperturbedEigenvalue L n) * Real.pi) -
         Real.cos (μval * x - rho L.V x +
          (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2))))| ≤
        (|sigmaMinus L.σ| * 2 * C_eig * Real.pi) / μval := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      have h1 := Real.abs_cos_sub_cos_le
        (μval * x - rho L.V x +
          (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
          (μval - unperturbedEigenvalue L n) * Real.pi)
        (μval * x - rho L.V x +
          (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)))
      have h3 : |(μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
            (μval - unperturbedEigenvalue L n) * Real.pi) -
          (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)))| =
          |μval - unperturbedEigenvalue L n| * Real.pi := by
        have : -(μval - unperturbedEigenvalue L n) * Real.pi =
            ((μval * x - rho L.V x +
              (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
              (μval - unperturbedEigenvalue L n) * Real.pi) -
            (μval * x - rho L.V x +
              (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) +
                2 * rho L.V (Real.pi / 2)))) := by ring
        rw [← this, abs_mul, abs_neg, abs_of_pos Real.pi_pos]
      rw [h3] at h1
      have hdiv_n : 1 / (n : ℝ) ≤ 2 / μval := by
        rw [div_le_div_iff₀ hn_pos hμ_pos]
        linarith [hμ_le_2n]
      calc |sigmaMinus L.σ| * |Real.cos _ - Real.cos _|
          ≤ |sigmaMinus L.σ| * (|μval - unperturbedEigenvalue L n| * Real.pi) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ |sigmaMinus L.σ| * ((C_eig / (n : ℝ)) * Real.pi) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hμ_diff Real.pi_pos.le) (abs_nonneg _)
        _ = (|sigmaMinus L.σ| * C_eig * Real.pi) * (1 / (n : ℝ)) := by ring
        _ ≤ (|sigmaMinus L.σ| * C_eig * Real.pi) * (2 / μval) :=
            mul_le_mul_of_nonneg_left hdiv_n (by positivity)
        _ = (|sigmaMinus L.σ| * 2 * C_eig * Real.pi) / μval := by ring
    have ht1 : |(sigmaPlus L.σ * L.m * Real.sin L.θ / μval) * Real.sin (μval * x - rho L.V x)| ≤
        sigmaPlus L.σ * |L.m| / μval := by
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (sigmaPlus_pos L.hσ), hμ_abs]
      have hsp_nn : 0 ≤ sigmaPlus L.σ * |L.m| := mul_nonneg (sigmaPlus_pos L.hσ).le (abs_nonneg _)
      have hs1 : sigmaPlus L.σ * |L.m| * |Real.sin L.θ| ≤ sigmaPlus L.σ * |L.m| :=
        mul_le_of_le_one_right hsp_nn (Real.abs_sin_le_one _)
      have hs2 : sigmaPlus L.σ * |L.m| * |Real.sin L.θ| / μval ≤ sigmaPlus L.σ * |L.m| / μval :=
        div_le_div_of_nonneg_right hs1 hμ_pos.le
      exact (mul_le_of_le_one_right (div_nonneg (mul_nonneg hsp_nn (abs_nonneg _)) hμ_pos.le)
        (Real.abs_sin_le_one _)).trans hs2
    have ht2 : |(sigmaMinus L.σ * L.m * Real.sin L.θ / μval) *
        Real.sin (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2))| ≤
        |sigmaMinus L.σ| * |L.m| / μval := by
      rw [abs_mul, abs_div, abs_mul, abs_mul, hμ_abs]
      have hsm_nn : 0 ≤ |sigmaMinus L.σ| * |L.m| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hs1 : |sigmaMinus L.σ| * |L.m| * |Real.sin L.θ| ≤ |sigmaMinus L.σ| * |L.m| :=
        mul_le_of_le_one_right hsm_nn (Real.abs_sin_le_one _)
      have hs2 : |sigmaMinus L.σ| * |L.m| * |Real.sin L.θ| / μval ≤
          |sigmaMinus L.σ| * |L.m| / μval :=
        div_le_div_of_nonneg_right hs1 hμ_pos.le
      exact (mul_le_of_le_one_right (div_nonneg (mul_nonneg hsm_nn (abs_nonneg _)) hμ_pos.le)
        (Real.abs_sin_le_one _)).trans hs2
    have ht3 : |(sigmaPlus L.σ * L.m ^ 2 * x / (2 * μval)) *
        Real.sin (μval * x - rho L.V x - L.θ)| ≤
        (sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) / μval := by
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (sigmaPlus_pos L.hσ), abs_sq,
        abs_of_nonneg hx0, abs_of_pos (by positivity : 0 < 2 * μval)]
      have hnn : 0 ≤ sigmaPlus L.σ * L.m ^ 2 := mul_nonneg (sigmaPlus_pos L.hσ).le (sq_nonneg _)
      have h1 : sigmaPlus L.σ * L.m ^ 2 * x / (2 * μval) ≤
          (sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) / μval := by
        have hnum : sigmaPlus L.σ * L.m ^ 2 * x ≤ sigmaPlus L.σ * L.m ^ 2 * Real.pi :=
          mul_le_mul_of_nonneg_left hx.2 hnn
        exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans h1
    have ht4 : |(sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) / (2 * μval)) *
        Real.sin (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ)| ≤
        (|sigmaMinus L.σ| * L.m ^ 2 * Real.pi / 2) / μval := by
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_sq, abs_of_nonneg hpix0,
        abs_of_pos (by positivity : 0 < 2 * μval)]
      have hnn : 0 ≤ |sigmaMinus L.σ| * L.m ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
      have h1 : |sigmaMinus L.σ| * L.m ^ 2 * (Real.pi - x) / (2 * μval) ≤
          (|sigmaMinus L.σ| * L.m ^ 2 * Real.pi / 2) / μval := by
        have hnum : |sigmaMinus L.σ| * L.m ^ 2 * (Real.pi - x) ≤
            |sigmaMinus L.σ| * L.m ^ 2 * Real.pi :=
          mul_le_mul_of_nonneg_left (by linarith) hnn
        exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans h1
    have htri4 := abs_sub
      (sigmaMinus L.σ * (-1 : ℝ) ^ n *
          (Real.cos (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
            (μval - unperturbedEigenvalue L n) * Real.pi) -
           Real.cos (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)))) +
        (sigmaPlus L.σ * L.m * Real.sin L.θ / μval) * Real.sin (μval * x - rho L.V x) -
        (sigmaMinus L.σ * L.m * Real.sin L.θ / μval) *
          Real.sin (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2)) +
        (sigmaPlus L.σ * L.m ^ 2 * x / (2 * μval)) * Real.sin (μval * x - rho L.V x - L.θ))
      ((sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) / (2 * μval)) *
        Real.sin (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ))
    have htri3 := abs_add_le
      (sigmaMinus L.σ * (-1 : ℝ) ^ n *
          (Real.cos (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
            (μval - unperturbedEigenvalue L n) * Real.pi) -
           Real.cos (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)))) +
        (sigmaPlus L.σ * L.m * Real.sin L.θ / μval) * Real.sin (μval * x - rho L.V x) -
        (sigmaMinus L.σ * L.m * Real.sin L.θ / μval) *
          Real.sin (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2)))
      ((sigmaPlus L.σ * L.m ^ 2 * x / (2 * μval)) * Real.sin (μval * x - rho L.V x - L.θ))
    have htri2 := abs_sub
      (sigmaMinus L.σ * (-1 : ℝ) ^ n *
          (Real.cos (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
            (μval - unperturbedEigenvalue L n) * Real.pi) -
           Real.cos (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)))) +
        (sigmaPlus L.σ * L.m * Real.sin L.θ / μval) * Real.sin (μval * x - rho L.V x))
      ((sigmaMinus L.σ * L.m * Real.sin L.θ / μval) *
        Real.sin (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2)))
    have htri1 := abs_add_le
      (sigmaMinus L.σ * (-1 : ℝ) ^ n *
          (Real.cos (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
            (μval - unperturbedEigenvalue L n) * Real.pi) -
           Real.cos (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)))))
      ((sigmaPlus L.σ * L.m * Real.sin L.θ / μval) * Real.sin (μval * x - rho L.V x))
    calc _ ≤ ((|sigmaMinus L.σ| * 2 * C_eig * Real.pi) / μval + sigmaPlus L.σ * |L.m| / μval) +
          |sigmaMinus L.σ| * |L.m| / μval +
          (sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) / μval +
          (|sigmaMinus L.σ| * L.m ^ 2 * Real.pi / 2) / μval := by
          linarith only [htri4, htri3, htri2, htri1, hc_lip, ht1, ht2, ht3, ht4]
      _ ≤ B_R1 / μval := by
          have : |sigmaMinus L.σ| * 2 * C_eig * Real.pi + sigmaPlus L.σ * |L.m| +
              |sigmaMinus L.σ| * |L.m| + sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 +
              |sigmaMinus L.σ| * L.m ^ 2 * Real.pi / 2 ≤ B_R1 := by
            rw [hBR1_eq, hR_max_eq]
            linarith only
          have hadd_div : (((( |sigmaMinus L.σ| * 2 * C_eig * Real.pi / μval +
                sigmaPlus L.σ * |L.m| / μval) +
                |sigmaMinus L.σ| * |L.m| / μval) +
                (sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) / μval) +
                (|sigmaMinus L.σ| * L.m ^ 2 * Real.pi / 2) / μval) =
              (|sigmaMinus L.σ| * 2 * C_eig * Real.pi + sigmaPlus L.σ * |L.m| +
                |sigmaMinus L.σ| * |L.m| + sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 +
                |sigmaMinus L.σ| * L.m ^ 2 * Real.pi / 2) / μval := by ring
          rw [hadd_div]
          exact div_le_div_of_nonneg_right this hμ_pos.le
  calc |(psi₁Right L (μval : ℂ) x).re - R * Real.sin (φR x)|
      ≤ |(psi₁Right L (μval : ℂ) x).re - (psi₁RightAsymp L (μval : ℂ) x).re| +
        |(psi₁RightAsymp L (μval : ℂ) x).re - R * Real.sin (φR x)| := abs_sub_le _ _ _
    _ ≤ 1 / μval + B_R1 / μval := add_le_add hre1 hre_R
    _ = (B_R1 + 1) / μval := by ring

/-- Uniform derivative-approximation bound for $\mathrm{Re}\,\psi_1^+(x, \mu)$ on $(\pi/2, \pi)$
relative to $(\mu - V(x)) R \cos\varphi_R(x)$. -/
lemma right_branch_c1_approx (L : DiscontinuousDiracProblem) (n : ℕ)
    {μval MV R_min R_max B_R1 C_eig : ℝ}
    (hMV_pos : 0 < MV) (hMV_b : ∀ x ∈ Icc (0 : ℝ) Real.pi, |L.V x| ≤ MV)
    (hμ_pos : 0 < μval) (hμ_half : (n : ℝ) / 2 ≤ μval) (hμ_le_32n : μval ≤ 3 * (n : ℝ) / 2)
    (h4MV : 4 * MV + 4 ≤ (n : ℝ))
    (hC_eig : 0 ≤ C_eig)
    (hμ_diff : |μval - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ))
    (hR_min : 0 < R_min) (hR_min_eq : R_min = sigmaPlus L.σ - |sigmaMinus L.σ|)
    (hR_max : 0 < R_max) (hR_max_eq : R_max = sigmaPlus L.σ + |sigmaMinus L.σ|)
    (hBR1_eq : B_R1 = R_max * |L.m| + R_max * L.m ^ 2 * Real.pi / 2 +
      |sigmaMinus L.σ| * 2 * C_eig * Real.pi + 1)
    (hB_R1_leR : (B_R1 + 1) / μval ≤ Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2))
    (h128R : 128 * (B_R1 + 1) / R_min ≤ (n : ℝ))
    (h16d : 32 * (R_max * MV + |L.m| * R_max + 1 + 2) / R_min ≤ (n : ℝ))
    (hthm1R : ∀ x ∈ Icc (Real.pi / 2) Real.pi,
      ‖psi₂Right L (μval : ℂ) x - psi₂RightAsymp L (μval : ℂ) x‖ ≤
        1 * (Real.exp (|(μval : ℂ).im| * x) / ‖(μval : ℂ)‖)) :
    let φR : ℝ → ℝ := fun x ↦
      (μval * x - rho L.V x - L.θ + Real.pi / 2) + -(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)
    let φ' : ℝ → ℝ := fun x ↦ μval - L.V x
    let R : ℝ := Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2)
    ∀ x ∈ Ioo (Real.pi / 2) Real.pi,
      |(-(μval - L.V x) * (psi₂Right L (μval : ℂ) x).re -
          L.m * (psi₂Right L (μval : ℂ) x).re) - φ' x * R * Real.cos (φR x)| <
        φ' x * R / 2 := by
  intro φR φ' R x hx
  have hIccR : Icc (Real.pi / 2) Real.pi ⊆ Icc (0 : ℝ) Real.pi :=
    Icc_subset_Icc_left (by linarith [Real.pi_pos])
  have hμ_abs : |μval| = μval := abs_of_pos hμ_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hμ_le_2n : μval ≤ 2 * (n : ℝ) := by linarith
  obtain ⟨hR_low, hR_pos, _, _⟩ := right_polar_identity L n
  have hx_c : x ∈ Icc (Real.pi / 2) Real.pi := ⟨hx.1.le, hx.2.le⟩
  have hb2 := hthm1R x hx_c
  rw [Complex.norm_real, Real.norm_eq_abs, hμ_abs] at hb2
  have hψ₂_re : |(psi₂Right L (μval : ℂ) x).re - (psi₂RightAsymp L (μval : ℂ) x).re| ≤
      1 / μval := by
    calc |(psi₂Right L (μval : ℂ) x).re - (psi₂RightAsymp L (μval : ℂ) x).re|
        = |(psi₂Right L (μval : ℂ) x - psi₂RightAsymp L (μval : ℂ) x).re| := rfl
      _ ≤ ‖psi₂Right L (μval : ℂ) x - psi₂RightAsymp L (μval : ℂ) x‖ := Complex.abs_re_le_norm _
      _ ≤ 1 * (Real.exp (|(μval : ℂ).im| * x) / μval) := hb2
      _ = 1 / μval := by rw [Complex.ofReal_im, abs_zero, zero_mul, Real.exp_zero, one_mul]
  have hψ₂_asy : |(psi₂RightAsymp L (μval : ℂ) x).re + R * Real.cos (φR x)| ≤ B_R1 / μval := by
    have hid := (right_polar_cos_sin_id L n μval x).2
    have hre_r : (psi₂RightAsymp L (μval : ℂ) x).re =
        sigmaPlus L.σ * Real.sin (μval * x - rho L.V x - L.θ) +
        sigmaMinus L.σ * Real.sin (μval * x - rho L.V x - μval * Real.pi +
          2 * rho L.V (Real.pi / 2) + L.θ) -
        (sigmaPlus L.σ * L.m * Real.cos L.θ / μval) * Real.sin (μval * x - rho L.V x) -
        (sigmaMinus L.σ * L.m * Real.cos L.θ / μval) *
          Real.sin (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2)) -
        (sigmaPlus L.σ * L.m ^ 2 * x / (2 * μval)) *
          Real.cos (μval * x - rho L.V x - L.θ) +
        (sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) / (2 * μval)) *
          Real.cos (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ) := by
      dsimp only [psi₂RightAsymp]
      have h1 : (μval : ℂ) * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ) =
          ((μval * x - rho L.V x - L.θ : ℝ) : ℂ) := by push_cast; ring
      have h2 : (μval : ℂ) * (x : ℂ) - (rho L.V x : ℂ) - (μval : ℂ) * (Real.pi : ℂ) +
          2 * (rho L.V (Real.pi / 2) : ℂ) + (L.θ : ℂ) =
          ((μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ : ℝ) : ℂ) := by
        push_cast; ring
      have h3 : (μval : ℂ) * (x : ℂ) - (rho L.V x : ℂ) = ((μval * x - rho L.V x : ℝ) : ℂ) := by
        push_cast; ring
      have h4 : (μval : ℂ) * (x : ℂ) - (rho L.V x : ℂ) - (μval : ℂ) * (Real.pi : ℂ) +
          2 * (rho L.V (Real.pi / 2) : ℂ) =
          ((μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, h2, h4, h3, ← Complex.ofReal_sin, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
        ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cos]
      have htwo : (2 : ℂ) = ((2 : ℝ) : ℂ) := rfl
      rw [htwo]
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div,
        ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.ofReal_re]
    rw [hre_r]
    have hdiff_eq : (sigmaPlus L.σ * Real.sin (μval * x - rho L.V x - L.θ) +
          sigmaMinus L.σ * Real.sin (μval * x - rho L.V x - μval * Real.pi +
            2 * rho L.V (Real.pi / 2) + L.θ) -
          (sigmaPlus L.σ * L.m * Real.cos L.θ / μval) * Real.sin (μval * x - rho L.V x) -
          (sigmaMinus L.σ * L.m * Real.cos L.θ / μval) *
            Real.sin (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2)) -
          (sigmaPlus L.σ * L.m ^ 2 * x / (2 * μval)) *
            Real.cos (μval * x - rho L.V x - L.θ) +
          (sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) / (2 * μval)) *
            Real.cos (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ)) +
          R * Real.cos (φR x) =
        sigmaMinus L.σ * (-1 : ℝ) ^ n *
          (Real.sin (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
            (μval - unperturbedEigenvalue L n) * Real.pi) -
           Real.sin (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)))) -
        (sigmaPlus L.σ * L.m * Real.cos L.θ / μval) * Real.sin (μval * x - rho L.V x) -
        (sigmaMinus L.σ * L.m * Real.cos L.θ / μval) *
          Real.sin (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2)) -
        (sigmaPlus L.σ * L.m ^ 2 * x / (2 * μval)) *
          Real.cos (μval * x - rho L.V x - L.θ) +
        (sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) / (2 * μval)) *
          Real.cos (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ) := by
      change _ + √(nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2) * Real.cos (φR x) = _
      linarith [hid]
    rw [hdiff_eq]
    have hx0 : 0 ≤ x := by linarith [Real.pi_pos, hx_c.1]
    have hpix0 : 0 ≤ Real.pi - x := sub_nonneg.mpr hx_c.2
    have hs_lip : |sigmaMinus L.σ * (-1 : ℝ) ^ n *
        (Real.sin (μval * x - rho L.V x +
          (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
          (μval - unperturbedEigenvalue L n) * Real.pi) -
         Real.sin (μval * x - rho L.V x +
          (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2))))| ≤
        (|sigmaMinus L.σ| * 2 * C_eig * Real.pi) / μval := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      have h1 := Real.abs_sin_sub_sin_le
        (μval * x - rho L.V x +
          (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
          (μval - unperturbedEigenvalue L n) * Real.pi)
        (μval * x - rho L.V x +
          (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)))
      have h3 : |(μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
            (μval - unperturbedEigenvalue L n) * Real.pi) -
          (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)))| =
          |μval - unperturbedEigenvalue L n| * Real.pi := by
        have : -(μval - unperturbedEigenvalue L n) * Real.pi =
            ((μval * x - rho L.V x +
              (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
              (μval - unperturbedEigenvalue L n) * Real.pi) -
            (μval * x - rho L.V x +
              (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) +
                2 * rho L.V (Real.pi / 2)))) := by ring
        rw [← this, abs_mul, abs_neg, abs_of_pos Real.pi_pos]
      rw [h3] at h1
      have hdiv_n : 1 / (n : ℝ) ≤ 2 / μval := by
        rw [div_le_div_iff₀ hn_pos hμ_pos]
        linarith [hμ_le_2n]
      calc |sigmaMinus L.σ| * |Real.sin _ - Real.sin _|
          ≤ |sigmaMinus L.σ| * (|μval - unperturbedEigenvalue L n| * Real.pi) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ |sigmaMinus L.σ| * ((C_eig / (n : ℝ)) * Real.pi) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hμ_diff Real.pi_pos.le) (abs_nonneg _)
        _ = (|sigmaMinus L.σ| * C_eig * Real.pi) * (1 / (n : ℝ)) := by ring
        _ ≤ (|sigmaMinus L.σ| * C_eig * Real.pi) * (2 / μval) :=
            mul_le_mul_of_nonneg_left hdiv_n (by positivity)
        _ = (|sigmaMinus L.σ| * 2 * C_eig * Real.pi) / μval := by ring
    have ht1 : |(sigmaPlus L.σ * L.m * Real.cos L.θ / μval) * Real.sin (μval * x - rho L.V x)| ≤
        sigmaPlus L.σ * |L.m| / μval := by
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (sigmaPlus_pos L.hσ), hμ_abs]
      have hsp_nn : 0 ≤ sigmaPlus L.σ * |L.m| := mul_nonneg (sigmaPlus_pos L.hσ).le (abs_nonneg _)
      have hs1 : sigmaPlus L.σ * |L.m| * |Real.cos L.θ| ≤ sigmaPlus L.σ * |L.m| :=
        mul_le_of_le_one_right hsp_nn (Real.abs_cos_le_one _)
      have hs2 : sigmaPlus L.σ * |L.m| * |Real.cos L.θ| / μval ≤ sigmaPlus L.σ * |L.m| / μval :=
        div_le_div_of_nonneg_right hs1 hμ_pos.le
      exact (mul_le_of_le_one_right (div_nonneg (mul_nonneg hsp_nn (abs_nonneg _)) hμ_pos.le)
        (Real.abs_sin_le_one _)).trans hs2
    have ht2 : |(sigmaMinus L.σ * L.m * Real.cos L.θ / μval) *
        Real.sin (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2))| ≤
        |sigmaMinus L.σ| * |L.m| / μval := by
      rw [abs_mul, abs_div, abs_mul, abs_mul, hμ_abs]
      have hsm_nn : 0 ≤ |sigmaMinus L.σ| * |L.m| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hs1 : |sigmaMinus L.σ| * |L.m| * |Real.cos L.θ| ≤ |sigmaMinus L.σ| * |L.m| :=
        mul_le_of_le_one_right hsm_nn (Real.abs_cos_le_one _)
      have hs2 : |sigmaMinus L.σ| * |L.m| * |Real.cos L.θ| / μval ≤
          |sigmaMinus L.σ| * |L.m| / μval :=
        div_le_div_of_nonneg_right hs1 hμ_pos.le
      exact (mul_le_of_le_one_right (div_nonneg (mul_nonneg hsm_nn (abs_nonneg _)) hμ_pos.le)
        (Real.abs_sin_le_one _)).trans hs2
    have ht3 : |(sigmaPlus L.σ * L.m ^ 2 * x / (2 * μval)) *
        Real.cos (μval * x - rho L.V x - L.θ)| ≤
        (sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) / μval := by
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (sigmaPlus_pos L.hσ), abs_sq,
        abs_of_nonneg hx0, abs_of_pos (by positivity : 0 < 2 * μval)]
      have hnn : 0 ≤ sigmaPlus L.σ * L.m ^ 2 := mul_nonneg (sigmaPlus_pos L.hσ).le (sq_nonneg _)
      have h1 : sigmaPlus L.σ * L.m ^ 2 * x / (2 * μval) ≤
          (sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) / μval := by
        have hnum : sigmaPlus L.σ * L.m ^ 2 * x ≤ sigmaPlus L.σ * L.m ^ 2 * Real.pi :=
          mul_le_mul_of_nonneg_left hx_c.2 hnn
        exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans h1
    have ht4 : |(sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) / (2 * μval)) *
        Real.cos (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ)| ≤
        (|sigmaMinus L.σ| * L.m ^ 2 * Real.pi / 2) / μval := by
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_sq, abs_of_nonneg hpix0,
        abs_of_pos (by positivity : 0 < 2 * μval)]
      have hnn : 0 ≤ |sigmaMinus L.σ| * L.m ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
      have h1 : |sigmaMinus L.σ| * L.m ^ 2 * (Real.pi - x) / (2 * μval) ≤
          (|sigmaMinus L.σ| * L.m ^ 2 * Real.pi / 2) / μval := by
        have hnum : |sigmaMinus L.σ| * L.m ^ 2 * (Real.pi - x) ≤
            |sigmaMinus L.σ| * L.m ^ 2 * Real.pi :=
          mul_le_mul_of_nonneg_left (by linarith) hnn
        exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans h1
    have htri4 := abs_add_le
      (sigmaMinus L.σ * (-1 : ℝ) ^ n *
          (Real.sin (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
            (μval - unperturbedEigenvalue L n) * Real.pi) -
           Real.sin (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)))) -
        (sigmaPlus L.σ * L.m * Real.cos L.θ / μval) * Real.sin (μval * x - rho L.V x) -
        (sigmaMinus L.σ * L.m * Real.cos L.θ / μval) *
          Real.sin (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2)) -
        (sigmaPlus L.σ * L.m ^ 2 * x / (2 * μval)) * Real.cos (μval * x - rho L.V x - L.θ))
      ((sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) / (2 * μval)) *
        Real.cos (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2) + L.θ))
    have htri3 := abs_sub
      (sigmaMinus L.σ * (-1 : ℝ) ^ n *
          (Real.sin (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
            (μval - unperturbedEigenvalue L n) * Real.pi) -
           Real.sin (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)))) -
        (sigmaPlus L.σ * L.m * Real.cos L.θ / μval) * Real.sin (μval * x - rho L.V x) -
        (sigmaMinus L.σ * L.m * Real.cos L.θ / μval) *
          Real.sin (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2)))
      ((sigmaPlus L.σ * L.m ^ 2 * x / (2 * μval)) * Real.cos (μval * x - rho L.V x - L.θ))
    have htri2 := abs_sub
      (sigmaMinus L.σ * (-1 : ℝ) ^ n *
          (Real.sin (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
            (μval - unperturbedEigenvalue L n) * Real.pi) -
           Real.sin (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)))) -
        (sigmaPlus L.σ * L.m * Real.cos L.θ / μval) * Real.sin (μval * x - rho L.V x))
      ((sigmaMinus L.σ * L.m * Real.cos L.θ / μval) *
        Real.sin (μval * x - rho L.V x - μval * Real.pi + 2 * rho L.V (Real.pi / 2)))
    have htri1 := abs_sub
      (sigmaMinus L.σ * (-1 : ℝ) ^ n *
          (Real.sin (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) -
            (μval - unperturbedEigenvalue L n) * Real.pi) -
           Real.sin (μval * x - rho L.V x +
            (L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)))))
      ((sigmaPlus L.σ * L.m * Real.cos L.θ / μval) * Real.sin (μval * x - rho L.V x))
    calc _ ≤ ((|sigmaMinus L.σ| * 2 * C_eig * Real.pi) / μval + sigmaPlus L.σ * |L.m| / μval) +
          |sigmaMinus L.σ| * |L.m| / μval +
          (sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) / μval +
          (|sigmaMinus L.σ| * L.m ^ 2 * Real.pi / 2) / μval := by
          linarith only [htri4, htri3, htri2, htri1, hs_lip, ht1, ht2, ht3, ht4]
      _ ≤ B_R1 / μval := by
          have : |sigmaMinus L.σ| * 2 * C_eig * Real.pi + sigmaPlus L.σ * |L.m| +
              |sigmaMinus L.σ| * |L.m| + sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 +
              |sigmaMinus L.σ| * L.m ^ 2 * Real.pi / 2 ≤ B_R1 := by
            rw [hBR1_eq, hR_max_eq]
            linarith only
          have hadd_div : (((( |sigmaMinus L.σ| * 2 * C_eig * Real.pi / μval +
                sigmaPlus L.σ * |L.m| / μval) +
                |sigmaMinus L.σ| * |L.m| / μval) +
                (sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) / μval) +
                (|sigmaMinus L.σ| * L.m ^ 2 * Real.pi / 2) / μval) =
              (|sigmaMinus L.σ| * 2 * C_eig * Real.pi + sigmaPlus L.σ * |L.m| +
                |sigmaMinus L.σ| * |L.m| + sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2 +
                |sigmaMinus L.σ| * L.m ^ 2 * Real.pi / 2) / μval := by ring
          rw [hadd_div]
          exact div_le_div_of_nonneg_right this hμ_pos.le
  have hψ₂_b : |(psi₂Right L (μval : ℂ) x).re + R * Real.cos (φR x)| ≤ (B_R1 + 1) / μval := by
    have hsplit : (psi₂Right L (μval : ℂ) x).re + R * Real.cos (φR x) =
        ((psi₂Right L (μval : ℂ) x).re - (psi₂RightAsymp L (μval : ℂ) x).re) +
          ((psi₂RightAsymp L (μval : ℂ) x).re + R * Real.cos (φR x)) := by ring
    calc |(psi₂Right L (μval : ℂ) x).re + R * Real.cos (φR x)|
        ≤ |(psi₂Right L (μval : ℂ) x).re - (psi₂RightAsymp L (μval : ℂ) x).re| +
            |(psi₂RightAsymp L (μval : ℂ) x).re + R * Real.cos (φR x)| := by
          rw [hsplit]; exact abs_add_le _ _
      _ ≤ 1 / μval + B_R1 / μval := add_le_add hψ₂_re hψ₂_asy
      _ = (B_R1 + 1) / μval := by ring
  have hg_eq : (-(μval - L.V x) * (psi₂Right L (μval : ℂ) x).re -
        L.m * (psi₂Right L (μval : ℂ) x).re) - φ' x * R * Real.cos (φR x) =
      -φ' x * ((psi₂Right L (μval : ℂ) x).re + R * Real.cos (φR x)) -
        L.m * (psi₂Right L (μval : ℂ) x).re := by
    dsimp only [φ']; ring
  have hVx_b := abs_le.mp (hMV_b x (hIccR hx_c))
  have hφ'_low : (n : ℝ) / 4 ≤ φ' x := by dsimp only [φ']; linarith only [hμ_half, hVx_b.2, h4MV]
  have hφ'p : 0 < φ' x := by dsimp only [φ']; linarith only [hφ'_low, hn_pos]
  have hφ'_le : φ' x ≤ 2 * (n : ℝ) := by
    have hV_nn : -L.V x ≤ MV := by linarith only [hVx_b.1]
    dsimp only [φ']; linarith only [hμ_le_32n, hV_nn, h4MV]
  have ht1 : |φ' x * ((psi₂Right L (μval : ℂ) x).re + R * Real.cos (φR x))| ≤
      2 * (n : ℝ) * ((B_R1 + 1) / μval) := by
    rw [abs_mul, abs_of_pos hφ'p]
    exact mul_le_mul hφ'_le hψ₂_b (abs_nonneg _) (by positivity)
  have ht1' : 2 * (n : ℝ) * ((B_R1 + 1) / μval) ≤ 4 * (B_R1 + 1) := by
    have hmul : 2 * (n : ℝ) * ((B_R1 + 1) / μval) = 2 * (B_R1 + 1) * ((n : ℝ) / μval) := by ring
    rw [hmul]
    have hinv : (n : ℝ) / μval ≤ 2 := by rw [div_le_iff₀ hμ_pos]; linarith [hμ_half]
    have hBR1_nn : 0 ≤ B_R1 := by rw [hBR1_eq]; positivity
    exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)
  have hψ₂_re_b : |(psi₂Right L (μval : ℂ) x).re| ≤ 2 * R := by
    have hcos_b : |R * Real.cos (φR x)| ≤ R := by
      rw [abs_mul, abs_of_pos hR_pos]
      exact mul_le_of_le_one_right hR_pos.le (Real.abs_cos_le_one _)
    have hsplit : (psi₂Right L (μval : ℂ) x).re =
        ((psi₂Right L (μval : ℂ) x).re + R * Real.cos (φR x)) - R * Real.cos (φR x) := by ring
    calc |(psi₂Right L (μval : ℂ) x).re|
        = |((psi₂Right L (μval : ℂ) x).re + R * Real.cos (φR x)) - R * Real.cos (φR x)| := by
          conv_lhs => rw [hsplit]
      _ ≤ |(psi₂Right L (μval : ℂ) x).re + R * Real.cos (φR x)| +
            |R * Real.cos (φR x)| :=
          abs_sub ((psi₂Right L (μval : ℂ) x).re + R * Real.cos (φR x)) (R * Real.cos (φR x))
      _ ≤ (B_R1 + 1) / μval + R := add_le_add hψ₂_b hcos_b
      _ ≤ 2 * R := by linarith only [hB_R1_leR]
  have ht2 : |L.m * (psi₂Right L (μval : ℂ) x).re| ≤ 2 * |L.m| * R := by
    rw [abs_mul]
    calc |L.m| * |(psi₂Right L (μval : ℂ) x).re| ≤ |L.m| * (2 * R) :=
          mul_le_mul_of_nonneg_left hψ₂_re_b (abs_nonneg _)
      _ = 2 * |L.m| * R := by ring
  have h128' : 128 * (B_R1 + 1) ≤ (n : ℝ) * R_min := (div_le_iff₀ hR_min).mp h128R
  have h64'' : 4 * (B_R1 + 1) ≤ (n : ℝ) * R / 16 := by
    have hR_min_le_R : R_min ≤ R := by rw [hR_min_eq]; exact hR_low
    have h128R' : 128 * (B_R1 + 1) ≤ (n : ℝ) * R :=
      h128'.trans (mul_le_mul_of_nonneg_left hR_min_le_R hn_pos.le)
    have hnR_nn : 0 ≤ (n : ℝ) * R := mul_nonneg hn_pos.le hR_pos.le
    linarith only [h128R', hnR_nn]
  have h2m : 2 * |L.m| * R ≤ (n : ℝ) * R / 16 - R / 4 := by
    have h1_min : R_min ≤ 1 := by
      rw [hR_min_eq]
      dsimp only [sigmaPlus, sigmaMinus]
      rcases le_total 0 ((L.σ - L.σ⁻¹) / 2) with hnn | hnp
      · rw [abs_of_nonneg hnn]
        have hσ1 : 1 ≤ L.σ := by
          have hle_inv : L.σ⁻¹ ≤ L.σ := by linarith only [hnn]
          have hsq : 1 ≤ L.σ * L.σ := by
            simpa only [inv_mul_cancel₀ L.hσ.ne'] using mul_le_mul_of_nonneg_right hle_inv L.hσ.le
          nlinarith only [hsq, L.hσ]
        have hinv1 : L.σ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hσ1
        linarith only [hinv1]
      · rw [abs_of_nonpos hnp]
        have hσ1 : L.σ ≤ 1 := by
          have hle_inv : L.σ ≤ L.σ⁻¹ := by linarith only [hnp]
          have hsq : L.σ * L.σ ≤ 1 := by
            simpa only [inv_mul_cancel₀ L.hσ.ne'] using mul_le_mul_of_nonneg_right hle_inv L.hσ.le
          nlinarith only [hsq, L.hσ]
        linarith only [hσ1]
    have h32_div : 32 * (R_max * MV + |L.m| * R_max + 1 + 2) ≤
        32 * (R_max * MV + |L.m| * R_max + 1 + 2) / R_min :=
      le_div_self (by positivity) hR_min h1_min
    have h32_n : 32 * (R_max * MV + |L.m| * R_max + 1 + 2) ≤ (n : ℝ) := h32_div.trans h16d
    have h1_max : 1 ≤ R_max := by
      rw [hR_max_eq]
      linarith only [one_le_sigmaPlus L.hσ, abs_nonneg (sigmaMinus L.σ)]
    have hm_le : |L.m| + 1 ≤ R_max * MV + |L.m| * R_max + 1 := by
      have h1 : |L.m| ≤ |L.m| * R_max := le_mul_of_one_le_right (abs_nonneg _) h1_max
      linarith only [h1, mul_nonneg hR_max.le hMV_pos.le]
    have hdiv_le : 2 * |L.m| ≤ (n : ℝ) / 16 - 1 / 4 := by linarith only [h32_n, hm_le]
    exact (mul_le_mul_of_nonneg_right hdiv_le hR_pos.le).trans_eq (by ring)
  rw [hg_eq]
  calc |-φ' x * ((psi₂Right L (μval : ℂ) x).re + R * Real.cos (φR x)) -
          L.m * (psi₂Right L (μval : ℂ) x).re|
      ≤ |-(φ' x * ((psi₂Right L (μval : ℂ) x).re + R * Real.cos (φR x)))| +
          |L.m * (psi₂Right L (μval : ℂ) x).re| := by
        have := abs_sub (-(φ' x * ((psi₂Right L (μval : ℂ) x).re + R * Real.cos (φR x))))
          (L.m * (psi₂Right L (μval : ℂ) x).re)
        simpa only [neg_mul] using this
    _ = |φ' x * ((psi₂Right L (μval : ℂ) x).re + R * Real.cos (φR x))| +
          |L.m * (psi₂Right L (μval : ℂ) x).re| := by rw [abs_neg]
    _ ≤ 4 * (B_R1 + 1) + 2 * |L.m| * R := add_le_add (ht1.trans ht1') ht2
    _ ≤ (n : ℝ) * R / 16 + ((n : ℝ) * R / 16 - R / 4) := add_le_add h64'' h2m
    _ < φ' x * R / 2 := by
        have hmul : ((n : ℝ) / 4) * R ≤ φ' x * R := mul_le_mul_of_nonneg_right hφ'_low hR_pos.le
        linarith only [hmul, hR_pos]

end

end Papers.arxiv_2503_01403
