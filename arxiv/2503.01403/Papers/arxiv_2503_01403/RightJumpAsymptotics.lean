module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baki Keskin, "Inverse nodal problems for
   Dirac differential operators with jump condition", arXiv:2503.01403 (v1),
   https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2503_01403.RightJumpAlgebra

/-!
# Right-Branch Jump Expansion

Proves the $O(1/\mu^2)$ algebraic jump-matching bound on $[\pi / 2, \pi]$ needed for the right
branch of Theorem 1.

## Main declarations

- `Papers.«arxiv-2503.01403».backTransform_right_asymp_bound`: $O(e^{|\mathrm{Im}\mu| x}/|\mu|^2)$
  error between the propagated asymptotic approximation and `psi₁RightAsymp`/`psi₂RightAsymp`.

## Source correspondence

- Equations (11)–(12) jump matching in Theorem 1:
  `main.tex`, lines 229–257.

## Formalization notes

- Equation (12) (`main.tex`, line 248) prints $+\frac{\sigma^- m \sin\theta}{\mu}$ for the fourth
  term of $\psi_2(x, \mu)$ when $x > \pi / 2$, whereas the Volterra expansion of (8) gives
  $-\frac{\sigma^- m \cos\theta}{\mu}$. `psi₂RightAsymp` and `backTransform_right_asymp_bound`
  use the true coefficient (see `README.md#formalization-notes`).
-/

@[expose] public section

open Complex Set
open scoped Topology

namespace Papers.arxiv_2503_01403

/-- $O(e^{|\mathrm{Im}\mu| x}/|\mu|^2)$ bound comparing the propagated asymptotic approximation on
$[\pi / 2, \pi]$ with `psi₁RightAsymp` and `psi₂RightAsymp`. -/
lemma backTransform_right_asymp_bound (L : DiscontinuousDiracProblem) (μ : ℂ) (hμ : μ ≠ 0)
    {x : ℝ} (hx : x ∈ Icc (Real.pi / 2) Real.pi) :
    let w₁₀ : ℂ := Complex.exp (I * (L.θ : ℂ))
    let w₂₀ : ℂ := Complex.exp (-I * (L.θ : ℂ))
    let wh := gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ (Real.pi / 2)
    let rhalf : ℂ := (rho L.V (Real.pi / 2) : ℂ)
    let u₁p : ℂ := (sigmaPlus L.σ : ℂ) * wh.1 +
      (sigmaMinus L.σ : ℂ) * Complex.exp (-2 * I * rhalf) * wh.2
    let u₂p : ℂ := (sigmaMinus L.σ : ℂ) * Complex.exp (2 * I * rhalf) * wh.1 +
      (sigmaPlus L.σ : ℂ) * wh.2
    let whR := gaugeAsympApprox L.m L.V μ (Real.pi / 2) u₁p u₂p x
    let Cq : ℝ := (|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
      ((|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2) * (|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2))
    ‖(Complex.exp (I * (rho L.V x : ℂ)) * whR.1 +
        Complex.exp (-I * (rho L.V x : ℂ)) * whR.2) / 2 - psi₁RightAsymp L μ x‖ ≤
        Cq * (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2) ∧
      ‖I * (Complex.exp (I * (rho L.V x : ℂ)) * whR.1 -
        Complex.exp (-I * (rho L.V x : ℂ)) * whR.2) / 2 - psi₂RightAsymp L μ x‖ ≤
        Cq * (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2) := by
  intro w₁₀ w₂₀ wh rhalf u₁p u₂p whR Cq
  set sp : ℂ := (sigmaPlus L.σ : ℂ)
  set sm : ℂ := (sigmaMinus L.σ : ℂ)
  set P₁ : ℂ := Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (I * (L.θ : ℂ))
  set P₂ : ℂ := Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-I * (L.θ : ℂ))
  let Q₁ : ℂ := wh.1 - P₁
  let Q₂ : ℂ := wh.2 - P₂
  have hx1 : 0 ≤ x - Real.pi / 2 := sub_nonneg.mpr hx.1
  have hx2 : x - Real.pi / 2 ≤ Real.pi / 2 := by linarith [hx.2]
  have hhalf_pos : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hx_nonneg : 0 ≤ x := hhalf_pos.trans hx.1
  have hexph1 : ‖Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ))‖ ≤
      Real.exp (|μ.im| * (Real.pi / 2)) := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    have hre : (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)).re = μ.im * (Real.pi / 2) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hhalf_pos
  have hexph2 : ‖Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ))‖ ≤
      Real.exp (|μ.im| * (Real.pi / 2)) := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    have hre : (I * μ * ((Real.pi / 2 : ℝ) : ℂ)).re = -μ.im * (Real.pi / 2) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]; exact mul_le_mul_of_nonneg_right (neg_le_abs _) hhalf_pos
  have hQ₁_b : ‖Q₁‖ ≤
      ((|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2) / ‖μ‖) * Real.exp (|μ.im| * (Real.pi / 2)) := by
    have hrew : Q₁ = ((L.m : ℂ) * w₂₀ / (2 * μ)) *
        (Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-2 * I * rhalf) -
          Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * 1) +
        (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) * P₁ := by
      dsimp only [Q₁, wh, gaugeAsympApprox, P₁, w₁₀, w₂₀, rhalf]
      simp only [sub_zero, rho_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      ring
    rw [hrew]
    have h1 : ‖Complex.exp (-2 * I * rhalf)‖ = 1 := by rw [Complex.norm_exp]; simp [rhalf]
    have hw20 : ‖w₂₀‖ = 1 := by dsimp only [w₂₀]; rw [Complex.norm_exp]; simp
    have hw10 : ‖Complex.exp (I * (L.θ : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
    have ha : ‖((L.m : ℂ) * w₂₀ / (2 * μ)) *
        (Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-2 * I * rhalf) -
          Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * 1)‖ ≤
        (|L.m| / ‖μ‖) * Real.exp (|μ.im| * (Real.pi / 2)) := by
      rw [norm_mul, norm_div, norm_mul, hw20, mul_one, Complex.norm_real, Real.norm_eq_abs,
        norm_mul, Complex.norm_ofNat]
      have hd : ‖Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-2 * I * rhalf) -
          Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * 1‖ ≤
          2 * Real.exp (|μ.im| * (Real.pi / 2)) := by
        calc _ ≤ ‖Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-2 * I * rhalf)‖ +
              ‖Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * 1‖ := norm_sub_le _ _
          _ ≤ Real.exp (|μ.im| * (Real.pi / 2)) + Real.exp (|μ.im| * (Real.pi / 2)) := by
                rw [norm_mul, h1, mul_one, mul_one]; exact add_le_add hexph2 hexph1
          _ = 2 * Real.exp (|μ.im| * (Real.pi / 2)) := by ring
      calc _ ≤ (|L.m| / (2 * ‖μ‖)) * (2 * Real.exp (|μ.im| * (Real.pi / 2))) :=
            mul_le_mul_of_nonneg_left hd (by positivity)
        _ = _ := by field_simp [hμ]
    have hb : ‖(I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) * P₁‖ ≤
        (|L.m| ^ 2 * (Real.pi / 2) / (2 * ‖μ‖)) * Real.exp (|μ.im| * (Real.pi / 2)) := by
      dsimp only [P₁]
      rw [norm_mul, norm_mul, hw10, mul_one, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hhalf_pos, norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left hexph1 (by positivity)
    calc ‖_‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ _ := add_le_add ha hb
      _ = _ := by ring
  have hQ₂_b : ‖Q₂‖ ≤
      ((|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2) / ‖μ‖) * Real.exp (|μ.im| * (Real.pi / 2)) := by
    have hrew : Q₂ = ((L.m : ℂ) * w₁₀ / (2 * μ)) *
        (Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (2 * I * rhalf) -
          Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * 1) -
        (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) * P₂ := by
      dsimp only [Q₂, wh, gaugeAsympApprox, P₂, w₁₀, w₂₀, rhalf]
      simp only [sub_zero, rho_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      ring
    rw [hrew]
    have h1 : ‖Complex.exp (2 * I * rhalf)‖ = 1 := by rw [Complex.norm_exp]; simp [rhalf]
    have hw10 : ‖w₁₀‖ = 1 := by dsimp only [w₁₀]; rw [Complex.norm_exp]; simp
    have hw20 : ‖Complex.exp (-I * (L.θ : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
    have ha : ‖((L.m : ℂ) * w₁₀ / (2 * μ)) *
        (Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (2 * I * rhalf) -
          Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * 1)‖ ≤
        (|L.m| / ‖μ‖) * Real.exp (|μ.im| * (Real.pi / 2)) := by
      rw [norm_mul, norm_div, norm_mul, hw10, mul_one, Complex.norm_real, Real.norm_eq_abs,
        norm_mul, Complex.norm_ofNat]
      have hd : ‖Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (2 * I * rhalf) -
          Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * 1‖ ≤
          2 * Real.exp (|μ.im| * (Real.pi / 2)) := by
        calc _ ≤ ‖Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (2 * I * rhalf)‖ +
              ‖Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * 1‖ := norm_sub_le _ _
          _ ≤ Real.exp (|μ.im| * (Real.pi / 2)) + Real.exp (|μ.im| * (Real.pi / 2)) := by
                rw [norm_mul, h1, mul_one, mul_one]; exact add_le_add hexph1 hexph2
          _ = 2 * Real.exp (|μ.im| * (Real.pi / 2)) := by ring
      calc _ ≤ (|L.m| / (2 * ‖μ‖)) * (2 * Real.exp (|μ.im| * (Real.pi / 2))) :=
            mul_le_mul_of_nonneg_left hd (by positivity)
        _ = _ := by field_simp [hμ]
    have hb : ‖(I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) * P₂‖ ≤
        (|L.m| ^ 2 * (Real.pi / 2) / (2 * ‖μ‖)) * Real.exp (|μ.im| * (Real.pi / 2)) := by
      dsimp only [P₂]
      rw [norm_mul, norm_mul, hw20, mul_one, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hhalf_pos, norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left hexph2 (by positivity)
    calc ‖_‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add ha hb
      _ = _ := by ring
  let u₁p₀ : ℂ := sp * P₁ + sm * Complex.exp (-2 * I * rhalf) * P₂
  let u₂p₀ : ℂ := sm * Complex.exp (2 * I * rhalf) * P₁ + sp * P₂
  let du₁p : ℂ := sp * Q₁ + sm * Complex.exp (-2 * I * rhalf) * Q₂
  let du₂p : ℂ := sm * Complex.exp (2 * I * rhalf) * Q₁ + sp * Q₂
  have hdu₁_b : ‖du₁p‖ ≤ (|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
      ((|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2) / ‖μ‖) * Real.exp (|μ.im| * (Real.pi / 2)) := by
    have her : ‖Complex.exp (-2 * I * rhalf)‖ = 1 := by rw [Complex.norm_exp]; simp [rhalf]
    dsimp only [du₁p, sp, sm]
    calc ‖_‖ ≤ ‖(sigmaPlus L.σ : ℂ) * Q₁‖ + ‖(sigmaMinus L.σ : ℂ) *
            Complex.exp (-2 * I * rhalf) * Q₂‖ := norm_add_le _ _
      _ = |sigmaPlus L.σ| * ‖Q₁‖ + |sigmaMinus L.σ| * ‖Q₂‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_real, Real.norm_eq_abs, her, mul_one]
      _ ≤ |sigmaPlus L.σ| * ((|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2) / ‖μ‖ *
              Real.exp (|μ.im| * (Real.pi / 2))) +
            |sigmaMinus L.σ| * ((|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2) / ‖μ‖ *
              Real.exp (|μ.im| * (Real.pi / 2))) := by
          gcongr
      _ = _ := by ring
  have hdu₂_b : ‖du₂p‖ ≤ (|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
      ((|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2) / ‖μ‖) * Real.exp (|μ.im| * (Real.pi / 2)) := by
    have her : ‖Complex.exp (2 * I * rhalf)‖ = 1 := by rw [Complex.norm_exp]; simp [rhalf]
    dsimp only [du₂p, sp, sm]
    calc ‖_‖ ≤ ‖(sigmaMinus L.σ : ℂ) * Complex.exp (2 * I * rhalf) * Q₁‖ +
            ‖(sigmaPlus L.σ : ℂ) * Q₂‖ := norm_add_le _ _
      _ = |sigmaMinus L.σ| * ‖Q₁‖ + |sigmaPlus L.σ| * ‖Q₂‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_real, Real.norm_eq_abs, her, mul_one]
      _ ≤ |sigmaMinus L.σ| * ((|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2) / ‖μ‖ *
              Real.exp (|μ.im| * (Real.pi / 2))) +
            |sigmaPlus L.σ| * ((|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2) / ‖μ‖ *
              Real.exp (|μ.im| * (Real.pi / 2))) := by
          gcongr
      _ = _ := by ring
  let rem₁ : ℂ :=
    ((L.m : ℂ) * du₂p / (2 * μ)) *
      (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho L.V x : ℂ)) -
        Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-2 * I * rhalf)) +
    (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
      Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * du₁p
  let rem₂ : ℂ :=
    ((L.m : ℂ) * du₁p / (2 * μ)) *
      (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (2 * I * (rho L.V x : ℂ)) -
        Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (2 * I * rhalf)) -
    (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
      Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * du₂p
  let whR_lin : ℂ × ℂ :=
    (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * u₁p +
        ((L.m : ℂ) * u₂p₀ / (2 * μ)) *
          (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (-2 * I * (rho L.V x : ℂ)) -
            Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-2 * I * rhalf)) +
        (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
          Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * u₁p₀,
     Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * u₂p +
        ((L.m : ℂ) * u₁p₀ / (2 * μ)) *
          (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (2 * I * (rho L.V x : ℂ)) -
            Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (2 * I * rhalf)) -
        (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
          Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * u₂p₀)
  have hu₁p_eq : u₁p = u₁p₀ + du₁p := by
    dsimp only [u₁p, u₁p₀, du₁p, Q₁, Q₂, P₁, P₂]; ring
  have hu₂p_eq : u₂p = u₂p₀ + du₂p := by
    dsimp only [u₂p, u₂p₀, du₂p, Q₁, Q₂, P₁, P₂]; ring
  have hwhR_split : whR.1 = whR_lin.1 + rem₁ ∧ whR.2 = whR_lin.2 + rem₂ := by
    dsimp only [whR, gaugeAsympApprox, whR_lin, rem₁, rem₂, rhalf]
    rw [hu₁p_eq, hu₂p_eq]
    constructor <;> ring
  have hrem_b : ‖rem₁‖ ≤ Cq * (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2) ∧
      ‖rem₂‖ ≤ Cq * (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2) := by
    have hexpx1 : ‖Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ))‖ ≤
        Real.exp (|μ.im| * (x - Real.pi / 2)) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have hre : (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)).re = μ.im * (x - Real.pi / 2) := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hx1
    have hexpx2 : ‖Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ))‖ ≤
        Real.exp (|μ.im| * (x - Real.pi / 2)) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have hre : (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)).re = -μ.im * (x - Real.pi / 2) := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]; exact mul_le_mul_of_nonneg_right (neg_le_abs _) hx1
    have hexp_prod : Real.exp (|μ.im| * (x - Real.pi / 2)) * Real.exp (|μ.im| * (Real.pi / 2)) =
        Real.exp (|μ.im| * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hr_x1 : ‖Complex.exp (-2 * I * (rho L.V x : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hr_x2 : ‖Complex.exp (2 * I * (rho L.V x : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hr_h1 : ‖Complex.exp (-2 * I * rhalf)‖ = 1 := by rw [Complex.norm_exp]; simp [rhalf]
    have hr_h2 : ‖Complex.exp (2 * I * rhalf)‖ = 1 := by rw [Complex.norm_exp]; simp [rhalf]
    have hle_cq : |L.m| * (|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
          (|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2) +
        |L.m| ^ 2 * (Real.pi / 4) * (|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
          (|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2) ≤ Cq := by
      dsimp only [Cq]
      have hn : 0 ≤ (|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
          (|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2) * |L.m| ^ 2 * Real.pi := by positivity
      linarith
    refine ⟨?_, ?_⟩
    · dsimp only [rem₁]
      have ha : ‖((L.m : ℂ) * du₂p / (2 * μ)) *
          (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (-2 * I * (rho L.V x : ℂ)) -
            Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-2 * I * rhalf))‖ ≤
          (|L.m| * (|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
              (|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2)) *
            (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2) := by
        rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul,
          Complex.norm_ofNat]
        have he : ‖Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (-2 * I * (rho L.V x : ℂ)) -
            Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-2 * I * rhalf)‖ ≤
            2 * Real.exp (|μ.im| * (x - Real.pi / 2)) := by
          calc _ ≤ ‖Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                  Complex.exp (-2 * I * (rho L.V x : ℂ))‖ +
                ‖Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                  Complex.exp (-2 * I * rhalf)‖ := norm_sub_le _ _
            _ ≤ Real.exp (|μ.im| * (x - Real.pi / 2)) + Real.exp (|μ.im| * (x - Real.pi / 2)) := by
                  rw [norm_mul, hr_x1, mul_one, norm_mul, hr_h1, mul_one]
                  exact add_le_add hexpx2 hexpx1
            _ = 2 * Real.exp (|μ.im| * (x - Real.pi / 2)) := by ring
        calc (|L.m| * ‖du₂p‖ / (2 * ‖μ‖)) * ‖_‖
            ≤ (|L.m| * ((|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
                  ((|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2) / ‖μ‖) *
                  Real.exp (|μ.im| * (Real.pi / 2))) / (2 * ‖μ‖)) *
                (2 * Real.exp (|μ.im| * (x - Real.pi / 2))) :=
              mul_le_mul (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdu₂_b (abs_nonneg _)) (by positivity)) he
                (norm_nonneg _) (by positivity)
          _ = (|L.m| * (|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
                  (|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2)) *
                ((Real.exp (|μ.im| * (x - Real.pi / 2)) * Real.exp (|μ.im| * (Real.pi / 2))) /
                  ‖μ‖ ^ 2) := by
              have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
              field_simp [hμ_pos.ne']
          _ = _ := by rw [hexp_prod]
      have hb : ‖(I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
          Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * du₁p‖ ≤
          (|L.m| ^ 2 * (Real.pi / 4) * (|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
              (|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2)) *
            (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2) := by
        rw [norm_mul, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hx1, norm_mul, Complex.norm_ofNat]
        calc (|L.m| ^ 2 * (x - Real.pi / 2) / (2 * ‖μ‖)) *
                ‖Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ))‖ * ‖du₁p‖
            ≤ (|L.m| ^ 2 * (Real.pi / 2) / (2 * ‖μ‖)) * Real.exp (|μ.im| * (x - Real.pi / 2)) *
                ((|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
                  ((|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2) / ‖μ‖) *
                  Real.exp (|μ.im| * (Real.pi / 2))) := by
              gcongr
          _ = (|L.m| ^ 2 * (Real.pi / 4) * (|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
                  (|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2)) *
                ((Real.exp (|μ.im| * (x - Real.pi / 2)) * Real.exp (|μ.im| * (Real.pi / 2))) /
                  ‖μ‖ ^ 2) := by
              have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
              field_simp [hμ_pos.ne']; ring
          _ = _ := by rw [hexp_prod]
      calc ‖_‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ _ := add_le_add ha hb
        _ = (|L.m| * (|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
                (|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2) +
              |L.m| ^ 2 * (Real.pi / 4) * (|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
                (|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2)) *
              (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2) := by ring
        _ ≤ Cq * (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hle_cq (div_nonneg (Real.exp_pos _).le (sq_nonneg _))
    · dsimp only [rem₂]
      have ha : ‖((L.m : ℂ) * du₁p / (2 * μ)) *
          (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (2 * I * (rho L.V x : ℂ)) -
            Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (2 * I * rhalf))‖ ≤
          (|L.m| * (|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
              (|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2)) *
            (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2) := by
        rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul,
          Complex.norm_ofNat]
        have he : ‖Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (2 * I * (rho L.V x : ℂ)) -
            Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (2 * I * rhalf)‖ ≤
            2 * Real.exp (|μ.im| * (x - Real.pi / 2)) := by
          calc _ ≤ ‖Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                  Complex.exp (2 * I * (rho L.V x : ℂ))‖ +
                ‖Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                  Complex.exp (2 * I * rhalf)‖ := norm_sub_le _ _
            _ ≤ Real.exp (|μ.im| * (x - Real.pi / 2)) + Real.exp (|μ.im| * (x - Real.pi / 2)) := by
                  rw [norm_mul, hr_x2, mul_one, norm_mul, hr_h2, mul_one]
                  exact add_le_add hexpx1 hexpx2
            _ = 2 * Real.exp (|μ.im| * (x - Real.pi / 2)) := by ring
        calc (|L.m| * ‖du₁p‖ / (2 * ‖μ‖)) * ‖_‖
            ≤ (|L.m| * ((|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
                  ((|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2) / ‖μ‖) *
                  Real.exp (|μ.im| * (Real.pi / 2))) / (2 * ‖μ‖)) *
                (2 * Real.exp (|μ.im| * (x - Real.pi / 2))) :=
              mul_le_mul (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdu₁_b (abs_nonneg _)) (by positivity)) he
                (norm_nonneg _) (by positivity)
          _ = (|L.m| * (|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
                  (|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2)) *
                ((Real.exp (|μ.im| * (x - Real.pi / 2)) * Real.exp (|μ.im| * (Real.pi / 2))) /
                  ‖μ‖ ^ 2) := by
              have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
              field_simp [hμ_pos.ne']
          _ = _ := by rw [hexp_prod]
      have hb : ‖(I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
          Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * du₂p‖ ≤
          (|L.m| ^ 2 * (Real.pi / 4) * (|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
              (|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2)) *
            (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2) := by
        rw [norm_mul, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hx1, norm_mul, Complex.norm_ofNat]
        calc (|L.m| ^ 2 * (x - Real.pi / 2) / (2 * ‖μ‖)) *
                ‖Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ))‖ * ‖du₂p‖
            ≤ (|L.m| ^ 2 * (Real.pi / 2) / (2 * ‖μ‖)) * Real.exp (|μ.im| * (x - Real.pi / 2)) *
                ((|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
                  ((|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2) / ‖μ‖) *
                  Real.exp (|μ.im| * (Real.pi / 2))) := by
              gcongr
          _ = (|L.m| ^ 2 * (Real.pi / 4) * (|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
                  (|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2)) *
                ((Real.exp (|μ.im| * (x - Real.pi / 2)) * Real.exp (|μ.im| * (Real.pi / 2))) /
                  ‖μ‖ ^ 2) := by
              have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
              field_simp [hμ_pos.ne']; ring
          _ = _ := by rw [hexp_prod]
      calc ‖_‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add ha hb
        _ = (|L.m| * (|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
                (|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2) +
              |L.m| ^ 2 * (Real.pi / 4) * (|sigmaPlus L.σ| + |sigmaMinus L.σ|) *
                (|L.m| + |L.m| ^ 2 * (Real.pi / 2) / 2)) *
              (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2) := by ring
        _ ≤ Cq * (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hle_cq (div_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hlin_id :
      ((Complex.exp (I * (rho L.V x : ℂ)) * whR_lin.1 +
          Complex.exp (-I * (rho L.V x : ℂ)) * whR_lin.2) / 2 = psi₁RightAsymp L μ x) ∧
      (I * (Complex.exp (I * (rho L.V x : ℂ)) * whR_lin.1 -
          Complex.exp (-I * (rho L.V x : ℂ)) * whR_lin.2) / 2 = psi₂RightAsymp L μ x) := by
    have hsp_rew := right_jump_sp_terms L μ hμ x
    have hsm_rew :
        (Complex.exp (I * (rho L.V x : ℂ)) * (sm *
            (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                (Complex.exp (-2 * I * rhalf) * (P₂ + Q₂)) +
              ((L.m : ℂ) * (Complex.exp (2 * I * rhalf) * P₁) / (2 * μ)) *
                (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                    Complex.exp (-2 * I * (rho L.V x : ℂ)) -
                  Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                    Complex.exp (-2 * I * rhalf)) +
              (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
                Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                (Complex.exp (-2 * I * rhalf) * P₂))) +
          Complex.exp (-I * (rho L.V x : ℂ)) * (sm *
            (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                (Complex.exp (2 * I * rhalf) * (P₁ + Q₁)) +
              ((L.m : ℂ) * (Complex.exp (-2 * I * rhalf) * P₂) / (2 * μ)) *
                (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                    Complex.exp (2 * I * (rho L.V x : ℂ)) -
                  Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                    Complex.exp (2 * I * rhalf)) -
              (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
                Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                (Complex.exp (2 * I * rhalf) * P₁)))) / 2 =
        sm * (Complex.cos (μ * (x : ℂ) - (rho L.V x : ℂ) - μ * (Real.pi : ℂ) +
              2 * (rho L.V (Real.pi / 2) : ℂ) + (L.θ : ℂ)) -
          ((L.m : ℂ) * (Real.sin L.θ : ℂ) / μ) *
            Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ) - μ * (Real.pi : ℂ) +
              2 * (rho L.V (Real.pi / 2) : ℂ)) -
          ((L.m : ℂ) ^ 2 * ((Real.pi - x : ℝ) : ℂ) / (2 * μ)) *
            Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ) - μ * (Real.pi : ℂ) +
              2 * (rho L.V (Real.pi / 2) : ℂ) + (L.θ : ℂ))) ∧
        I * (Complex.exp (I * (rho L.V x : ℂ)) * (sm *
            (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                (Complex.exp (-2 * I * rhalf) * (P₂ + Q₂)) +
              ((L.m : ℂ) * (Complex.exp (2 * I * rhalf) * P₁) / (2 * μ)) *
                (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                    Complex.exp (-2 * I * (rho L.V x : ℂ)) -
                  Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                    Complex.exp (-2 * I * rhalf)) +
              (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
                Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                (Complex.exp (-2 * I * rhalf) * P₂))) -
          Complex.exp (-I * (rho L.V x : ℂ)) * (sm *
            (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                (Complex.exp (2 * I * rhalf) * (P₁ + Q₁)) +
              ((L.m : ℂ) * (Complex.exp (-2 * I * rhalf) * P₂) / (2 * μ)) *
                (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                    Complex.exp (2 * I * (rho L.V x : ℂ)) -
                  Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                    Complex.exp (2 * I * rhalf)) -
              (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
                Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                (Complex.exp (2 * I * rhalf) * P₁)))) / 2 =
        sm * (Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ) - μ * (Real.pi : ℂ) +
              2 * (rho L.V (Real.pi / 2) : ℂ) + (L.θ : ℂ)) -
          ((L.m : ℂ) * (Real.cos L.θ : ℂ) / μ) *
            Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ) - μ * (Real.pi : ℂ) +
              2 * (rho L.V (Real.pi / 2) : ℂ)) +
          ((L.m : ℂ) ^ 2 * ((Real.pi - x : ℝ) : ℂ) / (2 * μ)) *
            Complex.cos (μ * (x : ℂ) - (rho L.V x : ℂ) - μ * (Real.pi : ℂ) +
              2 * (rho L.V (Real.pi / 2) : ℂ) + (L.θ : ℂ))) := by
      set v₁₀ : ℂ := Complex.exp (-2 * I * rhalf) * P₂
      set v₂₀ : ℂ := Complex.exp (2 * I * rhalf) * P₁
      have hwh1 := right_jump_sm_wh1_eq L μ x
      have hwh2 := right_jump_sm_wh2_eq L μ x
      obtain ⟨hbt1, hbt2⟩ := backTransform_gaugeAsympApprox_eq L.m L.V μ hμ (Real.pi / 2) x v₁₀ v₂₀
      have hlin1' :
          (Complex.exp (I * (rho L.V x : ℂ)) *
              ((gaugeAsympApprox L.m L.V μ (Real.pi / 2) v₁₀ v₂₀ x).1 +
                ((L.m : ℂ) / (2 * μ)) *
                  (Complex.exp (-I * μ * (x : ℂ)) * Complex.exp (I * (L.θ : ℂ)) -
                    Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                      Complex.exp (-2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ))) -
                (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
                  Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                  Complex.exp (-2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ))) +
            Complex.exp (-I * (rho L.V x : ℂ)) *
              ((gaugeAsympApprox L.m L.V μ (Real.pi / 2) v₁₀ v₂₀ x).2 +
                ((L.m : ℂ) / (2 * μ)) *
                  (Complex.exp (I * μ * (x : ℂ)) * Complex.exp (-I * (L.θ : ℂ)) -
                    Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                      Complex.exp (2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ))) +
                (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
                  Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                  Complex.exp (2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ)))) / 2 =
          (Complex.exp (I * (rho L.V x : ℂ)) *
                (gaugeAsympApprox L.m L.V μ (Real.pi / 2) v₁₀ v₂₀ x).1 +
              Complex.exp (-I * (rho L.V x : ℂ)) *
                (gaugeAsympApprox L.m L.V μ (Real.pi / 2) v₁₀ v₂₀ x).2) / 2 +
            ((L.m : ℂ) / (4 * μ)) *
              (Complex.exp (I * (rho L.V x : ℂ)) * Complex.exp (-I * μ * (x : ℂ)) *
                  Complex.exp (I * (L.θ : ℂ)) +
                Complex.exp (-I * (rho L.V x : ℂ)) * Complex.exp (I * μ * (x : ℂ)) *
                  Complex.exp (-I * (L.θ : ℂ))) -
            ((L.m : ℂ) / (4 * μ)) *
              (Complex.exp (I * (rho L.V x : ℂ)) *
                  Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                  Complex.exp (-2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ)) +
                Complex.exp (-I * (rho L.V x : ℂ)) *
                  Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                  Complex.exp (2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ))) -
            (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (4 * μ)) *
              (Complex.exp (I * (rho L.V x : ℂ)) *
                  Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                  Complex.exp (-2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ)) -
                Complex.exp (-I * (rho L.V x : ℂ)) *
                  Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                  Complex.exp (2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ))) := by ring
      have hlin2' :
          I * (Complex.exp (I * (rho L.V x : ℂ)) *
              ((gaugeAsympApprox L.m L.V μ (Real.pi / 2) v₁₀ v₂₀ x).1 +
                ((L.m : ℂ) / (2 * μ)) *
                  (Complex.exp (-I * μ * (x : ℂ)) * Complex.exp (I * (L.θ : ℂ)) -
                    Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                      Complex.exp (-2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ))) -
                (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
                  Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                  Complex.exp (-2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ))) -
            Complex.exp (-I * (rho L.V x : ℂ)) *
              ((gaugeAsympApprox L.m L.V μ (Real.pi / 2) v₁₀ v₂₀ x).2 +
                ((L.m : ℂ) / (2 * μ)) *
                  (Complex.exp (I * μ * (x : ℂ)) * Complex.exp (-I * (L.θ : ℂ)) -
                    Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                      Complex.exp (2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ))) +
                (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
                  Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                  Complex.exp (2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ)))) / 2 =
          I * (Complex.exp (I * (rho L.V x : ℂ)) *
                (gaugeAsympApprox L.m L.V μ (Real.pi / 2) v₁₀ v₂₀ x).1 -
              Complex.exp (-I * (rho L.V x : ℂ)) *
                (gaugeAsympApprox L.m L.V μ (Real.pi / 2) v₁₀ v₂₀ x).2) / 2 +
            I * ((L.m : ℂ) / (4 * μ)) *
              (Complex.exp (I * (rho L.V x : ℂ)) * Complex.exp (-I * μ * (x : ℂ)) *
                  Complex.exp (I * (L.θ : ℂ)) -
                Complex.exp (-I * (rho L.V x : ℂ)) * Complex.exp (I * μ * (x : ℂ)) *
                  Complex.exp (-I * (L.θ : ℂ))) -
            I * ((L.m : ℂ) / (4 * μ)) *
              (Complex.exp (I * (rho L.V x : ℂ)) *
                  Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                  Complex.exp (-2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ)) -
                Complex.exp (-I * (rho L.V x : ℂ)) *
                  Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                  Complex.exp (2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ))) -
            I ^ 2 * ((L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (4 * μ)) *
              (Complex.exp (I * (rho L.V x : ℂ)) *
                  Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                  Complex.exp (-2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ)) +
                Complex.exp (-I * (rho L.V x : ℂ)) *
                  Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                  Complex.exp (2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ))) := by ring
      set αR : ℂ := μ * ((x - Real.pi / 2 : ℝ) : ℂ) - (rho L.V x : ℂ) +
        (rho L.V (Real.pi / 2) : ℂ)
      set ψ₂ : ℂ := μ * (x : ℂ) - (rho L.V x : ℂ) - μ * (Real.pi : ℂ) +
        2 * (rho L.V (Real.pi / 2) : ℂ)
      set φ₂ : ℂ := ψ₂ + (L.θ : ℂ)
      have he1_R : Complex.exp (I * (rho L.V (Real.pi / 2) : ℂ)) * v₁₀ =
          Complex.exp (-I * (ψ₂ - αR + (L.θ : ℂ))) := by
        dsimp only [v₁₀, P₂, rhalf, ψ₂, αR]
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      have he2_R : Complex.exp (-I * (rho L.V (Real.pi / 2) : ℂ)) * v₂₀ =
          Complex.exp (I * (ψ₂ - αR + (L.θ : ℂ))) := by
        dsimp only [v₂₀, P₁, rhalf, ψ₂, αR]
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hAB_R : (Complex.exp (I * (rho L.V (Real.pi / 2) : ℂ)) * v₁₀ +
            Complex.exp (-I * (rho L.V (Real.pi / 2) : ℂ)) * v₂₀) / 2 =
          Complex.cos (ψ₂ - αR + (L.θ : ℂ)) ∧
          I * (Complex.exp (I * (rho L.V (Real.pi / 2) : ℂ)) * v₁₀ -
            Complex.exp (-I * (rho L.V (Real.pi / 2) : ℂ)) * v₂₀) / 2 =
          Complex.sin (ψ₂ - αR + (L.θ : ℂ)) := by
        rw [he1_R, he2_R, complex_cos_exp, complex_sin_exp]
        have hneg : -I * (ψ₂ - αR + (L.θ : ℂ)) = -(I * (ψ₂ - αR + (L.θ : ℂ))) := by ring
        rw [hneg]
        refine ⟨?_, ?_⟩
        · rw [add_comm]
        · ring_nf
      have hcos_R : Complex.cos (ψ₂ - αR + (L.θ : ℂ)) * Complex.cos αR -
          Complex.sin (ψ₂ - αR + (L.θ : ℂ)) * Complex.sin αR = Complex.cos φ₂ := by
        rw [← Complex.cos_add]; congr 1; dsimp only [φ₂]; ring
      have hsin_R : Complex.cos (ψ₂ - αR + (L.θ : ℂ)) * Complex.sin αR +
          Complex.sin (ψ₂ - αR + (L.θ : ℂ)) * Complex.cos αR = Complex.sin φ₂ := by
        have hadd := Complex.sin_add (ψ₂ - αR + (L.θ : ℂ)) αR
        have harg : ψ₂ - αR + (L.θ : ℂ) + αR = φ₂ := by dsimp only [φ₂]; ring
        rw [harg] at hadd
        linear_combination -hadd
      have hxp_c : (Complex.exp (I * (rho L.V x : ℂ)) * Complex.exp (-I * μ * (x : ℂ)) *
            Complex.exp (I * (L.θ : ℂ)) +
          Complex.exp (-I * (rho L.V x : ℂ)) * Complex.exp (I * μ * (x : ℂ)) *
            Complex.exp (-I * (L.θ : ℂ))) / 2 =
          Complex.cos (μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
          complex_cos_exp, add_comm (Complex.exp (I * (rho L.V x : ℂ) + -I * μ * ↑x + I * ↑L.θ))]
        congr 2
        · congr 1; ring
        · congr 1; ring
      have hxp_s : I * (Complex.exp (I * (rho L.V x : ℂ)) * Complex.exp (-I * μ * (x : ℂ)) *
            Complex.exp (I * (L.θ : ℂ)) -
          Complex.exp (-I * (rho L.V x : ℂ)) * Complex.exp (I * μ * (x : ℂ)) *
            Complex.exp (-I * (L.θ : ℂ))) / 2 =
          Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
          complex_sin_exp]
        have e1 : I * (rho L.V x : ℂ) + -I * μ * ↑x + I * ↑L.θ =
            -(I * (μ * ↑x - ↑(rho L.V x) - ↑L.θ)) := by ring
        have e2 : -I * (rho L.V x : ℂ) + I * μ * ↑x + -I * ↑L.θ =
            I * (μ * ↑x - ↑(rho L.V x) - ↑L.θ) := by ring
        rw [e1, e2]; ring
      have h2p_c : (Complex.exp (I * (rho L.V x : ℂ)) *
            Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
            Complex.exp (-2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ)) +
          Complex.exp (-I * (rho L.V x : ℂ)) *
            Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
            Complex.exp (2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ))) / 2 =
          Complex.cos (ψ₂ - (L.θ : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
          ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, complex_cos_exp]
        rw [add_comm (Complex.exp (I * (rho L.V x : ℂ) + -I * μ * ↑(x - Real.pi) +
          -2 * I * rhalf + I * ↑L.θ))]
        dsimp only [ψ₂, rhalf]; congr 2
        · congr 1; push_cast; ring
        · congr 1; push_cast; ring
      have h2p_s : I * (Complex.exp (I * (rho L.V x : ℂ)) *
            Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
            Complex.exp (-2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ)) -
          Complex.exp (-I * (rho L.V x : ℂ)) *
            Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
            Complex.exp (2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ))) / 2 =
          Complex.sin (ψ₂ - (L.θ : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
          ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, complex_sin_exp]
        dsimp only [ψ₂, rhalf]
        have e1 : I * (rho L.V x : ℂ) + -I * μ * ↑(x - Real.pi) +
            -2 * I * ↑(rho L.V (Real.pi / 2)) + I * ↑L.θ =
            -(I * (μ * ↑x - ↑(rho L.V x) - μ * ↑Real.pi +
              2 * ↑(rho L.V (Real.pi / 2)) - ↑L.θ)) := by
          push_cast; ring
        have e2 : -I * (rho L.V x : ℂ) + I * μ * ↑(x - Real.pi) +
            2 * I * ↑(rho L.V (Real.pi / 2)) + -I * ↑L.θ =
            I * (μ * ↑x - ↑(rho L.V x) - μ * ↑Real.pi +
              2 * ↑(rho L.V (Real.pi / 2)) - ↑L.θ) := by
          push_cast; ring
        rw [e1, e2]; ring
      have h2m_c : (Complex.exp (I * (rho L.V x : ℂ)) *
            Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
            Complex.exp (-2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ)) +
          Complex.exp (-I * (rho L.V x : ℂ)) *
            Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
            Complex.exp (2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ))) / 2 =
          Complex.cos φ₂ := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
          ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, complex_cos_exp]
        rw [add_comm (Complex.exp (I * (rho L.V x : ℂ) + -I * μ * ↑(x - Real.pi) +
          -2 * I * rhalf + -I * ↑L.θ))]
        dsimp only [φ₂, ψ₂, rhalf]; congr 2
        · congr 1; push_cast; ring
        · congr 1; push_cast; ring
      have h2m_s : I * (Complex.exp (I * (rho L.V x : ℂ)) *
            Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
            Complex.exp (-2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ)) -
          Complex.exp (-I * (rho L.V x : ℂ)) *
            Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
            Complex.exp (2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ))) / 2 =
          Complex.sin φ₂ := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
          ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, complex_sin_exp]
        dsimp only [φ₂, ψ₂, rhalf]
        have e1 : I * (rho L.V x : ℂ) + -I * μ * ↑(x - Real.pi) +
            -2 * I * ↑(rho L.V (Real.pi / 2)) + -I * ↑L.θ =
            -(I * (μ * ↑x - ↑(rho L.V x) - μ * ↑Real.pi +
              2 * ↑(rho L.V (Real.pi / 2)) + ↑L.θ)) := by
          push_cast; ring
        have e2 : -I * (rho L.V x : ℂ) + I * μ * ↑(x - Real.pi) +
            2 * I * ↑(rho L.V (Real.pi / 2)) + I * ↑L.θ =
            I * (μ * ↑x - ↑(rho L.V x) - μ * ↑Real.pi +
              2 * ↑(rho L.V (Real.pi / 2)) + ↑L.θ) := by
          push_cast; ring
        rw [e1, e2]; ring
      refine ⟨?_, ?_⟩
      · have hfactor : ∀ a b : ℂ,
            (Complex.exp (I * (rho L.V x : ℂ)) * (sm * a) +
              Complex.exp (-I * (rho L.V x : ℂ)) * (sm * b)) / 2 =
            sm * ((Complex.exp (I * (rho L.V x : ℂ)) * a +
              Complex.exp (-I * (rho L.V x : ℂ)) * b) / 2) := fun a b ↦ by ring
        rw [hfactor]
        dsimp only [P₁, P₂, Q₁, Q₂, wh, w₁₀, w₂₀, rhalf] at hwh1 hwh2 ⊢
        rw [hwh1, hwh2, hlin1', hbt1, hAB_R.1, hAB_R.2, hcos_R, hsin_R]
        have ht1 : -((L.m : ℂ) / μ) * Complex.sin (ψ₂ - αR + (L.θ : ℂ)) * Complex.sin αR +
            ((L.m : ℂ) / (2 * μ)) * Complex.cos (μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)) -
            ((L.m : ℂ) / (2 * μ)) * Complex.cos (ψ₂ - (L.θ : ℂ)) =
            -((L.m : ℂ) * (Real.sin L.θ : ℂ) / μ) * Complex.sin ψ₂ := by
          have hsin_prod : 2 * Complex.sin (ψ₂ - αR + (L.θ : ℂ)) * Complex.sin αR =
              Complex.cos (ψ₂ - 2 * αR + (L.θ : ℂ)) - Complex.cos (ψ₂ + (L.θ : ℂ)) := by
            have hsub := Complex.cos_sub (ψ₂ - αR + (L.θ : ℂ)) αR
            have hadd := Complex.cos_add (ψ₂ - αR + (L.θ : ℂ)) αR
            have e1 : (ψ₂ - αR + (L.θ : ℂ)) - αR = ψ₂ - 2 * αR + (L.θ : ℂ) := by ring
            have e2 : (ψ₂ - αR + (L.θ : ℂ)) + αR = ψ₂ + (L.θ : ℂ) := by ring
            rw [e1] at hsub; rw [e2] at hadd
            linear_combination -hsub + hadd
          have hcos_ang : ψ₂ - 2 * αR + (L.θ : ℂ) =
              -(μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)) := by
            dsimp only [ψ₂, αR]; push_cast; ring
          have hcos_diff : Complex.cos (ψ₂ - (L.θ : ℂ)) - Complex.cos (ψ₂ + (L.θ : ℂ)) =
              2 * (Real.sin L.θ : ℂ) * Complex.sin ψ₂ := by
            have hsub := Complex.cos_sub ψ₂ (L.θ : ℂ)
            have hadd := Complex.cos_add ψ₂ (L.θ : ℂ)
            rw [Complex.ofReal_sin]; linear_combination hsub - hadd
          rw [hcos_ang, Complex.cos_neg] at hsin_prod
          have hmul : 2 * (-((L.m : ℂ) / μ) * Complex.sin (ψ₂ - αR + (L.θ : ℂ)) * Complex.sin αR +
              ((L.m : ℂ) / (2 * μ)) * Complex.cos (μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)) -
              ((L.m : ℂ) / (2 * μ)) * Complex.cos (ψ₂ - (L.θ : ℂ))) =
              2 * (-((L.m : ℂ) * (Real.sin L.θ : ℂ) / μ) * Complex.sin ψ₂) := by
            field_simp [hμ]
            linear_combination -(L.m : ℂ) * hsin_prod - (L.m : ℂ) * hcos_diff
          exact mul_left_cancel₀ two_ne_zero hmul
        have ht2 : ((L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) * Complex.sin φ₂ -
            (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (4 * μ)) *
              (Complex.exp (I * (rho L.V x : ℂ)) *
                  Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                  Complex.exp (-2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ)) -
                Complex.exp (-I * (rho L.V x : ℂ)) *
                  Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                  Complex.exp (2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ))) =
            -((L.m : ℂ) ^ 2 * ((Real.pi - x : ℝ) : ℂ) / (2 * μ)) * Complex.sin φ₂ := by
          have hs : I * (Complex.exp (I * (rho L.V x : ℂ)) *
                Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                Complex.exp (-2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ)) -
              Complex.exp (-I * (rho L.V x : ℂ)) *
                Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                Complex.exp (2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ))) =
              2 * Complex.sin φ₂ := by linear_combination 2 * h2m_s
          have hxpi : ((x - Real.pi / 2 : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) =
              -((Real.pi - x : ℝ) : ℂ) := by push_cast; ring
          have hrearr : (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (4 * μ)) *
              (Complex.exp (I * (rho L.V x : ℂ)) *
                  Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                  Complex.exp (-2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ)) -
                Complex.exp (-I * (rho L.V x : ℂ)) *
                  Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                  Complex.exp (2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ))) =
              ((L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (4 * μ)) *
                (I * (Complex.exp (I * (rho L.V x : ℂ)) *
                    Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                    Complex.exp (-2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ)) -
                  Complex.exp (-I * (rho L.V x : ℂ)) *
                    Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                    Complex.exp (2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ)))) := by ring
          rw [hrearr, hs]
          field_simp [hμ]
          push_cast
          ring
        congr 1
        have hxp_c' : ((L.m : ℂ) / (4 * μ)) *
            (Complex.exp (I * (rho L.V x : ℂ)) * Complex.exp (-I * μ * (x : ℂ)) *
                Complex.exp (I * (L.θ : ℂ)) +
              Complex.exp (-I * (rho L.V x : ℂ)) * Complex.exp (I * μ * (x : ℂ)) *
                Complex.exp (-I * (L.θ : ℂ))) =
            ((L.m : ℂ) / (2 * μ)) * Complex.cos (μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)) := by
          linear_combination ((L.m : ℂ) / (2 * μ)) * hxp_c
        have h2p_c' : ((L.m : ℂ) / (4 * μ)) *
            (Complex.exp (I * (rho L.V x : ℂ)) *
                Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                Complex.exp (-2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ)) +
              Complex.exp (-I * (rho L.V x : ℂ)) *
                Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                Complex.exp (2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ))) =
            ((L.m : ℂ) / (2 * μ)) * Complex.cos (ψ₂ - (L.θ : ℂ)) := by
          linear_combination ((L.m : ℂ) / (2 * μ)) * h2p_c
        linear_combination hxp_c' - h2p_c' + ht1 + ht2
      · have hfactor : ∀ a b : ℂ,
            I * (Complex.exp (I * (rho L.V x : ℂ)) * (sm * a) -
              Complex.exp (-I * (rho L.V x : ℂ)) * (sm * b)) / 2 =
            sm * (I * (Complex.exp (I * (rho L.V x : ℂ)) * a -
              Complex.exp (-I * (rho L.V x : ℂ)) * b) / 2) := fun a b ↦ by ring
        rw [hfactor]
        dsimp only [P₁, P₂, Q₁, Q₂, wh, w₁₀, w₂₀, rhalf] at hwh1 hwh2 ⊢
        rw [hwh1, hwh2, hlin2', hbt2, hAB_R.1, hAB_R.2, hcos_R, hsin_R]
        have ht1 : -((L.m : ℂ) / μ) * Complex.cos (ψ₂ - αR + (L.θ : ℂ)) * Complex.sin αR +
            ((L.m : ℂ) / (2 * μ)) * Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)) -
            ((L.m : ℂ) / (2 * μ)) * Complex.sin (ψ₂ - (L.θ : ℂ)) =
            -((L.m : ℂ) * (Real.cos L.θ : ℂ) / μ) * Complex.sin ψ₂ := by
          have hcs_prod : 2 * Complex.cos (ψ₂ - αR + (L.θ : ℂ)) * Complex.sin αR =
              Complex.sin (ψ₂ + (L.θ : ℂ)) - Complex.sin (ψ₂ - 2 * αR + (L.θ : ℂ)) := by
            have hadd := Complex.sin_add (ψ₂ - αR + (L.θ : ℂ)) αR
            have hsub := Complex.sin_sub (ψ₂ - αR + (L.θ : ℂ)) αR
            have e1 : (ψ₂ - αR + (L.θ : ℂ)) + αR = ψ₂ + (L.θ : ℂ) := by ring
            have e2 : (ψ₂ - αR + (L.θ : ℂ)) - αR = ψ₂ - 2 * αR + (L.θ : ℂ) := by ring
            rw [e1] at hadd; rw [e2] at hsub
            linear_combination -hadd + hsub
          have hcos_ang : ψ₂ - 2 * αR + (L.θ : ℂ) =
              -(μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)) := by
            dsimp only [ψ₂, αR]; push_cast; ring
          have hsin_add_diff : Complex.sin (ψ₂ + (L.θ : ℂ)) + Complex.sin (ψ₂ - (L.θ : ℂ)) =
              2 * (Real.cos L.θ : ℂ) * Complex.sin ψ₂ := by
            have hadd := Complex.sin_add ψ₂ (L.θ : ℂ)
            have hsub := Complex.sin_sub ψ₂ (L.θ : ℂ)
            rw [Complex.ofReal_cos]; linear_combination hadd + hsub
          rw [hcos_ang, Complex.sin_neg] at hcs_prod
          have hmul : 2 * (-((L.m : ℂ) / μ) * Complex.cos (ψ₂ - αR + (L.θ : ℂ)) * Complex.sin αR +
              ((L.m : ℂ) / (2 * μ)) * Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)) -
              ((L.m : ℂ) / (2 * μ)) * Complex.sin (ψ₂ - (L.θ : ℂ))) =
              2 * (-((L.m : ℂ) * (Real.cos L.θ : ℂ) / μ) * Complex.sin ψ₂) := by
            field_simp [hμ]
            linear_combination -(L.m : ℂ) * hcs_prod - (L.m : ℂ) * hsin_add_diff
          exact mul_left_cancel₀ two_ne_zero hmul
        have ht2 : -((L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) * Complex.cos φ₂ -
            I ^ 2 * ((L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (4 * μ)) *
              (Complex.exp (I * (rho L.V x : ℂ)) *
                  Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                  Complex.exp (-2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ)) +
                Complex.exp (-I * (rho L.V x : ℂ)) *
                  Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                  Complex.exp (2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ))) =
            ((L.m : ℂ) ^ 2 * ((Real.pi - x : ℝ) : ℂ) / (2 * μ)) * Complex.cos φ₂ := by
          have hc := h2m_c
          have hxpi : ((Real.pi / 2 : ℝ) : ℂ) - ((x - Real.pi / 2 : ℝ) : ℂ) =
              ((Real.pi - x : ℝ) : ℂ) := by push_cast; ring
          have hs : (Complex.exp (I * (rho L.V x : ℂ)) *
              Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
              Complex.exp (-2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ)) +
            Complex.exp (-I * (rho L.V x : ℂ)) *
              Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
              Complex.exp (2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ))) =
              2 * Complex.cos φ₂ := by linear_combination 2 * hc
          rw [hs, Complex.I_sq]
          field_simp [hμ]
          push_cast
          ring
        congr 1
        have hxp_s' : I * ((L.m : ℂ) / (4 * μ)) *
            (Complex.exp (I * (rho L.V x : ℂ)) * Complex.exp (-I * μ * (x : ℂ)) *
                Complex.exp (I * (L.θ : ℂ)) -
              Complex.exp (-I * (rho L.V x : ℂ)) * Complex.exp (I * μ * (x : ℂ)) *
                Complex.exp (-I * (L.θ : ℂ))) =
            ((L.m : ℂ) / (2 * μ)) * Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)) := by
          linear_combination ((L.m : ℂ) / (2 * μ)) * hxp_s
        have h2p_s' : I * ((L.m : ℂ) / (4 * μ)) *
            (Complex.exp (I * (rho L.V x : ℂ)) *
                Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                Complex.exp (-2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ)) -
              Complex.exp (-I * (rho L.V x : ℂ)) *
                Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                Complex.exp (2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ))) =
            ((L.m : ℂ) / (2 * μ)) * Complex.sin (ψ₂ - (L.θ : ℂ)) := by
          linear_combination ((L.m : ℂ) / (2 * μ)) * h2p_s
        linear_combination hxp_s' - h2p_s' + ht1 + ht2
    let sp₁ : ℂ :=
      Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * (P₁ + Q₁) +
        ((L.m : ℂ) * P₂ / (2 * μ)) *
          (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (-2 * I * (rho L.V x : ℂ)) -
            Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-2 * I * rhalf)) +
        (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
          Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * P₁
    let sp₂ : ℂ :=
      Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * (P₂ + Q₂) +
        ((L.m : ℂ) * P₁ / (2 * μ)) *
          (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (2 * I * (rho L.V x : ℂ)) -
            Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (2 * I * rhalf)) -
        (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
          Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * P₂
    let sm₁ : ℂ :=
      Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
          (Complex.exp (-2 * I * rhalf) * (P₂ + Q₂)) +
        ((L.m : ℂ) * (Complex.exp (2 * I * rhalf) * P₁) / (2 * μ)) *
          (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (-2 * I * (rho L.V x : ℂ)) -
            Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-2 * I * rhalf)) +
        (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
          Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * (Complex.exp (-2 * I * rhalf) * P₂)
    let sm₂ : ℂ :=
      Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
          (Complex.exp (2 * I * rhalf) * (P₁ + Q₁)) +
        ((L.m : ℂ) * (Complex.exp (-2 * I * rhalf) * P₂) / (2 * μ)) *
          (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (2 * I * (rho L.V x : ℂ)) -
            Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (2 * I * rhalf)) -
        (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
          Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * (Complex.exp (2 * I * rhalf) * P₁)
    refine ⟨?_, ?_⟩
    · have hdecomp : (Complex.exp (I * (rho L.V x : ℂ)) * whR_lin.1 +
          Complex.exp (-I * (rho L.V x : ℂ)) * whR_lin.2) / 2 =
          (Complex.exp (I * (rho L.V x : ℂ)) * (sp * sp₁) +
            Complex.exp (-I * (rho L.V x : ℂ)) * (sp * sp₂)) / 2 +
          (Complex.exp (I * (rho L.V x : ℂ)) * (sm * sm₁) +
            Complex.exp (-I * (rho L.V x : ℂ)) * (sm * sm₂)) / 2 := by
        dsimp only [whR_lin, u₁p, u₂p, u₁p₀, u₂p₀, du₁p, du₂p, sp₁, sp₂, sm₁, sm₂]
        ring
      rw [hdecomp]
      dsimp only [sp₁, sp₂, sm₁, sm₂, P₁, P₂, Q₁, Q₂, wh, w₁₀, w₂₀, rhalf] at hsp_rew hsm_rew ⊢
      rw [hsp_rew.1, hsm_rew.1]
      dsimp only [psi₁RightAsymp, sp, sm, rhalf]
      ring
    · have hdecomp : I * (Complex.exp (I * (rho L.V x : ℂ)) * whR_lin.1 -
          Complex.exp (-I * (rho L.V x : ℂ)) * whR_lin.2) / 2 =
          I * (Complex.exp (I * (rho L.V x : ℂ)) * (sp * sp₁) -
            Complex.exp (-I * (rho L.V x : ℂ)) * (sp * sp₂)) / 2 +
          I * (Complex.exp (I * (rho L.V x : ℂ)) * (sm * sm₁) -
            Complex.exp (-I * (rho L.V x : ℂ)) * (sm * sm₂)) / 2 := by
        dsimp only [whR_lin, u₁p, u₂p, u₁p₀, u₂p₀, du₁p, du₂p, sp₁, sp₂, sm₁, sm₂]
        ring
      rw [hdecomp]
      dsimp only [sp₁, sp₂, sm₁, sm₂, P₁, P₂, Q₁, Q₂, wh, w₁₀, w₂₀, rhalf] at hsp_rew hsm_rew ⊢
      rw [hsp_rew.2, hsm_rew.2]
      dsimp only [psi₂RightAsymp, sp, sm, rhalf]
      ring
  have hr1_n : ‖Complex.exp (I * (rho L.V x : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
  have hr2_n : ‖Complex.exp (-I * (rho L.V x : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
  refine ⟨?_, ?_⟩
  · have hd : (Complex.exp (I * (rho L.V x : ℂ)) * whR.1 +
        Complex.exp (-I * (rho L.V x : ℂ)) * whR.2) / 2 - psi₁RightAsymp L μ x =
        (Complex.exp (I * (rho L.V x : ℂ)) * rem₁ +
          Complex.exp (-I * (rho L.V x : ℂ)) * rem₂) / 2 := by
      rw [hwhR_split.1, hwhR_split.2, ← hlin_id.1]; ring
    rw [hd, norm_div, Complex.norm_ofNat]
    calc _ ≤ (‖Complex.exp (I * (rho L.V x : ℂ)) * rem₁‖ +
            ‖Complex.exp (-I * (rho L.V x : ℂ)) * rem₂‖) / 2 :=
          div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
      _ = (‖rem₁‖ + ‖rem₂‖) / 2 := by rw [norm_mul, norm_mul, hr1_n, hr2_n, one_mul, one_mul]
      _ ≤ (Cq * (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2) +
            Cq * (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2)) / 2 := by
          gcongr
          · exact hrem_b.1
          · exact hrem_b.2
      _ = _ := by ring
  · have hd : I * (Complex.exp (I * (rho L.V x : ℂ)) * whR.1 -
        Complex.exp (-I * (rho L.V x : ℂ)) * whR.2) / 2 - psi₂RightAsymp L μ x =
        I * (Complex.exp (I * (rho L.V x : ℂ)) * rem₁ -
          Complex.exp (-I * (rho L.V x : ℂ)) * rem₂) / 2 := by
      rw [hwhR_split.1, hwhR_split.2, ← hlin_id.2]; ring
    rw [hd, norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_I, one_mul]
    calc _ ≤ (‖Complex.exp (I * (rho L.V x : ℂ)) * rem₁‖ +
            ‖Complex.exp (-I * (rho L.V x : ℂ)) * rem₂‖) / 2 :=
          div_le_div_of_nonneg_right (norm_sub_le _ _) zero_le_two
      _ = (‖rem₁‖ + ‖rem₂‖) / 2 := by rw [norm_mul, norm_mul, hr1_n, hr2_n, one_mul, one_mul]
      _ ≤ (Cq * (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2) +
            Cq * (Real.exp (|μ.im| * x) / ‖μ‖ ^ 2)) / 2 := by
          gcongr
          · exact hrem_b.1
          · exact hrem_b.2
      _ = _ := by ring

end Papers.arxiv_2503_01403
