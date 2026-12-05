module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Adrian Pacheco-Pozo,
   Agnieszka Wyłomańska, Krzysztof Burnecki, Diego Krapf, "Two-dimensional fractional Brownian
   motion: Analysis in time and frequency domains", arXiv:2509.07537,
   https://arxiv.org/abs/2509.07537, DOI: https://doi.org/10.1088/1751-8121/ae59d1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07537.Covariance

import Papers.arxiv_2509_07537.MatrixFactorization
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Moments.Covariance

/-!
# Increment Process Covariance Structure (Theorem 2) and Time-Domain Errata Witnesses

Formalizes the increment process `Δ^δ Z(t) = Z(t + δ) - Z(t)`, Theorem 2 (`thm:causal-inc-cov`)
for both causal and well-balanced 2D fBm (including stationarity, diagonal 1D fGn reduction, and
the `H₁ + H₂ = 1` logarithmic branch), and six genuine-process counterexample witnesses documenting
the time-domain discrepancies listed in `README.md#formalization-notes`, all under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2509_07537

open Filter MeasureTheory ProbabilityTheory Set

private lemma fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

private lemma sin_pi_hurst_pos {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) :
    0 < Real.sin (H * Real.pi) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos hH.1 Real.pi_pos) (by nlinarith [Real.pi_pos, hH.2])

/-! ### 1. Increment Process Definitions and Theorem 2 (`thm:causal-inc-cov`) -/

/-- Increment process `Δ^δ Z(t) = Z(t + δ) - Z(t)` of a 2D stochastic process `Z`. -/
def inc2DFbm {Ω : Type*} (Z : Fin 2 → ℝ → Ω → ℝ) (δ : ℝ) : Fin 2 → ℝ → Ω → ℝ :=
  fun j t ω ↦ Z j (t + δ) ω - Z j t ω

/-- `L²(P)` increment process `Δ^δ Z(t) = Z(t + δ) - Z(t)`. -/
noncomputable def inc2DFbmL2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (Z : Fin 2 → ℝ → Lp ℝ 2 P) (δ : ℝ) : Fin 2 → ℝ → Lp ℝ 2 P :=
  fun j t ↦ Z j (t + δ) - Z j t

theorem inc2DFbm_def {Ω : Type*} (Z : Fin 2 → ℝ → Ω → ℝ) (δ : ℝ) :
    inc2DFbm Z δ = fun j t ω ↦ Z j (t + δ) ω - Z j t ω := by rfl

@[simp]
theorem inc2DFbm_apply {Ω : Type*} (Z : Fin 2 → ℝ → Ω → ℝ) (δ : ℝ)
    (j : Fin 2) (t : ℝ) (ω : Ω) :
    inc2DFbm Z δ j t ω = Z j (t + δ) ω - Z j t ω := by rfl

theorem inc2DFbmL2_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (Z : Fin 2 → ℝ → Lp ℝ 2 P) (δ : ℝ) :
    inc2DFbmL2 Z δ = fun j t ↦ Z j (t + δ) - Z j t := by rfl

@[simp]
theorem inc2DFbmL2_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (Z : Fin 2 → ℝ → Lp ℝ 2 P) (δ : ℝ) (j : Fin 2) (t : ℝ) :
    inc2DFbmL2 Z δ j t = Z j (t + δ) - Z j t := by rfl

/-- Cancellation of marginal terms `g(a) + g(-b)` in the 4-term increment covariance difference. -/
theorem inc_algebra (g h : ℝ → ℝ) (t s δ : ℝ) :
    (g (t + δ) + g (-(s + δ)) - h ((t + δ) - (s + δ))) -
      (g t + g (-(s + δ)) - h (t - (s + δ))) -
      (g (t + δ) + g (-s) - h ((t + δ) - s)) +
      (g t + g (-s) - h (t - s)) =
      h (t - s + δ) + h (t - s - δ) - 2 * h (t - s) := by
  rw [show (t + δ) - (s + δ) = t - s by ring, show t - (s + δ) = t - s - δ by ring,
    show (t + δ) - s = t - s + δ by ring]
  ring

/-- Four-term expansion of `cov[Δ^δ Z_j(t), Δ^δ Z_k(s); P]` for any `L²(P)` process `Z`. -/
theorem covariance_inc2DFbm_expand {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Fin 2 → ℝ → Ω → ℝ} (hmem : ∀ j r, MemLp (Z j r) 2 P)
    (δ : ℝ) (j k : Fin 2) (t s : ℝ) :
    cov[inc2DFbm Z δ j t, inc2DFbm Z δ k s; P] =
      cov[Z j (t + δ), Z k (s + δ); P] - cov[Z j t, Z k (s + δ); P] -
        cov[Z j (t + δ), Z k s; P] + cov[Z j t, Z k s; P] := by
  have hi (a : Fin 2) (r : ℝ) : inc2DFbm Z δ a r = Z a (r + δ) - Z a r := rfl
  rw [hi j t, hi k s,
    covariance_sub_left (hmem j (t + δ)) (hmem j t) ((hmem k (s + δ)).sub (hmem k s)),
    covariance_sub_right (hmem j (t + δ)) (hmem k (s + δ)) (hmem k s),
    covariance_sub_right (hmem j t) (hmem k (s + δ)) (hmem k s)]
  ring

/-- Four-term expansion for the `L²(P)` increment process `inc2DFbmL2 Z δ`. -/
theorem covariance_inc2DFbmL2_expand {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (Z : Fin 2 → ℝ → Lp ℝ 2 P) (δ : ℝ) (j k : Fin 2) (t s : ℝ) :
    cov[inc2DFbmL2 Z δ j t, inc2DFbmL2 Z δ k s; P] =
      cov[Z j (t + δ), Z k (s + δ); P] - cov[Z j t, Z k (s + δ); P] -
        cov[Z j (t + δ), Z k s; P] + cov[Z j t, Z k s; P] := by
  have hmem (a : Fin 2) (r : ℝ) : MemLp (fun ω ↦ (Z a r : Ω → ℝ) ω) 2 P := Lp.memLp (Z a r)
  have hae (a : Fin 2) (r : ℝ) :
      (inc2DFbmL2 Z δ a r : Ω → ℝ) =ᵐ[P] inc2DFbm (fun c u ω ↦ Z c u ω) δ a r := by
    rw [inc2DFbmL2_apply]
    exact Lp.coeFn_sub (Z a (r + δ)) (Z a r)
  rw [TauCeti.covariance_congr_ae (hae j t) (hae k s)]
  exact covariance_inc2DFbm_expand hmem δ j k t s

section IncrementCovariances

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {B₁ B₂ : ℝ → Ω → ℝ} (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)

/-- **Theorem 2 (`thm:causal-inc-cov`, causal `L²` case)**: stationary increment covariance
for `causal2DFbmL2` across all `H₁, H₂ ∈ (0, 1)`, `|ρ| ≤ 1`, and `t, s, δ : ℝ`
(note: without the stray outer factor `ρ_{jk}` in Eq. (16), since `w_{jk}` already
incorporates `ρ_{jk}`). -/
theorem covariance_inc_causal2DFbmL2
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (δ : ℝ) (j k : Fin 2) (t s : ℝ) :
    cov[inc2DFbmL2 (causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ) δ j t,
        inc2DFbmL2 (causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ) δ k s; P] =
      let Hj := if j = 0 then H₁ else H₂
      let Hk := if k = 0 then H₁ else H₂
      let σj := if j = 0 then σ₁ else σ₂
      let σk := if k = 0 then σ₁ else σ₂
      let ρjk := rhoCausalMat H₁ H₂ ρ j k
      let ηjk := etaCausalMat H₁ H₂ ρ j k
      (σj * σk / 2) *
        (wParam ρjk ηjk (Hj + Hk) (t - s + δ) * |t - s + δ| ^ (Hj + Hk) +
         wParam ρjk ηjk (Hj + Hk) (t - s - δ) * |t - s - δ| ^ (Hj + Hk) -
         2 * (wParam ρjk ηjk (Hj + Hk) (t - s) * |t - s| ^ (Hj + Hk))) := by
  have := hB₁.isProbabilityMeasure
  rw [covariance_inc2DFbmL2_expand,
    covariance_causal2DFbmL2_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ j k (t + δ) (s + δ),
    covariance_causal2DFbmL2_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ j k t (s + δ),
    covariance_causal2DFbmL2_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ j k (t + δ) s,
    covariance_causal2DFbmL2_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ j k t s]
  dsimp only
  set Hj := if j = 0 then H₁ else H₂
  set Hk := if k = 0 then H₁ else H₂
  set σj := if j = 0 then σ₁ else σ₂
  set σk := if k = 0 then σ₁ else σ₂
  set ρjk := rhoCausalMat H₁ H₂ ρ j k
  set ηjk := etaCausalMat H₁ H₂ ρ j k
  set f : ℝ → ℝ := fun u ↦ wParam ρjk ηjk (Hj + Hk) u * |u| ^ (Hj + Hk)
  have halg := inc_algebra f f t s δ
  linear_combination (σj * σk / 2) * halg

/-- **Theorem 2 (`thm:causal-inc-cov`, causal continuous modification)**: increment covariance for
any continuous modification `Z` of `causal2DFbmL2`. -/
theorem covariance_inc_causal2DFbmCont
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {Z : Fin 2 → ℝ → Ω → ℝ}
    (hmod : ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t)
    (δ : ℝ) (j k : Fin 2) (t s : ℝ) :
    cov[inc2DFbm Z δ j t, inc2DFbm Z δ k s; P] =
      let Hj := if j = 0 then H₁ else H₂
      let Hk := if k = 0 then H₁ else H₂
      let σj := if j = 0 then σ₁ else σ₂
      let σk := if k = 0 then σ₁ else σ₂
      let ρjk := rhoCausalMat H₁ H₂ ρ j k
      let ηjk := etaCausalMat H₁ H₂ ρ j k
      (σj * σk / 2) *
        (wParam ρjk ηjk (Hj + Hk) (t - s + δ) * |t - s + δ| ^ (Hj + Hk) +
         wParam ρjk ηjk (Hj + Hk) (t - s - δ) * |t - s - δ| ^ (Hj + Hk) -
         2 * (wParam ρjk ηjk (Hj + Hk) (t - s) * |t - s| ^ (Hj + Hk))) := by
  have hae (a : Fin 2) (r : ℝ) :
      inc2DFbm Z δ a r =ᵐ[P] inc2DFbmL2 (causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ) δ a r := by
    filter_upwards [hmod a (r + δ), hmod a r,
      Lp.coeFn_sub (causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ a (r + δ))
        (causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ a r)] with ω h1 h2 hsub
    rw [inc2DFbm_apply, inc2DFbmL2_apply, hsub, Pi.sub_apply, h1, h2]
  rw [TauCeti.covariance_congr_ae (hae j t) (hae k s)]
  exact covariance_inc_causal2DFbmL2 hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ δ j k t s

/-- **Theorem 2 (`thm:causal-inc-cov`, well-balanced `L²` case)**: stationary increment
covariance for `wb2DFbmL2`. -/
theorem covariance_inc_wb2DFbmL2
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (δ : ℝ) (j k : Fin 2) (t s : ℝ) :
    cov[inc2DFbmL2 (wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ) δ j t,
        inc2DFbmL2 (wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ) δ k s; P] =
      let Hj := if j = 0 then H₁ else H₂
      let Hk := if k = 0 then H₁ else H₂
      let σj := if j = 0 then σ₁ else σ₂
      let σk := if k = 0 then σ₁ else σ₂
      (σj * σk * rhoWBMat H₁ H₂ ρ j k / 2) *
        (|t - s + δ| ^ (Hj + Hk) + |t - s - δ| ^ (Hj + Hk) - 2 * |t - s| ^ (Hj + Hk)) := by
  have := hB₁.isProbabilityMeasure
  rw [covariance_inc2DFbmL2_expand,
    covariance_wb2DFbmL2_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ j k (t + δ) (s + δ),
    covariance_wb2DFbmL2_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ j k t (s + δ),
    covariance_wb2DFbmL2_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ j k (t + δ) s,
    covariance_wb2DFbmL2_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ j k t s]
  dsimp only
  set Hj := if j = 0 then H₁ else H₂
  set Hk := if k = 0 then H₁ else H₂
  set σj := if j = 0 then σ₁ else σ₂
  set σk := if k = 0 then σ₁ else σ₂
  set h : ℝ → ℝ := fun u ↦ |u| ^ (Hj + Hk)
  have halg := inc_algebra h h t s δ
  linear_combination (σj * σk * rhoWBMat H₁ H₂ ρ j k / 2) * halg

/-- **Theorem 2 (`thm:causal-inc-cov`, well-balanced continuous modification)**: increment
covariance for any continuous modification `Z` of `wb2DFbmL2`. -/
theorem covariance_inc_wb2DFbmCont
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {Z : Fin 2 → ℝ → Ω → ℝ}
    (hmod : ∀ j t, Z j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t)
    (δ : ℝ) (j k : Fin 2) (t s : ℝ) :
    cov[inc2DFbm Z δ j t, inc2DFbm Z δ k s; P] =
      let Hj := if j = 0 then H₁ else H₂
      let Hk := if k = 0 then H₁ else H₂
      let σj := if j = 0 then σ₁ else σ₂
      let σk := if k = 0 then σ₁ else σ₂
      (σj * σk * rhoWBMat H₁ H₂ ρ j k / 2) *
        (|t - s + δ| ^ (Hj + Hk) + |t - s - δ| ^ (Hj + Hk) - 2 * |t - s| ^ (Hj + Hk)) := by
  have hae (a : Fin 2) (r : ℝ) :
      inc2DFbm Z δ a r =ᵐ[P] inc2DFbmL2 (wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ) δ a r := by
    filter_upwards [hmod a (r + δ), hmod a r,
      Lp.coeFn_sub (wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ a (r + δ))
        (wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ a r)] with ω h1 h2 hsub
    rw [inc2DFbm_apply, inc2DFbmL2_apply, hsub, Pi.sub_apply, h1, h2]
  rw [TauCeti.covariance_congr_ae (hae j t) (hae k s)]
  exact covariance_inc_wb2DFbmL2 hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ δ j k t s

/-- Diagonal 1D fractional Gaussian noise covariance (`main.tex:462–464`) for increments of
continuous causal or well-balanced 2D fBm (`j = k`). -/
theorem covariance_inc_diag
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {Zc Zwb : Fin 2 → ℝ → Ω → ℝ}
    (hc_mod : ∀ j t, Zc j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t)
    (hwb_mod : ∀ j t, Zwb j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t)
    (δ : ℝ) (j : Fin 2) (t s : ℝ) :
    let Hj := if j = 0 then H₁ else H₂
    let σj := if j = 0 then σ₁ else σ₂
    cov[inc2DFbm Zc δ j t, inc2DFbm Zc δ j s; P] =
        (σj ^ 2 / 2) *
          (|t - s + δ| ^ (2 * Hj) + |t - s - δ| ^ (2 * Hj) - 2 * |t - s| ^ (2 * Hj)) ∧
      cov[inc2DFbm Zwb δ j t, inc2DFbm Zwb δ j s; P] =
        (σj ^ 2 / 2) *
          (|t - s + δ| ^ (2 * Hj) + |t - s - δ| ^ (2 * Hj) - 2 * |t - s| ^ (2 * Hj)) := by
  refine ⟨?_, ?_⟩
  · rw [covariance_inc_causal2DFbmCont hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hc_mod δ j j t s]
    simp only [rhoCausalMat_diag, etaCausalMat_diag, wParam_zero_eta, one_mul]
    rcases fin_two_cases j with rfl | rfl <;>
      (simp only [↓reduceIte, one_ne_zero, show H₁ + H₁ = 2 * H₁ by ring,
        show H₂ + H₂ = 2 * H₂ by ring]; ring)
  · rw [covariance_inc_wb2DFbmCont hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hwb_mod δ j j t s]
    simp only [rhoWBMat_diag, mul_one]
    rcases fin_two_cases j with rfl | rfl <;>
      (simp only [↓reduceIte, one_ne_zero, show H₁ + H₁ = 2 * H₁ by ring,
        show H₂ + H₂ = 2 * H₂ by ring]; ring)

end IncrementCovariances

/-! ### 2. Genuine-Process Time-Domain Errata Witnesses -/

/-- **Erratum 1 (`def:wb-fbm2d` / `eq:wb_fbm`)**: at `H₁ = H₂ = 1 / 2`, the literal sum kernel
`f_+ + f_-` vanishes identically in `L²`, so `Var[wb2DFbmLiteralL2 ... 0 1; P] = 0 ≠ 1`. -/
theorem erratum_wb2DFbmLiteral_var_ne_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B₁ B₂ : ℝ → Ω → ℝ) (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P)
      (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P),
      let hH : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      Var[wb2DFbmLiteralL2 hB₁ hB₂ hH hH 1 1 0 0 1; P] = 0 ∧
      Var[wb2DFbmLiteralL2 hB₁ hB₂ hH hH 1 1 0 0 1; P] ≠ 1 := by
  obtain ⟨Ω, mΩ, P, hP, B₁, B₂, hB₁, hB₂, _⟩ := exists_indep_twoSidedFBM_half
  have hH : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : wb2DFbmLiteralL2 hB₁ hB₂ hH hH 1 1 0 0 1 = 0 :=
    wb2DFbmLiteralL2_half_eq_zero hB₁ hB₂ hH hH rfl rfl 1 1 0 0 1
  have hv : Var[wb2DFbmLiteralL2 hB₁ hB₂ hH hH 1 1 0 0 1; P] = 0 := by
    rw [variance_congr (show (wb2DFbmLiteralL2 hB₁ hB₂ hH hH 1 1 0 0 1 : Ω → ℝ) =ᵐ[P] 0 by
      rw [h0]; exact Lp.coeFn_zero ℝ 2 P)]
    simp
  exact ⟨Ω, mΩ, P, hP, B₁, B₂, hB₁, hB₂, hv, by rw [hv]; norm_num⟩

/-- **Erratum 2 (`thm:well-balanced-constant`, `main.tex:950`)**: `Var[X*(t)] = |t|^(2H)` equals
`1` only at `|t| = 1`; for `H = 1 / 4` and `t = 2`, `Var[wb1DFbmL2 ... 2; P] = √2 ≠ 1`. -/
theorem erratum_thm_well_balanced_constant_ne_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B₁ : ℝ → Ω → ℝ) (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P),
      let hH : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      Var[wb1DFbmL2 hB₁ hH 2; P] = Real.sqrt 2 ∧ Var[wb1DFbmL2 hB₁ hH 2; P] ≠ 1 := by
  obtain ⟨Ω, mΩ, P, hP, B₁, _, hB₁, _, _⟩ := exists_indep_twoSidedFBM_half
  have hH : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨Ω, mΩ, P, hP, B₁, hB₁, ?_, variance_wb1DFbmL2_ne_one_of_ne hB₁ hH (by norm_num)⟩
  exact (variance_wb1DFbmL2 hB₁ hH 2).trans (by
    rw [abs_of_pos zero_lt_two, show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow])

/-- **Erratum 3 (`eq:eta12` sign slip for `H₁ + H₂ ≠ 1`)**: at `H₁ = 1/4`, `H₂ = 1/2`,
`σ₁ = σ₂ = 1`, `ρ = 1`, `t = 1`, `s = 2`, a genuine continuous causal 2D fBm disagrees with
Theorem 1 evaluated using the printed `eta12Paper`. -/
theorem erratum_eta12Paper_sign :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Fin 2 → ℝ → Ω → ℝ),
      let hH₁ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      let hH₂ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      let ρc := rho12Causal (1 / 4) (1 / 2) 1
      let ηp := eta12Paper (1 / 4) (1 / 2) 1
      (∃ (B₁ B₂ : ℝ → Ω → ℝ) (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P)
          (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P),
          IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P ∧
          (∀ j ω, Continuous (Z j · ω)) ∧
          ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ 1 1 1 j t) ∧
      cov[Z 0 1, Z 1 2; P] ≠
        (1 / 2 : ℝ) *
          (wParam ρc ηp (1 / 4 + 1 / 2) 1 * |(1 : ℝ)| ^ (1 / 4 + 1 / 2 : ℝ) +
           wParam ρc ηp (1 / 4 + 1 / 2) (-2) * |(2 : ℝ)| ^ (1 / 4 + 1 / 2 : ℝ) -
           wParam ρc ηp (1 / 4 + 1 / 2) (1 - 2) * |(1 - 2 : ℝ)| ^ (1 / 4 + 1 / 2 : ℝ)) := by
  obtain ⟨Ω, mΩ, P, hP, B₁, B₂, hB₁, hB₂, hind⟩ := exists_indep_twoSidedFBM_half
  have hH₁ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hH₂ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hρ1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨Z, hcont, hmod, _, _, _⟩ :=
    exists_continuous_causal2DFbm hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ1
  refine ⟨Ω, mΩ, P, hP, Z, ⟨B₁, B₂, hB₁, hB₂, hind, hcont, hmod⟩, fun heq ↦ ?_⟩
  rw [covariance_causal2DFbmCont_eq hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ1 hmod 0 1 1 2] at heq
  simp only [↓reduceIte, one_ne_zero, mul_one, rhoCausalMat_offdiag _ _ _ zero_ne_one,
    etaCausalMat_zero_one] at heq
  have hsum : (1 / 4 + 1 / 2 : ℝ) ≠ 1 := by norm_num
  have hflip : eta12Paper (1 / 4) (1 / 2) 1 = -eta12Causal (1 / 4) (1 / 2) 1 :=
    eta12Paper_eq_neg_eta12Causal hsum 1
  have heta_ne : eta12Causal (1 / 4) (1 / 2) 1 ≠ 0 :=
    (eta12Causal_ne_zero_iff hH₁ hH₂ 1).mpr ⟨one_ne_zero, by norm_num⟩
  have hdiff : (1 / 2 : ℝ) *
      (wParam (rho12Causal (1 / 4) (1 / 2) 1) (eta12Causal (1 / 4) (1 / 2) 1)
          (1 / 4 + 1 / 2) 1 * |(1 : ℝ)| ^ (1 / 4 + 1 / 2 : ℝ) +
        wParam (rho12Causal (1 / 4) (1 / 2) 1) (eta12Causal (1 / 4) (1 / 2) 1)
          (1 / 4 + 1 / 2) (-2) * |(2 : ℝ)| ^ (1 / 4 + 1 / 2 : ℝ) -
        wParam (rho12Causal (1 / 4) (1 / 2) 1) (eta12Causal (1 / 4) (1 / 2) 1)
          (1 / 4 + 1 / 2) (1 - 2) * |(1 - 2 : ℝ)| ^ (1 / 4 + 1 / 2 : ℝ)) -
      (1 / 2 : ℝ) *
      (wParam (rho12Causal (1 / 4) (1 / 2) 1) (eta12Paper (1 / 4) (1 / 2) 1)
          (1 / 4 + 1 / 2) 1 * |(1 : ℝ)| ^ (1 / 4 + 1 / 2 : ℝ) +
        wParam (rho12Causal (1 / 4) (1 / 2) 1) (eta12Paper (1 / 4) (1 / 2) 1)
          (1 / 4 + 1 / 2) (-2) * |(2 : ℝ)| ^ (1 / 4 + 1 / 2 : ℝ) -
        wParam (rho12Causal (1 / 4) (1 / 2) 1) (eta12Paper (1 / 4) (1 / 2) 1)
          (1 / 4 + 1 / 2) (1 - 2) * |(1 - 2 : ℝ)| ^ (1 / 4 + 1 / 2 : ℝ)) = 0 :=
    sub_eq_zero.mpr heq
  simp only [wParam_def, hsum, ne_eq, not_false_eq_true, ↓reduceIte, hflip,
    show (1 - 2 : ℝ) = -1 by norm_num, abs_neg, abs_one, Real.one_rpow,
    abs_of_pos (by positivity : (0 : ℝ) < 2),
    Real.sign_of_pos (by positivity : (0 : ℝ) < 1),
    Real.sign_of_neg (by norm_num : (-2 : ℝ) < 0),
    Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)] at hdiff
  have hfac : eta12Causal (1 / 4) (1 / 2) 1 * (2 - (2 : ℝ) ^ (1 / 4 + 1 / 2 : ℝ)) = 0 := by
    linear_combination -hdiff
  have hpow : (2 : ℝ) ^ (1 / 4 + 1 / 2 : ℝ) < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : (1 / 4 + 1 / 2 : ℝ) < 1)
  exact absurd hfac (mul_ne_zero heta_ne (by linarith))

/-- **Erratum 4 (`eq:eta12` at `H₁ + H₂ = 1`)**: at `H₁ = 1/4`, `H₂ = 3/4`, `σ₁ = σ₂ = 1`, `ρ = 1`,
`eta12Paper` totalizes to `0` (`cos(π/2) = 0`), forcing false symmetry whereas genuine causal 2D
fBm satisfies `cov[Z 0 1, Z 1 2; P] ≠ cov[Z 0 2, Z 1 1; P]`. -/
theorem erratum_eta12Paper_sum_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Fin 2 → ℝ → Ω → ℝ),
      let hH₁ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      let hH₂ : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      (∃ (B₁ B₂ : ℝ → Ω → ℝ) (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P)
          (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P),
          IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P ∧
          (∀ j ω, Continuous (Z j · ω)) ∧
          ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ 1 1 1 j t) ∧
      eta12Paper (1 / 4) (3 / 4) 1 = 0 ∧
      cov[Z 0 1, Z 1 2; P] ≠ cov[Z 0 2, Z 1 1; P] := by
  obtain ⟨Ω, mΩ, P, hP, B₁, B₂, hB₁, hB₂, hind⟩ := exists_indep_twoSidedFBM_half
  have hH₁ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hH₂ : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hρ1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨Zc, hcont_c, hmod_c, _, _, _⟩ :=
    exists_continuous_causal2DFbm hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ1
  obtain ⟨Zwb, _, hmod_wb, _, _, _⟩ :=
    exists_continuous_wb2DFbm hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ1
  have hasymm := (crossCov_asymm_and_wb_symm hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ1 hmod_c hmod_wb).2
    one_ne_zero (by norm_num) one_ne_zero one_ne_zero
  exact ⟨Ω, mΩ, P, hP, Zc, ⟨B₁, B₂, hB₁, hB₂, hind, hcont_c, hmod_c⟩,
    eta12Paper_sum_one_eq_zero (by norm_num) 1, hasymm⟩

/-- **Erratum 5 (`eq:rho12` merged causal vs well-balanced)**: for `H₁ = 1/4`, `H₂ = 3/4`, `ρ = 1`,
`cov[Zwb 0 1, Zwb 1 1; P] = rho12WB ≠ rho12Causal`. -/
theorem erratum_rho12_wb_vs_causal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Zwb : Fin 2 → ℝ → Ω → ℝ),
      let hH₁ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      let hH₂ : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      (∃ (B₁ B₂ : ℝ → Ω → ℝ) (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P)
          (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P),
          IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P ∧
          (∀ j ω, Continuous (Zwb j · ω)) ∧
          ∀ j t, Zwb j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ 1 1 1 j t) ∧
      cov[Zwb 0 1, Zwb 1 1; P] = rho12WB (1 / 4) (3 / 4) 1 ∧
      cov[Zwb 0 1, Zwb 1 1; P] ≠ rho12Causal (1 / 4) (3 / 4) 1 := by
  obtain ⟨Ω, mΩ, P, hP, B₁, B₂, hB₁, hB₂, hind⟩ := exists_indep_twoSidedFBM_half
  have hH₁ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hH₂ : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hρ1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨Zc, _, hmod_c, _, _, _⟩ :=
    exists_continuous_causal2DFbm hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ1
  obtain ⟨Zwb, hcont_wb, hmod_wb, _, _, _⟩ :=
    exists_continuous_wb2DFbm hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ1
  have hwb_eq : cov[Zwb 0 1, Zwb 1 1; P] = rho12WB (1 / 4) (3 / 4) 1 := by
    have hv := (unit_time_correlation_eq hB₁ hB₂ hind hH₁ hH₂ zero_lt_one zero_lt_one hρ1
      hmod_c hmod_wb).2
    have hv0 : Var[Zwb 0 1; P] = 1 := by
      simpa using variance_wb2DFbmCont hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ1 hmod_wb 0 1
    have hv1 : Var[Zwb 1 1; P] = 1 := by
      simpa using variance_wb2DFbmCont hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ1 hmod_wb 1 1
    simpa [hv0, hv1] using hv
  have hne : cov[Zwb 0 1, Zwb 1 1; P] ≠ rho12Causal (1 / 4) (3 / 4) 1 := by
    rw [hwb_eq, rho12Causal_eq_rho12WB_mul_cos]
    intro heq
    have hwb_pos : 0 < rho12WB (1 / 4) (3 / 4) 1 := by
      rw [rho12WB_def]
      have hrad : 0 < Real.Gamma (2 * (1 / 4 : ℝ) + 1) * Real.Gamma (2 * (3 / 4 : ℝ) + 1) *
          Real.sin ((1 / 4 : ℝ) * Real.pi) * Real.sin ((3 / 4 : ℝ) * Real.pi) :=
        mul_pos (mul_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num))
          (Real.Gamma_pos_of_pos (by norm_num))) (sin_pi_hurst_pos hH₁)) (sin_pi_hurst_pos hH₂)
      have hden : 0 < Real.Gamma (1 / 4 + 3 / 4 + 1 : ℝ) *
          Real.sin ((1 / 4 + 3 / 4 : ℝ) / 2 * Real.pi) := by
        rw [show (1 / 4 + 3 / 4 : ℝ) / 2 * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two]
        exact mul_pos (Real.Gamma_pos_of_pos (by norm_num)) zero_lt_one
      exact div_pos (mul_pos one_pos (Real.sqrt_pos.mpr hrad)) hden
    have hcos_eq : Real.cos ((3 / 4 - 1 / 4 : ℝ) * Real.pi / 2) = 1 := by
      have h1 : rho12WB (1 / 4) (3 / 4) 1 * (1 - Real.cos ((3 / 4 - 1 / 4 : ℝ) * Real.pi / 2)) =
          0 := by linear_combination heq
      linarith [(mul_eq_zero.mp h1).resolve_left hwb_pos.ne']
    rw [show (3 / 4 - 1 / 4 : ℝ) * Real.pi / 2 = Real.pi / 4 by ring,
      Real.cos_pi_div_four] at hcos_eq
    have hsq := congrArg (· ^ 2) hcos_eq
    rw [div_pow, Real.sq_sqrt zero_le_two] at hsq
    norm_num at hsq
  exact ⟨Ω, mΩ, P, hP, Zwb, ⟨B₁, B₂, hB₁, hB₂, hind, hcont_wb, hmod_wb⟩, hwb_eq, hne⟩

/-- **Erratum 6 (stray outer `ρ_{12}` in Eq. 16 / `thm:causal-inc-cov`)**: for `H₁ = 1/4`,
`H₂ = 3/4`, `σ₁ = σ₂ = 1`, `ρ = 1 / 2`, `δ = 1`, `t = s = 0`, the true increment cross-covariance
is `ρ₁₂` whereas Eq. (16)'s stray outer factor gives `ρ₁₂² ≠ ρ₁₂`. -/
theorem erratum_eq16_stray_rho :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Fin 2 → ℝ → Ω → ℝ),
      let hH₁ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      let hH₂ : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      let ρc := rho12Causal (1 / 4) (3 / 4) (1 / 2)
      let ηc := eta12Causal (1 / 4) (3 / 4) (1 / 2)
      (∃ (B₁ B₂ : ℝ → Ω → ℝ) (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P)
          (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P),
          IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P ∧
          (∀ j ω, Continuous (Z j · ω)) ∧
          ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ 1 1 (1 / 2) j t) ∧
      cov[inc2DFbm Z 1 0 0, inc2DFbm Z 1 1 0; P] = ρc ∧
      cov[inc2DFbm Z 1 0 0, inc2DFbm Z 1 1 0; P] ≠
        (1 * 1 * ρc / 2) *
          (wParam ρc ηc (1 / 4 + 3 / 4) (0 - 0 + 1) * |(0 - 0 + 1 : ℝ)| ^ (1 / 4 + 3 / 4 : ℝ) +
           wParam ρc ηc (1 / 4 + 3 / 4) (0 - 0 - 1) * |(0 - 0 - 1 : ℝ)| ^ (1 / 4 + 3 / 4 : ℝ) -
           2 * (wParam ρc ηc (1 / 4 + 3 / 4) (0 - 0) * |(0 - 0 : ℝ)| ^ (1 / 4 + 3 / 4 : ℝ))) := by
  obtain ⟨Ω, mΩ, P, hP, B₁, B₂, hB₁, hB₂, hind⟩ := exists_indep_twoSidedFBM_half
  have hH₁ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hH₂ : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hρ : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨Z, hcont, hmod, _, _, _⟩ :=
    exists_continuous_causal2DFbm hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ
  have htrue :
      cov[inc2DFbm Z 1 0 0, inc2DFbm Z 1 1 0; P] = rho12Causal (1 / 4) (3 / 4) (1 / 2) := by
    rw [covariance_inc_causal2DFbmCont hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ hmod 1 0 1 0 0]
    simp only [↓reduceIte, one_ne_zero, mul_one, rhoCausalMat_offdiag _ _ _ zero_ne_one,
      etaCausalMat_zero_one, sub_self, zero_add, zero_sub, abs_zero, abs_one, abs_neg,
      show (1 / 4 + 3 / 4 : ℝ) = 1 by norm_num, Real.zero_rpow one_ne_zero,
      Real.rpow_one, wParam_def, ne_eq, not_true_eq_false, Real.log_one]
    ring
  have hbracket :
      wParam (rho12Causal (1 / 4) (3 / 4) (1 / 2)) (eta12Causal (1 / 4) (3 / 4) (1 / 2))
          (1 / 4 + 3 / 4) (0 - 0 + 1) * |(0 - 0 + 1 : ℝ)| ^ (1 / 4 + 3 / 4 : ℝ) +
        wParam (rho12Causal (1 / 4) (3 / 4) (1 / 2)) (eta12Causal (1 / 4) (3 / 4) (1 / 2))
          (1 / 4 + 3 / 4) (0 - 0 - 1) * |(0 - 0 - 1 : ℝ)| ^ (1 / 4 + 3 / 4 : ℝ) -
        2 * (wParam (rho12Causal (1 / 4) (3 / 4) (1 / 2)) (eta12Causal (1 / 4) (3 / 4) (1 / 2))
          (1 / 4 + 3 / 4) (0 - 0) * |(0 - 0 : ℝ)| ^ (1 / 4 + 3 / 4 : ℝ)) =
        2 * rho12Causal (1 / 4) (3 / 4) (1 / 2) := by
    simp only [sub_self, zero_add, zero_sub, abs_zero, abs_one, abs_neg,
      show (1 / 4 + 3 / 4 : ℝ) = 1 by norm_num, Real.zero_rpow one_ne_zero,
      Real.rpow_one, wParam_def, ne_eq, not_true_eq_false, ↓reduceIte, Real.log_one]
    ring
  have hne : cov[inc2DFbm Z 1 0 0, inc2DFbm Z 1 1 0; P] ≠
      (1 * 1 * rho12Causal (1 / 4) (3 / 4) (1 / 2) / 2) *
        (wParam (rho12Causal (1 / 4) (3 / 4) (1 / 2)) (eta12Causal (1 / 4) (3 / 4) (1 / 2))
            (1 / 4 + 3 / 4) (0 - 0 + 1) * |(0 - 0 + 1 : ℝ)| ^ (1 / 4 + 3 / 4 : ℝ) +
         wParam (rho12Causal (1 / 4) (3 / 4) (1 / 2)) (eta12Causal (1 / 4) (3 / 4) (1 / 2))
            (1 / 4 + 3 / 4) (0 - 0 - 1) * |(0 - 0 - 1 : ℝ)| ^ (1 / 4 + 3 / 4 : ℝ) -
         2 * (wParam (rho12Causal (1 / 4) (3 / 4) (1 / 2)) (eta12Causal (1 / 4) (3 / 4) (1 / 2))
            (1 / 4 + 3 / 4) (0 - 0) * |(0 - 0 : ℝ)| ^ (1 / 4 + 3 / 4 : ℝ))) := by
    rw [htrue, hbracket]
    intro heq
    set r := rho12Causal (1 / 4) (3 / 4) (1 / 2)
    have hr_pos : 0 < r := by
      dsimp only [r]; rw [rho12Causal_def]
      have hrad : 0 < Real.Gamma (2 * (1 / 4 : ℝ) + 1) * Real.Gamma (2 * (3 / 4 : ℝ) + 1) *
          Real.sin ((1 / 4 : ℝ) * Real.pi) * Real.sin ((3 / 4 : ℝ) * Real.pi) :=
        mul_pos (mul_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num))
          (Real.Gamma_pos_of_pos (by norm_num))) (sin_pi_hurst_pos hH₁)) (sin_pi_hurst_pos hH₂)
      have hden : 0 < Real.Gamma (1 / 4 + 3 / 4 + 1 : ℝ) *
          Real.sin ((1 / 4 + 3 / 4 : ℝ) / 2 * Real.pi) := by
        rw [show (1 / 4 + 3 / 4 : ℝ) / 2 * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two]
        exact mul_pos (Real.Gamma_pos_of_pos (by norm_num)) zero_lt_one
      have hcos : 0 < Real.cos ((3 / 4 - 1 / 4 : ℝ) * Real.pi / 2) := by
        rw [show (3 / 4 - 1 / 4 : ℝ) * Real.pi / 2 = Real.pi / 4 by ring]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      exact mul_pos (div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hrad)) hden) hcos
    have hsq : r ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := (rho12_sq_le_sq hH₁ hH₂ (1 / 2)).2.1
    have hr1 : r * (1 - r) = 0 := by linear_combination heq
    have h1 : r = 1 := by
      rcases mul_eq_zero.mp hr1 with h0 | h0
      · exact absurd h0 hr_pos.ne'
      · linarith
    rw [h1] at hsq
    norm_num at hsq
  exact ⟨Ω, mΩ, P, hP, Z, ⟨B₁, B₂, hB₁, hB₂, hind, hcont, hmod⟩, htrue, hne⟩

end Papers.arxiv_2509_07537
