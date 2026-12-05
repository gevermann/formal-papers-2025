module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong, "A
   Unifying Integral Representation of the Gamma Function and Its Reciprocal", arXiv:2506.12112,
   https://arxiv.org/abs/2506.12112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12112.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Papers.arxiv_2506_12112.Contour
import Papers.arxiv_2506_12112.GaussianMoments
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Main Integral Representations of the Gamma Function and Its Reciprocal

This module synthesizes the right half-plane Gaussian-moment proof (`GaussianMoments`) and the
left half-plane contour integral proof (`Contour`) to establish the global Hansen–Tong integral
representations for $1 / \Gamma(z)$, $\Gamma(z)\sin(\pi z)$, and $\tilde{G}_\sigma(y)$ across
the entire complex plane, together with the reflection formula, Legendre duplication formula for
$\tilde{G}_\sigma$, and asymptotic decay of the integrands along vertical contours.

## Main declarations

* `Papers.arxiv_2506_12112.inv_Gamma_eq_G_div_pi`: global identity
  $\Gamma(z)^{-1} = G_\sigma(z) / \pi$ for all $\sigma > 0$ and $z \in \mathbb{C}$.
* `Papers.arxiv_2506_12112.G_eq_pi_mul_inv_Gamma`, `G_eq_pi_div_Gamma`: equivalent forms
  $G_\sigma(z) = \pi \Gamma(z)^{-1} = \pi / \Gamma(z)$ for all $z \in \mathbb{C}$.
* `Papers.arxiv_2506_12112.G_eq_zero_iff`, `G_ne_zero`: exact characterization of the zeros of
  $G_\sigma$ at the non-positive integers $\{0, -1, -2, \ldots\}$.
* `Papers.arxiv_2506_12112.Gtilde_eq_pi_div_Gamma`: global identity
  $\tilde{G}_\sigma(y) = \pi / \Gamma((y + 1) / 2)$ for all $y \in \mathbb{C}$.
* `Papers.arxiv_2506_12112.gamma_mul_sin_eq_G_one_sub`,
  `tendsto_gamma_mul_sin_eq_G_one_sub`: identity $\Gamma(z)\sin(\pi z) = G_\sigma(1 - z)$ away
  from the poles $z \in \{0, -1, -2, \ldots\}$ and continuous removable-singularity limit across
  all of $\mathbb{C}$.
* `Papers.arxiv_2506_12112.G_reflection`: global reflection formula
  $G_\sigma(z) G_\sigma(1 - z) = \pi \sin(\pi z)$ for all $z \in \mathbb{C}$.
* `Papers.arxiv_2506_12112.Gtilde_eq_cos_mul_Gamma`, `tendsto_Gtilde_eq_cos_mul_Gamma`:
  representation $\tilde{G}_\sigma(y) = \cos(\frac{\pi}{2} y)\,\Gamma(\frac{1 - y}{2})$ away
  from odd positive integers $y \in \{1, 3, 5, \ldots\}$ and continuous limit on all of
  $\mathbb{C}$.
* `Papers.arxiv_2506_12112.Gtilde_duplication`: global duplication identity
  $\tilde{G}_\sigma(y)\tilde{G}_\sigma(y + 1) = \sqrt{\pi}\,2^y \tilde{G}_\sigma(2y + 1)$.
* `Papers.arxiv_2506_12112.tendsto_cpow_mul_exp_half_sq_zero`,
  `tendsto_cpow_mul_exp_half_sq_zero_atBot`: vanishing of
  $(\sigma + i t)^{-y} e^{(\sigma + i t)^2 / 2}$ as $t \to \pm\infty$ for all $y \in \mathbb{C}$.
* `Papers.arxiv_2506_12112.tendsto_G_integrand_zero`,
  `tendsto_G_integrand_zero_atBot`: vanishing of $(\sigma + i t)^{1 - 2z} e^{(\sigma + i t)^2}$
  as $t \to \pm\infty$ for all $z \in \mathbb{C}$.

## Source correspondence

* `RecipGamma.tex`:
  - `\label{Theorem:NewRecipGammaIntegralExp}` and `\label{eq:HansenTong}`:
    `inv_Gamma_eq_G_div_pi`, `G_eq_pi_mul_inv_Gamma`, `G_eq_pi_div_Gamma`, `G_eq_zero_iff`,
    `G_ne_zero`, and `Gtilde_eq_pi_div_Gamma`.
  - `\label{eq:gamma2II(1-z)}`: `gamma_mul_sin_eq_G_one_sub` (away from non-positive integer
    poles) and `tendsto_gamma_mul_sin_eq_G_one_sub` (continuous extension across $\mathbb{C}$).
  - Section 2 reflection formula $G(z)G(1 - z) = \pi\sin(\pi z)$: `G_reflection`.
  - Section 2 $\tilde{G}(y)$ identities: `Gtilde_eq_cos_mul_Gamma`,
    `tendsto_Gtilde_eq_cos_mul_Gamma`, and the duplication formula
    $\tilde{G}(y)\tilde{G}(y + 1) = \sqrt{\pi}\,2^y \tilde{G}(2y + 1)$ (`Gtilde_duplication`).
  - Section 2 decay $w^{-y} e^{w^2 / 2} \to 0$ as $t \to \pm\infty$ (and for $G_\sigma$'s
    integrand): `tendsto_cpow_mul_exp_half_sq_zero`, `tendsto_cpow_mul_exp_half_sq_zero_atBot`,
    `tendsto_G_integrand_zero`, `tendsto_G_integrand_zero_atBot`.

## Formalization Notes

* In `\label{eq:gamma2II(1-z)}`, `RecipGamma.tex` (`arXiv:2506.12112`) states
  $\Gamma(z)\sin(\pi z) = G(1 - z)$ for all $z \in \mathbb{C}$, and in Section 2 similarly states
  $\tilde{G}(y) = \cos(\frac{\pi}{2} y)\,\Gamma(\frac{1 - y}{2})$ for all $y \in \mathbb{C}$. At
  the simple poles $z = -m$ ($m \in \mathbb{N}$) of $\Gamma(z)$ — and correspondingly at the odd
  positive integers $y = 2k + 1$ ($k \in \mathbb{N}$), where $\frac{1 - y}{2} = -k$ — the factor
  $\Gamma$ is undefined (totalized to $0$ in Lean) while $\sin(\pi z)$ or $\cos(\frac{\pi}{2} y)$
  vanishes. The integral $G_\sigma(1 - z)$ (respectively $\tilde{G}_\sigma(y)$) provides the
  continuous removable-singularity extension across all of $\mathbb{C}$
  (`tendsto_gamma_mul_sin_eq_G_one_sub`, `tendsto_Gtilde_eq_cos_mul_Gamma`), while pointwise
  equality holds on the pole-free domains $z \notin -\mathbb{N}$ (`gamma_mul_sin_eq_G_one_sub`)
  and $y \notin 2\mathbb{N} + 1$ (`Gtilde_eq_cos_mul_Gamma`).
-/

public section

namespace Papers.arxiv_2506_12112

open Complex Filter
open scoped Real Topology

/-- Global Hansen–Tong integral representation of the reciprocal gamma function:
for every $\sigma > 0$ and $z \in \mathbb{C}$, $\Gamma(z)^{-1} = G_\sigma(z) / \pi$. -/
theorem inv_Gamma_eq_G_div_pi {σ : ℝ} (hσ : 0 < σ) (z : ℂ) :
    (Complex.Gamma z)⁻¹ = G σ z / (Real.pi : ℂ) := by
  rcases lt_or_ge (1 / 2 : ℝ) z.re with hz | hz
  · exact inv_Gamma_eq_G_div_pi_of_half_lt_re hσ hz
  · exact inv_Gamma_eq_G_div_pi_of_re_le_half hσ hz

/-- Product form of the global Hansen–Tong representation:
for every $\sigma > 0$ and $z \in \mathbb{C}$, $G_\sigma(z) = \pi\,\Gamma(z)^{-1}$. -/
theorem G_eq_pi_mul_inv_Gamma {σ : ℝ} (hσ : 0 < σ) (z : ℂ) :
    G σ z = (Real.pi : ℂ) * (Complex.Gamma z)⁻¹ := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h := inv_Gamma_eq_G_div_pi hσ z
  rw [eq_div_iff hπ] at h
  rw [← h, mul_comm]

/-- Quotient form of the global Hansen–Tong representation:
for every $\sigma > 0$ and $z \in \mathbb{C}$, $G_\sigma(z) = \pi / \Gamma(z)$. -/
theorem G_eq_pi_div_Gamma {σ : ℝ} (hσ : 0 < σ) (z : ℂ) :
    G σ z = (Real.pi : ℂ) / Complex.Gamma z := by
  rw [G_eq_pi_mul_inv_Gamma hσ z, div_eq_mul_inv]

/-- Characterization of the zeros of $G_\sigma$: for $\sigma > 0$ and $z \in \mathbb{C}$,
$G_\sigma(z) = 0$ if and only if $z = -m$ for some $m \in \mathbb{N}$. -/
theorem G_eq_zero_iff {σ : ℝ} (hσ : 0 < σ) (z : ℂ) :
    G σ z = 0 ↔ ∃ m : ℕ, z = -(m : ℂ) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [G_eq_pi_mul_inv_Gamma hσ z, mul_eq_zero, inv_eq_zero, or_iff_right hπ,
    Complex.Gamma_eq_zero_iff]

/-- Non-vanishing of $G_\sigma(z)$ away from the non-positive integers: for $\sigma > 0$ and
$z \notin \{0, -1, -2, \ldots\}$, $G_\sigma(z) \ne 0$. -/
theorem G_ne_zero {σ : ℝ} (hσ : 0 < σ) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    G σ z ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ := (G_eq_zero_iff hσ z).mp h0
  exact hz m hm

/-- Global reciprocal-gamma formula for the reparametrized integral $\tilde{G}_\sigma$:
for every $\sigma > 0$ and $y \in \mathbb{C}$, $\tilde{G}_\sigma(y) = \pi / \Gamma((y + 1) / 2)$. -/
theorem Gtilde_eq_pi_div_Gamma {σ : ℝ} (hσ : 0 < σ) (y : ℂ) :
    Gtilde σ y = (Real.pi : ℂ) / Complex.Gamma ((y + 1) / 2) := by
  rw [Gtilde_eq_G, G_eq_pi_div_Gamma hσ]

/-- Integral representation of $\Gamma(z)\sin(\pi z)$ away from the poles of $\Gamma$:
for $\sigma > 0$ and $z \notin \{0, -1, -2, \ldots\}$, $\Gamma(z)\sin(\pi z) = G_\sigma(1 - z)$. -/
theorem gamma_mul_sin_eq_G_one_sub {σ : ℝ} (hσ : 0 < σ) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Complex.Gamma z * Complex.sin ((Real.pi : ℂ) * z) = G σ (1 - z) := by
  rw [G_eq_pi_div_Gamma hσ (1 - z)]
  by_cases hsin : Complex.sin ((Real.pi : ℂ) * z) = 0
  · rw [hsin, mul_zero]
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hz_eq : z = (k : ℂ) := by
      have hk' : (k : ℂ) * (Real.pi : ℂ) = (Real.pi : ℂ) * z := hk.symm
      rw [mul_comm (k : ℂ) (Real.pi : ℂ)] at hk'
      exact (mul_left_cancel₀ hπ hk').symm
    have hk_pos : 0 < k := by
      by_contra hk_le
      push Not at hk_le
      have hm : z = -(((-k).toNat : ℕ) : ℂ) := by
        have hcast : (((-k).toNat : ℕ) : ℂ) = -(k : ℂ) := by
          exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr hk_le)
        rw [hz_eq, hcast, neg_neg]
      exact hz (-k).toNat hm
    let m : ℕ := (k - 1).toNat
    have hm : 1 - z = -(m : ℂ) := by
      have hm_int : (m : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
      have hm_c : (m : ℂ) = (k : ℂ) - 1 := by exact_mod_cast hm_int
      rw [hz_eq, hm_c]
      ring
    rw [hm, Complex.Gamma_neg_nat_eq_zero, div_zero]
  · have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hrefl := Complex.Gamma_mul_Gamma_one_sub z
    have hG1_ne : Complex.Gamma (1 - z) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hrefl
      exact div_ne_zero hπ hsin hrefl.symm
    rw [eq_div_iff hG1_ne]
    calc
      Complex.Gamma z * Complex.sin ((Real.pi : ℂ) * z) * Complex.Gamma (1 - z)
          = (Complex.Gamma z * Complex.Gamma (1 - z)) * Complex.sin ((Real.pi : ℂ) * z) := by ring
      _ = ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) * Complex.sin ((Real.pi : ℂ) * z) := by
            rw [hrefl]
      _ = (Real.pi : ℂ) := div_mul_cancel₀ _ hsin

private lemma eventually_ne_neg_nat_nhdsWithin (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, ∀ m : ℕ, w ≠ -(m : ℂ) := by
  let N : ℕ := Nat.ceil ‖z‖ + 2
  have hfin : ∀ k : ℕ, ∀ᶠ w in 𝓝[≠] z, ∀ m < k, w ≠ -(m : ℂ) := by
    intro k
    induction k with
    | zero => exact Eventually.of_forall fun _ _ hm ↦ absurd hm (Nat.not_lt_zero _)
    | succ k ih =>
      have hk : ∀ᶠ w in 𝓝[≠] z, w ≠ -(k : ℂ) := by
        by_cases hm : z = -(k : ℂ)
        · exact eventually_nhdsWithin_of_forall fun w hw ↦ hm ▸ hw
        · exact nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hm)
      filter_upwards [ih, hk] with w hw1 hw2 m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact hw1 m hlt
      · exact hw2
  have hball : ∀ᶠ w in 𝓝[≠] z, w ∈ Metric.ball z 1 :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds z one_pos)
  filter_upwards [hball, hfin N] with w hw_ball hw_fin m
  rcases lt_or_ge m N with hm | hm
  · exact hw_fin m hm
  · intro hwm
    have hnorm_w : ‖w‖ < ‖z‖ + 1 := by
      have hdist : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hw_ball
      calc
        ‖w‖ = ‖z + (w - z)‖ := by rw [add_sub_cancel]
        _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
        _ < ‖z‖ + 1 := by linarith
    have hnorm_m : ‖z‖ + 1 ≤ ‖w‖ := by
      have hceil : ‖z‖ ≤ (Nat.ceil ‖z‖ : ℝ) := Nat.le_ceil ‖z‖
      have hm_real : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hN : (Nat.ceil ‖z‖ : ℝ) + 2 = (N : ℝ) := by simp [N]
      have hwm_norm : ‖w‖ = (m : ℝ) := by rw [hwm, norm_neg, Complex.norm_natCast]
      linarith
    exact absurd hnorm_w (not_lt.mpr hnorm_m)

/-- Removable-singularity extension of $\Gamma(w)\sin(\pi w) = G_\sigma(1 - w)$:
for every $\sigma > 0$ and $z \in \mathbb{C}$, $\Gamma(w)\sin(\pi w) \to G_\sigma(1 - z)$ as
$w \to z$ with $w \ne z$. -/
theorem tendsto_gamma_mul_sin_eq_G_one_sub {σ : ℝ} (hσ : 0 < σ) (z : ℂ) :
    Filter.Tendsto (fun w : ℂ ↦ Complex.Gamma w * Complex.sin ((Real.pi : ℂ) * w))
      (𝓝[≠] z) (𝓝 (G σ (1 - z))) := by
  have hcont : Continuous fun w : ℂ ↦ G σ (1 - w) :=
    (differentiable_G hσ).continuous.comp (continuous_const.sub continuous_id)
  have hlim : Tendsto (fun w : ℂ ↦ G σ (1 - w)) (𝓝[≠] z) (𝓝 (G σ (1 - z))) :=
    (hcont.tendsto z).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_neg_nat_nhdsWithin z] with w hw
  exact (gamma_mul_sin_eq_G_one_sub hσ hw).symm

/-- Global reflection formula for $G_\sigma$: for every $\sigma > 0$ and $z \in \mathbb{C}$,
$G_\sigma(z) G_\sigma(1 - z) = \pi \sin(\pi z)$. -/
theorem G_reflection {σ : ℝ} (hσ : 0 < σ) (z : ℂ) :
    G σ z * G σ (1 - z) = (Real.pi : ℂ) * Complex.sin ((Real.pi : ℂ) * z) := by
  rw [G_eq_pi_div_Gamma hσ z, G_eq_pi_div_Gamma hσ (1 - z)]
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  by_cases hsin : Complex.sin ((Real.pi : ℂ) * z) = 0
  · rw [hsin, div_zero] at hrefl
    rw [hsin, mul_zero]
    rcases mul_eq_zero.mp hrefl with h0 | h0
    · rw [h0, div_zero, zero_mul]
    · rw [h0, div_zero, mul_zero]
  · have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [div_mul_div_comm, hrefl]
    field_simp [hπ, hsin]

private lemma sin_pi_div_two_sub_eq_cos (w : ℂ) :
    Complex.sin ((Real.pi : ℂ) / 2 - w) = Complex.cos w := by
  rw [Complex.sin_sub, Complex.sin_pi_div_two, Complex.cos_pi_div_two]
  ring

/-- Cosine–Gamma representation of $\tilde{G}_\sigma$ away from odd positive integers:
for $\sigma > 0$ and $y \notin \{1, 3, 5, \ldots\}$,
$\tilde{G}_\sigma(y) = \cos(\frac{\pi}{2} y)\,\Gamma(\frac{1 - y}{2})$. -/
theorem Gtilde_eq_cos_mul_Gamma {σ : ℝ} (hσ : 0 < σ) {y : ℂ}
    (hy : ∀ k : ℕ, y ≠ (2 * k + 1 : ℂ)) :
    Gtilde σ y = Complex.cos ((Real.pi : ℂ) / 2 * y) * Complex.Gamma ((1 - y) / 2) := by
  have hz : ∀ k : ℕ, (1 - y) / 2 ≠ -(k : ℂ) := by
    intro k hk
    apply hy k
    linear_combination -2 * hk
  have harg : (Real.pi : ℂ) * ((1 - y) / 2) = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) / 2 * y := by
    ring
  have h1z : 1 - (1 - y) / 2 = (y + 1) / 2 := by ring
  calc
    Gtilde σ y = G σ ((y + 1) / 2) := Gtilde_eq_G σ y
    _ = G σ (1 - (1 - y) / 2) := by rw [h1z]
    _ = Complex.Gamma ((1 - y) / 2) * Complex.sin ((Real.pi : ℂ) * ((1 - y) / 2)) :=
          (gamma_mul_sin_eq_G_one_sub hσ hz).symm
    _ = Complex.cos ((Real.pi : ℂ) / 2 * y) * Complex.Gamma ((1 - y) / 2) := by
          rw [harg, sin_pi_div_two_sub_eq_cos, mul_comm]

/-- Continuous extension of $\cos(\frac{\pi}{2} w)\,\Gamma(\frac{1 - w}{2})$ to $\tilde{G}_\sigma$
at every $y \in \mathbb{C}$ (including the odd positive integers $y = 2k + 1$). -/
theorem tendsto_Gtilde_eq_cos_mul_Gamma {σ : ℝ} (hσ : 0 < σ) (y : ℂ) :
    Filter.Tendsto
      (fun w : ℂ ↦ Complex.cos ((Real.pi : ℂ) / 2 * w) * Complex.Gamma ((1 - w) / 2))
      (𝓝[≠] y) (𝓝 (Gtilde σ y)) := by
  let φ : ℂ → ℂ := fun w ↦ (1 - w) / 2
  have hφ_cont : Continuous φ := (continuous_const.sub continuous_id).div_const 2
  have hφ_lim : Tendsto φ (𝓝[≠] y) (𝓝[≠] (φ y)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hφ_cont.tendsto y).mono_left nhdsWithin_le_nhds) ?_
    refine eventually_nhdsWithin_of_forall fun w hw hEq ↦ hw ?_
    rw [Set.mem_singleton_iff] at hEq ⊢
    dsimp only [φ] at hEq
    linear_combination -2 * hEq
  have hcomp := (tendsto_gamma_mul_sin_eq_G_one_sub hσ (φ y)).comp hφ_lim
  have h1y : G σ (1 - φ y) = Gtilde σ y := by
    rw [Gtilde_eq_G]
    congr 1
    dsimp only [φ]
    ring
  rw [h1y] at hcomp
  refine hcomp.congr fun w ↦ ?_
  dsimp only [Function.comp_def, φ]
  have harg : (Real.pi : ℂ) * ((1 - w) / 2) = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) / 2 * w := by
    ring
  rw [harg, sin_pi_div_two_sub_eq_cos, mul_comm]

/-- Legendre duplication identity for $\tilde{G}_\sigma$:
for every $\sigma > 0$ and $y \in \mathbb{C}$,
$\tilde{G}_\sigma(y)\,\tilde{G}_\sigma(y + 1) = \sqrt{\pi}\,2^y \tilde{G}_\sigma(2y + 1)$. -/
theorem Gtilde_duplication {σ : ℝ} (hσ : 0 < σ) (y : ℂ) :
    Gtilde σ y * Gtilde σ (y + 1) =
      (Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ y * Gtilde σ (2 * y + 1) := by
  let s : ℂ := (y + 1) / 2
  have hs1 : s + 1 / 2 = (y + 1 + 1) / 2 := by dsimp [s]; ring
  have hs2 : 2 * s = (2 * y + 1 + 1) / 2 := by dsimp [s]; ring
  have hs3 : 1 - 2 * s = -y := by dsimp [s]; ring
  have hdup := Complex.Gamma_mul_Gamma_add_half s
  rw [hs3] at hdup
  rw [Gtilde_eq_pi_div_Gamma hσ y, Gtilde_eq_pi_div_Gamma hσ (y + 1),
    Gtilde_eq_pi_div_Gamma hσ (2 * y + 1), ← hs1, ← hs2]
  by_cases hG2 : Complex.Gamma (2 * s) = 0
  · rw [hG2, zero_mul, zero_mul] at hdup
    rw [hG2, div_zero, mul_zero]
    rcases mul_eq_zero.mp hdup with h0 | h0
    · rw [h0, div_zero, zero_mul]
    · rw [h0, div_zero, mul_zero]
  · have h2ne : (2 : ℂ) ^ (-y) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (by norm_num)]
      exact Complex.exp_ne_zero _
    have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsqrt_sq : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    have hpow_mul : (2 : ℂ) ^ y * (2 : ℂ) ^ (-y) = 1 := by
      rw [← Complex.cpow_add _ _ (by norm_num), add_neg_cancel, Complex.cpow_zero]
    rw [div_mul_div_comm, hdup]
    calc
      (Real.pi : ℂ) * (Real.pi : ℂ) /
          (Complex.Gamma (2 * s) * (2 : ℂ) ^ (-y) * (Real.sqrt Real.pi : ℂ))
          = ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) * (Real.pi : ℂ) *
              ((2 : ℂ) ^ y * (2 : ℂ) ^ (-y)) /
              (Complex.Gamma (2 * s) * (2 : ℂ) ^ (-y) * (Real.sqrt Real.pi : ℂ)) := by
            rw [hsqrt_sq, hpow_mul, mul_one]
      _ = (Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ y * ((Real.pi : ℂ) / Complex.Gamma (2 * s)) := by
            field_simp [hG2, h2ne, hsqrt_ne]

private lemma tendsto_cpow_mul_exp_mul_sq_zero {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) (s : ℂ)
    {l : Filter ℝ} (hl : Tendsto (fun t : ℝ ↦ |t|) l atTop) :
    Tendsto
      (fun t : ℝ ↦
        ((σ : ℂ) + t * Complex.I) ^ s * Complex.exp ((a : ℂ) * ((σ : ℂ) + t * Complex.I) ^ 2))
      l (𝓝 0) := by
  let K : ℝ := max s.re 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C : ℝ := (σ + 1) ^ K * Real.exp (Real.pi / 2 * |s.im|) * Real.exp (a * σ ^ 2)
  have hC : 0 ≤ C := by positivity
  have hlim : Tendsto (fun t : ℝ ↦ C * (|t| ^ K * Real.exp (-a * |t|))) l (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero K a ha).comp hl).const_mul C
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hl (eventually_ge_atTop (1 : ℝ))] with t ht
  have ht1 : 1 ≤ |t| := ht
  let w : ℂ := (σ : ℂ) + t * Complex.I
  have hw_re : 0 < w.re := by simp [w, hσ]
  have hw_ne : w ≠ 0 := fun h ↦ lt_irrefl (0 : ℝ) (by rwa [h, Complex.zero_re] at hw_re)
  have hw_im : w.im = t := by simp [w]
  have hw_ge_abs : |t| ≤ ‖w‖ := by
    simpa [hw_im] using Complex.abs_im_le_norm w
  have hw_ge_one : 1 ≤ ‖w‖ := ht1.trans hw_ge_abs
  have hw_le : ‖w‖ ≤ (σ + 1) * |t| := by
    have hsplit : ‖w‖ ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le (σ : ℂ) ((t : ℂ) * I)
    have h1 : ‖(σ : ℂ)‖ = σ := by rw [Complex.norm_real, Real.norm_of_nonneg hσ.le]
    have h2 : ‖(t : ℂ) * Complex.I‖ = |t| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [hσ.le, ht1]
  have hpow_norm : ‖w‖ ^ s.re ≤ (σ + 1) ^ K * |t| ^ K := by
    have h1 : ‖w‖ ^ s.re ≤ ‖w‖ ^ K := Real.rpow_le_rpow_of_exponent_le hw_ge_one (le_max_left _ _)
    have h2 : ‖w‖ ^ K ≤ ((σ + 1) * |t|) ^ K := Real.rpow_le_rpow (norm_nonneg w) hw_le hK.le
    rw [Real.mul_rpow (by positivity) (abs_nonneg t)] at h2
    exact h1.trans h2
  have harg : |w.arg| ≤ Real.pi / 2 := (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)).le
  have hexp_arg : Real.exp (-(w.arg * s.im)) ≤ Real.exp (Real.pi / 2 * |s.im|) := by
    refine Real.exp_le_exp.mpr ?_
    calc
      -(w.arg * s.im) ≤ |-(w.arg * s.im)| := le_abs_self _
      _ = |w.arg| * |s.im| := by rw [abs_neg, abs_mul]
      _ ≤ Real.pi / 2 * |s.im| := mul_le_mul_of_nonneg_right harg (abs_nonneg _)
  have hcpow : ‖w ^ s‖ ≤ (σ + 1) ^ K * |t| ^ K * Real.exp (Real.pi / 2 * |s.im|) := by
    rw [Complex.norm_cpow_of_ne_zero hw_ne s, div_eq_mul_inv, ← Real.exp_neg]
    exact mul_le_mul hpow_norm hexp_arg (Real.exp_pos _).le (by positivity)
  have hexp_sq : ‖Complex.exp ((a : ℂ) * w ^ 2)‖ ≤ Real.exp (a * σ ^ 2) * Real.exp (-a * |t|) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hre : ((a : ℂ) * w ^ 2).re = a * (σ ^ 2 - t ^ 2) := by
      simp [w, sq, Complex.mul_re]
    have hsq : |t| ≤ t ^ 2 := by
      rw [← sq_abs]
      nlinarith [ht1]
    rw [hre]
    nlinarith [ha]
  rw [norm_mul]
  calc
    ‖w ^ s‖ * ‖Complex.exp ((a : ℂ) * w ^ 2)‖
        ≤ ((σ + 1) ^ K * |t| ^ K * Real.exp (Real.pi / 2 * |s.im|)) *
            (Real.exp (a * σ ^ 2) * Real.exp (-a * |t|)) :=
          mul_le_mul hcpow hexp_sq (norm_nonneg _) (by positivity)
    _ = C * (|t| ^ K * Real.exp (-a * |t|)) := by dsimp [C]; ring

/-- Vanishing of the half-variance Gaussian integrand along vertical lines as $t \to +\infty$:
for every $\sigma > 0$ and $y \in \mathbb{C}$,
$(\sigma + i t)^{-y} e^{(\sigma + i t)^2 / 2} \to 0$ as $t \to +\infty$. -/
theorem tendsto_cpow_mul_exp_half_sq_zero {σ : ℝ} (hσ : 0 < σ) (y : ℂ) :
    Filter.Tendsto
      (fun t : ℝ ↦
        ((σ : ℂ) + t * Complex.I) ^ (-y) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2))
      Filter.atTop (𝓝 0) := by
  have h := tendsto_cpow_mul_exp_mul_sq_zero (σ := σ) (a := 1 / 2) hσ (by norm_num) (-y)
    (tendsto_abs_atTop_atTop)
  refine h.congr fun t ↦ ?_
  congr 2
  push_cast
  ring

/-- Vanishing of the half-variance Gaussian integrand along vertical lines as $t \to -\infty$:
for every $\sigma > 0$ and $y \in \mathbb{C}$,
$(\sigma + i t)^{-y} e^{(\sigma + i t)^2 / 2} \to 0$ as $t \to -\infty$. -/
theorem tendsto_cpow_mul_exp_half_sq_zero_atBot {σ : ℝ} (hσ : 0 < σ) (y : ℂ) :
    Filter.Tendsto
      (fun t : ℝ ↦
        ((σ : ℂ) + t * Complex.I) ^ (-y) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2))
      Filter.atBot (𝓝 0) := by
  have h := tendsto_cpow_mul_exp_mul_sq_zero (σ := σ) (a := 1 / 2) hσ (by norm_num) (-y)
    (tendsto_abs_atBot_atTop)
  refine h.congr fun t ↦ ?_
  congr 2
  push_cast
  ring

/-- Vanishing of the integrand of $G_\sigma(z)$ along vertical lines as $t \to +\infty$:
for every $\sigma > 0$ and $z \in \mathbb{C}$,
$(\sigma + i t)^{1 - 2z} e^{(\sigma + i t)^2} \to 0$ as $t \to +\infty$. -/
theorem tendsto_G_integrand_zero {σ : ℝ} (hσ : 0 < σ) (z : ℂ) :
    Filter.Tendsto
      (fun t : ℝ ↦
        ((σ : ℂ) + t * Complex.I) ^ (1 - 2 * z) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2))
      Filter.atTop (𝓝 0) := by
  have h := tendsto_cpow_mul_exp_mul_sq_zero (σ := σ) (a := 1) hσ one_pos (1 - 2 * z)
    (tendsto_abs_atTop_atTop)
  refine h.congr fun t ↦ ?_
  simp

/-- Vanishing of the integrand of $G_\sigma(z)$ along vertical lines as $t \to -\infty$:
for every $\sigma > 0$ and $z \in \mathbb{C}$,
$(\sigma + i t)^{1 - 2z} e^{(\sigma + i t)^2} \to 0$ as $t \to -\infty$. -/
theorem tendsto_G_integrand_zero_atBot {σ : ℝ} (hσ : 0 < σ) (z : ℂ) :
    Filter.Tendsto
      (fun t : ℝ ↦
        ((σ : ℂ) + t * Complex.I) ^ (1 - 2 * z) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2))
      Filter.atBot (𝓝 0) := by
  have h := tendsto_cpow_mul_exp_mul_sq_zero (σ := σ) (a := 1) hσ one_pos (1 - 2 * z)
    (tendsto_abs_atBot_atTop)
  refine h.congr fun t ↦ ?_
  simp

end Papers.arxiv_2506_12112
