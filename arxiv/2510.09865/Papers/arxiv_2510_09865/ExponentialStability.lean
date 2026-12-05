module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fredy Maglorio Sobrado Suárez, Gilson Tumelero, Jackson Luchesi, Marieli Musial Tumelero, and
Santos Richard Wieller Sanguino Bejarano, "Analyticity for Double Wall Carbon Nanotubes Modeled as
Timoshenko Beams with Kelvin-Voigt and Intermediate Damping", arXiv:2510.09865 (v1),
https://arxiv.org/abs/2510.09865v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_09865.WellPosedness
public import PaperLib.Analysis.Semigroups.GearhartPruss

import TauCeti.Analysis.Normed.Operator.Resolvent.LowerBound

/-!
# Uniform Exponential Stability of the Coupled DWCNT System for $(\alpha, \beta) \in [0, 1]^2$

Formalizes Section 4 ("Exponential Decay, for $(\alpha, \beta) \in [0, 1]^2$") of the source paper
for `dwcntOperator p α β` and `dwcntSemigroup p α hα β hβ` on `EnergyPhaseSpace p` under standard
Lean axioms:

1. **Liu–Zheng characterization**: `liu_zheng_exponential_stability_iff`.
2. **Dissipation & velocity bounds**: `dissipation_bound_dwcnt`, `norm_sq_*_le_dwcnt`.
3. **Interlayer (`Lemma 1`)**: `dwcnt_lemma1`, `norm_sq_yMinusU_le_dwcnt`.
4. **Potentials & `Lemma 2`**: `dwcnt_potential_bound_{first,second}`,
   `dwcnt_lemma2_{first,second}`.
5. **Resolvent & stability**: `dwcnt_imag_shift_coercive_bound`, `exists_dwcnt_imag_shift_bound`,
   `imag_mem_resolventSet_and_norm_resolvent_le_dwcnt`, `imag_mem_resolventSet_dwcntOperator`,
   `dwcntSemigroup_isUniformlyExponentiallyStable`,
   `dwcntSemigroup_physical_exponential_stability_witness`.

## Source correspondence

* `NanoarXiv10102025.tex` (`arXiv:2510.09865v1`), Section 4:
  `\label{LiuZExponential}`,
  `\label{Estima02Dexp}`–`\label{Estima05Dexp}`,
  `\label{TDExponential}`.

## Formalization Notes

None in this module; the formalization proves the sharp potential bounds without the paper's
$\varepsilon \|U\|_{\mathcal{H}}^2$ remainder and avoids the proof-only $1 / \lambda$ typo in the
second-tube variational estimate.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_09865

open Filter IntervalLaplacian Set TauCeti.Semigroups Topology
open scoped InnerProductSpace LinearPMap Real

private lemma re_inner_self_c {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

private lemma re_inner_le_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : (⟪x, y⟫_ℂ).re ≤ ‖x‖ * ‖y‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm x y)

private lemma abs_im_inner_le_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : |(⟪x, y⟫_ℂ).im| ≤ ‖x‖ * ‖y‖ :=
  (Complex.abs_im_le_norm _).trans (norm_inner_le_norm x y)

private lemma re_inner_le_mul_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {w ca cb n₁ n₂ : ℝ} (hw : 0 ≤ w) {x y : E}
    (hx : ‖x‖ ≤ ca * n₁) (hy : ‖y‖ ≤ cb * n₂) :
    w * (⟪x, y⟫_ℂ).re ≤ (w * ca * cb) * (n₁ * n₂) :=
  ((mul_le_mul_of_nonneg_left (re_inner_le_norm x y) hw).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul hx hy (norm_nonneg y)
      ((norm_nonneg x).trans hx)) hw)).trans_eq (by ring)

private lemma re_imag_mul_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (lam : ℝ) (x : E) : (((lam : ℂ) * Complex.I) * ⟪x, x⟫_ℂ).re = 0 := by
  rw [Complex.mul_re, (by simpa using inner_self_im (𝕜 := ℂ) x : (⟪x, x⟫_ℂ).im = 0)]; simp

private lemma im_imag_mul_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (lam : ℝ) (x : E) : (((lam : ℂ) * Complex.I) * ⟪x, x⟫_ℂ).im = lam * ‖x‖ ^ 2 := by
  rw [Complex.mul_im, re_inner_self_c,
    (by simpa using inner_self_im (𝕜 := ℂ) x : (⟪x, x⟫_ℂ).im = 0)]; simp

private lemma young_weighted {a b k ε : ℝ} (hε : 0 < ε) :
    k * (a * b) ≤ (ε / 2) * a ^ 2 + (k ^ 2 / (2 * ε)) * b ^ 2 := by
  have hdiv := div_nonneg (sq_nonneg (ε * a - k * b)) (mul_pos zero_lt_two hε).le
  linarith [show (ε * a - k * b) ^ 2 / (2 * ε) =
    (ε / 2) * a ^ 2 + (k ^ 2 / (2 * ε)) * b ^ 2 - k * (a * b) by field_simp [hε.ne']; ring]

private lemma young_quarter {a b k ε : ℝ} (hε : 0 < ε) :
    k * (a * b) ≤ (ε / 4) * a ^ 2 + (k ^ 2 / ε) * b ^ 2 := by
  have hdiv := div_nonneg (sq_nonneg (ε * a - 2 * k * b)) (by positivity : (0 : ℝ) ≤ 4 * ε)
  linarith [show (ε * a - 2 * k * b) ^ 2 / (4 * ε) =
    (ε / 4) * a ^ 2 + (k ^ 2 / ε) * b ^ 2 - k * (a * b) by field_simp [hε.ne']; ring]

private lemma inner_smul_imag_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {z : ℂ} (hz : starRingEnd ℂ z = -z) {x y f : E} (h : z • x = y + f) :
    ⟪x, z • y⟫_ℂ = -(⟪y, y⟫_ℂ + ⟪f, y⟫_ℂ) := by
  have h1 : ⟪z • x, y⟫_ℂ = -z * ⟪x, y⟫_ℂ := by rw [inner_smul_left, hz]
  rw [h, inner_add_left, neg_mul] at h1; rw [inner_smul_right]; exact neg_eq_iff_eq_neg.mp h1.symm

/-! ### 1. Gearhart–Prüss / Liu–Zheng Characterization -/

/-- **Gearhart–Prüss / Liu–Zheng exponential stability characterization**: a complex-linear
$C_0$-contraction semigroup $S(t) = e^{t \mathbb{B}}$ on a complex Hilbert space $\mathcal{H}$ is
uniformly exponentially stable if and only if $i\mathbb{R} \subseteq \rho(\mathbb{B})$ and the
resolvent norm $\|(i\lambda I - \mathbb{B})^{-1}\|$ is uniformly bounded along $\mathbb{R}$. -/
theorem liu_zheng_exponential_stability_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    S.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      (∀ lam : ℝ, (lam : ℂ) * Complex.I ∈
        (S.toStronglyContinuousSemigroup.complexGenerator hS).resolventSet) ∧
      ∃ K : ℝ, ∀ lam : ℝ,
        ‖(S.toStronglyContinuousSemigroup.complexGenerator hS).resolvent
          ((lam : ℂ) * Complex.I)‖ ≤ K :=
  S.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag hS

/-! ### 2. Dissipation and Velocity A Priori Estimates -/

/-- Dissipation bound along imaginary shifts $(i\lambda I - \mathbb{B}) U = F$ for
$\alpha, \beta \in [0, 1]$. -/
theorem dissipation_bound_dwcnt (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ)
    (U : (dwcntOperator p α β).domain) :
    p.γ₁ * ‖dirichletDeriv p ⟨U.1.uDot, dwcntOperator_uDot_mem U⟩ - U.1.vDot‖ ^ 2 +
      p.γ₂ * ‖neumannRpow p (α / 2)
        ⟨U.1.vDot, neumannRpow_domain_le p (by linarith [hα.2])
          (dwcntOperator_vDot_mem U)⟩‖ ^ 2 +
      p.γ₃ * ‖dirichletDeriv p ⟨U.1.yDot, dwcntOperator_yDot_mem U⟩ - U.1.zDot‖ ^ 2 +
      p.γ₄ * ‖neumannRpow p (β / 2)
        ⟨U.1.zDot, neumannRpow_domain_le p (by linarith [hβ.2])
          (dwcntOperator_zDot_mem U)⟩‖ ^ 2 ≤
      ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
        ‖(U : EnergyPhaseSpace p)‖ := by
  set F := ((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U
  have hre : (⟪F, (U : EnergyPhaseSpace p)⟫_ℂ).re =
      -(⟪dwcntOperator p α β U, (U : EnergyPhaseSpace p)⟫_ℂ).re := by
    rw [inner_sub_left, inner_smul_left,
      show starRingEnd ℂ ((lam : ℂ) * Complex.I) = -((lam : ℂ) * Complex.I) by simp,
      neg_mul, Complex.sub_re, Complex.neg_re, re_imag_mul_inner_self, neg_zero, zero_sub]
  have hle := re_inner_le_norm F (U : EnergyPhaseSpace p)
  rw [hre, re_inner_dwcntOperator p hα hβ U] at hle; linarith

private lemma le_of_add4_le {a b c d M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a + b + c + d ≤ M) : a ≤ M ∧ b ≤ M ∧ c ≤ M ∧ d ≤ M :=
  ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma dissipation_components_dwcnt (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ)
    (U : (dwcntOperator p α β).domain) :
    let M := ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) -
      dwcntOperator p α β U‖ * ‖(U : EnergyPhaseSpace p)‖
    p.γ₁ * ‖dirichletDeriv p ⟨U.1.uDot, dwcntOperator_uDot_mem U⟩ - U.1.vDot‖ ^ 2 ≤ M ∧
    p.γ₂ * ‖neumannRpow p (α / 2) ⟨U.1.vDot,
      neumannRpow_domain_le p (by linarith [hα.2]) (dwcntOperator_vDot_mem U)⟩‖ ^ 2 ≤ M ∧
    p.γ₃ * ‖dirichletDeriv p ⟨U.1.yDot, dwcntOperator_yDot_mem U⟩ - U.1.zDot‖ ^ 2 ≤ M ∧
    p.γ₄ * ‖neumannRpow p (β / 2) ⟨U.1.zDot,
      neumannRpow_domain_le p (by linarith [hβ.2]) (dwcntOperator_zDot_mem U)⟩‖ ^ 2 ≤ M :=
  le_of_add4_le (mul_nonneg p.hγ₁.le (sq_nonneg _)) (mul_nonneg p.hγ₂.le (sq_nonneg _))
    (mul_nonneg p.hγ₃.le (sq_nonneg _)) (mul_nonneg p.hγ₄.le (sq_nonneg _))
    (dissipation_bound_dwcnt p hα hβ lam U)

private lemma neumann_vel_sq_le {p : NanotubeCoefficients} {σ γ M₁ M₂ : ℝ}
    (hσ0 : 0 ≤ σ / 2) (hγ : 0 < γ) {w : intervalZeroMeanL2 0 p.l p.hl}
    (hw : w ∈ (neumannRpow p (σ / 2)).domain)
    (hbd : γ * ‖neumannRpow p (σ / 2) ⟨w, hw⟩‖ ^ 2 ≤ M₁ * M₂) :
    ‖w‖ ^ 2 ≤ ((((Real.pi / (p.l - 0)) ^ 2) ^ (0 - σ / 2)) ^ 2 * γ⁻¹) * M₁ * M₂ := by
  have hrpow : ‖neumannRpow p (σ / 2) ⟨w, hw⟩‖ ^ 2 ≤ γ⁻¹ * (M₁ * M₂) :=
    (le_inv_mul_iff₀ hγ).2 hbd
  have h0 := norm_neumannRpow_le_of_le p hσ0 ⟨w, hw⟩; rw [LinearPMap.rpow_zero_apply] at h0
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h0 2; rw [mul_pow] at hsq
  exact hsq.trans <| (mul_le_mul_of_nonneg_left hrpow (sq_nonneg _)).trans_eq (by ring)

private lemma dirichletDeriv_vel_sq_le {p : NanotubeCoefficients} {γ Cw M₁ M₂ : ℝ} (hγ : 0 < γ)
    {d w : intervalZeroMeanL2 0 p.l p.hl} (hdw : γ * ‖d - w‖ ^ 2 ≤ M₁ * M₂)
    (hw : ‖w‖ ^ 2 ≤ Cw * M₁ * M₂) :
    ‖d‖ ^ 2 ≤ (2 * γ⁻¹ + 2 * Cw) * M₁ * M₂ := by
  have hsh : ‖d - w‖ ^ 2 ≤ γ⁻¹ * (M₁ * M₂) := (le_inv_mul_iff₀ hγ).2 hdw
  have htri : ‖d‖ ≤ ‖d - w‖ + ‖w‖ := by simpa only [sub_add_cancel] using norm_add_le (d - w) w
  have h2 : (‖d - w‖ + ‖w‖) ^ 2 ≤ 2 * ‖d - w‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    nlinarith [sq_nonneg (‖d - w‖ - ‖w‖)]
  linarith [(pow_le_pow_left₀ (norm_nonneg _) htri 2).trans h2]

private lemma poincare_dirichlet_sq_le {p : NanotubeCoefficients} {C M₁ M₂ : ℝ}
    (w : (dirichletRpow p (1 / 2)).domain) (hw : ‖dirichletDeriv p w‖ ^ 2 ≤ C * M₁ * M₂) :
    ‖(w : intervalL2 0 p.l)‖ ^ 2 ≤ ((p.l / Real.pi) ^ 2 * C) * M₁ * M₂ := by
  have hp := norm_le_mul_norm_dirichletDeriv1D 0 p.l p.hl w; rw [sub_zero] at hp
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hp 2; rw [mul_pow] at hsq
  exact hsq.trans <| (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans_eq (by ring)

/-- First angular velocity bound $\|\tilde{v}\|^2 \le C \|(i\lambda I - \mathbb{B}) U\| \|U\|$
for $\alpha, \beta \in [0, 1]$. -/
theorem norm_sq_vDot_le_dwcnt (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain),
      ‖U.1.vDot‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ :=
  have := spectralGap_pos p; have := p.hγ₂
  ⟨(((Real.pi / (p.l - 0)) ^ 2) ^ (0 - α / 2)) ^ 2 * p.γ₂⁻¹, by positivity, fun lam U ↦
    neumann_vel_sq_le (by linarith [hα.1]) p.hγ₂
      (neumannRpow_domain_le p (by linarith [hα.2]) (dwcntOperator_vDot_mem U))
      (dissipation_components_dwcnt p hα hβ lam U).2.1⟩

/-- Second angular velocity bound $\|\tilde{z}\|^2 \le C \|(i\lambda I - \mathbb{B}) U\| \|U\|$
for $\alpha, \beta \in [0, 1]$. -/
theorem norm_sq_zDot_le_dwcnt (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain),
      ‖U.1.zDot‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ :=
  have := spectralGap_pos p; have := p.hγ₄
  ⟨(((Real.pi / (p.l - 0)) ^ 2) ^ (0 - β / 2)) ^ 2 * p.γ₄⁻¹, by positivity, fun lam U ↦
    neumann_vel_sq_le (by linarith [hβ.1]) p.hγ₄
      (neumannRpow_domain_le p (by linarith [hβ.2]) (dwcntOperator_zDot_mem U))
      (dissipation_components_dwcnt p hα hβ lam U).2.2.2⟩

/-- First-tube transverse velocity gradient bound
$\|\tilde{u}_x\|^2 \le C \|(i\lambda I - \mathbb{B}) U\| \|U\|$ for $\alpha, \beta \in [0, 1]$. -/
theorem norm_sq_dirichletDeriv_uDot_le_dwcnt (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain),
      ‖dirichletDeriv p ⟨U.1.uDot, dwcntOperator_uDot_mem U⟩‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ := by
  obtain ⟨Cv, _, hv⟩ := norm_sq_vDot_le_dwcnt p hα hβ
  have := p.hγ₁
  exact ⟨2 * p.γ₁⁻¹ + 2 * Cv, by positivity, fun lam U ↦ dirichletDeriv_vel_sq_le p.hγ₁
    (dissipation_components_dwcnt p hα hβ lam U).1 (hv lam U)⟩

/-- First-tube transverse velocity bound
$\|\tilde{u}\|^2 \le C \|(i\lambda I - \mathbb{B}) U\| \|U\|$ for $\alpha, \beta \in [0, 1]$. -/
theorem norm_sq_uDot_le_dwcnt (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain),
      ‖U.1.uDot‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ := by
  obtain ⟨Cdu, hCdu, hdu⟩ := norm_sq_dirichletDeriv_uDot_le_dwcnt p hα hβ
  exact ⟨(p.l / Real.pi) ^ 2 * Cdu, by have := p.hl; positivity, fun lam U ↦
    poincare_dirichlet_sq_le ⟨U.1.uDot, dwcntOperator_uDot_mem U⟩ (hdu lam U)⟩

/-- Second-tube transverse velocity gradient bound
$\|\tilde{y}_x\|^2 \le C \|(i\lambda I - \mathbb{B}) U\| \|U\|$ for $\alpha, \beta \in [0, 1]$. -/
theorem norm_sq_dirichletDeriv_yDot_le_dwcnt (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain),
      ‖dirichletDeriv p ⟨U.1.yDot, dwcntOperator_yDot_mem U⟩‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ := by
  obtain ⟨Cz, _, hz⟩ := norm_sq_zDot_le_dwcnt p hα hβ
  have := p.hγ₃
  exact ⟨2 * p.γ₃⁻¹ + 2 * Cz, by positivity, fun lam U ↦ dirichletDeriv_vel_sq_le p.hγ₃
    (dissipation_components_dwcnt p hα hβ lam U).2.2.1 (hz lam U)⟩

/-- Second-tube transverse velocity bound
$\|\tilde{y}\|^2 \le C \|(i\lambda I - \mathbb{B}) U\| \|U\|$ for $\alpha, \beta \in [0, 1]$. -/
theorem norm_sq_yDot_le_dwcnt (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain),
      ‖U.1.yDot‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ := by
  obtain ⟨Cdy, hCdy, hdy⟩ := norm_sq_dirichletDeriv_yDot_le_dwcnt p hα hβ
  exact ⟨(p.l / Real.pi) ^ 2 * Cdy, by have := p.hl; positivity, fun lam U ↦
    poincare_dirichlet_sq_le ⟨U.1.yDot, dwcntOperator_yDot_mem U⟩ (hdy lam U)⟩

/-! ### 3. Interlayer Displacement Bound (`Lemma 1`) -/

/-- **Lemma 1** of Section 4: for every $\delta > 0$, there exists $C_\delta > 0$ such that
$|\lambda| \|y - u\|^2 \le C_\delta \|(i\lambda I - \mathbb{B}) U\| \|U\|$ whenever
$|\lambda| > \delta$ and $\alpha, \beta \in [0, 1]$. -/
theorem dwcnt_lemma1 (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain), δ < |lam| →
      |lam| * ‖yMinusU p U.1‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ := by
  obtain ⟨Cu, _, huDot⟩ := norm_sq_uDot_le_dwcnt p hα hβ
  obtain ⟨Cy, _, hyDot⟩ := norm_sq_yDot_le_dwcnt p hα hβ
  refine ⟨2 * δ⁻¹ * (Cy + Cu) + 2 * p.m⁻¹, by have := p.hm; positivity, fun lam U hlam ↦ ?_⟩
  set z : ℂ := (lam : ℂ) * Complex.I
  set F := z • (U : EnergyPhaseSpace p) - dwcntOperator p α β U
  have hymu_eq : z • yMinusU p U.1 = (U.1.yDot - U.1.uDot) + yMinusU p F := by
    have hsub : yMinusU p F = z • yMinusU p U.1 - (U.1.yDot - U.1.uDot) := by
      simp only [F, map_sub, map_smul, yMinusU_apply, dwcntOperator_apply_y,
        dwcntOperator_apply_u]
    exact (eq_add_of_sub_eq hsub.symm).trans (add_comm _ _)
  have him : lam * ‖yMinusU p U.1‖ ^ 2 =
      (⟪yMinusU p U.1, U.1.yDot - U.1.uDot⟫_ℂ).im + (⟪yMinusU p U.1, yMinusU p F⟫_ℂ).im := by
    have hpair := congrArg Complex.im (congrArg (inner ℂ (yMinusU p U.1)) hymu_eq)
    rwa [inner_smul_right, im_imag_mul_inner_self, inner_add_right, Complex.add_im] at hpair
  have habs : |lam| * ‖yMinusU p U.1‖ ^ 2 ≤
      ‖yMinusU p U.1‖ * (‖U.1.yDot‖ + ‖U.1.uDot‖) + ‖yMinusU p U.1‖ * ‖yMinusU p F‖ := by
    rw [show |lam| * ‖yMinusU p U.1‖ ^ 2 = |lam * ‖yMinusU p U.1‖ ^ 2| by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖yMinusU p U.1‖)], him]
    exact (abs_add_le _ _).trans <| add_le_add ((abs_im_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))) (abs_im_inner_le_norm _ _)
  have hy1 := young_weighted (k := 1) hδ (a := ‖yMinusU p U.1‖) (b := ‖U.1.yDot‖ + ‖U.1.uDot‖)
  rw [one_mul, one_pow, one_div] at hy1
  have hsum_sq : (‖U.1.yDot‖ + ‖U.1.uDot‖) ^ 2 ≤ 2 * ‖U.1.yDot‖ ^ 2 + 2 * ‖U.1.uDot‖ ^ 2 := by
    nlinarith [sq_nonneg (‖U.1.yDot‖ - ‖U.1.uDot‖)]
  have hvel_sum : ‖U.1.yDot‖ ^ 2 + ‖U.1.uDot‖ ^ 2 ≤
      (Cy + Cu) * (‖F‖ * ‖(U : EnergyPhaseSpace p)‖) := by
    linarith [(hyDot lam U).trans_eq (mul_assoc _ _ _), (huDot lam U).trans_eq (mul_assoc _ _ _)]
  have hy_vel : (2 * δ)⁻¹ * (‖U.1.yDot‖ + ‖U.1.uDot‖) ^ 2 ≤
      δ⁻¹ * (Cy + Cu) * (‖F‖ * ‖(U : EnergyPhaseSpace p)‖) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_sq (inv_nonneg.mpr (mul_pos zero_lt_two hδ).le)
    rw [show (2 * δ)⁻¹ * (2 * ‖U.1.yDot‖ ^ 2 + 2 * ‖U.1.uDot‖ ^ 2) =
      δ⁻¹ * (‖U.1.yDot‖ ^ 2 + ‖U.1.uDot‖ ^ 2) by field_simp [hδ.ne']] at h1
    exact h1.trans <|
      (mul_le_mul_of_nonneg_left hvel_sum (inv_nonneg.mpr hδ.le)).trans_eq (mul_assoc _ _ _).symm
  have hymu_prod : ‖yMinusU p U.1‖ * ‖yMinusU p F‖ ≤
      p.m⁻¹ * (‖F‖ * ‖(U : EnergyPhaseSpace p)‖) :=
    (mul_le_mul (norm_yMinusU_le U.1) (norm_yMinusU_le F) (norm_nonneg _)
      (by positivity)).trans_eq <| by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (inv_nonneg.mpr p.hm.le)]; ring
  linarith [mul_le_mul_of_nonneg_right (by linarith : δ / 2 ≤ |lam| / 2)
    (sq_nonneg ‖yMinusU p U.1‖)]

/-- Corollary of `dwcnt_lemma1`: $\|y - u\|^2 \le C_\delta \|(i\lambda I - \mathbb{B}) U\| \|U\|$
for all $|\lambda| > \delta > 0$. -/
theorem norm_sq_yMinusU_le_dwcnt (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain), δ < |lam| →
      ‖yMinusU p U.1‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ := by
  obtain ⟨C₁, hC₁, hlem1⟩ := dwcnt_lemma1 p hα hβ hδ
  refine ⟨C₁ / δ, div_pos hC₁ hδ, fun lam U hlam ↦ ?_⟩
  have h2 := (mul_le_mul_of_nonneg_right hlam.le (sq_nonneg _)).trans (hlem1 lam U hlam)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith

/-! ### 4. Potential Energy Bounds (`Lemma 2`) -/

private def tubeBoundConst (p : NanotubeCoefficients) (ρ₁ ρ₂ κ b γ₁ γ₂ σ cm : ℝ)
    (cu cv cdu cuDot cvDot cvh CuDot CvDot CduDot Cymu : ℝ) : ℝ :=
  let c₀ : ℝ := (Real.pi / (p.l - 0)) ^ 2
  2 * (ρ₁ * CuDot + ρ₂ * CvDot + 2 * (ρ₁ * cu * cuDot) + 2 * (ρ₂ * cv * cvDot) +
    γ₁ * cdu * cdu + (γ₁ ^ 2 / κ) * CvDot + γ₂ * (c₀ ^ (σ / 2 - 1 / 2) * cvh) ^ 2 +
    ((γ₁ * (p.l / Real.pi)) ^ 2 / b) * CduDot +
    ((|cm| * (p.l / Real.pi)) ^ 2 / κ + (|cm| * (p.l / Real.pi) ^ 2) ^ 2 / b) * Cymu + 1)

private lemma tubeBoundConst_pos (p : NanotubeCoefficients) {ρ₁ ρ₂ κ b γ₁ γ₂ σ cm : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hκ : 0 < κ) (hb : 0 < b) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {cu cv cdu cuDot cvDot cvh CuDot CvDot CduDot Cymu : ℝ}
    (hcu : 0 ≤ cu) (hcv : 0 ≤ cv) (hcdu : 0 ≤ cdu) (hcuDot : 0 ≤ cuDot) (hcvDot : 0 ≤ cvDot)
    (hCuDot : 0 ≤ CuDot) (hCvDot : 0 ≤ CvDot) (hCduDot : 0 ≤ CduDot) (hCymu : 0 ≤ Cymu) :
    0 < tubeBoundConst p ρ₁ ρ₂ κ b γ₁ γ₂ σ cm
      cu cv cdu cuDot cvDot cvh CuDot CvDot CduDot Cymu := by
  have := p.hl; have := spectralGap_pos p; dsimp only [tubeBoundConst]; positivity

private lemma potential_bound_tube {p : NanotubeCoefficients}
    {ρ₁ ρ₂ κ b γ₁ γ₂ σ cm cu cv cdu cuDot cvDot cvh CuDot CvDot CduDot Cymu nU nF : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hκ : 0 < κ) (hb : 0 < b) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hσ : σ / 2 ≤ 1 / 2) (hcvh : 0 ≤ cvh) (hnU : 0 ≤ nU) (hnF : 0 ≤ nF)
    (lam : ℝ) {u Fu : (dirichletRpow p (1 / 2)).domain} {uDot FuDot BuDot : intervalL2 0 p.l}
    {huDot : uDot ∈ (dirichletRpow p (1 / 2)).domain}
    {v Fv : (neumannRpow p (1 / 2)).domain} {vDot FvDot BvDot : intervalZeroMeanL2 0 p.l p.hl}
    {hvDot : vDot ∈ (neumannRpow p (1 / 2)).domain} {ymu : intervalL2 0 p.l}
    (hFu : Fu = ((lam : ℂ) * Complex.I) • u - ⟨uDot, huDot⟩)
    (hFv : Fv = ((lam : ℂ) * Complex.I) • v - ⟨vDot, hvDot⟩)
    (hFuDot : FuDot = ((lam : ℂ) * Complex.I) • uDot - BuDot)
    (hFvDot : FvDot = ((lam : ℂ) * Complex.I) • vDot - BvDot)
    (hBu : (ρ₁ : ℂ) * ⟪(u : intervalL2 0 p.l), BuDot⟫_ℂ =
      -(κ : ℂ) * ⟪dirichletDeriv p u, dirichletDeriv p u - (v : _)⟫_ℂ -
      (γ₁ : ℂ) * ⟪dirichletDeriv p u, dirichletDeriv p ⟨uDot, huDot⟩ - vDot⟫_ℂ +
      (cm : ℂ) * ⟪(u : intervalL2 0 p.l), ymu⟫_ℂ)
    (hBv : (ρ₂ : ℂ) * ⟪(v : intervalZeroMeanL2 0 p.l p.hl), BvDot⟫_ℂ =
      -(b : ℂ) * ⟪neumannRpow p (1 / 2) v, neumannRpow p (1 / 2) v⟫_ℂ -
      (γ₂ : ℂ) * ⟪neumannRpow p (σ / 2) ⟨(v : _), neumannRpow_domain_le p hσ v.2⟩,
        neumannRpow p (σ / 2) ⟨vDot, neumannRpow_domain_le p hσ hvDot⟩⟫_ℂ +
      (κ : ℂ) * ⟪(v : intervalZeroMeanL2 0 p.l p.hl), dirichletDeriv p u - (v : _)⟫_ℂ +
      (γ₁ : ℂ) * ⟪(v : intervalZeroMeanL2 0 p.l p.hl),
        dirichletDeriv p ⟨uDot, huDot⟩ - vDot⟫_ℂ)
    (hu_le : ‖(u : intervalL2 0 p.l)‖ ≤ cu * nU) (hFu_le : ‖(Fu : intervalL2 0 p.l)‖ ≤ cu * nF)
    (hv_le : ‖(v : intervalZeroMeanL2 0 p.l p.hl)‖ ≤ cv * nU)
    (hFv_le : ‖(Fv : intervalZeroMeanL2 0 p.l p.hl)‖ ≤ cv * nF)
    (hdu_le : ‖dirichletDeriv p u‖ ≤ cdu * nU) (hdFu_le : ‖dirichletDeriv p Fu‖ ≤ cdu * nF)
    (huDot_le : ‖uDot‖ ≤ cuDot * nU) (hFuDot_le : ‖FuDot‖ ≤ cuDot * nF)
    (hvDot_le : ‖vDot‖ ≤ cvDot * nU) (hFvDot_le : ‖FvDot‖ ≤ cvDot * nF)
    (hvh_le : ‖neumannRpow p (1 / 2) v‖ ≤ cvh * nU)
    (hFvh_le : ‖neumannRpow p (1 / 2) Fv‖ ≤ cvh * nF)
    (huDot_sq : ‖uDot‖ ^ 2 ≤ CuDot * nF * nU) (hvDot_sq : ‖vDot‖ ^ 2 ≤ CvDot * nF * nU)
    (hduDot_sq : ‖dirichletDeriv p ⟨uDot, huDot⟩‖ ^ 2 ≤ CduDot * nF * nU)
    (hymu_sq : ‖ymu‖ ^ 2 ≤ Cymu * nF * nU) :
    κ * ‖dirichletDeriv p u - (v : intervalZeroMeanL2 0 p.l p.hl)‖ ^ 2 +
      b * ‖neumannRpow p (1 / 2) v‖ ^ 2 ≤
      tubeBoundConst p ρ₁ ρ₂ κ b γ₁ γ₂ σ cm
        cu cv cdu cuDot cvDot cvh CuDot CvDot CduDot Cymu * nF * nU := by
  let z : ℂ := (lam : ℂ) * Complex.I
  have hz_conj : starRingEnd ℂ z = -z := by simp [z]
  have hFu_dom : ⟨uDot, huDot⟩ = z • u - Fu := by rw [hFu]; abel
  have hFv_dom : ⟨vDot, hvDot⟩ = z • v - Fv := by rw [hFv]; abel
  have hFu_val : z • (u : intervalL2 0 p.l) = uDot + (Fu : intervalL2 0 p.l) := by
    have h := congrArg (fun x : (dirichletRpow p (1 / 2)).domain ↦ x.1) hFu_dom
    rw [Submodule.coe_sub, SetLike.val_smul] at h; exact eq_add_of_sub_eq h.symm
  have hFv_val : z • (v : intervalZeroMeanL2 0 p.l p.hl) =
      vDot + (Fv : intervalZeroMeanL2 0 p.l p.hl) := by
    have h := congrArg (fun x : (neumannRpow p (1 / 2)).domain ↦ x.1) hFv_dom
    rw [Submodule.coe_sub, SetLike.val_smul] at h; exact eq_add_of_sub_eq h.symm
  have hFv_rpow : neumannRpow p (σ / 2) ⟨vDot, neumannRpow_domain_le p hσ hvDot⟩ =
      z • neumannRpow p (σ / 2) ⟨(v : _), neumannRpow_domain_le p hσ v.2⟩ -
        neumannRpow p (σ / 2) ⟨(Fv : _), neumannRpow_domain_le p hσ Fv.2⟩ := by
    rw [show (⟨vDot, neumannRpow_domain_le p hσ hvDot⟩ : (neumannRpow p (σ / 2)).domain) =
        z • ⟨(v : _), neumannRpow_domain_le p hσ v.2⟩ -
          ⟨(Fv : _), neumannRpow_domain_le p hσ Fv.2⟩ from Subtype.ext <| by
        rw [Submodule.coe_sub, SetLike.val_smul]; exact eq_sub_of_add_eq hFv_val.symm,
      LinearPMap.map_sub, LinearPMap.map_smul]
  have hdsh_u : ⟪dirichletDeriv p u, dirichletDeriv p ⟨uDot, huDot⟩ - vDot⟫_ℂ =
      z * ⟪dirichletDeriv p u, dirichletDeriv p u⟫_ℂ -
      ⟪dirichletDeriv p u, dirichletDeriv p Fu⟫_ℂ -
      ⟪dirichletDeriv p u - (v : intervalZeroMeanL2 0 p.l p.hl), vDot⟫_ℂ -
      ⟪(v : intervalZeroMeanL2 0 p.l p.hl), vDot⟫_ℂ := by
    rw [inner_sub_right, hFu_dom, map_sub, map_smul, inner_sub_right, inner_smul_right]
    conv_lhs => rhs; rw [show dirichletDeriv p u =
      (dirichletDeriv p u - (v : _)) + (v : _) by abel, inner_add_left]
    ring
  have hre_u := congrArg Complex.re (show (ρ₁ : ℂ) * ⟪(u : intervalL2 0 p.l), FuDot⟫_ℂ =
      (ρ₁ : ℂ) * ⟪(u : intervalL2 0 p.l), z • uDot⟫_ℂ -
      (ρ₁ : ℂ) * ⟪(u : intervalL2 0 p.l), BuDot⟫_ℂ by rw [← mul_sub, ← inner_sub_right, hFuDot])
  rw [inner_smul_imag_eq hz_conj hFu_val, hBu, hdsh_u] at hre_u
  have hre_v := congrArg Complex.re (show
      (ρ₂ : ℂ) * ⟪(v : intervalZeroMeanL2 0 p.l p.hl), FvDot⟫_ℂ =
      (ρ₂ : ℂ) * ⟪(v : intervalZeroMeanL2 0 p.l p.hl), z • vDot⟫_ℂ -
      (ρ₂ : ℂ) * ⟪(v : intervalZeroMeanL2 0 p.l p.hl), BvDot⟫_ℂ by rw [← mul_sub,
        ← inner_sub_right, hFvDot])
  rw [inner_smul_imag_eq hz_conj hFv_val, hBv, hFv_rpow] at hre_v
  simp only [inner_sub_right, inner_smul_right] at hre_v
  have him0 : ∀ x : intervalZeroMeanL2 0 p.l p.hl, (⟪x, x⟫_ℂ).im = 0 := fun x ↦ by
    simpa using inner_self_im (𝕜 := ℂ) x
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero, re_inner_self_c,
    show z.re = 0 from by simp [z], him0] at hre_u hre_v
  have hsh_re : κ * ((⟪dirichletDeriv p u, dirichletDeriv p u - (v : _)⟫_ℂ).re -
      ((⟪(v : intervalZeroMeanL2 0 p.l p.hl), dirichletDeriv p u⟫_ℂ).re -
        ‖(v : intervalZeroMeanL2 0 p.l p.hl)‖ ^ 2)) =
      κ * ‖dirichletDeriv p u - (v : intervalZeroMeanL2 0 p.l p.hl)‖ ^ 2 := by
    rw [← re_inner_self_c (v : intervalZeroMeanL2 0 p.l p.hl), ← Complex.sub_re,
      ← inner_sub_right, ← Complex.sub_re, ← inner_sub_left, re_inner_self_c]
  have hid : κ * ‖dirichletDeriv p u - (v : intervalZeroMeanL2 0 p.l p.hl)‖ ^ 2 +
      b * ‖neumannRpow p (1 / 2) v‖ ^ 2 = ρ₁ * ‖uDot‖ ^ 2 + ρ₂ * ‖vDot‖ ^ 2 +
      ρ₁ * (⟪(u : intervalL2 0 p.l), FuDot⟫_ℂ).re +
      ρ₂ * (⟪(v : intervalZeroMeanL2 0 p.l p.hl), FvDot⟫_ℂ).re +
      ρ₁ * (⟪(Fu : intervalL2 0 p.l), uDot⟫_ℂ).re +
      ρ₂ * (⟪(Fv : intervalZeroMeanL2 0 p.l p.hl), vDot⟫_ℂ).re +
      γ₁ * (⟪dirichletDeriv p u, dirichletDeriv p Fu⟫_ℂ).re +
      γ₁ * (⟪dirichletDeriv p u - (v : intervalZeroMeanL2 0 p.l p.hl), vDot⟫_ℂ).re +
      γ₂ * (⟪neumannRpow p (σ / 2) ⟨(v : _), neumannRpow_domain_le p hσ v.2⟩,
        neumannRpow p (σ / 2) ⟨(Fv : _), neumannRpow_domain_le p hσ Fv.2⟩⟫_ℂ).re +
      γ₁ * (⟪(v : intervalZeroMeanL2 0 p.l p.hl), dirichletDeriv p ⟨uDot, huDot⟩⟫_ℂ).re +
      cm * (⟪(u : intervalL2 0 p.l), ymu⟫_ℂ).re := by linear_combination -hsh_re - hre_u - hre_v
  have hc₀ := spectralGap_pos p
  have hvDot_sq' : ‖vDot‖ ^ 2 ≤ CvDot * (nF * nU) := hvDot_sq.trans_eq (mul_assoc _ _ _)
  have hduDot_sq' : ‖dirichletDeriv p ⟨uDot, huDot⟩‖ ^ 2 ≤ CduDot * (nF * nU) :=
    hduDot_sq.trans_eq (mul_assoc _ _ _)
  have hymu_sq' : ‖ymu‖ ^ 2 ≤ Cymu * (nF * nU) := hymu_sq.trans_eq (mul_assoc _ _ _)
  have h1 : ρ₁ * ‖uDot‖ ^ 2 ≤ (ρ₁ * CuDot) * (nF * nU) :=
    (mul_le_mul_of_nonneg_left (huDot_sq.trans_eq (mul_assoc _ _ _)) hρ₁.le).trans_eq (by ring)
  have h2 : ρ₂ * ‖vDot‖ ^ 2 ≤ (ρ₂ * CvDot) * (nF * nU) :=
    (mul_le_mul_of_nonneg_left hvDot_sq' hρ₂.le).trans_eq (by ring)
  have h3 := re_inner_le_mul_of_norm_le hρ₁.le hu_le hFuDot_le
  have h4 := re_inner_le_mul_of_norm_le hρ₂.le hv_le hFvDot_le
  have h5 := re_inner_le_mul_of_norm_le hρ₁.le hFu_le huDot_le
  have h6 := re_inner_le_mul_of_norm_le hρ₂.le hFv_le hvDot_le
  have h7 := re_inner_le_mul_of_norm_le hγ₁.le hdu_le hdFu_le
  rw [mul_comm nU nF] at h3 h4 h7
  have h8 : γ₁ * (⟪dirichletDeriv p u - (v : intervalZeroMeanL2 0 p.l p.hl), vDot⟫_ℂ).re ≤
      (κ / 4) * ‖dirichletDeriv p u - (v : intervalZeroMeanL2 0 p.l p.hl)‖ ^ 2 +
        ((γ₁ ^ 2 / κ) * CvDot) * (nF * nU) := by
    have hcs := (mul_le_mul_of_nonneg_left
      (re_inner_le_norm (dirichletDeriv p u - (v : intervalZeroMeanL2 0 p.l p.hl)) vDot)
      hγ₁.le).trans (young_quarter (k := γ₁) hκ)
    linarith only [hcs, mul_le_mul_of_nonneg_left hvDot_sq' (div_nonneg (sq_nonneg γ₁) hκ.le)]
  have h9 : γ₂ * (⟪neumannRpow p (σ / 2) ⟨(v : _), neumannRpow_domain_le p hσ v.2⟩,
      neumannRpow p (σ / 2) ⟨(Fv : _), neumannRpow_domain_le p hσ Fv.2⟩⟫_ℂ).re ≤
      (γ₂ * (((Real.pi / (p.l - 0)) ^ 2) ^ (σ / 2 - 1 / 2) * cvh) ^ 2) * (nF * nU) := by
    have hc_nn : 0 ≤ ((Real.pi / (p.l - 0)) ^ 2) ^ (σ / 2 - 1 / 2) := Real.rpow_nonneg hc₀.le _
    have hr_U := (norm_neumannRpow_le_of_le p hσ v).trans (mul_le_mul_of_nonneg_left hvh_le hc_nn)
    have hr_F :=
      (norm_neumannRpow_le_of_le p hσ Fv).trans (mul_le_mul_of_nonneg_left hFvh_le hc_nn)
    exact (mul_le_mul_of_nonneg_left (re_inner_le_norm _ _) hγ₂.le).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul hr_U hr_F (norm_nonneg _)
        (mul_nonneg hc_nn (mul_nonneg hcvh hnU))) hγ₂.le).trans_eq (by ring)
  have h10 : γ₁ * (⟪(v : intervalZeroMeanL2 0 p.l p.hl), dirichletDeriv p ⟨uDot, huDot⟩⟫_ℂ).re ≤
      (b / 4) * ‖neumannRpow p (1 / 2) v‖ ^ 2 +
        (((γ₁ * (p.l / Real.pi)) ^ 2 / b) * CduDot) * (nF * nU) := by
    have hp := norm_le_mul_norm_neumannZeroMeanDeriv1D 0 p.l p.hl v
    rw [sub_zero, norm_neumannZeroMeanDeriv1D] at hp; set k := γ₁ * (p.l / Real.pi)
    have hprod : γ₁ * (⟪(v : intervalZeroMeanL2 0 p.l p.hl),
        dirichletDeriv p ⟨uDot, huDot⟩⟫_ℂ).re ≤
        k * (‖neumannRpow p (1 / 2) v‖ * ‖dirichletDeriv p ⟨uDot, huDot⟩‖) :=
      (mul_le_mul_of_nonneg_left (re_inner_le_norm (v : intervalZeroMeanL2 0 p.l p.hl)
        (dirichletDeriv p ⟨uDot, huDot⟩)) hγ₁.le).trans <|
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
          hγ₁.le).trans_eq (by dsimp only [k]; ring)
    have hcs := hprod.trans (young_quarter (k := k) hb)
    have hm := mul_le_mul_of_nonneg_left hduDot_sq' (div_nonneg (sq_nonneg k) hb.le)
    dsimp only [k] at hcs hm; linarith only [hcs, hm]
  have h11 : cm * (⟪(u : intervalL2 0 p.l), ymu⟫_ℂ).re ≤
      (κ / 4) * ‖dirichletDeriv p u - (v : intervalZeroMeanL2 0 p.l p.hl)‖ ^ 2 +
        (b / 4) * ‖neumannRpow p (1 / 2) v‖ ^ 2 +
        (((|cm| * (p.l / Real.pi)) ^ 2 / κ +
          (|cm| * (p.l / Real.pi) ^ 2) ^ 2 / b) * Cymu) * (nF * nU) := by
    have hpu := norm_le_mul_norm_dirichletDeriv1D 0 p.l p.hl u; rw [sub_zero] at hpu
    have hpv := norm_le_mul_norm_neumannZeroMeanDeriv1D 0 p.l p.hl v
    rw [sub_zero, norm_neumannZeroMeanDeriv1D] at hpv
    have hdu_tri : ‖dirichletDeriv p u‖ ≤
        ‖dirichletDeriv p u - (v : intervalZeroMeanL2 0 p.l p.hl)‖ +
          ‖(v : intervalZeroMeanL2 0 p.l p.hl)‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (dirichletDeriv p u - (v : intervalZeroMeanL2 0 p.l p.hl))
        (v : intervalZeroMeanL2 0 p.l p.hl)
    have hu_poinc : ‖(u : intervalL2 0 p.l)‖ ≤
        (p.l / Real.pi) * ‖dirichletDeriv p u - (v : intervalZeroMeanL2 0 p.l p.hl)‖ +
          (p.l / Real.pi) ^ 2 * ‖neumannRpow p (1 / 2) v‖ :=
      (hpu.trans (mul_le_mul_of_nonneg_left (hdu_tri.trans (add_le_add le_rfl hpv))
        (div_nonneg p.hl.le Real.pi_pos.le))).trans_eq (by ring)
    have hcm_abs : cm * (⟪(u : intervalL2 0 p.l), ymu⟫_ℂ).re ≤
        (|cm| * (p.l / Real.pi)) *
            (‖dirichletDeriv p u - (v : intervalZeroMeanL2 0 p.l p.hl)‖ * ‖ymu‖) +
          (|cm| * (p.l / Real.pi) ^ 2) * (‖neumannRpow p (1 / 2) v‖ * ‖ymu‖) :=
      ((le_abs_self _).trans_eq (abs_mul _ _)).trans <|
        ((mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
          (norm_inner_le_norm (u : intervalL2 0 p.l) ymu)) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu_poinc (norm_nonneg _))
            (abs_nonneg _))).trans_eq (by ring)
    have hy_a := young_quarter (k := |cm| * (p.l / Real.pi)) hκ
      (a := ‖dirichletDeriv p u - (v : intervalZeroMeanL2 0 p.l p.hl)‖) (b := ‖ymu‖)
    have hy_b := young_quarter (k := |cm| * (p.l / Real.pi) ^ 2) hb
      (a := ‖neumannRpow p (1 / 2) v‖) (b := ‖ymu‖)
    have hym_a := mul_le_mul_of_nonneg_left hymu_sq'
      (div_nonneg (sq_nonneg (|cm| * (p.l / Real.pi))) hκ.le)
    have hym_b := mul_le_mul_of_nonneg_left hymu_sq'
      (div_nonneg (sq_nonneg (|cm| * (p.l / Real.pi) ^ 2)) hb.le)
    have hsplit : ((|cm| * (p.l / Real.pi)) ^ 2 / κ + (|cm| * (p.l / Real.pi) ^ 2) ^ 2 / b) *
        Cymu * (nF * nU) = ((|cm| * (p.l / Real.pi)) ^ 2 / κ) * (Cymu * (nF * nU)) +
        ((|cm| * (p.l / Real.pi) ^ 2) ^ 2 / b) * (Cymu * (nF * nU)) := by ring
    linarith only [hcm_abs, hy_a, hy_b, hym_a, hym_b, hsplit]
  have hnn : 0 ≤ nF * nU := mul_nonneg hnF hnU
  rw [mul_assoc _ nF nU]; dsimp only [tubeBoundConst]
  linarith only [hid, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hnn]

/-- Sharp potential-energy bound for the first tube (without $\varepsilon \|U\|^2$ remainder) for
all $|\lambda| > \delta > 0$ and $\alpha, \beta \in [0, 1]$. -/
theorem dwcnt_potential_bound_first (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain), δ < |lam| →
      p.κ₁ * ‖uxMinusV p U.1‖ ^ 2 + p.b₁ * ‖neumannRpow p (1 / 2) U.1.v‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ := by
  obtain ⟨CuDot, hCuDot, huDot_sq⟩ := norm_sq_uDot_le_dwcnt p hα hβ
  obtain ⟨CvDot, hCvDot, hvDot_sq⟩ := norm_sq_vDot_le_dwcnt p hα hβ
  obtain ⟨CduDot, hCduDot, hduDot_sq⟩ := norm_sq_dirichletDeriv_uDot_le_dwcnt p hα hβ
  obtain ⟨Cymu, hCymu, hymu_sq⟩ := norm_sq_yMinusU_le_dwcnt p hα hβ hδ
  let cdu := Real.sqrt p.κ₁⁻¹ + (p.l / Real.pi) * Real.sqrt p.b₁⁻¹
  let cu := (p.l / Real.pi) * cdu; let cv := (p.l / Real.pi) * Real.sqrt p.b₁⁻¹
  have hcdu_nn : 0 ≤ cdu := by dsimp only [cdu]; have := p.hl; positivity
  refine ⟨tubeBoundConst p p.ρ₁ p.ρ₂ p.κ₁ p.b₁ p.γ₁ p.γ₂ α p.m cu cv cdu
      (Real.sqrt p.ρ₁⁻¹) (Real.sqrt p.ρ₂⁻¹) (Real.sqrt p.b₁⁻¹) CuDot CvDot CduDot Cymu,
    tubeBoundConst_pos p p.hρ₁ p.hρ₂ p.hκ₁ p.hb₁ p.hγ₁ p.hγ₂
      (by have := p.hl; dsimp only [cu]; positivity)
      (by have := p.hl; dsimp only [cv]; positivity) hcdu_nn (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) hCuDot.le hCvDot.le hCduDot.le hCymu.le, fun lam U hlam ↦ ?_⟩
  set F := ((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U
  rw [uxMinusV_apply]
  exact potential_bound_tube p.hρ₁ p.hρ₂ p.hκ₁ p.hb₁ p.hγ₁ p.hγ₂ (by linarith [hα.2])
    (Real.sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _) lam (hvDot := dwcntOperator_vDot_mem U)
    (BuDot := (dwcntOperator p α β U).uDot) (BvDot := (dwcntOperator p α β U).vDot)
    (by simp only [F, sub_u, smul_u, dwcntOperator_apply_u])
    (by simp only [F, sub_v, smul_v, dwcntOperator_apply_v])
    (by simp only [F, sub_uDot, smul_uDot]) (by simp only [F, sub_vDot, smul_vDot])
    (by simpa only [uxMinusV_apply] using inner_dwcntOperator_uDot_right U U.1.u)
    (by simpa only [uxMinusV_apply] using inner_dwcntOperator_vDot_right hα.2 U U.1.v)
    (norm_u_le U.1) (norm_u_le F) (norm_v_le U.1) (norm_v_le F)
    (by rw [norm_dirichletDeriv1D]; exact norm_dirichletHalf_u_le U.1)
    (by rw [norm_dirichletDeriv1D]; exact norm_dirichletHalf_u_le F)
    (norm_uDot_le U.1) (norm_uDot_le F) (norm_vDot_le U.1) (norm_vDot_le F)
    (norm_neumannHalf_v_le U.1) (norm_neumannHalf_v_le F)
    (huDot_sq lam U) (hvDot_sq lam U) (hduDot_sq lam U) (hymu_sq lam U hlam)

/-- Sharp potential-energy bound for the second tube (without $\varepsilon \|U\|^2$ remainder) for
all $|\lambda| > \delta > 0$ and $\alpha, \beta \in [0, 1]$. -/
theorem dwcnt_potential_bound_second (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain), δ < |lam| →
      p.κ₂ * ‖yxMinusZ p U.1‖ ^ 2 + p.b₂ * ‖neumannRpow p (1 / 2) U.1.z‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ := by
  obtain ⟨CyDot, hCyDot, hyDot_sq⟩ := norm_sq_yDot_le_dwcnt p hα hβ
  obtain ⟨CzDot, hCzDot, hzDot_sq⟩ := norm_sq_zDot_le_dwcnt p hα hβ
  obtain ⟨CdyDot, hCdyDot, hdyDot_sq⟩ := norm_sq_dirichletDeriv_yDot_le_dwcnt p hα hβ
  obtain ⟨Cymu, hCymu, hymu_sq⟩ := norm_sq_yMinusU_le_dwcnt p hα hβ hδ
  let cdy := Real.sqrt p.κ₂⁻¹ + (p.l / Real.pi) * Real.sqrt p.b₂⁻¹
  let cy := (p.l / Real.pi) * cdy; let cz := (p.l / Real.pi) * Real.sqrt p.b₂⁻¹
  have hcdy_nn : 0 ≤ cdy := by dsimp only [cdy]; have := p.hl; positivity
  refine ⟨tubeBoundConst p p.ρ₃ p.ρ₄ p.κ₂ p.b₂ p.γ₃ p.γ₄ β (-p.m) cy cz cdy
      (Real.sqrt p.ρ₃⁻¹) (Real.sqrt p.ρ₄⁻¹) (Real.sqrt p.b₂⁻¹) CyDot CzDot CdyDot Cymu,
    tubeBoundConst_pos p p.hρ₃ p.hρ₄ p.hκ₂ p.hb₂ p.hγ₃ p.hγ₄
      (by have := p.hl; dsimp only [cy]; positivity)
      (by have := p.hl; dsimp only [cz]; positivity) hcdy_nn (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) hCyDot.le hCzDot.le hCdyDot.le hCymu.le, fun lam U hlam ↦ ?_⟩
  set F := ((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U
  rw [yxMinusZ_apply]
  exact potential_bound_tube p.hρ₃ p.hρ₄ p.hκ₂ p.hb₂ p.hγ₃ p.hγ₄ (by linarith [hβ.2])
    (Real.sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _) lam (hvDot := dwcntOperator_zDot_mem U)
    (BuDot := (dwcntOperator p α β U).yDot) (BvDot := (dwcntOperator p α β U).zDot)
    (by simp only [F, sub_y, smul_y, dwcntOperator_apply_y])
    (by simp only [F, sub_z, smul_z, dwcntOperator_apply_z])
    (by simp only [F, sub_yDot, smul_yDot]) (by simp only [F, sub_zDot, smul_zDot])
    (by have h := inner_dwcntOperator_yDot_right U U.1.y
        rw [yxMinusZ_apply] at h; rw [h, Complex.ofReal_neg]; ring)
    (by simpa only [yxMinusZ_apply] using inner_dwcntOperator_zDot_right hβ.2 U U.1.z)
    (norm_y_le U.1) (norm_y_le F) (norm_z_le U.1) (norm_z_le F)
    (by rw [norm_dirichletDeriv1D]; exact norm_dirichletHalf_y_le U.1)
    (by rw [norm_dirichletDeriv1D]; exact norm_dirichletHalf_y_le F)
    (norm_yDot_le U.1) (norm_yDot_le F) (norm_zDot_le U.1) (norm_zDot_le F)
    (norm_neumannHalf_z_le U.1) (norm_neumannHalf_z_le F)
    (hyDot_sq lam U) (hzDot_sq lam U) (hdyDot_sq lam U) (hymu_sq lam U hlam)

/-- **Lemma 2 (i)** of Section 4: for every $\delta > 0$, there exists $C_\delta > 0$ such that
for all $|\lambda| > \delta$ and every $\varepsilon > 0$,
$\kappa_1 \|u_x - v\|^2 + b_1 \|A_*^{1/2} v\|^2 \le \varepsilon \|U\|^2 +
C_\delta \|F\| \|U\|$. -/
theorem dwcnt_lemma2_first (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain), δ < |lam| →
      ∀ (ε : ℝ), 0 < ε →
        p.κ₁ * ‖uxMinusV p U.1‖ ^ 2 + p.b₁ * ‖neumannRpow p (1 / 2) U.1.v‖ ^ 2 ≤
          ε * ‖(U : EnergyPhaseSpace p)‖ ^ 2 +
            C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
              ‖(U : EnergyPhaseSpace p)‖ := by
  obtain ⟨C, hC, hbd⟩ := dwcnt_potential_bound_first p hα hβ hδ
  exact ⟨C, hC, fun lam U hlam ε hε ↦ by
    linarith [hbd lam U hlam, mul_nonneg hε.le (sq_nonneg ‖(U : EnergyPhaseSpace p)‖)]⟩

/-- **Lemma 2 (ii)** of Section 4: for every $\delta > 0$, there exists $C_\delta > 0$ such that
for all $|\lambda| > \delta$ and every $\varepsilon > 0$,
$\kappa_2 \|y_x - z\|^2 + b_2 \|A_*^{1/2} z\|^2 \le \varepsilon \|U\|^2 +
C_\delta \|F\| \|U\|$. -/
theorem dwcnt_lemma2_second (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain), δ < |lam| →
      ∀ (ε : ℝ), 0 < ε →
        p.κ₂ * ‖yxMinusZ p U.1‖ ^ 2 + p.b₂ * ‖neumannRpow p (1 / 2) U.1.z‖ ^ 2 ≤
          ε * ‖(U : EnergyPhaseSpace p)‖ ^ 2 +
            C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
              ‖(U : EnergyPhaseSpace p)‖ := by
  obtain ⟨C, hC, hbd⟩ := dwcnt_potential_bound_second p hα hβ hδ
  exact ⟨C, hC, fun lam U hlam ε hε ↦ by
    linarith [hbd lam U hlam, mul_nonneg hε.le (sq_nonneg ‖(U : EnergyPhaseSpace p)‖)]⟩

/-! ### 5. Uniform Resolvent Bound and Exponential Stability -/

/-- Coercive imaginary-shift bound $\|U\|_{\mathcal{H}}^2 \le C_\delta \|(i\lambda I - \mathbb{B})
U\|_{\mathcal{H}} \|U\|_{\mathcal{H}}$ for $|\lambda| > \delta > 0$ and
$\alpha, \beta \in [0, 1]$. -/
theorem dwcnt_imag_shift_coercive_bound (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain), δ < |lam| →
      ‖(U : EnergyPhaseSpace p)‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ := by
  obtain ⟨Cu, _, huDot⟩ := norm_sq_uDot_le_dwcnt p hα hβ
  obtain ⟨Cv, _, hvDot⟩ := norm_sq_vDot_le_dwcnt p hα hβ
  obtain ⟨Cy, _, hyDot⟩ := norm_sq_yDot_le_dwcnt p hα hβ
  obtain ⟨Cz, _, hzDot⟩ := norm_sq_zDot_le_dwcnt p hα hβ
  obtain ⟨Cp1, _, hp1⟩ := dwcnt_potential_bound_first p hα hβ hδ
  obtain ⟨Cp2, _, hp2⟩ := dwcnt_potential_bound_second p hα hβ hδ
  obtain ⟨Cymu, _, hymu⟩ := norm_sq_yMinusU_le_dwcnt p hα hβ hδ
  have := p.hρ₁; have := p.hρ₂; have := p.hρ₃; have := p.hρ₄; have := p.hm
  refine ⟨p.ρ₁ * Cu + p.ρ₂ * Cv + p.ρ₃ * Cy + p.ρ₄ * Cz + Cp1 + Cp2 + p.m * Cymu,
    by positivity, fun lam U hlam ↦ ?_⟩
  rw [norm_sq_eq]
  linarith [mul_le_mul_of_nonneg_left (huDot lam U) p.hρ₁.le,
    mul_le_mul_of_nonneg_left (hvDot lam U) p.hρ₂.le,
    mul_le_mul_of_nonneg_left (hyDot lam U) p.hρ₃.le,
    mul_le_mul_of_nonneg_left (hzDot lam U) p.hρ₄.le,
    hp1 lam U hlam, hp2 lam U hlam, mul_le_mul_of_nonneg_left (hymu lam U hlam) p.hm.le]

/-- Uniform imaginary-shift coercive bound across all $\lambda \in \mathbb{R}$ for
$\alpha, \beta \in [0, 1]$, combining `exists_norm_sq_le_dwcntOperator` near $\lambda = 0$ with
`dwcnt_imag_shift_coercive_bound` away from zero. -/
theorem exists_dwcnt_imag_shift_bound (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain),
      ‖(U : EnergyPhaseSpace p)‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ ∧
      ‖(U : EnergyPhaseSpace p)‖ ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ := by
  obtain ⟨C₀, hC₀, hB⟩ := exists_norm_sq_le_dwcntOperator p hα hβ
  let K₀ := Real.sqrt C₀; have hK₀ : 0 < K₀ := Real.sqrt_pos.mpr hC₀
  let δ := (2 * K₀)⁻¹; have hδ : 0 < δ := inv_pos.mpr (mul_pos zero_lt_two hK₀)
  obtain ⟨C₁, hC₁, hfar⟩ := dwcnt_imag_shift_coercive_bound p hα hβ hδ
  refine ⟨max (2 * K₀) C₁, lt_max_of_lt_right hC₁, fun lam U ↦ ?_⟩
  set F := ((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U
  have hlin : ‖(U : EnergyPhaseSpace p)‖ ≤ max (2 * K₀) C₁ * ‖F‖ := by
    by_cases hlam : δ < |lam|
    · rcases (norm_nonneg (U : EnergyPhaseSpace p)).eq_or_lt' with hU0 | hU0
      · rw [hU0]; exact mul_nonneg (le_max_of_le_right hC₁.le) (norm_nonneg _)
      · exact (le_of_mul_le_mul_right (by simpa only [sq] using hfar lam U hlam) hU0).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · have hBU : ‖(U : EnergyPhaseSpace p)‖ ≤ K₀ * ‖dwcntOperator p α β U‖ :=
        le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hK₀.le (norm_nonneg _))
          (by rw [mul_pow, Real.sq_sqrt hC₀.le]; exact hB U)
      have htri : ‖dwcntOperator p α β U‖ ≤ |lam| * ‖(U : EnergyPhaseSpace p)‖ + ‖F‖ := by
        rw [show dwcntOperator p α β U = ((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - F
          from by simp only [F]; abel]
        exact (norm_sub_le _ _).trans_eq <| by
          rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      have hU_near := (hBU.trans <| mul_le_mul_of_nonneg_left (htri.trans <| add_le_add
        (mul_le_mul_of_nonneg_right (le_of_not_gt hlam) (norm_nonneg _)) le_rfl) hK₀.le).trans_eq
        (by rw [mul_add, ← mul_assoc, show K₀ * δ = 1 / 2 by dsimp only [δ]; field_simp])
      exact (by linarith : ‖(U : EnergyPhaseSpace p)‖ ≤ (2 * K₀) * ‖F‖).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  exact ⟨by simpa only [sq] using mul_le_mul_of_nonneg_right hlin (norm_nonneg _), hlin⟩

/-- The entire imaginary axis $i\mathbb{R}$ lies in $\rho(\mathbb{B})$ for all
$\alpha, \beta \in [0, 1]$, with uniformly bounded resolvent norm. -/
theorem imag_mem_resolventSet_and_norm_resolvent_le_dwcnt (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (∀ lam : ℝ, (lam : ℂ) * Complex.I ∈ (dwcntOperator p α β).resolventSet) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ lam : ℝ,
        ‖(dwcntOperator p α β).resolvent ((lam : ℂ) * Complex.I)‖ ≤ K := by
  obtain ⟨C, hC, hbd⟩ := exists_dwcnt_imag_shift_bound p hα hβ
  let U_im : Set ℂ := {z : ℂ | z.re = 0}
  have hconv : Convex ℝ U_im := fun z₁ (h₁ : z₁.re = 0) z₂ (h₂ : z₂.re = 0) a b _ _ _ ↦ by
    change (a • z₁ + b • z₂).re = 0; simp [Complex.real_smul, h₁, h₂]
  have hres_pt (z : ℂ) (hzU : z ∈ U_im) (hz : z ∈ (dwcntOperator p α β).resolventSet) :
      ‖(dwcntOperator p α β).resolvent z‖ ≤ C := by
    have hz_eq : z = (z.im : ℂ) * Complex.I :=
      Complex.ext ((hzU : z.re = 0).trans (by simp)) (by simp)
    have hlow : ∀ x : (dwcntOperator p α β).domain, C⁻¹ * ‖(x : EnergyPhaseSpace p)‖ ≤
        ‖z • (x : EnergyPhaseSpace p) - dwcntOperator p α β x‖ :=
      fun x ↦ by rw [hz_eq, inv_mul_le_iff₀ hC]; exact (hbd z.im x).2
    simpa only [inv_inv] using
      (LinearPMap.isResolventAt_resolvent hz).norm_le_inv (inv_pos.mpr hC) hlow
  have hsub := LinearPMap.subset_resolventSet_of_convex_of_norm_resolvent_le hconv Complex.zero_re
    (zero_mem_resolventSet_dwcntOperator p hα hβ) hres_pt
  exact ⟨fun lam ↦ hsub (by simp [U_im]), C, hC,
    fun lam ↦ hres_pt _ (by simp [U_im]) (hsub (by simp [U_im]))⟩

/-- Imaginary-axis resolvent inclusion $i\mathbb{R} \subseteq \rho(\mathbb{B})$ for all
$\alpha, \beta \in [0, 1]$. -/
theorem imag_mem_resolventSet_dwcntOperator (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ) :
    (lam : ℂ) * Complex.I ∈ (dwcntOperator p α β).resolventSet :=
  (imag_mem_resolventSet_and_norm_resolvent_le_dwcnt p hα hβ).1 lam

/-- **Theorem (`TDExponential`)**: the coupled DWCNT contraction semigroup
`dwcntSemigroup p α hα β hβ` is uniformly exponentially stable for all
$(\alpha, \beta) \in [0, 1]^2$. -/
theorem dwcntSemigroup_isUniformlyExponentiallyStable (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable
      := by
  rw [liu_zheng_exponential_stability_iff (dwcntSemigroup p α hα β hβ)
      (isComplexLinear_dwcntSemigroup p α hα β hβ),
    complexGenerator_dwcntSemigroup p α hα β hβ]
  obtain ⟨hmem, K, _, hK⟩ := imag_mem_resolventSet_and_norm_resolvent_le_dwcnt p hα hβ
  exact ⟨hmem, K, hK⟩

/-- Non-vacuity witness of uniform exponential stability on `NanotubeCoefficients.physical` at
$(\alpha, \beta) = (1/4, 1/4)$ and $(\alpha, \beta) = (1/2, 1/2)$. -/
theorem dwcntSemigroup_physical_exponential_stability_witness :
    let p := NanotubeCoefficients.physical
    (dwcntSemigroup p (1 / 4) (by norm_num) (1 / 4)
        (by norm_num)).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ∧
      (dwcntSemigroup p (1 / 2) (by norm_num) (1 / 2)
        (by norm_num)).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable :=
  ⟨dwcntSemigroup_isUniformlyExponentiallyStable _ (by norm_num) (by norm_num),
    dwcntSemigroup_isUniformlyExponentiallyStable _ (by norm_num) (by norm_num)⟩

end Papers.arxiv_2510_09865
