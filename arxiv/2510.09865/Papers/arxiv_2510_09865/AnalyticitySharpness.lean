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

public import Papers.arxiv_2510_09865.Analyticity
public import Papers.arxiv_2510_09865.ExponentialStability
public import PaperLib.Analysis.SectorialCalculus.ImaginaryResolvent

import PaperLib.Analysis.PDE.IntervalLaplacian.Derivatives
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization

/-!
# Resonant Eigenmode Disproofs and Sharpness of Analyticity for the Coupled DWCNT System

Formalizes high-frequency resonant eigenmode counterexamples on `EnergyPhaseSpace p` under
standard Lean axioms showing that the coupled Double-Wall Carbon Nanotube (DWCNT) contraction
semigroup `dwcntSemigroup p α hα β hβ` fails to be analytic (or bounded analytic) whenever
$\alpha \in [0, 1/2)$ or $\beta \in [0, 1/2)$:

1. **First-tube resonant modes ($\alpha \in [0, 1/2)$, $\beta \in [0, 1]$)**: constructs smooth
   modal states $U_n^{(1)} \in \mathrm{dom}(\mathbb{B})$ at resonant frequencies
   $\lambda_n^{(1)} = \sqrt{b_1 / \rho_2}\,\sigma_n$ with $\|(i\lambda_n^{(1)} I - \mathbb{B})
   U_n^{(1)}\| \le C_F \sigma_n^{2\alpha}$ and $\sqrt{b_1} \le \|U_n^{(1)}\| \le M_U$, refuting
   the first-tube rotational imaginary-shift estimate (`not_dwcnt_lemma9_i_of_lt_half`), proving
   $\limsup_{|\omega|\to\infty} \|\omega R(i\omega, \mathbb{B})\| = \infty$, and establishing
   `not_dwcntSemigroup_isAnalytic_of_lt_half_left` and
   `not_dwcntSemigroup_isBoundedAnalytic_of_lt_half_left`.
2. **Second-tube resonant modes ($\beta \in [0, 1/2)$, $\alpha \in [0, 1]$)**: symmetric
   construction $U_n^{(2)}$ at $\lambda_n^{(2)} = \sqrt{b_2 / \rho_4}\,\sigma_n$, establishing
   `not_dwcnt_lemma9_ii_of_lt_half`, `not_dwcntSemigroup_isAnalytic_of_lt_half_right`, and
   `not_dwcntSemigroup_isBoundedAnalytic_of_lt_half_right`.
3. **Combined failure on $[0, 1]^2 \setminus [1/2, 1]^2$ and physical witnesses**: proves
   `not_dwcntSemigroup_isAnalytic_of_not_mem_half_one` for $\alpha < 1/2 \lor \beta < 1/2$ and
   instantiates `dwcntSemigroup_physical_nonanalytic_witness` on `NanotubeCoefficients.physical`
   at $(1/4, 1/2)$, $(1/2, 1/4)$, and $(1/4, 1/4)$.

## Source correspondence

* `NanoarXiv10102025.tex` (`arXiv:2510.09865v1`), Section 5:
  `\label{LiuZAnalyticity}`, `\label{AnaliticidadeS2}`.

## Formalization Notes

* Section 5 (`\label{Lemma9}` items `(i)`–`(ii)` and `\label{AnaliticidadeS2}`): the source
  claims that the rotational imaginary-shift estimates and analyticity of $S(t) = e^{t\mathbb{B}}$
  hold on the full square $(\alpha, \beta) \in [0, 1]^2$. Both fail whenever $\alpha < 1/2$ or
  $\beta < 1/2$, as witnessed by the resonant mode families constructed in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_09865

open Filter IntervalLaplacian Set TauCeti.Semigroups Topology
open scoped InnerProductSpace LinearPMap NNReal Real

/-! ### 1. Eigenbasis Action, Resolvent, and Shared Resonant Scalar Algebra -/

private lemma intervalFreq_ge_pi_div {l : ℝ} (hl : 0 < l) (n : ℕ) :
    Real.pi / l ≤ intervalFreq 0 l n := by
  rw [intervalFreq_apply, sub_zero]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left Real.pi_pos.le
    (by exact_mod_cast Nat.succ_pos n : (1 : ℝ) ≤ (n + 1 : ℕ))) hl.le

private lemma dirichlet_rpow_mem (p : NanotubeCoefficients) (r : ℝ) (n : ℕ) :
    intervalSineBasis 0 p.l p.hl n ∈ (dirichletRpow p r).domain :=
  LinearPMap.rpow_eigenbasis_mem_domain (isSelfAdjoint_dirichletLaplacian1D 0 p.l p.hl)
    (isNonnegative_dirichletLaplacian1D 0 p.l p.hl) _ (dirichlet_eigenbasis_spec 0 p.l p.hl) r n

private lemma neumann_rpow_mem (p : NanotubeCoefficients) (r : ℝ) (n : ℕ) :
    intervalCosineZeroMeanBasis 0 p.l p.hl n ∈ (neumannRpow p r).domain :=
  LinearPMap.rpow_eigenbasis_mem_domain (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) _
    (neumann_eigenbasis_spec 0 p.l p.hl) r n

private lemma neumann_rpow_smul_es (p : NanotubeCoefficients) (r : ℝ) (n : ℕ) (c : ℂ)
    {x : (neumannRpow p r).domain}
    (hx : (x : intervalZeroMeanL2 0 p.l p.hl) = c • intervalCosineZeroMeanBasis 0 p.l p.hl n) :
    neumannRpow p r x = (c * ((intervalFreq 0 p.l n ^ (2 * r) : ℝ) : ℂ)) •
      intervalCosineZeroMeanBasis 0 p.l p.hl n := by
  rw [show x = c • ⟨intervalCosineZeroMeanBasis 0 p.l p.hl n, neumann_rpow_mem p r n⟩ from
    Subtype.ext hx, LinearPMap.map_smul, LinearPMap.rpow_eigenbasis_apply
    (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) _ (neumann_eigenbasis_spec 0 p.l p.hl),
    intervalEigenvalue_apply, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (intervalFreq_pos p.hl n).le, smul_smul]; simp only [Nat.cast_ofNat]

private lemma dirichletDeriv_smul_e (p : NanotubeCoefficients) (n : ℕ) (c : ℂ)
    {x : (dirichletRpow p (1 / 2)).domain}
    (hx : (x : intervalL2 0 p.l) = c • intervalSineBasis 0 p.l p.hl n) :
    dirichletDeriv p x = (c * (intervalFreq 0 p.l n : ℂ)) •
      intervalCosineZeroMeanBasis 0 p.l p.hl n := by
  rw [show x = c • ⟨intervalSineBasis 0 p.l p.hl n, dirichlet_rpow_mem p (1 / 2) n⟩ from
    Subtype.ext hx, LinearMap.map_smul, dirichletDeriv1D_intervalSineBasis, smul_smul]

private lemma neumannDeriv_smul_es (p : NanotubeCoefficients) (n : ℕ) (c : ℂ)
    {x : (neumannRpow p (1 / 2)).domain}
    (hx : (x : intervalZeroMeanL2 0 p.l p.hl) = c • intervalCosineZeroMeanBasis 0 p.l p.hl n) :
    neumannDeriv p x = -(c * (intervalFreq 0 p.l n : ℂ)) • intervalSineBasis 0 p.l p.hl n := by
  rw [show x = c • ⟨intervalCosineZeroMeanBasis 0 p.l p.hl n, neumann_rpow_mem p (1 / 2) n⟩ from
    Subtype.ext hx, LinearMap.map_smul, neumannZeroMeanDeriv1D_intervalCosineZeroMeanBasis,
    smul_smul, mul_neg, neg_smul]

private lemma dirichletOp_smul_e (p : NanotubeCoefficients) (n : ℕ) (c : ℂ)
    {x : (dirichletOp p).domain}
    (hx : (x : intervalL2 0 p.l) = c • intervalSineBasis 0 p.l p.hl n) :
    dirichletOp p x =
      (c * ((intervalFreq 0 p.l n ^ 2 : ℝ) : ℂ)) • intervalSineBasis 0 p.l p.hl n := by
  rw [show x = c • ⟨intervalSineBasis 0 p.l p.hl n,
    intervalSineBasis_mem_dirichletLaplacian1D_domain 0 p.l p.hl n⟩ from Subtype.ext hx,
    LinearPMap.map_smul, dirichletLaplacian1D_intervalSineBasis, intervalEigenvalue_apply,
    smul_smul]

private lemma neumannOp_smul_es (p : NanotubeCoefficients) (n : ℕ) (c : ℂ)
    {x : (neumannOp p).domain}
    (hx : (x : intervalZeroMeanL2 0 p.l p.hl) = c • intervalCosineZeroMeanBasis 0 p.l p.hl n) :
    neumannOp p x =
      (c * ((intervalFreq 0 p.l n ^ 2 : ℝ) : ℂ)) • intervalCosineZeroMeanBasis 0 p.l p.hl n := by
  rw [show x = c • ⟨intervalCosineZeroMeanBasis 0 p.l p.hl n,
    intervalCosineZeroMeanBasis_mem_neumannZeroMeanLaplacian1D_domain 0 p.l p.hl n⟩ from
    Subtype.ext hx, LinearPMap.map_smul, neumannZeroMeanLaplacian1D_intervalCosineZeroMeanBasis,
    intervalEigenvalue_apply, smul_smul]

private lemma resolvent_apply_smul_sub (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ)
    (U : (dwcntOperator p α β).domain) :
    (dwcntOperator p α β).resolvent ((lam : ℂ) * Complex.I)
      (((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U) = U :=
  (LinearPMap.isResolventAt_iff_surjective_and_apply_smul_sub.mp
    (LinearPMap.isResolventAt_resolvent
      (imag_mem_resolventSet_dwcntOperator p hα hβ lam))).2 U

private def modeFreq (l b ρ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (b / ρ) * intervalFreq 0 l n

private lemma modeFreq_pos {l b ρ : ℝ} (hl : 0 < l) (hb : 0 < b) (hρ : 0 < ρ) (n : ℕ) :
    0 < modeFreq l b ρ n :=
  mul_pos (Real.sqrt_pos.mpr (div_pos hb hρ)) (intervalFreq_pos hl n)

private def modeDenom (l m b κ ρ₁ ρ₂ γ₁ : ℝ) (n : ℕ) : ℂ :=
  ((intervalFreq 0 l n ^ 2 : ℝ) : ℂ) *
      ((κ : ℂ) + Complex.I * (modeFreq l b ρ₂ n : ℂ) * (γ₁ : ℂ)) +
    ((m - ρ₁ * modeFreq l b ρ₂ n ^ 2 : ℝ) : ℂ)

private lemma norm_modeDenom_ge (l m b κ ρ₁ ρ₂ γ₁ : ℝ) (n : ℕ) :
    Real.sqrt (b / ρ₂) * γ₁ * intervalFreq 0 l n ^ 3 ≤
      ‖modeDenom l m b κ ρ₁ ρ₂ γ₁ n‖ :=
  ((Complex.abs_im_le_norm (modeDenom l m b κ ρ₁ ρ₂ γ₁ n)).trans' (le_abs_self _)).trans_eq' (by
    simp only [modeDenom, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      add_zero, one_mul, zero_add, modeFreq]; ring)

private lemma modeDenom_ne_zero {l m b κ ρ₁ ρ₂ γ₁ : ℝ} (hl : 0 < l) (hb : 0 < b)
    (hρ₂ : 0 < ρ₂) (hγ₁ : 0 < γ₁) (n : ℕ) : modeDenom l m b κ ρ₁ ρ₂ γ₁ n ≠ 0 := by
  have hσ := intervalFreq_pos hl n
  exact norm_pos_iff.mp <| (by positivity : 0 < Real.sqrt (b / ρ₂) * γ₁ *
    intervalFreq 0 l n ^ 3).trans_le (norm_modeDenom_ge l m b κ ρ₁ ρ₂ γ₁ n)

private def modeCoeff (l m b κ ρ₁ ρ₂ γ₁ : ℝ) (n : ℕ) : ℂ :=
  ((κ : ℂ) + Complex.I * (modeFreq l b ρ₂ n : ℂ) * (γ₁ : ℂ)) /
    modeDenom l m b κ ρ₁ ρ₂ γ₁ n

private lemma norm_kelvin_voigt_le {l b κ ρ₂ γ₁ : ℝ} (hl : 0 < l) (hb : 0 < b)
    (hκ : 0 < κ) (hρ₂ : 0 < ρ₂) (hγ₁ : 0 < γ₁) (n : ℕ) :
    ‖(κ : ℂ) + Complex.I * (modeFreq l b ρ₂ n : ℂ) * (γ₁ : ℂ)‖ ≤
      (κ * (l / Real.pi) + γ₁ * Real.sqrt (b / ρ₂)) * intervalFreq 0 l n := by
  have hone : 1 ≤ (l / Real.pi) * intervalFreq 0 l n := (mul_le_mul_of_nonneg_left
    (intervalFreq_ge_pi_div hl n) (by positivity)).trans_eq' (by field_simp)
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_of_nonneg hκ.le, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_of_nonneg (modeFreq_pos hl hb hρ₂ n).le, Complex.norm_of_nonneg hγ₁.le]
  dsimp only [modeFreq]
  nlinarith [le_mul_of_one_le_right hκ.le hone]

private lemma norm_modeCoeff_le {l m b κ ρ₁ ρ₂ γ₁ : ℝ} (hl : 0 < l) (hb : 0 < b)
    (hκ : 0 < κ) (hρ₂ : 0 < ρ₂) (hγ₁ : 0 < γ₁) :
    ∃ C_a > 0, ∀ n : ℕ, ‖modeCoeff l m b κ ρ₁ ρ₂ γ₁ n‖ ≤ C_a / intervalFreq 0 l n ^ 2 := by
  let C_a := (κ * (l / Real.pi) + γ₁ * Real.sqrt (b / ρ₂)) / (Real.sqrt (b / ρ₂) * γ₁)
  refine ⟨C_a, by positivity, fun n ↦ ?_⟩
  have hσ_pos := intervalFreq_pos hl n
  rw [modeCoeff, norm_div]
  exact (div_le_div₀ (by positivity) (norm_kelvin_voigt_le hl hb hκ hρ₂ hγ₁ n)
    (mul_pos (by positivity) (pow_pos hσ_pos 3))
    (norm_modeDenom_ge l m b κ ρ₁ ρ₂ γ₁ n)).trans_eq
    (by dsimp only [C_a]; field_simp [hσ_pos.ne'])

private def modeOutCoeff (l m b κ ρ₁ ρ₂ γ₁ γ₂ α : ℝ) (n : ℕ) : ℂ :=
  let σ := intervalFreq 0 l n
  let lam := modeFreq l b ρ₂ n
  (ρ₂ : ℂ)⁻¹ * (Complex.I * (γ₂ : ℂ) * (lam : ℂ) * ((σ ^ (2 * α - 1) : ℝ) : ℂ) -
    ((κ : ℂ) + Complex.I * (lam : ℂ) * (γ₁ : ℂ)) *
      (modeCoeff l m b κ ρ₁ ρ₂ γ₁ n * (σ : ℂ) - (σ : ℂ)⁻¹))

private lemma mode_uDot_algebra {l m b κ ρ₁ ρ₂ γ₁ : ℝ} (hl : 0 < l) (hb : 0 < b)
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hγ₁ : 0 < γ₁) (n : ℕ) :
    let σ := intervalFreq 0 l n
    let lam := modeFreq l b ρ₂ n
    let a := modeCoeff l m b κ ρ₁ ρ₂ γ₁ n
    (Complex.I * (lam : ℂ)) * (Complex.I * (lam : ℂ) * a) -
      (ρ₁ : ℂ)⁻¹ * (-((κ : ℂ) * (a * ((σ ^ 2 : ℝ) : ℂ))) -
        (κ : ℂ) * (-((σ : ℂ)⁻¹ * (σ : ℂ))) - (m : ℂ) * a -
        (γ₁ : ℂ) * ((Complex.I * (lam : ℂ) * a) * ((σ ^ 2 : ℝ) : ℂ)) -
        (γ₁ : ℂ) * (-(Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹ * (σ : ℂ)))) = 0 := by
  intro σ lam a
  have hdn : modeDenom l m b κ ρ₁ ρ₂ γ₁ n ≠ 0 := modeDenom_ne_zero hl hb hρ₂ hγ₁ n
  have hda : modeDenom l m b κ ρ₁ ρ₂ γ₁ n * a =
      (κ : ℂ) + Complex.I * (lam : ℂ) * (γ₁ : ℂ) := mul_div_cancel₀ _ hdn
  have hσc : (σ : ℂ)⁻¹ * (σ : ℂ) = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (intervalFreq_pos hl n).ne')
  rw [show (σ : ℂ)⁻¹ * (σ : ℂ) = 1 from hσc,
    show Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹ * (σ : ℂ) = Complex.I * (lam : ℂ) * 1 by
      rw [mul_assoc, hσc]]
  dsimp only [modeDenom, lam, σ] at hda ⊢
  push_cast at hda ⊢
  field_simp [Complex.ofReal_ne_zero.mpr hρ₁.ne']
  linear_combination hda + (ρ₁ : ℂ) * a * (modeFreq l b ρ₂ n : ℂ) ^ 2 * Complex.I_sq

private lemma mode_vDot_algebra {l m b κ ρ₁ ρ₂ γ₁ γ₂ α : ℝ} (hl : 0 < l) (hb : 0 < b)
    (hρ₂ : 0 < ρ₂) (n : ℕ) :
    let σ := intervalFreq 0 l n
    let lam := modeFreq l b ρ₂ n
    let a := modeCoeff l m b κ ρ₁ ρ₂ γ₁ n
    (Complex.I * (lam : ℂ)) * (Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹) -
      (ρ₂ : ℂ)⁻¹ * (-(b : ℂ) * ((σ : ℂ)⁻¹ * ((σ ^ 2 : ℝ) : ℂ)) +
        (κ : ℂ) * (a * (σ : ℂ) - (σ : ℂ)⁻¹) +
        (γ₁ : ℂ) * (Complex.I * (lam : ℂ) * a * (σ : ℂ) -
          Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹) -
        (γ₂ : ℂ) * (Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹ * ((σ ^ (2 * α) : ℝ) : ℂ))) =
      modeOutCoeff l m b κ ρ₁ ρ₂ γ₁ γ₂ α n := by
  intro σ lam a
  have hσ_pos := intervalFreq_pos hl n
  have hσc : (σ : ℂ)⁻¹ * (σ : ℂ) = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne')
  have h2 : (lam : ℂ) ^ 2 * (σ : ℂ)⁻¹ = (ρ₂ : ℂ)⁻¹ * ((b : ℂ) * (σ : ℂ)) := by
    have hsq : ρ₂ * lam ^ 2 = b * σ ^ 2 := by
      dsimp only [lam, σ, modeFreq]
      rw [mul_pow, Real.sq_sqrt (div_nonneg hb.le hρ₂.le)]; field_simp [hρ₂.ne']
    exact_mod_cast (by dsimp only [σ] at hsq ⊢; field_simp [hρ₂.ne', hσ_pos.ne']; linarith :
      lam ^ 2 * σ⁻¹ = ρ₂⁻¹ * (b * σ))
  have hpow : σ⁻¹ * σ ^ (2 * α) = σ ^ (2 * α - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hσ_pos]; congr 1; ring
  have hpow_c : Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹ * ((σ ^ (2 * α) : ℝ) : ℂ) =
      Complex.I * (lam : ℂ) * ((σ ^ (2 * α - 1) : ℝ) : ℂ) := by
    rw [mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hpow]
  have hsq_c : (σ : ℂ)⁻¹ * ((σ ^ 2 : ℝ) : ℂ) = (σ : ℂ) := by
    push_cast; rw [sq, ← mul_assoc, hσc, one_mul]
  rw [hpow_c, hsq_c]
  dsimp only [modeOutCoeff, lam, σ]
  linear_combination ((modeFreq l b ρ₂ n : ℂ) ^ 2 * (intervalFreq 0 l n : ℂ)⁻¹) *
    Complex.I_sq - h2

private lemma mode_scalar_bounds {l m b κ ρ₁ ρ₂ ρ₃ γ₁ γ₂ α : ℝ} (hl : 0 < l) (hm : 0 < m)
    (hb : 0 < b) (hκ : 0 < κ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hρ₃ : 0 < ρ₃) (hγ₁ : 0 < γ₁)
    (hγ₂ : 0 < γ₂) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (C_F M_U : ℝ), 0 < C_F ∧ 0 < M_U ∧ ∀ n : ℕ,
      let σ := intervalFreq 0 l n
      let lam := modeFreq l b ρ₂ n
      let a := modeCoeff l m b κ ρ₁ ρ₂ γ₁ n
      let c := modeOutCoeff l m b κ ρ₁ ρ₂ γ₁ γ₂ α n
      Real.sqrt (ρ₂ * ‖c‖ ^ 2 + ρ₃ * ((m / ρ₃) * ‖a‖) ^ 2) ≤ C_F * σ ^ (2 * α) ∧
      Real.sqrt b ≤ Real.sqrt (ρ₁ * ‖Complex.I * (lam : ℂ) * a‖ ^ 2 +
        ρ₂ * ‖Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹‖ ^ 2 +
        κ * ‖a * (σ : ℂ) - (σ : ℂ)⁻¹‖ ^ 2 + m * ‖a‖ ^ 2 + b * 1 ^ 2) ∧
      Real.sqrt (ρ₁ * ‖Complex.I * (lam : ℂ) * a‖ ^ 2 +
        ρ₂ * ‖Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹‖ ^ 2 +
        κ * ‖a * (σ : ℂ) - (σ : ℂ)⁻¹‖ ^ 2 + m * ‖a‖ ^ 2 + b * 1 ^ 2) ≤ M_U := by
  obtain ⟨C_a, hC_a, ha_bd⟩ := norm_modeCoeff_le hl hb hκ hρ₂ hγ₁
  let A₁ := ρ₂⁻¹ * (γ₂ * Real.sqrt (b / ρ₂))
  let A₀ := ρ₂⁻¹ * (κ * (l / Real.pi) + γ₁ * Real.sqrt (b / ρ₂)) * (C_a + 1)
  let B₀ := Real.sqrt ρ₂ * A₀ + Real.sqrt ρ₃ * ((m / ρ₃) * (C_a * (l / Real.pi) ^ 2))
  let C_F := Real.sqrt ρ₂ * A₁ + B₀ * (Real.pi / l) ^ (-(2 * α))
  let M_sq := ρ₁ * (Real.sqrt (b / ρ₂) * C_a * (l / Real.pi)) ^ 2 +
    ρ₂ * Real.sqrt (b / ρ₂) ^ 2 + κ * ((C_a + 1) * (l / Real.pi)) ^ 2 +
    m * (C_a * (l / Real.pi) ^ 2) ^ 2 + b * 1 ^ 2
  have hB₀ : 0 < B₀ := by positivity
  have hC_F : 0 < C_F := add_pos (by positivity)
    (mul_pos hB₀ (Real.rpow_pos_of_pos (div_pos Real.pi_pos hl) _))
  have hM_sq : 0 < M_sq := by positivity
  refine ⟨C_F, Real.sqrt M_sq, hC_F, Real.sqrt_pos.mpr hM_sq, fun n ↦ ?_⟩
  set σ := intervalFreq 0 l n; set lam := modeFreq l b ρ₂ n
  set a := modeCoeff l m b κ ρ₁ ρ₂ γ₁ n; set c := modeOutCoeff l m b κ ρ₁ ρ₂ γ₁ γ₂ α n
  have hσ_pos := intervalFreq_pos hl n; have hlam_pos := modeFreq_pos hl hb hρ₂ n
  have hσ_inv : σ⁻¹ ≤ l / Real.pi := by
    have h1 := inv_anti₀ (div_pos Real.pi_pos hl) (intervalFreq_ge_pi_div hl n)
    rwa [inv_div] at h1
  have ha_sq : ‖a‖ ≤ C_a * (l / Real.pi) ^ 2 := by
    refine (ha_bd n).trans ?_
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hσ_pos.le) hσ_inv 2)
      hC_a.le
  have hdiff : ‖a * (σ : ℂ) - (σ : ℂ)⁻¹‖ ≤ (C_a + 1) * σ⁻¹ := by
    have ha1 : ‖a‖ * σ ≤ C_a * σ⁻¹ := (mul_le_mul_of_nonneg_right (ha_bd n)
      hσ_pos.le).trans_eq (by dsimp only [σ]; field_simp [hσ_pos.ne'])
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_of_nonneg hσ_pos.le, norm_inv, Complex.norm_of_nonneg hσ_pos.le]
    linarith
  have hc_bound : ‖c‖ ≤ A₁ * σ ^ (2 * α) + A₀ := by
    have h1 : ‖Complex.I * (γ₂ : ℂ) * (lam : ℂ) * ((σ ^ (2 * α - 1) : ℝ) : ℂ)‖ =
        γ₂ * Real.sqrt (b / ρ₂) * σ ^ (2 * α) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hγ₂.le,
        Complex.norm_of_nonneg hlam_pos.le, Complex.norm_of_nonneg (Real.rpow_nonneg hσ_pos.le _)]
      dsimp only [lam, modeFreq]; rw [mul_assoc, mul_assoc, show σ * σ ^ (2 * α - 1) =
        σ ^ (2 * α) by nth_rw 1 [← Real.rpow_one σ]; rw [← Real.rpow_add hσ_pos]; congr 1; ring]
      ring
    have h2 : ‖((κ : ℂ) + Complex.I * (lam : ℂ) * (γ₁ : ℂ)) * (a * (σ : ℂ) - (σ : ℂ)⁻¹)‖ ≤
        (κ * (l / Real.pi) + γ₁ * Real.sqrt (b / ρ₂)) * (C_a + 1) := by
      rw [norm_mul]; exact (mul_le_mul (norm_kelvin_voigt_le hl hb hκ hρ₂ hγ₁ n) hdiff
        (norm_nonneg _) (by positivity)).trans_eq
        (by rw [mul_mul_mul_comm, mul_inv_cancel₀ hσ_pos.ne', mul_one])
    dsimp only [c, modeOutCoeff]; rw [norm_mul, norm_inv, Complex.norm_of_nonneg hρ₂.le]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1.le h2))
      (inv_nonneg.mpr hρ₂.le)).trans_eq (by dsimp only [A₁, A₀]; ring)
  have h1_le : 1 ≤ (Real.pi / l) ^ (-(2 * α)) * σ ^ (2 * α) := by
    have hm1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_pos Real.pi_pos hl).le
      (intervalFreq_ge_pi_div hl n) (by linarith [hα.1] : 0 ≤ 2 * α))
      (Real.rpow_nonneg (div_pos Real.pi_pos hl).le (-(2 * α)))
    rwa [← Real.rpow_add (div_pos Real.pi_pos hl), neg_add_cancel, Real.rpow_zero] at hm1
  have hF_le : Real.sqrt (ρ₂ * ‖c‖ ^ 2 + ρ₃ * ((m / ρ₃) * ‖a‖) ^ 2) ≤ C_F * σ ^ (2 * α) := by
    have htri : Real.sqrt (ρ₂ * ‖c‖ ^ 2 + ρ₃ * ((m / ρ₃) * ‖a‖) ^ 2) ≤
        Real.sqrt ρ₂ * ‖c‖ + Real.sqrt ρ₃ * ((m / ρ₃) * ‖a‖) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq1 : (Real.sqrt ρ₂ * ‖c‖) ^ 2 = ρ₂ * ‖c‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hρ₂.le]
      have hsq2 : (Real.sqrt ρ₃ * ((m / ρ₃) * ‖a‖)) ^ 2 = ρ₃ * ((m / ρ₃) * ‖a‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hρ₃.le]
      nlinarith [mul_nonneg (by positivity : 0 ≤ Real.sqrt ρ₂ * ‖c‖)
        (by positivity : 0 ≤ Real.sqrt ρ₃ * ((m / ρ₃) * ‖a‖))]
    have hlin : Real.sqrt ρ₂ * ‖c‖ + Real.sqrt ρ₃ * ((m / ρ₃) * ‖a‖) ≤
        Real.sqrt ρ₂ * A₁ * σ ^ (2 * α) + B₀ * 1 := by
      have hc' := mul_le_mul_of_nonneg_left hc_bound (Real.sqrt_nonneg ρ₂)
      have ha' := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ha_sq (div_nonneg hm.le hρ₃.le)) (Real.sqrt_nonneg ρ₃)
      dsimp only [B₀]; linarith
    exact htri.trans (hlin.trans (by
      have := mul_le_mul_of_nonneg_left h1_le hB₀.le
      dsimp only [C_F]; nlinarith))
  have hU_ge : Real.sqrt b ≤ Real.sqrt (ρ₁ * ‖Complex.I * (lam : ℂ) * a‖ ^ 2 +
      ρ₂ * ‖Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹‖ ^ 2 +
      κ * ‖a * (σ : ℂ) - (σ : ℂ)⁻¹‖ ^ 2 + m * ‖a‖ ^ 2 + b * 1 ^ 2) :=
    Real.sqrt_le_sqrt (by
      linarith [mul_nonneg hρ₁.le (sq_nonneg (‖Complex.I * (lam : ℂ) * a‖)),
        mul_nonneg hρ₂.le (sq_nonneg (‖Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹‖)),
        mul_nonneg hκ.le (sq_nonneg (‖a * (σ : ℂ) - (σ : ℂ)⁻¹‖)),
        mul_nonneg hm.le (sq_nonneg (‖a‖))])
  have hU_le : Real.sqrt (ρ₁ * ‖Complex.I * (lam : ℂ) * a‖ ^ 2 +
      ρ₂ * ‖Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹‖ ^ 2 +
      κ * ‖a * (σ : ℂ) - (σ : ℂ)⁻¹‖ ^ 2 + m * ‖a‖ ^ 2 + b * 1 ^ 2) ≤ Real.sqrt M_sq := by
    refine Real.sqrt_le_sqrt ?_
    have hn1 : ‖Complex.I * (lam : ℂ) * a‖ ≤ Real.sqrt (b / ρ₂) * C_a * (l / Real.pi) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hlam_pos.le]
      have h1 : lam * ‖a‖ ≤ Real.sqrt (b / ρ₂) * C_a * σ⁻¹ := by
        calc lam * ‖a‖ ≤ (Real.sqrt (b / ρ₂) * σ) * (C_a / σ ^ 2) :=
              mul_le_mul_of_nonneg_left (ha_bd n) hlam_pos.le
          _ = Real.sqrt (b / ρ₂) * C_a * σ⁻¹ := by
              dsimp only [σ]; field_simp [hσ_pos.ne']
      exact h1.trans (mul_le_mul_of_nonneg_left hσ_inv (by positivity))
    have hn2 : ‖Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹‖ = Real.sqrt (b / ρ₂) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hlam_pos.le,
        norm_inv, Complex.norm_of_nonneg hσ_pos.le]
      dsimp only [lam, modeFreq]; rw [mul_assoc, mul_inv_cancel₀ hσ_pos.ne', mul_one]
    have hn3 : ‖a * (σ : ℂ) - (σ : ℂ)⁻¹‖ ≤ (C_a + 1) * (l / Real.pi) :=
      hdiff.trans (mul_le_mul_of_nonneg_left hσ_inv (by positivity))
    dsimp only [M_sq]
    rw [hn2]
    gcongr
  exact ⟨hF_le, hU_ge, hU_le⟩

private lemma not_weighted_bound_of_resonant_seq (p : NanotubeCoefficients) {α β γ r C_F M_U : ℝ}
    (hr : 0 < r) (hC_F : 0 < C_F) (hγ_lt : γ < 1 / 2)
    (U : ℕ → (dwcntOperator p α β).domain) (Φ : (dwcntOperator p α β).domain → ℝ)
    (hΦ : ∀ n : ℕ, 1 ≤ Φ (U n))
    (hF : ∀ n : ℕ, ‖(((Real.sqrt r * intervalFreq 0 p.l n : ℝ) : ℂ) * Complex.I) •
      (U n : EnergyPhaseSpace p) - dwcntOperator p α β (U n)‖ ≤
        C_F * intervalFreq 0 p.l n ^ (2 * γ))
    (hU : ∀ n : ℕ, ‖(U n : EnergyPhaseSpace p)‖ ≤ M_U) :
    ¬ ∃ C > 0, ∀ (lam : ℝ) (V : (dwcntOperator p α β).domain), 1 < |lam| →
      |lam| * Φ V ≤ C * ‖((lam : ℂ) * Complex.I) • (V : EnergyPhaseSpace p) -
        dwcntOperator p α β V‖ * ‖(V : EnergyPhaseSpace p)‖ := by
  rintro ⟨C, hC, hbd⟩
  have htend_σ : Tendsto (intervalFreq 0 p.l) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const
      (div_pos Real.pi_pos p.hl)).congr fun n ↦ by
        simp only [intervalFreq_apply, sub_zero, Nat.cast_add, Nat.cast_one, mul_div_assoc]
  have hr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have htend_lam : Tendsto (fun n : ℕ ↦ Real.sqrt r * intervalFreq 0 p.l n) atTop atTop :=
    htend_σ.const_mul_atTop hr_pos
  have htend_pow : Tendsto (fun n : ℕ ↦ Real.sqrt r * intervalFreq 0 p.l n ^ (1 - 2 * γ))
      atTop atTop :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1 - 2 * γ)).comp htend_σ).const_mul_atTop hr_pos
  obtain ⟨n, hn1, hn2⟩ :=
    ((tendsto_atTop.mp htend_lam 2).and (tendsto_atTop.mp htend_pow (C * C_F * M_U + 1))).exists
  set lam := Real.sqrt r * intervalFreq 0 p.l n
  set σ := intervalFreq 0 p.l n
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) hn1
  have hlam_gt : 1 < |lam| := by rw [abs_of_pos hlam_pos]; linarith
  have hineq := hbd lam (U n) hlam_gt
  have hlhs : lam ≤ |lam| * Φ (U n) := by
    rw [abs_of_pos hlam_pos]; exact le_mul_of_one_le_right hlam_pos.le (hΦ n)
  have hσ_pos := intervalFreq_pos p.hl n
  have hrhs : C * ‖((lam : ℂ) * Complex.I) • (U n : EnergyPhaseSpace p) -
      dwcntOperator p α β (U n)‖ * ‖(U n : EnergyPhaseSpace p)‖ ≤
      (C * C_F * M_U) * σ ^ (2 * γ) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (hF n) hC.le) (hU n) (norm_nonneg _)
      (mul_nonneg hC.le (mul_nonneg hC_F.le (Real.rpow_nonneg hσ_pos.le _)))).trans_eq
      (by ring)
  have hsplit : lam = (Real.sqrt r * σ ^ (1 - 2 * γ)) * σ ^ (2 * γ) := by
    dsimp only [lam]; rw [mul_assoc, ← Real.rpow_add hσ_pos, sub_add_cancel, Real.rpow_one]
  have hcomb : (Real.sqrt r * σ ^ (1 - 2 * γ)) * σ ^ (2 * γ) ≤ (C * C_F * M_U) * σ ^ (2 * γ) :=
    hsplit ▸ hlhs.trans (hineq.trans hrhs)
  have hcancel := le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hσ_pos (2 * γ))
  linarith

private lemma limsup_imag_resolvent_eq_top_of_resonant_seq (p : NanotubeCoefficients)
    {α β γ r C_F c_lb : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hr : 0 < r) (hC_F : 0 < C_F) (hc_lb : 0 < c_lb) (hγ_lt : γ < 1 / 2)
    (U : ℕ → (dwcntOperator p α β).domain)
    (hF : ∀ n : ℕ, ‖(((Real.sqrt r * intervalFreq 0 p.l n : ℝ) : ℂ) * Complex.I) •
      (U n : EnergyPhaseSpace p) - dwcntOperator p α β (U n)‖ ≤
        C_F * intervalFreq 0 p.l n ^ (2 * γ))
    (hU : ∀ n : ℕ, c_lb ≤ ‖(U n : EnergyPhaseSpace p)‖) :
    Tendsto (fun n : ℕ ↦ ‖((Real.sqrt r * intervalFreq 0 p.l n : ℝ) : ℂ) •
      (dwcntOperator p α β).resolvent
        (((Real.sqrt r * intervalFreq 0 p.l n : ℝ) : ℂ) * Complex.I)‖) atTop atTop ∧
      Filter.limsup (fun ω : ℝ ↦
        (‖(ω : ℂ) • (dwcntOperator p α β).resolvent ((ω : ℂ) * Complex.I)‖ : EReal))
        (Filter.cocompact ℝ) = ⊤ := by
  let c_low := Real.sqrt r * c_lb / C_F
  have hr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hc_low : 0 < c_low := div_pos (mul_pos hr_pos hc_lb) hC_F
  have hres_low (n : ℕ) : c_low * intervalFreq 0 p.l n ^ (1 - 2 * γ) ≤
      ‖((Real.sqrt r * intervalFreq 0 p.l n : ℝ) : ℂ) •
        (dwcntOperator p α β).resolvent
          (((Real.sqrt r * intervalFreq 0 p.l n : ℝ) : ℂ) * Complex.I)‖ := by
    set lam := Real.sqrt r * intervalFreq 0 p.l n; set σ := intervalFreq 0 p.l n
    set F := ((lam : ℂ) * Complex.I) • (U n : EnergyPhaseSpace p) - dwcntOperator p α β (U n)
    have hid : (dwcntOperator p α β).resolvent ((lam : ℂ) * Complex.I) F =
        (U n : EnergyPhaseSpace p) :=
      resolvent_apply_smul_sub p hα hβ lam (U n)
    have hlam_pos : 0 < lam := mul_pos hr_pos (intervalFreq_pos p.hl n)
    have hF_ne : F ≠ 0 := fun h0 ↦ by
      have hU0 : (U n : EnergyPhaseSpace p) = 0 := by rw [← hid, h0, map_zero]
      linarith [hU n, show ‖(U n : EnergyPhaseSpace p)‖ = 0 by rw [hU0, norm_zero]]
    have hF_pos : 0 < ‖F‖ := norm_pos_iff.mpr hF_ne
    have hratio : lam * c_lb / ‖F‖ ≤
        ‖(lam : ℂ) • (dwcntOperator p α β).resolvent ((lam : ℂ) * Complex.I)‖ := by
      rw [norm_smul, Complex.norm_of_nonneg hlam_pos.le, div_le_iff₀ hF_pos]
      exact (mul_le_mul_of_nonneg_left (hU n) hlam_pos.le).trans
        ((mul_le_mul_of_nonneg_left (hid ▸ ContinuousLinearMap.le_opNorm _ F)
          hlam_pos.le).trans_eq (mul_assoc _ _ _).symm)
    have hrpow_sub : σ / σ ^ (2 * γ) = σ ^ (1 - 2 * γ) := by
      nth_rw 1 [← Real.rpow_one σ]; rw [← Real.rpow_sub (intervalFreq_pos p.hl n)]
    exact ((div_le_div_of_nonneg_left (by positivity) hF_pos (hF n)).trans_eq'
      (by dsimp only [c_low, lam, σ]; rw [← hrpow_sub]; ring)).trans hratio
  have htend_σ : Tendsto (intervalFreq 0 p.l) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const
      (div_pos Real.pi_pos p.hl)).congr fun n ↦ by
        simp only [intervalFreq_apply, sub_zero, Nat.cast_add, Nat.cast_one, mul_div_assoc]
  have htend_norm : Tendsto (fun n : ℕ ↦ ‖((Real.sqrt r * intervalFreq 0 p.l n : ℝ) : ℂ) •
      (dwcntOperator p α β).resolvent
        (((Real.sqrt r * intervalFreq 0 p.l n : ℝ) : ℂ) * Complex.I)‖) atTop atTop :=
    tendsto_atTop_mono hres_low (((tendsto_rpow_atTop (by linarith : 0 < 1 - 2 * γ)).comp
      htend_σ).const_mul_atTop hc_low)
  refine ⟨htend_norm, ?_⟩
  have htend_lam : Tendsto (fun n : ℕ ↦ Real.sqrt r * intervalFreq 0 p.l n) atTop
      (Filter.cocompact ℝ) := atTop_le_cocompact.trans' (htend_σ.const_mul_atTop hr_pos)
  by_contra hne
  obtain ⟨B, hB, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hne)
  obtain ⟨n, hn1, hn2⟩ := (((htend_lam.eventually (Filter.eventually_lt_of_limsup_lt hB)).mono
    fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn).and (tendsto_atTop.mp htend_norm B)).exists
  linarith

/-! ### 2. First-Tube Resonant Mode Counterexamples ($\alpha \in [0, 1/2)$) -/

private def resonantStateFirst (p : NanotubeCoefficients) (n : ℕ) : EnergyPhaseSpace p where
  u := ⟨modeCoeff p.l p.m p.b₁ p.κ₁ p.ρ₁ p.ρ₂ p.γ₁ n • intervalSineBasis 0 p.l p.hl n,
    Submodule.smul_mem _ _ (dirichlet_rpow_mem p (1 / 2) n)⟩
  uDot := (Complex.I * (modeFreq p.l p.b₁ p.ρ₂ n : ℂ) *
    modeCoeff p.l p.m p.b₁ p.κ₁ p.ρ₁ p.ρ₂ p.γ₁ n) • intervalSineBasis 0 p.l p.hl n
  v := ⟨(intervalFreq 0 p.l n : ℂ)⁻¹ • intervalCosineZeroMeanBasis 0 p.l p.hl n,
    Submodule.smul_mem _ _ (neumann_rpow_mem p (1 / 2) n)⟩
  vDot := (Complex.I * (modeFreq p.l p.b₁ p.ρ₂ n : ℂ) *
    (intervalFreq 0 p.l n : ℂ)⁻¹) • intervalCosineZeroMeanBasis 0 p.l p.hl n
  y := 0
  yDot := 0
  z := 0
  zDot := 0

private lemma resonantStateFirst_mem_domain (p : NanotubeCoefficients) (α β : ℝ) (n : ℕ) :
    resonantStateFirst p n ∈ (dwcntOperator p α β).domain :=
  mem_dwcntOperator_domain_of_smooth
    (Submodule.smul_mem _ _ (intervalSineBasis_mem_dirichletLaplacian1D_domain 0 p.l p.hl n))
    (Submodule.smul_mem _ _ (intervalSineBasis_mem_dirichletLaplacian1D_domain 0 p.l p.hl n))
    (Submodule.smul_mem _ _
      (intervalCosineZeroMeanBasis_mem_neumannZeroMeanLaplacian1D_domain 0 p.l p.hl n))
    (Submodule.smul_mem _ _ (neumann_rpow_mem p (1 / 2) n))
    (Submodule.smul_mem _ _ (neumann_rpow_mem p α n))
    (Submodule.zero_mem _) (Submodule.zero_mem _) (Submodule.zero_mem _)
    (Submodule.zero_mem _) (Submodule.zero_mem _)

private lemma resonantStateFirst_action_eq (p : NanotubeCoefficients) (α β : ℝ) (n : ℕ) :
    ((modeFreq p.l p.b₁ p.ρ₂ n : ℂ) * Complex.I) • resonantStateFirst p n -
      dwcntOperator p α β ⟨resonantStateFirst p n, resonantStateFirst_mem_domain p α β n⟩ =
      ⟨0, 0, 0,
        modeOutCoeff p.l p.m p.b₁ p.κ₁ p.ρ₁ p.ρ₂ p.γ₁ p.γ₂ α n •
          intervalCosineZeroMeanBasis 0 p.l p.hl n,
        0,
        (-(p.m : ℂ) * (p.ρ₃ : ℂ)⁻¹ * modeCoeff p.l p.m p.b₁ p.κ₁ p.ρ₁ p.ρ₂ p.γ₁ n) •
          intervalSineBasis 0 p.l p.hl n,
        0, 0⟩ := by
  set σ := intervalFreq 0 p.l n; set lam := modeFreq p.l p.b₁ p.ρ₂ n
  set a := modeCoeff p.l p.m p.b₁ p.κ₁ p.ρ₁ p.ρ₂ p.γ₁ n
  set e := intervalSineBasis 0 p.l p.hl n; set es := intervalCosineZeroMeanBasis 0 p.l p.hl n
  set U := resonantStateFirst p n; have hU_dom := resonantStateFirst_mem_domain p α β n
  have hu_dom : (U.u : intervalL2 0 p.l) ∈ (dirichletOp p).domain :=
    Submodule.smul_mem _ _ (intervalSineBasis_mem_dirichletLaplacian1D_domain 0 p.l p.hl n)
  have huDot_dom : U.uDot ∈ (dirichletOp p).domain :=
    Submodule.smul_mem _ _ (intervalSineBasis_mem_dirichletLaplacian1D_domain 0 p.l p.hl n)
  have hv_dom : (U.v : intervalZeroMeanL2 0 p.l p.hl) ∈ (neumannOp p).domain :=
    Submodule.smul_mem _ _
      (intervalCosineZeroMeanBasis_mem_neumannZeroMeanLaplacian1D_domain 0 p.l p.hl n)
  have hvDot_α : U.vDot ∈ (neumannRpow p α).domain :=
    Submodule.smul_mem _ _ (neumann_rpow_mem p α n)
  refine EnergyPhaseSpace.ext (Subtype.ext ?_) ?_ (Subtype.ext ?_) ?_
    (Subtype.ext ?_) ?_ (Subtype.ext ?_) ?_
  · simp only [sub_u, smul_u, dwcntOperator_apply_u, Submodule.coe_sub, SetLike.val_smul,
      Submodule.coe_zero]
    dsimp only [U, resonantStateFirst]; rw [smul_smul]; module
  · rw [sub_uDot, smul_uDot, dwcntOperator_apply_uDot_of_mem_domain ⟨U, hU_dom⟩ hu_dom huDot_dom]
    dsimp only
    rw [dirichletOp_smul_e p n a rfl, neumannDeriv_smul_es p n (σ : ℂ)⁻¹ rfl,
      dirichletOp_smul_e p n (Complex.I * (lam : ℂ) * a) rfl,
      neumannDeriv_smul_es p n (Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹) rfl]
    dsimp only [U, resonantStateFirst]
    simp only [Submodule.coe_zero, smul_zero, add_zero, sub_eq_add_neg, smul_smul,
      ← neg_smul, ← add_smul]
    refine (congrArg (fun c : ℂ ↦ c • e) ?_).trans (zero_smul _ _)
    have h := mode_uDot_algebra (m := p.m) (κ := p.κ₁) p.hl p.hb₁ p.hρ₁ p.hρ₂ p.hγ₁ n
    dsimp only at h
    linear_combination h
  · simp only [sub_v, smul_v, dwcntOperator_apply_v, Submodule.coe_sub, SetLike.val_smul,
      Submodule.coe_zero]
    dsimp only [U, resonantStateFirst]; rw [smul_smul]; module
  · rw [sub_vDot, smul_vDot, dwcntOperator_apply_vDot_of_mem_domain ⟨U, hU_dom⟩ hv_dom hvDot_α]
    dsimp only
    rw [neumannOp_smul_es p n (σ : ℂ)⁻¹ rfl, dirichletDeriv_smul_e p n a rfl,
      dirichletDeriv_smul_e p n (Complex.I * (lam : ℂ) * a) rfl,
      neumann_rpow_smul_es p α n (Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹) rfl]
    dsimp only [U, resonantStateFirst]
    simp only [sub_eq_add_neg, smul_smul, ← neg_smul, ← add_smul]
    refine congrArg (fun c : ℂ ↦ c • es) ?_
    have h := mode_vDot_algebra (m := p.m) (κ := p.κ₁) (ρ₁ := p.ρ₁) (γ₁ := p.γ₁)
      (γ₂ := p.γ₂) (α := α) p.hl p.hb₁ p.hρ₂ n
    dsimp only at h
    linear_combination h
  · simp [sub_y, smul_y, dwcntOperator_apply_y, resonantStateFirst]
  · rw [sub_yDot, smul_yDot, dwcntOperator_apply_yDot_of_mem_domain ⟨U, hU_dom⟩
      (Submodule.zero_mem _) (Submodule.zero_mem _)]
    dsimp only
    have hy0 : (⟨(U.y : intervalL2 0 p.l), Submodule.zero_mem _⟩ : (dirichletOp p).domain) = 0 :=
      Subtype.ext rfl
    have hyD0 : (⟨U.yDot, Submodule.zero_mem _⟩ : (dirichletOp p).domain) = 0 := Subtype.ext rfl
    have hz0 : (⟨U.zDot, dwcntOperator_zDot_mem ⟨U, hU_dom⟩⟩ : (neumannRpow p (1 / 2)).domain) =
      0 := Subtype.ext rfl
    have hUz : U.z = 0 := rfl
    rw [hy0, hyD0, hz0, hUz, LinearPMap.map_zero, LinearMap.map_zero]
    dsimp only [U, resonantStateFirst]
    simp only [Submodule.coe_zero, smul_zero, zero_sub, sub_zero, smul_smul]
    module
  · simp [sub_z, smul_z, dwcntOperator_apply_z, resonantStateFirst]
  · rw [sub_zDot, smul_zDot, dwcntOperator_apply_zDot_of_mem_domain ⟨U, hU_dom⟩
      (Submodule.zero_mem _) (Submodule.zero_mem _)]
    dsimp only
    have hz0 : (⟨(U.z : intervalZeroMeanL2 0 p.l p.hl), Submodule.zero_mem _⟩ :
      (neumannOp p).domain) = 0 := Subtype.ext rfl
    have hzD0 : (⟨U.zDot, Submodule.zero_mem _⟩ : (neumannRpow p β).domain) = 0 := Subtype.ext rfl
    have hyD0 : (⟨U.yDot, dwcntOperator_yDot_mem ⟨U, hU_dom⟩⟩ : (dirichletRpow p (1 / 2)).domain) =
      0 := Subtype.ext rfl
    have hUy : U.y = 0 := rfl
    rw [hz0, hzD0, hyD0, hUy, LinearPMap.map_zero, LinearPMap.map_zero, LinearMap.map_zero]
    simp [U, resonantStateFirst]

private lemma resonantStateFirst_bounds (p : NanotubeCoefficients) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) :
    ∃ (C_F M_U : ℝ), 0 < C_F ∧ 0 < M_U ∧ ∀ n : ℕ,
      let F := ((modeFreq p.l p.b₁ p.ρ₂ n : ℂ) * Complex.I) • resonantStateFirst p n -
        dwcntOperator p α β ⟨resonantStateFirst p n, resonantStateFirst_mem_domain p α β n⟩
      1 ≤ ‖neumannRpow p (1 / 2) (resonantStateFirst p n).v‖ ^ 2 +
          ‖(resonantStateFirst p n).vDot‖ ^ 2 ∧
        ‖F‖ ≤ C_F * intervalFreq 0 p.l n ^ (2 * α) ∧
        Real.sqrt p.b₁ ≤ ‖resonantStateFirst p n‖ ∧
        ‖resonantStateFirst p n‖ ≤ M_U := by
  obtain ⟨C_F, M_U, hC_F, hM_U, hsc⟩ := mode_scalar_bounds p.hl p.hm p.hb₁ p.hκ₁ p.hρ₁ p.hρ₂
    p.hρ₃ p.hγ₁ p.hγ₂ hα
  refine ⟨C_F, M_U, hC_F, hM_U, fun n ↦ ?_⟩
  set σ := intervalFreq 0 p.l n; set lam := modeFreq p.l p.b₁ p.ρ₂ n
  set a := modeCoeff p.l p.m p.b₁ p.κ₁ p.ρ₁ p.ρ₂ p.γ₁ n
  set c := modeOutCoeff p.l p.m p.b₁ p.κ₁ p.ρ₁ p.ρ₂ p.γ₁ p.γ₂ α n
  set e := intervalSineBasis 0 p.l p.hl n; set es := intervalCosineZeroMeanBasis 0 p.l p.hl n
  set U := resonantStateFirst p n
  set F := ((lam : ℂ) * Complex.I) • U -
    dwcntOperator p α β ⟨U, resonantStateFirst_mem_domain p α β n⟩
  have hσ_pos := intervalFreq_pos p.hl n
  have hσc : (σ : ℂ)⁻¹ * (σ : ℂ) = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne')
  have hnorm_e : ‖e‖ = 1 := (intervalSineBasis 0 p.l p.hl).orthonormal.1 n
  have hnorm_es : ‖es‖ = 1 := (intervalCosineZeroMeanBasis 0 p.l p.hl).orthonormal.1 n
  have hrpow_v : neumannRpow p (1 / 2) U.v = es := by
    rw [neumann_rpow_smul_es p (1 / 2) n _ rfl, show 2 * (1 / 2 : ℝ) = 1 by norm_num,
      Real.rpow_one, hσc, one_smul]
  have hΦ : 1 ≤ ‖neumannRpow p (1 / 2) U.v‖ ^ 2 + ‖U.vDot‖ ^ 2 := by
    rw [hrpow_v, hnorm_es, one_pow]; linarith [sq_nonneg ‖U.vDot‖]
  have hF_sq : ‖F‖ ^ 2 = p.ρ₂ * ‖c‖ ^ 2 + p.ρ₃ * ((p.m / p.ρ₃) * ‖a‖) ^ 2 := by
    have hFeq : F = ⟨0, 0, 0, c • es, 0, (-(p.m : ℂ) * (p.ρ₃ : ℂ)⁻¹ * a) • e, 0, 0⟩ :=
      resonantStateFirst_action_eq p α β n
    have hux : uxMinusV p F = 0 := by rw [hFeq, uxMinusV_apply]; simp
    have hyx : yxMinusZ p F = 0 := by rw [hFeq, yxMinusZ_apply]; simp
    have hyu : yMinusU p F = 0 := by rw [hFeq, yMinusU_apply]; simp
    have hFv : (F.v : intervalZeroMeanL2 0 p.l p.hl) = 0 := by rw [hFeq]; rfl
    have hFz : (F.z : intervalZeroMeanL2 0 p.l p.hl) = 0 := by rw [hFeq]; rfl
    have hFv0 : neumannRpow p (1 / 2) F.v = 0 := by
      rw [show F.v = 0 from Subtype.ext hFv, LinearPMap.map_zero]
    have hFz0 : neumannRpow p (1 / 2) F.z = 0 := by
      rw [show F.z = 0 from Subtype.ext hFz, LinearPMap.map_zero]
    rw [norm_sq_eq, hux, hyx, hyu, hFv0, hFz0, hFeq]
    simp only [norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, norm_smul,
      hnorm_es, hnorm_e, mul_one, norm_mul, norm_neg, Complex.norm_of_nonneg p.hm.le,
      norm_inv, Complex.norm_of_nonneg p.hρ₃.le, div_eq_mul_inv]; ring
  have hU_sq : ‖U‖ ^ 2 = p.ρ₁ * ‖Complex.I * (lam : ℂ) * a‖ ^ 2 +
      p.ρ₂ * ‖Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹‖ ^ 2 +
      p.κ₁ * ‖a * (σ : ℂ) - (σ : ℂ)⁻¹‖ ^ 2 + p.m * ‖a‖ ^ 2 + p.b₁ * 1 ^ 2 := by
    have hux : uxMinusV p U = (a * (σ : ℂ) - (σ : ℂ)⁻¹) • es := by
      rw [uxMinusV_apply, dirichletDeriv_smul_e p n a rfl]
      dsimp only [U, resonantStateFirst, σ, es]
      rw [sub_smul]
    have hyx : yxMinusZ p U = 0 := by
      rw [yxMinusZ_apply]; dsimp only [U, resonantStateFirst]; simp
    have hyu : yMinusU p U = (-a) • e := by
      rw [yMinusU_apply]; dsimp only [U, resonantStateFirst]
      simp only [Submodule.coe_zero, zero_sub, neg_smul]; rfl
    have hUz0 : neumannRpow p (1 / 2) U.z = 0 := by
      rw [show U.z = 0 from rfl, LinearPMap.map_zero]
    have huDot_n : ‖U.uDot‖ = ‖Complex.I * (lam : ℂ) * a‖ := by
      change ‖(Complex.I * (lam : ℂ) * a) • e‖ = _; rw [norm_smul, hnorm_e, mul_one]
    have hvDot_n : ‖U.vDot‖ = ‖Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹‖ := by
      change ‖(Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹) • es‖ = _; rw [norm_smul, hnorm_es, mul_one]
    have hyDot_n : ‖U.yDot‖ = 0 := by dsimp only [U, resonantStateFirst]; exact norm_zero
    have hzDot_n : ‖U.zDot‖ = 0 := by dsimp only [U, resonantStateFirst]; exact norm_zero
    rw [norm_sq_eq, huDot_n, hvDot_n, hyDot_n, hzDot_n, hux, hyx, hyu, hrpow_v, hUz0,
      norm_smul, hnorm_es, mul_one, norm_smul, norm_neg, hnorm_e, mul_one, norm_zero]
    ring
  obtain ⟨h1, h2, h3⟩ := hsc n
  refine ⟨hΦ, ?_, ?_, ?_⟩
  · rwa [← Real.sqrt_sq (norm_nonneg F), hF_sq]
  · rwa [← Real.sqrt_sq (norm_nonneg U), hU_sq]
  · rwa [← Real.sqrt_sq (norm_nonneg U), hU_sq]

/-- **Refutation of `Lemma 9` (i) for $\alpha \in [0, 1/2)$**: the first-tube rotational
imaginary-shift estimate fails along the resonant eigenmode sequence for any $\beta \in \mathbb{R}$
(in particular for all $\beta \in [0, 1]$). -/
theorem not_dwcnt_lemma9_i_of_lt_half (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hα_lt : α < 1 / 2) :
    ¬ ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain), 1 < |lam| →
      |lam| * ‖neumannRpow p (1 / 2) U.1.v‖ ^ 2 + |lam| * ‖U.1.vDot‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ := by
  simp only [← mul_add]
  obtain ⟨C_F, M_U, hC_F, _, hbd⟩ := resonantStateFirst_bounds p hα β
  exact not_weighted_bound_of_resonant_seq p (div_pos p.hb₁ p.hρ₂) hC_F hα_lt
    (fun n ↦ ⟨resonantStateFirst p n, resonantStateFirst_mem_domain p α β n⟩)
    (fun V ↦ ‖neumannRpow p (1 / 2) V.1.v‖ ^ 2 + ‖V.1.vDot‖ ^ 2)
    (fun n ↦ (hbd n).1) (fun n ↦ (hbd n).2.1) (fun n ↦ (hbd n).2.2.2)

/-- **Failure of analyticity for $\alpha \in [0, 1/2)$**: `dwcntSemigroup p α hα β hβ` is not an
analytic $C_0$-semigroup whenever $\alpha < 1/2$, for any $\beta \in [0, 1]$. -/
theorem not_dwcntSemigroup_isAnalytic_of_lt_half_left (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hα_lt : α < 1 / 2) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ¬ (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.IsAnalyticSemigroup
      (isComplexLinear_dwcntSemigroup p α hα β hβ) := by
  let S := dwcntSemigroup p α hα β hβ
  let hS := isComplexLinear_dwcntSemigroup p α hα β hβ
  rw [S.toStronglyContinuousSemigroup.isAnalyticSemigroup_iff_limsup_imag_resolvent hS
    S.hasGrowthBound (fun ω ↦ by
      rw [complexGenerator_dwcntSemigroup]
      exact imag_mem_resolventSet_dwcntOperator p hα hβ ω),
    complexGenerator_dwcntSemigroup]
  obtain ⟨C_F, _, hC_F, _, hbd⟩ := resonantStateFirst_bounds p hα β
  rw [(limsup_imag_resolvent_eq_top_of_resonant_seq p hα hβ (div_pos p.hb₁ p.hρ₂) hC_F
    (Real.sqrt_pos.mpr p.hb₁) hα_lt
    (fun n ↦ ⟨resonantStateFirst p n, resonantStateFirst_mem_domain p α β n⟩)
    (fun n ↦ (hbd n).2.1) (fun n ↦ (hbd n).2.2.1)).2]
  exact lt_irrefl ⊤

/-- **Failure of bounded analyticity for $\alpha \in [0, 1/2)$**: `dwcntSemigroup p α hα β hβ`
is not a bounded analytic $C_0$-semigroup whenever $\alpha < 1/2$, for any $\beta \in [0, 1]$. -/
theorem not_dwcntSemigroup_isBoundedAnalytic_of_lt_half_left (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hα_lt : α < 1 / 2) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ¬ (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup
      (isComplexLinear_dwcntSemigroup p α hα β hβ) := fun hba ↦
  not_dwcntSemigroup_isAnalytic_of_lt_half_left p hα hα_lt hβ hba.isAnalyticSemigroup

/-! ### 3. Second-Tube Resonant Mode Counterexamples ($\beta \in [0, 1/2)$) -/

private def resonantStateSecond (p : NanotubeCoefficients) (n : ℕ) : EnergyPhaseSpace p where
  u := 0
  uDot := 0
  v := 0
  vDot := 0
  y := ⟨modeCoeff p.l p.m p.b₂ p.κ₂ p.ρ₃ p.ρ₄ p.γ₃ n • intervalSineBasis 0 p.l p.hl n,
    Submodule.smul_mem _ _ (dirichlet_rpow_mem p (1 / 2) n)⟩
  yDot := (Complex.I * (modeFreq p.l p.b₂ p.ρ₄ n : ℂ) *
    modeCoeff p.l p.m p.b₂ p.κ₂ p.ρ₃ p.ρ₄ p.γ₃ n) • intervalSineBasis 0 p.l p.hl n
  z := ⟨(intervalFreq 0 p.l n : ℂ)⁻¹ • intervalCosineZeroMeanBasis 0 p.l p.hl n,
    Submodule.smul_mem _ _ (neumann_rpow_mem p (1 / 2) n)⟩
  zDot := (Complex.I * (modeFreq p.l p.b₂ p.ρ₄ n : ℂ) *
    (intervalFreq 0 p.l n : ℂ)⁻¹) • intervalCosineZeroMeanBasis 0 p.l p.hl n

private lemma resonantStateSecond_mem_domain (p : NanotubeCoefficients) (α β : ℝ) (n : ℕ) :
    resonantStateSecond p n ∈ (dwcntOperator p α β).domain :=
  mem_dwcntOperator_domain_of_smooth
    (Submodule.zero_mem _) (Submodule.zero_mem _) (Submodule.zero_mem _)
    (Submodule.zero_mem _) (Submodule.zero_mem _)
    (Submodule.smul_mem _ _ (intervalSineBasis_mem_dirichletLaplacian1D_domain 0 p.l p.hl n))
    (Submodule.smul_mem _ _ (intervalSineBasis_mem_dirichletLaplacian1D_domain 0 p.l p.hl n))
    (Submodule.smul_mem _ _
      (intervalCosineZeroMeanBasis_mem_neumannZeroMeanLaplacian1D_domain 0 p.l p.hl n))
    (Submodule.smul_mem _ _ (neumann_rpow_mem p (1 / 2) n))
    (Submodule.smul_mem _ _ (neumann_rpow_mem p β n))

private lemma resonantStateSecond_action_eq (p : NanotubeCoefficients) (α β : ℝ) (n : ℕ) :
    ((modeFreq p.l p.b₂ p.ρ₄ n : ℂ) * Complex.I) • resonantStateSecond p n -
      dwcntOperator p α β ⟨resonantStateSecond p n, resonantStateSecond_mem_domain p α β n⟩ =
      ⟨0,
        (-(p.m : ℂ) * (p.ρ₁ : ℂ)⁻¹ * modeCoeff p.l p.m p.b₂ p.κ₂ p.ρ₃ p.ρ₄ p.γ₃ n) •
          intervalSineBasis 0 p.l p.hl n,
        0, 0, 0, 0, 0,
        modeOutCoeff p.l p.m p.b₂ p.κ₂ p.ρ₃ p.ρ₄ p.γ₃ p.γ₄ β n •
          intervalCosineZeroMeanBasis 0 p.l p.hl n⟩ := by
  set σ := intervalFreq 0 p.l n; set lam := modeFreq p.l p.b₂ p.ρ₄ n
  set b := modeCoeff p.l p.m p.b₂ p.κ₂ p.ρ₃ p.ρ₄ p.γ₃ n
  set e := intervalSineBasis 0 p.l p.hl n; set es := intervalCosineZeroMeanBasis 0 p.l p.hl n
  set U := resonantStateSecond p n; have hU_dom := resonantStateSecond_mem_domain p α β n
  have hy_dom : (U.y : intervalL2 0 p.l) ∈ (dirichletOp p).domain :=
    Submodule.smul_mem _ _ (intervalSineBasis_mem_dirichletLaplacian1D_domain 0 p.l p.hl n)
  have hyDot_dom : U.yDot ∈ (dirichletOp p).domain :=
    Submodule.smul_mem _ _ (intervalSineBasis_mem_dirichletLaplacian1D_domain 0 p.l p.hl n)
  have hz_dom : (U.z : intervalZeroMeanL2 0 p.l p.hl) ∈ (neumannOp p).domain :=
    Submodule.smul_mem _ _
      (intervalCosineZeroMeanBasis_mem_neumannZeroMeanLaplacian1D_domain 0 p.l p.hl n)
  have hzDot_β : U.zDot ∈ (neumannRpow p β).domain :=
    Submodule.smul_mem _ _ (neumann_rpow_mem p β n)
  refine EnergyPhaseSpace.ext (Subtype.ext ?_) ?_ (Subtype.ext ?_) ?_
    (Subtype.ext ?_) ?_ (Subtype.ext ?_) ?_
  · simp [sub_u, smul_u, dwcntOperator_apply_u, resonantStateSecond]
  · rw [sub_uDot, smul_uDot, dwcntOperator_apply_uDot_of_mem_domain ⟨U, hU_dom⟩
      (Submodule.zero_mem _) (Submodule.zero_mem _)]
    dsimp only
    have hu0 : (⟨(U.u : intervalL2 0 p.l), Submodule.zero_mem _⟩ : (dirichletOp p).domain) = 0 :=
      Subtype.ext rfl
    have huD0 : (⟨U.uDot, Submodule.zero_mem _⟩ : (dirichletOp p).domain) = 0 := Subtype.ext rfl
    have hv0 : (⟨U.vDot, dwcntOperator_vDot_mem ⟨U, hU_dom⟩⟩ : (neumannRpow p (1 / 2)).domain) =
      0 := Subtype.ext rfl
    have hUv : U.v = 0 := rfl
    rw [hu0, huD0, hv0, hUv, LinearPMap.map_zero, LinearMap.map_zero]
    dsimp only [U, resonantStateSecond]
    simp only [Submodule.coe_zero, smul_zero, zero_sub, sub_zero, smul_smul]
    module
  · simp [sub_v, smul_v, dwcntOperator_apply_v, resonantStateSecond]
  · rw [sub_vDot, smul_vDot, dwcntOperator_apply_vDot_of_mem_domain ⟨U, hU_dom⟩
      (Submodule.zero_mem _) (Submodule.zero_mem _)]
    dsimp only
    have hv0 : (⟨(U.v : intervalZeroMeanL2 0 p.l p.hl), Submodule.zero_mem _⟩ :
      (neumannOp p).domain) = 0 := Subtype.ext rfl
    have hvD0 : (⟨U.vDot, Submodule.zero_mem _⟩ : (neumannRpow p α).domain) = 0 := Subtype.ext rfl
    have huD0 : (⟨U.uDot, dwcntOperator_uDot_mem ⟨U, hU_dom⟩⟩ : (dirichletRpow p (1 / 2)).domain) =
      0 := Subtype.ext rfl
    have hUu : U.u = 0 := rfl
    rw [hv0, hvD0, huD0, hUu, LinearPMap.map_zero, LinearPMap.map_zero, LinearMap.map_zero]
    simp [U, resonantStateSecond]
  · simp only [sub_y, smul_y, dwcntOperator_apply_y, Submodule.coe_sub, SetLike.val_smul,
      Submodule.coe_zero]
    dsimp only [U, resonantStateSecond]; rw [smul_smul]; module
  · rw [sub_yDot, smul_yDot, dwcntOperator_apply_yDot_of_mem_domain ⟨U, hU_dom⟩ hy_dom hyDot_dom]
    dsimp only
    rw [dirichletOp_smul_e p n b rfl, neumannDeriv_smul_es p n (σ : ℂ)⁻¹ rfl,
      dirichletOp_smul_e p n (Complex.I * (lam : ℂ) * b) rfl,
      neumannDeriv_smul_es p n (Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹) rfl]
    dsimp only [U, resonantStateSecond]
    simp only [Submodule.coe_zero, smul_zero, add_zero, sub_eq_add_neg, smul_smul,
      ← neg_smul, ← add_smul]
    refine (congrArg (fun c : ℂ ↦ c • e) ?_).trans (zero_smul _ _)
    have h := mode_uDot_algebra (m := p.m) (κ := p.κ₂) p.hl p.hb₂ p.hρ₃ p.hρ₄ p.hγ₃ n
    dsimp only at h
    linear_combination h
  · simp only [sub_z, smul_z, dwcntOperator_apply_z, Submodule.coe_sub, SetLike.val_smul,
      Submodule.coe_zero]
    dsimp only [U, resonantStateSecond]; rw [smul_smul]; module
  · rw [sub_zDot, smul_zDot, dwcntOperator_apply_zDot_of_mem_domain ⟨U, hU_dom⟩ hz_dom hzDot_β]
    dsimp only
    rw [neumannOp_smul_es p n (σ : ℂ)⁻¹ rfl, dirichletDeriv_smul_e p n b rfl,
      dirichletDeriv_smul_e p n (Complex.I * (lam : ℂ) * b) rfl,
      neumann_rpow_smul_es p β n (Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹) rfl]
    dsimp only [U, resonantStateSecond]
    simp only [sub_eq_add_neg, smul_smul, ← neg_smul, ← add_smul]
    refine congrArg (fun c : ℂ ↦ c • es) ?_
    have h := mode_vDot_algebra (m := p.m) (κ := p.κ₂) (ρ₁ := p.ρ₃) (γ₁ := p.γ₃)
      (γ₂ := p.γ₄) (α := β) p.hl p.hb₂ p.hρ₄ n
    dsimp only at h
    linear_combination h

private lemma resonantStateSecond_bounds (p : NanotubeCoefficients) (α : ℝ) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (C_F M_U : ℝ), 0 < C_F ∧ 0 < M_U ∧ ∀ n : ℕ,
      let F := ((modeFreq p.l p.b₂ p.ρ₄ n : ℂ) * Complex.I) • resonantStateSecond p n -
        dwcntOperator p α β ⟨resonantStateSecond p n, resonantStateSecond_mem_domain p α β n⟩
      1 ≤ ‖neumannRpow p (1 / 2) (resonantStateSecond p n).z‖ ^ 2 +
          ‖(resonantStateSecond p n).zDot‖ ^ 2 ∧
        ‖F‖ ≤ C_F * intervalFreq 0 p.l n ^ (2 * β) ∧
        Real.sqrt p.b₂ ≤ ‖resonantStateSecond p n‖ ∧
        ‖resonantStateSecond p n‖ ≤ M_U := by
  obtain ⟨C_F, M_U, hC_F, hM_U, hsc⟩ := mode_scalar_bounds p.hl p.hm p.hb₂ p.hκ₂ p.hρ₃ p.hρ₄
    p.hρ₁ p.hγ₃ p.hγ₄ hβ
  refine ⟨C_F, M_U, hC_F, hM_U, fun n ↦ ?_⟩
  set σ := intervalFreq 0 p.l n; set lam := modeFreq p.l p.b₂ p.ρ₄ n
  set b := modeCoeff p.l p.m p.b₂ p.κ₂ p.ρ₃ p.ρ₄ p.γ₃ n
  set c := modeOutCoeff p.l p.m p.b₂ p.κ₂ p.ρ₃ p.ρ₄ p.γ₃ p.γ₄ β n
  set e := intervalSineBasis 0 p.l p.hl n; set es := intervalCosineZeroMeanBasis 0 p.l p.hl n
  set U := resonantStateSecond p n
  set F := ((lam : ℂ) * Complex.I) • U -
    dwcntOperator p α β ⟨U, resonantStateSecond_mem_domain p α β n⟩
  have hσ_pos := intervalFreq_pos p.hl n
  have hσc : (σ : ℂ)⁻¹ * (σ : ℂ) = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne')
  have hnorm_e : ‖e‖ = 1 := (intervalSineBasis 0 p.l p.hl).orthonormal.1 n
  have hnorm_es : ‖es‖ = 1 := (intervalCosineZeroMeanBasis 0 p.l p.hl).orthonormal.1 n
  have hrpow_z : neumannRpow p (1 / 2) U.z = es := by
    rw [neumann_rpow_smul_es p (1 / 2) n _ rfl, show 2 * (1 / 2 : ℝ) = 1 by norm_num,
      Real.rpow_one, hσc, one_smul]
  have hΦ : 1 ≤ ‖neumannRpow p (1 / 2) U.z‖ ^ 2 + ‖U.zDot‖ ^ 2 := by
    rw [hrpow_z, hnorm_es, one_pow]; linarith [sq_nonneg ‖U.zDot‖]
  have hF_sq : ‖F‖ ^ 2 = p.ρ₄ * ‖c‖ ^ 2 + p.ρ₁ * ((p.m / p.ρ₁) * ‖b‖) ^ 2 := by
    have hFeq : F = ⟨0, (-(p.m : ℂ) * (p.ρ₁ : ℂ)⁻¹ * b) • e, 0, 0, 0, 0, 0, c • es⟩ :=
      resonantStateSecond_action_eq p α β n
    have hux : uxMinusV p F = 0 := by rw [hFeq, uxMinusV_apply]; simp
    have hyx : yxMinusZ p F = 0 := by rw [hFeq, yxMinusZ_apply]; simp
    have hyu : yMinusU p F = 0 := by rw [hFeq, yMinusU_apply]; simp
    have hFv : (F.v : intervalZeroMeanL2 0 p.l p.hl) = 0 := by rw [hFeq]; rfl
    have hFz : (F.z : intervalZeroMeanL2 0 p.l p.hl) = 0 := by rw [hFeq]; rfl
    have hFv0 : neumannRpow p (1 / 2) F.v = 0 := by
      rw [show F.v = 0 from Subtype.ext hFv, LinearPMap.map_zero]
    have hFz0 : neumannRpow p (1 / 2) F.z = 0 := by
      rw [show F.z = 0 from Subtype.ext hFz, LinearPMap.map_zero]
    rw [norm_sq_eq, hux, hyx, hyu, hFv0, hFz0, hFeq]
    simp only [norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, norm_smul,
      hnorm_es, hnorm_e, mul_one, norm_mul, norm_neg, Complex.norm_of_nonneg p.hm.le,
      norm_inv, Complex.norm_of_nonneg p.hρ₁.le, div_eq_mul_inv]; ring
  have hU_sq : ‖U‖ ^ 2 = p.ρ₃ * ‖Complex.I * (lam : ℂ) * b‖ ^ 2 +
      p.ρ₄ * ‖Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹‖ ^ 2 +
      p.κ₂ * ‖b * (σ : ℂ) - (σ : ℂ)⁻¹‖ ^ 2 + p.m * ‖b‖ ^ 2 + p.b₂ * 1 ^ 2 := by
    have hux : uxMinusV p U = 0 := by
      rw [uxMinusV_apply]; dsimp only [U, resonantStateSecond]; simp
    have hyx : yxMinusZ p U = (b * (σ : ℂ) - (σ : ℂ)⁻¹) • es := by
      rw [yxMinusZ_apply, dirichletDeriv_smul_e p n b rfl]
      dsimp only [U, resonantStateSecond, σ, es]
      rw [sub_smul]
    have hyu : yMinusU p U = b • e := by
      rw [yMinusU_apply]; dsimp only [U, resonantStateSecond]
      simp only [Submodule.coe_zero, sub_zero]; rfl
    have hUv0 : neumannRpow p (1 / 2) U.v = 0 := by
      rw [show U.v = 0 from rfl, LinearPMap.map_zero]
    have huDot_n : ‖U.uDot‖ = 0 := by dsimp only [U, resonantStateSecond]; exact norm_zero
    have hvDot_n : ‖U.vDot‖ = 0 := by dsimp only [U, resonantStateSecond]; exact norm_zero
    have hyDot_n : ‖U.yDot‖ = ‖Complex.I * (lam : ℂ) * b‖ := by
      change ‖(Complex.I * (lam : ℂ) * b) • e‖ = _; rw [norm_smul, hnorm_e, mul_one]
    have hzDot_n : ‖U.zDot‖ = ‖Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹‖ := by
      change ‖(Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹) • es‖ = _; rw [norm_smul, hnorm_es, mul_one]
    rw [norm_sq_eq, huDot_n, hvDot_n, hyDot_n, hzDot_n, hux, hyx, hyu, hUv0, hrpow_z,
      norm_smul, hnorm_es, mul_one, norm_smul, hnorm_e, mul_one, norm_zero]
    ring
  obtain ⟨h1, h2, h3⟩ := hsc n
  refine ⟨hΦ, ?_, ?_, ?_⟩
  · rwa [← Real.sqrt_sq (norm_nonneg F), hF_sq]
  · rwa [← Real.sqrt_sq (norm_nonneg U), hU_sq]
  · rwa [← Real.sqrt_sq (norm_nonneg U), hU_sq]

/-- **Refutation of `Lemma 9` (ii) for $\beta \in [0, 1/2)$**: the second-tube rotational
imaginary-shift estimate fails along the resonant eigenmode sequence for any $\alpha \in \mathbb{R}$
(in particular for all $\alpha \in [0, 1]$). -/
theorem not_dwcnt_lemma9_ii_of_lt_half (p : NanotubeCoefficients) {α β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hβ_lt : β < 1 / 2) :
    ¬ ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain), 1 < |lam| →
      |lam| * ‖neumannRpow p (1 / 2) U.1.z‖ ^ 2 + |lam| * ‖U.1.zDot‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ := by
  simp only [← mul_add]
  obtain ⟨C_F, M_U, hC_F, _, hbd⟩ := resonantStateSecond_bounds p α hβ
  exact not_weighted_bound_of_resonant_seq p (div_pos p.hb₂ p.hρ₄) hC_F hβ_lt
    (fun n ↦ ⟨resonantStateSecond p n, resonantStateSecond_mem_domain p α β n⟩)
    (fun V ↦ ‖neumannRpow p (1 / 2) V.1.z‖ ^ 2 + ‖V.1.zDot‖ ^ 2)
    (fun n ↦ (hbd n).1) (fun n ↦ (hbd n).2.1) (fun n ↦ (hbd n).2.2.2)

/-- **Failure of analyticity for $\beta \in [0, 1/2)$**: `dwcntSemigroup p α hα β hβ` is not an
analytic $C_0$-semigroup whenever $\beta < 1/2$, for any $\alpha \in [0, 1]$. -/
theorem not_dwcntSemigroup_isAnalytic_of_lt_half_right (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hβ_lt : β < 1 / 2) :
    ¬ (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.IsAnalyticSemigroup
      (isComplexLinear_dwcntSemigroup p α hα β hβ) := by
  let S := dwcntSemigroup p α hα β hβ
  let hS := isComplexLinear_dwcntSemigroup p α hα β hβ
  rw [S.toStronglyContinuousSemigroup.isAnalyticSemigroup_iff_limsup_imag_resolvent hS
    S.hasGrowthBound (fun ω ↦ by
      rw [complexGenerator_dwcntSemigroup]
      exact imag_mem_resolventSet_dwcntOperator p hα hβ ω),
    complexGenerator_dwcntSemigroup]
  obtain ⟨C_F, _, hC_F, _, hbd⟩ := resonantStateSecond_bounds p α hβ
  rw [(limsup_imag_resolvent_eq_top_of_resonant_seq p hα hβ (div_pos p.hb₂ p.hρ₄) hC_F
    (Real.sqrt_pos.mpr p.hb₂) hβ_lt
    (fun n ↦ ⟨resonantStateSecond p n, resonantStateSecond_mem_domain p α β n⟩)
    (fun n ↦ (hbd n).2.1) (fun n ↦ (hbd n).2.2.1)).2]
  exact lt_irrefl ⊤

/-- **Failure of bounded analyticity for $\beta \in [0, 1/2)$**: `dwcntSemigroup p α hα β hβ`
is not a bounded analytic $C_0$-semigroup whenever $\beta < 1/2$, for any $\alpha \in [0, 1]$. -/
theorem not_dwcntSemigroup_isBoundedAnalytic_of_lt_half_right (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hβ_lt : β < 1 / 2) :
    ¬ (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup
      (isComplexLinear_dwcntSemigroup p α hα β hβ) := fun hba ↦
  not_dwcntSemigroup_isAnalytic_of_lt_half_right p hα hβ hβ_lt hba.isAnalyticSemigroup

/-! ### 4. Combined Non-Analyticity, Sharp Characterization, and Physical Witnesses -/

/-- **Combined failure of analyticity on $[0, 1]^2 \setminus [1/2, 1]^2$**: whenever
$\alpha < 1/2$ or $\beta < 1/2$ with $\alpha, \beta \in [0, 1]$, `dwcntSemigroup p α hα β hβ` is
neither analytic nor bounded analytic. -/
theorem not_dwcntSemigroup_isAnalytic_of_not_mem_half_one (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hlt : α < 1 / 2 ∨ β < 1 / 2) :
    ¬ (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.IsAnalyticSemigroup
        (isComplexLinear_dwcntSemigroup p α hα β hβ) ∧
      ¬ (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup
        (isComplexLinear_dwcntSemigroup p α hα β hβ) := by
  rcases hlt with hα_lt | hβ_lt
  · exact ⟨not_dwcntSemigroup_isAnalytic_of_lt_half_left p hα hα_lt hβ,
      not_dwcntSemigroup_isBoundedAnalytic_of_lt_half_left p hα hα_lt hβ⟩
  · exact ⟨not_dwcntSemigroup_isAnalytic_of_lt_half_right p hα hβ hβ_lt,
      not_dwcntSemigroup_isBoundedAnalytic_of_lt_half_right p hα hβ hβ_lt⟩

/-- **Sharp characterization of analyticity for the DWCNT system on $[0, 1]^2$**:
for any positive physical coefficients `p` and $(\alpha, \beta) \in [0, 1]^2$, the DWCNT
contraction semigroup is analytic if and only if $\alpha \ge 1/2$ and $\beta \ge 1/2$. -/
theorem dwcntSemigroup_isAnalytic_iff (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.IsAnalyticSemigroup
      (isComplexLinear_dwcntSemigroup p α hα β hβ) ↔ 1 / 2 ≤ α ∧ 1 / 2 ≤ β := by
  refine ⟨fun h ↦ ?_, fun ⟨hα', hβ'⟩ ↦
    dwcntSemigroup_isAnalytic_of_mem_Icc_half_one p ⟨hα', hα.2⟩ ⟨hβ', hβ.2⟩⟩
  by_contra hnot
  rw [not_and_or, not_le, not_le] at hnot
  exact (not_dwcntSemigroup_isAnalytic_of_not_mem_half_one p hα hβ hnot).1 h

/-- **Sharp characterization of bounded analyticity for the DWCNT system on $[0, 1]^2$**:
for any positive physical coefficients `p` and $(\alpha, \beta) \in [0, 1]^2$, the DWCNT
contraction semigroup is bounded analytic if and only if $\alpha \ge 1/2$ and $\beta \ge 1/2$. -/
theorem dwcntSemigroup_isBoundedAnalytic_iff (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup
      (isComplexLinear_dwcntSemigroup p α hα β hβ) ↔ 1 / 2 ≤ α ∧ 1 / 2 ≤ β := by
  refine ⟨fun h ↦ ?_, fun ⟨hα', hβ'⟩ ↦
    dwcntSemigroup_isBoundedAnalytic_of_mem_Icc_half_one p ⟨hα', hα.2⟩ ⟨hβ', hβ.2⟩⟩
  by_contra hnot
  rw [not_and_or, not_le, not_le] at hnot
  exact (not_dwcntSemigroup_isAnalytic_of_not_mem_half_one p hα hβ hnot).2 h

/-- **Disproof of the literal statement of Theorem `AnaliticidadeS2`**
(`NanoarXiv10102025.tex:1016`): it is false that the DWCNT semigroup $S(t) = e^{t\mathbb{B}}$ is
analytic for all $(\alpha, \beta) \in [0, 1]^2$. -/
theorem not_dwcnt_analyticity_on_unit_square :
    ¬ ∀ (p : NanotubeCoefficients) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
      (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1),
      (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.IsAnalyticSemigroup
        (isComplexLinear_dwcntSemigroup p α hα β hβ) := fun hall ↦
  not_dwcntSemigroup_isAnalytic_of_lt_half_left NanotubeCoefficients.physical
    (α := 1 / 4) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (hall NanotubeCoefficients.physical (1 / 4) (by norm_num) (1 / 2) (by norm_num))

/-- Concrete physical counterexample witnesses on `NanotubeCoefficients.physical` at
$(\alpha, \beta) \in \{(1/4, 1/2), (1/2, 1/4), (1/4, 1/4)\}$: at all three points the DWCNT
semigroup is uniformly exponentially stable yet neither analytic nor bounded analytic. -/
theorem dwcntSemigroup_physical_nonanalytic_witness :
    let p := NanotubeCoefficients.physical
    ((dwcntSemigroup p (1 / 4) (by norm_num) (1 / 2)
          (by norm_num)).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ∧
        ¬ (dwcntSemigroup p (1 / 4) (by norm_num) (1 / 2)
            (by norm_num)).toStronglyContinuousSemigroup.IsAnalyticSemigroup
          (isComplexLinear_dwcntSemigroup p (1 / 4) (by norm_num) (1 / 2) (by norm_num)) ∧
        ¬ (dwcntSemigroup p (1 / 4) (by norm_num) (1 / 2)
            (by norm_num)).toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup
          (isComplexLinear_dwcntSemigroup p (1 / 4) (by norm_num) (1 / 2) (by norm_num))) ∧
      ((dwcntSemigroup p (1 / 2) (by norm_num) (1 / 4)
          (by norm_num)).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ∧
        ¬ (dwcntSemigroup p (1 / 2) (by norm_num) (1 / 4)
            (by norm_num)).toStronglyContinuousSemigroup.IsAnalyticSemigroup
          (isComplexLinear_dwcntSemigroup p (1 / 2) (by norm_num) (1 / 4) (by norm_num)) ∧
        ¬ (dwcntSemigroup p (1 / 2) (by norm_num) (1 / 4)
            (by norm_num)).toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup
          (isComplexLinear_dwcntSemigroup p (1 / 2) (by norm_num) (1 / 4) (by norm_num))) ∧
      ((dwcntSemigroup p (1 / 4) (by norm_num) (1 / 4)
          (by norm_num)).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ∧
        ¬ (dwcntSemigroup p (1 / 4) (by norm_num) (1 / 4)
            (by norm_num)).toStronglyContinuousSemigroup.IsAnalyticSemigroup
          (isComplexLinear_dwcntSemigroup p (1 / 4) (by norm_num) (1 / 4) (by norm_num)) ∧
        ¬ (dwcntSemigroup p (1 / 4) (by norm_num) (1 / 4)
            (by norm_num)).toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup
          (isComplexLinear_dwcntSemigroup p (1 / 4) (by norm_num) (1 / 4) (by norm_num))) :=
  ⟨⟨dwcntSemigroup_isUniformlyExponentiallyStable _ (by norm_num) (by norm_num),
      not_dwcntSemigroup_isAnalytic_of_not_mem_half_one _ (by norm_num) (by norm_num)
        (Or.inl (by norm_num))⟩,
    ⟨dwcntSemigroup_isUniformlyExponentiallyStable _ (by norm_num) (by norm_num),
      not_dwcntSemigroup_isAnalytic_of_not_mem_half_one _ (by norm_num) (by norm_num)
        (Or.inr (by norm_num))⟩,
    ⟨dwcntSemigroup_isUniformlyExponentiallyStable _ (by norm_num) (by norm_num),
      not_dwcntSemigroup_isAnalytic_of_not_mem_half_one _ (by norm_num) (by norm_num)
        (Or.inl (by norm_num))⟩⟩

end Papers.arxiv_2510_09865
