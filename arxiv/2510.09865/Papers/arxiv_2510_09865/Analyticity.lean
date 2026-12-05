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

public import Papers.arxiv_2510_09865.ExponentialStability
public import PaperLib.Analysis.SectorialCalculus.ImaginaryResolvent

import PaperLib.Analysis.PDE.IntervalLaplacian.Derivatives
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Analyticity of the Coupled DWCNT Semigroup on $[1/2, 1]^2$ and Section 7 Stability Corollary

Formalizes Section 5 (positive analyticity results, corrected rotational equipartition identities,
and corrected `Lemma 9`) and the Section 7 stability corollary of `arXiv:2510.09865v1` for
`dwcntOperator p α β` and `dwcntSemigroup p α hα β hβ` on `EnergyPhaseSpace p` under standard
Lean axioms: `liu_zheng_{analytic,bounded_analytic}_semigroup_iff`,
`dwcnt_lemma10_{first,second}`, `dwcnt_lemma9_{iii,iv}` (on $[0, 1]^2$),
`dwcnt_equipartition_{first,second}` (for $\alpha, \beta \le 1$), `dwcnt_lemma9_{i,ii}`
(on $[1/2, 1]$), `dwcnt_imag_resolvent_analytic_bound`,
`dwcntSemigroup_{isBoundedAnalytic,isAnalytic}_of_mem_Icc_half_one`,
`{,dwcnt_}isUniformlyExponentiallyStable_of_imag_analytic_bound`, and
`dwcntSemigroup_physical_analytic_witness`.

## Source correspondence & errata

* `NanoarXiv10102025.tex` (`arXiv:2510.09865v1`), Section 5 and Section 7.
* In Section 5 (`\label{Lemma9}(i)–(ii)`), the source drops the conjugate sign on $i\lambda$ in
  $\langle A_*^{1/2} \tilde{v}, A_*^{1/2} v \rangle$, getting a plus sign instead of the true
  minus sign in $\lambda (b_1 \|A_*^{1/2} v\|^2 - \rho_2 \|\tilde{v}\|^2)$
  (`dwcnt_equipartition_{first,second}`), and claims `Lemma 9(i)–(ii)` and analyticity on
  $[0, 1]^2$; we prove them on $[1/2, 1]^2$ and `Lemma 10`, `Lemma 9(iii)–(iv)` on $[0, 1]^2$.
-/

public section
noncomputable section
namespace Papers.arxiv_2510_09865

open Filter IntervalLaplacian Set TauCeti.Semigroups Topology
open scoped BigOperators InnerProductSpace LinearPMap NNReal Real

/-! ### Private Algebraic, Spectral, and Fourier Mode Helpers -/

private lemma norm_sq_real_add_mul_I (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

private lemma norm_ofReal_mul_inner (c : ℝ) (hc : 0 ≤ c) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x y : E) : ‖(c : ℂ) * ⟪x, y⟫_ℂ‖ ≤ c * ‖x‖ * ‖y‖ := by
  rw [norm_mul, Complex.norm_of_nonneg hc, mul_assoc]; gcongr; exact norm_inner_le_norm x y

private lemma mul_le_inv_of_le_sqrt_inv {c x y nx ny : ℝ} (hc : 0 ≤ c) (hx0 : 0 ≤ x)
    (hy0 : 0 ≤ y) (hx : x ≤ Real.sqrt c * nx) (hy : y ≤ Real.sqrt c * ny) :
    x * y ≤ c * (nx * ny) :=
  (mul_le_mul hx hy hy0 (hx0.trans hx)).trans_eq (by rw [mul_mul_mul_comm, Real.mul_self_sqrt hc])

private lemma norm_ofReal_mul_add_sq_le (a b : ℝ) (x y : ℂ) :
    ‖(a : ℂ) * x + (b : ℂ) * y‖ ^ 2 ≤ 2 * (a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2) := by
  have hx : ‖(a : ℂ) * x‖ ≤ |a| * ‖x‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hy : ‖(b : ℂ) * y‖ ≤ |b| * ‖y‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add hx hy)) 2,
    sq_nonneg (|a| * ‖x‖ - |b| * ‖y‖), sq_abs a, sq_abs b]

private lemma three_sq_add_le (a x b y c z : ℝ) :
    (a * x + b * y + c * z) ^ 2 ≤ 3 * (a ^ 2 * x ^ 2 + b ^ 2 * y ^ 2 + c ^ 2 * z ^ 2) := by
  nlinarith [sq_nonneg (a * x - b * y), sq_nonneg (b * y - c * z), sq_nonneg (c * z - a * x)]

private lemma abs_mul_three_sq_div_le {γ₁ ρ₁ σ lam : ℝ} (hγ₁ : 0 < γ₁) (hρ₁ : 0 < ρ₁)
    (hσ : 0 < σ) :
    |lam| * (3 * σ ^ 2) / ((γ₁ * σ ^ 2) ^ 2 + (lam * ρ₁) ^ 2) ≤ 3 / (2 * γ₁ * ρ₁) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (γ₁ * σ ^ 2 - |lam| * ρ₁), mul_pow lam ρ₁ 2, sq_abs lam]

private lemma sum_norm_sq_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ℕ ℂ E) (s : Finset ℕ) (x : E) : ∑ n ∈ s, ‖⟪b n, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  ((b.summable_norm_sq_inner x).sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans_eq
    (b.tsum_norm_sq_inner x)

private lemma sum_inner_sq_le_of_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ℕ ℂ E) (s : Finset ℕ) (x : E) {c m K : ℝ} (hc : 0 ≤ c)
    (hx : ‖x‖ ≤ Real.sqrt c * m) (hm : m ^ 2 ≤ K) : ∑ n ∈ s, ‖⟪b n, x⟫_ℂ‖ ^ 2 ≤ c * K :=
  (sum_norm_sq_inner_le b s x).trans <| (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans <| by
    rw [mul_pow, Real.sq_sqrt hc]; exact mul_le_mul_of_nonneg_left hm hc

private lemma sum_inner_mul_le_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ℕ ℂ E) (s : Finset ℕ) {x y : E} {cx cy mx my : ℝ}
    (hx : ‖x‖ ≤ cx * mx) (hy : ‖y‖ ≤ cy * my) :
    ∑ n ∈ s, ‖⟪b n, x⟫_ℂ‖ * ‖⟪b n, y⟫_ℂ‖ ≤ (cx * cy) * (mx * my) :=
  (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <| by
    rw [mul_pow]; exact (Finset.sum_mul_sq_le_sq_mul_sq s _ _).trans (mul_le_mul
      (sum_norm_sq_inner_le b s x) (sum_norm_sq_inner_le b s y) (by positivity)
      (sq_nonneg _))).trans ((mul_le_mul hx hy (norm_nonneg _)
        ((norm_nonneg _).trans hx)).trans_eq (by ring))

private lemma tsum_inner_basis_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ℕ ℂ E) (x : E) {w C : ℝ}
    (hbd : ∀ s : Finset ℕ, w * ∑ n ∈ s, ‖⟪b n, x⟫_ℂ‖ ^ 2 ≤ C) : w * ‖x‖ ^ 2 ≤ C := by
  rw [← b.tsum_norm_sq_inner x]
  exact le_of_tendsto ((b.summable_norm_sq_inner x).hasSum.tendsto_sum_nat.const_mul w)
    (Eventually.of_forall fun N ↦ hbd (Finset.range N))

private lemma mode_sq_bound {z u Q P : ℂ} {w c S K q₂ : ℝ} (hw : 0 ≤ w) (hz : 0 < ‖z‖)
    (heq : z * u = Q + P) (hQ : ‖Q‖ ^ 2 ≤ c * S) (hc : w * c / ‖z‖ ^ 2 ≤ K) (hS : 0 ≤ S)
    (hP : w * ‖P‖ / ‖z‖ ≤ q₂) : w * ‖u‖ ^ 2 ≤ K * S + 2 * q₂ * ‖u‖ := by
  rw [div_le_iff₀ (sq_pos_of_pos hz)] at hc; rw [div_le_iff₀ hz] at hP
  have hu : ‖z‖ * ‖u‖ ≤ ‖Q‖ + ‖P‖ := by rw [← norm_mul, heq]; exact norm_add_le Q P
  have h1 : ‖z‖ ^ 2 * ‖u‖ ^ 2 ≤ ‖Q‖ ^ 2 + 2 * (‖P‖ * ‖z‖) * ‖u‖ := by
    nlinarith [sq_nonneg (‖Q‖ - ‖z‖ * ‖u‖), mul_nonneg hz.le (norm_nonneg u)]
  have h1w : ‖z‖ ^ 2 * (w * ‖u‖ ^ 2) ≤ w * ‖Q‖ ^ 2 + 2 * ((w * ‖P‖) * ‖z‖ * ‖u‖) :=
    ((mul_le_mul_of_nonneg_left h1 hw).trans_eq (by ring)).trans_eq' (by ring)
  have hQ' : w * ‖Q‖ ^ 2 ≤ ‖z‖ ^ 2 * (K * S) := (mul_le_mul_of_nonneg_left hQ hw).trans
    (((mul_le_mul_of_nonneg_right hc hS).trans_eq' (mul_assoc _ _ _)).trans_eq (by ring))
  have hP' : 2 * ((w * ‖P‖) * ‖z‖ * ‖u‖) ≤ ‖z‖ ^ 2 * (2 * q₂ * ‖u‖) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hP hz.le) (norm_nonneg u)) zero_le_two).trans_eq (by ring)
  exact le_of_mul_le_mul_left (by linarith only [h1w, hQ', hP'] :
    ‖z‖ ^ 2 * (w * ‖u‖ ^ 2) ≤ ‖z‖ ^ 2 * (K * S + 2 * q₂ * ‖u‖)) (sq_pos_of_pos hz)

private lemma intervalFreq_ge_pi_div (p : NanotubeCoefficients) (n : ℕ) :
    Real.pi / p.l ≤ intervalFreq 0 p.l n := by
  rw [intervalFreq_apply, sub_zero]; exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_left Real.pi_pos.le (by exact_mod_cast Nat.succ_pos n)) p.hl.le

private lemma dirichlet_rpow_mem (p : NanotubeCoefficients) (r : ℝ) (n : ℕ) :
    intervalSineBasis 0 p.l p.hl n ∈ (dirichletRpow p r).domain :=
  LinearPMap.rpow_eigenbasis_mem_domain (isSelfAdjoint_dirichletLaplacian1D 0 p.l p.hl)
    (isNonnegative_dirichletLaplacian1D 0 p.l p.hl) _ (dirichlet_eigenbasis_spec 0 p.l p.hl) r n

private lemma neumann_rpow_mem (p : NanotubeCoefficients) (r : ℝ) (n : ℕ) :
    intervalCosineZeroMeanBasis 0 p.l p.hl n ∈ (neumannRpow p r).domain :=
  LinearPMap.rpow_eigenbasis_mem_domain (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) _
    (neumann_eigenbasis_spec 0 p.l p.hl) r n

private lemma neumann_rpow_es (p : NanotubeCoefficients) (r : ℝ) (n : ℕ) :
    neumannRpow p r ⟨_, neumann_rpow_mem p r n⟩ =
      ((intervalFreq 0 p.l n ^ (2 * r) : ℝ) : ℂ) • intervalCosineZeroMeanBasis 0 p.l p.hl n := by
  rw [LinearPMap.rpow_eigenbasis_apply (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) _ (neumann_eigenbasis_spec 0 p.l p.hl),
    intervalEigenvalue_apply, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (intervalFreq_pos p.hl n).le, Nat.cast_ofNat]

private lemma inner_neumann_rpow_eigenbasis (p : NanotubeCoefficients) (r : ℝ)
    (x : (neumannRpow p r).domain) (n : ℕ) :
    ⟪intervalCosineZeroMeanBasis 0 p.l p.hl n, neumannRpow p r x⟫_ℂ =
      ((intervalFreq 0 p.l n ^ (2 * r) : ℝ) : ℂ) *
        ⟪intervalCosineZeroMeanBasis 0 p.l p.hl n, (x : intervalZeroMeanL2 0 p.l p.hl)⟫_ℂ := by
  rw [LinearPMap.inner_eigenbasis_rpow_apply (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) _ (neumann_eigenbasis_spec 0 p.l p.hl),
    intervalEigenvalue_apply, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (intervalFreq_pos p.hl n).le]; congr 1

private lemma dsh_first_norm_sq_le (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ)
    (U : (dwcntOperator p α β).domain) :
    ‖dirichletDeriv p ⟨U.1.uDot, dwcntOperator_uDot_mem U⟩ - U.1.vDot‖ ^ 2 ≤
      p.γ₁⁻¹ * (‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
        ‖(U : EnergyPhaseSpace p)‖) :=
  (le_inv_mul_iff₀ p.hγ₁).mpr <| le_of_add_le_of_nonneg_left (le_of_add_le_of_nonneg_left
    (le_of_add_le_of_nonneg_left (dissipation_bound_dwcnt p hα hβ lam U)
      (mul_nonneg p.hγ₄.le (sq_nonneg _))) (mul_nonneg p.hγ₃.le (sq_nonneg _)))
    (mul_nonneg p.hγ₂.le (sq_nonneg _))

private lemma dsh_second_norm_sq_le (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ)
    (U : (dwcntOperator p α β).domain) :
    ‖dirichletDeriv p ⟨U.1.yDot, dwcntOperator_yDot_mem U⟩ - U.1.zDot‖ ^ 2 ≤
      p.γ₃⁻¹ * (‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
        ‖(U : EnergyPhaseSpace p)‖) :=
  (le_inv_mul_iff₀ p.hγ₃).mpr <| le_of_add_le_of_nonneg_right (le_of_add_le_of_nonneg_left
    (dissipation_bound_dwcnt p hα hβ lam U) (mul_nonneg p.hγ₄.le (sq_nonneg _)))
    (add_nonneg (mul_nonneg p.hγ₁.le (sq_nonneg _)) (mul_nonneg p.hγ₂.le (sq_nonneg _)))

/-! ### 1. Liu–Zheng Analyticity Characterizations -/

/-- **Liu–Zheng analyticity characterization (`LiuZAnalyticity`)**: a complex-linear
$C_0$-contraction semigroup $S(t)$ with $i\mathbb{R} \subseteq \rho(G)$ is analytic iff
$\limsup_{|\lambda| \to \infty} \|\lambda (i\lambda I - G)^{-1}\| < \infty$. -/
theorem liu_zheng_analytic_semigroup_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (hres : ∀ lam : ℝ, (lam : ℂ) * Complex.I ∈
      (S.toStronglyContinuousSemigroup.complexGenerator hS).resolventSet) :
    S.toStronglyContinuousSemigroup.IsAnalyticSemigroup hS ↔
      Filter.limsup (fun lam : ℝ ↦
        (‖(lam : ℂ) • (S.toStronglyContinuousSemigroup.complexGenerator hS).resolvent
          ((lam : ℂ) * Complex.I)‖ : EReal)) (Filter.cocompact ℝ) < ⊤ :=
  S.toStronglyContinuousSemigroup.isAnalyticSemigroup_iff_limsup_imag_resolvent hS
    S.hasGrowthBound hres

/-- **Liu–Zheng bounded analyticity characterization**: a complex-linear $C_0$-contraction
semigroup $S(t)$ with $i\mathbb{R} \subseteq \rho(G)$ is bounded analytic iff
$\limsup_{|\lambda| \to \infty} \|\lambda (i\lambda I - G)^{-1}\| < \infty$. -/
theorem liu_zheng_bounded_analytic_semigroup_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (hres : ∀ lam : ℝ, (lam : ℂ) * Complex.I ∈
      (S.toStronglyContinuousSemigroup.complexGenerator hS).resolventSet) :
    S.toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup hS ↔
      Filter.limsup (fun lam : ℝ ↦
        (‖(lam : ℂ) • (S.toStronglyContinuousSemigroup.complexGenerator hS).resolvent
          ((lam : ℂ) * Complex.I)‖ : EReal)) (Filter.cocompact ℝ) < ⊤ :=
  S.isBoundedAnalyticSemigroup_iff_limsup_imag_resolvent hS hres

/-! ### 2. Estimates for All $(\alpha, \beta) \in [0, 1]^2$ (`Lemma 10` & `Lemma 9 (iii)–(iv)`) -/

private lemma strain_imag_shift_bound {p : NanotubeCoefficients} {γ κ δ lam C₀ : ℝ}
    (hγ : 0 < γ) (hκ : 0 < κ) (hδ : 0 < δ) (hlam : δ < |lam|)
    (sh dsh shF : intervalZeroMeanL2 0 p.l p.hl)
    (heq : ((lam : ℂ) * Complex.I) • sh = dsh + shF)
    (hdiss : γ * ‖dsh‖ ^ 2 ≤ C₀) (hsh_le : ‖shF‖ * ‖sh‖ ≤ κ⁻¹ * C₀) :
    |lam| * ‖sh‖ ^ 2 ≤ (δ⁻¹ * γ⁻¹ + 2 * κ⁻¹) * C₀ := by
  have habs : |lam| * ‖sh‖ ^ 2 = |(⟪((lam : ℂ) * Complex.I) • sh, sh⟫_ℂ).im| := by
    rw [inner_smul_left, Complex.mul_im,
      show (starRingEnd ℂ ((lam : ℂ) * Complex.I)).re = 0 by simp,
      show (starRingEnd ℂ ((lam : ℂ) * Complex.I)).im = -lam by simp,
      show (⟪sh, sh⟫_ℂ).re = ‖sh‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) sh).symm]; simp [abs_mul]
  have him : |(⟪((lam : ℂ) * Complex.I) • sh, sh⟫_ℂ).im| ≤ ‖dsh‖ * ‖sh‖ + ‖shF‖ * ‖sh‖ := by
    rw [heq, inner_add_left]; exact (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans
      (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)))
  have hyoung : ‖dsh‖ * ‖sh‖ ≤ (δ / 2) * ‖sh‖ ^ 2 + (1 / (2 * δ)) * ‖dsh‖ ^ 2 := by
    linarith [div_nonneg (sq_nonneg (δ * ‖sh‖ - ‖dsh‖)) (mul_pos zero_lt_two hδ).le,
      show (δ * ‖sh‖ - ‖dsh‖) ^ 2 / (2 * δ) = (δ / 2) * ‖sh‖ ^ 2 + (1 / (2 * δ)) * ‖dsh‖ ^ 2 -
        ‖dsh‖ * ‖sh‖ by field_simp [hδ.ne']; ring]
  linarith [mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hγ).2 hdiss)
      (by positivity : 0 ≤ 1 / (2 * δ)),
    (by gcongr : (δ / 2) * ‖sh‖ ^ 2 ≤ (|lam| / 2) * ‖sh‖ ^ 2),
    show (δ⁻¹ * γ⁻¹ + 2 * κ⁻¹) * C₀ = 2 * ((1 / (2 * δ) * γ⁻¹ + κ⁻¹) * C₀) by field_simp [hδ.ne']]

private lemma dwcnt_lemma10_aux {p : NanotubeCoefficients} {α β δ γ κ : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) (hκ : 0 < κ)
    (sh : EnergyPhaseSpace p →ₗ[ℂ] intervalZeroMeanL2 0 p.l p.hl)
    (dsh : (dwcntOperator p α β).domain → intervalZeroMeanL2 0 p.l p.hl)
    (hsh_le : ∀ V : EnergyPhaseSpace p, ‖sh V‖ ≤ Real.sqrt κ⁻¹ * ‖V‖)
    (hdsh_le : ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain),
      ‖dsh U‖ ^ 2 ≤ γ⁻¹ * (‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) -
        dwcntOperator p α β U‖ * ‖(U : EnergyPhaseSpace p)‖))
    (heq : ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain),
      sh (((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U) =
        ((lam : ℂ) * Complex.I) • sh U.1 - dsh U) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain), δ < |lam| →
      |lam| * ‖sh U.1‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ := by
  refine ⟨δ⁻¹ * γ⁻¹ + 2 * κ⁻¹, by positivity, fun lam U hlam ↦ ?_⟩
  set F := ((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U
  rw [mul_assoc]; exact strain_imag_shift_bound hγ hκ hδ hlam _ _ _ (by rw [heq]; abel)
    ((le_inv_mul_iff₀ hγ).1 (hdsh_le lam U))
    (mul_le_inv_of_le_sqrt_inv (inv_nonneg.mpr hκ.le) (norm_nonneg _) (norm_nonneg _)
      (hsh_le F) (hsh_le U.1))

/-- **Lemma 10 (i)**: for $(\alpha, \beta) \in [0, 1]^2$, $\delta > 0$, and $|\lambda| > \delta$,
$|\lambda| \|u_x - v\|^2 \le C_\delta \|(i\lambda I - \mathbb{B}) U\| \|U\|$. -/
theorem dwcnt_lemma10_first (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain), δ < |lam| →
      |lam| * ‖uxMinusV p U.1‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ :=
  dwcnt_lemma10_aux hδ p.hγ₁ p.hκ₁ (uxMinusV p)
    (fun U ↦ dirichletDeriv p ⟨U.1.uDot, dwcntOperator_uDot_mem U⟩ - U.1.vDot)
    (norm_uxMinusV_le (p := p)) (dsh_first_norm_sq_le p hα hβ) fun lam U ↦ by
      simp only [(uxMinusV p).map_sub, (uxMinusV p).map_smul, uxMinusV_apply,
        dwcntOperator_apply_u, dwcntOperator_apply_v]

/-- **Lemma 10 (ii)**: for $(\alpha, \beta) \in [0, 1]^2$, $\delta > 0$, and $|\lambda| > \delta$,
$|\lambda| \|y_x - z\|^2 \le C_\delta \|(i\lambda I - \mathbb{B}) U\| \|U\|$. -/
theorem dwcnt_lemma10_second (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain), δ < |lam| →
      |lam| * ‖yxMinusZ p U.1‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ :=
  dwcnt_lemma10_aux hδ p.hγ₃ p.hκ₂ (yxMinusZ p)
    (fun U ↦ dirichletDeriv p ⟨U.1.yDot, dwcntOperator_yDot_mem U⟩ - U.1.zDot)
    (norm_yxMinusZ_le (p := p)) (dsh_second_norm_sq_le p hα hβ) fun lam U ↦ by
      simp only [(yxMinusZ p).map_sub, (yxMinusZ p).map_smul, yxMinusZ_apply,
        dwcntOperator_apply_y, dwcntOperator_apply_z]

private lemma transverse_vel_imag_shift_bound {p : NanotubeCoefficients} {ρ₁ ρ₂ κ γ₁ cm C₀ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hκ : 0 < κ) (hγ₁ : 0 < γ₁) (hC₀ : 0 < C₀) :
    ∃ C > 0, ∀ (lam nU nF : ℝ), 0 ≤ nU → 0 ≤ nF →
      ∀ {uDot FuDot BuDot : intervalL2 0 p.l} {huDot : uDot ∈ (dirichletRpow p (1 / 2)).domain}
        {vDot sh : intervalZeroMeanL2 0 p.l p.hl} {ymu : intervalL2 0 p.l},
        FuDot = ((lam : ℂ) * Complex.I) • uDot - BuDot →
        (∀ φ : (dirichletRpow p (1 / 2)).domain,
          (ρ₁ : ℂ) * ⟪(φ : intervalL2 0 p.l), BuDot⟫_ℂ =
            -(κ : ℂ) * ⟪dirichletDeriv p φ, sh⟫_ℂ -
            (γ₁ : ℂ) * ⟪dirichletDeriv p φ, dirichletDeriv p ⟨uDot, huDot⟩ - vDot⟫_ℂ +
            (cm : ℂ) * ⟪(φ : intervalL2 0 p.l), ymu⟫_ℂ) →
        ‖uDot‖ ≤ Real.sqrt ρ₁⁻¹ * nU → ‖FuDot‖ ≤ Real.sqrt ρ₁⁻¹ * nF →
        ‖vDot‖ ≤ Real.sqrt ρ₂⁻¹ * nU → ‖sh‖ ≤ Real.sqrt κ⁻¹ * nU →
        ‖ymu‖ ≤ Real.sqrt p.m⁻¹ * nU → nU ^ 2 ≤ C₀ * (nF * nU) →
        |lam| * ‖uDot‖ ^ 2 ≤ C * nF * nU := by
  have := p.hl; have := p.hm; have := Real.pi_pos; have := abs_nonneg cm
  refine ⟨(3 / (2 * γ₁ * ρ₁)) * (κ ^ 2 * (κ⁻¹ * C₀) + γ₁ ^ 2 * (ρ₂⁻¹ * C₀) +
      (|cm| * (p.l / Real.pi)) ^ 2 * (p.m⁻¹ * C₀)) + 2 * ρ₁⁻¹,
    by positivity, fun lam nU nF hnU hnF uDot FuDot BuDot huDot vDot sh ymu hFuDot hBu
      huDot_le hFuDot_le hvDot_le hsh_le hymu_le hU_sq ↦ ?_⟩
  set e := intervalSineBasis 0 p.l p.hl; set es := intervalCosineZeroMeanBasis 0 p.l p.hl
  set σ := intervalFreq 0 p.l; let M := nF * nU
  have hmode (n : ℕ) : (((γ₁ * σ n ^ 2 : ℝ) : ℂ) + ((lam * ρ₁ : ℝ) : ℂ) * Complex.I) *
      ⟪e n, uDot⟫_ℂ = (-(κ * σ n : ℂ) * ⟪es n, sh⟫_ℂ + (γ₁ * σ n : ℂ) * ⟪es n, vDot⟫_ℂ +
        (cm : ℂ) * ⟪e n, ymu⟫_ℂ) + (ρ₁ : ℂ) * ⟪e n, FuDot⟫_ℂ := by
    have hid := hBu ⟨e n, dirichlet_rpow_mem p (1 / 2) n⟩
    have hdu : ⟪es n, dirichletDeriv p ⟨uDot, huDot⟩⟫_ℂ = (σ n : ℂ) * ⟪e n, uDot⟫_ℂ := by
      rw [← es.repr_apply_apply, intervalCosineZeroMeanBasis_repr_dirichletDeriv1D,
        e.repr_apply_apply]
    rw [show BuDot = ((lam : ℂ) * Complex.I) • uDot - FuDot by rw [hFuDot]; abel,
      inner_sub_right, inner_smul_right (𝕜 := ℂ), dirichletDeriv1D_intervalSineBasis,
      inner_smul_left, inner_smul_left, inner_sub_right, hdu, Complex.conj_ofReal] at hid
    push_cast; linear_combination hid
  have hpt (n : ℕ) : |lam| * ‖⟪e n, uDot⟫_ℂ‖ ^ 2 ≤
      (3 / (2 * γ₁ * ρ₁)) * (κ ^ 2 * ‖⟪es n, sh⟫_ℂ‖ ^ 2 + γ₁ ^ 2 * ‖⟪es n, vDot⟫_ℂ‖ ^ 2 +
        (|cm| * (p.l / Real.pi)) ^ 2 * ‖⟪e n, ymu⟫_ℂ‖ ^ 2) +
      2 * (‖⟪e n, FuDot⟫_ℂ‖ * ‖⟪e n, uDot⟫_ℂ‖) := by
    let z := ((γ₁ * σ n ^ 2 : ℝ) : ℂ) + ((lam * ρ₁ : ℝ) : ℂ) * Complex.I
    let R := -(κ * σ n : ℂ) * ⟪es n, sh⟫_ℂ + (γ₁ * σ n : ℂ) * ⟪es n, vDot⟫_ℂ +
      (cm : ℂ) * ⟪e n, ymu⟫_ℂ
    have hzn_sq : ‖z‖ ^ 2 = (γ₁ * σ n ^ 2) ^ 2 + (lam * ρ₁) ^ 2 := norm_sq_real_add_mul_I _ _
    have hσ_pos := intervalFreq_pos p.hl n
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ by
      have : 0 < ‖z‖ ^ 2 := hzn_sq ▸ add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
      simp [h] at this
    have hR_sq : ‖R‖ ^ 2 ≤ (3 * σ n ^ 2) * (κ ^ 2 * ‖⟪es n, sh⟫_ℂ‖ ^ 2 +
        γ₁ ^ 2 * ‖⟪es n, vDot⟫_ℂ‖ ^ 2 + (|cm| * (p.l / Real.pi)) ^ 2 * ‖⟪e n, ymu⟫_ℂ‖ ^ 2) := by
      have hone : 1 ≤ (p.l / Real.pi) * σ n :=
        (mul_le_mul_of_nonneg_left (intervalFreq_ge_pi_div p n) (by positivity)).trans_eq'
          (by field_simp [p.hl.ne', Real.pi_pos.ne'])
      have htri : ‖R‖ ≤ σ n * (κ * ‖⟪es n, sh⟫_ℂ‖ + γ₁ * ‖⟪es n, vDot⟫_ℂ‖ +
          (|cm| * (p.l / Real.pi)) * ‖⟪e n, ymu⟫_ℂ‖) := by
        have h1 : ‖-(κ * σ n : ℂ) * ⟪es n, sh⟫_ℂ‖ = (κ * σ n) * ‖⟪es n, sh⟫_ℂ‖ := by
          rw [norm_mul, norm_neg, Complex.norm_mul, Complex.norm_of_nonneg hκ.le,
            Complex.norm_of_nonneg hσ_pos.le]
        have h2 : ‖(γ₁ * σ n : ℂ) * ⟪es n, vDot⟫_ℂ‖ = (γ₁ * σ n) * ‖⟪es n, vDot⟫_ℂ‖ := by
          rw [norm_mul, Complex.norm_mul, Complex.norm_of_nonneg hγ₁.le,
            Complex.norm_of_nonneg hσ_pos.le]
        have h3 : ‖(cm : ℂ) * ⟪e n, ymu⟫_ℂ‖ ≤
            ((|cm| * (p.l / Real.pi)) * σ n) * ‖⟪e n, ymu⟫_ℂ‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right
            ((le_mul_of_one_le_right (abs_nonneg cm) hone).trans_eq (by ring)) (norm_nonneg _)
        exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add h1.le h2.le)) h3)).trans_eq (by ring)
      calc ‖R‖ ^ 2 ≤ (σ n * (κ * ‖⟪es n, sh⟫_ℂ‖ + γ₁ * ‖⟪es n, vDot⟫_ℂ‖ +
              (|cm| * (p.l / Real.pi)) * ‖⟪e n, ymu⟫_ℂ‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ = σ n ^ 2 * (κ * ‖⟪es n, sh⟫_ℂ‖ + γ₁ * ‖⟪es n, vDot⟫_ℂ‖ +
              (|cm| * (p.l / Real.pi)) * ‖⟪e n, ymu⟫_ℂ‖) ^ 2 := by ring
        _ ≤ σ n ^ 2 * (3 * (κ ^ 2 * ‖⟪es n, sh⟫_ℂ‖ ^ 2 + γ₁ ^ 2 * ‖⟪es n, vDot⟫_ℂ‖ ^ 2 +
              (|cm| * (p.l / Real.pi)) ^ 2 * ‖⟪e n, ymu⟫_ℂ‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (three_sq_add_le _ _ _ _ _ _) (sq_nonneg _)
        _ = _ := by ring
    have hlam_ρ : |lam| * ‖(ρ₁ : ℂ) * ⟪e n, FuDot⟫_ℂ‖ / ‖z‖ ≤ ‖⟪e n, FuDot⟫_ℂ‖ := by
      have h1 : |lam| * ρ₁ ≤ ‖z‖ := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg z) <| by
        rw [hzn_sq, mul_pow, sq_abs]; linarith [sq_nonneg (γ₁ * σ n ^ 2)]
      rw [norm_mul, Complex.norm_of_nonneg hρ₁.le, div_le_iff₀ hz_pos]
      nlinarith [norm_nonneg ⟪e n, FuDot⟫_ℂ]
    exact (mode_sq_bound (abs_nonneg lam) hz_pos (hmode n) hR_sq
      (hzn_sq ▸ abs_mul_three_sq_div_le hγ₁ hρ₁ hσ_pos) (by positivity) hlam_ρ).trans_eq (by ring)
  refine tsum_inner_basis_bound e uDot fun s ↦ ?_
  have hsum := Finset.sum_le_sum fun n (_ : n ∈ s) ↦ hpt n
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hsh := sum_inner_sq_le_of_sq es s _ (inv_nonneg.mpr hκ.le) hsh_le hU_sq
  have hv := sum_inner_sq_le_of_sq es s _ (inv_nonneg.mpr hρ₂.le) hvDot_le hU_sq
  have hym := sum_inner_sq_le_of_sq e s _ (inv_nonneg.mpr p.hm.le) hymu_le hU_sq
  have hu := (sum_inner_mul_le_mul e s hFuDot_le huDot_le).trans_eq
    (by rw [Real.mul_self_sqrt (inv_nonneg.mpr hρ₁.le)])
  have : 0 ≤ 3 / (2 * γ₁ * ρ₁) := by positivity
  calc _ ≤ (3 / (2 * γ₁ * ρ₁)) * (κ ^ 2 * (κ⁻¹ * (C₀ * M)) + γ₁ ^ 2 * (ρ₂⁻¹ * (C₀ * M)) +
        (|cm| * (p.l / Real.pi)) ^ 2 * (p.m⁻¹ * (C₀ * M))) + 2 * (ρ₁⁻¹ * M) :=
      hsum.trans (by gcongr)
    _ = _ := by dsimp only [M]; ring

/-- **Lemma 9 (iii)**: for $(\alpha, \beta) \in [0, 1]^2$, $\delta > 0$, and $|\lambda| > \delta$,
$|\lambda| \|\tilde{u}\|^2 \le C_\delta \|(i\lambda I - \mathbb{B}) U\| \|U\|$. -/
theorem dwcnt_lemma9_iii (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain), δ < |lam| →
      |lam| * ‖U.1.uDot‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ := by
  obtain ⟨C₀, hC₀, hbd₀⟩ := dwcnt_imag_shift_coercive_bound p hα hβ hδ
  obtain ⟨C, hC, haux⟩ :=
    transverse_vel_imag_shift_bound (p := p) (cm := p.m) p.hρ₁ p.hρ₂ p.hκ₁ p.hγ₁ hC₀
  refine ⟨C, hC, fun lam U hlam ↦ ?_⟩
  set F := ((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U
  exact haux lam _ _ (norm_nonneg _) (norm_nonneg _) (huDot := dwcntOperator_uDot_mem U)
    (BuDot := (dwcntOperator p α β U).uDot) (by simp only [F, sub_uDot, smul_uDot])
    (inner_dwcntOperator_uDot_right U) (norm_uDot_le U.1) (norm_uDot_le F)
    (norm_vDot_le U.1) (norm_uxMinusV_le U.1) (norm_yMinusU_le U.1)
    ((hbd₀ lam U hlam).trans_eq (mul_assoc _ _ _))

/-- **Lemma 9 (iv)**: for $(\alpha, \beta) \in [0, 1]^2$, $\delta > 0$, and $|\lambda| > \delta$,
$|\lambda| \|\tilde{y}\|^2 \le C_\delta \|(i\lambda I - \mathbb{B}) U\| \|U\|$. -/
theorem dwcnt_lemma9_iv (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain), δ < |lam| →
      |lam| * ‖U.1.yDot‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ := by
  obtain ⟨C₀, hC₀, hbd₀⟩ := dwcnt_imag_shift_coercive_bound p hα hβ hδ
  obtain ⟨C, hC, haux⟩ :=
    transverse_vel_imag_shift_bound (p := p) (cm := -p.m) p.hρ₃ p.hρ₄ p.hκ₂ p.hγ₃ hC₀
  refine ⟨C, hC, fun lam U hlam ↦ ?_⟩
  set F := ((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U
  exact haux lam _ _ (norm_nonneg _) (norm_nonneg _) (huDot := dwcntOperator_yDot_mem U)
    (BuDot := (dwcntOperator p α β U).yDot) (by simp only [F, sub_yDot, smul_yDot])
    (fun φ ↦ by rw [inner_dwcntOperator_yDot_right U φ, Complex.ofReal_neg]; ring)
    (norm_yDot_le U.1) (norm_yDot_le F) (norm_zDot_le U.1) (norm_yxMinusZ_le U.1)
    (norm_yMinusU_le U.1) ((hbd₀ lam U hlam).trans_eq (mul_assoc _ _ _))

/-! ### 3. Corrected Rotational Equipartition and `Lemma 9 (i)–(ii)` on $[1/2, 1]$ -/

private def RotationalWeakEq (p : NanotubeCoefficients) (ρ₂ b γ₂ κ γ₁ σ_exp : ℝ)
    (hσ : σ_exp ≤ 1) (v : (neumannRpow p (1 / 2)).domain)
    {vDot : intervalZeroMeanL2 0 p.l p.hl} (hvDot : vDot ∈ (neumannRpow p (1 / 2)).domain)
    (BvDot sh dsh : intervalZeroMeanL2 0 p.l p.hl) : Prop :=
  ∀ ψ : (neumannRpow p (1 / 2)).domain,
    (ρ₂ : ℂ) * ⟪(ψ : intervalZeroMeanL2 0 p.l p.hl), BvDot⟫_ℂ =
      -(b : ℂ) * ⟪neumannRpow p (1 / 2) ψ, neumannRpow p (1 / 2) v⟫_ℂ -
      (γ₂ : ℂ) * ⟪neumannRpow p (σ_exp / 2) ⟨(ψ : _), neumannRpow_domain_le p (by linarith) ψ.2⟩,
        neumannRpow p (σ_exp / 2) ⟨vDot, neumannRpow_domain_le p (by linarith) hvDot⟩⟫_ℂ +
      (κ : ℂ) * ⟪(ψ : intervalZeroMeanL2 0 p.l p.hl), sh⟫_ℂ +
      (γ₁ : ℂ) * ⟪(ψ : intervalZeroMeanL2 0 p.l p.hl), dsh⟫_ℂ

private lemma neumannHalf_sub_eq {p : NanotubeCoefficients} {lam : ℝ}
    {v Fv : (neumannRpow p (1 / 2)).domain} {vDot : intervalZeroMeanL2 0 p.l p.hl}
    (hvDot : vDot ∈ (neumannRpow p (1 / 2)).domain)
    (hFv : Fv = ((lam : ℂ) * Complex.I) • v - ⟨vDot, hvDot⟩) :
    neumannRpow p (1 / 2) ⟨vDot, hvDot⟩ =
      ((lam : ℂ) * Complex.I) • neumannRpow p (1 / 2) v - neumannRpow p (1 / 2) Fv := by
  rw [show (⟨vDot, hvDot⟩ : (neumannRpow p (1 / 2)).domain) = ((lam : ℂ) * Complex.I) • v - Fv by
    rw [hFv]; abel, (neumannRpow p (1 / 2)).map_sub, (neumannRpow p (1 / 2)).map_smul]

private lemma rotational_equipartition_aux {p : NanotubeCoefficients}
    {ρ₂ b γ₂ κ γ₁ σ_exp lam : ℝ} {hσ : σ_exp ≤ 1}
    {v Fv : (neumannRpow p (1 / 2)).domain}
    {vDot FvDot BvDot sh dsh : intervalZeroMeanL2 0 p.l p.hl}
    {hvDot : vDot ∈ (neumannRpow p (1 / 2)).domain}
    (hFv : Fv = ((lam : ℂ) * Complex.I) • v - ⟨vDot, hvDot⟩)
    (hFvDot : FvDot = ((lam : ℂ) * Complex.I) • vDot - BvDot)
    (hBv : RotationalWeakEq p ρ₂ b γ₂ κ γ₁ σ_exp hσ v hvDot BvDot sh dsh) :
    lam * (b * ‖neumannRpow p (1 / 2) v‖ ^ 2 - ρ₂ * ‖vDot‖ ^ 2) =
      -((ρ₂ : ℂ) * ⟪vDot, FvDot⟫_ℂ +
        (b : ℂ) * ⟪neumannRpow p (1 / 2) Fv, neumannRpow p (1 / 2) v⟫_ℂ +
        (κ : ℂ) * ⟪vDot, sh⟫_ℂ + (γ₁ : ℂ) * ⟪vDot, dsh⟫_ℂ).im := by
  have hiv := hBv ⟨vDot, hvDot⟩
  rw [show BvDot = ((lam : ℂ) * Complex.I) • vDot - FvDot by rw [hFvDot]; abel,
    inner_sub_right, inner_smul_right (𝕜 := ℂ), neumannHalf_sub_eq hvDot hFv,
    inner_sub_left, inner_smul_left,
    show starRingEnd ℂ ((lam : ℂ) * Complex.I) = -((lam : ℂ) * Complex.I) by simp] at hiv
  have him := congrArg Complex.im hiv
  simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.neg_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul,
    sub_zero, add_zero, zero_add, neg_zero,
    show (⟪vDot, vDot⟫_ℂ).re = ‖vDot‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm,
    show (⟪neumannRpow p (1 / 2) v, neumannRpow p (1 / 2) v⟫_ℂ).re =
      ‖neumannRpow p (1 / 2) v‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm,
    show ∀ x : intervalZeroMeanL2 0 p.l p.hl, (⟪x, x⟫_ℂ).im = 0 from
      fun x ↦ by simpa using inner_self_im (𝕜 := ℂ) x] at him ⊢; linarith

/-- **Corrected first-tube rotational equipartition identity**: for $\alpha \le 1$, $\beta$,
and $\lambda \in \mathbb{R}$,
$\lambda(b_1 \|A_*^{1/2} v\|^2 - \rho_2 \|\tilde{v}\|^2) =
-\mathrm{Im}(\rho_2 \langle \tilde{v}, f^4 \rangle +
b_1 \langle A_*^{1/2} f^3, A_*^{1/2} v \rangle +
\kappa_1 \langle \tilde{v}, u_x - v \rangle +
\gamma_1 \langle \tilde{v}, \tilde{u}_x - \tilde{v} \rangle)$. -/
theorem dwcnt_equipartition_first (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ≤ 1) (lam : ℝ) (U : (dwcntOperator p α β).domain) :
    let F := ((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U
    lam * (p.b₁ * ‖neumannRpow p (1 / 2) U.1.v‖ ^ 2 - p.ρ₂ * ‖U.1.vDot‖ ^ 2) =
      -((p.ρ₂ : ℂ) * ⟪U.1.vDot, F.vDot⟫_ℂ +
        (p.b₁ : ℂ) * ⟪neumannRpow p (1 / 2) F.v, neumannRpow p (1 / 2) U.1.v⟫_ℂ +
        (p.κ₁ : ℂ) * ⟪U.1.vDot, uxMinusV p U.1⟫_ℂ +
        (p.γ₁ : ℂ) * ⟪U.1.vDot,
          dirichletDeriv p ⟨U.1.uDot, dwcntOperator_uDot_mem U⟩ - U.1.vDot⟫_ℂ).im :=
  rotational_equipartition_aux (hσ := hα) (hvDot := dwcntOperator_vDot_mem U)
    (by simp only [sub_v, smul_v, dwcntOperator_apply_v])
    (by simp only [sub_vDot, smul_vDot]) (inner_dwcntOperator_vDot_right hα U)

/-- **Corrected second-tube rotational equipartition identity**: for $\alpha$, $\beta \le 1$,
and $\lambda \in \mathbb{R}$,
$\lambda(b_2 \|A_*^{1/2} z\|^2 - \rho_4 \|\tilde{z}\|^2) =
-\mathrm{Im}(\rho_4 \langle \tilde{z}, f^8 \rangle +
b_2 \langle A_*^{1/2} f^7, A_*^{1/2} z \rangle +
\kappa_2 \langle \tilde{z}, y_x - z \rangle +
\gamma_3 \langle \tilde{z}, \tilde{y}_x - \tilde{z} \rangle)$. -/
theorem dwcnt_equipartition_second (p : NanotubeCoefficients) {α β : ℝ}
    (hβ : β ≤ 1) (lam : ℝ) (U : (dwcntOperator p α β).domain) :
    let F := ((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U
    lam * (p.b₂ * ‖neumannRpow p (1 / 2) U.1.z‖ ^ 2 - p.ρ₄ * ‖U.1.zDot‖ ^ 2) =
      -((p.ρ₄ : ℂ) * ⟪U.1.zDot, F.zDot⟫_ℂ +
        (p.b₂ : ℂ) * ⟪neumannRpow p (1 / 2) F.z, neumannRpow p (1 / 2) U.1.z⟫_ℂ +
        (p.κ₂ : ℂ) * ⟪U.1.zDot, yxMinusZ p U.1⟫_ℂ +
        (p.γ₃ : ℂ) * ⟪U.1.zDot,
          dirichletDeriv p ⟨U.1.yDot, dwcntOperator_yDot_mem U⟩ - U.1.zDot⟫_ℂ).im :=
  rotational_equipartition_aux (hσ := hβ) (hvDot := dwcntOperator_zDot_mem U)
    (by simp only [sub_z, smul_z, dwcntOperator_apply_z])
    (by simp only [sub_zDot, smul_zDot]) (inner_dwcntOperator_zDot_right hβ U)

private lemma rotational_mode_identity_aux {p : NanotubeCoefficients}
    {ρ₂ b γ₂ κ γ₁ σ_exp lam : ℝ} {hσ : σ_exp ≤ 1}
    {v Fv : (neumannRpow p (1 / 2)).domain}
    {vDot FvDot BvDot sh dsh : intervalZeroMeanL2 0 p.l p.hl}
    {hvDot : vDot ∈ (neumannRpow p (1 / 2)).domain}
    (hFv : Fv = ((lam : ℂ) * Complex.I) • v - ⟨vDot, hvDot⟩)
    (hFvDot : FvDot = ((lam : ℂ) * Complex.I) • vDot - BvDot)
    (hBv : RotationalWeakEq p ρ₂ b γ₂ κ γ₁ σ_exp hσ v hvDot BvDot sh dsh) (n : ℕ) :
    let es := intervalCosineZeroMeanBasis 0 p.l p.hl; let σ := intervalFreq 0 p.l n
    (((b * σ ^ 2 - ρ₂ * lam ^ 2 : ℝ) : ℂ) +
        ((lam * γ₂ * σ ^ (2 * σ_exp) : ℝ) : ℂ) * Complex.I) * ⟪es n, vDot⟫_ℂ =
      (((lam : ℂ) * Complex.I) * ((κ : ℂ) * ⟪es n, sh⟫_ℂ + (γ₁ : ℂ) * ⟪es n, dsh⟫_ℂ)) +
      (((lam : ℂ) * Complex.I) * ((ρ₂ : ℂ) * ⟪es n, FvDot⟫_ℂ) -
        (b * σ : ℂ) * ⟪es n, neumannRpow p (1 / 2) Fv⟫_ℂ) := by
  intro es σ
  have hiv := hBv ⟨es n, neumann_rpow_mem p (1 / 2) n⟩
  have hr1 : neumannRpow p (1 / 2) ⟨es n, neumann_rpow_mem p (1 / 2) n⟩ = (σ : ℂ) • es n := by
    rw [neumann_rpow_es, show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hr2 : neumannRpow p (σ_exp / 2)
      ⟨es n, neumannRpow_domain_le p (by linarith) (neumann_rpow_mem p (1 / 2) n)⟩ =
      ((σ ^ σ_exp : ℝ) : ℂ) • es n := by
    rw [neumann_rpow_es, show 2 * (σ_exp / 2) = σ_exp by ring]
  have hr3 : ⟪es n, neumannRpow p (σ_exp / 2)
      ⟨vDot, neumannRpow_domain_le p (by linarith) hvDot⟩⟫_ℂ =
      ((σ ^ σ_exp : ℝ) : ℂ) * ⟪es n, vDot⟫_ℂ := by
    rw [inner_neumann_rpow_eigenbasis, show 2 * (σ_exp / 2) = σ_exp by ring]
  have hFv_half : ((lam : ℂ) * Complex.I) * ⟪es n, neumannRpow p (1 / 2) v⟫_ℂ =
      (σ : ℂ) * ⟪es n, vDot⟫_ℂ + ⟪es n, neumannRpow p (1 / 2) Fv⟫_ℂ := by
    have h := congrArg (fun w ↦ ⟪es n, w⟫_ℂ) (neumannHalf_sub_eq hvDot hFv)
    rw [inner_sub_right, inner_smul_right (𝕜 := ℂ), inner_neumann_rpow_eigenbasis,
      show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h; linear_combination -h
  dsimp only at hiv
  rw [show BvDot = ((lam : ℂ) * Complex.I) • vDot - FvDot by rw [hFvDot]; abel, inner_sub_right,
    inner_smul_right (𝕜 := ℂ), hr1, hr2, inner_smul_left, inner_smul_left, hr3,
    Complex.conj_ofReal, Complex.conj_ofReal] at hiv
  have hσ2a : ((σ ^ σ_exp : ℝ) : ℂ) * ((σ ^ σ_exp : ℝ) : ℂ) = ((σ ^ (2 * σ_exp) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (intervalFreq_pos p.hl n), two_mul]
  push_cast; linear_combination congrArg (fun w : ℂ ↦ ((lam : ℂ) * Complex.I) * w) hiv -
    (b : ℂ) * (σ : ℂ) * hFv_half - (ρ₂ : ℂ) * ⟪es n, vDot⟫_ℂ * ((lam : ℂ) ^ 2 * Complex.I_sq) -
    (γ₂ : ℂ) * ((lam : ℂ) * Complex.I) * ⟪es n, vDot⟫_ℂ * hσ2a

private lemma rotational_denom_bounds {l ρ₂ b γ₂ σ_exp σ δ lam : ℝ}
    (hl : 0 < l) (hρ₂ : 0 < ρ₂) (hb : 0 < b) (hγ₂ : 0 < γ₂) (hσ_half : 1 / 2 ≤ σ_exp)
    (hσ_pos : 0 < σ) (hgap : Real.pi / l ≤ σ) (hδ : 0 < δ) (hlam : δ < |lam|) :
    let c_Δ := min 1 ((Real.pi / l) ^ (4 * σ_exp - 2) * γ₂ ^ 2 / (4 * b * ρ₂))
    let Δ := ((b * σ ^ 2 - ρ₂ * lam ^ 2 : ℝ) : ℂ) +
      ((lam * γ₂ * σ ^ (2 * σ_exp) : ℝ) : ℂ) * Complex.I
    0 < ‖Δ‖ ∧ |lam| * (2 * lam ^ 2) / ‖Δ‖ ^ 2 ≤ 2 * (c_Δ * ρ₂ ^ 2 * δ)⁻¹ ∧
      |lam| ^ 2 * ρ₂ / ‖Δ‖ ≤ (Real.sqrt c_Δ)⁻¹ ∧
      |lam| * b * σ / ‖Δ‖ ≤ b / (2 * Real.sqrt (c_Δ * b * ρ₂)) := by
  intro c_Δ Δ
  have hc_Δ : 0 < c_Δ := lt_min zero_lt_one (div_pos (mul_pos (Real.rpow_pos_of_pos
    (div_pos Real.pi_pos hl) (4 * σ_exp - 2)) (sq_pos_of_pos hγ₂)) (by positivity))
  have hΔ_sq : c_Δ * (b * σ ^ 2 + ρ₂ * lam ^ 2) ^ 2 ≤ ‖Δ‖ ^ 2 := by
    have hm := min_le_right 1 ((Real.pi / l) ^ (4 * σ_exp - 2) * γ₂ ^ 2 / (4 * b * ρ₂))
    have h1 : 4 * c_Δ * (b * σ ^ 2) * (ρ₂ * lam ^ 2) ≤
        lam ^ 2 * γ₂ ^ 2 * ((Real.pi / l) ^ (4 * σ_exp - 2) * σ ^ 2) :=
      (by gcongr : _ ≤ 4 * ((Real.pi / l) ^ (4 * σ_exp - 2) * γ₂ ^ 2 / (4 * b * ρ₂)) *
        (b * σ ^ 2) * (ρ₂ * lam ^ 2)).trans_eq (by field_simp)
    have h2 : (Real.pi / l) ^ (4 * σ_exp - 2) * σ ^ 2 ≤ σ ^ (4 * σ_exp) := by
      have hr := Real.rpow_le_rpow (div_pos Real.pi_pos hl).le hgap
        (by linarith : 0 ≤ 4 * σ_exp - 2)
      rw [show σ ^ (4 * σ_exp) = σ ^ (4 * σ_exp - 2) * σ ^ 2 by
        rw [← Real.rpow_natCast σ 2, ← Real.rpow_add hσ_pos]; congr 1; ring]; gcongr
    have hdam := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    rw [norm_sq_real_add_mul_I, mul_pow, mul_pow, show (σ ^ (2 * σ_exp)) ^ 2 = σ ^ (4 * σ_exp) by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hσ_pos.le]; congr 1; ring]
    nlinarith [sq_nonneg (b * σ ^ 2 - ρ₂ * lam ^ 2), show c_Δ ≤ 1 from min_le_left _ _]
  have hΔ_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr fun h ↦ by
    have : 0 < ‖Δ‖ ^ 2 := (mul_pos hc_Δ (by positivity)).trans_le hΔ_sq; simp [h] at this
  have hΔ_lin : Real.sqrt c_Δ * (b * σ ^ 2 + ρ₂ * lam ^ 2) ≤ ‖Δ‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg Δ)
      (by rw [mul_pow, Real.sq_sqrt hc_Δ.le]; exact hΔ_sq)
  refine ⟨hΔ_pos, ?_, ?_, ?_⟩
  · have hlow : c_Δ * ρ₂ ^ 2 * lam ^ 4 ≤ ‖Δ‖ ^ 2 := ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by nlinarith : ρ₂ * lam ^ 2 ≤ _) 2)
      hc_Δ.le).trans hΔ_sq).trans_eq' (by ring)
    have h4 : |lam| * (2 * lam ^ 2) * δ ≤ 2 * lam ^ 4 := by
      rw [show lam ^ 4 = |lam| ^ 2 * lam ^ 2 by rw [sq_abs]; ring]
      nlinarith [mul_nonneg (abs_nonneg lam) (sq_nonneg lam), hlam]
    exact (div_le_iff₀ (sq_pos_of_pos hΔ_pos)).mpr ((((le_div_iff₀ hδ).mpr h4).trans_eq
      (by field_simp)).trans (mul_le_mul_of_nonneg_left hlow (by positivity)))
  · rw [div_le_iff₀ hΔ_pos, le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc_Δ), sq_abs]
    exact (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hb.le (sq_nonneg σ)])
      (Real.sqrt_nonneg _)).trans hΔ_lin
  · have hprod : 2 * Real.sqrt (c_Δ * b * ρ₂) * (σ * |lam|) ≤ ‖Δ‖ := le_of_pow_le_pow_left₀
      two_ne_zero (norm_nonneg Δ) <| by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
        exact ((mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (b * σ ^ 2 - ρ₂ *
          lam ^ 2)] : 4 * (b * σ ^ 2) * (ρ₂ * lam ^ 2) ≤ _)
          hc_Δ.le).trans hΔ_sq).trans_eq' (by ring)
    rw [div_le_div_iff₀ hΔ_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left hprod hb.le).trans_eq' (by ring)

private lemma rotational_mode_pt_bound {Δ u sh dsh FvDot Fvh : ℂ}
    {lam ρ₂ b σ κ γ₁ c_Δ δ c_s : ℝ} (hρ₂ : 0 < ρ₂) (hb : 0 < b) (hσ_pos : 0 < σ)
    (hΔ_pos : 0 < ‖Δ‖)
    (hmode : Δ * u = (((lam : ℂ) * Complex.I) * ((κ : ℂ) * sh + (γ₁ : ℂ) * dsh)) +
      (((lam : ℂ) * Complex.I) * ((ρ₂ : ℂ) * FvDot) - (b * σ : ℂ) * Fvh))
    (hlam_Q : |lam| * (2 * lam ^ 2) / ‖Δ‖ ^ 2 ≤ 2 * (c_Δ * ρ₂ ^ 2 * δ)⁻¹)
    (hc1 : |lam| ^ 2 * ρ₂ / ‖Δ‖ ≤ (Real.sqrt c_Δ)⁻¹)
    (hc2 : |lam| * b * σ / ‖Δ‖ ≤ b / (2 * c_s)) :
    |lam| * ‖u‖ ^ 2 ≤ (2 * (c_Δ * ρ₂ ^ 2 * δ)⁻¹ * κ ^ 2) * ‖sh‖ ^ 2 +
      (2 * (c_Δ * ρ₂ ^ 2 * δ)⁻¹ * γ₁ ^ 2) * ‖dsh‖ ^ 2 +
      ((2 * (Real.sqrt c_Δ)⁻¹) * (‖FvDot‖ * ‖u‖) + (2 * (b / (2 * c_s))) * (‖Fvh‖ * ‖u‖)) := by
  let Q := ((lam : ℂ) * Complex.I) * ((κ : ℂ) * sh + (γ₁ : ℂ) * dsh)
  let P := ((lam : ℂ) * Complex.I) * ((ρ₂ : ℂ) * FvDot) - (b * σ : ℂ) * Fvh
  have hQ_sq : ‖Q‖ ^ 2 ≤ (2 * lam ^ 2) * (κ ^ 2 * ‖sh‖ ^ 2 + γ₁ ^ 2 * ‖dsh‖ ^ 2) := by
    rw [show ‖Q‖ = |lam| * ‖(κ : ℂ) * sh + (γ₁ : ℂ) * dsh‖ by
      dsimp only [Q]; rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs], mul_pow, sq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_ofReal_mul_add_sq_le κ γ₁ _ _)
      (sq_nonneg _)).trans_eq (by ring)
  have hPnorm : ‖P‖ ≤ |lam| * ρ₂ * ‖FvDot‖ + b * σ * ‖Fvh‖ :=
    (norm_sub_le _ _).trans (add_le_add (by rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs, Complex.norm_of_nonneg hρ₂.le, mul_assoc])
      (by rw [norm_mul, Complex.norm_mul, Complex.norm_of_nonneg hb.le,
        Complex.norm_of_nonneg hσ_pos.le]))
  have hPdiv : |lam| * ‖P‖ / ‖Δ‖ ≤ (Real.sqrt c_Δ)⁻¹ * ‖FvDot‖ + b / (2 * c_s) * ‖Fvh‖ :=
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPnorm (abs_nonneg _))
      hΔ_pos.le).trans_eq (by ring)).trans (add_le_add (mul_le_mul_of_nonneg_right hc1
        (norm_nonneg _)) (mul_le_mul_of_nonneg_right hc2 (norm_nonneg _)))
  exact (mode_sq_bound (abs_nonneg lam) hΔ_pos hmode hQ_sq hlam_Q (by positivity) hPdiv).trans_eq
    (by ring)

private lemma rotational_energy_combine {lam b ρ₂ κ γ₁ C₀ M v vDot Fv FvDot sh dsh cv : ℝ}
    (hb : 0 < b) (hρ₂ : 0 < ρ₂) (hγ₁ : 0 < γ₁)
    (heq : |lam * (b * v ^ 2 - ρ₂ * vDot ^ 2)| ≤
      ρ₂ * vDot * FvDot + b * Fv * v + κ * vDot * sh + γ₁ * vDot * dsh)
    (ht1 : ρ₂ * vDot * FvDot ≤ M) (ht2 : b * Fv * v ≤ M)
    (ht3 : κ * vDot * sh ≤ (κ * Real.sqrt ρ₂⁻¹ * Real.sqrt κ⁻¹ * C₀) * M)
    (hv_sq : vDot ^ 2 ≤ (ρ₂⁻¹ * C₀) * M) (hdsh : dsh ^ 2 ≤ γ₁⁻¹ * M)
    (hvDot_bd : |lam| * vDot ^ 2 ≤ cv * M) :
    |lam| * v ^ 2 ≤ (b⁻¹ * ((2 + κ * Real.sqrt ρ₂⁻¹ * Real.sqrt κ⁻¹ * C₀ +
      (γ₁ / 2) * (ρ₂⁻¹ * C₀ + γ₁⁻¹)) + ρ₂ * cv)) * M := by
  have ht4 : γ₁ * vDot * dsh ≤ ((γ₁ / 2) * (ρ₂⁻¹ * C₀ + γ₁⁻¹)) * M := by
    have h1 := mul_le_mul_of_nonneg_left hv_sq (by positivity : 0 ≤ γ₁ / 2)
    have h2 := mul_le_mul_of_nonneg_left hdsh (by positivity : 0 ≤ γ₁ / 2)
    have h3 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (vDot - dsh)] :
      vDot * dsh ≤ (1 / 2) * vDot ^ 2 + (1 / 2) * dsh ^ 2) hγ₁.le
    linarith only [h1, h2, h3]
  have habs_le := (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans
    ((abs_mul _ _).symm.trans_le heq)
  have h1 := mul_le_mul_of_nonneg_left hvDot_bd hρ₂.le
  have hceq : ((2 + κ * Real.sqrt ρ₂⁻¹ * Real.sqrt κ⁻¹ * C₀ +
      (γ₁ / 2) * (ρ₂⁻¹ * C₀ + γ₁⁻¹)) + ρ₂ * cv) * M = M + M +
      (κ * Real.sqrt ρ₂⁻¹ * Real.sqrt κ⁻¹ * C₀) * M +
      ((γ₁ / 2) * (ρ₂⁻¹ * C₀ + γ₁⁻¹)) * M + ρ₂ * (cv * M) := by ring
  have hmul_b : b * (|lam| * v ^ 2) ≤ ((2 + κ * Real.sqrt ρ₂⁻¹ * Real.sqrt κ⁻¹ * C₀ +
      (γ₁ / 2) * (ρ₂⁻¹ * C₀ + γ₁⁻¹)) + ρ₂ * cv) * M :=
    (by linarith only [habs_le, ht1, ht2, ht3, ht4, h1, hceq] :
      |lam| * (b * v ^ 2 - ρ₂ * vDot ^ 2) + ρ₂ * (|lam| * vDot ^ 2) ≤ _).trans_eq' (by ring)
  have hinv := mul_le_mul_of_nonneg_left hmul_b (inv_nonneg.mpr hb.le)
  rw [inv_mul_cancel_left₀ hb.ne'] at hinv; exact hinv.trans_eq (by ring)

private lemma rotational_imag_shift_bound_aux {p : NanotubeCoefficients}
    {ρ₂ b γ₂ κ γ₁ σ_exp δ C₀ : ℝ}
    (hρ₂ : 0 < ρ₂) (hb : 0 < b) (hγ₂ : 0 < γ₂) (hκ : 0 < κ) (hγ₁ : 0 < γ₁)
    (hσ_half : 1 / 2 ≤ σ_exp) (hσ_one : σ_exp ≤ 1) (hδ : 0 < δ) (hC₀ : 0 < C₀) :
    ∃ C > 0, ∀ (lam nU : ℝ), 0 ≤ nU → δ < |lam| →
      ∀ {v Fv : (neumannRpow p (1 / 2)).domain}
        {vDot FvDot BvDot sh dsh : intervalZeroMeanL2 0 p.l p.hl}
        {hvDot : vDot ∈ (neumannRpow p (1 / 2)).domain} {nF : ℝ},
        Fv = ((lam : ℂ) * Complex.I) • v - ⟨vDot, hvDot⟩ →
        FvDot = ((lam : ℂ) * Complex.I) • vDot - BvDot →
        RotationalWeakEq p ρ₂ b γ₂ κ γ₁ σ_exp hσ_one v hvDot BvDot sh dsh →
        ‖vDot‖ ≤ Real.sqrt ρ₂⁻¹ * nU → ‖FvDot‖ ≤ Real.sqrt ρ₂⁻¹ * nF →
        ‖neumannRpow p (1 / 2) v‖ ≤ Real.sqrt b⁻¹ * nU →
        ‖neumannRpow p (1 / 2) Fv‖ ≤ Real.sqrt b⁻¹ * nF → ‖sh‖ ≤ Real.sqrt κ⁻¹ * nU →
        nU ^ 2 ≤ C₀ * (nF * nU) → ‖dsh‖ ^ 2 ≤ γ₁⁻¹ * (nF * nU) →
        |lam| * ‖neumannRpow p (1 / 2) v‖ ^ 2 + |lam| * ‖vDot‖ ^ 2 ≤ C * nF * nU := by
  have := p.hl
  let c_Δ := min 1 ((Real.pi / p.l) ^ (4 * σ_exp - 2) * γ₂ ^ 2 / (4 * b * ρ₂))
  have hc_Δ : 0 < c_Δ := lt_min zero_lt_one (div_pos (mul_pos (Real.rpow_pos_of_pos
    (div_pos Real.pi_pos p.hl) (4 * σ_exp - 2)) (sq_pos_of_pos hγ₂)) (by positivity))
  let C_eq := 2 + κ * Real.sqrt ρ₂⁻¹ * Real.sqrt κ⁻¹ * C₀ + (γ₁ / 2) * (ρ₂⁻¹ * C₀ + γ₁⁻¹)
  let c_lam := (c_Δ * ρ₂ ^ 2 * δ)⁻¹; let c_s := Real.sqrt (c_Δ * b * ρ₂)
  let C_vDot := 2 * c_lam * (κ ^ 2 * (κ⁻¹ * C₀) + γ₁ ^ 2 * γ₁⁻¹) + 2 *
    ((Real.sqrt c_Δ)⁻¹ * ρ₂⁻¹ + b / (2 * c_s) * (Real.sqrt b⁻¹ * Real.sqrt ρ₂⁻¹))
  let C_v := b⁻¹ * (C_eq + ρ₂ * C_vDot)
  refine ⟨C_v + C_vDot, by positivity, fun lam nU hnU hlam v Fv vDot FvDot BvDot sh dsh
      hvDot nF hFv hFvDot hBv hvDot_le hFvDot_le hvh_le hFvh_le hsh_le hU_sq hdsh_sq ↦ ?_⟩
  set es := intervalCosineZeroMeanBasis 0 p.l p.hl; let M := nF * nU
  have hvDot_bd : |lam| * ‖vDot‖ ^ 2 ≤ C_vDot * M := by
    refine tsum_inner_basis_bound es vDot fun s ↦ ?_
    have hsum := Finset.sum_le_sum fun n (_ : n ∈ s) ↦ by
      obtain ⟨hΔ_pos, hlam_Q, hc1, hc2⟩ := rotational_denom_bounds p.hl hρ₂ hb hγ₂ hσ_half
        (intervalFreq_pos p.hl n) (intervalFreq_ge_pi_div p n) hδ hlam (lam := lam)
      exact rotational_mode_pt_bound hρ₂ hb (intervalFreq_pos p.hl n) hΔ_pos
        (rotational_mode_identity_aux hFv hFvDot hBv n) hlam_Q hc1 hc2
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hsh := sum_inner_sq_le_of_sq es s _ (inv_nonneg.mpr hκ.le) hsh_le hU_sq
    have hdsh : ∑ n ∈ s, ‖⟪es n, dsh⟫_ℂ‖ ^ 2 ≤ γ₁⁻¹ * M :=
      (sum_norm_sq_inner_le es s dsh).trans hdsh_sq
    have hf1 := (sum_inner_mul_le_mul es s hFvDot_le hvDot_le).trans_eq
      (by rw [Real.mul_self_sqrt (inv_nonneg.mpr hρ₂.le)])
    have hf2 := sum_inner_mul_le_mul es s hFvh_le hvDot_le
    have : 0 ≤ (c_Δ * ρ₂ ^ 2 * δ)⁻¹ := by positivity
    calc _ ≤ (2 * (c_Δ * ρ₂ ^ 2 * δ)⁻¹ * κ ^ 2) * (κ⁻¹ * (C₀ * M)) +
          (2 * (c_Δ * ρ₂ ^ 2 * δ)⁻¹ * γ₁ ^ 2) * (γ₁⁻¹ * M) +
          ((2 * (Real.sqrt c_Δ)⁻¹) * (ρ₂⁻¹ * M) +
            (2 * (b / (2 * Real.sqrt (c_Δ * b * ρ₂)))) *
              ((Real.sqrt b⁻¹ * Real.sqrt ρ₂⁻¹) * M)) :=
        hsum.trans (by gcongr)
      _ = C_vDot * M := by dsimp only [C_vDot, c_lam, c_s]; ring
  have hv_bd : |lam| * ‖neumannRpow p (1 / 2) v‖ ^ 2 ≤ C_v * M := by
    have htri : |lam * (b * ‖neumannRpow p (1 / 2) v‖ ^ 2 - ρ₂ * ‖vDot‖ ^ 2)| ≤
        ρ₂ * ‖vDot‖ * ‖FvDot‖ + b * ‖neumannRpow p (1 / 2) Fv‖ * ‖neumannRpow p (1 / 2) v‖ +
          κ * ‖vDot‖ * ‖sh‖ + γ₁ * ‖vDot‖ * ‖dsh‖ := by
      rw [rotational_equipartition_aux hFv hFvDot hBv, abs_neg]
      exact (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans (add_le_add ((norm_add_le
        _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl) |>.trans <| add_le_add
        (add_le_add (add_le_add (norm_ofReal_mul_inner ρ₂ hρ₂.le _ _)
          (norm_ofReal_mul_inner b hb.le _ _)) (norm_ofReal_mul_inner κ hκ.le _ _))
        (norm_ofReal_mul_inner γ₁ hγ₁.le _ _))
    have ht1 : ρ₂ * ‖vDot‖ * ‖FvDot‖ ≤ M := by
      rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (mul_le_inv_of_le_sqrt_inv (inv_nonneg.mpr
        hρ₂.le) (norm_nonneg _) (norm_nonneg _) hvDot_le hFvDot_le) hρ₂.le).trans_eq
        (by dsimp only [M]; field_simp)
    have ht2 : b * ‖neumannRpow p (1 / 2) Fv‖ * ‖neumannRpow p (1 / 2) v‖ ≤ M := by
      rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (mul_le_inv_of_le_sqrt_inv (inv_nonneg.mpr
        hb.le) (norm_nonneg _) (norm_nonneg _) hFvh_le hvh_le) hb.le).trans_eq
        (by dsimp only [M]; field_simp)
    have ht3 : κ * ‖vDot‖ * ‖sh‖ ≤ (κ * Real.sqrt ρ₂⁻¹ * Real.sqrt κ⁻¹ * C₀) * M :=
      ((mul_le_mul (mul_le_mul_of_nonneg_left hvDot_le hκ.le) hsh_le (norm_nonneg _)
        (by positivity)).trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hU_sq
        (by positivity : 0 ≤ κ * Real.sqrt ρ₂⁻¹ * Real.sqrt κ⁻¹)).trans_eq (by ring))
    have hv_sq : ‖vDot‖ ^ 2 ≤ (ρ₂⁻¹ * C₀) * M :=
      ((pow_le_pow_left₀ (norm_nonneg _) hvDot_le 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hρ₂.le)])).trans
        ((mul_le_mul_of_nonneg_left hU_sq (inv_nonneg.mpr hρ₂.le)).trans_eq (by ring))
    exact rotational_energy_combine hb hρ₂ hγ₁ htri ht1 ht2 ht3 hv_sq hdsh_sq hvDot_bd
  exact ((add_le_add hv_bd hvDot_bd).trans_eq (by ring)).trans_eq (mul_assoc _ nF nU).symm

/-- **Lemma 9 (i)** on $\alpha \in [1/2, 1]$: for $\alpha \in [1/2, 1]$, $\beta \in [0, 1]$,
$\delta > 0$, and $|\lambda| > \delta$,
$|\lambda| \|A_*^{1/2} v\|^2 + |\lambda| \|\tilde{v}\|^2 \le
C_\delta \|(i\lambda I - \mathbb{B}) U\| \|U\|$. -/
theorem dwcnt_lemma9_i (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain), δ < |lam| →
      |lam| * ‖neumannRpow p (1 / 2) U.1.v‖ ^ 2 + |lam| * ‖U.1.vDot‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ := by
  have hα01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
  obtain ⟨C₀, hC₀, hbd₀⟩ := dwcnt_imag_shift_coercive_bound p hα01 hβ hδ
  obtain ⟨C, hC, haux⟩ := rotational_imag_shift_bound_aux (p := p)
    p.hρ₂ p.hb₁ p.hγ₂ p.hκ₁ p.hγ₁ hα.1 hα.2 hδ hC₀
  refine ⟨C, hC, fun lam U hlam ↦ ?_⟩
  set F := ((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U
  exact haux lam _ (norm_nonneg _) hlam (hvDot := dwcntOperator_vDot_mem U)
    (BvDot := (dwcntOperator p α β U).vDot)
    (by simp only [F, sub_v, smul_v, dwcntOperator_apply_v])
    (by simp only [F, sub_vDot, smul_vDot]) (inner_dwcntOperator_vDot_right hα.2 U)
    (norm_vDot_le U.1) (norm_vDot_le F) (norm_neumannHalf_v_le U.1) (norm_neumannHalf_v_le F)
    (norm_uxMinusV_le U.1) ((hbd₀ lam U hlam).trans_eq (mul_assoc _ _ _))
    (dsh_first_norm_sq_le p hα01 hβ lam U)

/-- **Lemma 9 (ii)** on $\beta \in [1/2, 1]$: for $\alpha \in [0, 1]$, $\beta \in [1/2, 1]$,
$\delta > 0$, and $|\lambda| > \delta$,
$|\lambda| \|A_*^{1/2} z\|^2 + |\lambda| \|\tilde{z}\|^2 \le
C_\delta \|(i\lambda I - \mathbb{B}) U\| \|U\|$. -/
theorem dwcnt_lemma9_ii (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (1 / 2 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain), δ < |lam| →
      |lam| * ‖neumannRpow p (1 / 2) U.1.z‖ ^ 2 + |lam| * ‖U.1.zDot‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ := by
  have hβ01 : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hβ.1], hβ.2⟩
  obtain ⟨C₀, hC₀, hbd₀⟩ := dwcnt_imag_shift_coercive_bound p hα hβ01 hδ
  obtain ⟨C, hC, haux⟩ := rotational_imag_shift_bound_aux (p := p)
    p.hρ₄ p.hb₂ p.hγ₄ p.hκ₂ p.hγ₃ hβ.1 hβ.2 hδ hC₀
  refine ⟨C, hC, fun lam U hlam ↦ ?_⟩
  set F := ((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U
  exact haux lam _ (norm_nonneg _) hlam (hvDot := dwcntOperator_zDot_mem U)
    (BvDot := (dwcntOperator p α β U).zDot)
    (by simp only [F, sub_z, smul_z, dwcntOperator_apply_z])
    (by simp only [F, sub_zDot, smul_zDot]) (inner_dwcntOperator_zDot_right hβ.2 U)
    (norm_zDot_le U.1) (norm_zDot_le F) (norm_neumannHalf_z_le U.1) (norm_neumannHalf_z_le F)
    (norm_yxMinusZ_le U.1) ((hbd₀ lam U hlam).trans_eq (mul_assoc _ _ _))
    (dsh_second_norm_sq_le p hα hβ01 lam U)

/-! ### 4. Analyticity on $[1/2, 1]^2$ (`AnaliticidadeS2`) and Section 7 Stability Corollary -/

/-- High-frequency imaginary-shift resolvent estimate on $(\alpha, \beta) \in [1/2, 1]^2$: for
$\delta > 0$, there exists $C_\delta > 0$ such that
$|\lambda| \|U\|_{\mathcal{H}}^2 \le C_\delta \|(i\lambda I - \mathbb{B}) U\|_{\mathcal{H}}
\|U\|_{\mathcal{H}}$ whenever $|\lambda| > \delta$. -/
theorem dwcnt_imag_resolvent_analytic_bound (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) (hβ : β ∈ Set.Icc (1 / 2 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (dwcntOperator p α β).domain), δ < |lam| →
      |lam| * ‖(U : EnergyPhaseSpace p)‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : EnergyPhaseSpace p) - dwcntOperator p α β U‖ *
          ‖(U : EnergyPhaseSpace p)‖ := by
  have hα01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
  have hβ01 : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hβ.1], hβ.2⟩
  obtain ⟨Cu, _, huDot⟩ := dwcnt_lemma9_iii p hα01 hβ01 hδ
  obtain ⟨Cy, _, hyDot⟩ := dwcnt_lemma9_iv p hα01 hβ01 hδ
  obtain ⟨Cv, _, hv⟩ := dwcnt_lemma9_i p hα hβ01 hδ
  obtain ⟨Cz, _, hz⟩ := dwcnt_lemma9_ii p hα01 hβ hδ
  obtain ⟨Csh1, _, hsh1⟩ := dwcnt_lemma10_first p hα01 hβ01 hδ
  obtain ⟨Csh2, _, hsh2⟩ := dwcnt_lemma10_second p hα01 hβ01 hδ
  obtain ⟨Cymu, _, hymu⟩ := dwcnt_lemma1 p hα01 hβ01 hδ
  have := p.hρ₁; have := p.hρ₂; have := p.hρ₃; have := p.hρ₄
  have := p.hκ₁; have := p.hκ₂; have := p.hm; have := p.hb₁; have := p.hb₂
  refine ⟨p.ρ₁ * Cu + (p.ρ₂ + p.b₁) * Cv + p.ρ₃ * Cy + (p.ρ₄ + p.b₂) * Cz +
      p.κ₁ * Csh1 + p.κ₂ * Csh2 + p.m * Cymu, by positivity, fun lam U hlam ↦ ?_⟩
  have hv_split := hv lam U hlam; have hz_split := hz lam U hlam
  have hnn : ∀ x : ℝ, 0 ≤ |lam| * x ^ 2 := fun _ ↦ mul_nonneg (abs_nonneg lam) (sq_nonneg _)
  rw [norm_sq_eq]; linarith [mul_le_mul_of_nonneg_left (huDot lam U hlam) p.hρ₁.le,
    mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (hnn _)).trans hv_split) p.hρ₂.le,
    mul_le_mul_of_nonneg_left (hyDot lam U hlam) p.hρ₃.le,
    mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (hnn _)).trans hz_split) p.hρ₄.le,
    mul_le_mul_of_nonneg_left (hsh1 lam U hlam) p.hκ₁.le,
    mul_le_mul_of_nonneg_left (hsh2 lam U hlam) p.hκ₂.le,
    mul_le_mul_of_nonneg_left (hymu lam U hlam) p.hm.le,
    mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (hnn _)).trans hv_split) p.hb₁.le,
    mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (hnn _)).trans hz_split) p.hb₂.le]

private lemma norm_smul_resolvent_dwcnt_le_of_gt (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) (hβ : β ∈ Set.Icc (1 / 2 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ ω : ℝ, δ < |ω| →
      ‖(ω : ℂ) • (dwcntOperator p α β).resolvent ((ω : ℂ) * Complex.I)‖ ≤ C := by
  have hα01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
  have hβ01 : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hβ.1], hβ.2⟩
  obtain ⟨C_an, hC_an, han⟩ := dwcnt_imag_resolvent_analytic_bound p hα hβ hδ
  refine ⟨C_an, hC_an, fun ω hω ↦ ContinuousLinearMap.opNorm_le_bound _ hC_an.le fun y ↦ ?_⟩
  rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hr := LinearPMap.isResolventAt_resolvent
    (imag_mem_resolventSet_dwcntOperator p hα01 hβ01 ω)
  let U : (dwcntOperator p α β).domain := ⟨_, hr.mem_domain y⟩
  have hU_sq := han ω U hω; rw [hr.smul_sub_apply y] at hU_sq
  by_cases hU0 : ‖(U : EnergyPhaseSpace p)‖ = 0
  · rw [hU0, mul_zero]; positivity
  · exact le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using hU_sq)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hU0))

/-- **Theorem (`AnaliticidadeS2`, bounded analyticity on $[1/2, 1]^2$)**: the coupled DWCNT
$C_0$-contraction semigroup `dwcntSemigroup p α hα β hβ` is bounded analytic for
$(\alpha, \beta) \in [1/2, 1]^2$. -/
theorem dwcntSemigroup_isBoundedAnalytic_of_mem_Icc_half_one (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) (hβ : β ∈ Set.Icc (1 / 2 : ℝ) 1) :
    let hα01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
    let hβ01 : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hβ.1], hβ.2⟩
    (dwcntSemigroup p α hα01 β hβ01).toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup
      (isComplexLinear_dwcntSemigroup p α hα01 β hβ01) := by
  intro hα01 hβ01
  obtain ⟨hmem, K₀, _, hK₀_bd⟩ := imag_mem_resolventSet_and_norm_resolvent_le_dwcnt p hα01 hβ01
  obtain ⟨C_an, _, han⟩ := norm_smul_resolvent_dwcnt_le_of_gt p hα hβ zero_lt_one
  refine (dwcntSemigroup p α hα01 β hβ01).isBoundedAnalyticSemigroup_of_imag_resolvent
    (isComplexLinear_dwcntSemigroup p α hα01 β hβ01)
    (fun ω ↦ by rw [complexGenerator_dwcntSemigroup]; exact hmem ω) ⟨max K₀ C_an, fun ω ↦ ?_⟩
  rw [complexGenerator_dwcntSemigroup]
  by_cases hω : |ω| ≤ 1
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]; exact (mul_le_mul hω (hK₀_bd ω)
      (norm_nonneg _) zero_le_one).trans ((one_mul K₀).le.trans (le_max_left K₀ C_an))
  · push Not at hω; exact (han ω hω).trans (le_max_right K₀ C_an)

/-- **Theorem (`AnaliticidadeS2`, analyticity on $[1/2, 1]^2$)**: the coupled DWCNT
$C_0$-contraction semigroup `dwcntSemigroup p α hα β hβ` is analytic for
$(\alpha, \beta) \in [1/2, 1]^2$. -/
theorem dwcntSemigroup_isAnalytic_of_mem_Icc_half_one (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) (hβ : β ∈ Set.Icc (1 / 2 : ℝ) 1) :
    let hα01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
    let hβ01 : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hβ.1], hβ.2⟩
    (dwcntSemigroup p α hα01 β hβ01).toStronglyContinuousSemigroup.IsAnalyticSemigroup
      (isComplexLinear_dwcntSemigroup p α hα01 β hβ01) :=
  (dwcntSemigroup_isBoundedAnalytic_of_mem_Icc_half_one p hα hβ).isAnalyticSemigroup

/-- **Section 7 stability corollary (abstract contraction semigroup form)**: if a complex-linear
$C_0$-contraction semigroup $S$ on a Hilbert space has $i\mathbb{R} \subseteq \rho(G)$,
uniformly bounded $\omega R(i\omega, G)$ for $|\omega| \ge 1$, and uniformly bounded
$R(i\omega, G)$ for $|\omega| \le 1$, then $S$ is uniformly exponentially stable. -/
theorem isUniformlyExponentiallyStable_of_imag_analytic_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (hres : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈
      (S.toStronglyContinuousSemigroup.complexGenerator hS).resolventSet)
    (hfar : ∃ C : ℝ, ∀ ω : ℝ, 1 ≤ |ω| →
      ‖(ω : ℂ) • (S.toStronglyContinuousSemigroup.complexGenerator hS).resolvent
        ((ω : ℂ) * Complex.I)‖ ≤ C)
    (hnear : ∃ K₀ : ℝ, ∀ ω : ℝ, |ω| ≤ 1 →
      ‖(S.toStronglyContinuousSemigroup.complexGenerator hS).resolvent
        ((ω : ℂ) * Complex.I)‖ ≤ K₀) :
    S.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  obtain ⟨C, hC⟩ := hfar; obtain ⟨K₀, hK₀⟩ := hnear
  rw [S.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag hS]
  refine ⟨hres, max K₀ C, fun ω ↦ ?_⟩
  by_cases hω : |ω| ≤ 1
  · exact (hK₀ ω hω).trans (le_max_left K₀ C)
  · push Not at hω; have hsmul := hC ω hω.le
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at hsmul
    exact ((le_mul_of_one_le_left (norm_nonneg _) hω.le).trans hsmul).trans (le_max_right K₀ C)

/-- **Section 7 stability corollary for the coupled DWCNT semigroup**: for
$(\alpha, \beta) \in [1/2, 1]^2$, uniform exponential stability of `dwcntSemigroup` follows
from `dwcnt_imag_resolvent_analytic_bound` and imaginary-axis resolvent continuity on
$|\omega| \le 1$. -/
theorem dwcnt_isUniformlyExponentiallyStable_of_imag_analytic_bound (p : NanotubeCoefficients)
    {α β : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) (hβ : β ∈ Set.Icc (1 / 2 : ℝ) 1) :
    let hα01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
    let hβ01 : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hβ.1], hβ.2⟩
    (dwcntSemigroup p α hα01 β hβ01).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable
      := by
  intro hα01 hβ01
  obtain ⟨hmem, K₀, _, hK₀⟩ := imag_mem_resolventSet_and_norm_resolvent_le_dwcnt p hα01 hβ01
  obtain ⟨C_an, _, han⟩ :=
    norm_smul_resolvent_dwcnt_le_of_gt p hα hβ (by norm_num : (0 : ℝ) < 1 / 2)
  exact isUniformlyExponentiallyStable_of_imag_analytic_bound
    (dwcntSemigroup p α hα01 β hβ01) (isComplexLinear_dwcntSemigroup p α hα01 β hβ01)
    (fun ω ↦ by rw [complexGenerator_dwcntSemigroup]; exact hmem ω)
    ⟨C_an, fun ω hω ↦ by rw [complexGenerator_dwcntSemigroup]; exact han ω (by linarith)⟩
    ⟨K₀, fun ω _ ↦ by rw [complexGenerator_dwcntSemigroup]; exact hK₀ ω⟩

/-- Concrete positive physical witness on `NanotubeCoefficients.physical`: at
$(\alpha, \beta) = (1/2, 1/2)$, the coupled DWCNT semigroup is both bounded analytic and
analytic. -/
theorem dwcntSemigroup_physical_analytic_witness :
    let p := NanotubeCoefficients.physical
    (dwcntSemigroup p (1 / 2) (by norm_num) (1 / 2)
        (by norm_num)).toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup
        (isComplexLinear_dwcntSemigroup p (1 / 2) (by norm_num) (1 / 2) (by norm_num)) ∧
      (dwcntSemigroup p (1 / 2) (by norm_num) (1 / 2)
        (by norm_num)).toStronglyContinuousSemigroup.IsAnalyticSemigroup
        (isComplexLinear_dwcntSemigroup p (1 / 2) (by norm_num) (1 / 2) (by norm_num)) :=
  ⟨dwcntSemigroup_isBoundedAnalytic_of_mem_Icc_half_one _ (by norm_num) (by norm_num),
    dwcntSemigroup_isAnalytic_of_mem_Icc_half_one _ (by norm_num) (by norm_num)⟩

end Papers.arxiv_2510_09865
