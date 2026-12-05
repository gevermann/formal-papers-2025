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

public import Papers.arxiv_2510_09865.SingleTimoshenkoStability
public import PaperLib.Analysis.SectorialCalculus.ImaginaryResolvent

import PaperLib.Analysis.PDE.IntervalLaplacian.Derivatives
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization

/-!
# Single Timoshenko Beam System: Sharp Analyticity Characterization for $\alpha \in [1/2, 1]$

Formalizes Section 6 of `NanoarXiv10102025.tex`
(`arXiv:2510.09865v1`) on `TimoshenkoPhaseSpace q` under standard Lean axioms: bounded analyticity
on $\alpha \in [1/2, 1]$, resonant eigenmode disproof on $\alpha \in [0, 1/2)$, sharp `iff`, and
physical witnesses.

## Source correspondence & errata

* `\label{LiuZAnalyticity}`, `\label{TEq1.1}`–`\label{TNORM}`.
* Section 6 (with Section 5 `\label{Lemma9}(i)`): the source claims analyticity for all
  $\alpha \in [0, 1]$, missing a conjugate sign in `timoshenko_rotational_equipartition`;
  analyticity holds iff $\alpha \in [1/2, 1]$ (`timoshenkoSemigroup_isAnalytic_iff`).
-/

public section
noncomputable section
namespace Papers.arxiv_2510_09865

open Filter IntervalLaplacian Set TauCeti.Semigroups Topology
open scoped InnerProductSpace LinearPMap NNReal Real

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
    (heq : z * u = Q + P) (hQ : ‖Q‖ ^ 2 ≤ c * S) (hc : w * c ≤ K * ‖z‖ ^ 2) (hS : 0 ≤ S)
    (hP : w * ‖P‖ ≤ q₂ * ‖z‖) : w * ‖u‖ ^ 2 ≤ K * S + 2 * q₂ * ‖u‖ := by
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
  exact le_of_mul_le_mul_left (by linarith : ‖z‖ ^ 2 * (w * ‖u‖ ^ 2) ≤
    ‖z‖ ^ 2 * (K * S + 2 * q₂ * ‖u‖)) (sq_pos_of_pos hz)

private lemma dsh_norm_sq_le (q : TimoshenkoCoefficients) (α lam : ℝ)
    (U : (timoshenkoOperator q α).domain) :
    ‖timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩ - U.1.vDot‖ ^ 2 ≤
      q.γ₁⁻¹ * (‖((lam : ℂ) * Complex.I) • (U : TimoshenkoPhaseSpace q) -
        timoshenkoOperator q α U‖ * ‖(U : TimoshenkoPhaseSpace q)‖) := by
  rw [le_inv_mul_iff₀ q.hγ₁]; linarith [dissipation_bound_imag_shift q α lam U, mul_nonneg
    q.hγ₂.le (sq_nonneg ‖timoshenkoNeumannRpow q (α / 2)
      ⟨U.1.vDot, timoshenkoOperator_vDot_mem_half_alpha U⟩‖)]

private lemma intervalFreq_ge_pi_div (q : TimoshenkoCoefficients) (n : ℕ) :
    Real.pi / q.l ≤ intervalFreq 0 q.l n := by
  rw [intervalFreq_apply, sub_zero]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left Real.pi_pos.le
    (by exact_mod_cast Nat.succ_pos n : (1 : ℝ) ≤ (n + 1 : ℕ))) q.hl.le

private lemma dirichlet_rpow_mem (q : TimoshenkoCoefficients) (p : ℝ) (n : ℕ) :
    intervalSineBasis 0 q.l q.hl n ∈ (timoshenkoDirichletRpow q p).domain :=
  LinearPMap.rpow_eigenbasis_mem_domain (isSelfAdjoint_dirichletLaplacian1D 0 q.l q.hl)
    (isNonnegative_dirichletLaplacian1D 0 q.l q.hl) _ (dirichlet_eigenbasis_spec 0 q.l q.hl) p n

private lemma neumann_rpow_mem (q : TimoshenkoCoefficients) (p : ℝ) (n : ℕ) :
    intervalCosineZeroMeanBasis 0 q.l q.hl n ∈ (timoshenkoNeumannRpow q p).domain :=
  LinearPMap.rpow_eigenbasis_mem_domain (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 q.l q.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 q.l q.hl) _ (neumann_eigenbasis_spec 0 q.l q.hl) p n

private lemma inner_neumann_rpow_eigenbasis (q : TimoshenkoCoefficients) (p : ℝ)
    (x : (timoshenkoNeumannRpow q p).domain) (n : ℕ) :
    ⟪intervalCosineZeroMeanBasis 0 q.l q.hl n, timoshenkoNeumannRpow q p x⟫_ℂ =
      ((intervalFreq 0 q.l n ^ (2 * p) : ℝ) : ℂ) *
        ⟪intervalCosineZeroMeanBasis 0 q.l q.hl n, (x : intervalZeroMeanL2 0 q.l q.hl)⟫_ℂ := by
  rw [LinearPMap.inner_eigenbasis_rpow_apply (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 q.l q.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 q.l q.hl) _ (neumann_eigenbasis_spec 0 q.l q.hl),
    intervalEigenvalue_apply, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (intervalFreq_pos q.hl n).le]; congr 1

private lemma neumann_rpow_smul_es (q : TimoshenkoCoefficients) (p : ℝ) (n : ℕ) (c : ℂ)
    {x : (timoshenkoNeumannRpow q p).domain}
    (hx : (x : intervalZeroMeanL2 0 q.l q.hl) = c • intervalCosineZeroMeanBasis 0 q.l q.hl n) :
    timoshenkoNeumannRpow q p x = (c * ((intervalFreq 0 q.l n ^ (2 * p) : ℝ) : ℂ)) •
      intervalCosineZeroMeanBasis 0 q.l q.hl n := by
  rw [show x = c • ⟨_, neumann_rpow_mem q p n⟩ from Subtype.ext hx, LinearPMap.map_smul,
    LinearPMap.rpow_eigenbasis_apply (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 q.l q.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 q.l q.hl) _ (neumann_eigenbasis_spec 0 q.l q.hl),
    intervalEigenvalue_apply, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (intervalFreq_pos q.hl n).le, smul_smul]; simp only [Nat.cast_ofNat]

private lemma neumannHalf_vDot_eq (q : TimoshenkoCoefficients) (α lam : ℝ)
    (U : (timoshenkoOperator q α).domain) :
    let F := ((lam : ℂ) * Complex.I) • (U : TimoshenkoPhaseSpace q) - timoshenkoOperator q α U
    timoshenkoNeumannRpow q (1 / 2) ⟨U.1.vDot, timoshenkoOperator_v_mem U⟩ =
      ((lam : ℂ) * Complex.I) • timoshenkoNeumannRpow q (1 / 2) U.1.v -
        timoshenkoNeumannRpow q (1 / 2) F.v := by
  intro F; rw [show (⟨U.1.vDot, timoshenkoOperator_v_mem U⟩ : (timoshenkoNeumannRpow q
    (1 / 2)).domain) = ((lam : ℂ) * Complex.I) • U.1.v - F.v from Subtype.ext (by
      simp only [F, TimoshenkoPhaseSpace.sub_v, TimoshenkoPhaseSpace.smul_v,
        timoshenkoOperator_v, Submodule.coe_sub, SetLike.val_smul]; abel),
    LinearPMap.map_sub, LinearPMap.map_smul]

private lemma resolvent_apply_smul_sub (q : TimoshenkoCoefficients) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ) (U : (timoshenkoOperator q α).domain) :
    (timoshenkoOperator q α).resolvent ((lam : ℂ) * Complex.I)
      (((lam : ℂ) * Complex.I) • (U : TimoshenkoPhaseSpace q) - timoshenkoOperator q α U) = U :=
  (LinearPMap.isResolventAt_iff_surjective_and_apply_smul_sub.mp
    (LinearPMap.isResolventAt_resolvent (imag_mem_resolventSet_timoshenkoOperator q hα lam))).2 U

/-! ### 1. Componentwise Imaginary-Shift Resolvent Estimates ($\alpha \in [1/2, 1]$) -/

/-- Shear-strain imaginary-shift bound: for $\delta > 0$ and $|\lambda| > \delta$,
$|\lambda| \|u_x - v\|^2 \le C \|F\| \|U\|$. -/
theorem timoshenko_shear_imag_shift_bound (q : TimoshenkoCoefficients) (α : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ {lam : ℝ}, δ < |lam| → ∀ (U : (timoshenkoOperator q α).domain),
      |lam| * ‖timoshenkoShear q U.1‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : TimoshenkoPhaseSpace q) - timoshenkoOperator q α U‖ *
          ‖(U : TimoshenkoPhaseSpace q)‖ := by
  refine ⟨δ⁻¹ * q.γ₁⁻¹ + 2 * q.κ₁⁻¹, by have := q.hγ₁; have := q.hκ₁; positivity,
    fun {lam} hlam U ↦ ?_⟩
  set F := ((lam : ℂ) * Complex.I) • (U : TimoshenkoPhaseSpace q) - timoshenkoOperator q α U
  set sh := timoshenkoShear q U.1
  set dsh := timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩ - U.1.vDot
  have hsh_eq : ((lam : ℂ) * Complex.I) • sh = dsh + timoshenkoShear q F := by
    rw [show timoshenkoShear q F = ((lam : ℂ) * Complex.I) • sh - dsh by
      simp only [F, (timoshenkoShear q).map_sub, (timoshenkoShear q).map_smul,
        timoshenkoShear_apply q (timoshenkoOperator q α U), timoshenkoOperator_u,
        timoshenkoOperator_v]; rfl]; abel
  have habs : |lam| * ‖sh‖ ^ 2 = |(⟪((lam : ℂ) * Complex.I) • sh, sh⟫_ℂ).im| := by
    rw [inner_smul_left, Complex.mul_im, show (starRingEnd ℂ ((lam : ℂ) * Complex.I)).re = 0 by
      simp, show (starRingEnd ℂ ((lam : ℂ) * Complex.I)).im = -lam by simp,
      show (⟪sh, sh⟫_ℂ).re = ‖sh‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) sh).symm]; simp [abs_mul]
  have him : |(⟪((lam : ℂ) * Complex.I) • sh, sh⟫_ℂ).im| ≤
      ‖dsh‖ * ‖sh‖ + ‖timoshenkoShear q F‖ * ‖sh‖ := by
    rw [hsh_eq, inner_add_left]; exact (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans
      (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)))
  have hyoung : ‖dsh‖ * ‖sh‖ ≤ (δ / 2) * ‖sh‖ ^ 2 + (1 / (2 * δ)) * ‖dsh‖ ^ 2 := by
    linarith [div_nonneg (sq_nonneg (δ * ‖sh‖ - ‖dsh‖)) (mul_pos zero_lt_two hδ).le,
      show (δ * ‖sh‖ - ‖dsh‖) ^ 2 / (2 * δ) = (δ / 2) * ‖sh‖ ^ 2 + (1 / (2 * δ)) * ‖dsh‖ ^ 2 -
        ‖dsh‖ * ‖sh‖ by field_simp [hδ.ne']; ring]
  linarith [mul_le_mul_of_nonneg_left (dsh_norm_sq_le q α lam U) (by positivity : 0 ≤ 1 / (2 * δ)),
    mul_le_inv_of_le_sqrt_inv (inv_nonneg.mpr q.hκ₁.le) (norm_nonneg _) (norm_nonneg sh)
      (timoshenko_norm_shear_le F) (timoshenko_norm_shear_le U.1),
    (by gcongr : (δ / 2) * ‖sh‖ ^ 2 ≤ (|lam| / 2) * ‖sh‖ ^ 2),
    show (δ⁻¹ * q.γ₁⁻¹ + 2 * q.κ₁⁻¹) * ‖F‖ * ‖(U : TimoshenkoPhaseSpace q)‖ =
      2 * ((1 / (2 * δ) * q.γ₁⁻¹ + q.κ₁⁻¹) * (‖F‖ * ‖(U : TimoshenkoPhaseSpace q)‖)) by
      field_simp [hδ.ne']]

/-- Transverse-velocity imaginary-shift bound via Fourier mode decomposition:
$|\lambda| \|\tilde{u}\|^2 \le C \|F\| \|U\|$ for $\alpha \in [0, 1]$ and
$\lambda \in \mathbb{R}$. -/
theorem timoshenko_uDot_imag_shift_bound (q : TimoshenkoCoefficients) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (timoshenkoOperator q α).domain),
      |lam| * ‖U.1.uDot‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : TimoshenkoPhaseSpace q) - timoshenkoOperator q α U‖ *
          ‖(U : TimoshenkoPhaseSpace q)‖ := by
  obtain ⟨C₀, hC₀, hbd₀⟩ := exists_timoshenko_imag_shift_bound q hα
  let C := (q.γ₁ * q.ρ₁)⁻¹ * (q.κ₁ ^ 2 * (q.κ₁⁻¹ * C₀) + q.γ₁ ^ 2 * (q.ρ₂⁻¹ * C₀)) + 2 * q.ρ₁⁻¹
  have := q.hγ₁; have := q.hρ₁; have := q.hκ₁; have := q.hρ₂
  refine ⟨C, by positivity, fun lam U ↦ ?_⟩
  set F := ((lam : ℂ) * Complex.I) • (U : TimoshenkoPhaseSpace q) - timoshenkoOperator q α U
  set e := intervalSineBasis 0 q.l q.hl; set es := intervalCosineZeroMeanBasis 0 q.l q.hl
  set σ := intervalFreq 0 q.l; let NU := ‖(U : TimoshenkoPhaseSpace q)‖
  have hmode (n : ℕ) : (((q.γ₁ * σ n ^ 2 : ℝ) : ℂ) + ((lam * q.ρ₁ : ℝ) : ℂ) * Complex.I) *
      ⟪e n, U.1.uDot⟫_ℂ = (-(q.κ₁ * σ n : ℂ) * ⟪es n, timoshenkoShear q U.1⟫_ℂ +
        (q.γ₁ * σ n : ℂ) * ⟪es n, U.1.vDot⟫_ℂ) + (q.ρ₁ : ℂ) * ⟪e n, F.uDot⟫_ℂ := by
    have hid := inner_timoshenkoOperator_uDot q α U ⟨e n, dirichlet_rpow_mem q (1 / 2) n⟩
    have hdu : ⟪es n, timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩⟫_ℂ =
        (σ n : ℂ) * ⟪e n, U.1.uDot⟫_ℂ := by
      rw [← es.repr_apply_apply, intervalCosineZeroMeanBasis_repr_dirichletDeriv1D,
        e.repr_apply_apply]
    rw [show (timoshenkoOperator q α U).uDot = ((lam : ℂ) * Complex.I) • U.1.uDot - F.uDot by
        simp only [F, TimoshenkoPhaseSpace.sub_uDot, TimoshenkoPhaseSpace.smul_uDot]; abel,
      inner_sub_right, inner_smul_right (𝕜 := ℂ), dirichletDeriv1D_intervalSineBasis,
      inner_smul_left, inner_smul_left, inner_sub_right, hdu, Complex.conj_ofReal] at hid
    push_cast; linear_combination hid
  have hpt (n : ℕ) : |lam| * ‖⟪e n, U.1.uDot⟫_ℂ‖ ^ 2 ≤
      (q.γ₁ * q.ρ₁)⁻¹ * (q.κ₁ ^ 2 * ‖⟪es n, timoshenkoShear q U.1⟫_ℂ‖ ^ 2 +
        q.γ₁ ^ 2 * ‖⟪es n, U.1.vDot⟫_ℂ‖ ^ 2) + 2 * ‖⟪e n, F.uDot⟫_ℂ‖ * ‖⟪e n, U.1.uDot⟫_ℂ‖ := by
    let z := ((q.γ₁ * σ n ^ 2 : ℝ) : ℂ) + ((lam * q.ρ₁ : ℝ) : ℂ) * Complex.I
    let R := -(q.κ₁ * σ n : ℂ) * ⟪es n, timoshenkoShear q U.1⟫_ℂ +
      (q.γ₁ * σ n : ℂ) * ⟪es n, U.1.vDot⟫_ℂ
    have hzn_sq : ‖z‖ ^ 2 = (q.γ₁ * σ n ^ 2) ^ 2 + (lam * q.ρ₁) ^ 2 := norm_sq_real_add_mul_I _ _
    have hσ_pos := intervalFreq_pos q.hl n
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ by
      have : 0 < ‖z‖ ^ 2 := hzn_sq ▸ add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
      simp [h] at this
    have hR_sq : ‖R‖ ^ 2 ≤ (2 * σ n ^ 2) * (q.κ₁ ^ 2 * ‖⟪es n, timoshenkoShear q U.1⟫_ℂ‖ ^ 2 +
        q.γ₁ ^ 2 * ‖⟪es n, U.1.vDot⟫_ℂ‖ ^ 2) := by
      have h := norm_ofReal_mul_add_sq_le (-q.κ₁ * σ n) (q.γ₁ * σ n)
        ⟪es n, timoshenkoShear q U.1⟫_ℂ ⟪es n, U.1.vDot⟫_ℂ
      rw [show ((-q.κ₁ * σ n : ℝ) : ℂ) * _ + ((q.γ₁ * σ n : ℝ) : ℂ) * _ = R by
        dsimp only [R]; push_cast; ring] at h; exact h.trans_eq (by ring)
    have hlam_σ : |lam| * (2 * σ n ^ 2) ≤ (q.γ₁ * q.ρ₁)⁻¹ * ‖z‖ ^ 2 := by
      rw [le_inv_mul_iff₀ (mul_pos q.hγ₁ q.hρ₁), hzn_sq]
      nlinarith [sq_nonneg (q.γ₁ * σ n ^ 2 - |lam| * q.ρ₁), mul_pow lam q.ρ₁ 2, sq_abs lam]
    have hlam_ρ : |lam| * ‖(q.ρ₁ : ℂ) * ⟪e n, F.uDot⟫_ℂ‖ ≤ ‖⟪e n, F.uDot⟫_ℂ‖ * ‖z‖ := by
      have h1 : |lam| * q.ρ₁ ≤ ‖z‖ := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg z) <| by
        rw [hzn_sq, mul_pow, sq_abs]; linarith [sq_nonneg (q.γ₁ * σ n ^ 2)]
      rw [norm_mul, Complex.norm_of_nonneg q.hρ₁.le, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (mul_comm _ _)
    exact mode_sq_bound (abs_nonneg lam) hz_pos (hmode n) hR_sq hlam_σ (by positivity) hlam_ρ
  refine tsum_inner_basis_bound e U.1.uDot fun s ↦ ?_
  have hsum := Finset.sum_le_sum fun n (_ : n ∈ s) ↦ hpt n
  simp only [Finset.sum_add_distrib, mul_add, mul_assoc, ← Finset.mul_sum] at hsum
  have hsh := sum_inner_sq_le_of_sq es s _ (inv_nonneg.mpr q.hκ₁.le)
    (timoshenko_norm_shear_le U.1) (hbd₀ lam U).1
  have hv := sum_inner_sq_le_of_sq es s _ (inv_nonneg.mpr q.hρ₂.le)
    (timoshenko_norm_vDot_le U.1) (hbd₀ lam U).1
  have hu := (sum_inner_mul_le_mul e s (timoshenko_norm_uDot_le F)
    (timoshenko_norm_uDot_le U.1)).trans_eq (by rw [Real.mul_self_sqrt (inv_nonneg.mpr q.hρ₁.le)])
  have : 0 ≤ (q.γ₁ * q.ρ₁)⁻¹ := by positivity
  calc _ ≤ (q.γ₁ * q.ρ₁)⁻¹ * (q.κ₁ ^ 2 * (q.κ₁⁻¹ * (C₀ * ‖F‖ * NU))) + (q.γ₁ * q.ρ₁)⁻¹ *
        (q.γ₁ ^ 2 * (q.ρ₂⁻¹ * (C₀ * ‖F‖ * NU))) + 2 * (q.ρ₁⁻¹ * (‖F‖ * NU)) :=
      hsum.trans (by gcongr)
    _ = C * ‖F‖ * NU := by dsimp only [C]; ring

/-- Corrected rotational equipartition identity (resolving the missing conjugate sign):
$\lambda(b_1 \|A_*^{1/2} v\|^2 - \rho_2 \|\tilde{v}\|^2) =
-\mathrm{Im}(\rho_2 \langle \tilde{v}, f^4 \rangle +
b_1 \langle A_*^{1/2} f^3, A_*^{1/2} v \rangle +
\kappa_1 \langle \tilde{v}, u_x - v \rangle +
\gamma_1 \langle \tilde{v}, \tilde{u}_x - \tilde{v} \rangle)$. -/
theorem timoshenko_rotational_equipartition (q : TimoshenkoCoefficients) (α lam : ℝ)
    (U : (timoshenkoOperator q α).domain) :
    let F := ((lam : ℂ) * Complex.I) • (U : TimoshenkoPhaseSpace q) - timoshenkoOperator q α U
    lam * (q.b₁ * ‖timoshenkoNeumannRpow q (1 / 2) U.1.v‖ ^ 2 - q.ρ₂ * ‖U.1.vDot‖ ^ 2) =
      -((q.ρ₂ : ℂ) * ⟪U.1.vDot, F.vDot⟫_ℂ +
        (q.b₁ : ℂ) * ⟪timoshenkoNeumannRpow q (1 / 2) F.v,
          timoshenkoNeumannRpow q (1 / 2) U.1.v⟫_ℂ +
        (q.κ₁ : ℂ) * ⟪U.1.vDot, timoshenkoShear q U.1⟫_ℂ +
        (q.γ₁ : ℂ) * ⟪U.1.vDot, timoshenkoDirichletDeriv q
          ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩ - U.1.vDot⟫_ℂ).im := by
  intro F
  have hiv := inner_timoshenkoOperator_vDot q α U ⟨U.1.vDot, timoshenkoOperator_v_mem U⟩
    (timoshenkoOperator_vDot_mem_half_alpha U)
  rw [show (timoshenkoOperator q α U).vDot = ((lam : ℂ) * Complex.I) • U.1.vDot - F.vDot by
      simp only [F, TimoshenkoPhaseSpace.sub_vDot, TimoshenkoPhaseSpace.smul_vDot]; abel,
    inner_sub_right, inner_smul_right (𝕜 := ℂ), neumannHalf_vDot_eq q α lam U, inner_sub_left,
    inner_smul_left, show starRingEnd ℂ ((lam : ℂ) * Complex.I) = -((lam : ℂ) * Complex.I) by
      simp] at hiv
  have him := congrArg Complex.im hiv
  simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.neg_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul,
    sub_zero, add_zero, zero_add, neg_zero,
    show (⟪U.1.vDot, U.1.vDot⟫_ℂ).re = ‖U.1.vDot‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm,
    show (⟪timoshenkoNeumannRpow q (1 / 2) U.1.v, timoshenkoNeumannRpow q (1 / 2) U.1.v⟫_ℂ).re =
      ‖timoshenkoNeumannRpow q (1 / 2) U.1.v‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm,
    show ∀ x : intervalZeroMeanL2 0 q.l q.hl, (⟪x, x⟫_ℂ).im = 0 from
      fun x ↦ by simpa using inner_self_im (𝕜 := ℂ) x] at him ⊢; linarith

private lemma vDot_mode_identity (q : TimoshenkoCoefficients) (α lam : ℝ)
    (U : (timoshenkoOperator q α).domain) (n : ℕ) :
    let F := ((lam : ℂ) * Complex.I) • (U : TimoshenkoPhaseSpace q) - timoshenkoOperator q α U
    let dsh := timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩ - U.1.vDot
    let es := intervalCosineZeroMeanBasis 0 q.l q.hl; let σ := intervalFreq 0 q.l n
    (((q.b₁ * σ ^ 2 - q.ρ₂ * lam ^ 2 : ℝ) : ℂ) +
        ((lam * q.γ₂ * σ ^ (2 * α) : ℝ) : ℂ) * Complex.I) * ⟪es n, U.1.vDot⟫_ℂ =
      (((lam : ℂ) * Complex.I) * ((q.κ₁ : ℂ) * ⟪es n, timoshenkoShear q U.1⟫_ℂ +
        (q.γ₁ : ℂ) * ⟪es n, dsh⟫_ℂ)) +
      (((lam : ℂ) * Complex.I) * ((q.ρ₂ : ℂ) * ⟪es n, F.vDot⟫_ℂ) -
        (q.b₁ * σ : ℂ) * ⟪es n, timoshenkoNeumannRpow q (1 / 2) F.v⟫_ℂ) := by
  intro F dsh es σ
  have hiv := inner_timoshenkoOperator_vDot q α U ⟨es n, neumann_rpow_mem q (1 / 2) n⟩
    (neumann_rpow_mem q (α / 2) n)
  have hr1 : timoshenkoNeumannRpow q (1 / 2) ⟨es n, neumann_rpow_mem q (1 / 2) n⟩ =
      (σ : ℂ) • es n := by
    rw [neumann_rpow_smul_es q (1 / 2) n 1 (one_smul _ _).symm, one_mul,
      show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hr2 : timoshenkoNeumannRpow q (α / 2) ⟨es n, neumann_rpow_mem q (α / 2) n⟩ =
      ((σ ^ α : ℝ) : ℂ) • es n := by
    rw [neumann_rpow_smul_es q (α / 2) n 1 (one_smul _ _).symm, one_mul,
      show 2 * (α / 2) = α by ring]
  have hr3 : ⟪es n, timoshenkoNeumannRpow q (α / 2)
      ⟨U.1.vDot, timoshenkoOperator_vDot_mem_half_alpha U⟩⟫_ℂ =
      ((σ ^ α : ℝ) : ℂ) * ⟪es n, U.1.vDot⟫_ℂ := by
    rw [inner_neumann_rpow_eigenbasis, show 2 * (α / 2) = α by ring]
  have hFv_half : ((lam : ℂ) * Complex.I) * ⟪es n, timoshenkoNeumannRpow q (1 / 2) U.1.v⟫_ℂ =
      (σ : ℂ) * ⟪es n, U.1.vDot⟫_ℂ + ⟪es n, timoshenkoNeumannRpow q (1 / 2) F.v⟫_ℂ := by
    have h := congrArg (fun w ↦ ⟪es n, w⟫_ℂ) (neumannHalf_vDot_eq q α lam U)
    rw [inner_sub_right, inner_smul_right (𝕜 := ℂ), inner_neumann_rpow_eigenbasis,
      show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h; linear_combination -h
  dsimp only at hiv
  rw [show (timoshenkoOperator q α U).vDot = ((lam : ℂ) * Complex.I) • U.1.vDot - F.vDot by
      simp only [F, TimoshenkoPhaseSpace.sub_vDot, TimoshenkoPhaseSpace.smul_vDot]; abel,
    inner_sub_right, inner_smul_right (𝕜 := ℂ), hr1, hr2, inner_smul_left, inner_smul_left, hr3,
    Complex.conj_ofReal, Complex.conj_ofReal] at hiv
  have hσ2a : ((σ ^ α : ℝ) : ℂ) * ((σ ^ α : ℝ) : ℂ) = ((σ ^ (2 * α) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (intervalFreq_pos q.hl n), two_mul]
  push_cast; linear_combination congrArg (fun w : ℂ ↦ ((lam : ℂ) * Complex.I) * w) hiv -
    (q.b₁ : ℂ) * (σ : ℂ) * hFv_half - (q.ρ₂ : ℂ) * ⟪es n, U.1.vDot⟫_ℂ * ((lam : ℂ) ^ 2 *
      Complex.I_sq) - (q.γ₂ : ℂ) * ((lam : ℂ) * Complex.I) * ⟪es n, U.1.vDot⟫_ℂ * hσ2a

/-- Rotational velocity and bending potential energy imaginary-shift estimates for
$\alpha \in [1/2, 1]$. -/
theorem timoshenko_vDot_and_v_imag_shift_bound (q : TimoshenkoCoefficients) {α : ℝ}
    (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ {lam : ℝ}, δ < |lam| → ∀ (U : (timoshenkoOperator q α).domain),
      |lam| * ‖U.1.vDot‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : TimoshenkoPhaseSpace q) - timoshenkoOperator q α U‖ *
          ‖(U : TimoshenkoPhaseSpace q)‖ ∧
      |lam| * ‖timoshenkoNeumannRpow q (1 / 2) U.1.v‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : TimoshenkoPhaseSpace q) - timoshenkoOperator q α U‖ *
          ‖(U : TimoshenkoPhaseSpace q)‖ := by
  have hα01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
  obtain ⟨C₀, hC₀, hbd₀⟩ := exists_timoshenko_imag_shift_bound q hα01
  have := q.hκ₁; have := q.hγ₁; have := q.hρ₂; have := q.hb₁; have := q.hγ₂
  let c_Δ := min 1 ((Real.pi / q.l) ^ (4 * α - 2) * q.γ₂ ^ 2 / (4 * q.b₁ * q.ρ₂))
  have hc_Δ : 0 < c_Δ := lt_min zero_lt_one (div_pos (mul_pos (Real.rpow_pos_of_pos
    (div_pos Real.pi_pos q.hl) (4 * α - 2)) (sq_pos_of_pos q.hγ₂)) (by positivity))
  let C_eq := 2 + q.κ₁ * Real.sqrt q.ρ₂⁻¹ * Real.sqrt q.κ₁⁻¹ * C₀ +
    (q.γ₁ / 2) * (q.ρ₂⁻¹ * C₀ + q.γ₁⁻¹)
  let c_lam := (c_Δ * q.ρ₂ ^ 2 * δ)⁻¹; let c_s := Real.sqrt (c_Δ * q.b₁ * q.ρ₂)
  let C_vDot := 2 * c_lam * (q.κ₁ ^ 2 * (q.κ₁⁻¹ * C₀) + q.γ₁ ^ 2 * q.γ₁⁻¹) + 2 *
    ((Real.sqrt c_Δ)⁻¹ * q.ρ₂⁻¹ + q.b₁ / (2 * c_s) * (Real.sqrt q.b₁⁻¹ * Real.sqrt q.ρ₂⁻¹))
  let C_v := q.b₁⁻¹ * (C_eq + q.ρ₂ * C_vDot)
  refine ⟨max C_vDot C_v, lt_max_of_lt_left (by positivity), fun {lam} hlam U ↦ ?_⟩
  set F := ((lam : ℂ) * Complex.I) • (U : TimoshenkoPhaseSpace q) - timoshenkoOperator q α U
  set dsh := timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩ - U.1.vDot
  set es := intervalCosineZeroMeanBasis 0 q.l q.hl; let M := ‖F‖ * ‖(U : TimoshenkoPhaseSpace q)‖
  have hpt (n : ℕ) : |lam| * ‖⟪es n, U.1.vDot⟫_ℂ‖ ^ 2 ≤
      2 * c_lam * (q.κ₁ ^ 2 * ‖⟪es n, timoshenkoShear q U.1⟫_ℂ‖ ^ 2 +
        q.γ₁ ^ 2 * ‖⟪es n, dsh⟫_ℂ‖ ^ 2) +
      2 * ((Real.sqrt c_Δ)⁻¹ * ‖⟪es n, F.vDot⟫_ℂ‖ + q.b₁ / (2 * c_s) *
        ‖⟪es n, timoshenkoNeumannRpow q (1 / 2) F.v⟫_ℂ‖) * ‖⟪es n, U.1.vDot⟫_ℂ‖ := by
    set σ := intervalFreq 0 q.l n; have hσ_pos := intervalFreq_pos q.hl n
    let Δ := ((q.b₁ * σ ^ 2 - q.ρ₂ * lam ^ 2 : ℝ) : ℂ) +
      ((lam * q.γ₂ * σ ^ (2 * α) : ℝ) : ℂ) * Complex.I
    have hΔ_sq : c_Δ * (q.b₁ * σ ^ 2 + q.ρ₂ * lam ^ 2) ^ 2 ≤ ‖Δ‖ ^ 2 := by
      have h1 : 4 * c_Δ * (q.b₁ * σ ^ 2) * (q.ρ₂ * lam ^ 2) ≤
          lam ^ 2 * q.γ₂ ^ 2 * ((Real.pi / q.l) ^ (4 * α - 2) * σ ^ 2) := by
        calc _ ≤ 4 * ((Real.pi / q.l) ^ (4 * α - 2) * q.γ₂ ^ 2 / (4 * q.b₁ * q.ρ₂)) *
              (q.b₁ * σ ^ 2) * (q.ρ₂ * lam ^ 2) := by gcongr; exact min_le_right _ _
          _ = _ := by field_simp
      have h2 : (Real.pi / q.l) ^ (4 * α - 2) * σ ^ 2 ≤ σ ^ (4 * α) := by
        have hr := Real.rpow_le_rpow (div_pos Real.pi_pos q.hl).le (intervalFreq_ge_pi_div q n)
          (by linarith [hα.1] : 0 ≤ 4 * α - 2)
        rw [show σ ^ (4 * α) = σ ^ (4 * α - 2) * σ ^ 2 by
          rw [← Real.rpow_natCast σ 2, ← Real.rpow_add hσ_pos]; congr 1; ring]; gcongr
      have hdam := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      rw [norm_sq_real_add_mul_I, mul_pow, mul_pow, show (σ ^ (2 * α)) ^ 2 = σ ^ (4 * α) by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hσ_pos.le]; congr 1; ring]
      nlinarith [sq_nonneg (q.b₁ * σ ^ 2 - q.ρ₂ * lam ^ 2), show c_Δ ≤ 1 from min_le_left _ _]
    have hΔ_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr fun h ↦ by
      have : 0 < ‖Δ‖ ^ 2 := (mul_pos hc_Δ (by positivity)).trans_le hΔ_sq; simp [h] at this
    have hΔ_lin : Real.sqrt c_Δ * (q.b₁ * σ ^ 2 + q.ρ₂ * lam ^ 2) ≤ ‖Δ‖ :=
      le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg Δ)
        (by rw [mul_pow, Real.sq_sqrt hc_Δ.le]; exact hΔ_sq)
    let Q := ((lam : ℂ) * Complex.I) * ((q.κ₁ : ℂ) * ⟪es n, timoshenkoShear q U.1⟫_ℂ +
      (q.γ₁ : ℂ) * ⟪es n, dsh⟫_ℂ)
    let P := ((lam : ℂ) * Complex.I) * ((q.ρ₂ : ℂ) * ⟪es n, F.vDot⟫_ℂ) -
      (q.b₁ * σ : ℂ) * ⟪es n, timoshenkoNeumannRpow q (1 / 2) F.v⟫_ℂ
    have hQ_sq : ‖Q‖ ^ 2 ≤ (2 * lam ^ 2) * (q.κ₁ ^ 2 * ‖⟪es n, timoshenkoShear q U.1⟫_ℂ‖ ^ 2 +
        q.γ₁ ^ 2 * ‖⟪es n, dsh⟫_ℂ‖ ^ 2) := by
      rw [show ‖Q‖ = |lam| * ‖(q.κ₁ : ℂ) * ⟪es n, timoshenkoShear q U.1⟫_ℂ + (q.γ₁ : ℂ) *
        ⟪es n, dsh⟫_ℂ‖ by dsimp only [Q]; rw [norm_mul, norm_mul, Complex.norm_real,
          Complex.norm_I, mul_one, Real.norm_eq_abs], mul_pow, sq_abs]
      exact (mul_le_mul_of_nonneg_left (norm_ofReal_mul_add_sq_le q.κ₁ q.γ₁ _ _)
        (sq_nonneg _)).trans_eq (by ring)
    have hlam_Q : |lam| * (2 * lam ^ 2) ≤ (2 * c_lam) * ‖Δ‖ ^ 2 := by
      have hlow : c_Δ * q.ρ₂ ^ 2 * lam ^ 4 ≤ ‖Δ‖ ^ 2 := ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by nlinarith : q.ρ₂ * lam ^ 2 ≤ _) 2)
        hc_Δ.le).trans hΔ_sq).trans_eq' (by ring)
      have h4 : |lam| * (2 * lam ^ 2) ≤ 2 * lam ^ 4 / δ := (le_div_iff₀ hδ).mpr <| by
        rw [show lam ^ 4 = |lam| ^ 2 * lam ^ 2 by rw [sq_abs]; ring]
        nlinarith [mul_nonneg (abs_nonneg lam) (sq_nonneg lam), hlam]
      exact h4.trans ((mul_le_mul_of_nonneg_left hlow (by positivity)).trans_eq'
        (by dsimp only [c_lam]; field_simp [hδ.ne']))
    have hc1 : lam ^ 2 * q.ρ₂ ≤ (Real.sqrt c_Δ)⁻¹ * ‖Δ‖ := by
      rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc_Δ)]
      exact (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg q.hb₁.le (sq_nonneg σ)])
        (Real.sqrt_nonneg _)).trans hΔ_lin
    have hc2 : |lam| * q.b₁ * σ ≤ q.b₁ / (2 * c_s) * ‖Δ‖ := by
      have hprod : 2 * c_s * (σ * |lam|) ≤ ‖Δ‖ := le_of_pow_le_pow_left₀ two_ne_zero
        (norm_nonneg Δ) <| by
          dsimp only [c_s]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
          exact ((mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (q.b₁ * σ ^ 2 - q.ρ₂ *
            lam ^ 2)] : 4 * (q.b₁ * σ ^ 2) * (q.ρ₂ * lam ^ 2) ≤ _)
            hc_Δ.le).trans hΔ_sq).trans_eq' (by ring)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hprod q.hb₁.le).trans_eq' (by ring)
    have hPnorm : |lam| * ‖P‖ ≤ lam ^ 2 * q.ρ₂ * ‖⟪es n, F.vDot⟫_ℂ‖ +
        |lam| * q.b₁ * σ * ‖⟪es n, timoshenkoNeumannRpow q (1 / 2) F.v⟫_ℂ‖ := by
      have h0 : ‖P‖ ≤ |lam| * q.ρ₂ * ‖⟪es n, F.vDot⟫_ℂ‖ +
          q.b₁ * σ * ‖⟪es n, timoshenkoNeumannRpow q (1 / 2) F.v⟫_ℂ‖ :=
        (norm_sub_le _ _).trans (add_le_add (by rw [norm_mul, norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
          Complex.norm_of_nonneg q.hρ₂.le, mul_assoc]) (by rw [norm_mul, Complex.norm_mul,
          Complex.norm_of_nonneg q.hb₁.le, Complex.norm_of_nonneg hσ_pos.le]))
      exact (mul_le_mul_of_nonneg_left h0 (abs_nonneg _)).trans_eq
        (by rw [mul_add, ← mul_assoc, ← mul_assoc, ← sq, sq_abs]; ring)
    exact mode_sq_bound (abs_nonneg lam) hΔ_pos (vDot_mode_identity q α lam U n) hQ_sq hlam_Q
      (by positivity) (hPnorm.trans ((add_le_add (mul_le_mul_of_nonneg_right hc1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hc2 (norm_nonneg _))).trans_eq (by ring)))
  have hvDot_bd : |lam| * ‖U.1.vDot‖ ^ 2 ≤ C_vDot * M := by
    refine tsum_inner_basis_bound es U.1.vDot fun s ↦ ?_
    have hsum := Finset.sum_le_sum fun n (_ : n ∈ s) ↦ hpt n
    simp only [add_mul, mul_add, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hsh : ∑ n ∈ s, ‖⟪es n, timoshenkoShear q U.1⟫_ℂ‖ ^ 2 ≤ q.κ₁⁻¹ * (C₀ * M) :=
      sum_inner_sq_le_of_sq es s _ (inv_nonneg.mpr q.hκ₁.le)
        (timoshenko_norm_shear_le U.1) ((hbd₀ lam U).1.trans_eq (mul_assoc _ _ _))
    have hdsh : ∑ n ∈ s, ‖⟪es n, dsh⟫_ℂ‖ ^ 2 ≤ q.γ₁⁻¹ * M :=
      (sum_norm_sq_inner_le es s dsh).trans (dsh_norm_sq_le q α lam U)
    have hf1 : ∑ n ∈ s, ‖⟪es n, F.vDot⟫_ℂ‖ * ‖⟪es n, U.1.vDot⟫_ℂ‖ ≤ q.ρ₂⁻¹ * M :=
      (sum_inner_mul_le_mul es s (timoshenko_norm_vDot_le F)
        (timoshenko_norm_vDot_le U.1)).trans_eq
        (by rw [Real.mul_self_sqrt (inv_nonneg.mpr q.hρ₂.le)])
    have hf2 : ∑ n ∈ s, ‖⟪es n, timoshenkoNeumannRpow q (1 / 2) F.v⟫_ℂ‖ * ‖⟪es n, U.1.vDot⟫_ℂ‖ ≤
        Real.sqrt q.b₁⁻¹ * Real.sqrt q.ρ₂⁻¹ * M :=
      sum_inner_mul_le_mul es s (timoshenko_norm_neumannHalf_v_le F) (timoshenko_norm_vDot_le U.1)
    have : 0 ≤ c_lam := by positivity
    calc _ ≤ 2 * (c_lam * (q.κ₁ ^ 2 * (q.κ₁⁻¹ * (C₀ * M)))) + 2 * (c_lam * (q.γ₁ ^ 2 *
          (q.γ₁⁻¹ * M))) + (2 * ((Real.sqrt c_Δ)⁻¹ * (q.ρ₂⁻¹ * M)) +
          2 * (q.b₁ / (2 * c_s) * ((Real.sqrt q.b₁⁻¹ * Real.sqrt q.ρ₂⁻¹) * M))) :=
          hsum.trans (by gcongr)
      _ = C_vDot * M := by dsimp only [C_vDot]; ring
  have hv_bd : |lam| * ‖timoshenkoNeumannRpow q (1 / 2) U.1.v‖ ^ 2 ≤ C_v * M := by
    have htri : |lam * (q.b₁ * ‖timoshenkoNeumannRpow q (1 / 2) U.1.v‖ ^ 2 -
        q.ρ₂ * ‖U.1.vDot‖ ^ 2)| ≤ q.ρ₂ * ‖U.1.vDot‖ * ‖F.vDot‖ +
          q.b₁ * ‖timoshenkoNeumannRpow q (1 / 2) F.v‖ * ‖timoshenkoNeumannRpow q (1 / 2) U.1.v‖ +
          q.κ₁ * ‖U.1.vDot‖ * ‖timoshenkoShear q U.1‖ + q.γ₁ * ‖U.1.vDot‖ * ‖dsh‖ := by
      rw [timoshenko_rotational_equipartition q α lam U, abs_neg]
      exact (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans <| add_le_add ((norm_add_le _
        _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl |>.trans <| add_le_add (add_le_add
        (add_le_add (norm_ofReal_mul_inner q.ρ₂ q.hρ₂.le _ _) (norm_ofReal_mul_inner q.b₁ q.hb₁.le
        _ _)) (norm_ofReal_mul_inner q.κ₁ q.hκ₁.le _ _)) (norm_ofReal_mul_inner q.γ₁ q.hγ₁.le _ _))
    have ht1 : q.ρ₂ * ‖U.1.vDot‖ * ‖F.vDot‖ ≤ M := ((mul_le_mul_of_nonneg_left
      (mul_le_inv_of_le_sqrt_inv (inv_nonneg.mpr q.hρ₂.le) (norm_nonneg _) (norm_nonneg _)
        (timoshenko_norm_vDot_le U.1) (timoshenko_norm_vDot_le F)) q.hρ₂.le).trans_eq'
      (mul_assoc _ _ _).symm).trans_eq (by dsimp only [M]; field_simp)
    have ht2 : q.b₁ * ‖timoshenkoNeumannRpow q (1 / 2) F.v‖ *
        ‖timoshenkoNeumannRpow q (1 / 2) U.1.v‖ ≤ M := ((mul_le_mul_of_nonneg_left
      (mul_le_inv_of_le_sqrt_inv (inv_nonneg.mpr q.hb₁.le) (norm_nonneg _) (norm_nonneg _)
        (timoshenko_norm_neumannHalf_v_le F) (timoshenko_norm_neumannHalf_v_le U.1))
        q.hb₁.le).trans_eq' (mul_assoc _ _ _).symm).trans_eq (by dsimp only [M]; field_simp)
    have ht3 : q.κ₁ * ‖U.1.vDot‖ * ‖timoshenkoShear q U.1‖ ≤
        (q.κ₁ * Real.sqrt q.ρ₂⁻¹ * Real.sqrt q.κ₁⁻¹ * C₀) * M :=
      ((mul_le_mul (mul_le_mul_of_nonneg_left (timoshenko_norm_vDot_le U.1) q.hκ₁.le)
        (timoshenko_norm_shear_le U.1) (norm_nonneg _) (by positivity)).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left ((hbd₀ lam U).1.trans_eq (mul_assoc _ _ _)) (by positivity :
          0 ≤ q.κ₁ * Real.sqrt q.ρ₂⁻¹ * Real.sqrt q.κ₁⁻¹)).trans_eq (by ring))
    have hv_sq : ‖U.1.vDot‖ ^ 2 ≤ (q.ρ₂⁻¹ * C₀) * M :=
      ((pow_le_pow_left₀ (norm_nonneg _) (timoshenko_norm_vDot_le U.1) 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr q.hρ₂.le)])).trans ((mul_le_mul_of_nonneg_left
          ((hbd₀ lam U).1.trans_eq (mul_assoc _ _ _)) (inv_nonneg.mpr q.hρ₂.le)).trans_eq (by ring))
    have ht4 : q.γ₁ * ‖U.1.vDot‖ * ‖dsh‖ ≤ ((q.γ₁ / 2) * (q.ρ₂⁻¹ * C₀ + q.γ₁⁻¹)) * M := by
      nlinarith [mul_le_mul_of_nonneg_left hv_sq (by positivity : 0 ≤ q.γ₁ / 2),
        mul_le_mul_of_nonneg_left (dsh_norm_sq_le q α lam U) (by positivity : 0 ≤ q.γ₁ / 2),
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖U.1.vDot‖ - ‖dsh‖)] :
          ‖U.1.vDot‖ * ‖dsh‖ ≤ (1 / 2) * ‖U.1.vDot‖ ^ 2 + (1 / 2) * ‖dsh‖ ^ 2) q.hγ₁.le]
    have hdiff : q.b₁ * (|lam| * ‖timoshenkoNeumannRpow q (1 / 2) U.1.v‖ ^ 2) -
        q.ρ₂ * (|lam| * ‖U.1.vDot‖ ^ 2) ≤ C_eq * M := by
      rw [show q.b₁ * (|lam| * ‖timoshenkoNeumannRpow q (1 / 2) U.1.v‖ ^ 2) -
          q.ρ₂ * (|lam| * ‖U.1.vDot‖ ^ 2) = |lam| * (q.b₁ *
          ‖timoshenkoNeumannRpow q (1 / 2) U.1.v‖ ^ 2 - q.ρ₂ * ‖U.1.vDot‖ ^ 2) by ring]
      exact ((mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans_eq
        (abs_mul _ _).symm).trans (htri.trans (by dsimp only [C_eq]; linarith))
    have hdiv : q.b₁ * (|lam| * ‖timoshenkoNeumannRpow q (1 / 2) U.1.v‖ ^ 2) ≤
        (C_eq + q.ρ₂ * C_vDot) * M := by linarith [mul_le_mul_of_nonneg_left hvDot_bd q.hρ₂.le]
    have h1 := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr q.hb₁.le)
    rw [inv_mul_cancel_left₀ q.hb₁.ne'] at h1; exact h1.trans_eq (by dsimp only [C_v]; ring)
  exact ⟨(hvDot_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans_eq
      (mul_assoc _ _ _).symm,
    (hv_bd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))).trans_eq
      (mul_assoc _ _ _).symm⟩

/-- **Bounded analyticity of the single Timoshenko semigroup for $\alpha \in [1/2, 1]$**. -/
theorem timoshenkoSemigroup_isBoundedAnalytic_of_mem_Icc_half_one (q : TimoshenkoCoefficients)
    {α : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) :
    let hα01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
    (timoshenkoSemigroup q α hα01).toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup
      (timoshenkoSemigroup_isComplexLinear q α hα01) := by
  intro hα01
  obtain ⟨hmem, K₀, _, hK₀_bd⟩ := imag_mem_resolventSet_and_norm_resolvent_le q hα01
  obtain ⟨C_sh, _, hsh⟩ := timoshenko_shear_imag_shift_bound q α zero_lt_one
  obtain ⟨C_uDot, _, huDot⟩ := timoshenko_uDot_imag_shift_bound q hα01
  obtain ⟨C_v, _, hv⟩ := timoshenko_vDot_and_v_imag_shift_bound q hα zero_lt_one
  let C_an := q.ρ₁ * C_uDot + q.ρ₂ * C_v + q.κ₁ * C_sh + q.b₁ * C_v
  have := q.hρ₁; have := q.hρ₂; have := q.hκ₁; have := q.hb₁
  refine (timoshenkoSemigroup q α hα01).isBoundedAnalyticSemigroup_of_imag_resolvent
    (timoshenkoSemigroup_isComplexLinear q α hα01)
    (fun ω ↦ by rw [timoshenkoSemigroup_complexGenerator]; exact hmem ω) ⟨max K₀ C_an, fun ω ↦ ?_⟩
  rw [timoshenkoSemigroup_complexGenerator]
  by_cases hω : |ω| ≤ 1
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul hω (hK₀_bd ω) (norm_nonneg _) zero_le_one).trans
      ((one_mul K₀).le.trans (le_max_left K₀ C_an))
  · push Not at hω; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hr := LinearPMap.isResolventAt_resolvent (hmem ω)
    let U : (timoshenkoOperator q α).domain := ⟨_, hr.mem_domain y⟩
    have hy := hr.smul_sub_apply y
    have hU_sq : |ω| * ‖(U : TimoshenkoPhaseSpace q)‖ ^ 2 ≤
        C_an * ‖y‖ * ‖(U : TimoshenkoPhaseSpace q)‖ := by
      rw [timoshenko_norm_sq_eq]; dsimp only [C_an]
      linarith [mul_le_mul_of_nonneg_left (hy ▸ huDot ω U) q.hρ₁.le,
        mul_le_mul_of_nonneg_left (hy ▸ (hv hω U).1) q.hρ₂.le,
        mul_le_mul_of_nonneg_left (hy ▸ hsh hω U) q.hκ₁.le,
        mul_le_mul_of_nonneg_left (hy ▸ (hv hω U).2) q.hb₁.le]
    by_cases hU0 : ‖(U : TimoshenkoPhaseSpace q)‖ = 0
    · rw [hU0, mul_zero]; positivity
    · exact (le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using hU_sq) (lt_of_le_of_ne
        (norm_nonneg _) (Ne.symm hU0))).trans (mul_le_mul_of_nonneg_right (le_max_right K₀ C_an)
        (norm_nonneg y))

/-- **Analyticity of the single Timoshenko semigroup for $\alpha \in [1/2, 1]$**. -/
theorem timoshenkoSemigroup_isAnalytic_of_mem_Icc_half_one (q : TimoshenkoCoefficients)
    {α : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) :
    let hα01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
    (timoshenkoSemigroup q α hα01).toStronglyContinuousSemigroup.IsAnalyticSemigroup
      (timoshenkoSemigroup_isComplexLinear q α hα01) :=
  (timoshenkoSemigroup_isBoundedAnalytic_of_mem_Icc_half_one q hα).isAnalyticSemigroup

/-! ### 2. Resonant Eigenmode Disproof on $\alpha \in [0, 1/2)$ -/

private def resonantFreq (q : TimoshenkoCoefficients) (n : ℕ) : ℝ :=
  Real.sqrt (q.b₁ / q.ρ₂) * intervalFreq 0 q.l n

private lemma resonantFreq_pos (q : TimoshenkoCoefficients) (n : ℕ) : 0 < resonantFreq q n :=
  mul_pos (Real.sqrt_pos.mpr (div_pos q.hb₁ q.hρ₂)) (intervalFreq_pos q.hl n)

private def resonantDenom (q : TimoshenkoCoefficients) (n : ℕ) : ℂ :=
  ((intervalFreq 0 q.l n ^ 2 : ℝ) : ℂ) * ((q.κ₁ : ℂ) + Complex.I * (resonantFreq q n : ℂ) *
    (q.γ₁ : ℂ)) - ((q.ρ₁ * resonantFreq q n ^ 2 : ℝ) : ℂ)

private lemma norm_resonantDenom_ge (q : TimoshenkoCoefficients) (n : ℕ) :
    Real.sqrt (q.b₁ / q.ρ₂) * q.γ₁ * intervalFreq 0 q.l n ^ 3 ≤ ‖resonantDenom q n‖ :=
  ((Complex.abs_im_le_norm _).trans' (le_abs_self _)).trans_eq' <| by
    simp only [resonantDenom, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      add_zero, sub_zero, one_mul, zero_add, resonantFreq]; ring

private def resonantCoeff (q : TimoshenkoCoefficients) (n : ℕ) : ℂ :=
  ((q.κ₁ : ℂ) + Complex.I * (resonantFreq q n : ℂ) * (q.γ₁ : ℂ)) / resonantDenom q n

private lemma norm_resonant_kelvin_voigt_le (q : TimoshenkoCoefficients) (n : ℕ) :
    ‖(q.κ₁ : ℂ) + Complex.I * (resonantFreq q n : ℂ) * (q.γ₁ : ℂ)‖ ≤
      (q.κ₁ * (q.l / Real.pi) + q.γ₁ * Real.sqrt (q.b₁ / q.ρ₂)) * intervalFreq 0 q.l n := by
  have hone : 1 ≤ (q.l / Real.pi) * intervalFreq 0 q.l n := (mul_le_mul_of_nonneg_left
    (intervalFreq_ge_pi_div q n) (div_pos q.hl Real.pi_pos).le).trans_eq'
    (by field_simp [q.hl.ne'])
  refine (norm_add_le _ _).trans ?_; rw [Complex.norm_of_nonneg q.hκ₁.le, norm_mul, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_of_nonneg (resonantFreq_pos q n).le,
    Complex.norm_of_nonneg q.hγ₁.le]; dsimp only [resonantFreq]
  nlinarith [le_mul_of_one_le_right q.hκ₁.le hone]

private lemma norm_resonantCoeff_le (q : TimoshenkoCoefficients) :
    ∃ C_a > 0, ∀ n : ℕ, ‖resonantCoeff q n‖ ≤ C_a / intervalFreq 0 q.l n ^ 2 := by
  have := q.hκ₁; have := q.hl; have := q.hb₁; have := q.hρ₂; have := q.hγ₁
  refine ⟨(q.κ₁ * (q.l / Real.pi) + q.γ₁ * Real.sqrt (q.b₁ / q.ρ₂)) /
    (Real.sqrt (q.b₁ / q.ρ₂) * q.γ₁), by positivity, fun n ↦ ?_⟩
  have hσ := intervalFreq_pos q.hl n; rw [resonantCoeff, norm_div]
  exact (div_le_div₀ (by positivity) (norm_resonant_kelvin_voigt_le q n)
    (mul_pos (by positivity) (pow_pos hσ 3)) (norm_resonantDenom_ge q n)).trans_eq
    (by field_simp [hσ.ne'])

private def resonantState (q : TimoshenkoCoefficients) (n : ℕ) : TimoshenkoPhaseSpace q :=
  ⟨⟨resonantCoeff q n • intervalSineBasis 0 q.l q.hl n,
      Submodule.smul_mem _ _ (dirichlet_rpow_mem q (1 / 2) n)⟩,
    (Complex.I * (resonantFreq q n : ℂ) * resonantCoeff q n) • intervalSineBasis 0 q.l q.hl n,
    ⟨(intervalFreq 0 q.l n : ℂ)⁻¹ • intervalCosineZeroMeanBasis 0 q.l q.hl n,
      Submodule.smul_mem _ _ (neumann_rpow_mem q (1 / 2) n)⟩,
    (Complex.I * (resonantFreq q n : ℂ) * (intervalFreq 0 q.l n : ℂ)⁻¹) •
      intervalCosineZeroMeanBasis 0 q.l q.hl n⟩

private lemma resonantState_mem_domain (q : TimoshenkoCoefficients) (α : ℝ) (n : ℕ) :
    resonantState q n ∈ (timoshenkoOperator q α).domain := by
  rw [timoshenkoOperator_domain, mem_timoshenkoDomain_iff, isInTimoshenkoDomain_iff]
  refine ⟨Submodule.smul_mem _ _ (dirichlet_rpow_mem q (1 / 2) n), Submodule.smul_mem _ _
    (neumann_rpow_mem q (1 / 2) n), Submodule.smul_mem _ _ (neumann_rpow_mem q (α - 1) n), ?_, ?_⟩
  · rw [show (q.κ₁ : ℂ) • ((resonantState q n).u : intervalL2 0 q.l) + (q.γ₁ : ℂ) •
        (resonantState q n).uDot = _ • intervalSineBasis 0 q.l q.hl n from by
      dsimp only [resonantState]; rw [smul_smul, smul_smul, ← add_smul]]
    exact Submodule.smul_mem _ _ (intervalSineBasis_mem_dirichletLaplacian1D_domain 0 q.l q.hl n)
  · rw [neumann_rpow_smul_es q (α - 1) n _ rfl]; dsimp only [resonantState]
    rw [smul_smul, smul_smul, ← add_smul]; exact Submodule.smul_mem _ _
      (intervalCosineZeroMeanBasis_mem_neumannZeroMeanLaplacian1D_domain 0 q.l q.hl n)

private def resonantOutCoeff (q : TimoshenkoCoefficients) (α : ℝ) (n : ℕ) : ℂ :=
  let σ := intervalFreq 0 q.l n; let lam := resonantFreq q n
  (q.ρ₂ : ℂ)⁻¹ * (Complex.I * (q.γ₂ : ℂ) * (lam : ℂ) * ((σ ^ (2 * α - 1) : ℝ) : ℂ) -
    ((q.κ₁ : ℂ) + Complex.I * (lam : ℂ) * (q.γ₁ : ℂ)) * (resonantCoeff q n * (σ : ℂ) - (σ : ℂ)⁻¹))

private lemma resonantState_action_eq (q : TimoshenkoCoefficients) (α : ℝ) (n : ℕ) :
    ((resonantFreq q n : ℂ) * Complex.I) • resonantState q n -
      timoshenkoOperator q α ⟨resonantState q n, resonantState_mem_domain q α n⟩ =
      ⟨0, 0, 0, resonantOutCoeff q α n • intervalCosineZeroMeanBasis 0 q.l q.hl n⟩ := by
  set σ := intervalFreq 0 q.l n; set lam := resonantFreq q n; set a := resonantCoeff q n
  set e := intervalSineBasis 0 q.l q.hl n; set es := intervalCosineZeroMeanBasis 0 q.l q.hl n
  set U := resonantState q n; have hU_dom := resonantState_mem_domain q α n
  have hσ_pos := intervalFreq_pos q.hl n
  have hσc : (σ : ℂ)⁻¹ * (σ : ℂ) = 1 := inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne')
  have hA_dir : timoshenkoDirichletOp q ⟨_, timoshenkoOperator_dirichlet_mem ⟨U, hU_dom⟩⟩ =
      ((((q.κ₁ : ℂ) + Complex.I * (lam : ℂ) * (q.γ₁ : ℂ)) * a) * (σ ^ 2 : ℂ)) • e := by
    rw [show (⟨_, timoshenkoOperator_dirichlet_mem ⟨U, hU_dom⟩⟩ : (timoshenkoDirichletOp q).domain)
        = (((q.κ₁ : ℂ) + Complex.I * (lam : ℂ) * (q.γ₁ : ℂ)) * a) •
          ⟨e, intervalSineBasis_mem_dirichletLaplacian1D_domain 0 q.l q.hl n⟩ from Subtype.ext
        <| (by
          dsimp only [U, resonantState]
          rw [SetLike.val_smul, smul_smul, smul_smul, ← add_smul]
          congr 1; ring),
      LinearPMap.map_smul, dirichletLaplacian1D_intervalSineBasis, smul_smul,
      intervalEigenvalue_apply]; dsimp only [σ, e]; push_cast; ring_nf
  have hA_neu : timoshenkoNeumannOp q ⟨_, timoshenkoOperator_neumann_mem ⟨U, hU_dom⟩⟩ =
      ((q.b₁ : ℂ) * (σ : ℂ) + Complex.I * (q.γ₂ : ℂ) * (lam : ℂ) *
        ((σ ^ (2 * α - 1) : ℝ) : ℂ)) • es := by
    have hrpow := neumann_rpow_smul_es q (α - 1) n (Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹)
      (x := ⟨U.vDot, timoshenkoOperator_vDot_mem_sub ⟨U, hU_dom⟩⟩) rfl
    rw [show (⟨_, timoshenkoOperator_neumann_mem ⟨U, hU_dom⟩⟩ : (timoshenkoNeumannOp q).domain) =
        ((q.b₁ : ℂ) * (σ : ℂ)⁻¹ + (q.γ₂ : ℂ) * (Complex.I * (lam : ℂ) * (σ : ℂ)⁻¹ *
          ((σ ^ (2 * (α - 1)) : ℝ) : ℂ))) • ⟨es,
            intervalCosineZeroMeanBasis_mem_neumannZeroMeanLaplacian1D_domain 0 q.l q.hl n⟩ from
        Subtype.ext <| (by dsimp only; rw [SetLike.val_smul, hrpow]; dsimp only [U, resonantState]
                           rw [smul_smul, smul_smul, ← add_smul]),
      LinearPMap.map_smul, neumannZeroMeanLaplacian1D_intervalCosineZeroMeanBasis, smul_smul,
      intervalEigenvalue_apply]
    have hpow : σ⁻¹ * σ ^ (2 * (α - 1)) * σ ^ 2 = σ ^ (2 * α - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast σ 2, ← Real.rpow_add hσ_pos,
        ← Real.rpow_add hσ_pos]; congr 1; ring
    congr 1; dsimp only [σ]; rw [← hpow]; push_cast; linear_combination (q.b₁ : ℂ) * (σ : ℂ) * hσc
  have hdv (c : ℂ) {x : (timoshenkoNeumannRpow q (1 / 2)).domain}
      (hx : (x : intervalZeroMeanL2 0 q.l q.hl) = c • es) :
      timoshenkoNeumannDeriv q x = -(c * (σ : ℂ)) • e := by
    rw [show x = c • ⟨es, neumann_rpow_mem q (1 / 2) n⟩ from Subtype.ext hx,
      (timoshenkoNeumannDeriv q).map_smul, neumannZeroMeanDeriv1D_intervalCosineZeroMeanBasis,
      smul_smul, mul_neg, neg_smul]
  have hdu (c : ℂ) {x : (timoshenkoDirichletRpow q (1 / 2)).domain}
      (hx : (x : intervalL2 0 q.l) = c • e) :
      timoshenkoDirichletDeriv q x = (c * (σ : ℂ)) • es := by
    rw [show x = c • ⟨e, dirichlet_rpow_mem q (1 / 2) n⟩ from Subtype.ext hx,
      (timoshenkoDirichletDeriv q).map_smul, dirichletDeriv1D_intervalSineBasis, smul_smul]
  refine TimoshenkoPhaseSpace.ext (Subtype.ext ?_) ?_ (Subtype.ext ?_) ?_
  · simp only [TimoshenkoPhaseSpace.sub_u, TimoshenkoPhaseSpace.smul_u, timoshenkoOperator_u,
      Submodule.coe_sub, SetLike.val_smul, Submodule.coe_zero, resonantState, smul_smul]; module
  · rw [TimoshenkoPhaseSpace.sub_uDot, TimoshenkoPhaseSpace.smul_uDot, timoshenkoOperator_uDot,
      hA_dir]; dsimp only; rw [hdv _ rfl, hdv _ rfl]; dsimp only [U, resonantState, e, σ]
    simp only [mul_assoc, show (intervalFreq 0 q.l n : ℂ)⁻¹ * (intervalFreq 0 q.l n : ℂ) = 1
      from hσc, mul_one, ← neg_smul, sub_eq_add_neg, smul_smul, ← add_smul]
    refine (congrArg (· • intervalSineBasis 0 q.l q.hl n) ?_).trans (zero_smul _ _)
    have hda : resonantDenom q n * a = (q.κ₁ : ℂ) + Complex.I * (lam : ℂ) * (q.γ₁ : ℂ) := by
      have := q.hb₁; have := q.hρ₂; have := q.hγ₁
      exact mul_div_cancel₀ _ <| norm_pos_iff.mp <| (by positivity :
        0 < Real.sqrt (q.b₁ / q.ρ₂) * q.γ₁ * intervalFreq 0 q.l n ^ 3).trans_le
        (norm_resonantDenom_ge q n)
    dsimp only [resonantDenom, lam] at hda ⊢; push_cast at hda ⊢
    field_simp [Complex.ofReal_ne_zero.mpr q.hρ₁.ne']
    linear_combination hda + (q.ρ₁ : ℂ) * a * (resonantFreq q n : ℂ) ^ 2 * Complex.I_sq
  · simp only [TimoshenkoPhaseSpace.sub_v, TimoshenkoPhaseSpace.smul_v, timoshenkoOperator_v,
      Submodule.coe_sub, SetLike.val_smul, Submodule.coe_zero, resonantState, smul_smul]; module
  · rw [TimoshenkoPhaseSpace.sub_vDot, TimoshenkoPhaseSpace.smul_vDot, timoshenkoOperator_vDot,
      hA_neu, timoshenkoShear_apply]; dsimp only; rw [hdu _ rfl, hdu _ rfl]
    dsimp only [U, resonantState, es]
    simp only [← neg_smul, sub_eq_add_neg, smul_smul, ← add_smul]; congr 1
    have h2 : (lam : ℂ) ^ 2 * (σ : ℂ)⁻¹ = (q.ρ₂ : ℂ)⁻¹ * ((q.b₁ : ℂ) * (σ : ℂ)) := by
      have hsq : q.ρ₂ * lam ^ 2 = q.b₁ * σ ^ 2 := by
        dsimp only [lam, σ, resonantFreq]
        rw [mul_pow, Real.sq_sqrt (div_nonneg q.hb₁.le q.hρ₂.le)]; field_simp [q.hρ₂.ne']
      exact_mod_cast (by dsimp only [σ] at hsq ⊢; field_simp [q.hρ₂.ne', hσ_pos.ne']; linarith :
        lam ^ 2 * σ⁻¹ = q.ρ₂⁻¹ * (q.b₁ * σ))
    dsimp only [resonantOutCoeff, lam, σ]
    linear_combination ((lam : ℂ) ^ 2 * (σ : ℂ)⁻¹) * Complex.I_sq - h2

private lemma resonantState_action_bounds (q : TimoshenkoCoefficients) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C_F > 0, ∀ n : ℕ,
      let F := ((resonantFreq q n : ℂ) * Complex.I) • resonantState q n -
        timoshenkoOperator q α ⟨resonantState q n, resonantState_mem_domain q α n⟩
      F ≠ 0 ∧ ‖F‖ ≤ C_F * intervalFreq 0 q.l n ^ (2 * α) ∧
        Real.sqrt q.b₁ ≤ ‖resonantState q n‖ := by
  obtain ⟨C_a, hC_a, ha_bd⟩ := norm_resonantCoeff_le q
  let A₁ := q.ρ₂⁻¹ * (q.γ₂ * Real.sqrt (q.b₁ / q.ρ₂))
  let A₀ := q.ρ₂⁻¹ * (q.κ₁ * (q.l / Real.pi) + q.γ₁ * Real.sqrt (q.b₁ / q.ρ₂)) * (C_a + 1)
  let C_F := Real.sqrt q.ρ₂ * (A₁ + A₀ * ((Real.pi / q.l) ^ (2 * α))⁻¹)
  have := q.hκ₁; have := q.hl; have := q.hb₁; have := q.hρ₂; have := q.hγ₁; have := q.hγ₂
  have hA₀ : 0 < A₀ := by positivity
  refine ⟨C_F, by positivity, fun n ↦ ?_⟩
  set σ := intervalFreq 0 q.l n; set lam := resonantFreq q n; set a := resonantCoeff q n
  set es := intervalCosineZeroMeanBasis 0 q.l q.hl n; set U := resonantState q n
  have hU_dom := resonantState_mem_domain q α n
  set F := ((lam : ℂ) * Complex.I) • U - timoshenkoOperator q α ⟨U, hU_dom⟩
  have hσ_pos := intervalFreq_pos q.hl n; have hlam_pos := resonantFreq_pos q n
  have hc_bound : ‖resonantOutCoeff q α n‖ ≤ A₁ * σ ^ (2 * α) + A₀ := by
    have hdiff : ‖a * (σ : ℂ) - (σ : ℂ)⁻¹‖ ≤ (C_a + 1) * σ⁻¹ := (norm_sub_le _ _).trans <| by
      rw [norm_mul, Complex.norm_of_nonneg hσ_pos.le, norm_inv, Complex.norm_of_nonneg hσ_pos.le]
      have ha1 := (mul_le_mul_of_nonneg_right (ha_bd n) hσ_pos.le).trans_eq
        (by dsimp only [σ]; field_simp [hσ_pos.ne'] : C_a / σ ^ 2 * σ = C_a * σ⁻¹); linarith
    have h1 : ‖Complex.I * (q.γ₂ : ℂ) * (lam : ℂ) * ((σ ^ (2 * α - 1) : ℝ) : ℂ)‖ =
        q.γ₂ * Real.sqrt (q.b₁ / q.ρ₂) * σ ^ (2 * α) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg q.hγ₂.le,
        Complex.norm_of_nonneg hlam_pos.le, Complex.norm_of_nonneg (Real.rpow_nonneg hσ_pos.le _)]
      dsimp only [lam, resonantFreq]; rw [mul_assoc q.γ₂, mul_assoc (Real.sqrt _),
        show σ * σ ^ (2 * α - 1) = σ ^ (2 * α) by
          nth_rw 1 [← Real.rpow_one σ]; rw [← Real.rpow_add hσ_pos]; congr 1; ring]; ring
    have h2 : ‖((q.κ₁ : ℂ) + Complex.I * (lam : ℂ) * (q.γ₁ : ℂ)) * (a * (σ : ℂ) - (σ : ℂ)⁻¹)‖ ≤
        (q.κ₁ * (q.l / Real.pi) + q.γ₁ * Real.sqrt (q.b₁ / q.ρ₂)) * (C_a + 1) := by
      rw [norm_mul]; exact (mul_le_mul (norm_resonant_kelvin_voigt_le q n) hdiff (norm_nonneg _)
        (by positivity)).trans_eq (by rw [mul_mul_mul_comm, mul_inv_cancel₀ hσ_pos.ne', mul_one])
    dsimp only [resonantOutCoeff]; rw [norm_mul, norm_inv, Complex.norm_of_nonneg q.hρ₂.le]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1.le h2))
      (inv_nonneg.mpr q.hρ₂.le)).trans_eq (by dsimp only [A₁, A₀]; ring)
  have hF_norm : ‖F‖ ≤ C_F * σ ^ (2 * α) := by
    have hnorm_es : ‖es‖ = 1 := (intervalCosineZeroMeanBasis 0 q.l q.hl).orthonormal.1 n
    have hsq : ‖F‖ ^ 2 = q.ρ₂ * ‖resonantOutCoeff q α n‖ ^ 2 := by
      rw [timoshenko_norm_sq_eq, show F = ⟨0, 0, 0, resonantOutCoeff q α n • es⟩ from
        resonantState_action_eq q α n, timoshenkoShear_apply, (timoshenkoDirichletDeriv q).map_zero]
      simp [(timoshenkoNeumannRpow q (1 / 2)).map_zero, norm_smul, hnorm_es]
    have h1_le : 1 ≤ ((Real.pi / q.l) ^ (2 * α))⁻¹ * σ ^ (2 * α) :=
      (le_inv_mul_iff₀ (Real.rpow_pos_of_pos (div_pos Real.pi_pos q.hl) _)).mpr <| by
        simpa only [mul_one] using Real.rpow_le_rpow (div_pos Real.pi_pos q.hl).le
          (intervalFreq_ge_pi_div q n) (by linarith [hα.1])
    rw [← Real.sqrt_sq (norm_nonneg F), hsq, Real.sqrt_mul q.hρ₂.le, Real.sqrt_sq (norm_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hc_bound.trans (by
      nlinarith [mul_le_mul_of_nonneg_left h1_le hA₀.le] : A₁ * σ ^ (2 * α) + A₀ ≤
        (A₁ + A₀ * ((Real.pi / q.l) ^ (2 * α))⁻¹) * σ ^ (2 * α)))
      (Real.sqrt_nonneg _)).trans_eq (by dsimp only [C_F]; ring)
  have hU_norm : Real.sqrt q.b₁ ≤ ‖U‖ := by
    have hrpow : timoshenkoNeumannRpow q (1 / 2) U.v = es := by
      rw [neumann_rpow_smul_es q (1 / 2) n _ rfl, show 2 * (1 / 2 : ℝ) = 1 by norm_num,
        Real.rpow_one, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'), one_smul]
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    rw [timoshenko_norm_sq_eq, hrpow, (intervalCosineZeroMeanBasis 0 q.l q.hl).orthonormal.1 n,
      one_pow, mul_one]; linarith [mul_nonneg q.hρ₁.le (sq_nonneg ‖U.uDot‖), mul_nonneg q.hρ₂.le
      (sq_nonneg ‖U.vDot‖), mul_nonneg q.hκ₁.le (sq_nonneg ‖timoshenkoShear q U‖)]
  refine ⟨fun h0 ↦ ?_, hF_norm, hU_norm⟩
  have hid := resolvent_apply_smul_sub q hα lam ⟨U, hU_dom⟩
  change (timoshenkoOperator q α).resolvent ((lam : ℂ) * Complex.I) F = U at hid
  rw [h0, map_zero] at hid
  linarith [hU_norm, Real.sqrt_pos.mpr q.hb₁, show ‖U‖ = 0 by rw [← hid, norm_zero]]

/-- **Failure of analyticity for $\alpha \in [0, 1/2)$**: `timoshenkoSemigroup q α` is not an
analytic $C_0$-semigroup whenever $\alpha < 1/2$. -/
theorem not_timoshenkoSemigroup_isAnalytic_of_lt_half (q : TimoshenkoCoefficients) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hα_lt : α < 1 / 2) :
    ¬ (timoshenkoSemigroup q α hα).toStronglyContinuousSemigroup.IsAnalyticSemigroup
      (timoshenkoSemigroup_isComplexLinear q α hα) := by
  let S := timoshenkoSemigroup q α hα
  rw [S.toStronglyContinuousSemigroup.isAnalyticSemigroup_iff_limsup_imag_resolvent
    (timoshenkoSemigroup_isComplexLinear q α hα) S.hasGrowthBound (fun ω ↦ by
      rw [timoshenkoSemigroup_complexGenerator]
      exact imag_mem_resolventSet_timoshenkoOperator q hα ω), timoshenkoSemigroup_complexGenerator]
  suffices Filter.limsup (fun ω : ℝ ↦
      (‖(ω : ℂ) • (timoshenkoOperator q α).resolvent ((ω : ℂ) * Complex.I)‖ : EReal))
      (Filter.cocompact ℝ) = ⊤ by rw [this]; exact lt_irrefl ⊤
  obtain ⟨C_F, hC_F, hact⟩ := resonantState_action_bounds q hα
  let c_low := Real.sqrt (q.b₁ / q.ρ₂) * Real.sqrt q.b₁ / C_F
  have hc_low : 0 < c_low :=
    div_pos (mul_pos (Real.sqrt_pos.mpr (div_pos q.hb₁ q.hρ₂)) (Real.sqrt_pos.mpr q.hb₁)) hC_F
  have hres_low (n : ℕ) : c_low * intervalFreq 0 q.l n ^ (1 - 2 * α) ≤
      ‖(resonantFreq q n : ℂ) • (timoshenkoOperator q α).resolvent
        ((resonantFreq q n : ℂ) * Complex.I)‖ := by
    obtain ⟨hF_ne, hF_norm, hU_norm⟩ := hact n
    set lam := resonantFreq q n; set σ := intervalFreq 0 q.l n; set U := resonantState q n
    set F := ((lam : ℂ) * Complex.I) • U -
      timoshenkoOperator q α ⟨U, resonantState_mem_domain q α n⟩
    have hid : (timoshenkoOperator q α).resolvent ((lam : ℂ) * Complex.I) F = U :=
      resolvent_apply_smul_sub q hα lam ⟨U, resonantState_mem_domain q α n⟩
    have hlam_pos := resonantFreq_pos q n; have hσ_pos := intervalFreq_pos q.hl n
    refine le_of_mul_le_mul_right ((?_ : _ ≤ lam * Real.sqrt q.b₁).trans ?_)
      (norm_pos_iff.mpr hF_ne)
    · refine (mul_le_mul_of_nonneg_left hF_norm (by positivity)).trans_eq ?_
      dsimp only [c_low, lam, resonantFreq]; rw [mul_mul_mul_comm, ← Real.rpow_add hσ_pos,
        show 1 - 2 * α + 2 * α = 1 by ring, Real.rpow_one]; field_simp [hC_F.ne']
    · rw [norm_smul, Complex.norm_of_nonneg hlam_pos.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hU_norm.trans (hid ▸ ContinuousLinearMap.le_opNorm _ F))
        hlam_pos.le
  have htend_σ : Tendsto (intervalFreq 0 q.l) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const
      (div_pos Real.pi_pos q.hl)).congr fun n ↦ by
        simp only [intervalFreq_apply, sub_zero, Nat.cast_add, Nat.cast_one, mul_div_assoc]
  have htend_norm : Tendsto (fun n : ℕ ↦ ‖(resonantFreq q n : ℂ) •
      (timoshenkoOperator q α).resolvent ((resonantFreq q n : ℂ) * Complex.I)‖) atTop atTop :=
    tendsto_atTop_mono hres_low (((tendsto_rpow_atTop (by linarith [hα_lt] : 0 < 1 - 2 * α)).comp
      htend_σ).const_mul_atTop hc_low)
  have htend_lam : Tendsto (resonantFreq q) atTop (Filter.cocompact ℝ) := atTop_le_cocompact.trans'
    (htend_σ.const_mul_atTop (Real.sqrt_pos.mpr (div_pos q.hb₁ q.hρ₂)))
  by_contra hne
  obtain ⟨B, hB, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hne)
  obtain ⟨n, hn1, hn2⟩ := (((htend_lam.eventually (Filter.eventually_lt_of_limsup_lt hB)).mono
    fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn).and (tendsto_atTop.mp htend_norm B)).exists; linarith

/-- **Failure of bounded analyticity for $\alpha \in [0, 1/2)$**. -/
theorem not_timoshenkoSemigroup_isBoundedAnalytic_of_lt_half (q : TimoshenkoCoefficients) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hα_lt : α < 1 / 2) :
    ¬ (timoshenkoSemigroup q α hα).toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup
      (timoshenkoSemigroup_isComplexLinear q α hα) := fun hba ↦
  not_timoshenkoSemigroup_isAnalytic_of_lt_half q hα hα_lt hba.isAnalyticSemigroup

/-! ### 3. Sharp Characterization and Physical Witnesses -/

/-- **Sharp analyticity characterization** for the single Timoshenko beam semigroup:
$S_1(t) = e^{t \mathbb{B}_1}$ is analytic iff $\alpha \in [1/2, 1]$. -/
theorem timoshenkoSemigroup_isAnalytic_iff (q : TimoshenkoCoefficients) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (timoshenkoSemigroup q α hα).toStronglyContinuousSemigroup.IsAnalyticSemigroup
        (timoshenkoSemigroup_isComplexLinear q α hα) ↔ α ∈ Set.Icc (1 / 2 : ℝ) 1 :=
  ⟨fun ha ↦ by_contra fun h ↦ not_timoshenkoSemigroup_isAnalytic_of_lt_half q hα
    (lt_of_not_ge fun hge ↦ h ⟨hge, hα.2⟩) ha, timoshenkoSemigroup_isAnalytic_of_mem_Icc_half_one q⟩

/-- **Sharp bounded analyticity characterization** for the single Timoshenko beam semigroup:
$S_1(t) = e^{t \mathbb{B}_1}$ is bounded analytic iff $\alpha \in [1/2, 1]$. -/
theorem timoshenkoSemigroup_isBoundedAnalytic_iff (q : TimoshenkoCoefficients) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (timoshenkoSemigroup q α hα).toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup
        (timoshenkoSemigroup_isComplexLinear q α hα) ↔ α ∈ Set.Icc (1 / 2 : ℝ) 1 :=
  ⟨fun hba ↦ by_contra fun h ↦ not_timoshenkoSemigroup_isBoundedAnalytic_of_lt_half q hα
    (lt_of_not_ge fun hge ↦ h ⟨hge, hα.2⟩) hba,
    timoshenkoSemigroup_isBoundedAnalytic_of_mem_Icc_half_one q⟩

/-- **Disproof of the literal Section 6 analyticity claim on $[0, 1]$**
(`NanoarXiv10102025.tex:1072`): it is false that the single Timoshenko semigroup
$S_1(t) = e^{t \mathbb{B}_1}$ is analytic for all $\alpha \in [0, 1]$. -/
theorem not_timoshenko_analyticity_on_unit_interval :
    ¬ ∀ (q : TimoshenkoCoefficients) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1),
      (timoshenkoSemigroup q α hα).toStronglyContinuousSemigroup.IsAnalyticSemigroup
        (timoshenkoSemigroup_isComplexLinear q α hα) := fun hall ↦
  not_timoshenkoSemigroup_isAnalytic_of_lt_half TimoshenkoCoefficients.physical
    (α := 1 / 4) (by norm_num) (by norm_num)
    (hall TimoshenkoCoefficients.physical (1 / 4) (by norm_num))

/-- Concrete physical witness on `TimoshenkoCoefficients.physical`: at $\alpha = 1/2$ the single
Timoshenko semigroup is bounded analytic and analytic, whereas at $\alpha = 1/4$ it is uniformly
exponentially stable yet neither analytic nor bounded analytic. -/
theorem timoshenkoSemigroup_physical_analyticity_witness :
    let q := TimoshenkoCoefficients.physical;
    StronglyContinuousSemigroup.IsBoundedAnalyticSemigroup
        (timoshenkoSemigroup q (1 / 2) (by norm_num)).toStronglyContinuousSemigroup
        (timoshenkoSemigroup_isComplexLinear q (1 / 2) (by norm_num)) ∧
      StronglyContinuousSemigroup.IsAnalyticSemigroup
        (timoshenkoSemigroup q (1 / 2) (by norm_num)).toStronglyContinuousSemigroup
        (timoshenkoSemigroup_isComplexLinear q (1 / 2) (by norm_num)) ∧
      StronglyContinuousSemigroup.IsUniformlyExponentiallyStable
        (timoshenkoSemigroup q (1 / 4) (by norm_num)).toStronglyContinuousSemigroup ∧
      ¬ StronglyContinuousSemigroup.IsAnalyticSemigroup
        (timoshenkoSemigroup q (1 / 4) (by norm_num)).toStronglyContinuousSemigroup
        (timoshenkoSemigroup_isComplexLinear q (1 / 4) (by norm_num)) ∧
      ¬ StronglyContinuousSemigroup.IsBoundedAnalyticSemigroup
        (timoshenkoSemigroup q (1 / 4) (by norm_num)).toStronglyContinuousSemigroup
        (timoshenkoSemigroup_isComplexLinear q (1 / 4) (by norm_num)) :=
  ⟨timoshenkoSemigroup_isBoundedAnalytic_of_mem_Icc_half_one _ (α := 1 / 2) (by norm_num),
    timoshenkoSemigroup_isAnalytic_of_mem_Icc_half_one _ (α := 1 / 2) (by norm_num),
    timoshenkoSemigroup_isUniformlyExponentiallyStable _ (α := 1 / 4) (by norm_num),
    not_timoshenkoSemigroup_isAnalytic_of_lt_half _ (α := 1 / 4) (by norm_num) (by norm_num),
    not_timoshenkoSemigroup_isBoundedAnalytic_of_lt_half _ (α := 1 / 4) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2510_09865
