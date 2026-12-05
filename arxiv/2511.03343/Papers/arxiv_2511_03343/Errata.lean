module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Walsken, Matthias Ehrhardt, Pavel
   Petrov, "A Spectral Split-Step Padé Method for Guided Wave Propagation", arXiv:2511.03343
   (v1), https://arxiv.org/abs/2511.03343. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03343.HelmholtzPade
public import Papers.arxiv_2511_03343.SoundSpeedProfiles
public import Papers.arxiv_2511_03343.SpectralDiscrete
public import Papers.arxiv_2511_03343.Starters

/-!
# Source Statement Discrepancies: Counterexamples and Sharp Repairs

This module formalizes compiling counterexamples on genuine carriers satisfying all standing
assumptions—together with the corresponding sharp repaired statements—for the four compiled-source
discrepancies in `paper.tex` (`arXiv:2511.03343v1`).

## Main declarations

* **Erratum 1 (Isovelocity differential operator)**:
  `Papers.«arxiv-2511.03343».isovelLiteralOp`, `Papers.«arxiv-2511.03343».isovelTrueOp`,
  `Papers.«arxiv-2511.03343».isovelLiteralOp_ne_isovelTrueOp_dirichlet`,
  `Papers.«arxiv-2511.03343».erratum1_isovelocity_counterexample`,
  `Papers.«arxiv-2511.03343».isovelTrueOp_dirichletSineModeFun_eq`,
  `Papers.«arxiv-2511.03343».isovelTrueOp_periodicModeFun_eq`.
* **Erratum 2 (Discrete Fourier transform multiplier and inverse)**:
  `Papers.«arxiv-2511.03343».dftLiteralOp`, `Papers.«arxiv-2511.03343».dftLiteralInv`,
  `Papers.«arxiv-2511.03343».dftIsovelOp_eq_dftLiteralOp_iff`,
  `Papers.«arxiv-2511.03343».dftIsovelOp_periodicSample_ne_dftLiteralOp`,
  `Papers.«arxiv-2511.03343».erratum2_dft_omitted_bTilde_counterexample`,
  `Papers.«arxiv-2511.03343».dftIsovel_nonresonant_repair`.
* **Erratum 3 (Sturm–Liouville eigenvalue sign)**:
  `Papers.«arxiv-2511.03343».IsSturmLiouvilleDirichletLiteral`,
  `Papers.«arxiv-2511.03343».not_isSturmLiouvilleDirichletLiteral_of_mode`,
  `Papers.«arxiv-2511.03343».not_isSturmLiouvilleDirichletLiteral_isovelModeFun`,
  `Papers.«arxiv-2511.03343».erratum3_sturmLiouville_literal_no_real_kappa`,
  `Papers.«arxiv-2511.03343».sturmLiouvilleDirichlet_helmholtz_repair`.
* **Erratum 4 (Greene's source starter exponent)**:
  `Papers.«arxiv-2511.03343».greeneStarterLiteral`,
  `Papers.«arxiv-2511.03343».tendsto_abs_greeneStarterLiteral_atBot`,
  `Papers.«arxiv-2511.03343».greeneStarterLiteral_not_symm`,
  `Papers.«arxiv-2511.03343».greeneStarterLiteral_not_symm_exists`,
  `Papers.«arxiv-2511.03343».not_memLp_greeneStarterLiteral`,
  `Papers.«arxiv-2511.03343».erratum4_greene_counterexample`,
  `Papers.«arxiv-2511.03343».greeneStarter_symm_and_memLp`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2511.03343v1`):
* **Erratum 1** (Section 3, line 275, isovelocity display equation after `\label{eq:1dHelmholtz}`):
  `isovelLiteralOp`, `isovelTrueOp`, `erratum1_isovelocity_counterexample`,
  `isovelTrueOp_dirichletSineModeFun_eq`.
* **Erratum 2** (Section 3, lines 279 and 286–287, Eqs. (9), (10a)–(10b)
  `\label{eq:inverse_isovel}`): `dftLiteralOp`, `dftLiteralInv`,
  `erratum2_dft_omitted_bTilde_counterexample`, `dftIsovel_nonresonant_repair`.
* **Erratum 3** (Subsection 3.2, line 370, Eq. (17)):
  `IsSturmLiouvilleDirichletLiteral`, `erratum3_sturmLiouville_literal_no_real_kappa`,
  `sturmLiouvilleDirichlet_helmholtz_repair`.
* **Erratum 4** (Subsection 3.2, line 381, Eq. (18) `\label{eq:Greene}`):
  `greeneStarterLiteral`, `erratum4_greene_counterexample`, `greeneStarter_symm_and_memLp`.

## Formalization notes

1. In the isovelocity display equation after `\label{eq:1dHelmholtz}`, the source prints
   $\hat{L}_j w_j(z) = (1 + \tilde{b}_j \delta k^2(z)) w_j(z)$ instead of
   $(1 + \tilde{b}_j \partial_z^2) w_j(z)$. When $\delta k^2(z) = 0$, the literal formula reduces
   to the identity operator and disagrees with $1 + \tilde{b}_j \partial_z^2$ on every smooth
   Dirichlet eigenmode whenever $\tilde{b}_j \neq 0$.
2. In the DFT equations and `\label{eq:inverse_isovel}`, the scalar multiplier $\tilde{b}_j$
   multiplying $(\ell \cdot 2\mathrm{i}\pi / H)^2$ is omitted, yielding the symbol of
   $1 + \partial_z^2$ rather than $1 + \tilde{b}_j \partial_z^2$.
3. In the Sturm–Liouville problem, the equation is printed as
   $\partial_z^2 \Psi_m + [k^2(z) + \kappa^2] \Psi_m = 0$ with $+ \kappa^2$ in place of
   $- \kappa_m^2$; for propagating modes with $(m + 1)\pi / H < k_0$, the literal equation admits
   no real wavenumber $\kappa$ on `isovelModeFun H m`.
4. In `\label{eq:Greene}`, the Gaussian exponent is printed as $-k^2 (z - z_s) / 3.0512$ without
   squaring $(z - z_s)$ and without the subscript on $k_0$; for any $k_0 > 0$, the literal
   expression grows unboundedly as $z \to -\infty$, fails symmetry about $z_s$, and does not
   belong to $L^2(\mathbb{R})$.
-/

public section

namespace Papers.arxiv_2511_03343

open MeasureTheory Set

/-! ### 1. Isovelocity Differential Operator Discrepancy -/

section Erratum1

/-- Literal printed isovelocity operator `(1 + b̃ δk²(z)) w(z)` from the source display formula. -/
noncomputable def isovelLiteralOp (bTilde : ℂ) (deltaKSq : ℝ → ℂ) (w : ℝ → ℂ) (z : ℝ) : ℂ :=
  (1 + bTilde * deltaKSq z) * w z

/-- Function-level unfolding equation for `isovelLiteralOp`. -/
theorem isovelLiteralOp_def (bTilde : ℂ) (deltaKSq : ℝ → ℂ) (w : ℝ → ℂ) :
    isovelLiteralOp bTilde deltaKSq w = fun z ↦ (1 + bTilde * deltaKSq z) * w z := by
  rfl

@[simp, grind =]
theorem isovelLiteralOp_apply (bTilde : ℂ) (deltaKSq : ℝ → ℂ) (w : ℝ → ℂ) (z : ℝ) :
    isovelLiteralOp bTilde deltaKSq w z = (1 + bTilde * deltaKSq z) * w z := by
  rfl

/-- Intended isovelocity Helmholtz operator `(1 + b̃ ∂_z²) w(z) = w(z) + b̃ ∂_z² w(z)`. -/
noncomputable def isovelTrueOp (bTilde : ℂ) (w : ℝ → ℂ) (z : ℝ) : ℂ :=
  w z + bTilde * iteratedDeriv 2 w z

/-- Function-level unfolding equation for `isovelTrueOp`. -/
theorem isovelTrueOp_def (bTilde : ℂ) (w : ℝ → ℂ) :
    isovelTrueOp bTilde w = fun z ↦ w z + bTilde * iteratedDeriv 2 w z := by
  rfl

@[simp, grind =]
theorem isovelTrueOp_apply (bTilde : ℂ) (w : ℝ → ℂ) (z : ℝ) :
    isovelTrueOp bTilde w z = w z + bTilde * iteratedDeriv 2 w z := by
  rfl

/-- Sharp repaired action of `isovelTrueOp` on every normalized Dirichlet sine mode. -/
theorem isovelTrueOp_dirichletSineModeFun_eq (H : ℝ) (bTilde : ℂ) (m : ℕ) (z : ℝ) :
    isovelTrueOp bTilde (dirichletSineModeFun H m) z =
      dirichletSymbol H bTilde m * dirichletSineModeFun H m z := by
  rw [isovelTrueOp_apply, dirichletSineModeFun_helmholtz_eq]

/-- Sharp repaired action of `isovelTrueOp` on every smooth periodic Fourier mode. -/
theorem isovelTrueOp_periodicModeFun_eq (H : ℝ) (bTilde : ℂ) (n : ℤ) (z : ℝ) :
    isovelTrueOp bTilde (periodicModeFun H n) z =
      periodicSymbol H bTilde n * periodicModeFun H n z := by
  rw [isovelTrueOp_apply, periodicModeFun_helmholtz_eq]

/-- For every `H > 0`, `b̃ ≠ 0`, and mode index `m : ℕ`, the literal isovelocity formula with
`δk² = 0` differs from the differential operator `1 + b̃ ∂_z²` at `z = H / (2 * (m + 1))`. -/
theorem isovelLiteralOp_ne_isovelTrueOp_dirichlet {H : ℝ} (hH : 0 < H) {bTilde : ℂ}
    (hb : bTilde ≠ 0) (m : ℕ) :
    isovelLiteralOp bTilde (fun _ ↦ 0) (dirichletSineModeFun H m) (H / (2 * (m + 1))) ≠
      isovelTrueOp bTilde (dirichletSineModeFun H m) (H / (2 * (m + 1))) := by
  let z : ℝ := H / (2 * (m + 1))
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have harg : ((m + 1 : ℕ) : ℝ) * Real.pi * z / H = Real.pi / 2 := by
    dsimp [z]
    push_cast
    field_simp [hH.ne', hm_ne]
  have hw_eq : dirichletSineModeFun H m z = (Real.sqrt (2 / H) : ℂ) := by
    rw [dirichletSineModeFun_apply, harg, Real.sin_pi_div_two, mul_one]
  have hw_ne : dirichletSineModeFun H m z ≠ 0 := by
    rw [hw_eq]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hfreq_ne : ((((m + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2 ≠ 0 := by
    apply pow_ne_zero 2
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero hm_ne Real.pi_ne_zero) hH.ne')
  intro heq
  have heq' : isovelLiteralOp bTilde (fun _ ↦ 0) (dirichletSineModeFun H m) z =
      isovelTrueOp bTilde (dirichletSineModeFun H m) z := heq
  rw [isovelLiteralOp_apply, isovelTrueOp_dirichletSineModeFun_eq, dirichletSymbol_def] at heq'
  have hdiff : bTilde * (((((m + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2) *
      dirichletSineModeFun H m z = 0 := by
    have hmul : (1 + bTilde * 0) * dirichletSineModeFun H m z = dirichletSineModeFun H m z := by
      ring
    rw [hmul] at heq'
    linear_combination heq'
  exact absurd hdiff (mul_ne_zero (mul_ne_zero hb hfreq_ne) hw_ne)

/-- Concrete genuine-domain counterexample on `H = 1`, `C^∞` Dirichlet mode
`dirichletSineModeFun 1 0` (vanishing at `0` and `1`), and both non-resonant `b̃ = i` and
`b̃ = 1`. -/
theorem erratum1_isovelocity_counterexample :
    (∀ m : ℕ, dirichletSymbol 1 Complex.I m ≠ 0) ∧
      ContDiff ℝ ⊤ (dirichletSineModeFun 1 0) ∧
      dirichletSineModeFun 1 0 0 = 0 ∧
      dirichletSineModeFun 1 0 1 = 0 ∧
      isovelLiteralOp Complex.I (fun _ ↦ 0) (dirichletSineModeFun 1 0) (1 / 2) ≠
        isovelTrueOp Complex.I (dirichletSineModeFun 1 0) (1 / 2) ∧
      isovelLiteralOp 1 (fun _ ↦ 0) (dirichletSineModeFun 1 0) (1 / 2) ≠
        isovelTrueOp 1 (dirichletSineModeFun 1 0) (1 / 2) := by
  have hz : (1 : ℝ) / (2 * ((0 : ℕ) + 1 : ℝ)) = 1 / 2 := by norm_num
  refine ⟨isovel_nonresonance_witness_I.2.1, contDiff_dirichletSineModeFun 1 0,
    dirichletSineModeFun_zero 1 0, dirichletSineModeFun_right 1 0, ?_, ?_⟩
  · simpa only [hz] using
      isovelLiteralOp_ne_isovelTrueOp_dirichlet (H := 1) one_pos Complex.I_ne_zero 0
  · simpa only [hz] using
      isovelLiteralOp_ne_isovelTrueOp_dirichlet (H := 1) one_pos one_ne_zero 0

end Erratum1

/-! ### 2. Discrete Fourier Transform Omitted Coefficient Discrepancy -/

section Erratum2

/-- Literal printed discrete periodic DFT operator omitting `b̃`, matching `dftIsovelOp N H 1`. -/
noncomputable def dftLiteralOp (N : ℕ) [NeZero N] (H : ℝ) :
    EuclideanSpace ℂ (ZMod N) →L[ℂ] EuclideanSpace ℂ (ZMod N) :=
  dftIsovelOp N H 1

/-- Unfolding equation for `dftLiteralOp`. -/
theorem dftLiteralOp_def (N : ℕ) [NeZero N] (H : ℝ) :
    dftLiteralOp N H = dftIsovelOp N H 1 := by
  rfl

@[simp, grind =]
theorem dftLiteralOp_apply (N : ℕ) [NeZero N] (H : ℝ) (v : EuclideanSpace ℂ (ZMod N)) :
    dftLiteralOp N H v = dftIsovelOp N H 1 v := by
  rfl

/-- Literal printed discrete periodic inverse DFT operator omitting `b̃`, matching
`dftIsovelInv N H 1`. -/
noncomputable def dftLiteralInv (N : ℕ) [NeZero N] (H : ℝ) :
    EuclideanSpace ℂ (ZMod N) →L[ℂ] EuclideanSpace ℂ (ZMod N) :=
  dftIsovelInv N H 1

/-- Unfolding equation for `dftLiteralInv`. -/
theorem dftLiteralInv_def (N : ℕ) [NeZero N] (H : ℝ) :
    dftLiteralInv N H = dftIsovelInv N H 1 := by
  rfl

@[simp, grind =]
theorem dftLiteralInv_apply (N : ℕ) [NeZero N] (H : ℝ) (v : EuclideanSpace ℂ (ZMod N)) :
    dftLiteralInv N H v = dftIsovelInv N H 1 v := by
  rfl

private lemma centeredFreq_one_of_three_le (N : ℕ) (hN : 3 ≤ N) :
    centeredFreq N (1 : ZMod N) = 1 := by
  have hval : (1 : ZMod N).val = 1 := by
    rw [← Nat.cast_one (R := ZMod N), ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [centeredFreq_def, hval]
  simp [show 2 * 1 < N by omega]

private lemma periodicGridPoint_zero (N : ℕ) (H : ℝ) : periodicGridPoint N H 0 = 0 := by
  rw [periodicGridPoint_def, ZMod.val_zero, Nat.cast_zero, zero_mul, zero_div]

private lemma periodicSample_helmholtz_zero_apply (N : ℕ) [NeZero N] {H : ℝ} (hH : H ≠ 0)
    (bTilde : ℂ) (k : ZMod N) :
    dftIsovelOp N H bTilde (periodicSample N H (periodicModeFun H (centeredFreq N k))) 0 =
      periodicSymbol H bTilde (centeredFreq N k) := by
  rw [dftIsovelOp_periodicSample_eq_helmholtz N hH bTilde k, periodicSample_apply,
    periodicGridPoint_zero, periodicModeFun_helmholtz_eq, periodicModeFun_apply]
  simp

private lemma periodicSymbol_one_eq_iff {H : ℝ} (hH : H ≠ 0) (b₁ b₂ : ℂ) :
    periodicSymbol H b₁ 1 = periodicSymbol H b₂ 1 ↔ b₁ = b₂ := by
  rw [periodicSymbol_def, periodicSymbol_def]
  have hc_ne : (((1 : ℤ) : ℂ) * (2 * Complex.I * Real.pi / H)) ≠ 0 := by
    simp only [Int.cast_one, one_mul]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Complex.ofReal_ne_zero.mpr hH)
  have hsq_ne : (((1 : ℤ) : ℂ) * (2 * Complex.I * Real.pi / H)) ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
  constructor
  · intro heq
    have hdiff : (b₁ - b₂) * (((1 : ℤ) : ℂ) * (2 * Complex.I * Real.pi / H)) ^ 2 = 0 := by
      linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsq_ne)
  · intro h
    subst h
    rfl

/-- For any grid size `N ≥ 3`, depth `H > 0`, and `b̃ ≠ 1`, the literal DFT operator disagrees
with `dftIsovelOp N H b̃` on the first resolved periodic mode `k = 1 : ZMod N`. -/
theorem dftIsovelOp_periodicSample_ne_dftLiteralOp (N : ℕ) [NeZero N] (hN : 3 ≤ N) {H : ℝ}
    (hH : 0 < H) {bTilde : ℂ} (hb : bTilde ≠ 1) :
    dftLiteralOp N H (periodicSample N H (periodicModeFun H (centeredFreq N 1))) ≠
      dftIsovelOp N H bTilde (periodicSample N H (periodicModeFun H (centeredFreq N 1))) := by
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℂ (ZMod N) ↦ v 0) heq
  rw [dftLiteralOp_apply, periodicSample_helmholtz_zero_apply N hH.ne' 1 1,
    periodicSample_helmholtz_zero_apply N hH.ne' bTilde 1, centeredFreq_one_of_three_le N hN,
    periodicSymbol_one_eq_iff hH.ne'] at h0
  exact hb h0.symm

/-- Characterization of when the literal omitted-`b̃` DFT operator coincides with `dftIsovelOp`
for `N ≥ 3` and `H > 0`: they agree if and only if `b̃ = 1`. -/
theorem dftIsovelOp_eq_dftLiteralOp_iff (N : ℕ) [NeZero N] (hN : 3 ≤ N) {H : ℝ} (hH : 0 < H)
    (bTilde : ℂ) :
    dftIsovelOp N H bTilde = dftLiteralOp N H ↔ bTilde = 1 := by
  constructor
  · intro heq
    by_contra hb
    exact dftIsovelOp_periodicSample_ne_dftLiteralOp N hN hH hb
      (DFunLike.congr_fun heq.symm
        (periodicSample N H (periodicModeFun H (centeredFreq N 1))))
  · intro hb
    subst hb
    rfl

private lemma periodicSymbol_one_one_ne_zero : ∀ l : ZMod 4,
    periodicSymbol 1 1 (centeredFreq 4 l) ≠ 0 := by
  intro l
  rw [periodicSymbol_eq]
  by_cases hl : centeredFreq 4 l = 0
  · simp [hl]
  · have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have habs : (1 : ℝ) ≤ |(centeredFreq 4 l : ℝ)| := by exact_mod_cast Int.one_le_abs hl
    have hsq : (1 : ℝ) < (2 * Real.pi * (centeredFreq 4 l : ℝ)) ^ 2 := by
      have h1 : (4 : ℝ) ≤ |2 * Real.pi * (centeredFreq 4 l : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        nlinarith
      have h2 : (1 : ℝ) < |2 * Real.pi * (centeredFreq 4 l : ℝ)| := by linarith
      calc
        (1 : ℝ) = 1 ^ 2 := by norm_num
        _ < |2 * Real.pi * (centeredFreq 4 l : ℝ)| ^ 2 := by gcongr
        _ = (2 * Real.pi * (centeredFreq 4 l : ℝ)) ^ 2 := sq_abs _
    intro hzero
    have hre := congrArg Complex.re hzero
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
    have hpow_re : ((1 : ℂ) * (2 * Real.pi * (centeredFreq 4 l : ℂ) / (1 : ℝ)) ^ 2).re =
        (2 * Real.pi * (centeredFreq 4 l : ℝ)) ^ 2 := by
      have hcast : (1 : ℂ) * (2 * Real.pi * (centeredFreq 4 l : ℂ) / (1 : ℝ)) ^ 2 =
          (((2 * Real.pi * (centeredFreq 4 l : ℝ) : ℝ) ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hcast, Complex.ofReal_re]
    rw [hpow_re] at hre
    linarith [hsq]

private lemma dftIsovelOp_periodicSample_eq_smul (N : ℕ) [NeZero N] {H : ℝ} (hH : H ≠ 0)
    (bTilde : ℂ) (k : ZMod N) :
    dftIsovelOp N H bTilde (periodicSample N H (periodicModeFun H (centeredFreq N k))) =
      periodicSymbol H bTilde (centeredFreq N k) •
        periodicSample N H (periodicModeFun H (centeredFreq N k)) := by
  rw [dftIsovelOp_periodicSample_eq_helmholtz N hH bTilde k]
  ext j
  rw [periodicSample_apply, PiLp.smul_apply, periodicSample_apply, smul_eq_mul,
    periodicModeFun_helmholtz_eq]

/-- Concrete DFT counterexample for `N = 4`, `H = 1`, non-resonant `b̃ = i`, and the resolved
periodic mode `k = 1 : ZMod 4`: the literal formula gives the wrong symbol, forward operator,
Helmholtz action, and inverse operator. -/
theorem erratum2_dft_omitted_bTilde_counterexample :
    (∀ n : ℤ, periodicSymbol 1 Complex.I n ≠ 0) ∧
      periodicSymbol 1 Complex.I 1 ≠ periodicSymbol 1 1 1 ∧
      let w := periodicSample 4 1 (periodicModeFun 1 (centeredFreq 4 1))
      dftLiteralOp 4 1 w ≠ dftIsovelOp 4 1 Complex.I w ∧
      dftLiteralOp 4 1 w ≠
        periodicSample 4 1 (fun z ↦ periodicModeFun 1 1 z +
          Complex.I * iteratedDeriv 2 (periodicModeFun 1 1) z) ∧
      dftLiteralInv 4 1 w ≠ dftIsovelInv 4 1 Complex.I w := by
  have hfreq : centeredFreq 4 (1 : ZMod 4) = 1 := centeredFreq_one_of_three_le 4 (by omega)
  have hb_ne : Complex.I ≠ (1 : ℂ) := fun h ↦ by simpa using congrArg Complex.im h
  have hsym : periodicSymbol 1 Complex.I 1 ≠ periodicSymbol 1 1 1 :=
    fun heq ↦ hb_ne ((periodicSymbol_one_eq_iff one_ne_zero Complex.I 1).mp heq)
  let w : EuclideanSpace ℂ (ZMod 4) := periodicSample 4 1 (periodicModeFun 1 (centeredFreq 4 1))
  have hfwd : dftLiteralOp 4 1 w ≠ dftIsovelOp 4 1 Complex.I w :=
    dftIsovelOp_periodicSample_ne_dftLiteralOp 4 (by omega) one_pos hb_ne
  have hhelm : dftLiteralOp 4 1 w ≠
      periodicSample 4 1 (fun z ↦ periodicModeFun 1 1 z +
        Complex.I * iteratedDeriv 2 (periodicModeFun 1 1) z) := by
    have htrue : dftIsovelOp 4 1 Complex.I w =
        periodicSample 4 1 (fun z ↦ periodicModeFun 1 1 z +
          Complex.I * iteratedDeriv 2 (periodicModeFun 1 1) z) := by
      have h := dftIsovelOp_periodicSample_eq_helmholtz 4 one_ne_zero Complex.I 1
      change dftIsovelOp 4 1 Complex.I w = _ at h
      rw [hfreq] at h
      exact h
    rw [← htrue]
    exact hfwd
  have hinv : dftLiteralInv 4 1 w ≠ dftIsovelInv 4 1 Complex.I w := by
    intro heq
    have hleft1 : dftLiteralInv 4 1 (dftLiteralOp 4 1 w) = w :=
      DFunLike.congr_fun (dftIsovelInv_comp_op 4 1 1 periodicSymbol_one_one_ne_zero) w
    have hleftI : dftIsovelInv 4 1 Complex.I (dftIsovelOp 4 1 Complex.I w) = w :=
      DFunLike.congr_fun
        (dftIsovelInv_comp_op 4 1 Complex.I fun l ↦ isovel_nonresonance_witness_I.1 _) w
    have hsmul1 : periodicSymbol 1 1 1 • dftLiteralInv 4 1 w = w := by
      have hop : dftLiteralOp 4 1 w = periodicSymbol 1 1 1 • w := by
        rw [dftLiteralOp_apply]
        have h := dftIsovelOp_periodicSample_eq_smul 4 one_ne_zero 1 1
        change dftIsovelOp 4 1 1 w = periodicSymbol 1 1 (centeredFreq 4 1) • w at h
        rw [hfreq] at h
        exact h
      calc
        periodicSymbol 1 1 1 • dftLiteralInv 4 1 w
            = dftLiteralInv 4 1 (periodicSymbol 1 1 1 • w) := (map_smul _ _ _).symm
        _ = dftLiteralInv 4 1 (dftLiteralOp 4 1 w) := by rw [hop]
        _ = w := hleft1
    have hsmulI : periodicSymbol 1 Complex.I 1 • dftIsovelInv 4 1 Complex.I w = w := by
      have hop : dftIsovelOp 4 1 Complex.I w = periodicSymbol 1 Complex.I 1 • w := by
        have h := dftIsovelOp_periodicSample_eq_smul 4 one_ne_zero Complex.I 1
        change dftIsovelOp 4 1 Complex.I w = periodicSymbol 1 Complex.I (centeredFreq 4 1) • w at h
        rw [hfreq] at h
        exact h
      calc
        periodicSymbol 1 Complex.I 1 • dftIsovelInv 4 1 Complex.I w
            = dftIsovelInv 4 1 Complex.I (periodicSymbol 1 Complex.I 1 • w) := (map_smul _ _ _).symm
        _ = dftIsovelInv 4 1 Complex.I (dftIsovelOp 4 1 Complex.I w) := by rw [hop]
        _ = w := hleftI
    have hw0 : w 0 = 1 := by
      simp [w, periodicSample_apply, periodicGridPoint_zero, periodicModeFun_apply]
    have h0_1 := congrArg (fun v : EuclideanSpace ℂ (ZMod 4) ↦ v 0) hsmul1
    have h0_I := congrArg (fun v : EuclideanSpace ℂ (ZMod 4) ↦ v 0) hsmulI
    rw [PiLp.smul_apply, smul_eq_mul, hw0, heq] at h0_1
    rw [PiLp.smul_apply, smul_eq_mul, hw0] at h0_I
    have hv0_ne : dftIsovelInv 4 1 Complex.I w 0 ≠ 0 := by
      intro hv0
      rw [hv0, mul_zero] at h0_I
      exact one_ne_zero h0_I.symm
    exact hsym (mul_right_cancel₀ hv0_ne (h0_I.trans h0_1.symm))
  exact ⟨isovel_nonresonance_witness_I.1, hsym, hfwd, hhelm, hinv⟩

/-- Sharp repaired DFT operator identity for non-resonant `b̃`: two-sided invertibility, exact
grid commutation with `isovelTrueOp`, and the explicit inverse `ZMod.dft` realization. -/
theorem dftIsovel_nonresonant_repair (N : ℕ) [NeZero N] {H : ℝ} (hH : H ≠ 0) {bTilde : ℂ}
    (hb : ∀ l : ZMod N, periodicSymbol H bTilde (centeredFreq N l) ≠ 0) (k : ZMod N)
    (v : EuclideanSpace ℂ (ZMod N)) :
    (dftIsovelOp N H bTilde).comp (dftIsovelInv N H bTilde) =
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (ZMod N)) ∧
      (dftIsovelInv N H bTilde).comp (dftIsovelOp N H bTilde) =
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (ZMod N)) ∧
      dftIsovelOp N H bTilde (periodicSample N H (periodicModeFun H (centeredFreq N k))) =
        periodicSample N H (isovelTrueOp bTilde (periodicModeFun H (centeredFreq N k))) ∧
      WithLp.ofLp (dftIsovelInv N H bTilde v) =
        dftIsovelInvVec N H bTilde (WithLp.ofLp v) := by
  refine ⟨dftIsovelOp_comp_inv N H bTilde hb, dftIsovelInv_comp_op N H bTilde hb, ?_,
    dftIsovelInv_eq_dft N H bTilde v⟩
  rw [dftIsovelOp_periodicSample_eq_helmholtz N hH bTilde k]
  ext j
  simp [periodicSample_apply, isovelTrueOp_apply]

end Erratum2

/-! ### 3. Sturm–Liouville Eigenvalue Sign Discrepancy -/

section Erratum3

/-- Literal printed homogeneous Dirichlet Sturm–Liouville eigenvalue condition on `[0, H]` with
the `+ κ²` sign: `ψ'' + (k(z)² + κ²) ψ = 0`. -/
def IsSturmLiouvilleDirichletLiteral (H : ℝ) (k : ℝ → ℂ) (ψ : ℝ → ℂ) (κ : ℂ) : Prop :=
  ContDiff ℝ 2 ψ ∧ ψ 0 = 0 ∧ ψ H = 0 ∧
    ∀ z ∈ Set.Icc 0 H, iteratedDeriv 2 ψ z + (k z ^ 2 + κ ^ 2) * ψ z = 0

/-- Definitional unfolding equation for `IsSturmLiouvilleDirichletLiteral`. -/
theorem isSturmLiouvilleDirichletLiteral_def (H : ℝ) (k : ℝ → ℂ) (ψ : ℝ → ℂ) (κ : ℂ) :
    IsSturmLiouvilleDirichletLiteral H k ψ κ =
      (ContDiff ℝ 2 ψ ∧ ψ 0 = 0 ∧ ψ H = 0 ∧
        ∀ z ∈ Set.Icc 0 H, iteratedDeriv 2 ψ z + (k z ^ 2 + κ ^ 2) * ψ z = 0) := by
  rfl

@[simp, grind =]
theorem isSturmLiouvilleDirichletLiteral_iff (H : ℝ) (k : ℝ → ℂ) (ψ : ℝ → ℂ) (κ : ℂ) :
    IsSturmLiouvilleDirichletLiteral H k ψ κ ↔
      ContDiff ℝ 2 ψ ∧ ψ 0 = 0 ∧ ψ H = 0 ∧
        ∀ z ∈ Set.Icc 0 H, iteratedDeriv 2 ψ z + (k z ^ 2 + κ ^ 2) * ψ z = 0 := by
  exact Iff.rfl

/-- General obstruction for the literal `+ κ²` Sturm–Liouville equation: if a function `ψ`
satisfies `IsSturmLiouvilleDirichletMode H k ψ κ₀` with nonzero real wavenumber `κ₀ ≠ 0` and
does not vanish identically on `[0, H]`, then no real `κ` satisfies
`IsSturmLiouvilleDirichletLiteral H k ψ κ`. -/
theorem not_isSturmLiouvilleDirichletLiteral_of_mode {H : ℝ} {k : ℝ → ℂ} {ψ : ℝ → ℂ} {κ₀ : ℝ}
    (hκ₀ : κ₀ ≠ 0) (hmode : IsSturmLiouvilleDirichletMode H k ψ (κ₀ : ℂ))
    (hsupp : ∃ z ∈ Set.Icc 0 H, ψ z ≠ 0) (κ : ℝ) :
    ¬ IsSturmLiouvilleDirichletLiteral H k ψ (κ : ℂ) := by
  intro hlit
  obtain ⟨z, hz_mem, hz_ne⟩ := hsupp
  have htrue := ((isSturmLiouvilleDirichletMode_iff _ _ _ _).mp hmode).2.2.2 z hz_mem
  have hbad := ((isSturmLiouvilleDirichletLiteral_iff _ _ _ _).mp hlit).2.2.2 z hz_mem
  have hsum : ((κ : ℂ) ^ 2 + (κ₀ : ℂ) ^ 2) * ψ z = 0 := by
    linear_combination hbad - htrue
  have hcoeff_pos : 0 < κ ^ 2 + κ₀ ^ 2 := by
    nlinarith [sq_nonneg κ, sq_pos_of_ne_zero hκ₀]
  have hcoeff_ne : (κ : ℂ) ^ 2 + (κ₀ : ℂ) ^ 2 ≠ 0 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr hcoeff_pos.ne'
  exact absurd hsum (mul_ne_zero hcoeff_ne hz_ne)

/-- For any waveguide depth `H > 0`, reference wavenumber `k₀`, and propagating mode
`(m + 1) π / H < k₀`, no real horizontal wavenumber `κ : ℝ` satisfies the literal `+ κ²`
Sturm–Liouville equation on the Dirichlet mode `isovelModeFun H m`. -/
theorem not_isSturmLiouvilleDirichletLiteral_isovelModeFun {k₀ H : ℝ} {m : ℕ} (hH : 0 < H)
    (hm : ((m + 1 : ℕ) : ℝ) * Real.pi / H < k₀) (κ : ℝ) :
    ¬ IsSturmLiouvilleDirichletLiteral H (fun _ ↦ (k₀ : ℂ))
        (fun z ↦ (isovelModeFun H m z : ℂ)) (κ : ℂ) := by
  have hmode := isSturmLiouvilleDirichletMode_isovelModeFun hH hm.le
  have hκ₀_pos : 0 < isovelModeWavenumber k₀ H m := isovelModeWavenumber_pos hH hm
  let z : ℝ := H / (2 * (m + 1))
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hz_mem : z ∈ Set.Icc 0 H := by
    refine ⟨by positivity, ?_⟩
    have hden : (1 : ℝ) ≤ 2 * ((m : ℝ) + 1) := by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    exact div_le_self hH.le hden
  have harg : ((m + 1 : ℕ) : ℝ) * Real.pi * z / H = Real.pi / 2 := by
    dsimp [z]
    push_cast
    field_simp [hH.ne', hm_ne]
  have hz_val : (isovelModeFun H m z : ℂ) = (Real.sqrt (2 / H) : ℂ) := by
    rw [isovelModeFun_apply, harg, Real.sin_pi_div_two, mul_one]
  have hz_ne : (isovelModeFun H m z : ℂ) ≠ 0 := by
    rw [hz_val]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  exact not_isSturmLiouvilleDirichletLiteral_of_mode hκ₀_pos.ne' hmode ⟨z, hz_mem, hz_ne⟩ κ

/-- Concrete deep-water counterexample (`H = 4000 m`, `f = 100 Hz`, `c = 1500 m/s`,
`k₀ = 200 π / 1500`) on the fundamental Dirichlet mode `isovelModeFun 4000 0`: the mode
satisfies `IsSturmLiouvilleDirichletMode` with positive real wavenumber `κ₀`, and
`helmholtzSineWave 4000 κ₀ 0` solves the 2D Helmholtz equation everywhere, whereas no real `κ`
satisfies `IsSturmLiouvilleDirichletLiteral`. -/
theorem erratum3_sturmLiouville_literal_no_real_kappa :
    let k₀ : ℝ := wavenumber (200 * Real.pi) 1500
    let κ₀ : ℝ := isovelModeWavenumber k₀ 4000 0
    Real.pi / 4000 < k₀ ∧
      0 < κ₀ ∧
      IsSturmLiouvilleDirichletMode 4000 (fun _ ↦ (k₀ : ℂ))
        (fun z ↦ (isovelModeFun 4000 0 z : ℂ)) (κ₀ : ℂ) ∧
      IsHelmholtz2DOn (fun _ ↦ (k₀ : ℂ)) (helmholtzSineWave 4000 (κ₀ : ℂ) 0) Set.univ ∧
      ∀ κ : ℝ, ¬ IsSturmLiouvilleDirichletLiteral 4000 (fun _ ↦ (k₀ : ℂ))
        (fun z ↦ (isovelModeFun 4000 0 z : ℂ)) (κ : ℂ) := by
  let k₀ : ℝ := wavenumber (200 * Real.pi) 1500
  let κ₀ : ℝ := isovelModeWavenumber k₀ 4000 0
  have hpi_lt : Real.pi / 4000 < k₀ := by
    have hk₀_eq : k₀ = 200 * Real.pi / 1500 := wavenumber_apply (200 * Real.pi) 1500
    rw [hk₀_eq]
    have hpi : 0 < Real.pi := Real.pi_pos
    linarith
  have hm_lt : ((0 + 1 : ℕ) : ℝ) * Real.pi / 4000 < k₀ := by
    simpa using hpi_lt
  have hκ₀_pos : 0 < κ₀ := isovelModeWavenumber_pos (by norm_num) hm_lt
  have hmode : IsSturmLiouvilleDirichletMode 4000 (fun _ ↦ (k₀ : ℂ))
      (fun z ↦ (isovelModeFun 4000 0 z : ℂ)) (κ₀ : ℂ) :=
    isSturmLiouvilleDirichletMode_isovelModeFun (by norm_num) hm_lt.le
  have hdisp : (κ₀ : ℂ) ^ 2 +
      ((((0 + 1 : ℕ) : ℝ) * Real.pi / 4000 : ℝ) : ℂ) ^ 2 = (k₀ : ℂ) ^ 2 := by
    have hnonneg : 0 ≤ k₀ ^ 2 - (((0 + 1 : ℕ) : ℝ) * Real.pi / 4000) ^ 2 := by
      have ha : 0 ≤ (((0 + 1 : ℕ) : ℝ) * Real.pi / 4000) := by positivity
      nlinarith [hm_lt]
    have hreal : κ₀ ^ 2 + (((0 + 1 : ℕ) : ℝ) * Real.pi / 4000) ^ 2 = k₀ ^ 2 := by
      have hκ_eq : κ₀ = Real.sqrt (k₀ ^ 2 - (((0 + 1 : ℕ) : ℝ) * Real.pi / 4000) ^ 2) :=
        isovelModeWavenumber_apply k₀ 4000 0
      rw [hκ_eq, Real.sq_sqrt hnonneg]
      ring
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hreal, Complex.ofReal_pow]
  have hhelm : IsHelmholtz2DOn (fun _ ↦ (k₀ : ℂ)) (helmholtzSineWave 4000 (κ₀ : ℂ) 0) Set.univ :=
    isHelmholtz2DOn_helmholtzSineWave hdisp Set.univ
  have hno : ∀ κ : ℝ, ¬ IsSturmLiouvilleDirichletLiteral 4000 (fun _ ↦ (k₀ : ℂ))
      (fun z ↦ (isovelModeFun 4000 0 z : ℂ)) (κ : ℂ) :=
    not_isSturmLiouvilleDirichletLiteral_isovelModeFun (by norm_num) hm_lt
  exact ⟨hpi_lt, hκ₀_pos, hmode, hhelm, hno⟩

/-- Sharp repaired Sturm–Liouville and 2D Helmholtz correspondence for every propagating or
cutoff isovelocity mode: with the `- κ²` eigenvalue convention in `IsSturmLiouvilleDirichletMode`,
`isovelModeFun H m` and `isovelModeWavenumber k₀ H m` solve the depth eigenvalue problem and
generate a global 2D Helmholtz solution `helmholtzSineWave H κ_m m`. -/
theorem sturmLiouvilleDirichlet_helmholtz_repair {k₀ H : ℝ} (hH : 0 < H) (m : ℕ)
    (hm : ((m + 1 : ℕ) : ℝ) * Real.pi / H ≤ k₀) :
    IsSturmLiouvilleDirichletMode H (fun _ ↦ (k₀ : ℂ))
        (fun z ↦ (isovelModeFun H m z : ℂ)) (isovelModeWavenumber k₀ H m : ℂ) ∧
      IsHelmholtz2DOn (fun _ ↦ (k₀ : ℂ))
        (helmholtzSineWave H (isovelModeWavenumber k₀ H m : ℂ) m) Set.univ := by
  refine ⟨isSturmLiouvilleDirichletMode_isovelModeFun hH hm, ?_⟩
  have hnonneg : 0 ≤ k₀ ^ 2 - (((m + 1 : ℕ) : ℝ) * Real.pi / H) ^ 2 := by
    have ha : 0 ≤ (((m + 1 : ℕ) : ℝ) * Real.pi / H) := by positivity
    nlinarith
  have hreal : (isovelModeWavenumber k₀ H m) ^ 2 + (((m + 1 : ℕ) : ℝ) * Real.pi / H) ^ 2 =
      k₀ ^ 2 := by
    rw [isovelModeWavenumber_apply, Real.sq_sqrt hnonneg]
    ring
  have hdisp : (isovelModeWavenumber k₀ H m : ℂ) ^ 2 +
      ((((m + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2 = (k₀ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hreal, Complex.ofReal_pow]
  exact isHelmholtz2DOn_helmholtzSineWave hdisp Set.univ

end Erratum3

/-! ### 4. Greene's Source Starter Linear-Exponent Discrepancy -/

section Erratum4

/-- Literal printed Greene starter formula with unsquared `(z - z_s)` in the exponential and
constant wavenumber `k₀`. -/
noncomputable def greeneStarterLiteral (k₀ z_s z : ℝ) : ℝ :=
  Real.sqrt k₀ * (1.4467 - 0.4201 * k₀ ^ 2 * (z - z_s) ^ 2) *
    Real.exp (-(k₀ ^ 2 * (z - z_s)) / 3.0512)

/-- Function-level unfolding equation for `greeneStarterLiteral`. -/
theorem greeneStarterLiteral_def (k₀ z_s : ℝ) :
    greeneStarterLiteral k₀ z_s =
      fun z ↦ Real.sqrt k₀ * (1.4467 - 0.4201 * k₀ ^ 2 * (z - z_s) ^ 2) *
        Real.exp (-(k₀ ^ 2 * (z - z_s)) / 3.0512) := by
  rfl

@[simp, grind =]
theorem greeneStarterLiteral_apply (k₀ z_s z : ℝ) :
    greeneStarterLiteral k₀ z_s z =
      Real.sqrt k₀ * (1.4467 - 0.4201 * k₀ ^ 2 * (z - z_s) ^ 2) *
        Real.exp (-(k₀ ^ 2 * (z - z_s)) / 3.0512) := by
  rfl

private theorem continuous_greeneStarterLiteral (k₀ z_s : ℝ) :
    Continuous (greeneStarterLiteral k₀ z_s) := by
  rw [greeneStarterLiteral_def]
  have hpoly : Continuous (fun z : ℝ ↦
      Real.sqrt k₀ * (1.4467 - 0.4201 * k₀ ^ 2 * (z - z_s) ^ 2)) :=
    continuous_const.mul
      (continuous_const.sub (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)))
  have hexp : Continuous (fun z : ℝ ↦ Real.exp (-(k₀ ^ 2 * (z - z_s)) / 3.0512)) :=
    Real.continuous_exp.comp
      ((continuous_const.mul (continuous_id.sub continuous_const)).neg.div_const _)
  exact hpoly.mul hexp

/-- For every `k₀ > 0` and source depth `z_s`, the literal printed Greene starter grows without
bound as `z → -∞`. -/
theorem tendsto_abs_greeneStarterLiteral_atBot {k₀ : ℝ} (hk₀ : 0 < k₀) (z_s : ℝ) :
    Filter.Tendsto (fun z ↦ |greeneStarterLiteral k₀ z_s z|) Filter.atBot Filter.atTop := by
  have hsqrt_pos : 0 < Real.sqrt k₀ := Real.sqrt_pos.mpr hk₀
  have ha_pos : 0 < k₀ ^ 2 / 3.0512 := by positivity
  let R : ℝ := Real.sqrt (2.4467 / (0.4201 * k₀ ^ 2))
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : 0.4201 * k₀ ^ 2 * R ^ 2 = 2.4467 := by
    have hden : 0 < 0.4201 * k₀ ^ 2 := by positivity
    dsimp [R]
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hden.ne']
  have hexp_top : Filter.Tendsto (fun z : ℝ ↦ Real.sqrt k₀ *
      Real.exp (-(k₀ ^ 2 * (z - z_s)) / 3.0512)) Filter.atBot Filter.atTop := by
    have hlin : Filter.Tendsto (fun z : ℝ ↦ -(k₀ ^ 2 * (z - z_s)) / 3.0512)
        Filter.atBot Filter.atTop := by
      have hsub : Filter.Tendsto (fun z : ℝ ↦ z_s - z) Filter.atBot Filter.atTop :=
        Filter.tendsto_atTop.mpr fun b ↦
          Filter.eventually_atBot.mpr ⟨z_s - b, fun z hz ↦ by linarith⟩
      have hfun : (fun z : ℝ ↦ -(k₀ ^ 2 * (z - z_s)) / 3.0512) =
          fun z : ℝ ↦ (k₀ ^ 2 / 3.0512) * (z_s - z) := by
        ext z
        ring
      rw [hfun]
      exact Filter.Tendsto.const_mul_atTop ha_pos hsub
    exact Filter.Tendsto.const_mul_atTop hsqrt_pos (Real.tendsto_exp_atTop.comp hlin)
  refine Filter.tendsto_atTop_mono' Filter.atBot ?_ hexp_top
  filter_upwards [Filter.eventually_le_atBot (z_s - R)] with z hz
  have hdiff_ge : R ≤ z_s - z := by linarith
  have hsq_ge : R ^ 2 ≤ (z - z_s) ^ 2 := by
    have heq : (z - z_s) ^ 2 = (z_s - z) ^ 2 := by ring
    rw [heq]
    exact pow_le_pow_left₀ hR_nonneg hdiff_ge 2
  have hquad_le : 1.4467 - 0.4201 * k₀ ^ 2 * (z - z_s) ^ 2 ≤ -1 := by
    have hmul : 0.4201 * k₀ ^ 2 * R ^ 2 ≤ 0.4201 * k₀ ^ 2 * (z - z_s) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_ge (by positivity)
    linarith [hR_sq]
  have habs_ge : 1 ≤ |1.4467 - 0.4201 * k₀ ^ 2 * (z - z_s) ^ 2| := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  rw [greeneStarterLiteral_apply, abs_mul, abs_mul, abs_of_pos hsqrt_pos,
    abs_of_pos (Real.exp_pos _)]
  calc
    Real.sqrt k₀ * Real.exp (-(k₀ ^ 2 * (z - z_s)) / 3.0512)
        = Real.sqrt k₀ * 1 * Real.exp (-(k₀ ^ 2 * (z - z_s)) / 3.0512) := by ring
    _ ≤ Real.sqrt k₀ * |1.4467 - 0.4201 * k₀ ^ 2 * (z - z_s) ^ 2| *
          Real.exp (-(k₀ ^ 2 * (z - z_s)) / 3.0512) := by
        gcongr

/-- For every `k₀ > 0` with `0.4201 * k₀² ≠ 1.4467` and every source depth `z_s`, the literal
Greene starter fails reflection symmetry between `z_s - 1` and `z_s + 1`. -/
theorem greeneStarterLiteral_not_symm {k₀ : ℝ} (hk₀ : 0 < k₀) (hnode : 0.4201 * k₀ ^ 2 ≠ 1.4467)
    (z_s : ℝ) :
    greeneStarterLiteral k₀ z_s (z_s - 1) ≠ greeneStarterLiteral k₀ z_s (z_s + 1) := by
  have hsqrt_ne : Real.sqrt k₀ ≠ 0 := (Real.sqrt_pos.mpr hk₀).ne'
  have hpoly_ne : 1.4467 - 0.4201 * k₀ ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hnode)
  have hexp_lt : Real.exp (-(k₀ ^ 2 * 1) / 3.0512) < Real.exp (-(k₀ ^ 2 * (-1)) / 3.0512) := by
    apply Real.exp_lt_exp.mpr
    have hdiff_pos : 0 < 2 * k₀ ^ 2 / 3.0512 := by positivity
    linarith [show -(k₀ ^ 2 * (-1)) / 3.0512 - -(k₀ ^ 2 * 1) / 3.0512 = 2 * k₀ ^ 2 / 3.0512 by ring]
  have hexp_ne : Real.exp (-(k₀ ^ 2 * (-1)) / 3.0512) - Real.exp (-(k₀ ^ 2 * 1) / 3.0512) ≠ 0 :=
    sub_ne_zero.mpr hexp_lt.ne'
  intro heq
  rw [greeneStarterLiteral_apply, greeneStarterLiteral_apply] at heq
  have heq' : Real.sqrt k₀ * (1.4467 - 0.4201 * k₀ ^ 2) *
      (Real.exp (-(k₀ ^ 2 * (-1)) / 3.0512) - Real.exp (-(k₀ ^ 2 * 1) / 3.0512)) = 0 := by
    have h1 : (z_s - 1) - z_s = -1 := by ring
    have h2 : (z_s + 1) - z_s = 1 := by ring
    rw [h1, h2] at heq
    have hsq1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
    have hsq2 : (1 : ℝ) ^ 2 = 1 := by norm_num
    rw [hsq1, hsq2, mul_one] at heq
    linarith
  exact absurd heq' (mul_ne_zero (mul_ne_zero hsqrt_ne hpoly_ne) hexp_ne)

/-- For every `k₀ > 0` and every `z_s : ℝ`, there exists an offset `δ : ℝ` at which the literal
Greene starter fails symmetry about `z_s`. -/
theorem greeneStarterLiteral_not_symm_exists {k₀ : ℝ} (hk₀ : 0 < k₀) (z_s : ℝ) :
    ∃ δ : ℝ, greeneStarterLiteral k₀ z_s (z_s - δ) ≠ greeneStarterLiteral k₀ z_s (z_s + δ) := by
  by_cases hnode : 0.4201 * k₀ ^ 2 = 1.4467
  · refine ⟨2, ?_⟩
    have hsqrt_ne : Real.sqrt k₀ ≠ 0 := (Real.sqrt_pos.mpr hk₀).ne'
    have hpoly_ne : 1.4467 - 0.4201 * k₀ ^ 2 * 4 ≠ 0 := by linarith
    have hexp_lt : Real.exp (-(k₀ ^ 2 * 2) / 3.0512) < Real.exp (-(k₀ ^ 2 * (-2)) / 3.0512) := by
      apply Real.exp_lt_exp.mpr
      have hdiff_pos : 0 < 4 * k₀ ^ 2 / 3.0512 := by positivity
      linarith [show -(k₀ ^ 2 * (-2)) / 3.0512 - -(k₀ ^ 2 * 2) / 3.0512 =
        4 * k₀ ^ 2 / 3.0512 by ring]
    have hexp_ne :
        Real.exp (-(k₀ ^ 2 * (-2)) / 3.0512) - Real.exp (-(k₀ ^ 2 * 2) / 3.0512) ≠ 0 :=
      sub_ne_zero.mpr hexp_lt.ne'
    intro heq
    rw [greeneStarterLiteral_apply, greeneStarterLiteral_apply] at heq
    have h1 : (z_s - 2) - z_s = -2 := by ring
    have h2 : (z_s + 2) - z_s = 2 := by ring
    rw [h1, h2] at heq
    have heq' : Real.sqrt k₀ * (1.4467 - 0.4201 * k₀ ^ 2 * 4) *
        (Real.exp (-(k₀ ^ 2 * (-2)) / 3.0512) - Real.exp (-(k₀ ^ 2 * 2) / 3.0512)) = 0 := by
      have hsq1 : (-2 : ℝ) ^ 2 = 4 := by norm_num
      have hsq2 : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [hsq1, hsq2] at heq
      linarith
    exact absurd heq' (mul_ne_zero (mul_ne_zero hsqrt_ne hpoly_ne) hexp_ne)
  · exact ⟨1, greeneStarterLiteral_not_symm hk₀ hnode z_s⟩

/-- For every `k₀ > 0` and source depth `z_s`, the literal printed Greene starter is not
square-integrable on `ℝ`. -/
theorem not_memLp_greeneStarterLiteral {k₀ : ℝ} (hk₀ : 0 < k₀) (z_s : ℝ) :
    ¬ MeasureTheory.MemLp (greeneStarterLiteral k₀ z_s) 2 MeasureTheory.volume := by
  intro hmem
  have hint : MeasureTheory.Integrable (fun z ↦ greeneStarterLiteral k₀ z_s z ^ 2)
      MeasureTheory.volume :=
    (MeasureTheory.memLp_two_iff_integrable_sq
      (continuous_greeneStarterLiteral k₀ z_s).aestronglyMeasurable).mp hmem
  obtain ⟨A, hA⟩ := Filter.eventually_atBot.mp
    (Filter.tendsto_atTop.mp (tendsto_abs_greeneStarterLiteral_atBot hk₀ z_s) 1)
  have hint_res : MeasureTheory.Integrable (fun z ↦ greeneStarterLiteral k₀ z_s z ^ 2)
      (MeasureTheory.volume.restrict (Set.Iic A)) := hint.restrict
  have h1_int : MeasureTheory.Integrable (fun _ : ℝ ↦ (1 : ℝ))
      (MeasureTheory.volume.restrict (Set.Iic A)) := by
    refine hint_res.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
    have hge : 1 ≤ |greeneStarterLiteral k₀ z_s z| := hA z hz
    have hsq : 1 ≤ greeneStarterLiteral k₀ z_s z ^ 2 := by
      calc
        (1 : ℝ) = 1 ^ 2 := by norm_num
        _ ≤ |greeneStarterLiteral k₀ z_s z| ^ 2 := by gcongr
        _ = greeneStarterLiteral k₀ z_s z ^ 2 := sq_abs _
    rw [Real.norm_of_nonneg zero_le_one]
    exact hsq
  rcases (MeasureTheory.integrable_const_iff (μ := MeasureTheory.volume.restrict (Set.Iic A))
      (c := (1 : ℝ))).mp h1_int with hzero | hfin
  · exact one_ne_zero hzero
  · have hlt := hfin.measure_univ_lt_top
    rw [Measure.restrict_apply_univ, Real.volume_Iic] at hlt
    exact lt_irrefl _ hlt

/-- Concrete acoustic counterexample (`f = 100 Hz`, `c = 1500 m/s`, `k₀ = 200 π / 1500`,
`z_s = 1100 m`): the literal printed Greene starter blows up as `z → -∞`, violates reflection
symmetry at `z_s ± 1` (`1.4467 - 0.4201 * k₀² > 0`), and fails to belong to `L²(ℝ)`. -/
theorem erratum4_greene_counterexample :
    let k₀ : ℝ := wavenumber (200 * Real.pi) 1500
    0 < k₀ ∧
      k₀ < 1 ∧
      0 < 1.4467 - 0.4201 * k₀ ^ 2 ∧
      Filter.Tendsto (fun z ↦ |greeneStarterLiteral k₀ 1100 z|) Filter.atBot Filter.atTop ∧
      greeneStarterLiteral k₀ 1100 (1100 - 1) ≠ greeneStarterLiteral k₀ 1100 (1100 + 1) ∧
      ¬ MeasureTheory.MemLp (greeneStarterLiteral k₀ 1100) 2 MeasureTheory.volume := by
  let k₀ : ℝ := wavenumber (200 * Real.pi) 1500
  have hk₀_pos : 0 < k₀ := wavenumber_pos (by positivity) (by norm_num)
  have hk₀_lt : k₀ < 1 := by
    have hk₀_eq : k₀ = 200 * Real.pi / 1500 := wavenumber_apply (200 * Real.pi) 1500
    rw [hk₀_eq]
    linarith [Real.pi_le_four]
  have hpoly_pos : 0 < 1.4467 - 0.4201 * k₀ ^ 2 := by
    have hk2 : k₀ ^ 2 < 1 := by nlinarith
    linarith
  exact ⟨hk₀_pos, hk₀_lt, hpoly_pos, tendsto_abs_greeneStarterLiteral_atBot hk₀_pos 1100,
    greeneStarterLiteral_not_symm hk₀_pos (by linarith) 1100,
    not_memLp_greeneStarterLiteral hk₀_pos 1100⟩

/-- Sharp repaired properties of `greeneStarter` for every `k₀ > 0` and `z_s : ℝ`: exact
reflection symmetry about `z_s` and square-integrability on `ℝ`. -/
theorem greeneStarter_symm_and_memLp {k₀ : ℝ} (hk₀ : 0 < k₀) (z_s : ℝ) :
    (∀ δ : ℝ, greeneStarter k₀ z_s (z_s - δ) = greeneStarter k₀ z_s (z_s + δ)) ∧
      MeasureTheory.MemLp (greeneStarter k₀ z_s) 2 MeasureTheory.volume :=
  ⟨greeneStarter_symm k₀ z_s, memLp_greeneStarter hk₀.ne' z_s⟩

end Erratum4

end Papers.arxiv_2511_03343
