module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Armstrong-Goodall, Yvain Bruned,
   "Birkhoff normal form via decorated trees", arXiv:2505.04547 (arXiv:2505.04547v1),
   https://arxiv.org/abs/2505.04547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04547.HamiltonianFlow
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cubic Nonlinear Schrödinger Equation, Resonance Filters, and Homological Equation

Formalizes Section 2.1 and the first Birkhoff normal form homological equation from Section 3 of
Jacob Armstrong-Goodall and Yvain Bruned, *Birkhoff normal form via decorated trees*
(`arXiv:2505.04547v1`), proved under standard Lean axioms.

## Main declarations

* `nlsMassSq`, `momentumKernelIntegral`, `phaseFunc`, `nearResonantSet`, `resonantIndicator`,
  `filterFunc`: Fourier `L²` mass, four-wave momentum integral, dispersion phase `Φ_n`,
  near-resonant locus `ℛ_{n; N}`, and filter function `ℱ_{n, N}`.
* `resPart`, `nonResPart`, `nonResPhaseFilter`, `resBracket`, `nonResBracket`,
  `nonResPhiBracket`: resonant/non-resonant projections and phase-filtered bracket operators.
* `nlsH0`, `nlsH1`, `nlsHamiltonian`, `nlsFirstGenerator`,
  `fourierPoissonBracket_nlsH0_nonResPhaseFilter`: cubic NLS formal Hamiltonian and universal
  homological equation `{H₀, P_Φ^{non-res}} = -P^{non-res}`.
* `evalMonomial`, `evalFinsupp`, `SatisfiesFormalHamiltonEq`,
  `nlsHamiltonian_planeWave_solves_hamilton_eq`: finitely-supported Fourier mode evaluation and
  exact nonlinear plane-wave trajectories of the cubic NLS Hamilton equations.

## Source correspondence

* Section 2.1 (`Birkhoff_paper.tex:862-926`), Definition —
  `nlsMassSq`, `momentumKernelIntegral`, `phaseFunc`, `nearResonantSet`, `resonantIndicator`,
  `filterFunc`, `SatisfiesFormalHamiltonEq`.
* Section 3 (`Birkhoff_paper.tex:928-984`), Eqs., — `nlsHamiltonian_res_decomp`,
  `nlsFirstGenerator_eq_nonResPhaseFilter`,
  `fourierPoissonBracket_nlsH0_nlsFirstGenerator`.

## Formalization Notes

* Section 2, Definition (`\label{def:poisson-brackets}`, `Birkhoff_paper.tex:829`) defines `{f, g}`
  with a leading `i` (`canonicalPoissonBracket`), whereas `Birkhoff_paper.tex:978` computes with
  `fourierPoissonBracket` (without `i`). Also `Birkhoff_paper.tex:939, 948, 981` omit the
  absolute-value bars around `\Phi_2(k)` that appear in `910, 918, 923, 980`.
* In Section 3 (`Birkhoff_paper.tex:955`), Eq. writes an extra overall minus
  sign `F₁ = -∑ ℱ_{2, N}(k) u_{k₁} ū_{k₂} u_{k₃} ū_{k₄}`, whereas `{H₀, H_{1,Φ}^{non-res}} =
  -H₁^{non-res}` holds with `F₁ = +H_{1,Φ}^{non-res}` as used in `Birkhoff_paper.tex:983, 1024,
  1185, 1547, 1828`; see `eq_F1_literal_minus_sign_counterexample`,
  `canonicalPoissonBracket_nlsH0_counterexample`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_04547

open scoped BigOperators Interval

/-! ### Part 1: Cubic NLS Dispersion Phase, Resonance Filter, and Homological Equation -/

/-- Squared `L²` mass `∑_{k ∈ ℤ^d} ‖u_k‖²` of a Fourier coefficient family. -/
noncomputable def nlsMassSq {d : ℕ} (u : Freq d → ℂ) : ℝ := ∑' k : Freq d, ‖u k‖ ^ 2

/-- Definitional equation for `nlsMassSq`. -/
theorem nlsMassSq_def {d : ℕ} (u : Freq d → ℂ) : nlsMassSq u = ∑' k : Freq d, ‖u k‖ ^ 2 := by rfl

/-- On `ℓ²(ℤ^d, ℂ)`, `nlsMassSq u` coincides with `‖u‖²`. -/
theorem nlsMassSq_eq_lp_norm_sq {d : ℕ} (u : lp (fun _ : Freq d ↦ ℂ) 2) :
    nlsMassSq u = ‖u‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hp u
  norm_num [Real.rpow_two] at h; rw [nlsMassSq_def]; exact h.symm

/-- Four-wave momentum kernel integral `∫₀^{2π} e^{i (k₁ - k₂ + k₃ - k₄) x} dx`. -/
noncomputable def momentumKernelIntegral (k₁ k₂ k₃ k₄ : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * ((k₁ - k₂ + k₃ - k₄ : ℤ) : ℂ) * (x : ℂ))

/-- Definitional equation for `momentumKernelIntegral`. -/
theorem momentumKernelIntegral_def (k₁ k₂ k₃ k₄ : ℤ) : momentumKernelIntegral k₁ k₂ k₃ k₄ =
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((k₁ - k₂ + k₃ - k₄ : ℤ) : ℂ) * (x : ℂ)) := by rfl

/-- Exact evaluation of the four-wave Fourier integral to `2π` on the momentum-conserving hyperplane
`k₁ - k₂ + k₃ - k₄ = 0` and `0` otherwise. -/
theorem momentumKernelIntegral_eq (k₁ k₂ k₃ k₄ : ℤ) : momentumKernelIntegral k₁ k₂ k₃ k₄ =
    if k₁ - k₂ + k₃ - k₄ = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [momentumKernelIntegral_def]; set m : ℤ := k₁ - k₂ + k₃ - k₄
  split_ifs with hm
  · simp [hm]
  · have hc : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) / (Complex.I * (m : ℂ))
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (m : ℂ) * (t : ℂ)) (Complex.I * (m : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt.const_mul
          (Complex.I * (m : ℂ))
      simpa [F, mul_div_cancel_right₀ _ hc] using h1.cexp.div_const (Complex.I * (m : ℂ))
    have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    dsimp only [F]; rw [hexp]; simp

/-- Alternating dispersion phase `Φ_n(k) = ∑_{i=0}^{2n-1} (-1)^i |k_i|²`. -/
def phaseFunc {d : ℕ} (n : ℕ) (ks : Fin (2 * n) → Freq d) : ℤ :=
  ∑ i : Fin (2 * n), (-1 : ℤ) ^ i.val * freqNormSq (ks i)

/-- Definitional equation for `phaseFunc`. -/
theorem phaseFunc_def {d : ℕ} (n : ℕ) (ks : Fin (2 * n) → Freq d) :
    phaseFunc n ks = ∑ i : Fin (2 * n), (-1 : ℤ) ^ i.val * freqNormSq (ks i) := by rfl

@[simp] theorem phaseFunc_two {d : ℕ} (ks : Fin 4 → Freq d) : phaseFunc 2 ks =
    freqNormSq (ks 0) - freqNormSq (ks 1) + freqNormSq (ks 2) - freqNormSq (ks 3) := by
  rw [phaseFunc_def, Fin.sum_univ_four]; simp; ring

/-- Near-resonant frequency locus `ℛ_{n; N} = {k ∈ (ℤ^d)^{2n} : |Φ_n(k)| ≤ N}`. -/
def nearResonantSet {d : ℕ} (n : ℕ) (N : ℝ) : Set (Fin (2 * n) → Freq d) :=
  {ks | |(phaseFunc n ks : ℝ)| ≤ N}

@[simp] theorem mem_nearResonantSet_iff {d : ℕ} (n : ℕ) (N : ℝ) (ks : Fin (2 * n) → Freq d) :
    ks ∈ nearResonantSet n N ↔ |(phaseFunc n ks : ℝ)| ≤ N := by rfl

/-- Indicator function `1_{ℛ_n}(k; N)` of the near-resonant frequency locus. -/
noncomputable def resonantIndicator {d : ℕ} (n : ℕ) (N : ℝ) (ks : Fin (2 * n) → Freq d) : ℝ :=
  if |(phaseFunc n ks : ℝ)| ≤ N then 1 else 0

@[simp] theorem resonantIndicator_apply {d : ℕ} (n : ℕ) (N : ℝ) (ks : Fin (2 * n) → Freq d) :
    resonantIndicator n N ks = if |(phaseFunc n ks : ℝ)| ≤ N then 1 else 0 := by rfl

/-- Non-resonant Birkhoff filter function `ℱ_{n, N}(k) = 1_{ℛ_n^c}(k) / (2 Φ_n(k))`. -/
noncomputable def filterFunc {d : ℕ} (n : ℕ) (N : ℝ) (ks : Fin (2 * n) → Freq d) : ℝ :=
  if |(phaseFunc n ks : ℝ)| > N then 1 / (2 * (phaseFunc n ks : ℝ)) else 0

@[simp] theorem filterFunc_apply {d : ℕ} (n : ℕ) (N : ℝ) (ks : Fin (2 * n) → Freq d) :
    filterFunc n N ks =
      if |(phaseFunc n ks : ℝ)| > N then 1 / (2 * (phaseFunc n ks : ℝ)) else 0 := by rfl

/-- Quotient representation `(1 - 1_{ℛ_n}(k; N)) / (2 Φ_n(k))` of `filterFunc`. -/
theorem filterFunc_eq_div_phaseFunc {d : ℕ} (n : ℕ) (N : ℝ) (ks : Fin (2 * n) → Freq d) :
    filterFunc n N ks = (1 - resonantIndicator n N ks) / (2 * (phaseFunc n ks : ℝ)) := by
  simp only [filterFunc_apply, resonantIndicator_apply]
  by_cases h : |(phaseFunc n ks : ℝ)| ≤ N <;> simp [h, not_lt.mpr, lt_of_not_ge]

/-- Resonant projection keeping monomials with `|Φ(m)| ≤ N`. -/
noncomputable def resPart {d : ℕ} (N : ℝ) (f : FourierSeries d) : FourierSeries d :=
  fun m ↦ if |(monomialPhase m : ℝ)| ≤ N then MvPowerSeries.coeff m f else 0

/-- Non-resonant projection keeping monomials with `|Φ(m)| > N`. -/
noncomputable def nonResPart {d : ℕ} (N : ℝ) (f : FourierSeries d) : FourierSeries d :=
  fun m ↦ if |(monomialPhase m : ℝ)| > N then MvPowerSeries.coeff m f else 0

/-- Non-resonant phase-division operator dividing each non-resonant monomial by `(i / 2) Φ(m)`. -/
noncomputable def nonResPhaseFilter {d : ℕ} (N : ℝ) (f : FourierSeries d) : FourierSeries d :=
  fun m ↦ if |(monomialPhase m : ℝ)| > N then
    MvPowerSeries.coeff m f / ((Complex.I / 2) * (monomialPhase m : ℂ)) else 0

/-- Resonant projected Poisson bracket `{f, g}^{res}`. -/
noncomputable def resBracket {d : ℕ} (N : ℝ) (f g : FourierSeries d) : FourierSeries d :=
  resPart N (fourierPoissonBracket f g)
/-- Non-resonant projected Poisson bracket `{f, g}^{non-res}`. -/
noncomputable def nonResBracket {d : ℕ} (N : ℝ) (f g : FourierSeries d) : FourierSeries d :=
  nonResPart N (fourierPoissonBracket f g)
/-- Non-resonant phase-filtered Poisson bracket `{f, g}_Φ^{non-res}`. -/
noncomputable def nonResPhiBracket {d : ℕ} (N : ℝ) (f g : FourierSeries d) : FourierSeries d :=
  nonResPhaseFilter N (fourierPoissonBracket f g)

@[simp] theorem resBracket_def {d : ℕ} (N : ℝ) (f g : FourierSeries d) :
    resBracket N f g = resPart N (fourierPoissonBracket f g) := by rfl
@[simp] theorem nonResBracket_def {d : ℕ} (N : ℝ) (f g : FourierSeries d) :
    nonResBracket N f g = nonResPart N (fourierPoissonBracket f g) := by rfl
@[simp] theorem nonResPhiBracket_def {d : ℕ} (N : ℝ) (f g : FourierSeries d) :
    nonResPhiBracket N f g = nonResPhaseFilter N (fourierPoissonBracket f g) := by rfl

@[simp] theorem coeff_resPart {d : ℕ} (N : ℝ) (f : FourierSeries d) (m : FourierVar d →₀ ℕ) :
    MvPowerSeries.coeff m (resPart N f) =
      if |(monomialPhase m : ℝ)| ≤ N then MvPowerSeries.coeff m f else 0 := by rfl
@[simp] theorem coeff_nonResPart {d : ℕ} (N : ℝ) (f : FourierSeries d) (m : FourierVar d →₀ ℕ) :
    MvPowerSeries.coeff m (nonResPart N f) =
      if |(monomialPhase m : ℝ)| > N then MvPowerSeries.coeff m f else 0 := by rfl
@[simp] theorem coeff_nonResPhaseFilter {d : ℕ} (N : ℝ) (f : FourierSeries d)
    (m : FourierVar d →₀ ℕ) : MvPowerSeries.coeff m (nonResPhaseFilter N f) =
      if |(monomialPhase m : ℝ)| > N then
        MvPowerSeries.coeff m f / ((Complex.I / 2) * (monomialPhase m : ℂ)) else 0 := by rfl

private lemma isDiag_resPart {d : ℕ} (N : ℝ) : IsDiagMultiplier (d := d) (resPart N) := by
  classical exact (isDiagMultiplier_iff _).mpr ⟨
    fun m ↦ if |(monomialPhase m : ℝ)| ≤ N then 1 else 0,
    fun f m ↦ by by_cases h : |(monomialPhase m : ℝ)| ≤ N <;> simp [coeff_resPart, h]⟩
private lemma isDiag_nonResPart {d : ℕ} (N : ℝ) : IsDiagMultiplier (d := d) (nonResPart N) := by
  classical exact (isDiagMultiplier_iff _).mpr ⟨
    fun m ↦ if |(monomialPhase m : ℝ)| > N then 1 else 0,
    fun f m ↦ by by_cases h : |(monomialPhase m : ℝ)| > N <;> simp [coeff_nonResPart, h]⟩
private lemma isDiag_nonResPhaseFilter {d : ℕ} (N : ℝ) :
    IsDiagMultiplier (d := d) (nonResPhaseFilter N) := by
  classical exact isDiagMultiplier_iff _ |>.mpr ⟨fun m ↦
    if |(monomialPhase m : ℝ)| > N then ((Complex.I / 2) * (monomialPhase m : ℂ))⁻¹ else 0,
    fun f m ↦ by
      by_cases h : |(monomialPhase m : ℝ)| > N <;>
        simp [coeff_nonResPhaseFilter, h, div_eq_mul_inv]⟩

/-- Resonant-plus-non-resonant decomposition `f^{res} + f^{non-res} = f`. -/
theorem resPart_add_nonResPart {d : ℕ} (N : ℝ) (f : FourierSeries d) :
    resPart N f + nonResPart N f = f := by
  ext m; simp only [map_add, coeff_resPart, coeff_nonResPart]
  by_cases h : |(monomialPhase m : ℝ)| ≤ N <;> simp [h, not_lt.mpr, lt_of_not_ge]

@[simp] theorem resPart_resPart {d : ℕ} (N : ℝ) (f : FourierSeries d) :
    resPart N (resPart N f) = resPart N f := by
  ext m; simp only [coeff_resPart]; split_ifs <;> rfl

@[simp] theorem nonResPart_resPart {d : ℕ} (N : ℝ) (f : FourierSeries d) :
    nonResPart N (resPart N f) = 0 := by
  ext m; simp only [coeff_nonResPart, coeff_resPart, MvPowerSeries.coeff_zero]
  split_ifs with h1 h2
  · exfalso; linarith
  · rfl
  · rfl

@[simp] theorem nonResPhaseFilter_resPart {d : ℕ} (N : ℝ) (f : FourierSeries d) :
    nonResPhaseFilter N (resPart N f) = 0 := by
  ext m; simp only [coeff_nonResPhaseFilter, coeff_resPart, MvPowerSeries.coeff_zero]
  split_ifs with h1 h2
  · exfalso; linarith
  · simp
  · rfl

@[simp] theorem resPart_zero {d : ℕ} (N : ℝ) : resPart N (0 : FourierSeries d) = 0 :=
  isDiagMultiplier_zero (isDiag_resPart N)
@[simp] theorem nonResPart_zero {d : ℕ} (N : ℝ) : nonResPart N (0 : FourierSeries d) = 0 :=
  isDiagMultiplier_zero (isDiag_nonResPart N)
@[simp] theorem nonResPhaseFilter_zero {d : ℕ} (N : ℝ) :
    nonResPhaseFilter N (0 : FourierSeries d) = 0 :=
  isDiagMultiplier_zero (isDiag_nonResPhaseFilter N)

/-- Linearity of `resPart N` over addition. -/
theorem resPart_add {d : ℕ} (N : ℝ) (f g : FourierSeries d) :
    resPart N (f + g) = resPart N f + resPart N g :=
  isDiagMultiplier_add (isDiag_resPart N) f g
/-- Linearity of `nonResPart N` over addition. -/
theorem nonResPart_add {d : ℕ} (N : ℝ) (f g : FourierSeries d) :
    nonResPart N (f + g) = nonResPart N f + nonResPart N g :=
  isDiagMultiplier_add (isDiag_nonResPart N) f g
/-- Linearity of `nonResPhaseFilter N` over addition. -/
theorem nonResPhaseFilter_add {d : ℕ} (N : ℝ) (f g : FourierSeries d) :
    nonResPhaseFilter N (f + g) = nonResPhaseFilter N f + nonResPhaseFilter N g :=
  isDiagMultiplier_add (isDiag_nonResPhaseFilter N) f g

/-- Linearity of `resPart N` over negation. -/
theorem resPart_neg {d : ℕ} (N : ℝ) (f : FourierSeries d) : resPart N (-f) = -resPart N f :=
  isDiagMultiplier_neg (isDiag_resPart N) f
/-- Linearity of `nonResPart N` over negation. -/
theorem nonResPart_neg {d : ℕ} (N : ℝ) (f : FourierSeries d) :
    nonResPart N (-f) = -nonResPart N f := isDiagMultiplier_neg (isDiag_nonResPart N) f
/-- Linearity of `nonResPhaseFilter N` over negation. -/
theorem nonResPhaseFilter_neg {d : ℕ} (N : ℝ) (f : FourierSeries d) :
    nonResPhaseFilter N (-f) = -nonResPhaseFilter N f :=
  isDiagMultiplier_neg (isDiag_nonResPhaseFilter N) f

/-- Linearity of `resPart N` over subtraction. -/
theorem resPart_sub {d : ℕ} (N : ℝ) (f g : FourierSeries d) :
    resPart N (f - g) = resPart N f - resPart N g :=
  isDiagMultiplier_sub (isDiag_resPart N) f g
/-- Linearity of `nonResPart N` over subtraction. -/
theorem nonResPart_sub {d : ℕ} (N : ℝ) (f g : FourierSeries d) :
    nonResPart N (f - g) = nonResPart N f - nonResPart N g :=
  isDiagMultiplier_sub (isDiag_nonResPart N) f g
/-- Linearity of `nonResPhaseFilter N` over subtraction. -/
theorem nonResPhaseFilter_sub {d : ℕ} (N : ℝ) (f g : FourierSeries d) :
    nonResPhaseFilter N (f - g) = nonResPhaseFilter N f - nonResPhaseFilter N g :=
  isDiagMultiplier_sub (isDiag_nonResPhaseFilter N) f g

/-- Linearity of `resPart N` over scalar multiplication. -/
theorem resPart_smul {d : ℕ} (N : ℝ) (c : ℂ) (f : FourierSeries d) :
    resPart N (c • f) = c • resPart N f := isDiagMultiplier_smul (isDiag_resPart N) c f
/-- Linearity of `nonResPart N` over scalar multiplication. -/
theorem nonResPart_smul {d : ℕ} (N : ℝ) (c : ℂ) (f : FourierSeries d) :
    nonResPart N (c • f) = c • nonResPart N f := isDiagMultiplier_smul (isDiag_nonResPart N) c f
/-- Linearity of `nonResPhaseFilter N` over scalar multiplication. -/
theorem nonResPhaseFilter_smul {d : ℕ} (N : ℝ) (c : ℂ) (f : FourierSeries d) :
    nonResPhaseFilter N (c • f) = c • nonResPhaseFilter N f :=
  isDiagMultiplier_smul (isDiag_nonResPhaseFilter N) c f

/-- Linearity of `resPart N` over finite sums. -/
theorem resPart_sum {d : ℕ} (N : ℝ) {ι : Type*} (s : Finset ι) (F : ι → FourierSeries d) :
    resPart N (∑ i ∈ s, F i) = ∑ i ∈ s, resPart N (F i) :=
  isDiagMultiplier_sum (isDiag_resPart N) s F
/-- Linearity of `nonResPart N` over finite sums. -/
theorem nonResPart_sum {d : ℕ} (N : ℝ) {ι : Type*} (s : Finset ι) (F : ι → FourierSeries d) :
    nonResPart N (∑ i ∈ s, F i) = ∑ i ∈ s, nonResPart N (F i) :=
  isDiagMultiplier_sum (isDiag_nonResPart N) s F
/-- Linearity of `nonResPhaseFilter N` over finite sums. -/
theorem nonResPhaseFilter_sum {d : ℕ} (N : ℝ) {ι : Type*} (s : Finset ι)
    (F : ι → FourierSeries d) :
    nonResPhaseFilter N (∑ i ∈ s, F i) = ∑ i ∈ s, nonResPhaseFilter N (F i) :=
  isDiagMultiplier_sum (isDiag_nonResPhaseFilter N) s F

/-- `resPart N` commutes with `homogPart r`. -/
theorem homogPart_resPart {d : ℕ} (r : ℕ) (N : ℝ) (f : FourierSeries d) :
    homogPart r (resPart N f) = resPart N (homogPart r f) := by
  ext m; simp only [coeff_homogPart, coeff_resPart]; split_ifs <;> rfl

/-- `nonResPart N` commutes with `homogPart r`. -/
theorem homogPart_nonResPart {d : ℕ} (r : ℕ) (N : ℝ) (f : FourierSeries d) :
    homogPart r (nonResPart N f) = nonResPart N (homogPart r f) := by
  ext m; simp only [coeff_homogPart, coeff_nonResPart]; split_ifs <;> rfl

/-- `nonResPhaseFilter N` commutes with `homogPart r`. -/
theorem homogPart_nonResPhaseFilter {d : ℕ} (r : ℕ) (N : ℝ) (f : FourierSeries d) :
    homogPart r (nonResPhaseFilter N f) = nonResPhaseFilter N (homogPart r f) := by
  ext m; simp only [coeff_homogPart, coeff_nonResPhaseFilter]; split_ifs <;> simp

/-- `resPart N` preserves momentum conservation. -/
theorem isMomentumConserving_resPart {d : ℕ} (N : ℝ) {f : FourierSeries d}
    (hf : IsMomentumConserving f) : IsMomentumConserving (resPart N f) :=
  (isMomentumConserving_iff _).mpr <|
    isDiagMultiplier_pred (isDiag_resPart N) ((isMomentumConserving_iff _).mp hf)
/-- `nonResPart N` preserves momentum conservation. -/
theorem isMomentumConserving_nonResPart {d : ℕ} (N : ℝ) {f : FourierSeries d}
    (hf : IsMomentumConserving f) : IsMomentumConserving (nonResPart N f) :=
  (isMomentumConserving_iff _).mpr <|
    isDiagMultiplier_pred (isDiag_nonResPart N) ((isMomentumConserving_iff _).mp hf)
/-- `nonResPhaseFilter N` preserves momentum conservation. -/
theorem isMomentumConserving_nonResPhaseFilter {d : ℕ} (N : ℝ) {f : FourierSeries d}
    (hf : IsMomentumConserving f) : IsMomentumConserving (nonResPhaseFilter N f) :=
  (isMomentumConserving_iff _).mpr <|
    isDiagMultiplier_pred (isDiag_nonResPhaseFilter N) ((isMomentumConserving_iff _).mp hf)

/-- `resPart N` preserves homogeneity of degree `r`. -/
theorem isHomogeneousOfDeg_resPart {d : ℕ} (N : ℝ) {r : ℕ} {f : FourierSeries d}
    (hf : IsHomogeneousOfDeg r f) : IsHomogeneousOfDeg r (resPart N f) :=
  (isHomogeneousOfDeg_iff _ _).mpr <|
    isDiagMultiplier_pred (isDiag_resPart N) ((isHomogeneousOfDeg_iff _ _).mp hf)
/-- `nonResPart N` preserves homogeneity of degree `r`. -/
theorem isHomogeneousOfDeg_nonResPart {d : ℕ} (N : ℝ) {r : ℕ} {f : FourierSeries d}
    (hf : IsHomogeneousOfDeg r f) : IsHomogeneousOfDeg r (nonResPart N f) :=
  (isHomogeneousOfDeg_iff _ _).mpr <|
    isDiagMultiplier_pred (isDiag_nonResPart N) ((isHomogeneousOfDeg_iff _ _).mp hf)
/-- `nonResPhaseFilter N` preserves homogeneity of degree `r`. -/
theorem isHomogeneousOfDeg_nonResPhaseFilter {d : ℕ} (N : ℝ) {r : ℕ} {f : FourierSeries d}
    (hf : IsHomogeneousOfDeg r f) : IsHomogeneousOfDeg r (nonResPhaseFilter N f) :=
  (isHomogeneousOfDeg_iff _ _).mpr <|
    isDiagMultiplier_pred (isDiag_nonResPhaseFilter N) ((isHomogeneousOfDeg_iff _ _).mp hf)

/-- `resPart N` preserves `IsSupportedFromDeg r`. -/
theorem isSupportedFromDeg_resPart {d : ℕ} (N : ℝ) {r : ℕ} {f : FourierSeries d}
    (hf : IsSupportedFromDeg r f) : IsSupportedFromDeg r (resPart N f) :=
  (isSupportedFromDeg_iff _ _).mpr <|
    isDiagMultiplier_pred (isDiag_resPart N) ((isSupportedFromDeg_iff _ _).mp hf)
/-- `nonResPart N` preserves `IsSupportedFromDeg r`. -/
theorem isSupportedFromDeg_nonResPart {d : ℕ} (N : ℝ) {r : ℕ} {f : FourierSeries d}
    (hf : IsSupportedFromDeg r f) : IsSupportedFromDeg r (nonResPart N f) :=
  (isSupportedFromDeg_iff _ _).mpr <|
    isDiagMultiplier_pred (isDiag_nonResPart N) ((isSupportedFromDeg_iff _ _).mp hf)
/-- `nonResPhaseFilter N` preserves `IsSupportedFromDeg r`. -/
theorem isSupportedFromDeg_nonResPhaseFilter {d : ℕ} (N : ℝ) {r : ℕ} {f : FourierSeries d}
    (hf : IsSupportedFromDeg r f) : IsSupportedFromDeg r (nonResPhaseFilter N f) :=
  (isSupportedFromDeg_iff _ _).mpr <|
    isDiagMultiplier_pred (isDiag_nonResPhaseFilter N) ((isSupportedFromDeg_iff _ _).mp hf)

/-- `resPart N` preserves `IsBoundedDeg D`. -/
theorem isBoundedDeg_resPart {d : ℕ} (N : ℝ) {D : ℕ} {f : FourierSeries d}
    (hf : IsBoundedDeg D f) : IsBoundedDeg D (resPart N f) :=
  (isBoundedDeg_iff _ _).mpr <|
    isDiagMultiplier_pred (isDiag_resPart N) ((isBoundedDeg_iff _ _).mp hf)
/-- `nonResPart N` preserves `IsBoundedDeg D`. -/
theorem isBoundedDeg_nonResPart {d : ℕ} (N : ℝ) {D : ℕ} {f : FourierSeries d}
    (hf : IsBoundedDeg D f) : IsBoundedDeg D (nonResPart N f) :=
  (isBoundedDeg_iff _ _).mpr <|
    isDiagMultiplier_pred (isDiag_nonResPart N) ((isBoundedDeg_iff _ _).mp hf)
/-- `nonResPhaseFilter N` preserves `IsBoundedDeg D`. -/
theorem isBoundedDeg_nonResPhaseFilter {d : ℕ} (N : ℝ) {D : ℕ} {f : FourierSeries d}
    (hf : IsBoundedDeg D f) : IsBoundedDeg D (nonResPhaseFilter N f) :=
  (isBoundedDeg_iff _ _).mpr <|
    isDiagMultiplier_pred (isDiag_nonResPhaseFilter N) ((isBoundedDeg_iff _ _).mp hf)

/-- Quadratic kinetic Hamiltonian `H₀ = (i / 2) ∑_{k ∈ ℤ^d} |k|² u_k ū_k` of cubic NLS. -/
noncomputable def nlsH0 (d : ℕ) : FourierSeries d := fun m ↦ ∑' k : Freq d,
  if m = Finsupp.single (.inl k) 1 + Finsupp.single (.inr k) 1 then
    (Complex.I / 2) * (freqNormSq k : ℂ) else 0

/-- Monomial coefficient formula for `nlsH0`. -/
theorem coeff_nlsH0 {d : ℕ} (m : FourierVar d →₀ ℕ) : MvPowerSeries.coeff m (nlsH0 d) =
    ∑' k : Freq d, if m = Finsupp.single (.inl k) 1 + Finsupp.single (.inr k) 1 then
      (Complex.I / 2) * (freqNormSq k : ℂ) else 0 := by rfl

private lemma quad_monomial_inj {d : ℕ} {k k' : Freq d}
    (h : (Finsupp.single (.inl k) 1 + Finsupp.single (.inr k) 1 : FourierVar d →₀ ℕ) =
      Finsupp.single (.inl k') 1 + Finsupp.single (.inr k') 1) : k = k' := by
  classical
  have h1 := DFunLike.congr_fun h (.inl k)
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
    Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero] at h1
  split_ifs at h1 with hk; exact hk.symm

private lemma coeff_nlsH0_quad {d : ℕ} (k : Freq d) :
    MvPowerSeries.coeff (Finsupp.single (.inl k) 1 + Finsupp.single (.inr k) 1) (nlsH0 d) =
      (Complex.I / 2) * (freqNormSq k : ℂ) := by
  classical
  rw [coeff_nlsH0, tsum_eq_single k]; · simp
  · intro k' hk'; rw [ite_eq_right_iff]; exact fun heq ↦ absurd (quad_monomial_inj heq) hk'.symm

private lemma pderiv_inl_nlsH0 {d : ℕ} (k : Freq d) :
    MvPowerSeries.pderiv (R := ℂ) (.inl k) (nlsH0 d) =
      MvPowerSeries.monomial (Finsupp.single (.inr k) 1)
        ((Complex.I / 2) * (freqNormSq k : ℂ)) := by
  classical
  ext n; rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_monomial]; split_ifs with hn
  · subst hn; rw [add_comm, coeff_nlsH0_quad]; simp
  · suffices MvPowerSeries.coeff (n + Finsupp.single (.inl k) 1) (nlsH0 d) = 0 by simp [this]
    rw [coeff_nlsH0]; simp_rw [show ∀ k' : Freq d, (if n + Finsupp.single (.inl k) 1 =
        Finsupp.single (.inl k') 1 + Finsupp.single (.inr k') 1 then
        (Complex.I / 2) * (freqNormSq k' : ℂ) else 0) = 0 from fun k' ↦
      ite_eq_right_iff.mpr fun heq ↦ by
        have hinl := DFunLike.congr_fun heq (.inl k)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
          Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero] at hinl
        split_ifs at hinl with hkk; subst hkk
        rw [add_comm n] at heq; exact absurd (add_left_cancel heq) hn]; exact tsum_zero

private lemma pderiv_inr_nlsH0 {d : ℕ} (k : Freq d) :
    MvPowerSeries.pderiv (R := ℂ) (.inr k) (nlsH0 d) =
      MvPowerSeries.monomial (Finsupp.single (.inl k) 1)
        ((Complex.I / 2) * (freqNormSq k : ℂ)) := by
  classical
  ext n; rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_monomial]; split_ifs with hn
  · subst hn; rw [coeff_nlsH0_quad]; simp
  · suffices MvPowerSeries.coeff (n + Finsupp.single (.inr k) 1) (nlsH0 d) = 0 by simp [this]
    rw [coeff_nlsH0]; simp_rw [show ∀ k' : Freq d, (if n + Finsupp.single (.inr k) 1 =
        Finsupp.single (.inl k') 1 + Finsupp.single (.inr k') 1 then
        (Complex.I / 2) * (freqNormSq k' : ℂ) else 0) = 0 from fun k' ↦
      ite_eq_right_iff.mpr fun heq ↦ by
        have hinr := DFunLike.congr_fun heq (.inr k)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
          Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_add] at hinr
        split_ifs at hinr with hkk; subst hkk; exact absurd (add_right_cancel heq) hn]
    exact tsum_zero

/-- `nlsH0 d` is momentum-conserving. -/
theorem isMomentumConserving_nlsH0 (d : ℕ) : IsMomentumConserving (nlsH0 d) := by
  rw [isMomentumConserving_iff]; intro m hm
  rw [coeff_nlsH0] at hm
  obtain ⟨k, hk⟩ : ∃ k : Freq d, (if m = Finsupp.single (.inl k) 1 + Finsupp.single (.inr k) 1
      then (Complex.I / 2) * (freqNormSq k : ℂ) else 0) ≠ 0 := by
    by_contra! hall; exact hm (by simp [hall])
  split_ifs at hk with heq; · subst heq; simp
  · exact absurd rfl hk

/-- `nlsH0 d` is homogeneous of polynomial degree `2`. -/
theorem isHomogeneousOfDeg_nlsH0 (d : ℕ) : IsHomogeneousOfDeg 2 (nlsH0 d) := by
  rw [isHomogeneousOfDeg_iff]; intro m hm
  rw [coeff_nlsH0] at hm
  obtain ⟨k, hk⟩ : ∃ k : Freq d, (if m = Finsupp.single (.inl k) 1 + Finsupp.single (.inr k) 1
      then (Complex.I / 2) * (freqNormSq k : ℂ) else 0) ≠ 0 := by
    by_contra! hall; exact hm (by simp [hall])
  split_ifs at hk with heq; · subst heq; simp
  · exact absurd rfl hk

private def varFreq {d : ℕ} : FourierVar d → Freq d | .inl k => k | .inr k => k

/-- Diagonal action of `ad_{H₀}` on every monomial: `{H₀, g}` multiplies `m` by
`-(i / 2) Φ(m)`. -/
theorem coeff_fourierPoissonBracket_nlsH0 {d : ℕ} (g : FourierSeries d)
    (m : FourierVar d →₀ ℕ) : MvPowerSeries.coeff m (fourierPoissonBracket (nlsH0 d) g) =
      -((Complex.I / 2) * (monomialPhase m : ℂ)) * MvPowerSeries.coeff m g := by
  classical
  have hterm : ∀ (v : FourierVar d) (c : ℂ), MvPowerSeries.coeff m
      (MvPowerSeries.monomial (Finsupp.single v 1) c * MvPowerSeries.pderiv (R := ℂ) v g) =
      c * (m v : ℂ) * MvPowerSeries.coeff m g := fun v c ↦ by
    rw [MvPowerSeries.coeff_monomial_mul]; split_ifs with hle
    · have hv1 : 1 ≤ m v := Finsupp.single_le_iff.mp hle
      rw [MvPowerSeries.coeff_pderiv, tsub_add_cancel_of_le hle, Finsupp.tsub_apply,
        Finsupp.single_eq_same, Nat.cast_sub hv1]; push_cast; ring
    · have hv0 : m v = 0 := by have := mt Finsupp.single_le_iff.mpr hle; omega
      simp [hv0]
  rw [coeff_fourierPoissonBracket]
  simp_rw [show ∀ k : Freq d, MvPowerSeries.coeff m
      (MvPowerSeries.pderiv (R := ℂ) (.inl k) (nlsH0 d) * MvPowerSeries.pderiv (R := ℂ) (.inr k) g -
        MvPowerSeries.pderiv (R := ℂ) (.inr k) (nlsH0 d) *
          MvPowerSeries.pderiv (R := ℂ) (.inl k) g) =
      -((Complex.I / 2) * (((m (.inl k) : ℤ) * freqNormSq k +
        -((m (.inr k) : ℤ) * freqNormSq k) : ℤ) : ℂ)) * MvPowerSeries.coeff m g from fun k ↦ by
    rw [map_sub, pderiv_inl_nlsH0, pderiv_inr_nlsH0, hterm (.inr k), hterm (.inl k)]
    push_cast; ring]
  let S : Finset (Freq d) := m.support.image varFreq
  rw [tsum_eq_sum (s := S)]
  · have hsub : m.support ⊆ S.image Sum.inl ∪ S.image Sum.inr := fun v hv ↦ by
      cases v with
      | inl k => exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨k, Finset.mem_image.mpr ⟨.inl k, hv, rfl⟩, rfl⟩)
      | inr k => exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨k, Finset.mem_image.mpr ⟨.inr k, hv, rfl⟩, rfl⟩)
    have hdisj : Disjoint (S.image Sum.inl) (S.image Sum.inr) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
    have hint : monomialPhase m =
        ∑ k ∈ S, ((m (.inl k) : ℤ) * freqNormSq k + -((m (.inr k) : ℤ) * freqNormSq k)) := by
      rw [monomialPhase_eq_sum,
        Finsupp.sum_of_support_subset m hsub _ (fun v _ ↦ by cases v <;> simp),
        Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
        Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h), ← Finset.sum_add_distrib]
    rw [hint, Int.cast_sum]
    simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, ← Finset.sum_neg_distrib]
  · intro k hk
    have h1 : m (.inl k) = 0 := by
      by_contra hne; exact hk (Finset.mem_image.mpr ⟨.inl k, Finsupp.mem_support_iff.mpr hne, rfl⟩)
    have h2 : m (.inr k) = 0 := by
      by_contra hne; exact hk (Finset.mem_image.mpr ⟨.inr k, Finsupp.mem_support_iff.mpr hne, rfl⟩)
    simp [h1, h2]

/-- Universal Birkhoff homological identity `{H₀, P_Φ^{non-res}} = -P^{non-res}` for `0 ≤ N`. -/
theorem fourierPoissonBracket_nlsH0_nonResPhaseFilter {d : ℕ} {N : ℝ} (hN : 0 ≤ N)
    (P : FourierSeries d) :
    fourierPoissonBracket (nlsH0 d) (nonResPhaseFilter N P) = -nonResPart N P := by
  ext m; rw [coeff_fourierPoissonBracket_nlsH0, coeff_nonResPhaseFilter, map_neg, coeff_nonResPart]
  split_ifs with hgt
  · have hpos : (0 : ℝ) < |(monomialPhase m : ℝ)| := lt_of_le_of_lt hN hgt
    have hpz : monomialPhase m ≠ 0 := fun hz ↦ by simp [hz] at hpos
    have hden : (Complex.I / 2) * (monomialPhase m : ℂ) ≠ 0 :=
      mul_ne_zero (div_ne_zero Complex.I_ne_zero two_ne_zero) (Int.cast_ne_zero.mpr hpz)
    rw [neg_mul, mul_div_cancel₀ _ hden]
  · simp

/-- Four-wave monomial `u_{ks 0} ū_{ks 1} u_{ks 2} ū_{ks 3}` in `FourierVar d →₀ ℕ`. -/
noncomputable def quarticMonomial {d : ℕ} (ks : Fin 4 → Freq d) : FourierVar d →₀ ℕ :=
  Finsupp.single (.inl (ks 0)) 1 + Finsupp.single (.inr (ks 1)) 1 +
    Finsupp.single (.inl (ks 2)) 1 + Finsupp.single (.inr (ks 3)) 1

/-- Monomial coefficient of a scaled four-wave product
`c • u_{ks 0} ū_{ks 1} u_{ks 2} ū_{ks 3}`. -/
theorem coeff_quarticX {d : ℕ} (c : ℂ) (ks : Fin 4 → Freq d) (m : FourierVar d →₀ ℕ) :
    MvPowerSeries.coeff m (c • (MvPowerSeries.X (.inl (ks 0)) * MvPowerSeries.X (.inr (ks 1)) *
      MvPowerSeries.X (.inl (ks 2)) * MvPowerSeries.X (.inr (ks 3)))) =
      if m = quarticMonomial ks then c else 0 := by
  classical
  simp only [quarticMonomial, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, mul_one,
    map_smul, MvPowerSeries.coeff_monomial, smul_eq_mul, mul_ite, mul_zero]
  split_ifs with h <;> simp [h]

private lemma mem_piFinset_varFreq_of_quartic {d : ℕ} {m : FourierVar d →₀ ℕ}
    {ks : Fin 4 → Freq d} (hm : m = quarticMonomial ks) :
    ks ∈ Fintype.piFinset (fun _ : Fin 4 ↦ m.support.image varFreq) := by
  classical
  subst hm; rw [Fintype.mem_piFinset]; intro i; fin_cases i
  · exact Finset.mem_image.mpr ⟨.inl (ks 0), Finsupp.mem_support_iff.mpr (by
      simp only [quarticMonomial, Finsupp.add_apply, Finsupp.single_eq_same]; omega), rfl⟩
  · exact Finset.mem_image.mpr ⟨.inr (ks 1), Finsupp.mem_support_iff.mpr (by
      simp only [quarticMonomial, Finsupp.add_apply, Finsupp.single_eq_same]; omega), rfl⟩
  · exact Finset.mem_image.mpr ⟨.inl (ks 2), Finsupp.mem_support_iff.mpr (by
      simp only [quarticMonomial, Finsupp.add_apply, Finsupp.single_eq_same]; omega), rfl⟩
  · exact Finset.mem_image.mpr ⟨.inr (ks 3), Finsupp.mem_support_iff.mpr (by
      simp only [quarticMonomial, Finsupp.add_apply, Finsupp.single_eq_same]; omega), rfl⟩

/-- Quartic interaction Hamiltonian `H₁` of the defocusing cubic Schrödinger equation on `𝕋^d`. -/
noncomputable def nlsH1 (d : ℕ) : FourierSeries d :=
  fun m ↦ ∑' ks : Fin 4 → Freq d, if ks 0 - ks 1 + ks 2 - ks 3 = 0 then
    MvPowerSeries.coeff m ((Complex.I / 4) •
      (MvPowerSeries.X (.inl (ks 0)) * MvPowerSeries.X (.inr (ks 1)) *
        MvPowerSeries.X (.inl (ks 2)) * MvPowerSeries.X (.inr (ks 3)))) else 0

/-- Monomial coefficient formula for `nlsH1`. -/
theorem coeff_nlsH1 {d : ℕ} (m : FourierVar d →₀ ℕ) : MvPowerSeries.coeff m (nlsH1 d) =
    ∑' ks : Fin 4 → Freq d, if ks 0 - ks 1 + ks 2 - ks 3 = 0 then MvPowerSeries.coeff m
      ((Complex.I / 4) • (MvPowerSeries.X (.inl (ks 0)) * MvPowerSeries.X (.inr (ks 1)) *
        MvPowerSeries.X (.inl (ks 2)) * MvPowerSeries.X (.inr (ks 3)))) else 0 := by rfl

/-- Full cubic NLS Hamiltonian `ℋ₀ = H₀ + H₁`. -/
noncomputable def nlsHamiltonian (d : ℕ) : FourierSeries d := nlsH0 d + nlsH1 d
@[simp] theorem nlsHamiltonian_def (d : ℕ) : nlsHamiltonian d = nlsH0 d + nlsH1 d := by rfl

/-- First Birkhoff normal form generator `F₁` filtering non-resonant quartic interactions. -/
noncomputable def nlsFirstGenerator (d : ℕ) (N : ℝ) : FourierSeries d :=
  fun m ↦ ∑' ks : Fin 4 → Freq d, if ks 0 - ks 1 + ks 2 - ks 3 = 0 then
    MvPowerSeries.coeff m ((filterFunc 2 N ks : ℂ) •
      (MvPowerSeries.X (.inl (ks 0)) * MvPowerSeries.X (.inr (ks 1)) *
        MvPowerSeries.X (.inl (ks 2)) * MvPowerSeries.X (.inr (ks 3)))) else 0

/-- Monomial coefficient formula for `nlsFirstGenerator`. -/
theorem coeff_nlsFirstGenerator {d : ℕ} (N : ℝ) (m : FourierVar d →₀ ℕ) :
    MvPowerSeries.coeff m (nlsFirstGenerator d N) = ∑' ks : Fin 4 → Freq d,
      if ks 0 - ks 1 + ks 2 - ks 3 = 0 then MvPowerSeries.coeff m ((filterFunc 2 N ks : ℂ) •
        (MvPowerSeries.X (.inl (ks 0)) * MvPowerSeries.X (.inr (ks 1)) *
          MvPowerSeries.X (.inl (ks 2)) * MvPowerSeries.X (.inr (ks 3)))) else 0 := by rfl

/-- `nlsH1 d` is momentum-conserving. -/
theorem isMomentumConserving_nlsH1 (d : ℕ) : IsMomentumConserving (nlsH1 d) := by
  rw [isMomentumConserving_iff]; intro m hm
  rw [coeff_nlsH1] at hm; simp_rw [coeff_quarticX] at hm
  obtain ⟨ks, hks⟩ : ∃ ks : Fin 4 → Freq d, (if ks 0 - ks 1 + ks 2 - ks 3 = 0 then
      if m = quarticMonomial ks then Complex.I / 4 else 0 else 0) ≠ 0 := by
    by_contra! hall; exact hm (by simp [hall])
  split_ifs at hks with hmom heq
  · subst heq; simp only [quarticMonomial, map_add, netMomentum_single_inl, netMomentum_single_inr,
      Nat.cast_one, one_smul]; ext i; have hi := congrFun hmom i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; omega
  all_goals exact absurd rfl hks

/-- `nlsH1 d` is homogeneous of polynomial degree `4`. -/
theorem isHomogeneousOfDeg_nlsH1 (d : ℕ) : IsHomogeneousOfDeg 4 (nlsH1 d) := by
  rw [isHomogeneousOfDeg_iff]; intro m hm
  rw [coeff_nlsH1] at hm; simp_rw [coeff_quarticX] at hm
  obtain ⟨ks, hks⟩ : ∃ ks : Fin 4 → Freq d, (if ks 0 - ks 1 + ks 2 - ks 3 = 0 then
      if m = quarticMonomial ks then Complex.I / 4 else 0 else 0) ≠ 0 := by
    by_contra! hall; exact hm (by simp [hall])
  split_ifs at hks with _ heq
  · subst heq; simp [quarticMonomial]
  all_goals exact absurd rfl hks

/-- `nlsHamiltonian d` is momentum-conserving. -/
theorem isMomentumConserving_nlsHamiltonian (d : ℕ) : IsMomentumConserving (nlsHamiltonian d) :=
  isMomentumConserving_add (isMomentumConserving_nlsH0 d) (isMomentumConserving_nlsH1 d)

/-- `nlsHamiltonian d` is supported in polynomial degrees `≥ 2`. -/
theorem isSupportedFromDeg_nlsHamiltonian (d : ℕ) : IsSupportedFromDeg 2 (nlsHamiltonian d) :=
  isSupportedFromDeg_add
    (isSupportedFromDeg_of_isHomogeneousOfDeg (le_refl 2) (isHomogeneousOfDeg_nlsH0 d))
    (isSupportedFromDeg_of_isHomogeneousOfDeg (by decide) (isHomogeneousOfDeg_nlsH1 d))

/-- Resonant/non-resonant decomposition `ℋ₀ = H₀ + H₁^{non-res} + H₁^{res}`. -/
theorem nlsHamiltonian_res_decomp (d : ℕ) (N : ℝ) :
    nlsHamiltonian d = nlsH0 d + nonResPart N (nlsH1 d) + resPart N (nlsH1 d) := by
  rw [nlsHamiltonian_def, add_assoc, add_comm (nonResPart N (nlsH1 d)), resPart_add_nonResPart]

/-- Equivalence of `nlsFirstGenerator d N` (`∑ ℱ_{2, N}(k) u_{k₁} ū_{k₂} u_{k₃} ū_{k₄}`) with
`nonResPhaseFilter N (nlsH1 d)` (`H_{1, Φ}^{non-res}`). -/
theorem nlsFirstGenerator_eq_nonResPhaseFilter (d : ℕ) (N : ℝ) :
    nlsFirstGenerator d N = nonResPhaseFilter N (nlsH1 d) := by
  classical
  ext m
  let P : Finset (Fin 4 → Freq d) := Fintype.piFinset fun _ : Fin 4 ↦ m.support.image varFreq
  rw [coeff_nlsFirstGenerator, coeff_nonResPhaseFilter, coeff_nlsH1]; simp_rw [coeff_quarticX]
  rw [tsum_eq_sum (s := P) (fun ks hks ↦ ite_eq_right_iff.mpr fun _ ↦
    ite_eq_right_iff.mpr fun h2 ↦ absurd (mem_piFinset_varFreq_of_quartic h2) hks)]
  rw [tsum_eq_sum (s := P) (fun ks hks ↦ ite_eq_right_iff.mpr fun _ ↦
    ite_eq_right_iff.mpr fun h2 ↦ absurd (mem_piFinset_varFreq_of_quartic h2) hks)]
  have hph_q : ∀ ks : Fin 4 → Freq d, monomialPhase (quarticMonomial ks) = phaseFunc 2 ks :=
    fun ks ↦ by simp only [quarticMonomial, map_add, monomialPhase_single_inl,
      monomialPhase_single_inr, Nat.cast_one, one_mul, phaseFunc_two]; ring
  split_ifs with hgt
  · rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ks _ ↦ ?_
    split_ifs with hmom heq
    · have hph : phaseFunc 2 ks = monomialPhase m := by rw [heq, hph_q]
      rw [filterFunc_apply, hph, ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
      have hI2 : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
      push_cast; rw [show (Complex.I / 4 : ℂ) = (Complex.I / 2) * (1 / 2) by ring,
        mul_div_mul_left _ _ hI2, div_div]
    all_goals simp
  · refine Finset.sum_eq_zero fun ks _ ↦ ?_
    split_ifs with _ heq
    · have hng : ¬ |(phaseFunc 2 ks : ℝ)| > N := by rwa [← hph_q, ← heq]
      rw [filterFunc_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hng]; simp
    all_goals rfl

/-- First-step homological equation `{H₀, F₁} = -H₁^{non-res}` for cubic NLS (`0 ≤ N`). -/
theorem fourierPoissonBracket_nlsH0_nlsFirstGenerator (d : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    fourierPoissonBracket (nlsH0 d) (nlsFirstGenerator d N) = -nonResPart N (nlsH1 d) := by
  rw [nlsFirstGenerator_eq_nonResPhaseFilter, fourierPoissonBracket_nlsH0_nonResPhaseFilter hN]

/-- `nlsFirstGenerator d N` is momentum-conserving. -/
theorem isMomentumConserving_nlsFirstGenerator (d : ℕ) (N : ℝ) :
    IsMomentumConserving (nlsFirstGenerator d N) :=
  nlsFirstGenerator_eq_nonResPhaseFilter d N ▸
    isMomentumConserving_nonResPhaseFilter N (isMomentumConserving_nlsH1 d)

/-- `nlsFirstGenerator d N` is homogeneous of polynomial degree `4`. -/
theorem isHomogeneousOfDeg_nlsFirstGenerator (d : ℕ) (N : ℝ) :
    IsHomogeneousOfDeg 4 (nlsFirstGenerator d N) :=
  nlsFirstGenerator_eq_nonResPhaseFilter d N ▸
    isHomogeneousOfDeg_nonResPhaseFilter N (isHomogeneousOfDeg_nlsH1 d)

/-! ### Part 2: Finitely-Supported Fourier Mode Evaluation and Hamilton's Equations -/

/-- Monomial evaluation at finitely-supported complex Fourier amplitudes `u : ℤ^d →₀ ℂ`. -/
noncomputable def evalMonomial {d : ℕ} (u : Freq d →₀ ℂ) (m : FourierVar d →₀ ℕ) : ℂ :=
  m.prod fun v c ↦ match v with | .inl k => (u k) ^ c | .inr k => (starRingEnd ℂ (u k)) ^ c

@[simp] theorem evalMonomial_zero {d : ℕ} (u : Freq d →₀ ℂ) : evalMonomial u 0 = 1 := by
  simp [evalMonomial]
@[simp] theorem evalMonomial_single_inl {d : ℕ} (u : Freq d →₀ ℂ) (k : Freq d) (c : ℕ) :
    evalMonomial u (Finsupp.single (.inl k) c) = (u k) ^ c := by simp [evalMonomial]
@[simp] theorem evalMonomial_single_inr {d : ℕ} (u : Freq d →₀ ℂ) (k : Freq d) (c : ℕ) :
    evalMonomial u (Finsupp.single (.inr k) c) = (starRingEnd ℂ (u k)) ^ c := by
  simp [evalMonomial]

/-- Multiplicativity of `evalMonomial u` under monomial addition. -/
theorem evalMonomial_add {d : ℕ} (u : Freq d →₀ ℂ) (m₁ m₂ : FourierVar d →₀ ℕ) :
    evalMonomial u (m₁ + m₂) = evalMonomial u m₁ * evalMonomial u m₂ :=
  Finsupp.prod_add_index' (fun v ↦ by cases v <;> simp) (fun v _ _ ↦ by cases v <;> simp [pow_add])

/-- Evaluation of a formal Fourier series at a finitely-supported mode configuration `u`. -/
noncomputable def evalFinsupp {d : ℕ} (u : Freq d →₀ ℂ) (f : FourierSeries d) : ℂ :=
  ∑' m : FourierVar d →₀ ℕ, MvPowerSeries.coeff m f * evalMonomial u m

/-- Definitional equation for `evalFinsupp`. -/
theorem evalFinsupp_def {d : ℕ} (u : Freq d →₀ ℂ) (f : FourierSeries d) :
    evalFinsupp u f = ∑' m : FourierVar d →₀ ℕ, MvPowerSeries.coeff m f * evalMonomial u m := by
  rfl

/-- Finiteness of the active monomial support when evaluating a bounded-degree formal Fourier series
at a finitely-supported frequency profile `u`. -/
theorem finite_support_evalFinsupp {d : ℕ} (u : Freq d →₀ ℂ) {D : ℕ} {f : FourierSeries d}
    (hf : IsBoundedDeg D f) : Set.Finite (Function.support fun m : FourierVar d →₀ ℕ ↦
      MvPowerSeries.coeff m f * evalMonomial u m) := by
  classical
  let V : Finset (FourierVar d) := u.support.image Sum.inl ∪ u.support.image Sum.inr
  let M : Finset (FourierVar d →₀ ℕ) := (Fintype.piFinset fun _ : V ↦ Finset.range (D + 1)).image
    fun g ↦ ∑ x : V, Finsupp.single x.1 (g x)
  refine M.finite_toSet.subset fun m hm ↦ ?_
  rw [Function.mem_support] at hm
  have hsub : m.support ⊆ V := fun v hv ↦ by
    have hmv := Finsupp.mem_support_iff.mp hv
    cases v with
    | inl k => refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finsupp.mem_support_iff.mpr
        fun huk ↦ right_ne_zero_of_mul hm (Finset.prod_eq_zero hv (by simp [huk, zero_pow hmv])),
        rfl⟩)
    | inr k => refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finsupp.mem_support_iff.mpr
        fun huk ↦ right_ne_zero_of_mul hm (Finset.prod_eq_zero hv (by simp [huk, zero_pow hmv])),
        rfl⟩)
  have hdeg := (isBoundedDeg_iff _ _).mp hf m (left_ne_zero_of_mul hm)
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨fun x ↦ m x.1, ?_, ?_⟩)
  · rw [Fintype.mem_piFinset]; intro x; rw [Finset.mem_range]
    have hle : m x.1 ≤ monomialDeg m := apply_le_monomialDeg m x.1
    omega
  · ext v; simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
    by_cases hv : v ∈ V
    · rw [Finset.sum_eq_single ⟨v, hv⟩]
      · simp
      · exact fun b _ hne ↦ Finsupp.single_eq_of_ne fun h ↦ hne (Subtype.ext h.symm)
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun b _ ↦ Finsupp.single_eq_of_ne fun h ↦ hv (by rw [h]; exact b.2)]
      exact (Finsupp.notMem_support_iff.mp fun hms ↦ hv (hsub hms)).symm

@[simp] theorem evalFinsupp_zero {d : ℕ} (u : Freq d →₀ ℂ) : evalFinsupp u 0 = 0 := by
  simp [evalFinsupp_def]
/-- Scalar linearity of `evalFinsupp u`. -/
theorem evalFinsupp_smul {d : ℕ} (u : Freq d →₀ ℂ) (c : ℂ) (f : FourierSeries d) :
    evalFinsupp u (c • f) = c * evalFinsupp u f := by
  simp only [evalFinsupp_def, map_smul, smul_eq_mul, mul_assoc, tsum_mul_left]
/-- Negation linearity of `evalFinsupp u`. -/
theorem evalFinsupp_neg {d : ℕ} (u : Freq d →₀ ℂ) (f : FourierSeries d) :
    evalFinsupp u (-f) = -evalFinsupp u f := by simpa using evalFinsupp_smul u (-1 : ℂ) f
/-- Additivity of `evalFinsupp u` on bounded-degree formal Fourier series. -/
theorem evalFinsupp_add {d : ℕ} (u : Freq d →₀ ℂ) {D₁ D₂ : ℕ} {f g : FourierSeries d}
    (hf : IsBoundedDeg D₁ f) (hg : IsBoundedDeg D₂ g) :
    evalFinsupp u (f + g) = evalFinsupp u f + evalFinsupp u g := by
  simp only [evalFinsupp_def, map_add, add_mul]
  exact (summable_of_finite_support_complex (finite_support_evalFinsupp u hf)).tsum_add
    (summable_of_finite_support_complex (finite_support_evalFinsupp u hg))
/-- Subtractivity of `evalFinsupp u` on bounded-degree formal Fourier series. -/
theorem evalFinsupp_sub {d : ℕ} (u : Freq d →₀ ℂ) {D₁ D₂ : ℕ} {f g : FourierSeries d}
    (hf : IsBoundedDeg D₁ f) (hg : IsBoundedDeg D₂ g) :
    evalFinsupp u (f - g) = evalFinsupp u f - evalFinsupp u g := by
  rw [sub_eq_add_neg, evalFinsupp_add u hf (isBoundedDeg_neg hg), evalFinsupp_neg, sub_eq_add_neg]
/-- Finite-sum linearity of `evalFinsupp u` on bounded-degree formal Fourier series. -/
theorem evalFinsupp_sum {d : ℕ} (u : Freq d →₀ ℂ) {D : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → FourierSeries d) (hF : ∀ i ∈ s, IsBoundedDeg D (F i)) :
    evalFinsupp u (∑ i ∈ s, F i) = ∑ i ∈ s, evalFinsupp u (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, evalFinsupp_add u (hF a (Finset.mem_insert_self a s))
      (isBoundedDeg_sum s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Explicit evaluation of `nlsH0 d` at `u : Freq d →₀ ℂ`. -/
theorem evalFinsupp_nlsH0 {d : ℕ} (u : Freq d →₀ ℂ) : evalFinsupp u (nlsH0 d) =
    (Complex.I / 2) * ∑ k ∈ u.support, (freqNormSq k : ℂ) * (u k * starRingEnd ℂ (u k)) := by
  classical
  let q : Freq d → (FourierVar d →₀ ℕ) :=
    fun k ↦ Finsupp.single (.inl k) 1 + Finsupp.single (.inr k) 1
  rw [evalFinsupp_def, tsum_eq_sum (s := u.support.image q)]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ quad_monomial_inj h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [coeff_nlsH0_quad, evalMonomial_add, evalMonomial_single_inl,
      evalMonomial_single_inr, pow_one]; ring
  · intro m hm
    by_cases h0 : MvPowerSeries.coeff m (nlsH0 d) = 0
    · simp [h0]
    · rw [coeff_nlsH0] at h0
      obtain ⟨k, hk⟩ : ∃ k, (if m = q k then (Complex.I / 2) * (freqNormSq k : ℂ) else 0) ≠ 0 := by
        by_contra! hall; exact h0 (by simp [q, hall])
      split_ifs at hk with heq
      · subst heq
        have huk0 : u k = 0 :=
          Finsupp.notMem_support_iff.mp fun h ↦ hm (Finset.mem_image.mpr ⟨k, h, rfl⟩)
        simp [q, evalMonomial_add, huk0]
      · exact absurd rfl hk

/-- Explicit evaluation of `nlsH1 d` at `u : Freq d →₀ ℂ` as the momentum-conserving four-wave
quartic sum. -/
theorem evalFinsupp_nlsH1 {d : ℕ} (u : Freq d →₀ ℂ) : evalFinsupp u (nlsH1 d) =
    (Complex.I / 4) * ∑ ks ∈ Fintype.piFinset (fun _ : Fin 4 ↦ u.support),
      if ks 0 - ks 1 + ks 2 - ks 3 = 0 then
        u (ks 0) * starRingEnd ℂ (u (ks 1)) * u (ks 2) * starRingEnd ℂ (u (ks 3)) else 0 := by
  classical
  let K : Finset (Fin 4 → Freq d) := Fintype.piFinset fun _ : Fin 4 ↦ u.support
  have hev_q : ∀ ks : Fin 4 → Freq d, evalMonomial u (quarticMonomial ks) =
      u (ks 0) * starRingEnd ℂ (u (ks 1)) * u (ks 2) * starRingEnd ℂ (u (ks 3)) := fun ks ↦ by
    simp only [quarticMonomial, evalMonomial_add, evalMonomial_single_inl,
      evalMonomial_single_inr, pow_one]
  have hmemK : ∀ ks : Fin 4 → Freq d, evalMonomial u (quarticMonomial ks) ≠ 0 → ks ∈ K := by
    intro ks hne; rw [hev_q] at hne; rw [Fintype.mem_piFinset]; intro i
    fin_cases i <;> simp_all
  have hterm : ∀ m : FourierVar d →₀ ℕ, MvPowerSeries.coeff m (nlsH1 d) * evalMonomial u m =
      ∑ ks ∈ K, if m = quarticMonomial ks ∧ ks 0 - ks 1 + ks 2 - ks 3 = 0 then
        (Complex.I / 4) * evalMonomial u (quarticMonomial ks) else 0 := fun m ↦ by
    by_cases hev : evalMonomial u m = 0
    · simp only [hev, mul_zero]; symm; refine Finset.sum_eq_zero fun ks _ ↦ ?_
      by_cases h : m = quarticMonomial ks ∧ ks 0 - ks 1 + ks 2 - ks 3 = 0
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc, ← h.1, hev, mul_zero]
      · exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h
    · rw [coeff_nlsH1]; simp_rw [coeff_quarticX]
      rw [tsum_eq_sum (s := K) (fun ks hks ↦ ite_eq_right_iff.mpr fun _ ↦
        ite_eq_right_iff.mpr fun hm' ↦ absurd (hmemK ks (by rwa [← hm'])) hks)]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ks _ ↦ ?_
      by_cases hmom : ks 0 - ks 1 + ks 2 - ks 3 = 0 <;>
        by_cases hm' : m = quarticMonomial ks <;> simp [hmom, hm']
  rw [evalFinsupp_def, tsum_eq_sum (s := K.image quarticMonomial)]
  · simp_rw [hterm]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ks hks ↦ ?_
    rw [Finset.sum_eq_single (quarticMonomial ks)]
    · by_cases hmom : ks 0 - ks 1 + ks 2 - ks 3 = 0 <;> simp [hmom, hev_q]
    · exact fun m _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne
    · exact fun h ↦ absurd (Finset.mem_image.mpr ⟨ks, hks, rfl⟩) h
  · intro m hm; rw [hterm]; refine Finset.sum_eq_zero fun ks hks ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (h.1 ▸ Finset.mem_image.mpr ⟨ks, hks, rfl⟩) hm

/-- Formal Hamiltonian vector field component `∂_{ū_k} H` for mode `u_k`. -/
noncomputable def nlsVectorFieldU {d : ℕ} (k : Freq d) (H : FourierSeries d) : FourierSeries d :=
  MvPowerSeries.pderiv (R := ℂ) (.inr k) H

/-- Formal Hamiltonian vector field component `-∂_{u_k} H` for conjugate mode `ū_k`. -/
noncomputable def nlsVectorFieldBarU {d : ℕ} (k : Freq d) (H : FourierSeries d) :
    FourierSeries d := -MvPowerSeries.pderiv (R := ℂ) (.inl k) H

@[simp] theorem nlsVectorFieldU_def {d : ℕ} (k : Freq d) (H : FourierSeries d) :
    nlsVectorFieldU k H = MvPowerSeries.pderiv (R := ℂ) (.inr k) H := by rfl
@[simp] theorem nlsVectorFieldBarU_def {d : ℕ} (k : Freq d) (H : FourierSeries d) :
    nlsVectorFieldBarU k H = -MvPowerSeries.pderiv (R := ℂ) (.inl k) H := by rfl

/-- Formal Hamilton equation predicate along a curve of finitely supported Fourier amplitudes. -/
def SatisfiesFormalHamiltonEq {d : ℕ} (H : FourierSeries d) (u : ℝ → Freq d →₀ ℂ) : Prop :=
  ∀ (t : ℝ) (k : Freq d),
    HasDerivAt (fun s ↦ u s k) (evalFinsupp (u t) (nlsVectorFieldU k H)) t ∧
      HasDerivAt (fun s ↦ starRingEnd ℂ (u s k)) (evalFinsupp (u t) (nlsVectorFieldBarU k H)) t

@[simp] theorem satisfiesFormalHamiltonEq_iff {d : ℕ} (H : FourierSeries d)
    (u : ℝ → Freq d →₀ ℂ) : SatisfiesFormalHamiltonEq H u ↔ ∀ (t : ℝ) (k : Freq d),
      HasDerivAt (fun s ↦ u s k) (evalFinsupp (u t) (nlsVectorFieldU k H)) t ∧
        HasDerivAt (fun s ↦ starRingEnd ℂ (u s k))
          (evalFinsupp (u t) (nlsVectorFieldBarU k H)) t := by rfl

private noncomputable def monomialCharge {d : ℕ} : (FourierVar d →₀ ℕ) →+ ℤ :=
  Finsupp.liftAddHom fun
    | .inl _ => { toFun := fun c ↦ (c : ℤ), map_zero' := by simp,
                  map_add' := fun _ _ ↦ by push_cast; rfl }
    | .inr _ => { toFun := fun c ↦ -(c : ℤ), map_zero' := by simp,
                  map_add' := fun _ _ ↦ by push_cast; omega }

private lemma monomialCharge_single_inl {d : ℕ} (k : Freq d) (c : ℕ) :
    monomialCharge (Finsupp.single (.inl k) c) = (c : ℤ) := by simp [monomialCharge]
private lemma monomialCharge_single_inr {d : ℕ} (k : Freq d) (c : ℕ) :
    monomialCharge (Finsupp.single (.inr k) c) = -(c : ℤ) := by simp [monomialCharge]

private lemma monomialCharge_nlsH1 {d : ℕ} {m : FourierVar d →₀ ℕ}
    (hm : MvPowerSeries.coeff m (nlsH1 d) ≠ 0) : monomialCharge m = 0 := by
  rw [coeff_nlsH1] at hm; simp_rw [coeff_quarticX] at hm
  obtain ⟨ks, hks⟩ : ∃ ks, (if ks 0 - ks 1 + ks 2 - ks 3 = 0 then
      if m = quarticMonomial ks then Complex.I / 4 else 0 else 0) ≠ 0 := by
    by_contra! h; exact hm (by simp [h])
  split_ifs at hks with _ hq
  · subst hq; simp [quarticMonomial, monomialCharge_single_inl, monomialCharge_single_inr]
  all_goals exact absurd rfl hks

/-- Single-mode plane waves `u(t) = A e^{(i/2)(|k₀|² + ‖A‖²) t} δ_{k₀}` satisfy the full
nonlinear cubic NLS Hamilton equations for `nlsHamiltonian d`. -/
theorem nlsHamiltonian_planeWave_solves_hamilton_eq {d : ℕ} (k₀ : Freq d) (A : ℂ) :
    SatisfiesFormalHamiltonEq (nlsHamiltonian d) (fun t ↦
      Finsupp.single k₀ (A * Complex.exp ((Complex.I / 2) *
        ((freqNormSq k₀ : ℂ) + (‖A‖ ^ 2 : ℝ)) * (t : ℂ)))) := by
  classical
  set ω₀ : ℂ := (Complex.I / 2) * ((freqNormSq k₀ : ℂ) + (‖A‖ ^ 2 : ℝ))
  let u : ℝ → Freq d →₀ ℂ := fun t ↦ Finsupp.single k₀ (A * Complex.exp (ω₀ * (t : ℂ)))
  intro t k
  have hm_eq : ∀ {m : FourierVar d →₀ ℕ}, evalMonomial (u t) m ≠ 0 →
      m = Finsupp.single (.inl k₀) (m (.inl k₀)) + Finsupp.single (.inr k₀) (m (.inr k₀)) := by
    intro m hm; ext v; cases v with
    | inl j =>
      by_cases hj : j = k₀
      · subst hj; simp
      · simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, Ne.symm hj,
          reduceCtorEq, ↓reduceIte, add_zero]
        by_contra hmj; exact hm (Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hmj)
          (by simp [u, Finsupp.single_eq_of_ne hj, zero_pow hmj]))
    | inr j =>
      by_cases hj : j = k₀
      · subst hj; simp
      · simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inr.injEq, Ne.symm hj,
          reduceCtorEq, ↓reduceIte, add_zero]
        by_contra hmj; exact hm (Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hmj)
          (by simp [u, Finsupp.single_eq_of_ne hj, zero_pow hmj]))
  have hdeg_pderiv : ∀ (v : FourierVar d) {D : ℕ} {f : FourierSeries d},
      IsHomogeneousOfDeg (D + 1) f → IsBoundedDeg D (MvPowerSeries.pderiv (R := ℂ) v f) := by
    intro v D f hf; rw [isBoundedDeg_iff]; intro m hm; rw [MvPowerSeries.coeff_pderiv] at hm
    have hd := (isHomogeneousOfDeg_iff _ _).mp hf _ (left_ne_zero_of_mul hm)
    rw [map_add, monomialDeg_single] at hd; omega
  let q₀ : FourierVar d →₀ ℕ := Finsupp.single (.inl k₀) 2 + Finsupp.single (.inr k₀) 2
  have hq₀_eq : q₀ = quarticMonomial (fun _ ↦ k₀) := by
    ext v; simp only [q₀, quarticMonomial, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hcoeff_q₀ : MvPowerSeries.coeff q₀ (nlsH1 d) = Complex.I / 4 := by
    rw [coeff_nlsH1]; simp_rw [coeff_quarticX]; rw [tsum_eq_single (fun _ ↦ k₀)]
    · simp [hq₀_eq]
    · intro ks hks
      refine ite_eq_right_iff.mpr fun _ ↦ ite_eq_right_iff.mpr fun hq ↦ absurd ?_ hks
      ext i j; fin_cases i
      · have h := DFunLike.congr_fun hq (.inl (ks 0))
        simp only [q₀, quarticMonomial, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_apply, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero] at h
        split_ifs at h with hk <;> exact congrFun hk.symm j
      · have h := DFunLike.congr_fun hq (.inr (ks 1))
        simp only [q₀, quarticMonomial, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_apply, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_add] at h
        split_ifs at h with hk <;> exact congrFun hk.symm j
      · have h := DFunLike.congr_fun hq (.inl (ks 2))
        simp only [q₀, quarticMonomial, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_apply, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero] at h
        split_ifs at h with hk <;> exact congrFun hk.symm j
      · have h := DFunLike.congr_fun hq (.inr (ks 3))
        simp only [q₀, quarticMonomial, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_apply, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_add] at h
        split_ifs at h with hk <;> exact congrFun hk.symm j
  have hactive_inr : ∀ {m : FourierVar d →₀ ℕ}, evalMonomial (u t) m ≠ 0 →
      MvPowerSeries.coeff (m + Finsupp.single (.inr k) 1) (nlsH1 d) ≠ 0 →
      k = k₀ ∧ m = Finsupp.single (.inl k₀) 2 + Finsupp.single (.inr k₀) 1 := by
    intro m hev hnz
    have hm' := hm_eq hev
    have hd := (isHomogeneousOfDeg_iff _ _).mp (isHomogeneousOfDeg_nlsH1 d) _ hnz
    have hc := monomialCharge_nlsH1 hnz
    have hmom := (isMomentumConserving_iff _).mp (isMomentumConserving_nlsH1 d) _ hnz
    rw [hm'] at hd hc hmom
    simp only [map_add, monomialDeg_single] at hd
    simp only [map_add, monomialCharge_single_inl, monomialCharge_single_inr, Nat.cast_one] at hc
    have hab : m (.inl k₀) = 2 ∧ m (.inr k₀) = 1 := by omega
    rw [hab.1, hab.2] at hm' hmom
    refine ⟨?_, hm'⟩
    ext i; have hi := congrFun hmom i
    simp only [map_add, netMomentum_single_inl, netMomentum_single_inr, Nat.cast_ofNat,
      Nat.cast_one, one_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hi; omega
  have hactive_inl : ∀ {m : FourierVar d →₀ ℕ}, evalMonomial (u t) m ≠ 0 →
      MvPowerSeries.coeff (m + Finsupp.single (.inl k) 1) (nlsH1 d) ≠ 0 →
      k = k₀ ∧ m = Finsupp.single (.inl k₀) 1 + Finsupp.single (.inr k₀) 2 := by
    intro m hev hnz
    have hm' := hm_eq hev
    have hd := (isHomogeneousOfDeg_iff _ _).mp (isHomogeneousOfDeg_nlsH1 d) _ hnz
    have hc := monomialCharge_nlsH1 hnz
    have hmom := (isMomentumConserving_iff _).mp (isMomentumConserving_nlsH1 d) _ hnz
    rw [hm'] at hd hc hmom
    simp only [map_add, monomialDeg_single] at hd
    simp only [map_add, monomialCharge_single_inl, monomialCharge_single_inr, Nat.cast_one] at hc
    have hab : m (.inl k₀) = 1 ∧ m (.inr k₀) = 2 := by omega
    rw [hab.1, hab.2] at hm' hmom
    refine ⟨?_, hm'⟩
    ext i; have hi := congrFun hmom i
    simp only [map_add, netMomentum_single_inl, netMomentum_single_inr, Nat.cast_ofNat,
      Nat.cast_one, one_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hi; omega
  have hnorm_ut : u t k₀ * starRingEnd ℂ (u t k₀) = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm_exp : ‖Complex.exp (ω₀ * (t : ℂ))‖ = 1 := by
      rw [show ω₀ * (t : ℂ) = ((((freqNormSq k₀ : ℝ) + ‖A‖ ^ 2) / 2 * t : ℝ) : ℂ) * Complex.I by
        simp only [ω₀]; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [Complex.mul_conj', Finsupp.single_eq_same, norm_mul, hnorm_exp, mul_one]; push_cast; rfl
  have hevU : evalFinsupp (u t) (nlsVectorFieldU k (nlsHamiltonian d)) = ω₀ * u t k := by
    rw [nlsVectorFieldU_def, nlsHamiltonian_def, Derivation.map_add,
      evalFinsupp_add (u t) (hdeg_pderiv _ (isHomogeneousOfDeg_nlsH0 d))
        (hdeg_pderiv _ (isHomogeneousOfDeg_nlsH1 d))]
    have h0 : evalFinsupp (u t) (MvPowerSeries.pderiv (R := ℂ) (.inr k) (nlsH0 d)) =
        (Complex.I / 2) * (freqNormSq k : ℂ) * u t k := by
      rw [pderiv_inr_nlsH0, evalFinsupp_def, tsum_eq_single (Finsupp.single (.inl k) 1)]
      · simp
      · exact fun m hm ↦ by rw [MvPowerSeries.coeff_monomial_ne hm, zero_mul]
    have h1 : evalFinsupp (u t) (MvPowerSeries.pderiv (R := ℂ) (.inr k) (nlsH1 d)) =
        (Complex.I / 2) * ((‖A‖ ^ 2 : ℝ) : ℂ) * u t k := by
      by_cases hkk : k = k₀
      · subst hkk
        let mU : FourierVar d →₀ ℕ := Finsupp.single (.inl k) 2 + Finsupp.single (.inr k) 1
        rw [evalFinsupp_def, tsum_eq_single mU]
        · rw [MvPowerSeries.coeff_pderiv, show mU + Finsupp.single (.inr k) 1 = q₀ by
            ext v; simp [mU, q₀, Finsupp.single_apply]; split_ifs <;> omega,
            hcoeff_q₀, show mU (.inr k) = 1 by simp [mU] ]
          simp only [mU, evalMonomial_add, evalMonomial_single_inl, evalMonomial_single_inr,
            pow_one]
          rw [show (u t k) ^ 2 * starRingEnd ℂ (u t k) = u t k * (u t k * starRingEnd ℂ (u t k))
            by ring, hnorm_ut]; push_cast; ring
        · intro m hm
          by_cases hev : evalMonomial (u t) m = 0
          · simp [hev]
          · rw [MvPowerSeries.coeff_pderiv]
            by_cases hnz : MvPowerSeries.coeff (m + Finsupp.single (.inr k) 1) (nlsH1 d) = 0
            · simp [hnz]
            · exact absurd (hactive_inr hev hnz).2 hm
      · rw [evalFinsupp_def, show u t k = 0 from Finsupp.single_eq_of_ne hkk, mul_zero]
        have hz : ∀ m, MvPowerSeries.coeff m (MvPowerSeries.pderiv (R := ℂ) (.inr k) (nlsH1 d)) *
            evalMonomial (u t) m = 0 := fun m ↦ by
          by_cases hev : evalMonomial (u t) m = 0
          · simp [hev]
          · rw [MvPowerSeries.coeff_pderiv]
            by_cases hnz : MvPowerSeries.coeff (m + Finsupp.single (.inr k) 1) (nlsH1 d) = 0
            · simp [hnz]
            · exact absurd (hactive_inr hev hnz).1 hkk
        simp_rw [hz]; exact tsum_zero
    rw [h0, h1]
    by_cases hkk : k = k₀
    · subst hkk; simp only [ω₀]; ring
    · simp [u, Finsupp.single_eq_of_ne hkk]
  have hevBar : evalFinsupp (u t) (nlsVectorFieldBarU k (nlsHamiltonian d)) =
      -ω₀ * starRingEnd ℂ (u t k) := by
    rw [nlsVectorFieldBarU_def, evalFinsupp_neg, nlsHamiltonian_def, Derivation.map_add,
      evalFinsupp_add (u t) (hdeg_pderiv _ (isHomogeneousOfDeg_nlsH0 d))
        (hdeg_pderiv _ (isHomogeneousOfDeg_nlsH1 d))]
    have h0 : evalFinsupp (u t) (MvPowerSeries.pderiv (R := ℂ) (.inl k) (nlsH0 d)) =
        (Complex.I / 2) * (freqNormSq k : ℂ) * starRingEnd ℂ (u t k) := by
      rw [pderiv_inl_nlsH0, evalFinsupp_def, tsum_eq_single (Finsupp.single (.inr k) 1)]
      · simp
      · exact fun m hm ↦ by rw [MvPowerSeries.coeff_monomial_ne hm, zero_mul]
    have h1 : evalFinsupp (u t) (MvPowerSeries.pderiv (R := ℂ) (.inl k) (nlsH1 d)) =
        (Complex.I / 2) * ((‖A‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (u t k) := by
      by_cases hkk : k = k₀
      · subst hkk
        let mB : FourierVar d →₀ ℕ := Finsupp.single (.inl k) 1 + Finsupp.single (.inr k) 2
        rw [evalFinsupp_def, tsum_eq_single mB]
        · rw [MvPowerSeries.coeff_pderiv, show mB + Finsupp.single (.inl k) 1 = q₀ by
            ext v; simp [mB, q₀, Finsupp.single_apply]; split_ifs <;> omega,
            hcoeff_q₀, show mB (.inl k) = 1 by simp [mB] ]
          simp only [mB, evalMonomial_add, evalMonomial_single_inl, evalMonomial_single_inr,
            pow_one]
          rw [show u t k * (starRingEnd ℂ (u t k)) ^ 2 =
            (u t k * starRingEnd ℂ (u t k)) * starRingEnd ℂ (u t k) by ring, hnorm_ut]
          push_cast; ring
        · intro m hm
          by_cases hev : evalMonomial (u t) m = 0
          · simp [hev]
          · rw [MvPowerSeries.coeff_pderiv]
            by_cases hnz : MvPowerSeries.coeff (m + Finsupp.single (.inl k) 1) (nlsH1 d) = 0
            · simp [hnz]
            · exact absurd (hactive_inl hev hnz).2 hm
      · rw [evalFinsupp_def, show u t k = 0 from Finsupp.single_eq_of_ne hkk, map_zero, mul_zero]
        have hz : ∀ m, MvPowerSeries.coeff m (MvPowerSeries.pderiv (R := ℂ) (.inl k) (nlsH1 d)) *
            evalMonomial (u t) m = 0 := fun m ↦ by
          by_cases hev : evalMonomial (u t) m = 0
          · simp [hev]
          · rw [MvPowerSeries.coeff_pderiv]
            by_cases hnz : MvPowerSeries.coeff (m + Finsupp.single (.inl k) 1) (nlsH1 d) = 0
            · simp [hnz]
            · exact absurd (hactive_inl hev hnz).1 hkk
        simp_rw [hz]; exact tsum_zero
    rw [h0, h1]
    by_cases hkk : k = k₀
    · subst hkk; simp only [ω₀]; ring
    · simp [u, Finsupp.single_eq_of_ne hkk]
  have hdU : HasDerivAt (fun s ↦ u s k) (ω₀ * u t k) t := by
    by_cases hkk : k = k₀
    · subst hkk
      have hlin : HasDerivAt (fun s : ℝ ↦ ω₀ * (s : ℂ)) ω₀ t := by
        simpa using (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_mul ω₀
      convert hlin.cexp.const_mul A using 1
      · ext s; simp [u]
      · simp [u]; ring
    · convert hasDerivAt_const t (0 : ℂ) using 1
      · ext s; exact Finsupp.single_eq_of_ne hkk
      · rw [Finsupp.single_eq_of_ne hkk, mul_zero]
  have hdBar : HasDerivAt (fun s ↦ starRingEnd ℂ (u s k)) (-ω₀ * starRingEnd ℂ (u t k)) t := by
    convert Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdU using 1
    · rfl
    · dsimp only [ω₀]; simp [Complex.conj_ofReal, map_ofNat]; ring
  rw [hevU, hevBar]; exact ⟨hdU, hdBar⟩

end Papers.arxiv_2505_04547

end
