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

public import PaperLib.Analysis.Fourier.CosineSeries

import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Continuous Spectral Isovelocity Helmholtz Operators and One-Way Propagator

This module formalizes the continuous spectral Helmholtz operators $\hat{L}_j$, their bounded
inverses $\hat{L}_j^{-1}$ on $L^2$, and the continuous $L^2(0, H)$ isovelocity one-way Helmholtz
propagator $\exp(i h \sqrt{\partial_z^2 + k_0^2})$ in the Dirichlet sine basis, appearing in the
spectral split-step Padé (SSSP) method (`paper.tex`, Section 2,
Section 3, and Subsection 3.1). All proofs use only standard Lean axioms.

## Main declarations (`namespace Papers.«arxiv-2511.03343»`)

* **Hilbert-basis diagonal multipliers**: `coordCLM`, `hilbertDiagOp`, `hilbertDiagOp_basis`,
  `hilbertDiagOp_repr`, `norm_hilbertDiagOp_le`, `hilbertDiagOp_comp`, `hilbertDiagOp_one`,
  `hilbertDiagOp_comp_inv_eq_id`, `hilbertDiagOp_inv_comp_eq_id`.
* **Spectral Helmholtz symbols**: `periodicSymbol`, `dirichletSymbol`, `neumannSymbol`,
  `*_ne_zero_of_im_ne_zero`, `*_ne_zero_of_re_nonpos`, `exists_bound_inv_*Symbol`.
* **Continuous $L^2$ Hilbert bases and inverse operators**: `periodicModeFun`,
  `periodicHelmholtzInv`, `dirichletSineModeFun`, `dirichletSineBasis`, `dirichletHelmholtzInv`,
  `neumannCosineWeight`, `neumannCosineModeFun`, `neumannCosineBasis`, `neumannHelmholtzInv`.
* **Continuous $L^2(0, H)$ isovelocity one-way propagator** (Section 2, Eq. (4)):
  `dirichletModeWavenumber`, `dirichletModeWavenumber_sq_add`, `dirichletModeWavenumber_im_nonneg`,
  `norm_exp_I_mul_dirichletModeWavenumber_le_one`, `dirichletPropagator`,
  `dirichletPropagator_repr`, `dirichletPropagator_basis`, `norm_dirichletPropagator_le_one`,
  `dirichletPropagator_zero`, `dirichletPropagator_add`,
  `norm_dirichletPropagator_basis_propagating`.
* **Witnesses**: `isovel_nonresonance_witness_I`, `symbol_resonance_witness`.

## Source correspondence & errata (`arXiv:2511.03343v1`)

Corresponds to Section 2 Eq. (4), Section 3 Eqs. (7)–(10b) (`\label{eq:1dHelmholtz}`,
`\label{eq:inverse_isovel}`), and Subsection 3.1 Eqs. (13)–(15) (`Boundary Conditions`). In
`paper.tex`, the isovelocity display after `\label{eq:1dHelmholtz}` prints
`\tilde b_j \delta k^2(z)` in place of `\tilde b_j \partial_z^2`, and Eqs. (9)–(10b) omit
`\tilde{b}_j`; we formalize `1 + \tilde{b}_j \partial_z^2` and include `bTilde` in
`periodicSymbol` and `periodicHelmholtzInv`.
-/

public section

namespace Papers.arxiv_2511_03343

open MeasureTheory Set AddCircle
open scoped BigOperators InnerProductSpace ComplexConjugate Real ENNReal lp

/-! ### 1. Bounded Diagonal Multipliers on Complex Hilbert Bases -/

section HilbertDiagOp

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Coordinatewise bounded multiplier on `ℓ²(ι, ℂ)` induced by a uniformly bounded symbol
`μ : ι → ℂ`. -/
noncomputable def coordCLM (μ : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hμ : ∀ i, ‖μ i‖ ≤ C) :
    ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) :=
  let L : ℓ²(ι, ℂ) →ₗ[ℂ] ℓ²(ι, ℂ) :=
    { toFun := fun x ↦ ⟨fun i ↦ μ i * x i,
        (lp.memℓp x).norm.const_mul C |>.mono fun i ↦ by
          simpa only [norm_mul] using mul_le_mul_of_nonneg_right (hμ i) (norm_nonneg (x i))⟩
      map_add' := fun x y ↦ by ext i; exact mul_add (μ i) (x i) (y i)
      map_smul' := fun c x ↦ by ext i; exact mul_left_comm (μ i) c (x i) }
  L.mkContinuous C fun x ↦ by
    have hmono : ‖L x‖ ≤ ‖C • lp.toNorm x‖ := by
      refine lp.norm_mono (by norm_num) fun i ↦ ?_
      have hle : ‖L x i‖ ≤ C * ‖x i‖ := by
        change ‖μ i * x i‖ ≤ C * ‖x i‖
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hμ i) (norm_nonneg _)
      exact hle.trans (Real.le_norm_self (C * ‖x i‖))
    calc ‖L x‖ ≤ ‖C • lp.toNorm x‖ := hmono
      _ ≤ ‖C‖ * ‖lp.toNorm x‖ := norm_smul_le C (lp.toNorm x)
      _ = C * ‖x‖ := by rw [Real.norm_of_nonneg hC, lp.norm_toNorm]

theorem coordCLM_def (μ : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hμ : ∀ i, ‖μ i‖ ≤ C) (x : ℓ²(ι, ℂ)) :
    (coordCLM μ C hC hμ x : ∀ _i, ℂ) = fun i ↦ μ i * x i := by rfl

@[simp, grind =] theorem coordCLM_apply (μ : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hμ : ∀ i, ‖μ i‖ ≤ C)
    (x : ℓ²(ι, ℂ)) (i : ι) : coordCLM μ C hC hμ x i = μ i * x i := by rfl

/-- Operator norm bound `‖coordCLM μ C hC hμ‖ ≤ C`. -/
theorem norm_coordCLM_le (μ : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hμ : ∀ i, ‖μ i‖ ≤ C) :
    ‖coordCLM μ C hC hμ‖ ≤ C := by rw [coordCLM]; exact LinearMap.mkContinuous_norm_le _ hC _

/-- Bounded diagonal operator on `H` relative to `b : HilbertBasis ι ℂ H` and uniformly bounded
`μ : ι → ℂ`, defined via `b.repr.symm ∘L coordCLM μ C hC hμ ∘L b.repr`. -/
noncomputable def hilbertDiagOp (b : HilbertBasis ι ℂ H) (μ : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hμ : ∀ i, ‖μ i‖ ≤ C) : H →L[ℂ] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (coordCLM μ C hC hμ ∘L b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem hilbertDiagOp_def (b : HilbertBasis ι ℂ H) (μ : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hμ : ∀ i, ‖μ i‖ ≤ C) : hilbertDiagOp b μ C hC hμ =
      b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (coordCLM μ C hC hμ ∘L b.repr.toContinuousLinearEquiv.toContinuousLinearMap) := by rfl

@[simp, grind =] theorem hilbertDiagOp_repr (b : HilbertBasis ι ℂ H) (μ : ι → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hμ : ∀ i, ‖μ i‖ ≤ C) (u : H) (i : ι) :
    b.repr (hilbertDiagOp b μ C hC hμ u) i = μ i * b.repr u i := by
  simp only [hilbertDiagOp_def, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.apply_symm_apply, coordCLM_apply]

@[simp, grind =] theorem hilbertDiagOp_basis (b : HilbertBasis ι ℂ H) (μ : ι → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hμ : ∀ i, ‖μ i‖ ≤ C) (i : ι) : hilbertDiagOp b μ C hC hμ (b i) = μ i • b i := by
  classical
  apply b.repr.injective; ext j
  simp only [hilbertDiagOp_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    b.repr_self, lp.single_apply, Pi.single_apply]
  by_cases h : j = i <;> simp [h]

/-- Operator norm bound `‖hilbertDiagOp b μ C hC hμ‖ ≤ C`. -/
theorem norm_hilbertDiagOp_le (b : HilbertBasis ι ℂ H) (μ : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hμ : ∀ i, ‖μ i‖ ≤ C) : ‖hilbertDiagOp b μ C hC hμ‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  calc ‖hilbertDiagOp b μ C hC hμ u‖ = ‖coordCLM μ C hC hμ (b.repr u)‖ := by
        rw [hilbertDiagOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
        exact b.repr.symm.norm_map _
    _ ≤ ‖coordCLM μ C hC hμ‖ * ‖b.repr u‖ := (coordCLM μ C hC hμ).le_opNorm _
    _ ≤ C * ‖u‖ := by
        rw [b.repr.norm_map]; exact mul_le_mul_of_nonneg_right (norm_coordCLM_le μ C hC hμ)
          (norm_nonneg u)

/-- Composition of diagonal operators multiplies their eigenvalue symbols pointwise. -/
theorem hilbertDiagOp_comp (b : HilbertBasis ι ℂ H) (μ ν : ι → ℂ) (C₁ C₂ : ℝ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hμ : ∀ i, ‖μ i‖ ≤ C₁) (hν : ∀ i, ‖ν i‖ ≤ C₂)
    (hμν : ∀ i, ‖μ i * ν i‖ ≤ C₁ * C₂ := fun i ↦
      (norm_mul_le (μ i) (ν i)).trans (mul_le_mul (hμ i) (hν i) (norm_nonneg _) hC₁)) :
    (hilbertDiagOp b μ C₁ hC₁ hμ).comp (hilbertDiagOp b ν C₂ hC₂ hν) =
      hilbertDiagOp b (fun i ↦ μ i * ν i) (C₁ * C₂) (mul_nonneg hC₁ hC₂) hμν := by
  ext u; apply b.repr.injective; ext i; simp [mul_assoc]

/-- The constant-one multiplier defines the identity operator on `H`. -/
@[simp] theorem hilbertDiagOp_one (b : HilbertBasis ι ℂ H) (C : ℝ) (hC : 0 ≤ C)
    (h1 : ∀ _i, ‖(1 : ℂ)‖ ≤ C) :
    hilbertDiagOp b (fun _ ↦ 1) C hC h1 = ContinuousLinearMap.id ℂ H := by
  ext u; apply b.repr.injective; ext i; simp

/-- Right-inverse composition law for nonvanishing bounded diagonal operators and their
pointwise-reciprocal diagonal operators. -/
theorem hilbertDiagOp_comp_inv_eq_id (b : HilbertBasis ι ℂ H) {μ : ι → ℂ} (hμ_ne : ∀ i, μ i ≠ 0)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hμ : ∀ i, ‖μ i‖ ≤ C₁)
    (hinv : ∀ i, ‖(μ i)⁻¹‖ ≤ C₂) :
    (hilbertDiagOp b μ C₁ hC₁ hμ).comp (hilbertDiagOp b (fun i ↦ (μ i)⁻¹) C₂ hC₂ hinv) =
      ContinuousLinearMap.id ℂ H := by
  ext u; apply b.repr.injective; ext i; simp [← mul_assoc, mul_inv_cancel₀ (hμ_ne i)]

/-- Left-inverse composition law for nonvanishing bounded diagonal operators and their
pointwise-reciprocal diagonal operators. -/
theorem hilbertDiagOp_inv_comp_eq_id (b : HilbertBasis ι ℂ H) {μ : ι → ℂ} (hμ_ne : ∀ i, μ i ≠ 0)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hμ : ∀ i, ‖μ i‖ ≤ C₁)
    (hinv : ∀ i, ‖(μ i)⁻¹‖ ≤ C₂) :
    (hilbertDiagOp b (fun i ↦ (μ i)⁻¹) C₂ hC₂ hinv).comp (hilbertDiagOp b μ C₁ hC₁ hμ) =
      ContinuousLinearMap.id ℂ H := by
  ext u; apply b.repr.injective; ext i; simp [← mul_assoc, inv_mul_cancel₀ (hμ_ne i)]
end HilbertDiagOp

/-! ### 2. Spectral Helmholtz Symbols and Non-Resonance Criteria -/

section Symbols

private lemma one_sub_mul_ofReal_sq_ne_zero_of_im_ne_zero (bTilde : ℂ) (hb : bTilde.im ≠ 0)
    (ξ : ℝ) : 1 - bTilde * ((ξ : ℂ) ^ 2) ≠ 0 := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · intro h0
    have him := congrArg Complex.im h0
    rw [← Complex.ofReal_pow] at him
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, zero_sub, Complex.zero_im, neg_eq_zero] at him
    exact (mul_eq_zero.mp him).elim hb (fun h ↦ hξ (sq_eq_zero_iff.mp h))

private lemma one_sub_mul_ofReal_sq_ne_zero_of_re_nonpos (bTilde : ℂ) (hb : bTilde.re ≤ 0)
    (ξ : ℝ) : 1 - bTilde * ((ξ : ℂ) ^ 2) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  rw [← Complex.ofReal_pow] at hre
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
  linarith [mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg ξ)]

private lemma norm_one_sub_mul_ofReal_sq_ge_one (bTilde : ℂ) {ξ : ℝ}
    (hξ : 2 ≤ ‖bTilde‖ * ξ ^ 2) : 1 ≤ ‖1 - bTilde * ((ξ : ℂ) ^ 2)‖ := by
  have hnorm_prod : ‖bTilde * ((ξ : ℂ) ^ 2)‖ = ‖bTilde‖ * ξ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrev := norm_sub_norm_le (bTilde * ((ξ : ℂ) ^ 2)) 1
  rw [norm_one, norm_sub_rev] at hrev; linarith

private lemma exists_pos_le_fin_range {f : ℕ → ℝ} (hf : ∀ m, 0 < f m) (N : ℕ) :
    ∃ c > 0, ∀ m < N, c ≤ f m := by
  induction N with
  | zero => exact ⟨1, one_pos, fun m hm ↦ (Nat.not_lt_zero m hm).elim⟩
  | succ N ih =>
    obtain ⟨c, hc, hle⟩ := ih
    refine ⟨min c (f N), lt_min hc (hf N), fun m hm ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | rfl
    · exact (min_le_left _ _).trans (hle m hm')
    · exact min_le_right _ _

private lemma exists_lower_bound_of_linear_freq {α : ℝ} (hα : 0 < α) (bTilde : ℂ)
    {sym : ℕ → ℂ} (hsym : ∀ m, sym m = 1 - bTilde * (((m : ℝ) * α : ℝ) : ℂ) ^ 2)
    (hne : ∀ m, sym m ≠ 0) : ∃ c > 0, ∀ m, c ≤ ‖sym m‖ := by
  by_cases hb0 : bTilde = 0
  · exact ⟨1, one_pos, fun m ↦ by simp [hsym m, hb0]⟩
  · have hbnorm : 0 < ‖bTilde‖ := norm_pos_iff.mpr hb0
    obtain ⟨N, hN⟩ := exists_nat_ge (Real.sqrt (2 / ‖bTilde‖) / α)
    obtain ⟨c, hc, hcle⟩ := exists_pos_le_fin_range (fun m ↦ norm_pos_iff.mpr (hne m)) N
    refine ⟨min 1 c, lt_min one_pos hc, fun m ↦ ?_⟩
    by_cases hm : m < N
    · exact (min_le_right _ _).trans (hcle m hm)
    · have hroot : Real.sqrt (2 / ‖bTilde‖) ≤ (m : ℝ) * α :=
        (div_le_iff₀ hα).mp (hN.trans (by exact_mod_cast not_lt.mp hm))
      have hsq : 2 / ‖bTilde‖ ≤ ((m : ℝ) * α) ^ 2 := by
        calc 2 / ‖bTilde‖ = Real.sqrt (2 / ‖bTilde‖) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ ((m : ℝ) * α) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
      have hge1 : 1 ≤ ‖sym m‖ := by
        rw [hsym m]; exact norm_one_sub_mul_ofReal_sq_ge_one bTilde ((div_le_iff₀' hbnorm).mp hsq)
      exact (min_le_left _ _).trans hge1

private lemma exists_inv_bound_of_lower_bound {ι : Type*} {f : ι → ℂ}
    (hc : ∃ c > 0, ∀ i, c ≤ ‖f i‖) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖(f i)⁻¹‖ ≤ C := by
  obtain ⟨c, hc_pos, hle⟩ := hc
  exact ⟨c⁻¹, inv_nonneg.mpr hc_pos.le, fun i ↦ by rw [norm_inv]; exact inv_anti₀ hc_pos (hle i)⟩

/-- Periodic spectral Helmholtz symbol `1 + b̃ (2 π i n / H)²` on `[0, H]`. -/
noncomputable def periodicSymbol (H : ℝ) (bTilde : ℂ) (n : ℤ) : ℂ :=
  1 + bTilde * ((n : ℂ) * (2 * Complex.I * Real.pi / H)) ^ 2
theorem periodicSymbol_def (H : ℝ) (bTilde : ℂ) (n : ℤ) : periodicSymbol H bTilde n =
    1 + bTilde * ((n : ℂ) * (2 * Complex.I * Real.pi / H)) ^ 2 := by rfl

/-- Real-frequency form of `periodicSymbol`: `1 - b̃ (2 π n / H)²`. -/
theorem periodicSymbol_eq (H : ℝ) (bTilde : ℂ) (n : ℤ) :
    periodicSymbol H bTilde n = 1 - bTilde * ((2 * Real.pi * (n : ℂ) / H) ^ 2) := by
  rw [periodicSymbol_def, show ((n : ℂ) * (2 * Complex.I * Real.pi / H)) ^ 2 =
    - ((2 * Real.pi * (n : ℂ) / H) ^ 2) by ring_nf; rw [Complex.I_sq]; ring]; ring

/-- Non-resonance criterion for `periodicSymbol`: `b̃.im ≠ 0 → periodicSymbol H b̃ n ≠ 0`. -/
theorem periodicSymbol_ne_zero_of_im_ne_zero (H : ℝ) {bTilde : ℂ} (hb : bTilde.im ≠ 0) (n : ℤ) :
    periodicSymbol H bTilde n ≠ 0 := by
  rw [periodicSymbol_eq]
  simpa using one_sub_mul_ofReal_sq_ne_zero_of_im_ne_zero bTilde hb (2 * Real.pi * n / H)

/-- Non-resonance criterion for `periodicSymbol`: `b̃.re ≤ 0 → periodicSymbol H b̃ n ≠ 0`. -/
theorem periodicSymbol_ne_zero_of_re_nonpos (H : ℝ) {bTilde : ℂ} (hb : bTilde.re ≤ 0) (n : ℤ) :
    periodicSymbol H bTilde n ≠ 0 := by
  rw [periodicSymbol_eq]
  simpa using one_sub_mul_ofReal_sq_ne_zero_of_re_nonpos bTilde hb (2 * Real.pi * n / H)

/-- Homogeneous Dirichlet spectral Helmholtz symbol `1 - b̃ ((m + 1) π / H)²` on `[0, H]`. -/
noncomputable def dirichletSymbol (H : ℝ) (bTilde : ℂ) (m : ℕ) : ℂ :=
  1 - bTilde * (((((m + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2)
theorem dirichletSymbol_def (H : ℝ) (bTilde : ℂ) (m : ℕ) : dirichletSymbol H bTilde m =
    1 - bTilde * (((((m + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2) := by rfl

/-- Non-resonance criterion for `dirichletSymbol`: `b̃.im ≠ 0 → dirichletSymbol H b̃ m ≠ 0`. -/
theorem dirichletSymbol_ne_zero_of_im_ne_zero (H : ℝ) {bTilde : ℂ} (hb : bTilde.im ≠ 0) (m : ℕ) :
    dirichletSymbol H bTilde m ≠ 0 :=
  dirichletSymbol_def H bTilde m ▸ one_sub_mul_ofReal_sq_ne_zero_of_im_ne_zero bTilde hb _

/-- Non-resonance criterion for `dirichletSymbol`: `b̃.re ≤ 0 → dirichletSymbol H b̃ m ≠ 0`. -/
theorem dirichletSymbol_ne_zero_of_re_nonpos (H : ℝ) {bTilde : ℂ} (hb : bTilde.re ≤ 0) (m : ℕ) :
    dirichletSymbol H bTilde m ≠ 0 :=
  dirichletSymbol_def H bTilde m ▸ one_sub_mul_ofReal_sq_ne_zero_of_re_nonpos bTilde hb _

/-- Homogeneous Neumann spectral Helmholtz symbol `1 - b̃ (m π / H)²` on `[0, H]`. -/
noncomputable def neumannSymbol (H : ℝ) (bTilde : ℂ) (m : ℕ) : ℂ :=
  1 - bTilde * ((((m : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2)
theorem neumannSymbol_def (H : ℝ) (bTilde : ℂ) (m : ℕ) :
    neumannSymbol H bTilde m = 1 - bTilde * ((((m : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2) := by rfl

/-- Non-resonance criterion for `neumannSymbol`: `b̃.im ≠ 0 → neumannSymbol H b̃ m ≠ 0`. -/
theorem neumannSymbol_ne_zero_of_im_ne_zero (H : ℝ) {bTilde : ℂ} (hb : bTilde.im ≠ 0) (m : ℕ) :
    neumannSymbol H bTilde m ≠ 0 :=
  neumannSymbol_def H bTilde m ▸ one_sub_mul_ofReal_sq_ne_zero_of_im_ne_zero bTilde hb _

/-- Non-resonance criterion for `neumannSymbol`: `b̃.re ≤ 0 → neumannSymbol H b̃ m ≠ 0`. -/
theorem neumannSymbol_ne_zero_of_re_nonpos (H : ℝ) {bTilde : ℂ} (hb : bTilde.re ≤ 0) (m : ℕ) :
    neumannSymbol H bTilde m ≠ 0 :=
  neumannSymbol_def H bTilde m ▸ one_sub_mul_ofReal_sq_ne_zero_of_re_nonpos bTilde hb _

/-- Positive spectral lower bound on `periodicSymbol H b̃` under `0 < H` and non-resonance. -/
theorem periodicSymbol_lower_bound (H : ℝ) (hH : 0 < H) (bTilde : ℂ)
    (hb : ∀ n : ℤ, periodicSymbol H bTilde n ≠ 0) :
    ∃ c > 0, ∀ n : ℤ, c ≤ ‖periodicSymbol H bTilde n‖ := by
  obtain ⟨c, hc, hle⟩ := exists_lower_bound_of_linear_freq (by positivity : 0 < 2 * Real.pi / H)
    bTilde (sym := fun k ↦ periodicSymbol H bTilde k)
    (fun k ↦ by rw [periodicSymbol_eq]; congr 2; push_cast; ring) (fun k ↦ hb k)
  refine ⟨c, hc, fun n ↦ ?_⟩
  have heven : periodicSymbol H bTilde n = periodicSymbol H bTilde (n.natAbs : ℤ) := by
    have hsq : (n : ℂ) ^ 2 = ((n.natAbs : ℤ) : ℂ) ^ 2 := by
      simpa only [Int.cast_pow] using congrArg (Int.cast (R := ℂ)) (Int.natAbs_sq n).symm
    rw [periodicSymbol_eq, periodicSymbol_eq,
      show (2 * Real.pi * (n : ℂ) / H) ^ 2 = (2 * Real.pi / H) ^ 2 * (n : ℂ) ^ 2 by ring, hsq]
    ring
  rw [heven]; exact hle n.natAbs

/-- Uniform upper bound on `‖(periodicSymbol H b̃ n)⁻¹‖` under `0 < H` and non-resonance. -/
theorem exists_bound_inv_periodicSymbol (H : ℝ) (hH : 0 < H) (bTilde : ℂ)
    (hb : ∀ n : ℤ, periodicSymbol H bTilde n ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖(periodicSymbol H bTilde n)⁻¹‖ ≤ C :=
  exists_inv_bound_of_lower_bound (periodicSymbol_lower_bound H hH bTilde hb)

/-- Positive spectral lower bound on `neumannSymbol H b̃` under `0 < H` and non-resonance. -/
theorem neumannSymbol_lower_bound (H : ℝ) (hH : 0 < H) (bTilde : ℂ)
    (hb : ∀ m : ℕ, neumannSymbol H bTilde m ≠ 0) :
    ∃ c > 0, ∀ m : ℕ, c ≤ ‖neumannSymbol H bTilde m‖ :=
  exists_lower_bound_of_linear_freq (by positivity : 0 < Real.pi / H) bTilde
    (fun m ↦ by rw [neumannSymbol_def]; congr 2; push_cast; ring) hb

/-- Uniform upper bound on `‖(neumannSymbol H b̃ m)⁻¹‖` under `0 < H` and non-resonance. -/
theorem exists_bound_inv_neumannSymbol (H : ℝ) (hH : 0 < H) (bTilde : ℂ)
    (hb : ∀ m : ℕ, neumannSymbol H bTilde m ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ‖(neumannSymbol H bTilde m)⁻¹‖ ≤ C :=
  exists_inv_bound_of_lower_bound (neumannSymbol_lower_bound H hH bTilde hb)

/-- Positive spectral lower bound on `dirichletSymbol H b̃` under `0 < H` and non-resonance. -/
theorem dirichletSymbol_lower_bound (H : ℝ) (hH : 0 < H) (bTilde : ℂ)
    (hb : ∀ m : ℕ, dirichletSymbol H bTilde m ≠ 0) :
    ∃ c > 0, ∀ m : ℕ, c ≤ ‖dirichletSymbol H bTilde m‖ := by
  have hne : ∀ k : ℕ, neumannSymbol H bTilde k ≠ 0 := fun k ↦ by
    rcases k with _ | m
    · simp [neumannSymbol_def]
    · simpa [neumannSymbol_def, dirichletSymbol_def] using hb m
  obtain ⟨c, hc, hle⟩ := neumannSymbol_lower_bound H hH bTilde hne
  exact ⟨c, hc, fun m ↦ by simpa [neumannSymbol_def, dirichletSymbol_def] using hle (m + 1)⟩

/-- Uniform upper bound on `‖(dirichletSymbol H b̃ m)⁻¹‖` under `0 < H` and non-resonance. -/
theorem exists_bound_inv_dirichletSymbol (H : ℝ) (hH : 0 < H) (bTilde : ℂ)
    (hb : ∀ m : ℕ, dirichletSymbol H bTilde m ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ‖(dirichletSymbol H bTilde m)⁻¹‖ ≤ C :=
  exists_inv_bound_of_lower_bound (dirichletSymbol_lower_bound H hH bTilde hb)

end Symbols

/-! ### 3. Continuous Periodic, Dirichlet, and Neumann Hilbert Bases and Inverse Operators -/

section ContinuousPeriodic

/-- Smooth periodic Fourier mode `z ↦ exp (2 π i n z / H)` on `ℝ`. -/
noncomputable def periodicModeFun (H : ℝ) (n : ℤ) (z : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * n * z / H)

theorem periodicModeFun_def (H : ℝ) (n : ℤ) :
    periodicModeFun H n = fun z : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * n * z / H) := by rfl

@[simp, grind =] theorem periodicModeFun_apply (H : ℝ) (n : ℤ) (z : ℝ) :
    periodicModeFun H n z = Complex.exp (2 * Real.pi * Complex.I * n * z / H) := by rfl

/-- `periodicModeFun H n` coincides with Mathlib's `fourier n` on `AddCircle H`. -/
theorem periodicModeFun_eq_fourier (H : ℝ) (n : ℤ) (z : ℝ) :
    periodicModeFun H n z = @fourier H n z := by rw [periodicModeFun_apply, fourier_coe_apply]

/-- `periodicModeFun H n` is `H`-periodic whenever `H ≠ 0`. -/
theorem periodicModeFun_periodic {H : ℝ} (hH : H ≠ 0) (n : ℤ) :
    Function.Periodic (periodicModeFun H n) H := by
  intro z; rw [periodicModeFun_apply, periodicModeFun_apply]
  have hHc : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH
  have hexp : 2 * Real.pi * Complex.I * (n : ℂ) * ((z + H : ℝ) : ℂ) / (H : ℂ) =
      2 * Real.pi * Complex.I * (n : ℂ) * (z : ℂ) / (H : ℂ) +
        (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Periodic boundary condition `periodicModeFun H n 0 = periodicModeFun H n H` for `H ≠ 0`. -/
theorem periodicModeFun_zero_eq {H : ℝ} (hH : H ≠ 0) (n : ℤ) :
    periodicModeFun H n 0 = periodicModeFun H n H := by
  simpa using (periodicModeFun_periodic hH n 0).symm

/-- `periodicModeFun H n` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_periodicModeFun (H : ℝ) (n : ℤ) : ContDiff ℝ ⊤ (periodicModeFun H n) := by
  have hlin : ContDiff ℝ ⊤
      (fun z : ℝ ↦ ((n : ℂ) * (2 * Complex.I * Real.pi / H)) * (z : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have hfun : periodicModeFun H n =
      fun z : ℝ ↦ Complex.exp (((n : ℂ) * (2 * Complex.I * Real.pi / H)) * (z : ℂ)) := by
    ext z; rw [periodicModeFun_apply]; congr 1; ring
  rw [hfun]; exact hlin.cexp

/-- First derivative of `periodicModeFun H n` at `z : ℝ`. -/
theorem hasDerivAt_periodicModeFun (H : ℝ) (n : ℤ) (z : ℝ) :
    HasDerivAt (periodicModeFun H n)
      (((n : ℂ) * (2 * Complex.I * Real.pi / H)) * periodicModeFun H n z) z := by
  let c : ℂ := (n : ℂ) * (2 * Complex.I * Real.pi / H)
  have hlin : HasDerivAt (fun w : ℂ ↦ c * w) c (z : ℂ) := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (z : ℂ)).const_mul c
  have hreal := ((Complex.hasDerivAt_exp (c * (z : ℂ))).comp (z : ℂ) hlin).comp_ofReal
  have hreal' : HasDerivAt (periodicModeFun H n) (Complex.exp (c * (z : ℂ)) * c) z := by
    refine hreal.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Function.comp_def, periodicModeFun_apply]; congr 1; dsimp [c]; ring
  refine hreal'.congr_deriv ?_
  rw [periodicModeFun_apply, mul_comm]; congr 2; dsimp [c]; ring

/-- Second iterated derivative of `periodicModeFun H n` at `z : ℝ`. -/
theorem iteratedDeriv_two_periodicModeFun (H : ℝ) (n : ℤ) (z : ℝ) :
    iteratedDeriv 2 (periodicModeFun H n) z =
      ((n : ℂ) * (2 * Complex.I * Real.pi / H)) ^ 2 * periodicModeFun H n z := by
  let c : ℂ := (n : ℂ) * (2 * Complex.I * Real.pi / H)
  have hd1 : deriv (periodicModeFun H n) = fun y : ℝ ↦ c * periodicModeFun H n y := by
    ext y; exact (hasDerivAt_periodicModeFun H n y).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1,
    ((hasDerivAt_periodicModeFun H n z).const_mul c).deriv]
  dsimp [c]; ring

/-- Eigenfunction identity for the continuous periodic Helmholtz operator `1 + b̃ ∂_z²`. -/
theorem periodicModeFun_helmholtz_eq (H : ℝ) (bTilde : ℂ) (n : ℤ) (z : ℝ) :
    periodicModeFun H n z + bTilde * iteratedDeriv 2 (periodicModeFun H n) z =
      periodicSymbol H bTilde n * periodicModeFun H n z := by
  rw [iteratedDeriv_two_periodicModeFun, periodicSymbol_def]; ring

/-- Bounded inverse periodic spectral Helmholtz operator `L̂⁻¹` on
`Lp ℂ 2 (@haarAddCircle H ⟨hH⟩)`, defined via `hilbertDiagOp` on Mathlib's `fourierBasis`. -/
noncomputable def periodicHelmholtzInv (H : ℝ) (hH : 0 < H) (bTilde : ℂ)
    (hb : ∀ n : ℤ, periodicSymbol H bTilde n ≠ 0) :
    Lp ℂ 2 (@haarAddCircle H ⟨hH⟩) →L[ℂ] Lp ℂ 2 (@haarAddCircle H ⟨hH⟩) :=
  let h := exists_bound_inv_periodicSymbol H hH bTilde hb
  hilbertDiagOp (@fourierBasis H ⟨hH⟩) (fun n ↦ (periodicSymbol H bTilde n)⁻¹)
    h.choose h.choose_spec.1 h.choose_spec.2

@[simp, grind =] theorem periodicHelmholtzInv_repr (H : ℝ) (hH : 0 < H) (bTilde : ℂ)
    (hb : ∀ n : ℤ, periodicSymbol H bTilde n ≠ 0)
    (f : Lp ℂ 2 (@haarAddCircle H ⟨hH⟩)) (n : ℤ) :
    (@fourierBasis H ⟨hH⟩).repr (periodicHelmholtzInv H hH bTilde hb f) n =
      (periodicSymbol H bTilde n)⁻¹ * (@fourierBasis H ⟨hH⟩).repr f n := by
  rw [periodicHelmholtzInv, hilbertDiagOp_repr]

/-- Action of `periodicHelmholtzInv` on the `n`-th Fourier basis vector. -/
theorem periodicHelmholtzInv_basis (H : ℝ) (hH : 0 < H) (bTilde : ℂ)
    (hb : ∀ n : ℤ, periodicSymbol H bTilde n ≠ 0) (n : ℤ) :
    periodicHelmholtzInv H hH bTilde hb (@fourierBasis H ⟨hH⟩ n) =
      (periodicSymbol H bTilde n)⁻¹ • (@fourierBasis H ⟨hH⟩ n) := by
  rw [periodicHelmholtzInv, hilbertDiagOp_basis]

@[simp, grind =] theorem periodicHelmholtzInv_fourierLp (H : ℝ) (hH : 0 < H) (bTilde : ℂ)
    (hb : ∀ n : ℤ, periodicSymbol H bTilde n ≠ 0) (n : ℤ) :
    periodicHelmholtzInv H hH bTilde hb (@fourierLp H ⟨hH⟩ 2 inferInstance n) =
      (periodicSymbol H bTilde n)⁻¹ • (@fourierLp H ⟨hH⟩ 2 inferInstance n) := by
  simpa only [coe_fourierBasis] using periodicHelmholtzInv_basis H hH bTilde hb n

end ContinuousPeriodic

section ContinuousDirichletAndNeumann

private lemma isFiniteMeasure_Ioo (H : ℝ) : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) H)) :=
  isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private lemma hasDerivAt_ofReal_mul_sin (A α z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ((A * Real.sin (α * x) : ℝ) : ℂ))
      (((A * α * Real.cos (α * z) : ℝ) : ℂ)) z := by
  have hlin : HasDerivAt (fun x : ℝ ↦ α * x) α z := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul α
  have hsin : HasDerivAt (fun x : ℝ ↦ A * Real.sin (α * x)) (A * (Real.cos (α * z) * α)) z :=
    ((Real.hasDerivAt_sin (α * z)).comp z hlin).const_mul A
  simpa only [mul_assoc, mul_comm α] using hsin.ofReal_comp

private lemma hasDerivAt_ofReal_mul_cos (A α z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ((A * Real.cos (α * x) : ℝ) : ℂ))
      (((-(A * α) * Real.sin (α * z) : ℝ) : ℂ)) z := by
  have hlin : HasDerivAt (fun x : ℝ ↦ α * x) α z := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul α
  have hcos : HasDerivAt (fun x : ℝ ↦ A * Real.cos (α * x)) (A * (-Real.sin (α * z) * α)) z :=
    ((Real.hasDerivAt_cos (α * z)).comp z hlin).const_mul A
  simpa only [mul_neg, neg_mul, mul_assoc, mul_comm α] using hcos.ofReal_comp

private lemma inner_real_mode_eq {H : ℝ} {f₁ f₂ : Lp ℂ 2 (volume.restrict (Ioo (0 : ℝ) H))}
    {g₁ g₂ : ℝ → ℝ} (h₁ : (f₁ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) H)] fun t ↦ (g₁ t : ℂ))
    (h₂ : (f₂ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) H)] fun t ↦ (g₂ t : ℂ)) :
    ⟪f₁, f₂⟫_ℂ = ∫ t in Ioo (0 : ℝ) H, ((g₁ t * g₂ t : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h₁, h₂] with t ht₁ ht₂
  rw [RCLike.inner_apply, ht₁, ht₂, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]

private lemma orthogonal_span_trig_eq_bot {H : ℝ} (hH : 0 < H) {w : ℕ → ℝ} {φ : ℕ → ℝ → ℝ}
    (hw : ∀ m, w m ≠ 0)
    (hmem : ∀ m, MemLp (fun t ↦ ((w m * φ m t : ℝ) : ℂ)) 2 (volume.restrict (Ioo (0 : ℝ) H)))
    (hcomp : ∀ {g : ℝ → ℝ}, MemLp g 2 (volume.restrict (Ioc (0 : ℝ) H)) →
      (∀ m : ℕ, ∫ t in (0 : ℝ)..H, g t * φ m t = 0) → g =ᵐ[volume.restrict (Ioc (0 : ℝ) H)] 0) :
    (Submodule.span ℂ (Set.range fun m : ℕ ↦
      (hmem m).toLp (fun t ↦ ((w m * φ m t : ℝ) : ℂ))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) H)) := isFiniteMeasure_Ioo H
  have hf_oc : MemLp (f : ℝ → ℂ) 2 (volume.restrict (Ioc (0 : ℝ) H)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp f
  have horth : ∀ m : ℕ, (∫ t in (0 : ℝ)..H, (f t).re * φ m t = 0) ∧
      (∫ t in (0 : ℝ)..H, (f t).im * φ m t = 0) := fun m ↦ by
    have hin := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨m, rfl⟩)
    rw [MeasureTheory.L2.inner_def] at hin
    have hin' : ∫ t in Ioo (0 : ℝ) H, ((w m * φ m t : ℝ) : ℂ) * f t = 0 := by
      refine (integral_congr_ae ((hmem m).coeFn_toLp.mono fun t ht ↦ ?_)).trans hin
      simp only [RCLike.inner_apply, ht, Complex.conj_ofReal, mul_comm]
    have hint : Integrable (fun t ↦ ((w m * φ m t : ℝ) : ℂ) * f t)
        (volume.restrict (Ioo (0 : ℝ) H)) := (hmem m).integrable_mul (Lp.memLp f)
    have hre_eq := Complex.reCLM.integral_comp_comm hint
    have him_eq := Complex.imCLM.integral_comp_comm hint
    rw [hin', map_zero] at hre_eq him_eq
    have hre_mul : w m * ∫ t in (0 : ℝ)..H, (f t).re * φ m t = 0 := by
      rw [← intervalIntegral.integral_const_mul]
      calc ∫ t in (0 : ℝ)..H, w m * ((f t).re * φ m t)
          = ∫ t in Ioo (0 : ℝ) H, Complex.reCLM (((w m * φ m t : ℝ) : ℂ) * f t) := by
            rw [intervalIntegral.integral_of_le hH.le, integral_Ioc_eq_integral_Ioo]
            exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [Complex.mul_re]; ring
        _ = 0 := hre_eq
    have him_mul : w m * ∫ t in (0 : ℝ)..H, (f t).im * φ m t = 0 := by
      rw [← intervalIntegral.integral_const_mul]
      calc ∫ t in (0 : ℝ)..H, w m * ((f t).im * φ m t)
          = ∫ t in Ioo (0 : ℝ) H, Complex.imCLM (((w m * φ m t : ℝ) : ℂ) * f t) := by
            rw [intervalIntegral.integral_of_le hH.le, integral_Ioc_eq_integral_Ioo]
            exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [Complex.mul_im]; ring
        _ = 0 := him_eq
    exact ⟨(mul_eq_zero.mp hre_mul).resolve_left (hw m),
      (mul_eq_zero.mp him_mul).resolve_left (hw m)⟩
  have h0 : (f : ℝ → ℂ) =ᵐ[volume.restrict (Ioc (0 : ℝ) H)] 0 := by
    filter_upwards [hcomp (Complex.reCLM.comp_memLp' hf_oc) (fun m ↦ (horth m).1),
      hcomp (Complex.imCLM.comp_memLp' hf_oc) (fun m ↦ (horth m).2)] with t hrt hit
    exact Complex.ext hrt hit
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h0
  exact Lp.ext (h0.trans (Lp.coeFn_zero ℂ 2 _).symm)

/-- Normalized Dirichlet sine mode `z ↦ √(2 / H) * sin ((m + 1) π z / H)` on `ℝ` valued in `ℂ`. -/
noncomputable def dirichletSineModeFun (H : ℝ) (m : ℕ) (z : ℝ) : ℂ :=
  ((Real.sqrt (2 / H) * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * z / H) : ℝ) : ℂ)

theorem dirichletSineModeFun_def (H : ℝ) (m : ℕ) :
    dirichletSineModeFun H m = fun z : ℝ ↦
      ((Real.sqrt (2 / H) * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * z / H) : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem dirichletSineModeFun_apply (H : ℝ) (m : ℕ) (z : ℝ) :
    dirichletSineModeFun H m z =
      ((Real.sqrt (2 / H) * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * z / H) : ℝ) : ℂ) := by rfl

/-- Homogeneous Dirichlet left boundary condition: `dirichletSineModeFun H m 0 = 0`. -/
theorem dirichletSineModeFun_zero (H : ℝ) (m : ℕ) : dirichletSineModeFun H m 0 = 0 := by
  simp [dirichletSineModeFun_apply]

/-- Homogeneous Dirichlet right boundary condition: `dirichletSineModeFun H m H = 0`. -/
theorem dirichletSineModeFun_right (H : ℝ) (m : ℕ) : dirichletSineModeFun H m H = 0 := by
  rw [dirichletSineModeFun_apply]
  by_cases hH : H = 0
  · subst hH; simp
  · rw [show ((m + 1 : ℕ) : ℝ) * Real.pi * H / H = ((m + 1 : ℕ) : ℝ) * Real.pi by field_simp,
      Real.sin_nat_mul_pi, mul_zero, Complex.ofReal_zero]

/-- `dirichletSineModeFun H m` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_dirichletSineModeFun (H : ℝ) (m : ℕ) :
    ContDiff ℝ ⊤ (dirichletSineModeFun H m) := by
  have hfun : dirichletSineModeFun H m = fun z : ℝ ↦
      ((Real.sqrt (2 / H) * Real.sin ((((m + 1 : ℕ) : ℝ) * Real.pi / H) * z) : ℝ) : ℂ) := by
    ext z; rw [dirichletSineModeFun_apply]; congr 3; ring
  rw [hfun]; exact Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

/-- First derivative of `dirichletSineModeFun H m` at `z : ℝ`. -/
theorem hasDerivAt_dirichletSineModeFun (H : ℝ) (m : ℕ) (z : ℝ) :
    HasDerivAt (dirichletSineModeFun H m)
      (((Real.sqrt (2 / H) * (((m + 1 : ℕ) : ℝ) * Real.pi / H) *
        Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * z / H) : ℝ) : ℂ)) z := by
  let α : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / H
  have hfun : (fun x : ℝ ↦ ((Real.sqrt (2 / H) * Real.sin (α * x) : ℝ) : ℂ)) =
      dirichletSineModeFun H m := by
    ext x; rw [dirichletSineModeFun_apply]; congr 3; dsimp [α]; ring
  have hd := hasDerivAt_ofReal_mul_sin (Real.sqrt (2 / H)) α z
  rw [hfun] at hd
  exact hd.congr_deriv (by rw [show α * z = ((m + 1 : ℕ) : ℝ) * Real.pi * z / H by dsimp [α]; ring])

/-- Second iterated derivative of `dirichletSineModeFun H m` at `z : ℝ`. -/
theorem iteratedDeriv_two_dirichletSineModeFun (H : ℝ) (m : ℕ) (z : ℝ) :
    iteratedDeriv 2 (dirichletSineModeFun H m) z =
      -(((((m + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2) * dirichletSineModeFun H m z := by
  let A : ℝ := Real.sqrt (2 / H); let α : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / H
  have hd1 : deriv (dirichletSineModeFun H m) =
      fun y : ℝ ↦ ((A * α * Real.cos (α * y) : ℝ) : ℂ) := by
    ext y; rw [(hasDerivAt_dirichletSineModeFun H m y).deriv,
      show α * y = ((m + 1 : ℕ) : ℝ) * Real.pi * y / H by dsimp [α]; ring]
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, (hasDerivAt_ofReal_mul_cos (A * α) α z).deriv,
    dirichletSineModeFun_apply, show α * z = ((m + 1 : ℕ) : ℝ) * Real.pi * z / H by dsimp [α]; ring]
  dsimp [A, α]; push_cast; ring

/-- Eigenfunction identity for the continuous Dirichlet Helmholtz operator `1 + b̃ ∂_z²`. -/
theorem dirichletSineModeFun_helmholtz_eq (H : ℝ) (bTilde : ℂ) (m : ℕ) (z : ℝ) :
    dirichletSineModeFun H m z + bTilde * iteratedDeriv 2 (dirichletSineModeFun H m) z =
      dirichletSymbol H bTilde m * dirichletSineModeFun H m z := by
  rw [iteratedDeriv_two_dirichletSineModeFun, dirichletSymbol_def]; ring

/-- Each Dirichlet sine mode belongs to `L²(volume.restrict (Ioo 0 H))`. -/
theorem memLp_dirichletSineModeFun (H : ℝ) (m : ℕ) :
    MemLp (dirichletSineModeFun H m) 2 (volume.restrict (Ioo (0 : ℝ) H)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) H)) := isFiniteMeasure_Ioo H
  refine MemLp.of_bound (contDiff_dirichletSineModeFun H m).continuous.aestronglyMeasurable
    |Real.sqrt (2 / H)| (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [dirichletSineModeFun_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- Orthonormality of the normalized Dirichlet sine modes in `L²(Ioo 0 H)`. -/
theorem orthonormal_dirichletSineMode (H : ℝ) (hH : 0 < H) :
    Orthonormal ℂ (fun m : ℕ ↦
      (memLp_dirichletSineModeFun H m).toLp (dirichletSineModeFun H m)) := by
  rw [orthonormal_iff_ite]; intro m n
  have hinner : ⟪(memLp_dirichletSineModeFun H m).toLp (dirichletSineModeFun H m),
      (memLp_dirichletSineModeFun H n).toLp (dirichletSineModeFun H n)⟫_ℂ =
      ∫ t in Ioo (0 : ℝ) H, (((2 / H) * (Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * t / H) *
        Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * t / H)) : ℝ) : ℂ) := by
    rw [inner_real_mode_eq (memLp_dirichletSineModeFun H m).coeFn_toLp
      (memLp_dirichletSineModeFun H n).coeFn_toLp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [Complex.ofReal_inj]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ))
    (a := 0) (b := H) (div_ne_zero Real.pi_ne_zero hH.ne')
  rw [mul_zero, div_mul_cancel₀ _ hH.ne', TauCeti.integral_sin_succ_mul_sin_succ] at hsub
  have hint_eq : ∫ t in (0 : ℝ)..H,
      Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * t / H) *
        Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * t / H) =
      (Real.pi / H)⁻¹ * (if m = n then Real.pi / 2 else 0) :=
    Eq.trans (intervalIntegral.integral_congr fun t _ ↦ by push_cast; ring_nf) hsub
  rw [hinner, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hH.le,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, hint_eq]
  split_ifs with hmn
  · rw [show 2 / H * ((Real.pi / H)⁻¹ * (Real.pi / 2)) = 1 by field_simp [Real.pi_ne_zero, hH.ne'],
      Complex.ofReal_one]
  · simp

/-- Completeness of the Dirichlet sine system in `Lp ℂ 2 (volume.restrict (Ioo 0 H))`. -/
theorem orthogonal_span_dirichletSineMode_eq_bot (H : ℝ) (hH : 0 < H) :
    (Submodule.span ℂ (Set.range (fun m : ℕ ↦
      (memLp_dirichletSineModeFun H m).toLp (dirichletSineModeFun H m))))ᗮ = ⊥ := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) H)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  exact orthogonal_span_trig_eq_bot hH (w := fun _ ↦ Real.sqrt (2 / H))
    (φ := fun m t ↦ Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * t / H))
    (fun _ ↦ Real.sqrt_ne_zero'.mpr (by positivity)) (memLp_dirichletSineModeFun H)
    (fun hg h ↦ TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero (hg.integrable one_le_two)
      fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        simpa [sub_zero] using h m)

/-- Complete complex Hilbert basis of `Lp ℂ 2 (volume.restrict (Ioo 0 H))` consisting of the
normalized Dirichlet sine modes `dirichletSineModeFun H m`. -/
noncomputable def dirichletSineBasis (H : ℝ) (hH : 0 < H) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo 0 H))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_dirichletSineMode H hH)
    (orthogonal_span_dirichletSineMode_eq_bot H hH)

/-- Almost-everywhere representative of `dirichletSineBasis H hH m` on `Ioo 0 H`. -/
theorem coe_dirichletSineBasis_ae (H : ℝ) (hH : 0 < H) (m : ℕ) :
    (dirichletSineBasis H hH m : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo 0 H)]
      dirichletSineModeFun H m := by
  rw [dirichletSineBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (memLp_dirichletSineModeFun H m).coeFn_toLp

/-- Bounded inverse Dirichlet spectral Helmholtz operator `L̂⁻¹` on
`Lp ℂ 2 (volume.restrict (Ioo 0 H))`, defined via `hilbertDiagOp` on `dirichletSineBasis`. -/
noncomputable def dirichletHelmholtzInv (H : ℝ) (hH : 0 < H) (bTilde : ℂ)
    (hb : ∀ m : ℕ, dirichletSymbol H bTilde m ≠ 0) :
    Lp ℂ 2 (volume.restrict (Set.Ioo 0 H)) →L[ℂ] Lp ℂ 2 (volume.restrict (Set.Ioo 0 H)) :=
  let h := exists_bound_inv_dirichletSymbol H hH bTilde hb
  hilbertDiagOp (dirichletSineBasis H hH) (fun m ↦ (dirichletSymbol H bTilde m)⁻¹)
    h.choose h.choose_spec.1 h.choose_spec.2

@[simp, grind =] theorem dirichletHelmholtzInv_repr (H : ℝ) (hH : 0 < H) (bTilde : ℂ)
    (hb : ∀ m : ℕ, dirichletSymbol H bTilde m ≠ 0)
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo 0 H))) (m : ℕ) :
    (dirichletSineBasis H hH).repr (dirichletHelmholtzInv H hH bTilde hb f) m =
      (dirichletSymbol H bTilde m)⁻¹ * (dirichletSineBasis H hH).repr f m := by
  rw [dirichletHelmholtzInv, hilbertDiagOp_repr]

@[simp, grind =] theorem dirichletHelmholtzInv_basis (H : ℝ) (hH : 0 < H) (bTilde : ℂ)
    (hb : ∀ m : ℕ, dirichletSymbol H bTilde m ≠ 0) (m : ℕ) :
    dirichletHelmholtzInv H hH bTilde hb (dirichletSineBasis H hH m) =
      (dirichletSymbol H bTilde m)⁻¹ • dirichletSineBasis H hH m := by
  rw [dirichletHelmholtzInv, hilbertDiagOp_basis]

/-- Normalization factor `√(1 / H)` for `m = 0` and `√(2 / H)` for `m > 0` of the $L^2(0, H)$
Neumann cosine modes. -/
noncomputable def neumannCosineWeight (H : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then Real.sqrt (1 / H) else Real.sqrt (2 / H)

theorem neumannCosineWeight_def (H : ℝ) (m : ℕ) :
    neumannCosineWeight H m = if m = 0 then Real.sqrt (1 / H) else Real.sqrt (2 / H) := by rfl

/-- Normalized Neumann cosine mode `z ↦ neumannCosineWeight H m * cos (m π z / H)` on `ℝ` valued
in `ℂ`. -/
noncomputable def neumannCosineModeFun (H : ℝ) (m : ℕ) (z : ℝ) : ℂ :=
  ((neumannCosineWeight H m * Real.cos ((m : ℝ) * Real.pi * z / H) : ℝ) : ℂ)

theorem neumannCosineModeFun_def (H : ℝ) (m : ℕ) :
    neumannCosineModeFun H m = fun z : ℝ ↦
      ((neumannCosineWeight H m * Real.cos ((m : ℝ) * Real.pi * z / H) : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem neumannCosineModeFun_apply (H : ℝ) (m : ℕ) (z : ℝ) :
    neumannCosineModeFun H m z =
      ((neumannCosineWeight H m * Real.cos ((m : ℝ) * Real.pi * z / H) : ℝ) : ℂ) := by rfl

/-- `neumannCosineModeFun H m` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_neumannCosineModeFun (H : ℝ) (m : ℕ) :
    ContDiff ℝ ⊤ (neumannCosineModeFun H m) := by
  have hfun : neumannCosineModeFun H m = fun z : ℝ ↦
      ((neumannCosineWeight H m * Real.cos (((m : ℝ) * Real.pi / H) * z) : ℝ) : ℂ) := by
    ext z; rw [neumannCosineModeFun_apply]; congr 3; ring
  rw [hfun]; exact Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

/-- First derivative of `neumannCosineModeFun H m` at `z : ℝ`. -/
theorem hasDerivAt_neumannCosineModeFun (H : ℝ) (m : ℕ) (z : ℝ) :
    HasDerivAt (neumannCosineModeFun H m)
      (((-neumannCosineWeight H m * ((m : ℝ) * Real.pi / H) *
        Real.sin ((m : ℝ) * Real.pi * z / H) : ℝ) : ℂ)) z := by
  let α : ℝ := (m : ℝ) * Real.pi / H
  have hfun : (fun x : ℝ ↦ ((neumannCosineWeight H m * Real.cos (α * x) : ℝ) : ℂ)) =
      neumannCosineModeFun H m := by
    ext x; rw [neumannCosineModeFun_apply]; congr 3; dsimp [α]; ring
  have hd := hasDerivAt_ofReal_mul_cos (neumannCosineWeight H m) α z
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  rw [show α * z = (m : ℝ) * Real.pi * z / H by dsimp [α]; ring]; congr 2; dsimp [α]; ring

/-- Homogeneous Neumann left boundary condition: `deriv (neumannCosineModeFun H m) 0 = 0`. -/
@[simp] theorem deriv_neumannCosineModeFun_zero (H : ℝ) (m : ℕ) :
    deriv (neumannCosineModeFun H m) 0 = 0 := by
  rw [(hasDerivAt_neumannCosineModeFun H m 0).deriv]; simp

/-- Homogeneous Neumann right boundary condition: `deriv (neumannCosineModeFun H m) H = 0`. -/
@[simp] theorem deriv_neumannCosineModeFun_right (H : ℝ) (m : ℕ) :
    deriv (neumannCosineModeFun H m) H = 0 := by
  rw [(hasDerivAt_neumannCosineModeFun H m H).deriv]
  by_cases hH : H = 0
  · subst hH; simp
  · rw [show (m : ℝ) * Real.pi * H / H = (m : ℝ) * Real.pi by field_simp,
      Real.sin_nat_mul_pi, mul_zero, Complex.ofReal_zero]

/-- Second iterated derivative of `neumannCosineModeFun H m` at `z : ℝ`. -/
theorem iteratedDeriv_two_neumannCosineModeFun (H : ℝ) (m : ℕ) (z : ℝ) :
    iteratedDeriv 2 (neumannCosineModeFun H m) z =
      -((((m : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2) * neumannCosineModeFun H m z := by
  let A : ℝ := neumannCosineWeight H m; let α : ℝ := (m : ℝ) * Real.pi / H
  have hd1 : deriv (neumannCosineModeFun H m) =
      fun y : ℝ ↦ ((-A * α * Real.sin (α * y) : ℝ) : ℂ) := by
    ext y; rw [(hasDerivAt_neumannCosineModeFun H m y).deriv,
      show α * y = (m : ℝ) * Real.pi * y / H by dsimp [α]; ring]
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, (hasDerivAt_ofReal_mul_sin (-A * α) α z).deriv,
    neumannCosineModeFun_apply, show α * z = (m : ℝ) * Real.pi * z / H by dsimp [α]; ring]
  dsimp [A, α]; push_cast; ring

/-- Eigenfunction identity for the continuous Neumann Helmholtz operator `1 + b̃ ∂_z²`. -/
theorem neumannCosineModeFun_helmholtz_eq (H : ℝ) (bTilde : ℂ) (m : ℕ) (z : ℝ) :
    neumannCosineModeFun H m z + bTilde * iteratedDeriv 2 (neumannCosineModeFun H m) z =
      neumannSymbol H bTilde m * neumannCosineModeFun H m z := by
  rw [iteratedDeriv_two_neumannCosineModeFun, neumannSymbol_def]; ring

/-- Each Neumann cosine mode belongs to `L²(volume.restrict (Ioo 0 H))`. -/
theorem memLp_neumannCosineModeFun (H : ℝ) (m : ℕ) :
    MemLp (neumannCosineModeFun H m) 2 (volume.restrict (Ioo (0 : ℝ) H)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) H)) := isFiniteMeasure_Ioo H
  refine MemLp.of_bound (contDiff_neumannCosineModeFun H m).continuous.aestronglyMeasurable
    |neumannCosineWeight H m| (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [neumannCosineModeFun_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Orthonormality of the normalized Neumann cosine modes in `L²(Ioo 0 H)`. -/
theorem orthonormal_neumannCosineMode (H : ℝ) (hH : 0 < H) :
    Orthonormal ℂ (fun m : ℕ ↦
      (memLp_neumannCosineModeFun H m).toLp (neumannCosineModeFun H m)) := by
  rw [orthonormal_iff_ite]; intro m n
  have hinner : ⟪(memLp_neumannCosineModeFun H m).toLp (neumannCosineModeFun H m),
      (memLp_neumannCosineModeFun H n).toLp (neumannCosineModeFun H n)⟫_ℂ =
      ∫ t in Ioo (0 : ℝ) H, (((neumannCosineWeight H m * neumannCosineWeight H n) *
        (Real.cos ((m : ℝ) * Real.pi * t / H) *
          Real.cos ((n : ℝ) * Real.pi * t / H)) : ℝ) : ℂ) := by
    rw [inner_real_mode_eq (memLp_neumannCosineModeFun H m).coeFn_toLp
      (memLp_neumannCosineModeFun H n).coeFn_toLp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [Complex.ofReal_inj]; ring
  rw [hinner, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hH.le,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]
    have hsq := TauCeti.integral_cos_sq (a := (0 : ℝ)) (b := H) m
    simp only [sub_zero] at hsq
    rw [show ∫ t in (0 : ℝ)..H, Real.cos ((m : ℝ) * Real.pi * t / H) *
        Real.cos ((m : ℝ) * Real.pi * t / H) = if m = 0 then H else H / 2 by
      simpa only [← sq] using hsq]
    by_cases hm0 : m = 0
    · subst hm0; simp only [neumannCosineWeight_def, ↓reduceIte]
      rw [Real.mul_self_sqrt (by positivity), one_div, inv_mul_cancel₀ hH.ne', Complex.ofReal_one]
    · simp only [neumannCosineWeight_def, hm0, ↓reduceIte]
      rw [Real.mul_self_sqrt (by positivity),
        show 2 / H * (H / 2) = 1 by field_simp [hH.ne'], Complex.ofReal_one]
  · simp only [hmn, ↓reduceIte]
    have horth := TauCeti.integral_cos_mul_cos_eq_zero (a := (0 : ℝ)) (b := H) hmn
    simp only [sub_zero] at horth; rw [horth, mul_zero, Complex.ofReal_zero]

/-- Completeness of the Neumann cosine system in `Lp ℂ 2 (volume.restrict (Ioo 0 H))`. -/
theorem orthogonal_span_neumannCosineMode_eq_bot (H : ℝ) (hH : 0 < H) :
    (Submodule.span ℂ (Set.range (fun m : ℕ ↦
      (memLp_neumannCosineModeFun H m).toLp (neumannCosineModeFun H m))))ᗮ = ⊥ :=
  orthogonal_span_trig_eq_bot hH (w := neumannCosineWeight H)
    (φ := fun m t ↦ Real.cos ((m : ℝ) * Real.pi * t / H))
    (fun m ↦ by
      rw [neumannCosineWeight_def]; split_ifs <;> exact Real.sqrt_ne_zero'.mpr (by positivity))
    (memLp_neumannCosineModeFun H)
    (fun hg h ↦ TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero hg fun m ↦ by
      simpa [sub_zero] using h m)

/-- Complete complex Hilbert basis of `Lp ℂ 2 (volume.restrict (Ioo 0 H))` consisting of the
normalized Neumann cosine modes `neumannCosineModeFun H m`. -/
noncomputable def neumannCosineBasis (H : ℝ) (hH : 0 < H) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo 0 H))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_neumannCosineMode H hH)
    (orthogonal_span_neumannCosineMode_eq_bot H hH)

/-- Almost-everywhere representative of `neumannCosineBasis H hH m` on `Ioo 0 H`. -/
theorem coe_neumannCosineBasis_ae (H : ℝ) (hH : 0 < H) (m : ℕ) :
    (neumannCosineBasis H hH m : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo 0 H)]
      neumannCosineModeFun H m := by
  rw [neumannCosineBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (memLp_neumannCosineModeFun H m).coeFn_toLp

/-- Bounded inverse Neumann spectral Helmholtz operator `L̂⁻¹` on
`Lp ℂ 2 (volume.restrict (Ioo 0 H))`, defined via `hilbertDiagOp` on `neumannCosineBasis`. -/
noncomputable def neumannHelmholtzInv (H : ℝ) (hH : 0 < H) (bTilde : ℂ)
    (hb : ∀ m : ℕ, neumannSymbol H bTilde m ≠ 0) :
    Lp ℂ 2 (volume.restrict (Set.Ioo 0 H)) →L[ℂ] Lp ℂ 2 (volume.restrict (Set.Ioo 0 H)) :=
  let h := exists_bound_inv_neumannSymbol H hH bTilde hb
  hilbertDiagOp (neumannCosineBasis H hH) (fun m ↦ (neumannSymbol H bTilde m)⁻¹)
    h.choose h.choose_spec.1 h.choose_spec.2

@[simp, grind =] theorem neumannHelmholtzInv_repr (H : ℝ) (hH : 0 < H) (bTilde : ℂ)
    (hb : ∀ m : ℕ, neumannSymbol H bTilde m ≠ 0)
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo 0 H))) (m : ℕ) :
    (neumannCosineBasis H hH).repr (neumannHelmholtzInv H hH bTilde hb f) m =
      (neumannSymbol H bTilde m)⁻¹ * (neumannCosineBasis H hH).repr f m := by
  rw [neumannHelmholtzInv, hilbertDiagOp_repr]

@[simp, grind =] theorem neumannHelmholtzInv_basis (H : ℝ) (hH : 0 < H) (bTilde : ℂ)
    (hb : ∀ m : ℕ, neumannSymbol H bTilde m ≠ 0) (m : ℕ) :
    neumannHelmholtzInv H hH bTilde hb (neumannCosineBasis H hH m) =
      (neumannSymbol H bTilde m)⁻¹ • neumannCosineBasis H hH m := by
  rw [neumannHelmholtzInv, hilbertDiagOp_basis]

end ContinuousDirichletAndNeumann

/-! ### 4. Continuous $L^2(0, H)$ Isovelocity One-Way Propagator -/

section ContinuousDirichletPropagator

/-- Horizontal modal wavenumber `√(k₀² - ((m + 1) π / H)²)` for the `m`-th Dirichlet sine mode
on `(0, H)` (real nonnegative for propagating modes, purely imaginary with `Im ≥ 0` for
evanescent modes). -/
noncomputable def dirichletModeWavenumber (k₀ H : ℝ) (m : ℕ) : ℂ :=
  if ((m + 1 : ℕ) : ℝ) * Real.pi / H ≤ k₀ then
    (Real.sqrt (k₀ ^ 2 - (((m + 1 : ℕ) : ℝ) * Real.pi / H) ^ 2) : ℂ)
  else
    Complex.I * (Real.sqrt ((((m + 1 : ℕ) : ℝ) * Real.pi / H) ^ 2 - k₀ ^ 2) : ℂ)

theorem dirichletModeWavenumber_def (k₀ H : ℝ) (m : ℕ) :
    dirichletModeWavenumber k₀ H m =
      if ((m + 1 : ℕ) : ℝ) * Real.pi / H ≤ k₀ then
        (Real.sqrt (k₀ ^ 2 - (((m + 1 : ℕ) : ℝ) * Real.pi / H) ^ 2) : ℂ)
      else
        Complex.I * (Real.sqrt ((((m + 1 : ℕ) : ℝ) * Real.pi / H) ^ 2 - k₀ ^ 2) : ℂ) := by rfl

/-- Exact Helmholtz dispersion relation `β_m² + ((m + 1) π / H)² = k₀²` for `0 ≤ k₀, H`. -/
theorem dirichletModeWavenumber_sq_add {k₀ H : ℝ} (hk₀ : 0 ≤ k₀) (hH : 0 ≤ H) (m : ℕ) :
    dirichletModeWavenumber k₀ H m ^ 2 +
      (((((m + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2) = (k₀ : ℂ) ^ 2 := by
  set α : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / H
  have hα : 0 ≤ α := by positivity
  rw [dirichletModeWavenumber_def]
  split_ifs with hle
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hα hle 2))]
    push_cast; ring
  · have hlt : k₀ ≤ α := (not_le.mp hle).le
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hk₀ hlt 2))]
    push_cast; ring

/-- The modal wavenumber lies in the closed upper half-plane (`Im ≥ 0`). -/
theorem dirichletModeWavenumber_im_nonneg (k₀ H : ℝ) (m : ℕ) :
    0 ≤ (dirichletModeWavenumber k₀ H m).im := by
  rw [dirichletModeWavenumber_def]; split_ifs <;> simp [Real.sqrt_nonneg]

/-- Uniform contraction bound `‖exp (i h β_m)‖ ≤ 1` for forward step `h ≥ 0`. -/
theorem norm_exp_I_mul_dirichletModeWavenumber_le_one (k₀ H : ℝ) (m : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ‖Complex.exp (Complex.I * (h : ℂ) * dirichletModeWavenumber k₀ H m)‖ ≤ 1 := by
  rw [Complex.norm_exp, show (Complex.I * (h : ℂ) * dirichletModeWavenumber k₀ H m).re =
      -(h * (dirichletModeWavenumber k₀ H m).im) by simp [Complex.mul_re, Complex.mul_im]]
  exact Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hh (dirichletModeWavenumber_im_nonneg k₀ H m)))

/-- Continuous $L^2(0, H)$ isovelocity one-way Helmholtz propagator `exp (i h √(∂_z² + k₀²))`
for a forward step `h ≥ 0`, realized via spectral functional calculus in `dirichletSineBasis`. -/
noncomputable def dirichletPropagator (H : ℝ) (hH : 0 < H) (k₀ h : ℝ) (hh : 0 ≤ h) :
    Lp ℂ 2 (volume.restrict (Set.Ioo 0 H)) →L[ℂ] Lp ℂ 2 (volume.restrict (Set.Ioo 0 H)) :=
  hilbertDiagOp (dirichletSineBasis H hH)
    (fun m ↦ Complex.exp (Complex.I * (h : ℂ) * dirichletModeWavenumber k₀ H m)) 1 zero_le_one
    (fun m ↦ norm_exp_I_mul_dirichletModeWavenumber_le_one k₀ H m hh)

@[simp, grind =] theorem dirichletPropagator_repr (H : ℝ) (hH : 0 < H) (k₀ h : ℝ) (hh : 0 ≤ h)
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo 0 H))) (m : ℕ) :
    (dirichletSineBasis H hH).repr (dirichletPropagator H hH k₀ h hh f) m =
      Complex.exp (Complex.I * (h : ℂ) * dirichletModeWavenumber k₀ H m) *
        (dirichletSineBasis H hH).repr f m := by rw [dirichletPropagator, hilbertDiagOp_repr]

@[simp, grind =] theorem dirichletPropagator_basis (H : ℝ) (hH : 0 < H) (k₀ h : ℝ) (hh : 0 ≤ h)
    (m : ℕ) : dirichletPropagator H hH k₀ h hh (dirichletSineBasis H hH m) =
      Complex.exp (Complex.I * (h : ℂ) * dirichletModeWavenumber k₀ H m) •
        dirichletSineBasis H hH m := by rw [dirichletPropagator, hilbertDiagOp_basis]

/-- The continuous one-way Dirichlet propagator is a contraction on `L²(0, H)`. -/
theorem norm_dirichletPropagator_le_one (H : ℝ) (hH : 0 < H) (k₀ h : ℝ) (hh : 0 ≤ h) :
    ‖dirichletPropagator H hH k₀ h hh‖ ≤ 1 := by
  rw [dirichletPropagator]; exact norm_hilbertDiagOp_le ..

/-- Zero-step propagation is the identity operator on `L²(0, H)`. -/
@[simp] theorem dirichletPropagator_zero (H : ℝ) (hH : 0 < H) (k₀ : ℝ) :
    dirichletPropagator H hH k₀ 0 le_rfl =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo 0 H))) := by
  refine ContinuousLinearMap.ext fun u ↦ (dirichletSineBasis H hH).repr.injective ?_
  ext m; simp

/-- Semigroup property of forward one-way propagation on `L²(0, H)`. -/
theorem dirichletPropagator_add (H : ℝ) (hH : 0 < H) (k₀ h₁ h₂ : ℝ) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) :
    (dirichletPropagator H hH k₀ h₁ hh₁).comp (dirichletPropagator H hH k₀ h₂ hh₂) =
      dirichletPropagator H hH k₀ (h₁ + h₂) (add_nonneg hh₁ hh₂) := by
  refine ContinuousLinearMap.ext fun u ↦ (dirichletSineBasis H hH).repr.injective ?_
  ext m
  simp only [ContinuousLinearMap.comp_apply, dirichletPropagator_repr, ← mul_assoc,
    ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Propagating modes `((m + 1) π / H ≤ k₀)` are transported isometrically (norm `1`). -/
theorem norm_dirichletPropagator_basis_propagating (H : ℝ) (hH : 0 < H) (k₀ h : ℝ) (hh : 0 ≤ h)
    (m : ℕ) (hprop : ((m + 1 : ℕ) : ℝ) * Real.pi / H ≤ k₀) :
    ‖dirichletPropagator H hH k₀ h hh (dirichletSineBasis H hH m)‖ = 1 := by
  rw [dirichletPropagator_basis, norm_smul, (dirichletSineBasis H hH).orthonormal.1 m, mul_one,
    dirichletModeWavenumber_def, Complex.norm_exp]
  split_ifs; simp [Complex.mul_re]

end ContinuousDirichletPropagator

/-! ### 5. Non-Vacuity and Resonance-Sharpness Witnesses -/
section Witnesses
/-- Non-vacuity witness: for `b̃ = i` (`im ≠ 0`), all three symbols are everywhere nonzero. -/
theorem isovel_nonresonance_witness_I : (∀ n : ℤ, periodicSymbol 1 Complex.I n ≠ 0) ∧
    (∀ m : ℕ, dirichletSymbol 1 Complex.I m ≠ 0) ∧ (∀ m : ℕ, neumannSymbol 1 Complex.I m ≠ 0) :=
  ⟨fun n ↦ periodicSymbol_ne_zero_of_im_ne_zero 1 one_ne_zero n,
   fun m ↦ dirichletSymbol_ne_zero_of_im_ne_zero 1 one_ne_zero m,
   fun m ↦ neumannSymbol_ne_zero_of_im_ne_zero 1 one_ne_zero m⟩

/-- Sharpness witness: positive real `b̃` can hit exact spectral resonances where the symbol
vanishes (`dirichletSymbol 1 (1 / π²) 0 = 0`, `neumannSymbol 1 (1 / π²) 1 = 0`, and
`periodicSymbol 1 (1 / (2 π)²) 1 = 0`). -/
theorem symbol_resonance_witness : dirichletSymbol 1 ((1 / Real.pi ^ 2 : ℝ) : ℂ) 0 = 0 ∧
    neumannSymbol 1 ((1 / Real.pi ^ 2 : ℝ) : ℂ) 1 = 0 ∧
    periodicSymbol 1 ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) 1 = 0 := by
  simp [dirichletSymbol_def, neumannSymbol_def, periodicSymbol_eq]
end Witnesses

end Papers.arxiv_2511_03343
