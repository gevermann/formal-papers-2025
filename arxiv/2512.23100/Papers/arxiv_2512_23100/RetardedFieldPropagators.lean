module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon-Hwi Kim, "Phase Space Formulation of
   S-matrix", arXiv:2512.23100 (v1), https://arxiv.org/abs/2512.23100. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Noncommutative.MoyalDeformation.MultivarExpStar
public import Papers.arxiv_2512_23100.MagnusGraphs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp

/-!
# Appendix QFT: Retarded Oscillator and Klein–Gordon Field Propagators

Formalizes `\App{QFT}` (`app.tex:853-1788`) of Joon-Hwi Kim,
*Phase Space Formulation of S-matrix* (`arXiv:2512.23100v1`), under standard Lean axioms:

1. **1D harmonic oscillator propagators**: interaction-picture coordinate `x̃(t)`, Wick star
   contraction `\eqref{app.1W}`, Wightman and Pauli–Jordan functions `\eqref{app.1PJ}`,
   `\eqref{app.1explicit}`, `\eqref{app.1brs}`, polynomial potential chain rule `\eqref{recap.1}`,
   retarded propagators `\eqref{Gret}`, homogeneous ODEs, and the distributional Green's function
   theorem.
2. **Multi-mode Klein–Gordon field in `d = 1 + d'` dimensions**: dispersion `ω(k) = √(‖k‖² + μ²)`,
   mode-weighted Wick star product `\eqref{a2.star}`, interaction-picture field `\eqref{a2.intphi}`,
   Wightman and Pauli–Jordan functions `\eqref{phi.W}`, `\eqref{phi.PJ}`, `\eqref{app.2brs}`,
   homogeneous Klein–Gordon PDE, per-mode distributional retarded Green's function, potential chain
   rule `\eqref{recap.2}` / `\eqref{recap.QFT}`, and cubic potential `\eqref{chi2.QFT}`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2512_23100

section SharedChainHelpers

open MvPolynomial FormalStarSeries

private theorem pderiv_aeval_poly {ι : Type*} (i : ι) (f : MvPolynomial ι ℂ)
    (v : Polynomial ℂ) :
    pderiv (R := ℂ) i (Polynomial.aeval f v) =
      Polynomial.aeval f (Polynomial.derivative v) * pderiv (R := ℂ) i f := by
  induction v using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n c =>
    rcases n with _ | n
    · simp
    · have hderiv_pow : ∀ k : ℕ, pderiv (R := ℂ) i (f ^ (k + 1)) =
          ((k + 1 : ℕ) : ℂ) • (f ^ k * pderiv (R := ℂ) i f) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ, pderiv_mul, ihk]
          simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, Nat.cast_add, Nat.cast_one]
          have hC : (C ((k : ℂ) + 1 + 1) : MvPolynomial ι ℂ) = C ((k : ℂ) + 1) + 1 := by
            simp only [map_add, map_one]
          rw [hC]; ring
      simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial,
        Nat.add_sub_cancel, MvPolynomial.algebraMap_eq, pderiv_mul, pderiv_C, zero_mul, zero_add,
        hderiv_pow n, Algebra.smul_def, map_natCast, map_mul]
      ring

private theorem multivarExpStarCoeffs_one_aeval {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (f g : MvPolynomial ι ℂ) (v₁ v₂ : Polynomial ℂ) :
    LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := ι)) M 1
        (Polynomial.aeval f v₁) (Polynomial.aeval g v₂) =
      Polynomial.aeval f (Polynomial.derivative v₁) *
        LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := ι)) M 1 f g *
        Polynomial.aeval g (Polynomial.derivative v₂) := by
  simp only [LinearMap.multivarExpStarCoeffs_one_apply_apply, pderiv_aeval_poly,
    Finset.mul_sum, Finset.sum_mul, Algebra.smul_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring

private theorem iterate_pderiv_eq_zero_of_all_two {ι : Type*} (f : MvPolynomial ι ℂ)
    (hf : ∀ i j : ι, pderiv (R := ℂ) i (pderiv (R := ℂ) j f) = 0) :
    ∀ {m : ℕ} (I : Fin (m + 2) → ι),
      LinearMap.iterDeriv (pderiv (R := ℂ) (σ := ι)) I f = 0 := by
  intro m I
  induction m with
  | zero =>
    rw [LinearMap.iterDeriv_succ_apply, LinearMap.iterDeriv_succ_apply,
      LinearMap.iterDeriv_zero_apply]
    exact hf (I 0) (I 1)
  | succ k ih =>
    rw [LinearMap.iterDeriv_succ_apply, ih (fun r ↦ I r.succ), map_zero]

private theorem multivarExpStarCoeffs_succ_succ_eq_zero_of_two {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) {f : MvPolynomial ι ℂ}
    (hf : ∀ i j : ι, pderiv (R := ℂ) i (pderiv (R := ℂ) j f) = 0)
    (m : ℕ) (g : MvPolynomial ι ℂ) :
    LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := ι)) M (m + 2) f g = 0 := by
  rw [LinearMap.multivarExpStarCoeffs_apply_apply]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun J _ ↦ ?_)
  rw [iterate_pderiv_eq_zero_of_all_two f hf I, zero_mul, smul_zero]

private theorem coeff_constLinear_mul_constLinear {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (n : ℕ) (f g : MvPolynomial ι ℂ) :
    (constLinear (LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := ι)) M) f *
      constLinear (LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := ι)) M) g).coeff n =
      LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := ι)) M n f g := by
  have : Fact (LinearMap.IsStarProductCoeffs
      (LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := ι)) M)) :=
    ⟨LinearMap.isStarProductCoeffs_multivarExpStarCoeffs _ pderiv_comm M⟩
  rw [FormalStarSeries.coeff_mul, Finset.sum_eq_single (n, 0)]
  · simp [coeff_zero_constLinear]
  · rintro ⟨i1, i2⟩ hi hne
    refine Finset.sum_eq_zero fun ⟨j1, j2⟩ hj ↦ ?_
    rw [Finset.mem_antidiagonal] at hi hj
    rcases j1 with _ | j1 <;> rcases j2 with _ | j2
    · exact (hne (Prod.ext (by omega) (by omega))).elim
    all_goals simp [coeff_succ_constLinear]
  · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (add_zero n))).elim

private theorem constLinear_mul_eq_of_deg_one {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) {f g w : MvPolynomial ι ℂ}
    (hf : ∀ i j : ι, pderiv (R := ℂ) i (pderiv (R := ℂ) j f) = 0)
    (hw : LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := ι)) M 1 f g = w) :
    let c := LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := ι)) M
    constLinear c f * constLinear c g =
      constLinear c (f * g) + formalParam c * constLinear c w := by
  intro c
  have : Fact (LinearMap.IsStarProductCoeffs c) :=
    ⟨LinearMap.isStarProductCoeffs_multivarExpStarCoeffs _ pderiv_comm M⟩
  refine ext_coeff fun n ↦ ?_
  rw [coeff_constLinear_mul_constLinear, FormalStarSeries.coeff_add]
  rcases n with _ | _ | n
  · simp [coeff_zero_constLinear]
  · simp [coeff_constLinear, coeff_succ_formalParam_mul, hw]
  · rw [coeff_succ_constLinear, zero_add, coeff_succ_formalParam_mul (n + 1),
      coeff_succ_constLinear]
    exact multivarExpStarCoeffs_succ_succ_eq_zero_of_two M hf n g

end SharedChainHelpers

/-! ### Section 1: 1D Harmonic Oscillator Propagators (`app.tex:940-1214`) -/

section OscillatorPropagators

open MvPolynomial FormalStarSeries

/-- Wick tensor `[[0, 1], [0, 0]]` on 1D oscillator variables `(a, ā)`. -/
def oscWickTensor : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
theorem oscWickTensor_def : oscWickTensor = Matrix.of ![![0, 1], ![0, 0]] := by rfl
@[simp, grind =] theorem oscWickTensor_apply (i j : Fin 2) :
    oscWickTensor i j = Matrix.of ![![0, 1], ![0, 0]] i j := by rfl

/-- Poisson tensor `[[0, -i], [i, 0]]` on 1D oscillator variables `(a, ā)`. -/
noncomputable def oscPoissonTensor : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, -Complex.I], ![Complex.I, 0]]
theorem oscPoissonTensor_def :
    oscPoissonTensor = Matrix.of ![![0, -Complex.I], ![Complex.I, 0]] := by rfl
@[simp, grind =] theorem oscPoissonTensor_apply (i j : Fin 2) :
    oscPoissonTensor i j = Matrix.of ![![0, -Complex.I], ![Complex.I, 0]] i j := by rfl

/-- 1D Wick normal-ordering star-product cochains on `MvPolynomial (Fin 2) ℂ`. -/
noncomputable def oscWickStarCoeffs : ℕ → MvPolynomial (Fin 2) ℂ →ₗ[ℂ]
    MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ :=
  LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin 2)) oscWickTensor
theorem oscWickStarCoeffs_def : oscWickStarCoeffs =
    LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin 2)) oscWickTensor := by rfl
instance instFactIsStarProductCoeffsOscWick :
    Fact (LinearMap.IsStarProductCoeffs oscWickStarCoeffs) :=
  ⟨LinearMap.isStarProductCoeffs_multivarExpStarCoeffs _ pderiv_comm oscWickTensor⟩

/-- 1D oscillator Wightman bracket `{f, g}^+`. -/
noncomputable def oscWightmanBracket : MvPolynomial (Fin 2) ℂ →ₗ[ℂ]
    MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ := oscWickStarCoeffs 1
theorem oscWightmanBracket_def : oscWightmanBracket = oscWickStarCoeffs 1 := by rfl

/-- 1D oscillator transposed Wightman bracket `{f, g}^-`. -/
noncomputable def oscTransposedWightmanBracket : MvPolynomial (Fin 2) ℂ →ₗ[ℂ]
    MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ :=
  LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin 2)) oscWickTensorᵀ 1
theorem oscTransposedWightmanBracket_def : oscTransposedWightmanBracket =
    LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin 2)) oscWickTensorᵀ 1 := by rfl

/-- 1D oscillator Poisson bracket `{f, g}`. -/
noncomputable def oscPoissonBracket : MvPolynomial (Fin 2) ℂ →ₗ[ℂ]
    MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ :=
  LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin 2)) oscPoissonTensor 1
theorem oscPoissonBracket_def : oscPoissonBracket =
    LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin 2)) oscPoissonTensor 1 := by rfl

@[simp, grind =] theorem oscTransposedWightmanBracket_apply (f g : MvPolynomial (Fin 2) ℂ) :
    oscTransposedWightmanBracket f g = oscWightmanBracket g f := by
  rw [oscTransposedWightmanBracket_def, oscWightmanBracket_def, oscWickStarCoeffs_def,
    LinearMap.multivarExpStarCoeffs_transpose]

theorem oscPoissonBracket_eq_wightman (f g : MvPolynomial (Fin 2) ℂ) :
    oscPoissonBracket f g =
      Complex.I⁻¹ • (oscWightmanBracket f g - oscTransposedWightmanBracket f g) := by
  have hmat : oscPoissonTensor = Complex.I⁻¹ • (oscWickTensor - oscWickTensorᵀ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.inv_I]
  rw [oscPoissonBracket_def, hmat, oscWightmanBracket_def, oscTransposedWightmanBracket_def,
    oscWickStarCoeffs_def]
  simp only [LinearMap.multivarExpStarCoeffs_one_apply_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, mul_smul, sub_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.smul_sum]

/-- Interaction-picture position coordinate `x̃(t) = (a e^{-iωt} + ā e^{iωt}) / √(2mω)`. -/
noncomputable def oscPosInt (m ω t : ℝ) : MvPolynomial (Fin 2) ℂ :=
  C ((√(2 * m * ω) : ℂ)⁻¹) *
    (C (Complex.exp (-Complex.I * ω * t)) * X 0 + C (Complex.exp (Complex.I * ω * t)) * X 1)
theorem oscPosInt_def (m ω t : ℝ) :
    oscPosInt m ω t = C ((√(2 * m * ω) : ℂ)⁻¹) *
      (C (Complex.exp (-Complex.I * ω * t)) * X 0 + C (Complex.exp (Complex.I * ω * t)) * X 1) :=
  by rfl

/-- 1D Wightman function `W(t₁, t₂) = e^{-iω(t₁ - t₂)} / (2mω)` (`\eqref{app.1explicit}`). -/
noncomputable def oscWightman (m ω t₁ t₂ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ω * (t₁ - t₂)) / (2 * m * ω)
theorem oscWightman_def (m ω t₁ t₂ : ℝ) :
    oscWightman m ω t₁ t₂ = Complex.exp (-Complex.I * ω * (t₁ - t₂)) / (2 * m * ω) := by rfl

/-- 1D Pauli–Jordan function `Δ(t₁, t₂) = -sin(ω(t₁ - t₂)) / (mω)` (`\eqref{app.1explicit}`). -/
noncomputable def oscPauliJordan (m ω t₁ t₂ : ℝ) : ℝ := -Real.sin (ω * (t₁ - t₂)) / (m * ω)
theorem oscPauliJordan_def (m ω t₁ t₂ : ℝ) :
    oscPauliJordan m ω t₁ t₂ = -Real.sin (ω * (t₁ - t₂)) / (m * ω) := by rfl

/-- Antisymmetry `Δ(t₁, t₂) = -Δ(t₂, t₁)`. -/
theorem oscPauliJordan_antisymm (m ω t₁ t₂ : ℝ) :
    oscPauliJordan m ω t₁ t₂ = -oscPauliJordan m ω t₂ t₁ := by
  rw [oscPauliJordan_def, oscPauliJordan_def,
    show ω * (t₁ - t₂) = -(ω * (t₂ - t₁)) by ring, Real.sin_neg]; ring

/-- Decomposition `Δ(t₁, t₂) = (W(t₁, t₂) - W(t₂, t₁)) / i` (`\eqref{app.1PJ}`). -/
theorem oscPauliJordan_eq_wightman {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (t₁ t₂ : ℝ) :
    (oscPauliJordan m ω t₁ t₂ : ℂ) =
      Complex.I⁻¹ * (oscWightman m ω t₁ t₂ - oscWightman m ω t₂ t₁) := by
  rw [oscPauliJordan_def, oscWightman_def, oscWightman_def]
  set θ : ℝ := ω * (t₁ - t₂)
  have hexp1 : Complex.exp (-Complex.I * ω * (t₁ - t₂)) =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast [θ]; ring
  have hexp2 : Complex.exp (-Complex.I * ω * (t₂ - t₁)) =
      Complex.exp ((θ : ℂ) * Complex.I) := by congr 1; push_cast [θ]; ring
  rw [hexp1, hexp2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg]
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  push_cast
  field_simp [hmC, hωC, Complex.I_ne_zero]
  ring

private theorem pderiv_oscPosInt_zero (m ω t : ℝ) :
    pderiv (R := ℂ) (0 : Fin 2) (oscPosInt m ω t) =
      C ((√(2 * m * ω) : ℂ)⁻¹ * Complex.exp (-Complex.I * ω * t)) := by
  rw [oscPosInt_def, pderiv_mul, pderiv_C, zero_mul, zero_add, map_add, pderiv_mul, pderiv_C,
    zero_mul, zero_add, pderiv_X_self, mul_one, pderiv_mul, pderiv_C, zero_mul, zero_add,
    pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero, ← C_mul]

private theorem pderiv_oscPosInt_one (m ω t : ℝ) :
    pderiv (R := ℂ) (1 : Fin 2) (oscPosInt m ω t) =
      C ((√(2 * m * ω) : ℂ)⁻¹ * Complex.exp (Complex.I * ω * t)) := by
  rw [oscPosInt_def, pderiv_mul, pderiv_C, zero_mul, zero_add, map_add, pderiv_mul, pderiv_C,
    zero_mul, zero_add, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, zero_add,
    pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_X_self, mul_one, ← C_mul]

private theorem pderiv_pderiv_oscPosInt (m ω t : ℝ) (i j : Fin 2) :
    pderiv (R := ℂ) i (pderiv (R := ℂ) j (oscPosInt m ω t)) = 0 := by
  fin_cases j
  · change pderiv i (pderiv (0 : Fin 2) (oscPosInt m ω t)) = 0
    rw [pderiv_oscPosInt_zero, pderiv_C]
  · change pderiv i (pderiv (1 : Fin 2) (oscPosInt m ω t)) = 0
    rw [pderiv_oscPosInt_one, pderiv_C]

private theorem inv_sqrt_mul_inv_sqrt_two {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) :
    (√(2 * m * ω) : ℂ)⁻¹ * (√(2 * m * ω) : ℂ)⁻¹ = (2 * (m : ℂ) * ω)⁻¹ := by
  have hsq : (√(2 * m * ω) : ℂ) * (√(2 * m * ω) : ℂ) = 2 * (m : ℂ) * ω := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  rw [← mul_inv, hsq]

/-- 1D Wightman bracket evaluation `{x̃(t₁), x̃(t₂)}^+ = W(t₁, t₂)` (`\eqref{app.1brs}`). -/
theorem oscWightmanBracket_oscPosInt {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (t₁ t₂ : ℝ) :
    oscWightmanBracket (oscPosInt m ω t₁) (oscPosInt m ω t₂) =
      C (oscWightman m ω t₁ t₂) := by
  rw [oscWightmanBracket_def, oscWickStarCoeffs_def,
    LinearMap.multivarExpStarCoeffs_one_apply_apply]
  simp only [Fin.sum_univ_two, oscWickTensor_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_smul, one_smul, zero_add, add_zero]
  rw [pderiv_oscPosInt_zero, pderiv_oscPosInt_one, ← C_mul, oscWightman_def]; congr 1
  rw [show (√(2 * m * ω) : ℂ)⁻¹ * Complex.exp (-Complex.I * ω * t₁) *
      ((√(2 * m * ω) : ℂ)⁻¹ * Complex.exp (Complex.I * ω * t₂)) =
      ((√(2 * m * ω) : ℂ)⁻¹ * (√(2 * m * ω) : ℂ)⁻¹) *
        (Complex.exp (-Complex.I * ω * t₁) * Complex.exp (Complex.I * ω * t₂)) by ring,
    inv_sqrt_mul_inv_sqrt_two hm hω, ← Complex.exp_add, div_eq_inv_mul]
  congr 2; ring

/-- 1D Poisson bracket evaluation `{x̃(t₁), x̃(t₂)} = Δ(t₁, t₂)` (`\eqref{app.1brs}`). -/
theorem oscPoissonBracket_oscPosInt {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (t₁ t₂ : ℝ) :
    oscPoissonBracket (oscPosInt m ω t₁) (oscPosInt m ω t₂) =
      C (oscPauliJordan m ω t₁ t₂ : ℂ) := by
  rw [oscPoissonBracket_eq_wightman, oscTransposedWightmanBracket_apply,
    oscWightmanBracket_oscPosInt hm hω t₁ t₂, oscWightmanBracket_oscPosInt hm hω t₂ t₁,
    ← map_sub, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← C_mul,
    oscPauliJordan_eq_wightman hm hω]

/-- Wick star product contraction `\eqref{app.1W}`:
`x̃(t₁) ⋆ x̃(t₂) = x̃(t₁) x̃(t₂) + ħ W(t₁, t₂)`. -/
theorem oscPosInt_star_mul {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (t₁ t₂ : ℝ) :
    constLinear oscWickStarCoeffs (oscPosInt m ω t₁) *
        constLinear oscWickStarCoeffs (oscPosInt m ω t₂) =
      constLinear oscWickStarCoeffs (oscPosInt m ω t₁ * oscPosInt m ω t₂) +
        formalParam oscWickStarCoeffs *
          constLinear oscWickStarCoeffs (C (oscWightman m ω t₁ t₂)) :=
  constLinear_mul_eq_of_deg_one oscWickTensor (pderiv_pderiv_oscPosInt m ω t₁)
    (oscWightmanBracket_oscPosInt hm hω t₁ t₂)

/-- 1D retarded propagator `G_ret(t₁, t₂) = Δ(t₁, t₂) Θ(t₁, t₂)` (`\eqref{Gret0}`). -/
noncomputable def oscRetardedGreen (m ω t₁ t₂ : ℝ) : ℝ :=
  oscPauliJordan m ω t₁ t₂ * heaviside t₁ t₂
theorem oscRetardedGreen_def (m ω t₁ t₂ : ℝ) :
    oscRetardedGreen m ω t₁ t₂ = oscPauliJordan m ω t₁ t₂ * heaviside t₁ t₂ := by rfl

/-- 1D positive-frequency retarded propagator `G_ret^+(t₁, t₂) = W(t₁, t₂) Θ(t₁, t₂)`
(`\eqref{Gretp}`). -/
noncomputable def oscRetardedGreenPos (m ω t₁ t₂ : ℝ) : ℂ :=
  oscWightman m ω t₁ t₂ * heaviside t₁ t₂
theorem oscRetardedGreenPos_def (m ω t₁ t₂ : ℝ) :
    oscRetardedGreenPos m ω t₁ t₂ = oscWightman m ω t₁ t₂ * heaviside t₁ t₂ := by rfl

/-- 1D negative-frequency retarded propagator `G_ret^-(t₁, t₂) = W(t₂, t₁) Θ(t₁, t₂)`
(`\eqref{Gretm}`). -/
noncomputable def oscRetardedGreenNeg (m ω t₁ t₂ : ℝ) : ℂ :=
  oscWightman m ω t₂ t₁ * heaviside t₁ t₂
theorem oscRetardedGreenNeg_def (m ω t₁ t₂ : ℝ) :
    oscRetardedGreenNeg m ω t₁ t₂ = oscWightman m ω t₂ t₁ * heaviside t₁ t₂ := by rfl

/-- Retarded decomposition `G_ret = (G_ret^+ - G_ret^-) / i` (`\eqref{Gret.decomp}`). -/
theorem oscRetardedGreen_eq_decomp {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (t₁ t₂ : ℝ) :
    (oscRetardedGreen m ω t₁ t₂ : ℂ) =
      Complex.I⁻¹ * (oscRetardedGreenPos m ω t₁ t₂ - oscRetardedGreenNeg m ω t₁ t₂) := by
  rw [oscRetardedGreen_def, Complex.ofReal_mul, oscPauliJordan_eq_wightman hm hω,
    oscRetardedGreenPos_def, oscRetardedGreenNeg_def]; ring

/-- Chain rule for the 1D Wightman bracket (`\eqref{recapp.1}` integrand). -/
theorem oscWightmanBracket_oscPosInt_aeval_mul_heaviside {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (t₁ t₂ : ℝ) (v₁ v₂ : Polynomial ℂ) :
    oscWightmanBracket (Polynomial.aeval (oscPosInt m ω t₁) v₁)
        (Polynomial.aeval (oscPosInt m ω t₂) v₂) * C (heaviside t₁ t₂ : ℂ) =
      Polynomial.aeval (oscPosInt m ω t₁) (Polynomial.derivative v₁) *
        C (oscRetardedGreenPos m ω t₁ t₂) *
        Polynomial.aeval (oscPosInt m ω t₂) (Polynomial.derivative v₂) := by
  rw [oscWightmanBracket_def, oscWickStarCoeffs_def, multivarExpStarCoeffs_one_aeval,
    ← oscWickStarCoeffs_def, ← oscWightmanBracket_def, oscWightmanBracket_oscPosInt hm hω t₁ t₂,
    oscRetardedGreenPos_def, C_mul]; ring

/-- Chain rule for the 1D transposed Wightman bracket (`\eqref{recapm.1}` integrand). -/
theorem oscTransposedWightmanBracket_oscPosInt_aeval_mul_heaviside {m ω : ℝ} (hm : 0 < m)
    (hω : 0 < ω) (t₁ t₂ : ℝ) (v₁ v₂ : Polynomial ℂ) :
    oscTransposedWightmanBracket (Polynomial.aeval (oscPosInt m ω t₁) v₁)
        (Polynomial.aeval (oscPosInt m ω t₂) v₂) * C (heaviside t₁ t₂ : ℂ) =
      Polynomial.aeval (oscPosInt m ω t₁) (Polynomial.derivative v₁) *
        C (oscRetardedGreenNeg m ω t₁ t₂) *
        Polynomial.aeval (oscPosInt m ω t₂) (Polynomial.derivative v₂) := by
  rw [oscTransposedWightmanBracket_def, multivarExpStarCoeffs_one_aeval,
    ← oscTransposedWightmanBracket_def, oscTransposedWightmanBracket_apply,
    oscWightmanBracket_oscPosInt hm hω t₂ t₁, oscRetardedGreenNeg_def, C_mul]; ring

/-- Chain rule for the 1D Poisson bracket (`\eqref{recap0.1}` integrand). -/
theorem oscPoissonBracket_oscPosInt_aeval_mul_heaviside {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (t₁ t₂ : ℝ) (v₁ v₂ : Polynomial ℂ) :
    oscPoissonBracket (Polynomial.aeval (oscPosInt m ω t₁) v₁)
        (Polynomial.aeval (oscPosInt m ω t₂) v₂) * C (heaviside t₁ t₂ : ℂ) =
      Polynomial.aeval (oscPosInt m ω t₁) (Polynomial.derivative v₁) *
        C (oscRetardedGreen m ω t₁ t₂ : ℂ) *
        Polynomial.aeval (oscPosInt m ω t₂) (Polynomial.derivative v₂) := by
  rw [oscPoissonBracket_def, multivarExpStarCoeffs_one_aeval, ← oscPoissonBracket_def,
    oscPoissonBracket_oscPosInt hm hω t₁ t₂, oscRetardedGreen_def, Complex.ofReal_mul, C_mul]; ring

private theorem hasDerivAt_oscWightman (m ω t₂ t₁ : ℝ) :
    HasDerivAt (fun t ↦ oscWightman m ω t t₂)
      ((-Complex.I * ω) * oscWightman m ω t₁ t₂) t₁ := by
  have hsub : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - (t₂ : ℂ)) 1 t₁ := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t₁)).sub_const (t₂ : ℂ)
  have hlin : HasDerivAt (fun t : ℝ ↦ -Complex.I * (ω : ℂ) * ((t : ℂ) - (t₂ : ℂ)))
      (-Complex.I * (ω : ℂ)) t₁ := by simpa using hsub.const_mul (-Complex.I * (ω : ℂ))
  have hdiv := ((Complex.hasDerivAt_exp _).comp t₁ hlin).div_const (2 * (m : ℂ) * ω)
  dsimp only [Function.comp_apply] at hdiv
  have hfn : (fun x : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * ((x : ℂ) - t₂)) /
        (2 * (m : ℂ) * ω)) =
      fun t ↦ oscWightman m ω t t₂ := funext fun t ↦ (oscWightman_def m ω t t₂).symm
  rw [hfn] at hdiv
  exact hdiv.congr_deriv (by rw [oscWightman_def]; ring)

/-- Homogeneous ODE `m (-∂²_{t₁} - ω²) W(t₁, t₂) = 0` (`app.tex:1164-1171`). -/
theorem oscWightman_homogeneous_ode {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (t₁ t₂ : ℝ) :
    (m : ℂ) * (-deriv (deriv (fun t ↦ oscWightman m ω t t₂)) t₁ -
      (ω : ℂ) ^ 2 * oscWightman m ω t₁ t₂) = 0 := by
  have h1 : deriv (fun t ↦ oscWightman m ω t t₂) =
      fun t ↦ (-Complex.I * (ω : ℂ)) * oscWightman m ω t t₂ :=
    funext fun t ↦ (hasDerivAt_oscWightman m ω t₂ t).deriv
  have h2 : deriv (deriv (fun t ↦ oscWightman m ω t t₂)) t₁ =
      (-Complex.I * (ω : ℂ)) * ((-Complex.I * (ω : ℂ)) * oscWightman m ω t₁ t₂) := by
    rw [h1]; exact ((hasDerivAt_oscWightman m ω t₂ t₁).const_mul (-Complex.I * (ω : ℂ))).deriv
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  rw [h2, oscWightman_def]
  field_simp [hmC, hωC]
  rw [Complex.I_sq]; ring

private theorem hasDerivAt_oscPauliJordan {m ω : ℝ} (hω : 0 < ω) (t₂ t₁ : ℝ) :
    HasDerivAt (fun t ↦ oscPauliJordan m ω t t₂) (-Real.cos (ω * (t₁ - t₂)) / m) t₁ := by
  have hsin := (Real.hasDerivAt_sin _).comp t₁
    (by simpa using ((hasDerivAt_id t₁).sub_const t₂).const_mul ω)
  have hneg := hsin.neg.div_const (m * ω)
  have hfn : (fun x ↦ -Real.sin (ω * (x - t₂)) / (m * ω)) = fun t ↦ oscPauliJordan m ω t t₂ :=
    funext fun t ↦ (oscPauliJordan_def m ω t t₂).symm
  rw [← hfn]
  exact hneg.congr_deriv (by field_simp [hω.ne'])

private theorem hasDerivAt_cos_div {m ω : ℝ} (t₂ t₁ : ℝ) :
    HasDerivAt (fun t ↦ -Real.cos (ω * (t - t₂)) / m)
      (ω * Real.sin (ω * (t₁ - t₂)) / m) t₁ := by
  have hcos := (Real.hasDerivAt_cos _).comp t₁
    (by simpa using ((hasDerivAt_id t₁).sub_const t₂).const_mul ω)
  exact hcos.neg.div_const m |>.congr_deriv (by ring)

/-- Homogeneous ODE `m (-∂²_{t₁} - ω²) Δ(t₁, t₂) = 0` (`app.tex:1173-1181`). -/
theorem oscPauliJordan_homogeneous_ode {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (t₁ t₂ : ℝ) :
    m * (-deriv (deriv (fun t ↦ oscPauliJordan m ω t t₂)) t₁ -
      ω ^ 2 * oscPauliJordan m ω t₁ t₂) = 0 := by
  have h1 : deriv (fun t ↦ oscPauliJordan m ω t t₂) = fun t ↦ -Real.cos (ω * (t - t₂)) / m :=
    funext fun t ↦ (hasDerivAt_oscPauliJordan hω t₂ t).deriv
  have h2 : deriv (deriv (fun t ↦ oscPauliJordan m ω t t₂)) t₁ =
      ω * Real.sin (ω * (t₁ - t₂)) / m := by rw [h1]; exact (hasDerivAt_cos_div t₂ t₁).deriv
  rw [h2, oscPauliJordan_def]; field_simp [hm.ne', hω.ne']; ring

/-- Distributional retarded Green's function theorem (`app.tex:1187-1201`):
for every compactly supported `C²` test function `φ : ℝ → ℝ`,
`∫ t₁, G_ret(t₁, t₂) * (m * (-φ''(t₁) - ω² φ(t₁))) = φ(t₂)`. -/
theorem oscRetardedGreen_integral_eq {m ω t₂ : ℝ} (hm : 0 < m) (hω : 0 < ω)
    {φ : ℝ → ℝ} (hsupp : HasCompactSupport φ) (hC2 : ContDiff ℝ 2 φ) :
    ∫ t₁ : ℝ, oscRetardedGreen m ω t₁ t₂ * (m * (-deriv (deriv φ) t₁ - ω ^ 2 * φ t₁)) =
      φ t₂ := by
  let Δ : ℝ → ℝ := fun t ↦ oscPauliJordan m ω t t₂
  let Δ' : ℝ → ℝ := fun t ↦ -Real.cos (ω * (t - t₂)) / m
  let Lφ : ℝ → ℝ := fun t ↦ m * (-deriv (deriv φ) t - ω ^ 2 * φ t)
  let g : ℝ → ℝ := fun t ↦ Δ t * Lφ t
  have hC1_deriv : ContDiff ℝ 1 (deriv φ) := ((contDiff_succ_iff_deriv (n := 1)).mp hC2).2.2
  have hφ_diff : Differentiable ℝ φ := hC2.differentiable (by norm_num)
  have hφ'_diff : Differentiable ℝ (deriv φ) := hC2.differentiable_deriv_two
  have hφ''_cont : Continuous (deriv (deriv φ)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hC1_deriv).2.2.continuous
  have hΔ_cont : Continuous Δ :=
    ((Real.continuous_sin.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).neg.div_const (m * ω))
  have hg_cont : Continuous g :=
    hΔ_cont.mul (continuous_const.mul (hφ''_cont.neg.sub (continuous_const.mul hC2.continuous)))
  have hφ_ev_zero : ∀ t, t ∉ tsupport φ → φ t = 0 ∧ deriv φ t = 0 ∧ deriv (deriv φ) t = 0 := by
    intro t ht
    have hev : φ =ᶠ[nhds t] (fun _ ↦ (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp ht
    have hφ'ev : deriv φ =ᶠ[nhds t] (fun _ ↦ (0 : ℝ)) :=
      hev.eventually_nhds.mono fun y hy ↦ (Filter.EventuallyEq.deriv hy).eq_of_nhds.trans
        (deriv_const y (0 : ℝ))
    exact ⟨hev.eq_of_nhds, hφ'ev.eq_of_nhds,
      (Filter.EventuallyEq.deriv hφ'ev).eq_of_nhds.trans (deriv_const t (0 : ℝ))⟩
  have h_heaviside : ∀ t₁, heaviside t₁ t₂ = if t₁ > t₂ then 1 else 0 :=
    fun t₁ ↦ heaviside_def t₁ t₂
  have hint_ind :
      (fun t₁ : ℝ ↦ oscRetardedGreen m ω t₁ t₂ * Lφ t₁) = (Set.Ioi t₂).indicator g := by
    funext t₁; rw [oscRetardedGreen_def, h_heaviside t₁]
    by_cases hgt : t₁ > t₂
    · simp [g, Δ, hgt]
    · simp [hgt]
  obtain ⟨R₀, _, hR₀⟩ := hsupp.isCompact.isBounded.exists_pos_norm_le
  set R : ℝ := max (t₂ + 1) (R₀ + 1)
  have ht₂R : t₂ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_off : ∀ t, R ≤ t → t ∉ tsupport φ := fun t ht hmem ↦ by
    have hle := hR₀ t hmem; rw [Real.norm_eq_abs] at hle
    linarith [le_max_right (t₂ + 1) (R₀ + 1), le_abs_self t]
  have hind_eq : (Set.Ioi t₂).indicator g = (Set.Ioc t₂ R).indicator g := by
    funext t; by_cases h1 : t ∈ Set.Ioi t₂
    · by_cases h2 : t ≤ R
      · have h12 : t ∈ Set.Ioc t₂ R := ⟨h1, h2⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h12]
      · have hnot : t ∉ Set.Ioc t₂ R := fun hm2 ↦ h2 hm2.2
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem hnot]
        obtain ⟨h0, _, h2'⟩ := hφ_ev_zero t (hR_off t (le_of_not_ge h2))
        simp [g, Lφ, h0, h2']
    · have hnot : t ∉ Set.Ioc t₂ R := fun hm2 ↦ h1 hm2.1
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hnot]
  rw [show (fun t₁ : ℝ ↦ oscRetardedGreen m ω t₁ t₂ * (m * (-deriv (deriv φ) t₁ - ω ^ 2 * φ t₁))) =
      (Set.Ioi t₂).indicator g from hint_ind, hind_eq,
    _root_.MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le ht₂R.le]
  let F : ℝ → ℝ := fun t ↦ -m * Δ t * deriv φ t + m * Δ' t * φ t
  have hF_deriv : ∀ t ∈ Set.uIcc t₂ R, HasDerivAt F (g t) t := fun t _ ↦ by
    have hA : HasDerivAt (fun x ↦ (-m * Δ x) * deriv φ x)
        ((-m * Δ' t) * deriv φ t + (-m * Δ t) * deriv (deriv φ) t) t :=
      ((hasDerivAt_oscPauliJordan hω t₂ t).const_mul (-m)).mul (hφ'_diff t).hasDerivAt
    have hB : HasDerivAt (fun x ↦ (m * Δ' x) * φ x)
        ((m * (ω * Real.sin (ω * (t - t₂)) / m)) * φ t + (m * Δ' t) * deriv φ t) t :=
      ((hasDerivAt_cos_div t₂ t).const_mul m).mul (hφ_diff t).hasDerivAt
    refine (hA.add hB).congr_deriv ?_
    simp only [g, Lφ, Δ, Δ', oscPauliJordan_def]; field_simp [hm.ne', hω.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hg_cont.intervalIntegrable t₂ R)]
  obtain ⟨hφR, hφ'R, _⟩ := hφ_ev_zero R (hR_off R le_rfl)
  have hFR : F R = 0 := by simp [F, hφR, hφ'R]
  have hFt₂ : F t₂ = -φ t₂ := by
    simp only [F, Δ, Δ', oscPauliJordan_def, sub_self, mul_zero, Real.sin_zero, neg_zero, zero_div,
      mul_zero, zero_mul, zero_add, Real.cos_zero]
    field_simp [hm.ne']
  rw [hFR, hFt₂, zero_sub, neg_neg]

end OscillatorPropagators

/-! ### Section 2: Multi-Mode Klein–Gordon Field in `d = 1 + d'` Dimensions (`app.tex:1217-1765`) -/

section KleinGordonPropagators

open MvPolynomial FormalStarSeries

/-- Relativistic dispersion frequency `ω(k) = √(‖k‖² + μ²)` (`app.tex:1270`). -/
noncomputable def kgOmega {d' : ℕ} (μ : ℝ) (kv : EuclideanSpace ℝ (Fin d')) : ℝ :=
  Real.sqrt (‖kv‖ ^ 2 + μ ^ 2)
theorem kgOmega_def {d' : ℕ} (μ : ℝ) (kv : EuclideanSpace ℝ (Fin d')) :
    kgOmega μ kv = Real.sqrt (‖kv‖ ^ 2 + μ ^ 2) := by rfl
theorem kgOmega_pos {d' : ℕ} {μ : ℝ} (hμ : 0 < μ) (kv : EuclideanSpace ℝ (Fin d')) :
    0 < kgOmega μ kv := Real.sqrt_pos.mpr (by positivity)
theorem kgOmega_sq {d' : ℕ} (μ : ℝ) (kv : EuclideanSpace ℝ (Fin d')) :
    (kgOmega μ kv) ^ 2 = ‖kv‖ ^ 2 + μ ^ 2 := Real.sq_sqrt (by positivity)

/-- Weighted mode Wightman tensor `W^{a_i ā_j} = (2 ω(k_i) / w_i) δ_{ij}` (`\eqref{a2.star}`). -/
noncomputable def kgModeWightmanTensor {d' : ℕ} (N : ℕ) (μ : ℝ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) (w : Fin N → ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Matrix.of fun i j ↦
    if h : i.1 < N ∧ i.1 + N = j.1 then
      2 * (kgOmega μ (k ⟨i.1, h.1⟩) : ℂ) / (w ⟨i.1, h.1⟩ : ℂ)
    else 0
theorem kgModeWightmanTensor_def {d' : ℕ} (N : ℕ) (μ : ℝ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) (w : Fin N → ℝ) :
    kgModeWightmanTensor N μ k w = Matrix.of fun i j ↦
      if h : i.1 < N ∧ i.1 + N = j.1 then
        2 * (kgOmega μ (k ⟨i.1, h.1⟩) : ℂ) / (w ⟨i.1, h.1⟩ : ℂ)
      else 0 := by rfl
@[simp, grind =] theorem kgModeWightmanTensor_apply {d' : ℕ} (N : ℕ) (μ : ℝ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) (w : Fin N → ℝ) (i j : Fin (2 * N)) :
    kgModeWightmanTensor N μ k w i j =
      if h : i.1 < N ∧ i.1 + N = j.1 then
        2 * (kgOmega μ (k ⟨i.1, h.1⟩) : ℂ) / (w ⟨i.1, h.1⟩ : ℂ)
      else 0 := by rfl

/-- Weighted mode Poisson tensor `Π = i⁻¹ (W - Wᵀ)` (`\eqref{a2.pb}`). -/
noncomputable def kgModePoissonTensor {d' : ℕ} (N : ℕ) (μ : ℝ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) (w : Fin N → ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Complex.I⁻¹ • (kgModeWightmanTensor N μ k w - (kgModeWightmanTensor N μ k w)ᵀ)
theorem kgModePoissonTensor_def {d' : ℕ} (N : ℕ) (μ : ℝ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) (w : Fin N → ℝ) :
    kgModePoissonTensor N μ k w =
      Complex.I⁻¹ • (kgModeWightmanTensor N μ k w - (kgModeWightmanTensor N μ k w)ᵀ) := by rfl

/-- Multi-mode Klein–Gordon Wick star-product cochains (`\eqref{a2.star}`). -/
noncomputable def kgWickStarCoeffs {d' : ℕ} (N : ℕ) (μ : ℝ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) (w : Fin N → ℝ) :
    ℕ → MvPolynomial (Fin (2 * N)) ℂ →ₗ[ℂ] MvPolynomial (Fin (2 * N)) ℂ →ₗ[ℂ]
      MvPolynomial (Fin (2 * N)) ℂ :=
  LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin (2 * N)))
    (kgModeWightmanTensor N μ k w)
theorem kgWickStarCoeffs_def {d' : ℕ} (N : ℕ) (μ : ℝ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) (w : Fin N → ℝ) :
    kgWickStarCoeffs N μ k w =
      LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin (2 * N)))
        (kgModeWightmanTensor N μ k w) := by rfl
instance instFactIsStarProductCoeffsKGWick {d' : ℕ} (N : ℕ) (μ : ℝ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) (w : Fin N → ℝ) :
    Fact (LinearMap.IsStarProductCoeffs (kgWickStarCoeffs N μ k w)) :=
  ⟨LinearMap.isStarProductCoeffs_multivarExpStarCoeffs _ pderiv_comm
    (kgModeWightmanTensor N μ k w)⟩

/-- Multi-mode Klein–Gordon Wightman bracket `{f, g}^+`. -/
noncomputable def kgWightmanBracket {d' : ℕ} (N : ℕ) (μ : ℝ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) (w : Fin N → ℝ) :
    MvPolynomial (Fin (2 * N)) ℂ →ₗ[ℂ] MvPolynomial (Fin (2 * N)) ℂ →ₗ[ℂ]
      MvPolynomial (Fin (2 * N)) ℂ := kgWickStarCoeffs N μ k w 1
theorem kgWightmanBracket_def {d' : ℕ} (N : ℕ) (μ : ℝ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) (w : Fin N → ℝ) :
    kgWightmanBracket N μ k w = kgWickStarCoeffs N μ k w 1 := by rfl

/-- Multi-mode Klein–Gordon transposed Wightman bracket `{f, g}^-`. -/
noncomputable def kgTransposedWightmanBracket {d' : ℕ} (N : ℕ) (μ : ℝ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) (w : Fin N → ℝ) :
    MvPolynomial (Fin (2 * N)) ℂ →ₗ[ℂ] MvPolynomial (Fin (2 * N)) ℂ →ₗ[ℂ]
      MvPolynomial (Fin (2 * N)) ℂ :=
  LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin (2 * N)))
    (kgModeWightmanTensor N μ k w)ᵀ 1
theorem kgTransposedWightmanBracket_def {d' : ℕ} (N : ℕ) (μ : ℝ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) (w : Fin N → ℝ) :
    kgTransposedWightmanBracket N μ k w =
      LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin (2 * N)))
        (kgModeWightmanTensor N μ k w)ᵀ 1 := by rfl

/-- Multi-mode Klein–Gordon Poisson bracket `{f, g}` (`\eqref{a2.pb}`). -/
noncomputable def kgPoissonBracket {d' : ℕ} (N : ℕ) (μ : ℝ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) (w : Fin N → ℝ) :
    MvPolynomial (Fin (2 * N)) ℂ →ₗ[ℂ] MvPolynomial (Fin (2 * N)) ℂ →ₗ[ℂ]
      MvPolynomial (Fin (2 * N)) ℂ :=
  LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin (2 * N)))
    (kgModePoissonTensor N μ k w) 1
theorem kgPoissonBracket_def {d' : ℕ} (N : ℕ) (μ : ℝ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) (w : Fin N → ℝ) :
    kgPoissonBracket N μ k w =
      LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin (2 * N)))
        (kgModePoissonTensor N μ k w) 1 := by rfl

@[simp, grind =] theorem kgTransposedWightmanBracket_apply {d' : ℕ} (N : ℕ) (μ : ℝ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) (w : Fin N → ℝ)
    (f g : MvPolynomial (Fin (2 * N)) ℂ) :
    kgTransposedWightmanBracket N μ k w f g = kgWightmanBracket N μ k w g f := by
  rw [kgTransposedWightmanBracket_def, kgWightmanBracket_def, kgWickStarCoeffs_def,
    LinearMap.multivarExpStarCoeffs_transpose]

theorem kgPoissonBracket_eq_wightman {d' : ℕ} (N : ℕ) (μ : ℝ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) (w : Fin N → ℝ)
    (f g : MvPolynomial (Fin (2 * N)) ℂ) :
    kgPoissonBracket N μ k w f g =
      Complex.I⁻¹ • (kgWightmanBracket N μ k w f g - kgTransposedWightmanBracket N μ k w f g) := by
  rw [kgPoissonBracket_def, kgModePoissonTensor_def, kgWightmanBracket_def,
    kgTransposedWightmanBracket_def, kgWickStarCoeffs_def]
  simp only [LinearMap.multivarExpStarCoeffs_one_apply_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, mul_smul, sub_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.smul_sum]

/-- Interaction-picture Klein–Gordon field `φ̃^x(t) = φ_I(x)` (`\eqref{a2.intphi}`). -/
noncomputable def kgFieldInt {d' N : ℕ} (μ : ℝ) (k : Fin N → EuclideanSpace ℝ (Fin d'))
    (w : Fin N → ℝ) (x : ℝ × EuclideanSpace ℝ (Fin d')) : MvPolynomial (Fin (2 * N)) ℂ :=
  ∑ i : Fin N, C ((w i : ℂ) / (2 * kgOmega μ (k i))) *
    (C (Complex.exp (-Complex.I * kgOmega μ (k i) * x.1 + Complex.I * inner ℝ (k i) x.2)) *
        X ⟨i.1, by omega⟩ +
      C (Complex.exp (Complex.I * kgOmega μ (k i) * x.1 - Complex.I * inner ℝ (k i) x.2)) *
        X ⟨i.1 + N, by omega⟩)
theorem kgFieldInt_def {d' N : ℕ} (μ : ℝ) (k : Fin N → EuclideanSpace ℝ (Fin d'))
    (w : Fin N → ℝ) (x : ℝ × EuclideanSpace ℝ (Fin d')) :
    kgFieldInt μ k w x = ∑ i : Fin N, C ((w i : ℂ) / (2 * kgOmega μ (k i))) *
      (C (Complex.exp (-Complex.I * kgOmega μ (k i) * x.1 + Complex.I * inner ℝ (k i) x.2)) *
          X ⟨i.1, by omega⟩ +
        C (Complex.exp (Complex.I * kgOmega μ (k i) * x.1 - Complex.I * inner ℝ (k i) x.2)) *
          X ⟨i.1 + N, by omega⟩) := by rfl

/-- Multi-mode Klein–Gordon Wightman function `W(x₁, x₂)` (`\eqref{app.2explicit}`). -/
noncomputable def kgWightman {d' N : ℕ} (μ : ℝ) (k : Fin N → EuclideanSpace ℝ (Fin d'))
    (w : Fin N → ℝ) (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) : ℂ :=
  ∑ i : Fin N, ((w i : ℂ) / (2 * kgOmega μ (k i))) *
    Complex.exp (-Complex.I * kgOmega μ (k i) * (x₁.1 - x₂.1) +
      Complex.I * inner ℝ (k i) (x₁.2 - x₂.2))
theorem kgWightman_def {d' N : ℕ} (μ : ℝ) (k : Fin N → EuclideanSpace ℝ (Fin d'))
    (w : Fin N → ℝ) (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) :
    kgWightman μ k w x₁ x₂ = ∑ i : Fin N, ((w i : ℂ) / (2 * kgOmega μ (k i))) *
      Complex.exp (-Complex.I * kgOmega μ (k i) * (x₁.1 - x₂.1) +
        Complex.I * inner ℝ (k i) (x₁.2 - x₂.2)) := by rfl

/-- Multi-mode Klein–Gordon Pauli–Jordan function `Δ(x₁, x₂)` (`\eqref{app.2explicit}`). -/
noncomputable def kgPauliJordan {d' N : ℕ} (μ : ℝ) (k : Fin N → EuclideanSpace ℝ (Fin d'))
    (w : Fin N → ℝ) (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) : ℝ :=
  ∑ i : Fin N, -(w i) *
    Real.sin (kgOmega μ (k i) * (x₁.1 - x₂.1) - inner ℝ (k i) (x₁.2 - x₂.2)) / kgOmega μ (k i)
theorem kgPauliJordan_def {d' N : ℕ} (μ : ℝ) (k : Fin N → EuclideanSpace ℝ (Fin d'))
    (w : Fin N → ℝ) (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) :
    kgPauliJordan μ k w x₁ x₂ = ∑ i : Fin N, -(w i) *
      Real.sin (kgOmega μ (k i) * (x₁.1 - x₂.1) - inner ℝ (k i) (x₁.2 - x₂.2)) /
        kgOmega μ (k i) := by rfl

/-- Antisymmetry `Δ(x₁, x₂) = -Δ(x₂, x₁)`. -/
theorem kgPauliJordan_antisymm {d' N : ℕ} (μ : ℝ) (k : Fin N → EuclideanSpace ℝ (Fin d'))
    (w : Fin N → ℝ) (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) :
    kgPauliJordan μ k w x₁ x₂ = -kgPauliJordan μ k w x₂ x₁ := by
  simp only [kgPauliJordan_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have harg : kgOmega μ (k i) * (x₁.1 - x₂.1) - inner ℝ (k i) (x₁.2 - x₂.2) =
      -(kgOmega μ (k i) * (x₂.1 - x₁.1) - inner ℝ (k i) (x₂.2 - x₁.2)) := by
    rw [show x₂.2 - x₁.2 = -(x₁.2 - x₂.2) by abel, inner_neg_right]; ring
  rw [harg, Real.sin_neg]; ring

/-- Decomposition `Δ(x₁, x₂) = (W(x₁, x₂) - W(x₂, x₁)) / i` (`\eqref{phi.PJ}`). -/
theorem kgPauliJordan_eq_wightman {d' N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) :
    (kgPauliJordan μ k w x₁ x₂ : ℂ) =
      Complex.I⁻¹ * (kgWightman μ k w x₁ x₂ - kgWightman μ k w x₂ x₁) := by
  rw [kgPauliJordan_def, kgWightman_def, kgWightman_def, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set θ : ℝ := kgOmega μ (k i) * (x₁.1 - x₂.1) - inner ℝ (k i) (x₁.2 - x₂.2)
  have hexp1 : Complex.exp (-Complex.I * kgOmega μ (k i) * (x₁.1 - x₂.1) +
        Complex.I * inner ℝ (k i) (x₁.2 - x₂.2)) =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast [θ]; ring
  have hexp2 : Complex.exp (-Complex.I * kgOmega μ (k i) * (x₂.1 - x₁.1) +
        Complex.I * inner ℝ (k i) (x₂.2 - x₁.2)) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [show x₂.2 - x₁.2 = -(x₁.2 - x₂.2) by abel, inner_neg_right]
    congr 1; push_cast [θ]; ring
  rw [hexp1, hexp2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_sin]
  have hΩ : (kgOmega μ (k i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kgOmega_pos hμ (k i)).ne'
  have hwi : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw i).ne'
  field_simp [hΩ, hwi, Complex.I_ne_zero]
  ring

/-- Normal-ordering contraction of mode ladder variables `\eqref{a2.star}`:
`a_i ⋆ ā_j = a_i ā_j + ħ (2 ω(k_i) / w_i) δ_{ij}`. -/
theorem kgMode_wick_star {d' N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) (i j : Fin N) :
    constLinear (kgWickStarCoeffs N μ k w) (X ⟨i.1, by omega⟩) *
        constLinear (kgWickStarCoeffs N μ k w) (X ⟨j.1 + N, by omega⟩) =
      constLinear (kgWickStarCoeffs N μ k w) (X ⟨i.1, by omega⟩ * X ⟨j.1 + N, by omega⟩) +
        formalParam (kgWickStarCoeffs N μ k w) *
          constLinear (kgWickStarCoeffs N μ k w)
            (C (if i = j then 2 * (kgOmega μ (k i) : ℂ) / (w i : ℂ) else 0)) := by
  refine constLinear_mul_eq_of_deg_one (kgModeWightmanTensor N μ k w)
    (fun a b ↦ by simp only [pderiv_X, Pi.single_apply]; split_ifs <;> simp) ?_
  rw [LinearMap.multivarExpStarCoeffs_one_apply_apply, Finset.sum_eq_single ⟨i.1, by omega⟩,
    Finset.sum_eq_single ⟨j.1 + N, by omega⟩]
  · simp only [pderiv_X_self, mul_one, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    by_cases hij : i = j
    · subst hij
      have hΩ : (kgOmega μ (k i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kgOmega_pos hμ (k i)).ne'
      have hwi : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw i).ne'
      have hentry : kgModeWightmanTensor N μ k w ⟨i.1, by omega⟩ ⟨i.1 + N, by omega⟩ =
          2 * (kgOmega μ (k i) : ℂ) / (w i : ℂ) := by
        rw [kgModeWightmanTensor_apply, eq_div_iff hwi]
        simp only [Fin.isLt, true_and, ↓reduceDIte, Fin.eta]
        field_simp [hΩ, hwi]
      simp only [hentry, ↓reduceIte]
    · have hne : ¬ (i.1 < N ∧ i.1 + N = j.1 + N) := fun ⟨_, h⟩ ↦ hij (Fin.ext (by omega))
      simp only [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), kgModeWightmanTensor_apply,
        dite_eq_right_iff.mpr (fun h ↦ (hne h).elim), map_zero]
  · intro b _ hb; simp [pderiv_X_of_ne hb.symm]
  · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [pderiv_X_of_ne ha.symm]
  · exact fun hm ↦ (hm (Finset.mem_univ _)).elim

private theorem pderiv_kgFieldInt_lt {d' N : ℕ} (μ : ℝ) (k : Fin N → EuclideanSpace ℝ (Fin d'))
    (w : Fin N → ℝ) (x : ℝ × EuclideanSpace ℝ (Fin d')) (m : Fin (2 * N)) (hm : m.1 < N) :
    pderiv (R := ℂ) m (kgFieldInt μ k w x) =
      C (((w ⟨m.1, hm⟩ : ℂ) / (2 * kgOmega μ (k ⟨m.1, hm⟩))) *
        Complex.exp (-Complex.I * kgOmega μ (k ⟨m.1, hm⟩) * x.1 +
          Complex.I * inner ℝ (k ⟨m.1, hm⟩) x.2)) := by
  rw [kgFieldInt_def, map_sum, Finset.sum_eq_single ⟨m.1, hm⟩]
  · have hne1 : (⟨m.1 + N, by omega⟩ : Fin (2 * N)) ≠ m := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have heq0 : (⟨m.1, by omega⟩ : Fin (2 * N)) = m := Fin.ext rfl
    rw [pderiv_mul, pderiv_C, zero_mul, zero_add, map_add, pderiv_mul, pderiv_C, zero_mul,
      zero_add, pderiv_mul, pderiv_C, zero_mul, zero_add, heq0, pderiv_X_self,
      pderiv_X_of_ne hne1, mul_one, mul_zero, add_zero, ← C_mul]
  · intro i _ hi
    have hne0 : (⟨i.1, by omega⟩ : Fin (2 * N)) ≠ m := fun h ↦
      hi (Fin.ext (by simpa using congrArg Fin.val h))
    have hne1 : (⟨i.1 + N, by omega⟩ : Fin (2 * N)) ≠ m := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [pderiv_X_of_ne hne0, pderiv_X_of_ne hne1]
  · exact fun hm' ↦ (hm' (Finset.mem_univ _)).elim

private theorem pderiv_kgFieldInt_ge {d' N : ℕ} (μ : ℝ) (k : Fin N → EuclideanSpace ℝ (Fin d'))
    (w : Fin N → ℝ) (x : ℝ × EuclideanSpace ℝ (Fin d')) (m : Fin (2 * N)) (hm : ¬ m.1 < N) :
    pderiv (R := ℂ) m (kgFieldInt μ k w x) =
      C (((w ⟨m.1 - N, by have := m.isLt; omega⟩ : ℂ) /
          (2 * kgOmega μ (k ⟨m.1 - N, by have := m.isLt; omega⟩))) *
        Complex.exp (Complex.I * kgOmega μ (k ⟨m.1 - N, by have := m.isLt; omega⟩) * x.1 -
          Complex.I * inner ℝ (k ⟨m.1 - N, by have := m.isLt; omega⟩) x.2)) := by
  have hm_lt := m.isLt
  rw [kgFieldInt_def, map_sum, Finset.sum_eq_single ⟨m.1 - N, by omega⟩]
  · have hne0 : (⟨m.1 - N, by omega⟩ : Fin (2 * N)) ≠ m := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have heq1 : (⟨m.1 - N + N, by omega⟩ : Fin (2 * N)) = m := Fin.ext (by dsimp; omega)
    rw [pderiv_mul, pderiv_C, zero_mul, zero_add, map_add, pderiv_mul, pderiv_C, zero_mul,
      zero_add, pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_X_of_ne hne0, heq1,
      pderiv_X_self, mul_zero, zero_add, mul_one, ← C_mul]
  · intro i _ hi
    have hi' : i.1 ≠ m.1 - N := fun hval ↦ hi (Fin.ext hval)
    have hne0 : (⟨i.1, by omega⟩ : Fin (2 * N)) ≠ m := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hne1 : (⟨i.1 + N, by omega⟩ : Fin (2 * N)) ≠ m := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [pderiv_X_of_ne hne0, pderiv_X_of_ne hne1]
  · exact fun hm' ↦ (hm' (Finset.mem_univ _)).elim

private theorem pderiv_pderiv_kgFieldInt {d' N : ℕ} (μ : ℝ) (k : Fin N → EuclideanSpace ℝ (Fin d'))
    (w : Fin N → ℝ) (x : ℝ × EuclideanSpace ℝ (Fin d')) (m₁ m₂ : Fin (2 * N)) :
    pderiv (R := ℂ) m₁ (pderiv (R := ℂ) m₂ (kgFieldInt μ k w x)) = 0 := by
  by_cases hm₂ : m₂.1 < N
  · rw [pderiv_kgFieldInt_lt μ k w x m₂ hm₂, pderiv_C]
  · rw [pderiv_kgFieldInt_ge μ k w x m₂ hm₂, pderiv_C]

/-- Multi-mode Klein–Gordon Wightman bracket `{φ̃(x₁), φ̃(x₂)}^+ = W(x₁, x₂)` (`\eqref{app.2brs}`).
-/
theorem kgWightmanBracket_kgFieldInt {d' N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) :
    kgWightmanBracket N μ k w (kgFieldInt μ k w x₁) (kgFieldInt μ k w x₂) =
      C (kgWightman μ k w x₁ x₂) := by
  rw [kgWightmanBracket_def, kgWickStarCoeffs_def,
    LinearMap.multivarExpStarCoeffs_one_apply_apply]
  have hsum_row : ∀ m₁ : Fin (2 * N),
      (∑ m₂ : Fin (2 * N), kgModeWightmanTensor N μ k w m₁ m₂ •
        (pderiv (R := ℂ) m₁ (kgFieldInt μ k w x₁) *
          pderiv (R := ℂ) m₂ (kgFieldInt μ k w x₂))) =
      if hm₁ : m₁.1 < N then
        C (((w ⟨m₁.1, hm₁⟩ : ℂ) / (2 * kgOmega μ (k ⟨m₁.1, hm₁⟩))) *
          Complex.exp (-Complex.I * kgOmega μ (k ⟨m₁.1, hm₁⟩) * (x₁.1 - x₂.1) +
            Complex.I * inner ℝ (k ⟨m₁.1, hm₁⟩) (x₁.2 - x₂.2)))
      else 0 := fun m₁ ↦ by
    split_ifs with hm₁
    · rw [Finset.sum_eq_single ⟨m₁.1 + N, by omega⟩]
      · have hnot : ¬ (m₁.1 + N < N) := by omega
        rw [kgModeWightmanTensor_apply, dite_eq_left_of_eq_true (eq_true ⟨hm₁, rfl⟩),
          pderiv_kgFieldInt_lt μ k w x₁ m₁ hm₁,
          pderiv_kgFieldInt_ge μ k w x₂ ⟨m₁.1 + N, by omega⟩ hnot]
        have hsub : (⟨m₁.1 + N - N, by omega⟩ : Fin N) = ⟨m₁.1, hm₁⟩ := Fin.ext (by dsimp; omega)
        rw [hsub, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← C_mul, ← C_mul]; congr 1
        have hwi : (w ⟨m₁.1, hm₁⟩ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw _).ne'
        have hΩi : (kgOmega μ (k ⟨m₁.1, hm₁⟩) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (kgOmega_pos hμ _).ne'
        rw [inner_sub_right]
        have hcoef : (2 * (kgOmega μ (k ⟨m₁.1, hm₁⟩) : ℂ) / (w ⟨m₁.1, hm₁⟩ : ℂ)) *
            ((w ⟨m₁.1, hm₁⟩ : ℂ) / (2 * kgOmega μ (k ⟨m₁.1, hm₁⟩)) *
              Complex.exp (-Complex.I * kgOmega μ (k ⟨m₁.1, hm₁⟩) * x₁.1 +
                Complex.I * inner ℝ (k ⟨m₁.1, hm₁⟩) x₁.2) *
            ((w ⟨m₁.1, hm₁⟩ : ℂ) / (2 * kgOmega μ (k ⟨m₁.1, hm₁⟩)) *
              Complex.exp (Complex.I * kgOmega μ (k ⟨m₁.1, hm₁⟩) * x₂.1 -
                Complex.I * inner ℝ (k ⟨m₁.1, hm₁⟩) x₂.2))) =
            ((w ⟨m₁.1, hm₁⟩ : ℂ) / (2 * kgOmega μ (k ⟨m₁.1, hm₁⟩))) *
            (Complex.exp (-Complex.I * kgOmega μ (k ⟨m₁.1, hm₁⟩) * x₁.1 +
                Complex.I * inner ℝ (k ⟨m₁.1, hm₁⟩) x₁.2) *
              Complex.exp (Complex.I * kgOmega μ (k ⟨m₁.1, hm₁⟩) * x₂.1 -
                Complex.I * inner ℝ (k ⟨m₁.1, hm₁⟩) x₂.2)) := by
          field_simp [hwi, hΩi]
        rw [hcoef, ← Complex.exp_add]; congr 2; push_cast; ring
      · intro m₂ _ hm₂
        have hne : ¬ (m₁.1 < N ∧ m₁.1 + N = m₂.1) := fun ⟨_, h⟩ ↦ hm₂ (Fin.ext h.symm)
        simp [kgModeWightmanTensor_apply, hne]
      · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun m₂ _ ↦ by
        have hne : ¬ (m₁.1 < N ∧ m₁.1 + N = m₂.1) := fun ⟨h, _⟩ ↦ hm₁ h
        simp [kgModeWightmanTensor_apply, hne]
  rw [Finset.sum_congr rfl fun m₁ _ ↦ hsum_row m₁]
  refine (Fintype.sum_equiv (finCongr (two_mul N)) _
      (fun m₁ : Fin (N + N) ↦
        if hm₁ : m₁.1 < N then
          C (((w ⟨m₁.1, hm₁⟩ : ℂ) / (2 * kgOmega μ (k ⟨m₁.1, hm₁⟩))) *
            Complex.exp (-Complex.I * kgOmega μ (k ⟨m₁.1, hm₁⟩) * (x₁.1 - x₂.1) +
              Complex.I * inner ℝ (k ⟨m₁.1, hm₁⟩) (x₁.2 - x₂.2)))
        else 0) fun _ ↦ rfl).trans ?_
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.isLt, ↓reduceDIte, Fin.val_natAdd,
    not_lt.mpr (Nat.le_add_right N _), Finset.sum_const_zero, add_zero, Fin.eta]
  rw [← map_sum C, kgWightman_def]

/-- Multi-mode Klein–Gordon Poisson bracket `{φ̃(x₁), φ̃(x₂)} = Δ(x₁, x₂)` (`\eqref{phi.PJ}`,
`\eqref{app.2brs}`). -/
theorem kgPoissonBracket_kgFieldInt {d' N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) :
    kgPoissonBracket N μ k w (kgFieldInt μ k w x₁) (kgFieldInt μ k w x₂) =
      C (kgPauliJordan μ k w x₁ x₂ : ℂ) := by
  rw [kgPoissonBracket_eq_wightman, kgTransposedWightmanBracket_apply,
    kgWightmanBracket_kgFieldInt hμ k hw x₁ x₂, kgWightmanBracket_kgFieldInt hμ k hw x₂ x₁,
    ← map_sub, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← C_mul,
    kgPauliJordan_eq_wightman hμ k hw]

/-- Multi-mode Klein–Gordon Wick star product `\eqref{phi.W}`:
`φ̃(x₁) ⋆ φ̃(x₂) = φ̃(x₁) φ̃(x₂) + ħ W(x₁, x₂)`. -/
theorem kgFieldInt_star_mul {d' N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) :
    constLinear (kgWickStarCoeffs N μ k w) (kgFieldInt μ k w x₁) *
        constLinear (kgWickStarCoeffs N μ k w) (kgFieldInt μ k w x₂) =
      constLinear (kgWickStarCoeffs N μ k w) (kgFieldInt μ k w x₁ * kgFieldInt μ k w x₂) +
        formalParam (kgWickStarCoeffs N μ k w) *
          constLinear (kgWickStarCoeffs N μ k w) (C (kgWightman μ k w x₁ x₂)) :=
  constLinear_mul_eq_of_deg_one (kgModeWightmanTensor N μ k w)
    (pderiv_pderiv_kgFieldInt μ k w x₁) (kgWightmanBracket_kgFieldInt hμ k hw x₁ x₂)

/-- Klein–Gordon retarded propagator `G_ret(x₁, x₂) = Δ(x₁, x₂) Θ(t₁, t₂)` (`\eqref{Gret0}`). -/
noncomputable def kgRetardedGreen {d' N : ℕ} (μ : ℝ) (k : Fin N → EuclideanSpace ℝ (Fin d'))
    (w : Fin N → ℝ) (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) : ℝ :=
  kgPauliJordan μ k w x₁ x₂ * heaviside x₁.1 x₂.1
theorem kgRetardedGreen_def {d' N : ℕ} (μ : ℝ) (k : Fin N → EuclideanSpace ℝ (Fin d'))
    (w : Fin N → ℝ) (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) :
    kgRetardedGreen μ k w x₁ x₂ = kgPauliJordan μ k w x₁ x₂ * heaviside x₁.1 x₂.1 := by rfl

/-- Klein–Gordon positive-frequency retarded propagator `G_ret^+(x₁, x₂) = W(x₁, x₂) Θ(t₁, t₂)`
(`\eqref{Gretp}`). -/
noncomputable def kgRetardedGreenPos {d' N : ℕ} (μ : ℝ) (k : Fin N → EuclideanSpace ℝ (Fin d'))
    (w : Fin N → ℝ) (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) : ℂ :=
  kgWightman μ k w x₁ x₂ * heaviside x₁.1 x₂.1
theorem kgRetardedGreenPos_def {d' N : ℕ} (μ : ℝ) (k : Fin N → EuclideanSpace ℝ (Fin d'))
    (w : Fin N → ℝ) (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) :
    kgRetardedGreenPos μ k w x₁ x₂ = kgWightman μ k w x₁ x₂ * heaviside x₁.1 x₂.1 := by rfl

/-- Klein–Gordon negative-frequency retarded propagator `G_ret^-(x₁, x₂) = W(x₂, x₁) Θ(t₁, t₂)`
(`\eqref{Gretm}`). -/
noncomputable def kgRetardedGreenNeg {d' N : ℕ} (μ : ℝ) (k : Fin N → EuclideanSpace ℝ (Fin d'))
    (w : Fin N → ℝ) (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) : ℂ :=
  kgWightman μ k w x₂ x₁ * heaviside x₁.1 x₂.1
theorem kgRetardedGreenNeg_def {d' N : ℕ} (μ : ℝ) (k : Fin N → EuclideanSpace ℝ (Fin d'))
    (w : Fin N → ℝ) (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) :
    kgRetardedGreenNeg μ k w x₁ x₂ = kgWightman μ k w x₂ x₁ * heaviside x₁.1 x₂.1 := by rfl

/-- Retarded decomposition `G_ret = (G_ret^+ - G_ret^-) / i` (`\eqref{Gret.decomp}`). -/
theorem kgRetardedGreen_eq_decomp {d' N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) :
    (kgRetardedGreen μ k w x₁ x₂ : ℂ) =
      Complex.I⁻¹ * (kgRetardedGreenPos μ k w x₁ x₂ - kgRetardedGreenNeg μ k w x₁ x₂) := by
  rw [kgRetardedGreen_def, Complex.ofReal_mul, kgPauliJordan_eq_wightman hμ k hw,
    kgRetardedGreenPos_def, kgRetardedGreenNeg_def]; ring

private theorem inner_add_smul_single {d' : ℕ} (kv y : EuclideanSpace ℝ (Fin d'))
    (j : Fin d') (s : ℝ) :
    inner ℝ kv (y + s • EuclideanSpace.single j (1 : ℝ)) = inner ℝ kv y + s * kv.ofLp j := by
  rw [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]; simp

private theorem hasDerivAt_kgModeWightman_time {d' : ℕ} (μ : ℝ)
    (kv : EuclideanSpace ℝ (Fin d')) (w_i : ℝ) (y : EuclideanSpace ℝ (Fin d'))
    (x₂ : ℝ × EuclideanSpace ℝ (Fin d')) (t : ℝ) :
    let F : ℝ → ℂ := fun τ ↦ ((w_i : ℂ) / (2 * kgOmega μ kv)) *
      Complex.exp (-Complex.I * kgOmega μ kv * (τ - x₂.1) + Complex.I * inner ℝ kv (y - x₂.2))
    HasDerivAt F ((-Complex.I * kgOmega μ kv) * F t) t := by
  intro F
  have hsub : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) - (x₂.1 : ℂ)) 1 t := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).sub_const (x₂.1 : ℂ)
  have hlin : HasDerivAt (fun τ : ℝ ↦ -Complex.I * (kgOmega μ kv : ℂ) * ((τ : ℂ) - (x₂.1 : ℂ)) +
      Complex.I * (inner ℝ kv (y - x₂.2) : ℂ)) (-Complex.I * (kgOmega μ kv : ℂ)) t := by
    simpa using (hsub.const_mul (-Complex.I * (kgOmega μ kv : ℂ))).add_const
      (Complex.I * (inner ℝ kv (y - x₂.2) : ℂ))
  have hmul := ((Complex.hasDerivAt_exp _).comp t hlin).const_mul ((w_i : ℂ) / (2 * kgOmega μ kv))
  have hfn : (fun τ ↦ ((w_i : ℂ) / (2 * kgOmega μ kv)) *
      (Complex.exp ∘ fun τ : ℝ ↦ -Complex.I * (kgOmega μ kv : ℂ) * ((τ : ℂ) - (x₂.1 : ℂ)) +
        Complex.I * (inner ℝ kv (y - x₂.2) : ℂ)) τ) = F := rfl
  rw [hfn] at hmul
  exact hmul.congr_deriv (by dsimp only [Function.comp_apply, F]; ring)

private theorem hasDerivAt_kgModeWightman_space {d' : ℕ} (μ : ℝ)
    (kv : EuclideanSpace ℝ (Fin d')) (w_i : ℝ) (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d'))
    (j : Fin d') (s : ℝ) :
    let F : ℝ → ℂ := fun u ↦ ((w_i : ℂ) / (2 * kgOmega μ kv)) *
      Complex.exp (-Complex.I * kgOmega μ kv * (x₁.1 - x₂.1) +
        Complex.I * inner ℝ kv (x₁.2 + u • EuclideanSpace.single j (1 : ℝ) - x₂.2))
    HasDerivAt F ((Complex.I * (kv.ofLp j : ℂ)) * F s) s := by
  intro F
  have hinner : ∀ u : ℝ, inner ℝ kv (x₁.2 + u • EuclideanSpace.single j (1 : ℝ) - x₂.2) =
      inner ℝ kv (x₁.2 - x₂.2) + u * kv.ofLp j := fun u ↦ by
    rw [show x₁.2 + u • EuclideanSpace.single j (1 : ℝ) - x₂.2 =
        (x₁.2 - x₂.2) + u • EuclideanSpace.single j (1 : ℝ) by abel, inner_add_smul_single]
  have hu : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * (kv.ofLp j : ℂ)) (kv.ofLp j : ℂ) s := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := s)).mul_const (kv.ofLp j : ℂ)
  have hlin : HasDerivAt
      (fun u : ℝ ↦ -Complex.I * (kgOmega μ kv : ℂ) * ((x₁.1 : ℂ) - (x₂.1 : ℂ)) +
        Complex.I * ((inner ℝ kv (x₁.2 - x₂.2) : ℂ) + (u : ℂ) * (kv.ofLp j : ℂ)))
      (Complex.I * (kv.ofLp j : ℂ)) s := by
    simpa using (((hu.const_add (inner ℝ kv (x₁.2 - x₂.2) : ℂ)).const_mul Complex.I).const_add
      (-Complex.I * (kgOmega μ kv : ℂ) * ((x₁.1 : ℂ) - (x₂.1 : ℂ))))
  have hmul := ((Complex.hasDerivAt_exp _).comp s hlin).const_mul ((w_i : ℂ) / (2 * kgOmega μ kv))
  have hfn : (fun u ↦ ((w_i : ℂ) / (2 * kgOmega μ kv)) *
      (Complex.exp ∘ fun u : ℝ ↦ -Complex.I * (kgOmega μ kv : ℂ) * ((x₁.1 : ℂ) - (x₂.1 : ℂ)) +
        Complex.I * ((inner ℝ kv (x₁.2 - x₂.2) : ℂ) + (u : ℂ) * (kv.ofLp j : ℂ))) u) = F := by
    funext u; dsimp only [Function.comp_apply, F]; rw [hinner u]; push_cast; rfl
  rw [hfn] at hmul
  exact hmul.congr_deriv (by dsimp only [Function.comp_apply, F]; rw [hinner s]; push_cast; ring)

/-- Homogeneous Klein–Gordon PDE `(-∂²_{t₁} + Δ_{x₁} - μ²) W(x₁, x₂) = 0` (`app.tex:1635-1640`).
-/
theorem kgWightman_homogeneous_pde {d' N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) :
    -deriv (deriv (fun t : ℝ ↦ kgWightman μ k w (t, x₁.2) x₂)) x₁.1 +
      ∑ j : Fin d', deriv (deriv (fun s : ℝ ↦
        kgWightman μ k w (x₁.1, x₁.2 + s • EuclideanSpace.single j (1 : ℝ)) x₂)) (0 : ℝ) -
      (μ : ℂ) ^ 2 * kgWightman μ k w x₁ x₂ = 0 := by
  let term : Fin N → ℝ × EuclideanSpace ℝ (Fin d') → ℂ := fun i x ↦
    ((w i : ℂ) / (2 * kgOmega μ (k i))) *
      Complex.exp (-Complex.I * kgOmega μ (k i) * (x.1 - x₂.1) +
        Complex.I * inner ℝ (k i) (x.2 - x₂.2))
  have ht1 : deriv (fun t : ℝ ↦ kgWightman μ k w (t, x₁.2) x₂) =
      fun t ↦ ∑ i : Fin N, (-Complex.I * kgOmega μ (k i)) * term i (t, x₁.2) := by
    funext t
    exact (HasDerivAt.fun_sum fun i _ ↦
      hasDerivAt_kgModeWightman_time μ (k i) (w i) x₁.2 x₂ t).deriv
  have ht2 : deriv (deriv (fun t : ℝ ↦ kgWightman μ k w (t, x₁.2) x₂)) x₁.1 =
      ∑ i : Fin N, (-(kgOmega μ (k i) : ℂ) ^ 2) * term i x₁ := by
    rw [ht1, (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (hasDerivAt_kgModeWightman_time μ (k i) (w i) x₁.2 x₂ x₁.1).const_mul
        (-Complex.I * kgOmega μ (k i))).deriv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (-Complex.I * kgOmega μ (k i)) *
          ((-Complex.I * kgOmega μ (k i)) * term i (x₁.1, x₁.2)) =
        (Complex.I ^ 2) * (kgOmega μ (k i) : ℂ) ^ 2 * term i x₁ by ring, Complex.I_sq]; ring
  have hs2 : ∀ j : Fin d', deriv (deriv (fun s : ℝ ↦
        kgWightman μ k w (x₁.1, x₁.2 + s • EuclideanSpace.single j (1 : ℝ)) x₂)) (0 : ℝ) =
      ∑ i : Fin N, (-((k i).ofLp j : ℂ) ^ 2) * term i x₁ := fun j ↦ by
    have hs1 : deriv (fun s : ℝ ↦
          kgWightman μ k w (x₁.1, x₁.2 + s • EuclideanSpace.single j (1 : ℝ)) x₂) =
        fun s ↦ ∑ i : Fin N, (Complex.I * ((k i).ofLp j : ℂ)) *
          term i (x₁.1, x₁.2 + s • EuclideanSpace.single j (1 : ℝ)) := by
      funext s
      exact (HasDerivAt.fun_sum fun i _ ↦
        hasDerivAt_kgModeWightman_space μ (k i) (w i) x₁ x₂ j s).deriv
    rw [hs1, (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (hasDerivAt_kgModeWightman_space μ (k i) (w i) x₁ x₂ j 0).const_mul
        (Complex.I * ((k i).ofLp j : ℂ))).deriv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [zero_smul, add_zero, term]
    rw [show (Complex.I * ((k i).ofLp j : ℂ)) * ((Complex.I * ((k i).ofLp j : ℂ)) * term i x₁) =
        (Complex.I ^ 2) * ((k i).ofLp j : ℂ) ^ 2 * term i x₁ by ring, Complex.I_sq]; ring
  rw [ht2]; simp_rw [hs2]
  rw [Finset.sum_comm, kgWightman_def, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hΩ : (kgOmega μ (k i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kgOmega_pos hμ (k i)).ne'
  have hwi : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw i).ne'
  have hnorm : (‖k i‖ ^ 2 : ℂ) = ∑ j : Fin d', ((k i).ofLp j : ℂ) ^ 2 := by
    have hr := EuclideanSpace.norm_sq_eq (k i)
    simp only [Real.norm_eq_abs, sq_abs] at hr; exact_mod_cast hr
  have hdisp : (kgOmega μ (k i) : ℂ) ^ 2 = ∑ j : Fin d', ((k i).ofLp j : ℂ) ^ 2 + (μ : ℂ) ^ 2 := by
    rw [← hnorm]; exact_mod_cast kgOmega_sq μ (k i)
  have hsum_j : (∑ j : Fin d', (-((k i).ofLp j : ℂ) ^ 2) * term i x₁) =
      -(∑ j : Fin d', ((k i).ofLp j : ℂ) ^ 2) * term i x₁ := by
    rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  rw [hsum_j]
  dsimp only [term]
  field_simp [hΩ, hwi]
  rw [hdisp]; ring

private theorem hasDerivAt_kgModePauliJordan_time {d' : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (kv : EuclideanSpace ℝ (Fin d')) (w_i : ℝ) (y : EuclideanSpace ℝ (Fin d'))
    (x₂ : ℝ × EuclideanSpace ℝ (Fin d')) (t : ℝ) :
    HasDerivAt (fun τ ↦ -w_i * Real.sin (kgOmega μ kv * (τ - x₂.1) - inner ℝ kv (y - x₂.2)) /
        kgOmega μ kv)
      (-w_i * Real.cos (kgOmega μ kv * (t - x₂.1) - inner ℝ kv (y - x₂.2))) t := by
  have hω : 0 < kgOmega μ kv := kgOmega_pos hμ kv
  have hlin : HasDerivAt (fun τ ↦ kgOmega μ kv * (τ - x₂.1) - inner ℝ kv (y - x₂.2))
      (kgOmega μ kv) t := by
    simpa using (((hasDerivAt_id t).sub_const x₂.1).const_mul (kgOmega μ kv)).sub_const
      (inner ℝ kv (y - x₂.2))
  exact (((Real.hasDerivAt_sin _).comp t hlin).const_mul (-w_i) |>.div_const
    (kgOmega μ kv)).congr_deriv (by field_simp [hω.ne'])

private theorem hasDerivAt_kgModePauliJordan_time2 {d' : ℕ} (μ : ℝ)
    (kv : EuclideanSpace ℝ (Fin d')) (w_i : ℝ) (y : EuclideanSpace ℝ (Fin d'))
    (x₂ : ℝ × EuclideanSpace ℝ (Fin d')) (t : ℝ) :
    HasDerivAt (fun τ ↦ -w_i * Real.cos (kgOmega μ kv * (τ - x₂.1) - inner ℝ kv (y - x₂.2)))
      (w_i * kgOmega μ kv * Real.sin (kgOmega μ kv * (t - x₂.1) - inner ℝ kv (y - x₂.2))) t := by
  have hlin : HasDerivAt (fun τ ↦ kgOmega μ kv * (τ - x₂.1) - inner ℝ kv (y - x₂.2))
      (kgOmega μ kv) t := by
    simpa using (((hasDerivAt_id t).sub_const x₂.1).const_mul (kgOmega μ kv)).sub_const
      (inner ℝ kv (y - x₂.2))
  exact (((Real.hasDerivAt_cos _).comp t hlin).const_mul (-w_i)).congr_deriv (by ring)

private theorem hasDerivAt_kgModePauliJordan_space {d' : ℕ} (μ : ℝ)
    (kv : EuclideanSpace ℝ (Fin d')) (w_i : ℝ) (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d'))
    (j : Fin d') (s : ℝ) :
    HasDerivAt (fun u ↦ -w_i * Real.sin (kgOmega μ kv * (x₁.1 - x₂.1) -
        inner ℝ kv (x₁.2 + u • EuclideanSpace.single j (1 : ℝ) - x₂.2)) / kgOmega μ kv)
      (w_i * kv.ofLp j * Real.cos (kgOmega μ kv * (x₁.1 - x₂.1) -
        inner ℝ kv (x₁.2 + s • EuclideanSpace.single j (1 : ℝ) - x₂.2)) / kgOmega μ kv) s := by
  have hinner : ∀ u : ℝ, inner ℝ kv (x₁.2 + u • EuclideanSpace.single j (1 : ℝ) - x₂.2) =
      inner ℝ kv (x₁.2 - x₂.2) + u * kv.ofLp j := fun u ↦ by
    rw [show x₁.2 + u • EuclideanSpace.single j (1 : ℝ) - x₂.2 =
        (x₁.2 - x₂.2) + u • EuclideanSpace.single j (1 : ℝ) by abel, inner_add_smul_single]
  have hu : HasDerivAt (fun u ↦ u * kv.ofLp j) (kv.ofLp j) s := by
    simpa using (hasDerivAt_id s).mul_const (kv.ofLp j)
  have hlin : HasDerivAt (fun u ↦ kgOmega μ kv * (x₁.1 - x₂.1) -
      (inner ℝ kv (x₁.2 - x₂.2) + u * kv.ofLp j)) (-kv.ofLp j) s := by
    simpa using (hu.const_add (inner ℝ kv (x₁.2 - x₂.2))).const_sub (kgOmega μ kv * (x₁.1 - x₂.1))
  have hsin := ((Real.hasDerivAt_sin _).comp s hlin).const_mul (-w_i) |>.div_const (kgOmega μ kv)
  have hfn : (fun u ↦ -w_i * (Real.sin ∘ fun u ↦ kgOmega μ kv * (x₁.1 - x₂.1) -
        (inner ℝ kv (x₁.2 - x₂.2) + u * kv.ofLp j)) u / kgOmega μ kv) =
      fun u ↦ -w_i * Real.sin (kgOmega μ kv * (x₁.1 - x₂.1) -
        inner ℝ kv (x₁.2 + u • EuclideanSpace.single j (1 : ℝ) - x₂.2)) / kgOmega μ kv := by
    funext u; dsimp only [Function.comp_apply]; rw [hinner u]
  rw [hfn] at hsin
  exact hsin.congr_deriv (by dsimp only [Function.comp_apply]; rw [hinner s]; ring)

private theorem hasDerivAt_kgModePauliJordan_space2 {d' : ℕ} (μ : ℝ)
    (kv : EuclideanSpace ℝ (Fin d')) (w_i : ℝ) (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d'))
    (j : Fin d') (s : ℝ) :
    HasDerivAt (fun u ↦ w_i * kv.ofLp j * Real.cos (kgOmega μ kv * (x₁.1 - x₂.1) -
        inner ℝ kv (x₁.2 + u • EuclideanSpace.single j (1 : ℝ) - x₂.2)) / kgOmega μ kv)
      (w_i * kv.ofLp j ^ 2 * Real.sin (kgOmega μ kv * (x₁.1 - x₂.1) -
        inner ℝ kv (x₁.2 + s • EuclideanSpace.single j (1 : ℝ) - x₂.2)) / kgOmega μ kv) s := by
  have hinner : ∀ u : ℝ, inner ℝ kv (x₁.2 + u • EuclideanSpace.single j (1 : ℝ) - x₂.2) =
      inner ℝ kv (x₁.2 - x₂.2) + u * kv.ofLp j := fun u ↦ by
    rw [show x₁.2 + u • EuclideanSpace.single j (1 : ℝ) - x₂.2 =
        (x₁.2 - x₂.2) + u • EuclideanSpace.single j (1 : ℝ) by abel, inner_add_smul_single]
  have hu : HasDerivAt (fun u ↦ u * kv.ofLp j) (kv.ofLp j) s := by
    simpa using (hasDerivAt_id s).mul_const (kv.ofLp j)
  have hlin : HasDerivAt (fun u ↦ kgOmega μ kv * (x₁.1 - x₂.1) -
      (inner ℝ kv (x₁.2 - x₂.2) + u * kv.ofLp j)) (-kv.ofLp j) s := by
    simpa using (hu.const_add (inner ℝ kv (x₁.2 - x₂.2))).const_sub (kgOmega μ kv * (x₁.1 - x₂.1))
  have hcos := ((Real.hasDerivAt_cos _).comp s hlin).const_mul (w_i * kv.ofLp j)
    |>.div_const (kgOmega μ kv)
  have hfn : (fun u ↦ w_i * kv.ofLp j * (Real.cos ∘ fun u ↦ kgOmega μ kv * (x₁.1 - x₂.1) -
        (inner ℝ kv (x₁.2 - x₂.2) + u * kv.ofLp j)) u / kgOmega μ kv) =
      fun u ↦ w_i * kv.ofLp j * Real.cos (kgOmega μ kv * (x₁.1 - x₂.1) -
        inner ℝ kv (x₁.2 + u • EuclideanSpace.single j (1 : ℝ) - x₂.2)) / kgOmega μ kv := by
    funext u; dsimp only [Function.comp_apply]; rw [hinner u]
  rw [hfn] at hcos
  exact hcos.congr_deriv (by dsimp only [Function.comp_apply]; rw [hinner s]; ring)

/-- Homogeneous Klein–Gordon PDE `(-∂²_{t₁} + Δ_{x₁} - μ²) Δ(x₁, x₂) = 0` (`app.tex:1642-1648`).
-/
theorem kgPauliJordan_homogeneous_pde {d' N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) (w : Fin N → ℝ)
    (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) :
    -deriv (deriv (fun t : ℝ ↦ kgPauliJordan μ k w (t, x₁.2) x₂)) x₁.1 +
      ∑ j : Fin d', deriv (deriv (fun s : ℝ ↦
        kgPauliJordan μ k w (x₁.1, x₁.2 + s • EuclideanSpace.single j (1 : ℝ)) x₂)) (0 : ℝ) -
      μ ^ 2 * kgPauliJordan μ k w x₁ x₂ = 0 := by
  have ht1 : deriv (fun t : ℝ ↦ kgPauliJordan μ k w (t, x₁.2) x₂) = fun t ↦ ∑ i : Fin N,
      -w i * Real.cos (kgOmega μ (k i) * (t - x₂.1) - inner ℝ (k i) (x₁.2 - x₂.2)) := by
    funext t
    exact (HasDerivAt.fun_sum fun i _ ↦
      hasDerivAt_kgModePauliJordan_time hμ (k i) (w i) x₁.2 x₂ t).deriv
  have ht2 : deriv (deriv (fun t : ℝ ↦ kgPauliJordan μ k w (t, x₁.2) x₂)) x₁.1 = ∑ i : Fin N,
      w i * kgOmega μ (k i) *
        Real.sin (kgOmega μ (k i) * (x₁.1 - x₂.1) - inner ℝ (k i) (x₁.2 - x₂.2)) := by
    rw [ht1]; exact (HasDerivAt.fun_sum fun i _ ↦
      hasDerivAt_kgModePauliJordan_time2 μ (k i) (w i) x₁.2 x₂ x₁.1).deriv
  have hs2 : ∀ j : Fin d', deriv (deriv (fun s : ℝ ↦
        kgPauliJordan μ k w (x₁.1, x₁.2 + s • EuclideanSpace.single j (1 : ℝ)) x₂)) (0 : ℝ) =
      ∑ i : Fin N, w i * (k i).ofLp j ^ 2 *
        Real.sin (kgOmega μ (k i) * (x₁.1 - x₂.1) - inner ℝ (k i) (x₁.2 - x₂.2)) /
          kgOmega μ (k i) := fun j ↦ by
    have hs1 : deriv (fun s : ℝ ↦
          kgPauliJordan μ k w (x₁.1, x₁.2 + s • EuclideanSpace.single j (1 : ℝ)) x₂) =
        fun s ↦ ∑ i : Fin N, w i * (k i).ofLp j *
          Real.cos (kgOmega μ (k i) * (x₁.1 - x₂.1) -
            inner ℝ (k i) (x₁.2 + s • EuclideanSpace.single j (1 : ℝ) - x₂.2)) /
              kgOmega μ (k i) := by
      funext s
      exact (HasDerivAt.fun_sum fun i _ ↦
        hasDerivAt_kgModePauliJordan_space μ (k i) (w i) x₁ x₂ j s).deriv
    rw [hs1]
    simpa only [zero_smul, add_zero] using (HasDerivAt.fun_sum fun i _ ↦
      hasDerivAt_kgModePauliJordan_space2 μ (k i) (w i) x₁ x₂ j 0).deriv
  rw [ht2]; simp_rw [hs2]
  rw [Finset.sum_comm, kgPauliJordan_def, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hω : kgOmega μ (k i) ≠ 0 := (kgOmega_pos hμ (k i)).ne'
  have hnorm : ‖k i‖ ^ 2 = ∑ j : Fin d', (k i).ofLp j ^ 2 := by
    have hr := EuclideanSpace.norm_sq_eq (k i); simpa only [Real.norm_eq_abs, sq_abs] using hr
  have hdisp : (kgOmega μ (k i)) ^ 2 = ∑ j : Fin d', (k i).ofLp j ^ 2 + μ ^ 2 := by
    rw [← hnorm, kgOmega_sq]
  have hsum_j : (∑ j : Fin d', w i * (k i).ofLp j ^ 2 *
        Real.sin (kgOmega μ (k i) * (x₁.1 - x₂.1) - inner ℝ (k i) (x₁.2 - x₂.2)) /
          kgOmega μ (k i)) =
      (∑ j : Fin d', (k i).ofLp j ^ 2) * (w i *
        Real.sin (kgOmega μ (k i) * (x₁.1 - x₂.1) - inner ℝ (k i) (x₁.2 - x₂.2)) /
          kgOmega μ (k i)) := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_j]
  set s := Real.sin (kgOmega μ (k i) * (x₁.1 - x₂.1) - inner ℝ (k i) (x₁.2 - x₂.2))
  have heq : -(w i * kgOmega μ (k i) * s) +
      (∑ j : Fin d', (k i).ofLp j ^ 2) * (w i * s / kgOmega μ (k i)) -
      μ ^ 2 * (-w i * s / kgOmega μ (k i)) =
      (w i * s / kgOmega μ (k i)) *
        (-(kgOmega μ (k i)) ^ 2 + ∑ j : Fin d', (k i).ofLp j ^ 2 + μ ^ 2) := by
    field_simp [hω]; ring
  rw [heq, hdisp]; ring

/-- Per-mode inhomogeneous Klein–Gordon retarded Green's function theorem (`app.tex:1655-1667`):
for any spatial momentum `kv`, mass `μ > 0`, and compactly supported `C²` test function `φ`,
`∫ t₁, G_ret(t₁, t₂; kv) (-∂²_{t₁} - (‖kv‖² + μ²)) φ(t₁) = φ(t₂)`. -/
theorem kgModeRetardedGreen_integral_eq {d' : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (kv : EuclideanSpace ℝ (Fin d')) (t₂ : ℝ) {φ : ℝ → ℝ}
    (hsupp : HasCompactSupport φ) (hC2 : ContDiff ℝ 2 φ) :
    ∫ t₁ : ℝ, (-(Real.sin (kgOmega μ kv * (t₁ - t₂)) / kgOmega μ kv) * heaviside t₁ t₂) *
      (-deriv (deriv φ) t₁ - (‖kv‖ ^ 2 + μ ^ 2) * φ t₁) = φ t₂ := by
  have h1d := oscRetardedGreen_integral_eq (t₂ := t₂) zero_lt_one (kgOmega_pos hμ kv) hsupp hC2
  simpa only [oscRetardedGreen_def, oscPauliJordan_def, one_mul, neg_div, kgOmega_sq] using h1d

/-- Chain rule for the Klein–Gordon Poisson bracket (`\eqref{recap0.2}`, `\eqref{recap0.QFT}`). -/
theorem kgPoissonBracket_kgFieldInt_aeval_mul_heaviside {d' N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) (v₁ v₂ : Polynomial ℂ) :
    kgPoissonBracket N μ k w (Polynomial.aeval (kgFieldInt μ k w x₁) v₁)
        (Polynomial.aeval (kgFieldInt μ k w x₂) v₂) * C (heaviside x₁.1 x₂.1 : ℂ) =
      Polynomial.aeval (kgFieldInt μ k w x₁) (Polynomial.derivative v₁) *
        C (kgRetardedGreen μ k w x₁ x₂ : ℂ) *
        Polynomial.aeval (kgFieldInt μ k w x₂) (Polynomial.derivative v₂) := by
  rw [kgPoissonBracket_def, multivarExpStarCoeffs_one_aeval, ← kgPoissonBracket_def,
    kgPoissonBracket_kgFieldInt hμ k hw, kgRetardedGreen_def, Complex.ofReal_mul, C_mul]; ring

/-- Chain rule for the Klein–Gordon Wightman bracket (`\eqref{recapp.2}`, `\eqref{recapp.QFT}`). -/
theorem kgWightmanBracket_kgFieldInt_aeval_mul_heaviside {d' N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) (v₁ v₂ : Polynomial ℂ) :
    kgWightmanBracket N μ k w (Polynomial.aeval (kgFieldInt μ k w x₁) v₁)
        (Polynomial.aeval (kgFieldInt μ k w x₂) v₂) * C (heaviside x₁.1 x₂.1 : ℂ) =
      Polynomial.aeval (kgFieldInt μ k w x₁) (Polynomial.derivative v₁) *
        C (kgRetardedGreenPos μ k w x₁ x₂) *
        Polynomial.aeval (kgFieldInt μ k w x₂) (Polynomial.derivative v₂) := by
  rw [kgWightmanBracket_def, kgWickStarCoeffs_def, multivarExpStarCoeffs_one_aeval,
    ← kgWickStarCoeffs_def, ← kgWightmanBracket_def, kgWightmanBracket_kgFieldInt hμ k hw,
    kgRetardedGreenPos_def, C_mul]; ring

/-- Chain rule for the Klein–Gordon transposed Wightman bracket
(`\eqref{recapm.2}`, `\eqref{recapm.QFT}`). -/
theorem kgTransposedWightmanBracket_kgFieldInt_aeval_mul_heaviside {d' N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) (v₁ v₂ : Polynomial ℂ) :
    kgTransposedWightmanBracket N μ k w (Polynomial.aeval (kgFieldInt μ k w x₁) v₁)
        (Polynomial.aeval (kgFieldInt μ k w x₂) v₂) * C (heaviside x₁.1 x₂.1 : ℂ) =
      Polynomial.aeval (kgFieldInt μ k w x₁) (Polynomial.derivative v₁) *
        C (kgRetardedGreenNeg μ k w x₁ x₂) *
        Polynomial.aeval (kgFieldInt μ k w x₂) (Polynomial.derivative v₂) := by
  rw [kgTransposedWightmanBracket_def, multivarExpStarCoeffs_one_aeval,
    ← kgTransposedWightmanBracket_def, kgTransposedWightmanBracket_apply,
    kgWightmanBracket_kgFieldInt hμ k hw, kgRetardedGreenNeg_def, C_mul]; ring

/-- Cubic potential `\eqref{chi2.QFT}` (`app.tex:1744-1760`): for `v(φ) = (g / 6) φ³`,
`(1 / 2) {v(φ_I(x₁)), v(φ_I(x₂))} Θ(t₁, t₂) = (g² / 8) φ_I(x₁)² G_ret(x₁, x₂) φ_I(x₂)²`. -/
theorem kg_cubic_retarded_propagator {d' N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (k : Fin N → EuclideanSpace ℝ (Fin d')) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    (x₁ x₂ : ℝ × EuclideanSpace ℝ (Fin d')) (g : ℂ) :
    let v : Polynomial ℂ := Polynomial.C (g / 6) * Polynomial.X ^ 3
    (1 / 2 : ℂ) • (kgPoissonBracket N μ k w
        (Polynomial.aeval (kgFieldInt μ k w x₁) v)
        (Polynomial.aeval (kgFieldInt μ k w x₂) v) * C (heaviside x₁.1 x₂.1 : ℂ)) =
      (g ^ 2 / 8) • ((kgFieldInt μ k w x₁) ^ 2 *
        C (kgRetardedGreen μ k w x₁ x₂ : ℂ) * (kgFieldInt μ k w x₂) ^ 2) := by
  intro v
  have hderiv : Polynomial.derivative v = Polynomial.C (g / 2) * Polynomial.X ^ 2 := by
    simp only [v, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow]
    ext n; simp [Polynomial.coeff_C_mul]; split_ifs <;> ring
  rw [kgPoissonBracket_kgFieldInt_aeval_mul_heaviside hμ k hw, hderiv]
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    MvPolynomial.algebraMap_eq, Algebra.smul_def]
  have hnum : (C (1 / 2 : ℂ) : MvPolynomial (Fin (2 * N)) ℂ) * C (g / 2) * C (g / 2) =
      C (g ^ 2 / 8) := by
    rw [← C_mul, ← C_mul]; congr 1; ring
  rw [← hnum]; ring

end KleinGordonPropagators

end Papers.arxiv_2512_23100
