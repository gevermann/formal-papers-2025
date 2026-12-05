module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Veronica Montanaro, Lukas Netterdon, Manuel Torrilhon, and Hossein Gorji,
"Fisher entropic Fokker--Planck model of monatomic rarefied gases",
arXiv:2509.06610v1 (staged 2025-09-08 preprint), https://arxiv.org/abs/2509.06610v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.BlockBorder
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2509_06610.Notation

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Coupled Moment–Entropy Linear System, Invertibility, and Gram Positivity

Sections 4.4 (`\label{subsec:linear-system}`), 5.2 (`\label{proof:invertibility}`), 6.2
(`\label{subsec:computation-system}`), and Appendix A (`\label{appendix:a}`) of
Montanaro–Netterdon–Torrilhon–Gorji (`arXiv:2509.06610`, staged 2025-09-08 preprint).

## Main declarations

- **System assembly**: `basisSplitEquiv`, `polyGrad`, `polyLap`, `gramMatrix`, `laplacianVec`,
  `entropyShift`, `hatCoeffs`, `coupledScalar`, `coupledMatrix`, `coupledRhs`,
  `reconstructCoeffs`, `entropyRhs`.
- **Gram positivity**: `gramMatrix_isSymm`, `gramMatrix_posSemidef`, `gramMatrix_posDef`,
  `linearIndependent_option_elim_one_iff_pderiv`, `gramMatrix_not_posDef_of_const_mem`.
- **Schur complement & solver**: `schurComplementScalar_coupledMatrix`,
  `schurComplementScalar_coupledMatrix_of_posDef`, `isUnit_coupledMatrix_iff`,
  `existsUnique_coupledSystem_iff`, `reconstructCoeffs_solves_constraints`,
  `inv_coupledMatrix_repaired`, `submatrix_inv_shermanMorrison`.
- **Errata counterexamples**: `coupledMatrix_singular_at_maxwellian`,
  `source_entropyRhs_sign_counterexample`, `source_coupledMatrix_inv_sign_counterexample`.

## Source correspondence (`main.tex`)

- `\label{subsec:linear-system}` (`381–445`): `basisSplitEquiv`, `gramMatrix`, `laplacianVec`,
  `entropyShift`, `hatCoeffs`, `coupledScalar`, `coupledMatrix`, `coupledRhs`,
  `reconstructCoeffs`, `potential_reconstructCoeffs`, `reconstructCoeffs_solves_constraints`.
- `\label{theorem:invertibility}` (`521–523`), `\label{proof:invertibility}` (`641–682`):
  `schurComplementScalar_coupledMatrix`, `isUnit_coupledMatrix_iff`,
  `existsUnique_coupledSystem_iff`, `coupledMatrix_singular_at_maxwellian`.
- `\label{subsec:computation-system}` (`735–759`): `inv_coupledMatrix_repaired`,
  `submatrix_inv_shermanMorrison`, `source_coupledMatrix_inv_sign_counterexample`.
- `\label{appendix:a}` (`992–998`): `gramMatrix_isSymm`, `gramMatrix_posDef`,
  `gramMatrix_not_posDef_of_const_mem`.
-/

public section

namespace Papers.arxiv_2509_06610

open MeasureTheory Real
open scoped Matrix RealInnerProductSpace

/-! ### 1. Index splitting, polynomial differential operators, and system assembly -/

section SystemAssembly

/-- Equivalence splitting `ι` into `{α : ι // α ≠ φ} ⊕ Unit`, mapping `Sum.inr ()` to `φ` via
`Equiv.sumCompl`. -/
def basisSplitEquiv {ι : Type*} [DecidableEq ι] (φ : ι) : {α : ι // α ≠ φ} ⊕ Unit ≃ ι :=
  (Equiv.sumCongr (Equiv.refl _)
    { toFun := fun _ ↦ ⟨φ, not_not.mpr rfl⟩, invFun := fun _ ↦ (),
      left_inv := fun ⟨⟩ ↦ rfl, right_inv := fun ⟨_, h⟩ ↦ Subtype.ext (not_not.mp h).symm }).trans
    (Equiv.sumCompl (· ≠ φ))

theorem basisSplitEquiv_def {ι : Type*} [DecidableEq ι] (φ : ι) :
    basisSplitEquiv φ = (Equiv.sumCongr (Equiv.refl _)
      { toFun := fun _ ↦ ⟨φ, not_not.mpr rfl⟩, invFun := fun _ ↦ (),
        left_inv := fun ⟨⟩ ↦ rfl, right_inv := fun ⟨_, h⟩ ↦ Subtype.ext (not_not.mp h).symm }).trans
      (Equiv.sumCompl (· ≠ φ)) := by rfl

@[simp, grind =] theorem basisSplitEquiv_inl {ι : Type*} [DecidableEq ι] (φ : ι)
    (α : {α : ι // α ≠ φ}) : basisSplitEquiv φ (Sum.inl α) = α.1 := by rfl
@[simp, grind =] theorem basisSplitEquiv_inr {ι : Type*} [DecidableEq ι] (φ : ι) (u : Unit) :
    basisSplitEquiv φ (Sum.inr u) = φ := by rfl
@[simp, grind =] theorem basisSplitEquiv_symm_self {ι : Type*} [DecidableEq ι] (φ : ι) :
    (basisSplitEquiv φ).symm φ = Sum.inr () := by apply (basisSplitEquiv φ).injective; simp
@[simp, grind =] theorem basisSplitEquiv_symm_of_ne {ι : Type*} [DecidableEq ι] (φ : ι)
    {α : ι} (hα : α ≠ φ) : (basisSplitEquiv φ).symm α = Sum.inl ⟨α, hα⟩ := by
  apply (basisSplitEquiv φ).injective; simp

/-- Polynomial gradient `∇_v p(v)` via formal coordinate partial derivatives
`MvPolynomial.pderiv`. -/
noncomputable def polyGrad (p : MvPolynomial (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ MvPolynomial.eval (v : Fin 3 → ℝ) (MvPolynomial.pderiv i p)

theorem polyGrad_def (p : MvPolynomial (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    polyGrad p v = WithLp.toLp 2 fun i : Fin 3 ↦
      MvPolynomial.eval (v : Fin 3 → ℝ) (MvPolynomial.pderiv i p) := by rfl
@[simp, grind =] theorem polyGrad_apply (p : MvPolynomial (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    polyGrad p v i = MvPolynomial.eval (v : Fin 3 → ℝ) (MvPolynomial.pderiv i p) := by rfl
@[simp] theorem polyGrad_C (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    polyGrad (MvPolynomial.C c) v = 0 := by ext i; simp
@[simp] theorem polyGrad_one (v : EuclideanSpace ℝ (Fin 3)) : polyGrad 1 v = 0 := by ext i; simp
@[simp] theorem polyGrad_add (p q : MvPolynomial (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    polyGrad (p + q) v = polyGrad p v + polyGrad q v := by ext i; simp
@[simp] theorem polyGrad_smul (c : ℝ) (p : MvPolynomial (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : polyGrad (c • p) v = c • polyGrad p v := by
  ext i; simp [Derivation.map_smul]
theorem polyGrad_sum {κ : Type*} (s : Finset κ) (p : κ → MvPolynomial (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    polyGrad (∑ k ∈ s, p k) v = ∑ k ∈ s, polyGrad (p k) v := by ext i; simp [map_sum]

private lemma differentiableAt_mvPoly_eval (p : MvPolynomial (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval (w : Fin 3 → ℝ) p) v := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p j hp =>
    rw [show (fun w : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval (w : Fin 3 → ℝ) (p * MvPolynomial.X j)) =
        fun w : EuclideanSpace ℝ (Fin 3) ↦
          MvPolynomial.eval (w : Fin 3 → ℝ) p * EuclideanSpace.proj (𝕜 := ℝ) j w from
      funext fun w ↦ by simp]
    exact hp.fun_mul (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt

/-- Agreement between `polyGrad` and analytic `coordPartial` of the evaluated polynomial. -/
theorem polyGrad_apply_eq_coordPartial (p : MvPolynomial (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    polyGrad p v i = coordPartial i (fun w ↦ MvPolynomial.eval (w : Fin 3 → ℝ) p) v := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [polyGrad_add, PiLp.add_apply, hp, hq]
    simpa only [map_add] using
      (coordPartial_add i (differentiableAt_mvPoly_eval p v)
        (differentiableAt_mvPoly_eval q v)).symm
  | mul_X p j hp =>
    rw [polyGrad_apply, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.pderiv_X,
      MvPolynomial.eval_X]
    have hmul := coordPartial_mul i (differentiableAt_mvPoly_eval p v)
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
    have hproj := coordPartial_proj i j v
    simp only [EuclideanSpace.coe_proj] at hmul hproj
    simp only [map_mul, MvPolynomial.eval_X]
    rw [hmul, ← hp, polyGrad_apply, hproj]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]

/-- Formal polynomial Laplacian `Δ_{v,v} p = ∑ i, ∂_i ∂_i p` in `MvPolynomial (Fin 3) ℝ`. -/
noncomputable def polyLap (p : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i p)

theorem polyLap_def (p : MvPolynomial (Fin 3) ℝ) :
    polyLap p = ∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i p) := by rfl
@[simp] theorem polyLap_C (c : ℝ) : polyLap (MvPolynomial.C c) = 0 := by simp [polyLap_def]
@[simp] theorem polyLap_add (p q : MvPolynomial (Fin 3) ℝ) :
    polyLap (p + q) = polyLap p + polyLap q := by simp [polyLap_def, Finset.sum_add_distrib]
@[simp] theorem polyLap_smul (c : ℝ) (p : MvPolynomial (Fin 3) ℝ) :
    polyLap (c • p) = c • polyLap p := by
  simp [polyLap_def, Derivation.map_smul, Finset.smul_sum]
theorem polyLap_sum {κ : Type*} (s : Finset κ) (p : κ → MvPolynomial (Fin 3) ℝ) :
    polyLap (∑ k ∈ s, p k) = ∑ k ∈ s, polyLap (p k) := by
  simp only [polyLap_def, map_sum]; exact Finset.sum_comm

/-- Agreement between the formal polynomial Laplacian `polyLap` and `vecLaplacian`. -/
theorem polyLap_eval_eq_vecLaplacian (p : MvPolynomial (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    MvPolynomial.eval (v : Fin 3 → ℝ) (polyLap p) =
      vecLaplacian (fun w ↦ MvPolynomial.eval (w : Fin 3 → ℝ) p) v := by
  rw [polyLap_def, map_sum, vecLaplacian_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : coordPartial i (fun w : EuclideanSpace ℝ (Fin 3) ↦
      MvPolynomial.eval (w : Fin 3 → ℝ) p) = fun w : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval (w : Fin 3 → ℝ) (MvPolynomial.pderiv i p) :=
    funext fun w ↦ (polyGrad_apply_eq_coordPartial p w i).symm
  rw [h1, ← polyGrad_apply_eq_coordPartial (MvPolynomial.pderiv i p) v i, polyGrad_apply]

/-- Exact 3D polynomial Laplacian of `‖v‖^{2k+2}`:
`Δ_{v,v} ((X₀² + X₁² + X₂²)^{k+1}) = (2k + 2)(2k + 3) (X₀² + X₁² + X₂²)^k`. -/
theorem polyLap_radialEvenPoly_succ (k : ℕ) :
    polyLap (radialEvenPoly (k + 1)) = ((2 * k + 2 : ℝ) * (2 * k + 3 : ℝ)) • radialEvenPoly k := by
  set r2 : MvPolynomial (Fin 3) ℝ := ∑ j : Fin 3, MvPolynomial.X j ^ 2
  have hr2 : ∀ m : ℕ, radialEvenPoly m = r2 ^ m := fun m ↦ by rw [radialEvenPoly_def]
  have hp1 : ∀ i : Fin 3, MvPolynomial.pderiv i r2 = 2 • MvPolynomial.X i := fun i ↦ by
    simp only [r2, map_sum, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
    rw [Finset.sum_eq_single i]
    · simp [nsmul_eq_mul, mul_comm]
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h1 : ∀ i : Fin 3, MvPolynomial.pderiv i (r2 ^ (k + 1)) =
      (2 * (k + 1)) • (MvPolynomial.X i * r2 ^ k) := fun i ↦ by
    rw [MvPolynomial.pderiv_pow, hp1 i, Nat.add_sub_cancel]; simp only [nsmul_eq_mul]
    push_cast; ring
  have h2 : ∀ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i (r2 ^ (k + 1))) =
      (2 * (k + 1)) • (r2 ^ k + (2 * k) • (MvPolynomial.X i ^ 2 * r2 ^ (k - 1))) := fun i ↦ by
    rw [h1 i, map_nsmul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul]
    cases k with
    | zero => simp
    | succ m =>
      rw [MvPolynomial.pderiv_pow, hp1 i, Nat.add_sub_cancel]; simp only [nsmul_eq_mul]
      push_cast; ring
  rw [hr2 (k + 1), hr2 k, polyLap_def]
  simp_rw [h2]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.smul_sum, ← Finset.sum_mul,
    show ∑ x : Fin 3, MvPolynomial.X x ^ 2 = r2 from rfl]
  cases k with
  | zero =>
    simp only [pow_zero, mul_zero, mul_one, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    norm_num; simp only [map_ofNat]
  | succ m =>
    rw [Nat.add_sub_cancel, show r2 * r2 ^ m = r2 ^ (m + 1) by ring]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, map_add, map_natCast,
      map_ofNat, eq_natCast]
    push_cast; ring

/-- Polynomial Gram matrix `R_{αβ}[f] = ∫ v, ⟪∇_v H_α(v - U), ∇_v H_β(v - U)⟫ * f(v)`. -/
noncomputable def gramMatrix {ι : Type*} (H : ι → MvPolynomial (Fin 3) ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun α β ↦ ∫ v, ⟪polyGrad (H α) (v - U), polyGrad (H β) (v - U)⟫ * f v

theorem gramMatrix_def {ι : Type*} (H : ι → MvPolynomial (Fin 3) ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : gramMatrix H U f =
      Matrix.of fun α β ↦ ∫ v, ⟪polyGrad (H α) (v - U), polyGrad (H β) (v - U)⟫ * f v := by rfl
@[simp, grind =] theorem gramMatrix_apply {ι : Type*} (H : ι → MvPolynomial (Fin 3) ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) (f : EuclideanSpace ℝ (Fin 3) → ℝ) (α β : ι) :
    gramMatrix H U f α β = ∫ v, ⟪polyGrad (H α) (v - U), polyGrad (H β) (v - U)⟫ * f v := by rfl

/-- Polynomial Laplacian moment vector `Q_α[f] = ∫ v, (Δ_{v,v} H_α)(v - U) * f(v)`. -/
noncomputable def laplacianVec {ι : Type*} (H : ι → MvPolynomial (Fin 3) ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ι → ℝ :=
  fun α ↦ ∫ v, MvPolynomial.eval ((v - U : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ)
    (polyLap (H α)) * f v

theorem laplacianVec_def {ι : Type*} (H : ι → MvPolynomial (Fin 3) ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    laplacianVec H U f = fun α ↦ ∫ v,
      MvPolynomial.eval ((v - U : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) (polyLap (H α)) * f v :=
  by rfl
@[simp, grind =] theorem laplacianVec_apply {ι : Type*} (H : ι → MvPolynomial (Fin 3) ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) (f : EuclideanSpace ℝ (Fin 3) → ℝ) (α : ι) :
    laplacianVec H U f α = ∫ v, MvPolynomial.eval
      ((v - U : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) (polyLap (H α)) * f v := by rfl

/-- Entropy shift vector `G` supported on `φ` with `G_φ = -2 Q_φ`. -/
def entropyShift {ι : Type*} [DecidableEq ι] (Q : ι → ℝ) (φ : ι) : ι → ℝ :=
  Pi.single φ (-2 * Q φ)

theorem entropyShift_def {ι : Type*} [DecidableEq ι] (Q : ι → ℝ) (φ : ι) :
    entropyShift Q φ = Pi.single φ (-2 * Q φ) := by rfl
theorem entropyShift_apply {ι : Type*} [DecidableEq ι] (Q : ι → ℝ) (φ α : ι) :
    entropyShift Q φ α = if α = φ then -2 * Q φ else 0 := by
  simp [entropyShift_def, Pi.single_apply, eq_comm]
@[simp, grind =] theorem entropyShift_apply_self {ι : Type*} [DecidableEq ι] (Q : ι → ℝ)
    (φ : ι) : entropyShift Q φ φ = -2 * Q φ := by simp [entropyShift_def]
@[simp, grind =] theorem entropyShift_apply_of_ne {ι : Type*} [DecidableEq ι] (Q : ι → ℝ)
    {φ α : ι} (h : α ≠ φ) : entropyShift Q φ α = 0 := by simp [entropyShift_def, h]

/-- Auxiliary coefficient vector `\hat{c} = R⁻¹ *ᵥ (Q + G)`. -/
noncomputable def hatCoeffs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (Q : ι → ℝ) (φ : ι) : ι → ℝ := R⁻¹ *ᵥ (Q + entropyShift Q φ)

theorem hatCoeffs_def {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ) (Q : ι → ℝ)
    (φ : ι) : hatCoeffs R Q φ = R⁻¹ *ᵥ (Q + entropyShift Q φ) := by rfl

/-- Coupled scalar entry `S = Q ⬝ᵥ \hat{c}` in the bottom-right corner of `coupledMatrix`. -/
noncomputable def coupledScalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (Q : ι → ℝ) (φ : ι) : ℝ := Q ⬝ᵥ hatCoeffs R Q φ

theorem coupledScalar_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (Q : ι → ℝ) (φ : ι) : coupledScalar R Q φ = Q ⬝ᵥ hatCoeffs R Q φ := by rfl

/-- Expanded formula `S = Q ⬝ᵥ (R⁻¹ *ᵥ Q) - 2 * Q_φ * (R⁻¹ *ᵥ Q)_φ` for symmetric `R`. -/
theorem coupledScalar_eq_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℝ} (hR : R.IsSymm) (Q : ι → ℝ) (φ : ι) :
    coupledScalar R Q φ = Q ⬝ᵥ (R⁻¹ *ᵥ Q) - 2 * Q φ * (R⁻¹ *ᵥ Q) φ := by
  have hinv : R⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hR.eq]
  rw [coupledScalar_def, hatCoeffs_def, Matrix.mulVec_add, dotProduct_add]
  have hG : Q ⬝ᵥ (R⁻¹ *ᵥ entropyShift Q φ) = -2 * Q φ * (R⁻¹ *ᵥ Q) φ := by
    simp only [dotProduct, Matrix.mulVec, entropyShift_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by rw [hinv.apply α φ]; ring
  rw [hG]; ring

/-- Block-bordered coupled system matrix `L = blockBorder R_bar Q_bar S` on
`{α : ι // α ≠ φ} ⊕ Unit`. -/
noncomputable def coupledMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (Q : ι → ℝ) (φ : ι) :
    Matrix ({α : ι // α ≠ φ} ⊕ Unit) ({α : ι // α ≠ φ} ⊕ Unit) ℝ :=
  Matrix.blockBorder (R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val)
    (fun α : {α : ι // α ≠ φ} ↦ Q α.1) (coupledScalar R Q φ)

theorem coupledMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (Q : ι → ℝ) (φ : ι) :
    coupledMatrix R Q φ = Matrix.blockBorder
      (R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val)
      (fun α : {α : ι // α ≠ φ} ↦ Q α.1) (coupledScalar R Q φ) := by rfl

/-- Symmetry of `coupledMatrix R Q φ` whenever `R` is symmetric. -/
theorem coupledMatrix_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℝ} (hR : R.IsSymm) (Q : ι → ℝ) (φ : ι) : (coupledMatrix R Q φ).IsSymm := by
  rw [coupledMatrix_def, Matrix.isSymm_blockBorder_iff]; exact hR.submatrix Subtype.val

/-- Coupled right-hand side vector `Sum.elim bBar (fun _ ↦ h)` on `{α : ι // α ≠ φ} ⊕ Unit`. -/
def coupledRhs {ι : Type*} (φ : ι) (bBar : {α : ι // α ≠ φ} → ℝ) (h : ℝ) :
    {α : ι // α ≠ φ} ⊕ Unit → ℝ := Sum.elim bBar fun _ ↦ h

theorem coupledRhs_def {ι : Type*} (φ : ι) (bBar : {α : ι // α ≠ φ} → ℝ) (h : ℝ) :
    coupledRhs φ bBar h = Sum.elim bBar fun _ ↦ h := by rfl
@[simp, grind =] theorem coupledRhs_inl {ι : Type*} (φ : ι) (bBar : {α : ι // α ≠ φ} → ℝ)
    (h : ℝ) (α : {α : ι // α ≠ φ}) : coupledRhs φ bBar h (Sum.inl α) = bBar α := by rfl
@[simp, grind =] theorem coupledRhs_inr {ι : Type*} (φ : ι) (bBar : {α : ι // α ≠ φ} → ℝ)
    (h : ℝ) (u : Unit) : coupledRhs φ bBar h (Sum.inr u) = h := by rfl

/-- Coefficient reconstruction `c_α = c'_α + c'_φ \hat{c}_α` (`α ≠ φ`) and
`c_φ = c'_φ \hat{c}_φ`. -/
def reconstructCoeffs {ι : Type*} [DecidableEq ι] (φ : ι) (c' cHat : ι → ℝ) : ι → ℝ :=
  fun α ↦ (if α = φ then 0 else c' α) + c' φ * cHat α

theorem reconstructCoeffs_def {ι : Type*} [DecidableEq ι] (φ : ι) (c' cHat : ι → ℝ) :
    reconstructCoeffs φ c' cHat = fun α ↦ (if α = φ then 0 else c' α) + c' φ * cHat α := by rfl
theorem reconstructCoeffs_apply {ι : Type*} [DecidableEq ι] (φ : ι) (c' cHat : ι → ℝ) (α : ι) :
    reconstructCoeffs φ c' cHat α = if α = φ then c' φ * cHat φ else c' α + c' φ * cHat α := by
  by_cases h : α = φ <;> simp [reconstructCoeffs_def, h]
@[simp, grind =] theorem reconstructCoeffs_apply_self {ι : Type*} [DecidableEq ι] (φ : ι)
    (c' cHat : ι → ℝ) : reconstructCoeffs φ c' cHat φ = c' φ * cHat φ := by
  simp [reconstructCoeffs_def]
@[simp, grind =] theorem reconstructCoeffs_apply_of_ne {ι : Type*} [DecidableEq ι] {φ α : ι}
    (h : α ≠ φ) (c' cHat : ι → ℝ) : reconstructCoeffs φ c' cHat α = c' α + c' φ * cHat α := by
  simp [reconstructCoeffs_def, h]

private lemma sum_ite_ne_eq_sum_subtype {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid E] (φ : ι) (g : ι → E) :
    ∑ α : ι, (if α = φ then 0 else g α) = ∑ α : {α : ι // α ≠ φ}, g α.1 := by
  rw [← Fintype.sum_equiv (basisSplitEquiv φ)
    (fun x ↦ if basisSplitEquiv φ x = φ then 0 else g (basisSplitEquiv φ x))
    (fun α ↦ if α = φ then 0 else g α) (fun _ ↦ rfl), Fintype.sum_sum_type]
  simp only [basisSplitEquiv_inl, basisSplitEquiv_inr, ↓reduceIte, Fintype.sum_unique, add_zero]
  exact Finset.sum_congr rfl fun α _ ↦ by simp [α.2]

/-- Potential identity `∑ α, c_α H_α = (∑ α ≠ φ, c'_α H_α) + c'_φ ∑ α, \hat{c}_α H_α`. -/
theorem potential_reconstructCoeffs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι) (c' cHat : ι → ℝ) (H : ι → MvPolynomial (Fin 3) ℝ) :
    ∑ α : ι, reconstructCoeffs φ c' cHat α • H α =
      (∑ α : {α : ι // α ≠ φ}, c' α.1 • H α.1) + c' φ • ∑ α : ι, cHat α • H α := by
  simp only [reconstructCoeffs_def, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  congr 1; simpa [ite_smul, zero_smul] using sum_ite_ne_eq_sum_subtype φ (fun α ↦ c' α • H α)

/-- Repaired Fisher entropic constraint right-hand side `(2k + 2)(2k + 3) c_d m^{(2k)}_0`. -/
def entropyRhs (k : ℕ) (cd m2k : ℝ) : ℝ := ((2 * k + 2 : ℝ) * (2 * k + 3 : ℝ)) * cd * m2k

theorem entropyRhs_def (k : ℕ) (cd m2k : ℝ) :
    entropyRhs k cd m2k = ((2 * k + 2 : ℝ) * (2 * k + 3 : ℝ)) * cd * m2k := by rfl

end SystemAssembly

/-! ### 2. Symmetry and positive definiteness of `R[f]` -/

section GramPosDef

/-- A multivariate polynomial over a characteristic-zero integral domain has all partial
derivatives zero iff it is a constant polynomial. -/
theorem forall_pderiv_eq_zero_iff {R σ : Type*} [CommRing R] [CharZero R] [NoZeroDivisors R]
    (q : MvPolynomial σ R) :
    (∀ i : σ, MvPolynomial.pderiv i q = 0) ↔ ∃ c : R, q = MvPolynomial.C c := by
  classical
  refine ⟨fun h ↦ ⟨q.coeff 0, MvPolynomial.ext _ _ fun n ↦ ?_⟩, ?_⟩
  · by_cases hn : n = 0
    · subst hn; simp
    · rw [show (MvPolynomial.C (q.coeff 0)).coeff n = 0 from by
        rw [MvPolynomial.coeff_C, ite_eq_right]; exact fun h0 ↦ absurd h0.symm hn]
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hn
      let m : σ →₀ ℕ := n - Finsupp.single i 1
      have hni : n i ≠ 0 := Finsupp.mem_support_iff.mp hi
      have hm : m + Finsupp.single i 1 = n := by
        ext j; by_cases hj : j = i
        · subst hj; simp only [m, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [m, hj]
      have hp := congrArg (fun p : MvPolynomial σ R ↦ p.coeff m) (h i)
      simp only [MvPolynomial.coeff_pderiv, hm] at hp
      change q.coeff n * ((m i : R) + 1) = 0 at hp
      exact (mul_eq_zero.mp hp).resolve_right (by exact_mod_cast Nat.succ_ne_zero (m i))
  · rintro ⟨c, rfl⟩ i; exact MvPolynomial.pderiv_C

/-- Equivalence between `{1} ∪ {H_α}` being linearly independent and `{∇ H_α}` being linearly
independent in `(Fin 3 → MvPolynomial (Fin 3) ℝ)`. -/
theorem linearIndependent_option_elim_one_iff_pderiv {ι : Type*} [Finite ι]
    (H : ι → MvPolynomial (Fin 3) ℝ) :
    LinearIndependent ℝ (fun x : Option ι ↦ Option.elim x (1 : MvPolynomial (Fin 3) ℝ) H) ↔
      LinearIndependent ℝ (fun α (i : Fin 3) ↦ MvPolynomial.pderiv i (H α)) := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro hH z hz
    have hp : ∀ i : Fin 3, MvPolynomial.pderiv i (∑ α, z α • H α) = 0 := fun i ↦ by
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, map_sum,
        Derivation.map_smul] using congrFun hz i
    obtain ⟨c, hc⟩ := (forall_pderiv_eq_zero_iff _).mp hp
    let w : Option ι → ℝ := fun x ↦ Option.elim x (-c) z
    have hw : ∑ x : Option ι, w x • Option.elim x (1 : MvPolynomial (Fin 3) ℝ) H = 0 := by
      rw [Fintype.sum_option]
      simp only [w, Option.elim_none, Option.elim_some, neg_smul, ← MvPolynomial.C_eq_smul_one]
      change -(MvPolynomial.C c) + ∑ α, z α • H α = 0; rw [hc, neg_add_cancel]
    exact fun α ↦ hH w hw (some α)
  · intro hp w hw
    have hq : ∀ i : Fin 3, MvPolynomial.pderiv i (∑ α, w (some α) • H α) = 0 := fun i ↦ by
      have hi := congrArg (MvPolynomial.pderiv i) hw
      rw [Fintype.sum_option] at hi
      simpa [← MvPolynomial.C_eq_smul_one, MvPolynomial.pderiv_C] using hi
    have hsome : ∀ α, w (some α) = 0 := hp (fun α ↦ w (some α)) (by
      funext i; simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, map_sum,
        Derivation.map_smul] using hq i)
    have hnone : w none = 0 := by
      rw [Fintype.sum_option] at hw
      simp only [Option.elim_none, Option.elim_some, hsome, zero_smul, Finset.sum_const_zero,
        add_zero, ← MvPolynomial.C_eq_smul_one] at hw
      simpa using congrArg (fun p : MvPolynomial (Fin 3) ℝ ↦ p.coeff 0) hw
    rintro (_ | α); exacts [hnone, hsome α]

/-- Symmetry of the polynomial Gram matrix `gramMatrix H U f`. -/
theorem gramMatrix_isSymm {ι : Type*} (H : ι → MvPolynomial (Fin 3) ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    (gramMatrix H U f).IsSymm := by
  ext α β; simp only [Matrix.transpose_apply, gramMatrix_apply, real_inner_comm]

private lemma norm_sq_polyGrad_sum_mul {ι : Type*} [Fintype ι] (H : ι → MvPolynomial (Fin 3) ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) (f : EuclideanSpace ℝ (Fin 3) → ℝ) (z : ι → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖polyGrad (∑ α, z α • H α) (v - U)‖ ^ 2 * f v = ∑ α : ι, ∑ β : ι,
      (z α * z β) * (⟪polyGrad (H α) (v - U), polyGrad (H β) (v - U)⟫ * f v) := by
  rw [← real_inner_self_eq_norm_sq, polyGrad_sum]
  simp only [polyGrad_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [real_inner_comm]; ring

/-- Quadratic form identity for `gramMatrix`:
`z ⬝ᵥ (gramMatrix H U f *ᵥ z) = ∫ v, ‖polyGrad (∑ α, z α • H α) (v - U)‖ ^ 2 * f v`. -/
theorem dotProduct_gramMatrix_mulVec {ι : Type*} [Fintype ι]
    {H : ι → MvPolynomial (Fin 3) ℝ} {U : EuclideanSpace ℝ (Fin 3)}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hR_int : ∀ α β, Integrable
      (fun v ↦ ⟪polyGrad (H α) (v - U), polyGrad (H β) (v - U)⟫ * f v)) (z : ι → ℝ) :
    z ⬝ᵥ (gramMatrix H U f *ᵥ z) = ∫ v, ‖polyGrad (∑ α, z α • H α) (v - U)‖ ^ 2 * f v := by
  have hsum : ∀ α : ι, Integrable (fun v ↦ ∑ β : ι,
      (z α * z β) * (⟪polyGrad (H α) (v - U), polyGrad (H β) (v - U)⟫ * f v)) :=
    fun α ↦ integrable_finsetSum _ fun β _ ↦ (hR_int α β).const_mul (z α * z β)
  calc
    z ⬝ᵥ (gramMatrix H U f *ᵥ z)
        = ∑ α : ι, ∑ β : ι,
            (z α * z β) * ∫ v, ⟪polyGrad (H α) (v - U), polyGrad (H β) (v - U)⟫ * f v := by
          simp only [dotProduct, Matrix.mulVec, gramMatrix_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
    _ = ∑ α : ι, ∫ v, ∑ β : ι,
          (z α * z β) * (⟪polyGrad (H α) (v - U), polyGrad (H β) (v - U)⟫ * f v) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_; simp_rw [← integral_const_mul]
        rw [integral_finsetSum _ fun β _ ↦ (hR_int α β).const_mul (z α * z β)]
    _ = ∫ v, ∑ α : ι, ∑ β : ι,
          (z α * z β) * (⟪polyGrad (H α) (v - U), polyGrad (H β) (v - U)⟫ * f v) :=
        (integral_finsetSum _ fun α _ ↦ hsum α).symm
    _ = ∫ v, ‖polyGrad (∑ α, z α • H α) (v - U)‖ ^ 2 * f v := by
        congr 1; funext v; exact (norm_sq_polyGrad_sum_mul H U f z v).symm

/-- Positive semidefiniteness of `gramMatrix H U f` for any nonnegative density `f` with
integrable Gram entries. -/
theorem gramMatrix_posSemidef {ι : Type*} [Finite ι]
    {H : ι → MvPolynomial (Fin 3) ℝ} {U : EuclideanSpace ℝ (Fin 3)}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_nonneg : ∀ v, 0 ≤ f v)
    (hR_int : ∀ α β, Integrable
      (fun v ↦ ⟪polyGrad (H α) (v - U), polyGrad (H β) (v - U)⟫ * f v)) :
    (gramMatrix H U f).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (gramMatrix_isSymm H U f)) fun z ↦ ?_
  rw [star_trivial, dotProduct_gramMatrix_mulVec hR_int]
  exact integral_nonneg fun v ↦ mul_nonneg (sq_nonneg _) (hf_nonneg v)

/-- **Positive definiteness of `gramMatrix H U f`** (repaired): whenever
`{1} ∪ {H_α}` is linearly independent over `ℝ` (`LinearIndependent ℝ (fun x ↦ x.elim 1 H)`,
equivalently `{∇ H_α}` is linearly independent) and `f` is nonnegative with `0 < ∫ v, f v`
(which automatically entails `Integrable f`) and integrable Gram entries, `gramMatrix H U f` is
positive definite. -/
theorem gramMatrix_posDef {ι : Type*} [Finite ι]
    {H : ι → MvPolynomial (Fin 3) ℝ} {U : EuclideanSpace ℝ (Fin 3)}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hH : LinearIndependent ℝ (fun x : Option ι ↦ Option.elim x (1 : MvPolynomial (Fin 3) ℝ) H))
    (hf_nonneg : ∀ v, 0 ≤ f v) (hf_pos : 0 < ∫ v, f v)
    (hR_int : ∀ α β, Integrable
      (fun v ↦ ⟪polyGrad (H α) (v - U), polyGrad (H β) (v - U)⟫ * f v)) :
    (gramMatrix H U f).PosDef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (gramMatrix_isSymm H U f)) fun z hz ↦ ?_
  rw [star_trivial]
  have hnonneg : 0 ≤ z ⬝ᵥ (gramMatrix H U f *ᵥ z) := by
    simpa [star_trivial] using (gramMatrix_posSemidef hf_nonneg hR_int).dotProduct_mulVec_nonneg z
  refine lt_of_le_of_ne hnonneg (fun hzero ↦ ?_)
  have hz0 : z ⬝ᵥ (gramMatrix H U f *ᵥ z) = 0 := hzero.symm
  rw [dotProduct_gramMatrix_mulVec hR_int] at hz0
  set q : MvPolynomial (Fin 3) ℝ := ∑ α, z α • H α
  have hq_int : Integrable (fun v ↦ ‖polyGrad q (v - U)‖ ^ 2 * f v) := by
    change Integrable (fun v ↦ ‖polyGrad (∑ α, z α • H α) (v - U)‖ ^ 2 * f v)
    simp_rw [norm_sq_polyGrad_sum_mul H U f z]
    exact integrable_finsetSum _ fun α _ ↦
      integrable_finsetSum _ fun β _ ↦ (hR_int α β).const_mul (z α * z β)
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun v ↦ mul_nonneg (sq_nonneg _) (hf_nonneg v)) hq_int).mp hz0
  set S : Set (EuclideanSpace ℝ (Fin 3)) := {v | 0 < f v}
  have hS_pos : 0 < volume S := by
    by_contra hle
    have hvol0 : volume S = 0 := le_antisymm (le_of_not_gt hle) zero_le
    have hf_ae : f =ᵐ[volume] 0 :=
      (by rw [Filter.EventuallyLE, ae_iff]; convert hvol0 using 2; ext v; simp [S] :
        f ≤ᵐ[volume] 0).antisymm (Filter.Eventually.of_forall hf_nonneg)
    linarith [integral_eq_zero_of_ae hf_ae]
  have hpderiv0 : ∀ i : Fin 3, MvPolynomial.pderiv i q = 0 := by
    intro i; by_contra hp
    let T : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ) := fun v ↦
      ((v - U : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ)
    have hT : MeasurePreserving T volume volume :=
      (PiLp.volume_preserving_ofLp (Fin 3)).comp (measurePreserving_sub_right volume U)
    set Z : Set (Fin 3 → ℝ) := {x | MvPolynomial.eval x (MvPolynomial.pderiv i q) = 0}
    have hTZ_null : volume (T ⁻¹' Z) = 0 := by
      have hZm : NullMeasurableSet Z volume :=
        (MvPolynomial.measurableSet_setOfPred_eval_eq_zero
          (MvPolynomial.pderiv i q)).nullMeasurableSet
      rw [hT.measure_preimage hZm, MvPolynomial.volume_setOfPred_eval_eq_zero _ hp]
    have hdiff_null : volume (S \ T ⁻¹' Z) = 0 := by
      rw [show S \ T ⁻¹' Z = {v | ¬ (v ∈ S → v ∈ T ⁻¹' Z)} from by ext v; simp [not_imp], ← ae_iff]
      filter_upwards [hae] with v hv hvS
      have hnorm0 : ‖polyGrad q (v - U)‖ = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hv).resolve_right (ne_of_gt hvS))
      simpa [T, Z, polyGrad_apply] using show polyGrad q (v - U) i = 0 by
        simp [norm_eq_zero.mp hnorm0]
    have hS_le : volume S ≤ volume (S \ T ⁻¹' Z) + volume (T ⁻¹' Z) :=
      (measure_mono fun v hv ↦ by
        by_cases hmem : v ∈ T ⁻¹' Z <;> [exact Or.inr hmem; exact Or.inl ⟨hv, hmem⟩]).trans
        (measure_union_le _ _)
    rw [hdiff_null, hTZ_null, add_zero] at hS_le; exact (not_le_of_gt hS_pos) hS_le
  obtain ⟨c, hc⟩ := (forall_pderiv_eq_zero_iff q).mp hpderiv0
  let w : Option ι → ℝ := fun x ↦ Option.elim x (-c) z
  have hsum_w : ∑ x : Option ι, w x • Option.elim x (1 : MvPolynomial (Fin 3) ℝ) H = 0 := by
    rw [Fintype.sum_option]
    simp only [w, Option.elim_none, Option.elim_some, neg_smul, ← MvPolynomial.C_eq_smul_one]
    change -(MvPolynomial.C c) + q = 0; rw [hc, neg_add_cancel]
  exact hz (funext fun α ↦ Fintype.linearIndependent_iff.mp hH w hsum_w (some α))

/-- **Erratum witness (Appendix A)**: if `H` contains the constant polynomial `1` (as in `I_r^3`
including `(0, 0, 0)`), then `gramMatrix H U f` has zero determinant and is not positive definite.
-/
theorem gramMatrix_not_posDef_of_const_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ι → MvPolynomial (Fin 3) ℝ} (U : EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) {α₀ : ι} (hα₀ : H α₀ = 1) :
    (gramMatrix H U f).det = 0 ∧ ¬ (gramMatrix H U f).PosDef := by
  have hrow : ∀ β : ι, gramMatrix H U f α₀ β = 0 := fun β ↦ by simp [gramMatrix_apply, hα₀]
  refine ⟨Matrix.det_eq_zero_of_row_eq_zero α₀ hrow, fun hpd ↦ ?_⟩
  have hpos := hpd.dotProduct_mulVec_pos
    (Function.ne_iff.mpr ⟨α₀, by simp⟩ : (Pi.single α₀ (1 : ℝ) : ι → ℝ) ≠ 0)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hrow α₀,
    lt_self_iff_false] at hpos

/-- Concrete instantiation of `gramMatrix_not_posDef_of_const_mem` on `multiIndexSet 3 r` with
`monomial3`. -/
theorem gramMatrix_monomial3_not_posDef (r : ℕ) (U : EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    (gramMatrix (fun α : multiIndexSet 3 r ↦ monomial3 α.1) U f).det = 0 ∧
      ¬ (gramMatrix (fun α : multiIndexSet 3 r ↦ monomial3 α.1) U f).PosDef := by
  refine gramMatrix_not_posDef_of_const_mem U f (α₀ := ⟨0, zero_mem_multiIndexSet 3 r⟩) ?_
  have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin 3 → ℕ) = 0 := by ext i; simp
  rw [monomial3_def, h0, MvPolynomial.monomial_zero']; rfl

end GramPosDef

/-! ### 3. Schur complement, repaired invertibility, reconstruction, and block inverse -/

section LinearSystemTheory

/-- Splitting a symmetric matrix `R` along `basisSplitEquiv φ` puts it into `Matrix.blockBorder`
form. -/
theorem submatrix_basisSplitEquiv_eq_blockBorder {ι : Type*} [DecidableEq ι]
    {R : Matrix ι ι ℝ} (hR : R.IsSymm) (φ : ι) :
    R.submatrix (basisSplitEquiv φ) (basisSplitEquiv φ) =
      Matrix.blockBorder (R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val)
        (fun α : {α : ι // α ≠ φ} ↦ R α.1 φ) (R φ φ) := by
  ext (i | i) (j | j) <;> first | rfl | simp [Matrix.blockBorder_apply_inr_inl, hR.apply φ j.1]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_submatrix_basisSplitEquiv {R : Matrix ι ι ℝ} (hR : R.IsSymm)
    (hdet : IsUnit R.det) (φ : ι)
    (hdetBar : IsUnit (R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val).det) :
    let R_bar : Matrix {α : ι // α ≠ φ} {α : ι // α ≠ φ} ℝ := R.submatrix Subtype.val Subtype.val
    let r : {α : ι // α ≠ φ} → ℝ := fun α ↦ R α.1 φ
    let σ : ℝ := Matrix.schurComplementScalar R_bar r (R φ φ)
    σ ≠ 0 ∧ R⁻¹.submatrix (basisSplitEquiv φ) (basisSplitEquiv φ) =
      Matrix.blockBorder (R_bar⁻¹ + σ⁻¹ • Matrix.vecMulVec (R_bar⁻¹ *ᵥ r) (R_bar⁻¹ *ᵥ r))
        (-(σ⁻¹ • (R_bar⁻¹ *ᵥ r))) σ⁻¹ := by
  intro R_bar r σ
  have hdet_eq : R.det = R_bar.det * σ := by
    rw [← Matrix.det_submatrix_equiv_self (basisSplitEquiv φ) R,
      submatrix_basisSplitEquiv_eq_blockBorder hR φ, Matrix.det_blockBorder hdetBar r (R φ φ)]
  have hσ : σ ≠ 0 := fun h0 ↦ hdet.ne_zero (by rw [hdet_eq, h0, mul_zero])
  refine ⟨hσ, ?_⟩
  rw [← Matrix.inv_submatrix_equiv R (basisSplitEquiv φ) (basisSplitEquiv φ),
    submatrix_basisSplitEquiv_eq_blockBorder hR φ]
  exact Matrix.inv_blockBorder_of_isSymm (hR.submatrix Subtype.val) hdetBar r hσ

/-- **Sherman–Morrison submatrix inverse formula** (Section 6.2): for symmetric invertible `R`
with invertible complementary block `R_bar`, `R_bar⁻¹` equals the principal block `K` of `R⁻¹`
minus `(R⁻¹ φ φ)⁻¹ • vecMulVec w w`, where `w_α = (R⁻¹)_{α,φ}`. -/
theorem submatrix_inv_shermanMorrison {R : Matrix ι ι ℝ} (hR : R.IsSymm) (hdet : IsUnit R.det)
    (φ : ι)
    (hdetBar : IsUnit (R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val).det) :
    (R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val)⁻¹ =
      (R⁻¹).submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val -
        (R⁻¹ φ φ)⁻¹ • Matrix.vecMulVec (fun α : {α : ι // α ≠ φ} ↦ R⁻¹ α.1 φ)
          (fun α : {α : ι // α ≠ φ} ↦ R⁻¹ α.1 φ) := by
  set R_bar : Matrix {α : ι // α ≠ φ} {α : ι // α ≠ φ} ℝ := R.submatrix Subtype.val Subtype.val
  set r : {α : ι // α ≠ φ} → ℝ := fun α ↦ R α.1 φ
  set v : {α : ι // α ≠ φ} → ℝ := R_bar⁻¹ *ᵥ r
  set σ : ℝ := Matrix.schurComplementScalar R_bar r (R φ φ)
  obtain ⟨hσ, hinv_sub⟩ := inv_submatrix_basisSplitEquiv hR hdet φ hdetBar
  have hφφ : R⁻¹ φ φ = σ⁻¹ := by
    simpa [Matrix.blockBorder_apply_inr_inr] using congrFun₂ hinv_sub (Sum.inr ()) (Sum.inr ())
  have hcol : (fun α : {α : ι // α ≠ φ} ↦ R⁻¹ α.1 φ) = -(σ⁻¹ • v) := funext fun α ↦ by
    simpa [Matrix.blockBorder_apply_inl_inr] using congrFun₂ hinv_sub (Sum.inl α) (Sum.inr ())
  have hK : (R⁻¹).submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val =
      R_bar⁻¹ + σ⁻¹ • Matrix.vecMulVec v v := by
    ext α β
    simpa [Matrix.blockBorder_apply_inl_inl] using congrFun₂ hinv_sub (Sum.inl α) (Sum.inl β)
  rw [hK, hφφ, inv_inv, hcol]
  ext α β; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hσ]; ring

/-- **Exact Schur-complement identity** for `coupledMatrix R Q φ`:
`schurComplementScalar R_bar Q_bar S = (R⁻¹ φ φ) * ((r ⬝ᵥ (R_bar⁻¹ *ᵥ Q_bar)) ^ 2 - (Q φ) ^ 2)`. -/
theorem schurComplementScalar_coupledMatrix {R : Matrix ι ι ℝ} (hR : R.IsSymm)
    (hdet : IsUnit R.det) (Q : ι → ℝ) (φ : ι)
    (hdetBar : IsUnit (R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val).det) :
    Matrix.schurComplementScalar
        (R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val)
        (fun α : {α : ι // α ≠ φ} ↦ Q α.1) (coupledScalar R Q φ) =
      R⁻¹ φ φ * (((fun α : {α : ι // α ≠ φ} ↦ R α.1 φ) ⬝ᵥ
          ((R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val)⁻¹ *ᵥ
            fun α : {α : ι // α ≠ φ} ↦ Q α.1)) ^ 2 - Q φ ^ 2) := by
  set R_bar : Matrix {α : ι // α ≠ φ} {α : ι // α ≠ φ} ℝ := R.submatrix Subtype.val Subtype.val
  set r : {α : ι // α ≠ φ} → ℝ := fun α ↦ R α.1 φ
  set Q_bar : {α : ι // α ≠ φ} → ℝ := fun α ↦ Q α.1
  set v : {α : ι // α ≠ φ} → ℝ := R_bar⁻¹ *ᵥ r
  set σ : ℝ := Matrix.schurComplementScalar R_bar r (R φ φ)
  obtain ⟨_, hinv_sub⟩ := inv_submatrix_basisSplitEquiv hR hdet φ hdetBar
  have hφφ : R⁻¹ φ φ = σ⁻¹ := by
    simpa [Matrix.blockBorder_apply_inr_inr] using congrFun₂ hinv_sub (Sum.inr ()) (Sum.inr ())
  have hRbarInv_symm : R_bar⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (hR.submatrix Subtype.val).eq]
  have hvQ : v ⬝ᵥ Q_bar = r ⬝ᵥ (R_bar⁻¹ *ᵥ Q_bar) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hRbarInv_symm.eq,
      dotProduct_comm]
  have hS_reind : coupledScalar R Q φ = (Q ∘ basisSplitEquiv φ) ⬝ᵥ
      ((R⁻¹.submatrix (basisSplitEquiv φ) (basisSplitEquiv φ)) *ᵥ
        ((Q + entropyShift Q φ) ∘ basisSplitEquiv φ)) := by
    rw [coupledScalar_def, hatCoeffs_def]
    simp only [dotProduct, Matrix.mulVec, Function.comp_apply, Matrix.submatrix_apply, Pi.add_apply]
    rw [← Fintype.sum_equiv (basisSplitEquiv φ) (fun x ↦ Q (basisSplitEquiv φ x) * ∑ j : ι,
        R⁻¹ (basisSplitEquiv φ x) j * (Q j + entropyShift Q φ j))
      (fun α ↦ Q α * ∑ j : ι, R⁻¹ α j * (Q j + entropyShift Q φ j)) (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun x _ ↦ congrArg (Q (basisSplitEquiv φ x) * ·) ?_
    exact (Fintype.sum_equiv (basisSplitEquiv φ) (fun y ↦
        R⁻¹ (basisSplitEquiv φ x) (basisSplitEquiv φ y) *
          (Q (basisSplitEquiv φ y) + entropyShift Q φ (basisSplitEquiv φ y)))
      (fun j ↦ R⁻¹ (basisSplitEquiv φ x) j * (Q j + entropyShift Q φ j)) (fun _ ↦ rfl)).symm
  have hQ_comp : Q ∘ basisSplitEquiv φ = Sum.elim Q_bar (fun _ ↦ Q φ) := by ext (α | _) <;> rfl
  have hQG_comp : (Q + entropyShift Q φ) ∘ basisSplitEquiv φ = Sum.elim Q_bar (fun _ ↦ -Q φ) := by
    ext (α | _) <;> [simp [Q_bar, α.2]; (simp; ring)]
  have hvecMulVec : Matrix.vecMulVec v v *ᵥ Q_bar = (v ⬝ᵥ Q_bar) • v := by
    ext α; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun β _ ↦ by ring
  rw [Matrix.schurComplementScalar_def, hS_reind, hQ_comp, hQG_comp, hinv_sub,
    Matrix.blockBorder_mulVec, Matrix.dotProduct_block]
  change Q_bar ⬝ᵥ ((R_bar⁻¹ + σ⁻¹ • Matrix.vecMulVec v v) *ᵥ Q_bar + (-Q φ) • (-(σ⁻¹ • v))) +
      (fun _ : Unit ↦ Q φ) ⬝ᵥ (fun _ ↦ -(σ⁻¹ • v) ⬝ᵥ Q_bar + -Q φ * σ⁻¹) -
      Q_bar ⬝ᵥ (R_bar⁻¹ *ᵥ Q_bar) = _
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, hvecMulVec, neg_smul, smul_neg, neg_neg,
    dotProduct_add, dotProduct_add]
  simp_rw [dotProduct_smul, neg_dotProduct, smul_dotProduct]
  rw [dotProduct_comm Q_bar v, hvQ]; simp only [dotProduct, Fintype.sum_unique, smul_eq_mul, hφφ]
  ring

/-- Positive-definite specialization of `schurComplementScalar_coupledMatrix`. -/
theorem schurComplementScalar_coupledMatrix_of_posDef {R : Matrix ι ι ℝ} (hR : R.PosDef)
    (Q : ι → ℝ) (φ : ι) :
    Matrix.schurComplementScalar
        (R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val)
        (fun α : {α : ι // α ≠ φ} ↦ Q α.1) (coupledScalar R Q φ) =
      R⁻¹ φ φ * (((fun α : {α : ι // α ≠ φ} ↦ R α.1 φ) ⬝ᵥ
          ((R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val)⁻¹ *ᵥ
            fun α : {α : ι // α ≠ φ} ↦ Q α.1)) ^ 2 - Q φ ^ 2) :=
  schurComplementScalar_coupledMatrix (Matrix.isHermitian_iff_isSymm.mp hR.isHermitian)
    ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit) Q φ
    ((Matrix.isUnit_iff_isUnit_det _).mp (hR.submatrix Subtype.val_injective).isUnit)

/-- Determinant of `coupledMatrix R Q φ` when `R.PosDef`. -/
theorem det_coupledMatrix_of_posDef {R : Matrix ι ι ℝ} (hR : R.PosDef) (Q : ι → ℝ) (φ : ι) :
    (coupledMatrix R Q φ).det =
      (R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val).det *
        (R⁻¹ φ φ * (((fun α : {α : ι // α ≠ φ} ↦ R α.1 φ) ⬝ᵥ
            ((R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val)⁻¹ *ᵥ
              fun α : {α : ι // α ≠ φ} ↦ Q α.1)) ^ 2 - Q φ ^ 2)) := by
  have hdetBar : IsUnit (R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hR.submatrix Subtype.val_injective).isUnit
  rw [coupledMatrix_def, Matrix.det_blockBorder hdetBar,
    schurComplementScalar_coupledMatrix_of_posDef hR]

/-- For invertible `R`, `hatCoeffs R Q φ` solves `R *ᵥ x = Q + entropyShift Q φ`. -/
theorem mulVec_hatCoeffs {R : Matrix ι ι ℝ} (hdet : IsUnit R.det) (Q : ι → ℝ) (φ : ι) :
    R *ᵥ hatCoeffs R Q φ = Q + entropyShift Q φ := by
  rw [hatCoeffs_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hdet, Matrix.one_mulVec]

/-- For invertible `R`, any solution to `R *ᵥ x = Q + entropyShift Q φ` equals `hatCoeffs R Q φ`.
-/
theorem hatCoeffs_eq_of_mulVec_eq {R : Matrix ι ι ℝ} (hdet : IsUnit R.det) {Q x : ι → ℝ}
    {φ : ι} (hx : R *ᵥ x = Q + entropyShift Q φ) : x = hatCoeffs R Q φ := by
  rw [hatCoeffs_def, ← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hdet, Matrix.one_mulVec]

/-- Existence and uniqueness of `\hat{c}` solving `R *ᵥ x = Q + entropyShift Q φ` when
`R.PosDef`. -/
theorem existsUnique_hatCoeffs {R : Matrix ι ι ℝ} (hR : R.PosDef) (Q : ι → ℝ) (φ : ι) :
    ∃! x : ι → ℝ, R *ᵥ x = Q + entropyShift Q φ :=
  ⟨hatCoeffs R Q φ, mulVec_hatCoeffs ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit) Q φ,
    fun _ hx ↦ hatCoeffs_eq_of_mulVec_eq ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit) hx⟩

/-- **Sharp invertibility criterion for `coupledMatrix`** when `R.PosDef`:
`IsUnit (coupledMatrix R Q φ)` holds if and only if `|r ⬝ᵥ (R_bar⁻¹ *ᵥ Q_bar)| ≠ |Q φ|`. -/
theorem isUnit_coupledMatrix_iff {R : Matrix ι ι ℝ} (hR : R.PosDef) (Q : ι → ℝ) (φ : ι) :
    IsUnit (coupledMatrix R Q φ) ↔
      |(fun α : {α : ι // α ≠ φ} ↦ R α.1 φ) ⬝ᵥ
          ((R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val)⁻¹ *ᵥ
            fun α : {α : ι // α ≠ φ} ↦ Q α.1)| ≠ |Q φ| := by
  have hRbar_det : (R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val).det ≠ 0 :=
    (hR.submatrix Subtype.val_injective).det_pos.ne'
  have hinv_pos : 0 < R⁻¹ φ φ := by
    have hpos := hR.inv.dotProduct_mulVec_pos
      (Function.ne_iff.mpr ⟨φ, by simp⟩ : (Pi.single φ (1 : ℝ) : ι → ℝ) ≠ 0)
    simpa [star_trivial, dotProduct, Matrix.mulVec, Pi.single_apply] using hpos
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_coupledMatrix_of_posDef hR,
    ne_eq, mul_eq_zero, mul_eq_zero, not_or, not_or, sub_eq_zero, sq_eq_sq_iff_abs_eq_abs]
  simp only [hRbar_det, hinv_pos.ne', not_false_eq_true, true_and, ne_eq]

/-- **Repaired well-posedness characterization for the coupled system**: when `R.PosDef`,
`R *ᵥ x = Q + entropyShift Q φ` admits a unique solution (`hatCoeffs R Q φ`), and
`coupledMatrix R Q φ *ᵥ c' = b` admits a unique solution iff
`|r ⬝ᵥ (R_bar⁻¹ *ᵥ Q_bar)| ≠ |Q φ|`. -/
theorem existsUnique_coupledSystem_iff {R : Matrix ι ι ℝ} (hR : R.PosDef) (Q : ι → ℝ) (φ : ι)
    (b : {α : ι // α ≠ φ} ⊕ Unit → ℝ) :
    (∃! x : ι → ℝ, R *ᵥ x = Q + entropyShift Q φ) ∧
      ((∃! c' : {α : ι // α ≠ φ} ⊕ Unit → ℝ, coupledMatrix R Q φ *ᵥ c' = b) ↔
        |(fun α : {α : ι // α ≠ φ} ↦ R α.1 φ) ⬝ᵥ
            ((R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val)⁻¹ *ᵥ
              fun α : {α : ι // α ≠ φ} ↦ Q α.1)| ≠ |Q φ|) := by
  refine ⟨existsUnique_hatCoeffs hR Q φ, ?_⟩
  set L := coupledMatrix R Q φ
  have hunit_iff : (∃! c', L *ᵥ c' = b) ↔ IsUnit L := ⟨fun ⟨c', hc', huniq⟩ ↦ by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have hy : L *ᵥ (c' + (y - x)) = b := by
      rw [Matrix.mulVec_add, Matrix.mulVec_sub, hxy, sub_self, add_zero, hc']
    exact (sub_eq_zero.mp (by simpa using congrArg (· - c') (huniq (c' + (y - x)) hy))).symm,
    fun hL ↦ ⟨L⁻¹ *ᵥ b, by dsimp only; rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det L).mp hL), Matrix.one_mulVec],
      fun y hy ↦ by rw [← hy, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul L ((Matrix.isUnit_iff_isUnit_det L).mp hL), Matrix.one_mulVec]⟩⟩
  exact hunit_iff.trans (isUnit_coupledMatrix_iff hR Q φ)

/-- **Constraint satisfaction of reconstructed coefficients**: whenever `IsUnit R.det`,
`R *ᵥ cHat = Q + entropyShift Q φ`, and `coupledMatrix R Q φ *ᵥ (c' ∘ basisSplitEquiv φ) =
coupledRhs φ bBar h`, `c := reconstructCoeffs φ c' cHat` satisfies all moment-matching rows
`(R *ᵥ c) α = bBar α` (`α ≠ φ`) and the entropy constraint `Q ⬝ᵥ c = h`. -/
theorem reconstructCoeffs_solves_constraints {R : Matrix ι ι ℝ} (hdet : IsUnit R.det)
    {Q cHat c' : ι → ℝ} {φ : ι} {bBar : {α : ι // α ≠ φ} → ℝ} {h : ℝ}
    (hcHat : R *ᵥ cHat = Q + entropyShift Q φ)
    (hc' : coupledMatrix R Q φ *ᵥ (c' ∘ basisSplitEquiv φ) = coupledRhs φ bBar h) :
    (∀ α : {α : ι // α ≠ φ}, (R *ᵥ reconstructCoeffs φ c' cHat) α.1 = bBar α) ∧
      Q ⬝ᵥ reconstructCoeffs φ c' cHat = h := by
  have hcHat_eq : cHat = hatCoeffs R Q φ := hatCoeffs_eq_of_mulVec_eq hdet hcHat
  let c'₀ : ι → ℝ := fun α ↦ if α = φ then 0 else c' α
  let c'Bar : {α : ι // α ≠ φ} → ℝ := fun α ↦ c' α.1
  have hcomp : c' ∘ basisSplitEquiv φ = Sum.elim c'Bar (fun _ ↦ c' φ) := by ext (α | _) <;> rfl
  rw [hcomp, coupledMatrix_def, Matrix.blockBorder_mulVec, coupledRhs_def] at hc'
  have hbar_eq : (R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val) *ᵥ c'Bar +
      c' φ • (fun α : {α : ι // α ≠ φ} ↦ Q α.1) = bBar :=
    funext fun α ↦ by simpa using congrFun hc' (Sum.inl α)
  have heq_ent : (fun α : {α : ι // α ≠ φ} ↦ Q α.1) ⬝ᵥ c'Bar + c' φ * coupledScalar R Q φ = h :=
    by simpa using congrFun hc' (Sum.inr ())
  have hc_eq : reconstructCoeffs φ c' cHat = c'₀ + c' φ • cHat := rfl
  refine ⟨fun α ↦ ?_, ?_⟩
  · rw [hc_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hcHat, show (R *ᵥ c'₀) α.1 =
        ((R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val) *ᵥ c'Bar) α from by
      simpa [Matrix.mulVec, dotProduct, c'₀, c'Bar, mul_ite, mul_zero] using
        sum_ite_ne_eq_sum_subtype φ (fun β ↦ R α.1 β * c' β),
      show (Q + entropyShift Q φ) α.1 = Q α.1 from by simp [α.2]]
    exact congrFun hbar_eq α
  · rw [hc_eq, dotProduct_add, dotProduct_smul, smul_eq_mul, hcHat_eq, ← coupledScalar_def,
      show Q ⬝ᵥ c'₀ = (fun α : {α : ι // α ≠ φ} ↦ Q α.1) ⬝ᵥ c'Bar from by
        simpa [dotProduct, c'₀, c'Bar, mul_ite, mul_zero] using
          sum_ite_ne_eq_sum_subtype φ (fun β ↦ Q β * c' β)]
    exact heq_ent

/-- **Repaired block inverse formula for `coupledMatrix`** (Section 6.2): when `R` is symmetric,
its principal block `R_bar` is invertible, and `v = schurComplementScalar R_bar Q_bar S ≠ 0`,
`(coupledMatrix R Q φ)⁻¹ = blockBorder (R_bar⁻¹ + v⁻¹ • vecMulVec (R_bar⁻¹ *ᵥ Q_bar)
(R_bar⁻¹ *ᵥ Q_bar)) (-(v⁻¹ • (R_bar⁻¹ *ᵥ Q_bar))) v⁻¹`. -/
theorem inv_coupledMatrix_repaired {R : Matrix ι ι ℝ} (hR : R.IsSymm) (Q : ι → ℝ) (φ : ι)
    (hdetBar : IsUnit (R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val).det)
    (hv : Matrix.schurComplementScalar
      (R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val)
      (fun α : {α : ι // α ≠ φ} ↦ Q α.1) (coupledScalar R Q φ) ≠ 0) :
    (coupledMatrix R Q φ)⁻¹ =
      Matrix.blockBorder
        ((R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val)⁻¹ +
          (Matrix.schurComplementScalar
            (R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val)
            (fun α : {α : ι // α ≠ φ} ↦ Q α.1) (coupledScalar R Q φ))⁻¹ •
            Matrix.vecMulVec
              ((R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val)⁻¹ *ᵥ
                fun α : {α : ι // α ≠ φ} ↦ Q α.1)
              ((R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val)⁻¹ *ᵥ
                fun α : {α : ι // α ≠ φ} ↦ Q α.1))
        (-((Matrix.schurComplementScalar
            (R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val)
            (fun α : {α : ι // α ≠ φ} ↦ Q α.1) (coupledScalar R Q φ))⁻¹ •
            ((R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val)⁻¹ *ᵥ
              fun α : {α : ι // α ≠ φ} ↦ Q α.1)))
        (Matrix.schurComplementScalar
          (R.submatrix (Subtype.val : {α : ι // α ≠ φ} → ι) Subtype.val)
          (fun α : {α : ι // α ≠ φ} ↦ Q α.1) (coupledScalar R Q φ))⁻¹ := by
  rw [coupledMatrix_def]
  exact Matrix.inv_blockBorder_of_isSymm (hR.submatrix Subtype.val) hdetBar _ hv

end LinearSystemTheory

/-! ### 4. Errata counterexamples (`stdGaussian3D` Maxwellian, entropy RHS sign, block inverse) -/

section ErrataCounterexamples

private lemma stdGaussian_eq_withDensity_stdGaussian3D :
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)) =
      volume.withDensity fun v ↦ ((stdGaussian3D v).toNNReal : ENNReal) := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin 3)]
  refine withDensity_congr_ae (ae_of_all _ fun v ↦ ?_); dsimp only
  conv_lhs =>
    rw [show (2 * Real.pi) ^ (-(Fintype.card (Fin 3) : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2) =
        stdGaussian3D v by simp [stdGaussian3D_def, neg_div],
      ← Real.coe_toNNReal _ (isVelocityProbDensity_stdGaussian3D.nonneg v)]
  exact ENNReal.ofReal_coe_nnreal

private lemma integrable_eval_mul_stdGaussian3D (P : MvPolynomial (Fin 3) ℝ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      MvPolynomial.eval (v : Fin 3 → ℝ) P * stdGaussian3D v) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, add_mul] using hp.fun_add hq
  | monomial s a =>
    have hprod : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ∏ i : Fin 3, v i ^ s i)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3))) :=
      (ProbabilityTheory.IsGaussian.integrable_prod_clm
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)))
        (Finset.univ : Finset (Σ i : Fin 3, Fin (s i)))
        (fun p ↦ EuclideanSpace.proj p.1) (fun _ ↦ 0)).congr
        (ae_of_all _ fun v ↦ by simp [Fintype.prod_sigma])
    have hmon : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval (v : Fin 3 → ℝ) (MvPolynomial.monomial s a))
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3))) :=
      (hprod.const_mul a).congr (ae_of_all _ fun v ↦ by
        simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)])
    rw [stdGaussian_eq_withDensity_stdGaussian3D, integrable_withDensity_iff_integrable_coe_smul
      isVelocityProbDensity_stdGaussian3D.measurable.real_toNNReal] at hmon
    refine hmon.congr (ae_of_all _ fun v ↦ ?_); dsimp only
    rw [Real.coe_toNNReal _ (isVelocityProbDensity_stdGaussian3D.nonneg v), smul_eq_mul, mul_comm]

private lemma integral_mul_mul_mul_stdGaussian3D (i j k l : Fin 3) :
    ∫ v : EuclideanSpace ℝ (Fin 3), v i * v j * v k * v l * stdGaussian3D v =
      (if i = j then 1 else 0) * (if k = l then 1 else 0) +
      (if i = k then 1 else 0) * (if j = l then 1 else 0) +
      (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
  have hint_eq : ∫ v : EuclideanSpace ℝ (Fin 3), v i * v j * v k * v l * stdGaussian3D v =
      ∫ v : EuclideanSpace ℝ (Fin 3), v i * v j * v k * v l
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)) := by
    rw [stdGaussian_eq_withDensity_stdGaussian3D,
      integral_withDensity_eq_integral_smul
        isVelocityProbDensity_stdGaussian3D.measurable.real_toNNReal]
    congr 1; funext v; rw [NNReal.smul_def,
      Real.coe_toNNReal _ (isVelocityProbDensity_stdGaussian3D.nonneg v), smul_eq_mul, mul_comm]
  have hmean : ∫ x : EuclideanSpace ℝ (Fin 3),
      x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext m
    change (EuclideanSpace.proj (𝕜 := ℝ) m) (∫ x : EuclideanSpace ℝ (Fin 3),
      id x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3))) = 0
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) m).integral_comp_comm
      ProbabilityTheory.IsGaussian.integrable_id]
    exact ProbabilityTheory.integral_strongDual_stdGaussian (EuclideanSpace.proj m)
  have hcov : ∀ a b : Fin 3, ProbabilityTheory.covarianceBilinDual
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace.proj a) (EuclideanSpace.proj b) = if a = b then 1 else 0 := fun a b ↦ by
    have hproj : ∀ k : Fin 3, (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) =
        fun v ↦ ⟪EuclideanSpace.single k (1 : ℝ), v⟫ := fun k ↦
      funext fun v ↦ by rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [ProbabilityTheory.covarianceBilinDual_eq_covariance
      ProbabilityTheory.IsGaussian.memLp_two_id, EuclideanSpace.coe_proj, EuclideanSpace.coe_proj,
      hproj a, hproj b, ← ProbabilityTheory.covarianceBilin_apply_eq_cov
        ProbabilityTheory.IsGaussian.memLp_two_id, ProbabilityTheory.covarianceBilin_stdGaussian,
      innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply,
      eq_comm]
  have h4 := ProbabilityTheory.IsGaussian.integral_mul_mul_mul_sub_dual
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)))
    (EuclideanSpace.proj i) (EuclideanSpace.proj j)
    (EuclideanSpace.proj k) (EuclideanSpace.proj l)
  simp only [id_eq, hmean, sub_zero, EuclideanSpace.coe_proj, hcov] at h4
  rw [hint_eq, h4]

private lemma maxwellianBasis_linearIndependent :
    let H : Fin 4 → MvPolynomial (Fin 3) ℝ :=
      ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2, MvPolynomial.X 2 ^ 2, radialEvenPoly 2]
    LinearIndependent ℝ
      (fun x : Option (Fin 4) ↦ Option.elim x (1 : MvPolynomial (Fin 3) ℝ) H) := by
  intro H; rw [Fintype.linearIndependent_iff]; intro w hw
  rw [Fintype.sum_option, Fin.sum_univ_four] at hw
  simp only [Option.elim_none, Option.elim_some, H, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, radialEvenPoly_def,
    Fin.sum_univ_three, Fin.isValue] at hw
  have hev : ∀ x : Fin 3 → ℝ, w none + w (some 0) * x 0 ^ 2 + w (some 1) * x 1 ^ 2 +
      w (some 2) * x 2 ^ 2 + w (some 3) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 = 0 := fun x ↦ by
    simpa [MvPolynomial.smul_eq_C_mul, add_assoc] using congrArg (MvPolynomial.eval x) hw
  have h000 := hev (fun _ ↦ 0); have h100 := hev (Pi.single 0 1)
  have h010 := hev (Pi.single 1 1); have h001 := hev (Pi.single 2 1)
  have h110 := hev (fun i : Fin 3 ↦ if i = 2 then 0 else 1)
  simp only [Pi.single_apply] at h000 h100 h010 h001 h110
  norm_num at h000 h100 h010 h001 h110
  have : w none = 0 := by linarith
  have : w (some 3) = 0 := by linarith
  have : w (some 0) = 0 := by linarith
  have : w (some 1) = 0 := by linarith
  have : w (some 2) = 0 := by linarith
  rintro (_ | i); exacts [‹w none = 0›, by fin_cases i <;> assumption]

private lemma polyGrad_X_sq (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    polyGrad (MvPolynomial.X i ^ 2) v = (2 * v i) • EuclideanSpace.single i 1 := by
  ext j; rw [polyGrad_apply, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
  by_cases hj : j = i <;> [ (subst hj; simp); simp [hj] ]

private lemma polyGrad_radialEvenPoly_two (v : EuclideanSpace ℝ (Fin 3)) :
    polyGrad (radialEvenPoly 2) v = (4 * ‖v‖ ^ 2) • v := by
  ext j; rw [radialEvenPoly_def, polyGrad_apply, MvPolynomial.pderiv_pow, map_sum]
  simp_rw [show ∀ k : Fin 3, MvPolynomial.pderiv j (MvPolynomial.X k ^ 2) =
      if k = j then (2 : MvPolynomial (Fin 3) ℝ) * MvPolynomial.X j else 0 from fun k ↦ by
      rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
      by_cases hk : k = j <;> [ (subst hk; simp); simp [hk] ]]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_mul, map_natCast, map_ofNat,
    map_sum, map_pow, MvPolynomial.eval_X, PiLp.smul_apply, smul_eq_mul]
  rw [← EuclideanSpace.real_norm_sq_eq]; ring

private lemma maxwellianBasis_gram_data :
    let H : Fin 4 → MvPolynomial (Fin 3) ℝ :=
      ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2, MvPolynomial.X 2 ^ 2, radialEvenPoly 2]
    let R := gramMatrix H 0 stdGaussian3D
    let Q := laplacianVec H 0 stdGaussian3D
    (R.submatrix (Subtype.val : {α : Fin 4 // α ≠ 3} → Fin 4) Subtype.val =
        (4 : ℝ) • (1 : Matrix {α : Fin 4 // α ≠ 3} {α : Fin 4 // α ≠ 3} ℝ)) ∧
      (∀ α : {α : Fin 4 // α ≠ 3}, Q α.1 = 2) ∧ Q 3 = 60 ∧
      (∀ α : {α : Fin 4 // α ≠ 3}, R α.1 3 = 40) := by
  intro H R Q
  have hH_coord : ∀ α : {α : Fin 4 // α ≠ 3},
      ∃ i : Fin 3, (i : ℕ) = α.1.1 ∧ H α.1 = MvPolynomial.X i ^ 2 := by
    rintro ⟨α, hα⟩; fin_cases α
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
    · exact absurd rfl hα
  have hsq_int : ∀ i j : Fin 3,
      ∫ v : EuclideanSpace ℝ (Fin 3), v i * v j * stdGaussian3D v = if i = j then 1 else 0 :=
    fun i j ↦ by
      simpa [pressureTensor_def, meanVel_stdGaussian3D] using pressureTensor_stdGaussian3D i j
  have hRbar_eq : (R.submatrix Subtype.val Subtype.val :
        Matrix {α : Fin 4 // α ≠ 3} {α : Fin 4 // α ≠ 3} ℝ) = (4 : ℝ) • 1 := by
    ext α β; obtain ⟨i, _, hi⟩ := hH_coord α; obtain ⟨j, _, hj⟩ := hH_coord β
    have hij : α = β ↔ i = j :=
      ⟨fun h ↦ Fin.ext (by subst h; omega), fun h ↦ Subtype.ext (Fin.ext (by subst h; omega))⟩
    simp only [R, Matrix.submatrix_apply, gramMatrix_apply, sub_zero, hi, hj, polyGrad_X_sq,
      inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left, PiLp.single_apply,
      map_one, conj_trivial]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, hij.mpr rfl, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul]
      rw [show (fun v : EuclideanSpace ℝ (Fin 3) ↦
            2 * v i * (2 * v i * (1 * 1)) * stdGaussian3D v) =
          fun v ↦ 4 * (v i * v i * stdGaussian3D v) from funext fun v ↦ by ring,
        integral_const_mul, hsq_int i i]; simp
    · have hαβ : α ≠ β := fun heq ↦ h (hij.mp heq)
      simp [h, hαβ]
  have hQ_bar : ∀ α : {α : Fin 4 // α ≠ 3}, Q α.1 = 2 := fun α ↦ by
    obtain ⟨i, _, hi⟩ := hH_coord α
    have hlap2 : polyLap (MvPolynomial.X i ^ 2) = 2 := by
      rw [polyLap_def]
      simp_rw [show ∀ j : Fin 3, MvPolynomial.pderiv j (MvPolynomial.pderiv j
          (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 3) ℝ)) = if j = i then 2 else 0 from fun j ↦ by
        rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
        by_cases hj : j = i
        · subst hj; have h2C : (2 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C 2 := rfl; simp [h2C]
        · simp [hj]]
      simp
    simp only [Q, laplacianVec_apply, hi, hlap2, sub_zero, map_ofNat, integral_const_mul,
      isVelocityProbDensity_stdGaussian3D.integral_eq_one, mul_one]
  have hQ_3 : Q 3 = 60 := by
    have hlap : polyLap (H 3) = (20 : ℝ) • radialEvenPoly 1 := by
      rw [show H 3 = radialEvenPoly 2 from rfl, polyLap_radialEvenPoly_succ 1]; norm_num
    have hnorm2 : ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 * stdGaussian3D v = 3 := by
      have hsp := scalarPressure_stdGaussian3D
      rw [scalarPressure_def, meanVel_stdGaussian3D] at hsp; simp only [sub_zero] at hsp; linarith
    simp only [Q, laplacianVec_apply, hlap, sub_zero, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      map_mul, MvPolynomial.eval_C, eval_radialEvenPoly, mul_one, mul_assoc, integral_const_mul,
      hnorm2]; norm_num
  have hr_eq : ∀ α : {α : Fin 4 // α ≠ 3}, R α.1 3 = 40 := fun α ↦ by
    obtain ⟨i, _, hi⟩ := hH_coord α
    have h4i : ∫ v : EuclideanSpace ℝ (Fin 3), v i ^ 2 * ‖v‖ ^ 2 * stdGaussian3D v = 5 := by
      have hexp : (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i ^ 2 * ‖v‖ ^ 2 * stdGaussian3D v) =
          fun v ↦ ∑ j : Fin 3, v i * v i * v j * v j * stdGaussian3D v := by
        funext v; rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp, integral_finsetSum _ (fun j _ ↦
        (integrable_eval_mul_stdGaussian3D (MvPolynomial.X i ^ 2 * MvPolynomial.X j ^ 2)).congr
          (ae_of_all _ fun v ↦ by simp only [map_mul, map_pow, MvPolynomial.eval_X]; ring))]
      simp_rw [integral_mul_mul_mul_stdGaussian3D]
      fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num
    simp only [R, gramMatrix_apply, sub_zero, hi, show H 3 = radialEvenPoly 2 from rfl,
      polyGrad_X_sq, polyGrad_radialEvenPoly_two, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left, map_one, one_mul, conj_trivial]
    rw [show (fun v : EuclideanSpace ℝ (Fin 3) ↦
          (4 * ‖v‖ ^ 2) * (2 * v i * v i) * stdGaussian3D v) =
        fun v ↦ 8 * (v i ^ 2 * ‖v‖ ^ 2 * stdGaussian3D v) from funext fun v ↦ by ring,
      integral_const_mul, h4i]; norm_num
  exact ⟨hRbar_eq, hQ_bar, hQ_3, hr_eq⟩

/-- **Erratum 2a counterexample (equilibrium Maxwellian singularity)**: on `stdGaussian3D`
(`ρ = 1`, `T = 1 > 0`, `U = 0`) with linearly independent non-constant polynomials
`{v₀², v₁², v₂², ‖v‖⁴}`, `R[stdGaussian3D]` is positive definite, yet `coupledMatrix` is singular
(`det = 0`, `¬ IsUnit`, explicit nonzero null vector). -/
theorem coupledMatrix_singular_at_maxwellian :
    let H : Fin 4 → MvPolynomial (Fin 3) ℝ :=
      ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2, MvPolynomial.X 2 ^ 2, radialEvenPoly 2]
    let R := gramMatrix H 0 stdGaussian3D
    let Q := laplacianVec H 0 stdGaussian3D
    let L := coupledMatrix R Q 3
    gasDensity stdGaussian3D = 1 ∧ 0 < thetaParam stdGaussian3D ∧
      R.PosDef ∧ L.det = 0 ∧ ¬ IsUnit L ∧
      ∃ w : {α : Fin 4 // α ≠ 3} ⊕ Unit → ℝ, w ≠ 0 ∧ L *ᵥ w = 0 := by
  let H : Fin 4 → MvPolynomial (Fin 3) ℝ :=
    ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2, MvPolynomial.X 2 ^ 2, radialEvenPoly 2]
  let R := gramMatrix H 0 stdGaussian3D
  let Q := laplacianVec H 0 stdGaussian3D
  let L := coupledMatrix R Q 3
  have hR_int : ∀ α β : Fin 4, Integrable
      (fun v ↦ ⟪polyGrad (H α) (v - 0), polyGrad (H β) (v - 0)⟫ * stdGaussian3D v) := by
    intro α β
    refine (integrable_eval_mul_stdGaussian3D
      (∑ i : Fin 3, MvPolynomial.pderiv i (H α) * MvPolynomial.pderiv i (H β))).congr
      (ae_of_all _ fun v ↦ ?_)
    simp only [sub_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, polyGrad_apply,
      map_sum, map_mul, mul_comm]
  have hR_pos : R.PosDef := gramMatrix_posDef maxwellianBasis_linearIndependent
    isVelocityProbDensity_stdGaussian3D.nonneg
    (by rw [isVelocityProbDensity_stdGaussian3D.integral_eq_one]; norm_num) hR_int
  obtain ⟨hRbar_eq, hQ_bar, hQ_3, hr_eq⟩ := maxwellianBasis_gram_data
  have hRbar_inv : (R.submatrix Subtype.val Subtype.val :
        Matrix {α : Fin 4 // α ≠ 3} {α : Fin 4 // α ≠ 3} ℝ)⁻¹ = (1 / 4 : ℝ) • 1 := by
    rw [hRbar_eq]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hprod_eq : |(fun α : {α : Fin 4 // α ≠ 3} ↦ R α.1 3) ⬝ᵥ
      ((R.submatrix (Subtype.val : {α : Fin 4 // α ≠ 3} → Fin 4) Subtype.val)⁻¹ *ᵥ
        fun α : {α : Fin 4 // α ≠ 3} ↦ Q α.1)| = |Q 3| := by
    have hdot : (fun α : {α : Fin 4 // α ≠ 3} ↦ R α.1 3) ⬝ᵥ
        ((R.submatrix (Subtype.val : {α : Fin 4 // α ≠ 3} → Fin 4) Subtype.val)⁻¹ *ᵥ
          fun α : {α : Fin 4 // α ≠ 3} ↦ Q α.1) = 60 := by
      rw [hRbar_inv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      simp_rw [dotProduct, show ∀ α : {α : Fin 4 // α ≠ 3}, R α.1 3 = 40 from hr_eq,
        show ∀ α : {α : Fin 4 // α ≠ 3}, Q α.1 = 2 from hQ_bar]
      have hcard : Fintype.card {α : Fin 4 // α ≠ 3} = 3 := by decide
      simp [Finset.sum_const, Finset.card_univ, hcard]; norm_num
    rw [hdot, show Q 3 = 60 from hQ_3]
  have hnotUnit : ¬ IsUnit L := by
    rw [show L = coupledMatrix R Q 3 from rfl, isUnit_coupledMatrix_iff hR_pos Q 3]
    exact not_not.mpr hprod_eq
  have hdet0 : L.det = 0 := by
    by_contra hd; exact hnotUnit ((Matrix.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr hd))
  let R_bar : Matrix {α : Fin 4 // α ≠ 3} {α : Fin 4 // α ≠ 3} ℝ :=
    R.submatrix Subtype.val Subtype.val
  let Q_bar : {α : Fin 4 // α ≠ 3} → ℝ := fun α ↦ Q α.1
  let w : {α : Fin 4 // α ≠ 3} ⊕ Unit → ℝ := Sum.elim (-(R_bar⁻¹ *ᵥ Q_bar)) (fun _ ↦ 1)
  have hschur0 : Matrix.schurComplementScalar R_bar Q_bar (coupledScalar R Q 3) = 0 := by
    rw [show R_bar = R.submatrix Subtype.val Subtype.val from rfl,
      show Q_bar = fun α : {α : Fin 4 // α ≠ 3} ↦ Q α.1 from rfl,
      schurComplementScalar_coupledMatrix_of_posDef hR_pos Q 3,
      show ((fun α : {α : Fin 4 // α ≠ 3} ↦ R α.1 3) ⬝ᵥ (R_bar⁻¹ *ᵥ Q_bar)) ^ 2 - Q 3 ^ 2 = 0
        from by rw [sub_eq_zero, sq_eq_sq_iff_abs_eq_abs]; exact hprod_eq, mul_zero]
  have hLw : L *ᵥ w = 0 := by
    rw [show L = coupledMatrix R Q 3 from rfl, coupledMatrix_def]
    change Matrix.blockBorder R_bar Q_bar (coupledScalar R Q 3) *ᵥ
      Sum.elim (-(R_bar⁻¹ *ᵥ Q_bar)) (fun _ ↦ 1) = 0
    have hdetBar : IsUnit R_bar.det :=
      (Matrix.isUnit_iff_isUnit_det R_bar).mp (hR_pos.submatrix Subtype.val_injective).isUnit
    rw [Matrix.blockBorder_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv R_bar hdetBar, Matrix.one_mulVec, one_smul, neg_add_cancel, one_mul,
      dotProduct_neg, add_comm, ← sub_eq_add_neg, ← Matrix.schurComplementScalar_def, hschur0]
    ext (α | _) <;> rfl
  exact ⟨gasDensity_stdGaussian3D, by rw [thetaParam_stdGaussian3D]; norm_num, hR_pos, hdet0,
    hnotUnit, ⟨w, fun h0 ↦ by simpa [w] using congrFun h0 (Sum.inr ()), hLw⟩⟩

/-- **Erratum 2b counterexample (entropy RHS sign & scaling discrepancy)**: for any `k : ℕ`,
`cd > 0`, and `m > 0`, the literal source expression `-cd * m` has the opposite sign from and
lacks the factor `(2k + 2)(2k + 3)` of `entropyRhs k cd m`. -/
theorem source_entropyRhs_sign_counterexample (k : ℕ) {cd m : ℝ} (hcd : 0 < cd) (hm : 0 < m) :
    -cd * m < 0 ∧ 0 < entropyRhs k cd m ∧ -cd * m ≠ entropyRhs k cd m := by
  have hneg : -cd * m < 0 := by nlinarith
  have hpos : 0 < entropyRhs k cd m := by rw [entropyRhs_def]; positivity
  exact ⟨hneg, hpos, ne_of_lt (hneg.trans hpos)⟩

/-- **Erratum 2c counterexample (block inverse signs)**: on the `2 × 2` SPD matrix
`coupledMatrix R Q 1` arising from `R = !![1, 2; 2, 5]` and `Q = ![1, 0]`, both `R` and `L` are
positive definite, yet the literal signs in the `(1,1)` and `(2,1)` blocks of the source's
block-inverse formula fail to invert `L`. -/
theorem source_coupledMatrix_inv_sign_counterexample :
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 5]]
    let Q : Fin 2 → ℝ := ![1, 0]
    let φ : Fin 2 := 1
    let R_bar : Matrix {α : Fin 2 // α ≠ φ} {α : Fin 2 // α ≠ φ} ℝ :=
      R.submatrix Subtype.val Subtype.val
    let Q_bar : {α : Fin 2 // α ≠ φ} → ℝ := fun α ↦ Q α.1
    let L := coupledMatrix R Q φ
    let v := Matrix.schurComplementScalar R_bar Q_bar (coupledScalar R Q φ)
    let L_lit := Matrix.fromBlocks
      (R_bar⁻¹ - v⁻¹ • Matrix.vecMulVec (R_bar⁻¹ *ᵥ Q_bar) (R_bar⁻¹ *ᵥ Q_bar))
      (Matrix.replicateCol Unit (-(v⁻¹ • (R_bar⁻¹ *ᵥ Q_bar))))
      (Matrix.replicateRow Unit (v⁻¹ • (R_bar⁻¹ *ᵥ Q_bar))) (Matrix.of fun _ _ ↦ v⁻¹)
    R.PosDef ∧ L.PosDef ∧ L⁻¹ ≠ L_lit ∧ L * L_lit ≠ 1 := by
  intro R Q φ R_bar Q_bar L v L_lit
  have hR_symm : R.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [R]
  have hR_pos : R.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hR_symm)
      fun z hz ↦ ?_
    rw [star_trivial, show z ⬝ᵥ (R *ᵥ z) = (z 0 + 2 * z 1) ^ 2 + z 1 ^ 2 from by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, R]; ring]
    by_cases h1 : z 1 = 0
    · simpa [h1] using sq_pos_of_ne_zero (fun h0 ↦ hz <| by ext i; fin_cases i <;> assumption)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  have hR_inv : R⁻¹ = Matrix.of ![![5, -2], ![-2, 1]] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hS : coupledScalar R Q φ = 5 := by
    rw [coupledScalar_def, hatCoeffs_def, hR_inv]
    simp [Q, φ, entropyShift_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have huniq : ∀ α : {α : Fin 2 // α ≠ φ}, α = ⟨0, by decide⟩ := fun ⟨α, hα⟩ ↦ by
    fin_cases α <;> [rfl; exact absurd rfl hα]
  have hRbar : R_bar = 1 := by ext α β; rw [huniq α, huniq β]; simp [R_bar, R]
  have hQbar : Q_bar = fun _ ↦ 1 := funext fun α ↦ by rw [huniq α]; simp [Q_bar, Q]
  have hv : v = 4 := by
    simp only [v, Matrix.schurComplementScalar_def, hS, hRbar, hQbar, inv_one, Matrix.one_mulVec,
      dotProduct, mul_one, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card {α : Fin 2 // α ≠ φ} = 1 := by decide
    simp [hcard]; norm_num
  have hv_eq : Matrix.schurComplementScalar R_bar Q_bar (coupledScalar R Q φ) = v := rfl
  have hRbar_pos : R_bar.PosDef := by rw [hRbar]; exact Matrix.PosDef.one
  have hdetBar : IsUnit R_bar.det := by rw [hRbar]; simp
  have hL_pos : L.PosDef := by
    rw [show L = coupledMatrix R Q φ from rfl, coupledMatrix_def, Matrix.posDef_blockBorder_iff]
    exact ⟨hRbar_pos, by rw [hv_eq, hv]; norm_num⟩
  have hLinv_eq : L⁻¹ =
      Matrix.blockBorder (R_bar⁻¹ + v⁻¹ • Matrix.vecMulVec (R_bar⁻¹ *ᵥ Q_bar) (R_bar⁻¹ *ᵥ Q_bar))
        (-(v⁻¹ • (R_bar⁻¹ *ᵥ Q_bar))) v⁻¹ :=
    inv_coupledMatrix_repaired hR_symm Q φ hdetBar (by rw [hv_eq, hv]; norm_num)
  have hne_inv : L⁻¹ ≠ L_lit := fun heq ↦ by
    have h11 := congrFun₂ heq (Sum.inl ⟨0, by decide⟩) (Sum.inl ⟨0, by decide⟩)
    rw [hLinv_eq] at h11
    simp only [L_lit, Matrix.blockBorder_apply_inl_inl, Matrix.fromBlocks_apply₁₁,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      hRbar, hQbar, inv_one, Matrix.one_mulVec, smul_eq_mul, hv] at h11
    norm_num at h11
  have hne_mul : L * L_lit ≠ 1 := fun heq ↦ by
    have h21 := congrFun₂ heq (Sum.inr ()) (Sum.inl ⟨0, by decide⟩)
    have hL_eq : L = Matrix.blockBorder R_bar Q_bar 5 := by
      rw [show L = coupledMatrix R Q φ from rfl, coupledMatrix_def, hS]
    rw [Matrix.mul_apply, Fintype.sum_sum_type, hL_eq] at h21
    rw [Finset.sum_eq_single ⟨0, by decide⟩ (fun b _ hb ↦ absurd (huniq b) hb)
        (fun hm ↦ absurd (Finset.mem_univ _) hm), Fintype.sum_unique] at h21
    simp only [L_lit, Matrix.blockBorder_apply_inr_inl, Matrix.blockBorder_apply_inr_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.replicateRow_apply, Matrix.one_apply_ne Sum.inr_ne_inl,
      hRbar, hQbar, inv_one, Matrix.one_mulVec, smul_eq_mul, hv] at h21
    norm_num at h21
  exact ⟨hR_pos, hL_pos, hne_inv, hne_mul⟩

end ErrataCounterexamples

end Papers.arxiv_2509_06610
