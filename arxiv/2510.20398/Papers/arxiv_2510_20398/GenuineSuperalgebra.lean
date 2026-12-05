module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.LinearAlgebra.ExteriorAlgebra.EulerDerivation
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Genuine Superalgebra, `GL(1, ℂ)^2` Rescaling, and Odd Supersymmetry

This module formalizes the genuine bosonic and 4-fermionic superalgebra, the regularized
field-theory action `S_{BF}`, its non-compact `GL(1, ℂ)^2` rescaling invariance, and the two
nilpotent odd supersymmetry derivations `δ^κ` (`κ ∈ Fin 2`) from Section 8.1 of Delporte, La
Scala, Sasakura, and Toriumi (`arXiv:2510.20398v1`) under the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_20398.GenuineBosRing`, `Papers.arxiv_2510_20398.GenuineSuperAlg`:
  bosonic polynomial ring `ℂ[φ, σ]` and Grassmann superalgebra with `4 m` fermionic generators.
* `Papers.arxiv_2510_20398.bosPhi`, `Papers.arxiv_2510_20398.bosSigma`,
  `Papers.arxiv_2510_20398.fermiBar1`, `Papers.arxiv_2510_20398.fermi1`,
  `Papers.arxiv_2510_20398.fermiBar2`, `Papers.arxiv_2510_20398.fermi2`:
  bosonic and fermionic field generators.
* `Papers.arxiv_2510_20398.actionBF`: regularized action `S_{BF}(J, ε, ε̃)`.
* `Papers.arxiv_2510_20398.gl1Rescale`, `Papers.arxiv_2510_20398.gl1_rescaling_actionBF`:
  `GL(1, ℂ)^2` rescaling automorphism and invariance of `actionBF`.
* `Papers.arxiv_2510_20398.evenOdd_one_mul_eq_involute_mul`: odd-element graded commutation law.
* `Papers.arxiv_2510_20398.susyDeriv`, `Papers.arxiv_2510_20398.susyDeriv_leibniz`,
  `Papers.arxiv_2510_20398.susyDeriv_anticomm`,
  `Papers.arxiv_2510_20398.susyDeriv_sq_eq_zero`,
  `Papers.arxiv_2510_20398.susyDeriv_actionBF_zero`: odd supersymmetry derivations `δ^κ`,
  graded Leibniz rule, anticommutativity, nilpotency, and invariance at `ε = ε̃ = 0`.

## Source correspondence

* `arXiv:2510.20398v1`, Section 8.1 (`eq:ns`, `eq:noncomp`, `eq:susy`, `main.tex:1375–1398`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20398

/-- Bosonic coordinate polynomial ring `R_m = ℂ[φ_0,...,φ_{m-1}, σ_0,...,σ_{m-1}]`. -/
abbrev GenuineBosRing (m : ℕ) : Type := MvPolynomial (Fin 2 × Fin m) ℂ

/-- Superalgebra `GenuineSuperAlg m` over `R_m` with `4 m` fermionic Grassmann generators
`(ψ̄¹, ψ¹, ψ̄², ψ²)` indexed by `Fin 4 × Fin m`. -/
abbrev GenuineSuperAlg (m : ℕ) : Type :=
  ExteriorAlgebra (GenuineBosRing m) ((Fin 4 × Fin m) →₀ GenuineBosRing m)

/-- Bosonic field `φ_a` in `GenuineSuperAlg m`. -/
def bosPhi {m : ℕ} (a : Fin m) : GenuineSuperAlg m :=
  algebraMap (GenuineBosRing m) (GenuineSuperAlg m) (MvPolynomial.X (0, a))

theorem bosPhi_def {m : ℕ} (a : Fin m) :
    bosPhi a = algebraMap (GenuineBosRing m) (GenuineSuperAlg m) (MvPolynomial.X (0, a)) := by
  rfl

/-- Bosonic field `σ_a` in `GenuineSuperAlg m`. -/
def bosSigma {m : ℕ} (a : Fin m) : GenuineSuperAlg m :=
  algebraMap (GenuineBosRing m) (GenuineSuperAlg m) (MvPolynomial.X (1, a))

theorem bosSigma_def {m : ℕ} (a : Fin m) :
    bosSigma a = algebraMap (GenuineBosRing m) (GenuineSuperAlg m) (MvPolynomial.X (1, a)) := by
  rfl

private def grassGen {m : ℕ} (tag : Fin 4) (a : Fin m) : GenuineSuperAlg m :=
  ExteriorAlgebra.ι (GenuineBosRing m) (Finsupp.single (tag, a) (1 : GenuineBosRing m))

/-- Fermionic field `ψ̄^1_a` in `GenuineSuperAlg m`. -/
def fermiBar1 {m : ℕ} (a : Fin m) : GenuineSuperAlg m := grassGen 0 a

theorem fermiBar1_def {m : ℕ} (a : Fin m) :
    fermiBar1 a = ExteriorAlgebra.ι (GenuineBosRing m) (Finsupp.single (0, a) 1) := by rfl

/-- Fermionic field `ψ^1_a` in `GenuineSuperAlg m`. -/
def fermi1 {m : ℕ} (a : Fin m) : GenuineSuperAlg m := grassGen 1 a

theorem fermi1_def {m : ℕ} (a : Fin m) :
    fermi1 a = ExteriorAlgebra.ι (GenuineBosRing m) (Finsupp.single (1, a) 1) := by rfl

/-- Fermionic field `ψ̄^2_a` in `GenuineSuperAlg m`. -/
def fermiBar2 {m : ℕ} (a : Fin m) : GenuineSuperAlg m := grassGen 2 a

theorem fermiBar2_def {m : ℕ} (a : Fin m) :
    fermiBar2 a = ExteriorAlgebra.ι (GenuineBosRing m) (Finsupp.single (2, a) 1) := by rfl

/-- Fermionic field `ψ^2_a` in `GenuineSuperAlg m`. -/
def fermi2 {m : ℕ} (a : Fin m) : GenuineSuperAlg m := grassGen 3 a

theorem fermi2_def {m : ℕ} (a : Fin m) :
    fermi2 a = ExteriorAlgebra.ι (GenuineBosRing m) (Finsupp.single (3, a) 1) := by rfl

/-- Regularized genuine field-theory action `S_{BF}` (`eq:ns`, `main.tex:1375`). -/
def actionBF {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ) (eps epsTilde : ℝ) :
    GenuineSuperAlg m :=
  -(∑ a : Fin m, bosPhi a * bosPhi a) +
    ((2 : ℂ) * Complex.I) •
      (∑ a : Fin m, ∑ b : Fin m, (J a b : ℂ) • (bosPhi a * bosSigma b)) -
    (eps : ℂ) • (∑ a : Fin m, bosSigma a * bosSigma a) +
    (∑ a : Fin m, ∑ b : Fin m, (J a b : ℂ) • (fermiBar1 a * fermi1 b)) +
    (∑ a : Fin m, ∑ b : Fin m, (J a b : ℂ) • (fermiBar2 a * fermi2 b)) +
    (Complex.I * (Real.sqrt epsTilde : ℂ)) • (∑ a : Fin m, fermiBar1 a * fermi1 a) -
    (Complex.I * (Real.sqrt epsTilde : ℂ)) • (∑ a : Fin m, fermiBar2 a * fermi2 a)

theorem actionBF_def {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ) (eps epsTilde : ℝ) :
    actionBF J eps epsTilde =
      -(∑ a : Fin m, bosPhi a * bosPhi a) +
        ((2 : ℂ) * Complex.I) •
          (∑ a : Fin m, ∑ b : Fin m, (J a b : ℂ) • (bosPhi a * bosSigma b)) -
        (eps : ℂ) • (∑ a : Fin m, bosSigma a * bosSigma a) +
        (∑ a : Fin m, ∑ b : Fin m, (J a b : ℂ) • (fermiBar1 a * fermi1 b)) +
        (∑ a : Fin m, ∑ b : Fin m, (J a b : ℂ) • (fermiBar2 a * fermi2 b)) +
        (Complex.I * (Real.sqrt epsTilde : ℂ)) • (∑ a : Fin m, fermiBar1 a * fermi1 a) -
        (Complex.I * (Real.sqrt epsTilde : ℂ)) • (∑ a : Fin m, fermiBar2 a * fermi2 a) := by
  rfl

private def gl1Scalar (s₁ s₂ : ℂˣ) : Fin 4 → ℂ
  | 0 => (s₁ : ℂ)
  | 1 => (s₁⁻¹ : ℂ)
  | 2 => (s₂ : ℂ)
  | 3 => (s₂⁻¹ : ℂ)

private def gl1FinsuppLin {m : ℕ} (s₁ s₂ : ℂˣ) :
    ((Fin 4 × Fin m) →₀ GenuineBosRing m) →ₗ[GenuineBosRing m]
      ((Fin 4 × Fin m) →₀ GenuineBosRing m) :=
  Finsupp.lsum (GenuineBosRing m) fun p ↦
    LinearMap.smulRight
      (LinearMap.id : GenuineBosRing m →ₗ[GenuineBosRing m] GenuineBosRing m)
      (Finsupp.single p (MvPolynomial.C (gl1Scalar s₁ s₂ p.1)))

private lemma gl1FinsuppLin_single {m : ℕ} (s₁ s₂ : ℂˣ) (p : Fin 4 × Fin m) :
    gl1FinsuppLin (m := m) s₁ s₂ (Finsupp.single p 1) =
      Finsupp.single p (MvPolynomial.C (gl1Scalar s₁ s₂ p.1)) := by
  simp [gl1FinsuppLin]

/-- Non-compact `GL(1, ℂ)^2` rescaling automorphism (`eq:noncomp`, `main.tex:1388`), mapping
`ψ̄^κ ↦ s_κ ψ̄^κ`, `ψ^κ ↦ s_κ⁻¹ ψ^κ` and fixing all bosonic fields. -/
def gl1Rescale {m : ℕ} (s₁ s₂ : ℂˣ) :
    GenuineSuperAlg m →ₐ[GenuineBosRing m] GenuineSuperAlg m :=
  ExteriorAlgebra.map (gl1FinsuppLin s₁ s₂)

private lemma gl1Rescale_apply {m : ℕ} (s₁ s₂ : ℂˣ) (x : GenuineSuperAlg m) :
    gl1Rescale s₁ s₂ x = ExteriorAlgebra.map (gl1FinsuppLin s₁ s₂) x := by rfl

private lemma exterior_ι_single_C {m : ℕ} (c : ℂ) (p : Fin 4 × Fin m) :
    ExteriorAlgebra.ι (GenuineBosRing m) (Finsupp.single p (MvPolynomial.C c)) =
      c • ExteriorAlgebra.ι (GenuineBosRing m) (Finsupp.single p (1 : GenuineBosRing m)) := by
  have h1 : Finsupp.single p (MvPolynomial.C c) =
      (MvPolynomial.C c : GenuineBosRing m) • Finsupp.single p (1 : GenuineBosRing m) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1, LinearMap.map_smul, ← MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_smul]

@[simp]
theorem gl1Rescale_bosPhi {m : ℕ} (s₁ s₂ : ℂˣ) (a : Fin m) :
    gl1Rescale s₁ s₂ (bosPhi a) = bosPhi a :=
  (gl1Rescale s₁ s₂).commutes _

@[simp]
theorem gl1Rescale_bosSigma {m : ℕ} (s₁ s₂ : ℂˣ) (a : Fin m) :
    gl1Rescale s₁ s₂ (bosSigma a) = bosSigma a :=
  (gl1Rescale s₁ s₂).commutes _

@[simp]
theorem gl1Rescale_fermiBar1 {m : ℕ} (s₁ s₂ : ℂˣ) (a : Fin m) :
    gl1Rescale s₁ s₂ (fermiBar1 a) = (s₁ : ℂ) • fermiBar1 a := by
  rw [gl1Rescale_apply, fermiBar1_def, ExteriorAlgebra.map_apply_ι, gl1FinsuppLin_single,
    exterior_ι_single_C]
  rfl

@[simp]
theorem gl1Rescale_fermi1 {m : ℕ} (s₁ s₂ : ℂˣ) (a : Fin m) :
    gl1Rescale s₁ s₂ (fermi1 a) = ((s₁⁻¹ : ℂˣ) : ℂ) • fermi1 a := by
  rw [gl1Rescale_apply, fermi1_def, ExteriorAlgebra.map_apply_ι, gl1FinsuppLin_single,
    exterior_ι_single_C]
  simp [gl1Scalar]

@[simp]
theorem gl1Rescale_fermiBar2 {m : ℕ} (s₁ s₂ : ℂˣ) (a : Fin m) :
    gl1Rescale s₁ s₂ (fermiBar2 a) = (s₂ : ℂ) • fermiBar2 a := by
  rw [gl1Rescale_apply, fermiBar2_def, ExteriorAlgebra.map_apply_ι, gl1FinsuppLin_single,
    exterior_ι_single_C]
  rfl

@[simp]
theorem gl1Rescale_fermi2 {m : ℕ} (s₁ s₂ : ℂˣ) (a : Fin m) :
    gl1Rescale s₁ s₂ (fermi2 a) = ((s₂⁻¹ : ℂˣ) : ℂ) • fermi2 a := by
  rw [gl1Rescale_apply, fermi2_def, ExteriorAlgebra.map_apply_ι, gl1FinsuppLin_single,
    exterior_ι_single_C]
  simp [gl1Scalar]

private lemma gl1Rescale_map_complex_smul {m : ℕ} (s₁ s₂ : ℂˣ) (c : ℂ)
    (x : GenuineSuperAlg m) :
    gl1Rescale s₁ s₂ (c • x) = c • gl1Rescale s₁ s₂ x := by
  rw [← IsScalarTower.algebraMap_smul (GenuineBosRing m) c x,
    ← IsScalarTower.algebraMap_smul (GenuineBosRing m) c (gl1Rescale s₁ s₂ x),
    map_smul]

/-- Invariance of `actionBF J eps epsTilde` under the `GL(1, ℂ)^2` rescaling `gl1Rescale s₁ s₂`
for all `J, eps, epsTilde` and all `s₁, s₂ : ℂˣ` (`eq:noncomp`). -/
theorem gl1_rescaling_actionBF {m : ℕ} (s₁ s₂ : ℂˣ) (J : Matrix (Fin m) (Fin m) ℝ)
    (eps epsTilde : ℝ) :
    gl1Rescale s₁ s₂ (actionBF J eps epsTilde) = actionBF J eps epsTilde := by
  have h1 : ∀ a b : Fin m,
      gl1Rescale s₁ s₂ (fermiBar1 a * fermi1 b) = fermiBar1 a * fermi1 b := by
    intro a b
    rw [map_mul, gl1Rescale_fermiBar1, gl1Rescale_fermi1, smul_mul_smul_comm]
    have hs : (s₁ : ℂ) * ((s₁⁻¹ : ℂˣ) : ℂ) = 1 := by simp
    rw [hs, one_smul]
  have h2 : ∀ a b : Fin m,
      gl1Rescale s₁ s₂ (fermiBar2 a * fermi2 b) = fermiBar2 a * fermi2 b := by
    intro a b
    rw [map_mul, gl1Rescale_fermiBar2, gl1Rescale_fermi2, smul_mul_smul_comm]
    have hs : (s₂ : ℂ) * ((s₂⁻¹ : ℂˣ) : ℂ) = 1 := by simp
    rw [hs, one_smul]
  rw [actionBF_def]
  simp only [map_add, map_sub, map_neg, map_sum, map_mul, gl1Rescale_bosPhi,
    gl1Rescale_bosSigma, gl1Rescale_map_complex_smul]
  simp_rw [← map_mul, h1, h2]

/-! #### Supersymmetry Derivations (`eq:susy`) -/

@[ext]
private structure LeftSuperDual (m : ℕ) (κ : Fin 2) : Type where
  fst : GenuineSuperAlg m
  snd : GenuineSuperAlg m

namespace LeftSuperDual

private instance instZero {m : ℕ} {κ : Fin 2} : Zero (LeftSuperDual m κ) := ⟨⟨0, 0⟩⟩
private instance instOne {m : ℕ} {κ : Fin 2} : One (LeftSuperDual m κ) := ⟨⟨1, 0⟩⟩
private instance instAdd {m : ℕ} {κ : Fin 2} : Add (LeftSuperDual m κ) :=
  ⟨fun x y ↦ ⟨x.1 + y.1, x.2 + y.2⟩⟩
private instance instNeg {m : ℕ} {κ : Fin 2} : Neg (LeftSuperDual m κ) :=
  ⟨fun x ↦ ⟨-x.1, -x.2⟩⟩
private instance instSub {m : ℕ} {κ : Fin 2} : Sub (LeftSuperDual m κ) :=
  ⟨fun x y ↦ ⟨x.1 - y.1, x.2 - y.2⟩⟩
private instance instSMulNat {m : ℕ} {κ : Fin 2} : SMul ℕ (LeftSuperDual m κ) :=
  ⟨fun n x ↦ ⟨n • x.1, n • x.2⟩⟩
private instance instSMulInt {m : ℕ} {κ : Fin 2} : SMul ℤ (LeftSuperDual m κ) :=
  ⟨fun n x ↦ ⟨n • x.1, n • x.2⟩⟩
private instance instMul {m : ℕ} {κ : Fin 2} : Mul (LeftSuperDual m κ) :=
  ⟨fun x y ↦ ⟨x.1 * y.1, CliffordAlgebra.involute x.1 * y.2 + x.2 * y.1⟩⟩

private lemma add_fst {m : ℕ} {κ : Fin 2} (x y : LeftSuperDual m κ) :
    (x + y).fst = x.fst + y.fst := rfl
private lemma add_snd {m : ℕ} {κ : Fin 2} (x y : LeftSuperDual m κ) :
    (x + y).snd = x.snd + y.snd := rfl

private instance instAddCommGroup {m : ℕ} {κ : Fin 2} :
    AddCommGroup (LeftSuperDual m κ) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _

private instance instRing {m : ℕ} {κ : Fin 2} : Ring (LeftSuperDual m κ) where
  mul_assoc a b c := by
    ext
    · exact mul_assoc _ _ _
    · change CliffordAlgebra.involute (a.1 * b.1) * c.2 +
          (CliffordAlgebra.involute a.1 * b.2 + a.2 * b.1) * c.1 =
        CliffordAlgebra.involute a.1 * (CliffordAlgebra.involute b.1 * c.2 + b.2 * c.1) +
          a.2 * (b.1 * c.1)
      simp only [map_mul, mul_add, add_mul, mul_assoc]
      abel
  one_mul a := by
    ext
    · exact one_mul _
    · change CliffordAlgebra.involute (1 : GenuineSuperAlg m) * a.2 + 0 * a.1 = a.2
      simp
  mul_one a := by
    ext
    · exact mul_one _
    · change CliffordAlgebra.involute a.1 * 0 + a.2 * 1 = a.2
      simp
  left_distrib a b c := by
    ext
    · exact mul_add _ _ _
    · change CliffordAlgebra.involute a.1 * (b.2 + c.2) + a.2 * (b.1 + c.1) =
        (CliffordAlgebra.involute a.1 * b.2 + a.2 * b.1) +
          (CliffordAlgebra.involute a.1 * c.2 + a.2 * c.1)
      simp only [mul_add]
      abel
  right_distrib a b c := by
    ext
    · exact add_mul _ _ _
    · change CliffordAlgebra.involute (a.1 + b.1) * c.2 + (a.2 + b.2) * c.1 =
        (CliffordAlgebra.involute a.1 * c.2 + a.2 * c.1) +
          (CliffordAlgebra.involute b.1 * c.2 + b.2 * c.1)
      simp only [map_add, add_mul]
      abel
  zero_mul a := by
    ext
    · exact zero_mul _
    · change CliffordAlgebra.involute (0 : GenuineSuperAlg m) * a.2 + 0 * a.1 = 0
      simp
  mul_zero a := by
    ext
    · exact mul_zero _
    · change CliffordAlgebra.involute a.1 * 0 + a.2 * 0 = 0
      simp

end LeftSuperDual

private def bosSusyDeriv {m : ℕ} (κ : Fin 2) :
    Derivation ℂ (GenuineBosRing m) (GenuineSuperAlg m) :=
  MvPolynomial.mkDerivation ℂ fun p ↦
    match p.1 with
    | 0 => 0
    | 1 => (Complex.I / 2) • ExteriorAlgebra.ι (GenuineBosRing m)
        (Finsupp.single ((if κ = 0 then (1 : Fin 4) else (3 : Fin 4)), p.2) 1)

private lemma bosSusyDeriv_X {m : ℕ} (κ : Fin 2) (i : Fin 2) (a : Fin m) :
    bosSusyDeriv κ (MvPolynomial.X (i, a)) =
      if i = 0 then 0 else
        (Complex.I / 2) • ExteriorAlgebra.ι (GenuineBosRing m)
          (Finsupp.single ((if κ = 0 then (1 : Fin 4) else (3 : Fin 4)), a) 1) := by
  fin_cases i <;> simp [bosSusyDeriv, MvPolynomial.mkDerivation_X]

private lemma algebraMap_mem_evenOdd_zero {m : ℕ} (r : GenuineBosRing m) :
    algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm _ _) 0 :=
  SetLike.algebraMap_mem_graded _ r

private lemma bosSusyDeriv_mem_evenOdd_one {m : ℕ} (κ : Fin 2) (r : GenuineBosRing m) :
    bosSusyDeriv κ r ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm _ _) 1 := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
    exact Submodule.zero_mem _
  | add p q hp hq =>
    rw [map_add]
    exact Submodule.add_mem _ hp hq
  | mul_X p j hp =>
    rw [Derivation.leibniz]
    have hp_even := algebraMap_mem_evenOdd_zero (m := m) p
    have hj_even := algebraMap_mem_evenOdd_zero (m := m) (MvPolynomial.X j)
    have hX_odd : bosSusyDeriv κ (MvPolynomial.X j) ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm _ _) 1 := by
      rw [bosSusyDeriv_X]
      by_cases hj : j.1 = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
        exact Submodule.zero_mem _
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj,
          ← IsScalarTower.algebraMap_smul (GenuineBosRing m) (Complex.I / 2),
          MvPolynomial.algebraMap_eq]
        exact Submodule.smul_mem _ _ (CliffordAlgebra.ι_mem_evenOdd_one _ _)
    have h1 : p • bosSusyDeriv κ (MvPolynomial.X j) =
        algebraMap (GenuineBosRing m) (GenuineSuperAlg m) p *
          bosSusyDeriv κ (MvPolynomial.X j) :=
      Algebra.smul_def _ _
    have h2 : MvPolynomial.X j • bosSusyDeriv κ p =
        algebraMap (GenuineBosRing m) (GenuineSuperAlg m) (MvPolynomial.X j) *
          bosSusyDeriv κ p :=
      Algebra.smul_def _ _
    rw [h1, h2]
    exact Submodule.add_mem _
      (Submodule.mul_le.mp (CliffordAlgebra.evenOdd_mul_le _ 0 1) _ hp_even _ hX_odd)
      (Submodule.mul_le.mp (CliffordAlgebra.evenOdd_mul_le _ 0 1) _ hj_even _ hp)

/-- Odd-parity elements `y` commute past arbitrary `a : GenuineSuperAlg m` up to `involute a`:
`y * a = involute a * y`. -/
theorem evenOdd_one_mul_eq_involute_mul {m : ℕ} {y : GenuineSuperAlg m}
    (hy : y ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm _ _) 1) (a : GenuineSuperAlg m) :
    y * a = CliffordAlgebra.involute a * y := by
  have h_ι : ∀ v : (Fin 4 × Fin m) →₀ GenuineBosRing m,
      y * ExteriorAlgebra.ι (GenuineBosRing m) v =
        -(ExteriorAlgebra.ι (GenuineBosRing m) v * y) := by
    intro v
    induction y, hy using CliffordAlgebra.odd_induction with
    | ι w =>
      exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap w v)
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rw [add_mul, mul_add, neg_add, ih₁, ih₂]
    | ι_mul_ι_mul m₁ m₂ x hx ih =>
      have hm12 : ExteriorAlgebra.ι (GenuineBosRing m) m₁ *
          ExteriorAlgebra.ι (GenuineBosRing m) m₂ ∈
          CliffordAlgebra.evenOdd (0 : QuadraticForm _ _) 0 :=
        CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ m₁ m₂
      have hc := ExteriorAlgebra.commute_of_mem_evenOdd_zero hm12 (ExteriorAlgebra.ι _ v)
      calc (ExteriorAlgebra.ι (GenuineBosRing m) m₁ *
              ExteriorAlgebra.ι (GenuineBosRing m) m₂ * x) * ExteriorAlgebra.ι _ v
          = ExteriorAlgebra.ι (GenuineBosRing m) m₁ *
              ExteriorAlgebra.ι (GenuineBosRing m) m₂ * (x * ExteriorAlgebra.ι _ v) := by
            simp only [mul_assoc]
        _ = (ExteriorAlgebra.ι (GenuineBosRing m) m₁ *
              ExteriorAlgebra.ι (GenuineBosRing m) m₂) *
              (-(ExteriorAlgebra.ι _ v * x)) := by
            rw [ih]
        _ = -(ExteriorAlgebra.ι _ v * (ExteriorAlgebra.ι (GenuineBosRing m) m₁ *
              ExteriorAlgebra.ι (GenuineBosRing m) m₂ * x)) := by
            rw [mul_neg, ← mul_assoc, hc.eq, mul_assoc, mul_assoc]
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [CliffordAlgebra.involute.commutes, Algebra.commutes]
  | ι v =>
    rw [CliffordAlgebra.involute_ι, neg_mul, h_ι v]
  | mul x₁ x₂ ih₁ ih₂ =>
    rw [map_mul, ← mul_assoc, ih₁, mul_assoc, ih₂, mul_assoc]
  | add x₁ x₂ ih₁ ih₂ =>
    rw [mul_add, map_add, add_mul, ih₁, ih₂]

private def bosToDualHom {m : ℕ} (κ : Fin 2) : GenuineBosRing m →+* LeftSuperDual m κ where
  toFun r := ⟨algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r, bosSusyDeriv κ r⟩
  map_one' := by
    apply LeftSuperDual.ext
    · exact map_one _
    · exact Derivation.map_one_eq_zero _
  map_mul' r s := by
    have hinv : CliffordAlgebra.involute
        (algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r) =
        algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r :=
      CliffordAlgebra.involute.commutes r
    have hcomm : bosSusyDeriv κ r *
        algebraMap (GenuineBosRing m) (GenuineSuperAlg m) s = s • bosSusyDeriv κ r := by
      rw [Algebra.smul_def, Algebra.commutes]
    have hsm : algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r * bosSusyDeriv κ s =
        r • bosSusyDeriv κ s := Algebra.smul_def r _
    apply LeftSuperDual.ext
    · exact map_mul _ r s
    · change bosSusyDeriv κ (r * s) =
        CliffordAlgebra.involute (algebraMap _ _ r) * bosSusyDeriv κ s +
          bosSusyDeriv κ r * algebraMap _ _ s
      rw [Derivation.leibniz, hinv, hcomm, hsm]
  map_zero' := by
    apply LeftSuperDual.ext
    · exact map_zero _
    · exact map_zero _
  map_add' r s := by
    apply LeftSuperDual.ext
    · exact map_add _ r s
    · exact map_add _ r s

private instance instAlgBosLeftSuperDual {m : ℕ} (κ : Fin 2) :
    Algebra (GenuineBosRing m) (LeftSuperDual m κ) where
  smul r x := bosToDualHom κ r * x
  algebraMap := bosToDualHom κ
  commutes' r x := by
    have hinv : CliffordAlgebra.involute
        (algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r) =
        algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r :=
      CliffordAlgebra.involute.commutes r
    have h1 : algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r * x.1 =
        x.1 * algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r :=
      Algebra.commutes r x.1
    have h2 : algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r * x.2 =
        x.2 * algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r :=
      Algebra.commutes r x.2
    have h3 : bosSusyDeriv κ r * x.1 = CliffordAlgebra.involute x.1 * bosSusyDeriv κ r :=
      evenOdd_one_mul_eq_involute_mul (bosSusyDeriv_mem_evenOdd_one κ r) x.1
    apply LeftSuperDual.ext
    · exact h1
    · change CliffordAlgebra.involute
          (algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r) * x.2 +
          bosSusyDeriv κ r * x.1 =
        CliffordAlgebra.involute x.1 * bosSusyDeriv κ r +
          x.2 * algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r
      rw [hinv, h2, h3, add_comm]
  smul_def' _ _ := rfl

private def dGrass0 {m : ℕ} (κ : Fin 2) (p : Fin 4 × Fin m) : GenuineSuperAlg m :=
  if (κ = 0 ∧ p.1 = 0) ∨ (κ = 1 ∧ p.1 = 2) then bosPhi p.2 else 0

private def grassDualLin {m : ℕ} (κ : Fin 2) :
    ((Fin 4 × Fin m) →₀ GenuineBosRing m) →ₗ[GenuineBosRing m] LeftSuperDual m κ :=
  Finsupp.lsum (GenuineBosRing m) fun p ↦
    LinearMap.smulRight
      (LinearMap.id : GenuineBosRing m →ₗ[GenuineBosRing m] GenuineBosRing m)
      (⟨ExteriorAlgebra.ι (GenuineBosRing m) (Finsupp.single p 1),
        dGrass0 κ p⟩ : LeftSuperDual m κ)

private lemma grassDualLin_fst {m : ℕ} (κ : Fin 2)
    (v : (Fin 4 × Fin m) →₀ GenuineBosRing m) :
    (grassDualLin κ v).1 = ExteriorAlgebra.ι (GenuineBosRing m) v := by
  induction v using Finsupp.induction with
  | zero =>
    rw [map_zero, map_zero]
    rfl
  | single_add p r v _ _ ih =>
    rw [map_add, LeftSuperDual.add_fst, map_add, ih]
    congr 1
    rw [grassDualLin, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
      Algebra.smul_def]
    change algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r *
        ExteriorAlgebra.ι (GenuineBosRing m) (Finsupp.single p 1) =
      ExteriorAlgebra.ι (GenuineBosRing m) (Finsupp.single p r)
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← LinearMap.map_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma grassDualLin_snd_mem_evenOdd_zero {m : ℕ} (κ : Fin 2)
    (v : (Fin 4 × Fin m) →₀ GenuineBosRing m) :
    (grassDualLin κ v).2 ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm _ _) 0 := by
  induction v using Finsupp.induction with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | single_add p r v _ _ ih =>
    rw [map_add, LeftSuperDual.add_snd]
    refine Submodule.add_mem _ ?_ ih
    rw [grassDualLin, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
      Algebra.smul_def]
    change CliffordAlgebra.involute (algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r) *
        dGrass0 κ p +
        bosSusyDeriv κ r * ExteriorAlgebra.ι (GenuineBosRing m) (Finsupp.single p 1) ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm _ _) 0
    have hr_even : CliffordAlgebra.involute
        (algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r) ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm _ _) 0 := by
      rw [CliffordAlgebra.involute.commutes]
      exact algebraMap_mem_evenOdd_zero (m := m) r
    have hd_even : dGrass0 κ p ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm _ _) 0 := by
      rw [dGrass0]
      split_ifs
      · exact algebraMap_mem_evenOdd_zero (m := m) (MvPolynomial.X (0, p.2))
      · exact Submodule.zero_mem _
    have h1 := Submodule.mul_le.mp (CliffordAlgebra.evenOdd_mul_le _ 0 0) _ hr_even _ hd_even
    have h2 : bosSusyDeriv κ r *
          ExteriorAlgebra.ι (GenuineBosRing m) (Finsupp.single p 1) ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm (GenuineBosRing m)
          ((Fin 4 × Fin m) →₀ GenuineBosRing m)) (1 + 1) :=
      Submodule.mul_le.mp (CliffordAlgebra.evenOdd_mul_le _ 1 1) _
        (bosSusyDeriv_mem_evenOdd_one κ r) _ (CliffordAlgebra.ι_mem_evenOdd_one _ _)
    rw [show (1 : ZMod 2) + 1 = 0 by decide] at h2
    exact Submodule.add_mem _ h1 h2

private lemma grassDualLin_sq_zero {m : ℕ} (κ : Fin 2)
    (v : (Fin 4 × Fin m) →₀ GenuineBosRing m) :
    grassDualLin κ v * grassDualLin κ v = 0 := by
  ext
  · change (grassDualLin κ v).1 * (grassDualLin κ v).1 = 0
    rw [grassDualLin_fst, ExteriorAlgebra.ι_sq_zero]
  · change CliffordAlgebra.involute (grassDualLin κ v).1 * (grassDualLin κ v).2 +
        (grassDualLin κ v).2 * (grassDualLin κ v).1 = 0
    rw [grassDualLin_fst, CliffordAlgebra.involute_ι, neg_mul]
    have hcomm := ExteriorAlgebra.commute_of_mem_evenOdd_zero
      (grassDualLin_snd_mem_evenOdd_zero κ v) (ExteriorAlgebra.ι (GenuineBosRing m) v)
    rw [hcomm.eq]
    exact neg_add_cancel _

private def susyAlgHom {m : ℕ} (κ : Fin 2) :
    GenuineSuperAlg m →ₐ[GenuineBosRing m] LeftSuperDual m κ :=
  ExteriorAlgebra.lift (GenuineBosRing m) ⟨grassDualLin κ, grassDualLin_sq_zero κ⟩

private lemma susyAlgHom_fst {m : ℕ} (κ : Fin 2) (a : GenuineSuperAlg m) :
    (susyAlgHom κ a).1 = a := by
  let fstHom : LeftSuperDual m κ →ₐ[GenuineBosRing m] GenuineSuperAlg m :=
    { toFun := fun x ↦ x.1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hcomp : fstHom.comp (susyAlgHom κ) =
      AlgHom.id (GenuineBosRing m) (GenuineSuperAlg m) := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.comp_apply, susyAlgHom, ExteriorAlgebra.lift_ι_apply, AlgHom.id_apply]
    exact grassDualLin_fst κ v
  exact AlgHom.congr_fun hcomp a

/-- Odd supersymmetry derivation `δ^κ` (`eq:susy`, `main.tex:1395`) on `GenuineSuperAlg m`. -/
def susyDeriv {m : ℕ} (κ : Fin 2) : GenuineSuperAlg m →ₗ[ℂ] GenuineSuperAlg m where
  toFun a := (susyAlgHom κ a).2
  map_add' a b := by rw [map_add, LeftSuperDual.add_snd]
  map_smul' c a := by
    have hsm : c • a = (MvPolynomial.C c : GenuineBosRing m) • a :=
      (IsScalarTower.algebraMap_smul (GenuineBosRing m) c a).symm
    rw [hsm, map_smul, RingHom.id_apply]
    change (bosToDualHom κ (MvPolynomial.C c) * susyAlgHom κ a).2 =
      c • (susyAlgHom κ a).2
    have hC0 : bosSusyDeriv κ (MvPolynomial.C c : GenuineBosRing m) = 0 := by
      rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
    change CliffordAlgebra.involute (algebraMap (GenuineBosRing m) (GenuineSuperAlg m)
        (MvPolynomial.C c)) * (susyAlgHom κ a).2 +
        bosSusyDeriv κ (MvPolynomial.C c : GenuineBosRing m) * (susyAlgHom κ a).1 =
      c • (susyAlgHom κ a).2
    rw [hC0, zero_mul, add_zero, CliffordAlgebra.involute.commutes,
      ← Algebra.smul_def, ← MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_smul]

private lemma susyDeriv_apply {m : ℕ} (κ : Fin 2) (a : GenuineSuperAlg m) :
    susyDeriv κ a = (susyAlgHom κ a).2 := by rfl

/-- Graded Leibniz rule `δ^κ(a b) = involute(a) * δ^κ(b) + δ^κ(a) * b`. -/
theorem susyDeriv_leibniz {m : ℕ} (κ : Fin 2) (a b : GenuineSuperAlg m) :
    susyDeriv κ (a * b) =
      CliffordAlgebra.involute a * susyDeriv κ b + susyDeriv κ a * b := by
  rw [susyDeriv_apply, map_mul]
  change CliffordAlgebra.involute (susyAlgHom κ a).1 * (susyAlgHom κ b).2 +
      (susyAlgHom κ a).2 * (susyAlgHom κ b).1 = _
  rw [susyAlgHom_fst, susyAlgHom_fst]
  rfl

private lemma susyDeriv_algebraMap {m : ℕ} (κ : Fin 2) (r : GenuineBosRing m) :
    susyDeriv κ (algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r) = bosSusyDeriv κ r := by
  rw [susyDeriv_apply, AlgHom.commutes]
  rfl

private lemma susyDeriv_iota_single {m : ℕ} (κ : Fin 2) (tag : Fin 4) (a : Fin m) :
    susyDeriv κ (ExteriorAlgebra.ι (GenuineBosRing m) (Finsupp.single (tag, a) 1)) =
      dGrass0 κ (tag, a) := by
  rw [susyDeriv_apply, susyAlgHom, ExteriorAlgebra.lift_ι_apply,
    grassDualLin, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]

@[simp]
theorem susyDeriv_bosPhi {m : ℕ} (κ : Fin 2) (a : Fin m) :
    susyDeriv κ (bosPhi a) = 0 := by
  rw [bosPhi_def, susyDeriv_algebraMap, bosSusyDeriv_X,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

@[simp]
theorem susyDeriv_bosSigma {m : ℕ} (κ : Fin 2) (a : Fin m) :
    susyDeriv κ (bosSigma a) = (Complex.I / 2) • if κ = 0 then fermi1 a else fermi2 a := by
  rw [bosSigma_def, susyDeriv_algebraMap, bosSusyDeriv_X,
    ite_eq_right_iff.mpr fun h ↦ by cases h]
  split_ifs with hκ
  · simp [fermi1_def]
  · simp [fermi2_def]

@[simp]
theorem susyDeriv_fermiBar1 {m : ℕ} (κ : Fin 2) (a : Fin m) :
    susyDeriv κ (fermiBar1 a) = if κ = 0 then bosPhi a else 0 := by
  rw [fermiBar1_def, susyDeriv_iota_single, dGrass0]
  fin_cases κ <;> simp

@[simp]
theorem susyDeriv_fermi1 {m : ℕ} (κ : Fin 2) (a : Fin m) :
    susyDeriv κ (fermi1 a) = 0 := by
  rw [fermi1_def, susyDeriv_iota_single, dGrass0]
  fin_cases κ <;> simp

@[simp]
theorem susyDeriv_fermiBar2 {m : ℕ} (κ : Fin 2) (a : Fin m) :
    susyDeriv κ (fermiBar2 a) = if κ = 1 then bosPhi a else 0 := by
  rw [fermiBar2_def, susyDeriv_iota_single, dGrass0]
  fin_cases κ <;> simp

@[simp]
theorem susyDeriv_fermi2 {m : ℕ} (κ : Fin 2) (a : Fin m) :
    susyDeriv κ (fermi2 a) = 0 := by
  rw [fermi2_def, susyDeriv_iota_single, dGrass0]
  fin_cases κ <;> simp

private lemma involute_bosPhi {m : ℕ} (a : Fin m) :
    CliffordAlgebra.involute (bosPhi a) = bosPhi a :=
  CliffordAlgebra.involute.commutes _

private lemma involute_bosSigma {m : ℕ} (a : Fin m) :
    CliffordAlgebra.involute (bosSigma a) = bosSigma a :=
  CliffordAlgebra.involute.commutes _

private lemma involute_fermiBar1 {m : ℕ} (a : Fin m) :
    CliffordAlgebra.involute (fermiBar1 a) = -fermiBar1 a :=
  CliffordAlgebra.involute_ι _

private lemma involute_fermi1 {m : ℕ} (a : Fin m) :
    CliffordAlgebra.involute (fermi1 a) = -fermi1 a :=
  CliffordAlgebra.involute_ι _

private lemma involute_fermiBar2 {m : ℕ} (a : Fin m) :
    CliffordAlgebra.involute (fermiBar2 a) = -fermiBar2 a :=
  CliffordAlgebra.involute_ι _

private lemma involute_fermi2 {m : ℕ} (a : Fin m) :
    CliffordAlgebra.involute (fermi2 a) = -fermi2 a :=
  CliffordAlgebra.involute_ι _

/-- Odd anticommutativity of `susyDeriv`, yielding nilpotency
`δ^κ ∘ δ^{κ'} + δ^{κ'} ∘ δ^κ = 0` (in particular `(δ^κ)^2 = 0`) for all `κ, κ' : Fin 2`. -/
theorem susyDeriv_anticomm {m : ℕ} (κ κ' : Fin 2) (x : GenuineSuperAlg m) :
    susyDeriv κ (susyDeriv κ' x) + susyDeriv κ' (susyDeriv κ x) = 0 := by
  have hodd : ∀ η : Fin 2, ∀ z : GenuineSuperAlg m,
      CliffordAlgebra.involute (susyDeriv η z) =
        -(susyDeriv η (CliffordAlgebra.involute z)) := by
    intro η z
    induction z using ExteriorAlgebra.induction with
    | algebraMap r =>
      rw [CliffordAlgebra.involute.commutes, susyDeriv_algebraMap,
        CliffordAlgebra.involute_eq_of_mem_odd (Q := (0 : QuadraticForm (GenuineBosRing m) _))
          (bosSusyDeriv_mem_evenOdd_one η r)]
    | ι v =>
      have hv_even : susyDeriv η (ExteriorAlgebra.ι (GenuineBosRing m) v) ∈
          CliffordAlgebra.evenOdd (0 : QuadraticForm (GenuineBosRing m) _) 0 := by
        rw [susyDeriv_apply, susyAlgHom, ExteriorAlgebra.lift_ι_apply]
        exact grassDualLin_snd_mem_evenOdd_zero η v
      rw [CliffordAlgebra.involute_ι, map_neg, neg_neg,
        CliffordAlgebra.involute_eq_of_mem_even (Q := (0 : QuadraticForm (GenuineBosRing m) _))
          hv_even]
    | mul a b ha hb =>
      rw [susyDeriv_leibniz, map_add, map_mul, map_mul, map_mul, susyDeriv_leibniz, ha, hb,
        CliffordAlgebra.involute_involute]
      simp only [mul_neg, neg_mul]
      abel
    | add a b ha hb =>
      rw [map_add, map_add, map_add, map_add, ha, hb, neg_add]
  have hmul : ∀ a b : GenuineSuperAlg m,
      susyDeriv κ (susyDeriv κ' a) + susyDeriv κ' (susyDeriv κ a) = 0 →
      susyDeriv κ (susyDeriv κ' b) + susyDeriv κ' (susyDeriv κ b) = 0 →
      susyDeriv κ (susyDeriv κ' (a * b)) + susyDeriv κ' (susyDeriv κ (a * b)) = 0 := by
    intro a b ha hb
    rw [susyDeriv_leibniz, susyDeriv_leibniz, map_add, map_add, susyDeriv_leibniz,
      susyDeriv_leibniz, susyDeriv_leibniz, susyDeriv_leibniz, hodd κ' a, hodd κ a]
    have ha' : susyDeriv κ (susyDeriv κ' a) = -susyDeriv κ' (susyDeriv κ a) :=
      eq_neg_of_add_eq_zero_left ha
    have hb' : susyDeriv κ (susyDeriv κ' b) = -susyDeriv κ' (susyDeriv κ b) :=
      eq_neg_of_add_eq_zero_left hb
    rw [CliffordAlgebra.involute_involute, ha', hb']
    simp only [mul_neg, neg_mul]
    abel
  have hbos : ∀ r : GenuineBosRing m,
      susyDeriv κ (susyDeriv κ' (algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r)) +
        susyDeriv κ' (susyDeriv κ (algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r)) =
          0 := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq]
      have h0 : ∀ η : Fin 2, susyDeriv η (algebraMap ℂ (GenuineSuperAlg m) c) = 0 :=
        fun η ↦ by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, susyDeriv_apply, map_one]
          change c • (0 : GenuineSuperAlg m) = 0
          exact smul_zero c
      have hC : algebraMap (GenuineBosRing m) (GenuineSuperAlg m)
          (algebraMap ℂ (GenuineBosRing m) c) = algebraMap ℂ (GenuineSuperAlg m) c := rfl
      rw [hC, h0 κ', h0 κ, map_zero, map_zero, add_zero]
    | add p q hp hq =>
      simp only [map_add]
      calc (susyDeriv κ (susyDeriv κ'
                (algebraMap (GenuineBosRing m) (GenuineSuperAlg m) p)) +
              susyDeriv κ (susyDeriv κ'
                (algebraMap (GenuineBosRing m) (GenuineSuperAlg m) q))) +
            (susyDeriv κ' (susyDeriv κ
                (algebraMap (GenuineBosRing m) (GenuineSuperAlg m) p)) +
              susyDeriv κ' (susyDeriv κ
                (algebraMap (GenuineBosRing m) (GenuineSuperAlg m) q)))
          = (susyDeriv κ (susyDeriv κ'
                (algebraMap (GenuineBosRing m) (GenuineSuperAlg m) p)) +
              susyDeriv κ' (susyDeriv κ
                (algebraMap (GenuineBosRing m) (GenuineSuperAlg m) p))) +
            (susyDeriv κ (susyDeriv κ'
                (algebraMap (GenuineBosRing m) (GenuineSuperAlg m) q)) +
              susyDeriv κ' (susyDeriv κ
                (algebraMap (GenuineBosRing m) (GenuineSuperAlg m) q))) := by abel
        _ = 0 := by rw [hp, hq, add_zero]
    | mul_X p j hp =>
      rw [map_mul]
      refine hmul _ _ hp ?_
      rcases j with ⟨i, a⟩
      fin_cases i
      · change susyDeriv κ (susyDeriv κ' (bosPhi a)) +
            susyDeriv κ' (susyDeriv κ (bosPhi a)) = 0
        simp
      · change susyDeriv κ (susyDeriv κ' (bosSigma a)) +
            susyDeriv κ' (susyDeriv κ (bosSigma a)) = 0
        simp only [susyDeriv_bosSigma, map_smul]
        split_ifs <;> simp
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => exact hbos r
  | ι v =>
    induction v using Finsupp.induction with
    | zero => simp
    | single_add p r v _ _ ih =>
      simp only [map_add]
      have hsingle : ExteriorAlgebra.ι (GenuineBosRing m) (Finsupp.single p r) =
          algebraMap (GenuineBosRing m) (GenuineSuperAlg m) r *
            ExteriorAlgebra.ι (GenuineBosRing m) (Finsupp.single p 1) := by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← LinearMap.map_smul,
          Finsupp.smul_single, smul_eq_mul, mul_one]
      have hp_zero :
          susyDeriv κ (susyDeriv κ' (ExteriorAlgebra.ι _ (Finsupp.single p r))) +
            susyDeriv κ' (susyDeriv κ (ExteriorAlgebra.ι _ (Finsupp.single p r))) = 0 := by
        rw [hsingle]
        refine hmul _ _ (hbos r) ?_
        rcases p with ⟨tag, a⟩
        fin_cases tag
        · change susyDeriv κ (susyDeriv κ' (fermiBar1 a)) +
              susyDeriv κ' (susyDeriv κ (fermiBar1 a)) = 0
          simp only [susyDeriv_fermiBar1]
          split_ifs <;> simp
        · change susyDeriv κ (susyDeriv κ' (fermi1 a)) +
              susyDeriv κ' (susyDeriv κ (fermi1 a)) = 0
          simp
        · change susyDeriv κ (susyDeriv κ' (fermiBar2 a)) +
              susyDeriv κ' (susyDeriv κ (fermiBar2 a)) = 0
          simp only [susyDeriv_fermiBar2]
          split_ifs <;> simp
        · change susyDeriv κ (susyDeriv κ' (fermi2 a)) +
              susyDeriv κ' (susyDeriv κ (fermi2 a)) = 0
          simp
      calc (susyDeriv κ (susyDeriv κ' (ExteriorAlgebra.ι _ (Finsupp.single p r))) +
              susyDeriv κ (susyDeriv κ' (ExteriorAlgebra.ι _ v))) +
            (susyDeriv κ' (susyDeriv κ (ExteriorAlgebra.ι _ (Finsupp.single p r))) +
              susyDeriv κ' (susyDeriv κ (ExteriorAlgebra.ι _ v)))
          = (susyDeriv κ (susyDeriv κ' (ExteriorAlgebra.ι _ (Finsupp.single p r))) +
              susyDeriv κ' (susyDeriv κ (ExteriorAlgebra.ι _ (Finsupp.single p r)))) +
            (susyDeriv κ (susyDeriv κ' (ExteriorAlgebra.ι _ v)) +
              susyDeriv κ' (susyDeriv κ (ExteriorAlgebra.ι _ v))) := by abel
        _ = 0 := by rw [hp_zero, ih, add_zero]
  | mul a b ha hb => exact hmul a b ha hb
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add]
    calc (susyDeriv κ (susyDeriv κ' a) + susyDeriv κ (susyDeriv κ' b)) +
          (susyDeriv κ' (susyDeriv κ a) + susyDeriv κ' (susyDeriv κ b))
        = (susyDeriv κ (susyDeriv κ' a) + susyDeriv κ' (susyDeriv κ a)) +
            (susyDeriv κ (susyDeriv κ' b) + susyDeriv κ' (susyDeriv κ b)) := by abel
      _ = 0 := by rw [ha, hb, add_zero]

/-- Nilpotency `(δ^κ)^2 = 0` of both supersymmetry derivations (`eq:susy`). -/
theorem susyDeriv_sq_eq_zero {m : ℕ} (κ : Fin 2) (x : GenuineSuperAlg m) :
    susyDeriv κ (susyDeriv κ x) = 0 := by
  have h := susyDeriv_anticomm κ κ x
  rw [← two_smul ℂ (susyDeriv κ (susyDeriv κ x))] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- Exact supersymmetry invariance `δ^κ S_{BF}|_{ε=ε̃=0} = 0` (`main.tex:1393–1398`). -/
theorem susyDeriv_actionBF_zero {m : ℕ} (κ : Fin 2) (J : Matrix (Fin m) (Fin m) ℝ) :
    susyDeriv κ (actionBF J 0 0) = 0 := by
  have h01 : ((2 : ℂ) * Complex.I) * (Complex.I / 2) = -1 := by
    calc ((2 : ℂ) * Complex.I) * (Complex.I / 2) = Complex.I ^ 2 := by ring
      _ = -1 := Complex.I_sq
  have hterm : ∀ f : Fin m → GenuineSuperAlg m,
      ((2 : ℂ) * Complex.I) •
          (∑ a : Fin m, ∑ b : Fin m, (J a b : ℂ) • (bosPhi a * ((Complex.I / 2) • f b))) +
        (∑ a : Fin m, ∑ b : Fin m, (J a b : ℂ) • (bosPhi a * f b)) = 0 := by
    intro f
    have h1 : ∀ a b : Fin m,
        ((2 : ℂ) * Complex.I) • ((J a b : ℂ) • (bosPhi a * ((Complex.I / 2) • f b))) =
          -((J a b : ℂ) • (bosPhi a * f b)) := fun a b ↦ by
      rw [Algebra.mul_smul_comm, smul_comm (J a b : ℂ), smul_smul, h01, neg_one_smul]
    simp only [Finset.smul_sum, h1, Finset.sum_neg_distrib, neg_add_cancel]
  rw [actionBF_def]
  simp only [Complex.ofReal_zero, Real.sqrt_zero, mul_zero, zero_smul, sub_zero, add_zero]
  simp only [map_add, map_neg, map_sum, map_smul, susyDeriv_leibniz,
    involute_bosPhi, involute_fermiBar1, involute_fermiBar2,
    susyDeriv_bosPhi, susyDeriv_bosSigma,
    susyDeriv_fermiBar1, susyDeriv_fermi1, susyDeriv_fermiBar2, susyDeriv_fermi2,
    mul_zero, zero_mul, add_zero, zero_add]
  by_cases hκ : κ = 0
  · subst hκ
    have h01' : (0 : Fin 2) ≠ 1 := by decide
    simp only [↓reduceIte, h01', zero_mul, smul_zero, Finset.sum_const_zero, neg_zero, zero_add,
      add_zero]
    exact hterm fermi1
  · have hκ1 : κ = 1 := by fin_cases κ <;> [exact absurd rfl hκ; rfl]
    subst hκ1
    have h10' : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10', ↓reduceIte, zero_mul, smul_zero, Finset.sum_const_zero, neg_zero, zero_add,
      add_zero]
    exact hterm fermi2

end Papers.arxiv_2510_20398
