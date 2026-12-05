module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho Yun Jung, Ja Kyung Koo, Dong Hwa Shin,
   "Inverse limits of CM points on certain Shimura varieties", arXiv:2505.09163,
   https://arxiv.org/abs/2505.09163, DOI: https://doi.org/10.1016/j.exmath.2026.125754. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_09163/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_2505_09163.HalfPlaneShimura
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.Content
public import TauCeti.NumberTheory.BinaryQuadraticForm.Root

/-!
# Definite Form Classes, CM Points, and Compatible Radical Towers

This module defines primitive definite binary quadratic forms `Q(D, N)±`, their right congruence
actions and class quotients, CM points and discriminants on `ℍ±` and `Y₁(N)±`, `Y(N)±`, `H̃₁±`,
`H̃±`, and the imaginary quadratic subfield `ℚ(√D) ⊆ ℂ` and compatible radical towers `ζ_N`,
`t^{1/N} ∈ ℂ` for Ho Yun Jung, Ja Kyung Koo, and Dong Hwa Shin, *Inverse limits of CM points on
certain Shimura varieties* (`arXiv:2505.09163`), re-exporting `HalfPlaneShimura`.

## Main declarations

* `Papers.arxiv_2505_09163.definiteForms`, `Papers.arxiv_2505_09163.negDefiniteForms`,
  `Papers.arxiv_2505_09163.signedDefiniteForms`, `Papers.arxiv_2505_09163.formRightAct`,
  `Papers.arxiv_2505_09163.formRoot`, `Papers.arxiv_2505_09163.FormClassQuot`,
  `Papers.arxiv_2505_09163.SignedFormClassQuot`: primitive definite quadratic forms `Q(D, N)`,
  `Q(D, N)⁻`, `Q(D, N)±`, right congruence action `Q^γ`, upper half-plane root `ω_Q`, and
  equivalence-class quotients modulo `Γ₁(N)` and `Γ(N)`.
* `Papers.arxiv_2505_09163.IsCMPoint`, `Papers.arxiv_2505_09163.cmDiscr`,
  `Papers.arxiv_2505_09163.IsPrimitiveMod`, `Papers.arxiv_2505_09163.cmHalfPlane`,
  `Papers.arxiv_2505_09163.cmShimuraY1PM`, `Papers.arxiv_2505_09163.cmShimuraYPM`,
  `Papers.arxiv_2505_09163.cmTildeH1PM`, `Papers.arxiv_2505_09163.cmTildeHPM`,
  `Papers.arxiv_2505_09163.cm1PM`, `Papers.arxiv_2505_09163.cmPM`: CM points, discriminants,
  primitivity modulo `N`, and CM loci at finite and projective-limit levels.
* `Papers.arxiv_2505_09163.sqrtDiscr`, `Papers.arxiv_2505_09163.imagQuadField`,
  `Papers.arxiv_2505_09163.zetaN`, `Papers.arxiv_2505_09163.radRoot`: canonical square root
  `√D ∈ ℂ`, imaginary quadratic subfield `ℚ(√D) ⊆ ℂ`, compatible `N`-th roots of unity `ζ_N`, and
  compatible radical tower `t^{1/N} ∈ ℂ`.

## Source correspondence

* `CM-points_0514_.tex`, lines 238–277 (`arXiv:2505.09163`):
  definite binary quadratic forms `Q(D, N)`, `Q(D, N)±`, root `ω_Q`, and right congruence action
  `~_Γ`.
* `CM-points_0514_.tex`, `\label{CMDN}` (lines 405–416),
  lines 418–424, `\label{CMDH}` (lines 511–521), and lines 620–626: CM points, discriminants,
  primitivity modulo `N`, and CM inverse limits.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_09163

open Complex Matrix Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate

/-! ### Definite Binary Quadratic Forms and Right Congruence Actions -/

/-- Standing predicate for negative quadratic discriminants `D < 0` with `D ≡ 0` or `1 (mod 4)`. -/
def IsNegDiscr (D : ℤ) : Prop := D < 0 ∧ (D % 4 = 0 ∨ D % 4 = 1)

theorem isNegDiscr_def (D : ℤ) : IsNegDiscr D = (D < 0 ∧ (D % 4 = 0 ∨ D % 4 = 1)) := (rfl)

@[simp]
theorem isNegDiscr_iff {D : ℤ} : IsNegDiscr D ↔ D < 0 ∧ (D % 4 = 0 ∨ D % 4 = 1) := Iff.rfl

theorem IsNegDiscr.not_isSquare {D : ℤ} (hD : IsNegDiscr D) : ¬ IsSquare D := by
  rintro ⟨r, rfl⟩
  have := mul_self_nonneg r
  linarith [hD.1]

/-- The set `Q(D, N)` of primitive positive definite binary quadratic forms `ax² + bxy + cy²` of
discriminant `D` with `gcd(a, N) = 1`. -/
def definiteForms (D : ℤ) (N : ℕ) : Set (BinaryQuadraticForm ℤ) :=
  {Q | Q.IsPrimitive ∧ Q.discrim = D ∧ 0 < Q.a ∧ Int.gcd Q.a N = 1}

@[simp]
theorem mem_definiteForms_iff {D : ℤ} {N : ℕ} {Q : BinaryQuadraticForm ℤ} :
    Q ∈ definiteForms D N ↔ Q.IsPrimitive ∧ Q.discrim = D ∧ 0 < Q.a ∧ Int.gcd Q.a N = 1 :=
  Iff.rfl

/-- The set `Q(D, N)⁻ = {-Q | Q ∈ Q(D, N)}` of primitive negative definite forms. -/
def negDefiniteForms (D : ℤ) (N : ℕ) : Set (BinaryQuadraticForm ℤ) :=
  {Q | -Q ∈ definiteForms D N}

@[simp]
theorem mem_negDefiniteForms_iff {D : ℤ} {N : ℕ} {Q : BinaryQuadraticForm ℤ} :
    Q ∈ negDefiniteForms D N ↔ -Q ∈ definiteForms D N := Iff.rfl

/-- The disjoint union `Q(D, N)± = Q(D, N) ∪ Q(D, N)⁻` inside `BinaryQuadraticForm ℤ`. -/
def signedDefiniteForms (D : ℤ) (N : ℕ) : Set (BinaryQuadraticForm ℤ) :=
  definiteForms D N ∪ negDefiniteForms D N

@[simp]
theorem mem_signedDefiniteForms_iff {D : ℤ} {N : ℕ} {Q : BinaryQuadraticForm ℤ} :
    Q ∈ signedDefiniteForms D N ↔ Q ∈ definiteForms D N ∨ -Q ∈ definiteForms D N := Iff.rfl

theorem disjoint_definiteForms_negDefiniteForms (D : ℤ) (N : ℕ) :
    Disjoint (definiteForms D N) (negDefiniteForms D N) := by
  rw [Set.disjoint_left]
  intro Q hpos hneg
  have ha1 : 0 < Q.a := hpos.2.2.1
  have ha2 : 0 < (-Q).a := hneg.2.2.1
  change 0 < -Q.a at ha2
  linarith

/-- Right action `Q^γ(v) = Q(γ v)` of `γ ∈ SL(2, ℤ)` on an integral binary quadratic form,
realized via `γ⁻¹ • Q` in `TauCeti.BinaryQuadraticForm`. -/
def formRightAct (Q : BinaryQuadraticForm ℤ) (γ : SL(2, ℤ)) : BinaryQuadraticForm ℤ :=
  γ⁻¹ • Q

theorem formRightAct_def (Q : BinaryQuadraticForm ℤ) (γ : SL(2, ℤ)) :
    formRightAct Q γ = γ⁻¹ • Q := (rfl)

@[simp]
theorem formRightAct_one (Q : BinaryQuadraticForm ℤ) : formRightAct Q 1 = Q := by
  simp [formRightAct]

@[simp]
theorem formRightAct_mul (Q : BinaryQuadraticForm ℤ) (γ₁ γ₂ : SL(2, ℤ)) :
    formRightAct (formRightAct Q γ₁) γ₂ = formRightAct Q (γ₁ * γ₂) := by
  simp [formRightAct, mul_smul]

@[simp]
theorem formRightAct_neg (Q : BinaryQuadraticForm ℤ) (γ : SL(2, ℤ)) :
    formRightAct (-Q) γ = -formRightAct Q γ := by
  simp [formRightAct]

theorem formRightAct_eval (Q : BinaryQuadraticForm ℤ) (γ : SL(2, ℤ)) (x y : ℤ) :
    (formRightAct Q γ).eval x y =
      Q.eval (γ 0 0 * x + γ 0 1 * y) (γ 1 0 * x + γ 1 1 * y) := by
  rw [formRightAct, BinaryQuadraticForm.eval_smul,
    Matrix.SpecialLinearGroup.inv_apply_one_one, Matrix.SpecialLinearGroup.inv_apply_zero_one,
    Matrix.SpecialLinearGroup.inv_apply_one_zero, Matrix.SpecialLinearGroup.inv_apply_zero_zero]
  congr 1 <;> ring

theorem formRightAct_a (Q : BinaryQuadraticForm ℤ) (γ : SL(2, ℤ)) :
    (formRightAct Q γ).a = Q.a * γ 0 0 ^ 2 + Q.b * γ 0 0 * γ 1 0 + Q.c * γ 1 0 ^ 2 := by
  have h := formRightAct_eval Q γ 1 0
  simpa [BinaryQuadraticForm.eval_def] using h

theorem formRightAct_b (Q : BinaryQuadraticForm ℤ) (γ : SL(2, ℤ)) :
    (formRightAct Q γ).b =
      2 * Q.a * γ 0 0 * γ 0 1 + Q.b * (γ 0 0 * γ 1 1 + γ 0 1 * γ 1 0) +
        2 * Q.c * γ 1 0 * γ 1 1 := by
  rw [formRightAct, BinaryQuadraticForm.smul_b,
    Matrix.SpecialLinearGroup.inv_apply_one_one, Matrix.SpecialLinearGroup.inv_apply_zero_one,
    Matrix.SpecialLinearGroup.inv_apply_one_zero, Matrix.SpecialLinearGroup.inv_apply_zero_zero]
  ring

theorem formRightAct_mem_definiteForms_of_mem_gamma1 {D : ℤ} {N : ℕ} (hD : D < 0)
    {Q : BinaryQuadraticForm ℤ} (hQ : Q ∈ definiteForms D N)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma1 N) :
    formRightAct Q γ ∈ definiteForms D N := by
  obtain ⟨hprim, hdisc, ha, hcop⟩ := hQ
  have hn : 0 < (-D).natAbs := by omega
  have : NeZero (-D).natAbs := ⟨ne_of_gt hn⟩
  have hposDef : Q ∈ BinaryQuadraticForm.posDef (-D).natAbs := by
    rw [BinaryQuadraticForm.mem_posDef]
    exact ⟨by omega, ha⟩
  have hposDef' : γ⁻¹ • Q ∈ BinaryQuadraticForm.posDef (-D).natAbs :=
    SubMulAction.smul_mem _ γ⁻¹ hposDef
  rw [BinaryQuadraticForm.mem_posDef] at hposDef'
  refine ⟨(BinaryQuadraticForm.isPrimitive_smul_iff Q γ⁻¹).mpr hprim,
    (BinaryQuadraticForm.discrim_smul γ⁻¹ Q).trans hdisc, hposDef'.2, ?_⟩
  rw [CongruenceSubgroup.Gamma1_mem] at hγ
  obtain ⟨h00, -, h10⟩ := hγ
  have ha_mod : (((formRightAct Q γ).a : ℤ) : ZMod N) = (Q.a : ZMod N) := by
    rw [formRightAct_a]
    push_cast
    rw [h00, h10]
    ring
  have hdvd : (N : ℤ) ∣ (formRightAct Q γ).a - Q.a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ha_mod, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have heq : (formRightAct Q γ).a = Q.a + (N : ℤ) * k := by linarith
  have hcopZ : IsCoprime Q.a (N : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hcopZ' : IsCoprime (formRightAct Q γ).a (N : ℤ) := by
    rw [heq]
    exact hcopZ.add_mul_left_left k
  exact Int.isCoprime_iff_gcd_eq_one.mp hcopZ'

theorem formRightAct_mem_signedDefiniteForms_of_mem_gamma1 {D : ℤ} {N : ℕ} (hD : D < 0)
    {Q : BinaryQuadraticForm ℤ} (hQ : Q ∈ signedDefiniteForms D N)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma1 N) :
    formRightAct Q γ ∈ signedDefiniteForms D N := by
  rcases hQ with hpos | hneg
  · exact Or.inl (formRightAct_mem_definiteForms_of_mem_gamma1 hD hpos hγ)
  · right
    rw [mem_negDefiniteForms_iff, ← formRightAct_neg]
    exact formRightAct_mem_definiteForms_of_mem_gamma1 hD hneg hγ

/-- Right-action equivalence relation `Q ~_Γ Q' ↔ ∃ γ ∈ Γ, Q' = Q^γ` on `Q(D, N)`. -/
def formSetoid (D : ℤ) (N : ℕ) (Γ : Subgroup SL(2, ℤ)) : Setoid ↥(definiteForms D N) where
  r Q Q' := ∃ γ ∈ Γ, Q'.1 = formRightAct Q.1 γ
  iseqv :=
    ⟨fun Q ↦ ⟨1, Γ.one_mem, by simp⟩,
     fun ⟨γ, hγ, h⟩ ↦ ⟨γ⁻¹, Γ.inv_mem hγ, by rw [h, formRightAct_mul, mul_inv_cancel,
       formRightAct_one]⟩,
     fun ⟨γ₁, hγ₁, h₁⟩ ⟨γ₂, hγ₂, h₂⟩ ↦ ⟨γ₁ * γ₂, Γ.mul_mem hγ₁ hγ₂,
       by rw [h₂, h₁, formRightAct_mul]⟩⟩

/-- Right-action equivalence relation `Q ~_Γ Q' ↔ ∃ γ ∈ Γ, Q' = Q^γ` on `Q(D, N)±`. -/
def signedFormSetoid (D : ℤ) (N : ℕ) (Γ : Subgroup SL(2, ℤ)) :
    Setoid ↥(signedDefiniteForms D N) where
  r Q Q' := ∃ γ ∈ Γ, Q'.1 = formRightAct Q.1 γ
  iseqv :=
    ⟨fun Q ↦ ⟨1, Γ.one_mem, by simp⟩,
     fun ⟨γ, hγ, h⟩ ↦ ⟨γ⁻¹, Γ.inv_mem hγ, by rw [h, formRightAct_mul, mul_inv_cancel,
       formRightAct_one]⟩,
     fun ⟨γ₁, hγ₁, h₁⟩ ⟨γ₂, hγ₂, h₂⟩ ↦ ⟨γ₁ * γ₂, Γ.mul_mem hγ₁ hγ₂,
       by rw [h₂, h₁, formRightAct_mul]⟩⟩

/-- Quotient `Q(D, N) / ~_Γ` of positive definite forms modulo `Γ`. -/
abbrev FormClassQuot (D : ℤ) (N : ℕ) (Γ : Subgroup SL(2, ℤ)) : Type :=
  Quotient (formSetoid D N Γ)

/-- Quotient `Q(D, N)± / ~_Γ` of signed definite forms modulo `Γ`. -/
abbrev SignedFormClassQuot (D : ℤ) (N : ℕ) (Γ : Subgroup SL(2, ℤ)) : Type :=
  Quotient (signedFormSetoid D N Γ)

/-- Equivalence class `[Q]_Γ` in `Q(D, N) / ~_Γ`. -/
def formClassMk {D : ℤ} {N : ℕ} (Γ : Subgroup SL(2, ℤ)) (Q : ↥(definiteForms D N)) :
    FormClassQuot D N Γ :=
  Quotient.mk (formSetoid D N Γ) Q

/-- Equivalence class `[Q]_Γ` in `Q(D, N)± / ~_Γ`. -/
def signedFormClassMk {D : ℤ} {N : ℕ} (Γ : Subgroup SL(2, ℤ)) (Q : ↥(signedDefiniteForms D N)) :
    SignedFormClassQuot D N Γ :=
  Quotient.mk (signedFormSetoid D N Γ) Q

theorem formClassMk_eq_iff {D : ℤ} {N : ℕ} (Γ : Subgroup SL(2, ℤ))
    {Q Q' : ↥(definiteForms D N)} :
    formClassMk Γ Q = formClassMk Γ Q' ↔ ∃ γ ∈ Γ, Q'.1 = formRightAct Q.1 γ :=
  Quotient.eq (r := formSetoid D N Γ)

theorem signedFormClassMk_eq_iff {D : ℤ} {N : ℕ} (Γ : Subgroup SL(2, ℤ))
    {Q Q' : ↥(signedDefiniteForms D N)} :
    signedFormClassMk Γ Q = signedFormClassMk Γ Q' ↔ ∃ γ ∈ Γ, Q'.1 = formRightAct Q.1 γ :=
  Quotient.eq (r := signedFormSetoid D N Γ)

theorem formSetoid_r {D : ℤ} {N : ℕ} (Γ : Subgroup SL(2, ℤ))
    {Q Q' : ↥(definiteForms D N)} :
    (formSetoid D N Γ).r Q Q' ↔ ∃ γ ∈ Γ, Q'.1 = formRightAct Q.1 γ := Iff.rfl

theorem signedFormSetoid_r {D : ℤ} {N : ℕ} (Γ : Subgroup SL(2, ℤ))
    {Q Q' : ↥(signedDefiniteForms D N)} :
    (signedFormSetoid D N Γ).r Q Q' ↔ ∃ γ ∈ Γ, Q'.1 = formRightAct Q.1 γ := Iff.rfl

theorem formClassMk_def {D : ℤ} {N : ℕ} (Γ : Subgroup SL(2, ℤ)) (Q : ↥(definiteForms D N)) :
    formClassMk Γ Q = Quotient.mk (formSetoid D N Γ) Q := (rfl)

theorem signedFormClassMk_def {D : ℤ} {N : ℕ} (Γ : Subgroup SL(2, ℤ))
    (Q : ↥(signedDefiniteForms D N)) :
    signedFormClassMk Γ Q = Quotient.mk (signedFormSetoid D N Γ) Q := (rfl)

theorem formClassMk_surjective {D : ℤ} {N : ℕ} (Γ : Subgroup SL(2, ℤ)) :
    Function.Surjective (formClassMk (D := D) (N := N) Γ) :=
  Quotient.mk_surjective

theorem signedFormClassMk_surjective {D : ℤ} {N : ℕ} (Γ : Subgroup SL(2, ℤ)) :
    Function.Surjective (signedFormClassMk (D := D) (N := N) Γ) :=
  Quotient.mk_surjective

/-- Lift a `Γ`-invariant function on `Q(D, N)` to `Q(D, N) / ~_Γ`. -/
def formClassLift {α : Type*} {D : ℤ} {N : ℕ} (Γ : Subgroup SL(2, ℤ))
    (f : ↥(definiteForms D N) → α)
    (hf : ∀ Q₁ Q₂, (∃ γ ∈ Γ, Q₂.1 = formRightAct Q₁.1 γ) → f Q₁ = f Q₂) :
    FormClassQuot D N Γ → α :=
  Quotient.lift f hf

@[simp]
theorem formClassLift_mk {α : Type*} {D : ℤ} {N : ℕ} (Γ : Subgroup SL(2, ℤ))
    (f : ↥(definiteForms D N) → α)
    (hf : ∀ Q₁ Q₂, (∃ γ ∈ Γ, Q₂.1 = formRightAct Q₁.1 γ) → f Q₁ = f Q₂)
    (Q : ↥(definiteForms D N)) :
    formClassLift Γ f hf (formClassMk Γ Q) = f Q := (rfl)

/-- Lift a `Γ`-invariant function on `Q(D, N)±` to `Q(D, N)± / ~_Γ`. -/
def signedFormClassLift {α : Type*} {D : ℤ} {N : ℕ} (Γ : Subgroup SL(2, ℤ))
    (f : ↥(signedDefiniteForms D N) → α)
    (hf : ∀ Q₁ Q₂, (∃ γ ∈ Γ, Q₂.1 = formRightAct Q₁.1 γ) → f Q₁ = f Q₂) :
    SignedFormClassQuot D N Γ → α :=
  Quotient.lift f hf

@[simp]
theorem signedFormClassLift_mk {α : Type*} {D : ℤ} {N : ℕ} (Γ : Subgroup SL(2, ℤ))
    (f : ↥(signedDefiniteForms D N) → α)
    (hf : ∀ Q₁ Q₂, (∃ γ ∈ Γ, Q₂.1 = formRightAct Q₁.1 γ) → f Q₁ = f Q₂)
    (Q : ↥(signedDefiniteForms D N)) :
    signedFormClassLift Γ f hf (signedFormClassMk Γ Q) = f Q := (rfl)

theorem formClassQuot_ind {D : ℤ} {N : ℕ} {Γ : Subgroup SL(2, ℤ)}
    {P : FormClassQuot D N Γ → Prop} (h : ∀ Q, P (formClassMk Γ Q))
    (x : FormClassQuot D N Γ) : P x :=
  Quotient.ind h x

theorem signedFormClassQuot_ind {D : ℤ} {N : ℕ} {Γ : Subgroup SL(2, ℤ)}
    {P : SignedFormClassQuot D N Γ → Prop} (h : ∀ Q, P (signedFormClassMk Γ Q))
    (x : SignedFormClassQuot D N Γ) : P x :=
  Quotient.ind h x

/-- Canonical square root `√D = i √(-D) ∈ ℂ` in the upper half-plane for `D < 0`. -/
def sqrtDiscr (D : ℤ) : ℂ := Complex.I * Real.sqrt (-D : ℝ)

@[simp]
theorem sqrtDiscr_re (D : ℤ) : (sqrtDiscr D).re = 0 := by
  simp [sqrtDiscr]

@[simp]
theorem sqrtDiscr_im (D : ℤ) : (sqrtDiscr D).im = Real.sqrt (-D : ℝ) := by
  simp [sqrtDiscr]

theorem sq_sqrtDiscr {D : ℤ} (hD : D < 0) : sqrtDiscr D ^ 2 = (D : ℂ) := by
  have hpos : 0 ≤ (-D : ℝ) := by exact_mod_cast (neg_nonneg.mpr hD.le)
  calc
    sqrtDiscr D ^ 2 = Complex.I ^ 2 * (Real.sqrt (-D : ℝ) : ℂ) ^ 2 := by
      simp [sqrtDiscr, mul_pow]
    _ = -1 * ((-D : ℝ) : ℂ) := by
      rw [Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hpos]
    _ = (D : ℂ) := by push_cast; ring

/-- Bridge placing `Q ∈ Q(D, N)` into `TauCeti.BinaryQuadraticForm.posDef (-D).natAbs`. -/
def toPosDef {D : ℤ} {N : ℕ} (hD : D < 0) (Q : ↥(definiteForms D N)) :
    let _ : NeZero (-D).natAbs := ⟨by omega⟩
    BinaryQuadraticForm.posDef (-D).natAbs :=
  let _ : NeZero (-D).natAbs := ⟨by omega⟩
  ⟨Q.1, BinaryQuadraticForm.mem_posDef.mpr ⟨by have := Q.2.2.1; omega, Q.2.2.2.1⟩⟩

/-- The upper half-plane root `ω_Q = (-b + √D) / (2a) ∈ ℍ` of a form `Q ∈ Q(D, N)` for `D < 0`. -/
def formRoot {D : ℤ} {N : ℕ} (hD : D < 0) (Q : ↥(definiteForms D N)) : ℍ :=
  let _ : NeZero (-D).natAbs := ⟨by omega⟩
  BinaryQuadraticForm.root (D := (-D).natAbs) (toPosDef hD Q)

theorem coe_formRoot {D : ℤ} {N : ℕ} (hD : D < 0) (Q : ↥(definiteForms D N)) :
    (formRoot hD Q : ℂ) = (-(Q.1.b : ℂ) + sqrtDiscr D) / (2 * (Q.1.a : ℂ)) := by
  have hnZ : ((-D).natAbs : ℤ) = -D := Int.natAbs_of_nonneg (by omega)
  have hnR : (((-D).natAbs : ℕ) : ℝ) = -(D : ℝ) := by
    rw [← Int.cast_natCast, hnZ, Int.cast_neg]
  let _ : NeZero (-D).natAbs := ⟨by omega⟩
  change (BinaryQuadraticForm.root (D := (-D).natAbs) (toPosDef hD Q) : ℂ) = _
  rw [BinaryQuadraticForm.coe_root, hnR]
  change (-(Q.1.b : ℂ) + ↑(Real.sqrt (-D : ℝ)) * Complex.I) / (2 * (Q.1.a : ℂ)) = _
  rw [sqrtDiscr, mul_comm Complex.I]

/-! ### CM Points, Discriminants, and Inverse Limits of CM Points -/

/-- A point `τ ∈ ℍ±` is a CM point (imaginary quadratic) if it is a root of a primitive integral
quadratic polynomial `ax² + bx + c = 0` with `a ≠ 0` and `gcd(a, b, c) = 1`. -/
def IsCMPoint (τ : UpperLowerHalfPlane) : Prop :=
  ∃ a b c : ℤ, a ≠ 0 ∧ Int.gcd a (Int.gcd b c) = 1 ∧
    (a : ℂ) * τ.1 ^ 2 + (b : ℂ) * τ.1 + (c : ℂ) = 0

theorem isCMPoint_iff_pos_lead (τ : UpperLowerHalfPlane) :
    IsCMPoint τ ↔ ∃ a b c : ℤ, 0 < a ∧ Int.gcd a (Int.gcd b c) = 1 ∧
      (a : ℂ) * τ.1 ^ 2 + (b : ℂ) * τ.1 + (c : ℂ) = 0 := by
  refine ⟨fun ⟨a, b, c, ha, hgcd, hroot⟩ ↦ ?_, fun ⟨a, b, c, ha, hgcd, hroot⟩ ↦
    ⟨a, b, c, ha.ne', hgcd, hroot⟩⟩
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · refine ⟨-a, -b, -c, by omega, ?_, by push_cast; linear_combination -hroot⟩
    simpa [Int.gcd_neg] using hgcd
  · exact ⟨a, b, c, hpos, hgcd, hroot⟩

private theorem dvd_of_mul_eq_of_gcd_one {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (hg₁ : Int.gcd a₁ (Int.gcd b₁ c₁) = 1)
    (hb : a₂ * b₁ = a₁ * b₂) (hc : a₂ * c₁ = a₁ * c₂) :
    a₁ ∣ a₂ := by
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hg₁
  have hgab := Int.gcd_eq_gcd_ab b₁ c₁
  refine ⟨u * a₂ + v * b₁.gcdA c₁ * b₂ + v * b₁.gcdB c₁ * c₂, ?_⟩
  linear_combination -a₂ * huv + a₂ * v * hgab + v * b₁.gcdA c₁ * hb + v * b₁.gcdB c₁ * hc

theorem cm_quad_coeff_unique {τ : UpperLowerHalfPlane} {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (ha₁ : 0 < a₁) (hg₁ : Int.gcd a₁ (Int.gcd b₁ c₁) = 1)
    (hr₁ : (a₁ : ℂ) * τ.1 ^ 2 + (b₁ : ℂ) * τ.1 + (c₁ : ℂ) = 0)
    (ha₂ : 0 < a₂) (hg₂ : Int.gcd a₂ (Int.gcd b₂ c₂) = 1)
    (hr₂ : (a₂ : ℂ) * τ.1 ^ 2 + (b₂ : ℂ) * τ.1 + (c₂ : ℂ) = 0) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hy : τ.1.im ≠ 0 := τ.2
  have him₁ : 2 * (a₁ : ℝ) * τ.1.re + (b₁ : ℝ) = 0 := by
    have h := congrArg Complex.im hr₁
    simp only [Complex.add_im, Complex.mul_im, sq, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, Complex.zero_im] at h
    exact mul_right_cancel₀ hy (by linarith)
  have him₂ : 2 * (a₂ : ℝ) * τ.1.re + (b₂ : ℝ) = 0 := by
    have h := congrArg Complex.im hr₂
    simp only [Complex.add_im, Complex.mul_im, sq, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, Complex.zero_im] at h
    exact mul_right_cancel₀ hy (by linarith)
  have hre₁ : (a₁ : ℝ) * (τ.1.re ^ 2 + τ.1.im ^ 2) - (c₁ : ℝ) = 0 := by
    have h := congrArg Complex.re hr₁
    simp only [Complex.add_re, Complex.mul_re, sq, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero, Complex.zero_re] at h
    linear_combination -h + τ.1.re * him₁
  have hre₂ : (a₂ : ℝ) * (τ.1.re ^ 2 + τ.1.im ^ 2) - (c₂ : ℝ) = 0 := by
    have h := congrArg Complex.re hr₂
    simp only [Complex.add_re, Complex.mul_re, sq, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero, Complex.zero_re] at h
    linear_combination -h + τ.1.re * him₂
  have hb_eq : a₂ * b₁ = a₁ * b₂ := by
    have hR : (a₂ : ℝ) * (b₁ : ℝ) = (a₁ : ℝ) * (b₂ : ℝ) := by
      linear_combination (a₂ : ℝ) * him₁ - (a₁ : ℝ) * him₂
    exact_mod_cast hR
  have hc_eq : a₂ * c₁ = a₁ * c₂ := by
    have hR : (a₂ : ℝ) * (c₁ : ℝ) = (a₁ : ℝ) * (c₂ : ℝ) := by
      linear_combination -(a₂ : ℝ) * hre₁ + (a₁ : ℝ) * hre₂
    exact_mod_cast hR
  have ha_eq : a₁ = a₂ := Int.dvd_antisymm ha₁.le ha₂.le
    (dvd_of_mul_eq_of_gcd_one hg₁ hb_eq hc_eq)
    (dvd_of_mul_eq_of_gcd_one hg₂ hb_eq.symm hc_eq.symm)
  subst ha_eq
  exact ⟨rfl, mul_left_cancel₀ ha₁.ne' hb_eq, mul_left_cancel₀ ha₁.ne' hc_eq⟩

/-- Unique positive-leading primitive integral quadratic form associated to a CM point `τ`. -/
def cmPosForm (τ : UpperLowerHalfPlane) (hτ : IsCMPoint τ) : BinaryQuadraticForm ℤ :=
  let h := (isCMPoint_iff_pos_lead τ).mp hτ
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose⟩

theorem cmPosForm_spec (τ : UpperLowerHalfPlane) (hτ : IsCMPoint τ) :
    0 < (cmPosForm τ hτ).a ∧
      Int.gcd (cmPosForm τ hτ).a (Int.gcd (cmPosForm τ hτ).b (cmPosForm τ hτ).c) = 1 ∧
      ((cmPosForm τ hτ).a : ℂ) * τ.1 ^ 2 + ((cmPosForm τ hτ).b : ℂ) * τ.1 +
        ((cmPosForm τ hτ).c : ℂ) = 0 := by
  let h := (isCMPoint_iff_pos_lead τ).mp hτ
  exact h.choose_spec.choose_spec.choose_spec

theorem cmPosForm_isPrimitive (τ : UpperLowerHalfPlane) (hτ : IsCMPoint τ) :
    (cmPosForm τ hτ).IsPrimitive := by
  rw [BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_def]
  exact (cmPosForm_spec τ hτ).2.1

/-- Discriminant `D_τ = b² - 4ac` of a CM point `τ ∈ ℍ±` (`\label{CMDN}` (i)). -/
def cmDiscr (τ : UpperLowerHalfPlane) (hτ : IsCMPoint τ) : ℤ :=
  (cmPosForm τ hτ).discrim

theorem cmDiscr_eq_of_primitive_poly {τ : UpperLowerHalfPlane} (hτ : IsCMPoint τ)
    {a b c : ℤ} (ha : a ≠ 0) (hgcd : Int.gcd a (Int.gcd b c) = 1)
    (hroot : (a : ℂ) * τ.1 ^ 2 + (b : ℂ) * τ.1 + (c : ℂ) = 0) :
    cmDiscr τ hτ = b ^ 2 - 4 * a * c := by
  obtain ⟨ha₀, hgcd₀, hroot₀⟩ := cmPosForm_spec τ hτ
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hgcd' : Int.gcd (-a) (Int.gcd (-b) (-c)) = 1 := by simpa [Int.gcd_neg] using hgcd
    obtain ⟨hea, heb, hec⟩ := cm_quad_coeff_unique ha₀ hgcd₀ hroot₀ (by omega) hgcd'
      (by push_cast; linear_combination -hroot)
    rw [cmDiscr, BinaryQuadraticForm.discrim_def, discrim, hea, heb, hec]
    ring
  · obtain ⟨hea, heb, hec⟩ := cm_quad_coeff_unique ha₀ hgcd₀ hroot₀ hpos hgcd hroot
    rw [cmDiscr, BinaryQuadraticForm.discrim_def, discrim, hea, heb, hec]

theorem cmDiscr_isNegDiscr (τ : UpperLowerHalfPlane) (hτ : IsCMPoint τ) :
    IsNegDiscr (cmDiscr τ hτ) := by
  obtain ⟨ha, -, hroot⟩ := cmPosForm_spec τ hτ
  refine ⟨?_, (cmPosForm τ hτ).discrim_emod_four_eq_zero_or_one⟩
  have hy : τ.1.im ≠ 0 := τ.2
  have him : 2 * ((cmPosForm τ hτ).a : ℝ) * τ.1.re + ((cmPosForm τ hτ).b : ℝ) = 0 := by
    have h := congrArg Complex.im hroot
    simp only [Complex.add_im, Complex.mul_im, sq, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, Complex.zero_im] at h
    exact mul_right_cancel₀ hy (by linarith)
  have hre : ((cmPosForm τ hτ).a : ℝ) * (τ.1.re ^ 2 + τ.1.im ^ 2) - ((cmPosForm τ hτ).c : ℝ) = 0 :=
    by
      have h := congrArg Complex.re hroot
      simp only [Complex.add_re, Complex.mul_re, sq, Complex.intCast_re, Complex.intCast_im,
        zero_mul, sub_zero, Complex.zero_re] at h
      linear_combination -h + τ.1.re * him
  have hdiscR : ((cmDiscr τ hτ : ℤ) : ℝ) = -4 * ((cmPosForm τ hτ).a : ℝ) ^ 2 * τ.1.im ^ 2 := by
    rw [cmDiscr, BinaryQuadraticForm.discrim_def, discrim]
    push_cast
    linear_combination (((cmPosForm τ hτ).b : ℝ) - 2 * (cmPosForm τ hτ).a * τ.1.re) * him +
      4 * (cmPosForm τ hτ).a * hre
  have haR : (0 : ℝ) < (cmPosForm τ hτ).a := by exact_mod_cast ha
  have hpos : 0 < 4 * ((cmPosForm τ hτ).a : ℝ) ^ 2 * τ.1.im ^ 2 := by positivity
  have hnegR : ((cmDiscr τ hτ : ℤ) : ℝ) < 0 := by linarith
  exact_mod_cast hnegR

/-- A CM point `τ ∈ ℍ±` is primitive modulo `N` if its primitive quadratic polynomial
`ax² + bx + c` satisfies `gcd(a, N) = 1` (`\label{CMDN}` (ii)). -/
def IsPrimitiveMod (τ : UpperLowerHalfPlane) (N : ℕ) : Prop :=
  ∃ hτ : IsCMPoint τ, Int.gcd (cmPosForm τ hτ).a N = 1

theorem isPrimitiveMod_iff_exists_poly (τ : UpperLowerHalfPlane) (N : ℕ) :
    IsPrimitiveMod τ N ↔ ∃ a b c : ℤ, a ≠ 0 ∧ Int.gcd a (Int.gcd b c) = 1 ∧
      (a : ℂ) * τ.1 ^ 2 + (b : ℂ) * τ.1 + (c : ℂ) = 0 ∧ Int.gcd a N = 1 := by
  constructor
  · rintro ⟨hτ, hcop⟩
    obtain ⟨ha, hgcd, hroot⟩ := cmPosForm_spec τ hτ
    exact ⟨(cmPosForm τ hτ).a, (cmPosForm τ hτ).b, (cmPosForm τ hτ).c, ha.ne', hgcd, hroot, hcop⟩
  · rintro ⟨a, b, c, ha, hgcd, hroot, hcop⟩
    have hτ : IsCMPoint τ := ⟨a, b, c, ha, hgcd, hroot⟩
    refine ⟨hτ, ?_⟩
    obtain ⟨ha₀, hgcd₀, hroot₀⟩ := cmPosForm_spec τ hτ
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · have hgcd' : Int.gcd (-a) (Int.gcd (-b) (-c)) = 1 := by simpa [Int.gcd_neg] using hgcd
      obtain ⟨hea, -, -⟩ := cm_quad_coeff_unique ha₀ hgcd₀ hroot₀ (by omega) hgcd'
        (by push_cast; linear_combination -hroot)
      simpa [hea, Int.gcd_neg] using hcop
    · obtain ⟨hea, -, -⟩ := cm_quad_coeff_unique ha₀ hgcd₀ hroot₀ hpos hgcd hroot
      simpa [hea] using hcop

/-- The set `ℍ(D, N)±` of CM points `τ ∈ ℍ±` of discriminant `D` primitive modulo `N`
(`\label{CMDN}` (iii)). -/
def cmHalfPlane (D : ℤ) (N : ℕ) : Set UpperLowerHalfPlane :=
  {τ | ∃ hτ : IsCMPoint τ, cmDiscr τ hτ = D ∧ Int.gcd (cmPosForm τ hτ).a N = 1}

@[simp]
theorem mem_cmHalfPlane_iff {D : ℤ} {N : ℕ} {τ : UpperLowerHalfPlane} :
    τ ∈ cmHalfPlane D N ↔
      ∃ hτ : IsCMPoint τ, cmDiscr τ hτ = D ∧ Int.gcd (cmPosForm τ hτ).a N = 1 := Iff.rfl

/-- The set `CM(D, Γ \ ℍ±) = {[τ] ∈ Γ \ ℍ± | τ ∈ ℍ(D, N)±}` for a congruence subgroup `Γ`. -/
def cmQuotSet (D : ℤ) (N : ℕ) (Γ : Subgroup SL(2, ℤ)) : Set (HalfPlaneQuot Γ) :=
  halfPlaneMk Γ '' cmHalfPlane D N

@[simp]
theorem mem_cmQuotSet_iff {D : ℤ} {N : ℕ} {Γ : Subgroup SL(2, ℤ)} {x : HalfPlaneQuot Γ} :
    x ∈ cmQuotSet D N Γ ↔ ∃ τ ∈ cmHalfPlane D N, halfPlaneMk Γ τ = x := Iff.rfl

/-- The set `CM(D, Y₁(N)±) = {[τ] ∈ Y₁(N)± | τ ∈ ℍ(D, N)±}`. -/
abbrev cmShimuraY1PM (D : ℤ) (N : ℕ) : Set (ShimuraCurveY1PM N) :=
  cmQuotSet D N (CongruenceSubgroup.Gamma1 N)

/-- The set `CM(D, Y(N)±) = {[τ] ∈ Y(N)± | τ ∈ ℍ(D, N)±}`. -/
abbrev cmShimuraYPM (D : ℤ) (N : ℕ) : Set (ShimuraCurveYPM N) :=
  cmQuotSet D N (CongruenceSubgroup.Gamma N)

/-- The inverse limit subset `CM(D, H̃₁±) ⊆ H̃₁±`. -/
def cmTildeH1PM (D : ℤ) : Set TildeH1PM :=
  {x | ∀ N : DivPoset, x.coord N ∈ cmShimuraY1PM D N.val}

@[simp]
theorem mem_cmTildeH1PM_iff {D : ℤ} {x : TildeH1PM} :
    x ∈ cmTildeH1PM D ↔ ∀ N : DivPoset, x.coord N ∈ cmShimuraY1PM D N.val := Iff.rfl

/-- The inverse limit subset `CM(D, H̃±) ⊆ H̃±`. -/
def cmTildeHPM (D : ℤ) : Set TildeHPM :=
  {x | ∀ N : DivPoset, x.coord N ∈ cmShimuraYPM D N.val}

@[simp]
theorem mem_cmTildeHPM_iff {D : ℤ} {x : TildeHPM} :
    x ∈ cmTildeHPM D ↔ ∀ N : DivPoset, x.coord N ∈ cmShimuraYPM D N.val := Iff.rfl

/-- All CM points in `Y₁(N)±` primitive modulo `N` (across all discriminants). -/
def allCMShimuraY1PM (N : ℕ) : Set (ShimuraCurveY1PM N) :=
  halfPlaneMk (CongruenceSubgroup.Gamma1 N) '' {τ | IsPrimitiveMod τ N}

@[simp]
theorem mem_allCMShimuraY1PM_iff {N : ℕ} {x : ShimuraCurveY1PM N} :
    x ∈ allCMShimuraY1PM N ↔ ∃ τ, IsPrimitiveMod τ N ∧ halfPlaneMk (Gamma1 N) τ = x := Iff.rfl

/-- All CM points in `Y(N)±` primitive modulo `N` (across all discriminants). -/
def allCMShimuraYPM (N : ℕ) : Set (ShimuraCurveYPM N) :=
  halfPlaneMk (CongruenceSubgroup.Gamma N) '' {τ | IsPrimitiveMod τ N}

@[simp]
theorem mem_allCMShimuraYPM_iff {N : ℕ} {x : ShimuraCurveYPM N} :
    x ∈ allCMShimuraYPM N ↔ ∃ τ, IsPrimitiveMod τ N ∧ halfPlaneMk (Gamma N) τ = x := Iff.rfl

/-- Inverse limit `CM₁± ⊆ H̃₁±` of all CM points primitive modulo `N`. -/
def cm1PM : Set TildeH1PM :=
  {x | ∀ N : DivPoset, x.coord N ∈ allCMShimuraY1PM N.val}

@[simp]
theorem mem_cm1PM_iff {x : TildeH1PM} :
    x ∈ cm1PM ↔ ∀ N : DivPoset, x.coord N ∈ allCMShimuraY1PM N.val := Iff.rfl

/-- Inverse limit `CM± ⊆ H̃±` of all CM points primitive modulo `N`. -/
def cmPM : Set TildeHPM :=
  {x | ∀ N : DivPoset, x.coord N ∈ allCMShimuraYPM N.val}

@[simp]
theorem mem_cmPM_iff {x : TildeHPM} :
    x ∈ cmPM ↔ ∀ N : DivPoset, x.coord N ∈ allCMShimuraYPM N.val := Iff.rfl

/-! ### Imaginary Quadratic Subfield and Compatible Radical Towers in `ℂ` -/

/-- The imaginary quadratic field `K = ℚ(√D) ⊆ ℂ` attached to a negative discriminant `D`. -/
def imagQuadField (D : ℤ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({sqrtDiscr D} : Set ℂ)

theorem imagQuadField_def (D : ℤ) :
    imagQuadField D = IntermediateField.adjoin ℚ ({sqrtDiscr D} : Set ℂ) := (rfl)

theorem sqrtDiscr_mem_imagQuadField (D : ℤ) : sqrtDiscr D ∈ imagQuadField D :=
  IntermediateField.mem_adjoin_simple_self ℚ (sqrtDiscr D)

/-- Canonical primitive `N`-th root of unity `ζ_N = exp(2πi / N) ∈ ℂ`, forming a division-coherent
system `ζ_M^{M/N} = ζ_N` across `N ∣ M` (`N ≠ 0`, `M ≠ 0`). -/
def zetaN (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

theorem zetaN_def (N : ℕ) :
    zetaN N = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) := (rfl)

theorem isPrimitiveRoot_zetaN {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (zetaN N) N :=
  Complex.isPrimitiveRoot_exp N hN

theorem zetaN_pow_div {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) (hdvd : N ∣ M) :
    zetaN M ^ (M / N) = zetaN N := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : k ≠ 0 := right_ne_zero_of_mul hM
  rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hN), zetaN, zetaN, ← Complex.exp_nat_mul]
  congr 1
  have hNk : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  push_cast
  field_simp [hNk, hkC]

/-- Canonical `N`-th root `t^{1/N} = exp((log t) / N) ∈ ℂ`, forming a division-coherent system
`(t^{1/M})^{M/N} = t^{1/N}` across `N ∣ M` (`N ≠ 0`, `M ≠ 0`). -/
def radRoot (t : ℂ) (N : ℕ) : ℂ :=
  Complex.exp (Complex.log t / (N : ℂ))

theorem radRoot_def (t : ℂ) (N : ℕ) :
    radRoot t N = Complex.exp (Complex.log t / (N : ℂ)) := (rfl)

theorem radRoot_pow {t : ℂ} (ht : t ≠ 0) {N : ℕ} (hN : N ≠ 0) :
    radRoot t N ^ N = t := by
  rw [radRoot, ← Complex.exp_nat_mul]
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [mul_div_cancel₀ _ hNC, Complex.exp_log ht]

@[simp]
theorem radRoot_one {t : ℂ} (ht : t ≠ 0) : radRoot t 1 = t := by
  simpa using radRoot_pow ht one_ne_zero

theorem radRoot_pow_div (t : ℂ) {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) (hdvd : N ∣ M) :
    radRoot t M ^ (M / N) = radRoot t N := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : k ≠ 0 := right_ne_zero_of_mul hM
  rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hN), radRoot, radRoot, ← Complex.exp_nat_mul]
  congr 1
  have hNk : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  push_cast
  field_simp [hNk, hkC]

end Papers.arxiv_2505_09163
