module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Girstmair, "Hecke's inverse cotangent
   numbers", arXiv:2503.01349, https://arxiv.org/abs/2503.01349, DOI:
   https://doi.org/10.1007/s00605-026-02178-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01349.BernoulliExpansion
public import Papers.arxiv_2503_01349.SpectralTheoremTwo

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Factors
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-!
# Odd Dirichlet Characters, Gauss Sums, and Bernoulli Numbers for `n = 15, r = 3`

Formalization of the Section 6 composite-modulus example ($n = 15, r = 3$) of Kurt Girstmair's
*"Hecke's inverse cotangent numbers"* (`arXiv:2503.01349`, `main.tex`:834–852):
the four primitive characters $\chi_{1,3}, \chi_{2,5}, \chi_{3,5}, \chi_{4,15}$, enumeration of
$\mathcal{X}^{(3)}$ modulo $15$, Gauss sums $\tau(\chi)$, generalized Bernoulli numbers
$B_{3,\chi}$, specialization of Theorem 2 (`invCotangentNum_one_eq_sum_parityChars`) to
$\widehat{\mathrm{ct}}_1^{(3)}$ at $n = 15$, trigonometric reduction to $\sin(\pi k / 15)$, and
$\mathbb{Q}$-linear dependence.

## Main declarations

* `Papers.«arxiv-2503.01349».chi13`, `Papers.«arxiv-2503.01349».chi25`,
  `Papers.«arxiv-2503.01349».chi35`, `Papers.«arxiv-2503.01349».chi415`: primitive odd characters
  of conductors $3, 5, 5, 15$.
* `Papers.«arxiv-2503.01349».chi1Mod15`, `Papers.«arxiv-2503.01349».chi2Mod15`,
  `Papers.«arxiv-2503.01349».chi3Mod15`, `Papers.«arxiv-2503.01349».chi4Mod15`,
  `Papers.«arxiv-2503.01349».parityChars_15_3_eq`: the four odd characters modulo $15$.
* `Papers.«arxiv-2503.01349».charGaussSum_chi13`, `Papers.«arxiv-2503.01349».charGaussSum_chi25`,
  `Papers.«arxiv-2503.01349».charGaussSum_chi35`, `Papers.«arxiv-2503.01349».charGaussSum_chi415`:
  explicit Gauss sums.
* `Papers.«arxiv-2503.01349».generalizedBernoulli_chi13_three`,
  `Papers.«arxiv-2503.01349».generalizedBernoulli_chi25_three`,
  `Papers.«arxiv-2503.01349».generalizedBernoulli_chi35_three`,
  `Papers.«arxiv-2503.01349».generalizedBernoulli_chi415_three`: generalized Bernoulli numbers.
* `Papers.«arxiv-2503.01349».invCotangentNum_15_3_eq_charSum`,
  `Papers.«arxiv-2503.01349».invCotangentNum_15_3_eq_sin`,
  `Papers.«arxiv-2503.01349».not_linearIndependent_example_15_3_sin`: primitive-character and
  trigonometric formulas for $\widehat{\mathrm{ct}}_1^{(3)}$ at $n = 15$, and $\mathbb{Q}$-linear
  dependence of the seven sine terms.

## Source correspondence

* `main.tex` (`arXiv:2503.01349`, lines 834–852).
-/

public section

open Complex Finset

namespace Papers.arxiv_2503_01349

/-! ### Primitive Characters of Conductors 3, 5, and 15 -/

private def discreteLog3 (a : ZMod 3) : ℕ := if a.val = 1 then 0 else 1
private lemma discreteLog3_mul (u v : (ZMod 3)ˣ) :
    discreteLog3 ((u * v : (ZMod 3)ˣ) : ZMod 3) =
      (discreteLog3 (u : ZMod 3) + discreteLog3 (v : ZMod 3)) % 2 := by revert u v; decide

private noncomputable def unitNegOne : ℂˣ := Units.mk0 (-1 : ℂ) (by norm_num)
private lemma unitNegOne_sq : unitNegOne ^ 2 = 1 := by ext; norm_num [unitNegOne]

private noncomputable def chi13UnitHom : (ZMod 3)ˣ →* ℂˣ where
  toFun u := unitNegOne ^ discreteLog3 (u : ZMod 3)
  map_one' := by have h1 : (1 : ZMod 3).val = 1 := rfl; simp [discreteLog3, h1]
  map_mul' u v := by
    rw [discreteLog3_mul, ← pow_add]
    conv_rhs => rw [← Nat.div_add_mod (discreteLog3 u + discreteLog3 v) 2]
    rw [pow_add, pow_mul, unitNegOne_sq, one_pow, one_mul]

/-- The unique primitive odd Dirichlet character modulo $3$, satisfying $\chi_{1,3}(2) = -1$. -/
noncomputable def chi13 : DirichletCharacter ℂ 3 := MulChar.ofUnitHom chi13UnitHom

private def discreteLog5 (a : ZMod 5) : ℕ :=
  match a.val with | 1 => 0 | 2 => 1 | 4 => 2 | _ => 3
private lemma discreteLog5_mul (u v : (ZMod 5)ˣ) :
    discreteLog5 ((u * v : (ZMod 5)ˣ) : ZMod 5) =
      (discreteLog5 (u : ZMod 5) + discreteLog5 (v : ZMod 5)) % 4 := by revert u v; decide

private noncomputable def unitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
private lemma unitI_pow_four : unitI ^ 4 = 1 := by ext; simp [unitI]

private noncomputable def chi25UnitHom : (ZMod 5)ˣ →* ℂˣ where
  toFun u := unitI ^ discreteLog5 (u : ZMod 5)
  map_one' := by have h1 : (1 : ZMod 5).val = 1 := rfl; simp [discreteLog5, h1]
  map_mul' u v := by
    rw [discreteLog5_mul, ← pow_add]
    conv_rhs => rw [← Nat.div_add_mod (discreteLog5 u + discreteLog5 v) 4]
    rw [pow_add, pow_mul, unitI_pow_four, one_pow, one_mul]

/-- The primitive odd Dirichlet character modulo $5$ determined by $\chi_{2,5}(2) = i$. -/
noncomputable def chi25 : DirichletCharacter ℂ 5 := MulChar.ofUnitHom chi25UnitHom

/-- The conjugate primitive odd Dirichlet character $\chi_{3,5} = \overline{\chi_{2,5}}$
modulo $5$. -/
noncomputable def chi35 : DirichletCharacter ℂ 5 := chi25⁻¹
theorem chi35_eq_inv : chi35 = chi25⁻¹ := by rw [chi35]

/-- The primitive odd Dirichlet character modulo $15$ satisfying $\chi_{4,15}(2) = 1$ and
$\chi_{4,15}(-1) = -1$. -/
noncomputable def chi415 : DirichletCharacter ℂ 15 :=
  DirichletCharacter.changeLevel (by decide : 3 ∣ 15) chi13 *
    DirichletCharacter.changeLevel (by decide : 5 ∣ 15) (chi25 ^ 2)
theorem chi415_def :
    chi415 = DirichletCharacter.changeLevel (by decide : 3 ∣ 15) chi13 *
      DirichletCharacter.changeLevel (by decide : 5 ∣ 15) (chi25 ^ 2) := by rw [chi415]

/-! ### Values, Inverses, Conductors, and Primitivity -/

private lemma mulChar_sq_apply {R : Type*} [CommMonoid R] (χ : MulChar R ℂ) (x : R) :
    (χ ^ 2) x = (χ x) ^ 2 := by rw [sq, MulChar.mul_apply, sq]

private lemma conductor_eq_prime_of_ne_one {p : ℕ} [NeZero p] (hp : p.Prime)
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) : χ.conductor = p :=
  ((Nat.dvd_prime hp).mp χ.conductor_dvd_level).resolve_left fun h1 ↦
    hχ (χ.eq_one_iff_conductor_eq_one.mpr h1)

@[simp] theorem chi13_apply_zero : chi13 0 = 0 := DirichletCharacter.map_zero' chi13 (by decide)
@[simp] theorem chi13_apply_one : chi13 1 = 1 := map_one chi13
@[simp] theorem chi13_apply_two : chi13 2 = -1 := by
  let u2 : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩
  change chi13 (u2 : ZMod 3) = -1; rw [chi13, MulChar.ofUnitHom_coe]
  have hv : (u2 : ZMod 3).val = 2 := rfl; simp [chi13UnitHom, discreteLog3, hv, unitNegOne]
@[simp] theorem chi13_apply_neg_one : chi13 (-1) = -1 := by
  rw [show (-1 : ZMod 3) = 2 by decide, chi13_apply_two]
theorem chi13_apply_five : chi13 5 = -1 := by rw [show (5 : ZMod 3) = 2 by decide, chi13_apply_two]

theorem chi13_inv : chi13⁻¹ = chi13 := by
  refine DFunLike.ext _ _ fun x ↦ ?_; rw [MulChar.inv_apply_eq_inv']; fin_cases x
  · change (chi13 0)⁻¹ = chi13 0; rw [chi13_apply_zero, inv_zero]
  · change (chi13 1)⁻¹ = chi13 1; rw [chi13_apply_one, inv_one]
  · change (chi13 2)⁻¹ = chi13 2; rw [chi13_apply_two]; norm_num

theorem chi13_conductor : chi13.conductor = 3 := by
  refine conductor_eq_prime_of_ne_one (by decide) fun h1 ↦ ?_
  let u2 : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩
  have h2 : chi13 (u2 : ZMod 3) = 1 := by rw [h1]; exact MulChar.one_apply u2.isUnit
  change chi13 2 = 1 at h2; rw [chi13_apply_two] at h2; norm_num at h2
theorem chi13_isPrimitive : chi13.IsPrimitive :=
  (DirichletCharacter.isPrimitive_def chi13).mpr chi13_conductor

private lemma chi25_unit (u : (ZMod 5)ˣ) (k : ℕ) (hv : (u : ZMod 5).val = k := by rfl) :
    chi25 u = Complex.I ^ (match k with | 1 => 0 | 2 => 1 | 4 => 2 | _ => 3) := by
  rw [chi25, MulChar.ofUnitHom_coe]; simp [chi25UnitHom, discreteLog5, hv, unitI]

@[simp] theorem chi25_apply_zero : chi25 0 = 0 := DirichletCharacter.map_zero' chi25 (by decide)
@[simp] theorem chi25_apply_one : chi25 1 = 1 := map_one chi25
@[simp] theorem chi25_apply_two : chi25 2 = Complex.I := by
  simpa using chi25_unit ⟨2, 3, by decide, by decide⟩ 2
@[simp] theorem chi25_apply_three : chi25 3 = -Complex.I := by
  simpa [pow_three] using chi25_unit ⟨3, 2, by decide, by decide⟩ 3
@[simp] theorem chi25_apply_four : chi25 4 = -1 := by
  simpa using chi25_unit ⟨4, 4, by decide, by decide⟩ 4
@[simp] theorem chi25_apply_neg_one : chi25 (-1) = -1 := by
  rw [show (-1 : ZMod 5) = 4 by decide, chi25_apply_four]

theorem chi25_conductor : chi25.conductor = 5 := by
  refine conductor_eq_prime_of_ne_one (by decide) fun h1 ↦ ?_
  let u2 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  have h2 : chi25 (u2 : ZMod 5) = 1 := by rw [h1]; exact MulChar.one_apply u2.isUnit
  change chi25 2 = 1 at h2; rw [chi25_apply_two] at h2
  have him := congrArg Complex.im h2; norm_num at him
theorem chi25_isPrimitive : chi25.IsPrimitive :=
  (DirichletCharacter.isPrimitive_def chi25).mpr chi25_conductor

@[simp] theorem chi35_apply_zero : chi35 0 = 0 := by
  rw [chi35_eq_inv, MulChar.inv_apply_eq_inv', chi25_apply_zero, inv_zero]
@[simp] theorem chi35_apply_one : chi35 1 = 1 := map_one chi35
@[simp] theorem chi35_apply_two : chi35 2 = -Complex.I := by
  rw [chi35_eq_inv, MulChar.inv_apply_eq_inv', chi25_apply_two, inv_I]
@[simp] theorem chi35_apply_three : chi35 3 = Complex.I := by
  rw [chi35_eq_inv, MulChar.inv_apply_eq_inv', chi25_apply_three, inv_neg, inv_I, neg_neg]
@[simp] theorem chi35_apply_four : chi35 4 = -1 := by
  rw [chi35_eq_inv, MulChar.inv_apply_eq_inv', chi25_apply_four]; norm_num
@[simp] theorem chi35_apply_neg_one : chi35 (-1) = -1 := by
  rw [show (-1 : ZMod 5) = 4 by decide, chi35_apply_four]
theorem chi35_inv : chi35⁻¹ = chi25 := by rw [chi35_eq_inv, inv_inv]
theorem chi35_conductor : chi35.conductor = 5 := by
  rw [chi35_eq_inv, DirichletCharacter.conductor_inv, chi25_conductor]
theorem chi35_isPrimitive : chi35.IsPrimitive := chi25_isPrimitive.inv

private lemma chi25_sq_inv : (chi25 ^ 2)⁻¹ = chi25 ^ 2 := by
  refine DFunLike.ext _ _ fun x ↦ ?_; rw [MulChar.inv_apply_eq_inv', mulChar_sq_apply]; fin_cases x
  · change ((chi25 0) ^ 2)⁻¹ = (chi25 0) ^ 2; rw [chi25_apply_zero]; norm_num
  · change ((chi25 1) ^ 2)⁻¹ = (chi25 1) ^ 2; rw [chi25_apply_one]; norm_num
  · change ((chi25 2) ^ 2)⁻¹ = (chi25 2) ^ 2; rw [chi25_apply_two]; norm_num
  · change ((chi25 3) ^ 2)⁻¹ = (chi25 3) ^ 2; rw [chi25_apply_three]; norm_num
  · change ((chi25 4) ^ 2)⁻¹ = (chi25 4) ^ 2; rw [chi25_apply_four]; norm_num

private lemma chi25_sq_conductor : (chi25 ^ 2).conductor = 5 := by
  refine conductor_eq_prime_of_ne_one (by decide) fun h1 ↦ ?_
  let u2 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  have h2 : (chi25 ^ 2) (u2 : ZMod 5) = 1 := by rw [h1]; exact MulChar.one_apply u2.isUnit
  change (chi25 ^ 2) 2 = 1 at h2; rw [mulChar_sq_apply, chi25_apply_two] at h2; norm_num at h2

/-! ### Properties of `chi415` and the Four Odd Characters Modulo 15 -/

private lemma chi415_apply_nat_of_coprime {m : ℕ} (hm : m.Coprime 15) :
    chi415 m = chi13 m * (chi25 m) ^ 2 := by
  rw [chi415_def, MulChar.mul_apply, DirichletCharacter.changeLevel_natCast_of_coprime _ _ hm,
    DirichletCharacter.changeLevel_natCast_of_coprime _ _ hm, mulChar_sq_apply]

@[simp] theorem chi415_apply_two : chi415 2 = 1 := by
  have h := chi415_apply_nat_of_coprime (m := 2) (by decide)
  norm_num [chi13_apply_two, chi25_apply_two] at h ⊢; exact h
@[simp] theorem chi415_apply_neg_one : chi415 (-1) = -1 := by
  rw [chi415_def, MulChar.mul_apply, DirichletCharacter.changeLevel_apply_neg_one,
    DirichletCharacter.changeLevel_apply_neg_one, mulChar_sq_apply,
    chi13_apply_neg_one, chi25_apply_neg_one]; norm_num
theorem chi415_inv : chi415⁻¹ = chi415 := by
  rw [chi415_def, mul_inv, ← map_inv, ← map_inv, chi13_inv, chi25_sq_inv]
theorem chi415_conductor : chi415.conductor = 15 := by
  have h1 : (DirichletCharacter.changeLevel (by decide : 3 ∣ 15) chi13).conductor = 3 := by
    rw [DirichletCharacter.conductor_changeLevel, chi13_conductor]
  have h2 : (DirichletCharacter.changeLevel (by decide : 5 ∣ 15) (chi25 ^ 2)).conductor = 5 := by
    rw [DirichletCharacter.conductor_changeLevel, chi25_sq_conductor]
  rw [chi415_def, DirichletCharacter.conductor_mul_of_coprime (by rw [h1, h2]; decide), h1, h2]
theorem chi415_isPrimitive : chi415.IsPrimitive :=
  (DirichletCharacter.isPrimitive_def chi415).mpr chi415_conductor

/-- The odd character $\chi_1 \bmod 15$ of conductor $3$ induced by $\chi_{1,3}$. -/
noncomputable def chi1Mod15 : DirichletCharacter ℂ 15 :=
  DirichletCharacter.changeLevel (by decide : 3 ∣ 15) chi13
/-- The odd character $\chi_2 \bmod 15$ of conductor $5$ induced by $\chi_{2,5}$. -/
noncomputable def chi2Mod15 : DirichletCharacter ℂ 15 :=
  DirichletCharacter.changeLevel (by decide : 5 ∣ 15) chi25
/-- The odd character $\chi_3 \bmod 15$ of conductor $5$ induced by $\chi_{3,5}$. -/
noncomputable def chi3Mod15 : DirichletCharacter ℂ 15 :=
  DirichletCharacter.changeLevel (by decide : 5 ∣ 15) chi35
/-- The primitive odd character $\chi_4 \bmod 15$ of conductor $15$, equal to $\chi_{4,15}$. -/
noncomputable def chi4Mod15 : DirichletCharacter ℂ 15 := chi415

theorem chi1Mod15_def : chi1Mod15 = DirichletCharacter.changeLevel (by decide : 3 ∣ 15) chi13 := by
  rw [chi1Mod15]
theorem chi2Mod15_def : chi2Mod15 = DirichletCharacter.changeLevel (by decide : 5 ∣ 15) chi25 := by
  rw [chi2Mod15]
theorem chi3Mod15_def : chi3Mod15 = DirichletCharacter.changeLevel (by decide : 5 ∣ 15) chi35 := by
  rw [chi3Mod15]
theorem chi4Mod15_def : chi4Mod15 = chi415 := by rw [chi4Mod15]

theorem chi1Mod15_conductor : chi1Mod15.conductor = 3 := by
  rw [chi1Mod15_def, DirichletCharacter.conductor_changeLevel, chi13_conductor]
theorem chi2Mod15_conductor : chi2Mod15.conductor = 5 := by
  rw [chi2Mod15_def, DirichletCharacter.conductor_changeLevel, chi25_conductor]
theorem chi3Mod15_conductor : chi3Mod15.conductor = 5 := by
  rw [chi3Mod15_def, DirichletCharacter.conductor_changeLevel, chi35_conductor]
theorem chi4Mod15_conductor : chi4Mod15.conductor = 15 := by rw [chi4Mod15_def, chi415_conductor]

theorem chi1Mod15_inv : chi1Mod15⁻¹ = chi1Mod15 := by rw [chi1Mod15_def, ← map_inv, chi13_inv]
theorem chi2Mod15_inv : chi2Mod15⁻¹ = chi3Mod15 := by
  rw [chi2Mod15_def, chi3Mod15_def, ← map_inv, ← chi35_eq_inv]
theorem chi3Mod15_inv : chi3Mod15⁻¹ = chi2Mod15 := by rw [← chi2Mod15_inv, inv_inv]
theorem chi4Mod15_inv : chi4Mod15⁻¹ = chi4Mod15 := by rw [chi4Mod15_def, chi415_inv]

@[simp] theorem chi1Mod15_apply_two : chi1Mod15 2 = -1 := by
  simpa [chi1Mod15_def] using
    DirichletCharacter.changeLevel_natCast_of_coprime (by decide : 3 ∣ 15) chi13 (m := 2)
      (by decide)
@[simp] theorem chi2Mod15_apply_two : chi2Mod15 2 = Complex.I := by
  simpa [chi2Mod15_def] using
    DirichletCharacter.changeLevel_natCast_of_coprime (by decide : 5 ∣ 15) chi25 (m := 2)
      (by decide)
@[simp] theorem chi3Mod15_apply_two : chi3Mod15 2 = -Complex.I := by
  simpa [chi3Mod15_def] using
    DirichletCharacter.changeLevel_natCast_of_coprime (by decide : 5 ∣ 15) chi35 (m := 2)
      (by decide)
@[simp] theorem chi4Mod15_apply_two : chi4Mod15 2 = 1 := by rw [chi4Mod15_def, chi415_apply_two]

@[simp] theorem chi1Mod15_apply_neg_one : chi1Mod15 (-1) = -1 := by
  rw [chi1Mod15_def, DirichletCharacter.changeLevel_apply_neg_one, chi13_apply_neg_one]
@[simp] theorem chi2Mod15_apply_neg_one : chi2Mod15 (-1) = -1 := by
  rw [chi2Mod15_def, DirichletCharacter.changeLevel_apply_neg_one, chi25_apply_neg_one]
@[simp] theorem chi3Mod15_apply_neg_one : chi3Mod15 (-1) = -1 := by
  rw [chi3Mod15_def, DirichletCharacter.changeLevel_apply_neg_one, chi35_apply_neg_one]
@[simp] theorem chi4Mod15_apply_neg_one : chi4Mod15 (-1) = -1 := by
  rw [chi4Mod15_def, chi415_apply_neg_one]

private lemma ne_of_re {χ ψ : DirichletCharacter ℂ 15} (h : (χ 2).re ≠ (ψ 2).re) : χ ≠ ψ :=
  fun e ↦ h (congrArg (fun φ : DirichletCharacter ℂ 15 ↦ (φ 2).re) e)
private lemma ne_of_im {χ ψ : DirichletCharacter ℂ 15} (h : (χ 2).im ≠ (ψ 2).im) : χ ≠ ψ :=
  fun e ↦ h (congrArg (fun φ : DirichletCharacter ℂ 15 ↦ (φ 2).im) e)

theorem chi1Mod15_ne_chi2Mod15 : chi1Mod15 ≠ chi2Mod15 := ne_of_re (by norm_num)
theorem chi1Mod15_ne_chi3Mod15 : chi1Mod15 ≠ chi3Mod15 := ne_of_re (by norm_num)
theorem chi1Mod15_ne_chi4Mod15 : chi1Mod15 ≠ chi4Mod15 := ne_of_re (by norm_num)
theorem chi2Mod15_ne_chi3Mod15 : chi2Mod15 ≠ chi3Mod15 := ne_of_im (by norm_num)
theorem chi2Mod15_ne_chi4Mod15 : chi2Mod15 ≠ chi4Mod15 := ne_of_im (by norm_num)
theorem chi3Mod15_ne_chi4Mod15 : chi3Mod15 ≠ chi4Mod15 := ne_of_im (by norm_num)

/-- Enumeration of $\mathcal{X}^{(3)} = \{\chi \bmod 15 : \chi(-1) = -1\}$ as the four odd
characters $\chi_1, \chi_2, \chi_3, \chi_4$ modulo $15$. -/
theorem parityChars_15_3_eq :
    parityChars 15 3 = {chi1Mod15, chi2Mod15, chi3Mod15, chi4Mod15} := by
  let S : Finset (DirichletCharacter ℂ 15) := {chi1Mod15, chi2Mod15, chi3Mod15, chi4Mod15}
  have hsub : S ⊆ parityChars 15 3 := by
    intro χ hχ; rw [mem_parityChars_iff]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hχ
    rcases hχ with rfl | rfl | rfl | rfl <;> norm_num
  have hcardS : S.card = 4 := by
    simp [S, chi1Mod15_ne_chi2Mod15, chi1Mod15_ne_chi3Mod15, chi1Mod15_ne_chi4Mod15,
      chi2Mod15_ne_chi3Mod15, chi2Mod15_ne_chi4Mod15, chi3Mod15_ne_chi4Mod15]
  have hcardP : (parityChars 15 3).card = 4 := by
    rw [card_parityChars (by decide : 3 ≤ 15) 3]; decide
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private lemma apply_primitiveCharacter_of_changeLevel {n m : ℕ} [NeZero n] [NeZero m]
    {χ : DirichletCharacter ℂ n} (hm_eq : χ.conductor = m) (hm : m ∣ n)
    {ψ : DirichletCharacter ℂ m} (hψ : DirichletCharacter.changeLevel hm ψ = χ)
    (F : ∀ {k : ℕ} [NeZero k], DirichletCharacter ℂ k → ℂ) :
    (have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
     F χ.primitiveCharacter) = F ψ := by
  subst hm_eq
  rw [DirichletCharacter.changeLevel_injective hm (χ.changeLevel_primitiveCharacter.trans hψ.symm)]

private lemma charGaussSum_changeLevel_of_isPrimitive {n m : ℕ} [NeZero n] [NeZero m]
    (hm : m ∣ n) {ψ : DirichletCharacter ℂ m} (hψ : ψ.IsPrimitive) :
    charGaussSum (DirichletCharacter.changeLevel hm ψ) = charGaussSum ψ := by
  have hcond : (DirichletCharacter.changeLevel hm ψ).conductor = m := by
    rw [DirichletCharacter.conductor_changeLevel, (DirichletCharacter.isPrimitive_def ψ).mp hψ]
  rw [charGaussSum_def, charGaussSum_def,
    apply_primitiveCharacter_of_changeLevel hcond hm rfl
      (fun φ ↦ gaussSum φ (ZMod.stdAddChar.mulShift (-1))),
    apply_primitiveCharacter_of_changeLevel ((DirichletCharacter.isPrimitive_def ψ).mp hψ)
      (dvd_refl m) (DirichletCharacter.changeLevel_self (χ := ψ))
      (fun φ ↦ gaussSum φ (ZMod.stdAddChar.mulShift (-1)))]

theorem charGaussSum_chi1Mod15 : charGaussSum chi1Mod15 = charGaussSum chi13 := by
  rw [chi1Mod15_def]; exact charGaussSum_changeLevel_of_isPrimitive (by decide) chi13_isPrimitive
theorem charGaussSum_chi2Mod15 : charGaussSum chi2Mod15 = charGaussSum chi25 := by
  rw [chi2Mod15_def]; exact charGaussSum_changeLevel_of_isPrimitive (by decide) chi25_isPrimitive
theorem charGaussSum_chi3Mod15 : charGaussSum chi3Mod15 = charGaussSum chi35 := by
  rw [chi3Mod15_def]; exact charGaussSum_changeLevel_of_isPrimitive (by decide) chi35_isPrimitive
theorem charGaussSum_chi4Mod15 : charGaussSum chi4Mod15 = charGaussSum chi415 := by
  rw [chi4Mod15_def]

theorem charGeneralizedBernoulli_chi1Mod15 :
    charGeneralizedBernoulli chi1Mod15 3 = chi13.generalizedBernoulli 3 := by
  rw [charGeneralizedBernoulli_def]
  exact apply_primitiveCharacter_of_changeLevel chi1Mod15_conductor (by decide)
    chi1Mod15_def.symm (fun φ ↦ φ.generalizedBernoulli 3)
theorem charGeneralizedBernoulli_chi2Mod15 :
    charGeneralizedBernoulli chi2Mod15 3 = chi25.generalizedBernoulli 3 := by
  rw [charGeneralizedBernoulli_def]
  exact apply_primitiveCharacter_of_changeLevel chi2Mod15_conductor (by decide)
    chi2Mod15_def.symm (fun φ ↦ φ.generalizedBernoulli 3)
theorem charGeneralizedBernoulli_chi3Mod15 :
    charGeneralizedBernoulli chi3Mod15 3 = chi35.generalizedBernoulli 3 := by
  rw [charGeneralizedBernoulli_def]
  exact apply_primitiveCharacter_of_changeLevel chi3Mod15_conductor (by decide)
    chi3Mod15_def.symm (fun φ ↦ φ.generalizedBernoulli 3)
theorem charGeneralizedBernoulli_chi4Mod15 :
    charGeneralizedBernoulli chi4Mod15 3 = chi415.generalizedBernoulli 3 := by
  rw [charGeneralizedBernoulli_def]
  exact apply_primitiveCharacter_of_changeLevel chi4Mod15_conductor (dvd_refl 15)
    (by rw [chi4Mod15_def, DirichletCharacter.changeLevel_self]) (fun φ ↦ φ.generalizedBernoulli 3)

/-! ### Explicit Gauss Sum Evaluations -/

private lemma charGaussSum_eq_sum_Icc_of_isPrimitive {f : ℕ} [NeZero f]
    {ψ : DirichletCharacter ℂ f} (hψ : ψ.IsPrimitive) :
    charGaussSum ψ = ∑ j ∈ Finset.Icc 1 f, ψ (j : ZMod f) * (zetaCyc f) ^ (-(j : ℤ)) := by
  rw [charGaussSum_eq_sum_Icc]
  exact apply_primitiveCharacter_of_changeLevel
    ((DirichletCharacter.isPrimitive_def ψ).mp hψ) (dvd_refl f)
    (DirichletCharacter.changeLevel_self (χ := ψ))
    (fun {k} _ φ ↦ ∑ j ∈ Finset.Icc 1 k, φ (j : ZMod k) * (zetaCyc k) ^ (-(j : ℤ)))

/-- Explicit Gauss sum $\tau(\chi_{1,3}) = -s_{1,3}$. -/
theorem charGaussSum_chi13 : charGaussSum chi13 = -sinRoot 3 1 := by
  rw [charGaussSum_eq_sum_Icc_of_isPrimitive chi13_isPrimitive,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 + 1),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 1 + 1), Finset.Icc_self, Finset.sum_singleton]
  have hz2 : (zetaCyc 3) ^ (-2 : ℤ) = (zetaCyc 3) ^ (1 : ℤ) :=
    zetaCyc_zpow_congr (by decide : 0 < 3) (by decide : (-2 : ℤ) ≡ 1 [ZMOD 3])
  simp only [Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat, chi13_apply_one, chi13_apply_two,
    show (3 : ZMod 3) = 0 by decide, chi13_apply_zero, hz2, sinRoot_def]; ring

private lemma charGaussSum_mod5_of_isPrimitive {ψ : DirichletCharacter ℂ 5} (hψ : ψ.IsPrimitive)
    (h1 : ψ 1 = 1) (h4 : ψ 4 = -1) (h0 : ψ 0 = 0) :
    charGaussSum ψ =
      -sinRoot 5 1 + (ψ 3 * (zetaCyc 5) ^ (2 : ℤ) + ψ 2 * (zetaCyc 5) ^ (-2 : ℤ)) := by
  rw [charGaussSum_eq_sum_Icc_of_isPrimitive hψ]
  iterate 4 rw [Finset.sum_Icc_succ_top (by omega)]
  rw [Finset.Icc_self, Finset.sum_singleton]
  have hz3 : (zetaCyc 5) ^ (-3 : ℤ) = (zetaCyc 5) ^ (2 : ℤ) :=
    zetaCyc_zpow_congr (by decide : 0 < 5) (by decide : (-3 : ℤ) ≡ 2 [ZMOD 5])
  have hz4 : (zetaCyc 5) ^ (-4 : ℤ) = (zetaCyc 5) ^ (1 : ℤ) :=
    zetaCyc_zpow_congr (by decide : 0 < 5) (by decide : (-4 : ℤ) ≡ 1 [ZMOD 5])
  simp only [Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat, h1, h4, show (5 : ZMod 5) = 0 by decide,
    h0, hz3, hz4, sinRoot_def]; ring

/-- Explicit Gauss sum $\tau(\chi_{2,5}) = -s_{1,5} - i s_{2,5}$. -/
theorem charGaussSum_chi25 : charGaussSum chi25 = -sinRoot 5 1 - Complex.I * sinRoot 5 2 := by
  rw [charGaussSum_mod5_of_isPrimitive chi25_isPrimitive chi25_apply_one chi25_apply_four
    chi25_apply_zero, chi25_apply_two, chi25_apply_three, sinRoot_def 5 2]; ring

/-- Explicit Gauss sum $\tau(\chi_{3,5}) = -s_{1,5} + i s_{2,5}$. -/
theorem charGaussSum_chi35 : charGaussSum chi35 = -sinRoot 5 1 + Complex.I * sinRoot 5 2 := by
  rw [charGaussSum_mod5_of_isPrimitive chi35_isPrimitive chi35_apply_one chi35_apply_four
    chi35_apply_zero, chi35_apply_two, chi35_apply_three, sinRoot_def 5 2]; ring

private lemma chi415_nonunit (j : ℕ) (hj : ¬ IsCoprime (j : ℤ) 15 := by decide) :
    chi415 (j : ZMod 15) = 0 := by
  simpa using (DirichletCharacter.apply_eq_zero_iff chi415 (j : ℤ)).mpr hj

private lemma chi415_coprime_val (m a b : ℕ) (hm : m.Coprime 15 := by decide)
    (ha : (m : ZMod 3) = a := by decide) (hb : (m : ZMod 5) = b := by decide) :
    chi415 m = chi13 a * (chi25 b) ^ 2 := by
  rw [← ha, ← hb]; exact chi415_apply_nat_of_coprime hm

private lemma chi415_values_table :
    chi415 0 = 0 ∧ chi415 1 = 1 ∧ chi415 2 = 1 ∧ chi415 3 = 0 ∧ chi415 4 = 1 ∧
      chi415 5 = 0 ∧ chi415 6 = 0 ∧ chi415 7 = -1 ∧ chi415 8 = 1 ∧ chi415 9 = 0 ∧
      chi415 10 = 0 ∧ chi415 11 = -1 ∧ chi415 12 = 0 ∧ chi415 13 = -1 ∧
      chi415 14 = -1 ∧ chi415 15 = 0 :=
  ⟨DirichletCharacter.map_zero' chi415 (by decide), map_one chi415, chi415_apply_two,
    by simpa using chi415_nonunit 3, by simpa using chi415_coprime_val 4 1 4,
    by simpa using chi415_nonunit 5, by simpa using chi415_nonunit 6,
    by simpa using chi415_coprime_val 7 1 2, by simpa using chi415_coprime_val 8 2 3,
    by simpa using chi415_nonunit 9, by simpa using chi415_nonunit 10,
    by simpa using chi415_coprime_val 11 2 1, by simpa using chi415_nonunit 12,
    by simpa using chi415_coprime_val 13 1 3,
    by rw [show (14 : ZMod 15) = -1 by decide, chi415_apply_neg_one],
    by simpa using chi415_nonunit 15⟩

/-- Explicit Gauss sum $\tau(\chi_{4,15}) = -s_{1,15} - s_{2,15} - s_{4,15} + s_{7,15}$. -/
theorem charGaussSum_chi415 :
    charGaussSum chi415 = -sinRoot 15 1 - sinRoot 15 2 - sinRoot 15 4 + sinRoot 15 7 := by
  rw [charGaussSum_eq_sum_Icc_of_isPrimitive chi415_isPrimitive]
  rcases chi415_values_table with
    ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  iterate 14 rw [Finset.sum_Icc_succ_top (by omega)]
  rw [Finset.Icc_self, Finset.sum_singleton]
  have hz8 : (zetaCyc 15) ^ (-8 : ℤ) = (zetaCyc 15) ^ (7 : ℤ) :=
    zetaCyc_zpow_congr (by decide : 0 < 15) (by decide : (-8 : ℤ) ≡ 7 [ZMOD 15])
  have hz11 : (zetaCyc 15) ^ (-11 : ℤ) = (zetaCyc 15) ^ (4 : ℤ) :=
    zetaCyc_zpow_congr (by decide : 0 < 15) (by decide : (-11 : ℤ) ≡ 4 [ZMOD 15])
  have hz13 : (zetaCyc 15) ^ (-13 : ℤ) = (zetaCyc 15) ^ (2 : ℤ) :=
    zetaCyc_zpow_congr (by decide : 0 < 15) (by decide : (-13 : ℤ) ≡ 2 [ZMOD 15])
  have hz14 : (zetaCyc 15) ^ (-14 : ℤ) = (zetaCyc 15) ^ (1 : ℤ) :=
    zetaCyc_zpow_congr (by decide : 0 < 15) (by decide : (-14 : ℤ) ≡ 1 [ZMOD 15])
  simp only [Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    hz8, hz11, hz13, hz14, sinRoot_def]; ring

/-! ### Explicit Generalized Bernoulli Numbers -/

private lemma bernoulli_three_eval (x : ℚ) :
    (Polynomial.bernoulli 3).eval x = x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x := by
  norm_num [Polynomial.bernoulli_def, Finset.sum_range_succ, bernoulli, Nat.choose]; ring

private lemma generalizedBernoulli_three_eq_sum_range {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    χ.generalizedBernoulli 3 = (N : ℂ) ^ 2 *
      ∑ k ∈ Finset.range N, χ (k : ZMod N) *
        (((k : ℂ) / N) ^ 3 - (3 / 2 : ℂ) * ((k : ℂ) / N) ^ 2 + (1 / 2 : ℂ) * ((k : ℂ) / N)) := by
  rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval χ (by omega : 2 ≤ 3)]
  congr 1
  refine Finset.sum_bij (fun a _ ↦ a.val) (fun a _ ↦ Finset.mem_range.mpr a.val_lt)
    (fun a _ b _ h ↦ ZMod.val_injective N h)
    (fun k hk ↦ ⟨(k : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
    fun a _ ↦ ?_
  rw [ZMod.natCast_zmod_val, bernoulli_three_eval]
  simp only [map_add, map_sub, map_mul, map_pow, map_div₀, map_natCast, map_ofNat, map_one]

/-- Generalized Bernoulli number $B_{3,\chi_{1,3}} = 2/3$. -/
theorem generalizedBernoulli_chi13_three : chi13.generalizedBernoulli 3 = (2 / 3 : ℂ) := by
  rw [generalizedBernoulli_three_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, chi13_apply_zero, chi13_apply_one,
    chi13_apply_two]; norm_num

/-- Generalized Bernoulli number $B_{3,\chi_{2,5}} = (12 + 6i)/5$. -/
theorem generalizedBernoulli_chi25_three :
    chi25.generalizedBernoulli 3 = (12 + 6 * Complex.I) / 5 := by
  rw [generalizedBernoulli_three_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, chi25_apply_zero, chi25_apply_one,
    chi25_apply_two, chi25_apply_three, chi25_apply_four]; ring

/-- Generalized Bernoulli number $B_{3,\chi_{3,5}} = (12 - 6i)/5$. -/
theorem generalizedBernoulli_chi35_three :
    chi35.generalizedBernoulli 3 = (12 - 6 * Complex.I) / 5 := by
  rw [generalizedBernoulli_three_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, chi35_apply_zero, chi35_apply_one,
    chi35_apply_two, chi35_apply_three, chi35_apply_four]; ring

/-- Generalized Bernoulli number $B_{3,\chi_{4,15}} = 48$. -/
theorem generalizedBernoulli_chi415_three : chi415.generalizedBernoulli 3 = 48 := by
  rcases chi415_values_table with
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _⟩
  rw [generalizedBernoulli_three_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]; norm_num

/-! ### Character-Sum Expansion, Trigonometric Reduction, and Linear Dependence -/

private lemma primeFactors_15 : (15 : ℕ).primeFactors = {3, 5} := by
  ext p
  simp only [Nat.mem_primeFactors, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_true,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hp, hdvd⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> decide⟩
  have hpos : 0 < p := hp.pos; have hle : p ≤ 15 := Nat.le_of_dvd (by decide) hdvd
  interval_cases p <;> simp_all (config := { decide := true })

private lemma euler_prod_of_changeLevel {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ 15}
    {ψ : DirichletCharacter ℂ m} (hc : χ.conductor = m) (hm : m ∣ 15)
    (hψ : DirichletCharacter.changeLevel hm ψ = χ) :
    (∏ p ∈ (15 : ℕ).primeFactors,
        (1 - χ.primitiveCharacter (p : ZMod χ.conductor) / (p : ℂ) ^ 3)⁻¹) =
      (1 - ψ 3 / 27)⁻¹ * (1 - ψ 5 / 125)⁻¹ := by
  have hp (p : ℕ) : χ.primitiveCharacter (p : ZMod χ.conductor) = ψ p :=
    apply_primitiveCharacter_of_changeLevel hc hm hψ (fun φ ↦ φ p)
  rw [primeFactors_15, Finset.prod_pair (by decide : (3 : ℕ) ≠ 5), hp 3, hp 5]
  simp only [Nat.cast_ofNat]; norm_num

/-- Expansion of the $\mathcal{X}^{(3)}$ character sum for $n = 15, r = 3$ into the four explicit
primitive-character terms of conductors $3, 5, 5, 15$. -/
theorem example_15_3_parityChars_sum_eq :
    (-1 : ℂ) ^ 3 * ((2 : ℂ) ^ (2 - 3 : ℤ) * 3 / ((Nat.totient 15 : ℂ) * 15 ^ 3)) *
        ∑ χ ∈ parityChars 15 3, (χ.conductor : ℂ) ^ (3 - 1) *
          (∏ p ∈ (15 : ℕ).primeFactors,
            (1 - χ.primitiveCharacter (p : ZMod χ.conductor) / (p : ℂ) ^ 3)⁻¹) *
          (charGaussSum χ⁻¹ / charGeneralizedBernoulli χ⁻¹ 3) =
      -(3 : ℂ) / (16 * 15 ^ 3) *
        (9 * (1 - chi13 5 / 125)⁻¹ * (charGaussSum chi13 / chi13.generalizedBernoulli 3) +
         25 * (1 - chi25 3 / 27)⁻¹ * (charGaussSum chi35 / chi35.generalizedBernoulli 3) +
         25 * (1 - chi35 3 / 27)⁻¹ * (charGaussSum chi25 / chi25.generalizedBernoulli 3) +
         225 * (charGaussSum chi415 / chi415.generalizedBernoulli 3)) := by
  rcases chi415_values_table with ⟨_, _, _, hc43, _, hc45, _⟩
  have htot : Nat.totient 15 = 8 := by decide
  let term (χ : DirichletCharacter ℂ 15) : ℂ :=
    (χ.conductor : ℂ) ^ (3 - 1) *
      (∏ p ∈ (15 : ℕ).primeFactors,
        (1 - χ.primitiveCharacter (p : ZMod χ.conductor) / (p : ℂ) ^ 3)⁻¹) *
      (charGaussSum χ⁻¹ / charGeneralizedBernoulli χ⁻¹ 3)
  change (-1 : ℂ) ^ 3 * ((2 : ℂ) ^ (2 - 3 : ℤ) * 3 / ((Nat.totient 15 : ℂ) * 15 ^ 3)) *
      ∑ χ ∈ parityChars 15 3, term χ = _
  have ht1 : term chi1Mod15 =
      9 * (1 - chi13 5 / 125)⁻¹ * (charGaussSum chi13 / chi13.generalizedBernoulli 3) := by
    dsimp [term]; rw [euler_prod_of_changeLevel chi1Mod15_conductor (by decide) chi1Mod15_def.symm,
      chi1Mod15_conductor, chi1Mod15_inv, charGaussSum_chi1Mod15,
      charGeneralizedBernoulli_chi1Mod15, show (3 : ZMod 3) = 0 by decide, chi13_apply_zero]
    norm_num
  have ht2 : term chi2Mod15 =
      25 * (1 - chi25 3 / 27)⁻¹ * (charGaussSum chi35 / chi35.generalizedBernoulli 3) := by
    dsimp [term]; rw [euler_prod_of_changeLevel chi2Mod15_conductor (by decide) chi2Mod15_def.symm,
      chi2Mod15_conductor, chi2Mod15_inv, charGaussSum_chi3Mod15,
      charGeneralizedBernoulli_chi3Mod15, show (5 : ZMod 5) = 0 by decide, chi25_apply_zero]
    norm_num
  have ht3 : term chi3Mod15 =
      25 * (1 - chi35 3 / 27)⁻¹ * (charGaussSum chi25 / chi25.generalizedBernoulli 3) := by
    dsimp [term]; rw [euler_prod_of_changeLevel chi3Mod15_conductor (by decide) chi3Mod15_def.symm,
      chi3Mod15_conductor, chi3Mod15_inv, charGaussSum_chi2Mod15,
      charGeneralizedBernoulli_chi2Mod15, show (5 : ZMod 5) = 0 by decide, chi35_apply_zero]
    norm_num
  have ht4 : term chi4Mod15 =
      225 * (charGaussSum chi415 / chi415.generalizedBernoulli 3) := by
    dsimp [term]; rw [euler_prod_of_changeLevel chi4Mod15_conductor (dvd_refl 15)
        (by rw [chi4Mod15_def, DirichletCharacter.changeLevel_self]),
      chi4Mod15_conductor, chi4Mod15_inv, charGaussSum_chi4Mod15,
      charGeneralizedBernoulli_chi4Mod15, hc43, hc45]; norm_num
  rw [parityChars_15_3_eq, htot]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    chi1Mod15_ne_chi2Mod15, chi1Mod15_ne_chi3Mod15, chi1Mod15_ne_chi4Mod15,
    chi2Mod15_ne_chi3Mod15, chi2Mod15_ne_chi4Mod15, chi3Mod15_ne_chi4Mod15,
    not_false_eq_true, or_self, Finset.sum_singleton, ht1, ht2, ht3, ht4]
  norm_num; ring

private lemma sinRoot_eq_ofReal_sin {m : ℕ} (hm : 0 < m) (j : ℤ) :
    sinRoot m j = 2 * Complex.I * (Real.sin (2 * (j : ℝ) * Real.pi / (m : ℝ)) : ℂ) := by
  rw [sinRoot_eq_two_mul_I_mul_sin hm j,
    show (2 * (Real.pi : ℂ) * (j : ℂ) / (m : ℂ)) =
      ((2 * (j : ℝ) * Real.pi / (m : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_sin]

/-- Exact trigonometric reduction of the $n = 15, r = 3$ character-coordinate sum to the seven
sine terms $\sin(\pi/3)$, $\sin(2\pi/5)$, $\sin(\pi/5)$, $\sin(2\pi/15)$, $\sin(4\pi/15)$,
$\sin(7\pi/15)$, and $\sin(\pi/15)$. -/
theorem example_15_3_sum_eq_sin :
    -(3 : ℂ) / (16 * 15 ^ 3) *
        (9 * (1 - chi13 5 / 125)⁻¹ * (charGaussSum chi13 / chi13.generalizedBernoulli 3) +
         25 * (1 - chi25 3 / 27)⁻¹ * (charGaussSum chi35 / chi35.generalizedBernoulli 3) +
         25 * (1 - chi35 3 / 27)⁻¹ * (charGaussSum chi25 / chi25.generalizedBernoulli 3) +
         225 * (charGaussSum chi415 / chi415.generalizedBernoulli 3)) =
      Complex.I *
        ((Real.sin (Real.pi / 3) : ℂ) / 672 +
         11 * (Real.sin (2 * Real.pi / 5) : ℂ) / 5840 +
         (Real.sin (Real.pi / 5) : ℂ) / 1168 +
         (Real.sin (2 * Real.pi / 15) : ℂ) / 1920 +
         (Real.sin (4 * Real.pi / 15) : ℂ) / 1920 +
         (Real.sin (7 * Real.pi / 15) : ℂ) / 1920 -
         (Real.sin (Real.pi / 15) : ℂ) / 1920) := by
  rw [chi13_apply_five, chi25_apply_three, chi35_apply_three,
    charGaussSum_chi13, charGaussSum_chi25, charGaussSum_chi35, charGaussSum_chi415,
    generalizedBernoulli_chi13_three, generalizedBernoulli_chi25_three,
    generalizedBernoulli_chi35_three, generalizedBernoulli_chi415_three,
    sinRoot_eq_ofReal_sin (by decide : 0 < 3) 1, sinRoot_eq_ofReal_sin (by decide : 0 < 5) 1,
    sinRoot_eq_ofReal_sin (by decide : 0 < 5) 2, sinRoot_eq_ofReal_sin (by decide : 0 < 15) 1,
    sinRoot_eq_ofReal_sin (by decide : 0 < 15) 2, sinRoot_eq_ofReal_sin (by decide : 0 < 15) 4,
    sinRoot_eq_ofReal_sin (by decide : 0 < 15) 7]
  simp only [Int.cast_one, Int.cast_ofNat, Nat.cast_ofNat]
  rw [show (2 : ℝ) * 1 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    show (2 : ℝ) * 1 * Real.pi / 5 = 2 * Real.pi / 5 by ring,
    show (2 : ℝ) * 2 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub,
    show (2 : ℝ) * 1 * Real.pi / 15 = 2 * Real.pi / 15 by ring,
    show (2 : ℝ) * 2 * Real.pi / 15 = 4 * Real.pi / 15 by ring,
    show (2 : ℝ) * 4 * Real.pi / 15 = Real.pi - 7 * Real.pi / 15 by ring, Real.sin_pi_sub,
    show (2 : ℝ) * 7 * Real.pi / 15 = Real.pi - Real.pi / 15 by ring, Real.sin_pi_sub]
  set a2 : ℂ := (Real.sin (2 * Real.pi / 5) : ℂ)
  set a3 : ℂ := (Real.sin (Real.pi / 5) : ℂ)
  rw [div_eq_mul_inv _ ((12 - 6 * Complex.I) / 5), div_eq_mul_inv _ ((12 + 6 * Complex.I) / 5),
    show (1 - (-Complex.I) / 27)⁻¹ = (729 - 27 * Complex.I) / 730 from
      inv_eq_of_mul_eq_one_right (by linear_combination -(1 / 730) * Complex.I_sq),
    show (1 - Complex.I / 27)⁻¹ = (729 + 27 * Complex.I) / 730 from
      inv_eq_of_mul_eq_one_right (by linear_combination -(1 / 730) * Complex.I_sq),
    show ((12 - 6 * Complex.I) / 5)⁻¹ = (2 + Complex.I) / 6 from
      inv_eq_of_mul_eq_one_right (by linear_combination -(1 / 5) * Complex.I_sq),
    show ((12 + 6 * Complex.I) / 5)⁻¹ = (2 - Complex.I) / 6 from
      inv_eq_of_mul_eq_one_right (by linear_combination -(1 / 5) * Complex.I_sq)]
  norm_num
  linear_combination (-a2 / 29200 - a3 / 1168) * Complex.I * Complex.I_sq

/-- Explicit primitive-character formula for the inverse cotangent number
$\widehat{\mathrm{ct}}_1^{(3)}$ at modulus $n = 15$ and weight $r = 3$. -/
theorem invCotangentNum_15_3_eq_charSum :
    invCotangentNum 15 3 1 =
      -(3 : ℂ) / (16 * 15 ^ 3) *
        (9 * (1 - chi13 5 / 125)⁻¹ * (charGaussSum chi13 / chi13.generalizedBernoulli 3) +
         25 * (1 - chi25 3 / 27)⁻¹ * (charGaussSum chi35 / chi35.generalizedBernoulli 3) +
         25 * (1 - chi35 3 / 27)⁻¹ * (charGaussSum chi25 / chi25.generalizedBernoulli 3) +
         225 * (charGaussSum chi415 / chi415.generalizedBernoulli 3)) := by
  rw [invCotangentNum_one_eq_sum_parityChars (n := 15) (r := 3) (by decide) (by decide)]
  simpa using example_15_3_parityChars_sum_eq

/-- Explicit trigonometric formula for the inverse cotangent number $\widehat{\mathrm{ct}}_1^{(3)}$
at modulus $n = 15$ and weight $r = 3$ as a rational linear combination of $\sin(\pi/3)$,
$\sin(2\pi/5)$, $\sin(\pi/5)$, $\sin(2\pi/15)$, $\sin(4\pi/15)$, $\sin(7\pi/15)$, and
$\sin(\pi/15)$. -/
theorem invCotangentNum_15_3_eq_sin :
    invCotangentNum 15 3 1 =
      Complex.I *
        ((Real.sin (Real.pi / 3) : ℂ) / 672 +
         11 * (Real.sin (2 * Real.pi / 5) : ℂ) / 5840 +
         (Real.sin (Real.pi / 5) : ℂ) / 1168 +
         (Real.sin (2 * Real.pi / 15) : ℂ) / 1920 +
         (Real.sin (4 * Real.pi / 15) : ℂ) / 1920 +
         (Real.sin (7 * Real.pi / 15) : ℂ) / 1920 -
         (Real.sin (Real.pi / 15) : ℂ) / 1920) :=
  invCotangentNum_15_3_eq_charSum.trans example_15_3_sum_eq_sin

/-- Explicit $\mathbb{Q}$-linear relation $\sin(2\pi/5) = \sin(\pi/15) + \sin(4\pi/15)$ among the
sine values appearing in the $n = 15, r = 3$ expansion. -/
theorem sin_two_pi_div_five_eq_add :
    Real.sin (2 * Real.pi / 5) = Real.sin (Real.pi / 15) + Real.sin (4 * Real.pi / 15) := by
  rw [show 2 * Real.pi / 5 = Real.pi / 2 - Real.pi / 10 by ring, Real.sin_pi_div_two_sub,
    show Real.pi / 15 = Real.pi / 6 - Real.pi / 10 by ring,
    show 4 * Real.pi / 15 = Real.pi / 6 + Real.pi / 10 by ring,
    Real.sin_sub, Real.sin_add, Real.sin_pi_div_six]; ring

/-- The seven sine values appearing in the $n = 15, r = 3$ formula are $\mathbb{Q}$-linearly
dependent. -/
theorem not_linearIndependent_example_15_3_sin :
    ¬ LinearIndependent ℚ
      ![Complex.I * (Real.sin (Real.pi / 3) : ℂ),
        Complex.I * (Real.sin (2 * Real.pi / 5) : ℂ),
        Complex.I * (Real.sin (Real.pi / 5) : ℂ),
        Complex.I * (Real.sin (2 * Real.pi / 15) : ℂ),
        Complex.I * (Real.sin (4 * Real.pi / 15) : ℂ),
        Complex.I * (Real.sin (7 * Real.pi / 15) : ℂ),
        Complex.I * (Real.sin (Real.pi / 15) : ℂ)] := by
  intro hli
  let g : Fin 7 →₀ ℚ := Finsupp.single 1 1 - Finsupp.single 4 1 - Finsupp.single 6 1
  have hg_eq : g = 0 := hli (by
    simp only [g, map_zero, map_sub, Finsupp.linearCombination_single, one_smul, Matrix.cons_val]
    rw [sin_two_pi_div_five_eq_add]; push_cast; ring)
  have h1 : g 1 = 0 := by rw [hg_eq]; rfl
  simp [g] at h1

end Papers.arxiv_2503_01349
