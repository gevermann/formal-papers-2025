module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soham Chatterjee, Prahladh Harsha, Mrinal
   Kumar, "Deterministic list decoding of Reed-Solomon codes", arXiv:2511.05176 (v2),
   https://arxiv.org/abs/2511.05176v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.BivariateShift
public import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Bivariate Factor Preliminaries, Root Extraction, and Local Factor Classes

This module formalizes bivariate primitive/associate preliminaries over `F[X][Y]`, univariate
root-multiplicity and cofactor extraction for specialized polynomials `P(α, Y)`, and the four
mutually exclusive, associate-invariant local factor classes at an evaluation pair
`(α, β) ∈ F × F` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_05176.localRootMult`, `Papers.arxiv_2511_05176.localRootCofactor`:
  root-multiplicity exponent `m` and coprime cofactor `p̂(Y)` in `P(α, Y) = (Y - β)^m · p̂(Y)`.
* `Papers.arxiv_2511_05176.evalBivarXRingHom_eq_pow_mul_localRootCofactor`,
  `Papers.arxiv_2511_05176.isCoprime_pow_localRootCofactor`:
  canonical specialization factorization and coprimality when `P(α, Y) ≠ 0`.
* `Papers.arxiv_2511_05176.IsClassA`, `Papers.arxiv_2511_05176.IsClassB`,
  `Papers.arxiv_2511_05176.IsClassC`, `Papers.arxiv_2511_05176.IsClassD`:
  the four local factor classes at `(α, β)`, together with pairwise mutual exclusivity,
  associate invariance, multiplicative closure, and primitive exhaustiveness
  `Papers.arxiv_2511_05176.isClass_exhaust_of_isPrimitive`.

## Source correspondence

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, `arXiv:2511.05176v2` (`deterministicGS.tex`):
  - Section 5.1 (lines 570–578), `\label{obs:list-membership-category}`: `IsClassA`, `IsClassB`,
    `IsClassC`, `IsClassD`, `isClass_exhaust_of_isPrimitive`, `not_isClassD_of_monic`,
    `isClassA_Y_sub_C_iff`, `isClassB_Y_sub_C_iff`.
  - Section 6.2, `\label{lem:base-case-split}` (root-power cofactor extraction):
    `localRootMult`, `localRootCofactor`, `evalBivarXRingHom_eq_pow_mul_localRootCofactor`,
    `isCoprime_pow_localRootCofactor`.
-/

public section

namespace Papers.arxiv_2511_05176

open Polynomial Polynomial.Bivariate
open scoped Polynomial Polynomial.Bivariate

section BivariatePreliminaries

variable {F : Type*} [Field F]

/-- Scoped classical `StrongNormalizedGCDMonoid` instance on a field `F` at low priority inside
`namespace Papers.arxiv_2511_05176` so that `NormalizedGCDMonoid F[X]` (`primPart`, `content`) and
`NormalizationMonoid F[X][Y]` (`normalizedFactors`) synthesize without polluting mathematical
theorem signatures with `[DecidableEq F]`, while remaining equal by `Subsingleton.elim` to
Mathlib's decidable instance whenever `[DecidableEq F]` is present. -/
noncomputable scoped instance (priority := 50) instStrongNormalizedGCDMonoidOfField :
    StrongNormalizedGCDMonoid F :=
  @CommGroupWithZero.instStrongNormalizedGCDMonoid F _ (Classical.decEq F)

/-- Compatibility between `instStrongNormalizedGCDMonoidOfField` and Mathlib's
`CommGroupWithZero.instStrongNormalizedGCDMonoid` whenever `[DecidableEq F]` is in scope. -/
theorem strongNormalizedGCDMonoid_eq [inst : DecidableEq F] :
    instStrongNormalizedGCDMonoidOfField (F := F) =
      @CommGroupWithZero.instStrongNormalizedGCDMonoid F _ inst :=
  congrArg (@CommGroupWithZero.instStrongNormalizedGCDMonoid F _) (Subsingleton.elim _ _)

/-- Units of `F[X][Y]` over a field `F` are the nonzero scalar constants `C (C u.1)`. -/
theorem isUnit_bivar_iff {P : F[X][Y]} : IsUnit P ↔ ∃ u : Fˣ, P = C (C u.1) := by
  rw [Polynomial.isUnit_iff]
  refine ⟨?_, fun ⟨u, h⟩ ↦ ⟨C u.1, u.isUnit.map C, h.symm⟩⟩
  rintro ⟨p, hp, rfl⟩
  rcases Polynomial.isUnit_iff.mp hp with ⟨r, hr, rfl⟩
  exact ⟨hr.unit, rfl⟩

/-- Two polynomials in `F[X][Y]` are associated iff they differ by a nonzero field scalar. -/
theorem associated_bivar_iff {P Q : F[X][Y]} :
    Associated P Q ↔ ∃ u : Fˣ, Q = C (C u.1) * P := by
  refine ⟨fun ⟨U, h⟩ ↦ ?_, fun ⟨u, h⟩ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := isUnit_bivar_iff.mp U.isUnit
    exact ⟨u, by rw [← h, hu, mul_comm]⟩
  · exact ⟨(isUnit_bivar_iff.mpr ⟨u, rfl⟩).unit, by rw [h, mul_comm]; rfl⟩

/-- Partial `X`-specializations of associated polynomials in `F[X][Y]` differ by a unit in `F`. -/
theorem associated_evalBivarXRingHom {P Q : F[X][Y]} (h : Associated P Q) (α : F) :
    ∃ u : Fˣ, evalBivarXRingHom α Q = C u.1 * evalBivarXRingHom α P := by
  obtain ⟨u, rfl⟩ := associated_bivar_iff.mp h
  exact ⟨u, by rw [map_mul, evalBivarXRingHom_C, eval_C]⟩

/-- Associated bivariate polynomials have equal specialization `Y`-degree at every `α : F`. -/
theorem natDegree_evalBivarXRingHom_of_associated {P Q : F[X][Y]} (h : Associated P Q) (α : F) :
    (evalBivarXRingHom α P).natDegree = (evalBivarXRingHom α Q).natDegree := by
  obtain ⟨u, hu⟩ := associated_evalBivarXRingHom h α
  rw [hu, natDegree_C_mul u.ne_zero]

/-- Associated bivariate polynomials have identical zeros in `F × F`. -/
theorem evalEval_eq_zero_iff_of_associated {P Q : F[X][Y]} (h : Associated P Q) (α β : F) :
    P.evalEval α β = 0 ↔ Q.evalEval α β = 0 := by
  obtain ⟨u, hu⟩ := associated_evalBivarXRingHom h α
  rw [← eval_evalBivarXRingHom P, ← eval_evalBivarXRingHom Q, hu, eval_mul, eval_C,
    mul_eq_zero, or_iff_right u.ne_zero]

/-- Associated bivariate polynomials have equal outer `Y`-degree. -/
theorem natDegree_eq_of_associated {P Q : F[X][Y]} (h : Associated P Q) :
    P.natDegree = Q.natDegree := by
  obtain ⟨u, rfl⟩ := associated_bivar_iff.mp h
  rw [natDegree_C_mul (C_ne_zero.mpr u.ne_zero)]

/-- Primitivity in `F[X][Y]` is preserved under `Associated`. -/
theorem isPrimitive_iff_of_associated {P Q : F[X][Y]} (h : Associated P Q) :
    P.IsPrimitive ↔ Q.IsPrimitive :=
  ⟨fun hP ↦ isPrimitive_of_dvd hP h.symm.dvd, fun hQ ↦ isPrimitive_of_dvd hQ h.dvd⟩

/-- Every primitive polynomial `P : F[X][Y]` has nonzero specialization `P(α, Y) ≠ 0` at every
`α : F`. -/
theorem evalBivarXRingHom_ne_zero_of_isPrimitive {P : F[X][Y]} (hP : P.IsPrimitive) (α : F) :
    evalBivarXRingHom α P ≠ 0 := by
  intro hzero
  have hdvd : C (X - C α) ∣ P := by
    rw [C_dvd_iff_dvd_coeff]
    intro m
    rw [dvd_iff_isRoot, IsRoot.def, ← coeff_evalBivarXRingHom, hzero, coeff_zero]
  exact not_isUnit_X_sub_C α (hP (X - C α) hdvd)

/-- Every irreducible primitive polynomial `q : F[X][Y]` has outer `Y`-degree at least `1`. -/
theorem natDegree_pos_of_isPrimitive_of_irreducible {q : F[X][Y]} (hq_prim : q.IsPrimitive)
    (hq_irr : Irreducible q) : 1 ≤ q.natDegree := by
  by_contra hdeg
  have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  have hu : IsUnit (q.coeff 0) := hq_prim (q.coeff 0) ⟨1, by rw [mul_one]; exact hqC⟩
  exact hq_irr.not_isUnit (hqC ▸ hu.map C)

/-- Dividing out pure-`X` content via `primPart` preserves divisibility by `Y - C f`. -/
theorem Y_sub_C_dvd_primPart_iff {P : F[X][Y]} (hP : P ≠ 0) (f : F[X]) :
    (Y - C f) ∣ P.primPart ↔ (Y - C f) ∣ P :=
  (monic_X_sub_C f).isPrimitive.dvd_primPart_iff_dvd hP

end BivariatePreliminaries

section UnivariateRootExtraction

variable {F : Type*} [Field F]

/-- Multiplicity `m` of `β` as a root of the univariate specialization `P(α, Y) ∈ F[X]`. -/
noncomputable def localRootMult (P : F[X][Y]) (α β : F) : ℕ :=
  (evalBivarXRingHom α P).rootMultiplicity β

theorem localRootMult_def :
    localRootMult (F := F) = fun P α β ↦ (evalBivarXRingHom α P).rootMultiplicity β := by
  ext P α β; rfl

@[simp, grind =]
theorem localRootMult_apply (P : F[X][Y]) (α β : F) :
    localRootMult P α β = (evalBivarXRingHom α P).rootMultiplicity β := by rfl

/-- Coprime univariate cofactor `p̂(Y) = P(α, Y) /ₘ (Y - β)^m ∈ F[X]`. -/
noncomputable def localRootCofactor (P : F[X][Y]) (α β : F) : F[X] :=
  evalBivarXRingHom α P /ₘ (X - C β) ^ localRootMult P α β

theorem localRootCofactor_def :
    localRootCofactor (F := F) =
      fun P α β ↦ evalBivarXRingHom α P /ₘ (X - C β) ^ localRootMult P α β := by
  ext P α β; rfl

@[simp, grind =]
theorem localRootCofactor_apply (P : F[X][Y]) (α β : F) :
    localRootCofactor P α β = evalBivarXRingHom α P /ₘ (X - C β) ^ localRootMult P α β := by rfl

theorem localRootMult_one (α β : F) : localRootMult (1 : F[X][Y]) α β = 0 := by
  simp [localRootMult_apply]

theorem localRootCofactor_one (α β : F) : localRootCofactor (1 : F[X][Y]) α β = 1 := by
  rw [localRootCofactor_apply, localRootMult_one, pow_zero, map_one, divByMonic_one]

/-- Canonical specialization factorization `P(α, Y) = (Y - β)^m · p̂(Y)`. -/
theorem evalBivarXRingHom_eq_pow_mul_localRootCofactor (P : F[X][Y]) (α β : F) :
    evalBivarXRingHom α P = (X - C β) ^ localRootMult P α β * localRootCofactor P α β := by
  rw [localRootCofactor_apply, localRootMult_apply, pow_mul_divByMonic_rootMultiplicity_eq]

/-- Whenever `P(α, Y) ≠ 0`, `localRootCofactor P α β` is nonvanishing at `β`. -/
theorem eval_localRootCofactor_ne_zero {P : F[X][Y]} {α : F} (hP : evalBivarXRingHom α P ≠ 0)
    (β : F) : (localRootCofactor P α β).eval β ≠ 0 := by
  rw [localRootCofactor_apply, localRootMult_apply]
  exact eval_divByMonic_pow_rootMultiplicity_ne_zero β hP

/-- Whenever `P(α, Y) ≠ 0`, `localRootCofactor P α β` is nonzero. -/
theorem localRootCofactor_ne_zero {P : F[X][Y]} {α : F} (hP : evalBivarXRingHom α P ≠ 0)
    (β : F) : localRootCofactor P α β ≠ 0 :=
  fun h0 ↦ eval_localRootCofactor_ne_zero hP β (by rw [h0, eval_zero])

/-- Whenever `P(α, Y) ≠ 0`, `(X - C β) ^ localRootMult P α β` and `localRootCofactor P α β` are
coprime in `F[X]`. -/
theorem isCoprime_pow_localRootCofactor {P : F[X][Y]} {α : F} (hP : evalBivarXRingHom α P ≠ 0)
    (β : F) : IsCoprime ((X - C β) ^ localRootMult P α β) (localRootCofactor P α β) := by
  apply IsCoprime.pow_left
  rw [Irreducible.coprime_iff_not_dvd (irreducible_X_sub_C β), dvd_iff_isRoot, IsRoot.def]
  exact eval_localRootCofactor_ne_zero hP β

/-- Degree additivity `deg P(α, Y) = m + deg p̂` when `P(α, Y) ≠ 0`. -/
theorem natDegree_evalBivarXRingHom_eq_add {P : F[X][Y]} {α : F} (hP : evalBivarXRingHom α P ≠ 0)
    (β : F) :
    (evalBivarXRingHom α P).natDegree =
      localRootMult P α β + (localRootCofactor P α β).natDegree := by
  have hpow : ((X - C β) ^ localRootMult P α β : F[X]) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero β)
  conv_lhs => rw [evalBivarXRingHom_eq_pow_mul_localRootCofactor P α β]
  rw [natDegree_mul hpow (localRootCofactor_ne_zero hP β), natDegree_pow, natDegree_X_sub_C,
    mul_one]

/-- Uniqueness of the factorization `P(α, Y) = (Y - β)^m · p̂(Y)` with `p̂(β) ≠ 0`. -/
theorem eq_localRootMult_and_cofactor {P : F[X][Y]} {α β : F} {m : ℕ} {pHat : F[X]}
    (hfact : evalBivarXRingHom α P = (X - C β) ^ m * pHat) (hne : pHat.eval β ≠ 0) :
    m = localRootMult P α β ∧ pHat = localRootCofactor P α β := by
  classical
  have hpHat0 : pHat ≠ 0 := fun h ↦ hne (by simp [h])
  have hpow0 : ((X - C β) ^ m : F[X]) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero β)
  have hm : m = localRootMult P α β := by
    rw [localRootMult_apply, hfact, rootMultiplicity_mul (mul_ne_zero hpow0 hpHat0),
      rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hne, add_zero]
  refine ⟨hm, ?_⟩
  subst hm
  exact mul_left_cancel₀ hpow0
    (hfact.symm.trans (evalBivarXRingHom_eq_pow_mul_localRootCofactor P α β))

/-- Additivity of `localRootMult` across products with nonvanishing `X = α` specializations. -/
theorem localRootMult_mul {P Q : F[X][Y]} {α : F} (hP : evalBivarXRingHom α P ≠ 0)
    (hQ : evalBivarXRingHom α Q ≠ 0) (β : F) :
    localRootMult (P * Q) α β = localRootMult P α β + localRootMult Q α β := by
  classical
  rw [localRootMult_apply, map_mul, rootMultiplicity_mul (mul_ne_zero hP hQ),
    ← localRootMult_apply, ← localRootMult_apply]

/-- Degree additivity of `localRootCofactor` across products with nonvanishing `X = α`
specializations. -/
theorem natDegree_localRootCofactor_mul {P Q : F[X][Y]} {α : F}
    (hP : evalBivarXRingHom α P ≠ 0) (hQ : evalBivarXRingHom α Q ≠ 0) (β : F) :
    (localRootCofactor (P * Q) α β).natDegree =
      (localRootCofactor P α β).natDegree + (localRootCofactor Q α β).natDegree := by
  have hfact : evalBivarXRingHom α (P * Q) =
      (X - C β) ^ (localRootMult P α β + localRootMult Q α β) *
        (localRootCofactor P α β * localRootCofactor Q α β) := by
    rw [map_mul, evalBivarXRingHom_eq_pow_mul_localRootCofactor P α β,
      evalBivarXRingHom_eq_pow_mul_localRootCofactor Q α β, pow_add]; ring
  have hne : (localRootCofactor P α β * localRootCofactor Q α β).eval β ≠ 0 := by
    rw [eval_mul]
    exact mul_ne_zero (eval_localRootCofactor_ne_zero hP β) (eval_localRootCofactor_ne_zero hQ β)
  rw [← (eq_localRootMult_and_cofactor hfact hne).2,
    natDegree_mul (localRootCofactor_ne_zero hP β) (localRootCofactor_ne_zero hQ β)]

/-- Invariance of `localRootMult` and `(localRootCofactor · α β).natDegree` under `Associated`. -/
theorem localRoot_of_associated {P Q : F[X][Y]} (h : Associated P Q) (α β : F) :
    localRootMult P α β = localRootMult Q α β ∧
      (localRootCofactor P α β).natDegree = (localRootCofactor Q α β).natDegree := by
  obtain ⟨u, hu⟩ := associated_evalBivarXRingHom h α
  by_cases hP : evalBivarXRingHom α P = 0
  · simp [localRootCofactor_apply, localRootMult_apply, hu, hP]
  · have hfact : evalBivarXRingHom α Q =
        (X - C β) ^ localRootMult P α β * (C u.1 * localRootCofactor P α β) := by
      rw [hu, evalBivarXRingHom_eq_pow_mul_localRootCofactor P α β]; ring
    have hne : (C u.1 * localRootCofactor P α β).eval β ≠ 0 := by
      rw [eval_mul, eval_C]
      exact mul_ne_zero u.ne_zero (eval_localRootCofactor_ne_zero hP β)
    obtain ⟨hm, hcof⟩ := eq_localRootMult_and_cofactor hfact hne
    exact ⟨hm, by rw [← hcof, natDegree_C_mul u.ne_zero]⟩

end UnivariateRootExtraction

section LocalFactorClasses

variable {F : Type*} [Field F]

/-- Local factor class `A(α, β)`: `q(α, Y)` has positive `Y`-degree and equals `γ (Y - β)^m` for
some `γ ≠ 0` and `m ≥ 1`. -/
def IsClassA (α β : F) (q : F[X][Y]) : Prop :=
  1 ≤ (evalBivarXRingHom α q).natDegree ∧
    ∃ (γ : F) (m : ℕ), γ ≠ 0 ∧ 1 ≤ m ∧ evalBivarXRingHom α q = C γ * (X - C β) ^ m

theorem isClassA_def :
    IsClassA (F := F) = fun α β q ↦
      1 ≤ (evalBivarXRingHom α q).natDegree ∧
        ∃ (γ : F) (m : ℕ), γ ≠ 0 ∧ 1 ≤ m ∧ evalBivarXRingHom α q = C γ * (X - C β) ^ m := by
  ext α β q; rfl

@[simp, grind =]
theorem isClassA_iff {α β : F} {q : F[X][Y]} :
    IsClassA α β q ↔
      1 ≤ (evalBivarXRingHom α q).natDegree ∧
        ∃ (γ : F) (m : ℕ), γ ≠ 0 ∧ 1 ≤ m ∧ evalBivarXRingHom α q = C γ * (X - C β) ^ m :=
  Iff.rfl

/-- Local factor class `B(α, β)`: `q(α, β) ≠ 0` and `q(α, Y)` has positive `Y`-degree. -/
def IsClassB (α β : F) (q : F[X][Y]) : Prop :=
  q.evalEval α β ≠ 0 ∧ 1 ≤ (evalBivarXRingHom α q).natDegree

theorem isClassB_def :
    IsClassB (F := F) = fun α β q ↦
      q.evalEval α β ≠ 0 ∧ 1 ≤ (evalBivarXRingHom α q).natDegree := by
  ext α β q; rfl

@[simp, grind =]
theorem isClassB_iff {α β : F} {q : F[X][Y]} :
    IsClassB α β q ↔ q.evalEval α β ≠ 0 ∧ 1 ≤ (evalBivarXRingHom α q).natDegree := Iff.rfl

/-- Local factor class `C(α, β)`: `q(α, Y) = (Y - β)^m · q̂(Y)` with `m ≥ 1`, `deg q̂ ≥ 1`, and
`q̂(β) ≠ 0`. -/
def IsClassC (α β : F) (q : F[X][Y]) : Prop :=
  ∃ (m : ℕ) (qHat : F[X]),
    1 ≤ m ∧ 1 ≤ qHat.natDegree ∧ qHat.eval β ≠ 0 ∧
      evalBivarXRingHom α q = (X - C β) ^ m * qHat

theorem isClassC_def :
    IsClassC (F := F) = fun α β q ↦
      ∃ (m : ℕ) (qHat : F[X]),
        1 ≤ m ∧ 1 ≤ qHat.natDegree ∧ qHat.eval β ≠ 0 ∧
          evalBivarXRingHom α q = (X - C β) ^ m * qHat := by
  ext α β q; rfl

@[simp, grind =]
theorem isClassC_iff {α β : F} {q : F[X][Y]} :
    IsClassC α β q ↔
      ∃ (m : ℕ) (qHat : F[X]),
        1 ≤ m ∧ 1 ≤ qHat.natDegree ∧ qHat.eval β ≠ 0 ∧
          evalBivarXRingHom α q = (X - C β) ^ m * qHat := Iff.rfl

/-- Local factor class `D(α, β)`: `q(α, β) ≠ 0` and `deg q(α, Y) = 0`. -/
def IsClassD (α β : F) (q : F[X][Y]) : Prop :=
  q.evalEval α β ≠ 0 ∧ (evalBivarXRingHom α q).natDegree = 0

theorem isClassD_def :
    IsClassD (F := F) = fun α β q ↦
      q.evalEval α β ≠ 0 ∧ (evalBivarXRingHom α q).natDegree = 0 := by
  ext α β q; rfl

@[simp, grind =]
theorem isClassD_iff {α β : F} {q : F[X][Y]} :
    IsClassD α β q ↔ q.evalEval α β ≠ 0 ∧ (evalBivarXRingHom α q).natDegree = 0 := Iff.rfl

/-- Every polynomial in `IsClassA α β` has nonzero specialization at `X = α`. -/
theorem IsClassA.evalBivarXRingHom_ne_zero {α β : F} {q : F[X][Y]} (h : IsClassA α β q) :
    evalBivarXRingHom α q ≠ 0 := fun h0 ↦ by have h1 := (isClassA_iff.mp h).1; simp [h0] at h1

/-- Every polynomial in `IsClassB α β` has nonzero specialization at `X = α`. -/
theorem IsClassB.evalBivarXRingHom_ne_zero {α β : F} {q : F[X][Y]} (h : IsClassB α β q) :
    evalBivarXRingHom α q ≠ 0 :=
  fun h0 ↦ (isClassB_iff.mp h).1 (by rw [← eval_evalBivarXRingHom, h0, eval_zero])

/-- Every polynomial in `IsClassC α β` has specialization `Y`-degree at least `2`. -/
theorem IsClassC.two_le_natDegree_evalBivarXRingHom {α β : F} {q : F[X][Y]} (h : IsClassC α β q) :
    2 ≤ (evalBivarXRingHom α q).natDegree := by
  rcases isClassC_iff.mp h with ⟨m, qHat, hm, hd, hne, hfact⟩
  have hpow : ((X - C β) ^ m : F[X]) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero β)
  have hqHat : qHat ≠ 0 := fun h0 ↦ hne (by simp [h0])
  rw [hfact, natDegree_mul hpow hqHat, natDegree_pow, natDegree_X_sub_C, mul_one]; omega

/-- Every polynomial in `IsClassC α β` has nonzero specialization at `X = α`. -/
theorem IsClassC.evalBivarXRingHom_ne_zero {α β : F} {q : F[X][Y]} (h : IsClassC α β q) :
    evalBivarXRingHom α q ≠ 0 :=
  fun h0 ↦ by have h2 := h.two_le_natDegree_evalBivarXRingHom; simp [h0] at h2

/-- Every polynomial in `IsClassD α β` has nonzero specialization at `X = α`. -/
theorem IsClassD.evalBivarXRingHom_ne_zero {α β : F} {q : F[X][Y]} (h : IsClassD α β q) :
    evalBivarXRingHom α q ≠ 0 :=
  fun h0 ↦ (isClassD_iff.mp h).1 (by rw [← eval_evalBivarXRingHom, h0, eval_zero])

/-- Root-multiplicity and cofactor-degree characterization of `IsClassA α β` when `q(α, Y) ≠ 0`. -/
theorem isClassA_iff_localRoot {α β : F} {q : F[X][Y]} (hq : evalBivarXRingHom α q ≠ 0) :
    IsClassA α β q ↔ 1 ≤ localRootMult q α β ∧ (localRootCofactor q α β).natDegree = 0 := by
  rw [isClassA_iff]
  constructor
  · rintro ⟨_, γ, m, hγ, hm, hfact⟩
    obtain ⟨rfl, hcof⟩ := eq_localRootMult_and_cofactor
      (by rw [hfact, mul_comm]) (by simpa using hγ)
    exact ⟨hm, by rw [← hcof, natDegree_C]⟩
  · rintro ⟨hm, hcof⟩
    set γ := (localRootCofactor q α β).coeff 0
    have hcofC : localRootCofactor q α β = C γ := eq_C_of_natDegree_eq_zero hcof
    have hγ : γ ≠ 0 := by
      have hne := eval_localRootCofactor_ne_zero hq β
      rwa [hcofC, eval_C] at hne
    refine ⟨by rw [natDegree_evalBivarXRingHom_eq_add hq β, hcof, add_zero]; exact hm,
      γ, localRootMult q α β, hγ, hm, ?_⟩
    rw [evalBivarXRingHom_eq_pow_mul_localRootCofactor q α β, hcofC, mul_comm]

/-- Root-multiplicity and cofactor-degree characterization of `IsClassB α β` when `q(α, Y) ≠ 0`. -/
theorem isClassB_iff_localRoot {α β : F} {q : F[X][Y]} (hq : evalBivarXRingHom α q ≠ 0) :
    IsClassB α β q ↔ localRootMult q α β = 0 ∧ 1 ≤ (localRootCofactor q α β).natDegree := by
  rw [isClassB_iff]
  constructor
  · rintro ⟨hne, hdeg⟩
    have hm : localRootMult q α β = 0 := by
      rw [localRootMult_apply]
      exact rootMultiplicity_eq_zero (by rwa [IsRoot.def, eval_evalBivarXRingHom])
    rw [natDegree_evalBivarXRingHom_eq_add hq β, hm, zero_add] at hdeg
    exact ⟨hm, hdeg⟩
  · rintro ⟨hm, hdeg⟩
    refine ⟨?_, by rw [natDegree_evalBivarXRingHom_eq_add hq β, hm, zero_add]; exact hdeg⟩
    rw [← eval_evalBivarXRingHom, evalBivarXRingHom_eq_pow_mul_localRootCofactor q α β, hm,
      pow_zero, one_mul]
    exact eval_localRootCofactor_ne_zero hq β

/-- Root-multiplicity and cofactor-degree characterization of `IsClassC α β` when `q(α, Y) ≠ 0`. -/
theorem isClassC_iff_localRoot {α β : F} {q : F[X][Y]} (hq : evalBivarXRingHom α q ≠ 0) :
    IsClassC α β q ↔ 1 ≤ localRootMult q α β ∧ 1 ≤ (localRootCofactor q α β).natDegree := by
  rw [isClassC_iff]
  refine ⟨fun ⟨m, qHat, hm, hd, hne, hfact⟩ ↦ ?_, fun ⟨hm, hd⟩ ↦
    ⟨_, _, hm, hd, eval_localRootCofactor_ne_zero hq β,
      evalBivarXRingHom_eq_pow_mul_localRootCofactor q α β⟩⟩
  obtain ⟨rfl, rfl⟩ := eq_localRootMult_and_cofactor hfact hne
  exact ⟨hm, hd⟩

/-- Root-multiplicity and cofactor-degree characterization of `IsClassD α β` when `q(α, Y) ≠ 0`. -/
theorem isClassD_iff_localRoot {α β : F} {q : F[X][Y]} (hq : evalBivarXRingHom α q ≠ 0) :
    IsClassD α β q ↔ localRootMult q α β = 0 ∧ (localRootCofactor q α β).natDegree = 0 := by
  rw [isClassD_iff]
  constructor
  · rintro ⟨_, hdeg⟩
    rw [natDegree_evalBivarXRingHom_eq_add hq β] at hdeg; omega
  · rintro ⟨hm, hd⟩
    refine ⟨?_, by rw [natDegree_evalBivarXRingHom_eq_add hq β, hm, hd]⟩
    rw [← eval_evalBivarXRingHom, evalBivarXRingHom_eq_pow_mul_localRootCofactor q α β, hm,
      pow_zero, one_mul]
    exact eval_localRootCofactor_ne_zero hq β

/-- Mutual exclusivity of `IsClassA` and `IsClassB`. -/
theorem IsClassA.not_isClassB {α β : F} {q : F[X][Y]} (h : IsClassA α β q) : ¬ IsClassB α β q := by
  have hq := h.evalBivarXRingHom_ne_zero
  rw [isClassA_iff_localRoot hq] at h; rw [isClassB_iff_localRoot hq]; omega

/-- Mutual exclusivity of `IsClassA` and `IsClassC`. -/
theorem IsClassA.not_isClassC {α β : F} {q : F[X][Y]} (h : IsClassA α β q) : ¬ IsClassC α β q := by
  have hq := h.evalBivarXRingHom_ne_zero
  rw [isClassA_iff_localRoot hq] at h; rw [isClassC_iff_localRoot hq]; omega

/-- Mutual exclusivity of `IsClassA` and `IsClassD`. -/
theorem IsClassA.not_isClassD {α β : F} {q : F[X][Y]} (h : IsClassA α β q) : ¬ IsClassD α β q := by
  have hq := h.evalBivarXRingHom_ne_zero
  rw [isClassA_iff_localRoot hq] at h; rw [isClassD_iff_localRoot hq]; omega

/-- Mutual exclusivity of `IsClassB` and `IsClassC`. -/
theorem IsClassB.not_isClassC {α β : F} {q : F[X][Y]} (h : IsClassB α β q) : ¬ IsClassC α β q := by
  have hq := h.evalBivarXRingHom_ne_zero
  rw [isClassB_iff_localRoot hq] at h; rw [isClassC_iff_localRoot hq]; omega

/-- Mutual exclusivity of `IsClassB` and `IsClassD`. -/
theorem IsClassB.not_isClassD {α β : F} {q : F[X][Y]} (h : IsClassB α β q) : ¬ IsClassD α β q := by
  have hq := h.evalBivarXRingHom_ne_zero
  rw [isClassB_iff_localRoot hq] at h; rw [isClassD_iff_localRoot hq]; omega

/-- Mutual exclusivity of `IsClassC` and `IsClassD`. -/
theorem IsClassC.not_isClassD {α β : F} {q : F[X][Y]} (h : IsClassC α β q) : ¬ IsClassD α β q := by
  have hq := h.evalBivarXRingHom_ne_zero
  rw [isClassC_iff_localRoot hq] at h; rw [isClassD_iff_localRoot hq]; omega

/-- A bivariate polynomial belongs to one of `{IsClassA, IsClassB, IsClassC, IsClassD}` at `(α, β)`
iff `q(α, Y) ≠ 0`. -/
theorem isClass_or_iff_evalBivarXRingHom_ne_zero {α β : F} {q : F[X][Y]} :
    (IsClassA α β q ∨ IsClassB α β q ∨ IsClassC α β q ∨ IsClassD α β q) ↔
      evalBivarXRingHom α q ≠ 0 := by
  refine ⟨?_, fun hq ↦ ?_⟩
  · rintro (h | h | h | h)
    · exact h.evalBivarXRingHom_ne_zero
    · exact h.evalBivarXRingHom_ne_zero
    · exact h.evalBivarXRingHom_ne_zero
    · exact h.evalBivarXRingHom_ne_zero
  · rw [isClassA_iff_localRoot hq, isClassB_iff_localRoot hq, isClassC_iff_localRoot hq,
      isClassD_iff_localRoot hq]; omega

/-- Exhaustiveness of `{IsClassA, IsClassB, IsClassC, IsClassD}` on primitive polynomials. -/
theorem isClass_exhaust_of_isPrimitive {α β : F} {q : F[X][Y]} (hq : q.IsPrimitive) :
    IsClassA α β q ∨ IsClassB α β q ∨ IsClassC α β q ∨ IsClassD α β q :=
  isClass_or_iff_evalBivarXRingHom_ne_zero.mpr (evalBivarXRingHom_ne_zero_of_isPrimitive hq α)

/-- A positive-degree `Y`-monic polynomial never belongs to `IsClassD α β`. -/
theorem not_isClassD_of_monic {α β : F} {q : F[X][Y]} (hq : q.Monic) (hdeg : 1 ≤ q.natDegree) :
    ¬ IsClassD α β q := by
  rw [isClassD_iff, evalBivarXRingHom_apply, hq.natDegree_map (evalRingHom α)]; omega

/-- Associate invariance of `IsClassA`. -/
theorem isClassA_iff_of_associated {α β : F} {q₁ q₂ : F[X][Y]} (h : Associated q₁ q₂) :
    IsClassA α β q₁ ↔ IsClassA α β q₂ := by
  obtain ⟨u, hu⟩ := associated_evalBivarXRingHom h α
  by_cases hq₁ : evalBivarXRingHom α q₁ = 0
  · exact ⟨fun hA ↦ absurd hq₁ hA.evalBivarXRingHom_ne_zero,
      fun hA ↦ absurd (by simp [hu, hq₁]) hA.evalBivarXRingHom_ne_zero⟩
  · have hq₂ : evalBivarXRingHom α q₂ ≠ 0 := hu ▸ mul_ne_zero (C_ne_zero.mpr u.ne_zero) hq₁
    obtain ⟨hm, hc⟩ := localRoot_of_associated h α β
    rw [isClassA_iff_localRoot hq₁, isClassA_iff_localRoot hq₂, hm, hc]

/-- Associate invariance of `IsClassB`. -/
theorem isClassB_iff_of_associated {α β : F} {q₁ q₂ : F[X][Y]} (h : Associated q₁ q₂) :
    IsClassB α β q₁ ↔ IsClassB α β q₂ := by
  simp only [isClassB_iff, ne_eq, evalEval_eq_zero_iff_of_associated h α β,
    natDegree_evalBivarXRingHom_of_associated h α]

/-- Associate invariance of `IsClassC`. -/
theorem isClassC_iff_of_associated {α β : F} {q₁ q₂ : F[X][Y]} (h : Associated q₁ q₂) :
    IsClassC α β q₁ ↔ IsClassC α β q₂ := by
  obtain ⟨u, hu⟩ := associated_evalBivarXRingHom h α
  by_cases hq₁ : evalBivarXRingHom α q₁ = 0
  · exact ⟨fun hC ↦ absurd hq₁ hC.evalBivarXRingHom_ne_zero,
      fun hC ↦ absurd (by simp [hu, hq₁]) hC.evalBivarXRingHom_ne_zero⟩
  · have hq₂ : evalBivarXRingHom α q₂ ≠ 0 := hu ▸ mul_ne_zero (C_ne_zero.mpr u.ne_zero) hq₁
    obtain ⟨hm, hc⟩ := localRoot_of_associated h α β
    rw [isClassC_iff_localRoot hq₁, isClassC_iff_localRoot hq₂, hm, hc]

/-- Associate invariance of `IsClassD`. -/
theorem isClassD_iff_of_associated {α β : F} {q₁ q₂ : F[X][Y]} (h : Associated q₁ q₂) :
    IsClassD α β q₁ ↔ IsClassD α β q₂ := by
  simp only [isClassD_iff, ne_eq, evalEval_eq_zero_iff_of_associated h α β,
    natDegree_evalBivarXRingHom_of_associated h α]

/-- Multiplicative closure of `IsClassA α β`. -/
theorem IsClassA.mul {α β : F} {q₁ q₂ : F[X][Y]} (h₁ : IsClassA α β q₁)
    (h₂ : IsClassA α β q₂) : IsClassA α β (q₁ * q₂) := by
  have hq₁ := h₁.evalBivarXRingHom_ne_zero; have hq₂ := h₂.evalBivarXRingHom_ne_zero
  have hq₁₂ : evalBivarXRingHom α (q₁ * q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq₁ hq₂
  rw [isClassA_iff_localRoot hq₁] at h₁; rw [isClassA_iff_localRoot hq₂] at h₂
  rw [isClassA_iff_localRoot hq₁₂, localRootMult_mul hq₁ hq₂,
    natDegree_localRootCofactor_mul hq₁ hq₂]; omega

/-- Multiplicative closure of `IsClassB α β`. -/
theorem IsClassB.mul {α β : F} {q₁ q₂ : F[X][Y]} (h₁ : IsClassB α β q₁)
    (h₂ : IsClassB α β q₂) : IsClassB α β (q₁ * q₂) := by
  have hq₁ := h₁.evalBivarXRingHom_ne_zero; have hq₂ := h₂.evalBivarXRingHom_ne_zero
  have hq₁₂ : evalBivarXRingHom α (q₁ * q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq₁ hq₂
  rw [isClassB_iff_localRoot hq₁] at h₁; rw [isClassB_iff_localRoot hq₂] at h₂
  rw [isClassB_iff_localRoot hq₁₂, localRootMult_mul hq₁ hq₂,
    natDegree_localRootCofactor_mul hq₁ hq₂]; omega

/-- Multiplicative closure of `IsClassC α β`. -/
theorem IsClassC.mul {α β : F} {q₁ q₂ : F[X][Y]} (h₁ : IsClassC α β q₁)
    (h₂ : IsClassC α β q₂) : IsClassC α β (q₁ * q₂) := by
  have hq₁ := h₁.evalBivarXRingHom_ne_zero; have hq₂ := h₂.evalBivarXRingHom_ne_zero
  have hq₁₂ : evalBivarXRingHom α (q₁ * q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq₁ hq₂
  rw [isClassC_iff_localRoot hq₁] at h₁; rw [isClassC_iff_localRoot hq₂] at h₂
  rw [isClassC_iff_localRoot hq₁₂, localRootMult_mul hq₁ hq₂,
    natDegree_localRootCofactor_mul hq₁ hq₂]; omega

/-- Multiplicative closure of `IsClassD α β`. -/
theorem IsClassD.mul {α β : F} {q₁ q₂ : F[X][Y]} (h₁ : IsClassD α β q₁)
    (h₂ : IsClassD α β q₂) : IsClassD α β (q₁ * q₂) := by
  have hq₁ := h₁.evalBivarXRingHom_ne_zero; have hq₂ := h₂.evalBivarXRingHom_ne_zero
  have hq₁₂ : evalBivarXRingHom α (q₁ * q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq₁ hq₂
  rw [isClassD_iff_localRoot hq₁] at h₁; rw [isClassD_iff_localRoot hq₂] at h₂
  rw [isClassD_iff_localRoot hq₁₂, localRootMult_mul hq₁ hq₂,
    natDegree_localRootCofactor_mul hq₁ hq₂]; omega

theorem isClassD_one (α β : F) : IsClassD α β (1 : F[X][Y]) := by simp [isClassD_iff]

/-- A linear factor `Y - C f` belongs to `IsClassA α β` iff `f(α) = β`. -/
theorem isClassA_Y_sub_C_iff {α β : F} {f : F[X]} :
    IsClassA α β (Y - C f) ↔ f.eval α = β := by
  have hspec : evalBivarXRingHom α (Y - C f) = X - C (f.eval α) := by simp
  rw [isClassA_iff]
  constructor
  · rintro ⟨_, γ, m, _, hm, hfact⟩
    rw [hspec] at hfact
    have hroot : (X - C (f.eval α)).eval β = 0 := by
      rw [hfact, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C, sub_self,
        zero_pow (by omega), mul_zero]
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hroot
    exact hroot.symm
  · intro heq
    exact ⟨by rw [hspec, natDegree_X_sub_C], 1, 1, one_ne_zero, le_rfl,
      by rw [hspec, heq, C_1, one_mul, pow_one]⟩

/-- A linear factor `Y - C f` belongs to `IsClassB α β` iff `f(α) ≠ β`. -/
theorem isClassB_Y_sub_C_iff {α β : F} {f : F[X]} :
    IsClassB α β (Y - C f) ↔ f.eval α ≠ β := by
  have hspec : evalBivarXRingHom α (Y - C f) = X - C (f.eval α) := by simp
  rw [isClassB_iff, ← eval_evalBivarXRingHom, hspec, natDegree_X_sub_C, eval_sub, eval_X, eval_C,
    sub_ne_zero, ne_comm]; simp

theorem not_isClassC_Y_sub_C (α β : F) (f : F[X]) : ¬ IsClassC α β (Y - C f) := by
  intro hC
  have h2 := hC.two_le_natDegree_evalBivarXRingHom
  have h1 : (evalBivarXRingHom α (Y - C f)).natDegree = 1 := by simp
  omega

theorem not_isClassD_Y_sub_C (α β : F) (f : F[X]) : ¬ IsClassD α β (Y - C f) :=
  not_isClassD_of_monic (monic_X_sub_C f) (by rw [natDegree_X_sub_C])

end LocalFactorClasses

end Papers.arxiv_2511_05176
