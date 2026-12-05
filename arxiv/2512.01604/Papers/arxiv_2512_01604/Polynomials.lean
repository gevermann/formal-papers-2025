module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Feng, Liang Feng Zhang, "On the
   Context-Hiding Property of Shamir-Based Homomorphic Secret Sharing", arXiv:2512.01604,
   https://arxiv.org/abs/2512.01604. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2512_01604.Monomials
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Equivalence of Polynomials and Context Hiding

Formalization of Section 5 (`main.tex:507-629`) of
*On the Context-Hiding Property of Shamir-Based Homomorphic Secret Sharing*
by Shuai Feng and Liang Feng Zhang (`arXiv:2512.01604`).

## Main definitions

- `Papers.arxiv_2512_01604.EquivTransform`: equivalence transformation
  `S = (α, β, γ, L, c, e) ∈ F^* × F × F × GL_n(F) × F^n × F^n`
  (Definition 6, `main.tex:516-518`).
- `Papers.arxiv_2512_01604.DomainPolyEquiv`: literal Definition 6 (`main.tex:511-523`),
  requiring Eq. (2) only for `x ∈ D_g`.
- `Papers.arxiv_2512_01604.PolyEquiv`: global polynomial equivalence, strengthening Eq. (2)
  to hold for all `x ∈ F^n` (matching the substitution on Shamir shares in `main.tex:599`).
- `Papers.arxiv_2512_01604.affineMultilinearPoly`: affine-transformed multilinear polynomial
  from the application example (`main.tex:619-628`).

## Main results

- `domainPolyEquiv_equivalence` and `polyEquiv_equivalence` (Lemma 1,
  `main.tex:526-555`): reflexivity, symmetry, and transitivity of both equivalence relations.
- `theorem_equiv_literal_perfect_counterexample` and
  `theorem_equiv_literal_asymptotic_counterexample`: public standard-axiom counterexamples
  showing that under literal Definition 6 (`DomainPolyEquiv`, requiring Eq. (2) only on `D_g`),
  Theorem 5 fails for `f(x_1, x_2) = x_2^2` and `g(x_1, x_2) = x_1 x_2`
  on `D_f = D_g = {(x_1, 0)}`, even when both polynomials have degree `2`.
- `shamirITHSS_perfectlyContextHiding_iff_of_polyEquiv` and
  `shamirITHSS_contextHiding_iff_of_polyEquiv` (Theorem 5,
  `main.tex:560-615`, under the repaired global Eq. (2)): Shamir-based IT-HSS is (perfectly)
  context-hiding for `(f, D_f)` iff it is (perfectly) context-hiding for `(g, D_g)`.
- `shamirITHSS_not_perfectlyContextHiding_affineMultilinear` and
  `shamirITHSS_not_contextHiding_affineMultilinear`: application corollary (`main.tex:619-628`).
- Joint non-vacuity witnesses on `ZMod 5` and `ZMod 7`.
-/

public section

namespace Papers.arxiv_2512_01604

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped NNReal ENNReal

/-- An equivalence transformation
`S = (α, β, γ, L, c, e) ∈ F^* × F × F × GL_n(F) × F^n × F^n`
between `n`-variate polynomials (Definition 6, `main.tex:516-518`). -/
@[ext]
structure EquivTransform (F : Type*) [CommRing F] (n : ℕ) where
  /-- Nonzero multiplicative output scaling `α ∈ F^*`. -/
  α : Fˣ
  /-- Inner additive output shift `β ∈ F`. -/
  β : F
  /-- Outer additive output shift `γ ∈ F`. -/
  γ : F
  /-- Invertible linear input map `L ∈ GL_n(F)`. -/
  L : Matrix.GeneralLinearGroup (Fin n) F
  /-- Pre-linear input shift `c ∈ F^n`. -/
  c : Fin n → F
  /-- Post-linear input shift `e ∈ F^n`. -/
  e : Fin n → F

namespace EquivTransform

/-- Identity equivalence transformation `(1, 0, 0, I, 0, 0)` (`main.tex:538-539`). -/
@[expose]
def refl (F : Type*) [CommRing F] (n : ℕ) : EquivTransform F n where
  α := 1
  β := 0
  γ := 0
  L := 1
  c := 0
  e := 0

variable {F : Type*} [CommRing F] {n : ℕ}

/-- The affine input map `x ↦ (x + c) L + e` (`main.tex:520`). -/
@[expose]
def applyInput (S : EquivTransform F n) (x : Fin n → F) : Fin n → F :=
  Matrix.vecMul (x + S.c) S.L.1 + S.e

/-- The affine output map `y ↦ α (y + β) + γ` (`main.tex:521`). -/
@[expose]
def applyOutput (S : EquivTransform F n) (y : F) : F :=
  S.α.1 * (y + S.β) + S.γ

/-- Entrywise application of `S.applyOutput` to an `m`-server output-share vector
(`main.tex:606`). -/
@[expose]
def applyOutputVec (S : EquivTransform F n) {m : ℕ} (y : Fin m → F) : Fin m → F :=
  fun j ↦ S.applyOutput (y j)

/-- Inverse equivalence transformation `(α⁻¹, -γ, -β, L⁻¹, -e, -c)` (`main.tex:544-545`). -/
@[expose]
def symm (S : EquivTransform F n) : EquivTransform F n where
  α := S.α⁻¹
  β := -S.γ
  γ := -S.β
  L := S.L⁻¹
  c := -S.e
  e := -S.c

/-- Composition of equivalence transformations from `(f, D_f) ≡ (g, D_g)` and
`(g, D_g) ≡ (h, D_h)` (`main.tex:553`). -/
@[expose]
def trans (S₁ S₂ : EquivTransform F n) : EquivTransform F n where
  α := S₂.α * S₁.α
  β := S₁.β
  γ := S₂.α.1 * S₁.γ + S₂.α.1 * S₂.β + S₂.γ
  L := S₂.L * S₁.L
  c := S₂.c
  e := Matrix.vecMul (S₂.e + S₁.c) S₁.L.1 + S₁.e

@[simp]
theorem applyInput_refl (x : Fin n → F) : (refl F n).applyInput x = x := by
  simp [refl, applyInput]

@[simp]
theorem applyOutput_refl (y : F) : (refl F n).applyOutput y = y := by
  simp [refl, applyOutput]

@[simp]
theorem applyInput_symm_applyInput (S : EquivTransform F n) (x : Fin n → F) :
    S.symm.applyInput (S.applyInput x) = x := by
  simp only [symm, applyInput]
  have hcancel : Matrix.vecMul (x + S.c) S.L.1 + S.e + -S.e = Matrix.vecMul (x + S.c) S.L.1 := by
    abel
  rw [hcancel, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  abel

@[simp]
theorem applyInput_applyInput_symm (S : EquivTransform F n) (y : Fin n → F) :
    S.applyInput (S.symm.applyInput y) = y := by
  simp only [symm, applyInput]
  have hcancel : Matrix.vecMul (y + -S.e) (S.L⁻¹).1 + -S.c + S.c =
      Matrix.vecMul (y + -S.e) (S.L⁻¹).1 := by
    abel
  rw [hcancel, Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
  abel

@[simp]
theorem applyOutput_symm_applyOutput (S : EquivTransform F n) (y : F) :
    S.symm.applyOutput (S.applyOutput y) = y := by
  simp only [symm, applyOutput]
  have h1 : S.α.1 * (y + S.β) + S.γ + -S.γ = S.α.1 * (y + S.β) := by ring
  rw [h1, ← mul_assoc, Units.inv_mul, one_mul]
  ring

@[simp]
theorem applyOutput_applyOutput_symm (S : EquivTransform F n) (z : F) :
    S.applyOutput (S.symm.applyOutput z) = z := by
  simp only [symm, applyOutput]
  have h1 : (S.α⁻¹).1 * (z + -S.γ) + -S.β + S.β = (S.α⁻¹).1 * (z + -S.γ) := by ring
  rw [h1, ← mul_assoc, Units.mul_inv, one_mul]
  ring

theorem applyInput_trans (S₁ S₂ : EquivTransform F n) (x : Fin n → F) :
    (S₁.trans S₂).applyInput x = S₁.applyInput (S₂.applyInput x) := by
  simp only [trans, applyInput, Matrix.GeneralLinearGroup.coe_mul, ← Matrix.vecMul_vecMul,
    Matrix.add_vecMul]
  abel

theorem applyOutput_trans (S₁ S₂ : EquivTransform F n) (y : F) :
    (S₁.trans S₂).applyOutput y = S₂.applyOutput (S₁.applyOutput y) := by
  simp only [trans, applyOutput, Units.val_mul]
  ring

/-- The affine input transformation bundled as a bijection `F^n ≃ F^n`. -/
@[expose]
def inputEquiv (S : EquivTransform F n) : (Fin n → F) ≃ (Fin n → F) where
  toFun := S.applyInput
  invFun := S.symm.applyInput
  left_inv := S.applyInput_symm_applyInput
  right_inv := S.applyInput_applyInput_symm

/-- Entrywise output transformation bundled as a bijection `F^m ≃ F^m`. -/
@[expose]
def outputVecEquiv (S : EquivTransform F n) (m : ℕ) : (Fin m → F) ≃ (Fin m → F) where
  toFun := S.applyOutputVec
  invFun := S.symm.applyOutputVec
  left_inv y := by
    funext j
    exact S.applyOutput_symm_applyOutput (y j)
  right_inv z := by
    funext j
    exact S.applyOutput_applyOutput_symm (z j)

end EquivTransform

/-! ### Definition 6 (`main.tex:511-523`) and Lemma 1 (`\label{prop_eq}`, `main.tex:526-555`) -/

/-- Literal **Definition 6** (`main.tex:511-523`): `(f, D_f)` and `(g, D_g)` are domain-equivalent
if there is an equivalence transformation `S` mapping `D_g` onto `D_f` such that Eq. (2) holds
for all `x ∈ D_g`. As shown below in `theorem_equiv_literal_perfect_counterexample`, this
domain-restricted version does not preserve Shamir IT-HSS context hiding when `D_g ⊊ F^n`. -/
@[expose]
def DomainPolyEquiv {F : Type*} [CommRing F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) (Df : Set (Fin n → F))
    (g : MvPolynomial (Fin n) F) (Dg : Set (Fin n → F)) : Prop :=
  ∃ S : EquivTransform F n,
    Df = S.applyInput '' Dg ∧
    ∀ x ∈ Dg, MvPolynomial.eval x g = S.applyOutput (MvPolynomial.eval (S.applyInput x) f)

/-- Repaired **Definition 6** (global polynomial equivalence): strengthens Eq. (2) of Definition 6
to hold for all `x ∈ F^n`, matching the evaluation of `g` on arbitrary Shamir input shares in the
proof of Theorem 5 (`main.tex:599`). Coincides with `DomainPolyEquiv` whenever `D_g = Set.univ`. -/
@[expose]
def PolyEquiv {F : Type*} [CommRing F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) (Df : Set (Fin n → F))
    (g : MvPolynomial (Fin n) F) (Dg : Set (Fin n → F)) : Prop :=
  ∃ S : EquivTransform F n,
    Df = S.applyInput '' Dg ∧
    ∀ x : Fin n → F, MvPolynomial.eval x g = S.applyOutput (MvPolynomial.eval (S.applyInput x) f)

/-- Global polynomial equivalence implies literal domain-restricted equivalence. -/
theorem PolyEquiv.toDomainPolyEquiv {F : Type*} [CommRing F] {n : ℕ}
    {f g : MvPolynomial (Fin n) F} {Df Dg : Set (Fin n → F)}
    (h : PolyEquiv f Df g Dg) : DomainPolyEquiv f Df g Dg := by
  obtain ⟨S, hdom, heq⟩ := h
  exact ⟨S, hdom, fun x _ ↦ heq x⟩

/-- On the full domain `D_g = F^n`, global and literal Definition 6 coincide. -/
theorem polyEquiv_iff_domainPolyEquiv_univ {F : Type*} [CommRing F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) (Df : Set (Fin n → F)) (g : MvPolynomial (Fin n) F) :
    PolyEquiv f Df g Set.univ ↔ DomainPolyEquiv f Df g Set.univ := by
  constructor
  · exact PolyEquiv.toDomainPolyEquiv
  · rintro ⟨S, hdom, heq⟩
    exact ⟨S, hdom, fun x ↦ heq x trivial⟩

private theorem image_symm_eq {F : Type*} [CommRing F] {n : ℕ}
    (S : EquivTransform F n) {Df Dg : Set (Fin n → F)} (hdom : Df = S.applyInput '' Dg) :
    Dg = S.symm.applyInput '' Df := by
  ext x
  constructor
  · intro hx
    refine ⟨S.applyInput x, ?_, S.applyInput_symm_applyInput x⟩
    rw [hdom]
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [hdom] at hy
    obtain ⟨x', hx', rfl⟩ := hy
    simpa using hx'

/-- **Lemma 1 (1) — Reflexivity** (`\label{prop_eq}`, `main.tex:529-530`) for `DomainPolyEquiv`. -/
theorem domainPolyEquiv_refl {F : Type*} [CommRing F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) (Df : Set (Fin n → F)) :
    DomainPolyEquiv f Df f Df := by
  refine ⟨EquivTransform.refl F n, ?_, fun x _ ↦ by simp⟩
  ext x
  simp

/-- **Lemma 1 (2) — Symmetry** (`\label{prop_eq}`, `main.tex:531`) for `DomainPolyEquiv`. -/
theorem domainPolyEquiv_symm {F : Type*} [CommRing F] {n : ℕ}
    {f g : MvPolynomial (Fin n) F} {Df Dg : Set (Fin n → F)}
    (h : DomainPolyEquiv f Df g Dg) : DomainPolyEquiv g Dg f Df := by
  obtain ⟨S, hdom, heq⟩ := h
  refine ⟨S.symm, image_symm_eq S hdom, ?_⟩
  intro y hy
  rw [hdom] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [S.applyInput_symm_applyInput, heq x hx, S.applyOutput_symm_applyOutput]

/-- **Lemma 1 (3) — Transitivity** (`\label{prop_eq}`, `main.tex:532-533`) for `DomainPolyEquiv`.
-/
theorem domainPolyEquiv_trans {F : Type*} [CommRing F] {n : ℕ}
    {f g h : MvPolynomial (Fin n) F} {Df Dg Dh : Set (Fin n → F)}
    (h₁ : DomainPolyEquiv f Df g Dg) (h₂ : DomainPolyEquiv g Dg h Dh) :
    DomainPolyEquiv f Df h Dh := by
  obtain ⟨S₁, hdom₁, heq₁⟩ := h₁
  obtain ⟨S₂, hdom₂, heq₂⟩ := h₂
  refine ⟨S₁.trans S₂, ?_, ?_⟩
  · rw [hdom₁, hdom₂, ← Set.image_comp]
    congr 1
    funext x
    exact (S₁.applyInput_trans S₂ x).symm
  · intro x hx
    have hx' : S₂.applyInput x ∈ Dg := by
      rw [hdom₂]
      exact ⟨x, hx, rfl⟩
    rw [heq₂ x hx, heq₁ (S₂.applyInput x) hx', S₁.applyInput_trans S₂ x,
      ← S₁.applyOutput_trans S₂]

/-- **Lemma 1** (`\label{prop_eq}`, `main.tex:526-555`) bundled as an `Equivalence` for
`DomainPolyEquiv`. -/
theorem domainPolyEquiv_equivalence (F : Type*) [CommRing F] (n : ℕ) :
    Equivalence fun p q : MvPolynomial (Fin n) F × Set (Fin n → F) ↦
      DomainPolyEquiv p.1 p.2 q.1 q.2 :=
  ⟨fun p ↦ domainPolyEquiv_refl p.1 p.2,
    fun h ↦ domainPolyEquiv_symm h,
    fun h₁ h₂ ↦ domainPolyEquiv_trans h₁ h₂⟩

/-- **Lemma 1 (1) — Reflexivity** (`\label{prop_eq}`, `main.tex:529-530`) for `PolyEquiv`. -/
theorem polyEquiv_refl {F : Type*} [CommRing F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) (Df : Set (Fin n → F)) :
    PolyEquiv f Df f Df := by
  refine ⟨EquivTransform.refl F n, ?_, fun x ↦ by simp⟩
  ext x
  simp

/-- **Lemma 1 (2) — Symmetry** (`\label{prop_eq}`, `main.tex:531`) for `PolyEquiv`. -/
theorem polyEquiv_symm {F : Type*} [CommRing F] {n : ℕ}
    {f g : MvPolynomial (Fin n) F} {Df Dg : Set (Fin n → F)}
    (h : PolyEquiv f Df g Dg) : PolyEquiv g Dg f Df := by
  obtain ⟨S, hdom, heq⟩ := h
  refine ⟨S.symm, image_symm_eq S hdom, ?_⟩
  intro y
  have h1 := heq (S.symm.applyInput y)
  rw [S.applyInput_applyInput_symm] at h1
  rw [h1, S.applyOutput_symm_applyOutput]

/-- **Lemma 1 (3) — Transitivity** (`\label{prop_eq}`, `main.tex:532-533`) for `PolyEquiv`. -/
theorem polyEquiv_trans {F : Type*} [CommRing F] {n : ℕ}
    {f g h : MvPolynomial (Fin n) F} {Df Dg Dh : Set (Fin n → F)}
    (h₁ : PolyEquiv f Df g Dg) (h₂ : PolyEquiv g Dg h Dh) :
    PolyEquiv f Df h Dh := by
  obtain ⟨S₁, hdom₁, heq₁⟩ := h₁
  obtain ⟨S₂, hdom₂, heq₂⟩ := h₂
  refine ⟨S₁.trans S₂, ?_, ?_⟩
  · rw [hdom₁, hdom₂, ← Set.image_comp]
    congr 1
    funext x
    exact (S₁.applyInput_trans S₂ x).symm
  · intro x
    rw [heq₂ x, heq₁ (S₂.applyInput x), S₁.applyInput_trans S₂ x, ← S₁.applyOutput_trans S₂]

/-- **Lemma 1** (`\label{prop_eq}`, `main.tex:526-555`) bundled as an `Equivalence` for
`PolyEquiv`. -/
theorem polyEquiv_equivalence (F : Type*) [CommRing F] (n : ℕ) :
    Equivalence fun p q : MvPolynomial (Fin n) F × Set (Fin n → F) ↦
      PolyEquiv p.1 p.2 q.1 q.2 :=
  ⟨fun p ↦ polyEquiv_refl p.1 p.2,
    fun h ↦ polyEquiv_symm h,
    fun h₁ h₂ ↦ polyEquiv_trans h₁ h₂⟩

/-! ### Counterexample to Literal Theorem 5 under `DomainPolyEquiv` -/

/-- Counterexample polynomial `f(x₁, x₂) = x₂²` (degree 2). -/
@[expose]
noncomputable def counterexampleF (F : Type*) [CommSemiring F] : MvPolynomial (Fin 2) F :=
  MvPolynomial.X 1 ^ 2

/-- Counterexample polynomial `g(x₁, x₂) = x₁ x₂` (degree 2). -/
@[expose]
noncomputable def counterexampleG (F : Type*) [CommSemiring F] : MvPolynomial (Fin 2) F :=
  MvPolynomial.X 0 * MvPolynomial.X 1

/-- Shared domain `D = { (x₁, x₂) ∈ F² | x₂ = 0 }` for the literal-Definition-6 counterexample. -/
@[expose]
def counterexampleDomain (F : Type*) [Zero F] : Set (Fin 2 → F) :=
  { x | x 1 = 0 }

/-- `counterexampleF` has total degree `2`. -/
theorem counterexampleF_totalDegree (F : Type*) [CommSemiring F] [Nontrivial F] :
    (counterexampleF F).totalDegree = 2 := by
  simp [counterexampleF, MvPolynomial.totalDegree_X_pow]

/-- `counterexampleG` has total degree `2`. -/
theorem counterexampleG_totalDegree (F : Type*) [CommSemiring F] [Nontrivial F] :
    (counterexampleG F).totalDegree = 2 := by
  have heq : counterexampleG F = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1)
      (1 : F) := by
    simp [counterexampleG, MvPolynomial.X]
  rw [heq, MvPolynomial.totalDegree_monomial _ (one_ne_zero : (1 : F) ≠ 0)]
  simp [Finsupp.sum_add_index']

/-- Under literal Definition 6 (`DomainPolyEquiv`), `(x₂², D)` and `(x₁ x₂, D)` are equivalent via
the identity transformation `S = (1, 0, 0, I, 0, 0)`. -/
theorem counterexample_domainPolyEquiv (F : Type*) [CommRing F] :
    DomainPolyEquiv (counterexampleF F) (counterexampleDomain F)
      (counterexampleG F) (counterexampleDomain F) := by
  refine ⟨EquivTransform.refl F 2, ?_, ?_⟩
  · ext x
    simp
  · intro x hx
    simp only [counterexampleDomain, Set.mem_ofPred_eq] at hx
    simp [counterexampleF, counterexampleG, hx]

/-- Shamir-based IT-HSS is perfectly context-hiding for `(x₂², D)`: because `x₂ = 0` on `D`,
the output shares depend only on the random sharing polynomial of `x₂` and not on `x₁`. -/
theorem counterexample_perfectlyContextHiding_F {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) :
    IsPerfectlyContextHiding (shamirITHSS params 2)
      (counterexampleF F) (counterexampleDomain F) := by
  rw [isPerfectlyContextHiding_iff_outShareDist_eq]
  intro x₀ hx₀ x₁ hx₁ _ _
  simp only [counterexampleDomain, Set.mem_ofPred_eq] at hx₀ hx₁
  simp [shamirITHSS_outShareDist, counterexampleF, hx₀, hx₁]

private theorem counterexampleG_eq_multilinear (F : Type*) [CommSemiring F] :
    counterexampleG F = multilinearMonomial F 2 :=
  (multilinearMonomial_two F).symm

/-- Shamir-based IT-HSS is not perfectly context-hiding for `(x₁ x₂, D)` whenever `1 ≤ t` and
`2t < m`, via the Theorem 2 Vandermonde distinguisher on `(0, 0), (1, 0) ∈ D`. -/
theorem counterexample_not_perfectlyContextHiding_G {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (ht : 1 ≤ params.threshold)
    (h2t : 2 * params.threshold < m) :
    ¬ IsPerfectlyContextHiding (shamirITHSS params 2)
        (counterexampleG F) (counterexampleDomain F) := by
  rw [counterexampleG_eq_multilinear]
  intro hperf
  have h0 : (0 : Fin 2 → F) ∈ counterexampleDomain F := rfl
  have h1 : Pi.single (0 : Fin 2) (1 : F) ∈ counterexampleDomain F := by
    simp [counterexampleDomain]
  have hge := multilinearAttackAdversary_adv_ge params le_rfl ht h2t
    (counterexampleDomain F) 0 h0 h1
  rw [hperf] at hge
  have hpos : (0 : ℝ≥0) < 1 / 2 ^ 2 := by positivity
  exact not_lt_of_ge hge hpos

/-- **Counterexample to literal Theorem 5 (perfect context hiding)** (`main.tex:511-523, 560-562`):
for `p = 5`, `m = 3`, `t = 1`, `d = 2`, the Shamir-based IT-HSS scheme is degree-2 correct and
`1`-private, both `f = x₂²` and `g = x₁ x₂` have degree `2`, `(f, D) ≡ (g, D)` holds under
literal Definition 6 (`DomainPolyEquiv`), `Π` is perfectly context-hiding for `(f, D)`, yet `Π`
is not perfectly context-hiding for `(g, D)`. -/
theorem theorem_equiv_literal_perfect_counterexample :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let scheme := shamirITHSSZp 5 2 3 1 (by omega) (by omega)
    scheme.IsCorrect 2 ∧ scheme.IsPrivate 1 ∧
      (counterexampleF (ZMod 5)).totalDegree = 2 ∧
      (counterexampleG (ZMod 5)).totalDegree = 2 ∧
      (counterexampleDomain (ZMod 5)).Nonempty ∧
      DomainPolyEquiv (counterexampleF (ZMod 5)) (counterexampleDomain (ZMod 5))
        (counterexampleG (ZMod 5)) (counterexampleDomain (ZMod 5)) ∧
      IsPerfectlyContextHiding scheme
        (counterexampleF (ZMod 5)) (counterexampleDomain (ZMod 5)) ∧
      ¬ IsPerfectlyContextHiding scheme
        (counterexampleG (ZMod 5)) (counterexampleDomain (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨shamirITHSS_isCorrect _ 2 2 (by decide), shamirITHSS_isPrivate _ 2,
    counterexampleF_totalDegree _, counterexampleG_totalDegree _,
    ⟨0, rfl⟩, counterexample_domainPolyEquiv _,
    counterexample_perfectlyContextHiding_F _,
    counterexample_not_perfectlyContextHiding_G _ (by decide) (by decide)⟩

/-- **Counterexample to literal Theorem 5 (asymptotic context hiding)**
(`main.tex:511-523, 560-562`): for any prime sequence `p(λ) > m(λ) ≥ 2 t(λ) + 1` with
`t(λ) ≥ 1`, `(x₂², D)` and `(x₁ x₂, D)` are degree-2 polynomials equivalent at every `λ` under
literal Definition 6 (`DomainPolyEquiv`), the scheme family is context-hiding for `(x₂², D)`,
yet it is not context-hiding for `(x₁ x₂, D)`. -/
theorem theorem_equiv_literal_asymptotic_counterexample
    (p m t : ℕ → ℕ) [∀ lam, Fact (p lam).Prime]
    (ht : ∀ lam, 1 ≤ t lam) (h2t : ∀ lam, 2 * t lam < m lam) (hm : ∀ lam, m lam < p lam) :
    let scheme := fun lam ↦ shamirITHSSZp (p lam) 2 (m lam) (t lam)
      (by have := ht lam; have := h2t lam; omega) (hm lam)
    (∀ lam, (counterexampleF (ZMod (p lam))).totalDegree = 2 ∧
      (counterexampleG (ZMod (p lam))).totalDegree = 2 ∧
      DomainPolyEquiv (counterexampleF (ZMod (p lam))) (counterexampleDomain (ZMod (p lam)))
        (counterexampleG (ZMod (p lam))) (counterexampleDomain (ZMod (p lam)))) ∧
    IsContextHidingFamily scheme
      (fun lam ↦ counterexampleF (ZMod (p lam)))
      (fun lam ↦ counterexampleDomain (ZMod (p lam))) ∧
    ¬ IsContextHidingFamily scheme
      (fun lam ↦ counterexampleG (ZMod (p lam)))
      (fun lam ↦ counterexampleDomain (ZMod (p lam))) := by
  refine ⟨fun lam ↦ ⟨counterexampleF_totalDegree _, counterexampleG_totalDegree _,
    counterexample_domainPolyEquiv _⟩, ?_, ?_⟩
  · exact isContextHidingFamily_of_perfect _ _ _ fun lam ↦
      counterexample_perfectlyContextHiding_F _
  · intro hch
    have hG : (fun lam ↦ counterexampleG (ZMod (p lam))) =
        fun lam ↦ multilinearMonomial (ZMod (p lam)) 2 :=
      funext fun lam ↦ counterexampleG_eq_multilinear (ZMod (p lam))
    rw [hG] at hch
    let params := fun lam ↦ shamirParams (p lam) (m lam) (t lam)
      (by have := ht lam; have := h2t lam; omega) (hm lam)
    let A : ∀ lam, ContextHidingAdversary (OutShare := ZMod (p lam)) (m := m lam)
        (multilinearMonomial (ZMod (p lam)) 2) (counterexampleDomain (ZMod (p lam))) :=
      fun lam ↦ multilinearAttackAdversary (params lam) le_rfl (ht lam) (h2t lam)
        (counterexampleDomain (ZMod (p lam))) 0 rfl (by simp [counterexampleDomain])
    have hnegl := hch A
    have hge : ∀ lam, (1 / 2 ^ 2 : ℝ≥0) ≤
        contextHidingAdv (shamirITHSS (params lam) 2)
          (multilinearMonomial (ZMod (p lam)) 2)
          (counterexampleDomain (ZMod (p lam))) (A lam) :=
      fun lam ↦ multilinearAttackAdversary_adv_ge (params lam) le_rfl (ht lam) (h2t lam)
        (counterexampleDomain (ZMod (p lam))) 0 rfl (by simp [counterexampleDomain])
    exact Cslib.Crypto.not_negligible_const (by positivity)
      (Cslib.Crypto.negligible_of_le hnegl hge)

/-! ### Repaired Theorem 5 (`\label{thm_equiv}`, `main.tex:560-615`) -/

private def vecMulRandomness {F : Type*} [Field F] {m n : ℕ}
    (params : Shamir.Params F (Fin m))
    (r : Fin n → Shamir.Randomness params) (M : Matrix (Fin n) (Fin n) F) :
    Fin n → Shamir.Randomness params :=
  fun k u ↦ ∑ i : Fin n, r i u * M i k

private theorem vecMulRandomness_mul {F : Type*} [Field F] {m n : ℕ}
    (params : Shamir.Params F (Fin m)) (r : Fin n → Shamir.Randomness params)
    (M₁ M₂ : Matrix (Fin n) (Fin n) F) :
    vecMulRandomness params (vecMulRandomness params r M₁) M₂ =
      vecMulRandomness params r (M₁ * M₂) := by
  funext k u
  simp only [vecMulRandomness, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _

private theorem vecMulRandomness_one {F : Type*} [Field F] {m n : ℕ}
    (params : Shamir.Params F (Fin m)) (r : Fin n → Shamir.Randomness params) :
    vecMulRandomness params r 1 = r := by
  funext k u
  simp [vecMulRandomness, Matrix.one_apply]

private def randomnessLinearEquiv {F : Type*} [Field F] {m n : ℕ}
    (params : Shamir.Params F (Fin m)) (L : Matrix.GeneralLinearGroup (Fin n) F) :
    (Fin n → Shamir.Randomness params) ≃ (Fin n → Shamir.Randomness params) where
  toFun r := vecMulRandomness params r (L⁻¹).1
  invFun r := vecMulRandomness params r L.1
  left_inv r := by
    dsimp only
    rw [vecMulRandomness_mul, Units.inv_mul, vecMulRandomness_one]
  right_inv r := by
    dsimp only
    rw [vecMulRandomness_mul, Units.mul_inv, vecMulRandomness_one]

private theorem applyInput_share_eq {F : Type*} [Field F] {m n : ℕ}
    (params : Shamir.Params F (Fin m)) (S : EquivTransform F n)
    (rbar : Fin n → Shamir.Randomness params) (x : Fin n → F) (j : Fin m) :
    S.applyInput (fun i ↦ Shamir.share params (vecMulRandomness params rbar (S.L⁻¹).1 i) (x i) j) =
      fun k ↦ Shamir.share params (rbar k) (S.applyInput x k) j := by
  funext k
  simp only [EquivTransform.applyInput, Pi.add_apply, Matrix.vecMul, dotProduct]
  have h1 :
      (∑ i : Fin n,
          (Shamir.share params (vecMulRandomness params rbar (S.L⁻¹).1 i) (x i) j + S.c i) *
            S.L.1 i k) =
        ∑ i : Fin n,
          Shamir.share params
            (S.L.1 i k • vecMulRandomness params rbar (S.L⁻¹).1 i)
            (S.L.1 i k * (x i + S.c i)) j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Shamir.share_add_const, mul_comm, ← Shamir.share_smul]
  rw [h1, ← Shamir.share_sum, ← Shamir.share_add_const]
  have hr :
      (∑ i : Fin n, S.L.1 i k • vecMulRandomness params rbar (S.L⁻¹).1 i) = rbar k := by
    have hmul :
        vecMulRandomness params (vecMulRandomness params rbar (S.L⁻¹).1) S.L.1 = rbar := by
      rw [vecMulRandomness_mul, Units.inv_mul, vecMulRandomness_one]
    have hk := congrFun hmul k
    funext u
    have hku := congrFun hk u
    simpa [vecMulRandomness, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hku
  have hs :
      (∑ i : Fin n, S.L.1 i k * (x i + S.c i)) + S.e k =
        (∑ i : Fin n, (x i + S.c i) * S.L.1 i k) + S.e k := by
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hr, hs]

/-- Pushforward identity for output-share distributions under a global equivalence transformation
(`main.tex:595-608`): `OutShareDist(g, x) = (OutShareDist(f, S.applyInput x)).map S.applyOutputVec`.
-/
theorem outShareDist_map_of_polyEquiv {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (params : Shamir.Params F (Fin m)) {f g : MvPolynomial (Fin n) F} (S : EquivTransform F n)
    (heq : ∀ x : Fin n → F,
      MvPolynomial.eval x g = S.applyOutput (MvPolynomial.eval (S.applyInput x) f))
    (x : Fin n → F) :
    (shamirITHSS params n).outShareDist g x =
      ((shamirITHSS params n).outShareDist f (S.applyInput x)).map S.applyOutputVec := by
  rw [shamirITHSS_outShareDist, shamirITHSS_outShareDist, PMF.map_comp]
  conv_lhs => rw [← PMF.uniformOfFintype_map_equiv (randomnessLinearEquiv params S.L), PMF.map_comp]
  congr 1
  funext rbar j
  simp only [Function.comp_def, EquivTransform.applyOutputVec, randomnessLinearEquiv,
    Equiv.coe_fn_mk]
  rw [heq, applyInput_share_eq]

/-- Exact probability-mass identity from the proof of Theorem 5 (`main.tex:611`):
`Pr[(y_j) = z] = Pr[(ȳ_j) = α⁻¹ (z - γ·1) - β·1]`. -/
theorem outShareDist_apply_of_polyEquiv {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (params : Shamir.Params F (Fin m)) {f g : MvPolynomial (Fin n) F} (S : EquivTransform F n)
    (heq : ∀ x : Fin n → F,
      MvPolynomial.eval x g = S.applyOutput (MvPolynomial.eval (S.applyInput x) f))
    (x : Fin n → F) (z : Fin m → F) :
    (shamirITHSS params n).outShareDist g x z =
      (shamirITHSS params n).outShareDist f (S.applyInput x) (S.symm.applyOutputVec z) := by
  rw [outShareDist_map_of_polyEquiv params S heq x, PMF.map_apply]
  rw [tsum_eq_single (S.symm.applyOutputVec z)]
  · have hinv : S.applyOutputVec (S.symm.applyOutputVec z) = z :=
      (S.outputVecEquiv m).right_inv z
    simp [hinv]
  · intro y hy
    have hne : z ≠ S.applyOutputVec y := fun h ↦ hy ((S.outputVecEquiv m).injective (by
      simpa [EquivTransform.outputVecEquiv] using h.symm.trans
        ((S.outputVecEquiv m).right_inv z).symm))
    simp [hne]

/-- Reduction mapping any context-hiding adversary for `(g, D_g)` to a context-hiding adversary
for `(f, D_f)` with identical advantage whenever `(f, D_f) ≡ (g, D_g)` globally. -/
noncomputable def reduceAdversaryOfPolyEquiv {F : Type*} [Field F] {m n : ℕ}
    {f g : MvPolynomial (Fin n) F} {Df Dg : Set (Fin n → F)} (S : EquivTransform F n)
    (hdom : Df = S.applyInput '' Dg)
    (heq : ∀ x : Fin n → F,
      MvPolynomial.eval x g = S.applyOutput (MvPolynomial.eval (S.applyInput x) f))
    (A : ContextHidingAdversary (OutShare := F) (m := m) g Dg) :
    ContextHidingAdversary (OutShare := F) (m := m) f Df where
  x₀ := S.applyInput A.x₀
  x₁ := S.applyInput A.x₁
  hx₀ := by
    rw [hdom]
    exact ⟨A.x₀, A.hx₀, rfl⟩
  hx₁ := by
    rw [hdom]
    exact ⟨A.x₁, A.hx₁, rfl⟩
  hne := fun h ↦ A.hne (S.inputEquiv.injective h)
  heval := by
    have h0 := heq A.x₀
    have h1 := heq A.x₁
    have hgx := A.heval
    rw [h0, h1] at hgx
    have hinv := congrArg S.symm.applyOutput hgx
    simpa [EquivTransform.applyOutput_symm_applyOutput] using hinv
  guess := fun ybar ↦ A.guess (S.applyOutputVec ybar)

/-- The reduced adversary has the exact same experiment distribution and advantage. -/
theorem contextHidingAdv_reduceAdversaryOfPolyEquiv {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (params : Shamir.Params F (Fin m)) {f g : MvPolynomial (Fin n) F} {Df Dg : Set (Fin n → F)}
    (S : EquivTransform F n) (hdom : Df = S.applyInput '' Dg)
    (heq : ∀ x : Fin n → F,
      MvPolynomial.eval x g = S.applyOutput (MvPolynomial.eval (S.applyInput x) f))
    (A : ContextHidingAdversary (OutShare := F) (m := m) g Dg) :
    contextHidingAdv (shamirITHSS params n) g Dg A =
      contextHidingAdv (shamirITHSS params n) f Df
        (reduceAdversaryOfPolyEquiv S hdom heq A) :=
  contextHidingAdv_eq_of_outShareDist_map (shamirITHSS params n) (shamirITHSS params n)
    g f Dg Df A (reduceAdversaryOfPolyEquiv S hdom heq A) S.applyOutputVec
    (outShareDist_map_of_polyEquiv params S heq A.x₀)
    (outShareDist_map_of_polyEquiv params S heq A.x₁)
    (fun _ ↦ rfl)

/-- **Theorem 5 (perfect context hiding)** (`\label{thm_equiv}`, `main.tex:560-615`, under global
`PolyEquiv`): if `(f, D_f) ≡ (g, D_g)` globally, then Shamir-based IT-HSS is perfectly
context-hiding for `(f, D_f)` if and only if it is perfectly context-hiding for `(g, D_g)`. -/
theorem shamirITHSS_perfectlyContextHiding_iff_of_polyEquiv {F : Type*} [Field F] [Fintype F]
    {m n : ℕ} (params : Shamir.Params F (Fin m)) {f g : MvPolynomial (Fin n) F}
    {Df Dg : Set (Fin n → F)} (hequiv : PolyEquiv f Df g Dg) :
    IsPerfectlyContextHiding (shamirITHSS params n) f Df ↔
      IsPerfectlyContextHiding (shamirITHSS params n) g Dg := by
  have hdir : ∀ {f' g' : MvPolynomial (Fin n) F} {Df' Dg' : Set (Fin n → F)},
      PolyEquiv f' Df' g' Dg' →
        IsPerfectlyContextHiding (shamirITHSS params n) f' Df' →
          IsPerfectlyContextHiding (shamirITHSS params n) g' Dg' := by
    intro f' g' Df' Dg' ⟨S, hdom, heq⟩ hperf A
    rw [contextHidingAdv_reduceAdversaryOfPolyEquiv params S hdom heq A]
    exact hperf (reduceAdversaryOfPolyEquiv S hdom heq A)
  exact ⟨hdir hequiv, hdir (polyEquiv_symm hequiv)⟩

/-- **Theorem 5 (asymptotic context hiding)** (`\label{thm_equiv}`, `main.tex:560-615`, under
global `PolyEquiv`): if `(f_λ, D_{f_λ}) ≡ (g_λ, D_{g_λ})` globally at every security parameter
`λ`, then a Shamir-based IT-HSS family is context-hiding for `(f, D_f)` if and only if it is
context-hiding for `(g, D_g)`. -/
theorem shamirITHSS_contextHiding_iff_of_polyEquiv {F : ℕ → Type*}
    [∀ lam, Field (F lam)] [∀ lam, Fintype (F lam)] {n m : ℕ → ℕ}
    (params : ∀ lam, Shamir.Params (F lam) (Fin (m lam)))
    (f g : ∀ lam, MvPolynomial (Fin (n lam)) (F lam))
    (Df Dg : ∀ lam, Set (Fin (n lam) → F lam))
    (hequiv : ∀ lam, PolyEquiv (f lam) (Df lam) (g lam) (Dg lam)) :
    IsContextHidingFamily (fun lam ↦ shamirITHSS (params lam) (n lam)) f Df ↔
      IsContextHidingFamily (fun lam ↦ shamirITHSS (params lam) (n lam)) g Dg := by
  have hdir : ∀ (f' g' : ∀ lam, MvPolynomial (Fin (n lam)) (F lam))
      (Df' Dg' : ∀ lam, Set (Fin (n lam) → F lam)),
      (∀ lam, PolyEquiv (f' lam) (Df' lam) (g' lam) (Dg' lam)) →
        IsContextHidingFamily (fun lam ↦ shamirITHSS (params lam) (n lam)) f' Df' →
          IsContextHidingFamily (fun lam ↦ shamirITHSS (params lam) (n lam)) g' Dg' := by
    intro f' g' Df' Dg' heq_all hch A
    let S : ∀ lam, EquivTransform (F lam) (n lam) := fun lam ↦ Classical.choose (heq_all lam)
    have hS : ∀ lam, Df' lam = (S lam).applyInput '' Dg' lam ∧
        ∀ x : Fin (n lam) → F lam,
          MvPolynomial.eval x (g' lam) =
            (S lam).applyOutput (MvPolynomial.eval ((S lam).applyInput x) (f' lam)) :=
      fun lam ↦ Classical.choose_spec (heq_all lam)
    let A' : ∀ lam, ContextHidingAdversary (OutShare := F lam) (m := m lam) (f' lam) (Df' lam) :=
      fun lam ↦ reduceAdversaryOfPolyEquiv (S lam) (hS lam).1 (hS lam).2 (A lam)
    have heq_adv :
        (fun lam ↦ contextHidingAdv (shamirITHSS (params lam) (n lam))
            (g' lam) (Dg' lam) (A lam)) =
          (fun lam ↦ contextHidingAdv (shamirITHSS (params lam) (n lam))
            (f' lam) (Df' lam) (A' lam)) := by
      funext lam
      exact contextHidingAdv_reduceAdversaryOfPolyEquiv (params lam) (S lam)
        (hS lam).1 (hS lam).2 (A lam)
    rw [heq_adv]
    exact hch A'
  exact ⟨hdir f g Df Dg hequiv, hdir g f Dg Df fun lam ↦ polyEquiv_symm (hequiv lam)⟩

/-! ### Application Example (`main.tex:619-628`) -/

/-- The affine-transformed multilinear polynomial
`g(x) = α (∏_{i=1}^d ((x + c) l_i^⊤ + e_i) + β) + γ` from the application of Theorem 5
(`main.tex:622-628`). -/
@[expose]
noncomputable def affineMultilinearPoly {F : Type*} [CommRing F] {d : ℕ}
    (S : EquivTransform F d) : MvPolynomial (Fin d) F :=
  MvPolynomial.C S.α.1 *
      ((∏ i : Fin d,
          ((∑ k : Fin d, (MvPolynomial.X k + MvPolynomial.C (S.c k)) *
            MvPolynomial.C (S.L.1 k i)) + MvPolynomial.C (S.e i))) + MvPolynomial.C S.β) +
    MvPolynomial.C S.γ

/-- `affineMultilinearPoly S` evaluates identically to `S.applyOutput (f(S.applyInput x))` for
`f(x) = ∏_{i=1}^d x_i`. -/
theorem eval_affineMultilinearPoly {F : Type*} [CommRing F] {d : ℕ}
    (S : EquivTransform F d) (x : Fin d → F) :
    MvPolynomial.eval x (affineMultilinearPoly S) =
      S.applyOutput (MvPolynomial.eval (S.applyInput x) (multilinearMonomial F d)) := by
  simp [affineMultilinearPoly, EquivTransform.applyOutput, EquivTransform.applyInput,
    Matrix.vecMul, dotProduct]

/-- `(∏_{i=1}^d x_i, F^d)` is globally equivalent to `(affineMultilinearPoly S, F^d)`
(`main.tex:622-627`). -/
theorem polyEquiv_multilinear_affineMultilinear {F : Type*} [CommRing F] {d : ℕ}
    (S : EquivTransform F d) :
    PolyEquiv (multilinearMonomial F d) Set.univ (affineMultilinearPoly S) Set.univ := by
  refine ⟨S, ?_, fun x ↦ eval_affineMultilinearPoly S x⟩
  ext y
  simp only [Set.mem_univ, Set.mem_image, true_and, true_iff]
  exact ⟨S.symm.applyInput y, S.applyInput_applyInput_symm y⟩

/-- **Application Corollary (perfect)** (`main.tex:628`): Shamir-based IT-HSS is not perfectly
context-hiding for `affineMultilinearPoly S` on `F^d` whenever `d ≥ 2`, `1 ≤ t`, `dt < m`. -/
theorem shamirITHSS_not_perfectlyContextHiding_affineMultilinear {F : Type*} [Field F] [Fintype F]
    {m d : ℕ} (params : Shamir.Params F (Fin m)) (hd : 2 ≤ d) (ht : 1 ≤ params.threshold)
    (hdt : d * params.threshold < m) (S : EquivTransform F d) :
    ¬ IsPerfectlyContextHiding (shamirITHSS params d) (affineMultilinearPoly S) Set.univ := by
  rw [← shamirITHSS_perfectlyContextHiding_iff_of_polyEquiv params
    (polyEquiv_multilinear_affineMultilinear S)]
  exact shamirITHSS_not_perfectlyContextHiding_multilinear params hd ht hdt

/-- **Application Corollary (asymptotic)** (`main.tex:628`): any Shamir-based IT-HSS family is
not context-hiding for `affineMultilinearPoly (S_λ)` on `F_λ^d` whenever `d ≥ 2`, `1 ≤ t_λ`,
`d t_λ < m_λ`. -/
theorem shamirITHSS_not_contextHiding_affineMultilinear {F : ℕ → Type*}
    [∀ lam, Field (F lam)] [∀ lam, Fintype (F lam)] {m : ℕ → ℕ}
    (params : ∀ lam, Shamir.Params (F lam) (Fin (m lam))) {d : ℕ} (hd : 2 ≤ d)
    (ht : ∀ lam, 1 ≤ (params lam).threshold)
    (hdt : ∀ lam, d * (params lam).threshold < m lam)
    (S : ∀ lam, EquivTransform (F lam) d) :
    ¬ IsContextHidingFamily
        (fun lam ↦ shamirITHSS (params lam) d)
        (fun lam ↦ affineMultilinearPoly (S lam))
        (fun _ ↦ Set.univ) := by
  rw [← shamirITHSS_contextHiding_iff_of_polyEquiv params
    (fun lam ↦ multilinearMonomial (F lam) d)
    (fun lam ↦ affineMultilinearPoly (S lam))
    (fun _ ↦ Set.univ) (fun _ ↦ Set.univ)
    (fun lam ↦ polyEquiv_multilinear_affineMultilinear (S lam))]
  exact shamirITHSS_not_contextHiding_multilinear params hd ht hdt

/-- **Theorem 5 (perfect, `𝔽_p`)** (`\label{thm_equiv}`, `main.tex:560-615`, under global
`PolyEquiv`): specialization to `shamirITHSSZp`. -/
theorem theorem_five_zp_perfect (p n m t : ℕ) [Fact p.Prime] (ht : t < m) (hm : m < p)
    {f g : MvPolynomial (Fin n) (ZMod p)} {Df Dg : Set (Fin n → ZMod p)}
    (hequiv : PolyEquiv f Df g Dg) :
    IsPerfectlyContextHiding (shamirITHSSZp p n m t ht hm) f Df ↔
      IsPerfectlyContextHiding (shamirITHSSZp p n m t ht hm) g Dg :=
  shamirITHSS_perfectlyContextHiding_iff_of_polyEquiv (shamirParams p m t ht hm) hequiv

/-- **Theorem 5 (asymptotic, `𝔽_{p(λ)}`)** (`\label{thm_equiv}`, `main.tex:560-615`, under global
`PolyEquiv`): specialization to any prime sequence `p(λ)`. -/
theorem theorem_five_zp_asymptotic (p n m t : ℕ → ℕ) [∀ lam, Fact (p lam).Prime]
    (ht : ∀ lam, t lam < m lam) (hm : ∀ lam, m lam < p lam)
    (f g : ∀ lam, MvPolynomial (Fin (n lam)) (ZMod (p lam)))
    (Df Dg : ∀ lam, Set (Fin (n lam) → ZMod (p lam)))
    (hequiv : ∀ lam, PolyEquiv (f lam) (Df lam) (g lam) (Dg lam)) :
    IsContextHidingFamily (fun lam ↦ shamirITHSSZp (p lam) (n lam) (m lam) (t lam) (ht lam)
        (hm lam)) f Df ↔
      IsContextHidingFamily (fun lam ↦ shamirITHSSZp (p lam) (n lam) (m lam) (t lam) (ht lam)
        (hm lam)) g Dg :=
  shamirITHSS_contextHiding_iff_of_polyEquiv
    (fun lam ↦ shamirParams (p lam) (m lam) (t lam) (ht lam) (hm lam)) f g Df Dg hequiv

/-! ### Joint Non-Vacuity Witnesses -/

private def witnessUpperTriMod7 : Matrix (Fin 3) (Fin 3) (ZMod 7) :=
  Matrix.of fun i j ↦
    if i = j then 1 else if i.1 + 1 = j.1 then 1 else 0

private def witnessUpperTriInvMod7 : Matrix (Fin 3) (Fin 3) (ZMod 7) :=
  Matrix.of fun i j ↦
    if i = j then 1 else if i.1 + 1 = j.1 then 6 else if i.1 + 2 = j.1 then 1 else 0

/-- Non-identity matrix `L ∈ GL_3(𝔽_7)` used in the joint non-vacuity witness. -/
def witnessGL3Mod7 : Matrix.GeneralLinearGroup (Fin 3) (ZMod 7) :=
  Units.mk witnessUpperTriMod7 witnessUpperTriInvMod7
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- Non-degenerate intended-domain witness over `𝔽_7` (`p = 7, d = 3, t = 1, m = 4`), jointly
inhabiting correctness, `1`-privacy, Theorem 1, Theorem 2 (advantage `(6/7)^2 / 2 = 18/49`),
Theorem 3 (`x^3`), Theorem 4 (`x_1^2 x_2` on `(𝔽_7^*)^2`), and Theorem 5 (via a nontrivial
non-identity affine transformation `L ∈ GL_3(𝔽_7)`). -/
theorem intended_domain_joint_witness_mod7 :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    let params := shamirParams 7 4 1 (by decide) (by decide)
    (shamirITHSS params 3).IsCorrect 3 ∧
      (shamirITHSS params 3).IsPrivate 1 ∧
      IsPerfectlyContextHiding (shamirITHSS params 3)
        (1 : MvPolynomial (Fin 3) (ZMod 7)) Set.univ ∧
      IsPerfectlyContextHiding (shamirITHSS params 1)
        (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 7)) Set.univ ∧
      IsPerfectlyContextHiding (shamirITHSS params 1)
        (univariatePowerMonomial (ZMod 7) 3) Set.univ ∧
      IsPerfectlyContextHiding (shamirITHSS params 2)
        (generalMonomial (ZMod 7) ![2, 1]) (nonzeroDomain (ZMod 7) 2) ∧
      (∃ A : ContextHidingAdversary (OutShare := ZMod 7) (m := 4)
          (multilinearMonomial (ZMod 7) 3) Set.univ,
        ((contextHidingAdv (shamirITHSS params 3)
          (multilinearMonomial (ZMod 7) 3) Set.univ A : ℝ≥0) : ℝ) = 18 / 49) ∧
      ¬ IsPerfectlyContextHiding (shamirITHSS params 3)
        (affineMultilinearPoly
          { α := Units.mk (2 : ZMod 7) 4 rfl rfl
            β := 3
            γ := 4
            L := witnessGL3Mod7
            c := ![1, 2, 3]
            e := ![4, 5, 6] }) Set.univ := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨shamirITHSS_isCorrect _ 3 3 (by decide), shamirITHSS_isPrivate _ 3,
    shamirITHSS_perfectlyContextHiding_one _ 3 Set.univ,
    shamirITHSS_perfectlyContextHiding_var _,
    shamirITHSS_perfectlyContextHiding_power _ 3,
    shamirITHSS_perfectlyContextHiding_generalMonomial _ ![2, 1], ?_,
    shamirITHSS_not_perfectlyContextHiding_affineMultilinear _ (by decide) (by decide)
      (by decide) _⟩
  obtain ⟨A, hA⟩ := theorem_two_zp_adv 7 4 1 3 (by decide) (by decide) (by decide) (by decide)
  refine ⟨A, ?_⟩
  rw [show shamirITHSS (shamirParams 7 4 1 (by decide) (by decide)) 3 =
      shamirITHSSZp 7 3 4 1 (by decide) (by decide) from rfl, hA]
  norm_num

/-- Non-degenerate asymptotic witness on a growing sequence of primes `p(λ) ≥ λ + 5`, jointly
inhabiting Theorem 2 (`¬ IsContextHidingFamily` for `x_1 x_2`) and the asymptotic counterexample
to literal Definition 6 (`DomainPolyEquiv`). -/
theorem intended_domain_asymptotic_witness :
    ∃ (p : ℕ → ℕ) (_ : ∀ lam, Fact (p lam).Prime) (hm : ∀ lam, 3 < p lam),
      (∀ lam, lam + 5 ≤ p lam) ∧
      ¬ IsContextHidingFamily
          (fun lam ↦ shamirITHSSZp (p lam) 2 3 1 (by decide) (hm lam))
          (fun lam ↦ multilinearMonomial (ZMod (p lam)) 2)
          (fun _ ↦ Set.univ) ∧
      (IsContextHidingFamily
          (fun lam ↦ shamirITHSSZp (p lam) 2 3 1 (by decide) (hm lam))
          (fun lam ↦ counterexampleF (ZMod (p lam)))
          (fun lam ↦ counterexampleDomain (ZMod (p lam))) ∧
        ¬ IsContextHidingFamily
          (fun lam ↦ shamirITHSSZp (p lam) 2 3 1 (by decide) (hm lam))
          (fun lam ↦ counterexampleG (ZMod (p lam)))
          (fun lam ↦ counterexampleDomain (ZMod (p lam)))) := by
  classical
  let p : ℕ → ℕ := fun lam ↦ Nat.find (Nat.exists_infinite_primes (lam + 5))
  have hp_spec : ∀ lam, lam + 5 ≤ p lam ∧ (p lam).Prime :=
    fun lam ↦ Nat.find_spec (Nat.exists_infinite_primes (lam + 5))
  have hfact : ∀ lam, Fact (p lam).Prime := fun lam ↦ ⟨(hp_spec lam).2⟩
  have hm : ∀ lam, 3 < p lam := fun lam ↦ by have := (hp_spec lam).1; omega
  refine ⟨p, hfact, hm, fun lam ↦ (hp_spec lam).1, ?_, ?_⟩
  · exact theorem_two_zp_not_contextHiding p (fun _ ↦ 3) (fun _ ↦ 1) (d := 2)
      le_rfl (fun _ ↦ le_rfl) (fun _ ↦ by decide) hm
  · have hce := theorem_equiv_literal_asymptotic_counterexample p (fun _ ↦ 3) (fun _ ↦ 1)
      (fun _ ↦ le_rfl) (fun _ ↦ by decide) hm
    exact ⟨hce.2.1, hce.2.2⟩

end Papers.arxiv_2512_01604
