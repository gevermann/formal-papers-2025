module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Yu, Yanyong Hong, "Extended
   $\mathcal{O}$-operators, Novikov Yang-Baxter equations and post-Novikov algebras",
   arXiv:2505.20735 (v1), https://arxiv.org/abs/2505.20735v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Novikov.Bimodule
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Post-Novikov Algebras and Weighted $\mathcal{O}$-Operators

Formalization of Section 2.2 (Definition 2.12, Remark 2.13, Lemma 2.15, Theorem 2.16,
Corollary 2.17, and Corollary 2.18) of Jianfeng Yu and Yanyong Hong, *Extended
$\mathcal{O}$-operators, Novikov Yang-Baxter equations and post-Novikov algebras*,
`arXiv:2505.20735v1` (`Extended_O-operator-5-26-new.tex`,
lines 605–780), over arbitrary commutative rings `R` without finite-dimensionality assumptions.
All declarations live in `namespace Papers.arxiv_2505_20735`.

1. **Two-sided ideals** (`IsIdeal`): submodules of a nonassociative ring closed under left and
   right multiplication, including kernels of multiplicative linear maps and non-unital algebra
   homomorphisms.
2. **Post-Novikov and pre-Novikov triples** (`IsPostNovikovTriple`, `IsPreNovikov`,
   `IsPostNovikov`, `IsPostNovikovHom`): proposition-level three-operation formulation avoiding
   `[Mul]` typeclass collisions, specialization to `LeftNovikovAlgebra`, zero-`circ` specialization
   to pre-Novikov algebras, and surjective pushforward along homomorphisms.
3. **Associated Novikov algebra and compatibility** (`assocNovikovBilin`, `PostNovikovAssoc`,
   `IsCompatiblePostNovikov`, `HasCompatiblePostNovikov`): data-only carrier `(M, ⊛)` with
   `a ⊛ b = a ▷ b + a ◁ b + a ∘ b` promoted to `LeftNovikovRing` and `LeftNovikovAlgebra R`.
4. **Bimodule Novikov algebras, $\mathcal{O}$-operators, and Rota–Baxter specializations**
   (`BilinNovikov`, `postRhdRep`, `postLhdRep`, `oOpCirc`, `oOpLhd`, `oOpRhd`, `rangeBilin`,
   `imCirc`, `imLhd`, `imRhd`, `rbLhd`, `rbRhd`, `rbInvCirc`, `rbInvLhd`, `rbInvRhd`): bimodule
   Novikov algebra on `(M, circ)`, post-Novikov triples from weighted $\mathcal{O}$-operators and
   their quotient/range pushforwards, invertible weight-`1` $\mathcal{O}$-operator characterization
   of compatible post-Novikov structures, and Rota–Baxter specializations.

## Main declarations

- `IsIdeal`, `isIdeal_ker_of_map_mul`, `isIdeal_ker_of_nonUnitalAlgHom`.
- `IsPostNovikovTriple`, `IsPreNovikov`, `IsPostNovikov`, `IsPostNovikovHom`,
  `IsPostNovikovTriple.of_surjective_hom`, `IsPostNovikovTriple.of_equiv`.
- `assocNovikovBilin`, `PostNovikovAssoc`, `PostNovikovAssoc.leftNovikovRing`,
  `PostNovikovAssoc.leftNovikovAlgebra`, `IsCompatiblePostNovikov`.
- `BilinNovikov`, `postRhdRep`, `postLhdRep`,
  `IsPostNovikovTriple.isBimoduleAlgebra_postRhdRep_postLhdRep`, `postCompatRhdRep`,
  `postCompatLhdRep`, `IsCompatiblePostNovikov.isBimoduleAlgebra`.
- `oOpCirc`, `oOpLhd`, `oOpRhd`, `isPostNovikovTriple_of_isOOperator`, `postNovikovAssocHom`,
  `rangeBilin`, `rangeBilin_rangeRestrict`, `imCirc`, `imLhd`, `imRhd`,
  `isPostNovikovHom_rangeRestrict`, `isPostNovikovTriple_range`.
- `HasCompatiblePostNovikov`, `hasCompatiblePostNovikov_iff_exists_linearEquiv_isOOperator`.
- `rbLhd`, `rbRhd`, `isPostNovikovTriple_of_isRotaBaxter`, `rbInvCirc`, `rbInvLhd`, `rbInvRhd`,
  `isCompatiblePostNovikov_of_isRotaBaxter`.

## Source correspondence

- `Extended_O-operator-5-26-new.tex` (Section 2.1, lines 460–574,
  and Definition 2.9 / Remarks 2.10–2.11, lines 579–600) is covered by
  `PaperLib.Algebra.NonAssoc.Novikov` and `PaperLib.Algebra.NonAssociative.Novikov.Bimodule`.
- Section 2.2 (lines 605–780, with Proposition 2.14 in `PostNovikovTrialgebra.lean`):
  - Definition 2.12 (`\label{ND1}`–`\label{post10}`): `IsPostNovikovTriple`, `IsPostNovikov`,
    `IsPostNovikovHom`.
  - Remark 2.13: `IsPreNovikov`, `assocNovikovBilin`,
    `PostNovikovAssoc`, `PostNovikovAssoc.leftNovikovRing`, `PostNovikovAssoc.leftNovikovAlgebra`,
    `IsCompatiblePostNovikov`.
  - Lemma 2.15: `BilinNovikov`, `postRhdRep`, `postLhdRep`,
    `IsPostNovikovTriple.isBimoduleAlgebra_postRhdRep_postLhdRep`, `postCompatRhdRep`,
    `postCompatLhdRep`, `IsCompatiblePostNovikov.isBimoduleAlgebra`.
  - Theorem 2.16: `oOpCirc`, `oOpLhd`, `oOpRhd`,
    `isPostNovikovTriple_of_isOOperator`, `postNovikovAssocHom`, `IsIdeal`, `rangeBilin`,
    `rangeBilin_rangeRestrict`, `imCirc`, `imLhd`, `imRhd`, `isPostNovikovHom_rangeRestrict`,
    `isPostNovikovTriple_range`.
  - Corollary 2.17 (lines 752–761): `HasCompatiblePostNovikov`,
    `hasCompatiblePostNovikov_iff_exists_linearEquiv_isOOperator`.
  - Corollary 2.18: `rbLhd`, `rbRhd`,
    `isPostNovikovTriple_of_isRotaBaxter`, `rbInvCirc`, `rbInvLhd`, `rbInvRhd`,
    `isCompatiblePostNovikov_of_isRotaBaxter`.
-/

@[expose] public section

namespace Papers.arxiv_2505_20735

open LeftNovikovRing LeftNovikovAlgebra

/-! ### 1. Two-sided ideals of nonassociative rings -/

section Ideal
variable {R M : Type*} [Semiring R] [NonUnitalNonAssocRing M] [Module R M]

/-- An `R`-submodule `I` of a nonassociative ring `M` is a two-sided *ideal* if it is closed
under left and right multiplication by arbitrary elements of `M`. -/
def IsIdeal (I : Submodule R M) : Prop :=
  ∀ x ∈ I, ∀ y : M, x * y ∈ I ∧ y * x ∈ I
/-- Definitional unfolding of `IsIdeal`. -/
theorem isIdeal_def (I : Submodule R M) :
    IsIdeal I = ∀ x ∈ I, ∀ y : M, x * y ∈ I ∧ y * x ∈ I := rfl
/-- Characterization of a two-sided ideal by left and right multiplicative absorption. -/
@[simp, grind =] theorem isIdeal_iff {I : Submodule R M} :
    IsIdeal I ↔ ∀ x ∈ I, ∀ y : M, x * y ∈ I ∧ y * x ∈ I := Iff.rfl
/-- Right multiplicative absorption for a two-sided ideal. -/
theorem IsIdeal.mul_mem_right {I : Submodule R M} (hI : IsIdeal I) {x : M} (hx : x ∈ I) (y : M) :
    x * y ∈ I := (hI x hx y).1
/-- Left multiplicative absorption for a two-sided ideal. -/
theorem IsIdeal.mul_mem_left {I : Submodule R M} (hI : IsIdeal I) {x : M} (hx : x ∈ I) (y : M) :
    y * x ∈ I := (hI x hx y).2
/-- The zero submodule `⊥` is a two-sided ideal. -/
theorem isIdeal_bot : IsIdeal (⊥ : Submodule R M) := by
  intro x hx y; rw [Submodule.mem_bot] at hx; simp [hx]
/-- The whole module `⊤` is a two-sided ideal. -/
theorem isIdeal_top : IsIdeal (⊤ : Submodule R M) := fun _ _ _ ↦ ⟨trivial, trivial⟩
/-- The kernel of any multiplicatively compatible `R`-linear map is a two-sided ideal. -/
theorem isIdeal_ker_of_map_mul {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
    (f : M →ₗ[R] A) (hmul : ∀ x y : M, f (x * y) = f x * f y) :
    IsIdeal (LinearMap.ker f) := by
  intro x hx y; rw [LinearMap.mem_ker] at hx ⊢; simp [hmul, hx]
/-- The kernel of any non-unital `R`-algebra homomorphism is a two-sided ideal. -/
theorem isIdeal_ker_of_nonUnitalAlgHom {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
    (f : M →ₙₐ[R] A) :
    IsIdeal (LinearMap.ker ({ toFun := f, map_add' := map_add f, map_smul' := map_smul f } :
      M →ₗ[R] A)) :=
  isIdeal_ker_of_map_mul ⟨⟨f, map_add f⟩, map_smul f⟩ fun x y ↦ map_mul f x y
end Ideal

/-! ### 2. Post-Novikov algebras, pre-Novikov algebras, and homomorphisms -/

section PostNovikovPredicates
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Post-Novikov triple** `(circ, lhd, rhd)` on an `R`-module `M`: three `R`-bilinear maps
satisfying the two left Novikov identities for `circ` together with the eight compatibility laws. -/
def IsPostNovikovTriple (circ lhd rhd : M →ₗ[R] M →ₗ[R] M) : Prop :=
  (∀ a b c : M, circ (circ a b) c - circ a (circ b c) = circ (circ b a) c - circ b (circ a c)) ∧
  (∀ a b c : M, circ (circ a b) c = circ (circ a c) b) ∧
  (∀ a b c : M, lhd (rhd a c) b = rhd (rhd a b + lhd a b + circ a b) c) ∧
  (∀ a b c : M, rhd a (lhd c b) - lhd (rhd a c) b + lhd (lhd c a) b =
    lhd c (lhd a b + rhd a b + circ a b)) ∧
  (∀ a b c : M, rhd (rhd a b + lhd a b + circ a b) c - rhd (rhd b a + lhd b a + circ b a) c =
    rhd a (rhd b c) - rhd b (rhd a c)) ∧
  (∀ a b c : M, lhd (lhd a b) c = lhd (lhd a c) b) ∧
  (∀ a b c : M, circ (rhd a b) c - rhd a (circ b c) = circ (lhd b a) c - circ b (rhd a c)) ∧
  (∀ a b c : M, lhd (circ b c) a - circ b (lhd c a) = lhd (circ c b) a - circ c (lhd b a)) ∧
  (∀ a b c : M, circ (rhd a b) c = circ (rhd a c) b) ∧
  (∀ a b c : M, lhd (circ a b) c = circ (lhd a c) b)

/-- Definitional unfolding of `IsPostNovikovTriple`. -/
theorem isPostNovikovTriple_def (circ lhd rhd : M →ₗ[R] M →ₗ[R] M) :
    IsPostNovikovTriple circ lhd rhd =
      ((∀ a b c : M,
          circ (circ a b) c - circ a (circ b c) = circ (circ b a) c - circ b (circ a c)) ∧
        (∀ a b c : M, circ (circ a b) c = circ (circ a c) b) ∧
        (∀ a b c : M, lhd (rhd a c) b = rhd (rhd a b + lhd a b + circ a b) c) ∧
        (∀ a b c : M, rhd a (lhd c b) - lhd (rhd a c) b + lhd (lhd c a) b =
          lhd c (lhd a b + rhd a b + circ a b)) ∧
        (∀ a b c : M, rhd (rhd a b + lhd a b + circ a b) c -
            rhd (rhd b a + lhd b a + circ b a) c = rhd a (rhd b c) - rhd b (rhd a c)) ∧
        (∀ a b c : M, lhd (lhd a b) c = lhd (lhd a c) b) ∧
        (∀ a b c : M, circ (rhd a b) c - rhd a (circ b c) = circ (lhd b a) c - circ b (rhd a c)) ∧
        (∀ a b c : M, lhd (circ b c) a - circ b (lhd c a) = lhd (circ c b) a - circ c (lhd b a)) ∧
        (∀ a b c : M, circ (rhd a b) c = circ (rhd a c) b) ∧
        (∀ a b c : M, lhd (circ a b) c = circ (lhd a c) b)) := rfl

/-- Characterization of `IsPostNovikovTriple` by its ten defining axioms. -/
theorem isPostNovikovTriple_iff {circ lhd rhd : M →ₗ[R] M →ₗ[R] M} :
    IsPostNovikovTriple circ lhd rhd ↔
      (∀ a b c : M,
          circ (circ a b) c - circ a (circ b c) = circ (circ b a) c - circ b (circ a c)) ∧
        (∀ a b c : M, circ (circ a b) c = circ (circ a c) b) ∧
        (∀ a b c : M, lhd (rhd a c) b = rhd (rhd a b + lhd a b + circ a b) c) ∧
        (∀ a b c : M, rhd a (lhd c b) - lhd (rhd a c) b + lhd (lhd c a) b =
          lhd c (lhd a b + rhd a b + circ a b)) ∧
        (∀ a b c : M, rhd (rhd a b + lhd a b + circ a b) c -
            rhd (rhd b a + lhd b a + circ b a) c = rhd a (rhd b c) - rhd b (rhd a c)) ∧
        (∀ a b c : M, lhd (lhd a b) c = lhd (lhd a c) b) ∧
        (∀ a b c : M, circ (rhd a b) c - rhd a (circ b c) = circ (lhd b a) c - circ b (rhd a c)) ∧
        (∀ a b c : M, lhd (circ b c) a - circ b (lhd c a) = lhd (circ c b) a - circ c (lhd b a)) ∧
        (∀ a b c : M, circ (rhd a b) c = circ (rhd a c) b) ∧
        (∀ a b c : M, lhd (circ a b) c = circ (lhd a c) b) := Iff.rfl

section Projections
variable {circ lhd rhd : M →ₗ[R] M →ₗ[R] M}

/-- Left pre-Lie associator symmetry for `circ` in a post-Novikov triple. -/
theorem IsPostNovikovTriple.circ_assoc_symm (h : IsPostNovikovTriple circ lhd rhd) (a b c : M) :
    circ (circ a b) c - circ a (circ b c) = circ (circ b a) c - circ b (circ a c) := h.1 a b c
/-- Right-commutativity of `circ` in a post-Novikov triple. -/
theorem IsPostNovikovTriple.circ_right_comm (h : IsPostNovikovTriple circ lhd rhd) (a b c : M) :
    circ (circ a b) c = circ (circ a c) b := h.2.1 a b c
/-- Post-Novikov identity `\label{ND1}`. -/
theorem IsPostNovikovTriple.nd1 (h : IsPostNovikovTriple circ lhd rhd) (a b c : M) :
    lhd (rhd a c) b = rhd (rhd a b + lhd a b + circ a b) c := h.2.2.1 a b c
/-- Post-Novikov identity `\label{ND2}`. -/
theorem IsPostNovikovTriple.nd2 (h : IsPostNovikovTriple circ lhd rhd) (a b c : M) :
    rhd a (lhd c b) - lhd (rhd a c) b + lhd (lhd c a) b =
      lhd c (lhd a b + rhd a b + circ a b) := h.2.2.2.1 a b c
/-- Post-Novikov identity `\label{ND3}`. -/
theorem IsPostNovikovTriple.nd3 (h : IsPostNovikovTriple circ lhd rhd) (a b c : M) :
    rhd (rhd a b + lhd a b + circ a b) c - rhd (rhd b a + lhd b a + circ b a) c =
      rhd a (rhd b c) - rhd b (rhd a c) := h.2.2.2.2.1 a b c
/-- Post-Novikov identity `\label{ND4}` (right-commutativity of `lhd`). -/
theorem IsPostNovikovTriple.nd4 (h : IsPostNovikovTriple circ lhd rhd) (a b c : M) :
    lhd (lhd a b) c = lhd (lhd a c) b := h.2.2.2.2.2.1 a b c
/-- Post-Novikov cross-compatibility identity `\label{post7}`. -/
theorem IsPostNovikovTriple.post7 (h : IsPostNovikovTriple circ lhd rhd) (a b c : M) :
    circ (rhd a b) c - rhd a (circ b c) = circ (lhd b a) c - circ b (rhd a c) :=
  h.2.2.2.2.2.2.1 a b c
/-- Post-Novikov cross-compatibility identity `\label{post8}`. -/
theorem IsPostNovikovTriple.post8 (h : IsPostNovikovTriple circ lhd rhd) (a b c : M) :
    lhd (circ b c) a - circ b (lhd c a) = lhd (circ c b) a - circ c (lhd b a) :=
  h.2.2.2.2.2.2.2.1 a b c
/-- Post-Novikov cross-compatibility identity `\label{post9}`. -/
theorem IsPostNovikovTriple.post9 (h : IsPostNovikovTriple circ lhd rhd) (a b c : M) :
    circ (rhd a b) c = circ (rhd a c) b := h.2.2.2.2.2.2.2.2.1 a b c
/-- Post-Novikov cross-compatibility identity `\label{post10}`. -/
theorem IsPostNovikovTriple.post10 (h : IsPostNovikovTriple circ lhd rhd) (a b c : M) :
    lhd (circ a b) c = circ (lhd a c) b := h.2.2.2.2.2.2.2.2.2 a b c
end Projections

/-- The zero triple `(0, 0, 0)` satisfies `IsPostNovikovTriple`. -/
theorem isPostNovikovTriple_zero :
    IsPostNovikovTriple (0 : M →ₗ[R] M →ₗ[R] M) 0 0 := by
  refine ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
    fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
    fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- **Pre-Novikov algebra**: a pair `(lhd, rhd)` of `R`-bilinear operations on `M` forming a
post-Novikov triple with trivial third operation `circ = 0`. -/
def IsPreNovikov (lhd rhd : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsPostNovikovTriple 0 lhd rhd
/-- Definitional unfolding of `IsPreNovikov`. -/
theorem isPreNovikov_def (lhd rhd : M →ₗ[R] M →ₗ[R] M) :
    IsPreNovikov lhd rhd = IsPostNovikovTriple 0 lhd rhd := rfl
/-- Equivalence between `IsPreNovikov` and `IsPostNovikovTriple 0`. -/
theorem isPreNovikov_iff_isPostNovikovTriple {lhd rhd : M →ₗ[R] M →ₗ[R] M} :
    IsPreNovikov lhd rhd ↔ IsPostNovikovTriple 0 lhd rhd := Iff.rfl
/-- Characterization of `IsPreNovikov` by the four pre-Novikov identities. -/
@[simp, grind =] theorem isPreNovikov_iff {lhd rhd : M →ₗ[R] M →ₗ[R] M} :
    IsPreNovikov lhd rhd ↔
      (∀ a b c : M, lhd (rhd a c) b = rhd (rhd a b + lhd a b) c) ∧
        (∀ a b c : M, rhd a (lhd c b) - lhd (rhd a c) b + lhd (lhd c a) b =
          lhd c (lhd a b + rhd a b)) ∧
        (∀ a b c : M, rhd (rhd a b + lhd a b) c - rhd (rhd b a + lhd b a) c =
          rhd a (rhd b c) - rhd b (rhd a c)) ∧
        (∀ a b c : M, lhd (lhd a b) c = lhd (lhd a c) b) := by
  rw [isPreNovikov_iff_isPostNovikovTriple, isPostNovikovTriple_iff]
  simp only [LinearMap.zero_apply, add_zero, map_zero, sub_zero, implies_true, true_and, and_true]
/-- The zero pair `(0, 0)` forms a pre-Novikov structure. -/
theorem isPreNovikov_zero : IsPreNovikov (0 : M →ₗ[R] M →ₗ[R] M) 0 :=
  isPostNovikovTriple_zero
end PostNovikovPredicates

section PostNovikovOnRing
variable {R A : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]

/-- On a left Novikov `R`-algebra `A`, `IsPostNovikovTriple (mulLeft R) lhd rhd` reduces to the
eight compatibility axioms with the ambient multiplication of `A`. -/
@[simp] theorem isPostNovikovTriple_mulLeft_iff (lhd rhd : A →ₗ[R] A →ₗ[R] A) :
    IsPostNovikovTriple (mulLeft R (A := A)) lhd rhd ↔
      (∀ a b c : A, lhd (rhd a c) b = rhd (rhd a b + lhd a b + a * b) c) ∧
        (∀ a b c : A, rhd a (lhd c b) - lhd (rhd a c) b + lhd (lhd c a) b =
          lhd c (lhd a b + rhd a b + a * b)) ∧
        (∀ a b c : A, rhd (rhd a b + lhd a b + a * b) c - rhd (rhd b a + lhd b a + b * a) c =
          rhd a (rhd b c) - rhd b (rhd a c)) ∧
        (∀ a b c : A, lhd (lhd a b) c = lhd (lhd a c) b) ∧
        (∀ a b c : A, (rhd a b) * c - rhd a (b * c) = (lhd b a) * c - b * (rhd a c)) ∧
        (∀ a b c : A, lhd (b * c) a - b * (lhd c a) = lhd (c * b) a - c * (lhd b a)) ∧
        (∀ a b c : A, (rhd a b) * c = (rhd a c) * b) ∧
        (∀ a b c : A, lhd (a * b) c = (lhd a c) * b) := by
  rw [isPostNovikovTriple_iff]
  constructor
  · intro h; simpa only [LinearMap.mul_apply'] using h.2.2
  · intro h
    refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_, ?_⟩
    · simpa only [LinearMap.mul_apply', associator_apply] using LeftPreLieRing.assoc_symm a b c
    · simpa only [LinearMap.mul_apply'] using LeftNovikovRing.mul_right_comm a b c
    · simpa only [LinearMap.mul_apply'] using h

/-- **Post-Novikov structure on a left Novikov `R`-algebra `A`**: a pair `(lhd, rhd)` of
`R`-bilinear maps satisfying the eight compatibility axioms with the ambient product of `A`. -/
def IsPostNovikov (lhd rhd : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsPostNovikovTriple (mulLeft R) lhd rhd
/-- Definitional unfolding of `IsPostNovikov`. -/
theorem isPostNovikov_def (lhd rhd : A →ₗ[R] A →ₗ[R] A) :
    IsPostNovikov lhd rhd = IsPostNovikovTriple (mulLeft R) lhd rhd := rfl
/-- Equivalence between `IsPostNovikov` and `IsPostNovikovTriple (mulLeft R)`. -/
theorem isPostNovikov_iff_isPostNovikovTriple {lhd rhd : A →ₗ[R] A →ₗ[R] A} :
    IsPostNovikov lhd rhd ↔ IsPostNovikovTriple (mulLeft R) lhd rhd := Iff.rfl
/-- Characterization of `IsPostNovikov` by the eight compatibility identities with `*`. -/
@[simp, grind =] theorem isPostNovikov_iff {lhd rhd : A →ₗ[R] A →ₗ[R] A} :
    IsPostNovikov lhd rhd ↔
      (∀ a b c : A, lhd (rhd a c) b = rhd (rhd a b + lhd a b + a * b) c) ∧
        (∀ a b c : A, rhd a (lhd c b) - lhd (rhd a c) b + lhd (lhd c a) b =
          lhd c (lhd a b + rhd a b + a * b)) ∧
        (∀ a b c : A, rhd (rhd a b + lhd a b + a * b) c - rhd (rhd b a + lhd b a + b * a) c =
          rhd a (rhd b c) - rhd b (rhd a c)) ∧
        (∀ a b c : A, lhd (lhd a b) c = lhd (lhd a c) b) ∧
        (∀ a b c : A, (rhd a b) * c - rhd a (b * c) = (lhd b a) * c - b * (rhd a c)) ∧
        (∀ a b c : A, lhd (b * c) a - b * (lhd c a) = lhd (c * b) a - c * (lhd b a)) ∧
        (∀ a b c : A, (rhd a b) * c = (rhd a c) * b) ∧
        (∀ a b c : A, lhd (a * b) c = (lhd a c) * b) := by
  rw [isPostNovikov_iff_isPostNovikovTriple, isPostNovikovTriple_mulLeft_iff]
/-- Views `IsPostNovikov lhd rhd` as `IsPostNovikovTriple (mulLeft R) lhd rhd`. -/
theorem IsPostNovikov.toTriple {lhd rhd : A →ₗ[R] A →ₗ[R] A} (h : IsPostNovikov lhd rhd) :
    IsPostNovikovTriple (mulLeft R) lhd rhd := h
/-- The zero pair `(0, 0)` is a post-Novikov structure on any left Novikov `R`-algebra. -/
theorem isPostNovikov_zero : IsPostNovikov (0 : A →ₗ[R] A →ₗ[R] A) 0 := by simp
/-- On a trivial left Novikov `R`-algebra, post-Novikov structures coincide with pre-Novikov
structures. -/
theorem isPostNovikov_iff_isPreNovikov_of_isTrivial (htriv : LeftNovikovRing.IsTrivial A)
    (lhd rhd : A →ₗ[R] A →ₗ[R] A) :
    IsPostNovikov lhd rhd ↔ IsPreNovikov lhd rhd := by simp [htriv _ _]
end PostNovikovOnRing

section PostNovikovHom
variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂]

/-- Predicate asserting that an `R`-linear map `f : M₁ →ₗ[R] M₂` is a homomorphism of post-Novikov
triples, preserving `circ`, `lhd`, and `rhd`. -/
def IsPostNovikovHom (circ₁ lhd₁ rhd₁ : M₁ →ₗ[R] M₁ →ₗ[R] M₁)
    (circ₂ lhd₂ rhd₂ : M₂ →ₗ[R] M₂ →ₗ[R] M₂) (f : M₁ →ₗ[R] M₂) : Prop :=
  (∀ x y : M₁, f (circ₁ x y) = circ₂ (f x) (f y)) ∧
    (∀ x y : M₁, f (lhd₁ x y) = lhd₂ (f x) (f y)) ∧
    (∀ x y : M₁, f (rhd₁ x y) = rhd₂ (f x) (f y))
/-- Definitional unfolding of `IsPostNovikovHom`. -/
theorem isPostNovikovHom_def (circ₁ lhd₁ rhd₁ : M₁ →ₗ[R] M₁ →ₗ[R] M₁)
    (circ₂ lhd₂ rhd₂ : M₂ →ₗ[R] M₂ →ₗ[R] M₂) (f : M₁ →ₗ[R] M₂) :
    IsPostNovikovHom circ₁ lhd₁ rhd₁ circ₂ lhd₂ rhd₂ f =
      ((∀ x y : M₁, f (circ₁ x y) = circ₂ (f x) (f y)) ∧
        (∀ x y : M₁, f (lhd₁ x y) = lhd₂ (f x) (f y)) ∧
        (∀ x y : M₁, f (rhd₁ x y) = rhd₂ (f x) (f y))) := rfl
/-- Characterization of `IsPostNovikovHom` by preservation of all three operations. -/
@[simp, grind =] theorem isPostNovikovHom_iff {circ₁ lhd₁ rhd₁ : M₁ →ₗ[R] M₁ →ₗ[R] M₁}
    {circ₂ lhd₂ rhd₂ : M₂ →ₗ[R] M₂ →ₗ[R] M₂} {f : M₁ →ₗ[R] M₂} :
    IsPostNovikovHom circ₁ lhd₁ rhd₁ circ₂ lhd₂ rhd₂ f ↔
      (∀ x y : M₁, f (circ₁ x y) = circ₂ (f x) (f y)) ∧
        (∀ x y : M₁, f (lhd₁ x y) = lhd₂ (f x) (f y)) ∧
        (∀ x y : M₁, f (rhd₁ x y) = rhd₂ (f x) (f y)) := Iff.rfl
/-- Preservation of `circ` under a post-Novikov homomorphism. -/
theorem IsPostNovikovHom.map_circ {circ₁ lhd₁ rhd₁ : M₁ →ₗ[R] M₁ →ₗ[R] M₁}
    {circ₂ lhd₂ rhd₂ : M₂ →ₗ[R] M₂ →ₗ[R] M₂} {f : M₁ →ₗ[R] M₂}
    (hf : IsPostNovikovHom circ₁ lhd₁ rhd₁ circ₂ lhd₂ rhd₂ f) (x y : M₁) :
    f (circ₁ x y) = circ₂ (f x) (f y) := hf.1 x y
/-- Preservation of `lhd` under a post-Novikov homomorphism. -/
theorem IsPostNovikovHom.map_lhd {circ₁ lhd₁ rhd₁ : M₁ →ₗ[R] M₁ →ₗ[R] M₁}
    {circ₂ lhd₂ rhd₂ : M₂ →ₗ[R] M₂ →ₗ[R] M₂} {f : M₁ →ₗ[R] M₂}
    (hf : IsPostNovikovHom circ₁ lhd₁ rhd₁ circ₂ lhd₂ rhd₂ f) (x y : M₁) :
    f (lhd₁ x y) = lhd₂ (f x) (f y) := hf.2.1 x y
/-- Preservation of `rhd` under a post-Novikov homomorphism. -/
theorem IsPostNovikovHom.map_rhd {circ₁ lhd₁ rhd₁ : M₁ →ₗ[R] M₁ →ₗ[R] M₁}
    {circ₂ lhd₂ rhd₂ : M₂ →ₗ[R] M₂ →ₗ[R] M₂} {f : M₁ →ₗ[R] M₂}
    (hf : IsPostNovikovHom circ₁ lhd₁ rhd₁ circ₂ lhd₂ rhd₂ f) (x y : M₁) :
    f (rhd₁ x y) = rhd₂ (f x) (f y) := hf.2.2 x y
/-- The identity linear map is a post-Novikov homomorphism. -/
theorem isPostNovikovHom_id (circ lhd rhd : M₁ →ₗ[R] M₁ →ₗ[R] M₁) :
    IsPostNovikovHom circ lhd rhd circ lhd rhd LinearMap.id :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
/-- Composition of post-Novikov homomorphisms is a post-Novikov homomorphism. -/
theorem IsPostNovikovHom.comp {M₃ : Type*} [AddCommGroup M₃] [Module R M₃]
    {circ₁ lhd₁ rhd₁ : M₁ →ₗ[R] M₁ →ₗ[R] M₁} {circ₂ lhd₂ rhd₂ : M₂ →ₗ[R] M₂ →ₗ[R] M₂}
    {circ₃ lhd₃ rhd₃ : M₃ →ₗ[R] M₃ →ₗ[R] M₃} {g : M₂ →ₗ[R] M₃} {f : M₁ →ₗ[R] M₂}
    (hg : IsPostNovikovHom circ₂ lhd₂ rhd₂ circ₃ lhd₃ rhd₃ g)
    (hf : IsPostNovikovHom circ₁ lhd₁ rhd₁ circ₂ lhd₂ rhd₂ f) :
    IsPostNovikovHom circ₁ lhd₁ rhd₁ circ₃ lhd₃ rhd₃ (g.comp f) :=
  ⟨fun x y ↦ by simp [hf.map_circ, hg.map_circ],
   fun x y ↦ by simp [hf.map_lhd, hg.map_lhd],
   fun x y ↦ by simp [hf.map_rhd, hg.map_rhd]⟩
/-- The zero linear map is a post-Novikov homomorphism between any two triples. -/
theorem isPostNovikovHom_zero (circ₁ lhd₁ rhd₁ : M₁ →ₗ[R] M₁ →ₗ[R] M₁)
    (circ₂ lhd₂ rhd₂ : M₂ →ₗ[R] M₂ →ₗ[R] M₂) :
    IsPostNovikovHom circ₁ lhd₁ rhd₁ circ₂ lhd₂ rhd₂ 0 :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
/-- The inverse of a linear equivalence preserving a post-Novikov triple is also a post-Novikov
homomorphism. -/
theorem IsPostNovikovHom.symm {circ₁ lhd₁ rhd₁ : M₁ →ₗ[R] M₁ →ₗ[R] M₁}
    {circ₂ lhd₂ rhd₂ : M₂ →ₗ[R] M₂ →ₗ[R] M₂} {e : M₁ ≃ₗ[R] M₂}
    (he : IsPostNovikovHom circ₁ lhd₁ rhd₁ circ₂ lhd₂ rhd₂ e.toLinearMap) :
    IsPostNovikovHom circ₂ lhd₂ rhd₂ circ₁ lhd₁ rhd₁ e.symm.toLinearMap :=
  ⟨fun x y ↦ e.injective <| by simpa using (he.map_circ (e.symm x) (e.symm y)).symm,
   fun x y ↦ e.injective <| by simpa using (he.map_lhd (e.symm x) (e.symm y)).symm,
   fun x y ↦ e.injective <| by simpa using (he.map_rhd (e.symm x) (e.symm y)).symm⟩

/-- Pushforward of `IsPostNovikovTriple` along any surjective post-Novikov homomorphism. -/
theorem IsPostNovikovTriple.of_surjective_hom {circ₁ lhd₁ rhd₁ : M₁ →ₗ[R] M₁ →ₗ[R] M₁}
    {circ₂ lhd₂ rhd₂ : M₂ →ₗ[R] M₂ →ₗ[R] M₂} {f : M₁ →ₗ[R] M₂}
    (h₁ : IsPostNovikovTriple circ₁ lhd₁ rhd₁)
    (hf : IsPostNovikovHom circ₁ lhd₁ rhd₁ circ₂ lhd₂ rhd₂ f)
    (hsurj : Function.Surjective f) :
    IsPostNovikovTriple circ₂ lhd₂ rhd₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a₂ b₂ c₂; obtain ⟨a, rfl⟩ := hsurj a₂; obtain ⟨b, rfl⟩ := hsurj b₂
    obtain ⟨c, rfl⟩ := hsurj c₂
    simpa only [← hf.map_circ, ← map_sub] using congrArg f (h₁.circ_assoc_symm a b c)
  · rintro a₂ b₂ c₂; obtain ⟨a, rfl⟩ := hsurj a₂; obtain ⟨b, rfl⟩ := hsurj b₂
    obtain ⟨c, rfl⟩ := hsurj c₂
    simpa only [← hf.map_circ] using congrArg f (h₁.circ_right_comm a b c)
  · rintro a₂ b₂ c₂; obtain ⟨a, rfl⟩ := hsurj a₂; obtain ⟨b, rfl⟩ := hsurj b₂
    obtain ⟨c, rfl⟩ := hsurj c₂
    simpa only [← hf.map_circ, ← hf.map_lhd, ← hf.map_rhd, ← map_add] using
      congrArg f (h₁.nd1 a b c)
  · rintro a₂ b₂ c₂; obtain ⟨a, rfl⟩ := hsurj a₂; obtain ⟨b, rfl⟩ := hsurj b₂
    obtain ⟨c, rfl⟩ := hsurj c₂
    simpa only [← hf.map_circ, ← hf.map_lhd, ← hf.map_rhd, ← map_add, ← map_sub] using
      congrArg f (h₁.nd2 a b c)
  · rintro a₂ b₂ c₂; obtain ⟨a, rfl⟩ := hsurj a₂; obtain ⟨b, rfl⟩ := hsurj b₂
    obtain ⟨c, rfl⟩ := hsurj c₂
    simpa only [← hf.map_circ, ← hf.map_lhd, ← hf.map_rhd, ← map_add, ← map_sub] using
      congrArg f (h₁.nd3 a b c)
  · rintro a₂ b₂ c₂; obtain ⟨a, rfl⟩ := hsurj a₂; obtain ⟨b, rfl⟩ := hsurj b₂
    obtain ⟨c, rfl⟩ := hsurj c₂
    simpa only [← hf.map_lhd] using congrArg f (h₁.nd4 a b c)
  · rintro a₂ b₂ c₂; obtain ⟨a, rfl⟩ := hsurj a₂; obtain ⟨b, rfl⟩ := hsurj b₂
    obtain ⟨c, rfl⟩ := hsurj c₂
    simpa only [← hf.map_circ, ← hf.map_lhd, ← hf.map_rhd, ← map_sub] using
      congrArg f (h₁.post7 a b c)
  · rintro a₂ b₂ c₂; obtain ⟨a, rfl⟩ := hsurj a₂; obtain ⟨b, rfl⟩ := hsurj b₂
    obtain ⟨c, rfl⟩ := hsurj c₂
    simpa only [← hf.map_circ, ← hf.map_lhd, ← map_sub] using congrArg f (h₁.post8 a b c)
  · rintro a₂ b₂ c₂; obtain ⟨a, rfl⟩ := hsurj a₂; obtain ⟨b, rfl⟩ := hsurj b₂
    obtain ⟨c, rfl⟩ := hsurj c₂
    simpa only [← hf.map_circ, ← hf.map_rhd] using congrArg f (h₁.post9 a b c)
  · rintro a₂ b₂ c₂; obtain ⟨a, rfl⟩ := hsurj a₂; obtain ⟨b, rfl⟩ := hsurj b₂
    obtain ⟨c, rfl⟩ := hsurj c₂
    simpa only [← hf.map_circ, ← hf.map_lhd] using congrArg f (h₁.post10 a b c)

/-- Transporting a post-Novikov triple along an `R`-linear equivalence `e : M₁ ≃ₗ[R] M₂`
preserves `IsPostNovikovTriple`. -/
theorem IsPostNovikovTriple.of_equiv {circ₁ lhd₁ rhd₁ : M₁ →ₗ[R] M₁ →ₗ[R] M₁}
    (h₁ : IsPostNovikovTriple circ₁ lhd₁ rhd₁) (e : M₁ ≃ₗ[R] M₂) :
    IsPostNovikovTriple
      (((circ₁.compl₂ e.symm.toLinearMap).compr₂ e.toLinearMap).comp e.symm.toLinearMap)
      (((lhd₁.compl₂ e.symm.toLinearMap).compr₂ e.toLinearMap).comp e.symm.toLinearMap)
      (((rhd₁.compl₂ e.symm.toLinearMap).compr₂ e.toLinearMap).comp e.symm.toLinearMap) := by
  refine h₁.of_surjective_hom ?_ e.surjective
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> simp
end PostNovikovHom

/-! ### 3. Associated Novikov algebra and compatible post-Novikov structures -/

section AssocBilin
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Total `R`-bilinear multiplication `a ⊛ b = a ▷ b + a ◁ b + a ∘ b` associated to a
post-Novikov triple `(circ, lhd, rhd)`. -/
def assocNovikovBilin (circ lhd rhd : M →ₗ[R] M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M :=
  rhd + lhd + circ
/-- Definitional formula `assocNovikovBilin circ lhd rhd = rhd + lhd + circ`. -/
theorem assocNovikovBilin_def (circ lhd rhd : M →ₗ[R] M →ₗ[R] M) :
    assocNovikovBilin circ lhd rhd = rhd + lhd + circ := rfl
/-- Pointwise evaluation of `assocNovikovBilin`. -/
@[simp, grind =] theorem assocNovikovBilin_apply (circ lhd rhd : M →ₗ[R] M →ₗ[R] M)
    (a b : M) : assocNovikovBilin circ lhd rhd a b = rhd a b + lhd a b + circ a b := rfl
end AssocBilin

/-- **Associated Novikov algebra `(M, ⊛)`**: data-only carrier wrapping `M` with multiplication
`x * y = ⟨rhd x.val y.val + lhd x.val y.val + circ x.val y.val⟩`. -/
@[ext]
structure PostNovikovAssoc {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (circ lhd rhd : M →ₗ[R] M →ₗ[R] M) where
  /-- Underlying element of `M` in `PostNovikovAssoc circ lhd rhd`. -/
  val : M

namespace PostNovikovAssoc
section Linear
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {circ lhd rhd : M →ₗ[R] M →ₗ[R] M}

/-- Zero element of `PostNovikovAssoc circ lhd rhd`. -/
instance instZero : Zero (PostNovikovAssoc circ lhd rhd) := ⟨⟨0⟩⟩
/-- Inhabited instance on `PostNovikovAssoc circ lhd rhd` given by `0`. -/
instance instInhabited : Inhabited (PostNovikovAssoc circ lhd rhd) := ⟨0⟩
/-- Addition on `PostNovikovAssoc circ lhd rhd` inherited from `M`. -/
instance instAdd : Add (PostNovikovAssoc circ lhd rhd) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Negation on `PostNovikovAssoc circ lhd rhd` inherited from `M`. -/
instance instNeg : Neg (PostNovikovAssoc circ lhd rhd) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Subtraction on `PostNovikovAssoc circ lhd rhd` inherited from `M`. -/
instance instSub : Sub (PostNovikovAssoc circ lhd rhd) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- Scalar action on `PostNovikovAssoc circ lhd rhd` inherited from `M`. -/
instance instSMul {S : Type*} [SMul S M] : SMul S (PostNovikovAssoc circ lhd rhd) :=
  ⟨fun s x ↦ ⟨s • x.val⟩⟩
/-- Associated multiplication `x * y = ⟨rhd x.val y.val + lhd x.val y.val + circ x.val y.val⟩`. -/
instance instMul : Mul (PostNovikovAssoc circ lhd rhd) where
  mul x y := ⟨rhd x.val y.val + lhd x.val y.val + circ x.val y.val⟩

/-- Underlying value of `0` in `PostNovikovAssoc`. -/
@[simp, grind =] theorem zero_val : (0 : PostNovikovAssoc circ lhd rhd).val = 0 := rfl
/-- Underlying value of addition in `PostNovikovAssoc`. -/
@[simp, grind =] theorem add_val (x y : PostNovikovAssoc circ lhd rhd) :
    (x + y).val = x.val + y.val := rfl
/-- Underlying value of negation in `PostNovikovAssoc`. -/
@[simp, grind =] theorem neg_val (x : PostNovikovAssoc circ lhd rhd) : (-x).val = -x.val := rfl
/-- Underlying value of subtraction in `PostNovikovAssoc`. -/
@[simp, grind =] theorem sub_val (x y : PostNovikovAssoc circ lhd rhd) :
    (x - y).val = x.val - y.val := rfl
/-- Underlying value of scalar multiplication in `PostNovikovAssoc`. -/
@[simp, grind =] theorem smul_val {S : Type*} [SMul S M] (s : S)
    (x : PostNovikovAssoc circ lhd rhd) : (s • x).val = s • x.val := rfl
/-- Underlying value of multiplication in `PostNovikovAssoc`. -/
@[simp, grind =] theorem mul_val (x y : PostNovikovAssoc circ lhd rhd) :
    (x * y).val = rhd x.val y.val + lhd x.val y.val + circ x.val y.val := rfl
/-- Expresses multiplication in `PostNovikovAssoc` via `assocNovikovBilin`. -/
theorem mul_val_eq_assocNovikovBilin (x y : PostNovikovAssoc circ lhd rhd) :
    (x * y).val = assocNovikovBilin circ lhd rhd x.val y.val := rfl

/-- Additive commutative group structure on `PostNovikovAssoc circ lhd rhd`. -/
instance instAddCommGroup : AddCommGroup (PostNovikovAssoc circ lhd rhd) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ PostNovikovAssoc.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- `R`-module structure on `PostNovikovAssoc circ lhd rhd`. -/
instance instModule : Module R (PostNovikovAssoc circ lhd rhd) :=
  Function.Injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ PostNovikovAssoc.ext) (fun _ _ ↦ rfl)

/-- Canonical `R`-linear unwrapping map `PostNovikovAssoc circ lhd rhd →ₗ[R] M`. -/
def toVal : PostNovikovAssoc circ lhd rhd →ₗ[R] M := ⟨⟨val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Canonical `R`-linear wrapping map `M →ₗ[R] PostNovikovAssoc circ lhd rhd`. -/
def ofVal : M →ₗ[R] PostNovikovAssoc circ lhd rhd := ⟨⟨fun m ↦ ⟨m⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Canonical `R`-linear equivalence `PostNovikovAssoc circ lhd rhd ≃ₗ[R] M`. -/
def equivVal : PostNovikovAssoc circ lhd rhd ≃ₗ[R] M :=
  { toFun := val, invFun := fun m ↦ ⟨m⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
/-- Evaluation of `PostNovikovAssoc.toVal`. -/
@[simp, grind =] theorem toVal_apply (x : PostNovikovAssoc circ lhd rhd) : toVal x = x.val := rfl
/-- Underlying value of `PostNovikovAssoc.ofVal`. -/
@[simp, grind =] theorem ofVal_apply (m : M) :
    (ofVal m : PostNovikovAssoc circ lhd rhd).val = m := rfl
/-- Evaluation of `PostNovikovAssoc.equivVal`. -/
@[simp, grind =] theorem equivVal_apply (x : PostNovikovAssoc circ lhd rhd) :
    equivVal x = x.val := rfl
/-- Evaluation of `PostNovikovAssoc.equivVal.symm`. -/
@[simp, grind =] theorem equivVal_symm_apply (m : M) :
    (equivVal : PostNovikovAssoc circ lhd rhd ≃ₗ[R] M).symm m = ⟨m⟩ := rfl

/-- Distributive non-unital nonassociative ring structure on `PostNovikovAssoc circ lhd rhd`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (PostNovikovAssoc circ lhd rhd) where
  left_distrib x y z := PostNovikovAssoc.ext <| by simp only [mul_val, add_val, map_add]; abel
  right_distrib x y z := PostNovikovAssoc.ext <| by
    simp only [mul_val, add_val, map_add, LinearMap.add_apply]; abel
  zero_mul x := PostNovikovAssoc.ext <| by simp
  mul_zero x := PostNovikovAssoc.ext <| by simp
/-- Scalar-tower compatibility `(r • x) * y = r • (x * y)` on `PostNovikovAssoc`. -/
instance instIsScalarTower :
    IsScalarTower R (PostNovikovAssoc circ lhd rhd) (PostNovikovAssoc circ lhd rhd) where
  smul_assoc r x y := PostNovikovAssoc.ext <| by
    change ((r • x) * y).val = (r • (x * y)).val; simp [smul_add]
/-- Scalar-commutativity `r • (x * y) = x * (r • y)` on `PostNovikovAssoc`. -/
instance instSMulCommClass :
    SMulCommClass R (PostNovikovAssoc circ lhd rhd) (PostNovikovAssoc circ lhd rhd) where
  smul_comm r x y := PostNovikovAssoc.ext <| by
    change (r • (x * y)).val = (x * (r • y)).val; simp [smul_add]
end Linear

section Novikov
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {circ lhd rhd : M →ₗ[R] M →ₗ[R] M}

/-- **Associated Novikov ring theorem**: for any post-Novikov triple `(circ, lhd, rhd)`, the
associated multiplication `a ⊛ b = a ▷ b + a ◁ b + a ∘ b` makes `PostNovikovAssoc circ lhd rhd` a
`LeftNovikovRing`. -/
@[instance_reducible]
def leftNovikovRing (h : IsPostNovikovTriple circ lhd rhd) :
    LeftNovikovRing (PostNovikovAssoc circ lhd rhd) where
  assoc_symm' x y z := PostNovikovAssoc.ext <| by
    obtain ⟨a⟩ := x; obtain ⟨b⟩ := y; obtain ⟨c⟩ := z
    have hcirc : circ (circ a b) c =
        circ (circ b a) c - circ b (circ a c) + circ a (circ b c) :=
      eq_add_of_sub_eq (h.circ_assoc_symm a b c)
    have hnd2a : rhd a (lhd b c) =
        lhd (rhd a b) c - lhd (lhd b a) c + lhd b (lhd a c + rhd a c + circ a c) := by
      have e := h.nd2 a c b; rw [← e]; abel
    have hnd2b : rhd b (lhd a c) =
        lhd (rhd b a) c - lhd (lhd a b) c + lhd a (lhd b c + rhd b c + circ b c) := by
      have e := h.nd2 b c a; rw [← e]; abel
    have hnd3 : rhd (rhd a b + lhd a b + circ a b) c =
        rhd a (rhd b c) - rhd b (rhd a c) + rhd (rhd b a + lhd b a + circ b a) c :=
      eq_add_of_sub_eq (h.nd3 a b c)
    have hp7a : circ (rhd a b) c =
        circ (lhd b a) c - circ b (rhd a c) + rhd a (circ b c) :=
      eq_add_of_sub_eq (h.post7 a b c)
    have hp7b : circ (rhd b a) c =
        circ (lhd a b) c - circ a (rhd b c) + rhd b (circ a c) :=
      eq_add_of_sub_eq (h.post7 b a c)
    have hp8 : lhd (circ a b) c =
        lhd (circ b a) c - circ b (lhd a c) + circ a (lhd b c) :=
      eq_add_of_sub_eq (h.post8 c a b)
    have hs1 : rhd (rhd a b) c + rhd (lhd a b) c + rhd (circ a b) c =
        rhd (rhd a b + lhd a b + circ a b) c := by simp only [map_add, LinearMap.add_apply]
    have hs2 : rhd (rhd b a) c + rhd (lhd b a) c + rhd (circ b a) c =
        rhd (rhd b a + lhd b a + circ b a) c := by simp only [map_add, LinearMap.add_apply]
    simp only [associator_apply, sub_val, mul_val, map_add, LinearMap.add_apply]
    rw [hs1, hs2, hnd3, hnd2a, hnd2b, hp7a, hp7b, hp8, hcirc]
    simp only [map_add]; abel
  mul_right_comm' x y z := PostNovikovAssoc.ext <| by
    obtain ⟨a⟩ := x; obtain ⟨b⟩ := y; obtain ⟨c⟩ := z
    have hs1 : rhd (rhd a b) c + rhd (lhd a b) c + rhd (circ a b) c =
        rhd (rhd a b + lhd a b + circ a b) c := by simp only [map_add, LinearMap.add_apply]
    have hs2 : rhd (rhd a c) b + rhd (lhd a c) b + rhd (circ a c) b =
        rhd (rhd a c + lhd a c + circ a c) b := by simp only [map_add, LinearMap.add_apply]
    simp only [mul_val, map_add, LinearMap.add_apply]
    rw [hs1, hs2, ← h.nd1 a b c, ← h.nd1 a c b, h.nd4 a b c, h.post9 a b c, h.post10 a b c,
      h.post10 a c b, h.circ_right_comm a b c]
    abel

/-- **Associated Novikov algebra theorem**: for any post-Novikov triple `(circ, lhd, rhd)`,
`PostNovikovAssoc circ lhd rhd` carries a `LeftNovikovAlgebra R` structure over `leftNovikovRing h`.
-/
@[instance_reducible]
def leftNovikovAlgebra (h : IsPostNovikovTriple circ lhd rhd) :
    @LeftNovikovAlgebra R (PostNovikovAssoc circ lhd rhd) _ (leftNovikovRing h) :=
  let _ : LeftNovikovRing (PostNovikovAssoc circ lhd rhd) := leftNovikovRing h
  { smul_assoc := smul_mul_assoc, smul_comm := fun r x y ↦ (mul_smul_comm r x y).symm }

/-- Proposition-level statement that `PostNovikovAssoc circ lhd rhd` satisfies `IsLeftNovikovMul`
whenever `IsPostNovikovTriple circ lhd rhd` holds. -/
theorem isLeftNovikovMul_postNovikovAssoc (h : IsPostNovikovTriple circ lhd rhd) :
    LeftNovikovRing.IsLeftNovikovMul (PostNovikovAssoc circ lhd rhd) :=
  let _ : LeftNovikovRing (PostNovikovAssoc circ lhd rhd) := leftNovikovRing h
  ⟨LeftPreLieRing.assoc_symm, LeftNovikovRing.mul_right_comm⟩
end Novikov
end PostNovikovAssoc

section PostNovikovHomAssoc
variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂]

/-- Any post-Novikov homomorphism `f` lifts to a non-unital `R`-algebra homomorphism between the
associated Novikov algebras `PostNovikovAssoc`. -/
def IsPostNovikovHom.toNonUnitalAlgHom {circ₁ lhd₁ rhd₁ : M₁ →ₗ[R] M₁ →ₗ[R] M₁}
    {circ₂ lhd₂ rhd₂ : M₂ →ₗ[R] M₂ →ₗ[R] M₂} {f : M₁ →ₗ[R] M₂}
    (hf : IsPostNovikovHom circ₁ lhd₁ rhd₁ circ₂ lhd₂ rhd₂ f) :
    PostNovikovAssoc circ₁ lhd₁ rhd₁ →ₙₐ[R] PostNovikovAssoc circ₂ lhd₂ rhd₂ where
  toFun x := ⟨f x.val⟩
  map_smul' r x := PostNovikovAssoc.ext (f.map_smul r x.val)
  map_zero' := PostNovikovAssoc.ext f.map_zero
  map_add' x y := PostNovikovAssoc.ext (f.map_add x.val y.val)
  map_mul' x y := PostNovikovAssoc.ext <| by
    simp only [PostNovikovAssoc.mul_val, map_add, hf.map_rhd, hf.map_lhd, hf.map_circ]
/-- Underlying value of `IsPostNovikovHom.toNonUnitalAlgHom`. -/
@[simp, grind =] theorem IsPostNovikovHom.toNonUnitalAlgHom_apply_val
    {circ₁ lhd₁ rhd₁ : M₁ →ₗ[R] M₁ →ₗ[R] M₁} {circ₂ lhd₂ rhd₂ : M₂ →ₗ[R] M₂ →ₗ[R] M₂}
    {f : M₁ →ₗ[R] M₂} (hf : IsPostNovikovHom circ₁ lhd₁ rhd₁ circ₂ lhd₂ rhd₂ f)
    (x : PostNovikovAssoc circ₁ lhd₁ rhd₁) : (hf.toNonUnitalAlgHom x).val = f x.val := rfl
end PostNovikovHomAssoc

section Compatible
variable {R A : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]

/-- A post-Novikov triple `(circ, lhd, rhd)` on a left Novikov `R`-algebra `A` is *compatible*
with `A` if its associated Novikov product `a ▷ b + a ◁ b + a ∘ b` equals the ambient
multiplication `a * b` on `A`. -/
def IsCompatiblePostNovikov (circ lhd rhd : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsPostNovikovTriple circ lhd rhd ∧ ∀ a b : A, a * b = rhd a b + lhd a b + circ a b
/-- Definitional unfolding of `IsCompatiblePostNovikov`. -/
theorem isCompatiblePostNovikov_def (circ lhd rhd : A →ₗ[R] A →ₗ[R] A) :
    IsCompatiblePostNovikov circ lhd rhd =
      (IsPostNovikovTriple circ lhd rhd ∧ ∀ a b : A, a * b = rhd a b + lhd a b + circ a b) := rfl
/-- Characterization of `IsCompatiblePostNovikov`. -/
@[simp, grind =] theorem isCompatiblePostNovikov_iff {circ lhd rhd : A →ₗ[R] A →ₗ[R] A} :
    IsCompatiblePostNovikov circ lhd rhd ↔
      IsPostNovikovTriple circ lhd rhd ∧ ∀ a b : A, a * b = rhd a b + lhd a b + circ a b := Iff.rfl
/-- Extracts `IsPostNovikovTriple` from a compatible post-Novikov structure. -/
theorem IsCompatiblePostNovikov.toTriple {circ lhd rhd : A →ₗ[R] A →ₗ[R] A}
    (h : IsCompatiblePostNovikov circ lhd rhd) : IsPostNovikovTriple circ lhd rhd := h.1
/-- Decomposition of the ambient product on `A` into `rhd + lhd + circ`. -/
theorem IsCompatiblePostNovikov.mul_eq {circ lhd rhd : A →ₗ[R] A →ₗ[R] A}
    (h : IsCompatiblePostNovikov circ lhd rhd) (a b : A) :
    a * b = rhd a b + lhd a b + circ a b := h.2 a b
/-- Non-unital algebra isomorphism from `PostNovikovAssoc circ lhd rhd` to `A` induced by a
compatible post-Novikov structure. -/
def IsCompatiblePostNovikov.toAlgHom {circ lhd rhd : A →ₗ[R] A →ₗ[R] A}
    (h : IsCompatiblePostNovikov circ lhd rhd) : PostNovikovAssoc circ lhd rhd →ₙₐ[R] A where
  toFun x := x.val
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' x y := (h.mul_eq x.val y.val).symm
/-- Inverse non-unital algebra homomorphism from `A` to `PostNovikovAssoc circ lhd rhd` induced by
a compatible post-Novikov structure. -/
def IsCompatiblePostNovikov.ofAlgHom {circ lhd rhd : A →ₗ[R] A →ₗ[R] A}
    (h : IsCompatiblePostNovikov circ lhd rhd) : A →ₙₐ[R] PostNovikovAssoc circ lhd rhd where
  toFun a := ⟨a⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' a b := PostNovikovAssoc.ext (h.mul_eq a b)
/-- Evaluation of `IsCompatiblePostNovikov.toAlgHom`. -/
@[simp, grind =] theorem IsCompatiblePostNovikov.toAlgHom_apply
    {circ lhd rhd : A →ₗ[R] A →ₗ[R] A} (h : IsCompatiblePostNovikov circ lhd rhd)
    (x : PostNovikovAssoc circ lhd rhd) : h.toAlgHom x = x.val := rfl
/-- Evaluation of `IsCompatiblePostNovikov.ofAlgHom`. -/
@[simp, grind =] theorem IsCompatiblePostNovikov.ofAlgHom_apply
    {circ lhd rhd : A →ₗ[R] A →ₗ[R] A} (h : IsCompatiblePostNovikov circ lhd rhd) (a : A) :
    h.ofAlgHom a = ⟨a⟩ := rfl
end Compatible

/-! ### 4. Bimodule Novikov algebras from post-Novikov triples -/

/-- **Carrier `(M, circ)`**: data-only wrapper equipping an `R`-module `M` with the bilinear
multiplication `x * y = ⟨circ x.val y.val⟩`. -/
@[ext]
structure BilinNovikov {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (circ : M →ₗ[R] M →ₗ[R] M) where
  /-- Underlying element of `M` in `BilinNovikov circ`. -/
  val : M

namespace BilinNovikov
section Ring
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {circ : M →ₗ[R] M →ₗ[R] M}

/-- Zero element of `BilinNovikov circ`. -/
instance instZero : Zero (BilinNovikov circ) := ⟨⟨0⟩⟩
/-- Inhabited instance on `BilinNovikov circ` given by `0`. -/
instance instInhabited : Inhabited (BilinNovikov circ) := ⟨0⟩
/-- Addition on `BilinNovikov circ` inherited from `M`. -/
instance instAdd : Add (BilinNovikov circ) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Negation on `BilinNovikov circ` inherited from `M`. -/
instance instNeg : Neg (BilinNovikov circ) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Subtraction on `BilinNovikov circ` inherited from `M`. -/
instance instSub : Sub (BilinNovikov circ) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- Scalar action on `BilinNovikov circ` inherited from `M`. -/
instance instSMul {S : Type*} [SMul S M] : SMul S (BilinNovikov circ) := ⟨fun s x ↦ ⟨s • x.val⟩⟩
/-- Multiplication `x * y = ⟨circ x.val y.val⟩` on `BilinNovikov circ`. -/
instance instMul : Mul (BilinNovikov circ) where mul x y := ⟨circ x.val y.val⟩

/-- Underlying value of `0` in `BilinNovikov`. -/
@[simp, grind =] theorem zero_val : (0 : BilinNovikov circ).val = 0 := rfl
/-- Underlying value of addition in `BilinNovikov`. -/
@[simp, grind =] theorem add_val (x y : BilinNovikov circ) : (x + y).val = x.val + y.val := rfl
/-- Underlying value of negation in `BilinNovikov`. -/
@[simp, grind =] theorem neg_val (x : BilinNovikov circ) : (-x).val = -x.val := rfl
/-- Underlying value of subtraction in `BilinNovikov`. -/
@[simp, grind =] theorem sub_val (x y : BilinNovikov circ) : (x - y).val = x.val - y.val := rfl
/-- Underlying value of scalar multiplication in `BilinNovikov`. -/
@[simp, grind =] theorem smul_val {S : Type*} [SMul S M] (s : S) (x : BilinNovikov circ) :
    (s • x).val = s • x.val := rfl
/-- Underlying value of multiplication in `BilinNovikov`. -/
@[simp, grind =] theorem mul_val (x y : BilinNovikov circ) :
    (x * y).val = circ x.val y.val := rfl

/-- Additive commutative group structure on `BilinNovikov circ`. -/
instance instAddCommGroup : AddCommGroup (BilinNovikov circ) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ BilinNovikov.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- `R`-module structure on `BilinNovikov circ`. -/
instance instModule : Module R (BilinNovikov circ) :=
  Function.Injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ BilinNovikov.ext) (fun _ _ ↦ rfl)

/-- Canonical `R`-linear unwrapping map `BilinNovikov circ →ₗ[R] M`. -/
def toVal : BilinNovikov circ →ₗ[R] M := ⟨⟨val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Canonical `R`-linear wrapping map `M →ₗ[R] BilinNovikov circ`. -/
def ofVal : M →ₗ[R] BilinNovikov circ := ⟨⟨fun m ↦ ⟨m⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Canonical `R`-linear equivalence `BilinNovikov circ ≃ₗ[R] M`. -/
def equivVal : BilinNovikov circ ≃ₗ[R] M :=
  { toFun := val, invFun := fun m ↦ ⟨m⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
/-- Evaluation of `BilinNovikov.toVal`. -/
@[simp, grind =] theorem toVal_apply (x : BilinNovikov circ) : toVal x = x.val := rfl
/-- Underlying value of `BilinNovikov.ofVal`. -/
@[simp, grind =] theorem ofVal_apply (m : M) : (ofVal m : BilinNovikov circ).val = m := rfl
/-- Evaluation of `BilinNovikov.equivVal`. -/
@[simp, grind =] theorem equivVal_apply (x : BilinNovikov circ) : equivVal x = x.val := rfl
/-- Evaluation of `BilinNovikov.equivVal.symm`. -/
@[simp, grind =] theorem equivVal_symm_apply (m : M) :
    (equivVal : BilinNovikov circ ≃ₗ[R] M).symm m = ⟨m⟩ := rfl

/-- Distributive non-unital nonassociative ring structure on `BilinNovikov circ`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (BilinNovikov circ) where
  left_distrib x y z := BilinNovikov.ext <| by simp [map_add]
  right_distrib x y z := BilinNovikov.ext <| by simp [map_add]
  zero_mul x := BilinNovikov.ext <| by simp
  mul_zero x := BilinNovikov.ext <| by simp
/-- Scalar-tower compatibility `(r • x) * y = r • (x * y)` on `BilinNovikov circ`. -/
instance instIsScalarTower : IsScalarTower R (BilinNovikov circ) (BilinNovikov circ) where
  smul_assoc r x y := BilinNovikov.ext <| by
    change ((r • x) * y).val = (r • (x * y)).val; simp
/-- Scalar-commutativity `r • (x * y) = x * (r • y)` on `BilinNovikov circ`. -/
instance instSMulCommClass : SMulCommClass R (BilinNovikov circ) (BilinNovikov circ) where
  smul_comm r x y := BilinNovikov.ext <| by
    change (r • (x * y)).val = (x * (r • y)).val; simp
end Ring

section Novikov
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {circ lhd rhd : M →ₗ[R] M →ₗ[R] M}

/-- Left Novikov ring structure on `BilinNovikov circ` induced by `IsPostNovikovTriple`. -/
@[instance_reducible]
def leftNovikovRing (h : IsPostNovikovTriple circ lhd rhd) :
    LeftNovikovRing (BilinNovikov circ) where
  assoc_symm' x y z := BilinNovikov.ext <| by
    simpa only [associator_apply, sub_val, mul_val] using h.circ_assoc_symm x.val y.val z.val
  mul_right_comm' x y z := BilinNovikov.ext <| by
    simpa only [mul_val] using h.circ_right_comm x.val y.val z.val
/-- Left Novikov `R`-algebra structure on `BilinNovikov circ` over `leftNovikovRing h`. -/
@[instance_reducible]
def leftNovikovAlgebra (h : IsPostNovikovTriple circ lhd rhd) :
    @LeftNovikovAlgebra R (BilinNovikov circ) _ (leftNovikovRing h) :=
  let _ : LeftNovikovRing (BilinNovikov circ) := leftNovikovRing h
  { smul_assoc := smul_mul_assoc, smul_comm := fun r x y ↦ (mul_smul_comm r x y).symm }
end Novikov
end BilinNovikov

section BimoduleFromPostNovikov
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Left representation `L_▷ : PostNovikovAssoc circ lhd rhd →ₗ[R] End R (BilinNovikov circ)`. -/
def postRhdRep (circ lhd rhd : M →ₗ[R] M →ₗ[R] M) :
    PostNovikovAssoc circ lhd rhd →ₗ[R] Module.End R (BilinNovikov circ) where
  toFun a := BilinNovikov.ofVal.comp ((rhd a.val).comp BilinNovikov.toVal)
  map_add' a b := by ext x; simp
  map_smul' r a := by ext x; simp
/-- Right representation `R_◁ : PostNovikovAssoc circ lhd rhd →ₗ[R] End R (BilinNovikov circ)`. -/
def postLhdRep (circ lhd rhd : M →ₗ[R] M →ₗ[R] M) :
    PostNovikovAssoc circ lhd rhd →ₗ[R] Module.End R (BilinNovikov circ) where
  toFun b := BilinNovikov.ofVal.comp ((lhd.flip b.val).comp BilinNovikov.toVal)
  map_add' a b := by ext x; simp
  map_smul' r a := by ext x; simp
/-- Evaluation of `postRhdRep` on underlying values. -/
@[simp, grind =] theorem postRhdRep_apply_val (circ lhd rhd : M →ₗ[R] M →ₗ[R] M)
    (a : PostNovikovAssoc circ lhd rhd) (x : BilinNovikov circ) :
    (postRhdRep circ lhd rhd a x).val = rhd a.val x.val := rfl
/-- Evaluation of `postLhdRep` on underlying values. -/
@[simp, grind =] theorem postLhdRep_apply_val (circ lhd rhd : M →ₗ[R] M →ₗ[R] M)
    (b : PostNovikovAssoc circ lhd rhd) (x : BilinNovikov circ) :
    (postLhdRep circ lhd rhd b x).val = lhd x.val b.val := rfl

/-- **Bimodule Novikov algebra of a post-Novikov algebra** (Lemma 2.15): for any post-Novikov
triple `(circ, lhd, rhd)`, `(BilinNovikov circ, L_▷, R_◁)` is a
`(PostNovikovAssoc circ lhd rhd)`-bimodule Novikov algebra. -/
theorem IsPostNovikovTriple.isBimoduleAlgebra_postRhdRep_postLhdRep
    {circ lhd rhd : M →ₗ[R] M →ₗ[R] M} (h : IsPostNovikovTriple circ lhd rhd) :
    IsBimoduleAlgebra (postRhdRep circ lhd rhd) (postLhdRep circ lhd rhd) where
  lA_comm_mul a b v := BilinNovikov.ext <| by
    simpa only [map_sub, LinearMap.sub_apply, PostNovikovAssoc.sub_val, PostNovikovAssoc.mul_val,
      postRhdRep_apply_val, BilinNovikov.sub_val] using h.nd3 a.val b.val v.val
  lA_rA_comm a b v := BilinNovikov.ext <| by
    have h2 := h.nd2 a.val b.val v.val
    rw [add_comm (lhd a.val b.val) (rhd a.val b.val)] at h2
    simp only [BilinNovikov.sub_val, postRhdRep_apply_val, postLhdRep_apply_val,
      PostNovikovAssoc.mul_val]
    rw [← h2]; abel
  lA_mul a b v := BilinNovikov.ext <| by
    simpa only [postRhdRep_apply_val, postLhdRep_apply_val, PostNovikovAssoc.mul_val] using
      (h.nd1 a.val b.val v.val).symm
  rA_comm a b v := BilinNovikov.ext <| by
    simpa only [postLhdRep_apply_val] using h.nd4 v.val b.val a.val
  assoc_symm_M u v w := BilinNovikov.ext <| by
    simpa only [associator_apply, BilinNovikov.sub_val, BilinNovikov.mul_val] using
      h.circ_assoc_symm u.val v.val w.val
  mul_right_comm_M u v w := BilinNovikov.ext <| by
    simpa only [BilinNovikov.mul_val] using h.circ_right_comm u.val v.val w.val
  lA_mul_compat a v w := BilinNovikov.ext <| by
    simpa only [BilinNovikov.sub_val, BilinNovikov.mul_val, postRhdRep_apply_val,
      postLhdRep_apply_val] using h.post7 a.val v.val w.val
  rA_mul_symm a v w := BilinNovikov.ext <| by
    simpa only [BilinNovikov.sub_val, BilinNovikov.mul_val, postLhdRep_apply_val] using
      h.post8 a.val v.val w.val
  lA_mul_right_comm a v w := BilinNovikov.ext <| by
    simpa only [BilinNovikov.mul_val, postRhdRep_apply_val] using h.post9 a.val v.val w.val
  rA_mul_assoc a v w := BilinNovikov.ext <| by
    simpa only [BilinNovikov.mul_val, postLhdRep_apply_val] using h.post10 v.val w.val a.val
end BimoduleFromPostNovikov

section BimoduleFromCompatible
variable {R A : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]

/-- Left action `L_▷ : A →ₗ[R] Module.End R (BilinNovikov circ)` for a compatible post-Novikov
triple on `A`. -/
def postCompatRhdRep (circ rhd : A →ₗ[R] A →ₗ[R] A) :
    A →ₗ[R] Module.End R (BilinNovikov circ) where
  toFun a := BilinNovikov.ofVal.comp ((rhd a).comp BilinNovikov.toVal)
  map_add' a b := by ext x; simp
  map_smul' r a := by ext x; simp
/-- Right action `R_◁ : A →ₗ[R] Module.End R (BilinNovikov circ)` for a compatible post-Novikov
triple on `A`. -/
def postCompatLhdRep (circ lhd : A →ₗ[R] A →ₗ[R] A) :
    A →ₗ[R] Module.End R (BilinNovikov circ) where
  toFun b := BilinNovikov.ofVal.comp ((lhd.flip b).comp BilinNovikov.toVal)
  map_add' a b := by ext x; simp
  map_smul' r a := by ext x; simp
/-- Evaluation of `postCompatRhdRep` on underlying values. -/
@[simp, grind =] theorem postCompatRhdRep_apply_val (circ rhd : A →ₗ[R] A →ₗ[R] A)
    (a : A) (x : BilinNovikov circ) : (postCompatRhdRep circ rhd a x).val = rhd a x.val := rfl
/-- Evaluation of `postCompatLhdRep` on underlying values. -/
@[simp, grind =] theorem postCompatLhdRep_apply_val (circ lhd : A →ₗ[R] A →ₗ[R] A)
    (b : A) (x : BilinNovikov circ) : (postCompatLhdRep circ lhd b x).val = lhd x.val b := rfl

/-- Any compatible post-Novikov triple `(circ, lhd, rhd)` on `A` makes
`(BilinNovikov circ, L_▷, R_◁)` into an `A`-bimodule Novikov algebra. -/
theorem IsCompatiblePostNovikov.isBimoduleAlgebra {circ lhd rhd : A →ₗ[R] A →ₗ[R] A}
    (h : IsCompatiblePostNovikov circ lhd rhd) :
    IsBimoduleAlgebra (postCompatRhdRep circ rhd) (postCompatLhdRep circ lhd) := by
  have hb := h.toTriple.isBimoduleAlgebra_postRhdRep_postLhdRep
  refine
    { lA_comm_mul := fun a b v ↦ BilinNovikov.ext <| ?_,
      lA_rA_comm := fun a b v ↦ BilinNovikov.ext <| ?_,
      lA_mul := fun a b v ↦ BilinNovikov.ext <| ?_,
      rA_comm := fun a b v ↦ BilinNovikov.ext <| ?_,
      assoc_symm_M := hb.assoc_symm_M,
      mul_right_comm_M := hb.mul_right_comm_M,
      lA_mul_compat := fun a v w ↦ BilinNovikov.ext <| ?_,
      rA_mul_symm := fun a v w ↦ BilinNovikov.ext <| ?_,
      lA_mul_right_comm := fun a v w ↦ BilinNovikov.ext <| ?_,
      rA_mul_assoc := fun a v w ↦ BilinNovikov.ext <| ?_ }
  · have h3 := h.toTriple.nd3 a b v.val
    rw [← h.mul_eq a b, ← h.mul_eq b a] at h3
    simpa only [map_sub, LinearMap.sub_apply, BilinNovikov.sub_val,
      postCompatRhdRep_apply_val] using h3
  · have h2 := h.toTriple.nd2 a b v.val
    rw [add_comm (lhd a b) (rhd a b), ← h.mul_eq a b] at h2
    simp only [BilinNovikov.sub_val, postCompatRhdRep_apply_val, postCompatLhdRep_apply_val]
    rw [← h2]; abel
  · have h1 := h.toTriple.nd1 a b v.val
    rw [← h.mul_eq a b] at h1
    simpa only [postCompatRhdRep_apply_val, postCompatLhdRep_apply_val] using h1.symm
  · simpa only [postCompatLhdRep_apply_val] using h.toTriple.nd4 v.val b a
  · simpa only [BilinNovikov.sub_val, BilinNovikov.mul_val, postCompatRhdRep_apply_val,
      postCompatLhdRep_apply_val] using h.toTriple.post7 a v.val w.val
  · simpa only [BilinNovikov.sub_val, BilinNovikov.mul_val, postCompatLhdRep_apply_val] using
      h.toTriple.post8 a v.val w.val
  · simpa only [BilinNovikov.mul_val, postCompatRhdRep_apply_val] using
      h.toTriple.post9 a v.val w.val
  · simpa only [BilinNovikov.mul_val, postCompatLhdRep_apply_val] using
      h.toTriple.post10 v.val w.val a
end BimoduleFromCompatible

/-! ### 5. Post-Novikov algebras from weighted $\mathcal{O}$-operators -/

section OOperatorPostNovikov
section Ops
variable {R A M : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [NonUnitalNonAssocRing M] [Module R M]

/-- Scaled multiplication `u ∘ v = lam • (u * v)` associated to a weight-`lam`
$\mathcal{O}$-operator. -/
def oOpCirc [IsScalarTower R M M] [SMulCommClass R M M] (lam : R) : M →ₗ[R] M →ₗ[R] M :=
  lam • LinearMap.mul R M
/-- Left post-Novikov operation `u ◁ v = rA (α v) u` induced by an $\mathcal{O}$-operator `α`. -/
def oOpLhd (rA : A →ₗ[R] Module.End R M) (α : M →ₗ[R] A) : M →ₗ[R] M →ₗ[R] M :=
  (rA.comp α).flip
/-- Right post-Novikov operation `u ▷ v = lA (α u) v` induced by an $\mathcal{O}$-operator `α`. -/
def oOpRhd (lA : A →ₗ[R] Module.End R M) (α : M →ₗ[R] A) : M →ₗ[R] M →ₗ[R] M :=
  lA.comp α
/-- Evaluation of `oOpCirc`. -/
@[simp, grind =] theorem oOpCirc_apply [IsScalarTower R M M] [SMulCommClass R M M] (lam : R)
    (u v : M) : oOpCirc lam u v = lam • (u * v) := rfl
/-- Evaluation of `oOpLhd`. -/
@[simp, grind =] theorem oOpLhd_apply (rA : A →ₗ[R] Module.End R M) (α : M →ₗ[R] A) (u v : M) :
    oOpLhd rA α u v = rA (α v) u := rfl
/-- Evaluation of `oOpRhd`. -/
@[simp, grind =] theorem oOpRhd_apply (lA : A →ₗ[R] Module.End R M) (α : M →ₗ[R] A) (u v : M) :
    oOpRhd lA α u v = lA (α u) v := rfl
end Ops

section PartsIAndII
variable {R A M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing M] [Module R M] [IsScalarTower R M M] [SMulCommClass R M M]

/-- **Weighted $\mathcal{O}$-operator to post-Novikov algebra** (Theorem 2.16(i)): any
$\mathcal{O}$-operator `α : M →ₗ[R] A` of weight `lam` associated to an `A`-bimodule Novikov
algebra `(M, ·, lA, rA)` induces a post-Novikov triple `(oOpCirc lam, oOpLhd rA α, oOpRhd lA α)`
on `M`. -/
theorem isPostNovikovTriple_of_isOOperator {lA rA : A →ₗ[R] Module.End R M}
    [hBA : IsBimoduleAlgebra lA rA] {lam : R} {α : M →ₗ[R] A} (hα : IsOOperator lA rA lam α) :
    IsPostNovikovTriple (oOpCirc lam) (oOpLhd rA α) (oOpRhd lA α) := by
  have hsum : ∀ x y : M,
      α (oOpRhd lA α x y + oOpLhd rA α x y + oOpCirc lam x y) = α x * α y := fun x y ↦ by
    simp only [oOpRhd_apply, oOpLhd_apply, oOpCirc_apply]; exact (hα x y).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    have hm := hBA.assoc_symm_M a b c; simp only [associator_apply] at hm
    simp only [oOpCirc_apply, smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_sub, hm]
  · intro a b c; simp only [oOpCirc_apply, smul_mul_assoc, hBA.mul_right_comm_M a b c]
  · intro a b c
    simp only [oOpLhd_apply, oOpRhd_apply, oOpCirc_apply] at hsum ⊢
    rw [hsum a b]; exact (IsBimodule.lA_mul (lA := lA) (rA := rA) (α a) (α b) c).symm
  · intro a b c
    simp only [oOpLhd_apply, oOpRhd_apply, oOpCirc_apply] at hsum ⊢
    rw [add_comm (rA (α b) a) (lA (α a) b), hsum a b]
    have h2 := IsBimodule.lA_rA_comm (lA := lA) (rA := rA) (α a) (α b) c
    rw [← sub_eq_zero] at h2 ⊢
    calc
      lA (α a) (rA (α b) c) - rA (α b) (lA (α a) c) + rA (α b) (rA (α a) c) - rA (α a * α b) c =
        (lA (α a) (rA (α b) c) - rA (α b) (lA (α a) c) -
          (rA (α a * α b) c - rA (α b) (rA (α a) c))) := by abel
      _ = 0 := h2
  · intro a b c
    simp only [oOpLhd_apply, oOpRhd_apply, oOpCirc_apply] at hsum ⊢
    rw [hsum a b, hsum b a]
    have h1 := IsBimodule.lA_comm_mul (lA := lA) (rA := rA) (α a) (α b) c
    rw [map_sub, LinearMap.sub_apply] at h1; exact h1
  · intro a b c; simp only [oOpLhd_apply]
    exact IsBimodule.rA_comm (lA := lA) (rA := rA) (α c) (α b) a
  · intro a b c
    simp only [oOpCirc_apply, oOpRhd_apply, oOpLhd_apply, map_smul, ← smul_sub]
    rw [hBA.lA_mul_compat (α a) b c]
  · intro a b c
    have hs := hBA.rA_mul_symm (α a) b c
    simp only [oOpLhd_apply, oOpCirc_apply, map_smul]
    change lam • rA (α a) (b * c) - lam • (b * rA (α a) c) =
      lam • rA (α a) (c * b) - lam • (c * rA (α a) b)
    rw [← smul_sub, ← smul_sub, hs]
  · intro a b c; simp only [oOpCirc_apply, oOpRhd_apply, hBA.lA_mul_right_comm (α a) b c]
  · intro a b c
    simp only [oOpLhd_apply, oOpCirc_apply, map_smul]
    change lam • rA (α c) (a * b) = lam • (rA (α c) a * b)
    rw [hBA.rA_mul_assoc (α c) a b]

/-- Non-unital `R`-algebra homomorphism `PostNovikovAssoc →ₙₐ[R] A` induced by a weighted
$\mathcal{O}$-operator `α` (Theorem 2.16(ii)). -/
def postNovikovAssocHom {lA rA : A →ₗ[R] Module.End R M} {lam : R} {α : M →ₗ[R] A}
    (hα : IsOOperator lA rA lam α) :
    PostNovikovAssoc (oOpCirc lam) (oOpLhd rA α) (oOpRhd lA α) →ₙₐ[R] A where
  toFun x := α x.val
  map_smul' r x := α.map_smul r x.val
  map_zero' := α.map_zero
  map_add' x y := α.map_add x.val y.val
  map_mul' x y := (hα x.val y.val).symm
/-- Evaluation of `postNovikovAssocHom`. -/
@[simp, grind =] theorem postNovikovAssocHom_apply {lA rA : A →ₗ[R] Module.End R M}
    {lam : R} {α : M →ₗ[R] A} (hα : IsOOperator lA rA lam α)
    (x : PostNovikovAssoc (oOpCirc lam) (oOpLhd rA α) (oOpRhd lA α)) :
    postNovikovAssocHom hα x = α x.val := rfl
end PartsIAndII

section RangeQuotient
variable {R A M : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup M] [Module R M]

/-- Canonical `R`-bilinear map induced on `LinearMap.range α` from a bilinear map `b` on `M`
preserving `LinearMap.ker α` in both arguments. -/
noncomputable def rangeBilin (α : M →ₗ[R] A) (b : M →ₗ[R] M →ₗ[R] M)
    (hb₁ : ∀ x ∈ LinearMap.ker α, ∀ y : M, b x y ∈ LinearMap.ker α)
    (hb₂ : ∀ x : M, ∀ y ∈ LinearMap.ker α, b x y ∈ LinearMap.ker α) :
    LinearMap.range α →ₗ[R] LinearMap.range α →ₗ[R] LinearMap.range α :=
  let K := LinearMap.ker α
  let inner : M →ₗ[R] (M ⧸ K) →ₗ[R] (M ⧸ K) :=
    { toFun := fun x ↦ K.liftQ (K.mkQ.comp (b x)) (fun y hy ↦ by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact hb₂ x y hy)
      map_add' := fun x₁ x₂ ↦ by ext y; simp [map_add]
      map_smul' := fun r x ↦ by ext y; simp }
  let quotBilin : (M ⧸ K) →ₗ[R] (M ⧸ K) →ₗ[R] (M ⧸ K) :=
    K.liftQ inner (fun x hx ↦ by
      rw [LinearMap.mem_ker]
      ext y
      simpa [inner, K] using hb₁ x hx y)
  let e : (M ⧸ K) ≃ₗ[R] LinearMap.range α := α.quotKerEquivRange
  ((quotBilin.compl₂ e.symm.toLinearMap).compr₂ e.toLinearMap).comp e.symm.toLinearMap

/-- Pointwise evaluation of `rangeBilin` on `α.rangeRestrict` images. -/
theorem rangeBilin_rangeRestrict (α : M →ₗ[R] A) (b : M →ₗ[R] M →ₗ[R] M)
    (hb₁ : ∀ x ∈ LinearMap.ker α, ∀ y : M, b x y ∈ LinearMap.ker α)
    (hb₂ : ∀ x : M, ∀ y ∈ LinearMap.ker α, b x y ∈ LinearMap.ker α) (x y : M) :
    rangeBilin α b hb₁ hb₂ (α.rangeRestrict x) (α.rangeRestrict y) = α.rangeRestrict (b x y) := by
  have hmk : ∀ z : M, α.quotKerEquivRange.symm (α.rangeRestrict z) = (LinearMap.ker α).mkQ z :=
    fun z ↦ α.quotKerEquivRange.injective <| Subtype.ext <| by
      simp [LinearMap.quotKerEquivRange_apply_mk]
  simp only [rangeBilin, LinearMap.comp_apply, LinearMap.compr₂_apply, LinearMap.compl₂_apply,
    LinearEquiv.coe_coe, hmk, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact Subtype.ext rfl
end RangeQuotient

section PartIII
variable {R A M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing M] [Module R M]

/-- When `ker α` is a two-sided ideal, `oOpLhd rA α` maps `ker α × M` into `ker α`. -/
theorem oOpLhd_mem_ker_left {lA rA : A →ₗ[R] Module.End R M} {lam : R} {α : M →ₗ[R] A}
    (hα : IsOOperator lA rA lam α) (hKer : IsIdeal (LinearMap.ker α))
    (x : M) (hx : x ∈ LinearMap.ker α) (y : M) :
    oOpLhd rA α x y ∈ LinearMap.ker α := by
  rw [LinearMap.mem_ker] at hx ⊢
  have hxy := hα x y
  have hmul : α (lam • (x * y)) = 0 := by
    rw [← LinearMap.mem_ker]; exact (LinearMap.ker α).smul_mem lam (hKer.mul_mem_right hx y)
  simp only [oOpLhd_apply]
  have h0 : α (lA (α x) y + rA (α y) x + lam • (x * y)) = 0 := by rw [← hxy, hx, zero_mul]
  rw [map_add, map_add, hx, map_zero, LinearMap.zero_apply, map_zero, zero_add, hmul, add_zero]
    at h0
  exact h0

/-- When `ker α` is a two-sided ideal, `oOpRhd lA α` maps `M × ker α` into `ker α`. -/
theorem oOpRhd_mem_ker_right {lA rA : A →ₗ[R] Module.End R M} {lam : R} {α : M →ₗ[R] A}
    (hα : IsOOperator lA rA lam α) (hKer : IsIdeal (LinearMap.ker α))
    (x : M) (y : M) (hy : y ∈ LinearMap.ker α) :
    oOpRhd lA α x y ∈ LinearMap.ker α := by
  rw [LinearMap.mem_ker] at hy ⊢
  have hxy := hα x y
  have hmul : α (lam • (x * y)) = 0 := by
    rw [← LinearMap.mem_ker]; exact (LinearMap.ker α).smul_mem lam (hKer.mul_mem_left hy x)
  simp only [oOpRhd_apply]
  have h0 : α (lA (α x) y + rA (α y) x + lam • (x * y)) = 0 := by rw [← hxy, hy, mul_zero]
  rw [map_add, map_add, hy, map_zero, LinearMap.zero_apply, map_zero, add_zero, hmul, add_zero]
    at h0
  exact h0

/-- Left post-Novikov operation induced on `LinearMap.range α` when `LinearMap.ker α` is an ideal
of `M` (Theorem 2.16(iii)). -/
noncomputable def imLhd {lA rA : A →ₗ[R] Module.End R M} {lam : R} {α : M →ₗ[R] A}
    (hα : IsOOperator lA rA lam α) (hKer : IsIdeal (LinearMap.ker α)) :
    LinearMap.range α →ₗ[R] LinearMap.range α →ₗ[R] LinearMap.range α :=
  rangeBilin α (oOpLhd rA α)
    (oOpLhd_mem_ker_left hα hKer) fun _ _ hy ↦ by rw [LinearMap.mem_ker] at hy ⊢; simp [hy]
/-- Right post-Novikov operation induced on `LinearMap.range α` when `LinearMap.ker α` is an ideal
of `M` (Theorem 2.16(iii)). -/
noncomputable def imRhd {lA rA : A →ₗ[R] Module.End R M} {lam : R} {α : M →ₗ[R] A}
    (hα : IsOOperator lA rA lam α) (hKer : IsIdeal (LinearMap.ker α)) :
    LinearMap.range α →ₗ[R] LinearMap.range α →ₗ[R] LinearMap.range α :=
  rangeBilin α (oOpRhd lA α)
    (fun _ hx _ ↦ by rw [LinearMap.mem_ker] at hx ⊢; simp [hx])
    (oOpRhd_mem_ker_right hα hKer)
/-- Evaluation of `imLhd` on `α.rangeRestrict` images. -/
@[simp, grind =] theorem imLhd_rangeRestrict {lA rA : A →ₗ[R] Module.End R M} {lam : R}
    {α : M →ₗ[R] A} (hα : IsOOperator lA rA lam α)
    (hKer : IsIdeal (LinearMap.ker α)) (x y : M) :
    imLhd hα hKer (α.rangeRestrict x) (α.rangeRestrict y) =
      α.rangeRestrict (rA (α y) x) :=
  rangeBilin_rangeRestrict α (oOpLhd rA α) _ _ x y
/-- Evaluation of `imRhd` on `α.rangeRestrict` images. -/
@[simp, grind =] theorem imRhd_rangeRestrict {lA rA : A →ₗ[R] Module.End R M} {lam : R}
    {α : M →ₗ[R] A} (hα : IsOOperator lA rA lam α)
    (hKer : IsIdeal (LinearMap.ker α)) (x y : M) :
    imRhd hα hKer (α.rangeRestrict x) (α.rangeRestrict y) =
      α.rangeRestrict (lA (α x) y) :=
  rangeBilin_rangeRestrict α (oOpRhd lA α) _ _ x y
/-- Underlying value in `A` of `imLhd` on `α.rangeRestrict` images. -/
theorem coe_imLhd_rangeRestrict {lA rA : A →ₗ[R] Module.End R M} {lam : R} {α : M →ₗ[R] A}
    (hα : IsOOperator lA rA lam α) (hKer : IsIdeal (LinearMap.ker α)) (x y : M) :
    ((imLhd hα hKer (α.rangeRestrict x) (α.rangeRestrict y) : LinearMap.range α) : A) =
      α (rA (α y) x) := by simp
/-- Underlying value in `A` of `imRhd` on `α.rangeRestrict` images. -/
theorem coe_imRhd_rangeRestrict {lA rA : A →ₗ[R] Module.End R M} {lam : R} {α : M →ₗ[R] A}
    (hα : IsOOperator lA rA lam α) (hKer : IsIdeal (LinearMap.ker α)) (x y : M) :
    ((imRhd hα hKer (α.rangeRestrict x) (α.rangeRestrict y) : LinearMap.range α) : A) =
      α (lA (α x) y) := by simp

section BilinearRange
variable [IsScalarTower R M M] [SMulCommClass R M M]

/-- When `ker α` is a two-sided ideal, `oOpCirc lam` maps `ker α × M` into `ker α`. -/
theorem oOpCirc_mem_ker_left {α : M →ₗ[R] A}
    (hKer : IsIdeal (LinearMap.ker α))
    (lam : R) (x : M) (hx : x ∈ LinearMap.ker α) (y : M) :
    oOpCirc lam x y ∈ LinearMap.ker α :=
  (LinearMap.ker α).smul_mem lam (hKer.mul_mem_right hx y)

/-- When `ker α` is a two-sided ideal, `oOpCirc lam` maps `M × ker α` into `ker α`. -/
theorem oOpCirc_mem_ker_right {α : M →ₗ[R] A}
    (hKer : IsIdeal (LinearMap.ker α))
    (lam : R) (x : M) (y : M) (hy : y ∈ LinearMap.ker α) :
    oOpCirc lam x y ∈ LinearMap.ker α :=
  (LinearMap.ker α).smul_mem lam (hKer.mul_mem_left hy x)

/-- Third post-Novikov operation `circ` induced on `LinearMap.range α` when `LinearMap.ker α` is an
ideal of `M` (Theorem 2.16(iii)). -/
noncomputable def imCirc (lam : R) (α : M →ₗ[R] A)
    (hKer : IsIdeal (LinearMap.ker α)) :
    LinearMap.range α →ₗ[R] LinearMap.range α →ₗ[R] LinearMap.range α :=
  rangeBilin α (oOpCirc lam)
    (oOpCirc_mem_ker_left hKer lam) (oOpCirc_mem_ker_right hKer lam)
/-- Evaluation of `imCirc` on `α.rangeRestrict` images. -/
@[simp, grind =] theorem imCirc_rangeRestrict (lam : R) (α : M →ₗ[R] A)
    (hKer : IsIdeal (LinearMap.ker α)) (x y : M) :
    imCirc lam α hKer (α.rangeRestrict x) (α.rangeRestrict y) =
      α.rangeRestrict (lam • (x * y)) :=
  rangeBilin_rangeRestrict α (oOpCirc lam) _ _ x y
/-- Underlying value in `A` of `imCirc` on `α.rangeRestrict` images. -/
theorem coe_imCirc_rangeRestrict (lam : R) (α : M →ₗ[R] A)
    (hKer : IsIdeal (LinearMap.ker α)) (x y : M) :
    ((imCirc lam α hKer (α.rangeRestrict x) (α.rangeRestrict y) : LinearMap.range α) : A) =
      lam • α (x * y) := by simp
/-- The range restriction `α.rangeRestrict : M →ₗ[R] LinearMap.range α` is a post-Novikov
homomorphism onto `(imCirc, imLhd, imRhd)` (Theorem 2.16(iii)). -/
theorem isPostNovikovHom_rangeRestrict {lA rA : A →ₗ[R] Module.End R M} {lam : R}
    {α : M →ₗ[R] A} (hα : IsOOperator lA rA lam α)
    (hKer : IsIdeal (LinearMap.ker α)) :
    IsPostNovikovHom (oOpCirc lam) (oOpLhd rA α) (oOpRhd lA α)
      (imCirc lam α hKer) (imLhd hα hKer) (imRhd hα hKer) α.rangeRestrict :=
  ⟨fun x y ↦ (imCirc_rangeRestrict lam α hKer x y).symm,
   fun x y ↦ (imLhd_rangeRestrict hα hKer x y).symm,
   fun x y ↦ (imRhd_rangeRestrict hα hKer x y).symm⟩
/-- Induced post-Novikov triple structure on `LinearMap.range α` when `LinearMap.ker α` is an ideal
of `M` (Theorem 2.16(iii)). -/
theorem isPostNovikovTriple_range {lA rA : A →ₗ[R] Module.End R M}
    [IsBimoduleAlgebra lA rA] {lam : R} {α : M →ₗ[R] A} (hα : IsOOperator lA rA lam α)
    (hKer : IsIdeal (LinearMap.ker α)) :
    IsPostNovikovTriple (imCirc lam α hKer) (imLhd hα hKer) (imRhd hα hKer) :=
  (isPostNovikovTriple_of_isOOperator hα).of_surjective_hom
    (isPostNovikovHom_rangeRestrict hα hKer) α.surjective_rangeRestrict
end BilinearRange
end PartIII
end OOperatorPostNovikov

/-! ### 6. Invertible $\mathcal{O}$-operators and Rota–Baxter specializations -/

section CompatibleCharacterization
universe u

/-- Predicate asserting that a left Novikov `R`-algebra `A` admits a compatible post-Novikov
triple. -/
def HasCompatiblePostNovikov (R : Type*) (A : Type u) [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] : Prop :=
  ∃ circ lhd rhd : A →ₗ[R] A →ₗ[R] A, IsCompatiblePostNovikov circ lhd rhd
/-- Definitional unfolding of `HasCompatiblePostNovikov`. -/
theorem hasCompatiblePostNovikov_def (R : Type*) (A : Type u) [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] :
    HasCompatiblePostNovikov R A =
      ∃ circ lhd rhd : A →ₗ[R] A →ₗ[R] A, IsCompatiblePostNovikov circ lhd rhd := rfl
/-- Characterization of `HasCompatiblePostNovikov`. -/
@[simp, grind =] theorem hasCompatiblePostNovikov_iff (R : Type*) (A : Type u) [CommRing R]
    [LeftNovikovRing A] [LeftNovikovAlgebra R A] :
    HasCompatiblePostNovikov R A ↔
      ∃ circ lhd rhd : A →ₗ[R] A →ₗ[R] A, IsCompatiblePostNovikov circ lhd rhd := Iff.rfl

/-- **Characterization of compatible post-Novikov structures** (Corollary 2.17): a left Novikov
`R`-algebra `A` admits a compatible post-Novikov triple if and only if there exist a left Novikov
`R`-algebra `M`, an `A`-bimodule Novikov algebra structure `(lA, rA)` on `M`, and an `R`-linear
isomorphism `α : M ≃ₗ[R] A` which is an $\mathcal{O}$-operator of weight `1`. -/
theorem hasCompatiblePostNovikov_iff_exists_linearEquiv_isOOperator (R : Type*) (A : Type u)
    [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A] :
    HasCompatiblePostNovikov R A ↔
      ∃ (M : Type u) (_ : LeftNovikovRing M) (_ : LeftNovikovAlgebra R M)
        (lA rA : A →ₗ[R] Module.End R M) (_ : IsBimoduleAlgebra lA rA)
        (α : M ≃ₗ[R] A), IsOOperator lA rA (1 : R) α.toLinearMap := by
  constructor
  · rintro ⟨circ, lhd, rhd, hcompat⟩
    let _ : LeftNovikovRing (BilinNovikov circ) :=
      BilinNovikov.leftNovikovRing hcompat.toTriple
    let _ : LeftNovikovAlgebra R (BilinNovikov circ) :=
      BilinNovikov.leftNovikovAlgebra hcompat.toTriple
    have hBA : IsBimoduleAlgebra (postCompatRhdRep circ rhd) (postCompatLhdRep circ lhd) :=
      hcompat.isBimoduleAlgebra
    refine ⟨BilinNovikov circ, inferInstance, inferInstance,
      postCompatRhdRep circ rhd, postCompatLhdRep circ lhd, hBA,
      BilinNovikov.equivVal, fun u v ↦ ?_⟩
    simp only [LinearEquiv.coe_coe, BilinNovikov.equivVal_apply, one_smul]
    exact hcompat.mul_eq u.val v.val
  · rintro ⟨M, _, _, lA, rA, hBA, α, hα⟩
    have hpost := isPostNovikovTriple_of_isOOperator (lam := (1 : R)) (α := α.toLinearMap) hα
    let circA : A →ₗ[R] A →ₗ[R] A :=
      (((oOpCirc (1 : R) (M := M)).compl₂ α.symm.toLinearMap).compr₂ α.toLinearMap).comp
        α.symm.toLinearMap
    let lhdA : A →ₗ[R] A →ₗ[R] A :=
      (((oOpLhd rA α.toLinearMap).compl₂ α.symm.toLinearMap).compr₂ α.toLinearMap).comp
        α.symm.toLinearMap
    let rhdA : A →ₗ[R] A →ₗ[R] A :=
      (((oOpRhd lA α.toLinearMap).compl₂ α.symm.toLinearMap).compr₂ α.toLinearMap).comp
        α.symm.toLinearMap
    refine ⟨circA, lhdA, rhdA, hpost.of_equiv α, fun a b ↦ ?_⟩
    have h1 := hα (α.symm a) (α.symm b)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
    simp only [circA, lhdA, rhdA, LinearMap.comp_apply, LinearMap.compr₂_apply,
      LinearMap.compl₂_apply, LinearEquiv.coe_coe, oOpRhd_apply, oOpLhd_apply, oOpCirc_apply,
      LinearEquiv.apply_symm_apply, ← map_add]
    exact h1
end CompatibleCharacterization

section RotaBaxterPostNovikov
variable (R : Type*) {A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Left post-Novikov operation `x ◁ y = x * T y` induced by a Rota–Baxter operator `T`. -/
def rbLhd (T : Module.End R A) : A →ₗ[R] A →ₗ[R] A := (LinearMap.mul R A).compl₂ T
/-- Right post-Novikov operation `x ▷ y = T x * y` induced by a Rota–Baxter operator `T`. -/
def rbRhd (T : Module.End R A) : A →ₗ[R] A →ₗ[R] A := (LinearMap.mul R A).comp T
/-- Evaluation of `rbLhd`. -/
@[simp, grind =] theorem rbLhd_apply (T : Module.End R A) (x y : A) :
    rbLhd R T x y = x * T y := rfl
/-- Evaluation of `rbRhd`. -/
@[simp, grind =] theorem rbRhd_apply (T : Module.End R A) (x y : A) :
    rbRhd R T x y = T x * y := rfl
/-- Third operation `x ∘ y = lam • T (T⁻¹ x * T⁻¹ y)` induced by an invertible weight-`lam`
Rota–Baxter operator `T`. -/
def rbInvCirc (lam : R) (T : A ≃ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  lam • (((LinearMap.mul R A).compl₂ T.symm.toLinearMap).compr₂ T.toLinearMap).comp
    T.symm.toLinearMap
/-- Left operation `x ◁ y = T (T⁻¹ x * y)` induced by an invertible Rota–Baxter operator `T`. -/
def rbInvLhd (T : A ≃ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  ((LinearMap.mul R A).compr₂ T.toLinearMap).comp T.symm.toLinearMap
/-- Right operation `x ▷ y = T (x * T⁻¹ y)` induced by an invertible Rota–Baxter operator `T`. -/
def rbInvRhd (T : A ≃ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  (LinearMap.mul R A).compl₂ T.symm.toLinearMap |>.compr₂ T.toLinearMap
/-- Evaluation of `rbInvCirc`. -/
@[simp, grind =] theorem rbInvCirc_apply (lam : R) (T : A ≃ₗ[R] A) (x y : A) :
    rbInvCirc R lam T x y = lam • T (T.symm x * T.symm y) := rfl
/-- Evaluation of `rbInvLhd`. -/
@[simp, grind =] theorem rbInvLhd_apply (T : A ≃ₗ[R] A) (x y : A) :
    rbInvLhd R T x y = T (T.symm x * y) := rfl
/-- Evaluation of `rbInvRhd`. -/
@[simp, grind =] theorem rbInvRhd_apply (T : A ≃ₗ[R] A) (x y : A) :
    rbInvRhd R T x y = T (x * T.symm y) := rfl
end RotaBaxterPostNovikov

section RotaBaxterPostNovikovThms
variable {R A : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]

/-- **Post-Novikov triple from a Rota–Baxter operator** (Corollary 2.18(i)): any Rota–Baxter
operator `T` of weight `lam` on a left Novikov `R`-algebra `A` induces the post-Novikov triple
`(oOpCirc lam, rbLhd R T, rbRhd R T)`. -/
theorem isPostNovikovTriple_of_isRotaBaxter {lam : R} {T : Module.End R A}
    (hT : IsRotaBaxterOperator R lam T) :
    IsPostNovikovTriple (oOpCirc lam) (rbLhd R T) (rbRhd R T) := by
  have hO : IsOOperator (mulLeft R (A := A)) (mulRight R (A := A)) lam T :=
    (isOOperator_self_iff_isRotaBaxterOperator R lam T).mpr hT
  have hrbL : rbLhd R T = oOpLhd (mulRight R (A := A)) T := by ext x y; rfl
  have hrbR : rbRhd R T = oOpRhd (mulLeft R (A := A)) T := by ext x y; rfl
  rw [hrbL, hrbR]
  exact isPostNovikovTriple_of_isOOperator hO

/-- **Compatible post-Novikov triple from an invertible Rota–Baxter operator** (Corollary 2.18(ii)):
any invertible Rota–Baxter operator `T : A ≃ₗ[R] A` of weight `lam` on a left Novikov `R`-algebra
`A` induces the compatible post-Novikov triple `(rbInvCirc R lam T, rbInvLhd R T, rbInvRhd R T)`. -/
theorem isCompatiblePostNovikov_of_isRotaBaxter {lam : R} {T : A ≃ₗ[R] A}
    (hT : IsRotaBaxterOperator R lam T.toLinearMap) :
    IsCompatiblePostNovikov (rbInvCirc R lam T) (rbInvLhd R T) (rbInvRhd R T) := by
  refine ⟨?_, fun a b ↦ ?_⟩
  · have h1 := isPostNovikovTriple_of_isRotaBaxter hT
    refine h1.of_surjective_hom ?_ T.surjective
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> simp
  · have hrb := hT (T.symm a) (T.symm b)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hrb
    simp only [rbInvRhd_apply, rbInvLhd_apply, rbInvCirc_apply, ← map_smul, ← map_add]
    exact hrb
end RotaBaxterPostNovikovThms

end Papers.arxiv_2505_20735
