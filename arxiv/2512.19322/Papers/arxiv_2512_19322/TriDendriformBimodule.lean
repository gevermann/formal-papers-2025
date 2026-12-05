module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Alhussein, "A New Approach to
   Defining Cochain Complexes for Tri-dendriform algebra", arXiv:2512.19322 (v1),
   https://arxiv.org/abs/2512.19322. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.RotaBaxter.Tridendriform
public import Mathlib.LinearAlgebra.Multilinear.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Tri-dendriform Bimodules, Split-Null Extensions, and Cochain Spaces

Let $R$ be a commutative semiring, $B$ an $R$-module equipped with a Loday–Ronco tri-dendriform
algebra structure `T : TridendriformAlgebra R B`, and $N$ an $R$-module. This module develops:

1. **Tri-dendriform bimodules and split-null extensions**: the three split-null bilinear operations
   `splitPrec`, `splitSucc`, and `splitDot` on $B \times N$, the 21-identity predicate `IsBimodule`,
   the split-null characterization equivalence `isTridendriformTriple_split_iff`, bundled
   tri-dendriform bimodules `Bimodule`, the split-null tridendriform algebra
   `Bimodule.splitExtension`, and the regular bimodule `Bimodule.regular`.
2. **Nonempty subset index types and tri-dendriform cochain modules**: the index type
   `NonemptyFinset n` of nonempty subsets of `Fin n`, explicit index constants and summation
   decompositions in degrees $0$, $1$, $2$, and $3$, the cochain module `Cochain R B N n`, and the
   degree-$1$ linear equivalence `cochainOneEquiv`.

## Main declarations

- `Papers.«arxiv-2512.19322».splitPrec`, `Papers.«arxiv-2512.19322».splitSucc`,
  `Papers.«arxiv-2512.19322».splitDot`: split-null $R$-bilinear operations on $B \times N$.
- `Papers.«arxiv-2512.19322».IsBimodule`,
  `Papers.«arxiv-2512.19322».isTridendriformTriple_split_iff`: the 21 tri-dendriform bimodule
  identities and their equivalence with the tridendriform axioms on $B \times N$.
- `Papers.«arxiv-2512.19322».Bimodule`, `Papers.«arxiv-2512.19322».Bimodule.splitExtension`,
  `Papers.«arxiv-2512.19322».Bimodule.regular`: bundled tri-dendriform bimodules, split-null
  extension, and regular bimodule.
- `Papers.«arxiv-2512.19322».NonemptyFinset`, `Papers.«arxiv-2512.19322».idxPrec`,
  `Papers.«arxiv-2512.19322».idxSucc`, `Papers.«arxiv-2512.19322».idxDot`,
  `Papers.«arxiv-2512.19322».sum_nonemptyFinset_two`,
  `Papers.«arxiv-2512.19322».sum_nonemptyFinset_three`,
  `Papers.«arxiv-2512.19322».Cochain`, `Papers.«arxiv-2512.19322».cochainOneEquiv`: nonempty
  subset indices and tri-dendriform cochain spaces $C^n_{\mathrm{tri}}(B, N)$.

## Source correspondence

- `main__2_.tex` (`arXiv:2512.19322v1`):
  - Section III, statement and setup of Theorem 6 (lines 359–382): $B$-bimodule coefficients $N$
    (`Bimodule`, `IsBimodule`, `Bimodule.regular`), nonempty subset index type (`NonemptyFinset`),
    and degree-$n$ tri-dendriform cochain spaces $C^n_{\mathrm{tri}}(B, N)$ (`Cochain`).
  - Degree-$1$, -$2$, and -$3$ subset enumerations in the proof of Theorem 6 (lines 393, 443–447,
    461–466, 655–691): `instUniqueNonemptyFinsetOne`, `idxPrec`, `idxSucc`, `idxDot`,
    `sum_nonemptyFinset_two`, `idxThreeZero` through `idxThreeUniv`, `sum_nonemptyFinset_three`,
    and `cochainOneEquiv`.
-/

public section

namespace Papers.arxiv_2512_19322

open TridendriformAlgebra

/-! ### 1. Tri-dendriform bimodules and split-null extensions -/

section SplitNull

variable {R B N : Type*} [CommSemiring R] [AddCommMonoid B] [Module R B]
  [AddCommMonoid N] [Module R N]

/-- The split-null left tri-dendriform operation $\prec$ on $B \times N$:
`splitPrec T lprec rprec (b₁, m₁) (b₂, m₂) = (T.prec b₁ b₂, lprec b₁ m₂ + rprec m₁ b₂)`. -/
def splitPrec (T : TridendriformAlgebra R B) (lprec : B →ₗ[R] N →ₗ[R] N)
    (rprec : N →ₗ[R] B →ₗ[R] N) : (B × N) →ₗ[R] (B × N) →ₗ[R] (B × N) :=
  LinearMap.mk₂ R (fun x y ↦ (T.prec x.1 y.1, lprec x.1 y.2 + rprec x.2 y.1))
    (fun x₁ x₂ y ↦ by ext <;> simp [add_add_add_comm])
    (fun c x y ↦ by ext <;> simp [smul_add])
    (fun x y₁ y₂ ↦ by ext <;> simp [add_add_add_comm])
    (fun c x y ↦ by ext <;> simp [smul_add])

theorem splitPrec_def (T : TridendriformAlgebra R B) (lprec : B →ₗ[R] N →ₗ[R] N)
    (rprec : N →ₗ[R] B →ₗ[R] N) :
    splitPrec T lprec rprec =
      LinearMap.mk₂ R (fun x y ↦ (T.prec x.1 y.1, lprec x.1 y.2 + rprec x.2 y.1))
        (fun x₁ x₂ y ↦ by ext <;> simp [add_add_add_comm])
        (fun c x y ↦ by ext <;> simp [smul_add])
        (fun x y₁ y₂ ↦ by ext <;> simp [add_add_add_comm])
        (fun c x y ↦ by ext <;> simp [smul_add]) := by rfl

@[simp, grind =]
theorem splitPrec_apply (T : TridendriformAlgebra R B) (lprec : B →ₗ[R] N →ₗ[R] N)
    (rprec : N →ₗ[R] B →ₗ[R] N) (x y : B × N) :
    splitPrec T lprec rprec x y = (T.prec x.1 y.1, lprec x.1 y.2 + rprec x.2 y.1) := by rfl

/-- The split-null right tri-dendriform operation $\succ$ on $B \times N$:
`splitSucc T lsucc rsucc (b₁, m₁) (b₂, m₂) = (T.succ b₁ b₂, lsucc b₁ m₂ + rsucc m₁ b₂)`. -/
def splitSucc (T : TridendriformAlgebra R B) (lsucc : B →ₗ[R] N →ₗ[R] N)
    (rsucc : N →ₗ[R] B →ₗ[R] N) : (B × N) →ₗ[R] (B × N) →ₗ[R] (B × N) :=
  LinearMap.mk₂ R (fun x y ↦ (T.succ x.1 y.1, lsucc x.1 y.2 + rsucc x.2 y.1))
    (fun x₁ x₂ y ↦ by ext <;> simp [add_add_add_comm])
    (fun c x y ↦ by ext <;> simp [smul_add])
    (fun x y₁ y₂ ↦ by ext <;> simp [add_add_add_comm])
    (fun c x y ↦ by ext <;> simp [smul_add])

theorem splitSucc_def (T : TridendriformAlgebra R B) (lsucc : B →ₗ[R] N →ₗ[R] N)
    (rsucc : N →ₗ[R] B →ₗ[R] N) :
    splitSucc T lsucc rsucc =
      LinearMap.mk₂ R (fun x y ↦ (T.succ x.1 y.1, lsucc x.1 y.2 + rsucc x.2 y.1))
        (fun x₁ x₂ y ↦ by ext <;> simp [add_add_add_comm])
        (fun c x y ↦ by ext <;> simp [smul_add])
        (fun x y₁ y₂ ↦ by ext <;> simp [add_add_add_comm])
        (fun c x y ↦ by ext <;> simp [smul_add]) := by rfl

@[simp, grind =]
theorem splitSucc_apply (T : TridendriformAlgebra R B) (lsucc : B →ₗ[R] N →ₗ[R] N)
    (rsucc : N →ₗ[R] B →ₗ[R] N) (x y : B × N) :
    splitSucc T lsucc rsucc x y = (T.succ x.1 y.1, lsucc x.1 y.2 + rsucc x.2 y.1) := by rfl

/-- The split-null middle tri-dendriform operation $\cdot$ on $B \times N$:
`splitDot T ldot rdot (b₁, m₁) (b₂, m₂) = (T.dot b₁ b₂, ldot b₁ m₂ + rdot m₁ b₂)`. -/
def splitDot (T : TridendriformAlgebra R B) (ldot : B →ₗ[R] N →ₗ[R] N)
    (rdot : N →ₗ[R] B →ₗ[R] N) : (B × N) →ₗ[R] (B × N) →ₗ[R] (B × N) :=
  LinearMap.mk₂ R (fun x y ↦ (T.dot x.1 y.1, ldot x.1 y.2 + rdot x.2 y.1))
    (fun x₁ x₂ y ↦ by ext <;> simp [add_add_add_comm])
    (fun c x y ↦ by ext <;> simp [smul_add])
    (fun x y₁ y₂ ↦ by ext <;> simp [add_add_add_comm])
    (fun c x y ↦ by ext <;> simp [smul_add])

theorem splitDot_def (T : TridendriformAlgebra R B) (ldot : B →ₗ[R] N →ₗ[R] N)
    (rdot : N →ₗ[R] B →ₗ[R] N) :
    splitDot T ldot rdot =
      LinearMap.mk₂ R (fun x y ↦ (T.dot x.1 y.1, ldot x.1 y.2 + rdot x.2 y.1))
        (fun x₁ x₂ y ↦ by ext <;> simp [add_add_add_comm])
        (fun c x y ↦ by ext <;> simp [smul_add])
        (fun x y₁ y₂ ↦ by ext <;> simp [add_add_add_comm])
        (fun c x y ↦ by ext <;> simp [smul_add]) := by rfl

@[simp, grind =]
theorem splitDot_apply (T : TridendriformAlgebra R B) (ldot : B →ₗ[R] N →ₗ[R] N)
    (rdot : N →ₗ[R] B →ₗ[R] N) (x y : B × N) :
    splitDot T ldot rdot x y = (T.dot x.1 y.1, ldot x.1 y.2 + rdot x.2 y.1) := by rfl

/-- Six $R$-bilinear actions `lprec lsucc ldot : B →ₗ[R] N →ₗ[R] N` and
`rprec rsucc rdot : N →ₗ[R] B →ₗ[R] N` form a tri-dendriform bimodule over a tri-dendriform
algebra `T : TridendriformAlgebra R B` if they satisfy the 21 Loday–Ronco tri-dendriform bimodule
identities obtained by placing one argument in $N$ and two arguments in $B$ across each of the
seven tri-dendriform axioms. -/
def IsBimodule (T : TridendriformAlgebra R B) (lprec lsucc ldot : B →ₗ[R] N →ₗ[R] N)
    (rprec rsucc rdot : N →ₗ[R] B →ₗ[R] N) : Prop :=
  (∀ m : N, ∀ y z : B,
      rprec (rprec m y) z = rprec m (T.prec y z + T.succ y z + T.dot y z)) ∧
    (∀ x : B, ∀ m : N, ∀ z : B,
      rprec (lprec x m) z = lprec x (rprec m z + rsucc m z + rdot m z)) ∧
    (∀ x y : B, ∀ m : N,
      lprec (T.prec x y) m = lprec x (lprec y m + lsucc y m + ldot y m)) ∧
    (∀ m : N, ∀ y z : B, rprec (rsucc m y) z = rsucc m (T.prec y z)) ∧
    (∀ x : B, ∀ m : N, ∀ z : B, rprec (lsucc x m) z = lsucc x (rprec m z)) ∧
    (∀ x y : B, ∀ m : N, lprec (T.succ x y) m = lsucc x (lprec y m)) ∧
    (∀ m : N, ∀ y z : B,
      rsucc m (T.succ y z) = rsucc (rprec m y + rsucc m y + rdot m y) z) ∧
    (∀ x : B, ∀ m : N, ∀ z : B,
      lsucc x (rsucc m z) = rsucc (lprec x m + lsucc x m + ldot x m) z) ∧
    (∀ x y : B, ∀ m : N,
      lsucc x (lsucc y m) = lsucc (T.prec x y + T.succ x y + T.dot x y) m) ∧
    (∀ m : N, ∀ y z : B, rdot (rsucc m y) z = rsucc m (T.dot y z)) ∧
    (∀ x : B, ∀ m : N, ∀ z : B, rdot (lsucc x m) z = lsucc x (rdot m z)) ∧
    (∀ x y : B, ∀ m : N, ldot (T.succ x y) m = lsucc x (ldot y m)) ∧
    (∀ m : N, ∀ y z : B, rdot (rprec m y) z = rdot m (T.succ y z)) ∧
    (∀ x : B, ∀ m : N, ∀ z : B, rdot (lprec x m) z = ldot x (rsucc m z)) ∧
    (∀ x y : B, ∀ m : N, ldot (T.prec x y) m = ldot x (lsucc y m)) ∧
    (∀ m : N, ∀ y z : B, rprec (rdot m y) z = rdot m (T.prec y z)) ∧
    (∀ x : B, ∀ m : N, ∀ z : B, rprec (ldot x m) z = ldot x (rprec m z)) ∧
    (∀ x y : B, ∀ m : N, lprec (T.dot x y) m = ldot x (lprec y m)) ∧
    (∀ m : N, ∀ y z : B, rdot (rdot m y) z = rdot m (T.dot y z)) ∧
    (∀ x : B, ∀ m : N, ∀ z : B, rdot (ldot x m) z = ldot x (rdot m z)) ∧
    (∀ x y : B, ∀ m : N, ldot (T.dot x y) m = ldot x (ldot y m))

theorem isBimodule_def (T : TridendriformAlgebra R B) (lprec lsucc ldot : B →ₗ[R] N →ₗ[R] N)
    (rprec rsucc rdot : N →ₗ[R] B →ₗ[R] N) :
    IsBimodule T lprec lsucc ldot rprec rsucc rdot =
      ((∀ m y z, rprec (rprec m y) z = rprec m (T.prec y z + T.succ y z + T.dot y z)) ∧
        (∀ x m z, rprec (lprec x m) z = lprec x (rprec m z + rsucc m z + rdot m z)) ∧
        (∀ x y m, lprec (T.prec x y) m = lprec x (lprec y m + lsucc y m + ldot y m)) ∧
        (∀ m y z, rprec (rsucc m y) z = rsucc m (T.prec y z)) ∧
        (∀ x m z, rprec (lsucc x m) z = lsucc x (rprec m z)) ∧
        (∀ x y m, lprec (T.succ x y) m = lsucc x (lprec y m)) ∧
        (∀ m y z, rsucc m (T.succ y z) = rsucc (rprec m y + rsucc m y + rdot m y) z) ∧
        (∀ x m z, lsucc x (rsucc m z) = rsucc (lprec x m + lsucc x m + ldot x m) z) ∧
        (∀ x y m, lsucc x (lsucc y m) = lsucc (T.prec x y + T.succ x y + T.dot x y) m) ∧
        (∀ m y z, rdot (rsucc m y) z = rsucc m (T.dot y z)) ∧
        (∀ x m z, rdot (lsucc x m) z = lsucc x (rdot m z)) ∧
        (∀ x y m, ldot (T.succ x y) m = lsucc x (ldot y m)) ∧
        (∀ m y z, rdot (rprec m y) z = rdot m (T.succ y z)) ∧
        (∀ x m z, rdot (lprec x m) z = ldot x (rsucc m z)) ∧
        (∀ x y m, ldot (T.prec x y) m = ldot x (lsucc y m)) ∧
        (∀ m y z, rprec (rdot m y) z = rdot m (T.prec y z)) ∧
        (∀ x m z, rprec (ldot x m) z = ldot x (rprec m z)) ∧
        (∀ x y m, lprec (T.dot x y) m = ldot x (lprec y m)) ∧
        (∀ m y z, rdot (rdot m y) z = rdot m (T.dot y z)) ∧
        (∀ x m z, rdot (ldot x m) z = ldot x (rdot m z)) ∧
        (∀ x y m, ldot (T.dot x y) m = ldot x (ldot y m))) := by rfl

@[simp, grind =]
lemma isBimodule_iff {T : TridendriformAlgebra R B} {lprec lsucc ldot : B →ₗ[R] N →ₗ[R] N}
    {rprec rsucc rdot : N →ₗ[R] B →ₗ[R] N} :
    IsBimodule T lprec lsucc ldot rprec rsucc rdot ↔
      (∀ m y z, rprec (rprec m y) z = rprec m (T.prec y z + T.succ y z + T.dot y z)) ∧
        (∀ x m z, rprec (lprec x m) z = lprec x (rprec m z + rsucc m z + rdot m z)) ∧
        (∀ x y m, lprec (T.prec x y) m = lprec x (lprec y m + lsucc y m + ldot y m)) ∧
        (∀ m y z, rprec (rsucc m y) z = rsucc m (T.prec y z)) ∧
        (∀ x m z, rprec (lsucc x m) z = lsucc x (rprec m z)) ∧
        (∀ x y m, lprec (T.succ x y) m = lsucc x (lprec y m)) ∧
        (∀ m y z, rsucc m (T.succ y z) = rsucc (rprec m y + rsucc m y + rdot m y) z) ∧
        (∀ x m z, lsucc x (rsucc m z) = rsucc (lprec x m + lsucc x m + ldot x m) z) ∧
        (∀ x y m, lsucc x (lsucc y m) = lsucc (T.prec x y + T.succ x y + T.dot x y) m) ∧
        (∀ m y z, rdot (rsucc m y) z = rsucc m (T.dot y z)) ∧
        (∀ x m z, rdot (lsucc x m) z = lsucc x (rdot m z)) ∧
        (∀ x y m, ldot (T.succ x y) m = lsucc x (ldot y m)) ∧
        (∀ m y z, rdot (rprec m y) z = rdot m (T.succ y z)) ∧
        (∀ x m z, rdot (lprec x m) z = ldot x (rsucc m z)) ∧
        (∀ x y m, ldot (T.prec x y) m = ldot x (lsucc y m)) ∧
        (∀ m y z, rprec (rdot m y) z = rdot m (T.prec y z)) ∧
        (∀ x m z, rprec (ldot x m) z = ldot x (rprec m z)) ∧
        (∀ x y m, lprec (T.dot x y) m = ldot x (lprec y m)) ∧
        (∀ m y z, rdot (rdot m y) z = rdot m (T.dot y z)) ∧
        (∀ x m z, rdot (ldot x m) z = ldot x (rdot m z)) ∧
        (∀ x y m, ldot (T.dot x y) m = ldot x (ldot y m)) := by rfl

private lemma split_assoc_iff
    {S₁ S₂ : (B × N) →ₗ[R] (B × N) →ₗ[R] (B × N)} {op₁ op₂ : B →ₗ[R] B →ₗ[R] B}
    {lop₁ lop₂ : B →ₗ[R] N →ₗ[R] N} {rop₁ rop₂ : N →ₗ[R] B →ₗ[R] N}
    (hS₁ : ∀ x y, S₁ x y = (op₁ x.1 y.1, lop₁ x.1 y.2 + rop₁ x.2 y.1))
    (hS₂ : ∀ x y, S₂ x y = (op₂ x.1 y.1, lop₂ x.1 y.2 + rop₂ x.2 y.1))
    (hop : ∀ x y z : B, op₁ (op₂ x y) z = op₂ x (op₁ y z)) :
    (∀ u v w : B × N, S₁ (S₂ u v) w = S₂ u (S₁ v w)) ↔
      (∀ m y z, rop₁ (rop₂ m y) z = rop₂ m (op₁ y z)) ∧
        (∀ x m z, rop₁ (lop₂ x m) z = lop₂ x (rop₁ m z)) ∧
        (∀ x y m, lop₁ (op₂ x y) m = lop₂ x (lop₁ y m)) := by
  constructor
  · intro h
    exact ⟨fun m y z ↦ by simpa [hS₁, hS₂] using congrArg Prod.snd (h (0, m) (y, 0) (z, 0)),
      fun x m z ↦ by simpa [hS₁, hS₂] using congrArg Prod.snd (h (x, 0) (0, m) (z, 0)),
      fun x y m ↦ by simpa [hS₁, hS₂] using congrArg Prod.snd (h (x, 0) (y, 0) (0, m))⟩
  · rintro ⟨h₁, h₂, h₃⟩ ⟨x, m₁⟩ ⟨y, m₂⟩ ⟨z, m₃⟩
    rw [hS₂, hS₁, hS₁, hS₂]
    ext
    · exact hop x y z
    · simp only [map_add, LinearMap.add_apply, h₁, h₂, h₃]; abel

/-- Split-null characterization of tri-dendriform bimodules: the split-null operations
`(splitPrec T lprec rprec, splitSucc T lsucc rsucc, splitDot T ldot rdot)` form a Loday–Ronco
tridendriform triple on $B \times N$ if and only if the six bilinear actions satisfy `IsBimodule`.
-/
theorem isTridendriformTriple_split_iff (T : TridendriformAlgebra R B)
    (lprec lsucc ldot : B →ₗ[R] N →ₗ[R] N) (rprec rsucc rdot : N →ₗ[R] B →ₗ[R] N) :
    IsTridendriformTriple (splitPrec T lprec rprec) (splitSucc T lsucc rsucc)
      (splitDot T ldot rdot) ↔
      IsBimodule T lprec lsucc ldot rprec rsucc rdot := by
  have hA1 :
      (∀ u v w : B × N,
          splitPrec T lprec rprec (splitPrec T lprec rprec u v) w =
            splitPrec T lprec rprec u
              (splitPrec T lprec rprec v w + splitSucc T lsucc rsucc v w +
                splitDot T ldot rdot v w)) ↔
        (∀ m y z, rprec (rprec m y) z = rprec m (T.prec y z + T.succ y z + T.dot y z)) ∧
          (∀ x m z, rprec (lprec x m) z = lprec x (rprec m z + rsucc m z + rdot m z)) ∧
          (∀ x y m, lprec (T.prec x y) m = lprec x (lprec y m + lsucc y m + ldot y m)) := by
    constructor
    · intro h
      exact ⟨fun m y z ↦ by simpa using congrArg Prod.snd (h (0, m) (y, 0) (z, 0)),
        fun x m z ↦ by simpa using congrArg Prod.snd (h (x, 0) (0, m) (z, 0)),
        fun x y m ↦ by simpa using congrArg Prod.snd (h (x, 0) (y, 0) (0, m))⟩
    · rintro ⟨h₁, h₂, h₃⟩ ⟨x, m₁⟩ ⟨y, m₂⟩ ⟨z, m₃⟩
      ext
      · simpa only [splitPrec_apply, splitSucc_apply, splitDot_apply, Prod.fst_add] using
          T.prec_prec x y z
      · simp only [splitPrec_apply, splitSucc_apply, splitDot_apply, Prod.snd_add,
          map_add, LinearMap.add_apply, h₁, h₂, h₃]; abel
  have hA3 :
      (∀ u v w : B × N,
          splitSucc T lsucc rsucc u (splitSucc T lsucc rsucc v w) =
            splitSucc T lsucc rsucc
              (splitPrec T lprec rprec u v + splitSucc T lsucc rsucc u v +
                splitDot T ldot rdot u v) w) ↔
        (∀ m y z, rsucc m (T.succ y z) = rsucc (rprec m y + rsucc m y + rdot m y) z) ∧
          (∀ x m z, lsucc x (rsucc m z) = rsucc (lprec x m + lsucc x m + ldot x m) z) ∧
          (∀ x y m, lsucc x (lsucc y m) = lsucc (T.prec x y + T.succ x y + T.dot x y) m) := by
    constructor
    · intro h
      exact ⟨fun m y z ↦ by simpa using congrArg Prod.snd (h (0, m) (y, 0) (z, 0)),
        fun x m z ↦ by simpa using congrArg Prod.snd (h (x, 0) (0, m) (z, 0)),
        fun x y m ↦ by simpa using congrArg Prod.snd (h (x, 0) (y, 0) (0, m))⟩
    · rintro ⟨h₁, h₂, h₃⟩ ⟨x, m₁⟩ ⟨y, m₂⟩ ⟨z, m₃⟩
      ext
      · simpa only [splitPrec_apply, splitSucc_apply, splitDot_apply, Prod.fst_add] using
          T.succ_succ x y z
      · simp only [splitPrec_apply, splitSucc_apply, splitDot_apply, Prod.snd_add,
          map_add, LinearMap.add_apply, h₁, h₂, h₃]; abel
  have hA5 :
      (∀ u v w : B × N,
          splitDot T ldot rdot (splitPrec T lprec rprec u v) w =
            splitDot T ldot rdot u (splitSucc T lsucc rsucc v w)) ↔
        (∀ m y z, rdot (rprec m y) z = rdot m (T.succ y z)) ∧
          (∀ x m z, rdot (lprec x m) z = ldot x (rsucc m z)) ∧
          (∀ x y m, ldot (T.prec x y) m = ldot x (lsucc y m)) := by
    constructor
    · intro h
      exact ⟨fun m y z ↦ by simpa using congrArg Prod.snd (h (0, m) (y, 0) (z, 0)),
        fun x m z ↦ by simpa using congrArg Prod.snd (h (x, 0) (0, m) (z, 0)),
        fun x y m ↦ by simpa using congrArg Prod.snd (h (x, 0) (y, 0) (0, m))⟩
    · rintro ⟨h₁, h₂, h₃⟩ ⟨x, m₁⟩ ⟨y, m₂⟩ ⟨z, m₃⟩
      ext
      · simpa only [splitPrec_apply, splitSucc_apply, splitDot_apply] using T.dot_prec x y z
      · simp only [splitPrec_apply, splitSucc_apply, splitDot_apply, map_add, LinearMap.add_apply,
          h₁, h₂, h₃]; abel
  have hA2 := split_assoc_iff (splitPrec_apply T lprec rprec) (splitSucc_apply T lsucc rsucc)
    T.prec_succ
  have hA4 := split_assoc_iff (splitDot_apply T ldot rdot) (splitSucc_apply T lsucc rsucc)
    T.dot_succ
  have hA6 := split_assoc_iff (splitPrec_apply T lprec rprec) (splitDot_apply T ldot rdot)
    T.prec_dot
  have hA7 := split_assoc_iff (splitDot_apply T ldot rdot) (splitDot_apply T ldot rdot) T.dot_dot
  rw [isTridendriformTriple_iff, isBimodule_iff, hA1, hA2, hA3, hA4, hA5, hA6, hA7]
  simp only [and_assoc]

/-- The six zero bilinear actions satisfy `IsBimodule` over any tri-dendriform algebra $T$. -/
theorem isBimodule_zero (T : TridendriformAlgebra R B) :
    IsBimodule T (0 : B →ₗ[R] N →ₗ[R] N) 0 0 (0 : N →ₗ[R] B →ₗ[R] N) 0 0 := by
  simp [isBimodule_iff]

/-- The six operations `(T.prec, T.succ, T.dot, T.prec, T.succ, T.dot)` of a tri-dendriform algebra
$T$ satisfy `IsBimodule` on $B$ itself. -/
theorem isBimodule_regular (T : TridendriformAlgebra R B) :
    IsBimodule T T.prec T.succ T.dot T.prec T.succ T.dot :=
  ⟨T.prec_prec, T.prec_prec, T.prec_prec, T.prec_succ, T.prec_succ, T.prec_succ,
    T.succ_succ, T.succ_succ, T.succ_succ, T.dot_succ, T.dot_succ, T.dot_succ,
    T.dot_prec, T.dot_prec, T.dot_prec, T.prec_dot, T.prec_dot, T.prec_dot,
    T.dot_dot, T.dot_dot, T.dot_dot⟩

end SplitNull

section BundledBimodule

variable {R B : Type*} [CommSemiring R] [AddCommMonoid B] [Module R B]

/-- Bundled tri-dendriform bimodule over a Loday–Ronco tri-dendriform algebra
`T : TridendriformAlgebra R B` on an $R$-module $N$, consisting of left actions `lprec`, `lsucc`,
`ldot : B →ₗ[R] N →ₗ[R] N` and right actions `rprec`, `rsucc`, `rdot : N →ₗ[R] B →ₗ[R] N`
satisfying the 21 tri-dendriform bimodule identities `IsBimodule`. -/
structure Bimodule (T : TridendriformAlgebra R B) (N : Type*) [AddCommMonoid N] [Module R N] where
  /-- Left $\prec$-action $B \to_R N \to_R N$. -/
  lprec : B →ₗ[R] N →ₗ[R] N
  /-- Left $\succ$-action $B \to_R N \to_R N$. -/
  lsucc : B →ₗ[R] N →ₗ[R] N
  /-- Left $\cdot$-action $B \to_R N \to_R N$. -/
  ldot : B →ₗ[R] N →ₗ[R] N
  /-- Right $\prec$-action $N \to_R B \to_R N$. -/
  rprec : N →ₗ[R] B →ₗ[R] N
  /-- Right $\succ$-action $N \to_R B \to_R N$. -/
  rsucc : N →ₗ[R] B →ₗ[R] N
  /-- Right $\cdot$-action $N \to_R B \to_R N$. -/
  rdot : N →ₗ[R] B →ₗ[R] N
  /-- The 21 Loday–Ronco tri-dendriform bimodule identities. -/
  isBimodule' : IsBimodule T lprec lsucc ldot rprec rsucc rdot

namespace Bimodule

variable {N : Type*} [AddCommMonoid N] [Module R N] {T : TridendriformAlgebra R B}

/-- Two tri-dendriform bimodule structures on $N$ over $T$ are equal if all six left and right
bilinear actions agree pointwise. -/
@[ext]
theorem ext {M₁ M₂ : Bimodule T N}
    (hlprec : ∀ b m, M₁.lprec b m = M₂.lprec b m)
    (hlsucc : ∀ b m, M₁.lsucc b m = M₂.lsucc b m)
    (hldot : ∀ b m, M₁.ldot b m = M₂.ldot b m)
    (hrprec : ∀ m b, M₁.rprec m b = M₂.rprec m b)
    (hrsucc : ∀ m b, M₁.rsucc m b = M₂.rsucc m b)
    (hrdot : ∀ m b, M₁.rdot m b = M₂.rdot m b) : M₁ = M₂ := by
  rcases M₁ with ⟨lp₁, ls₁, ld₁, rp₁, rs₁, rd₁, _⟩
  rcases M₂ with ⟨lp₂, ls₂, ld₂, rp₂, rs₂, rd₂, _⟩
  obtain rfl : lp₁ = lp₂ := LinearMap.ext₂ hlprec
  obtain rfl : ls₁ = ls₂ := LinearMap.ext₂ hlsucc
  obtain rfl : ld₁ = ld₂ := LinearMap.ext₂ hldot
  obtain rfl : rp₁ = rp₂ := LinearMap.ext₂ hrprec
  obtain rfl : rs₁ = rs₂ := LinearMap.ext₂ hrsucc
  obtain rfl : rd₁ = rd₂ := LinearMap.ext₂ hrdot
  rfl

/-- Every bundled `Bimodule` satisfies `IsBimodule`. -/
theorem isBimodule (M : Bimodule T N) :
    IsBimodule T M.lprec M.lsucc M.ldot M.rprec M.rsucc M.rdot := M.isBimodule'

/-- Trivial tri-dendriform bimodule structure on $N$ with all six actions equal to zero. -/
instance instZero : Zero (Bimodule T N) where
  zero := ⟨0, 0, 0, 0, 0, 0, isBimodule_zero T⟩

/-- Default inhabited instance on `Bimodule T N` given by the zero bimodule. -/
instance instInhabited : Inhabited (Bimodule T N) := ⟨0⟩

@[simp, grind =] theorem zero_lprec : (0 : Bimodule T N).lprec = 0 := by rfl
@[simp, grind =] theorem zero_lsucc : (0 : Bimodule T N).lsucc = 0 := by rfl
@[simp, grind =] theorem zero_ldot : (0 : Bimodule T N).ldot = 0 := by rfl
@[simp, grind =] theorem zero_rprec : (0 : Bimodule T N).rprec = 0 := by rfl
@[simp, grind =] theorem zero_rsucc : (0 : Bimodule T N).rsucc = 0 := by rfl
@[simp, grind =] theorem zero_rdot : (0 : Bimodule T N).rdot = 0 := by rfl

/-- Total left action $b \circ m = b \prec m + b \succ m + b \cdot m$ of $B$ on $N$. -/
def lTotalMul (M : Bimodule T N) : B →ₗ[R] N →ₗ[R] N := M.lprec + M.lsucc + M.ldot

theorem lTotalMul_def (M : Bimodule T N) : M.lTotalMul = M.lprec + M.lsucc + M.ldot := by rfl

@[simp, grind =]
theorem lTotalMul_apply (M : Bimodule T N) (b : B) (m : N) :
    M.lTotalMul b m = M.lprec b m + M.lsucc b m + M.ldot b m := by rfl

/-- Total right action $m \circ b = m \prec b + m \succ b + m \cdot b$ of $B$ on $N$. -/
def rTotalMul (M : Bimodule T N) : N →ₗ[R] B →ₗ[R] N := M.rprec + M.rsucc + M.rdot

theorem rTotalMul_def (M : Bimodule T N) : M.rTotalMul = M.rprec + M.rsucc + M.rdot := by rfl

@[simp, grind =]
theorem rTotalMul_apply (M : Bimodule T N) (m : N) (b : B) :
    M.rTotalMul m b = M.rprec m b + M.rsucc m b + M.rdot m b := by rfl

/-- Split-null extension $B \oplus N$ (`B × N`) of a tri-dendriform algebra $T$ by a tri-dendriform
bimodule `M : Bimodule T N`, equipped with `splitPrec`, `splitSucc`, and `splitDot`. -/
def splitExtension (M : Bimodule T N) : TridendriformAlgebra R (B × N) :=
  ofIsTridendriformTriple (splitPrec T M.lprec M.rprec) (splitSucc T M.lsucc M.rsucc)
    (splitDot T M.ldot M.rdot) ((isTridendriformTriple_split_iff T _ _ _ _ _ _).mpr M.isBimodule')

theorem splitExtension_def (M : Bimodule T N) :
    M.splitExtension =
      ofIsTridendriformTriple (splitPrec T M.lprec M.rprec) (splitSucc T M.lsucc M.rsucc)
        (splitDot T M.ldot M.rdot)
        ((isTridendriformTriple_split_iff T _ _ _ _ _ _).mpr M.isBimodule') := by rfl

@[simp, grind =]
theorem splitExtension_prec_apply (M : Bimodule T N) (x y : B × N) :
    M.splitExtension.prec x y = (T.prec x.1 y.1, M.lprec x.1 y.2 + M.rprec x.2 y.1) := by
  simp [splitExtension_def]

@[simp, grind =]
theorem splitExtension_succ_apply (M : Bimodule T N) (x y : B × N) :
    M.splitExtension.succ x y = (T.succ x.1 y.1, M.lsucc x.1 y.2 + M.rsucc x.2 y.1) := by
  simp [splitExtension_def]

@[simp, grind =]
theorem splitExtension_dot_apply (M : Bimodule T N) (x y : B × N) :
    M.splitExtension.dot x y = (T.dot x.1 y.1, M.ldot x.1 y.2 + M.rdot x.2 y.1) := by
  simp [splitExtension_def]

/-- The regular (adjoint) tri-dendriform $B$-bimodule structure on $B$ itself, with left and right
actions given by `T.prec`, `T.succ`, and `T.dot`. -/
def regular (T : TridendriformAlgebra R B) : Bimodule T B :=
  ⟨T.prec, T.succ, T.dot, T.prec, T.succ, T.dot, isBimodule_regular T⟩

theorem regular_def (T : TridendriformAlgebra R B) :
    regular T = ⟨T.prec, T.succ, T.dot, T.prec, T.succ, T.dot, isBimodule_regular T⟩ := by rfl

@[simp, grind =] theorem regular_lprec (T : TridendriformAlgebra R B) :
    (regular T).lprec = T.prec := by rfl
@[simp, grind =] theorem regular_lsucc (T : TridendriformAlgebra R B) :
    (regular T).lsucc = T.succ := by rfl
@[simp, grind =] theorem regular_ldot (T : TridendriformAlgebra R B) :
    (regular T).ldot = T.dot := by rfl
@[simp, grind =] theorem regular_rprec (T : TridendriformAlgebra R B) :
    (regular T).rprec = T.prec := by rfl
@[simp, grind =] theorem regular_rsucc (T : TridendriformAlgebra R B) :
    (regular T).rsucc = T.succ := by rfl
@[simp, grind =] theorem regular_rdot (T : TridendriformAlgebra R B) :
    (regular T).rdot = T.dot := by rfl
@[simp, grind =] theorem regular_lTotalMul (T : TridendriformAlgebra R B) :
    (regular T).lTotalMul = T.totalMul := by rfl
@[simp, grind =] theorem regular_rTotalMul (T : TridendriformAlgebra R B) :
    (regular T).rTotalMul = T.totalMul := by rfl

end Bimodule

end BundledBimodule

/-! ### 2. Nonempty subset index type and tri-dendriform cochain modules -/

section NonemptyFinset

/-- The finite index type of nonempty subsets $I \subseteq \{0, \dots, n - 1\}$ (`Fin n`), indexing
the $2^n - 1$ components of a degree-$n$ tri-dendriform cochain. -/
abbrev NonemptyFinset (n : ℕ) : Type := {I : Finset (Fin n) // I.Nonempty}

/-- There are no nonempty subsets of `Fin 0`. -/
scoped instance instIsEmptyNonemptyFinsetZero : IsEmpty (NonemptyFinset 0) :=
  ⟨fun ⟨_, ⟨x, _⟩⟩ ↦ x.elim0⟩

/-- `Fin 1` has a unique nonempty subset, namely `{0}`. -/
scoped instance instUniqueNonemptyFinsetOne : Unique (NonemptyFinset 1) where
  default := ⟨{0}, Finset.singleton_nonempty 0⟩
  uniq := by
    rintro ⟨I, ⟨x, hx⟩⟩
    apply Subtype.ext
    ext y
    obtain rfl : x = 0 := Subsingleton.elim x 0
    obtain rfl : y = 0 := Subsingleton.elim y 0
    simp [hx]

/-- The underlying `Finset (Fin 1)` of the unique nonempty subset of `Fin 1` is `{0}`. -/
theorem nonemptyFinset_one_default_val :
    (default : NonemptyFinset 1).1 = ({0} : Finset (Fin 1)) := by rfl

/-- The singleton subset `{0}` of `Fin 2`, indexing the $\prec$-component of a $2$-cochain. -/
@[expose]
def idxPrec : NonemptyFinset 2 := ⟨{0}, Finset.singleton_nonempty 0⟩

theorem idxPrec_def : idxPrec = ⟨{0}, Finset.singleton_nonempty 0⟩ := by rfl
@[simp, grind =] theorem idxPrec_val : idxPrec.1 = ({0} : Finset (Fin 2)) := by rfl

/-- The singleton subset `{1}` of `Fin 2`, indexing the $\succ$-component of a $2$-cochain. -/
@[expose]
def idxSucc : NonemptyFinset 2 := ⟨{1}, Finset.singleton_nonempty 1⟩

theorem idxSucc_def : idxSucc = ⟨{1}, Finset.singleton_nonempty 1⟩ := by rfl
@[simp, grind =] theorem idxSucc_val : idxSucc.1 = ({1} : Finset (Fin 2)) := by rfl

/-- The full subset `{0, 1}` of `Fin 2`, indexing the $\cdot$-component of a $2$-cochain. -/
@[expose]
def idxDot : NonemptyFinset 2 := ⟨{0, 1}, ⟨0, by simp⟩⟩

theorem idxDot_def : idxDot = ⟨{0, 1}, ⟨0, by simp⟩⟩ := by rfl
@[simp, grind =] theorem idxDot_val : idxDot.1 = ({0, 1} : Finset (Fin 2)) := by rfl
theorem idxDot_val_eq_univ : idxDot.1 = (Finset.univ : Finset (Fin 2)) := by decide

/-- Exhaustive decomposition of a sum over `NonemptyFinset 2` into `idxPrec`, `idxSucc`, and
`idxDot`. -/
theorem sum_nonemptyFinset_two {α : Type*} [AddCommMonoid α] (f : NonemptyFinset 2 → α) :
    ∑ I : NonemptyFinset 2, f I = f idxPrec + f idxSucc + f idxDot := by
  have huniv : (Finset.univ : Finset (NonemptyFinset 2)) = {idxPrec, idxSucc, idxDot} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

/-- The subset `{0}` of `Fin 3` (first index in degree $3$). -/
@[expose]
def idxThreeZero : NonemptyFinset 3 := ⟨{0}, Finset.singleton_nonempty 0⟩

/-- The subset `{1}` of `Fin 3` (second index in degree $3$). -/
@[expose]
def idxThreeOne : NonemptyFinset 3 := ⟨{1}, Finset.singleton_nonempty 1⟩

/-- The subset `{2}` of `Fin 3` (third index in degree $3$). -/
@[expose]
def idxThreeTwo : NonemptyFinset 3 := ⟨{2}, Finset.singleton_nonempty 2⟩

/-- The subset `{0, 1}` of `Fin 3` (fourth index in degree $3$). -/
@[expose]
def idxThreeZeroOne : NonemptyFinset 3 := ⟨{0, 1}, ⟨0, by simp⟩⟩

/-- The subset `{0, 2}` of `Fin 3` (fifth index in degree $3$). -/
@[expose]
def idxThreeZeroTwo : NonemptyFinset 3 := ⟨{0, 2}, ⟨0, by simp⟩⟩

/-- The subset `{1, 2}` of `Fin 3` (sixth index in degree $3$). -/
@[expose]
def idxThreeOneTwo : NonemptyFinset 3 := ⟨{1, 2}, ⟨1, by simp⟩⟩

/-- The full subset `{0, 1, 2}` of `Fin 3` (seventh index in degree $3$). -/
@[expose]
def idxThreeUniv : NonemptyFinset 3 := ⟨{0, 1, 2}, ⟨0, by simp⟩⟩

theorem idxThreeZero_def : idxThreeZero = ⟨{0}, Finset.singleton_nonempty 0⟩ := by rfl
theorem idxThreeOne_def : idxThreeOne = ⟨{1}, Finset.singleton_nonempty 1⟩ := by rfl
theorem idxThreeTwo_def : idxThreeTwo = ⟨{2}, Finset.singleton_nonempty 2⟩ := by rfl
theorem idxThreeZeroOne_def : idxThreeZeroOne = ⟨{0, 1}, ⟨0, by simp⟩⟩ := by rfl
theorem idxThreeZeroTwo_def : idxThreeZeroTwo = ⟨{0, 2}, ⟨0, by simp⟩⟩ := by rfl
theorem idxThreeOneTwo_def : idxThreeOneTwo = ⟨{1, 2}, ⟨1, by simp⟩⟩ := by rfl
theorem idxThreeUniv_def : idxThreeUniv = ⟨{0, 1, 2}, ⟨0, by simp⟩⟩ := by rfl

@[simp, grind =] theorem idxThreeZero_val : idxThreeZero.1 = ({0} : Finset (Fin 3)) := by rfl
@[simp, grind =] theorem idxThreeOne_val : idxThreeOne.1 = ({1} : Finset (Fin 3)) := by rfl
@[simp, grind =] theorem idxThreeTwo_val : idxThreeTwo.1 = ({2} : Finset (Fin 3)) := by rfl
@[simp, grind =] theorem idxThreeZeroOne_val : idxThreeZeroOne.1 = ({0, 1} : Finset (Fin 3)) := by
  rfl
@[simp, grind =] theorem idxThreeZeroTwo_val : idxThreeZeroTwo.1 = ({0, 2} : Finset (Fin 3)) := by
  rfl
@[simp, grind =] theorem idxThreeOneTwo_val : idxThreeOneTwo.1 = ({1, 2} : Finset (Fin 3)) := by rfl
@[simp, grind =] theorem idxThreeUniv_val : idxThreeUniv.1 = ({0, 1, 2} : Finset (Fin 3)) := by rfl

/-- Exhaustive decomposition of a sum over `NonemptyFinset 3` into its seven canonical subsets. -/
theorem sum_nonemptyFinset_three {α : Type*} [AddCommMonoid α] (f : NonemptyFinset 3 → α) :
    ∑ I : NonemptyFinset 3, f I =
      f idxThreeZero + f idxThreeOne + f idxThreeTwo + f idxThreeZeroOne +
        f idxThreeZeroTwo + f idxThreeOneTwo + f idxThreeUniv := by
  have huniv : (Finset.univ : Finset (NonemptyFinset 3)) =
      {idxThreeZero, idxThreeOne, idxThreeTwo, idxThreeZeroOne, idxThreeZeroTwo,
        idxThreeOneTwo, idxThreeUniv} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  abel

end NonemptyFinset

section Cochain

/-- The $R$-module $C^n_{\mathrm{tri}}(B, N)$ of degree-$n$ tri-dendriform cochains of $B$ with
coefficients in $N$, consisting of families of $n$-multilinear maps $B^n \to N$ indexed by nonempty
subsets $I \subseteq \{0, \dots, n - 1\}$. -/
abbrev Cochain (R B N : Type*) [CommSemiring R] [AddCommMonoid B] [Module R B]
    [AddCommGroup N] [Module R N] (n : ℕ) : Type _ :=
  NonemptyFinset n → MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ B) N

variable {R B N : Type*} [CommSemiring R] [AddCommMonoid B] [Module R B]
  [AddCommGroup N] [Module R N]

/-- The degree-$0$ tri-dendriform cochain space $C^0_{\mathrm{tri}}(B, N)$ is trivial (`Unique`),
since `NonemptyFinset 0` is empty. -/
scoped instance instUniqueCochainZero : Unique (Cochain R B N 0) := Pi.uniqueOfIsEmpty _

variable (R B N) in
/-- Linear equivalence $C^1_{\mathrm{tri}}(B, N) \simeq_R (B \to_R N)$ identifying degree-$1$
tri-dendriform cochains with $R$-linear maps $B \to_R N$. -/
def cochainOneEquiv : Cochain R B N 1 ≃ₗ[R] (B →ₗ[R] N) where
  toFun g :=
    { toFun := fun b ↦ g default (fun _ ↦ b)
      map_add' := fun x y ↦ by
        have h : (fun _ : Fin 1 ↦ x + y) = Function.update (fun _ : Fin 1 ↦ x) 0 (x + y) := by
          ext i; rw [Subsingleton.elim i 0, Function.update_self]
        have h1 : (fun _ : Fin 1 ↦ x) = Function.update (fun _ : Fin 1 ↦ x) 0 x := by
          ext i; rw [Subsingleton.elim i 0, Function.update_self]
        have h2 : (fun _ : Fin 1 ↦ y) = Function.update (fun _ : Fin 1 ↦ x) 0 y := by
          ext i; rw [Subsingleton.elim i 0, Function.update_self]
        rw [h, (g default).map_update_add, ← h1, ← h2]
      map_smul' := fun c x ↦ by
        have h : (fun _ : Fin 1 ↦ c • x) = Function.update (fun _ : Fin 1 ↦ x) 0 (c • x) := by
          ext i; rw [Subsingleton.elim i 0, Function.update_self]
        have h1 : (fun _ : Fin 1 ↦ x) = Function.update (fun _ : Fin 1 ↦ x) 0 x := by
          ext i; rw [Subsingleton.elim i 0, Function.update_self]
        rw [h, (g default).map_update_smul, ← h1] }
  invFun f := fun _ ↦
    { toFun := fun b ↦ f (b 0)
      map_update_add' := by
        intro dec b i x y
        obtain rfl : dec = instDecidableEqFin 1 := Subsingleton.elim _ _
        obtain rfl : i = 0 := Subsingleton.elim i 0
        simp [Function.update_self]
      map_update_smul' := by
        intro dec b i c x
        obtain rfl : dec = instDecidableEqFin 1 := Subsingleton.elim _ _
        obtain rfl : i = 0 := Subsingleton.elim i 0
        simp [Function.update_self] }
  map_add' _ _ := by ext b; rfl
  map_smul' _ _ := by ext b; rfl
  left_inv g := by
    funext I
    obtain rfl : I = default := Subsingleton.elim I default
    ext b
    change g default (fun _ ↦ b 0) = g default b
    have hb : (fun _ : Fin 1 ↦ b 0) = b := funext fun i ↦ by rw [Subsingleton.elim i 0]
    rw [hb]
  right_inv _ := by ext b; rfl

@[simp, grind =]
theorem cochainOneEquiv_apply (g : Cochain R B N 1) (b : B) :
    cochainOneEquiv R B N g b = g default (fun _ ↦ b) := by rfl

@[simp, grind =]
theorem cochainOneEquiv_symm_apply (f : B →ₗ[R] N) (I : NonemptyFinset 1) (b : Fin 1 → B) :
    (cochainOneEquiv R B N).symm f I b = f (b 0) := by rfl

end Cochain

end Papers.arxiv_2512_19322
