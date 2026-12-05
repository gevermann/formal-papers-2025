module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Giuseppe Grimaldi, "Homomorphic
   encryption schemes based on coding theory and polynomials", arXiv:2509.13788,
   https://arxiv.org/abs/2509.13788. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Homomorphic.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Preliminaries for Homomorphic Encryption Schemes Based on Coding Theory and Polynomials

Formalizes Sections 1 and 2 of Giovanni Giuseppe Grimaldi,
*"Homomorphic encryption schemes based on coding theory and polynomials"* (`arXiv:2509.13788`,
`main.tex`, lines 85–189):

## Main definitions

* `Papers.arxiv_2509_13788.IsBinaryHomomorphism`,
  `Papers.arxiv_2509_13788.AlgebraicHomomorphicScheme`,
  `Papers.arxiv_2509_13788.CslibHomomorphicScheme`: algebraic homomorphisms and homomorphic
  encryption schemes (Section 1, `main.tex:86–107`).
* `Papers.arxiv_2509_13788.vectorSupport`, `Papers.arxiv_2509_13788.IsErroneousCodeword`,
  `Papers.arxiv_2509_13788.hadamardProd`: linear-code support, erroneous codewords, and Hadamard
  product on `TauCeti.LinearCode` (Section 2, `main.tex:114–138`).
* `Papers.arxiv_2509_13788.coordMatrix`, `Papers.arxiv_2509_13788.rankWeight`,
  `Papers.arxiv_2509_13788.coordSpan`, `Papers.arxiv_2509_13788.rankWeightSphere`: coordinate
  matrix `MAT(v)` and rank weight `rw(v)` over arbitrary finite-dimensional field extensions
  (Section 2, `main.tex:140–155`).
* `Papers.arxiv_2509_13788.polyMap`, `Papers.arxiv_2509_13788.polyProd`,
  `Papers.arxiv_2509_13788.idealMatrix`, `Papers.arxiv_2509_13788.sIdealGenMatrix`,
  `Papers.arxiv_2509_13788.sIdealParityCheckMatrix`: polynomial-quotient vector product, ideal
  matrices `IM_f(v)`, and `s`-ideal codes (Section 2, `main.tex:157–188`).

## Main results

* `Papers.arxiv_2509_13788.card_vectorSupport_eq_hammingNorm`,
  `Papers.arxiv_2509_13788.exists_codeword_add_error_of_erroneous`,
  `Papers.arxiv_2509_13788.linearCode_minDist_eq_sInf_hammingNorm`,
  `Papers.arxiv_2509_13788.linearCode_exists_generator_and_parityCheck`.
* `Papers.arxiv_2509_13788.rank_coordMatrix_eq_rankWeight`,
  `Papers.arxiv_2509_13788.rank_coordMatrix_indep_of_basis`.
* `Papers.arxiv_2509_13788.vecMul_idealMatrix_eq_polyProd`,
  `Papers.arxiv_2509_13788.idealMatrix_mul`,
  `Papers.arxiv_2509_13788.generatedBy_sIdealGenMatrix_eq_checkedBy`.
* Counterexamples documenting minor indexing/block-order discrepancies in `main.tex:159` and
  `main.tex:182–186`: `Papers.arxiv_2509_13788.oneIndexedPolyMap_not_surjective_counterexample`
  and `Papers.arxiv_2509_13788.sIdeal_swapped_parityCheck_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13788

open Finset Matrix Polynomial TauCeti

/-! ### Section 1: Homomorphisms and Homomorphic Encryption Schemes (`main.tex:85–112`) -/

section HomomorphicSchemes

/-- A map `F : S₁ → S₂` is a homomorphism between binary algebraic structures `(S₁, op₁)` and
`(S₂, op₂)` if `F (op₁ a b) = op₂ (F a) (F b)` for all `a, b : S₁` (`main.tex:86–90`). -/
def IsBinaryHomomorphism {S₁ S₂ : Type*} (op₁ : S₁ → S₁ → S₁) (op₂ : S₂ → S₂ → S₂)
    (F : S₁ → S₂) : Prop :=
  ∀ a b : S₁, F (op₁ a b) = op₂ (F a) (F b)

/-- Characterization of `IsBinaryHomomorphism`. -/
theorem isBinaryHomomorphism_iff {S₁ S₂ : Type*} {op₁ : S₁ → S₁ → S₁} {op₂ : S₂ → S₂ → S₂}
    {F : S₁ → S₂} :
    IsBinaryHomomorphism op₁ op₂ F ↔ ∀ a b : S₁, F (op₁ a b) = op₂ (F a) (F b) :=
  Iff.rfl

/-- Composition of binary homomorphisms is a binary homomorphism. -/
theorem IsBinaryHomomorphism.comp {S₁ S₂ S₃ : Type*}
    {op₁ : S₁ → S₁ → S₁} {op₂ : S₂ → S₂ → S₂} {op₃ : S₃ → S₃ → S₃}
    {F : S₁ → S₂} {G : S₂ → S₃}
    (hG : IsBinaryHomomorphism op₂ op₃ G) (hF : IsBinaryHomomorphism op₁ op₂ F) :
    IsBinaryHomomorphism op₁ op₃ (G ∘ F) := fun a b ↦ by
  simp only [Function.comp_apply]
  rw [hF a b, hG (F a) (F b)]

/-- Canonical upstream cryptographic homomorphic encryption scheme interface from `CslibFrontier`
(`Cslib.Crypto.Homomorphic.Scheme`), modeling probabilistic `Keygen`, `Encrypt`, `Decrypt`, and
boolean-circuit `Eval` (`main.tex:94–107`). -/
public abbrev CslibHomomorphicScheme := Cslib.Crypto.Homomorphic.Scheme

/-- An algebraic homomorphic encryption scheme over a message space `M`, ciphertext space `C`,
key space `SK × PK`, and encryption randomness space `R` (`main.tex:94–107`). -/
@[ext]
structure AlgebraicHomomorphicScheme (SK PK M R C : Type*) where
  /-- Encryption algorithm taking public/key material, message, and randomness. -/
  encrypt : PK → M → R → C
  /-- Decryption algorithm taking secret key and ciphertext. -/
  decrypt : SK → C → M
  /-- Valid ciphertext predicate (e.g. noise budget / multiplicative depth constraint). -/
  validCiphertext : SK → C → Prop

/-- Correctness of fresh decryption for a key pair `(sk, pk)` (`main.tex:96–98`). -/
def AlgebraicHomomorphicScheme.IsCorrect {SK PK M R C : Type*}
    (E : AlgebraicHomomorphicScheme SK PK M R C) (sk : SK) (pk : PK) : Prop :=
  ∀ (m : M) (r : R), E.validCiphertext sk (E.encrypt pk m r) ∧
    E.decrypt sk (E.encrypt pk m r) = m

/-- Homomorphic evaluation correctness for a binary message operation `f : M → M → M` realized by
a ciphertext evaluator `eval : C → C → C` (`main.tex:100–101`). -/
def AlgebraicHomomorphicScheme.IsHomomorphicOp {SK PK M R C : Type*}
    (E : AlgebraicHomomorphicScheme SK PK M R C) (sk : SK)
    (f : M → M → M) (eval : C → C → C) (admissible : C → C → Prop) : Prop :=
  ∀ c₁ c₂ : C, E.validCiphertext sk c₁ → E.validCiphertext sk c₂ → admissible c₁ c₂ →
    E.decrypt sk (eval c₁ c₂) = f (E.decrypt sk c₁) (E.decrypt sk c₂)

/-- A scheme is partially homomorphic for a binary operation `f` if `eval` preserves validity and
homomorphically evaluates `f` an unlimited number of times (`main.tex:104`). -/
def AlgebraicHomomorphicScheme.IsPartiallyHomomorphic {SK PK M R C : Type*}
    (E : AlgebraicHomomorphicScheme SK PK M R C) (sk : SK)
    (f : M → M → M) (eval : C → C → C) : Prop :=
  ∀ c₁ c₂ : C, E.validCiphertext sk c₁ → E.validCiphertext sk c₂ →
    E.validCiphertext sk (eval c₁ c₂) ∧
    E.decrypt sk (eval c₁ c₂) = f (E.decrypt sk c₁) (E.decrypt sk c₂)

/-- A ring-level scheme is fully homomorphic if both addition and multiplication preserve validity
and decrypt homomorphically for arbitrary compositions (`main.tex:106`). -/
def AlgebraicHomomorphicScheme.IsFullyHomomorphicRing {SK PK M R C : Type*} [Ring M]
    (E : AlgebraicHomomorphicScheme SK PK M R C) (sk : SK)
    (evalAdd evalMult : C → C → C) : Prop :=
  E.IsPartiallyHomomorphic sk (· + ·) evalAdd ∧ E.IsPartiallyHomomorphic sk (· * ·) evalMult

end HomomorphicSchemes

/-! ### Section 2.1: Linear Codes, Hamming Distance, Support, and Hadamard Product
(`main.tex:113–138`) -/

section LinearCodePrelims

/-- The support `supp(v) = {i | v i ≠ 0}` of a vector `v : ι → R` (`main.tex:131`). -/
def vectorSupport {ι R : Type*} [Fintype ι] [Zero R] [DecidableEq R] (v : ι → R) : Finset ι :=
  Finset.univ.filter fun i ↦ v i ≠ 0

/-- Membership in `vectorSupport v`. -/
@[simp]
theorem mem_vectorSupport_iff {ι R : Type*} [Fintype ι] [Zero R] [DecidableEq R]
    {v : ι → R} {i : ι} :
    i ∈ vectorSupport v ↔ v i ≠ 0 := by
  simp [vectorSupport]

/-- The cardinality of the support `supp(v)` equals the Hamming weight `hammingNorm v`
(`main.tex:114, 131`). -/
theorem card_vectorSupport_eq_hammingNorm {ι R : Type*} [Fintype ι] [Zero R] [DecidableEq R]
    (v : ι → R) :
    (vectorSupport v).card = hammingNorm v := by
  rfl

/-- Support of a sum is contained in the union of the supports. -/
theorem vectorSupport_add_subset {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddMonoid R] [DecidableEq R] (u v : ι → R) :
    vectorSupport (u + v) ⊆ vectorSupport u ∪ vectorSupport v := by
  intro i hi
  simp only [mem_vectorSupport_iff, Pi.add_apply, Finset.mem_union] at hi ⊢
  by_contra h
  push Not at h
  exact hi (by rw [h.1, h.2, add_zero])

/-- Support of a finite sum is contained in the union of the supports of its summands. -/
theorem vectorSupport_sum_subset {ι κ R : Type*} [Fintype ι] [AddCommMonoid R] [DecidableEq R]
    (s : Finset κ) (f : κ → ι → R) (S : Finset ι) (hf : ∀ j ∈ s, vectorSupport (f j) ⊆ S) :
    vectorSupport (∑ j ∈ s, f j) ⊆ S := by
  intro i hi
  simp only [mem_vectorSupport_iff, Finset.sum_apply] at hi
  by_contra hiS
  apply hi
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  by_contra hne
  exact hiS (hf j hj (mem_vectorSupport_iff.mpr hne))

/-- Component-wise (Hadamard) product `u ⊙ v` of two vectors (`main.tex:138`). -/
@[expose]
def hadamardProd {ι R : Type*} [Mul R] (u v : ι → R) : ι → R :=
  fun i ↦ u i * v i

/-- Pointwise evaluation of `hadamardProd`. -/
@[simp]
theorem hadamardProd_apply {ι R : Type*} [Mul R] (u v : ι → R) (i : ι) :
    hadamardProd u v i = u i * v i :=
  rfl

/-- `hadamardProd` agrees with `Pi.mul`. -/
theorem hadamardProd_eq_mul {ι R : Type*} [Mul R] (u v : ι → R) :
    hadamardProd u v = u * v :=
  rfl

/-- Commutativity of the Hadamard product over a commutative magma. -/
theorem hadamardProd_comm {ι R : Type*} [CommMagma R] (u v : ι → R) :
    hadamardProd u v = hadamardProd v u := by
  ext i
  exact mul_comm (u i) (v i)

/-- Associativity of the Hadamard product over a semigroup. -/
theorem hadamardProd_assoc {ι R : Type*} [Semigroup R] (u v w : ι → R) :
    hadamardProd (hadamardProd u v) w = hadamardProd u (hadamardProd v w) := by
  ext i
  exact mul_assoc (u i) (v i) (w i)

/-- A vector `w ∈ F^n \ C` is an erroneous codeword of a linear code `C` (`main.tex:132–136`). -/
def IsErroneousCodeword {F ι : Type*} [Field F] (C : LinearCode F ι) (w : ι → F) : Prop :=
  w ∉ C

/-- Every erroneous codeword `w ∉ C` decomposes as `w = v + e` with `v ∈ C` and nonzero error
vector `e ≠ 0` (`main.tex:133–136`). -/
theorem exists_codeword_add_error_of_erroneous {F ι : Type*} [Field F]
    {C : LinearCode F ι} {w : ι → F} (hw : IsErroneousCodeword C w) :
    ∃ v ∈ C, ∃ e : ι → F, e ≠ 0 ∧ w = v + e := by
  refine ⟨0, C.zero_mem, w, ?_, (zero_add w).symm⟩
  intro h0
  exact hw (h0 ▸ C.zero_mem)

/-- The minimum Hamming distance of a linear code `C` equals the infimum of the Hamming weights of
its nonzero codewords (`main.tex:116`). -/
theorem linearCode_minDist_eq_sInf_hammingNorm {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (C : LinearCode F ι) :
    (C : Set (ι → F)).hammingMinDist =
      sInf {d | ∃ v ∈ C, v ≠ 0 ∧ hammingNorm v = d} :=
  Set.hammingMinDist_eq_sInf_hammingNorm (E := C.toAddSubgroup)

/-- Every linear code `C ≤ F^n` of dimension `k` admits both a `k × n` generator matrix `G` with
linearly independent rows and an `(n - k) × n` parity-check matrix `H` with linearly independent
rows (`main.tex:118–128`). -/
theorem linearCode_exists_generator_and_parityCheck {F ι : Type*} [Field F] [Fintype ι]
    (C : LinearCode F ι) :
    (∃ G : Matrix (Fin (Module.finrank F C)) ι F,
      C.IsGeneratorMatrix G ∧ LinearIndependent F G.row) ∧
    (∃ H : Matrix (Fin (Fintype.card ι - Module.finrank F C)) ι F,
      C.IsParityCheckMatrix H ∧ LinearIndependent F H.row) := by
  refine ⟨?_, C.exists_isParityCheckMatrix⟩
  let b := Module.finBasis F C
  refine ⟨Matrix.of fun r i ↦ (b r : ι → F) i, ?_, ?_⟩
  · rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows]
    have hrange : Set.range (Matrix.of fun r i ↦ (b r : ι → F) i).row =
        C.subtype '' Set.range b := by
      ext v
      simp only [Set.mem_range, Set.mem_image, Matrix.row, Submodule.coe_subtype,
        exists_exists_eq_and]
      rfl
    rw [hrange, ← Submodule.map_span, b.span_eq]
    simp
  · have hrow : (Matrix.of fun r i ↦ (b r : ι → F) i).row =
        fun r ↦ C.subtype (b r) := by
      ext r i
      rfl
    rw [hrow]
    exact b.linearIndependent.map' C.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)

/-- Unique bounded-distance decoding for any linear code `C`: if two codewords `c₁, c₂ ∈ C` both
lie within Hamming distance strictly less than `d / 2` of `w`, then `c₁ = c₂` (used in Section 3.2,
`main.tex:415`). -/
theorem eq_of_two_mul_hammingDist_lt_minDist {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {c₁ c₂ w : ι → F}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (h₁ : 2 * hammingDist w c₁ < (C : Set (ι → F)).hammingMinDist)
    (h₂ : 2 * hammingDist w c₂ < (C : Set (ι → F)).hammingMinDist) :
    c₁ = c₂ := by
  by_contra hne
  have hd : (C : Set (ι → F)).hammingMinDist ≤ hammingDist c₁ c₂ :=
    Set.hammingMinDist_le hc₁ hc₂ hne
  have htri : hammingDist c₁ c₂ ≤ hammingDist c₁ w + hammingDist w c₂ :=
    hammingDist_triangle c₁ w c₂
  rw [hammingDist_comm c₁ w] at htri
  omega

end LinearCodePrelims

/-! ### Section 2.2: Rank Weight and Coordinate Matrices (`main.tex:140–155`) -/

section RankWeightPrelims

/-- Coordinate matrix `MAT(v) ∈ F^{m × n}` of `v : ν → E` with respect to an `F`-basis `γ` of
the extension field `E`, whose `j`-th column is the coordinate vector of `v j` (`main.tex:144`). -/
def coordMatrix {F E μ ν : Type*} [Field F] [AddCommGroup E] [Module F E]
    (γ : Module.Basis μ F E) (v : ν → E) : Matrix μ ν F :=
  Matrix.of fun r j ↦ γ.repr (v j) r

/-- Entrywise evaluation of `coordMatrix`. -/
@[simp]
theorem coordMatrix_apply {F E μ ν : Type*} [Field F] [AddCommGroup E] [Module F E]
    (γ : Module.Basis μ F E) (v : ν → E) (r : μ) (j : ν) :
    coordMatrix γ v r j = γ.repr (v j) r := by
  rfl

/-- Column `j` of `coordMatrix γ v` is the coordinate vector `γ.repr (v j)`. -/
@[simp]
theorem col_coordMatrix {F E μ ν : Type*} [Field F] [AddCommGroup E] [Module F E]
    (γ : Module.Basis μ F E) (v : ν → E) (j : ν) :
    (coordMatrix γ v).col j = γ.repr (v j) := by
  rfl

/-- `coordMatrix γ` is additive in the vector `v`. -/
theorem coordMatrix_add {F E μ ν : Type*} [Field F] [AddCommGroup E] [Module F E]
    (γ : Module.Basis μ F E) (u v : ν → E) :
    coordMatrix γ (u + v) = coordMatrix γ u + coordMatrix γ v := by
  ext r j
  simp [coordMatrix]

/-- `coordMatrix γ` is `F`-linear in scalar multiples. -/
theorem coordMatrix_smul {F E μ ν : Type*} [Field F] [AddCommGroup E] [Module F E]
    (γ : Module.Basis μ F E) (a : F) (v : ν → E) :
    coordMatrix γ (a • v) = a • coordMatrix γ v := by
  ext r j
  simp [coordMatrix]

/-- The `F`-subspace `S(v) = ⟨v₁, …, vₙ⟩_F` spanned by the coordinates of `v` (`main.tex:150`). -/
def coordSpan (F : Type*) {E ν : Type*} [Field F] [AddCommGroup E] [Module F E]
    (v : ν → E) : Submodule F E :=
  Submodule.span F (Set.range v)

/-- Spanning characterization of `coordSpan`. -/
theorem coordSpan_eq_span (F : Type*) {E ν : Type*} [Field F] [AddCommGroup E] [Module F E]
    (v : ν → E) :
    coordSpan F v = Submodule.span F (Set.range v) := by
  rfl

/-- The rank weight `rw(v) = dim_F S(v)` of `v : ν → E` (`main.tex:146, 152`). -/
def rankWeight (F : Type*) {E ν : Type*} [Field F] [AddCommGroup E] [Module F E]
    (v : ν → E) : ℕ :=
  Module.finrank F (coordSpan F v)

/-- The rank weight `rw(v) = rank(MAT(v))` equals the dimension `dim_F S(v)` of the coordinate
span (`main.tex:146, 152`). -/
theorem rank_coordMatrix_eq_rankWeight {F E μ ν : Type*} [Field F] [AddCommGroup E] [Module F E]
    [Finite μ] [Fintype ν] (γ : Module.Basis μ F E) (v : ν → E) :
    (coordMatrix γ v).rank = rankWeight F v := by
  rw [Matrix.rank_eq_finrank_span_cols, rankWeight, coordSpan]
  have hrange : Set.range (coordMatrix γ v).col =
      γ.equivFun.toLinearMap '' Set.range v := by
    ext w
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    rfl
  rw [hrange, ← Submodule.map_span]
  exact LinearEquiv.finrank_map_eq γ.equivFun (Submodule.span F (Set.range v))

/-- The rank of `MAT(v)` is independent of the choice of `F`-basis `γ` (and hence independent of
the choice of irreducible polynomial of degree `m` over `F`, `main.tex:147`). -/
theorem rank_coordMatrix_indep_of_basis {F E μ₁ μ₂ ν : Type*} [Field F] [AddCommGroup E]
    [Module F E] [Finite μ₁] [Finite μ₂] [Fintype ν]
    (γ₁ : Module.Basis μ₁ F E) (γ₂ : Module.Basis μ₂ F E) (v : ν → E) :
    (coordMatrix γ₁ v).rank = (coordMatrix γ₂ v).rank := by
  rw [rank_coordMatrix_eq_rankWeight, rank_coordMatrix_eq_rankWeight]

/-- The set `S_w^n(E) = {e ∈ E^n | rw(e) = w}` of vectors of rank weight `w` (`main.tex:154`,
using the intended subscript `w` matching `main.tex:486`). -/
def rankWeightSphere (F : Type*) {E ν : Type*} [Field F] [AddCommGroup E] [Module F E]
    (w : ℕ) : Set (ν → E) :=
  {e : ν → E | rankWeight F e = w}

/-- Membership in `rankWeightSphere`. -/
@[simp]
theorem mem_rankWeightSphere_iff {F E ν : Type*} [Field F] [AddCommGroup E] [Module F E]
    {w : ℕ} {e : ν → E} :
    e ∈ rankWeightSphere F w ↔ rankWeight F e = w :=
  Iff.rfl

end RankWeightPrelims

/-! ### Section 2.3: Polynomial-Quotient Product, Ideal Matrices, and `s`-Ideal Codes
(`main.tex:157–188`) -/

section IdealCodes

variable {R : Type*} [CommRing R]

/-- The `R`-linear isomorphism `poly : R^n ≃ₗ[R] R[X] / ⟨f⟩` mapping
`(v₀, …, v_{n-1}) ↦ ∑_{i=0}^{n-1} v_i X^i mod f` for a monic polynomial `f` of degree `n`
(0-indexed canonical version of `main.tex:159`). -/
def polyMap {f : R[X]} (hf : f.Monic) : (Fin f.natDegree → R) ≃ₗ[R] AdjoinRoot f :=
  (AdjoinRoot.powerBasisAux' hf).equivFun.symm

/-- Explicit polynomial-class formula for `polyMap`. -/
theorem polyMap_eq_mk {f : R[X]} (hf : f.Monic) (v : Fin f.natDegree → R) :
    polyMap hf v = AdjoinRoot.mk f (∑ i : Fin f.natDegree, Polynomial.monomial (i : ℕ) (v i)) := by
  change (AdjoinRoot.powerBasisAux' hf).repr.symm (Finsupp.equivFunOnFinite.symm v) = _
  rw [AdjoinRoot.powerBasisAux'_repr_symm_apply]
  rfl

/-- Explicit formula for `polyMap`: it maps `v` to `∑ i, v i • root^i` in `AdjoinRoot f`. -/
theorem polyMap_apply {f : R[X]} (hf : f.Monic) (v : Fin f.natDegree → R) :
    polyMap hf v = ∑ i : Fin f.natDegree, v i • AdjoinRoot.root f ^ (i : ℕ) := by
  rw [polyMap_eq_mk, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
    Algebra.smul_def, AdjoinRoot.algebraMap_eq]

/-- `polyMap` maps the `i`-th standard basis vector `Pi.single i 1` to `root^i`. -/
theorem polyMap_single_one {f : R[X]} (hf : f.Monic) (i : Fin f.natDegree) :
    polyMap hf (Pi.single i (1 : R)) = AdjoinRoot.root f ^ (i : ℕ) := by
  rw [polyMap_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Counterexample for the literal 1-indexed formula `∑_{i=1}^m v_i X^i` in `main.tex:159`:
over `ZMod 2` with `f = X^2`, every image element is divisible by `root`, so `1` is not in the
range and the map is not surjective (hence not invertible as assumed in `main.tex:163`). -/
theorem oneIndexedPolyMap_not_surjective_counterexample :
    let f : (ZMod 2)[X] := X ^ 2
    ¬ Function.Surjective (fun v : Fin 2 → ZMod 2 ↦
      AdjoinRoot.mk f (∑ i : Fin 2, Polynomial.monomial (i.1 + 1) (v i))) := by
  intro f hsurj
  obtain ⟨v, hv⟩ := hsurj (1 : AdjoinRoot f)
  dsimp only at hv
  have hzero : AdjoinRoot.mk f (1 - ∑ i : Fin 2, Polynomial.monomial (i.1 + 1) (v i)) = 0 := by
    rw [map_sub, map_one, hv, sub_self]
  rw [AdjoinRoot.mk_eq_zero] at hzero
  obtain ⟨q, hq⟩ := hzero
  have h0 := congrArg (fun p : (ZMod 2)[X] ↦ p.eval 0) hq
  simp [f, Fin.sum_univ_two] at h0

/-- Polynomial-quotient product `u · v = poly⁻¹ (poly u * poly v)` on `R^n` (`main.tex:163`). -/
def polyProd {f : R[X]} (hf : f.Monic) (u v : Fin f.natDegree → R) : Fin f.natDegree → R :=
  (polyMap hf).symm (polyMap hf u * polyMap hf v)

/-- `polyMap` transports `polyProd` to multiplication in `AdjoinRoot f`. -/
@[simp]
theorem polyMap_polyProd {f : R[X]} (hf : f.Monic) (u v : Fin f.natDegree → R) :
    polyMap hf (polyProd hf u v) = polyMap hf u * polyMap hf v :=
  (polyMap hf).apply_symm_apply _

/-- Commutativity of `polyProd`. -/
theorem polyProd_comm {f : R[X]} (hf : f.Monic) (u v : Fin f.natDegree → R) :
    polyProd hf u v = polyProd hf v u := by
  apply (polyMap hf).injective
  simp [mul_comm]

/-- Associativity of `polyProd`. -/
theorem polyProd_assoc {f : R[X]} (hf : f.Monic) (u v w : Fin f.natDegree → R) :
    polyProd hf (polyProd hf u v) w = polyProd hf u (polyProd hf v w) := by
  apply (polyMap hf).injective
  simp [mul_assoc]

/-- Left distributivity of `polyProd` over vector addition. -/
theorem polyProd_add_left {f : R[X]} (hf : f.Monic) (u₁ u₂ v : Fin f.natDegree → R) :
    polyProd hf (u₁ + u₂) v = polyProd hf u₁ v + polyProd hf u₂ v := by
  apply (polyMap hf).injective
  simp [add_mul]

/-- Right distributivity of `polyProd` over vector addition. -/
theorem polyProd_add_right {f : R[X]} (hf : f.Monic) (u v₁ v₂ : Fin f.natDegree → R) :
    polyProd hf u (v₁ + v₂) = polyProd hf u v₁ + polyProd hf u v₂ := by
  apply (polyMap hf).injective
  simp [mul_add]

/-- Scalar compatibility of `polyProd` in the left argument. -/
theorem polyProd_smul_left {f : R[X]} (hf : f.Monic) (a : R) (u v : Fin f.natDegree → R) :
    polyProd hf (a • u) v = a • polyProd hf u v := by
  apply (polyMap hf).injective
  simp

/-- Scalar compatibility of `polyProd` in the right argument. -/
theorem polyProd_smul_right {f : R[X]} (hf : f.Monic) (a : R) (u v : Fin f.natDegree → R) :
    polyProd hf u (a • v) = a • polyProd hf u v := by
  apply (polyMap hf).injective
  simp

/-- Negation compatibility of `polyProd` in the left argument. -/
theorem polyProd_neg_left {f : R[X]} (hf : f.Monic) (u v : Fin f.natDegree → R) :
    polyProd hf (-u) v = -polyProd hf u v := by
  apply (polyMap hf).injective
  simp

/-- Negation compatibility of `polyProd` in the right argument. -/
theorem polyProd_neg_right {f : R[X]} (hf : f.Monic) (u v : Fin f.natDegree → R) :
    polyProd hf u (-v) = -polyProd hf u v := by
  apply (polyMap hf).injective
  simp

/-- Zero absorbs on the left of `polyProd`. -/
@[simp]
theorem polyProd_zero_left {f : R[X]} (hf : f.Monic) (v : Fin f.natDegree → R) :
    polyProd hf 0 v = 0 := by
  apply (polyMap hf).injective
  simp

/-- Zero absorbs on the right of `polyProd`. -/
@[simp]
theorem polyProd_zero_right {f : R[X]} (hf : f.Monic) (u : Fin f.natDegree → R) :
    polyProd hf u 0 = 0 := by
  apply (polyMap hf).injective
  simp

/-- The ideal matrix `IM_f(v) ∈ R^{n × n}` generated by `v` modulo a monic polynomial `f` of
degree `n`: its `i`-th row is `poly⁻¹(X^i · poly(v))` (`main.tex:167–175`). -/
def idealMatrix {f : R[X]} (hf : f.Monic) (v : Fin f.natDegree → R) :
    Matrix (Fin f.natDegree) (Fin f.natDegree) R :=
  Matrix.of fun i j ↦ (polyMap hf).symm (AdjoinRoot.root f ^ (i : ℕ) * polyMap hf v) j

/-- Row `i` of `idealMatrix hf v` equals `poly⁻¹(root^i · poly(v))`. -/
theorem idealMatrix_row {f : R[X]} (hf : f.Monic) (v : Fin f.natDegree → R)
    (i : Fin f.natDegree) :
    (idealMatrix hf v).row i =
      (polyMap hf).symm (AdjoinRoot.root f ^ (i : ℕ) * polyMap hf v) := by
  rfl

/-- Row-vector multiplication by `idealMatrix hf v` computes the polynomial-quotient product
`u · v = u * IM_f(v)` (`main.tex:163–175`). -/
theorem vecMul_idealMatrix_eq_polyProd {f : R[X]} (hf : f.Monic)
    (u v : Fin f.natDegree → R) :
    u ᵥ* idealMatrix hf v = polyProd hf u v := by
  apply (polyMap hf).injective
  have hsum : u ᵥ* idealMatrix hf v =
      ∑ i : Fin f.natDegree, u i • (idealMatrix hf v).row i := by
    ext j
    simp [vecMul, dotProduct, Matrix.row, Finset.sum_apply, smul_eq_mul]
  rw [hsum, map_sum, polyMap_polyProd, polyMap_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, idealMatrix_row, (polyMap hf).apply_symm_apply, smul_mul_assoc]

/-- The map `v ↦ IM_f(v)` is multiplicative: `IM_f(u) * IM_f(v) = IM_f(u · v)`. -/
theorem idealMatrix_mul {f : R[X]} (hf : f.Monic) (u v : Fin f.natDegree → R) :
    idealMatrix hf u * idealMatrix hf v = idealMatrix hf (polyProd hf u v) := by
  ext i j
  have hrow : (idealMatrix hf u * idealMatrix hf v).row i =
      (idealMatrix hf u).row i ᵥ* idealMatrix hf v := by
    ext k
    simp [Matrix.mul_apply, Matrix.row, vecMul, dotProduct]
  have hrow_eq : (idealMatrix hf u * idealMatrix hf v).row i =
      (idealMatrix hf (polyProd hf u v)).row i := by
    rw [hrow, vecMul_idealMatrix_eq_polyProd]
    apply (polyMap hf).injective
    rw [polyMap_polyProd, idealMatrix_row, idealMatrix_row,
      (polyMap hf).apply_symm_apply, (polyMap hf).apply_symm_apply, polyMap_polyProd, mul_assoc]
  exact congr_fun hrow_eq j

/-- Ideal matrices commute: `IM_f(u) * IM_f(v) = IM_f(v) * IM_f(u)`. -/
theorem idealMatrix_mul_comm {f : R[X]} (hf : f.Monic) (u v : Fin f.natDegree → R) :
    idealMatrix hf u * idealMatrix hf v = idealMatrix hf v * idealMatrix hf u := by
  rw [idealMatrix_mul, idealMatrix_mul, polyProd_comm]

/-- `idealMatrix` is additive in `v`. -/
theorem idealMatrix_add {f : R[X]} (hf : f.Monic) (u v : Fin f.natDegree → R) :
    idealMatrix hf (u + v) = idealMatrix hf u + idealMatrix hf v := by
  ext i j
  simp [idealMatrix, mul_add]

/-- The systematic generator matrix `G = (I_n | IM_f(g₁) | … | IM_f(g_{s-1}))` of an `s`-ideal
code (`main.tex:176–179`), indexed by `Fin n ⊕ (Fin k × Fin n)` where `k = s - 1`. -/
def sIdealGenMatrix {f : R[X]} (hf : f.Monic) {k : ℕ}
    (g : Fin k → Fin f.natDegree → R) :
    Matrix (Fin f.natDegree) (Fin f.natDegree ⊕ (Fin k × Fin f.natDegree)) R :=
  Matrix.fromCols (1 : Matrix (Fin f.natDegree) (Fin f.natDegree) R)
    (Matrix.of fun i p ↦ idealMatrix hf (g p.1) i p.2)

/-- The canonical systematic parity-check matrix matching `sIdealGenMatrix hf g`, with
`-IM_f(g_i)^T` stacked in the first `n` columns and `I_{kn}` in the remaining `kn` columns
(corrected block order relative to `main.tex:182–186`). -/
def sIdealParityCheckMatrix {f : R[X]} (hf : f.Monic) {k : ℕ}
    (g : Fin k → Fin f.natDegree → R) :
    Matrix (Fin k × Fin f.natDegree) (Fin f.natDegree ⊕ (Fin k × Fin f.natDegree)) R :=
  Matrix.fromCols (-(Matrix.of fun i p ↦ idealMatrix hf (g p.1) i p.2)ᵀ)
    (1 : Matrix (Fin k × Fin f.natDegree) (Fin k × Fin f.natDegree) R)

/-- Left-block entry of `sIdealParityCheckMatrix`. -/
@[simp]
theorem sIdealParityCheckMatrix_apply_inl {f : R[X]} (hf : f.Monic) {k : ℕ}
    (g : Fin k → Fin f.natDegree → R) (p : Fin k × Fin f.natDegree) (i : Fin f.natDegree) :
    sIdealParityCheckMatrix hf g p (Sum.inl i) = -idealMatrix hf (g p.1) i p.2 := by
  simp [sIdealParityCheckMatrix]

/-- Right-block entry of `sIdealParityCheckMatrix`. -/
@[simp]
theorem sIdealParityCheckMatrix_apply_inr {f : R[X]} (hf : f.Monic) {k : ℕ}
    (g : Fin k → Fin f.natDegree → R) (p q : Fin k × Fin f.natDegree) :
    sIdealParityCheckMatrix hf g p (Sum.inr q) = if p = q then 1 else 0 := by
  simp [sIdealParityCheckMatrix, Matrix.one_apply]

/-- Encoding a message `x ∈ R^n` with `sIdealGenMatrix hf g` produces `(x, x · g₁, …, x · g_k)`. -/
theorem vecMul_sIdealGenMatrix_left {f : R[X]} (hf : f.Monic) {k : ℕ}
    (g : Fin k → Fin f.natDegree → R) (x : Fin f.natDegree → R) (j : Fin f.natDegree) :
    (x ᵥ* sIdealGenMatrix hf g) (Sum.inl j) = x j := by
  simp [sIdealGenMatrix, vecMul, dotProduct, Matrix.one_apply]

/-- On block `b`, encoding `x` with `sIdealGenMatrix hf g` yields the polynomial-quotient product
`x · g_b`. -/
theorem vecMul_sIdealGenMatrix_right {f : R[X]} (hf : f.Monic) {k : ℕ}
    (g : Fin k → Fin f.natDegree → R) (x : Fin f.natDegree → R)
    (b : Fin k) (j : Fin f.natDegree) :
    (x ᵥ* sIdealGenMatrix hf g) (Sum.inr (b, j)) = polyProd hf x (g b) j := by
  rw [← vecMul_idealMatrix_eq_polyProd hf x (g b)]
  simp [sIdealGenMatrix, vecMul, dotProduct]

/-- Over a field `F`, the `s`-ideal code generated by `sIdealGenMatrix hf g` coincides with the
code checked by `sIdealParityCheckMatrix hf g` (`main.tex:176–188`). -/
theorem generatedBy_sIdealGenMatrix_eq_checkedBy {F : Type*} [Field F] {f : F[X]} (hf : f.Monic)
    {k : ℕ} (g : Fin k → Fin f.natDegree → F) :
    (sIdealGenMatrix hf g).generatedBy = (sIdealParityCheckMatrix hf g).checkedBy := by
  let A : Matrix (Fin f.natDegree) (Fin k × Fin f.natDegree) F :=
    Matrix.of fun i p ↦ idealMatrix hf (g p.1) i p.2
  change (Matrix.fromCols (1 : Matrix (Fin f.natDegree) (Fin f.natDegree) F) A).generatedBy =
    (Matrix.fromCols (-Aᵀ)
      (1 : Matrix (Fin k × Fin f.natDegree) (Fin k × Fin f.natDegree) F)).checkedBy
  exact Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one A

/-- Counterexample for the literal column-block order in `main.tex:182–186`: on `Fin 3` (`s = 3`,
`n = 1`, `f = X` over `ZMod 2`), the `3`-ideal generator matrix `G = (1 | 1 | 0)` has codeword
`(1, 1, 0)`, whereas any matrix `H = (I_2 | [h₁; h₂])` placing `I_{n(s-1)}` in the first `n(s-1)`
columns evaluates `(H *ᵥ (1, 1, 0)) 0 = 1 ≠ 0`. Thus `H` cannot be a parity-check matrix of the same
code for any choice of `h₁, h₂` without permuting blocks (and negating in odd characteristic). -/
theorem sIdeal_swapped_parityCheck_counterexample :
    let G : Matrix (Fin 1) (Fin 3) (ZMod 2) := Matrix.of fun _ j ↦
      if j.1 = 0 ∨ j.1 = 1 then 1 else 0
    ∀ h : Fin 2 → ZMod 2,
      let H : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦
        if j.1 < 2 then (if i.1 = j.1 then 1 else 0) else h i
      G.generatedBy ≠ H.checkedBy := by
  intro G h H hEq
  have hmem : G.row 0 ∈ H.checkedBy := by
    rw [← hEq]
    exact Matrix.row_mem_generatedBy G 0
  rw [Matrix.mem_checkedBy_iff] at hmem
  have h0 := congr_fun hmem 0
  simp [H, G, mulVec, dotProduct, Fin.sum_univ_three] at h0

/-! ### Non-Vacuity Witnesses -/

/-- Non-degenerate witness: the 2-ideal code over `ZMod 2` modulo `X^2 + X + 1` with generator
`g = (0, 1)` is a nontrivial `[4, 2]`-linear code whose generator and parity-check matrices define
the exact same code. -/
theorem preliminaries_sIdeal_nonvacuity_witness :
    ∃ (f : (ZMod 2)[X]) (hf : f.Monic) (g : Fin 1 → Fin f.natDegree → ZMod 2),
      f.natDegree = 2 ∧
      (sIdealGenMatrix hf g).generatedBy = (sIdealParityCheckMatrix hf g).checkedBy ∧
      Nontrivial (sIdealGenMatrix hf g).generatedBy := by
  let f : (ZMod 2)[X] := X ^ 2 + X + 1
  have hf : f.Monic := by
    have hdeg : (X + 1 : (ZMod 2)[X]).degree < (X ^ 2 : (ZMod 2)[X]).degree := by
      compute_degree!
    simpa [f, add_assoc] using (Polynomial.monic_X_pow 2).add_of_left hdeg
  have hdeg2 : f.natDegree = 2 := by
    change (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2
    compute_degree!
  let g : Fin 1 → Fin f.natDegree → ZMod 2 := fun _ i ↦ if i.1 = 1 then 1 else 0
  refine ⟨f, hf, g, hdeg2, generatedBy_sIdealGenMatrix_eq_checkedBy hf g, ?_⟩
  refine ⟨⟨(sIdealGenMatrix hf g).row ⟨0, by omega⟩,
      Matrix.row_mem_generatedBy _ _⟩, 0, ?_⟩
  intro h0
  have hval := congr_fun (congrArg Subtype.val h0) (Sum.inl ⟨0, by omega⟩)
  simp [sIdealGenMatrix, Matrix.row] at hval

end IdealCodes

end Papers.arxiv_2509_13788
