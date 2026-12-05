/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Gao, "Some results related to
   Macaulay's Theorem about Hilbert functions and applications", arXiv:2512.21590,
   https://arxiv.org/abs/2512.21590. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_21590/README.md.
-/

public import PaperLib.Analysis.MvPolynomial.HermitianPolynomial.SOSConjecture
public import Papers.arxiv_2512_21590.IdealHilbertFunction

import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Bihomogeneous Hermitian Signature, Coefficient Matrices, and Gram Bridges

This module bridges the canonical bihomogeneous Hermitian polynomial carriers from
`PaperLib.Analysis.MvPolynomial` (`MvPolynomial.IsBihomogeneous`,
`MvPolynomial.IsHermitianPoly`, `MvPolynomial.hermitianSq`, `MvPolynomial.hermitianRank`,
`MvPolynomial.IsHermitianSOS`) to the degree-$d$ monomial coefficient matrix $\mathcal{M}$ and
rank-1 Gram machinery required in Sections 3 and 4 of Yun Gao, *Some results related to Macaulay's
Theorem about Hilbert functions and applications* (`arXiv:2512.21590v1`, CC0 1.0):

1. **Canonical Hermitian signature (`hermitianSigPos`, `hermitianSigNeg`)**:
   extractions of the unique positive and negative inertia indices $(p, q)$ of
   `MvPolynomial.IsHermitianPoly P`, satisfying `hermitianSigPos hP + hermitianSigNeg hP =
   MvPolynomial.hermitianRank P`, uniqueness against any minimal signed-SOS decomposition, vanishing
   of `hermitianSigNeg` on `MvPolynomial.IsHermitianSOS`, and homogeneous degree-$d$ minimal
   decompositions of signature `(p, q)`.
2. **Coefficient matrices, rank-1 Gram matrices, and sesquilinear evaluation**:
   `coeffVec`, `coeffMatrix`, `rankOneGram`, `monomVec`, `bihomEval`, and `bihomCoeffMatrix`,
   establishing $M(z, \bar{z}) = Z_d^H \mathcal{M} Z_d$, Hermitian symmetry
   `IsHermitianPoly M ↔ (bihomCoeffMatrix n d M).IsHermitian`, the congruence
   `bihomCoeffMatrix n d M = Cᴴ * D * C`, and the rank identity
   `(bihomCoeffMatrix n d M).rank = MvPolynomial.hermitianRank M`.
3. **Full-row-rank congruence and positive-weight Gram span lemma**:
   `rank_conjTranspose_mul_mul_of_full_row_rank` (used in Section 3) and
   `mem_span_of_sum_smul_rankOneGram_eq` (used for D'Angelo's ideal-piece containment in Section 4).

## Main declarations

* `Papers.arxiv_2512_21590.hermitianSigPos`, `hermitianSigNeg`,
  `hermitianSig_eq_of_signedSOS`, `hermitianSigPos_add_hermitianSigNeg`,
  `hermitianSigNeg_eq_zero_of_sos`, `hermitianSigPos_eq_hermitianRank_of_sos`,
  `exists_homogeneous_signedSOS_of_signature`
* `Papers.arxiv_2512_21590.coeffVec`, `coeffMatrix`, `rankOneGram`, `monomVec`,
  `bihomEval`, `bihomCoeffMatrix`, `coeff_sumElim_hermitianSq`, `bihomCoeffMatrix_hermitianSq`,
  `bihomCoeffMatrix_sum_smul_hermitianSq`, `bihomCoeffMatrix_signedSOS`,
  `rank_coeffMatrix_eq_card`, `rank_conjTranspose_mul_mul_of_full_row_rank`,
  `rank_bihomCoeffMatrix_eq_hermitianRank`, `evalConj_eq_bihomEval`,
  `isHermitian_bihomCoeffMatrix_iff`, `mem_span_of_sum_smul_rankOneGram_eq`

## Source correspondence

* Yun Gao, *Some results related to Macaulay's Theorem about Hilbert functions and applications*,
  `arXiv:2512.21590v1` (`https://arxiv.org/abs/2512.21590`, CC0 1.0): Section 3 (monomial matrix
  $\mathcal{M}$ and signature $(p, q)$) and Section 4 (Gram-matrix span bridge).
-/

public section

namespace Papers.arxiv_2512_21590

open MvPolynomial Finset Matrix

/-! ### 1. Canonical Hermitian signature `(p, q)` on `MvPolynomial.IsHermitianPoly` -/

/-- Positive inertia index $p$ of a Hermitian polynomial `P : MvPolynomial (Fin m ⊕ Fin m) ℂ`. -/
noncomputable def hermitianSigPos {m : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : MvPolynomial.IsHermitianPoly P) : ℕ :=
  Classical.choose hP.exists_signedSOS_decomposition

/-- Definitional expansion of `hermitianSigPos`. -/
theorem hermitianSigPos_def {m : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : MvPolynomial.IsHermitianPoly P) :
    hermitianSigPos hP = Classical.choose hP.exists_signedSOS_decomposition := by rfl

/-- Negative inertia index $q$ of a Hermitian polynomial `P : MvPolynomial (Fin m ⊕ Fin m) ℂ`. -/
noncomputable def hermitianSigNeg {m : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : MvPolynomial.IsHermitianPoly P) : ℕ :=
  Classical.choose (Classical.choose_spec hP.exists_signedSOS_decomposition)

/-- Definitional expansion of `hermitianSigNeg`. -/
theorem hermitianSigNeg_def {m : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : MvPolynomial.IsHermitianPoly P) :
    hermitianSigNeg hP =
      Classical.choose (Classical.choose_spec hP.exists_signedSOS_decomposition) := by rfl

/-- Proof-irrelevance congruence for `hermitianSigPos`. -/
theorem hermitianSigPos_congr {m : ℕ} {P Q : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : MvPolynomial.IsHermitianPoly P) (hQ : MvPolynomial.IsHermitianPoly Q) (h : P = Q) :
    hermitianSigPos hP = hermitianSigPos hQ := by subst h; rfl

/-- Proof-irrelevance congruence for `hermitianSigNeg`. -/
theorem hermitianSigNeg_congr {m : ℕ} {P Q : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : MvPolynomial.IsHermitianPoly P) (hQ : MvPolynomial.IsHermitianPoly Q) (h : P = Q) :
    hermitianSigNeg hP = hermitianSigNeg hQ := by subst h; rfl

/-- Any linearly independent signed-SOS decomposition of `P` has counts equal to
`(hermitianSigPos hP, hermitianSigNeg hP)`. -/
theorem hermitianSig_eq_of_signedSOS {m p q : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : MvPolynomial.IsHermitianPoly P)
    {hPos : Fin p → MvPolynomial (Fin m) ℂ} {hNeg : Fin q → MvPolynomial (Fin m) ℂ}
    (hli : LinearIndependent ℂ (Sum.elim hPos hNeg))
    (heq : P = ∑ i, MvPolynomial.hermitianSq (hPos i) -
      ∑ j, MvPolynomial.hermitianSq (hNeg j)) :
    hermitianSigPos hP = p ∧ hermitianSigNeg hP = q := by
  let hspec := Classical.choose_spec (Classical.choose_spec hP.exists_signedSOS_decomposition)
  obtain ⟨hPos₀, hNeg₀, hli₀, hP₀, -⟩ := hspec
  exact MvPolynomial.signedSOS_signature_unique hli₀ hli (hP₀.symm.trans heq)

/-- **Rank-signature identity**: `hermitianSigPos hP + hermitianSigNeg hP = hermitianRank P`. -/
theorem hermitianSigPos_add_hermitianSigNeg {m : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : MvPolynomial.IsHermitianPoly P) :
    hermitianSigPos hP + hermitianSigNeg hP = MvPolynomial.hermitianRank P := by
  let hspec := Classical.choose_spec (Classical.choose_spec hP.exists_signedSOS_decomposition)
  obtain ⟨_, _, _, _, hrank⟩ := hspec
  exact hrank

/-- For any sum of Hermitian squares (`MvPolynomial.IsHermitianSOS P`), the negative inertia
index vanishes: `hermitianSigNeg hP = 0`. -/
theorem hermitianSigNeg_eq_zero_of_sos {m : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : MvPolynomial.IsHermitianPoly P) (hSOS : MvPolynomial.IsHermitianSOS P) :
    hermitianSigNeg hP = 0 := by
  let hspec := Classical.choose_spec (Classical.choose_spec hP.exists_signedSOS_decomposition)
  obtain ⟨hPos₀, hNeg₀, hli₀, hP₀, -⟩ := hspec
  exact hSOS.neg_index_eq_zero hli₀ hP₀

/-- For any `MvPolynomial.IsHermitianSOS P`, `hermitianSigPos hP = MvPolynomial.hermitianRank P`. -/
theorem hermitianSigPos_eq_hermitianRank_of_sos {m : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : MvPolynomial.IsHermitianPoly P) (hSOS : MvPolynomial.IsHermitianSOS P) :
    hermitianSigPos hP = MvPolynomial.hermitianRank P := by
  have hsum := hermitianSigPos_add_hermitianSigNeg hP
  have hq := hermitianSigNeg_eq_zero_of_sos hP hSOS
  omega

/-- **Canonical homogeneous signed-SOS decomposition**: every `(d, d)`-bihomogeneous Hermitian
polynomial `P` decomposes over its exact signature `(p, q) = (hermitianSigPos hP,
hermitianSigNeg hP)` into linearly independent degree-`d` homogeneous polynomials. -/
theorem exists_homogeneous_signedSOS_of_signature {m d : ℕ}
    {P : MvPolynomial (Fin m ⊕ Fin m) ℂ} (hP : MvPolynomial.IsHermitianPoly P)
    (hbi : MvPolynomial.IsBihomogeneous d d P) :
    let p := hermitianSigPos hP
    let q := hermitianSigNeg hP
    ∃ (hPos : Fin p → MvPolynomial (Fin m) ℂ) (hNeg : Fin q → MvPolynomial (Fin m) ℂ),
      LinearIndependent ℂ (Sum.elim hPos hNeg) ∧
      (∀ i, (hPos i).IsHomogeneous d) ∧ (∀ j, (hNeg j).IsHomogeneous d) ∧
      P = ∑ i, MvPolynomial.hermitianSq (hPos i) - ∑ j, MvPolynomial.hermitianSq (hNeg j) := by
  intro p q
  obtain ⟨p', q', hPos', hNeg', hli', hPos_hom', hNeg_hom', hP_eq', -⟩ :=
    hP.exists_homogeneous_signedSOS_decomposition hbi
  obtain ⟨hp_eq, hq_eq⟩ := hermitianSig_eq_of_signedSOS hP hli' hP_eq'
  let ep : Fin p ≃ Fin p' := finCongr hp_eq
  let eq_ : Fin q ≃ Fin q' := finCongr hq_eq
  let hPos : Fin p → MvPolynomial (Fin m) ℂ := hPos' ∘ ep
  let hNeg : Fin q → MvPolynomial (Fin m) ℂ := hNeg' ∘ eq_
  have hcomp : Sum.elim hPos hNeg = Sum.elim hPos' hNeg' ∘ Sum.map ep eq_ := by
    ext (_ | _) <;> rfl
  refine ⟨hPos, hNeg, ?_, fun i ↦ hPos_hom' (ep i), fun j ↦ hNeg_hom' (eq_ j), ?_⟩
  · rw [hcomp]
    exact hli'.comp _ (Sum.map_injective.mpr ⟨ep.injective, eq_.injective⟩)
  · rw [hP_eq']
    congr 1
    · exact (Fintype.sum_equiv ep (fun i ↦ MvPolynomial.hermitianSq (hPos i))
        (fun i' ↦ MvPolynomial.hermitianSq (hPos' i')) fun _ ↦ rfl).symm
    · exact (Fintype.sum_equiv eq_ (fun j ↦ MvPolynomial.hermitianSq (hNeg j))
        (fun j' ↦ MvPolynomial.hermitianSq (hNeg' j')) fun _ ↦ rfl).symm

/-! ### 2. Degree-`d` coefficient matrix, rank-1 Gram matrices, and rank bridge -/

/-- Degree-`d` coefficient vector of `f ∈ ℂ[X_0, ..., X_n]` on `monomialExpFinset n d`. -/
noncomputable def coeffVec (n d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ) :
    monomialExpFinset n d → ℂ := fun α ↦ f.coeff α.1

@[simp, grind =] theorem coeffVec_apply (n d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ)
    (α : monomialExpFinset n d) : coeffVec n d f α = f.coeff α.1 := by rfl

/-- Coefficient matrix whose `i`-th row is `coeffVec n d (f i)`. -/
noncomputable def coeffMatrix (n d : ℕ) {ι : Type*} (f : ι → MvPolynomial (Fin (n + 1)) ℂ) :
    Matrix ι (monomialExpFinset n d) ℂ := fun i α ↦ coeffVec n d (f i) α

@[simp, grind =] theorem coeffMatrix_apply (n d : ℕ) {ι : Type*}
    (f : ι → MvPolynomial (Fin (n + 1)) ℂ) (i : ι) (α : monomialExpFinset n d) :
    coeffMatrix n d f i α = (f i).coeff α.1 := by rfl

/-- Rank-1 Hermitian Gram matrix `c* cᵀ` of the degree-`d` coefficients of `f`. -/
noncomputable def rankOneGram (n d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ) :
    Matrix (monomialExpFinset n d) (monomialExpFinset n d) ℂ :=
  fun α β ↦ star (coeffVec n d f α) * coeffVec n d f β

@[simp, grind =] theorem rankOneGram_apply (n d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ)
    (α β : monomialExpFinset n d) :
    rankOneGram n d f α β = star (f.coeff α.1) * f.coeff β.1 := by rfl

/-- Vector $Z_d(z)$ of degree-`d` monomials evaluated at `z : Fin (n + 1) → ℂ`. -/
noncomputable def monomVec (n d : ℕ) (z : Fin (n + 1) → ℂ) :
    monomialExpFinset n d → ℂ := fun α ↦ ∏ j : Fin (n + 1), z j ^ α.1 j

@[simp, grind =] theorem monomVec_apply (n d : ℕ) (z : Fin (n + 1) → ℂ)
    (α : monomialExpFinset n d) : monomVec n d z α = ∏ j : Fin (n + 1), z j ^ α.1 j := by rfl

/-- Sesquilinear monomial evaluation $Z_d(z)^H \mathcal{M} Z_d(z)$. -/
noncomputable def bihomEval {n d : ℕ}
    (M : Matrix (monomialExpFinset n d) (monomialExpFinset n d) ℂ) (z : Fin (n + 1) → ℂ) : ℂ :=
  star (monomVec n d z) ⬝ᵥ (M *ᵥ monomVec n d z)

theorem bihomEval_def {n d : ℕ}
    (M : Matrix (monomialExpFinset n d) (monomialExpFinset n d) ℂ) (z : Fin (n + 1) → ℂ) :
    bihomEval M z = star (monomVec n d z) ⬝ᵥ (M *ᵥ monomVec n d z) := by rfl

/-- Coefficient matrix $\mathcal{M}$ of `M ∈ ℂ[z, z̄]` in bidegree `(d, d)`, with
`(α, β)`-entry equal to the coefficient of $z^\beta \bar{z}^\alpha$. -/
noncomputable def bihomCoeffMatrix (n d : ℕ)
    (M : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ) :
    Matrix (monomialExpFinset n d) (monomialExpFinset n d) ℂ :=
  fun α β ↦ M.coeff (β.1.sumElim α.1)

section BihomCoeffMatrixAPI
variable (n d : ℕ) (M M₁ M₂ : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ)

theorem bihomCoeffMatrix_def :
    bihomCoeffMatrix n d M = fun α β ↦ M.coeff (β.1.sumElim α.1) := by rfl

@[simp, grind =] theorem bihomCoeffMatrix_apply (α β : monomialExpFinset n d) :
    bihomCoeffMatrix n d M α β = M.coeff (β.1.sumElim α.1) := by rfl

@[simp, grind =] theorem bihomCoeffMatrix_zero : bihomCoeffMatrix n d 0 = 0 := by ext α β; simp

@[simp, grind =] theorem bihomCoeffMatrix_add :
    bihomCoeffMatrix n d (M₁ + M₂) = bihomCoeffMatrix n d M₁ + bihomCoeffMatrix n d M₂ := by
  ext α β; simp

@[simp, grind =] theorem bihomCoeffMatrix_sub :
    bihomCoeffMatrix n d (M₁ - M₂) = bihomCoeffMatrix n d M₁ - bihomCoeffMatrix n d M₂ := by
  ext α β; simp

@[simp, grind =] theorem bihomCoeffMatrix_neg :
    bihomCoeffMatrix n d (-M) = -bihomCoeffMatrix n d M := by ext α β; simp

@[simp, grind =] theorem bihomCoeffMatrix_smul (c : ℂ) :
    bihomCoeffMatrix n d (c • M) = c • bihomCoeffMatrix n d M := by ext α β; simp

@[simp] theorem bihomCoeffMatrix_sum {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ) :
    bihomCoeffMatrix n d (∑ i ∈ s, f i) = ∑ i ∈ s, bihomCoeffMatrix n d (f i) := by
  ext α β; simp [Matrix.sum_apply]
end BihomCoeffMatrixAPI

/-- The coefficient of $z^\beta \bar{z}^\alpha$ in `MvPolynomial.hermitianSq f` equals
`star (f.coeff α) * f.coeff β` for every (not necessarily homogeneous) polynomial `f`. -/
@[simp, grind =] theorem coeff_sumElim_hermitianSq {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℂ) (β α : Fin (n + 1) →₀ ℕ) :
    (MvPolynomial.hermitianSq f).coeff (β.sumElim α) = star (f.coeff α) * f.coeff β := by
  classical
  have hmap_inl : ∀ μ : Fin (n + 1) →₀ ℕ,
      μ.mapDomain Sum.inl = μ.sumElim (0 : Fin (n + 1) →₀ ℕ) := fun μ ↦ by
    ext (_ | _) <;> simp [Finsupp.mapDomain_of_notMem_range, Sum.inl_injective]
  have hmap_inr : ∀ ν : Fin (n + 1) →₀ ℕ, ν.mapDomain Sum.inr = (0 : Fin (n + 1) →₀ ℕ).sumElim ν :=
    fun ν ↦ by ext (_ | _) <;> simp [Finsupp.mapDomain_of_notMem_range, Sum.inr_injective]
  have hL : (MvPolynomial.rename Sum.inl f : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ) =
      ∑ μ ∈ f.support, monomial (μ.sumElim (0 : Fin (n + 1) →₀ ℕ)) (f.coeff μ) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [rename_monomial, hmap_inl]
  have hR : (MvPolynomial.rename Sum.inr (MvPolynomial.map (starRingEnd ℂ) f) :
      MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ) =
      ∑ ν ∈ f.support, monomial ((0 : Fin (n + 1) →₀ ℕ).sumElim ν) (star (f.coeff ν)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ by
      rw [map_monomial, rename_monomial, hmap_inr]
      rfl
  have hadd_pair : ∀ μ ν : Fin (n + 1) →₀ ℕ,
      μ.sumElim 0 + (0 : Fin (n + 1) →₀ ℕ).sumElim ν = μ.sumElim ν := fun μ ν ↦ by
    rw [← Finsupp.sumElim_add, add_zero, zero_add]
  have hinj_pair : ∀ μ₁ ν₁ μ₂ ν₂ : Fin (n + 1) →₀ ℕ,
      μ₁.sumElim ν₁ = μ₂.sumElim ν₂ ↔ μ₁ = μ₂ ∧ ν₁ = ν₂ := fun μ₁ ν₁ μ₂ ν₂ ↦ by
    constructor
    · intro h
      refine ⟨Finsupp.ext fun j ↦ ?_, Finsupp.ext fun j ↦ ?_⟩
      · simpa using congrArg (fun γ : Fin (n + 1) ⊕ Fin (n + 1) →₀ ℕ ↦ γ (Sum.inl j)) h
      · simpa using congrArg (fun γ : Fin (n + 1) ⊕ Fin (n + 1) →₀ ℕ ↦ γ (Sum.inr j)) h
    · rintro ⟨rfl, rfl⟩; rfl
  rw [MvPolynomial.hermitianSq_def, hL, hR, Finset.sum_mul]
  simp only [Finset.mul_sum, monomial_mul_monomial, hadd_pair, coeff_sum, coeff_monomial,
    hinj_pair]
  by_cases hβ : β ∈ f.support
  · rw [Finset.sum_eq_single β]
    · by_cases hα : α ∈ f.support
      · rw [Finset.sum_eq_single α]
        · simp [mul_comm]
        · intro ν _ hν; simp [hν]
        · intro hmem; exact (hmem hα).elim
      · rw [Finset.sum_eq_zero fun ν hν ↦ by simp [show ν ≠ α from fun h ↦ hα (h ▸ hν)],
          MvPolynomial.notMem_support_iff.mp hα, star_zero, zero_mul]
    · intro μ _ hμ; exact Finset.sum_eq_zero fun ν _ ↦ by simp [hμ]
    · intro hmem; exact (hmem hβ).elim
  · rw [Finset.sum_eq_zero fun μ hμ ↦ Finset.sum_eq_zero fun ν _ ↦ by
        simp [show μ ≠ β from fun h ↦ hβ (h ▸ hμ)],
      MvPolynomial.notMem_support_iff.mp hβ, mul_zero]

/-- On `MvPolynomial.hermitianSq f`, `bihomCoeffMatrix` equals `rankOneGram n d f`. -/
@[simp, grind =] theorem bihomCoeffMatrix_hermitianSq (n d : ℕ)
    (f : MvPolynomial (Fin (n + 1)) ℂ) :
    bihomCoeffMatrix n d (MvPolynomial.hermitianSq f) = rankOneGram n d f := by
  ext α β
  simp [bihomCoeffMatrix_apply, rankOneGram_apply]

/-- Weighted sum of Hermitian squares has `bihomCoeffMatrix` equal to `Cᴴ * D * C`. -/
theorem bihomCoeffMatrix_sum_smul_hermitianSq (n d : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (y : ι → MvPolynomial (Fin (n + 1)) ℂ) :
    bihomCoeffMatrix n d (∑ idx : ι, (w idx : ℂ) • MvPolynomial.hermitianSq (y idx)) =
      (coeffMatrix n d y)ᴴ * Matrix.diagonal (Complex.ofReal ∘ w) * coeffMatrix n d y := by
  rw [bihomCoeffMatrix_sum]
  ext α β
  simp only [Matrix.sum_apply, Matrix.smul_apply, bihomCoeffMatrix_smul,
    bihomCoeffMatrix_hermitianSq, rankOneGram_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, Function.comp_apply, coeffMatrix_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [Finset.sum_eq_single idx]
  · simp only [↓reduceIte]
    ring
  · intro b _ hne; simp [hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Signed-SOS matrix congruence: `bihomCoeffMatrix n d` of a signed sum of Hermitian squares
equals `Cᴴ * diagonal (Complex.ofReal ∘ Sum.elim 1 (-1)) * C`. -/
theorem bihomCoeffMatrix_signedSOS (n d p q : ℕ)
    (hPos : Fin p → MvPolynomial (Fin (n + 1)) ℂ) (hNeg : Fin q → MvPolynomial (Fin (n + 1)) ℂ) :
    bihomCoeffMatrix n d
        (∑ i, MvPolynomial.hermitianSq (hPos i) - ∑ j, MvPolynomial.hermitianSq (hNeg j)) =
      (coeffMatrix n d (Sum.elim hPos hNeg))ᴴ *
        Matrix.diagonal (Complex.ofReal ∘ Sum.elim (fun _ : Fin p ↦ (1 : ℝ)) fun _ : Fin q ↦ -1) *
        coeffMatrix n d (Sum.elim hPos hNeg) := by
  have hsum :
      (∑ i, MvPolynomial.hermitianSq (hPos i) - ∑ j, MvPolynomial.hermitianSq (hNeg j)) =
        ∑ k : Fin p ⊕ Fin q,
          ((Sum.elim (fun _ : Fin p ↦ (1 : ℝ)) (fun _ : Fin q ↦ -1) k : ℝ) : ℂ) •
            MvPolynomial.hermitianSq (Sum.elim hPos hNeg k) := by
    rw [Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp
  rw [hsum]
  exact bihomCoeffMatrix_sum_smul_hermitianSq n d
    (Sum.elim (fun _ : Fin p ↦ (1 : ℝ)) fun _ : Fin q ↦ -1) (Sum.elim hPos hNeg)

/-- A `ℂ`-linearly independent family of degree-`d` homogeneous polynomials has full-rank
coefficient matrix `(coeffMatrix n d f).rank = Fintype.card ι`. -/
theorem rank_coeffMatrix_eq_card (n d : ℕ) {ι : Type*} [Fintype ι]
    {f : ι → MvPolynomial (Fin (n + 1)) ℂ} (hf : ∀ i, (f i).IsHomogeneous d)
    (hli : LinearIndependent ℂ f) : (coeffMatrix n d f).rank = Fintype.card ι := by
  classical
  have hinj : Function.Injective (coeffMatrix n d f)ᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    let g : MvPolynomial (Fin (n + 1)) ℂ := ∑ i : ι, c i • f i
    have hg_hom : g.IsHomogeneous d :=
      Submodule.sum_mem (homogeneousSubmodule (Fin (n + 1)) ℂ d) fun i _ ↦
        Submodule.smul_mem _ _ (hf i)
    have hg_zero : g = 0 := by
      ext α
      by_cases hα : α.degree = d
      · simpa [g, mulVec, vecMul, dotProduct, Matrix.transpose_apply, coeffMatrix, coeffVec,
          mul_comm] using congrFun hc ⟨α, mem_monomialExpFinset.mpr hα⟩
      · by_contra hcoeff0
        apply hα
        rw [Finsupp.degree_eq_weight_one]
        exact hg_hom hcoeff0
    rw [Fintype.linearIndependent_iff] at hli
    ext i
    exact hli c hg_zero i
  have hker0 : Module.finrank ℂ (LinearMap.ker (coeffMatrix n d f)ᵀ.mulVecLin) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
  have h1 := (coeffMatrix n d f)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rwa [← Matrix.rank, Matrix.rank_transpose, Module.finrank_pi, hker0, add_zero] at h1

/-- Full-row-rank congruence preserves matrix rank: if `G : Matrix ι α ℂ` has
`G.rank = Fintype.card ι`, then `(Gᴴ * B * G).rank = B.rank`. -/
theorem rank_conjTranspose_mul_mul_of_full_row_rank {ι α : Type*} [Fintype ι] [Fintype α]
    {G : Matrix ι α ℂ} (hG : G.rank = Fintype.card ι) (B : Matrix ι ι ℂ) :
    (Gᴴ * B * G).rank = B.rank := by
  have hGh : Gᴴ.rank = Fintype.card ι := by
    rw [Matrix.rank_conjTranspose_of_field, hG]
  calc
    (Gᴴ * B * G).rank = (Gᴴ * (B * G)).rank := by rw [Matrix.mul_assoc]
    _ = (B * G).rank := Matrix.rank_mul_eq_right_of_rank_eq_card Gᴴ (B * G) hGh
    _ = ((B * G)ᴴ).rank := (Matrix.rank_conjTranspose_of_field (B * G)).symm
    _ = (Gᴴ * Bᴴ).rank := by rw [Matrix.conjTranspose_mul]
    _ = Bᴴ.rank := Matrix.rank_mul_eq_right_of_rank_eq_card Gᴴ Bᴴ hGh
    _ = B.rank := Matrix.rank_conjTranspose_of_field B

/-- **Matrix-rank vs. Hermitian-rank bridge**: for every `(d, d)`-bihomogeneous Hermitian
polynomial `M`, the rank of its degree-`d` coefficient matrix `bihomCoeffMatrix n d M` equals
`MvPolynomial.hermitianRank M`. -/
theorem rank_bihomCoeffMatrix_eq_hermitianRank {n d : ℕ}
    {M : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hbi : MvPolynomial.IsBihomogeneous d d M) (hM : MvPolynomial.IsHermitianPoly M) :
    (bihomCoeffMatrix n d M).rank = MvPolynomial.hermitianRank M := by
  let p := hermitianSigPos hM
  let q := hermitianSigNeg hM
  obtain ⟨hPos, hNeg, hli, hPos_hom, hNeg_hom, hM_eq⟩ :=
    exists_homogeneous_signedSOS_of_signature hM hbi
  let m : Fin p ⊕ Fin q → MvPolynomial (Fin (n + 1)) ℂ := Sum.elim hPos hNeg
  have hm_hom : ∀ k, (m k).IsHomogeneous d := fun k ↦ match k with
    | Sum.inl i => hPos_hom i
    | Sum.inr j => hNeg_hom j
  let C := coeffMatrix n d m
  have hC_rank : C.rank = Fintype.card (Fin p ⊕ Fin q) :=
    rank_coeffMatrix_eq_card n d hm_hom hli
  let sgn : Fin p ⊕ Fin q → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  let D : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := Matrix.diagonal (Complex.ofReal ∘ sgn)
  have hD_unit : IsUnit D := by
    have hsq : D * D = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin p ⊕ Fin q ↦
          (Complex.ofReal ∘ sgn) i * (Complex.ofReal ∘ sgn) i) = 1 := by
        ext (i | j) <;> simp [sgn]
      rw [h1]
      simp
    exact ⟨⟨D, D, hsq, hsq⟩, rfl⟩
  have hmat : bihomCoeffMatrix n d M = Cᴴ * D * C := by
    rw [hM_eq]
    exact bihomCoeffMatrix_signedSOS n d p q hPos hNeg
  rw [hmat, rank_conjTranspose_mul_mul_of_full_row_rank hC_rank D,
    Matrix.rank_of_isUnit D hD_unit, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  exact hermitianSigPos_add_hermitianSigNeg hM

/-- **Matrix quadratic representation** $M(z, \bar{z}) = Z_d(z)^H \mathcal{M} Z_d(z)$ for any
`(d, d)`-bihomogeneous polynomial `M`. -/
theorem evalConj_eq_bihomEval {n d : ℕ}
    {M : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hbi : MvPolynomial.IsBihomogeneous d d M) (z : Fin (n + 1) → ℂ) :
    MvPolynomial.evalConj z M = bihomEval (bihomCoeffMatrix n d M) z := by
  have hdeg : ∀ γ : Fin (n + 1) ⊕ Fin (n + 1) →₀ ℕ,
      (MvPolynomial.holoDeg γ = d ∧ MvPolynomial.antiHoloDeg γ = d) →
      (Finsupp.sumFinsuppEquivProdFinsupp γ).1 ∈ monomialExpFinset n d ∧
        (Finsupp.sumFinsuppEquivProdFinsupp γ).2 ∈ monomialExpFinset n d := by
    intro γ ⟨h1, h2⟩
    refine ⟨mem_monomialExpFinset.mpr ?_, mem_monomialExpFinset.mpr ?_⟩
    · rw [Finsupp.degree_eq_sum]
      simpa [MvPolynomial.holoDeg_def] using h1
    · rw [Finsupp.degree_eq_sum]
      simpa [MvPolynomial.antiHoloDeg_def] using h2
  have hM_sum : M = ∑ α : monomialExpFinset n d, ∑ β : monomialExpFinset n d,
      monomial (β.1.sumElim α.1) (bihomCoeffMatrix n d M α β) := by
    ext γ
    simp only [bihomCoeffMatrix_apply, coeff_sum, coeff_monomial]
    by_cases hγ : MvPolynomial.holoDeg γ = d ∧ MvPolynomial.antiHoloDeg γ = d
    · obtain ⟨hβ, hα⟩ := hdeg γ hγ
      let β₀ : monomialExpFinset n d := ⟨(Finsupp.sumFinsuppEquivProdFinsupp γ).1, hβ⟩
      let α₀ : monomialExpFinset n d := ⟨(Finsupp.sumFinsuppEquivProdFinsupp γ).2, hα⟩
      have hpair : β₀.1.sumElim α₀.1 = γ := by
        rw [← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]
        exact Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply γ
      have hinj : ∀ {a₁ b₁ a₂ b₂ : Fin (n + 1) →₀ ℕ},
          a₁.sumElim b₁ = a₂.sumElim b₂ → a₁ = a₂ ∧ b₁ = b₂ := fun h ↦
        ⟨Finsupp.ext fun j ↦ by simpa using congrArg (fun φ ↦ φ (Sum.inl j)) h,
         Finsupp.ext fun j ↦ by simpa using congrArg (fun φ ↦ φ (Sum.inr j)) h⟩
      symm
      rw [Finset.sum_eq_single α₀]
      · rw [Finset.sum_eq_single β₀]
        · simp [hpair]
        · intro β _ hne
          refine ite_eq_right_iff.mpr fun heq ↦ ?_
          exact (hne (Subtype.ext (hinj (heq.trans hpair.symm)).1)).elim
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · intro α _ hne
        exact Finset.sum_eq_zero fun β _ ↦ ite_eq_right_iff.mpr fun heq ↦
          (hne (Subtype.ext (hinj (heq.trans hpair.symm)).2)).elim
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · have hM0 : M.coeff γ = 0 := by
        by_contra hne
        exact hγ (hbi γ (mem_support_iff.mpr hne))
      rw [hM0]
      symm
      exact Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦
        ite_eq_right_iff.mpr fun heq ↦ by
          have h1 : MvPolynomial.holoDeg (β.1.sumElim α.1) = d := by
            have := mem_monomialExpFinset.mp β.2
            rw [Finsupp.degree_eq_sum] at this
            simpa [MvPolynomial.holoDeg_def] using this
          have h2 : MvPolynomial.antiHoloDeg (β.1.sumElim α.1) = d := by
            have := mem_monomialExpFinset.mp α.2
            rw [Finsupp.degree_eq_sum] at this
            simpa [MvPolynomial.antiHoloDeg_def] using this
          exact (hγ (heq ▸ ⟨h1, h2⟩)).elim
  conv_lhs => rw [hM_sum]
  rw [MvPolynomial.evalConj_def, map_sum]
  simp only [map_sum, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply, bihomEval_def,
    dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.star_apply, monomVec_apply, star_prod, star_pow,
    Finsupp.sumElim_inl, Finsupp.sumElim_inr]
  ring

/-- A `(d, d)`-bihomogeneous polynomial `M` is Hermitian iff `bihomCoeffMatrix n d M` is
Hermitian. -/
theorem isHermitian_bihomCoeffMatrix_iff {n d : ℕ}
    {M : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hbi : MvPolynomial.IsBihomogeneous d d M) :
    MvPolynomial.IsHermitianPoly M ↔ (bihomCoeffMatrix n d M).IsHermitian := by
  constructor
  · intro hM
    ext α β
    rw [Matrix.conjTranspose_apply, bihomCoeffMatrix_apply, bihomCoeffMatrix_apply]
    have hsw : Finsupp.mapDomain Sum.swap (α.1.sumElim β.1) = β.1.sumElim α.1 := by
      ext (_ | _) <;> simp
    rw [← hsw, hM.coeff_swap]
  · intro hA
    rw [MvPolynomial.isHermitianPoly_iff_forall_im_evalConj_eq_zero]
    intro z
    rw [evalConj_eq_bihomEval hbi z, bihomEval_def]
    have hconj : star (star (monomVec n d z) ⬝ᵥ (bihomCoeffMatrix n d M *ᵥ monomVec n d z)) =
        star (monomVec n d z) ⬝ᵥ (bihomCoeffMatrix n d M *ᵥ monomVec n d z) := by
      simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      have hji : star (bihomCoeffMatrix n d M β α) = bihomCoeffMatrix n d M α β := by
        rw [← Matrix.conjTranspose_apply, hA.eq]
      rw [hji]
      ring
    exact Complex.conj_eq_iff_im.mp hconj

/-! ### 3. Positive-weight Gram span lemma -/

private lemma mulVec_coeffMatrix_apply (n D : ℕ) {ι : Type*}
    (f : ι → MvPolynomial (Fin (n + 1)) ℂ) (w : monomialExpFinset n D → ℂ) (i : ι) :
    (coeffMatrix n D f *ᵥ w) i = coeffVec n D (f i) ⬝ᵥ w := by
  simp [mulVec, dotProduct]

private lemma range_transpose_coeffMatrix (n D : ℕ) {ι : Type*} [Fintype ι]
    (f : ι → MvPolynomial (Fin (n + 1)) ℂ) :
    LinearMap.range (coeffMatrix n D f)ᵀ.mulVecLin =
      Submodule.span ℂ (Set.range fun i : ι ↦ coeffVec n D (f i)) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨c, rfl⟩
    have hexp : (coeffMatrix n D f)ᵀ *ᵥ c = ∑ i : ι, c i • coeffVec n D (f i) := by
      ext α
      simp [mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    rw [mulVecLin_apply, hexp]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    ext α
    simp

private lemma dotProduct_rankOneGram_mulVec (n D : ℕ) (p : MvPolynomial (Fin (n + 1)) ℂ)
    (w : monomialExpFinset n D → ℂ) :
    star w ⬝ᵥ (rankOneGram n D p *ᵥ w) = (Complex.normSq (coeffVec n D p ⬝ᵥ w) : ℂ) := by
  have hquad : star w ⬝ᵥ (rankOneGram n D p *ᵥ w) =
      star (coeffVec n D p ⬝ᵥ w) * (coeffVec n D p ⬝ᵥ w) := by
    simp only [dotProduct, mulVec, rankOneGram_apply, coeffVec_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]
  change starRingEnd ℂ (coeffVec n D p ⬝ᵥ w) * (coeffVec n D p ⬝ᵥ w) = _
  rw [mul_comm, Complex.mul_conj]

private noncomputable def coeffVecLin (n D : ℕ) :
    homogeneousSubmodule (Fin (n + 1)) ℂ D →ₗ[ℂ] (monomialExpFinset n D → ℂ) where
  toFun p := coeffVec n D p.1
  map_add' p q := by ext α; simp
  map_smul' c p := by ext α; simp

private lemma coeffVecLin_injective (n D : ℕ) : Function.Injective (coeffVecLin n D) := by
  intro p q hpq
  ext α
  by_cases hα : α.degree = D
  · simpa [coeffVecLin] using congrFun hpq ⟨α, mem_monomialExpFinset.mpr hα⟩
  · have hp0 : p.1.coeff α = 0 := by
      by_contra hne
      apply hα
      rw [Finsupp.degree_eq_weight_one]
      exact p.2 hne
    have hq0 : q.1.coeff α = 0 := by
      by_contra hne
      apply hα
      rw [Finsupp.degree_eq_weight_one]
      exact q.2 hne
    rw [hp0, hq0]

/-- **Positive-weight Gram span lemma**: if a real-weighted sum of degree-`D` rank-1 Gram matrices
for `f` equals a strictly positively weighted sum of degree-`D` rank-1 Gram matrices for `g`, then
every `g j₀` lies in the `ℂ`-span of `f`. -/
theorem mem_span_of_sum_smul_rankOneGram_eq {n D : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {f : ι₁ → MvPolynomial (Fin (n + 1)) ℂ} (hf : ∀ i, (f i).IsHomogeneous D)
    {g : ι₂ → MvPolynomial (Fin (n + 1)) ℂ} (hg : ∀ j, (g j).IsHomogeneous D)
    {u : ι₁ → ℝ} {v : ι₂ → ℝ} (hv : ∀ j, 0 < v j)
    (hgram : ∑ i : ι₁, (u i : ℂ) • rankOneGram n D (f i) =
      ∑ j : ι₂, (v j : ℂ) • rankOneGram n D (g j))
    (j₀ : ι₂) :
    (⟨g j₀, hg j₀⟩ : homogeneousSubmodule (Fin (n + 1)) ℂ D) ∈
      Submodule.span ℂ
        (Set.range fun i : ι₁ ↦ (⟨f i, hf i⟩ : homogeneousSubmodule (Fin (n + 1)) ℂ D)) := by
  let F := coeffMatrix n D f
  let F' := coeffMatrix n D (Sum.elim f g)
  have hker : LinearMap.ker F.mulVecLin = LinearMap.ker F'.mulVecLin := by
    ext w
    simp only [LinearMap.mem_ker, mulVecLin_apply]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · have hfw : ∀ i : ι₁, coeffVec n D (f i) ⬝ᵥ w = 0 := fun i ↦ by
        have hi : (F *ᵥ w) i = 0 := congrFun hw i
        rwa [mulVec_coeffMatrix_apply] at hi
      have hquad := congrArg (fun M ↦ (star w ⬝ᵥ (M *ᵥ w)).re) hgram
      simp only [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul,
        dotProduct_rankOneGram_mulVec, ← Complex.ofReal_mul, Complex.re_sum,
        Complex.ofReal_re] at hquad
      have hlhs : ∑ i : ι₁, u i * Complex.normSq (coeffVec n D (f i) ⬝ᵥ w) = 0 := by
        simp [hfw]
      rw [hlhs] at hquad
      have hrhs := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hv j).le (Complex.normSq_nonneg _)).mp hquad.symm
      ext (i | j)
      · change (F' *ᵥ w) (Sum.inl i) = 0
        rw [mulVec_coeffMatrix_apply]
        exact hfw i
      · change (F' *ᵥ w) (Sum.inr j) = 0
        have hj := (mul_eq_zero.mp (hrhs j (Finset.mem_univ j))).resolve_left (hv j).ne'
        rw [mulVec_coeffMatrix_apply]
        exact Complex.normSq_eq_zero.mp hj
    · ext i
      change (F *ᵥ w) i = 0
      have hi : (F' *ᵥ w) (Sum.inl i) = 0 := congrFun hw (Sum.inl i)
      rw [mulVec_coeffMatrix_apply] at hi ⊢
      exact hi
  have hrn1 := F.mulVecLin.finrank_range_add_finrank_ker
  have hrn2 := F'.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank] at hrn1 hrn2
  rw [hker] at hrn1
  have hrank_T : Fᵀ.rank = F'ᵀ.rank := by
    rw [Matrix.rank_transpose, Matrix.rank_transpose]
    omega
  have hle_range : LinearMap.range Fᵀ.mulVecLin ≤ LinearMap.range F'ᵀ.mulVecLin := by
    rw [range_transpose_coeffMatrix, range_transpose_coeffMatrix]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨Sum.inl i, rfl⟩
  have heq_range : LinearMap.range Fᵀ.mulVecLin = LinearMap.range F'ᵀ.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle_range (by rwa [← Matrix.rank, ← Matrix.rank])
  have hmem_vec : coeffVec n D (g j₀) ∈
      Submodule.span ℂ (Set.range fun i : ι₁ ↦ coeffVec n D (f i)) := by
    rw [← range_transpose_coeffMatrix, heq_range, range_transpose_coeffMatrix]
    exact Submodule.subset_span ⟨Sum.inr j₀, rfl⟩
  have hmap_span :
      Submodule.span ℂ (Set.range fun i : ι₁ ↦ coeffVec n D (f i)) =
        Submodule.map (coeffVecLin n D)
          (Submodule.span ℂ
            (Set.range fun i : ι₁ ↦ (⟨f i, hf i⟩ : homogeneousSubmodule (Fin (n + 1)) ℂ D))) := by
    rw [LinearMap.map_span]
    congr 1
    ext v
    simp [coeffVecLin]
  rw [hmap_span] at hmem_vec
  obtain ⟨y, hy_mem, hy_eq⟩ := hmem_vec
  have hy_eq' : y = ⟨g j₀, hg j₀⟩ := coeffVecLin_injective n D hy_eq
  exact hy_eq' ▸ hy_mem

end Papers.arxiv_2512_21590
