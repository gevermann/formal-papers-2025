module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamilton Sawczuk, Edinah Gnang, "Two Proofs
   of the Hamiltonian Cycle Identity", arXiv:2510.02473 (v1), https://arxiv.org/abs/2510.02473v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02473.Defs

import Mathlib.Data.Nat.Choose.Sum

/-!
# Combinatorial Proof of the Hamiltonian Cycle Identity

This module formalizes the combinatorial proof of the Hamiltonian cycle identity from Section 1
of Sawczuk and Gnang, *Two Proofs of the Hamiltonian Cycle Identity* (`arXiv:2510.02473v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For a finite vertex type `ι` with a distinguished vertex `v₀ : ι` (in particular `[n]` with the
paper's standing convention `1 ≤ n` and `v₀ = n - 1`, alongside the `Fin 0` boundary evaluation
`hamCycleIdentity_fin_zero`) and any commutative ring `R`, the identity expresses `A.cyclicSum` as
the alternating inclusion-exclusion sum over subsets `S ⊆ Finset.univ.erase v₀` of
`(-A).principalMinor S * (A.submatrix Subtype.val Subtype.val).permanent` on `Sᶜ`.

## Main declarations

- `Papers.arxiv_2510_02473.partitionTerm`,
  `Papers.arxiv_2510_02473.partitionTermPoly`,
  `Papers.arxiv_2510_02473.eval_partitionTermPoly`,
  `Papers.arxiv_2510_02473.map_partitionTermPoly`
- `Papers.arxiv_2510_02473.partitionTerm_eq_sum_invariant`,
  `Papers.arxiv_2510_02473.partitionTermPoly_eq_sum_invariant`,
  `Papers.arxiv_2510_02473.partitionTermPoly_eq_sum_filter`
- `Papers.arxiv_2510_02473.coeff_partitionTermPoly_of_not_bijective`,
  `Papers.arxiv_2510_02473.coeff_partitionTermPoly_perm`
- `Papers.arxiv_2510_02473.sum_coeff_partitionTermPoly_perm`,
  `Papers.arxiv_2510_02473.symbolicListingPoly_hamCycleSet_eq_sum_partitionTermPoly`
- `Papers.arxiv_2510_02473.hamCycleIdentity_combinatorial`,
  `Papers.arxiv_2510_02473.hamCycleIdentity_fin`,
  `Papers.arxiv_2510_02473.hamCycleIdentity_fin_zero`

## Source correspondence

Corresponds to `main.tex` (lines 115–121 and 210–269):
- Partition summand `P_S` (`main.tex:223`): `partitionTerm`, `partitionTermPoly`
- Permutation splitting and sign cancellation (`main.tex:221–249`):
  `partitionTermPoly_eq_sum_invariant`, `partitionTermPoly_eq_sum_filter`,
  `coeff_partitionTermPoly_of_not_bijective`, `coeff_partitionTermPoly_perm`
- Alternating binomial cancellation (`main.tex:251–267`): `sum_coeff_partitionTermPoly_perm`
- Hamiltonian cycle identity (`main.tex:115–121`, `212–218`):
  `symbolicListingPoly_hamCycleSet_eq_sum_partitionTermPoly`, `hamCycleIdentity_combinatorial`,
  `hamCycleIdentity_fin`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_02473

open Finset Function
open scoped Matrix

/-! ### Partition Summand `P_S` -/

section PartitionSummand

variable {ι R : Type*}

/-- The partition summand `P_S(A) = det(-A_S) * per(A_{Sᶜ})` for a finite subset `S` of
vertices. -/
def partitionTerm [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (S : Finset ι) : R :=
  (-A).principalMinor S *
    (A.submatrix (Subtype.val : ↥(Sᶜ : Finset ι) → ι) Subtype.val).permanent

/-- Definitional expansion of `partitionTerm`. -/
theorem partitionTerm_def [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (S : Finset ι) :
    partitionTerm A S =
      (-A).principalMinor S *
        (A.submatrix (Subtype.val : ↥(Sᶜ : Finset ι) → ι) Subtype.val).permanent := by
  rfl

/-- Ring homomorphisms commute with `partitionTerm`. -/
theorem map_partitionTerm [Fintype ι] [DecidableEq ι] [CommRing R] {T : Type*} [CommRing T]
    (φ : R →+* T) (A : Matrix ι ι R) (S : Finset ι) :
    φ (partitionTerm A S) = partitionTerm (A.map φ) S := by
  rw [partitionTerm_def, partitionTerm_def, map_mul]
  congr 1
  · rw [← Matrix.principalMinor_map φ (-A) S]
    congr 1
    ext i j
    simp
  · rw [Matrix.permanent, Matrix.permanent, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp

/-- Generic multivariate polynomial form `P_S` in `MvPolynomial (ι × ι) R`. -/
noncomputable def partitionTermPoly (R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R]
    (S : Finset ι) : MvPolynomial (ι × ι) R :=
  partitionTerm (genericMatrix ι R) S

/-- Definitional expansion of `partitionTermPoly`. -/
theorem partitionTermPoly_def (R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R]
    (S : Finset ι) :
    partitionTermPoly R S = partitionTerm (genericMatrix ι R) S := by
  rfl

/-- Evaluating `partitionTermPoly R S` at the entries of `A` recovers `partitionTerm A S`. -/
@[simp]
theorem eval_partitionTermPoly [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (S : Finset ι) :
    MvPolynomial.eval (fun p : ι × ι ↦ A p.1 p.2) (partitionTermPoly R S) =
      partitionTerm A S := by
  rw [partitionTermPoly_def, map_partitionTerm, map_eval_genericMatrix]

/-- Mapping polynomial coefficients along a ring homomorphism `φ` preserves `edgeMonomial`. -/
theorem map_edgeMonomial [Fintype ι] [CommSemiring R] {T : Type*} [CommSemiring T]
    (φ : R →+* T) (f : ι → ι) :
    MvPolynomial.map φ (edgeMonomial R f) = edgeMonomial T f := by
  simp [edgeMonomial_def, map_prod]

/-- Mapping polynomial coefficients along a ring homomorphism `φ` preserves
`symbolicListingPoly`. -/
theorem map_symbolicListingPoly [Fintype ι] [CommSemiring R] {T : Type*} [CommSemiring T]
    (φ : R →+* T) (F : Finset (ι → ι)) :
    MvPolynomial.map φ (symbolicListingPoly R F) = symbolicListingPoly T F := by
  simp [symbolicListingPoly_def, map_sum, map_edgeMonomial]

/-- Mapping polynomial coefficients along a ring homomorphism `φ` preserves
`partitionTermPoly`. -/
theorem map_partitionTermPoly [Fintype ι] [DecidableEq ι] [CommRing R] {T : Type*} [CommRing T]
    (φ : R →+* T) (S : Finset ι) :
    MvPolynomial.map φ (partitionTermPoly R S) = partitionTermPoly T S := by
  rw [partitionTermPoly_def, partitionTermPoly_def, map_partitionTerm]
  congr 1
  ext i j
  simp [genericMatrix_apply]

end PartitionSummand

/-! ### Permutation Splitting and Monomial Coefficient Extraction -/

section SplittingAndCoeffs

variable {ι R : Type*}

private def splitComplEquiv [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    ↥S ⊕ ↥(Sᶜ : Finset ι) ≃ ι where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun x :=
    if hx : x ∈ S then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
  left_inv s := by
    cases s with
    | inl x => simp [x.2]
    | inr y => simp [Finset.mem_compl.mp y.2]
  right_inv x := by
    by_cases hx : x ∈ S <;> simp [hx]

private def gluePerm [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (p : Equiv.Perm ↥S × Equiv.Perm ↥(Sᶜ : Finset ι)) : Equiv.Perm ι :=
  (splitComplEquiv S).permCongr (Equiv.Perm.sumCongr p.1 p.2)

private lemma gluePerm_apply_mem [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (p : Equiv.Perm ↥S × Equiv.Perm ↥(Sᶜ : Finset ι)) {x : ι} (hx : x ∈ S) :
    gluePerm S p x = (p.1 ⟨x, hx⟩).1 := by
  simp [gluePerm, splitComplEquiv, Equiv.permCongr_apply, hx]

private lemma gluePerm_apply_notMem [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (p : Equiv.Perm ↥S × Equiv.Perm ↥(Sᶜ : Finset ι)) {x : ι} (hx : x ∉ S) :
    gluePerm S p x = (p.2 ⟨x, Finset.mem_compl.mpr hx⟩).1 := by
  simp [gluePerm, splitComplEquiv, Equiv.permCongr_apply, hx]

private def permProdEquivInvariant [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    Equiv.Perm ↥S × Equiv.Perm ↥(Sᶜ : Finset ι) ≃
      {σ : Equiv.Perm ι // ∀ x ∈ S, σ x ∈ S} where
  toFun p := ⟨gluePerm S p, fun x hx ↦ by
    rw [gluePerm_apply_mem S p hx]
    exact (p.1 ⟨x, hx⟩).2⟩
  invFun σ :=
    (σ.1.subtypePerm (Equiv.Perm.mem_invariant_iff_of_subset σ.2),
      σ.1.subtypePerm fun x ↦ by
        simp [Equiv.Perm.mem_invariant_iff_of_subset σ.2 x])
  left_inv p := by
    ext x
    · simp [gluePerm_apply_mem S p x.2]
    · have hx : x.1 ∉ S := Finset.mem_compl.mp x.2
      simp [gluePerm_apply_notMem S p hx]
  right_inv σ := by
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ S
    · simp [gluePerm_apply_mem _ _ hx]
    · simp [gluePerm_apply_notMem _ _ hx]

/-- Splitting `partitionTerm A S` into a signed sum over permutations leaving `S` invariant. -/
theorem partitionTerm_eq_sum_invariant [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (S : Finset ι) :
    partitionTerm A S =
      ∑ σ : {σ : Equiv.Perm ι // ∀ x ∈ S, σ x ∈ S},
        ((-1 : R) ^ (#S) *
          ((Equiv.Perm.sign
            (σ.1.subtypePerm (Equiv.Perm.mem_invariant_iff_of_subset σ.2)) : ℤ) : R)) *
          edgeWeight A (σ.1 : ι → ι) := by
  have hdet :
      (-1 : R) ^ #S *
          (A.submatrix (Subtype.val : ↥S → ι) Subtype.val).det =
        ∑ p₁ : Equiv.Perm ↥S,
          ((-1 : R) ^ #S * ((Equiv.Perm.sign p₁ : ℤ) : R)) *
            ∏ x : ↥S, A x.1 (p₁ x).1 := by
    rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul]
    ring
  have hperm :
      (A.submatrix (Subtype.val : ↥(Sᶜ : Finset ι) → ι) Subtype.val).permanent =
        ∑ p₂ : Equiv.Perm ↥(Sᶜ : Finset ι),
          ∏ y : ↥(Sᶜ : Finset ι), A y.1 (p₂ y).1 := by
    rw [← Matrix.permanent_transpose, Matrix.permanent]
    refine Finset.sum_congr rfl fun p₂ _ ↦ Finset.prod_congr rfl fun y _ ↦ ?_
    simp [Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [partitionTerm_def, ← neg_one_smul R A, Matrix.principalMinor_smul,
    Matrix.principalMinor_def, hdet, hperm]
  let F : Equiv.Perm ↥S × Equiv.Perm ↥(Sᶜ : Finset ι) → R := fun p ↦
    ((-1 : R) ^ #S * ((Equiv.Perm.sign p.1 : ℤ) : R)) *
      ((∏ x : ↥S, A x.1 (p.1 x).1) * (∏ y : ↥(Sᶜ : Finset ι), A y.1 (p.2 y).1))
  refine Eq.trans ?_ (Fintype.sum_equiv (permProdEquivInvariant S) F _ fun p ↦ ?_)
  · rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    simp only [F]
    ring
  · dsimp only [F]
    have hp1 :
        ((permProdEquivInvariant S p).1.subtypePerm
          (Equiv.Perm.mem_invariant_iff_of_subset (permProdEquivInvariant S p).2)) = p.1 := by
      ext x
      simp [permProdEquivInvariant, gluePerm_apply_mem S p x.2]
    rw [hp1]
    have hprod :
        (∏ x : ↥S, A x.1 (p.1 x).1) * (∏ y : ↥(Sᶜ : Finset ι), A y.1 (p.2 y).1) =
          edgeWeight A ((permProdEquivInvariant S p).1 : ι → ι) := by
      let f : ↥S ⊕ ↥(Sᶜ : Finset ι) → R :=
        Sum.elim (fun x : ↥S ↦ A x.1 (p.1 x).1) (fun y : ↥(Sᶜ : Finset ι) ↦ A y.1 (p.2 y).1)
      change (∏ x : ↥S, f (Sum.inl x)) * (∏ y : ↥(Sᶜ : Finset ι), f (Sum.inr y)) = _
      rw [← Fintype.prod_sum_type f, edgeWeight_def]
      refine Fintype.prod_equiv (splitComplEquiv S) f
        (fun i ↦ A i (gluePerm S p i)) fun s ↦ ?_
      cases s with
      | inl x => simp [f, splitComplEquiv, gluePerm_apply_mem S p x.2]
      | inr y => simp [f, splitComplEquiv, gluePerm_apply_notMem S p (Finset.mem_compl.mp y.2)]
    rw [← hprod]

/-- Expansion of `partitionTermPoly R S` as a signed sum of edge monomials of permutations
leaving `S` invariant. -/
theorem partitionTermPoly_eq_sum_invariant (R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R]
    (S : Finset ι) :
    partitionTermPoly R S =
      ∑ σ : {σ : Equiv.Perm ι // ∀ x ∈ S, σ x ∈ S},
        ((-1 : R) ^ (#S) *
          ((Equiv.Perm.sign
            (σ.1.subtypePerm (Equiv.Perm.mem_invariant_iff_of_subset σ.2)) : ℤ) : R)) •
          edgeMonomial R (σ.1 : ι → ι) := by
  rw [partitionTermPoly_def, partitionTerm_eq_sum_invariant]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← edgeMonomial_eq_edgeWeight, MvPolynomial.smul_eq_C_mul]
  congr 1
  simp [map_pow, map_neg, map_one, map_intCast]

/-- Simplifying the sign in `partitionTermPoly R S` to `(-1) ^ t`, where `t` is the number of
cycles of `σ` contained in `S`. -/
theorem partitionTermPoly_eq_sum_filter (R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R]
    (S : Finset ι) :
    partitionTermPoly R S =
      ∑ σ : Equiv.Perm ι with (∀ x ∈ S, σ x ∈ S),
        (-1 : R) ^ (#(S.image
          (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι)))) •
          edgeMonomial R (σ : ι → ι) := by
  rw [partitionTermPoly_eq_sum_invariant]
  have hterm : ∀ σ : {σ : Equiv.Perm ι // ∀ x ∈ S, σ x ∈ S},
      ((-1 : R) ^ (#S) *
        ((Equiv.Perm.sign
          (σ.1.subtypePerm (Equiv.Perm.mem_invariant_iff_of_subset σ.2)) : ℤ) : R)) •
        edgeMonomial R (σ.1 : ι → ι) =
      (-1 : R) ^ (#(S.image
        (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ.1) ι)))) •
        edgeMonomial R (σ.1 : ι → ι) := by
    intro σ
    congr 1
    have hsign := Equiv.Perm.sign_subtypePerm_eq_neg_one_pow_card_sub
      σ.1 S (Equiv.Perm.mem_invariant_iff_of_subset σ.2)
    have hsignR :
        ((Equiv.Perm.sign
          (σ.1.subtypePerm (Equiv.Perm.mem_invariant_iff_of_subset σ.2)) : ℤ) : R) =
          (-1 : R) ^ (#S -
            #(S.image (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ.1) ι)))) := by
      simpa using congrArg (Int.cast (R := R)) hsign
    rw [hsignR, ← pow_add]
    have hle : #(S.image (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ.1) ι))) ≤ #S :=
      Finset.card_image_le
    set t := #(S.image (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ.1) ι)))
    rw [show #S + (#S - t) = t + 2 * (#S - t) by omega, pow_add, pow_mul]
    simp
  simp_rw [hterm]
  refine (Finset.sum_subtype
    (Finset.univ.filter fun σ : Equiv.Perm ι ↦ ∀ x ∈ S, σ x ∈ S)
    (fun σ ↦ by simp)
    (fun σ ↦ (-1 : R) ^ (#(S.image
      (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι)))) •
      edgeMonomial R (σ : ι → ι))).symm

/-- Coefficient of an exponent outside the image of `edgeExponent` in `partitionTermPoly R S` is
`0`. -/
theorem coeff_partitionTermPoly_of_notMem_range (R : Type*) [Fintype ι] [DecidableEq ι]
    [CommRing R] (S : Finset ι) {e : ι × ι →₀ ℕ} (he : ∀ f : ι → ι, edgeExponent f ≠ e) :
    (partitionTermPoly R S).coeff e = 0 := by
  rw [partitionTermPoly_eq_sum_filter, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [MvPolynomial.coeff_smul, edgeMonomial_eq_monomial, MvPolynomial.coeff_monomial,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (he (σ : ι → ι))), smul_zero]

/-- Non-bijective functions have zero coefficient in `partitionTermPoly R S`. -/
theorem coeff_partitionTermPoly_of_not_bijective_ring (R : Type*) [Fintype ι] [DecidableEq ι]
    [CommRing R] (S : Finset ι) {f : ι → ι} (hf : ¬ Function.Bijective f) :
    (partitionTermPoly R S).coeff (edgeExponent f) = 0 := by
  rw [partitionTermPoly_eq_sum_filter, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hne : (σ : ι → ι) ≠ f := fun h ↦ hf (h ▸ σ.bijective)
  rw [MvPolynomial.coeff_smul, coeff_edgeMonomial_eq_ite,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne), smul_zero]

/-- Non-bijective functions have zero coefficient in `partitionTermPoly ℤ S`. -/
theorem coeff_partitionTermPoly_of_not_bijective [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {f : ι → ι} (hf : ¬ Function.Bijective f) :
    (partitionTermPoly ℤ S).coeff (edgeExponent f) = 0 :=
  coeff_partitionTermPoly_of_not_bijective_ring ℤ S hf

/-- Coefficient of the edge monomial of a permutation `σ` in `partitionTermPoly ℤ S`. -/
theorem coeff_partitionTermPoly_perm [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (σ : Equiv.Perm ι) :
    (partitionTermPoly ℤ S).coeff (edgeExponent (σ : ι → ι)) =
      if ∀ x ∈ S, σ x ∈ S then
        (-1 : ℤ) ^ (#(S.image
          (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι))))
      else 0 := by
  rw [partitionTermPoly_eq_sum_filter, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_smul, coeff_edgeMonomial_eq_ite, Equiv.coe_fn_injective.eq_iff,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end SplittingAndCoeffs

/-! ### Alternating Binomial Cancellation -/

section AlternatingCancellation

variable {ι : Type*}

private lemma mem_powerset_erase_iff_image [Fintype ι] [DecidableEq ι]
    (v₀ : ι) (σ : Equiv.Perm ι) (S : Finset ι) (hS : ∀ x ∈ S, σ x ∈ S) :
    S ∈ (Finset.univ.erase v₀).powerset ↔
      S.image (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι)) ∈
        (Finset.univ.erase
          (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι) v₀)).powerset := by
  have hinv :
      ((Equiv.Perm.invariantFinsetEquivOrbitFinset σ).symm
        (Equiv.Perm.invariantFinsetEquivOrbitFinset σ ⟨S, hS⟩) : Finset ι) = S :=
    congrArg Subtype.val
      ((Equiv.Perm.invariantFinsetEquivOrbitFinset σ).symm_apply_apply ⟨S, hS⟩)
  have hmem :
      v₀ ∈ S ↔
        Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι) v₀ ∈
          S.image (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι)) := by
    conv_lhs => rw [← hinv]
    simp
  simp only [Finset.mem_powerset, Finset.subset_erase, Finset.subset_univ, true_and, hmem]

/-- Summing the coefficient of `M_σ` across all subsets `S ⊆ Finset.univ.erase v₀` leaves `1`
for spanning cycles and `0` otherwise. -/
theorem sum_coeff_partitionTermPoly_perm [Fintype ι] [DecidableEq ι]
    (v₀ : ι) (σ : Equiv.Perm ι) :
    ∑ S ∈ (Finset.univ.erase v₀).powerset,
      (partitionTermPoly ℤ S).coeff (edgeExponent (σ : ι → ι)) =
      if σ.IsSpanningCycle then (1 : ℤ) else 0 := by
  let Q := MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι
  let mk : ι → Q := Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι)
  simp_rw [coeff_partitionTermPoly_perm]
  rw [← Finset.sum_filter]
  have hbij :
      ∑ S ∈ (Finset.univ.erase v₀).powerset with (∀ x ∈ S, σ x ∈ S),
          (-1 : ℤ) ^ #(S.image mk) =
        ∑ U ∈ (Finset.univ.erase (mk v₀)).powerset, (-1 : ℤ) ^ #U := by
    refine Finset.sum_bij (fun S _ ↦ S.image mk) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, hSinv⟩
      exact (mem_powerset_erase_iff_image v₀ σ S hSinv).mp hSp
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      exact congrArg Subtype.val
        ((Equiv.Perm.invariantFinsetEquivOrbitFinset σ).injective
          (a₁ := ⟨S₁, h1⟩) (a₂ := ⟨S₂, h2⟩) heq)
    · intro U hU
      let Ssub := (Equiv.Perm.invariantFinsetEquivOrbitFinset σ).symm U
      have himg : Ssub.1.image mk = U :=
        (Equiv.Perm.invariantFinsetEquivOrbitFinset σ).apply_symm_apply U
      have hSp : Ssub.1 ∈ (Finset.univ.erase v₀).powerset :=
        (mem_powerset_erase_iff_image v₀ σ Ssub.1 Ssub.2).mpr (himg ▸ hU)
      exact ⟨Ssub.1, Finset.mem_filter.mpr ⟨hSp, Ssub.2⟩, himg⟩
  rw [hbij, Finset.sum_powerset_apply_card (fun t ↦ (-1 : ℤ) ^ t)]
  have hsum_alt :
      ∑ t ∈ Finset.range (#(Finset.univ.erase (mk v₀)) + 1),
          (#(Finset.univ.erase (mk v₀))).choose t • (-1 : ℤ) ^ t =
        if #(Finset.univ.erase (mk v₀)) = 0 then (1 : ℤ) else 0 := by
    simp_rw [nsmul_eq_mul, mul_comm _ ((-1 : ℤ) ^ _)]
    exact Int.alternating_sum_range_choose
  rw [hsum_alt]
  have hzero_iff : #(Finset.univ.erase (mk v₀)) = 0 ↔ σ.IsSpanningCycle := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Equiv.Perm.isSpanningCycle_iff_card_orbitQuotient_eq_one σ]
    have hpos : 0 < Fintype.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι) :=
      Fintype.card_pos_iff.mpr ⟨mk v₀⟩
    change Fintype.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι) - 1 = 0 ↔ _
    omega
  simp only [hzero_iff]

end AlternatingCancellation

/-! ### Polynomial and Matrix Hamiltonian Cycle Identities -/

section MainIdentities

variable {ι R : Type*}

/-- Polynomial identity equating the symbolic listing of spanning cycles to the sum of
`partitionTermPoly ℤ S` over all subsets `S ⊆ Finset.univ.erase v₀`. -/
theorem symbolicListingPoly_hamCycleSet_eq_sum_partitionTermPoly
    [Fintype ι] [DecidableEq ι] (v₀ : ι) :
    symbolicListingPoly ℤ ((hamCycleSet ι).image (fun σ : Equiv.Perm ι ↦ (σ : ι → ι))) =
      ∑ S ∈ (Finset.univ.erase v₀).powerset, partitionTermPoly ℤ S := by
  ext e
  rw [symbolicListingPoly_def, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  by_cases he : ∃ f : ι → ι, edgeExponent f = e
  · obtain ⟨f, rfl⟩ := he
    by_cases hf : Function.Bijective f
    · let σ : Equiv.Perm ι := Equiv.ofBijective f hf
      have hσf : (σ : ι → ι) = f := rfl
      rw [← hσf, sum_coeff_partitionTermPoly_perm v₀ σ, Finset.sum_image]
      · simp_rw [coeff_edgeMonomial_eq_ite, Equiv.coe_fn_injective.eq_iff]
        rw [Finset.sum_ite_eq']
        simp only [mem_hamCycleSet_iff]
      · intro τ₁ _ τ₂ _ h
        exact Equiv.coe_fn_injective h
    · have hlhs :
          ∑ g ∈ (hamCycleSet ι).image (fun σ : Equiv.Perm ι ↦ (σ : ι → ι)),
              (edgeMonomial ℤ g).coeff (edgeExponent f) = 0 := by
        refine Finset.sum_eq_zero fun g hg ↦ ?_
        obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hg
        have hne : (σ : ι → ι) ≠ f := fun h ↦ hf (h ▸ σ.bijective)
        rw [coeff_edgeMonomial_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      have hrhs :
          ∑ S ∈ (Finset.univ.erase v₀).powerset,
              (partitionTermPoly ℤ S).coeff (edgeExponent f) = 0 :=
        Finset.sum_eq_zero fun S _ ↦ coeff_partitionTermPoly_of_not_bijective S hf
      rw [hlhs, hrhs]
  · push Not at he
    have hlhs :
        ∑ g ∈ (hamCycleSet ι).image (fun σ : Equiv.Perm ι ↦ (σ : ι → ι)),
            (edgeMonomial ℤ g).coeff e = 0 := by
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      rw [edgeMonomial_eq_monomial, MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (he g))]
    have hrhs :
        ∑ S ∈ (Finset.univ.erase v₀).powerset, (partitionTermPoly ℤ S).coeff e = 0 :=
      Finset.sum_eq_zero fun S _ ↦ coeff_partitionTermPoly_of_notMem_range ℤ S he
    rw [hlhs, hrhs]

/-- Polynomial identity over any commutative ring `R`, obtained by mapping coefficients along
`Int.castRingHom R`. -/
theorem symbolicListingPoly_hamCycleSet_eq_sum_partitionTermPoly_ring
    (R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R] (v₀ : ι) :
    symbolicListingPoly R ((hamCycleSet ι).image (fun σ : Equiv.Perm ι ↦ (σ : ι → ι))) =
      ∑ S ∈ (Finset.univ.erase v₀).powerset, partitionTermPoly R S := by
  have h := congrArg (MvPolynomial.map (Int.castRingHom R))
    (symbolicListingPoly_hamCycleSet_eq_sum_partitionTermPoly v₀)
  simpa [map_symbolicListingPoly, map_sum, map_partitionTermPoly] using h

/-- **Hamiltonian cycle identity** (combinatorial proof): for every finite vertex type `ι`,
distinguished vertex `v₀ : ι`, commutative ring `R`, and matrix `A : Matrix ι ι R`,
`A.cyclicSum` equals the inclusion-exclusion sum over `S ⊆ Finset.univ.erase v₀`. -/
theorem hamCycleIdentity_combinatorial [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (v₀ : ι) :
    A.cyclicSum =
      ∑ S ∈ (Finset.univ.erase v₀).powerset,
        (-A).principalMinor S *
          (A.submatrix (Subtype.val : ↥(Sᶜ : Finset ι) → ι) Subtype.val).permanent := by
  have h := congrArg (MvPolynomial.eval fun p : ι × ι ↦ A p.1 p.2)
    (symbolicListingPoly_hamCycleSet_eq_sum_partitionTermPoly_ring R v₀)
  rw [eval_symbolicListingPoly, ← cyclicSum_eq_symbolicListing, map_sum] at h
  simpa [eval_partitionTermPoly, partitionTerm_def] using h

/-- Specialization of the Hamiltonian cycle identity to `Fin n` with `1 ≤ n` and distinguished
vertex `n - 1`. -/
theorem hamCycleIdentity_fin {n : ℕ} (hn : 1 ≤ n) [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    A.cyclicSum =
      ∑ S ∈ (Finset.univ.erase ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).powerset,
        (-A).principalMinor S *
          (A.submatrix (Subtype.val : ↥(Sᶜ : Finset (Fin n)) → Fin n) Subtype.val).permanent :=
  hamCycleIdentity_combinatorial A ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

/-- Boundary evaluation on `Fin 0` illustrating why a distinguished vertex (`1 ≤ n`) is needed in
the Hamiltonian cycle identity: for any `0 × 0` integer matrix `A`, `A.cyclicSum = 0` whereas the
full powerset sum over `Fin 0` equals `1`. -/
theorem hamCycleIdentity_fin_zero (A : Matrix (Fin 0) (Fin 0) ℤ) :
    A.cyclicSum = 0 ∧
      ∑ S : Finset (Fin 0),
        (-A).principalMinor S *
          (A.submatrix (Subtype.val : ↥(Sᶜ : Finset (Fin 0)) → Fin 0) Subtype.val).permanent =
        1 := by
  constructor
  · rw [Matrix.cyclicSum_def]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    exact absurd ((Equiv.Perm.isSpanningCycle_def σ).mp (Finset.mem_filter.mp hσ).2).1
      (not_nonempty_iff.mpr inferInstance)
  · have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
    rw [huniv, Finset.sum_singleton, Matrix.principalMinor_empty, one_mul]
    exact Matrix.permanent_isEmpty

end MainIdentities

end Papers.arxiv_2510_02473
