module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Altaf Alshuhail, Rowena Alma Betty, Lucky
   Galvez, "Duality of Codes over Non-unital Rings of Order Six", arXiv:2502.18069 (v1),
   https://arxiv.org/abs/2502.18069. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18069.ClassificationH23
import TauCeti.InformationTheory.Coding.Duality

/-!
# Double-Coset Classification Theory for Codes over $H_{32}$

This module formalizes the $H_{32}$ double-coset classification theory of Section 6 and Section
6.2 of Altaf Alshuhail, Rowena Alma Betty, and Lucky Galvez,
*Duality of Codes over Non-unital Rings of Order Six* (`arXiv:2502.18069v1`), under standard Lean
axioms.

We define the left coordinate-permutation action `H32Code.permAct`, permutation equivalence
`H32Code.IsPermutationEquivalent`, and canonical component-preserving equivalence
`H32Code.equivH23`, prove the double-coset System of Distinct Representatives (SDR) theorem and its
disjoint-union classification corollary with explicit counting formulas, and establish the
boundary-dimension identifications for self-orthogonal $H_{32}$-codes.

## Main declarations

* `Papers.arxiv_2502_18069.H32Code.permAct`,
  `Papers.arxiv_2502_18069.H32Code.IsPermutationEquivalent`,
  `Papers.arxiv_2502_18069.H32Code.PermClasses`,
  `Papers.arxiv_2502_18069.H32Code.equivH23`,
  `Papers.arxiv_2502_18069.H32Code.permClassesEquivH23`: permutation action, equivalence,
  quotient classes, and component-preserving bijection onto `H23Code n`.
* `Papers.arxiv_2502_18069.H32Code.sdrSet`,
  `Papers.arxiv_2502_18069.H32Code.sdrSet_classification`,
  `Papers.arxiv_2502_18069.H32Code.unionSdrSet_classification`,
  `Papers.arxiv_2502_18069.H32Code.natCard_permClasses_eq_sum_doubleCoset`: double-coset SDR
  classification, disjoint-union decomposition, and counting formula.
* `Papers.arxiv_2502_18069.H32Code.isSelfOrthogonal_classification`,
  `Papers.arxiv_2502_18069.H32Code.isSelfOrthogonal_finrank_classification`,
  `Papers.arxiv_2502_18069.H32Code.isQSD_classification` (with matching `natCard_permClasses_*`
  formulas): Corollary 6.2 specializations for self-orthogonal, fixed-dimension, and QSD
  $H_{32}$-codes.
* `Papers.arxiv_2502_18069.H32Code.eq_fromParts_top_bot_of_finrank`,
  `Papers.arxiv_2502_18069.H32Code.permClassesEquivTernary_of_finrank_zero`,
  `Papers.arxiv_2502_18069.H32Code.permClassesEquivTernary_of_finrank_len`,
  `Papers.arxiv_2502_18069.H32Code.permClassesEquivBinary_of_finrank_zero`: boundary-dimension
  identifications for $(n, 0)$, $(0, k_b)$, $(n, k_b)$, and $(k_a, 0)$.

## Source correspondence

* Section 6 (`\label{Sec:Results}`, lines 738–792 and 905–911):
  * Theorem 6.1: `H32Code.isPermutationEquivalent_fromParts_permActLinear_iff`,
    `H32Code.sdrSet_classification`.
  * Corollary 6.2 & classification algorithm: `H32Code.unionSdrSet_classification`,
    `H32Code.isSelfOrthogonal_classification`, `H32Code.isSelfOrthogonal_finrank_classification`,
    `H32Code.isQSD_classification`, `H32Code.natCard_permClasses_eq_sum_doubleCoset`,
    `H32Code.natCard_permClasses_isSelfOrthogonal`,
    `H32Code.natCard_permClasses_isSelfOrthogonal_finrank`, `H32Code.natCard_permClasses_isQSD`.
  * Section 6.2 boundary dimensions: `H32Code.eq_fromParts_top_bot_of_finrank`,
    `H32Code.natCard_permClasses_len_zero`,
    `H32Code.permClassesEquivTernary_of_finrank_zero`,
    `H32Code.natCard_permClasses_zero_left`,
    `H32Code.permClassesEquivTernary_of_finrank_len`,
    `H32Code.natCard_permClasses_len_left`,
    `H32Code.permClassesEquivBinary_of_finrank_zero`,
    `H32Code.natCard_permClasses_zero_right`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_18069

/-! ### Permutation equivalence and double-coset classification of $H_{32}$-codes -/

namespace H32Code

variable {n : ℕ}

/-- Every space `H32Code n` of $H_{32}$-codes of length $n$ is finite. -/
instance instFinite : Finite (H32Code n) :=
  Finite.of_injective (fun C : H32Code n ↦ (C : Set (Fin n → H32))) SetLike.coe_injective

/-- Left coordinate-permutation action of $\sigma \in S_n$ on an $H_{32}$-code. -/
def permAct (σ : Equiv.Perm (Fin n)) (C : H32Code n) : H32Code n :=
  ofAddSubgroup (TauCeti.AdditiveCode.reindex C.toAddSubgroup σ.symm)

/-- Membership in `permAct σ C` means `u ∘ σ ∈ C`. -/
@[simp, grind =]
theorem mem_permAct {σ : Equiv.Perm (Fin n)} {C : H32Code n} {u : Fin n → H32} :
    u ∈ permAct σ C ↔ u ∘ σ ∈ C := by
  change u ∈ TauCeti.AdditiveCode.reindex C.toAddSubgroup σ.symm ↔ u ∘ σ ∈ C.toAddSubgroup
  rw [TauCeti.AdditiveCode.mem_reindex]; rfl

/-- The identity permutation fixes every $H_{32}$-code. -/
@[simp]
theorem permAct_one (C : H32Code n) : permAct 1 C = C :=
  toAddSubgroup_injective (TauCeti.AdditiveCode.reindex_refl C.toAddSubgroup)

/-- Left-action composition law on $H_{32}$-codes. -/
@[simp]
theorem permAct_permAct (π σ : Equiv.Perm (Fin n)) (C : H32Code n) :
    permAct π (permAct σ C) = permAct (π * σ) C :=
  toAddSubgroup_injective (TauCeti.AdditiveCode.reindex_reindex C.toAddSubgroup σ.symm π.symm)

/-- The binary part of `permAct σ C` is `permActLinear σ C.binaryPart`. -/
@[simp]
theorem binaryPart_permAct (σ : Equiv.Perm (Fin n)) (C : H32Code n) :
    (permAct σ C).binaryPart = permActLinear σ C.binaryPart := by ext x; simp [Function.comp_def]

/-- The ternary part of `permAct σ C` is `permActLinear σ C.ternaryPart`. -/
@[simp]
theorem ternaryPart_permAct (σ : Equiv.Perm (Fin n)) (C : H32Code n) :
    (permAct σ C).ternaryPart = permActLinear σ C.ternaryPart := by ext y; simp [Function.comp_def]

/-- Coordinate permutations act componentwise on `fromParts Ca Cb`. -/
@[simp]
theorem permAct_fromParts (σ : Equiv.Perm (Fin n)) (Ca : BinaryCode n) (Cb : TernaryCode n) :
    permAct σ (fromParts Ca Cb) = fromParts (permActLinear σ Ca) (permActLinear σ Cb) := by
  rw [← fromParts_binaryPart_ternaryPart (permAct σ (fromParts Ca Cb)),
    binaryPart_permAct, ternaryPart_permAct, binaryPart_fromParts, ternaryPart_fromParts]

/-- Two $H_{32}$-codes are permutation equivalent when their underlying additive codes are
permutation equivalent. -/
def IsPermutationEquivalent (C D : H32Code n) : Prop :=
  TauCeti.AdditiveCode.IsPermutationEquivalent C.toAddSubgroup D.toAddSubgroup

/-- Two $H_{32}$-codes are permutation equivalent iff some $\sigma \in S_n$ maps one to the other.
-/
theorem isPermutationEquivalent_iff_exists_permAct {C D : H32Code n} :
    IsPermutationEquivalent C D ↔ ∃ σ : Equiv.Perm (Fin n), permAct σ C = D := by
  rw [IsPermutationEquivalent, TauCeti.AdditiveCode.isPermutationEquivalent_iff]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e.symm, toAddSubgroup_injective (by simpa [permAct] using he)⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, by rw [← hσ]; rfl⟩⟩

/-- Two direct-sum $H_{32}$-codes are permutation equivalent iff a single permutation maps both
components simultaneously. -/
theorem isPermutationEquivalent_fromParts_iff {Ca₁ Ca₂ : BinaryCode n} {Cb₁ Cb₂ : TernaryCode n} :
    IsPermutationEquivalent (fromParts Ca₁ Cb₁) (fromParts Ca₂ Cb₂) ↔
      ∃ σ : Equiv.Perm (Fin n), permActLinear σ Ca₁ = Ca₂ ∧ permActLinear σ Cb₁ = Cb₂ := by
  rw [isPermutationEquivalent_iff_exists_permAct]; simp only [permAct_fromParts, fromParts_inj]

/-- Reflexivity of permutation equivalence on $H_{32}$-codes. -/
theorem IsPermutationEquivalent.refl (C : H32Code n) : IsPermutationEquivalent C C :=
  TauCeti.AdditiveCode.IsPermutationEquivalent.refl C.toAddSubgroup

/-- Symmetry of permutation equivalence on $H_{32}$-codes. -/
theorem IsPermutationEquivalent.symm {C D : H32Code n} (h : IsPermutationEquivalent C D) :
    IsPermutationEquivalent D C := TauCeti.AdditiveCode.IsPermutationEquivalent.symm h

/-- Transitivity of permutation equivalence on $H_{32}$-codes. -/
theorem IsPermutationEquivalent.trans {C D E : H32Code n} (h₁ : IsPermutationEquivalent C D)
    (h₂ : IsPermutationEquivalent D E) : IsPermutationEquivalent C E :=
  TauCeti.AdditiveCode.IsPermutationEquivalent.trans h₁ h₂

/-- Permutation equivalence of $H_{32}$-codes induces permutation equivalence of binary parts. -/
theorem IsPermutationEquivalent.binaryPart {C D : H32Code n} (h : IsPermutationEquivalent C D) :
    TauCeti.IsPermutationEquivalent C.binaryPart D.binaryPart := by
  obtain ⟨σ, rfl⟩ := isPermutationEquivalent_iff_exists_permAct.mp h
  exact isPermutationEquivalent_iff_exists_permActLinear.mpr ⟨σ, (binaryPart_permAct σ C).symm⟩

/-- Permutation equivalence of $H_{32}$-codes induces permutation equivalence of ternary parts. -/
theorem IsPermutationEquivalent.ternaryPart {C D : H32Code n} (h : IsPermutationEquivalent C D) :
    TauCeti.IsPermutationEquivalent C.ternaryPart D.ternaryPart := by
  obtain ⟨σ, rfl⟩ := isPermutationEquivalent_iff_exists_permAct.mp h
  exact isPermutationEquivalent_iff_exists_permActLinear.mpr ⟨σ, (ternaryPart_permAct σ C).symm⟩

/-- Permutation-equivalent $H_{32}$-codes have equal binary-part dimension. -/
theorem IsPermutationEquivalent.finrank_binaryPart_eq {C D : H32Code n}
    (h : IsPermutationEquivalent C D) :
    Module.finrank (ZMod 2) C.binaryPart = Module.finrank (ZMod 2) D.binaryPart :=
  h.binaryPart.finrank_eq

/-- Permutation-equivalent $H_{32}$-codes have equal ternary-part dimension. -/
theorem IsPermutationEquivalent.finrank_ternaryPart_eq {C D : H32Code n}
    (h : IsPermutationEquivalent C D) :
    Module.finrank (ZMod 3) C.ternaryPart = Module.finrank (ZMod 3) D.ternaryPart :=
  h.ternaryPart.finrank_eq

/-- Permutation equivalence preserves self-orthogonality of $H_{32}$-codes. -/
theorem IsPermutationEquivalent.isSelfOrthogonal_iff {C D : H32Code n}
    (h : IsPermutationEquivalent C D) : C.IsSelfOrthogonal ↔ D.IsSelfOrthogonal := by
  rw [H32Code.isSelfOrthogonal_iff, H32Code.isSelfOrthogonal_iff]
  exact h.ternaryPart.isSelfOrthogonal_iff

/-- Permutation equivalence preserves self-duality of $H_{32}$-codes. -/
theorem IsPermutationEquivalent.isSelfDual_iff {C D : H32Code n}
    (h : IsPermutationEquivalent C D) : C.IsSelfDual ↔ D.IsSelfDual := by
  obtain ⟨σ, rfl⟩ := isPermutationEquivalent_iff_exists_permAct.mp h
  rw [H32Code.isSelfDual_iff, H32Code.isSelfDual_iff, binaryPart_permAct, ternaryPart_permAct,
    isSelfDual_permActLinear_iff]
  have htop : permActLinear σ C.binaryPart = ⊤ ↔ C.binaryPart = ⊤ := by
    nth_rw 1 [← permActLinear_top (p := 2) σ]; exact permActLinear_inj σ
  rw [htop]

/-- Permutation equivalence preserves niceness of $H_{32}$-codes. -/
theorem IsPermutationEquivalent.isNice_iff {C D : H32Code n} (h : IsPermutationEquivalent C D) :
    C.IsNice ↔ D.IsNice := by
  obtain ⟨σ, rfl⟩ := isPermutationEquivalent_iff_exists_permAct.mp h
  rw [H32Code.isNice_iff, H32Code.isNice_iff, binaryPart_permAct]
  have hbot : permActLinear σ C.binaryPart = ⊥ ↔ C.binaryPart = ⊥ := by
    nth_rw 1 [← permActLinear_bot (p := 2) σ]; exact permActLinear_inj σ
  rw [hbot]

/-- Permutation equivalence preserves the QSD property of $H_{32}$-codes. -/
theorem IsPermutationEquivalent.isQSD_iff {C D : H32Code n} (h : IsPermutationEquivalent C D) :
    C.IsQSD ↔ D.IsQSD := by
  rw [H32Code.isQSD_iff, H32Code.isQSD_iff, h.ternaryPart.isSelfDual_iff, h.finrank_binaryPart_eq]

/-- Named setoid of permutation equivalence on `H32Code n`. -/
def permEquivSetoid (n : ℕ) : Setoid (H32Code n) where
  r := IsPermutationEquivalent
  iseqv := ⟨IsPermutationEquivalent.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Named setoid of permutation equivalence restricted to $H_{32}$-codes satisfying $P$. -/
def permEquivSubSetoid (P : H32Code n → Prop) : Setoid {C : H32Code n // P C} where
  r C D := IsPermutationEquivalent C.1 D.1
  iseqv := ⟨fun C ↦ IsPermutationEquivalent.refl C.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Permutation-equivalence classes of $H_{32}$-codes of length $n$ satisfying $P$. -/
abbrev PermClasses (P : H32Code n → Prop) := Quotient (permEquivSubSetoid P)

/-- Canonical component-preserving bijection between $H_{32}$-codes and $H_{23}$-codes of
length $n$. -/
def equivH23 : H32Code n ≃ H23Code n where
  toFun C := H23Code.fromParts C.binaryPart C.ternaryPart
  invFun C := fromParts C.binaryPart C.ternaryPart
  left_inv C := by simp
  right_inv C := by simp

private theorem equivH23_fromParts (Ca : BinaryCode n) (Cb : TernaryCode n) :
    equivH23 (fromParts Ca Cb) = H23Code.fromParts Ca Cb := by simp [equivH23]

/-- The binary part of `equivH23.symm C` is `C.binaryPart`. -/
@[simp]
theorem binaryPart_equivH23_symm (C : H23Code n) :
    (equivH23.symm C).binaryPart = C.binaryPart :=
  binaryPart_fromParts C.binaryPart C.ternaryPart

/-- The ternary part of `equivH23.symm C` is `C.ternaryPart`. -/
@[simp]
theorem ternaryPart_equivH23_symm (C : H23Code n) :
    (equivH23.symm C).ternaryPart = C.ternaryPart :=
  ternaryPart_fromParts C.binaryPart C.ternaryPart

/-- `equivH23` preserves and reflects permutation equivalence between $H_{32}$-codes and
$H_{23}$-codes. -/
theorem isPermutationEquivalent_equivH23_iff {C D : H32Code n} :
    H23Code.IsPermutationEquivalent (equivH23 C) (equivH23 D) ↔ IsPermutationEquivalent C D := by
  nth_rw 2 [← fromParts_binaryPart_ternaryPart C, ← fromParts_binaryPart_ternaryPart D]
  rw [equivH23, Equiv.coe_fn_mk, H23Code.isPermutationEquivalent_fromParts_iff,
    isPermutationEquivalent_fromParts_iff]

/-- Induced equivalence between permutation-class spaces of $H_{32}$-codes and $H_{23}$-codes. -/
def permClassesEquivH23 (P : H32Code n → Prop) :
    PermClasses P ≃ H23Code.PermClasses (fun C ↦ P (equivH23.symm C)) where
  toFun := Quotient.lift (fun C ↦ Quotient.mk (H23Code.permEquivSubSetoid _)
      ⟨equivH23 C.1, by simpa using C.2⟩)
    fun _ _ h ↦ Quotient.sound (isPermutationEquivalent_equivH23_iff.mpr h)
  invFun := Quotient.lift (fun C ↦ Quotient.mk (permEquivSubSetoid P) ⟨equivH23.symm C.1, C.2⟩)
    fun _ _ h ↦ Quotient.sound (by
      change IsPermutationEquivalent (equivH23.symm _) (equivH23.symm _)
      rw [← isPermutationEquivalent_equivH23_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact h)
  left_inv q := Quotient.inductionOn q fun C ↦ Quotient.sound (by
    change IsPermutationEquivalent (equivH23.symm (equivH23 C.1)) C.1
    simp only [Equiv.symm_apply_apply]; exact IsPermutationEquivalent.refl _)
  right_inv q := Quotient.inductionOn q fun C ↦ Quotient.sound (by
    change H23Code.IsPermutationEquivalent (equivH23 (equivH23.symm C.1)) C.1
    simp only [Equiv.apply_symm_apply]; exact H23Code.IsPermutationEquivalent.refl _)

/-! #### Double-coset SDR family and classification for $H_{32}$-codes -/

/-- The family $S_{\mathcal{C}_a, \mathcal{C}_b} = \{a \mathcal{C}_a \oplus b \sigma(\mathcal{C}_b)
\mid \sigma \in R\}$ of $H_{32}$-codes indexed by $R \subseteq S_n$. -/
noncomputable def sdrSet (Ca : BinaryCode n) (Cb : TernaryCode n)
    (R : Set (Equiv.Perm (Fin n))) : Set (H32Code n) :=
  (fun σ ↦ fromParts Ca (permActLinear σ Cb)) '' R

/-- Membership in `H32Code.sdrSet Ca Cb R`. -/
@[simp, grind =]
theorem mem_sdrSet {Ca : BinaryCode n} {Cb : TernaryCode n} {R : Set (Equiv.Perm (Fin n))}
    {C : H32Code n} :
    C ∈ sdrSet Ca Cb R ↔ ∃ σ ∈ R, fromParts Ca (permActLinear σ Cb) = C := Iff.rfl

private theorem image_equivH23_sdrSet (Ca : BinaryCode n) (Cb : TernaryCode n)
    (R : Set (Equiv.Perm (Fin n))) : equivH23 '' sdrSet Ca Cb R = H23Code.sdrSet Ca Cb R := by
  ext C; simp only [Set.mem_image, mem_sdrSet, H23Code.mem_sdrSet]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩; exact ⟨σ, hσ, (equivH23_fromParts _ _).symm⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨fromParts Ca (permActLinear σ Cb), ⟨σ, hσ, rfl⟩, equivH23_fromParts _ _⟩

private theorem image_equivH23_unionSdrSet (La : Set (BinaryCode n)) (Lb : Set (TernaryCode n))
    (R : BinaryCode n → TernaryCode n → Set (Equiv.Perm (Fin n))) :
    equivH23 '' (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)) =
      ⋃ Ca ∈ La, ⋃ Cb ∈ Lb, H23Code.sdrSet Ca Cb (R Ca Cb) := by
  simp only [Set.image_iUnion, image_equivH23_sdrSet]

/-- Double-coset criterion for permutation equivalence of
$a \mathcal{C}_a \oplus b \sigma(\mathcal{C}_b)$ over $H_{32}$. -/
theorem isPermutationEquivalent_fromParts_permActLinear_iff (Ca : BinaryCode n)
    (Cb : TernaryCode n) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    IsPermutationEquivalent (fromParts Ca (permActLinear σ₁ Cb))
        (fromParts Ca (permActLinear σ₂ Cb)) ↔
      DoubleCoset.mk (permAut Ca) (permAut Cb) σ₁ =
        DoubleCoset.mk (permAut Ca) (permAut Cb) σ₂ := by
  rw [← isPermutationEquivalent_equivH23_iff, equivH23_fromParts, equivH23_fromParts]
  exact H23Code.isPermutationEquivalent_fromParts_permActLinear_iff Ca Cb σ₁ σ₂

/-- Double-coset SDR classification for $H_{32}$-codes with fixed component equivalence classes
$(\mathcal{C}_a, \mathcal{C}_b)$. -/
theorem sdrSet_classification (Ca : BinaryCode n) {Cb : TernaryCode n}
    (hCb : Cb.IsSelfOrthogonal) {R : Set (Equiv.Perm (Fin n))}
    (hR : IsDoubleCosetSDR (permAut Ca) (permAut Cb) R) :
    (∀ C ∈ sdrSet Ca Cb R, C.IsSelfOrthogonal) ∧
    (sdrSet Ca Cb R).Pairwise (fun C₁ C₂ ↦ ¬ IsPermutationEquivalent C₁ C₂) ∧
    Nat.card (sdrSet Ca Cb R) =
      Nat.card (DoubleCoset.Quotient (permAut Ca : Set (Equiv.Perm (Fin n))) (permAut Cb)) ∧
    ∀ C : H32Code n, TauCeti.IsPermutationEquivalent Ca C.binaryPart →
      TauCeti.IsPermutationEquivalent Cb C.ternaryPart →
      ∃! D ∈ sdrSet Ca Cb R, IsPermutationEquivalent C D := by
  have hpair : (sdrSet Ca Cb R).Pairwise fun C₁ C₂ ↦ ¬ IsPermutationEquivalent C₁ C₂ := by
    rintro _ ⟨σ₁, hσ₁, rfl⟩ _ ⟨σ₂, hσ₂, rfl⟩ hne heq
    rw [isPermutationEquivalent_fromParts_permActLinear_iff] at heq
    exact hne (congrArg (fun σ ↦ fromParts Ca (permActLinear σ Cb)) (hR.2.1 hσ₁ hσ₂ heq))
  have hcard : Nat.card (sdrSet Ca Cb R) =
      Nat.card (DoubleCoset.Quotient (permAut Ca : Set (Equiv.Perm (Fin n))) (permAut Cb)) := by
    have hinj : Set.InjOn (fun σ ↦ fromParts Ca (permActLinear σ Cb)) R := by
      intro σ₁ hσ₁ σ₂ hσ₂ hEq; dsimp only at hEq
      exact hR.2.1 hσ₁ hσ₂ ((isPermutationEquivalent_fromParts_permActLinear_iff Ca Cb σ₁ σ₂).mp
        (by rw [hEq]; exact IsPermutationEquivalent.refl _))
    rw [← hR.natCard_eq]; exact Nat.card_congr (hinj.bijOn_image.equiv).symm
  refine ⟨fun _ ⟨σ, _, hC⟩ ↦ hC ▸ isSelfOrthogonal_fromParts Ca
    ((isSelfOrthogonal_permActLinear_iff σ Cb).mpr hCb), hpair, hcard, fun C ha hb ↦ ?_⟩
  obtain ⟨α, hα⟩ := isPermutationEquivalent_iff_exists_permActLinear.mp ha
  obtain ⟨β, hβ⟩ := isPermutationEquivalent_iff_exists_permActLinear.mp hb
  obtain ⟨σ, hσR, hσq⟩ := hR.2.2 (Set.mem_univ (DoubleCoset.mk (permAut Ca) (permAut Cb) (α⁻¹ * β)))
  have hpe₁ : IsPermutationEquivalent C (fromParts Ca (permActLinear (α⁻¹ * β) Cb)) := by
    rw [← isPermutationEquivalent_equivH23_iff, equivH23_fromParts]
    exact H23Code.isPermutationEquivalent_fromParts_inv_mul (C := equivH23 C)
      (by simpa [equivH23] using hα) (by simpa [equivH23] using hβ)
  have hpe := hpe₁.trans
    ((isPermutationEquivalent_fromParts_permActLinear_iff Ca Cb (α⁻¹ * β) σ).mpr hσq.symm)
  refine ⟨fromParts Ca (permActLinear σ Cb), ⟨⟨σ, hσR, rfl⟩, hpe⟩, fun D ⟨hD, hCD⟩ ↦ ?_⟩
  by_contra hne; exact hpair hD ⟨σ, hσR, rfl⟩ hne (hCD.symm.trans hpe)

/-! #### Disjoint-union classification and counting formulas for $H_{32}$-codes -/

/-- General disjoint-union classification over representative sets $L_a, L_b$ and double-coset SDRs
for $H_{32}$-codes. -/
theorem unionSdrSet_classification {Pa : BinaryCode n → Prop} {Pb : TernaryCode n → Prop}
    (hPb : ∀ ⦃C D⦄, TauCeti.IsPermutationEquivalent C D → (Pb C ↔ Pb D))
    {La : Set (BinaryCode n)} {Lb : Set (TernaryCode n)}
    (hLa : IsPermRepSet Pa La) (hLb : IsPermRepSet Pb Lb)
    {R : BinaryCode n → TernaryCode n → Set (Equiv.Perm (Fin n))}
    (hR : ∀ Ca ∈ La, ∀ Cb ∈ Lb, IsDoubleCosetSDR (permAut Ca) (permAut Cb) (R Ca Cb)) :
    (Pairwise fun p₁ p₂ : ↥La × ↥Lb ↦
      Disjoint (sdrSet p₁.1.1 p₁.2.1 (R p₁.1.1 p₁.2.1))
        (sdrSet p₂.1.1 p₂.2.1 (R p₂.1.1 p₂.2.1))) ∧
    (∀ C ∈ (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)),
      Pa C.binaryPart ∧ Pb C.ternaryPart) ∧
    (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)).Pairwise
      (fun C₁ C₂ ↦ ¬ IsPermutationEquivalent C₁ C₂) ∧
    ∀ C : H32Code n, Pa C.binaryPart → Pb C.ternaryPart →
      ∃! D ∈ (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)), IsPermutationEquivalent C D := by
  obtain ⟨hdisj, hmem, hpair, huniq⟩ := H23Code.unionSdrSet_classification hPb hLa hLb hR
  refine ⟨fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ Set.disjoint_left.mp (hdisj hne)
      (image_equivH23_sdrSet _ _ _ ▸ Set.mem_image_of_mem equivH23 h₁)
      (image_equivH23_sdrSet _ _ _ ▸ Set.mem_image_of_mem equivH23 h₂),
    fun C hC ↦ by
      have := hmem (equivH23 C)
        (image_equivH23_unionSdrSet La Lb R ▸ Set.mem_image_of_mem equivH23 hC)
      simpa [equivH23] using this,
    fun C₁ h₁ C₂ h₂ hne heq ↦ hpair
      (image_equivH23_unionSdrSet La Lb R ▸ Set.mem_image_of_mem equivH23 h₁)
      (image_equivH23_unionSdrSet La Lb R ▸ Set.mem_image_of_mem equivH23 h₂)
      (fun hEq ↦ hne (equivH23.injective hEq)) (isPermutationEquivalent_equivH23_iff.mpr heq),
    fun C hCa hCb ↦ ?_⟩
  obtain ⟨D₀, ⟨hD₀, hCD₀⟩, huniq'⟩ := huniq (equivH23 C) (by simpa [equivH23] using hCa)
    (by simpa [equivH23] using hCb)
  rw [← image_equivH23_unionSdrSet] at hD₀; obtain ⟨D, hDU, rfl⟩ := hD₀
  refine ⟨D, ⟨hDU, isPermutationEquivalent_equivH23_iff.mp hCD₀⟩, fun D' ⟨hD'U, hCD'⟩ ↦ ?_⟩
  exact equivH23.injective (huniq' (equivH23 D')
    ⟨image_equivH23_unionSdrSet La Lb R ▸ Set.mem_image_of_mem equivH23 hD'U,
      isPermutationEquivalent_equivH23_iff.mpr hCD'⟩)

/-- Double-coset counting formula for permutation-equivalence classes of $H_{32}$-codes. -/
theorem natCard_permClasses_eq_sum_doubleCoset {Pa : BinaryCode n → Prop}
    {Pb : TernaryCode n → Prop}
    (hPb : ∀ ⦃C D⦄, TauCeti.IsPermutationEquivalent C D → (Pb C ↔ Pb D))
    {La : Set (BinaryCode n)} {Lb : Set (TernaryCode n)} [Fintype La] [Fintype Lb]
    (hLa : IsPermRepSet Pa La) (hLb : IsPermRepSet Pb Lb) :
    Nat.card (PermClasses fun C : H32Code n ↦ Pa C.binaryPart ∧ Pb C.ternaryPart) =
      ∑ Ca : La, ∑ Cb : Lb,
        Nat.card (DoubleCoset.Quotient
          (permAut Ca.1 : Set (Equiv.Perm (Fin n))) (permAut Cb.1)) := by
  have heq : PermClasses (fun C : H32Code n ↦ Pa C.binaryPart ∧ Pb C.ternaryPart) ≃
      H23Code.PermClasses (fun C : H23Code n ↦ Pa C.binaryPart ∧ Pb C.ternaryPart) :=
    (permClassesEquivH23 _).trans (H23Code.permClassesCongr fun C ↦ by simp [equivH23])
  rw [Nat.card_congr heq]
  exact H23Code.natCard_permClasses_eq_sum_doubleCoset hPb hLa hLb

/-- Disjoint-union classification of all self-orthogonal $H_{32}$-codes of length $n$. -/
theorem isSelfOrthogonal_classification {La : Set (BinaryCode n)} {Lb : Set (TernaryCode n)}
    (hLa : IsPermRepSet (fun _ : BinaryCode n ↦ True) La)
    (hLb : IsPermRepSet Submodule.IsSelfOrthogonal Lb)
    {R : BinaryCode n → TernaryCode n → Set (Equiv.Perm (Fin n))}
    (hR : ∀ Ca ∈ La, ∀ Cb ∈ Lb, IsDoubleCosetSDR (permAut Ca) (permAut Cb) (R Ca Cb)) :
    (Pairwise fun p₁ p₂ : ↥La × ↥Lb ↦
      Disjoint (sdrSet p₁.1.1 p₁.2.1 (R p₁.1.1 p₁.2.1))
        (sdrSet p₂.1.1 p₂.2.1 (R p₂.1.1 p₂.2.1))) ∧
    (∀ C ∈ (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)), C.IsSelfOrthogonal) ∧
    (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)).Pairwise
      (fun C₁ C₂ ↦ ¬ IsPermutationEquivalent C₁ C₂) ∧
    ∀ C : H32Code n, C.IsSelfOrthogonal →
      ∃! D ∈ (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)), IsPermutationEquivalent C D := by
  obtain ⟨hdisj, hmem, hpair, huniq⟩ :=
    unionSdrSet_classification (fun _ _ h ↦ h.isSelfOrthogonal_iff) hLa hLb hR
  exact ⟨hdisj, fun C hC ↦ (isSelfOrthogonal_iff C).mpr (hmem C hC).2, hpair,
    fun C hC ↦ huniq C trivial ((isSelfOrthogonal_iff C).mp hC)⟩

/-- Counting formula for all permutation-equivalence classes of self-orthogonal $H_{32}$-codes. -/
theorem natCard_permClasses_isSelfOrthogonal {La : Set (BinaryCode n)} {Lb : Set (TernaryCode n)}
    [Fintype La] [Fintype Lb]
    (hLa : IsPermRepSet (fun _ : BinaryCode n ↦ True) La)
    (hLb : IsPermRepSet Submodule.IsSelfOrthogonal Lb) :
    Nat.card (PermClasses fun C : H32Code n ↦ C.IsSelfOrthogonal) =
      ∑ Ca : La, ∑ Cb : Lb,
        Nat.card (DoubleCoset.Quotient
          (permAut Ca.1 : Set (Equiv.Perm (Fin n))) (permAut Cb.1)) := by
  have heq : PermClasses (fun C : H32Code n ↦ C.IsSelfOrthogonal) ≃
      H23Code.PermClasses (fun C : H23Code n ↦ True ∧ C.ternaryPart.IsSelfOrthogonal) :=
    (permClassesEquivH23 _).trans (H23Code.permClassesCongr fun C ↦ by
      rw [isSelfOrthogonal_iff]; simp [equivH23])
  rw [Nat.card_congr heq]
  exact H23Code.natCard_permClasses_eq_sum_doubleCoset (fun _ _ h ↦ h.isSelfOrthogonal_iff) hLa hLb

/-- Classification of self-orthogonal $H_{32}$-codes of fixed component dimensions $(k_a, k_b)$. -/
theorem isSelfOrthogonal_finrank_classification (ka kb : ℕ) {La : Set (BinaryCode n)}
    {Lb : Set (TernaryCode n)}
    (hLa : IsPermRepSet (fun Ca : BinaryCode n ↦ Module.finrank (ZMod 2) Ca = ka) La)
    (hLb : IsPermRepSet (fun Cb : TernaryCode n ↦
      Cb.IsSelfOrthogonal ∧ Module.finrank (ZMod 3) Cb = kb) Lb)
    {R : BinaryCode n → TernaryCode n → Set (Equiv.Perm (Fin n))}
    (hR : ∀ Ca ∈ La, ∀ Cb ∈ Lb, IsDoubleCosetSDR (permAut Ca) (permAut Cb) (R Ca Cb)) :
    (Pairwise fun p₁ p₂ : ↥La × ↥Lb ↦
      Disjoint (sdrSet p₁.1.1 p₁.2.1 (R p₁.1.1 p₁.2.1))
        (sdrSet p₂.1.1 p₂.2.1 (R p₂.1.1 p₂.2.1))) ∧
    (∀ C ∈ (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)),
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = ka ∧
      Module.finrank (ZMod 3) C.ternaryPart = kb) ∧
    (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)).Pairwise
      (fun C₁ C₂ ↦ ¬ IsPermutationEquivalent C₁ C₂) ∧
    ∀ C : H32Code n, C.IsSelfOrthogonal →
      Module.finrank (ZMod 2) C.binaryPart = ka → Module.finrank (ZMod 3) C.ternaryPart = kb →
      ∃! D ∈ (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)), IsPermutationEquivalent C D := by
  obtain ⟨hdisj, hmem, hpair, huniq⟩ := unionSdrSet_classification
    (fun _ _ h ↦ and_congr h.isSelfOrthogonal_iff (by rw [h.finrank_eq])) hLa hLb hR
  exact ⟨hdisj,
    fun C hC ↦ ⟨(isSelfOrthogonal_iff C).mpr (hmem C hC).2.1, (hmem C hC).1, (hmem C hC).2.2⟩,
    hpair, fun C hso hka hkb ↦ huniq C hka ⟨(isSelfOrthogonal_iff C).mp hso, hkb⟩⟩

/-- Counting formula for self-orthogonal $H_{32}$-codes of fixed dimensions $(k_a, k_b)$. -/
theorem natCard_permClasses_isSelfOrthogonal_finrank (ka kb : ℕ) {La : Set (BinaryCode n)}
    {Lb : Set (TernaryCode n)} [Fintype La] [Fintype Lb]
    (hLa : IsPermRepSet (fun Ca : BinaryCode n ↦ Module.finrank (ZMod 2) Ca = ka) La)
    (hLb : IsPermRepSet (fun Cb : TernaryCode n ↦
      Cb.IsSelfOrthogonal ∧ Module.finrank (ZMod 3) Cb = kb) Lb) :
    Nat.card (PermClasses fun C : H32Code n ↦
        C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = ka ∧
        Module.finrank (ZMod 3) C.ternaryPart = kb) =
      ∑ Ca : La, ∑ Cb : Lb,
        Nat.card (DoubleCoset.Quotient
          (permAut Ca.1 : Set (Equiv.Perm (Fin n))) (permAut Cb.1)) := by
  have heq : PermClasses (fun C : H32Code n ↦ C.IsSelfOrthogonal ∧
      Module.finrank (ZMod 2) C.binaryPart = ka ∧ Module.finrank (ZMod 3) C.ternaryPart = kb) ≃
      H23Code.PermClasses (fun C : H23Code n ↦ Module.finrank (ZMod 2) C.binaryPart = ka ∧
        (C.ternaryPart.IsSelfOrthogonal ∧ Module.finrank (ZMod 3) C.ternaryPart = kb)) :=
    (permClassesEquivH23 _).trans (H23Code.permClassesCongr fun C ↦ by
      rw [isSelfOrthogonal_iff, binaryPart_equivH23_symm, ternaryPart_equivH23_symm]
      tauto)
  rw [Nat.card_congr heq]
  exact H23Code.natCard_permClasses_eq_sum_doubleCoset
    (fun _ _ h ↦ and_congr h.isSelfOrthogonal_iff (by rw [h.finrank_eq])) hLa hLb

/-- Classification of QSD $H_{32}$-codes of length $n$. -/
theorem isQSD_classification {La : Set (BinaryCode n)} {Lb : Set (TernaryCode n)}
    (hLa : IsPermRepSet (fun Ca : BinaryCode n ↦ Module.finrank (ZMod 2) Ca = n / 2) La)
    (hLb : IsPermRepSet Submodule.IsSelfDual Lb)
    {R : BinaryCode n → TernaryCode n → Set (Equiv.Perm (Fin n))}
    (hR : ∀ Ca ∈ La, ∀ Cb ∈ Lb, IsDoubleCosetSDR (permAut Ca) (permAut Cb) (R Ca Cb)) :
    (Pairwise fun p₁ p₂ : ↥La × ↥Lb ↦
      Disjoint (sdrSet p₁.1.1 p₁.2.1 (R p₁.1.1 p₁.2.1))
        (sdrSet p₂.1.1 p₂.2.1 (R p₂.1.1 p₂.2.1))) ∧
    (∀ C ∈ (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)), C.IsQSD) ∧
    (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)).Pairwise
      (fun C₁ C₂ ↦ ¬ IsPermutationEquivalent C₁ C₂) ∧
    ∀ C : H32Code n, C.IsQSD →
      ∃! D ∈ (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)), IsPermutationEquivalent C D := by
  obtain ⟨hdisj, hmem, hpair, huniq⟩ :=
    unionSdrSet_classification (fun _ _ h ↦ h.isSelfDual_iff) hLa hLb hR
  exact ⟨hdisj, fun C hC ↦ (isQSD_iff C).mpr (hmem C hC), hpair,
    fun C hC ↦ huniq C ((isQSD_iff C).mp hC).1 ((isQSD_iff C).mp hC).2⟩

/-- Counting formula for permutation-equivalence classes of QSD $H_{32}$-codes of length $n$. -/
theorem natCard_permClasses_isQSD {La : Set (BinaryCode n)} {Lb : Set (TernaryCode n)}
    [Fintype La] [Fintype Lb]
    (hLa : IsPermRepSet (fun Ca : BinaryCode n ↦ Module.finrank (ZMod 2) Ca = n / 2) La)
    (hLb : IsPermRepSet Submodule.IsSelfDual Lb) :
    Nat.card (PermClasses fun C : H32Code n ↦ C.IsQSD) =
      ∑ Ca : La, ∑ Cb : Lb,
        Nat.card (DoubleCoset.Quotient
          (permAut Ca.1 : Set (Equiv.Perm (Fin n))) (permAut Cb.1)) := by
  have heq : PermClasses (fun C : H32Code n ↦ C.IsQSD) ≃
      H23Code.PermClasses (fun C : H23Code n ↦
        Module.finrank (ZMod 2) C.binaryPart = n / 2 ∧ C.ternaryPart.IsSelfDual) :=
    (permClassesEquivH23 _).trans (H23Code.permClassesCongr fun C ↦ by
      rw [isQSD_iff, binaryPart_equivH23_symm, ternaryPart_equivH23_symm])
  rw [Nat.card_congr heq]
  exact H23Code.natCard_permClasses_eq_sum_doubleCoset (fun _ _ h ↦ h.isSelfDual_iff) hLa hLb

/-! #### Boundary-dimension classification claims for $H_{32}$-codes -/

/-- Any $H_{32}$-code of length $n$ with component dimensions $(n, 0)$ equals $a \mathbb{F}_2^n$. -/
theorem eq_fromParts_top_bot_of_finrank (C : H32Code n)
    (ha : Module.finrank (ZMod 2) C.binaryPart = n)
    (hb : Module.finrank (ZMod 3) C.ternaryPart = 0) : C = fromParts ⊤ ⊥ := by
  rw [← fromParts_binaryPart_ternaryPart C, finrank_eq_len_iff_eq_top.mp ha,
    Submodule.finrank_eq_zero.mp hb]

/-- There is a unique permutation-equivalence class of self-orthogonal $H_{32}$-codes of
dimensions $(n, 0)$. -/
theorem natCard_permClasses_len_zero :
    Nat.card (PermClasses fun C : H32Code n ↦
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = n ∧
      Module.finrank (ZMod 3) C.ternaryPart = 0) = 1 := by
  have : Nonempty (PermClasses fun C : H32Code n ↦
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = n ∧
      Module.finrank (ZMod 3) C.ternaryPart = 0) :=
    ⟨Quotient.mk _ ⟨fromParts ⊤ ⊥, isSelfOrthogonal_fromParts ⊤ Submodule.isSelfOrthogonal_bot,
      by rw [binaryPart_fromParts]; exact finrank_eq_len_iff_eq_top.mpr rfl,
      by rw [ternaryPart_fromParts]; exact finrank_bot _ _⟩⟩
  have : Subsingleton (PermClasses fun C : H32Code n ↦
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = n ∧
      Module.finrank (ZMod 3) C.ternaryPart = 0) :=
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun C₁ C₂ ↦ Quotient.sound (by
      change IsPermutationEquivalent C₁.1 C₂.1
      rw [eq_fromParts_top_bot_of_finrank C₁.1 C₁.2.2.1 C₁.2.2.2,
        eq_fromParts_top_bot_of_finrank C₂.1 C₂.2.2.1 C₂.2.2.2]
      exact IsPermutationEquivalent.refl _)⟩
  exact Nat.card_unique

/-- Explicit bijection between permutation-equivalence classes of self-orthogonal $H_{32}$-codes
with dimensions $(0, k_b)$ and ternary self-orthogonal $[n, k_b]$-codes. -/
def permClassesEquivTernary_of_finrank_zero (kb : ℕ) :
    PermClasses (fun C : H32Code n ↦
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = 0 ∧
      Module.finrank (ZMod 3) C.ternaryPart = kb) ≃
    LinearPermClasses (fun Cb : TernaryCode n ↦
      Cb.IsSelfOrthogonal ∧ Module.finrank (ZMod 3) Cb = kb) :=
  (permClassesEquivH23 _).trans
    (H23Code.permClassesEquivTernaryOfFixed (Ca₀ := ⊥) (fun σ ↦ permActLinear_bot σ) fun C ↦ by
      rw [isSelfOrthogonal_iff, binaryPart_equivH23_symm, ternaryPart_equivH23_symm,
        Submodule.finrank_eq_zero]
      tauto)

/-- Cardinality equality for self-orthogonal $H_{32}$-codes of dimensions $(0, k_b)$. -/
theorem natCard_permClasses_zero_left (kb : ℕ) :
    Nat.card (PermClasses fun C : H32Code n ↦
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = 0 ∧
      Module.finrank (ZMod 3) C.ternaryPart = kb) =
    Nat.card (LinearPermClasses fun Cb : TernaryCode n ↦
      Cb.IsSelfOrthogonal ∧ Module.finrank (ZMod 3) Cb = kb) :=
  Nat.card_congr (permClassesEquivTernary_of_finrank_zero kb)

/-- Explicit bijection between permutation-equivalence classes of self-orthogonal $H_{32}$-codes
with dimensions $(n, k_b)$ and ternary self-orthogonal $[n, k_b]$-codes. -/
def permClassesEquivTernary_of_finrank_len (kb : ℕ) :
    PermClasses (fun C : H32Code n ↦
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = n ∧
      Module.finrank (ZMod 3) C.ternaryPart = kb) ≃
    LinearPermClasses (fun Cb : TernaryCode n ↦
      Cb.IsSelfOrthogonal ∧ Module.finrank (ZMod 3) Cb = kb) :=
  (permClassesEquivH23 _).trans
    (H23Code.permClassesEquivTernaryOfFixed (Ca₀ := ⊤) (fun σ ↦ permActLinear_top σ) fun C ↦ by
      rw [isSelfOrthogonal_iff, binaryPart_equivH23_symm, ternaryPart_equivH23_symm,
        finrank_eq_len_iff_eq_top]
      tauto)

/-- Cardinality equality for self-orthogonal $H_{32}$-codes of dimensions $(n, k_b)$. -/
theorem natCard_permClasses_len_left (kb : ℕ) :
    Nat.card (PermClasses fun C : H32Code n ↦
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = n ∧
      Module.finrank (ZMod 3) C.ternaryPart = kb) =
    Nat.card (LinearPermClasses fun Cb : TernaryCode n ↦
      Cb.IsSelfOrthogonal ∧ Module.finrank (ZMod 3) Cb = kb) :=
  Nat.card_congr (permClassesEquivTernary_of_finrank_len kb)

/-- Explicit bijection between permutation-equivalence classes of self-orthogonal $H_{32}$-codes
with dimensions $(k_a, 0)$ and binary $[n, k_a]$-codes. -/
def permClassesEquivBinary_of_finrank_zero (ka : ℕ) :
    PermClasses (fun C : H32Code n ↦
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = ka ∧
      Module.finrank (ZMod 3) C.ternaryPart = 0) ≃
    LinearPermClasses (fun Ca : BinaryCode n ↦ Module.finrank (ZMod 2) Ca = ka) :=
  (permClassesEquivH23 _).trans
    (H23Code.permClassesEquivBinaryOfFixed (Cb₀ := ⊥) (fun σ ↦ permActLinear_bot σ) fun C ↦ by
      rw [isSelfOrthogonal_iff, binaryPart_equivH23_symm, ternaryPart_equivH23_symm,
        Submodule.finrank_eq_zero]
      exact ⟨fun ⟨_, ha, hb⟩ ↦ ⟨ha, hb⟩,
        fun ⟨ha, hb⟩ ↦ ⟨hb ▸ Submodule.isSelfOrthogonal_bot, ha, hb⟩⟩)

/-- Cardinality equality for self-orthogonal $H_{32}$-codes of dimensions $(k_a, 0)$. -/
theorem natCard_permClasses_zero_right (ka : ℕ) :
    Nat.card (PermClasses fun C : H32Code n ↦
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = ka ∧
      Module.finrank (ZMod 3) C.ternaryPart = 0) =
    Nat.card (LinearPermClasses fun Ca : BinaryCode n ↦ Module.finrank (ZMod 2) Ca = ka) :=
  Nat.card_congr (permClassesEquivBinary_of_finrank_zero ka)

end H32Code

end Papers.arxiv_2502_18069
