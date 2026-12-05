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

public import Papers.arxiv_2502_18069.Classification
import TauCeti.InformationTheory.Coding.Duality

/-!
# Double-Coset Classification Theory for Codes over $H_{23}$

This module formalizes the $H_{23}$ double-coset classification theory of Section 6 and Section
6.1 of Altaf Alshuhail, Rowena Alma Betty, and Lucky Galvez,
*Duality of Codes over Non-unital Rings of Order Six* (`arXiv:2502.18069v1`), under standard Lean
axioms.

We define the left coordinate-permutation action `H23Code.permAct` and permutation equivalence
`H23Code.IsPermutationEquivalent` on $H_{23}$-codes, prove the double-coset System of Distinct
Representatives (SDR) theorem and its disjoint-union classification corollary with explicit counting
formulas, and establish the boundary-dimension identifications for self-orthogonal $H_{23}$-codes.

## Main declarations

* `Papers.arxiv_2502_18069.H23Code.permAct`,
  `Papers.arxiv_2502_18069.H23Code.IsPermutationEquivalent`,
  `Papers.arxiv_2502_18069.H23Code.PermClasses`: permutation action, equivalence, and quotient
  classes on `H23Code n`.
* `Papers.arxiv_2502_18069.H23Code.sdrSet`,
  `Papers.arxiv_2502_18069.H23Code.sdrSet_classification`,
  `Papers.arxiv_2502_18069.H23Code.unionSdrSet_classification`,
  `Papers.arxiv_2502_18069.H23Code.natCard_permClasses_eq_sum_doubleCoset`: double-coset SDR
  classification, disjoint-union decomposition, and counting formula.
* `Papers.arxiv_2502_18069.H23Code.isSelfOrthogonal_classification`,
  `Papers.arxiv_2502_18069.H23Code.isSelfOrthogonal_finrank_classification`,
  `Papers.arxiv_2502_18069.H23Code.isQSD_classification` (with matching `natCard_permClasses_*`
  formulas): Corollary 6.2 specializations for self-orthogonal, fixed-dimension, and QSD
  $H_{23}$-codes.
* `Papers.arxiv_2502_18069.H23Code.eq_fromParts_bot_top_of_finrank`,
  `Papers.arxiv_2502_18069.H23Code.permClassesEquivTernary_of_finrank_zero`,
  `Papers.arxiv_2502_18069.H23Code.permClassesEquivBinary_of_finrank_zero`,
  `Papers.arxiv_2502_18069.H23Code.permClassesEquivBinary_of_finrank_len`: boundary-dimension
  identifications for $(0, n)$, $(0, k_b)$, $(k_a, 0)$, and $(k_a, n)$.

## Source correspondence

* Section 6 (`\label{Sec:Results}`, lines 738–800):
  * Theorem 6.1: `H23Code.isPermutationEquivalent_fromParts_permActLinear_iff`,
    `H23Code.sdrSet_classification`.
  * Corollary 6.2 & classification algorithm: `H23Code.unionSdrSet_classification`,
    `H23Code.isSelfOrthogonal_classification`, `H23Code.isSelfOrthogonal_finrank_classification`,
    `H23Code.isQSD_classification`, `H23Code.natCard_permClasses_eq_sum_doubleCoset`,
    `H23Code.natCard_permClasses_isSelfOrthogonal`,
    `H23Code.natCard_permClasses_isSelfOrthogonal_finrank`, `H23Code.natCard_permClasses_isQSD`.
  * Section 6.1 boundary dimensions: `H23Code.eq_fromParts_bot_top_of_finrank`,
    `H23Code.natCard_permClasses_zero_len`,
    `H23Code.permClassesEquivTernary_of_finrank_zero`,
    `H23Code.natCard_permClasses_zero_left`,
    `H23Code.permClassesEquivBinary_of_finrank_zero`,
    `H23Code.natCard_permClasses_zero_right`,
    `H23Code.permClassesEquivBinary_of_finrank_len`,
    `H23Code.natCard_permClasses_len_right`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_18069

private noncomputable def sigmaEquivIUnion {α ι : Type*} {F : ι → Set α}
    (hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j)) : (i : ι) × ↥(F i) ≃ ↥(⋃ i, F i) :=
  Equiv.ofBijective (fun ⟨i, x⟩ ↦ ⟨x.1, Set.mem_iUnion.mpr ⟨i, x.2⟩⟩)
    ⟨fun ⟨i₁, ⟨x₁, hx₁⟩⟩ ⟨i₂, ⟨x₂, hx₂⟩⟩ h ↦ by
      have hx : x₁ = x₂ := congrArg Subtype.val h; subst hx
      have hi : i₁ = i₂ := by
        by_contra hne; exact Set.disjoint_left.mp (hdisj hne) hx₁ hx₂
      subst hi; rfl,
     fun ⟨x, hx⟩ ↦ let ⟨i, hxi⟩ := Set.mem_iUnion.mp hx; ⟨⟨i, ⟨x, hxi⟩⟩, rfl⟩⟩

private noncomputable def setEquivQuotientOfUniqueRep {α : Type*} (s : Setoid α) (U : Set α)
    (hU : ∀ x : α, ∃! u ∈ U, s.r x u) : U ≃ Quotient s :=
  Equiv.ofBijective (fun u ↦ Quotient.mk s u.1)
    ⟨fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h ↦ by
      obtain ⟨_, _, huniq⟩ := hU u₁
      exact Subtype.ext ((huniq u₁ ⟨hu₁, s.refl u₁⟩).trans
        (huniq u₂ ⟨hu₂, Quotient.exact h⟩).symm),
     fun q ↦ Quotient.inductionOn q fun x ↦ by
      obtain ⟨u, ⟨hu, hxu⟩, _⟩ := hU x
      exact ⟨⟨u, hu⟩, Quotient.sound (s.symm hxu)⟩⟩

/-! ### Permutation equivalence and double-coset classification of $H_{23}$-codes -/

namespace H23Code

variable {n : ℕ}

/-- Every space `H23Code n` of $H_{23}$-codes of length $n$ is finite. -/
instance instFinite : Finite (H23Code n) :=
  Finite.of_injective (fun C : H23Code n ↦ (C : Set (Fin n → H23))) SetLike.coe_injective

/-- Left coordinate-permutation action of $\sigma \in S_n$ on an $H_{23}$-code. -/
def permAct (σ : Equiv.Perm (Fin n)) (C : H23Code n) : H23Code n :=
  ofAddSubgroup (TauCeti.AdditiveCode.reindex C.toAddSubgroup σ.symm)

/-- Membership in `permAct σ C` means `u ∘ σ ∈ C`. -/
@[simp, grind =]
theorem mem_permAct {σ : Equiv.Perm (Fin n)} {C : H23Code n} {u : Fin n → H23} :
    u ∈ permAct σ C ↔ u ∘ σ ∈ C := by
  change u ∈ TauCeti.AdditiveCode.reindex C.toAddSubgroup σ.symm ↔ u ∘ σ ∈ C.toAddSubgroup
  rw [TauCeti.AdditiveCode.mem_reindex]; rfl

/-- The identity permutation fixes every $H_{23}$-code. -/
@[simp]
theorem permAct_one (C : H23Code n) : permAct 1 C = C :=
  toAddSubgroup_injective (TauCeti.AdditiveCode.reindex_refl C.toAddSubgroup)

/-- Left-action composition law on $H_{23}$-codes. -/
@[simp]
theorem permAct_permAct (π σ : Equiv.Perm (Fin n)) (C : H23Code n) :
    permAct π (permAct σ C) = permAct (π * σ) C :=
  toAddSubgroup_injective (TauCeti.AdditiveCode.reindex_reindex C.toAddSubgroup σ.symm π.symm)

/-- The binary part of `permAct σ C` is `permActLinear σ C.binaryPart`. -/
@[simp]
theorem binaryPart_permAct (σ : Equiv.Perm (Fin n)) (C : H23Code n) :
    (permAct σ C).binaryPart = permActLinear σ C.binaryPart := by ext x; simp [Function.comp_def]

/-- The ternary part of `permAct σ C` is `permActLinear σ C.ternaryPart`. -/
@[simp]
theorem ternaryPart_permAct (σ : Equiv.Perm (Fin n)) (C : H23Code n) :
    (permAct σ C).ternaryPart = permActLinear σ C.ternaryPart := by ext y; simp [Function.comp_def]

/-- Coordinate permutations act componentwise on `fromParts Ca Cb`. -/
@[simp]
theorem permAct_fromParts (σ : Equiv.Perm (Fin n)) (Ca : BinaryCode n) (Cb : TernaryCode n) :
    permAct σ (fromParts Ca Cb) = fromParts (permActLinear σ Ca) (permActLinear σ Cb) := by
  rw [← fromParts_binaryPart_ternaryPart (permAct σ (fromParts Ca Cb)),
    binaryPart_permAct, ternaryPart_permAct, binaryPart_fromParts, ternaryPart_fromParts]

/-- Two $H_{23}$-codes are permutation equivalent when their underlying additive codes are
permutation equivalent. -/
def IsPermutationEquivalent (C D : H23Code n) : Prop :=
  TauCeti.AdditiveCode.IsPermutationEquivalent C.toAddSubgroup D.toAddSubgroup

/-- Two $H_{23}$-codes are permutation equivalent iff some $\sigma \in S_n$ maps one to the other.
-/
theorem isPermutationEquivalent_iff_exists_permAct {C D : H23Code n} :
    IsPermutationEquivalent C D ↔ ∃ σ : Equiv.Perm (Fin n), permAct σ C = D := by
  rw [IsPermutationEquivalent, TauCeti.AdditiveCode.isPermutationEquivalent_iff]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e.symm, toAddSubgroup_injective (by simpa [permAct] using he)⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, by rw [← hσ]; rfl⟩⟩

/-- Two direct-sum $H_{23}$-codes are permutation equivalent iff a single permutation maps both
components simultaneously. -/
theorem isPermutationEquivalent_fromParts_iff {Ca₁ Ca₂ : BinaryCode n} {Cb₁ Cb₂ : TernaryCode n} :
    IsPermutationEquivalent (fromParts Ca₁ Cb₁) (fromParts Ca₂ Cb₂) ↔
      ∃ σ : Equiv.Perm (Fin n), permActLinear σ Ca₁ = Ca₂ ∧ permActLinear σ Cb₁ = Cb₂ := by
  rw [isPermutationEquivalent_iff_exists_permAct]; simp only [permAct_fromParts, fromParts_inj]

/-- Reflexivity of permutation equivalence on $H_{23}$-codes. -/
theorem IsPermutationEquivalent.refl (C : H23Code n) : IsPermutationEquivalent C C :=
  TauCeti.AdditiveCode.IsPermutationEquivalent.refl C.toAddSubgroup

/-- Symmetry of permutation equivalence on $H_{23}$-codes. -/
theorem IsPermutationEquivalent.symm {C D : H23Code n} (h : IsPermutationEquivalent C D) :
    IsPermutationEquivalent D C := TauCeti.AdditiveCode.IsPermutationEquivalent.symm h

/-- Transitivity of permutation equivalence on $H_{23}$-codes. -/
theorem IsPermutationEquivalent.trans {C D E : H23Code n} (h₁ : IsPermutationEquivalent C D)
    (h₂ : IsPermutationEquivalent D E) : IsPermutationEquivalent C E :=
  TauCeti.AdditiveCode.IsPermutationEquivalent.trans h₁ h₂

/-- Permutation equivalence of $H_{23}$-codes induces permutation equivalence of binary parts. -/
theorem IsPermutationEquivalent.binaryPart {C D : H23Code n} (h : IsPermutationEquivalent C D) :
    TauCeti.IsPermutationEquivalent C.binaryPart D.binaryPart := by
  obtain ⟨σ, rfl⟩ := isPermutationEquivalent_iff_exists_permAct.mp h
  exact isPermutationEquivalent_iff_exists_permActLinear.mpr ⟨σ, (binaryPart_permAct σ C).symm⟩

/-- Permutation equivalence of $H_{23}$-codes induces permutation equivalence of ternary parts. -/
theorem IsPermutationEquivalent.ternaryPart {C D : H23Code n} (h : IsPermutationEquivalent C D) :
    TauCeti.IsPermutationEquivalent C.ternaryPart D.ternaryPart := by
  obtain ⟨σ, rfl⟩ := isPermutationEquivalent_iff_exists_permAct.mp h
  exact isPermutationEquivalent_iff_exists_permActLinear.mpr ⟨σ, (ternaryPart_permAct σ C).symm⟩

/-- Permutation-equivalent $H_{23}$-codes have equal binary-part dimension. -/
theorem IsPermutationEquivalent.finrank_binaryPart_eq {C D : H23Code n}
    (h : IsPermutationEquivalent C D) :
    Module.finrank (ZMod 2) C.binaryPart = Module.finrank (ZMod 2) D.binaryPart :=
  h.binaryPart.finrank_eq

/-- Permutation-equivalent $H_{23}$-codes have equal ternary-part dimension. -/
theorem IsPermutationEquivalent.finrank_ternaryPart_eq {C D : H23Code n}
    (h : IsPermutationEquivalent C D) :
    Module.finrank (ZMod 3) C.ternaryPart = Module.finrank (ZMod 3) D.ternaryPart :=
  h.ternaryPart.finrank_eq

/-- Permutation equivalence preserves self-orthogonality of $H_{23}$-codes. -/
theorem IsPermutationEquivalent.isSelfOrthogonal_iff {C D : H23Code n}
    (h : IsPermutationEquivalent C D) : C.IsSelfOrthogonal ↔ D.IsSelfOrthogonal := by
  rw [H23Code.isSelfOrthogonal_iff, H23Code.isSelfOrthogonal_iff]
  exact h.binaryPart.isSelfOrthogonal_iff

/-- Permutation equivalence preserves self-duality of $H_{23}$-codes. -/
theorem IsPermutationEquivalent.isSelfDual_iff {C D : H23Code n}
    (h : IsPermutationEquivalent C D) : C.IsSelfDual ↔ D.IsSelfDual := by
  obtain ⟨σ, rfl⟩ := isPermutationEquivalent_iff_exists_permAct.mp h
  rw [H23Code.isSelfDual_iff, H23Code.isSelfDual_iff, binaryPart_permAct, ternaryPart_permAct,
    isSelfDual_permActLinear_iff]
  have htop : permActLinear σ C.ternaryPart = ⊤ ↔ C.ternaryPart = ⊤ := by
    nth_rw 1 [← permActLinear_top (p := 3) σ]; exact permActLinear_inj σ
  rw [htop]

/-- Permutation equivalence preserves niceness of $H_{23}$-codes. -/
theorem IsPermutationEquivalent.isNice_iff {C D : H23Code n} (h : IsPermutationEquivalent C D) :
    C.IsNice ↔ D.IsNice := by
  obtain ⟨σ, rfl⟩ := isPermutationEquivalent_iff_exists_permAct.mp h
  rw [H23Code.isNice_iff, H23Code.isNice_iff, ternaryPart_permAct]
  have hbot : permActLinear σ C.ternaryPart = ⊥ ↔ C.ternaryPart = ⊥ := by
    nth_rw 1 [← permActLinear_bot (p := 3) σ]; exact permActLinear_inj σ
  rw [hbot]

/-- Permutation equivalence preserves the QSD property of $H_{23}$-codes. -/
theorem IsPermutationEquivalent.isQSD_iff {C D : H23Code n} (h : IsPermutationEquivalent C D) :
    C.IsQSD ↔ D.IsQSD := by
  rw [H23Code.isQSD_iff, H23Code.isQSD_iff, h.binaryPart.isSelfDual_iff, h.finrank_ternaryPart_eq]

/-- Named setoid of permutation equivalence on `H23Code n`. -/
def permEquivSetoid (n : ℕ) : Setoid (H23Code n) where
  r := IsPermutationEquivalent
  iseqv := ⟨IsPermutationEquivalent.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Named setoid of permutation equivalence restricted to $H_{23}$-codes satisfying $P$. -/
def permEquivSubSetoid (P : H23Code n → Prop) : Setoid {C : H23Code n // P C} where
  r C D := IsPermutationEquivalent C.1 D.1
  iseqv := ⟨fun C ↦ IsPermutationEquivalent.refl C.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Permutation-equivalence classes of $H_{23}$-codes of length $n$ satisfying $P$. -/
abbrev PermClasses (P : H23Code n → Prop) := Quotient (permEquivSubSetoid P)

/-- Equivalent predicates on `H23Code n` yield canonically equivalent permutation-class spaces. -/
def permClassesCongr {P Q : H23Code n → Prop} (h : ∀ C, P C ↔ Q C) :
    PermClasses P ≃ PermClasses Q where
  toFun := Quotient.lift (fun C ↦ Quotient.mk (permEquivSubSetoid Q) ⟨C.1, (h C.1).mp C.2⟩)
    fun _ _ hCD ↦ Quotient.sound hCD
  invFun := Quotient.lift (fun C ↦ Quotient.mk (permEquivSubSetoid P) ⟨C.1, (h C.1).mpr C.2⟩)
    fun _ _ hCD ↦ Quotient.sound hCD
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl

/-! #### Double-coset SDR family and classification for $H_{23}$-codes -/

/-- The family $S_{\mathcal{C}_a, \mathcal{C}_b} = \{a \mathcal{C}_a \oplus b \sigma(\mathcal{C}_b)
\mid \sigma \in R\}$ of $H_{23}$-codes indexed by $R \subseteq S_n$. -/
noncomputable def sdrSet (Ca : BinaryCode n) (Cb : TernaryCode n)
    (R : Set (Equiv.Perm (Fin n))) : Set (H23Code n) :=
  (fun σ ↦ fromParts Ca (permActLinear σ Cb)) '' R

/-- Membership in `H23Code.sdrSet Ca Cb R`. -/
@[simp, grind =]
theorem mem_sdrSet {Ca : BinaryCode n} {Cb : TernaryCode n} {R : Set (Equiv.Perm (Fin n))}
    {C : H23Code n} :
    C ∈ sdrSet Ca Cb R ↔ ∃ σ ∈ R, fromParts Ca (permActLinear σ Cb) = C := Iff.rfl

/-- Double-coset criterion for permutation equivalence of
$a \mathcal{C}_a \oplus b \sigma(\mathcal{C}_b)$ over $H_{23}$. -/
theorem isPermutationEquivalent_fromParts_permActLinear_iff (Ca : BinaryCode n)
    (Cb : TernaryCode n) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    IsPermutationEquivalent (fromParts Ca (permActLinear σ₁ Cb))
        (fromParts Ca (permActLinear σ₂ Cb)) ↔
      DoubleCoset.mk (permAut Ca) (permAut Cb) σ₁ =
        DoubleCoset.mk (permAut Ca) (permAut Cb) σ₂ := by
  rw [isPermutationEquivalent_fromParts_iff, DoubleCoset.eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨h, ha, hb⟩
    refine ⟨h, mem_permAut.mpr ha, (h * σ₁)⁻¹ * σ₂, ?_, by group⟩
    rw [mem_permAut, ← permActLinear_inj (h * σ₁), ← permActLinear_mul,
      mul_inv_cancel_left, permActLinear_mul, hb]
  · rintro ⟨h, hh, k, hk, rfl⟩
    refine ⟨h, mem_permAut.mp hh, ?_⟩
    rw [permActLinear_permActLinear, permActLinear_mul (h * σ₁) k, mem_permAut.mp hk]

/-- Helper equivalence mapping `C` to `fromParts Ca (permActLinear (α⁻¹ * β) Cb)` under component
permutation equivalences `α` and `β`. -/
theorem isPermutationEquivalent_fromParts_inv_mul {Ca : BinaryCode n} {Cb : TernaryCode n}
    {C : H23Code n} {α β : Equiv.Perm (Fin n)} (hα : permActLinear α Ca = C.binaryPart)
    (hβ : permActLinear β Cb = C.ternaryPart) :
    IsPermutationEquivalent C (fromParts Ca (permActLinear (α⁻¹ * β) Cb)) := by
  refine isPermutationEquivalent_iff_exists_permAct.mpr ⟨α⁻¹, ?_⟩
  rw [← fromParts_binaryPart_ternaryPart (permAct α⁻¹ C), binaryPart_permAct,
    ternaryPart_permAct, ← hα, ← hβ, permActLinear_permActLinear, inv_mul_cancel,
    permActLinear_one, permActLinear_permActLinear]

/-- Double-coset SDR classification for $H_{23}$-codes with fixed component equivalence classes
$(\mathcal{C}_a, \mathcal{C}_b)$: every code in `sdrSet Ca Cb R` is self-orthogonal when `Ca` is
self-orthogonal, distinct elements are pairwise permutation inequivalent, the cardinality equals
$|\mathrm{Aut}(\mathcal{C}_a) \backslash S_n / \mathrm{Aut}(\mathcal{C}_b)|$, and every code with
equivalent parts is permutation equivalent to a unique element of `sdrSet Ca Cb R`. -/
theorem sdrSet_classification {Ca : BinaryCode n} (hCa : Ca.IsSelfOrthogonal)
    (Cb : TernaryCode n) {R : Set (Equiv.Perm (Fin n))}
    (hR : IsDoubleCosetSDR (permAut Ca) (permAut Cb) R) :
    (∀ C ∈ sdrSet Ca Cb R, C.IsSelfOrthogonal) ∧
    (sdrSet Ca Cb R).Pairwise (fun C₁ C₂ ↦ ¬ IsPermutationEquivalent C₁ C₂) ∧
    Nat.card (sdrSet Ca Cb R) =
      Nat.card (DoubleCoset.Quotient (permAut Ca : Set (Equiv.Perm (Fin n))) (permAut Cb)) ∧
    ∀ C : H23Code n, TauCeti.IsPermutationEquivalent Ca C.binaryPart →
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
  refine ⟨fun _ ⟨σ, _, hC⟩ ↦ hC ▸ isSelfOrthogonal_fromParts hCa (permActLinear σ Cb),
    hpair, hcard, fun C ha hb ↦ ?_⟩
  obtain ⟨α, hα⟩ := isPermutationEquivalent_iff_exists_permActLinear.mp ha
  obtain ⟨β, hβ⟩ := isPermutationEquivalent_iff_exists_permActLinear.mp hb
  obtain ⟨σ, hσR, hσq⟩ := hR.2.2 (Set.mem_univ (DoubleCoset.mk (permAut Ca) (permAut Cb) (α⁻¹ * β)))
  have hpe₁ := isPermutationEquivalent_fromParts_inv_mul hα hβ
  have hpe₂ := (isPermutationEquivalent_fromParts_permActLinear_iff Ca Cb (α⁻¹ * β) σ).mpr hσq.symm
  refine ⟨fromParts Ca (permActLinear σ Cb), ⟨⟨σ, hσR, rfl⟩, hpe₁.trans hpe₂⟩, fun D ⟨hD, hCD⟩ ↦ ?_⟩
  by_contra hne; exact hpair hD ⟨σ, hσR, rfl⟩ hne (hCD.symm.trans (hpe₁.trans hpe₂))

/-! #### Disjoint-union classification and counting formulas for $H_{23}$-codes -/

/-- General disjoint-union classification over representative sets $L_a, L_b$ and double-coset SDRs
for $H_{23}$-codes: the SDR families are pairwise disjoint across $L_a \times L_b$, their union
consists of pairwise permutation-inequivalent codes satisfying $P_a(\mathcal{C}_a) \land
P_b(\mathcal{C}_b)$, and every such $H_{23}$-code is equivalent to a unique code in the union. -/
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
    ∀ C : H23Code n, Pa C.binaryPart → Pb C.ternaryPart →
      ∃! D ∈ (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)), IsPermutationEquivalent C D := by
  have hkey : ∀ {Ca₁ Ca₂} (_ : Ca₁ ∈ La) (_ : Ca₂ ∈ La) {Cb₁ Cb₂} (_ : Cb₁ ∈ Lb) (_ : Cb₂ ∈ Lb)
      {σ₁ σ₂}, IsPermutationEquivalent (fromParts Ca₁ (permActLinear σ₁ Cb₁))
        (fromParts Ca₂ (permActLinear σ₂ Cb₂)) → Ca₁ = Ca₂ ∧ Cb₁ = Cb₂ := by
    intro Ca₁ Ca₂ hCa₁ hCa₂ Cb₁ Cb₂ hCb₁ hCb₂ σ₁ σ₂ heq
    refine ⟨by by_contra hne; exact hLa.2.1 hCa₁ hCa₂ hne (by simpa using heq.binaryPart),
      by by_contra hne
         have htb : TauCeti.IsPermutationEquivalent (permActLinear σ₁ Cb₁) (permActLinear σ₂ Cb₂) :=
           by simpa using heq.ternaryPart
         exact hLb.2.1 hCb₁ hCb₂ hne
           (((isPermutationEquivalent_permActLinear σ₁ Cb₁).symm.trans htb).trans
             (isPermutationEquivalent_permActLinear σ₂ Cb₂))⟩
  have hdisj : Pairwise fun p₁ p₂ : ↥La × ↥Lb ↦
      Disjoint (sdrSet p₁.1.1 p₁.2.1 (R p₁.1.1 p₁.2.1))
        (sdrSet p₂.1.1 p₂.2.1 (R p₂.1.1 p₂.2.1)) := by
    intro ⟨⟨Ca₁, hCa₁⟩, ⟨Cb₁, hCb₁⟩⟩ ⟨⟨Ca₂, hCa₂⟩, ⟨Cb₂, hCb₂⟩⟩ hne
    refine Set.disjoint_left.mpr fun _ ⟨σ₁, _, h₁⟩ ⟨σ₂, _, h₂⟩ ↦ hne ?_
    dsimp only at h₁ h₂
    obtain ⟨rfl, rfl⟩ := hkey hCa₁ hCa₂ hCb₁ hCb₂
      (by rw [h₁, h₂]; exact IsPermutationEquivalent.refl _)
    rfl
  have hmem : ∀ C ∈ (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)),
      Pa C.binaryPart ∧ Pb C.ternaryPart := by
    intro C hC; simp only [Set.mem_iUnion] at hC
    obtain ⟨Ca, hCa, Cb, hCb, σ, _, rfl⟩ := hC
    exact ⟨by rw [binaryPart_fromParts]; exact hLa.1 Ca hCa,
      by rw [ternaryPart_fromParts]
         exact (hPb (isPermutationEquivalent_permActLinear σ Cb)).mpr (hLb.1 Cb hCb)⟩
  have hpair : (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)).Pairwise
      fun C₁ C₂ ↦ ¬ IsPermutationEquivalent C₁ C₂ := by
    intro C₁ h₁ C₂ h₂ hne heq
    simp only [Set.mem_iUnion] at h₁ h₂
    obtain ⟨Ca₁, hCa₁, Cb₁, hCb₁, σ₁, hσ₁, rfl⟩ := h₁
    obtain ⟨Ca₂, hCa₂, Cb₂, hCb₂, σ₂, hσ₂, rfl⟩ := h₂
    obtain ⟨rfl, rfl⟩ := hkey hCa₁ hCa₂ hCb₁ hCb₂ heq
    have hR' := hR Ca₁ hCa₁ Cb₁ hCb₁
    rw [isPermutationEquivalent_fromParts_permActLinear_iff] at heq
    exact hne (congrArg (fun σ ↦ fromParts Ca₁ (permActLinear σ Cb₁)) (hR'.2.1 hσ₁ hσ₂ heq))
  refine ⟨hdisj, hmem, hpair, fun C hCa hCb ↦ ?_⟩
  obtain ⟨Ca, hCaL, ha⟩ := hLa.2.2 C.binaryPart hCa
  obtain ⟨Cb, hCbL, hb⟩ := hLb.2.2 C.ternaryPart hCb
  have hR' := hR Ca hCaL Cb hCbL
  obtain ⟨α, hα⟩ := isPermutationEquivalent_iff_exists_permActLinear.mp ha
  obtain ⟨β, hβ⟩ := isPermutationEquivalent_iff_exists_permActLinear.mp hb
  obtain ⟨σ, hσR, hσq⟩ :=
    hR'.2.2 (Set.mem_univ (DoubleCoset.mk (permAut Ca) (permAut Cb) (α⁻¹ * β)))
  have hpe₁ := isPermutationEquivalent_fromParts_inv_mul hα hβ
  have hpe := hpe₁.trans
    ((isPermutationEquivalent_fromParts_permActLinear_iff Ca Cb (α⁻¹ * β) σ).mpr hσq.symm)
  have hDU : fromParts Ca (permActLinear σ Cb) ∈ ⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb) :=
    Set.mem_iUnion₂.mpr ⟨Ca, hCaL, Set.mem_iUnion₂.mpr ⟨Cb, hCbL, ⟨σ, hσR, rfl⟩⟩⟩
  refine ⟨fromParts Ca (permActLinear σ Cb), ⟨hDU, hpe⟩, fun D' ⟨hD'U, hCD'⟩ ↦ ?_⟩
  by_contra hne; exact hpair hD'U hDU hne (hCD'.symm.trans hpe)

/-- Double-coset counting formula for permutation-equivalence classes of $H_{23}$-codes satisfying
component predicates $P_a, P_b$ with $P_b$ permutation-invariant. -/
theorem natCard_permClasses_eq_sum_doubleCoset {Pa : BinaryCode n → Prop}
    {Pb : TernaryCode n → Prop}
    (hPb : ∀ ⦃C D⦄, TauCeti.IsPermutationEquivalent C D → (Pb C ↔ Pb D))
    {La : Set (BinaryCode n)} {Lb : Set (TernaryCode n)} [Fintype La] [Fintype Lb]
    (hLa : IsPermRepSet Pa La) (hLb : IsPermRepSet Pb Lb) :
    Nat.card (PermClasses fun C : H23Code n ↦ Pa C.binaryPart ∧ Pb C.ternaryPart) =
      ∑ Ca : La, ∑ Cb : Lb,
        Nat.card (DoubleCoset.Quotient
          (permAut Ca.1 : Set (Equiv.Perm (Fin n))) (permAut Cb.1)) := by
  classical
  choose R hR using fun (Ca : BinaryCode n) (Cb : TernaryCode n) ↦
    exists_isDoubleCosetSDR (permAut Ca) (permAut Cb)
  obtain ⟨hdisj, hmemP, _, huniqU⟩ :=
    unionSdrSet_classification hPb hLa hLb (fun Ca _ Cb _ ↦ hR Ca Cb)
  let U := ⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)
  let e : U ≃ PermClasses (fun C : H23Code n ↦ Pa C.binaryPart ∧ Pb C.ternaryPart) :=
    (Equiv.ofBijective (fun C : U ↦ (⟨⟨C.1, hmemP C.1 C.2⟩, C.2⟩ :
        ↥(Subtype.val ⁻¹' U : Set {C : H23Code n // Pa C.binaryPart ∧ Pb C.ternaryPart})))
      ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1.1) h),
       fun ⟨⟨C, _⟩, hCU⟩ ↦ ⟨⟨C, hCU⟩, rfl⟩⟩).trans
    (setEquivQuotientOfUniqueRep (permEquivSubSetoid _) (Subtype.val ⁻¹' U) fun C ↦ by
      obtain ⟨D, ⟨hDU, hCD⟩, huniq⟩ := huniqU C.1 C.2.1 C.2.2
      exact ⟨⟨D, hmemP D hDU⟩, ⟨hDU, hCD⟩, fun ⟨D', _⟩ ⟨hD'U, hCD'⟩ ↦
        Subtype.ext (huniq D' ⟨hD'U, hCD'⟩)⟩)
  let F : ↥La × ↥Lb → Set (H23Code n) := fun p ↦ sdrSet p.1.1 p.2.1 (R p.1.1 p.2.1)
  have hU : U = ⋃ p : ↥La × ↥Lb, F p := by ext C; simp [U, F]
  rw [← Nat.card_congr e, hU, Nat.card_congr (sigmaEquivIUnion hdisj).symm,
    Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun Ca _ ↦ Finset.sum_congr rfl fun Cb _ ↦ ?_
  rw [← Nat.card_eq_fintype_card]
  have hinj : Set.InjOn (fun σ ↦ fromParts Ca.1 (permActLinear σ Cb.1)) (R Ca.1 Cb.1) := by
    intro σ₁ hσ₁ σ₂ hσ₂ hEq; dsimp only at hEq
    exact (hR Ca.1 Cb.1).2.1 hσ₁ hσ₂
      ((isPermutationEquivalent_fromParts_permActLinear_iff Ca.1 Cb.1 σ₁ σ₂).mp
        (by rw [hEq]; exact IsPermutationEquivalent.refl _))
  rw [← (hR Ca.1 Cb.1).natCard_eq]; exact Nat.card_congr (hinj.bijOn_image.equiv).symm

/-- Disjoint-union classification of all self-orthogonal $H_{23}$-codes of length $n$. -/
theorem isSelfOrthogonal_classification {La : Set (BinaryCode n)} {Lb : Set (TernaryCode n)}
    (hLa : IsPermRepSet Submodule.IsSelfOrthogonal La)
    (hLb : IsPermRepSet (fun _ : TernaryCode n ↦ True) Lb)
    {R : BinaryCode n → TernaryCode n → Set (Equiv.Perm (Fin n))}
    (hR : ∀ Ca ∈ La, ∀ Cb ∈ Lb, IsDoubleCosetSDR (permAut Ca) (permAut Cb) (R Ca Cb)) :
    (Pairwise fun p₁ p₂ : ↥La × ↥Lb ↦
      Disjoint (sdrSet p₁.1.1 p₁.2.1 (R p₁.1.1 p₁.2.1))
        (sdrSet p₂.1.1 p₂.2.1 (R p₂.1.1 p₂.2.1))) ∧
    (∀ C ∈ (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)), C.IsSelfOrthogonal) ∧
    (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)).Pairwise
      (fun C₁ C₂ ↦ ¬ IsPermutationEquivalent C₁ C₂) ∧
    ∀ C : H23Code n, C.IsSelfOrthogonal →
      ∃! D ∈ (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)), IsPermutationEquivalent C D := by
  obtain ⟨hdisj, hmem, hpair, huniq⟩ :=
    unionSdrSet_classification (fun _ _ _ ↦ Iff.rfl) hLa hLb hR
  exact ⟨hdisj, fun C hC ↦ (isSelfOrthogonal_iff C).mpr (hmem C hC).1, hpair,
    fun C hC ↦ huniq C ((isSelfOrthogonal_iff C).mp hC) trivial⟩

/-- Counting formula for all permutation-equivalence classes of self-orthogonal $H_{23}$-codes. -/
theorem natCard_permClasses_isSelfOrthogonal {La : Set (BinaryCode n)} {Lb : Set (TernaryCode n)}
    [Fintype La] [Fintype Lb]
    (hLa : IsPermRepSet Submodule.IsSelfOrthogonal La)
    (hLb : IsPermRepSet (fun _ : TernaryCode n ↦ True) Lb) :
    Nat.card (PermClasses fun C : H23Code n ↦ C.IsSelfOrthogonal) =
      ∑ Ca : La, ∑ Cb : Lb,
        Nat.card (DoubleCoset.Quotient
          (permAut Ca.1 : Set (Equiv.Perm (Fin n))) (permAut Cb.1)) := by
  have heq : PermClasses (fun C : H23Code n ↦ C.IsSelfOrthogonal) ≃
      PermClasses (fun C : H23Code n ↦ C.binaryPart.IsSelfOrthogonal ∧ True) :=
    permClassesCongr fun C ↦ by rw [isSelfOrthogonal_iff, and_true]
  rw [Nat.card_congr heq]
  exact natCard_permClasses_eq_sum_doubleCoset (fun _ _ _ ↦ Iff.rfl) hLa hLb

/-- Classification of self-orthogonal $H_{23}$-codes of fixed component dimensions $(k_a, k_b)$. -/
theorem isSelfOrthogonal_finrank_classification (ka kb : ℕ) {La : Set (BinaryCode n)}
    {Lb : Set (TernaryCode n)}
    (hLa : IsPermRepSet (fun Ca : BinaryCode n ↦
      Ca.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) Ca = ka) La)
    (hLb : IsPermRepSet (fun Cb : TernaryCode n ↦ Module.finrank (ZMod 3) Cb = kb) Lb)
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
    ∀ C : H23Code n, C.IsSelfOrthogonal →
      Module.finrank (ZMod 2) C.binaryPart = ka → Module.finrank (ZMod 3) C.ternaryPart = kb →
      ∃! D ∈ (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)), IsPermutationEquivalent C D := by
  obtain ⟨hdisj, hmem, hpair, huniq⟩ :=
    unionSdrSet_classification (fun _ _ h ↦ by rw [h.finrank_eq]) hLa hLb hR
  exact ⟨hdisj,
    fun C hC ↦ ⟨(isSelfOrthogonal_iff C).mpr (hmem C hC).1.1, (hmem C hC).1.2, (hmem C hC).2⟩,
    hpair, fun C hso hka hkb ↦ huniq C ⟨(isSelfOrthogonal_iff C).mp hso, hka⟩ hkb⟩

/-- Counting formula for self-orthogonal $H_{23}$-codes of fixed dimensions $(k_a, k_b)$. -/
theorem natCard_permClasses_isSelfOrthogonal_finrank (ka kb : ℕ) {La : Set (BinaryCode n)}
    {Lb : Set (TernaryCode n)} [Fintype La] [Fintype Lb]
    (hLa : IsPermRepSet (fun Ca : BinaryCode n ↦
      Ca.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) Ca = ka) La)
    (hLb : IsPermRepSet (fun Cb : TernaryCode n ↦ Module.finrank (ZMod 3) Cb = kb) Lb) :
    Nat.card (PermClasses fun C : H23Code n ↦
        C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = ka ∧
        Module.finrank (ZMod 3) C.ternaryPart = kb) =
      ∑ Ca : La, ∑ Cb : Lb,
        Nat.card (DoubleCoset.Quotient
          (permAut Ca.1 : Set (Equiv.Perm (Fin n))) (permAut Cb.1)) := by
  have heq : PermClasses (fun C : H23Code n ↦ C.IsSelfOrthogonal ∧
      Module.finrank (ZMod 2) C.binaryPart = ka ∧ Module.finrank (ZMod 3) C.ternaryPart = kb) ≃
      PermClasses (fun C : H23Code n ↦
        (C.binaryPart.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = ka) ∧
        Module.finrank (ZMod 3) C.ternaryPart = kb) :=
    permClassesCongr fun C ↦ by rw [isSelfOrthogonal_iff, and_assoc]
  rw [Nat.card_congr heq]
  exact natCard_permClasses_eq_sum_doubleCoset (fun _ _ h ↦ by rw [h.finrank_eq]) hLa hLb

/-- Classification of QSD $H_{23}$-codes of length $n$. -/
theorem isQSD_classification {La : Set (BinaryCode n)} {Lb : Set (TernaryCode n)}
    (hLa : IsPermRepSet Submodule.IsSelfDual La)
    (hLb : IsPermRepSet (fun Cb : TernaryCode n ↦ Module.finrank (ZMod 3) Cb = n / 2) Lb)
    {R : BinaryCode n → TernaryCode n → Set (Equiv.Perm (Fin n))}
    (hR : ∀ Ca ∈ La, ∀ Cb ∈ Lb, IsDoubleCosetSDR (permAut Ca) (permAut Cb) (R Ca Cb)) :
    (Pairwise fun p₁ p₂ : ↥La × ↥Lb ↦
      Disjoint (sdrSet p₁.1.1 p₁.2.1 (R p₁.1.1 p₁.2.1))
        (sdrSet p₂.1.1 p₂.2.1 (R p₂.1.1 p₂.2.1))) ∧
    (∀ C ∈ (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)), C.IsQSD) ∧
    (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)).Pairwise
      (fun C₁ C₂ ↦ ¬ IsPermutationEquivalent C₁ C₂) ∧
    ∀ C : H23Code n, C.IsQSD →
      ∃! D ∈ (⋃ Ca ∈ La, ⋃ Cb ∈ Lb, sdrSet Ca Cb (R Ca Cb)), IsPermutationEquivalent C D := by
  obtain ⟨hdisj, hmem, hpair, huniq⟩ :=
    unionSdrSet_classification (fun _ _ h ↦ by rw [h.finrank_eq]) hLa hLb hR
  exact ⟨hdisj, fun C hC ↦ (isQSD_iff C).mpr (hmem C hC), hpair,
    fun C hC ↦ huniq C ((isQSD_iff C).mp hC).1 ((isQSD_iff C).mp hC).2⟩

/-- Counting formula for permutation-equivalence classes of QSD $H_{23}$-codes of length $n$. -/
theorem natCard_permClasses_isQSD {La : Set (BinaryCode n)} {Lb : Set (TernaryCode n)}
    [Fintype La] [Fintype Lb]
    (hLa : IsPermRepSet Submodule.IsSelfDual La)
    (hLb : IsPermRepSet (fun Cb : TernaryCode n ↦ Module.finrank (ZMod 3) Cb = n / 2) Lb) :
    Nat.card (PermClasses fun C : H23Code n ↦ C.IsQSD) =
      ∑ Ca : La, ∑ Cb : Lb,
        Nat.card (DoubleCoset.Quotient
          (permAut Ca.1 : Set (Equiv.Perm (Fin n))) (permAut Cb.1)) := by
  have heq : PermClasses (fun C : H23Code n ↦ C.IsQSD) ≃
      PermClasses (fun C : H23Code n ↦
        C.binaryPart.IsSelfDual ∧ Module.finrank (ZMod 3) C.ternaryPart = n / 2) :=
    permClassesCongr fun C ↦ isQSD_iff C
  rw [Nat.card_congr heq]
  exact natCard_permClasses_eq_sum_doubleCoset (fun _ _ h ↦ by rw [h.finrank_eq]) hLa hLb

/-! #### Boundary-dimension classification claims for $H_{23}$-codes -/

/-- General bijection projecting $H_{23}$-codes with fixed permutation-invariant binary part `Ca₀`
onto their ternary part modulo permutation equivalence. -/
def permClassesEquivTernaryOfFixed {Ca₀ : BinaryCode n} {Pb : TernaryCode n → Prop}
    (hCa₀ : ∀ σ : Equiv.Perm (Fin n), permActLinear σ Ca₀ = Ca₀)
    {P : H23Code n → Prop} (hP : ∀ C, P C ↔ C.binaryPart = Ca₀ ∧ Pb C.ternaryPart) :
    PermClasses P ≃ LinearPermClasses Pb where
  toFun := Quotient.lift
    (fun C ↦ Quotient.mk (linearPermEquivSubSetoid Pb) ⟨C.1.ternaryPart, ((hP C.1).mp C.2).2⟩)
    fun _ _ h ↦ Quotient.sound h.ternaryPart
  invFun := Quotient.lift
    (fun Cb ↦ Quotient.mk (permEquivSubSetoid P)
      ⟨fromParts Ca₀ Cb.1, (hP _).mpr ⟨binaryPart_fromParts _ _, by
        rw [ternaryPart_fromParts]; exact Cb.2⟩⟩)
    fun _ _ h ↦ Quotient.sound (by
      obtain ⟨σ, hσ⟩ := isPermutationEquivalent_iff_exists_permActLinear.mp h
      exact isPermutationEquivalent_fromParts_iff.mpr ⟨σ, hCa₀ σ, hσ⟩)
  left_inv q := Quotient.inductionOn q fun C ↦ Quotient.sound (by
    change IsPermutationEquivalent (fromParts Ca₀ C.1.ternaryPart) C.1
    rw [← ((hP C.1).mp C.2).1, fromParts_binaryPart_ternaryPart]
    exact IsPermutationEquivalent.refl _)
  right_inv q := Quotient.inductionOn q fun Cb ↦ Quotient.sound (by
    change TauCeti.IsPermutationEquivalent (fromParts Ca₀ Cb.1).ternaryPart Cb.1
    simp only [ternaryPart_fromParts]; exact TauCeti.IsPermutationEquivalent.refl _)

/-- General bijection projecting $H_{23}$-codes with fixed permutation-invariant ternary part `Cb₀`
onto their binary part modulo permutation equivalence. -/
def permClassesEquivBinaryOfFixed {Pa : BinaryCode n → Prop} {Cb₀ : TernaryCode n}
    (hCb₀ : ∀ σ : Equiv.Perm (Fin n), permActLinear σ Cb₀ = Cb₀)
    {P : H23Code n → Prop} (hP : ∀ C, P C ↔ Pa C.binaryPart ∧ C.ternaryPart = Cb₀) :
    PermClasses P ≃ LinearPermClasses Pa where
  toFun := Quotient.lift
    (fun C ↦ Quotient.mk (linearPermEquivSubSetoid Pa) ⟨C.1.binaryPart, ((hP C.1).mp C.2).1⟩)
    fun _ _ h ↦ Quotient.sound h.binaryPart
  invFun := Quotient.lift
    (fun Ca ↦ Quotient.mk (permEquivSubSetoid P)
      ⟨fromParts Ca.1 Cb₀, (hP _).mpr ⟨by rw [binaryPart_fromParts]; exact Ca.2,
        ternaryPart_fromParts _ _⟩⟩)
    fun _ _ h ↦ Quotient.sound (by
      obtain ⟨σ, hσ⟩ := isPermutationEquivalent_iff_exists_permActLinear.mp h
      exact isPermutationEquivalent_fromParts_iff.mpr ⟨σ, hσ, hCb₀ σ⟩)
  left_inv q := Quotient.inductionOn q fun C ↦ Quotient.sound (by
    change IsPermutationEquivalent (fromParts C.1.binaryPart Cb₀) C.1
    rw [← ((hP C.1).mp C.2).2, fromParts_binaryPart_ternaryPart]
    exact IsPermutationEquivalent.refl _)
  right_inv q := Quotient.inductionOn q fun Ca ↦ Quotient.sound (by
    change TauCeti.IsPermutationEquivalent (fromParts Ca.1 Cb₀).binaryPart Ca.1
    simp only [binaryPart_fromParts]; exact TauCeti.IsPermutationEquivalent.refl _)

/-- Any $H_{23}$-code of length $n$ with component dimensions $(0, n)$ equals $b \mathbb{F}_3^n$. -/
theorem eq_fromParts_bot_top_of_finrank (C : H23Code n)
    (ha : Module.finrank (ZMod 2) C.binaryPart = 0)
    (hb : Module.finrank (ZMod 3) C.ternaryPart = n) : C = fromParts ⊥ ⊤ := by
  rw [← fromParts_binaryPart_ternaryPart C, Submodule.finrank_eq_zero.mp ha,
    finrank_eq_len_iff_eq_top.mp hb]

/-- There is a unique permutation-equivalence class of self-orthogonal $H_{23}$-codes of
dimensions $(0, n)$. -/
theorem natCard_permClasses_zero_len :
    Nat.card (PermClasses fun C : H23Code n ↦
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = 0 ∧
      Module.finrank (ZMod 3) C.ternaryPart = n) = 1 := by
  have : Nonempty (PermClasses fun C : H23Code n ↦
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = 0 ∧
      Module.finrank (ZMod 3) C.ternaryPart = n) :=
    ⟨Quotient.mk _ ⟨fromParts ⊥ ⊤, isSelfOrthogonal_fromParts Submodule.isSelfOrthogonal_bot ⊤,
      by rw [binaryPart_fromParts]; exact finrank_bot _ _,
      by rw [ternaryPart_fromParts]; exact finrank_eq_len_iff_eq_top.mpr rfl⟩⟩
  have : Subsingleton (PermClasses fun C : H23Code n ↦
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = 0 ∧
      Module.finrank (ZMod 3) C.ternaryPart = n) :=
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun C₁ C₂ ↦ Quotient.sound (by
      change IsPermutationEquivalent C₁.1 C₂.1
      rw [eq_fromParts_bot_top_of_finrank C₁.1 C₁.2.2.1 C₁.2.2.2,
        eq_fromParts_bot_top_of_finrank C₂.1 C₂.2.2.1 C₂.2.2.2]
      exact IsPermutationEquivalent.refl _)⟩
  exact Nat.card_unique

/-- Explicit bijection between permutation-equivalence classes of self-orthogonal $H_{23}$-codes
with dimensions $(0, k_b)$ and ternary $[n, k_b]$-codes. -/
def permClassesEquivTernary_of_finrank_zero (kb : ℕ) :
    PermClasses (fun C : H23Code n ↦
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = 0 ∧
      Module.finrank (ZMod 3) C.ternaryPart = kb) ≃
    LinearPermClasses (fun Cb : TernaryCode n ↦ Module.finrank (ZMod 3) Cb = kb) :=
  permClassesEquivTernaryOfFixed (Ca₀ := ⊥) (fun σ ↦ permActLinear_bot σ) fun C ↦ by
    rw [isSelfOrthogonal_iff, Submodule.finrank_eq_zero]
    exact ⟨fun ⟨_, ha, hb⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha ▸ Submodule.isSelfOrthogonal_bot, ha, hb⟩⟩

/-- Cardinality equality for self-orthogonal $H_{23}$-codes of dimensions $(0, k_b)$. -/
theorem natCard_permClasses_zero_left (kb : ℕ) :
    Nat.card (PermClasses fun C : H23Code n ↦
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = 0 ∧
      Module.finrank (ZMod 3) C.ternaryPart = kb) =
    Nat.card (LinearPermClasses fun Cb : TernaryCode n ↦ Module.finrank (ZMod 3) Cb = kb) :=
  Nat.card_congr (permClassesEquivTernary_of_finrank_zero kb)

/-- Explicit bijection between permutation-equivalence classes of self-orthogonal $H_{23}$-codes
with dimensions $(k_a, 0)$ and binary self-orthogonal $[n, k_a]$-codes. -/
def permClassesEquivBinary_of_finrank_zero (ka : ℕ) :
    PermClasses (fun C : H23Code n ↦
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = ka ∧
      Module.finrank (ZMod 3) C.ternaryPart = 0) ≃
    LinearPermClasses (fun Ca : BinaryCode n ↦
      Ca.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) Ca = ka) :=
  permClassesEquivBinaryOfFixed (Cb₀ := ⊥) (fun σ ↦ permActLinear_bot σ) fun C ↦ by
    rw [isSelfOrthogonal_iff, Submodule.finrank_eq_zero, and_assoc]

/-- Cardinality equality for self-orthogonal $H_{23}$-codes of dimensions $(k_a, 0)$. -/
theorem natCard_permClasses_zero_right (ka : ℕ) :
    Nat.card (PermClasses fun C : H23Code n ↦
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = ka ∧
      Module.finrank (ZMod 3) C.ternaryPart = 0) =
    Nat.card (LinearPermClasses fun Ca : BinaryCode n ↦
      Ca.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) Ca = ka) :=
  Nat.card_congr (permClassesEquivBinary_of_finrank_zero ka)

/-- Explicit bijection between permutation-equivalence classes of self-orthogonal $H_{23}$-codes
with dimensions $(k_a, n)$ and binary self-orthogonal $[n, k_a]$-codes. -/
def permClassesEquivBinary_of_finrank_len (ka : ℕ) :
    PermClasses (fun C : H23Code n ↦
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = ka ∧
      Module.finrank (ZMod 3) C.ternaryPart = n) ≃
    LinearPermClasses (fun Ca : BinaryCode n ↦
      Ca.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) Ca = ka) :=
  permClassesEquivBinaryOfFixed (Cb₀ := ⊤) (fun σ ↦ permActLinear_top σ) fun C ↦ by
    rw [isSelfOrthogonal_iff, finrank_eq_len_iff_eq_top, and_assoc]

/-- Cardinality equality for self-orthogonal $H_{23}$-codes of dimensions $(k_a, n)$. -/
theorem natCard_permClasses_len_right (ka : ℕ) :
    Nat.card (PermClasses fun C : H23Code n ↦
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) C.binaryPart = ka ∧
      Module.finrank (ZMod 3) C.ternaryPart = n) =
    Nat.card (LinearPermClasses fun Ca : BinaryCode n ↦
      Ca.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) Ca = ka) :=
  Nat.card_congr (permClassesEquivBinary_of_finrank_len ka)

end H23Code

end Papers.arxiv_2502_18069
