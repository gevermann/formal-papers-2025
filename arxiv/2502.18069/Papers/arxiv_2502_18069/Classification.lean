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

public import Papers.arxiv_2502_18069.Duality
public import TauCeti.InformationTheory.Coding.Additive.Equivalence
public import TauCeti.InformationTheory.Coding.Reindex
public import Mathlib.GroupTheory.DoubleCoset
import TauCeti.InformationTheory.Coding.Duality

/-!
# Double-Coset SDRs and Linear-Code Permutation Equivalence

This module provides the double-coset System of Distinct Representatives (SDR) foundations and
finite-field linear-code permutation-equivalence infrastructure supporting the $H_{23}$ and $H_{32}$
classification theory in Section 6 of Altaf Alshuhail, Rowena Alma Betty,
and Lucky Galvez, *Duality of Codes over Non-unital Rings of Order Six* (`arXiv:2502.18069v1`).

## Main declarations

* `Papers.arxiv_2502_18069.IsDoubleCosetSDR`, `Papers.arxiv_2502_18069.exists_isDoubleCosetSDR`,
  `Papers.arxiv_2502_18069.natCard_doubleCoset_top_left`,
  `Papers.arxiv_2502_18069.natCard_doubleCoset_top_right`: double-coset SDRs and trivial-quotient
  cardinalities.
* `Papers.arxiv_2502_18069.permActLinear`, `Papers.arxiv_2502_18069.permAut`,
  `Papers.arxiv_2502_18069.LinearPermClasses`, `Papers.arxiv_2502_18069.IsPermRepSet`:
  left permutation action, automorphism group, equivalence classes, and representative sets.

## Source correspondence

* Section 6 (lines 741–789): foundational double-coset SDR and
  linear-code permutation equivalence API supporting `ClassificationH23` and `ClassificationH32`.
-/

@[expose] public section

namespace Papers.arxiv_2502_18069

/-! ### Double-coset Systems of Distinct Representatives (SDRs) -/

/-- A subset $R \subseteq G$ is a System of Distinct Representatives (SDR) for $H \backslash G / K$
when `DoubleCoset.mk H K` restricts to a bijection from $R$ onto $H \backslash G / K$. -/
def IsDoubleCosetSDR {G : Type*} [Group G] (H K : Subgroup G) (R : Set G) : Prop :=
  Set.BijOn (DoubleCoset.mk H K) R Set.univ

/-- Unique-representative characterization of `IsDoubleCosetSDR`. -/
theorem isDoubleCosetSDR_iff_existsUnique {G : Type*} [Group G] {H K : Subgroup G} {R : Set G} :
    IsDoubleCosetSDR H K R ↔
      ∀ q : DoubleCoset.Quotient (H : Set G) K, ∃! g ∈ R, DoubleCoset.mk H K g = q := by
  refine ⟨fun h q ↦ ?_, fun h ↦ ⟨Set.mapsTo_univ _ _, ?_, ?_⟩⟩
  · obtain ⟨g, hg, hgq⟩ := h.2.2 (Set.mem_univ q)
    exact ⟨g, ⟨hg, hgq⟩, fun g' ⟨hg', hg'q⟩ ↦ h.2.1 hg' hg (hg'q.trans hgq.symm)⟩
  · intro g₁ hg₁ g₂ hg₂ hEq
    obtain ⟨_, _, huniq⟩ := h (DoubleCoset.mk H K g₁)
    exact (huniq g₁ ⟨hg₁, rfl⟩).trans (huniq g₂ ⟨hg₂, hEq.symm⟩).symm
  · intro q _; obtain ⟨g, ⟨hg, hgq⟩, _⟩ := h q; exact ⟨g, hg, hgq⟩

/-- An SDR of $H \backslash G / K$ has cardinality $|H \backslash G / K|$. -/
theorem IsDoubleCosetSDR.natCard_eq {G : Type*} [Group G] {H K : Subgroup G} {R : Set G}
    (hR : IsDoubleCosetSDR H K R) :
    Nat.card R = Nat.card (DoubleCoset.Quotient (H : Set G) K) :=
  Nat.card_congr (hR.equiv.trans (Equiv.Set.univ _))

/-- Every pair of subgroups $H, K \le G$ admits a double-coset SDR in $G$. -/
theorem exists_isDoubleCosetSDR {G : Type*} [Group G] (H K : Subgroup G) :
    ∃ R : Set G, IsDoubleCosetSDR H K R := by
  refine ⟨Set.range (Quotient.out : DoubleCoset.Quotient (H : Set G) K → G),
    Set.mapsTo_univ _ _, ?_, ?_⟩
  · rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ h
    exact congrArg Quotient.out ((DoubleCoset.out_eq' q₁).symm.trans (h.trans
      (DoubleCoset.out_eq' q₂)))
  · intro q _; exact ⟨q.out, ⟨q, rfl⟩, DoubleCoset.out_eq' q⟩

/-- When $H = \top$, the double-coset space $G \backslash G / K$ has cardinality $1$. -/
theorem natCard_doubleCoset_top_left {G : Type*} [Group G] (K : Subgroup G) :
    Nat.card (DoubleCoset.Quotient ((⊤ : Subgroup G) : Set G) K) = 1 := by
  have : Subsingleton (DoubleCoset.Quotient ((⊤ : Subgroup G) : Set G) K) :=
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun g₁ g₂ ↦
      DoubleCoset.eq.mpr ⟨g₂ * g₁⁻¹, Subgroup.mem_top _, 1, K.one_mem, by simp⟩⟩
  exact Nat.card_unique

/-- When $K = \top$, the double-coset space $H \backslash G / G$ has cardinality $1$. -/
theorem natCard_doubleCoset_top_right {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card (DoubleCoset.Quotient (H : Set G) (⊤ : Subgroup G)) = 1 := by
  have : Subsingleton (DoubleCoset.Quotient (H : Set G) (⊤ : Subgroup G)) :=
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun g₁ g₂ ↦
      DoubleCoset.eq.mpr ⟨1, H.one_mem, g₁⁻¹ * g₂, Subgroup.mem_top _, by simp⟩⟩
  exact Nat.card_unique

/-! ### Left permutation action, automorphism groups, and representative sets on linear codes -/

section LinearCodes

variable {p : ℕ} [Fact (Nat.Prime p)] {n : ℕ}

/-- Left coordinate-permutation action of $\sigma \in S_n$ on a linear code
$C \subseteq \mathbb{F}_p^n$, defined via `TauCeti.reindex C σ.symm`. -/
noncomputable def permActLinear (σ : Equiv.Perm (Fin n))
    (C : Submodule (ZMod p) (Fin n → ZMod p)) : Submodule (ZMod p) (Fin n → ZMod p) :=
  TauCeti.reindex C σ.symm

private theorem permActLinear_toAddSubgroup (σ : Equiv.Perm (Fin n))
    (C : Submodule (ZMod p) (Fin n → ZMod p)) :
    (permActLinear σ C).toAddSubgroup = TauCeti.AdditiveCode.reindex C.toAddSubgroup σ.symm :=
  (TauCeti.AdditiveCode.reindex_toAddSubgroup C σ.symm).symm

/-- Membership in `permActLinear σ C` means `y ∘ σ ∈ C`. -/
@[simp, grind =]
theorem mem_permActLinear {σ : Equiv.Perm (Fin n)} {C : Submodule (ZMod p) (Fin n → ZMod p)}
    {y : Fin n → ZMod p} : y ∈ permActLinear σ C ↔ y ∘ σ ∈ C := by
  change y ∈ (permActLinear σ C).toAddSubgroup ↔ y ∘ σ ∈ C.toAddSubgroup
  rw [permActLinear_toAddSubgroup, TauCeti.AdditiveCode.mem_reindex]; rfl

/-- The identity permutation fixes every linear code. -/
@[simp]
theorem permActLinear_one (C : Submodule (ZMod p) (Fin n → ZMod p)) : permActLinear 1 C = C :=
  TauCeti.reindex_refl C

/-- Left-action composition law for `permActLinear`. -/
@[simp]
theorem permActLinear_permActLinear (π σ : Equiv.Perm (Fin n))
    (C : Submodule (ZMod p) (Fin n → ZMod p)) :
    permActLinear π (permActLinear σ C) = permActLinear (π * σ) C := by
  change TauCeti.reindex (TauCeti.reindex C σ.symm) π.symm = TauCeti.reindex C (π * σ).symm
  rw [TauCeti.reindex_reindex]; rfl

/-- Left-action multiplicativity: `permActLinear (π * σ) C = permActLinear π (permActLinear σ C)`.
-/
theorem permActLinear_mul (π σ : Equiv.Perm (Fin n)) (C : Submodule (ZMod p) (Fin n → ZMod p)) :
    permActLinear (π * σ) C = permActLinear π (permActLinear σ C) :=
  (permActLinear_permActLinear π σ C).symm

/-- Coordinate permutations fix the zero linear code. -/
@[simp]
theorem permActLinear_bot (σ : Equiv.Perm (Fin n)) :
    permActLinear σ (⊥ : Submodule (ZMod p) (Fin n → ZMod p)) = ⊥ :=
  TauCeti.reindex_bot σ.symm

/-- Coordinate permutations fix the ambient space $\mathbb{F}_p^n$. -/
@[simp]
theorem permActLinear_top (σ : Equiv.Perm (Fin n)) :
    permActLinear σ (⊤ : Submodule (ZMod p) (Fin n → ZMod p)) = ⊤ :=
  TauCeti.reindex_top σ.symm

/-- `permActLinear σ` is injective on linear codes. -/
@[simp]
theorem permActLinear_inj (σ : Equiv.Perm (Fin n)) {C D : Submodule (ZMod p) (Fin n → ZMod p)} :
    permActLinear σ C = permActLinear σ D ↔ C = D :=
  ⟨fun h ↦ by
    have h' := congrArg (permActLinear σ⁻¹) h
    simpa [permActLinear_permActLinear] using h',
   fun h ↦ h ▸ rfl⟩

/-- Applying `permActLinear σ` yields a permutation-equivalent linear code. -/
theorem isPermutationEquivalent_permActLinear (σ : Equiv.Perm (Fin n))
    (C : Submodule (ZMod p) (Fin n → ZMod p)) :
    TauCeti.IsPermutationEquivalent (permActLinear σ C) C :=
  TauCeti.isPermutationEquivalent_reindex C σ.symm

/-- Two linear codes over $\mathbb{F}_p$ of length $n$ are permutation equivalent iff some
$\sigma \in S_n$ sends one to the other via `permActLinear`. -/
theorem isPermutationEquivalent_iff_exists_permActLinear
    {C D : Submodule (ZMod p) (Fin n → ZMod p)} :
    TauCeti.IsPermutationEquivalent C D ↔ ∃ σ : Equiv.Perm (Fin n), permActLinear σ C = D := by
  rw [← TauCeti.AdditiveCode.isPermutationEquivalent_toAddSubgroup_iff,
    TauCeti.AdditiveCode.isPermutationEquivalent_iff]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e.symm, SetLike.ext fun x ↦ ?_⟩, fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, ?_⟩⟩
  · change x ∈ (permActLinear e.symm C).toAddSubgroup ↔ x ∈ D.toAddSubgroup
    rw [permActLinear_toAddSubgroup, Equiv.symm_symm, he]
  · rw [← permActLinear_toAddSubgroup, hσ]

/-- `permActLinear` preserves self-orthogonality of linear codes. -/
@[simp]
theorem isSelfOrthogonal_permActLinear_iff (σ : Equiv.Perm (Fin n))
    (C : Submodule (ZMod p) (Fin n → ZMod p)) :
    (permActLinear σ C).IsSelfOrthogonal ↔ C.IsSelfOrthogonal :=
  (isPermutationEquivalent_permActLinear σ C).isSelfOrthogonal_iff

/-- `permActLinear` preserves self-duality of linear codes. -/
@[simp]
theorem isSelfDual_permActLinear_iff (σ : Equiv.Perm (Fin n))
    (C : Submodule (ZMod p) (Fin n → ZMod p)) : (permActLinear σ C).IsSelfDual ↔ C.IsSelfDual :=
  (isPermutationEquivalent_permActLinear σ C).isSelfDual_iff

/-- `permActLinear` preserves the dimension of linear codes. -/
@[simp]
theorem finrank_permActLinear (σ : Equiv.Perm (Fin n)) (C : Submodule (ZMod p) (Fin n → ZMod p)) :
    Module.finrank (ZMod p) (permActLinear σ C) = Module.finrank (ZMod p) C :=
  TauCeti.finrank_reindex C σ.symm

/-- A linear code of length $n$ over $\mathbb{F}_p$ has dimension $n$ iff it equals
$\mathbb{F}_p^n$. -/
theorem finrank_eq_len_iff_eq_top {C : Submodule (ZMod p) (Fin n → ZMod p)} :
    Module.finrank (ZMod p) C = n ↔ C = ⊤ := by
  refine ⟨fun h ↦ Submodule.eq_top_of_finrank_eq ?_, fun h ↦ ?_⟩
  · rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; exact h
  · rw [h, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The permutation automorphism group $\mathrm{Aut}(C) \le S_n$ of a linear code $C$. -/
def permAut (C : Submodule (ZMod p) (Fin n → ZMod p)) : Subgroup (Equiv.Perm (Fin n)) :=
  TauCeti.AdditiveCode.permutationAut C.toAddSubgroup

/-- Membership in `permAut C` means `permActLinear σ C = C`. -/
@[simp, grind =]
theorem mem_permAut {C : Submodule (ZMod p) (Fin n → ZMod p)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ permAut C ↔ permActLinear σ C = C := by
  rw [permAut, TauCeti.AdditiveCode.mem_permutationAut, ← permActLinear_toAddSubgroup]
  exact ⟨fun h ↦ SetLike.ext fun x ↦ AddSubgroup.ext_iff.mp h x,
    fun h ↦ congrArg Submodule.toAddSubgroup h⟩

/-- The permutation automorphism group of the zero code is $S_n$. -/
@[simp]
theorem permAut_bot : permAut (⊥ : Submodule (ZMod p) (Fin n → ZMod p)) = ⊤ := by ext σ; simp

/-- The permutation automorphism group of the full space $\mathbb{F}_p^n$ is $S_n$. -/
@[simp]
theorem permAut_top : permAut (⊤ : Submodule (ZMod p) (Fin n → ZMod p)) = ⊤ := by ext σ; simp

/-- Setoid of permutation equivalence restricted to linear codes satisfying $P$. -/
def linearPermEquivSubSetoid (P : Submodule (ZMod p) (Fin n → ZMod p) → Prop) :
    Setoid {C : Submodule (ZMod p) (Fin n → ZMod p) // P C} where
  r C D := TauCeti.IsPermutationEquivalent C.1 D.1
  iseqv := ⟨fun C ↦ TauCeti.IsPermutationEquivalent.refl C.1,
    fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Permutation-equivalence classes of linear codes over $\mathbb{F}_p$ of length $n$
satisfying $P$. -/
abbrev LinearPermClasses (P : Submodule (ZMod p) (Fin n → ZMod p) → Prop) :=
  Quotient (linearPermEquivSubSetoid P)

/-- A set $L$ is a complete set of permutation-inequivalent representatives for a property $P$
of linear codes over $\mathbb{F}_p$ of length $n$. -/
def IsPermRepSet (P : Submodule (ZMod p) (Fin n → ZMod p) → Prop)
    (L : Set (Submodule (ZMod p) (Fin n → ZMod p))) : Prop :=
  (∀ C ∈ L, P C) ∧
  L.Pairwise (fun C₁ C₂ ↦ ¬ TauCeti.IsPermutationEquivalent C₁ C₂) ∧
  ∀ D, P D → ∃ C ∈ L, TauCeti.IsPermutationEquivalent C D

/-- The cardinality of a complete representative set $L$ equals `Nat.card (LinearPermClasses P)`. -/
theorem IsPermRepSet.natCard_eq {P : Submodule (ZMod p) (Fin n → ZMod p) → Prop}
    {L : Set (Submodule (ZMod p) (Fin n → ZMod p))} (hL : IsPermRepSet P L) :
    Nat.card L = Nat.card (LinearPermClasses P) := by
  let e : L ≃ LinearPermClasses P :=
    Equiv.ofBijective (fun C : L ↦ Quotient.mk (linearPermEquivSubSetoid P) ⟨C.1, hL.1 C.1 C.2⟩)
      ⟨fun ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ h ↦ by
        by_contra hne
        exact hL.2.1 hC₁ hC₂ (fun hEq ↦ hne (Subtype.ext hEq)) (Quotient.exact h),
       fun q ↦ Quotient.inductionOn q fun D ↦ by
        obtain ⟨C, hCL, hCD⟩ := hL.2.2 D.1 D.2
        exact ⟨⟨C, hCL⟩, Quotient.sound hCD⟩⟩
  exact Nat.card_congr e

/-- Every predicate $P$ on linear codes admits a complete set of permutation representatives. -/
theorem exists_isPermRepSet (P : Submodule (ZMod p) (Fin n → ZMod p) → Prop) :
    ∃ L : Set (Submodule (ZMod p) (Fin n → ZMod p)), IsPermRepSet P L := by
  refine ⟨Set.range (fun q : LinearPermClasses P ↦ q.out.1), ?_, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩; exact q.out.2
  · rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne heq
    have hq : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; exact Quotient.sound heq
    exact hne (congrArg (fun q : LinearPermClasses P ↦ q.out.1) hq)
  · intro D hD
    let q : LinearPermClasses P := Quotient.mk (linearPermEquivSubSetoid P) ⟨D, hD⟩
    exact ⟨q.out.1, ⟨q, rfl⟩, Quotient.exact (Quotient.out_eq q)⟩

end LinearCodes

end Papers.arxiv_2502_18069
