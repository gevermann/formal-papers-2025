module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph E. Marrow,
   "Strong Gelfand Pairs of the Dihedral and Dicyclic Groups",
   arXiv:2508.10756 (v1), https://arxiv.org/abs/2508.10756.
   Original paper copyright (c) 2025 Joseph E. Marrow, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup
public import PaperLib.GroupTheory.SpecificGroups.QuaternionSubgroup
public import PaperLib.RepresentationTheory.Induction.GelfandPair

/-!
# Definitions and Preliminary Results (`arXiv:2508.10756v1`, §§1–2)

This module exposes inside `namespace Papers.arxiv_2508_10756` the canonical definitions and
preliminary lemmas from Sections 1 and 2 of Joseph E. Marrow, *Strong Gelfand Pairs of the Dihedral
and Dicyclic Groups* (`arXiv:2508.10756v1`,
`Strong_Gelfand_Pairs_of_the_Dihedral_and_Dicyclic_Groups.tex`,
lines 86–136):

* **Gelfand pairs and strong Gelfand pairs (§1, lines 87–91; §2, line 129)**:
  `Papers.arxiv_2508_10756.IsGelfandPair`,
  `Papers.arxiv_2508_10756.IsStrongGelfandPair`,
  `Papers.arxiv_2508_10756.IsStrongGelfandSubgroup`, and their character-inner-product
  equivalences over `ℂ`.
* **Upward subgroup monotonicity (§2, Lemma 2.1, lines 121–123)**:
  `Papers.arxiv_2508_10756.not_isStrongGelfandPair_of_le` and
  `Papers.arxiv_2508_10756.not_isStrongGelfandSubgroup_of_le`.
* **Subgroup dichotomies for dihedral and dicyclic groups (§2, Lemma 2.2 `\label{dsub}` and
  Lemma 2.3 `\label{dicsub}`, lines 130–135)**:
  `Papers.arxiv_2508_10756.dihedralGroup_subgroup_isCyclic_or_dihedral`,
  `Papers.arxiv_2508_10756.dihedralGroup_subgroup_isCyclic_or_exists_dvd_dihedral`,
  `Papers.arxiv_2508_10756.quaternionGroup_subgroup_isCyclic_or_dicyclic`, and
  `Papers.arxiv_2508_10756.quaternionGroup_subgroup_isCyclic_or_exists_dvd_dicyclic`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_10756

/-! ### 1. Gelfand Pairs and Strong Gelfand Pairs (§1, lines 87–91; §2, line 129) -/

/-- A Gelfand pair `(G, H)` is a finite group `G` and a subgroup `H ≤ G` such that the trivial
character of `H` induces to a multiplicity-free complex representation of `G`. -/
abbrev IsGelfandPair (G : Type*) [Group G] (H : Subgroup G) : Prop :=
  Subgroup.IsGelfandPair G H

/-- A strong Gelfand pair `(G, H)` is a finite group `G` and a subgroup `H ≤ G` such that every
irreducible complex representation of `H` induces to a multiplicity-free representation of `G`. -/
abbrev IsStrongGelfandPair (G : Type*) [Group G] (H : Subgroup G) : Prop :=
  Subgroup.IsStrongGelfandPair G H

/-- A subgroup `H ≤ G` is a strong Gelfand subgroup if `(G, H)` is a strong Gelfand pair. -/
abbrev IsStrongGelfandSubgroup {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  Subgroup.IsStrongGelfandSubgroup H

/-- Character-pairing characterization of Gelfand pairs: `(G, H)` is a Gelfand pair if and only
if the induced trivial class function has multiplicity at most `1` in every irreducible complex
character of `G`. -/
theorem isGelfandPair_iff_characterPairing {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    IsGelfandPair G H ↔
      ∀ χ ∈ TauCeti.irreducibleCharacters ℂ G,
        ∃ m : ℕ, m ≤ 1 ∧ (Nat.card G : ℂ)⁻¹ * ∑ g : G, Subgroup.indClassFun H 1 g * χ g⁻¹ = m :=
  Subgroup.isGelfandPair_iff_characterPairing H

/-- Hermitian inner-product characterization of Gelfand pairs: `(G, H)` is a Gelfand pair if and
only if `⟨1_H ↑ G, χ⟩ ≤ 1` for every irreducible complex character `χ` of `G`. -/
theorem isGelfandPair_iff_innerProduct_le_one {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    IsGelfandPair G H ↔
      ∀ χ ∈ TauCeti.irreducibleCharacters ℂ G,
        ((Nat.card G : ℂ)⁻¹ * ∑ g : G, Subgroup.indClassFun H 1 g * star (χ g)).re ≤ 1 :=
  Subgroup.isGelfandPair_iff_innerProduct_le_one H

/-- Character-pairing characterization of strong Gelfand pairs: `(G, H)` is a strong Gelfand pair
if and only if every induced irreducible character `ψ ↑ G` (`ψ ∈ \hat{H}`) has multiplicity at
most `1` in every irreducible character `χ ∈ \hat{G}`. -/
theorem isStrongGelfandPair_iff_characterPairing {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) :
    IsStrongGelfandPair G H ↔
      ∀ ψ ∈ TauCeti.irreducibleCharacters ℂ H, ∀ χ ∈ TauCeti.irreducibleCharacters ℂ G,
        ∃ m : ℕ, m ≤ 1 ∧ (Nat.card G : ℂ)⁻¹ * ∑ g : G, Subgroup.indClassFun H ψ g * χ g⁻¹ = m :=
  Subgroup.isStrongGelfandPair_iff_characterPairing H

/-- Hermitian inner-product characterization of strong Gelfand pairs: `(G, H)` is a strong
Gelfand pair if and only if `⟨ψ ↑ G, χ⟩ ≤ 1` for all `ψ ∈ \hat{H}` and `χ ∈ \hat{G}`. -/
theorem isStrongGelfandPair_iff_innerProduct_le_one {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) :
    IsStrongGelfandPair G H ↔
      ∀ ψ ∈ TauCeti.irreducibleCharacters ℂ H, ∀ χ ∈ TauCeti.irreducibleCharacters ℂ G,
        ((Nat.card G : ℂ)⁻¹ * ∑ g : G, Subgroup.indClassFun H ψ g * star (χ g)).re ≤ 1 :=
  Subgroup.isStrongGelfandPair_iff_innerProduct_le_one H

/-! ### 2. Subgroup Monotonicity and Subgroup Dichotomies (§2, Lemmas 2.1–2.3) -/

/-- Upward subgroup monotonicity for strong Gelfand pairs: if `K ≤ H ≤ G` and `(G, H)` is not
a strong Gelfand pair, then neither is `(G, K)`. -/
theorem not_isStrongGelfandPair_of_le {G : Type*} [Group G] {K H : Subgroup G} (hKH : K ≤ H)
    (hGH : ¬ IsStrongGelfandPair G H) : ¬ IsStrongGelfandPair G K :=
  Subgroup.not_isStrongGelfandPair_of_le hKH hGH

/-- Contrapositive upward monotonicity in terms of strong Gelfand subgroups: if `K ≤ H` and `H`
is not a strong Gelfand subgroup of `G`, then neither is `K`. -/
theorem not_isStrongGelfandSubgroup_of_le {G : Type*} [Group G] {K H : Subgroup G} (hKH : K ≤ H)
    (hH : ¬ IsStrongGelfandSubgroup H) : ¬ IsStrongGelfandSubgroup K :=
  Subgroup.not_isStrongGelfandSubgroup_of_le hKH hH

/-- Subgroup dichotomy for dihedral groups: every subgroup of `DihedralGroup n` is either cyclic
or isomorphic to a dihedral group `DihedralGroup d`. -/
theorem dihedralGroup_subgroup_isCyclic_or_dihedral (n : ℕ) (H : Subgroup (DihedralGroup n)) :
    IsCyclic H ∨ ∃ d : ℕ, Nonempty (H ≃* DihedralGroup d) :=
  DihedralGroup.isCyclic_or_nonempty_mulEquiv_dihedralGroup n H

/-- Divisor-refined subgroup dichotomy for dihedral groups with `0 < n`: every subgroup of
`DihedralGroup n` is either cyclic or isomorphic to `DihedralGroup d` for some divisor `d ∣ n`
with `2 ≤ d`. -/
theorem dihedralGroup_subgroup_isCyclic_or_exists_dvd_dihedral {n : ℕ} (hn : 0 < n)
    (H : Subgroup (DihedralGroup n)) :
    IsCyclic H ∨ ∃ d : ℕ, 2 ≤ d ∧ d ∣ n ∧ Nonempty (H ≃* DihedralGroup d) :=
  DihedralGroup.isCyclic_or_exists_dvd_mulEquiv_dihedralGroup hn H

/-- Subgroup dichotomy for dicyclic groups: every subgroup of `QuaternionGroup n` is either cyclic
or isomorphic to a dicyclic group `QuaternionGroup d`. -/
theorem quaternionGroup_subgroup_isCyclic_or_dicyclic (n : ℕ)
    (H : Subgroup (QuaternionGroup n)) :
    IsCyclic H ∨ ∃ d : ℕ, Nonempty (H ≃* QuaternionGroup d) :=
  QuaternionGroup.isCyclic_or_nonempty_mulEquiv_quaternionGroup n H

/-- Divisor-refined subgroup dichotomy for dicyclic groups with `0 < n`: every subgroup of
`QuaternionGroup n` is either cyclic or isomorphic to `QuaternionGroup d` for some divisor `d ∣ n`
with `2 ≤ d`. -/
theorem quaternionGroup_subgroup_isCyclic_or_exists_dvd_dicyclic {n : ℕ} (hn : 0 < n)
    (H : Subgroup (QuaternionGroup n)) :
    IsCyclic H ∨ ∃ d : ℕ, 2 ≤ d ∧ d ∣ n ∧ Nonempty (H ≃* QuaternionGroup d) :=
  QuaternionGroup.isCyclic_or_exists_dvd_mulEquiv_quaternionGroup hn H

end Papers.arxiv_2508_10756

end
