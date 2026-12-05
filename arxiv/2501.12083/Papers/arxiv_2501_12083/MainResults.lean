module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaimei Huang, Sherry H. F. Yan, "Further
   results on $r$-Euler-Mahonian statistics", arXiv:2501.12083,
   https://arxiv.org/abs/2501.12083v1, DOI: https://doi.org/10.1016/j.aam.2025.102882. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12083.Alpha
public import Papers.arxiv_2501_12083.Beta
public import Papers.arxiv_2501_12083.BetaStar
public import Papers.arxiv_2501_12083.GammaDen
public import Papers.arxiv_2501_12083.GammaProofs
public import Papers.arxiv_2501_12083.Delta
public import PaperLib.Combinatorics.Enumerative.EulerMahonian.ADenert
public import PaperLib.Combinatorics.Enumerative.EulerMahonian.RawlingsInsertion
public import PaperLib.Combinatorics.Enumerative.Mahonian.Basic

/-!
# Main Theorems for `arxiv-2501.12083`: Liu's Conjectures and Theorem 1.3

This module assembles the piecewise bijections $\phi^{\den}_{n,g,\ell}$ (Theorem 3.1) and
$\psi^{\den}_{n,g,\ell}$ (Theorem 4.5) on
`Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1))` and derives the main equidistribution
theorems of Kaimei Huang and Sherry H. F. Yan, *Further results on $r$-Euler-Mahonian
statistics* (`arXiv:2501.12083v1`):

* **Conjecture 1.2 / Conjecture 2 of Liu**:
  `(gGapLevelExcedanceCount · g ℓ, gGapLevelDenert · g ℓ)` is `(g + ℓ - 1)`-Euler-Mahonian
  for all `1 ≤ g` and `1 ≤ ℓ`.
* **Conjecture 1.1 / Conjecture 1 of Liu**:
  `(gGapLevelExcedanceCount · 1 ℓ, gGapLevelDenert · 1 ℓ)` is `ℓ`-Euler-Mahonian for all
  `1 ≤ ℓ`.
* **Theorem 1.3**:
  `(gGapLevelExcedanceCount · g ℓ, gGapLevelDenert · g (g + ℓ))` is `(g + ℓ - 1)`-Euler-Mahonian
  for all `1 ≤ g` and `1 ≤ ℓ`.
* Classical specializations: `(excedanceCount, gGapLevelDenert · 1 1)` vs
  `(descentCount, majorIndex)`, MacMahon's equidistribution, and Rawlings's / Liu's insertion
  recurrences.

All declarations live strictly in `namespace Papers.arxiv_2501_12083` under standard Lean axioms.

## Main declarations

* `phiDen`, `gapLevelExc_phiDen`, `gapLevelDen_phiDen`, `phiDen_injective`, `phiDenEquiv`,
  `sum_perm_succ_gapLevelExc_gapLevelDen`: Theorem 3.1.
* `psiDen`, `gapLevelExc_psiDen`, `gapLevelDen_add_psiDen`, `psiDen_injective`, `psiDenEquiv`,
  `sum_perm_succ_gapLevelExc_gapLevelDen_add`: Theorem 4.5.
* `conjecture2`, `conjecture1`, `theorem1_3`, `sum_pow_gapLevelExc_gapLevelDen_eq`,
  `sum_pow_gapLevelExc_gapLevelDen_add_eq`: main $r$-Euler-Mahonian equidistribution theorems.
* `den_maj_equidistributed`, `sum_pow_den_eq_sum_pow_maj`,
  `sum_pow_inv_eq_sum_pow_maj_eq_qFactorial`, `rawlings_lemma`, `liu_lemma`: specializations and
  background recurrences.

## Source correspondence

- `main.tex` (`arXiv:2501.12083v1`):
  - L129--167: MacMahon and Denert--Foata--Zeilberger.
  - L205--216: main equidistribution results.
  - L305--378: Rawlings's and Liu's insertion lemmas.
  - L442--458, L1473--1505: Theorem 3.1 and
    proof of Conjecture 2.
  - L1628--1665: Theorem 4.5 and proof
    of Theorem 1.3.

## Formalization Notes

None for the statements and proofs in this module; see `Step1Counting` and `GammaProofs` (and
`README.md#formalization-notes`) for upstream lemma hypotheses corrected prior to Theorem 3.1.
-/

public section

namespace Papers.arxiv_2501_12083

open Equiv

/-! ### Section 1: Theorem 3.1 — The Bijection $\phi^{\den}_{n,g,\ell}$ -/

section Theorem31

variable {m : ℕ}

/-- The piecewise insertion map $\phi^{\den}_{m+1, g, \ell}$ combining `alphaMap`, `betaMap`,
`gammaMap`, and `deltaMap` across the four-way partition `X ⊔ Y ⊔ Z ⊔ W`. -/
noncomputable def phiDen (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) : Perm (Fin (m + 1)) := by
  classical
  exact if InDomainX g ℓ hg hℓ hn π c then alphaMap g ℓ hg hℓ hn π c
    else if InDomainY g ℓ hg hℓ hn π c then betaMap g ℓ hg hℓ hn π c
    else if InDomainZ g ℓ hg hℓ hn π c then gammaMap g ℓ hg hℓ hn π c
    else deltaMap g ℓ hg hℓ hn π c

theorem phiDen_def (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    phiDen g ℓ hg hℓ hn π c =
      @ite _ (InDomainX g ℓ hg hℓ hn π c) (Classical.propDecidable _)
        (alphaMap g ℓ hg hℓ hn π c)
        (@ite _ (InDomainY g ℓ hg hℓ hn π c) (Classical.propDecidable _)
          (betaMap g ℓ hg hℓ hn π c)
          (@ite _ (InDomainZ g ℓ hg hℓ hn π c) (Classical.propDecidable _)
            (gammaMap g ℓ hg hℓ hn π c)
            (deltaMap g ℓ hg hℓ hn π c))) := by
  rfl

theorem phiDen_of_inDomainX {g ℓ : ℕ} {hg : 1 ≤ g} {hℓ : 1 ≤ ℓ} {hn : g + ℓ ≤ m + 1}
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hX : InDomainX g ℓ hg hℓ hn π c) :
    phiDen g ℓ hg hℓ hn π c = alphaMap g ℓ hg hℓ hn π c := by
  classical
  rw [phiDen_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hX h

theorem phiDen_of_inDomainY {g ℓ : ℕ} {hg : 1 ≤ g} {hℓ : 1 ≤ ℓ} {hn : g + ℓ ≤ m + 1}
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hY : InDomainY g ℓ hg hℓ hn π c) :
    phiDen g ℓ hg hℓ hn π c = betaMap g ℓ hg hℓ hn π c := by
  classical
  rw [phiDen_def]
  rw [ite_eq_right_iff.mpr fun hX ↦ (not_inDomainX_and_inDomainY ⟨hX, hY⟩).elim,
    ite_eq_left_iff.mpr fun h ↦ absurd hY h]

theorem phiDen_of_inDomainZ {g ℓ : ℕ} {hg : 1 ≤ g} {hℓ : 1 ≤ ℓ} {hn : g + ℓ ≤ m + 1}
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hZ : InDomainZ g ℓ hg hℓ hn π c) :
    phiDen g ℓ hg hℓ hn π c = gammaMap g ℓ hg hℓ hn π c := by
  classical
  rw [phiDen_def]
  rw [ite_eq_right_iff.mpr fun hX ↦ (not_inDomainX_and_inDomainZ ⟨hX, hZ⟩).elim,
    ite_eq_right_iff.mpr fun hY ↦ (not_inDomainY_and_inDomainZ ⟨hY, hZ⟩).elim,
    ite_eq_left_iff.mpr fun h ↦ absurd hZ h]

theorem phiDen_of_inDomainW {g ℓ : ℕ} {hg : 1 ≤ g} {hℓ : 1 ≤ ℓ} {hn : g + ℓ ≤ m + 1}
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hW : InDomainW g ℓ hg hℓ hn π c) :
    phiDen g ℓ hg hℓ hn π c = deltaMap g ℓ hg hℓ hn π c := by
  classical
  rw [phiDen_def]
  rw [ite_eq_right_iff.mpr fun hX ↦ (not_inDomainX_and_inDomainW ⟨hX, hW⟩).elim,
    ite_eq_right_iff.mpr fun hY ↦ (not_inDomainY_and_inDomainW ⟨hY, hW⟩).elim,
    ite_eq_right_iff.mpr fun hZ ↦ (not_inDomainZ_and_inDomainW ⟨hZ, hW⟩).elim]

private lemma not_mem_denRemSpaces_of_mem_prefixBStar (π : Perm (Fin m)) (g ℓ : ℕ)
    {x : Fin m} (hx : x ∈ prefixBStar π g ℓ) : x.castSucc ∉ denRemSpaces π g ℓ := fun hmem ↦
  ((mem_denRemSpaces_iff π g ℓ x.castSucc).mp hmem).2.1 x hx rfl

/-- **Equation `(3.1)`**: `gGapLevelExcedanceCount g ℓ` recurrence for
`phiDen`. -/
theorem gapLevelExc_phiDen {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    (phiDen g ℓ hg hℓ hn π c).gGapLevelExcedanceCount g ℓ =
      if c.val ≤ π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2 then
        π.gGapLevelExcedanceCount g ℓ
      else π.gGapLevelExcedanceCount g ℓ + 1 := by
  rcases inDomain_four_exhaustive g ℓ hg hℓ hn π c with hX | hY | hZ | hW
  · rw [phiDen_of_inDomainX hX, gapLevelExc_alphaMap hg hℓ hn hX]
    obtain ⟨x, hxA, rfl⟩ := (inDomainX_iff g ℓ hg hℓ hn π c).mp hX
    have hrem : x.castSucc ∈ denRemSpaces π g ℓ :=
      (mem_denRemSpaces_iff_cases π hℓ hn x.castSucc).mpr (Or.inl ⟨x, hxA, rfl⟩)
    have hnot :
        ¬ (denLabel π g ℓ hg hℓ hn x.castSucc).val ≤
          π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2 :=
      fun hle ↦ ((denLabel_le_threshold_iff π hg hℓ hn x.castSucc).mp hle) hrem
    exact (ite_eq_right_iff.mpr fun hle ↦ absurd hle hnot).symm
  · rw [phiDen_of_inDomainY hY, gapLevelExc_betaMap hg hℓ hn hY]
    obtain ⟨x, hxB, rfl⟩ := (inDomainY_iff g ℓ hg hℓ hn π c).mp hY
    have hxBS : x ∈ prefixBStar π g ℓ := by
      rw [prefixBStar_eq_union]; exact Finset.mem_union_left _ hxB
    have hle :
        (denLabel π g ℓ hg hℓ hn x.castSucc).val ≤
          π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2 :=
      (denLabel_le_threshold_iff π hg hℓ hn x.castSucc).mpr
        (not_mem_denRemSpaces_of_mem_prefixBStar π g ℓ hxBS)
    exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot).symm
  · rw [phiDen_of_inDomainZ hZ, gapLevelExc_gammaMap hg hℓ hn hZ]
    obtain ⟨x, hxC, rfl⟩ := (inDomainZ_iff g ℓ hg hℓ hn π c).mp hZ
    have hxBS : x ∈ prefixBStar π g ℓ := by
      rw [prefixBStar_eq_union]; exact Finset.mem_union_right _ hxC
    have hle :
        (denLabel π g ℓ hg hℓ hn x.castSucc).val ≤
          π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2 :=
      (denLabel_le_threshold_iff π hg hℓ hn x.castSucc).mpr
        (not_mem_denRemSpaces_of_mem_prefixBStar π g ℓ hxBS)
    exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot).symm
  · rw [phiDen_of_inDomainW hW, gapLevelExc_deltaMap hg hℓ hn hW]

/-- **Equation `(3.2)`**: `phiDen` increments `gGapLevelDenert g ℓ` by
`c.val`. -/
theorem gapLevelDen_phiDen {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    (phiDen g ℓ hg hℓ hn π c).gGapLevelDenert g ℓ = π.gGapLevelDenert g ℓ + c.val := by
  rcases inDomain_four_exhaustive g ℓ hg hℓ hn π c with hX | hY | hZ | hW
  · rw [phiDen_of_inDomainX hX, gapLevelDen_alphaMap hg hℓ hn hX]
  · rw [phiDen_of_inDomainY hY, gapLevelDen_betaMap hg hℓ hn hY]
  · rw [phiDen_of_inDomainZ hZ, gapLevelDen_gammaMap hg hℓ hn hZ]
  · rw [phiDen_of_inDomainW hW, gapLevelDen_deltaMap hg hℓ hn hW]

/-- `phiDen` is injective on `Perm (Fin m) × Fin (m + 1)`. -/
theorem phiDen_injective {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) :
    Function.Injective (fun p : Perm (Fin m) × Fin (m + 1) ↦ phiDen g ℓ hg hℓ hn p.1 p.2) := by
  rintro ⟨π₁, c₁⟩ ⟨π₂, c₂⟩ heq
  dsimp only at heq
  rcases inDomain_four_exhaustive g ℓ hg hℓ hn π₁ c₁ with hX₁ | hY₁ | hZ₁ | hW₁ <;>
    rcases inDomain_four_exhaustive g ℓ hg hℓ hn π₂ c₂ with hX₂ | hY₂ | hZ₂ | hW₂
  · rw [phiDen_of_inDomainX hX₁, phiDen_of_inDomainX hX₂] at heq
    exact alphaMap_injOn hg hℓ hn hX₁ hX₂ heq
  · exfalso
    have h1 := alphaMap_mem_inPermSet1 hg hℓ hn hX₁
    have h2 := betaMap_mem_inPermSet2 hg hℓ hn hY₂
    rw [← phiDen_of_inDomainX hX₁, heq, phiDen_of_inDomainY hY₂] at h1
    exact not_inPermSet1_and_inPermSet2 ⟨h1, h2⟩
  · exfalso
    have h1 := alphaMap_mem_inPermSet1 hg hℓ hn hX₁
    have h3 := gammaMap_mem_inPermSet3 hg hℓ hn hZ₂
    rw [← phiDen_of_inDomainX hX₁, heq, phiDen_of_inDomainZ hZ₂] at h1
    exact not_inPermSet1_and_inPermSet3 ⟨h1, h3⟩
  · exfalso
    have h1 := alphaMap_mem_inPermSet1 hg hℓ hn hX₁
    have h4 := deltaMap_mem_not_inPermSet hg hℓ hn hW₂
    rw [← phiDen_of_inDomainX hX₁, heq, phiDen_of_inDomainW hW₂] at h1
    exact not_inPermSet1_and_not_inPermSet ⟨h1, h4⟩
  · exfalso
    have h2 := betaMap_mem_inPermSet2 hg hℓ hn hY₁
    have h1 := alphaMap_mem_inPermSet1 hg hℓ hn hX₂
    rw [← phiDen_of_inDomainY hY₁, heq, phiDen_of_inDomainX hX₂] at h2
    exact not_inPermSet1_and_inPermSet2 ⟨h1, h2⟩
  · rw [phiDen_of_inDomainY hY₁, phiDen_of_inDomainY hY₂] at heq
    exact betaMap_injOn hg hℓ hn hY₁ hY₂ heq
  · exfalso
    have h2 := betaMap_mem_inPermSet2 hg hℓ hn hY₁
    have h3 := gammaMap_mem_inPermSet3 hg hℓ hn hZ₂
    rw [← phiDen_of_inDomainY hY₁, heq, phiDen_of_inDomainZ hZ₂] at h2
    exact not_inPermSet2_and_inPermSet3 ⟨h2, h3⟩
  · exfalso
    have h2 := betaMap_mem_inPermSet2 hg hℓ hn hY₁
    have h4 := deltaMap_mem_not_inPermSet hg hℓ hn hW₂
    rw [← phiDen_of_inDomainY hY₁, heq, phiDen_of_inDomainW hW₂] at h2
    exact not_inPermSet2_and_not_inPermSet ⟨h2, h4⟩
  · exfalso
    have h3 := gammaMap_mem_inPermSet3 hg hℓ hn hZ₁
    have h1 := alphaMap_mem_inPermSet1 hg hℓ hn hX₂
    rw [← phiDen_of_inDomainZ hZ₁, heq, phiDen_of_inDomainX hX₂] at h3
    exact not_inPermSet1_and_inPermSet3 ⟨h1, h3⟩
  · exfalso
    have h3 := gammaMap_mem_inPermSet3 hg hℓ hn hZ₁
    have h2 := betaMap_mem_inPermSet2 hg hℓ hn hY₂
    rw [← phiDen_of_inDomainZ hZ₁, heq, phiDen_of_inDomainY hY₂] at h3
    exact not_inPermSet2_and_inPermSet3 ⟨h2, h3⟩
  · rw [phiDen_of_inDomainZ hZ₁, phiDen_of_inDomainZ hZ₂] at heq
    exact gammaMap_injOn hg hℓ hn hZ₁ hZ₂ heq
  · exfalso
    have h3 := gammaMap_mem_inPermSet3 hg hℓ hn hZ₁
    have h4 := deltaMap_mem_not_inPermSet hg hℓ hn hW₂
    rw [← phiDen_of_inDomainZ hZ₁, heq, phiDen_of_inDomainW hW₂] at h3
    exact not_inPermSet3_and_not_inPermSet ⟨h3, h4⟩
  · exfalso
    have h4 := deltaMap_mem_not_inPermSet hg hℓ hn hW₁
    have h1 := alphaMap_mem_inPermSet1 hg hℓ hn hX₂
    rw [← phiDen_of_inDomainW hW₁, heq, phiDen_of_inDomainX hX₂] at h4
    exact not_inPermSet1_and_not_inPermSet ⟨h1, h4⟩
  · exfalso
    have h4 := deltaMap_mem_not_inPermSet hg hℓ hn hW₁
    have h2 := betaMap_mem_inPermSet2 hg hℓ hn hY₂
    rw [← phiDen_of_inDomainW hW₁, heq, phiDen_of_inDomainY hY₂] at h4
    exact not_inPermSet2_and_not_inPermSet ⟨h2, h4⟩
  · exfalso
    have h4 := deltaMap_mem_not_inPermSet hg hℓ hn hW₁
    have h3 := gammaMap_mem_inPermSet3 hg hℓ hn hZ₂
    rw [← phiDen_of_inDomainW hW₁, heq, phiDen_of_inDomainZ hZ₂] at h4
    exact not_inPermSet3_and_not_inPermSet ⟨h3, h4⟩
  · rw [phiDen_of_inDomainW hW₁, phiDen_of_inDomainW hW₂] at heq
    exact deltaMap_injOn hg hℓ hn hW₁ hW₂ heq

/-- **Theorem 3.1**: the bijection
$\phi^{\den}_{m+1,g,\ell} : \mathfrak{S}_m \times \{0, \dots, m\} \simeq \mathfrak{S}_{m+1}$
for `1 ≤ g`, `1 ≤ ℓ`, and `g + ℓ ≤ m + 1`. -/
noncomputable def phiDenEquiv (m g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) :
    Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1)) :=
  Equiv.ofBijective (fun p : Perm (Fin m) × Fin (m + 1) ↦ phiDen g ℓ hg hℓ hn p.1 p.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨phiDen_injective hg hℓ hn, by
        simp [Fintype.card_perm, Nat.factorial_succ, mul_comm]⟩)

theorem phiDenEquiv_apply {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    phiDenEquiv m g ℓ hg hℓ hn (π, c) = phiDen g ℓ hg hℓ hn π c := by
  rfl

theorem gapLevelExc_phiDenEquiv {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    (phiDenEquiv m g ℓ hg hℓ hn (π, c)).gGapLevelExcedanceCount g ℓ =
      if c.val ≤ π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2 then
        π.gGapLevelExcedanceCount g ℓ
      else π.gGapLevelExcedanceCount g ℓ + 1 :=
  gapLevelExc_phiDen hg hℓ hn π c

theorem gapLevelDen_phiDenEquiv {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    (phiDenEquiv m g ℓ hg hℓ hn (π, c)).gGapLevelDenert g ℓ = π.gGapLevelDenert g ℓ + c.val :=
  gapLevelDen_phiDen hg hℓ hn π c

/-- Bivariate step summation recurrence for `(gGapLevelExcedanceCount · g ℓ, gGapLevelDenert · g ℓ)`
via `phiDenEquiv`. -/
theorem sum_perm_succ_gapLevelExc_gapLevelDen {M : Type*} [AddCommMonoid M] {m g ℓ : ℕ}
    (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) (f : ℕ → ℕ → M) :
    ∑ τ : Perm (Fin (m + 1)),
        f (τ.gGapLevelExcedanceCount g ℓ) (τ.gGapLevelDenert g ℓ) =
      ∑ π : Perm (Fin m), ∑ c : Fin (m + 1),
        if c.val ≤ π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2 then
          f (π.gGapLevelExcedanceCount g ℓ) (π.gGapLevelDenert g ℓ + c.val)
        else
          f (π.gGapLevelExcedanceCount g ℓ + 1) (π.gGapLevelDenert g ℓ + c.val) := by
  rw [← (phiDenEquiv m g ℓ hg hℓ hn).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [phiDenEquiv_apply, gapLevelExc_phiDen, gapLevelDen_phiDen]
  split_ifs <;> rfl

end Theorem31

/-! ### Section 2: Theorem 4.5 — The Bijection $\psi^{\den}_{n,g,\ell}$ -/

section Theorem45

variable {m : ℕ}

/-- The piecewise insertion map $\psi^{\den}_{m+1, g, \ell}$ combining `alphaMap`, `betaStarMap`,
and `deltaMap` across the three-way partition `X ⊔ Y* ⊔ W`. -/
noncomputable def psiDen (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) : Perm (Fin (m + 1)) := by
  classical
  exact if InDomainX g ℓ hg hℓ hn π c then alphaMap g ℓ hg hℓ hn π c
    else if InDomainYStar g ℓ hg hℓ hn π c then betaStarMap g ℓ hg hℓ hn π c
    else deltaMap g ℓ hg hℓ hn π c

theorem psiDen_def (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    psiDen g ℓ hg hℓ hn π c =
      @ite _ (InDomainX g ℓ hg hℓ hn π c) (Classical.propDecidable _)
        (alphaMap g ℓ hg hℓ hn π c)
        (@ite _ (InDomainYStar g ℓ hg hℓ hn π c) (Classical.propDecidable _)
          (betaStarMap g ℓ hg hℓ hn π c)
          (deltaMap g ℓ hg hℓ hn π c)) := by
  rfl

theorem psiDen_of_inDomainX {g ℓ : ℕ} {hg : 1 ≤ g} {hℓ : 1 ≤ ℓ} {hn : g + ℓ ≤ m + 1}
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hX : InDomainX g ℓ hg hℓ hn π c) :
    psiDen g ℓ hg hℓ hn π c = alphaMap g ℓ hg hℓ hn π c := by
  classical
  rw [psiDen_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hX h

theorem psiDen_of_inDomainYStar {g ℓ : ℕ} {hg : 1 ≤ g} {hℓ : 1 ≤ ℓ} {hn : g + ℓ ≤ m + 1}
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hYS : InDomainYStar g ℓ hg hℓ hn π c) :
    psiDen g ℓ hg hℓ hn π c = betaStarMap g ℓ hg hℓ hn π c := by
  classical
  rw [psiDen_def]
  rw [ite_eq_right_iff.mpr fun hX ↦ (not_inDomainX_and_inDomainYStar ⟨hX, hYS⟩).elim,
    ite_eq_left_iff.mpr fun h ↦ absurd hYS h]

theorem psiDen_of_inDomainW {g ℓ : ℕ} {hg : 1 ≤ g} {hℓ : 1 ≤ ℓ} {hn : g + ℓ ≤ m + 1}
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hW : InDomainW g ℓ hg hℓ hn π c) :
    psiDen g ℓ hg hℓ hn π c = deltaMap g ℓ hg hℓ hn π c := by
  classical
  rw [psiDen_def]
  rw [ite_eq_right_iff.mpr fun hX ↦ (not_inDomainX_and_inDomainW ⟨hX, hW⟩).elim,
    ite_eq_right_iff.mpr fun hYS ↦ (not_inDomainYStar_and_inDomainW ⟨hYS, hW⟩).elim]

/-- **Equation `(4.9)`**: `gGapLevelExcedanceCount g ℓ` recurrence for
`psiDen`. -/
theorem gapLevelExc_psiDen {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    (psiDen g ℓ hg hℓ hn π c).gGapLevelExcedanceCount g ℓ =
      if c.val ≤ π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2 then
        π.gGapLevelExcedanceCount g ℓ
      else π.gGapLevelExcedanceCount g ℓ + 1 := by
  rcases inDomain_three_exhaustive g ℓ hg hℓ hn π c with hX | hYS | hW
  · rw [psiDen_of_inDomainX hX, gapLevelExc_alphaMap hg hℓ hn hX]
    obtain ⟨x, hxA, rfl⟩ := (inDomainX_iff g ℓ hg hℓ hn π c).mp hX
    have hrem : x.castSucc ∈ denRemSpaces π g ℓ :=
      (mem_denRemSpaces_iff_cases π hℓ hn x.castSucc).mpr (Or.inl ⟨x, hxA, rfl⟩)
    have hnot :
        ¬ (denLabel π g ℓ hg hℓ hn x.castSucc).val ≤
          π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2 :=
      fun hle ↦ ((denLabel_le_threshold_iff π hg hℓ hn x.castSucc).mp hle) hrem
    exact (ite_eq_right_iff.mpr fun hle ↦ absurd hle hnot).symm
  · rw [psiDen_of_inDomainYStar hYS, gapLevelExc_betaStarMap hg hℓ hn hYS]
    obtain ⟨x, hxBS, rfl⟩ := (inDomainYStar_iff g ℓ hg hℓ hn π c).mp hYS
    have hle :
        (addLevelDenLabel π g ℓ hg hℓ hn x.castSucc).val ≤
          π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2 :=
      (addLevelDenLabel_le_threshold_iff π hg hℓ hn x.castSucc).mpr
        (not_mem_denRemSpaces_of_mem_prefixBStar π g ℓ hxBS)
    exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot).symm
  · rw [psiDen_of_inDomainW hW, gapLevelExc_deltaMap hg hℓ hn hW]

/-- **Equation `(4.10)`**: `psiDen` increments `gGapLevelDenert g (g + ℓ)` by
`c.val`. -/
theorem gapLevelDen_add_psiDen {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    (psiDen g ℓ hg hℓ hn π c).gGapLevelDenert g (g + ℓ) = π.gGapLevelDenert g (g + ℓ) + c.val := by
  rcases inDomain_three_exhaustive g ℓ hg hℓ hn π c with hX | hYS | hW
  · rw [psiDen_of_inDomainX hX, gapLevelDen_add_alphaMap hg hℓ hn hX]
  · rw [psiDen_of_inDomainYStar hYS, gapLevelDen_add_betaStarMap hg hℓ hn hYS]
  · rw [psiDen_of_inDomainW hW, gapLevelDen_add_deltaMap hg hℓ hn hW]

/-- `psiDen` is injective on `Perm (Fin m) × Fin (m + 1)`. -/
theorem psiDen_injective {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) :
    Function.Injective (fun p : Perm (Fin m) × Fin (m + 1) ↦ psiDen g ℓ hg hℓ hn p.1 p.2) := by
  rintro ⟨π₁, c₁⟩ ⟨π₂, c₂⟩ heq
  dsimp only at heq
  rcases inDomain_three_exhaustive g ℓ hg hℓ hn π₁ c₁ with hX₁ | hYS₁ | hW₁ <;>
    rcases inDomain_three_exhaustive g ℓ hg hℓ hn π₂ c₂ with hX₂ | hYS₂ | hW₂
  · rw [psiDen_of_inDomainX hX₁, psiDen_of_inDomainX hX₂] at heq
    exact alphaMap_injOn hg hℓ hn hX₁ hX₂ heq
  · exfalso
    have h1 := alphaMap_mem_inPermSet1 hg hℓ hn hX₁
    have h2 := betaStarMap_mem_inPermSet_diff hg hℓ hn hYS₂
    rw [← psiDen_of_inDomainX hX₁, heq, psiDen_of_inDomainYStar hYS₂] at h1
    exact h2.2 h1
  · exfalso
    have h1 := alphaMap_mem_inPermSet1 hg hℓ hn hX₁
    have h3 := deltaMap_mem_not_inPermSet hg hℓ hn hW₂
    rw [← psiDen_of_inDomainX hX₁, heq, psiDen_of_inDomainW hW₂] at h1
    exact not_inPermSet1_and_not_inPermSet ⟨h1, h3⟩
  · exfalso
    have h2 := betaStarMap_mem_inPermSet_diff hg hℓ hn hYS₁
    have h1 := alphaMap_mem_inPermSet1 hg hℓ hn hX₂
    rw [← psiDen_of_inDomainYStar hYS₁, heq, psiDen_of_inDomainX hX₂] at h2
    exact h2.2 h1
  · rw [psiDen_of_inDomainYStar hYS₁, psiDen_of_inDomainYStar hYS₂] at heq
    exact betaStarMap_injOn hg hℓ hn hYS₁ hYS₂ heq
  · exfalso
    have h2 := betaStarMap_mem_inPermSet_diff hg hℓ hn hYS₁
    have h3 := deltaMap_mem_not_inPermSet hg hℓ hn hW₂
    rw [← psiDen_of_inDomainYStar hYS₁, heq, psiDen_of_inDomainW hW₂] at h2
    exact h3 h2.1
  · exfalso
    have h3 := deltaMap_mem_not_inPermSet hg hℓ hn hW₁
    have h1 := alphaMap_mem_inPermSet1 hg hℓ hn hX₂
    rw [← psiDen_of_inDomainW hW₁, heq, psiDen_of_inDomainX hX₂] at h3
    exact not_inPermSet1_and_not_inPermSet ⟨h1, h3⟩
  · exfalso
    have h3 := deltaMap_mem_not_inPermSet hg hℓ hn hW₁
    have h2 := betaStarMap_mem_inPermSet_diff hg hℓ hn hYS₂
    rw [← psiDen_of_inDomainW hW₁, heq, psiDen_of_inDomainYStar hYS₂] at h3
    exact h3 h2.1
  · rw [psiDen_of_inDomainW hW₁, psiDen_of_inDomainW hW₂] at heq
    exact deltaMap_injOn hg hℓ hn hW₁ hW₂ heq

/-- **Theorem 4.5**: the bijection
$\psi^{\den}_{m+1,g,\ell} : \mathfrak{S}_m \times \{0, \dots, m\} \simeq \mathfrak{S}_{m+1}$
for `1 ≤ g`, `1 ≤ ℓ`, and `g + ℓ ≤ m + 1`. -/
noncomputable def psiDenEquiv (m g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) :
    Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1)) :=
  Equiv.ofBijective (fun p : Perm (Fin m) × Fin (m + 1) ↦ psiDen g ℓ hg hℓ hn p.1 p.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨psiDen_injective hg hℓ hn, by
        simp [Fintype.card_perm, Nat.factorial_succ, mul_comm]⟩)

theorem psiDenEquiv_apply {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    psiDenEquiv m g ℓ hg hℓ hn (π, c) = psiDen g ℓ hg hℓ hn π c := by
  rfl

theorem gapLevelExc_psiDenEquiv {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    (psiDenEquiv m g ℓ hg hℓ hn (π, c)).gGapLevelExcedanceCount g ℓ =
      if c.val ≤ π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2 then
        π.gGapLevelExcedanceCount g ℓ
      else π.gGapLevelExcedanceCount g ℓ + 1 :=
  gapLevelExc_psiDen hg hℓ hn π c

theorem gapLevelDen_add_psiDenEquiv {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    (psiDenEquiv m g ℓ hg hℓ hn (π, c)).gGapLevelDenert g (g + ℓ) =
      π.gGapLevelDenert g (g + ℓ) + c.val :=
  gapLevelDen_add_psiDen hg hℓ hn π c

/-- Bivariate step summation recurrence for
`(gGapLevelExcedanceCount · g ℓ, gGapLevelDenert · g (g + ℓ))` via `psiDenEquiv`. -/
theorem sum_perm_succ_gapLevelExc_gapLevelDen_add {M : Type*} [AddCommMonoid M] {m g ℓ : ℕ}
    (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) (f : ℕ → ℕ → M) :
    ∑ τ : Perm (Fin (m + 1)),
        f (τ.gGapLevelExcedanceCount g ℓ) (τ.gGapLevelDenert g (g + ℓ)) =
      ∑ π : Perm (Fin m), ∑ c : Fin (m + 1),
        if c.val ≤ π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2 then
          f (π.gGapLevelExcedanceCount g ℓ) (π.gGapLevelDenert g (g + ℓ) + c.val)
        else
          f (π.gGapLevelExcedanceCount g ℓ + 1) (π.gGapLevelDenert g (g + ℓ) + c.val) := by
  rw [← (psiDenEquiv m g ℓ hg hℓ hn).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [psiDenEquiv_apply, gapLevelExc_psiDen, gapLevelDen_add_psiDen]
  split_ifs <;> rfl

end Theorem45

/-! ### Section 3: Main $r$-Euler-Mahonian Equidistribution Theorems -/

section MainTheorems

/-- **Conjecture 1.2 / Conjecture 2 of Liu**: for all `1 ≤ g` and `1 ≤ ℓ`, the
pair `(gGapLevelExcedanceCount · g ℓ, gGapLevelDenert · g ℓ)` is `(g + ℓ - 1)`-Euler-Mahonian.
-/
theorem conjecture2 {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) :
    Perm.IsREulerMahonian (g + ℓ - 1)
      (fun _ σ ↦ (σ.gGapLevelExcedanceCount g ℓ, σ.gGapLevelDenert g ℓ)) := by
  intro n
  induction n with
  | zero =>
    dsimp only
    have hfst :
        (fun σ : Perm (Fin 0) ↦
          (σ.gGapLevelExcedanceCount g ℓ, σ.gGapLevelDenert g ℓ)) =
        fun _ ↦ (0, 0) := by
      ext σ <;> simp [Perm.gGapLevelExcedanceCount_zero]
    have hsnd :
        (fun σ : Perm (Fin 0) ↦
          (σ.rDescentCount (g + ℓ - 1), σ.rMajorIndex (g + ℓ - 1))) =
        fun _ ↦ (0, 0) := by
      ext σ <;> simp [Perm.rDescentCount_eq_zero_of_le]
    rw [hfst, hsnd]
  | succ m ih =>
    by_cases hlt : m + 1 < g + ℓ
    · dsimp only
      have hfst :
          (fun σ : Perm (Fin (m + 1)) ↦
            (σ.gGapLevelExcedanceCount g ℓ, σ.gGapLevelDenert g ℓ)) =
          fun σ ↦ (0, σ.gGapLevelDenert g ℓ) := by
        ext σ
        · exact Perm.gGapLevelExcedanceCount_eq_zero_of_lt σ hlt
        · rfl
      have hsnd :
          (fun σ : Perm (Fin (m + 1)) ↦
            (σ.rDescentCount (g + ℓ - 1), σ.rMajorIndex (g + ℓ - 1))) =
          fun σ ↦ (0, σ.rMajorIndex (g + ℓ - 1)) := by
        ext σ
        · exact Perm.rDescentCount_eq_zero_of_le σ (by omega)
        · rfl
      rw [hfst, hsnd]
      have hden :
          Perm.IsStatEquidistributedOn (m + 1)
            (fun σ : Perm (Fin (m + 1)) ↦ σ.gGapLevelDenert g ℓ)
            (fun σ : Perm (Fin (m + 1)) ↦ σ.rMajorIndex (g + ℓ - 1)) :=
        ((Perm.gGapLevelDenert_isMahonian hg hℓ) (m + 1)).trans
          ((Perm.rMajorIndex_isMahonian (g + ℓ - 1)) (m + 1)).symm
      exact hden.comp (fun k ↦ (0, k))
    · have hn : g + ℓ ≤ m + 1 := Nat.le_of_not_lt hlt
      have hr : 1 ≤ g + ℓ - 1 := by omega
      refine Perm.isStatEquidistributedOn_of_sum_eq_nat fun f ↦ ?_
      rw [sum_perm_succ_gapLevelExc_gapLevelDen hg hℓ hn (fun a b ↦ f (a, b)),
        Perm.sum_perm_succ_rDescentCount_rMajorIndex (r := g + ℓ - 1) hr f]
      let step (p : ℕ × ℕ) : ℕ :=
        ∑ c : Fin (m + 1),
          f (if (c : ℕ) < p.1 + (g + ℓ - 1) then p.1 else p.1 + 1, p.2 + (c : ℕ))
      refine Eq.trans ?_ ((Perm.isStatEquidistributedOn_iff_sum_eq m _ _).mp ih step)
      dsimp only [step]
      refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases h1 : c.val ≤ π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2
      · have h2 : (c : ℕ) < π.gGapLevelExcedanceCount g ℓ + (g + ℓ - 1) := by omega
        simp only [h1, h2, ↓reduceIte]
      · have h2 : ¬ (c : ℕ) < π.gGapLevelExcedanceCount g ℓ + (g + ℓ - 1) := by omega
        simp only [h1, h2, ↓reduceIte]

/-- **Conjecture 1.1 / Conjecture 1 of Liu**: for all `1 ≤ ℓ`, the pair
`(gGapLevelExcedanceCount · 1 ℓ, gGapLevelDenert · 1 ℓ)` is `ℓ`-Euler-Mahonian. -/
theorem conjecture1 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Perm.IsREulerMahonian ℓ
      (fun _ σ ↦ (σ.gGapLevelExcedanceCount 1 ℓ, σ.gGapLevelDenert 1 ℓ)) := by
  simpa [Nat.add_sub_cancel_left] using conjecture2 (g := 1) (ℓ := ℓ) le_rfl hℓ

/-- **Theorem 1.3**: for all `1 ≤ g` and `1 ≤ ℓ`, the pair
`(gGapLevelExcedanceCount · g ℓ, gGapLevelDenert · g (g + ℓ))` is `(g + ℓ - 1)`-Euler-Mahonian.
-/
theorem theorem1_3 {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) :
    Perm.IsREulerMahonian (g + ℓ - 1)
      (fun _ σ ↦ (σ.gGapLevelExcedanceCount g ℓ, σ.gGapLevelDenert g (g + ℓ))) := by
  intro n
  induction n with
  | zero =>
    dsimp only
    have hfst :
        (fun σ : Perm (Fin 0) ↦
          (σ.gGapLevelExcedanceCount g ℓ, σ.gGapLevelDenert g (g + ℓ))) =
        fun _ ↦ (0, 0) := by
      ext σ <;> simp [Perm.gGapLevelExcedanceCount_zero]
    have hsnd :
        (fun σ : Perm (Fin 0) ↦
          (σ.rDescentCount (g + ℓ - 1), σ.rMajorIndex (g + ℓ - 1))) =
        fun _ ↦ (0, 0) := by
      ext σ <;> simp [Perm.rDescentCount_eq_zero_of_le]
    rw [hfst, hsnd]
  | succ m ih =>
    by_cases hlt : m + 1 < g + ℓ
    · dsimp only
      have hpt :
          (fun σ : Perm (Fin (m + 1)) ↦
            (σ.gGapLevelExcedanceCount g ℓ, σ.gGapLevelDenert g (g + ℓ))) =
          fun σ ↦ (σ.rDescentCount (g + ℓ - 1), σ.rMajorIndex (g + ℓ - 1)) := by
        ext σ
        · rw [Perm.gGapLevelExcedanceCount_eq_zero_of_lt σ hlt,
            Perm.rDescentCount_eq_zero_of_le σ (by omega)]
        · rw [Perm.gGapLevelDenert_add_eq_card_inversionsSet_of_lt σ hlt,
            Perm.rMajorIndex_eq_card_inversionsSet_of_le σ (by omega)]
      rw [hpt]
    · have hn : g + ℓ ≤ m + 1 := Nat.le_of_not_lt hlt
      have hr : 1 ≤ g + ℓ - 1 := by omega
      refine Perm.isStatEquidistributedOn_of_sum_eq_nat fun f ↦ ?_
      rw [sum_perm_succ_gapLevelExc_gapLevelDen_add hg hℓ hn (fun a b ↦ f (a, b)),
        Perm.sum_perm_succ_rDescentCount_rMajorIndex (r := g + ℓ - 1) hr f]
      let step (p : ℕ × ℕ) : ℕ :=
        ∑ c : Fin (m + 1),
          f (if (c : ℕ) < p.1 + (g + ℓ - 1) then p.1 else p.1 + 1, p.2 + (c : ℕ))
      refine Eq.trans ?_ ((Perm.isStatEquidistributedOn_iff_sum_eq m _ _).mp ih step)
      dsimp only [step]
      refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases h1 : c.val ≤ π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2
      · have h2 : (c : ℕ) < π.gGapLevelExcedanceCount g ℓ + (g + ℓ - 1) := by omega
        simp only [h1, h2, ↓reduceIte]
      · have h2 : ¬ (c : ℕ) < π.gGapLevelExcedanceCount g ℓ + (g + ℓ - 1) := by omega
        simp only [h1, h2, ↓reduceIte]

/-- Bivariate generating-polynomial form of Conjecture 2. -/
theorem sum_pow_gapLevelExc_gapLevelDen_eq {R : Type*} [CommSemiring R] {g ℓ : ℕ}
    (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (n : ℕ) (t q : R) :
    ∑ σ : Perm (Fin n), t ^ σ.gGapLevelExcedanceCount g ℓ * q ^ σ.gGapLevelDenert g ℓ =
      ∑ σ : Perm (Fin n), t ^ σ.rDescentCount (g + ℓ - 1) * q ^ σ.rMajorIndex (g + ℓ - 1) :=
  (Perm.isREulerMahonian_iff_sum_pow (g + ℓ - 1)
    (fun _ σ ↦ (σ.gGapLevelExcedanceCount g ℓ, σ.gGapLevelDenert g ℓ))).mp
    (conjecture2 hg hℓ) n t q

/-- Bivariate generating-polynomial form of Theorem 1.3. -/
theorem sum_pow_gapLevelExc_gapLevelDen_add_eq {R : Type*} [CommSemiring R] {g ℓ : ℕ}
    (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (n : ℕ) (t q : R) :
    ∑ σ : Perm (Fin n), t ^ σ.gGapLevelExcedanceCount g ℓ * q ^ σ.gGapLevelDenert g (g + ℓ) =
      ∑ σ : Perm (Fin n), t ^ σ.rDescentCount (g + ℓ - 1) * q ^ σ.rMajorIndex (g + ℓ - 1) :=
  (Perm.isREulerMahonian_iff_sum_pow (g + ℓ - 1)
    (fun _ σ ↦ (σ.gGapLevelExcedanceCount g ℓ, σ.gGapLevelDenert g (g + ℓ)))).mp
    (theorem1_3 hg hℓ) n t q

/-- Classical Denert--Foata--Zeilberger specialization (`g = 1, ℓ = 1`):
`(excedanceCount, gGapLevelDenert · 1 1)` is equidistributed with `(descentCount, majorIndex)`.
-/
theorem den_maj_equidistributed (n : ℕ) :
    Perm.IsStatEquidistributedOn n
      (fun σ : Perm (Fin n) ↦ (σ.excedanceCount, σ.gGapLevelDenert 1 1))
      (fun σ : Perm (Fin n) ↦ (σ.descentCount, σ.majorIndex)) := by
  simpa [Perm.gGapLevelExcedanceCount_one_left, Perm.rLevelExcedanceCount_one,
    Perm.rDescentCount_one, Perm.rMajorIndex_one] using
    conjecture2 (g := 1) (ℓ := 1) le_rfl le_rfl n

/-- Generating-polynomial form of Equation `(1.2)`. -/
theorem sum_pow_den_eq_sum_pow_maj {R : Type*} [CommSemiring R] (n : ℕ) (t q : R) :
    ∑ σ : Perm (Fin n), t ^ σ.excedanceCount * q ^ σ.gGapLevelDenert 1 1 =
      ∑ σ : Perm (Fin n), t ^ σ.descentCount * q ^ σ.majorIndex :=
  (den_maj_equidistributed n).sum_pow_pair_eq t q

/-- **Equation `(1.1)`**: MacMahon's equidistribution of `invCount` and
`majorIndex`, matching `QAnalogue.qFactorial q n`. -/
theorem sum_pow_inv_eq_sum_pow_maj_eq_qFactorial {R : Type*} [CommSemiring R] (n : ℕ) (q : R) :
    ∑ σ : Perm (Fin n), q ^ PaperLib.Equiv.Perm.invCount σ =
        ∑ σ : Perm (Fin n), q ^ σ.majorIndex ∧
      ∑ σ : Perm (Fin n), q ^ σ.majorIndex = QAnalogue.qFactorial q n :=
  ⟨(PaperLib.Equiv.Perm.sum_pow_majorIndex_eq_sum_pow_invCount q n).symm,
    PaperLib.Equiv.Perm.sum_pow_majorIndex_eq_qFactorial q n⟩

/-- **Lemma 2.1 (Rawlings)**: summary of Rawlings's insertion recurrence for
`rDescentCount` and `rMajorIndex`, and Mahonianness of `rMajorIndex · r`. -/
theorem rawlings_lemma {n r : ℕ} (hr : 1 ≤ r) (π : Perm (Fin n)) (c : Fin (n + 1)) :
    (Perm.rawlingsInsert n r (π, c)).rDescentCount r =
        (if c.val ≤ π.rDescentCount r + (r - 1) then π.rDescentCount r
        else π.rDescentCount r + 1) ∧
      (Perm.rawlingsInsert n r (π, c)).rMajorIndex r = π.rMajorIndex r + c.val ∧
      Perm.IsMahonian (fun _ σ ↦ σ.rMajorIndex r) :=
  ⟨Perm.rDescentCount_rawlingsInsert hr π c, Perm.rMajorIndex_rawlingsInsert π c,
    Perm.rMajorIndex_isMahonian r⟩

/-- **Lemma 2.2 (Liu)**: summary of Liu's $(g, 1)$-level insertion recurrence and
the resulting $g$-Euler-Mahonianness of `(gGapLevelExcedanceCount · g 1, gGapLevelDenert · g 1)`.
-/
theorem liu_lemma {n g : ℕ} (hg : 1 ≤ g) (hn : g ≤ n + 1) (π : Perm (Fin n)) (c : Fin (n + 1)) :
    (Perm.gapLevelLiuInsert n g 1 hg le_rfl (by rw [max_le_iff]; exact ⟨hn, by omega⟩)
        (π, c)).gGapLevelExcedanceCount g 1 =
        (if c.val ≤ π.gGapLevelExcedanceCount g 1 + (g - 1) then
          π.gGapLevelExcedanceCount g 1
        else π.gGapLevelExcedanceCount g 1 + 1) ∧
      (Perm.gapLevelLiuInsert n g 1 hg le_rfl (by rw [max_le_iff]; exact ⟨hn, by omega⟩)
        (π, c)).gGapLevelDenert g 1 = π.gGapLevelDenert g 1 + c.val ∧
      Perm.IsREulerMahonian g
        (fun _ σ ↦ (σ.gGapLevelExcedanceCount g 1, σ.gGapLevelDenert g 1)) :=
  ⟨Perm.gGapLevelExcedanceCount_gapLevelLiuInsert_one hg
      (by rw [max_le_iff]; exact ⟨hn, by omega⟩) π c,
    Perm.gGapLevelDenert_gapLevelLiuInsert hg le_rfl
      (by rw [max_le_iff]; exact ⟨hn, by omega⟩) π c,
    by simpa using conjecture2 (g := g) (ℓ := 1) hg le_rfl⟩

/-- **Remark 4.1**: coincidence of `addLevelDenLabel` and `denLabel` on
`prefixA π g ℓ` and on spaces `ℓ - 1 ≤ p.val`. -/
theorem remark4_1_label_agreement {m g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) :
    (∀ x ∈ prefixA π g ℓ,
      addLevelDenLabel π g ℓ hg hℓ hn x.castSucc = denLabel π g ℓ hg hℓ hn x.castSucc) ∧
    (∀ p : Fin (m + 1), ℓ - 1 ≤ p.val →
      addLevelDenLabel π g ℓ hg hℓ hn p = denLabel π g ℓ hg hℓ hn p) :=
  ⟨fun _ hx ↦ addLevelDenLabel_eq_denLabel_of_mem_prefixA π hg hℓ hn hx,
    fun _ hp ↦ addLevelDenLabel_eq_denLabel_of_ge π hg hℓ hn hp⟩

end MainTheorems

end Papers.arxiv_2501_12083
