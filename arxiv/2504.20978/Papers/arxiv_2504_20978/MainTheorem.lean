module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Howard W.
   Levinson, "Coloring graphs as complete graph invariants", arXiv:2504.20978,
   https://arxiv.org/abs/2504.20978, DOI: https://doi.org/10.1016/j.disc.2026.115245. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20978.Surgery

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod

/-!
# Main Theorems: Coloring Graphs With Surplus Colors Are Complete Graph Invariants

This module formalizes the two headline theorems of Shamil Asgarli, Sara Krehbiel, and
Howard W. Levinson, "Coloring graphs as complete graph invariants" (`arXiv:2504.20978`):

- `thm_main` (`thm:main`): for any finite nonempty graph `G` and `k > χ(G)`, there is no finite
  graph `G'` such that `G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ')` where
  `G'.chromaticNumber = χ'`.
- `thm_main_toNat`: equivalent formulation phrased directly with `G'.chromaticNumber.toNat`.
- `thm_main_intro` (`thm:main-intro`): if an abstract graph `C` satisfies
  `C ≃g G.recoloringGraph (Fin k)` for a finite nonempty graph `G` with `k > χ(G)`, then for
  every finite graph `G'` and `k' : ℕ` with `C ≃g G'.recoloringGraph (Fin k')`, we have
  `Nonempty (G ≃g G')` and `k = k'`.
- `surplus_coloringGraph_complete_invariant`: corollary for `k = χ(G) + 1`.

All results are formalised under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_20978

open SimpleGraph

section MainTheorems

private lemma exists_two_colorings_of_chromaticNumber_lt {V : Type*} [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} (hk : G.chromaticNumber < (k : ℕ∞)) :
    ∃ α₁ α₂ : G.Coloring (Fin k), α₁ ≠ α₂ := by
  obtain ⟨α, hα⟩ := exists_isLinkColoring hk
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨a, ha⟩ := freeColors_nonempty_of_isLinkColoring hα hk v₀
  let α' : G.Coloring (Fin k) :=
    α.recolorVertex v₀ a (fun u hu ↦ (mem_freeColors.mp ha).2 u hu.symm)
  refine ⟨α, α', fun heq ↦ (mem_freeColors.mp ha).1 ?_⟩
  have hval := DFunLike.congr_fun heq v₀
  rw [Coloring.recolorVertex_self] at hval
  exact hval.symm

private lemma two_le_of_recoloringGraph_iso {V W : Type*} [Nonempty V]
    {G : SimpleGraph V} {G' : SimpleGraph W} {k χ' : ℕ}
    (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ')) :
    2 ≤ χ' ∧ Nonempty W := by
  obtain ⟨α₁, α₂, hne⟩ := exists_two_colorings_of_chromaticNumber_lt hk
  have hne' : iso α₁ ≠ iso α₂ := iso.injective.ne hne
  have hdiff : ∃ w : W, iso α₁ w ≠ iso α₂ w := by
    by_contra h
    push Not at h
    exact hne' (DFunLike.ext _ _ h)
  obtain ⟨w, hw⟩ := hdiff
  refine ⟨?_, ⟨w⟩⟩
  by_contra hlt
  have hle : χ' ≤ 1 := by omega
  have hsub : Subsingleton (Fin χ') :=
    ⟨fun a b ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  exact hw (Subsingleton.elim _ _)

/-- Non-isomorphism between surplus and chromatic-level coloring graphs (`thm:main`): given a
finite nonempty graph `G` and `k > χ(G)`, there is no finite graph `G'` with
`G'.chromaticNumber = χ'` such that
`G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ')`. -/
theorem thm_main {V W : Type*} [Finite V] [Nonempty V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W} {k χ' : ℕ}
    (hk : G.chromaticNumber < (k : ℕ∞)) (hχ' : G'.chromaticNumber = (χ' : ℕ∞)) :
    IsEmpty (G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ')) := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  refine ⟨fun iso ↦ ?_⟩
  obtain ⟨hχ'_ge, _⟩ := two_le_of_recoloringGraph_iso hk iso
  obtain ⟨α, hα⟩ := exists_isLinkColoring hk
  let A := {β : G.Coloring (Fin k) // IsAbstractLinkVertex (G.recoloringGraph (Fin k)) β}
  let A' := {γ : G'.Coloring (Fin χ') // IsAbstractLinkVertex (G'.recoloringGraph (Fin χ')) γ}
  have hA_nonempty : Nonempty A :=
    ⟨⟨α, (isAbstractLinkVertex_iff_isLinkColoring hk α).mpr hα⟩⟩
  have hA_pos : 0 < Fintype.card A := Fintype.card_pos
  have hcard_eq : Fintype.card A = Fintype.card A' := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun β ↦ ⟨iso β.1, (isAbstractLinkVertex_iso_iff iso β.1).mpr β.2⟩
        invFun := fun γ ↦ ⟨iso.symm γ.1, (isAbstractLinkVertex_iso_iff iso (iso.symm γ.1)).mp
          (by simpa only [RelIso.apply_symm_apply] using γ.2)⟩
        left_inv := fun β ↦ Subtype.ext (iso.left_inv β.1)
        right_inv := fun γ ↦ Subtype.ext (iso.right_inv γ.1) }
  let permColor : Equiv.Perm (Fin χ') → G'.Coloring (Fin χ') → G'.Coloring (Fin χ') :=
    fun σ c ↦ recoloringGraphIso (SimpleGraph.Iso.refl : G' ≃g G') σ c
  have hperm_apply : ∀ (σ : Equiv.Perm (Fin χ')) (c : G'.Coloring (Fin χ')) (w : W),
      permColor σ c w = σ (c w) := fun _ _ _ ↦ rfl
  let F : Equiv.Perm (Fin χ') × A → A' := fun p ↦
    ⟨permColor p.1 (liftColoring hk iso hα p.2.1), by
      have hβ : IsLinkColoring p.2.1 := (isAbstractLinkVertex_iff_isLinkColoring hk p.2.1).mp p.2.2
      have hlift : IsAbstractLinkVertex (G'.recoloringGraph (Fin χ'))
          (liftColoring hk iso hα p.2.1) :=
        liftColoring_isAbstractLinkVertex hk iso hα hβ
      exact (isAbstractLinkVertex_iso_iff
        (recoloringGraphIso (SimpleGraph.Iso.refl : G' ≃g G') p.1)
        (liftColoring hk iso hα p.2.1)).mpr hlift⟩
  have hF_inj : Function.Injective F := by
    rintro ⟨σ₁, β₁⟩ ⟨σ₂, β₂⟩ heq
    have hcol : permColor σ₁ (liftColoring hk iso hα β₁.1) =
        permColor σ₂ (liftColoring hk iso hα β₂.1) := congrArg Subtype.val heq
    have hσ : σ₁ = σ₂ := by
      refine Equiv.ext fun c' ↦ ?_
      have hmem : c' ∈ iso α '' lockedSet hk iso hα := by
        rw [every_color_locked hk hχ' iso hα]
        exact Set.mem_univ c'
      obtain ⟨w, hwL, hwc'⟩ := hmem
      have hw := DFunLike.congr_fun hcol w
      rw [hperm_apply, hperm_apply, liftColoring_lockedSet hk iso hα β₁.1 hwL,
        liftColoring_lockedSet hk iso hα β₂.1 hwL, hwc'] at hw
      exact hw
    subst hσ
    have hlift_eq : liftColoring hk iso hα β₁.1 = liftColoring hk iso hα β₂.1 :=
      (recoloringGraphIso (SimpleGraph.Iso.refl : G' ≃g G') σ₁).injective hcol
    have hβ_eq : β₁ = β₂ := Subtype.ext (liftColoring_injective hk iso hα hlift_eq)
    rw [hβ_eq]
  have hle : Fintype.card (Equiv.Perm (Fin χ') × A) ≤ Fintype.card A' :=
    Fintype.card_le_of_injective F hF_inj
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, ← hcard_eq] at hle
  have hfac : 2 ≤ χ'.factorial := by
    calc 2 = Nat.factorial 2 := rfl
      _ ≤ χ'.factorial := Nat.factorial_le hχ'_ge
  have hmul : 2 * Fintype.card A ≤ χ'.factorial * Fintype.card A :=
    Nat.mul_le_mul_right (Fintype.card A) hfac
  omega

/-- Equivalent formulation of `thm:main` phrased directly in terms of `G'.chromaticNumber.toNat`
for finite simple graphs. -/
theorem thm_main_toNat {V W : Type*} [Finite V] [Nonempty V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W} {k : ℕ}
    (hk : G.chromaticNumber < (k : ℕ∞)) :
    IsEmpty (G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin G'.chromaticNumber.toNat)) := by
  let _ := Fintype.ofFinite W
  have hne : G'.chromaticNumber ≠ ⊤ :=
    (G'.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
  exact thm_main hk (ENat.natCast_toNat hne).symm

/-- Complete graph invariance of surplus coloring graphs (`thm:main-intro`): if an abstract graph
`C` satisfies `C ≃g G.recoloringGraph (Fin k)` for a finite nonempty graph `G` with
`G.chromaticNumber < k`, then for every finite graph `G'` and `k' : ℕ` with
`C ≃g G'.recoloringGraph (Fin k')`, we have `Nonempty (G ≃g G')` and `k = k'`. -/
theorem thm_main_intro {U V W : Type*} [Finite V] [Nonempty V] [Finite W]
    {C : SimpleGraph U} {G : SimpleGraph V} {G' : SimpleGraph W} {k k' : ℕ}
    (hk : G.chromaticNumber < (k : ℕ∞))
    (hiso : Nonempty (C ≃g G.recoloringGraph (Fin k)))
    (hiso' : Nonempty (C ≃g G'.recoloringGraph (Fin k'))) :
    Nonempty (G ≃g G') ∧ k = k' := by
  rcases hiso with ⟨e₁⟩
  rcases hiso' with ⟨e₂⟩
  let e : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin k') := e₁.symm.trans e₂
  rcases lt_trichotomy G'.chromaticNumber (k' : ℕ∞) with hlt | heq | hgt
  · exact reconstruction_unique hk hlt ⟨e⟩
  · exact False.elim ((thm_main hk heq).false e)
  · exfalso
    obtain ⟨α, _⟩ := exists_isLinkColoring hk
    have hcol : G'.Colorable k' := ⟨e α⟩
    exact not_lt_of_ge hcol.chromaticNumber_le hgt

/-- Corollary (`f(G) = χ(G) + 1`): for finite nonempty graphs `G`, the `(χ(G) + 1)`-coloring
graph is a complete graph invariant distinguishing `(G, χ(G) + 1)` from every `(G', k')`. -/
theorem surplus_coloringGraph_complete_invariant {V W : Type*} [Finite V] [Nonempty V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W} {k' : ℕ}
    (hiso : Nonempty (G.recoloringGraph (Fin (G.chromaticNumber.toNat + 1)) ≃g
      G'.recoloringGraph (Fin k'))) :
    Nonempty (G ≃g G') ∧ G.chromaticNumber.toNat + 1 = k' := by
  let _ := Fintype.ofFinite V
  have hne : G.chromaticNumber ≠ ⊤ :=
    (G.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
  have hk : G.chromaticNumber < ((G.chromaticNumber.toNat + 1 : ℕ) : ℕ∞) := by
    rw [← ENat.natCast_toNat hne]
    exact_mod_cast Nat.lt_succ_self _
  exact thm_main_intro hk ⟨SimpleGraph.Iso.refl⟩ hiso

end MainTheorems

end Papers.arxiv_2504_20978
