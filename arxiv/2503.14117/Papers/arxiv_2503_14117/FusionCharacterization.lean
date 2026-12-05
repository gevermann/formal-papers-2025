module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno P. Cavalar, Igor C. Oliveira,
   "Boolean Circuit Complexity and Two-Dimensional Cover Problems", arXiv:2503.14117,
   https://arxiv.org/abs/2503.14117, DOI: https://doi.org/10.1145/3718746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14117.FusionMethod
public import Mathlib.Order.Atoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fusion Completeness and Exact Cyclic Characterization

This module formalizes Sections 3.3–3.4 (`ss:fusion_upper` and `ss:fusion_cyclic`, excluding
Corollary 35 which lives in `TriangleCyclicBound.lean`) of Bruno P. Cavalar and Igor C. Oliveira,
*"Boolean Circuit Complexity and Two-Dimensional Cover Problems"* (`arXiv:2503.14117`).

## Main definitions

* `Papers.arxiv_2503_14117.minClosedFamilyStep`, `minClosedFamilyAt`, `minClosedFamily`:
  iterative construction of the minimal `Λ`-closed upward-closed family `G_w` (`main.tex:947`).
* `Papers.arxiv_2503_14117.boolAlgAtomEquiv`: Stone representation isomorphism for finite
  Boolean algebras (Remark 29).

## Main results

* Claims 26–27 (`cl:cond1`, `cl:cond2`) & Theorem 24 (`t:fusion_upper`):
  `mem_iff_not_exists_semiFilter_above`, `empty_mem_minClosedFamily_iff`,
  `exists_propSpec_of_isCover`, `interComp_le_coverComp_sq`, `fusion_completeness`.
* Corollary 28 (`c:inter_disc`): `unionComp_le_discComp_le_cubic`.
* Remark 29 (`main.tex:1022`): `boolAlgAtomEquiv_sup`, `boolAlgAtomEquiv_inf`.
* Claims 31–34 & Theorem 30 / Theorem 3 (`t:fusion_cyclic`, `thm:intro_fusion_cyclic`):
  `coverComp_le_cyclicInterComp`, `coverComp_eq_cyclicInterComp`, and exact `CslibFrontier`
  bridge `cyclicInterComp_eq_cslib_cyclic_ecomplexityFrom`.
-/

public section

namespace Papers.arxiv_2503_14117

/-! ## 1. Section 3.3: Claims 26–27, Theorem 24, Corollary 28, and Remark 29 -/

/-- **Claim 26 (`cl:cond1`, `main.tex:933`)**: for any valid cover `Λ` of `(A, B)`,
`w ∈ A ↔ ¬ ∃ F, IsSemiFilter (Aᶜ) F ∧ Preserves F Λ ∧ IsAbove B (Aᶜ) w F`. -/
theorem mem_iff_not_exists_semiFilter_above {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {Λ : Finset (Finset Γ × Finset Γ)}
    (hΛ : IsCover A B Λ) (w : Γ) :
    w ∈ A ↔
      ¬ ∃ F : Finset (Finset Γ),
        IsSemiFilter (Finset.univ \ A) F ∧ Preserves F Λ ∧ IsAbove B (Finset.univ \ A) w F := by
  rw [isCover_iff] at hΛ
  constructor
  · rintro hw ⟨F, hSF, hpres, habove⟩
    exact hΛ.2 F hSF hpres w hw habove
  · intro hno
    by_contra hwA
    have hwU : w ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwA⟩
    refine hno ⟨principalSemiFilter (Finset.univ \ A) w, isSemiFilter_principal hwU,
      preserves_principal _ w Λ, (isAbove_iff _ _ _ _).mpr fun G _ hwG ↦ ?_⟩
    exact (mem_principalSemiFilter _ w _).mpr
      ⟨Finset.inter_subset_right, Finset.mem_inter.mpr ⟨hwG, hwU⟩⟩

/-- One upward-closed `Λ`-preservation step on a family `G ⊆ P(U)`. -/
def minClosedFamilyStep {Γ : Type*} [DecidableEq Γ]
    (U : Finset Γ) (Λ : Finset (Finset Γ × Finset Γ))
    (G : Finset (Finset Γ)) : Finset (Finset Γ) :=
  G ∪ U.powerset.filter fun X ↦
    ∃ p ∈ Λ, p.1 ∈ G ∧ p.2 ∈ G ∧ p.1 ∩ p.2 ⊆ X

/-- Iterative construction of the minimal `Λ`-preserving upward-closed family `G_w`
above `w` (`main.tex:947`). -/
def minClosedFamilyAt {Γ : Type*} [DecidableEq Γ]
    (B : Finset (Finset Γ)) (U : Finset Γ) (Λ : Finset (Finset Γ × Finset Γ))
    (w : Γ) : ℕ → Finset (Finset Γ)
  | 0 => U.powerset.filter fun X ↦ ∃ G ∈ B, w ∈ G ∧ G ∩ U ⊆ X
  | r + 1 => minClosedFamilyStep U Λ (minClosedFamilyAt B U Λ w r)

/-- Converged minimal `Λ`-closed family `G_w` after `Λ.card` propagation rounds. -/
def minClosedFamily {Γ : Type*} [DecidableEq Γ]
    (B : Finset (Finset Γ)) (U : Finset Γ) (Λ : Finset (Finset Γ × Finset Γ))
    (w : Γ) : Finset (Finset Γ) :=
  minClosedFamilyAt B U Λ w Λ.card

private theorem minClosedFamilyAt_subset_powerset {Γ : Type*} [DecidableEq Γ]
    (B : Finset (Finset Γ)) (U : Finset Γ) (Λ : Finset (Finset Γ × Finset Γ))
    (w : Γ) (r : ℕ) :
    minClosedFamilyAt B U Λ w r ⊆ U.powerset := by
  induction r with
  | zero => exact Finset.filter_subset _ _
  | succ d ih => exact Finset.union_subset ih (Finset.filter_subset _ _)

private theorem minClosedFamilyAt_subset_succ {Γ : Type*} [DecidableEq Γ]
    (B : Finset (Finset Γ)) (U : Finset Γ) (Λ : Finset (Finset Γ × Finset Γ))
    (w : Γ) (r : ℕ) :
    minClosedFamilyAt B U Λ w r ⊆ minClosedFamilyAt B U Λ w (r + 1) :=
  Finset.subset_union_left

private theorem minClosedFamilyAt_upward {Γ : Type*} [DecidableEq Γ]
    (B : Finset (Finset Γ)) (U : Finset Γ) (Λ : Finset (Finset Γ × Finset Γ))
    (w : Γ) (r : ℕ) {X Y : Finset Γ} (hX : X ∈ minClosedFamilyAt B U Λ w r)
    (hXY : X ⊆ Y) (hYU : Y ⊆ U) : Y ∈ minClosedFamilyAt B U Λ w r := by
  induction r generalizing X Y with
  | zero =>
    rcases (Finset.mem_filter.mp hX).2 with ⟨G, hGB, hwG, hsub⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hYU, G, hGB, hwG, hsub.trans hXY⟩
  | succ d ih =>
    rcases Finset.mem_union.mp hX with h1 | h2
    · exact Finset.mem_union_left _ (ih h1 hXY hYU)
    · rcases (Finset.mem_filter.mp h2).2 with ⟨p, hpΛ, hp1, hp2, hsub⟩
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hYU, p, hpΛ, hp1, hp2, hsub.trans hXY⟩)

private theorem minClosedFamily_preserves {Γ : Type*} [DecidableEq Γ]
    (B : Finset (Finset Γ)) (U : Finset Γ) {Λ : Finset (Finset Γ × Finset Γ)}
    (hΛsub : Λ ⊆ U.powerset ×ˢ U.powerset) (w : Γ) :
    Preserves (minClosedFamily B U Λ w) Λ := by
  have hfixed : minClosedFamilyStep U Λ (minClosedFamily B U Λ w) = minClosedFamily B U Λ w := by
    by_contra hne
    let fired : ℕ → Finset (Finset Γ × Finset Γ) := fun r ↦
      Λ.filter fun p ↦ p.1 ∈ minClosedFamilyAt B U Λ w r ∧ p.2 ∈ minClosedFamilyAt B U Λ w r ∧
        p.1 ∩ p.2 ∈ minClosedFamilyAt B U Λ w r
    have hstep_eq : ∀ r : ℕ,
        (∀ p ∈ Λ, p.1 ∈ minClosedFamilyAt B U Λ w r → p.2 ∈ minClosedFamilyAt B U Λ w r →
          p.1 ∩ p.2 ∈ minClosedFamilyAt B U Λ w r) →
        minClosedFamilyAt B U Λ w (r + 1) = minClosedFamilyAt B U Λ w r := by
      intro r hcl
      apply Finset.Subset.antisymm _ (minClosedFamilyAt_subset_succ B U Λ w r)
      intro X hX
      rcases Finset.mem_union.mp hX with h1 | h2
      · exact h1
      · rcases Finset.mem_filter.mp h2 with ⟨hXU, p, hpΛ, hp1, hp2, hsub⟩
        exact minClosedFamilyAt_upward B U Λ w r (hcl p hpΛ hp1 hp2)
          hsub (Finset.mem_powerset.mp hXU)
    have hstrict : ∀ r ≤ Λ.card, fired r ⊂ fired (r + 1) := by
      intro r hr
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpΛ, h1, h2, h3⟩
        exact Finset.mem_filter.mpr ⟨hpΛ,
          minClosedFamilyAt_subset_succ B U Λ w r h1,
          minClosedFamilyAt_subset_succ B U Λ w r h2,
          minClosedFamilyAt_subset_succ B U Λ w r h3⟩
      · intro heq
        apply hne
        have hcl : ∀ p ∈ Λ, p.1 ∈ minClosedFamilyAt B U Λ w r →
            p.2 ∈ minClosedFamilyAt B U Λ w r → p.1 ∩ p.2 ∈ minClosedFamilyAt B U Λ w r := by
          intro p hpΛ hp1 hp2
          have hp_next : p.1 ∩ p.2 ∈ minClosedFamilyAt B U Λ w (r + 1) := by
            have hp1sub := Finset.mem_powerset.mp (Finset.mem_product.mp (hΛsub hpΛ)).1
            refine Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.inter_subset_left.trans hp1sub),
                p, hpΛ, hp1, hp2, Finset.Subset.refl _⟩)
          have hmem_next : p ∈ fired (r + 1) := Finset.mem_filter.mpr ⟨hpΛ,
            minClosedFamilyAt_subset_succ B U Λ w r hp1,
            minClosedFamilyAt_subset_succ B U Λ w r hp2, hp_next⟩
          rw [← heq] at hmem_next
          exact (Finset.mem_filter.mp hmem_next).2.2.2
        have hstay : ∀ d ≥ r, minClosedFamilyAt B U Λ w d = minClosedFamilyAt B U Λ w r := by
          intro d hd
          induction hd with
          | refl => rfl
          | @step n _ ihn =>
            change minClosedFamilyStep U Λ (minClosedFamilyAt B U Λ w n) = _
            rw [ihn]
            exact hstep_eq r hcl
        change minClosedFamilyAt B U Λ w (Λ.card + 1) = minClosedFamilyAt B U Λ w Λ.card
        rw [hstay (Λ.card + 1) (by omega), hstay Λ.card hr]
    have hgrow : ∀ r ≤ Λ.card + 1, r ≤ (fired r).card := by
      intro r hr
      induction r with
      | zero => exact Nat.zero_le _
      | succ d ih =>
        have hlt := Finset.card_lt_card (hstrict d (by omega))
        have ihd := ih (by omega)
        omega
    have hbig := hgrow (Λ.card + 1) (le_refl _)
    have hsmall : (fired (Λ.card + 1)).card ≤ Λ.card := Finset.card_filter_le _ _
    omega
  rw [preserves_iff]
  intro p hpΛ
  rw [preservesPair_iff]
  intro hp1 hp2
  rw [← hfixed]
  have hp1sub := Finset.mem_powerset.mp (Finset.mem_product.mp (hΛsub hpΛ)).1
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.inter_subset_left.trans hp1sub),
      p, hpΛ, hp1, hp2, Finset.Subset.refl _⟩)

/-- **Claim 27 (`cl:cond2`, `main.tex:959`)**: for a valid cover `Λ` of `(A, B)` and any
`w ∈ Γ` covered by at least one generator in `B`, `∅ ∈ minClosedFamily B (Aᶜ) Λ w ↔ w ∈ A`. -/
theorem empty_mem_minClosedFamily_iff {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {Λ : Finset (Finset Γ × Finset Γ)}
    (hΛ : IsCover A B Λ) {w : Γ} (hw : ∃ G ∈ B, w ∈ G) :
    ∅ ∈ minClosedFamily B (Finset.univ \ A) Λ w ↔ w ∈ A := by
  let U := Finset.univ \ A
  have hsub_all : ∀ (F : Finset (Finset Γ)), IsSemiFilter U F → Preserves F Λ →
      IsAbove B U w F → ∀ r : ℕ, minClosedFamilyAt B U Λ w r ⊆ F := by
    intro F hSF hpres habove r
    induction r with
    | zero =>
      intro X hX
      rcases Finset.mem_filter.mp hX with ⟨hXU, G, hGB, hwG, hsub⟩
      exact hSF.upward (habove.apply hGB hwG) hsub (Finset.mem_powerset.mp hXU)
    | succ d ih =>
      intro X hX
      rcases Finset.mem_union.mp hX with h1 | h2
      · exact ih h1
      · rcases Finset.mem_filter.mp h2 with ⟨hXU, p, hpΛ, hp1, hp2, hsub⟩
        exact hSF.upward (hpres.apply hpΛ (ih hp1) (ih hp2)) hsub (Finset.mem_powerset.mp hXU)
  constructor
  · intro hemp
    rw [mem_iff_not_exists_semiFilter_above hΛ]
    rintro ⟨F, hSF, hpres, habove⟩
    exact hSF.empty_notMem (hsub_all F hSF hpres habove Λ.card hemp)
  · intro hwA
    by_contra hnot
    have hmono0 : minClosedFamilyAt B U Λ w 0 ⊆ minClosedFamily B U Λ w := by
      have hle : ∀ r, minClosedFamilyAt B U Λ w 0 ⊆ minClosedFamilyAt B U Λ w r := by
        intro r
        induction r with
        | zero => exact Finset.Subset.refl _
        | succ d ih => exact ih.trans (minClosedFamilyAt_subset_succ B U Λ w d)
      exact hle Λ.card
    have hSF : IsSemiFilter U (minClosedFamily B U Λ w) := by
      rw [isSemiFilter_iff]
      refine ⟨fun X hX ↦ Finset.mem_powerset.mp (minClosedFamilyAt_subset_powerset B U Λ w _ hX),
        ?_, fun _ _ hX hXY hYU ↦ minClosedFamilyAt_upward B U Λ w _ hX hXY hYU, hnot⟩
      obtain ⟨G, hGB, hwG⟩ := hw
      refine ⟨U, hmono0 (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.Subset.refl U), G, hGB, hwG, Finset.inter_subset_right⟩)⟩
    have habove : IsAbove B U w (minClosedFamily B U Λ w) :=
      (isAbove_iff _ _ _ _).mpr fun G hGB hwG ↦
        hmono0 (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, G, hGB, hwG, Finset.Subset.refl _⟩)
    exact ((mem_iff_not_exists_semiFilter_above hΛ w).mp hwA)
      ⟨minClosedFamily B U Λ w, hSF, minClosedFamily_preserves B U hΛ.subset_pairs w, habove⟩

/-- Canonical extraction of a `k`-rule `PropSpec B k` from any valid cover `Λ` of `(A, B)`
with `Λ.card ≤ k` when every `a ∈ A` is covered by `B`. -/
theorem exists_propSpec_of_isCover {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)}
    (hcov_B : ∀ a ∈ A, ∃ G ∈ B, a ∈ G)
    {Λ : Finset (Finset Γ × Finset Γ)} (hΛ : IsCover A B Λ) {k : ℕ} (hk : Λ.card ≤ k) :
    ∃ S : PropSpec B k, evalPropSpec S = A := by
  classical
  let U := Finset.univ \ A
  let L := Λ.toList
  have hLlen : L.length ≤ k := by simpa [L] using hk
  let pairAt : Fin k → Finset Γ × Finset Γ := fun i ↦
    if hi : i.val < L.length then L[i.val]'hi else (∅, ∅)
  have hΛ_surj : ∀ p ∈ Λ, ∃ i : Fin k, pairAt i = p := by
    intro p hp
    rcases List.mem_iff_getElem.mp (Finset.mem_toList.mpr hp) with ⟨idx, hidx, rfl⟩
    refine ⟨⟨idx, Nat.lt_of_lt_of_le hidx hLlen⟩, ?_⟩
    dsimp only [pairAt]; rw [dite_eq_left hidx]
  let S : PropSpec B k :=
    { baseE := fun i g ↦ decide (g.val ∩ U ⊆ (pairAt i).1)
      baseH := fun i g ↦ decide (g.val ∩ U ⊆ (pairAt i).2)
      baseOut := fun g ↦ decide (g.val ∩ U ⊆ ∅)
      ruleE := fun i j ↦ decide ((pairAt j).1 ∩ (pairAt j).2 ⊆ (pairAt i).1)
      ruleH := fun i j ↦ decide ((pairAt j).1 ∩ (pairAt j).2 ⊆ (pairAt i).2)
      ruleOut := fun j ↦ decide ((pairAt j).1 ∩ (pairAt j).2 = ∅) }
  refine ⟨S, Finset.Subset.antisymm ?_ ?_⟩
  · have hu_prop : ∀ (r : ℕ) (i : Fin k) (u : Γ),
        u ∈ U → u ∈ propAt S r i → u ∈ (pairAt i).1 ∩ (pairAt i).2 := by
      intro r
      induction r with
      | zero => intro _ _ _ h0; rw [propAt_zero] at h0; exact absurd h0 (Finset.notMem_empty _)
      | succ d ih =>
        intro i u huU hur
        rw [propAt_succ] at hur
        rcases Finset.mem_union.mp hur with hud | hint
        · exact ih i u huU hud
        · rcases Finset.mem_inter.mp hint with ⟨hl, hr⟩
          refine Finset.mem_inter.mpr ⟨?_, ?_⟩
          · rw [mem_evalPropLHS] at hl
            rcases hl with ⟨g, hg, hug⟩ | ⟨j, hj, huj⟩
            · have hsub : g.val ∩ U ⊆ (pairAt i).1 := by simpa [S] using hg
              exact hsub (Finset.mem_inter.mpr ⟨hug, huU⟩)
            · have hsub : (pairAt j).1 ∩ (pairAt j).2 ⊆ (pairAt i).1 := by simpa [S] using hj
              exact hsub (ih j u huU huj)
          · rw [mem_evalPropRHS] at hr
            rcases hr with ⟨g, hg, hug⟩ | ⟨j, hj, huj⟩
            · have hsub : g.val ∩ U ⊆ (pairAt i).2 := by simpa [S] using hg
              exact hsub (Finset.mem_inter.mpr ⟨hug, huU⟩)
            · have hsub : (pairAt j).1 ∩ (pairAt j).2 ⊆ (pairAt i).2 := by simpa [S] using hj
              exact hsub (ih j u huU huj)
    intro w hw
    by_contra hwA
    have hwU : w ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwA⟩
    rw [mem_evalPropSpec] at hw
    rcases hw with ⟨g, hg, hwg⟩ | ⟨j, hj, hwj⟩
    · have hsub : g.val ∩ U ⊆ ∅ := by simpa [S] using hg
      exact Finset.notMem_empty w (hsub (Finset.mem_inter.mpr ⟨hwg, hwU⟩))
    · have heq : (pairAt j).1 ∩ (pairAt j).2 = ∅ := by simpa [S] using hj
      have hmem := hu_prop k j w hwU hwj
      rw [heq] at hmem
      exact Finset.notMem_empty w hmem
  · intro a ha
    by_contra ha_not
    let Ga : Finset (Finset Γ) := U.powerset.filter fun X ↦
      (∃ g : {G : Finset Γ // G ∈ B}, g.val ∩ U ⊆ X ∧ a ∈ g.val) ∨
      (∃ j : Fin k, (pairAt j).1 ∩ (pairAt j).2 ⊆ X ∧ a ∈ propAt S k j)
    have hSF : IsSemiFilter U Ga := by
      rw [isSemiFilter_iff]
      refine ⟨fun X hX ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1, ?_, ?_, ?_⟩
      · obtain ⟨G, hGB, haG⟩ := hcov_B a ha
        exact ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl U),
          Or.inl ⟨⟨G, hGB⟩, Finset.inter_subset_right, haG⟩⟩⟩
      · intro X Y hX hXY hYU
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hYU, ?_⟩
        rcases (Finset.mem_filter.mp hX).2 with ⟨g, hgX, hag⟩ | ⟨j, hjX, haj⟩
        · exact Or.inl ⟨g, hgX.trans hXY, hag⟩
        · exact Or.inr ⟨j, hjX.trans hXY, haj⟩
      · intro hemp
        apply ha_not
        rw [mem_evalPropSpec]
        rcases (Finset.mem_filter.mp hemp).2 with ⟨g, hg0, hag⟩ | ⟨j, hj0, haj⟩
        · exact Or.inl ⟨g, by simpa [S] using hg0, hag⟩
        · exact Or.inr ⟨j, by simpa [S] using Finset.subset_empty.mp hj0, haj⟩
    have habove : IsAbove B U a Ga := (isAbove_iff _ _ _ _).mpr fun G hGB haG ↦
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Or.inl ⟨⟨G, hGB⟩, Finset.Subset.refl _, haG⟩⟩
    have hpres : Preserves Ga Λ := by
      rw [preserves_iff]
      intro p hp
      rw [preservesPair_iff]
      intro hp1 hp2
      obtain ⟨i, rfl⟩ := hΛ_surj p hp
      have haL : a ∈ evalPropLHS S (propAt S k) i := by
        rw [mem_evalPropLHS]
        rcases (Finset.mem_filter.mp hp1).2 with ⟨g, hg, hag⟩ | ⟨j, hj, haj⟩
        · exact Or.inl ⟨g, by simpa [S] using hg, hag⟩
        · exact Or.inr ⟨j, by simpa [S] using hj, haj⟩
      have haR : a ∈ evalPropRHS S (propAt S k) i := by
        rw [mem_evalPropRHS]
        rcases (Finset.mem_filter.mp hp2).2 with ⟨g, hg, hag⟩ | ⟨j, hj, haj⟩
        · exact Or.inl ⟨g, by simpa [S] using hg, hag⟩
        · exact Or.inr ⟨j, by simpa [S] using hj, haj⟩
      have hai : a ∈ propAt S k i := by
        have hconv := congrFun (propAt_eq_of_ge S) i
        rw [← hconv, propAt_succ]
        exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨haL, haR⟩)
      have hp1sub : (pairAt i).1 ⊆ U :=
        Finset.mem_powerset.mp (Finset.mem_product.mp (hΛ.subset_pairs hp)).1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.inter_subset_left.trans hp1sub),
          Or.inr ⟨i, Finset.Subset.refl _, hai⟩⟩
    exact ((isCover_iff A B Λ).mp hΛ).2 Ga hSF hpres a ha habove

/-- Every non-trivial set `A` with a valid cover `Λ` is covered by `B`. -/
private theorem covered_by_gens_of_isCover {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {Λ : Finset (Finset Γ × Finset Γ)}
    (hA : IsNontrivial A) (hΛ : IsCover A B Λ) :
    ∀ a ∈ A, ∃ G ∈ B, a ∈ G := by
  intro a ha
  by_contra hno
  push Not at hno
  have hUne : (Finset.univ \ A).Nonempty := by
    rcases (isNontrivial_iff A).mp hA with ⟨_, hneU⟩
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hneU (Finset.eq_univ_iff_forall.mpr fun x ↦ hsub (Finset.mem_univ x))
  obtain ⟨u, hu⟩ := hUne
  have habove : IsAbove B (Finset.univ \ A) a (principalSemiFilter (Finset.univ \ A) u) :=
    (isAbove_iff _ _ _ _).mpr fun G hGB haG ↦ absurd haG (hno G hGB)
  exact ((isCover_iff A B Λ).mp hΛ).2 _ (isSemiFilter_principal hu)
    (preserves_principal _ u Λ) a ha habove

/-- **Theorem 24 (`t:fusion_upper`, Fusion Upper Bound)**: for every non-trivial `A ⊆ Γ`
and generator family `B`, `D_∩(A | B) ≤ ρ(A, B) ^ 2`. -/
theorem interComp_le_coverComp_sq {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} (hA : IsNontrivial A) (B : Finset (Finset Γ)) :
    interComp A B ≤ (coverComp A B) ^ 2 := by
  by_cases htop : coverComp A B = ⊤
  · simp [htop]
  · obtain ⟨Λ, hΛ, hcard⟩ := exists_isCover_card_eq_coverComp htop
    have hcov_B := covered_by_gens_of_isCover hA hΛ
    obtain ⟨S, hS⟩ := exists_propSpec_of_isCover hcov_B hΛ (le_refl Λ.card)
    obtain ⟨P, hvP, hmP, hcP, _⟩ := propSpec_acyclic_bounds S
    rw [hS] at hmP
    have hle : interComp A (insert ∅ B) ≤ (Λ.card ^ 2 : ℕ) :=
      (interComp_le_of_mem_endPool hvP hmP).trans (by exact_mod_cast hcP)
    rw [interComp_insert_empty B hA.nonempty] at hle
    calc interComp A B ≤ ((Λ.card ^ 2 : ℕ) : ℕ∞) := hle
      _ = (Λ.card : ℕ∞) ^ 2 := by push_cast; rfl
      _ = (coverComp A B) ^ 2 := by rw [hcard]

/-- **Fusion Completeness (`Eq. (1)`, Theorems 22 & 24)**: for every non-trivial `A ⊆ Γ`,
`ρ(A, B) ≤ D_∩(A | B) ≤ ρ(A, B) ^ 2`. -/
theorem fusion_completeness {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} (hA : IsNontrivial A) (B : Finset (Finset Γ)) :
    coverComp A B ≤ interComp A B ∧ interComp A B ≤ (coverComp A B) ^ 2 :=
  ⟨coverComp_le_interComp A B, interComp_le_coverComp_sq hA B⟩

/-- **Corollary 28 (`c:inter_disc`, `main.tex:1013`, Intersection vs. Discrete Complexity)**:
for every `A ⊆ Γ` and non-empty `B` on a finite ground set `Γ`, if `D_∩(A | B) = t` then
`D_∪(A | B) ≤ D(A | B) ≤ 12 * (t + |B|) ^ 3`. -/
theorem unionComp_le_discComp_le_cubic {Γ : Type*} [Finite Γ] [DecidableEq Γ]
    (A : Finset Γ) {B : Finset (Finset Γ)} (hB : B.Nonempty) {t : ℕ}
    (ht : interComp A B = (t : ℕ∞)) :
    unionComp A B ≤ discComp A B ∧ discComp A B ≤ ((12 * (t + B.card) ^ 3 : ℕ) : ℕ∞) := by
  cases nonempty_fintype Γ
  have h1 : unionComp A B ≤ discComp A B :=
    (le_add_self (a := unionComp A B) (b := interComp A B)).trans
      (interComp_add_unionComp_le_discComp A B)
  refine ⟨h1, ?_⟩
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hB
  have hreach : ReachableFrom A B :=
    interComp_ne_top_iff.mp (by rw [ht]; exact ENat.natCast_ne_top t)
  by_cases hnt : IsNontrivial A
  · have hcov_le : coverComp A B ≤ (t : ℕ∞) := (coverComp_le_interComp A B).trans (le_of_eq ht)
    have hcov_fin : coverComp A B ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top t) hcov_le
    obtain ⟨Λ, hΛ, hcard⟩ := exists_isCover_card_eq_coverComp hcov_fin
    have hΛ_le : Λ.card ≤ t := by
      rw [← hcard] at hcov_le; exact_mod_cast hcov_le
    have hcov_B := covered_by_gens_of_isCover hnt hΛ
    obtain ⟨S, hS⟩ := exists_propSpec_of_isCover hcov_B hΛ hΛ_le
    obtain ⟨P, hvP, hmP, _, hlenP⟩ := propSpec_acyclic_bounds S
    rw [hS] at hmP
    have hstrip_len : ∀ (avail : Finset (Finset Γ)) (Q : List (GenStep Γ)),
        ValidSteps (insert ∅ avail) Q →
        ∃ Q' : List (GenStep Γ),
          ValidSteps avail Q' ∧ Q'.length ≤ Q.length ∧
          ∀ X ∈ endPool (insert ∅ avail) Q, X.Nonempty → X ∈ endPool avail Q' := by
      intro avail Q hv
      induction Q generalizing avail with
      | nil =>
        refine ⟨[], by simp, le_refl 0, fun X hX hne ↦ ?_⟩
        rw [endPool_nil] at hX ⊢
        rcases Finset.mem_insert.mp hX with rfl | hXa
        · exact absurd hne Finset.not_nonempty_empty
        · exact hXa
      | cons s rest ih =>
        rw [validSteps_cons] at hv
        rcases hv with ⟨hl, hr, hrest⟩
        have hswap : insert s.eval (insert ∅ avail) = insert ∅ (insert s.eval avail) :=
          (Finset.insert_comm ∅ s.eval avail).symm
        by_cases hs : s.eval = ∅
        · rw [hs, Finset.insert_idem] at hrest
          obtain ⟨Q', hv', hl', hm'⟩ := ih avail hrest
          refine ⟨Q', hv', by rw [List.length_cons]; omega, fun X hX hne ↦ ?_⟩
          rw [endPool_cons, hs, Finset.insert_idem] at hX
          exact hm' X hX hne
        · by_cases hl0 : s.lhs = ∅
          · have hop : s.op = .union := by
              cases h : s.op
              · rfl
              · exfalso; apply hs
                have : s.eval = s.lhs ∩ s.rhs := by
                  rcases s with ⟨op, l, r⟩; dsimp at h; subst h; exact GenStep.eval_inter l r
                simp [this, hl0]
            have hse : s.eval = s.rhs := by
              rcases s with ⟨op, l, r⟩; dsimp at hop hl0; subst hop; subst hl0
              simp
            have hr_avail : s.rhs ∈ avail := by
              rcases Finset.mem_insert.mp hr with hr0 | hra
              · exact absurd (hse.trans hr0) hs
              · exact hra
            have hins : insert s.eval (insert ∅ avail) = insert ∅ avail := by
              rw [hse, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hr_avail)]
            rw [hins] at hrest
            obtain ⟨Q', hv', hl', hm'⟩ := ih avail hrest
            refine ⟨Q', hv', by rw [List.length_cons]; omega, fun X hX hne ↦ ?_⟩
            rw [endPool_cons, hins] at hX
            exact hm' X hX hne
          · by_cases hr0 : s.rhs = ∅
            · have hop : s.op = .union := by
                cases h : s.op
                · rfl
                · exfalso; apply hs
                  have : s.eval = s.lhs ∩ s.rhs := by
                    rcases s with ⟨op, l, r⟩; dsimp at h; subst h; exact GenStep.eval_inter l r
                  simp [this, hr0]
              have hse : s.eval = s.lhs := by
                rcases s with ⟨op, l, r⟩; dsimp at hop hr0; subst hop; subst hr0
                simp
              have hl_avail : s.lhs ∈ avail := by
                rcases Finset.mem_insert.mp hl with hl0' | hla
                · exact absurd hl0' hl0
                · exact hla
              have hins : insert s.eval (insert ∅ avail) = insert ∅ avail := by
                rw [hse, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hl_avail)]
              rw [hins] at hrest
              obtain ⟨Q', hv', hl', hm'⟩ := ih avail hrest
              refine ⟨Q', hv', by rw [List.length_cons]; omega, fun X hX hne ↦ ?_⟩
              rw [endPool_cons, hins] at hX
              exact hm' X hX hne
            · have hla : s.lhs ∈ avail := (Finset.mem_insert.mp hl).resolve_left hl0
              have hra : s.rhs ∈ avail := (Finset.mem_insert.mp hr).resolve_left hr0
              rw [hswap] at hrest
              obtain ⟨Q', hv', hl', hm'⟩ := ih (insert s.eval avail) hrest
              refine ⟨s :: Q', (validSteps_cons avail s Q').mpr ⟨hla, hra, hv'⟩,
                by simp only [List.length_cons]; omega, fun X hX hne ↦ ?_⟩
              rw [endPool_cons, hswap] at hX
              rw [endPool_cons]
              exact hm' X hX hne
    obtain ⟨P', hvP', hlenP', hmP'⟩ := hstrip_len B P hvP
    have hAmem := hmP' A hmP hnt.nonempty
    have hgen := generatesFrom_of_mem_endPool hvP' hAmem
    have hle := discComp_le hgen
    have hbound : (P' ++ [GenStep.mk .union A A]).length ≤ 12 * (t + B.card) ^ 3 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      let u := t + B.card
      have hu : 1 ≤ u := by omega
      have hu3 : u ≤ u ^ 3 := Nat.le_self_pow (by omega) u
      have ht_le : t ≤ u := by omega
      have ht2 : t ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left ht_le 2
      have h1 : t ^ 2 * (2 * (B.card + t) + 4) ≤ u ^ 2 * (2 * u + 4 * u) := by
        have hadd : 2 * (B.card + t) + 4 ≤ 2 * u + 4 * u := by omega
        exact Nat.mul_le_mul ht2 hadd
      have h2 : u ^ 2 * (2 * u + 4 * u) = 6 * u ^ 3 := by ring
      have h3 : P'.length + 1 ≤ 6 * u ^ 3 + u + 2 := by omega
      change P'.length + 1 ≤ 12 * u ^ 3
      omega
    exact hle.trans (by exact_mod_cast hbound)
  · rw [isNontrivial_iff] at hnt
    by_cases hA0 : A = ∅
    · subst hA0
      have hall := (discComp_empty_ne_top_iff B).mp (discComp_ne_top_iff.mpr hreach)
      have hLne : B.toList ≠ [] := by
        intro hnil
        have : B = ∅ := Finset.toList_eq_nil.mp hnil
        exact hB.ne_empty this
      obtain ⟨hv, hmem, _, hlen, hinter⟩ :=
        foldInterSteps_valid B B.toList hLne (fun X hX ↦ Finset.mem_toList.mp hX)
      have heq : (foldInterSteps B.toList hLne).2 = ∅ := by
        ext x; rw [hinter]
        simp only [Finset.mem_toList, Finset.notMem_empty, iff_false]
        push Not; exact hall.2 x
      rw [heq] at hmem
      have hgen := generatesFrom_of_mem_endPool hv hmem
      have hle := discComp_le hgen
      have hbound : ((foldInterSteps B.toList hLne).1 ++ [GenStep.mk .union ∅ ∅]).length ≤
          12 * (t + B.card) ^ 3 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        have hlenL : B.toList.length = B.card := Finset.length_toList B
        have hu : 1 ≤ t + B.card := by omega
        have h1 : t + B.card ≤ (t + B.card) ^ 3 := Nat.le_self_pow (by omega) _
        omega
      exact hle.trans (by exact_mod_cast hbound)
    · have huniv : A = Finset.univ := by by_contra hnu; exact hnt ⟨hA0, hnu⟩
      subst huniv
      have hLne : B.toList ≠ [] := by
        intro hnil
        have : B = ∅ := Finset.toList_eq_nil.mp hnil
        exact hB.ne_empty this
      obtain ⟨hv, hmem, _, hlen, hun⟩ :=
        foldUnionSteps_spec B B.toList hLne (fun X hX ↦ Finset.mem_toList.mp hX)
      have hcov : ∀ x : Γ, ∃ G ∈ B, x ∈ G := by
        by_cases hΓ : (Finset.univ : Finset Γ).Nonempty
        · exact fun x ↦ ((reachableFrom_iff_of_nonempty hΓ).mp hreach).1 x (Finset.mem_univ x)
        · intro x; exact absurd ⟨x, Finset.mem_univ x⟩ hΓ
      have heq : (foldUnionSteps B.toList hLne).2 = Finset.univ := by
        ext x; rw [hun]; simp only [Finset.mem_toList, Finset.mem_univ, iff_true]; exact hcov x
      rw [heq] at hmem
      have hgen := generatesFrom_of_mem_endPool hv hmem
      have hle := discComp_le hgen
      have hbound :
          ((foldUnionSteps B.toList hLne).1 ++ [GenStep.mk .union Finset.univ Finset.univ]).length ≤
            12 * (t + B.card) ^ 3 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        have hlenL : B.toList.length = B.card := Finset.length_toList B
        have hu : 1 ≤ t + B.card := by omega
        have h1 : t + B.card ≤ (t + B.card) ^ 3 := Nat.le_self_pow (by omega) _
        omega
      exact hle.trans (by exact_mod_cast hbound)

/-! ### Remark 29 (`main.tex:1022`): Stone Representation for Finite Boolean Algebras -/

/-- Every non-zero element of a finite Boolean algebra lies above an atom. -/
private theorem exists_atom_le_of_ne_bot {ℬ : Type*} [BooleanAlgebra ℬ] [Finite ℬ]
    {b : ℬ} (hb : b ≠ ⊥) : ∃ a : ℬ, IsAtom a ∧ a ≤ b := by
  classical
  cases nonempty_fintype ℬ
  have hind : ∀ (n : ℕ) (x : ℬ), x ≠ ⊥ → (Finset.univ.filter fun y : ℬ ↦ y ≤ x).card ≤ n →
      ∃ a : ℬ, IsAtom a ∧ a ≤ x := by
    intro n
    induction n with
    | zero =>
      intro x _ hle
      have hpos : 0 < (Finset.univ.filter fun y : ℬ ↦ y ≤ x).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_refl x⟩⟩
      omega
    | succ d ih =>
      intro x hx hle
      by_cases hat : IsAtom x
      · exact ⟨x, hat, le_refl x⟩
      · have hnot : ¬ (∀ y : ℬ, y < x → y = ⊥) := fun hall ↦ hat ⟨hx, hall⟩
        push Not at hnot
        obtain ⟨y, hyx, hyne⟩ := hnot
        have hssub : (Finset.univ.filter fun z : ℬ ↦ z ≤ y) ⊂
            (Finset.univ.filter fun z : ℬ ↦ z ≤ x) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.trans hyx.le⟩
          · have hxmem : x ∈ Finset.univ.filter fun z : ℬ ↦ z ≤ y := by
              rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_refl x⟩
            exact not_le_of_gt hyx (Finset.mem_filter.mp hxmem).2
        have hlt := Finset.card_lt_card hssub
        obtain ⟨a, ha, hay⟩ := ih y hyne (by omega)
        exact ⟨a, ha, hay.trans hyx.le⟩
  exact hind (Finset.univ.filter fun y : ℬ ↦ y ≤ b).card b hb (le_refl _)

/-- **Remark 29 (`main.tex:1022`, Stone representation of finite Boolean algebras)**:
every finite Boolean algebra `ℬ` is order-isomorphic to the powerset finset algebra
`Finset {a : ℬ // IsAtom a}`, transporting joins to `∪` and meets to `∩` (so
Theorems 22 and 24 apply verbatim to any finite Boolean algebra). -/
noncomputable def boolAlgAtomEquiv (ℬ : Type*) [BooleanAlgebra ℬ] [Finite ℬ] :
    ℬ ≃o Finset {a : ℬ // IsAtom a} := by
  classical
  have : Fintype ℬ := Fintype.ofFinite ℬ
  let toF : ℬ → Finset {a : ℬ // IsAtom a} := fun b ↦
    Finset.univ.filter fun a : {a : ℬ // IsAtom a} ↦ a.1 ≤ b
  let ofF : Finset {a : ℬ // IsAtom a} → ℬ := fun S ↦ S.sup Subtype.val
  have hatom_sup : ∀ (a : ℬ), IsAtom a → ∀ (x y : ℬ), a ≤ x ⊔ y ↔ a ≤ x ∨ a ≤ y := by
    intro a ha x y
    constructor
    · intro hle
      by_contra hneither
      push Not at hneither
      have h1 : a ⊓ x = ⊥ := ha.le_iff.mp inf_le_left |>.resolve_right
        fun heq ↦ hneither.1 (heq ▸ inf_le_right)
      have h2 : a ⊓ y = ⊥ := ha.le_iff.mp inf_le_left |>.resolve_right
        fun heq ↦ hneither.2 (heq ▸ inf_le_right)
      have hbot : a = ⊥ := by
        calc a = a ⊓ (x ⊔ y) := (inf_eq_left.mpr hle).symm
          _ = (a ⊓ x) ⊔ (a ⊓ y) := inf_sup_left a x y
          _ = ⊥ ⊔ ⊥ := by rw [h1, h2]
          _ = ⊥ := bot_sup_eq _
      exact ha.1 hbot
    · rintro (h | h)
      · exact h.trans le_sup_left
      · exact h.trans le_sup_right
  have hatom_finset_sup : ∀ (a : {a : ℬ // IsAtom a}) (S : Finset {a : ℬ // IsAtom a}),
      a.1 ≤ S.sup Subtype.val ↔ a ∈ S := by
    intro a S
    induction S using Finset.induction with
    | empty => simp [a.2.1]
    | insert b T hbT ih =>
      rw [Finset.sup_insert, hatom_sup a.1 a.2, ih, Finset.mem_insert]
      constructor
      · rintro (hab | haT)
        · left
          exact Subtype.ext ((b.2.le_iff.mp hab).resolve_left a.2.1)
        · exact Or.inr haT
      · rintro (rfl | haT)
        · exact Or.inl (le_refl _)
        · exact Or.inr haT
  have hleft : Function.LeftInverse ofF toF := by
    intro b
    apply le_antisymm
    · exact Finset.sup_le fun a ha ↦ (Finset.mem_filter.mp ha).2
    · by_contra hnot
      have hne : b \ ofF (toF b) ≠ ⊥ := by
        intro hemp; exact hnot (sdiff_eq_bot_iff.mp hemp)
      obtain ⟨a, ha, hale⟩ := exists_atom_le_of_ne_bot hne
      have hab : a ≤ b := hale.trans sdiff_le
      have haS : ⟨a, ha⟩ ∈ toF b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      have ha_of : a ≤ ofF (toF b) := Finset.le_sup (f := Subtype.val) haS
      have hdisj : Disjoint (ofF (toF b)) (b \ ofF (toF b)) := disjoint_sdiff_self_right
      exact ha.1 (le_bot_iff.mp ((le_inf ha_of hale).trans hdisj.le_bot))
  have hright : Function.RightInverse ofF toF := by
    intro S
    ext a
    simp only [toF, ofF, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hatom_finset_sup a S
  refine
    { toFun := toF
      invFun := ofF
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := by
        intro x y
        constructor
        · intro hsub
          rw [← hleft x, ← hleft y]
          exact Finset.sup_mono hsub
        · intro hxy a ha
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
          exact (Finset.mem_filter.mp ha).2.trans hxy }

/-- `boolAlgAtomEquiv` maps Boolean algebra joins `⊔` to set unions `∪`. -/
theorem boolAlgAtomEquiv_sup {ℬ : Type*} [BooleanAlgebra ℬ] [Finite ℬ] [DecidableEq ℬ]
    (x y : ℬ) : boolAlgAtomEquiv ℬ (x ⊔ y) = boolAlgAtomEquiv ℬ x ∪ boolAlgAtomEquiv ℬ y :=
  map_sup (boolAlgAtomEquiv ℬ) x y

/-- `boolAlgAtomEquiv` maps Boolean algebra meets `⊓` to set intersections `∩`. -/
theorem boolAlgAtomEquiv_inf {ℬ : Type*} [BooleanAlgebra ℬ] [Finite ℬ] [DecidableEq ℬ]
    (x y : ℬ) : boolAlgAtomEquiv ℬ (x ⊓ y) = boolAlgAtomEquiv ℬ x ∩ boolAlgAtomEquiv ℬ y :=
  map_inf (boolAlgAtomEquiv ℬ) x y

/-! ## 2. Section 3.4: Claims 31–34 and Theorem 30 / Theorem 3 (`t:fusion_cyclic`) -/

/-- One backward closure step for the top-down `(X, Y)` partition in the proof of
Theorem 30 (`main.tex:1084`). -/
private def badWireStep {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    (P : CyclicProg Γ t) (U : Finset Γ) (F : Finset (Finset Γ)) (a : Γ)
    (X : Finset (Fin t)) : Finset (Fin t) :=
  X ∪ Finset.univ.filter fun j : Fin t ↦
    ∃ i ∈ X, ((P i).lhs = .inl j ∨ (P i).rhs = .inl j) ∧
      a ∈ evalAt P t j ∧ evalAt P t j ∩ U ∉ F

/-- Iterated top-down bad wire set `X` starting from the output wire `t - 1`. -/
private def badWireAt {Γ : Type*} [DecidableEq Γ] {t : ℕ} (ht : 0 < t)
    (P : CyclicProg Γ t) (U : Finset Γ) (F : Finset (Finset Γ)) (a : Γ) : ℕ → Finset (Fin t)
  | 0 => {⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩}
  | r + 1 => badWireStep P U F a (badWireAt ht P U F a r)

/-- Final bad wire set `X ⊆ Fin t` after `t` rounds (`main.tex:1084`). -/
private def badWireSet {Γ : Type*} [DecidableEq Γ] {t : ℕ} (ht : 0 < t)
    (P : CyclicProg Γ t) (U : Finset Γ) (F : Finset (Finset Γ)) (a : Γ) : Finset (Fin t) :=
  badWireAt ht P U F a t

private theorem badWireAt_subset_succ {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    (ht : 0 < t) (P : CyclicProg Γ t) (U : Finset Γ) (F : Finset (Finset Γ)) (a : Γ) (r : ℕ) :
    badWireAt ht P U F a r ⊆ badWireAt ht P U F a (r + 1) :=
  Finset.subset_union_left

private theorem badWireSet_fixed {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    (ht : 0 < t) (P : CyclicProg Γ t) (U : Finset Γ) (F : Finset (Finset Γ)) (a : Γ) :
    badWireStep P U F a (badWireSet ht P U F a) = badWireSet ht P U F a := by
  by_contra hne
  have hstrict : ∀ r ≤ t, badWireAt ht P U F a r ≠ badWireAt ht P U F a (r + 1) := by
    intro r hr heq
    apply hne
    have hconst : ∀ d ≥ r, badWireAt ht P U F a d = badWireAt ht P U F a r := by
      intro d hd
      induction hd with
      | refl => rfl
      | @step n _ ihn =>
        change badWireStep P U F a (badWireAt ht P U F a n) = _
        rw [ihn]; exact heq.symm
    change badWireAt ht P U F a (t + 1) = badWireAt ht P U F a t
    rw [hconst (t + 1) (by omega), hconst t hr]
  have hgrow : ∀ r ≤ t + 1, r + 1 ≤ (badWireAt ht P U F a r).card := by
    intro r hr
    induction r with
    | zero => simp [badWireAt]
    | succ d ih =>
      have hssub : badWireAt ht P U F a d ⊂ badWireAt ht P U F a (d + 1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨badWireAt_subset_succ ht P U F a d, hstrict d (by omega)⟩
      have hlt := Finset.card_lt_card hssub
      have ihd := ih (by omega)
      omega
  have hbig := hgrow t (by omega)
  have hsmall : (badWireAt ht P U F a t).card ≤ t := by
    calc (badWireAt ht P U F a t).card ≤ (Finset.univ : Finset (Fin t)).card :=
          Finset.card_le_univ _
      _ = t := Fintype.card_fin t
  omega

/-- **Claim 32 (`cl:base_case`, `main.tex:1088`)**: the output wire belongs to `X`, and every
wire `j ∈ X` satisfies `a ∈ evalAt P t j` and `evalAt P t j ∩ U ∉ F` (while no generator
in `B` can satisfy both). -/
private theorem badWireSet_base_case {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {t : ℕ} {ht : 0 < t} {P : CyclicProg Γ t}
    (hP : CyclicGenerates B A ht P)
    {F : Finset (Finset Γ)} (hSF : IsSemiFilter (Finset.univ \ A) F)
    {a : Γ} (ha : a ∈ A) (habove : IsAbove B (Finset.univ \ A) a F) :
    let U := Finset.univ \ A
    let X := badWireSet ht P U F a
    (⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ : Fin t) ∈ X ∧
    (∀ j ∈ X, a ∈ evalAt P t j ∧ evalAt P t j ∩ U ∉ F) ∧
    (∀ G ∈ B, ¬ (a ∈ G ∧ G ∩ U ∉ F)) := by
  intro U X
  rcases (cyclicGenerates_iff_evalAt_t B A ht P).mp hP with ⟨_, hout⟩
  have h0_sub : badWireAt ht P U F a 0 ⊆ X := by
    have hle : ∀ r, badWireAt ht P U F a 0 ⊆ badWireAt ht P U F a r := by
      intro r
      induction r with
      | zero => exact Finset.Subset.refl _
      | succ d ih => exact ih.trans (badWireAt_subset_succ ht P U F a d)
    exact hle t
  refine ⟨h0_sub (Finset.mem_singleton_self _), ?_,
    fun G hGB ⟨haG, hnot⟩ ↦ hnot (habove.apply hGB haG)⟩
  have hind : ∀ r : ℕ, ∀ j ∈ badWireAt ht P U F a r, a ∈ evalAt P t j ∧ evalAt P t j ∩ U ∉ F := by
    intro r
    induction r with
    | zero =>
      intro j hj
      rw [Finset.mem_singleton.mp hj, hout]
      have hemp : A ∩ U = ∅ := by ext x; simp [U]
      rw [hemp]
      exact ⟨ha, hSF.empty_notMem⟩
    | succ d ih =>
      intro j hj
      rcases Finset.mem_union.mp hj with h1 | h2
      · exact ih j h1
      · rcases (Finset.mem_filter.mp h2).2 with ⟨_, _, _, ha', hnot⟩
        exact ⟨ha', hnot⟩
  exact hind t

/-- **Claim 33 (`cl:intersection`, `main.tex:1094`)**: for every wire `j ∈ X`, at least one
operand of `P j` is an internal wire in `X`. -/
private theorem badWireSet_has_bad_operand {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {t : ℕ} {ht : 0 < t} {P : CyclicProg Γ t}
    (hP : CyclicGenerates B A ht P)
    {F : Finset (Finset Γ)} (hSF : IsSemiFilter (Finset.univ \ A) F)
    {a : Γ} (ha : a ∈ A) (habove : IsAbove B (Finset.univ \ A) a F)
    (hpres : ∀ s : Fin t, (P s).op = .inter →
      PreservesPair F (evalOperand (evalAt P t) (P s).lhs ∩ (Finset.univ \ A),
        evalOperand (evalAt P t) (P s).rhs ∩ (Finset.univ \ A)))
    {j : Fin t} (hj : j ∈ badWireSet ht P (Finset.univ \ A) F a) :
    (∃ j' ∈ badWireSet ht P (Finset.univ \ A) F a, (P j).lhs = .inl j') ∨
    (∃ j' ∈ badWireSet ht P (Finset.univ \ A) F a, (P j).rhs = .inl j') := by
  let U := Finset.univ \ A
  let X := badWireSet ht P U F a
  rcases (cyclicGenerates_iff_evalAt_t B A ht P).mp hP with ⟨hgens, _⟩
  have hgens' := (cyclicUsesGens_iff B P).mp hgens
  obtain ⟨_, hXspec, _⟩ := badWireSet_base_case hP hSF ha habove
  obtain ⟨haj, hjF⟩ := hXspec j hj
  have hst := evalAt_t_eq_evalInst P j
  have hadd : ∀ opd : CyclicOperand Γ t,
      ((P j).lhs = opd ∨ (P j).rhs = opd) →
      (∀ G, opd = .inr G → G ∈ B) →
      a ∈ evalOperand (evalAt P t) opd →
      evalOperand (evalAt P t) opd ∩ U ∉ F →
      ∃ j' ∈ X, opd = .inl j' := by
    rintro (j' | G) hside hG haop hnotF
    · refine ⟨j', ?_, rfl⟩
      dsimp only [X]
      rw [← badWireSet_fixed ht P U F a]
      refine Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j', j, hj, hside, ?_, ?_⟩)
      · simpa using haop
      · simpa using hnotF
    · exfalso
      rw [evalOperand_inr] at haop hnotF
      exact hnotF (habove.apply (hG G rfl) haop)
  rcases hPj : P j with ⟨op, l, r⟩
  cases op with
  | union =>
    rw [hPj, evalInst_union] at hst
    rw [hst] at haj hjF
    rcases Finset.mem_union.mp haj with hal | har
    · have hlnot : evalOperand (evalAt P t) l ∩ U ∉ F := fun hlF ↦
        hjF (hSF.upward hlF (Finset.inter_subset_inter_right Finset.subset_union_left)
          Finset.inter_subset_right)
      obtain ⟨j', hj'X, hl_eq⟩ := hadd l (Or.inl (by rw [hPj]))
        (fun G hG ↦ (hgens' j).1 G (by rw [hPj]; exact hG)) hal hlnot
      exact Or.inl ⟨j', hj'X, hl_eq⟩
    · have hrnot : evalOperand (evalAt P t) r ∩ U ∉ F := fun hrF ↦
        hjF (hSF.upward hrF (Finset.inter_subset_inter_right Finset.subset_union_right)
          Finset.inter_subset_right)
      obtain ⟨j', hj'X, hr_eq⟩ := hadd r (Or.inr (by rw [hPj]))
        (fun G hG ↦ (hgens' j).2 G (by rw [hPj]; exact hG)) har hrnot
      exact Or.inr ⟨j', hj'X, hr_eq⟩
  | inter =>
    rw [hPj, evalInst_inter] at hst
    rw [hst] at haj hjF
    rcases Finset.mem_inter.mp haj with ⟨hal, har⟩
    by_cases hlF : evalOperand (evalAt P t) l ∩ U ∈ F
    · have hrnot : evalOperand (evalAt P t) r ∩ U ∉ F := by
        intro hrF
        have hp := ((preservesPair_iff _ _).mp (hpres j (by simp [hPj])))
          (by simpa [hPj] using hlF) (by simpa [hPj] using hrF)
        have heq : (evalOperand (evalAt P t) (P j).lhs ∩ U) ∩
            (evalOperand (evalAt P t) (P j).rhs ∩ U) =
            (evalOperand (evalAt P t) l ∩ evalOperand (evalAt P t) r) ∩ U := by
          rw [hPj]; ext x; simp
        rw [heq] at hp
        exact hjF hp
      obtain ⟨j', hj'X, hr_eq⟩ := hadd r (Or.inr (by rw [hPj]))
        (fun G hG ↦ (hgens' j).2 G (by rw [hPj]; exact hG)) har hrnot
      exact Or.inr ⟨j', hj'X, hr_eq⟩
    · obtain ⟨j', hj'X, hl_eq⟩ := hadd l (Or.inl (by rw [hPj]))
        (fun G hG ↦ (hgens' j).1 G (by rw [hPj]; exact hG)) hal hlF
      exact Or.inl ⟨j', hj'X, hl_eq⟩

/-- **Claim 34 (`cl:union`, `main.tex:1100`)**: for a union wire `j ∈ X`, any operand `opd`
not in `X` (either a generator in `B` or a wire in `Y = Fin t \ X`) cannot contain `a`. -/
private theorem badWireSet_union_good_operand_notMem {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {t : ℕ} {ht : 0 < t} {P : CyclicProg Γ t}
    (hP : CyclicGenerates B A ht P)
    {F : Finset (Finset Γ)} (hSF : IsSemiFilter (Finset.univ \ A) F)
    {a : Γ} (ha : a ∈ A) (habove : IsAbove B (Finset.univ \ A) a F)
    {j : Fin t} (hj : j ∈ badWireSet ht P (Finset.univ \ A) F a)
    (hop : (P j).op = .union)
    {opd : CyclicOperand Γ t} (hside : (P j).lhs = opd ∨ (P j).rhs = opd)
    (hgood : ∀ j' ∈ badWireSet ht P (Finset.univ \ A) F a, opd ≠ .inl j') :
    a ∉ evalOperand (evalAt P t) opd := by
  let U := Finset.univ \ A
  let X := badWireSet ht P U F a
  rcases (cyclicGenerates_iff_evalAt_t B A ht P).mp hP with ⟨hgens, _⟩
  have hgens' := (cyclicUsesGens_iff B P).mp hgens
  obtain ⟨_, hXspec, _⟩ := badWireSet_base_case hP hSF ha habove
  have hjF : evalAt P t j ∩ U ∉ F := (hXspec j hj).2
  have hst := evalAt_t_eq_evalInst P j
  have hPj : P j = ⟨.union, (P j).lhs, (P j).rhs⟩ := by
    rcases hQ : P j with ⟨op, l, r⟩; rw [hQ] at hop; dsimp only at hop; subst hop; rfl
  rw [hPj, evalInst_union] at hst
  have hsub_st : evalOperand (evalAt P t) opd ⊆ evalAt P t j := by
    rw [hst]
    rcases hside with hl | hr
    · rw [← hl]; exact Finset.subset_union_left
    · rw [← hr]; exact Finset.subset_union_right
  have hopNotF : evalOperand (evalAt P t) opd ∩ U ∉ F := fun hmemF ↦
    hjF (hSF.upward hmemF (Finset.inter_subset_inter_right hsub_st) Finset.inter_subset_right)
  intro haop
  rcases opd with j' | G
  · have hj'X : j' ∈ X := by
      dsimp only [X]
      rw [← badWireSet_fixed ht P U F a]
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j', j, hj, hside, by simpa using haop, by simpa using hopNotF⟩)
    exact hgood j' hj'X rfl
  · rw [evalOperand_inr] at haop hopNotF
    have hGB : G ∈ B := by
      rcases hside with hl | hr
      · exact (hgens' j).1 G hl
      · exact (hgens' j).2 G hr
    exact hopNotF (habove.apply hGB haop)

/-- **Theorem 30 (Direction `ρ ≤ D_∩^∘`, `t:fusion_cyclic`, `main.tex:1043–1110`)**:
proved via Claims 31–34 (the top-down `(X, Y)`-partition argument). -/
theorem coverComp_le_cyclicInterComp {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) :
    coverComp A B ≤ cyclicInterComp A B := by
  rw [le_cyclicInterComp_iff]
  intro t ht P hP
  rcases (cyclicGenerates_iff_evalAt_t B A ht P).mp hP with ⟨_, hout⟩
  let U := Finset.univ \ A
  let S_inter := Finset.univ.filter fun s : Fin t ↦ (P s).op == .inter
  let Λ : Finset (Finset Γ × Finset Γ) :=
    S_inter.image fun s ↦ (evalOperand (evalAt P t) (P s).lhs ∩ U,
      evalOperand (evalAt P t) (P s).rhs ∩ U)
  have hcov : IsCover A B Λ := by
    rw [isCover_iff]
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨s, _, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    · intro F hSF hpres a ha habove
      have hpres_s : ∀ s : Fin t, (P s).op = .inter →
          PreservesPair F (evalOperand (evalAt P t) (P s).lhs ∩ U,
            evalOperand (evalAt P t) (P s).rhs ∩ U) := fun s hop ↦
        (preserves_iff F Λ).mp hpres _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ s, by simp [hop]⟩))
      let X := badWireSet ht P U F a
      have hnever : ∀ (r : ℕ) (j : Fin t), j ∈ X → a ∉ evalAt P r j := by
        intro r
        induction r with
        | zero => intro j _; rw [evalAt_zero]; exact Finset.notMem_empty a
        | succ d ih =>
          intro j hjX haj
          rw [evalAt_succ] at haj
          rcases Finset.mem_union.mp haj with hd | hinst
          · exact ih j hjX hd
          · have hbad := badWireSet_has_bad_operand hP hSF ha habove hpres_s hjX
            rcases hPj : P j with ⟨op, l, r⟩
            cases op with
            | inter =>
              rw [hPj, evalInst_inter] at hinst
              rcases Finset.mem_inter.mp hinst with ⟨hal, har⟩
              rcases hbad with ⟨j', hj'X, hl⟩ | ⟨j', hj'X, hr⟩
              · rw [hPj] at hl; dsimp only at hl; subst hl
                exact ih j' hj'X (by simpa using hal)
              · rw [hPj] at hr; dsimp only at hr; subst hr
                exact ih j' hj'X (by simpa using har)
            | union =>
              rw [hPj, evalInst_union] at hinst
              have hmono : ∀ opd : CyclicOperand Γ t,
                  a ∈ evalOperand (evalAt P d) opd → a ∈ evalOperand (evalAt P t) opd := by
                rintro (w | G) haw
                · rw [evalOperand_inl] at haw ⊢
                  by_cases hdt : d ≤ t
                  · exact evalAt_mono P hdt w haw
                  · rw [evalAt_eq_evalAt_t P (by omega)] at haw; exact haw
                · simpa using haw
              rcases Finset.mem_union.mp hinst with hal | har
              · by_cases hlX : ∃ j' ∈ X, l = .inl j'
                · rcases hlX with ⟨j', hj'X, rfl⟩
                  exact ih j' hj'X (by simpa using hal)
                · push Not at hlX
                  exact badWireSet_union_good_operand_notMem hP hSF ha habove hjX
                    (by simp [hPj]) (Or.inl (by rw [hPj])) hlX (hmono l hal)
              · by_cases hrX : ∃ j' ∈ X, r = .inl j'
                · rcases hrX with ⟨j', hj'X, rfl⟩
                  exact ih j' hj'X (by simpa using har)
                · push Not at hrX
                  exact badWireSet_union_good_operand_notMem hP hSF ha habove hjX
                    (by simp [hPj]) (Or.inr (by rw [hPj])) hrX (hmono r har)
      obtain ⟨houtX, _, _⟩ := badWireSet_base_case hP hSF ha habove
      have := hnever t ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ houtX
      rw [hout] at this
      exact this ha
  calc coverComp A B ≤ (Λ.card : ℕ∞) := coverComp_le hcov
    _ ≤ (S_inter.card : ℕ∞) := by exact_mod_cast Finset.card_image_le
    _ = (cyclicInterCount P : ℕ∞) := by rw [cyclicInterCount_eq]

/-- **Theorem 30 & Theorem 3 (`t:fusion_cyclic`, `thm:intro_fusion_cyclic`, Exact
characterization of cover complexity)**: for every non-trivial `A ⊆ Γ` and generator
family `B`, `ρ(A, B) = D_∩^∘(A | B)`. -/
theorem coverComp_eq_cyclicInterComp {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} (hA : IsNontrivial A) (B : Finset (Finset Γ)) :
    coverComp A B = cyclicInterComp A B := by
  apply le_antisymm
  · exact coverComp_le_cyclicInterComp A B
  · rw [le_coverComp_iff]
    intro Λ hΛ
    have hcov_B := covered_by_gens_of_isCover hA hΛ
    obtain ⟨S, hS⟩ := exists_propSpec_of_isCover hcov_B hΛ (le_refl Λ.card)
    obtain ⟨t, ht, P, hP, hcnt⟩ := propSpec_cyclic_realization S
    rw [hS] at hP
    simpa [hcnt] using cyclicInterComp_le hP

/-- **Exact bridge to `Cslib.Circuits.CyclicCircuit.ecomplexityFrom`**: for every non-trivial
`A ⊆ Γ` and generator family `B` enumerated by `input : Fin m → Set Γ`,
`cyclicInterComp A B` equals `Cslib.Circuits.CyclicCircuit.ecomplexityFrom` over
`Monotone.setInterpretation` with `Monotone.andCost`. -/
theorem cyclicInterComp_eq_cslib_cyclic_ecomplexityFrom {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {m : ℕ} {A : Finset Γ} (hA : IsNontrivial A) (B : Finset (Finset Γ)) (input : Fin m → Set Γ)
    (hB : ∀ G ∈ B, ∃ i : Fin m, input i = (G : Set Γ))
    (hin : ∀ i : Fin m, ∃ G ∈ B, (G : Set Γ) = input i) :
    cyclicInterComp A B =
      Cslib.Circuits.CyclicCircuit.ecomplexityFrom (Cslib.Circuits.Monotone.setInterpretation Γ)
        Cslib.Circuits.Monotone.setInterpretation_mono Cslib.Circuits.Monotone.andCost
        (fun _ : Unit ↦ fun _ : Fin 1 ↦ (A : Set Γ)) (fun _ : Unit ↦ input) := by
  rw [← coverComp_eq_cyclicInterComp hA B,
    coverComp_eq_cslib_pairCoverComplexity A B input hB hin,
    Cslib.Circuits.Fusion.pairCoverComplexity_eq_cyclic_ecomplexityFrom]

end Papers.arxiv_2503_14117
