module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Arrieta, "Joins of closed sublocales
   are not always a coframe", arXiv:2510.00987, https://arxiv.org/abs/2510.00987, DOI:
   https://doi.org/10.1007/s11083-025-09725-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.Frame.ClosedJoin
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import Papers.arxiv_2510_00987.RealRegularOpenCounterexample

import Mathlib.Tactic.TFAE

/-!
# Main Counterexample: Joins of Closed Sublocales Need Not Form a Coframe

This module formalizes the weak-subfitness characterization for joins of closed sublocales,
localic symmetry, weak subfitness of $\mathsf{S}_c(K(\Omega(\mathbb{R})))$, and the negative
resolution of the Picado–Pultr–Tozzi coframe problem from Section 3 of Igor Arrieta, *Joins of
closed sublocales are not always a coframe* (`arXiv:2510.00987v2`,
`joinscoframe.tex`).

Specifically:
1. We prove the three-way equivalence characterizing when `Sublocale.ClosedJoin L` is weakly subfit
   in terms of proper open and proper open dense sublocales (`isWeaklySubfitFrame_closedJoin_tfae`),
   and introduce symmetric locales (`IsSymmetricLocale`).
2. Using translation homogeneity of `ℝ`, we prove that `Sublocale.ClosedJoin (K(Ω(ℝ)))` is weakly
   subfit (`isWeaklySubfitFrame_closedJoin_murchistonStanley_opens_real`, equivalently
   `isSymmetricLocale_murchistonStanley_opens_real`).
3. Combining weak subfitness of `Sublocale.ClosedJoin (K(Ω(ℝ)))` with the Picado–Pultr
   coframe-to-Boolean collapse (`Order.IsWeaklySubfitFrame.compl_eq_sInf`,
   `Order.IsWeaklySubfitFrame.sup_compl_eq_top_of_coframeMinimalAxioms`), the Picado–Pultr–Tozzi
   subfitness theorem (`Order.isSubfitFrame_iff_closedJoin_boolean`), and non-subfitness of
   `K(Ω(ℝ))` (`not_isSubfitFrame_murchistonStanley`), we prove that
   `Sublocale.ClosedJoin (K(Ω(ℝ)))` is not a coframe.

## Main declarations

- `Papers.arxiv_2510_00987.isWeaklySubfitFrame_closedJoin_tfae`,
  `Papers.arxiv_2510_00987.isWeaklySubfitFrame_closedJoin_iff_forall_openSublocale`,
  `Papers.arxiv_2510_00987.isWeaklySubfitFrame_closedJoin_iff_forall_dense_openSublocale`:
  three-way open and dense-open sublocale characterization of weak subfitness of
  `Sublocale.ClosedJoin L`.
- `Papers.arxiv_2510_00987.IsSymmetricLocale`,
  `Papers.arxiv_2510_00987.isSymmetricLocale_iff`,
  `Papers.arxiv_2510_00987.isSymmetricLocale_tfae`,
  `Papers.arxiv_2510_00987.instIsSymmetricLocaleOfIsSubfitFrame`,
  `Papers.arxiv_2510_00987.isSymmetricLocale_iff_of_orderIso`: symmetric locales and their
  equivalences and invariance properties.
- `Papers.arxiv_2510_00987.puncturedRealOpenAt`,
  `Papers.arxiv_2510_00987.puncturedRealElemAt`,
  `Papers.arxiv_2510_00987.translationOpensOrderIso`,
  `Papers.arxiv_2510_00987.openSublocale_puncturedRealElemAt_contained`: translation-invariance
  reduction of every proper element of `K(Ω(ℝ))` to `(ℝ \ {0}, ℝ)`.
- `Papers.arxiv_2510_00987.isWeaklySubfitFrame_closedJoin_murchistonStanley_opens_real`,
  `Papers.arxiv_2510_00987.isSymmetricLocale_murchistonStanley_opens_real`: weak subfitness of
  `Sublocale.ClosedJoin (K(Ω(ℝ)))` and localic symmetry of `K(Ω(ℝ))`.
- `Papers.arxiv_2510_00987.compl_eq_sInf_closedJoin_murchistonStanley_opens_real`,
  `Papers.arxiv_2510_00987.not_isCompl_closedJoin_murchistonStanley_opens_real`,
  `Papers.arxiv_2510_00987.isEmpty_coframeMinimalAxioms_closedJoin_murchistonStanley_opens_real`,
  `Papers.arxiv_2510_00987.not_coframe_of_le_iff_closedJoin_murchistonStanley_opens_real`,
  `Papers.arxiv_2510_00987.exists_not_iInf_sup_le_sup_sInf`:
  pseudocomplement formula, non-Booleanness, and failure of coframeness for
  `Sublocale.ClosedJoin (K(Ω(ℝ)))`.

## Source correspondence

- `joinscoframe.tex` (`sec:sec3`, Section 3.1 & Section 3.2):
  - Proposition (`weaksubScL`, lines 228–238): `isWeaklySubfitFrame_closedJoin_tfae`,
    `isWeaklySubfitFrame_closedJoin_iff_forall_openSublocale`,
    `isWeaklySubfitFrame_closedJoin_iff_forall_dense_openSublocale`.
  - Definition of symmetric locale (Section 3.2, line 265): `IsSymmetricLocale`,
    `isSymmetricLocale_iff`, `isSymmetricLocale_tfae`,
    `instIsSymmetricLocaleOfIsSubfitFrame`, `isSymmetricLocale_iff_of_orderIso`.
  - Theorem (`thws`, lines 240–246): `isWeaklySubfitFrame_closedJoin_murchistonStanley_opens_real`,
    `isSymmetricLocale_murchistonStanley_opens_real`.
  - Lemma (`coframes`, Picado–Pultr 2016 Proposition 6.1, lines 250–254):
    `Order.IsWeaklySubfitFrame.compl_eq_sInf`,
    `Order.IsWeaklySubfitFrame.sup_compl_eq_top_of_coframeMinimalAxioms`,
    `Order.IsWeaklySubfitFrame.toCompleteBooleanAlgebra`,
    `compl_eq_sInf_closedJoin_murchistonStanley_opens_real`.
  - Corollary (Section 3.1, lines 256–262): `not_isCompl_closedJoin_murchistonStanley_opens_real`,
    `isEmpty_coframeMinimalAxioms_closedJoin_murchistonStanley_opens_real`,
    `not_coframe_of_le_iff_closedJoin_murchistonStanley_opens_real`,
    `not_completeDistribLattice_of_le_iff_closedJoin_murchistonStanley_opens_real`,
    `exists_not_iInf_sup_le_sup_sInf`.
-/

@[expose] public section

namespace Papers.arxiv_2510_00987

section WeakSubfitnessAndSymmetricLocales

/-- Three-way equivalence characterizing weak subfitness of `Sublocale.ClosedJoin L` in terms of
containment of proper open (and proper open dense) sublocales in proper joins of closed
sublocales. -/
theorem isWeaklySubfitFrame_closedJoin_tfae (L : Type*) [Order.Frame L] :
    List.TFAE
      [Order.IsWeaklySubfitFrame (Sublocale.ClosedJoin L),
       ∀ a : L, Sublocale.openSublocale a ≠ ⊤ →
         ∃ S : Sublocale L, S.IsClosedJoin ∧ S ≠ ⊤ ∧ Sublocale.openSublocale a ≤ S,
       ∀ a : L, Sublocale.openSublocale a ≠ ⊤ → (Sublocale.openSublocale a).IsDense →
         ∃ S : Sublocale L, S.IsClosedJoin ∧ S ≠ ⊤ ∧ Sublocale.openSublocale a ≤ S] := by
  tfae_have 1 → 2 := by
    intro hws a ha
    have hclosed_ne : Sublocale.ClosedJoin.closed a ≠ ⊥ := by
      rw [ne_eq, Sublocale.ClosedJoin.closed_eq_bot_iff]
      exact fun htop ↦ ha (Sublocale.openSublocale_eq_top_iff.mpr htop)
    obtain ⟨T, hT_ne, hT_top⟩ :=
      @Order.IsWeaklySubfitFrame.exists_ne_top_sup_eq_top_of_ne_bot _ _ hws _ hclosed_ne
    refine ⟨(T : Sublocale L), T.isClosedJoin,
      fun htop ↦ hT_ne
        (Sublocale.ClosedJoin.coe_injective (htop.trans Sublocale.ClosedJoin.coe_top.symm)), ?_⟩
    have hsup : Sublocale.closedSublocale a ⊔ (T : Sublocale L) = ⊤ := by
      rw [← Sublocale.ClosedJoin.coe_closed, ← Sublocale.ClosedJoin.coe_sup, hT_top,
        Sublocale.ClosedJoin.coe_top]
    have hinf : Sublocale.openSublocale a =
        (Sublocale.openSublocale a ⊓ Sublocale.closedSublocale a) ⊔
          (Sublocale.openSublocale a ⊓ (T : Sublocale L)) := by
      rw [← inf_sup_left, hsup, inf_top_eq]
    rw [hinf, inf_comm (Sublocale.openSublocale a) (Sublocale.closedSublocale a),
      Sublocale.closedSublocale_inf_openSublocale, bot_sup_eq]
    exact inf_le_right
  tfae_have 2 → 3 := fun h a ha _ ↦ h a ha
  tfae_have 3 → 1 := by
    intro h
    refine ⟨fun S hS ↦ ?_⟩
    rcases S.isClosedJoin with ⟨A, hA⟩
    change (S : Sublocale L) = sSup (Sublocale.closedSublocale '' A) at hA
    have hex : ∃ a ∈ A, Sublocale.closedSublocale a ≠ ⊥ := by
      by_contra! hall
      apply hS
      rw [← Sublocale.ClosedJoin.coe_inj, Sublocale.ClosedJoin.coe_bot, hA]
      exact sSup_eq_bot.mpr (by rintro _ ⟨a, ha, rfl⟩; exact hall a ha)
    obtain ⟨a, haA, ha_ne⟩ := hex
    have hopen_ne : Sublocale.openSublocale a ≠ ⊤ := fun htop ↦
      ha_ne (Sublocale.closedSublocale_eq_bot_iff.mpr (Sublocale.openSublocale_eq_top_iff.mp htop))
    have hclosed_le_S : Sublocale.closedSublocale a ≤ (S : Sublocale L) :=
      hA ▸ le_sSup ⟨a, haA, rfl⟩
    by_cases hdense : (Sublocale.openSublocale a).IsDense
    · obtain ⟨T, hT_closed, hT_ne, hopen_le⟩ := h a hopen_ne hdense
      refine ⟨⟨T, hT_closed⟩,
        fun htop ↦ hT_ne
          ((congrArg Sublocale.ClosedJoin.val htop).trans Sublocale.ClosedJoin.coe_top),
        Sublocale.ClosedJoin.coe_injective ?_⟩
      rw [Sublocale.ClosedJoin.coe_sup, Sublocale.ClosedJoin.coe_top]
      exact top_unique
        ((Sublocale.closedSublocale_sup_openSublocale a).ge.trans
          (sup_le_sup hclosed_le_S hopen_le))
    · rw [Sublocale.isDense_openSublocale_iff] at hdense
      refine ⟨Sublocale.ClosedJoin.closed aᶜ,
        fun htop ↦ hdense (Sublocale.ClosedJoin.closed_eq_top_iff.mp htop),
        Sublocale.ClosedJoin.coe_injective ?_⟩
      rw [Sublocale.ClosedJoin.coe_sup, Sublocale.ClosedJoin.coe_top,
        Sublocale.ClosedJoin.coe_closed]
      exact top_unique ((Sublocale.closedSublocale_sup_openSublocale a).ge.trans
        (sup_le_sup hclosed_le_S (Sublocale.openSublocale_le_closedSublocale_compl a)))
  tfae_finish

/-- `Sublocale.ClosedJoin L` is weakly subfit if and only if every proper open sublocale of `L`
is contained in a proper join of closed sublocales. -/
theorem isWeaklySubfitFrame_closedJoin_iff_forall_openSublocale (L : Type*) [Order.Frame L] :
    Order.IsWeaklySubfitFrame (Sublocale.ClosedJoin L) ↔
      ∀ a : L, Sublocale.openSublocale a ≠ ⊤ →
        ∃ S : Sublocale L, S.IsClosedJoin ∧ S ≠ ⊤ ∧ Sublocale.openSublocale a ≤ S :=
  (isWeaklySubfitFrame_closedJoin_tfae L).out 1 2

/-- `Sublocale.ClosedJoin L` is weakly subfit if and only if every proper open dense sublocale
of `L` is contained in a proper join of closed sublocales. -/
theorem isWeaklySubfitFrame_closedJoin_iff_forall_dense_openSublocale
    (L : Type*) [Order.Frame L] :
    Order.IsWeaklySubfitFrame (Sublocale.ClosedJoin L) ↔
      ∀ a : L, Sublocale.openSublocale a ≠ ⊤ → (Sublocale.openSublocale a).IsDense →
        ∃ S : Sublocale L, S.IsClosedJoin ∧ S ≠ ⊤ ∧ Sublocale.openSublocale a ≤ S :=
  (isWeaklySubfitFrame_closedJoin_tfae L).out 1 3

/-- A locale `L` is *symmetric* if the frame `Sublocale.ClosedJoin L` of joins of closed sublocales
is weakly subfit. -/
class IsSymmetricLocale (L : Type*) [Order.Frame L] : Prop where
  /-- `Sublocale.ClosedJoin L` is a weakly subfit frame. -/
  weaklySubfit_closedJoin : Order.IsWeaklySubfitFrame (Sublocale.ClosedJoin L)

attribute [instance] IsSymmetricLocale.weaklySubfit_closedJoin

/-- Unfolding characterization of `IsSymmetricLocale`. -/
@[grind =]
theorem isSymmetricLocale_iff {L : Type*} [Order.Frame L] :
    IsSymmetricLocale L ↔ Order.IsWeaklySubfitFrame (Sublocale.ClosedJoin L) :=
  ⟨fun h ↦ h.weaklySubfit_closedJoin, fun h ↦ ⟨h⟩⟩

/-- Four-way equivalence characterizing localic symmetry (`IsSymmetricLocale`). -/
theorem isSymmetricLocale_tfae (L : Type*) [Order.Frame L] :
    List.TFAE
      [IsSymmetricLocale L,
       Order.IsWeaklySubfitFrame (Sublocale.ClosedJoin L),
       ∀ a : L, Sublocale.openSublocale a ≠ ⊤ →
         ∃ S : Sublocale L, S.IsClosedJoin ∧ S ≠ ⊤ ∧ Sublocale.openSublocale a ≤ S,
       ∀ a : L, Sublocale.openSublocale a ≠ ⊤ → (Sublocale.openSublocale a).IsDense →
         ∃ S : Sublocale L, S.IsClosedJoin ∧ S ≠ ⊤ ∧ Sublocale.openSublocale a ≤ S] := by
  have ht := isWeaklySubfitFrame_closedJoin_tfae L
  tfae_have 1 ↔ 2 := isSymmetricLocale_iff
  tfae_have 2 ↔ 3 := ht.out 1 2
  tfae_have 3 ↔ 4 := ht.out 2 3
  tfae_finish

/-- Every subfit frame is a symmetric locale. -/
instance instIsSymmetricLocaleOfIsSubfitFrame {L : Type*} [Order.Frame L] [Order.IsSubfitFrame L] :
    IsSymmetricLocale L :=
  ⟨Order.IsWeaklySubfitFrame.of_forall_sup_compl_eq_top
    (Order.isSubfitFrame_iff_closedJoin_boolean.mp inferInstance)⟩

/-- Order-isomorphic frames have equivalent `IsSymmetricLocale` predicates. -/
theorem isSymmetricLocale_iff_of_orderIso {L M : Type*} [Order.Frame L] [Order.Frame M]
    (e : L ≃o M) :
    IsSymmetricLocale L ↔ IsSymmetricLocale M :=
  isSymmetricLocale_iff.trans
    (e.closedJoinCongr.isWeaklySubfitFrame_iff.trans isSymmetricLocale_iff.symm)

end WeakSubfitnessAndSymmetricLocales

section WeakSubfitnessOfCounterexample

open TopologicalSpace

/-- The punctured real line `ℝ \ {x₀}` (`{x₀}ᶜ`) in `TopologicalSpace.Opens ℝ`. -/
def puncturedRealOpenAt (x₀ : ℝ) : Opens ℝ :=
  ⟨({x₀} : Set ℝ)ᶜ, isClosed_singleton.isOpen_compl⟩

/-- Definitional formula for `puncturedRealOpenAt`. -/
theorem puncturedRealOpenAt_def (x₀ : ℝ) :
    puncturedRealOpenAt x₀ = ⟨({x₀} : Set ℝ)ᶜ, isClosed_singleton.isOpen_compl⟩ := rfl

@[simp, norm_cast, grind =]
theorem coe_puncturedRealOpenAt (x₀ : ℝ) : (puncturedRealOpenAt x₀ : Set ℝ) = ({x₀} : Set ℝ)ᶜ :=
  rfl

/-- The element `(ℝ \ {x₀}, ℝ)` of `MurchistonStanley (TopologicalSpace.Opens ℝ)`. -/
def puncturedRealElemAt (x₀ : ℝ) : MurchistonStanley (Opens ℝ) :=
  ⟨puncturedRealOpenAt x₀, ⊤, le_top⟩

/-- Definitional formula for `puncturedRealElemAt`. -/
theorem puncturedRealElemAt_def (x₀ : ℝ) :
    puncturedRealElemAt x₀ = ⟨puncturedRealOpenAt x₀, ⊤, le_top⟩ := rfl

@[simp, grind =]
theorem puncturedRealElemAt_fst (x₀ : ℝ) :
    (puncturedRealElemAt x₀).fst = puncturedRealOpenAt x₀ := rfl

@[simp, grind =]
theorem puncturedRealElemAt_snd (x₀ : ℝ) :
    (puncturedRealElemAt x₀).snd = ⊤ := rfl

/-- Order isomorphism of `TopologicalSpace.Opens ℝ` induced by right translation `x ↦ x - x₀`. -/
noncomputable def translationOpensOrderIso (x₀ : ℝ) : Opens ℝ ≃o Opens ℝ :=
  (Homeomorph.subRight x₀).opensCongr

/-- Pulling back `ℝ \ {0}` along `translationOpensOrderIso x₀` gives `ℝ \ {x₀}`. -/
theorem translationOpensOrderIso_symm_puncturedRealOpen (x₀ : ℝ) :
    (translationOpensOrderIso x₀).symm puncturedRealOpen = puncturedRealOpenAt x₀ := by
  refine SetLike.ext fun x ↦ ?_
  change x ∈ (Homeomorph.subRight x₀).opensCongr.symm puncturedRealOpen ↔
    x ∈ puncturedRealOpenAt x₀
  rw [Homeomorph.opensCongr_symm]
  change ((Homeomorph.subRight x₀).symm.symm x : ℝ) ∈ (puncturedRealOpen : Set ℝ) ↔
    x ∉ ({x₀} : Set ℝ)
  rw [coe_puncturedRealOpen]
  simp [sub_eq_zero]

/-- For every `x₀ : ℝ`, the open sublocale `Sublocale.openSublocale (ℝ \ {x₀}, ℝ)` in
`K(Ω(ℝ))` is contained in a proper join of closed sublocales. -/
theorem openSublocale_puncturedRealElemAt_contained (x₀ : ℝ) :
    ∃ S : Sublocale (MurchistonStanley (Opens ℝ)),
      S.IsClosedJoin ∧ S ≠ ⊤ ∧ Sublocale.openSublocale (puncturedRealElemAt x₀) ≤ S := by
  let Φ : MurchistonStanley (Opens ℝ) ≃o MurchistonStanley (Opens ℝ) :=
    murchistonStanleyCongr (translationOpensOrderIso x₀)
  let S₀ : Sublocale (MurchistonStanley (Opens ℝ)) :=
    ⨆ n : ℕ+, Sublocale.closedSublocale (symmBallElem n)
  let S : Sublocale (MurchistonStanley (Opens ℝ)) := Φ.symm.sublocaleCongr S₀
  have hS₀_closed : S₀.IsClosedJoin :=
    Sublocale.isClosedJoin_iSup fun n ↦ Sublocale.isClosedJoin_closedSublocale _
  have hS_closed : S.IsClosedJoin :=
    (Sublocale.isClosedJoin_sublocaleCongr_iff Φ.symm).mpr hS₀_closed
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    apply iSup_closedSublocale_symmBallElem_ne_top
    have hcongr := congrArg Φ.sublocaleCongr htop
    have hinv : Φ.sublocaleCongr (Φ.symm.sublocaleCongr S₀) = S₀ := by
      ext p
      simp
    rw [show S = Φ.symm.sublocaleCongr S₀ from rfl, hinv, Φ.sublocaleCongr.map_top] at hcongr
    exact hcongr
  have hΦ_punct : Φ.symm puncturedRealElem = puncturedRealElemAt x₀ := by
    refine MurchistonStanley.ext ?_ ?_
    · change (translationOpensOrderIso x₀).symm puncturedRealOpen = puncturedRealOpenAt x₀
      exact translationOpensOrderIso_symm_puncturedRealOpen x₀
    · change (regularCongr (translationOpensOrderIso x₀)).symm ⊤ = ⊤
      exact OrderIso.map_top _
  refine ⟨S, hS_closed, hS_ne_top, ?_⟩
  rw [← hΦ_punct, ← OrderIso.sublocaleCongr_openSublocale]
  exact Φ.symm.sublocaleCongr.monotone openSublocale_puncturedRealElem_le_iSup

/-- The frame `Sublocale.ClosedJoin (K(Ω(ℝ)))` of joins of closed sublocales of `K(Ω(ℝ))` is
weakly subfit. -/
theorem isWeaklySubfitFrame_closedJoin_murchistonStanley_opens_real :
    Order.IsWeaklySubfitFrame (Sublocale.ClosedJoin (MurchistonStanley (Opens ℝ))) := by
  rw [isWeaklySubfitFrame_closedJoin_iff_forall_openSublocale]
  intro p hp_ne
  have hp_top : p ≠ ⊤ := fun htop ↦ hp_ne (htop ▸ Sublocale.openSublocale_top)
  have hfst_top : p.fst ≠ ⊤ := fun hfst ↦ by
    apply hp_top
    refine MurchistonStanley.ext hfst (Heyting.Regular.coe_injective ?_)
    refine top_unique ?_
    rw [← hfst]
    exact p.fst_le_snd
  have hset_ne : (p.fst : Set ℝ) ≠ Set.univ := fun huniv ↦
    hfst_top (Opens.coe_eq_univ.mp huniv)
  have hex : ∃ x₀ : ℝ, x₀ ∉ (p.fst : Set ℝ) := by
    by_contra! hall
    exact hset_ne (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨x₀, hx₀⟩ := hex
  have hle : p ≤ puncturedRealElemAt x₀ := by
    refine ⟨fun x hx ↦ ?_, le_top⟩
    intro hxeq
    subst hxeq
    exact hx₀ hx
  obtain ⟨S, hS_closed, hS_ne, hopen_le⟩ := openSublocale_puncturedRealElemAt_contained x₀
  exact ⟨S, hS_closed, hS_ne,
    (Sublocale.openSublocale_le_openSublocale_iff.mpr hle).trans hopen_le⟩

/-- `K(Ω(ℝ))` (`MurchistonStanley (TopologicalSpace.Opens ℝ)`) is a symmetric locale. -/
instance instIsSymmetricLocaleMurchistonStanleyOpensReal :
    IsSymmetricLocale (MurchistonStanley (Opens ℝ)) :=
  ⟨isWeaklySubfitFrame_closedJoin_murchistonStanley_opens_real⟩

/-- Theorem statement that `MurchistonStanley (TopologicalSpace.Opens ℝ)` is a symmetric locale. -/
theorem isSymmetricLocale_murchistonStanley_opens_real :
    IsSymmetricLocale (MurchistonStanley (Opens ℝ)) :=
  inferInstance

end WeakSubfitnessOfCounterexample

section NonCoframeTheorem

open TopologicalSpace

/-- In the weakly subfit frame `Sublocale.ClosedJoin (K(Ω(ℝ)))`, the pseudocomplement of every
`S` equals `sInf {T | T ⊔ S = ⊤}`. -/
theorem compl_eq_sInf_closedJoin_murchistonStanley_opens_real
    (S : Sublocale.ClosedJoin (MurchistonStanley (Opens ℝ))) :
    Sᶜ = sInf {T : Sublocale.ClosedJoin (MurchistonStanley (Opens ℝ)) | T ⊔ S = ⊤} :=
  Order.IsWeaklySubfitFrame.compl_eq_sInf S

/-- `Sublocale.ClosedJoin (K(Ω(ℝ)))` is not Boolean: there exists `S` with `S ⊔ Sᶜ ≠ ⊤`. -/
theorem not_isCompl_closedJoin_murchistonStanley_opens_real :
    ∃ S : Sublocale.ClosedJoin (MurchistonStanley (Opens ℝ)), S ⊔ Sᶜ ≠ ⊤ := by
  by_contra! hbool
  exact not_isSubfitFrame_murchistonStanley (Opens ℝ)
    (Order.isSubfitFrame_iff_closedJoin_boolean.mpr hbool)

/-- `Sublocale.ClosedJoin (K(Ω(ℝ)))` admits no `Order.Coframe.MinimalAxioms` structure. -/
theorem isEmpty_coframeMinimalAxioms_closedJoin_murchistonStanley_opens_real :
    IsEmpty (Order.Coframe.MinimalAxioms
      (Sublocale.ClosedJoin (MurchistonStanley (Opens ℝ)))) := by
  refine ⟨fun hco ↦ ?_⟩
  obtain ⟨S, hSne⟩ := not_isCompl_closedJoin_murchistonStanley_opens_real
  exact hSne (Order.IsWeaklySubfitFrame.sup_compl_eq_top_of_coframeMinimalAxioms hco S)

private lemma coframeMinimalAxioms_of_le_iff {X : Type*} [L₁ : CompleteLattice X]
    (hco : Order.Coframe X) (hle : ∀ x y : X, @LE.le _ hco.toLE x y ↔ x ≤ y) :
    Order.Coframe.MinimalAxioms X := by
  let L₂ : CompleteLattice X := hco.toCompleteLattice
  let e : @OrderIso X X L₁.toLE L₂.toLE :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {x y} ↦ hle x y }
  refine @Function.coframeMinimalAxioms X X L₁ L₂ (@Order.Coframe.MinimalAxioms.of X hco) id
    (fun {x y} ↦ hle y x)
    (fun a b ↦ @OrderIso.map_sup X X L₁.toSemilatticeSup L₂.toSemilatticeSup e a b)
    (fun s ↦ @OrderIso.map_sInf X X L₁ L₂ e s)

/-- No `Order.Coframe` structure on `Sublocale.ClosedJoin (K(Ω(ℝ)))` agrees with the canonical
inclusion partial order. -/
theorem not_coframe_of_le_iff_closedJoin_murchistonStanley_opens_real :
    ¬ ∃ hco : Order.Coframe (Sublocale.ClosedJoin (MurchistonStanley (Opens ℝ))),
      ∀ S T, @LE.le _ hco.toLE S T ↔ S ≤ T := by
  rintro ⟨hco, hle⟩
  exact isEmpty_coframeMinimalAxioms_closedJoin_murchistonStanley_opens_real.false
    (coframeMinimalAxioms_of_le_iff hco hle)

/-- No `CompleteDistribLattice` structure on `Sublocale.ClosedJoin (K(Ω(ℝ)))` agrees with the
canonical inclusion partial order. -/
theorem not_completeDistribLattice_of_le_iff_closedJoin_murchistonStanley_opens_real :
    ¬ ∃ hcdl : CompleteDistribLattice (Sublocale.ClosedJoin (MurchistonStanley (Opens ℝ))),
      ∀ S T, @LE.le _ hcdl.toLE S T ↔ S ≤ T := by
  rintro ⟨hcdl, hle⟩
  exact not_coframe_of_le_iff_closedJoin_murchistonStanley_opens_real ⟨hcdl.toCoframe, hle⟩

/-- Explicit failure of the coframe distributive inequality in `Sublocale.ClosedJoin (K(Ω(ℝ)))`:
there exist `a` and `s` such that `⨅ b ∈ s, a ⊔ b ≤ a ⊔ sInf s` fails. -/
theorem exists_not_iInf_sup_le_sup_sInf :
    ∃ (a : Sublocale.ClosedJoin (MurchistonStanley (Opens ℝ)))
      (s : Set (Sublocale.ClosedJoin (MurchistonStanley (Opens ℝ)))),
      ¬ (⨅ b ∈ s, a ⊔ b ≤ a ⊔ sInf s) := by
  by_contra! hall
  exact isEmpty_coframeMinimalAxioms_closedJoin_murchistonStanley_opens_real.false ⟨hall⟩

end NonCoframeTheorem

section JointNonVacuityWitnesses

open TopologicalSpace

/-- Non-triviality check: `Sublocale.ClosedJoin (K(Ω(ℝ)))` is nontrivial, and
`closed puncturedRealElem` is strictly between `⊥` and `⊤`. -/
theorem exists_strict_closedJoin_murchistonStanley_opens_real :
    ∃ S : Sublocale.ClosedJoin (MurchistonStanley (Opens ℝ)), ⊥ < S ∧ S < ⊤ := by
  let S : Sublocale.ClosedJoin (MurchistonStanley (Opens ℝ)) :=
    Sublocale.ClosedJoin.closed puncturedRealElem
  refine ⟨S, bot_lt_iff_ne_bot.mpr ?_, lt_top_iff_ne_top.mpr ?_⟩
  · rw [ne_eq, Sublocale.ClosedJoin.closed_eq_bot_iff]
    exact puncturedRealElem_ne_top
  · rw [ne_eq, Sublocale.ClosedJoin.closed_eq_top_iff]
    intro hbot
    have hfst : puncturedRealOpen = ⊥ := congrArg MurchistonStanley.fst hbot
    have h1 : (1 : ℝ) ∈ puncturedRealOpen := by
      change (1 : ℝ) ∈ ({0} : Set ℝ)ᶜ
      simp
    rw [hfst] at h1
    exact Set.notMem_empty 1 h1

/-- Positive `[Nontrivial]` witness: `Bool` is a symmetric locale. -/
theorem isSymmetricLocale_bool : IsSymmetricLocale Bool := inferInstance

/-- Negative `[Nontrivial]` witness: `Fin 3` is not a symmetric locale. -/
theorem not_isSymmetricLocale_fin_three : ¬ IsSymmetricLocale (Fin 3) := by
  intro h
  have h1 :=
    (isWeaklySubfitFrame_closedJoin_iff_forall_openSublocale (Fin 3)).mp h.weaklySubfit_closedJoin
  have hne : Sublocale.openSublocale (1 : Fin 3) ≠ ⊤ := fun htop ↦
    absurd (Sublocale.openSublocale_eq_top_iff.mp htop) (by decide)
  obtain ⟨S, ⟨A, hA⟩, hS_ne, hopen⟩ := h1 1 hne
  apply hS_ne
  rw [hA]
  have h0_mem : (0 : Fin 3) ∈ Sublocale.openSublocale (1 : Fin 3) := by
    rw [Sublocale.mem_openSublocale_iff]
    exact eq_bot_iff.mpr (by decide : (1 : Fin 3) ⇨ 0 ≤ 0)
  have hzero : (0 : Fin 3) ∈ sSup (Sublocale.closedSublocale '' A) := hA ▸ hopen h0_mem
  have hnot_all_ne : ¬ ∀ a ∈ A, a ≠ ⊥ := by
    intro hall
    have h1_le : ∀ a ∈ A, (1 : Fin 3) ≤ a := fun a ha ↦ by
      fin_cases a <;> [exact absurd rfl (hall 0 ha); decide; decide]
    have hS_le : sSup (Sublocale.closedSublocale '' A) ≤ Sublocale.closedSublocale (1 : Fin 3) :=
      sSup_le fun _ ⟨a, ha, hTa⟩ ↦ hTa ▸
        (Sublocale.closedSublocale_le_closedSublocale_iff.mpr (h1_le a ha))
    exact absurd (Sublocale.mem_closedSublocale_iff.mp (hS_le hzero)) (by decide)
  push Not at hnot_all_ne
  obtain ⟨a, haA, rfl⟩ := hnot_all_ne
  exact top_unique (Sublocale.closedSublocale_bot (L := Fin 3) ▸ le_sSup ⟨⊥, haA, rfl⟩)

end JointNonVacuityWitnesses

end Papers.arxiv_2510_00987
