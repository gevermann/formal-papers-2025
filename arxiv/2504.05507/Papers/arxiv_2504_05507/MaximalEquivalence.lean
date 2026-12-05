module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dale R. Worley, "On the structure of
   modular lattices -- Axioms for gluing", arXiv:2504.05507 (v1),
   https://arxiv.org/abs/2504.05507v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05507.AxiomSystems

/-!
# Equivalence of Baseline and Maximal Gluing Axiom Systems

This module formalizes Section 5 of Dale R. Worley's *On the structure of modular lattices --
Axioms for gluing* (`arXiv:2504.05507v1`), establishing the equivalence between the baseline
gluing axioms (`BaselinePolytoneSystem`, `(PS1)`--`(PS9)`) and the maximal gluing axioms
(`MaximalPolytoneSystem`, `(PS1⁺)`--`(PS9⁺)`), as well as their monotone refinements under `(MS)`:

- **Stronger domain and image intersection equalities (`lem:MCd-stronger`)**: for comparable
  tolerance-related pairs in a `BaselinePolytoneSystem`,
  `dom φ_{z, x} ∩ dom φ_{z, y} = dom φ_{z, x ⊔ y}` (`BaselinePolytoneSystem.dom_sup_eq_inter`)
  and `im φ_{x, z} ∩ im φ_{y, z} = im φ_{x ⊓ y, z}` (`BaselinePolytoneSystem.im_inf_eq_inter`).
- **Properties of extended connections (`lem:phi-extended`)**: verification of `(PS5⁺)`--`(PS8⁺)`
  (`phiExt_ps5`, `phiExt_ps6`, `phiExt_ps7`, `phiExt_ps8`), `(PS3⁺)`
  (`phiExt_isPartialLatticeIso`), and order-dual compatibility (`phiExt_dual`) for
  `BaselinePolytoneSystem.phiExt`.
- **Equivalence of axiom systems (`th:axioms-max`)**: conversions
  `BaselinePolytoneSystem.toMaximal` and `MaximalPolytoneSystem.toBaseline`, the canonical
  equivalence `baselineEquivMaximal`, order-dual compatibility, and the monotone equivalence
  `monotoneEquivMaximalMonotone`.

## Main declarations

- `Papers.arxiv_2504_05507.tolLe_sup_of_tolLe`, `Papers.arxiv_2504_05507.tolLe_inf_of_tolLe`
- `Papers.arxiv_2504_05507.BaselinePolytoneSystem.dom_sup_eq_inter`,
  `Papers.arxiv_2504_05507.BaselinePolytoneSystem.im_inf_eq_inter`
- `Papers.arxiv_2504_05507.BaselinePolytoneSystem.phiExt_isPartialLatticeIso`,
  `Papers.arxiv_2504_05507.BaselinePolytoneSystem.phiExt_ps5`,
  `Papers.arxiv_2504_05507.BaselinePolytoneSystem.phiExt_ps6`,
  `Papers.arxiv_2504_05507.BaselinePolytoneSystem.phiExt_ps7`,
  `Papers.arxiv_2504_05507.BaselinePolytoneSystem.phiExt_ps8`,
  `Papers.arxiv_2504_05507.BaselinePolytoneSystem.phiExt_dual`
- `Papers.arxiv_2504_05507.BaselinePolytoneSystem.toMaximal`,
  `Papers.arxiv_2504_05507.MaximalPolytoneSystem.toBaseline`,
  `Papers.arxiv_2504_05507.baselineEquivMaximal`
- `Papers.arxiv_2504_05507.BaselinePolytoneSystem.isMonotone_toMaximal_iff`,
  `Papers.arxiv_2504_05507.MaximalPolytoneSystem.isMonotone_toBaseline_iff`,
  `Papers.arxiv_2504_05507.monotoneEquivMaximalMonotone`

## Source correspondence

- `glue-axioms.v1.tex` (`arXiv:2504.05507v1`), Section 5:
  - `\label{lem:MCd-stronger}` (lines 1253--1258): `BaselinePolytoneSystem.dom_sup_eq_inter`,
    `BaselinePolytoneSystem.im_inf_eq_inter`
  - `\label{lem:phi-extended}` (lines 1260--1314): `BaselinePolytoneSystem.phiExt_ps5`,
    `BaselinePolytoneSystem.phiExt_ps6`, `BaselinePolytoneSystem.phiExt_ps7`,
    `BaselinePolytoneSystem.phiExt_ps8`
  - `\label{th:axioms-max}` (lines 1316--1337): `BaselinePolytoneSystem.toMaximal`,
    `MaximalPolytoneSystem.toBaseline`, `baselineEquivMaximal`,
    `monotoneEquivMaximalMonotone`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_05507

universe u v

/-! ### Tolerance Helpers for Comparable Upper and Lower Bounds -/

section ToleranceHelpers

variable {S : Type*} [Lattice S] (γ : Order.LatticeTolerance S)

/-- If `z ≤_γ x` and `z ≤_γ y`, then `z ≤_γ x ⊔ y`. -/
theorem tolLe_sup_of_tolLe {z x y : S} (hzx : γ.tolLe z x) (hzy : γ.tolLe z y) :
    γ.tolLe z (x ⊔ y) :=
  ⟨hzx.1.trans le_sup_left, γ.rel_sup_of_le_inf hzx.2 hzy.2 (le_inf hzx.1 hzy.1)⟩

/-- If `x ≤_γ z` and `y ≤_γ z`, then `x ⊓ y ≤_γ z`. -/
theorem tolLe_inf_of_tolLe {x y z : S} (hxz : γ.tolLe x z) (hyz : γ.tolLe y z) :
    γ.tolLe (x ⊓ y) z :=
  ⟨inf_le_left.trans hxz.1,
    γ.symm (γ.rel_inf_of_sup_le (γ.symm hxz.2) (γ.symm hyz.2) (sup_le hxz.1 hyz.1))⟩

end ToleranceHelpers

/-! ### Stronger Domain and Image Equalities (`lem:MCd-stronger`) -/

namespace BaselinePolytoneSystem

variable {S : Type u} [Lattice S] {L : S → Type v} [∀ x, Lattice (L x)] [∀ x, BoundedOrder (L x)]

/-- Strong `(PS8)` on a baseline polytone system (`lem:MCd-stronger`, part 1): if `z ≤_γ x` and
`z ≤_γ y`, then `dom φ_{z, x} ∩ dom φ_{z, y} = dom φ_{z, x ⊔ y}`. -/
theorem dom_sup_eq_inter (sys : BaselinePolytoneSystem S L) {z x y : S}
    (hzx : sys.gamma.tolLe z x) (hzy : sys.gamma.tolLe z y) :
    pequivDom (sys.phi hzx) ∩ pequivDom (sys.phi hzy) =
      pequivDom (sys.phi (tolLe_sup_of_tolLe sys.gamma hzx hzy)) := by
  have hzxy : sys.gamma.tolLe z (x ⊔ y) := tolLe_sup_of_tolLe sys.gamma hzx hzy
  have hxy : sys.gamma x y :=
    (sys.gamma.rel_iff_inf_sup x y).mpr
      (sys.gamma.convex_right hzxy.2 (le_inf hzx.1 hzy.1) inf_le_sup)
  have hinf_le : z ≤ x ⊓ y := le_inf hzx.1 hzy.1
  have hz_inf : sys.gamma.tolLe z (x ⊓ y) :=
    tolLe_left_of_between sys.gamma hinf_le inf_le_sup hzxy
  apply le_antisymm
  · have h6x := sys.ps6 hinf_le inf_le_left hzx
    have h6y := sys.ps6 hinf_le inf_le_right hzy
    have h6xy := sys.ps6 hinf_le inf_le_sup hzxy
    have hsub := pequivDom_trans_inter_subset (sys.phi hz_inf) (sys.ps8 hxy)
    rwa [← h6x, ← h6y, ← h6xy] at hsub
  · refine Set.subset_inter ?_ ?_
    · rw [sys.ps6 hzx.1 le_sup_left hzxy]
      exact pequivDom_trans_subset _ _
    · rw [sys.ps6 hzy.1 le_sup_right hzxy]
      exact pequivDom_trans_subset _ _

/-- Strong `(PS7)` on a baseline polytone system (`lem:MCd-stronger`, part 2): if `x ≤_γ z` and
`y ≤_γ z`, then `im φ_{x, z} ∩ im φ_{y, z} = im φ_{x ⊓ y, z}`. -/
theorem im_inf_eq_inter (sys : BaselinePolytoneSystem S L) {x y z : S}
    (hxz : sys.gamma.tolLe x z) (hyz : sys.gamma.tolLe y z) :
    pequivIm (sys.phi hxz) ∩ pequivIm (sys.phi hyz) =
      pequivIm (sys.phi (tolLe_inf_of_tolLe sys.gamma hxz hyz)) := by
  have hinfz : sys.gamma.tolLe (x ⊓ y) z := tolLe_inf_of_tolLe sys.gamma hxz hyz
  have hsup_le : x ⊔ y ≤ z := sup_le hxz.1 hyz.1
  have hxy : sys.gamma x y :=
    (sys.gamma.rel_iff_inf_sup x y).mpr
      (sys.gamma.convex_left hinfz.2 inf_le_sup hsup_le)
  have hsup_z : sys.gamma.tolLe (x ⊔ y) z :=
    tolLe_right_of_between sys.gamma inf_le_sup hsup_le hinfz
  apply le_antisymm
  · have h6x := sys.ps6 le_sup_left hsup_le hxz
    have h6y := sys.ps6 le_sup_right hsup_le hyz
    have h6xy := sys.ps6 inf_le_sup hsup_le hinfz
    have hsub := pequivIm_trans_inter_subset (sys.phi hsup_z) (sys.ps7 hxy)
    rwa [← h6x, ← h6y, ← h6xy] at hsub
  · refine Set.subset_inter ?_ ?_
    · rw [sys.ps6 inf_le_left hxz.1 hinfz]
      exact pequivIm_trans_subset _ _
    · rw [sys.ps6 inf_le_right hyz.1 hinfz]
      exact pequivIm_trans_subset _ _

/-! ### Extended Connection Properties (`lem:phi-extended`) -/

/-- `(PS3⁺)` (empty case) for `phiExt`: if `x ≤ y` and `¬ sys.gamma x y`, then
`sys.phiExt hxy = ⊥`. -/
theorem phiExt_ps3_empty (sys : BaselinePolytoneSystem S L) {x y : S} (hxy : x ≤ y)
    (hnot : ¬ sys.gamma x y) : sys.phiExt hxy = ⊥ :=
  sys.phiExt_of_not_rel hxy hnot

/-- `(PS3⁺)` (isomorphism case) for `phiExt`: if `x ≤ y` and `sys.gamma x y`, then
`sys.phiExt hxy` is a partial lattice isomorphism. -/
theorem phiExt_isPartialLatticeIso (sys : BaselinePolytoneSystem S L) {x y : S} (hxy : x ≤ y)
    (hγ : sys.gamma x y) : IsPartialLatticeIso (sys.phiExt hxy) := by
  rw [sys.phiExt_of_rel hxy hγ]
  exact sys.ps3 ⟨hxy, hγ⟩

/-- `(PS5⁺)` for `phiExt` (`lem:phi-extended`, part 1): if `x ≤ y ≤ z` and
`im φ_{x, y} ∩ dom φ_{y, z}` is nonempty, then `sys.gamma x z`. -/
theorem phiExt_ps5 (sys : BaselinePolytoneSystem S L) {x y z : S}
    (hxy : x ≤ y) (hyz : y ≤ z)
    (hne : (pequivIm (sys.phiExt hxy) ∩ pequivDom (sys.phiExt hyz)).Nonempty) :
    sys.gamma x z := by
  obtain ⟨u, huIm, huDom⟩ := hne
  have hγxy : sys.gamma x y :=
    (sys.phiExt_ne_bot_iff hxy).mp ((pequivIm_nonempty_iff _).mp ⟨u, huIm⟩)
  have hγyz : sys.gamma y z :=
    (sys.phiExt_ne_bot_iff hyz).mp ((pequivDom_nonempty_iff _).mp ⟨u, huDom⟩)
  rw [sys.phiExt_of_rel hxy hγxy] at huIm
  rw [sys.phiExt_of_rel hyz hγyz] at huDom
  exact sys.ps5 ⟨hxy, hγxy⟩ ⟨hyz, hγyz⟩ ⟨u, huIm, huDom⟩

/-- `(PS6⁺)` for `phiExt` (`lem:phi-extended`, part 2): for all `x ≤ z ≤ y`,
`sys.phiExt (hxz.trans hzy) = (sys.phiExt hxz).trans (sys.phiExt hzy)`. -/
theorem phiExt_ps6 (sys : BaselinePolytoneSystem S L) {x z y : S}
    (hxz : x ≤ z) (hzy : z ≤ y) :
    sys.phiExt (hxz.trans hzy) = (sys.phiExt hxz).trans (sys.phiExt hzy) := by
  by_cases hγxz : sys.gamma x z
  · by_cases hγzy : sys.gamma z y
    · by_cases hγxy : sys.gamma x y
      · rw [sys.phiExt_of_rel (hxz.trans hzy) hγxy,
          sys.phiExt_of_rel hxz hγxz, sys.phiExt_of_rel hzy hγzy]
        exact sys.ps6 hxz hzy ⟨hxz.trans hzy, hγxy⟩
      · rw [sys.phiExt_of_not_rel (hxz.trans hzy) hγxy]
        symm
        by_contra hne
        have hnd := (trans_ne_bot_iff_not_disjoint _ _).mp hne
        exact hγxy (sys.phiExt_ps5 hxz hzy (Set.not_disjoint_iff_nonempty_inter.mp hnd))
    · have hnot : ¬ sys.gamma x y := fun hγxy ↦ hγzy (sys.gamma.convex_right hγxy hxz hzy)
      rw [sys.phiExt_of_not_rel (hxz.trans hzy) hnot, sys.phiExt_of_not_rel hzy hγzy,
        PEquiv.trans_bot]
  · have hnot : ¬ sys.gamma x y := fun hγxy ↦ hγxz (sys.gamma.convex_left hγxy hxz hzy)
    rw [sys.phiExt_of_not_rel (hxz.trans hzy) hnot, sys.phiExt_of_not_rel hxz hγxz,
      PEquiv.bot_trans]

/-- Along any triple `x ≤ z ≤ y`, `dom φ_{x, y} ⊆ dom φ_{x, z}` for `phiExt`. -/
theorem pequivDom_phiExt_subset_left (sys : BaselinePolytoneSystem S L) {x z y : S}
    (hxz : x ≤ z) (hzy : z ≤ y) :
    pequivDom (sys.phiExt (hxz.trans hzy)) ⊆ pequivDom (sys.phiExt hxz) := by
  rw [sys.phiExt_ps6 hxz hzy]
  exact pequivDom_trans_subset _ _

/-- Along any triple `x ≤ z ≤ y`, `im φ_{x, y} ⊆ im φ_{z, y}` for `phiExt`. -/
theorem pequivIm_phiExt_subset_right (sys : BaselinePolytoneSystem S L) {x z y : S}
    (hxz : x ≤ z) (hzy : z ≤ y) :
    pequivIm (sys.phiExt (hxz.trans hzy)) ⊆ pequivIm (sys.phiExt hzy) := by
  rw [sys.phiExt_ps6 hxz hzy]
  exact pequivIm_trans_subset _ _

/-- `(PS7⁺)` for `phiExt` (`lem:phi-extended`, part 3): for every `z ≤ x ⊓ y`,
`dom φ_{z, x} ∩ dom φ_{z, y} = dom φ_{z, x ⊔ y}`. -/
theorem phiExt_ps7 (sys : BaselinePolytoneSystem S L) {x y z : S} (hz : z ≤ x ⊓ y) :
    pequivDom (sys.phiExt (hz.trans inf_le_left)) ∩
        pequivDom (sys.phiExt (hz.trans inf_le_right)) =
      pequivDom (sys.phiExt
        (hz.trans ((inf_le_left : x ⊓ y ≤ x).trans (le_sup_left : x ≤ x ⊔ y)))) := by
  by_cases hzx : sys.gamma z x
  · by_cases hzy : sys.gamma z y
    · have hzxy : sys.gamma z (x ⊔ y) := sys.gamma.rel_sup_of_le_inf hzx hzy hz
      rw [sys.phiExt_of_rel _ hzx, sys.phiExt_of_rel _ hzy, sys.phiExt_of_rel _ hzxy]
      exact sys.dom_sup_eq_inter ⟨hz.trans inf_le_left, hzx⟩ ⟨hz.trans inf_le_right, hzy⟩
    · have hnot : ¬ sys.gamma z (x ⊔ y) := fun hzxy ↦
        hzy (sys.gamma.convex_left hzxy (hz.trans inf_le_right) le_sup_right)
      rw [sys.phiExt_of_not_rel _ hzy, sys.phiExt_of_not_rel _ hnot]
      simp only [pequivDom_bot, Set.inter_empty]
  · have hnot : ¬ sys.gamma z (x ⊔ y) := fun hzxy ↦
      hzx (sys.gamma.convex_left hzxy (hz.trans inf_le_left) le_sup_left)
    rw [sys.phiExt_of_not_rel _ hzx, sys.phiExt_of_not_rel _ hnot]
    simp only [pequivDom_bot, Set.empty_inter]

/-- `(PS8⁺)` for `phiExt` (`lem:phi-extended`, part 4): for every `x ⊔ y ≤ z`,
`im φ_{x, z} ∩ im φ_{y, z} = im φ_{x ⊓ y, z}`. -/
theorem phiExt_ps8 (sys : BaselinePolytoneSystem S L) {x y z : S} (hz : x ⊔ y ≤ z) :
    pequivIm (sys.phiExt (le_sup_left.trans hz)) ∩
        pequivIm (sys.phiExt (le_sup_right.trans hz)) =
      pequivIm (sys.phiExt
        (((inf_le_left : x ⊓ y ≤ x).trans (le_sup_left : x ≤ x ⊔ y)).trans hz)) := by
  by_cases hxz : sys.gamma x z
  · by_cases hyz : sys.gamma y z
    · have hinfz : sys.gamma (x ⊓ y) z :=
        sys.gamma.symm (sys.gamma.rel_inf_of_sup_le (sys.gamma.symm hxz) (sys.gamma.symm hyz) hz)
      rw [sys.phiExt_of_rel _ hxz, sys.phiExt_of_rel _ hyz, sys.phiExt_of_rel _ hinfz]
      exact sys.im_inf_eq_inter ⟨le_sup_left.trans hz, hxz⟩ ⟨le_sup_right.trans hz, hyz⟩
    · have hnot : ¬ sys.gamma (x ⊓ y) z := fun hinfz ↦
        hyz (sys.gamma.convex_right hinfz inf_le_right (le_sup_right.trans hz))
      rw [sys.phiExt_of_not_rel _ hyz, sys.phiExt_of_not_rel _ hnot]
      simp only [pequivIm_bot, Set.inter_empty]
  · have hnot : ¬ sys.gamma (x ⊓ y) z := fun hinfz ↦
      hxz (sys.gamma.convex_right hinfz inf_le_left (le_sup_left.trans hz))
    rw [sys.phiExt_of_not_rel _ hxz, sys.phiExt_of_not_rel _ hnot]
    simp only [pequivIm_bot, Set.empty_inter]

/-- Order-dual transport of `phiExt`: `(dual sys).phiExt hxy` equals the partial-equivalence
dual of `sys.phiExt` on `OrderDual.ofDual y ≤ OrderDual.ofDual x`. -/
theorem phiExt_dual (sys : BaselinePolytoneSystem S L) {x y : Sᵒᵈ} (hxy : x ≤ y) :
    (dual sys).phiExt hxy = pequivDual (sys.phiExt (OrderDual.ofDual_le_ofDual.mpr hxy)) := by
  by_cases hγ : (dual sys).gamma x y
  · have hγ' : sys.gamma (OrderDual.ofDual y) (OrderDual.ofDual x) := by
      rw [dual_gamma, Order.LatticeTolerance.dual_apply] at hγ
      exact sys.gamma.symm hγ
    rw [(dual sys).phiExt_of_rel hxy hγ, sys.phiExt_of_rel _ hγ']
    exact dual_phi sys _
  · have hnot : ¬ sys.gamma (OrderDual.ofDual y) (OrderDual.ofDual x) := fun h ↦ by
      apply hγ
      rw [dual_gamma, Order.LatticeTolerance.dual_apply]
      exact sys.gamma.symm h
    rw [(dual sys).phiExt_of_not_rel hxy hγ, sys.phiExt_of_not_rel _ hnot, pequivDual_bot]

/-! ### Conversion from Baseline to Maximal Systems (`th:axioms-max`) -/

/-- Construct a `MaximalPolytoneSystem` from a `BaselinePolytoneSystem` by extending the
connection partial bijections to all comparable pairs `x ≤ y` via `phiExt`. -/
noncomputable def toMaximal (sys : BaselinePolytoneSystem S L) : MaximalPolytoneSystem S L where
  gamma := sys.gamma
  phi := fun ⦃_ _⦄ hxy ↦ sys.phiExt hxy
  ps1 := sys.ps1
  ps2 := sys.ps2
  ps3_empty := fun ⦃_ _⦄ hxy hnot ↦ sys.phiExt_of_not_rel hxy hnot
  ps3_iso := fun ⦃_ _⦄ hxy hγ ↦ sys.phiExt_isPartialLatticeIso hxy hγ
  ps4 := fun x ↦ sys.phiExt_refl x
  ps5 := fun ⦃_ _ _⦄ hxy hyz hne ↦ sys.phiExt_ps5 hxy hyz hne
  ps6 := fun ⦃_ _ _⦄ hxz hzy ↦ sys.phiExt_ps6 hxz hzy
  ps7 := fun ⦃_ _ _⦄ hz ↦ sys.phiExt_ps7 hz
  ps8 := fun ⦃_ _ _⦄ hz ↦ sys.phiExt_ps8 hz
  ps9 := fun ⦃_ _⦄ h ↦ sys.ps9 h

/-- The overlap tolerance of `sys.toMaximal` equals `sys.gamma`. -/
@[simp] theorem toMaximal_gamma (sys : BaselinePolytoneSystem S L) :
    sys.toMaximal.gamma = sys.gamma := by
  rfl

/-- The connections of `sys.toMaximal` are `sys.phiExt`. -/
@[simp] theorem toMaximal_phi (sys : BaselinePolytoneSystem S L) {x y : S} (hxy : x ≤ y) :
    sys.toMaximal.phi hxy = sys.phiExt hxy := by
  rfl

/-- Monotony `(MS)` is preserved by `BaselinePolytoneSystem.toMaximal`. -/
theorem isMonotone_toMaximal_iff (sys : BaselinePolytoneSystem S L) :
    sys.toMaximal.IsMonotone ↔ sys.IsMonotone := by
  rw [MaximalPolytoneSystem.isMonotone_iff, BaselinePolytoneSystem.isMonotone_iff]
  refine forall₃_congr fun x y h ↦ ?_
  rw [sys.toMaximal_phi h.le, sys.phiExt_of_rel h.le (sys.ps9 h)]

end BaselinePolytoneSystem

namespace MaximalPolytoneSystem

variable {S : Type u} [Lattice S] {L : S → Type v} [∀ x, Lattice (L x)] [∀ x, BoundedOrder (L x)]

/-- Construct a `BaselinePolytoneSystem` from a `MaximalPolytoneSystem` by restricting `sys.phi`
to tolerance-related comparable pairs `sys.gamma.tolLe x y`. -/
def toBaseline (sys : MaximalPolytoneSystem S L) : BaselinePolytoneSystem S L where
  gamma := sys.gamma
  phi := fun ⦃_ _⦄ h ↦ sys.phi h.1
  ps1 := sys.ps1
  ps2 := sys.ps2
  ps3 := fun ⦃_ _⦄ h ↦ sys.ps3_iso h.1 h.2
  ps4 := fun x ↦ sys.ps4 x
  ps5 := fun ⦃_ _ _⦄ hxy hyz hne ↦ sys.ps5 hxy.1 hyz.1 hne
  ps6 := fun ⦃_ _ _⦄ hxz hzy _ ↦ sys.ps6 hxz hzy
  ps7 := fun ⦃x y⦄ _ ↦ (sys.ps8 (le_rfl : x ⊔ y ≤ x ⊔ y)).subset
  ps8 := fun ⦃x y⦄ _ ↦ (sys.ps7 (le_rfl : x ⊓ y ≤ x ⊓ y)).subset
  ps9 := fun ⦃_ _⦄ h ↦ sys.ps9 h

/-- The overlap tolerance of `sys.toBaseline` equals `sys.gamma`. -/
@[simp] theorem toBaseline_gamma (sys : MaximalPolytoneSystem S L) :
    sys.toBaseline.gamma = sys.gamma := by
  rfl

/-- The connections of `sys.toBaseline` are the restrictions of `sys.phi` to `tolLe`. -/
@[simp] theorem toBaseline_phi (sys : MaximalPolytoneSystem S L) {x y : S}
    (h : sys.toBaseline.gamma.tolLe x y) : sys.toBaseline.phi h = sys.phi h.1 := by
  rfl

/-- Extending `sys.toBaseline` via `phiExt` recovers `sys.phi` on all `x ≤ y`. -/
theorem phiExt_toBaseline (sys : MaximalPolytoneSystem S L) {x y : S} (hxy : x ≤ y) :
    sys.toBaseline.phiExt hxy = sys.phi hxy := by
  by_cases hγ : sys.gamma x y
  · have hγ' : sys.toBaseline.gamma x y := by rwa [sys.toBaseline_gamma]
    rw [sys.toBaseline.phiExt_of_rel hxy hγ']
    exact sys.toBaseline_phi _
  · have hnot : ¬ sys.toBaseline.gamma x y := by rwa [sys.toBaseline_gamma]
    rw [sys.toBaseline.phiExt_of_not_rel hxy hnot, sys.ps3_empty hxy hγ]

/-- Monotony `(MS)` is preserved by `MaximalPolytoneSystem.toBaseline`. -/
theorem isMonotone_toBaseline_iff (sys : MaximalPolytoneSystem S L) :
    sys.toBaseline.IsMonotone ↔ sys.IsMonotone := by
  rw [BaselinePolytoneSystem.isMonotone_iff, MaximalPolytoneSystem.isMonotone_iff]
  refine forall₃_congr fun x y h ↦ ?_
  rw [sys.toBaseline_phi ⟨h.le, sys.toBaseline.ps9 h⟩]

end MaximalPolytoneSystem

section Equivalence

variable {S : Type u} [Lattice S] {L : S → Type v} [∀ x, Lattice (L x)] [∀ x, BoundedOrder (L x)]

/-- Canonical bijection (`th:axioms-max`) between baseline polytone systems and maximal polytone
systems over the same skeleton lattice `S` and block lattices `(L x)_{x ∈ S}`. -/
noncomputable def baselineEquivMaximal :
    BaselinePolytoneSystem S L ≃ MaximalPolytoneSystem S L where
  toFun := BaselinePolytoneSystem.toMaximal
  invFun := MaximalPolytoneSystem.toBaseline
  left_inv sys := BaselinePolytoneSystem.ext' (by simp) fun _ _ h₁ h₂ ↦ by
    rw [MaximalPolytoneSystem.toBaseline_phi, BaselinePolytoneSystem.toMaximal_phi,
      sys.phiExt_of_rel h₁.1 h₂.2]
  right_inv sys := MaximalPolytoneSystem.ext' (by simp) fun _ _ hxy ↦
    sys.phiExt_toBaseline hxy

/-- Forward evaluation of `baselineEquivMaximal`. -/
@[simp] theorem baselineEquivMaximal_apply (sys : BaselinePolytoneSystem S L) :
    baselineEquivMaximal sys = sys.toMaximal := by
  rfl

/-- Inverse evaluation of `baselineEquivMaximal`. -/
@[simp] theorem baselineEquivMaximal_symm_apply (sys : MaximalPolytoneSystem S L) :
    baselineEquivMaximal.symm sys = sys.toBaseline := by
  rfl

/-- Order-dual transport commutes with `BaselinePolytoneSystem.toMaximal`. -/
theorem BaselinePolytoneSystem.toMaximal_dual (sys : BaselinePolytoneSystem S L) :
    (BaselinePolytoneSystem.dual sys).toMaximal = MaximalPolytoneSystem.dual sys.toMaximal := by
  refine MaximalPolytoneSystem.ext' (by simp) fun x y hxy ↦ ?_
  rw [BaselinePolytoneSystem.toMaximal_phi, MaximalPolytoneSystem.dual_phi,
    BaselinePolytoneSystem.toMaximal_phi]
  exact sys.phiExt_dual hxy

/-- Order-dual transport commutes with `MaximalPolytoneSystem.toBaseline`. -/
theorem MaximalPolytoneSystem.toBaseline_dual (sys : MaximalPolytoneSystem S L) :
    (MaximalPolytoneSystem.dual sys).toBaseline = BaselinePolytoneSystem.dual sys.toBaseline := by
  refine BaselinePolytoneSystem.ext' (by simp) fun x y h₁ h₂ ↦ ?_
  rw [MaximalPolytoneSystem.toBaseline_phi, BaselinePolytoneSystem.dual_phi,
    MaximalPolytoneSystem.dual_phi, MaximalPolytoneSystem.toBaseline_phi]

/-- Canonical bijection between monotone polytone systems (`BaselinePolytoneSystem` + `(MS)`) and
maximal polytone systems satisfying `(MS)`. -/
noncomputable def monotoneEquivMaximalMonotone :
    MonotonePolytoneSystem S L ≃ { sys : MaximalPolytoneSystem S L // sys.IsMonotone } where
  toFun msys := ⟨msys.toBaselinePolytoneSystem.toMaximal,
    (BaselinePolytoneSystem.isMonotone_toMaximal_iff _).mpr msys.ms⟩
  invFun m := ⟨m.1.toBaseline, (MaximalPolytoneSystem.isMonotone_toBaseline_iff m.1).mpr m.2⟩
  left_inv msys := by
    cases msys
    simp only [MonotonePolytoneSystem.mk.injEq]
    exact baselineEquivMaximal.left_inv _
  right_inv m := by
    cases m
    simp only [Subtype.mk.injEq]
    exact baselineEquivMaximal.right_inv _

/-- Forward evaluation of `monotoneEquivMaximalMonotone`. -/
@[simp] theorem monotoneEquivMaximalMonotone_apply (msys : MonotonePolytoneSystem S L) :
    monotoneEquivMaximalMonotone msys =
      ⟨msys.toBaselinePolytoneSystem.toMaximal,
        (BaselinePolytoneSystem.isMonotone_toMaximal_iff _).mpr msys.ms⟩ := by
  rfl

/-- Inverse evaluation of `monotoneEquivMaximalMonotone`. -/
@[simp] theorem monotoneEquivMaximalMonotone_symm_apply
    (m : { sys : MaximalPolytoneSystem S L // sys.IsMonotone }) :
    monotoneEquivMaximalMonotone.symm m =
      ⟨m.1.toBaseline, (MaximalPolytoneSystem.isMonotone_toBaseline_iff m.1).mpr m.2⟩ := by
  rfl

end Equivalence

end Papers.arxiv_2504_05507
