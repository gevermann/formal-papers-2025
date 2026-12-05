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

public import Papers.arxiv_2504_05507.ChainIndependence

/-!
# Equivalence of Minimal and Baseline Gluing Axiom Systems

This module formalizes the remaining Section 4 results of Dale R. Worley's *On the structure of
modular lattices -- Axioms for gluing* (`arXiv:2504.05507v1`), establishing the equivalence
between all variants of the minimal gluing axioms (`MinimalPolytoneSystem`,
`MinimalPolytoneSystemMeet`, `MinimalPolytoneSystemJoin`) and the baseline gluing axioms
(`BaselinePolytoneSystem`), together with their monotone refinements under `(MS)`:

- **Modular-skeleton equivalence of `(PS6⁻∧)` and `(PS6⁻∨)`**: when the skeleton lattice `S` is
  modular, `SatisfiesPS6MinusMeet ω ↔ SatisfiesPS6MinusJoin ω`
  (`satisfiesPS6MinusMeet_iff_join_of_modular`).
- **Stronger domain and image intersection equalities (`lem:PS11-mm-stronger`,
  `lem:PS11-jj-stronger`)**: for cover-extended maps `phiFromOmega`,
  `dom φ_{z, x} ∩ dom φ_{z, y} = dom φ_{z, x ⊔ y}` for `z ≤ x ⊓ y` and
  `im φ_{x, z} ∩ im φ_{y, z} = im φ_{x ⊓ y, z}` for `x ⊔ y ≤ z`, including the special cases
  `z = x ⊓ y` and `z = x ⊔ y`.
- **Converse composition identity (`lem:im-dom-converse`)**:
  `φ_{x ⊓ y, y} ∘ φ_{x ⊓ y, x}⁻¹ = φ_{y, x ⊔ y}⁻¹ ∘ φ_{x, x ⊔ y}` as partial bijections
  `L x ≃. L y` (`phiFromOmega_symm_trans_eq_trans_symm`,
  `MinimalPolytoneSystem.im_dom_converse`).
- **Ordered tolerance `ξ` and overlap tolerance `γ` (`def:relxi`, `lem:xi-join-1`,
  `lem:xi-join-2`, `lem:xi-meet-2`, `def:gamma-from-xi`, `lem:gamma-from-xi`)**:
  `MinimalPolytoneSystem.relXi`, join and meet compatibility, `toOrderedTolerance`, and
  `toLatticeTolerance`.
- **Equivalence of axiom systems (`th:axioms-min`)**: conversions between baseline and minimal
  polytone systems, canonical bijections `baselineEquivMinimal`, `baselineEquivMinimalMeet`,
  `baselineEquivMinimalJoin`, `minimalMeetEquivMinimalJoin`, and monotone equivalences under
  `(MS)`.

## Main declarations

- `Papers.arxiv_2504_05507.satisfiesPS6MinusMeet_iff_join_of_modular`
- `Papers.arxiv_2504_05507.phiFromOmega_dom_sup_eq_inter`,
  `Papers.arxiv_2504_05507.phiFromOmega_dom_sup_eq_inter_of_le`,
  `Papers.arxiv_2504_05507.MinimalPolytoneSystem.dom_sup_eq_inter`
- `Papers.arxiv_2504_05507.phiFromOmega_im_inf_eq_inter`,
  `Papers.arxiv_2504_05507.phiFromOmega_im_inf_eq_inter_of_le`,
  `Papers.arxiv_2504_05507.MinimalPolytoneSystem.im_inf_eq_inter`
- `Papers.arxiv_2504_05507.phiFromOmega_symm_trans_eq_trans_symm`,
  `Papers.arxiv_2504_05507.MinimalPolytoneSystem.im_dom_converse`
- `Papers.arxiv_2504_05507.MinimalPolytoneSystem.relXi`,
  `Papers.arxiv_2504_05507.MinimalPolytoneSystem.relXi_sup_left`,
  `Papers.arxiv_2504_05507.MinimalPolytoneSystem.relXi_sup`,
  `Papers.arxiv_2504_05507.MinimalPolytoneSystem.relXi_inf`,
  `Papers.arxiv_2504_05507.MinimalPolytoneSystem.toOrderedTolerance`,
  `Papers.arxiv_2504_05507.MinimalPolytoneSystem.toLatticeTolerance`
- `Papers.arxiv_2504_05507.MinimalPolytoneSystem.toBaseline`,
  `Papers.arxiv_2504_05507.BaselinePolytoneSystem.toMinimalMeet`,
  `Papers.arxiv_2504_05507.BaselinePolytoneSystem.toMinimalJoin`,
  `Papers.arxiv_2504_05507.BaselinePolytoneSystem.toMinimal`
- `Papers.arxiv_2504_05507.baselineEquivMinimal`,
  `Papers.arxiv_2504_05507.baselineEquivMinimalMeet`,
  `Papers.arxiv_2504_05507.baselineEquivMinimalJoin`,
  `Papers.arxiv_2504_05507.minimalMeetEquivMinimalJoin`,
  `Papers.arxiv_2504_05507.monotoneEquivMinimalMonotone`,
  `Papers.arxiv_2504_05507.monotoneEquivMinimalMeetMonotone`,
  `Papers.arxiv_2504_05507.monotoneEquivMinimalJoinMonotone`

## Source correspondence

- `glue-axioms.v1.tex` (`arXiv:2504.05507v1`), Section 4:
  - Modular skeleton remark (lines 680--683): `satisfiesPS6MinusMeet_iff_join_of_modular`
  - `\label{lem:PS11-mm-stronger}` (lines 885--948) and `\label{lem:PS11-jj-stronger}`
    (lines 952--957): `phiFromOmega_dom_sup_eq_inter`, `phiFromOmega_im_inf_eq_inter`,
    `MinimalPolytoneSystem.dom_sup_eq_inter`, `MinimalPolytoneSystem.im_inf_eq_inter`
  - `\label{lem:im-dom-converse}` (lines 959--1010): `phiFromOmega_symm_trans_eq_trans_symm`,
    `MinimalPolytoneSystem.im_dom_converse`
  - `\label{def:relxi}`,
    `\label{lem:xi-meet-2}` (lines 1014--1075): `MinimalPolytoneSystem.relXi`,
    `MinimalPolytoneSystem.relXi_sup_left`, `MinimalPolytoneSystem.relXi_sup`,
    `MinimalPolytoneSystem.relXi_inf`
  - `\label{def:gamma-from-xi}`, `\label{lem:gamma-from-xi}` (lines 1080--1099):
    `MinimalPolytoneSystem.toOrderedTolerance`, `MinimalPolytoneSystem.toLatticeTolerance`
  - `\label{th:axioms-min}` (lines 1103--1198): `MinimalPolytoneSystem.toBaseline`,
    `BaselinePolytoneSystem.toMinimalMeet`, `BaselinePolytoneSystem.toMinimalJoin`,
    `BaselinePolytoneSystem.toMinimal`, `baselineEquivMinimal`, `baselineEquivMinimalMeet`,
    `baselineEquivMinimalJoin`, `minimalMeetEquivMinimalJoin`, `monotoneEquivMinimalMonotone`,
    `monotoneEquivMinimalMeetMonotone`, `monotoneEquivMinimalJoinMonotone`

## Formalization Notes

None (beyond the `IsLffc S` hypothesis on `phiFromOmega` documented in `ChainIndependence.lean`;
all Section 4 lemmas formalized here assume the minimal axioms, which include `(PS1⁻)`).
-/

public section

namespace Papers.arxiv_2504_05507

universe u v

/-! ### Private Helpers -/

private theorem head_le_last_sat {S : Type*} [Preorder S] (s : SatChain S) :
    s.head ≤ s.last := by
  induction s using RelSeries.inductionOn' with
  | singleton x => rw [RelSeries.head_singleton, RelSeries.last_singleton]
  | snoc s x hx ih => rw [RelSeries.head_snoc, RelSeries.last_snoc]; exact ih.trans hx.le

private theorem chainEvalBetween_eq_omega_of_covBy {S : Type*} [PartialOrder S]
    {L : S → Type v} (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y))
    (s : SatChain S) {a b : S} (ha : s.head = a) (hb : s.last = b) (hcov : a ⋖ b) :
    chainEvalBetween ω s ha hb = ω hcov := by
  induction s using RelSeries.inductionOn' with
  | singleton x =>
    rw [RelSeries.head_singleton] at ha
    rw [RelSeries.last_singleton] at hb
    exact absurd (ha.symm.trans hb) hcov.ne
  | snoc s x hx _ =>
    have ha' : s.head = a := (RelSeries.head_snoc s x hx).symm.trans ha
    have hb' : x = b := (RelSeries.last_snoc s x hx).symm.trans hb
    subst hb'
    have hle : a ≤ s.last := ha' ▸ head_le_last_sat s
    rcases hcov.eq_or_eq hle hx.le with hlast_eq | hlast_eq
    · rw [chainEvalBetween_snoc_mid ω s hx ha hlast_eq hb,
        chainEvalBetween_eq_refl_of_eq ω s ((RelSeries.head_snoc s x hx).symm.trans ha) hlast_eq,
        PEquiv.refl_trans]
      subst hlast_eq
      have hprf : (RelSeries.last_snoc s x hx).symm.trans hb = rfl := Subsingleton.elim _ _
      rw [hprf, pequivCast_rfl]
    · exact absurd hlast_eq hx.ne

/-! ### Modular-Skeleton Equivalence of `(PS6⁻∧)` and `(PS6⁻∨)` -/

/-- When the skeleton lattice `S` is modular, the minimal diamond axioms `(PS6⁻∧)` and `(PS6⁻∨)`
are equivalent, since `x ⊓ y ⋖ x, y ↔ x, y ⋖ x ⊔ y` in any modular lattice and every saturated
chain across a covering step has length 1. -/
theorem satisfiesPS6MinusMeet_iff_join_of_modular {S : Type u} [Lattice S] [IsModularLattice S]
    {L : S → Type v} (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesPS6MinusMeet ω ↔ SatisfiesPS6MinusJoin ω := by
  rw [satisfiesPS6MinusMeet_iff, satisfiesPS6MinusJoin_iff]
  constructor
  · intro h x y hx hy
    have hx' : x ⊓ y ⋖ x := inf_covBy_of_covBy_sup_right hy
    have hy' : x ⊓ y ⋖ y := inf_covBy_of_covBy_sup_left hx
    obtain ⟨sx, sy, hsx₁, hsx₂, hsy₁, hsy₂, heq⟩ := h hx' hy'
    rw [chainEvalBetween_eq_omega_of_covBy ω sx hsx₁ hsx₂ hx,
      chainEvalBetween_eq_omega_of_covBy ω sy hsy₁ hsy₂ hy] at heq
    refine ⟨satChainOfCovBy hx', satChainOfCovBy hy',
      head_satChainOfCovBy hx', last_satChainOfCovBy hx',
      head_satChainOfCovBy hy', last_satChainOfCovBy hy', ?_⟩
    rw [chainEvalBetween_satChainOfCovBy, chainEvalBetween_satChainOfCovBy]
    exact heq
  · intro h x y hx hy
    have hx' : x ⋖ x ⊔ y := covBy_sup_of_inf_covBy_right hy
    have hy' : y ⋖ x ⊔ y := covBy_sup_of_inf_covBy_left hx
    obtain ⟨sx, sy, hsx₁, hsx₂, hsy₁, hsy₂, heq⟩ := h hx' hy'
    rw [chainEvalBetween_eq_omega_of_covBy ω sx hsx₁ hsx₂ hx,
      chainEvalBetween_eq_omega_of_covBy ω sy hsy₁ hsy₂ hy] at heq
    refine ⟨satChainOfCovBy hx', satChainOfCovBy hy',
      head_satChainOfCovBy hx', last_satChainOfCovBy hx',
      head_satChainOfCovBy hy', last_satChainOfCovBy hy', ?_⟩
    rw [chainEvalBetween_satChainOfCovBy, chainEvalBetween_satChainOfCovBy]
    exact heq

/-! ### Stronger Domain and Image Intersection Equalities (`lem:PS11-mm-stronger`,
`lem:PS11-jj-stronger`) -/

/-- Stronger domain-intersection equality (`lem:PS11-mm-stronger`): under `(PS1⁻)`, `(PS6⁻)`, and
`(PS7⁻∧)`, for all `x, y ∈ S`,
`dom φ_{x ⊓ y, x} ∩ dom φ_{x ⊓ y, y} = dom φ_{x ⊓ y, x ⊔ y}`. -/
theorem phiFromOmega_dom_sup_eq_inter {S : Type*} [Lattice S] {L : S → Type*}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (h1 : IsLffc S)
    (h6 : SatisfiesPS6Minus ω) (h7 : SatisfiesPS7MinusMeet ω) (x y : S) :
    pequivDom (phiFromOmega ω h1 h6 inf_le_left) ∩
        pequivDom (phiFromOmega ω h1 h6 inf_le_right) =
      pequivDom (phiFromOmega ω h1 h6
        ((inf_le_left : x ⊓ y ≤ x).trans (le_sup_left : x ≤ x ⊔ y))) := by
  apply le_antisymm
  · let I := Set.Icc (x ⊓ y) (x ⊔ y)
    let _ : Finite I := (h1.icc_finite (x ⊓ y) (x ⊔ y)).to_subtype
    let D : Set I := {z : I |
      pequivDom (phiFromOmega ω h1 h6 inf_le_left) ∩
        pequivDom (phiFromOmega ω h1 h6 inf_le_right) ⊆
          pequivDom (phiFromOmega ω h1 h6 z.2.1)}
    have hD_lower : IsLowerSet D := by
      intro b a hab hb
      have hba : (a : S) ≤ (b : S) := hab
      have htrans := phiFromOmega_trans ω h1 h6 a.2.1 hba
      exact hb.trans (htrans ▸ pequivDom_trans_subset _ _)
    have hD_cov : ∀ ⦃a b : I⦄, a ∈ D → b ∈ D → a ⊓ b ⋖ a → a ⊓ b ⋖ b → a ⊔ b ∈ D := by
      intro a b ha hb hcov_a hcov_b
      have hcov_a' : (a : S) ⊓ (b : S) ⋖ (a : S) := by
        refine ⟨Set.Icc.coe_inf (x := a) (y := b) ▸ Subtype.coe_lt_coe.mpr hcov_a.lt,
          fun c hc₁ hc₂ ↦ ?_⟩
        have hc_mem : c ∈ I := ⟨(le_inf a.2.1 b.2.1).trans hc₁.le, hc₂.le.trans a.2.2⟩
        exact hcov_a.2 (c := ⟨c, hc_mem⟩)
          (Subtype.coe_lt_coe.mp ((Set.Icc.coe_inf (x := a) (y := b)).symm ▸ hc₁))
          (Subtype.coe_lt_coe.mp hc₂)
      have hcov_b' : (a : S) ⊓ (b : S) ⋖ (b : S) := by
        refine ⟨Set.Icc.coe_inf (x := a) (y := b) ▸ Subtype.coe_lt_coe.mpr hcov_b.lt,
          fun c hc₁ hc₂ ↦ ?_⟩
        have hc_mem : c ∈ I := ⟨(le_inf a.2.1 b.2.1).trans hc₁.le, hc₂.le.trans b.2.2⟩
        exact hcov_b.2 (c := ⟨c, hc_mem⟩)
          (Subtype.coe_lt_coe.mp ((Set.Icc.coe_inf (x := a) (y := b)).symm ▸ hc₁))
          (Subtype.coe_lt_coe.mp hc₂)
      obtain ⟨sz, hz₁, hz₂, hsub7⟩ := (satisfiesPS7MinusMeet_iff ω).mp h7 hcov_a' hcov_b'
      have hsz_eq := phiFromOmega_eq_chainEvalBetween ω h1 h6
        ((inf_le_left : (a : S) ⊓ b ≤ a).trans (le_sup_left : (a : S) ≤ a ⊔ b)) sz hz₁ hz₂
      rw [← hsz_eq, ← phiFromOmega_of_covBy ω h1 h6 hcov_a',
        ← phiFromOmega_of_covBy ω h1 h6 hcov_b'] at hsub7
      have hle_ab : x ⊓ y ≤ (a : S) ⊓ b := le_inf a.2.1 b.2.1
      have hcomp := pequivDom_trans_inter_subset (phiFromOmega ω h1 h6 hle_ab) hsub7
      rw [← phiFromOmega_trans ω h1 h6 hle_ab hcov_a'.le,
        ← phiFromOmega_trans ω h1 h6 hle_ab hcov_b'.le,
        ← phiFromOmega_trans ω h1 h6 hle_ab
          ((inf_le_left : (a : S) ⊓ b ≤ a).trans le_sup_left)] at hcomp
      change pequivDom (phiFromOmega ω h1 h6 inf_le_left) ∩
          pequivDom (phiFromOmega ω h1 h6 inf_le_right) ⊆
        pequivDom (phiFromOmega ω h1 h6 (a ⊔ b).2.1)
      have hdom_eq : ∀ {u v : S} (huv : u = v) (hu : x ⊓ y ≤ u) (hv : x ⊓ y ≤ v),
          pequivDom (phiFromOmega ω h1 h6 hu) = pequivDom (phiFromOmega ω h1 h6 hv) := by
        intro u v huv hu hv
        subst huv
        rfl
      rw [hdom_eq (Set.Icc.coe_sup (x := a) (y := b)) (a ⊔ b).2.1
        (hle_ab.trans ((inf_le_left : (a : S) ⊓ b ≤ a).trans le_sup_left))]
      exact (Set.subset_inter ha hb).trans hcomp
    let ix : I := ⟨x, inf_le_left, le_sup_left⟩
    let iy : I := ⟨y, inf_le_right, le_sup_right⟩
    have hx_mem : ix ∈ D := Set.inter_subset_left
    have hy_mem : iy ∈ D := Set.inter_subset_right
    exact sup_mem_of_isLowerSet_of_inf_covBy hD_lower hD_cov hx_mem hy_mem
  · refine Set.subset_inter ?_ ?_
    · rw [phiFromOmega_trans ω h1 h6 inf_le_left le_sup_left]
      exact pequivDom_trans_subset _ _
    · rw [phiFromOmega_trans ω h1 h6 inf_le_right le_sup_right]
      exact pequivDom_trans_subset _ _

/-- General lower-bound form of `lem:PS11-mm-stronger`: for any `z ≤ x ⊓ y` in `S`,
`dom φ_{z, x} ∩ dom φ_{z, y} = dom φ_{z, x ⊔ y}`. -/
theorem phiFromOmega_dom_sup_eq_inter_of_le {S : Type*} [Lattice S] {L : S → Type*}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (h1 : IsLffc S)
    (h6 : SatisfiesPS6Minus ω) (h7 : SatisfiesPS7MinusMeet ω) {x y z : S} (hz : z ≤ x ⊓ y) :
    pequivDom (phiFromOmega ω h1 h6 (hz.trans inf_le_left)) ∩
        pequivDom (phiFromOmega ω h1 h6 (hz.trans inf_le_right)) =
      pequivDom (phiFromOmega ω h1 h6
        (hz.trans ((inf_le_left : x ⊓ y ≤ x).trans (le_sup_left : x ≤ x ⊔ y)))) := by
  apply le_antisymm
  · have hsub := pequivDom_trans_inter_subset (phiFromOmega ω h1 h6 hz)
      (phiFromOmega_dom_sup_eq_inter ω h1 h6 h7 x y).subset
    rwa [← phiFromOmega_trans ω h1 h6 hz inf_le_left,
      ← phiFromOmega_trans ω h1 h6 hz inf_le_right,
      ← phiFromOmega_trans ω h1 h6 hz (inf_le_left.trans le_sup_left)] at hsub
  · refine Set.subset_inter ?_ ?_
    · rw [phiFromOmega_trans ω h1 h6 (hz.trans inf_le_left) le_sup_left]
      exact pequivDom_trans_subset _ _
    · rw [phiFromOmega_trans ω h1 h6 (hz.trans inf_le_right) le_sup_right]
      exact pequivDom_trans_subset _ _

/-- Stronger image-intersection equality (`lem:PS11-jj-stronger`), proved by order duality from
`phiFromOmega_dom_sup_eq_inter`: under `(PS1⁻)`, `(PS6⁻)`, and `(PS8⁻∨)`, for all `x, y ∈ S`,
`im φ_{x, x ⊔ y} ∩ im φ_{y, x ⊔ y} = im φ_{x ⊓ y, x ⊔ y}`. -/
theorem phiFromOmega_im_inf_eq_inter {S : Type*} [Lattice S] {L : S → Type*}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (h1 : IsLffc S)
    (h6 : SatisfiesPS6Minus ω) (h8 : SatisfiesPS8MinusJoin ω) (x y : S) :
    pequivIm (phiFromOmega ω h1 h6 le_sup_left) ∩
        pequivIm (phiFromOmega ω h1 h6 le_sup_right) =
      pequivIm (phiFromOmega ω h1 h6
        ((inf_le_left : x ⊓ y ≤ x).trans (le_sup_left : x ≤ x ⊔ y))) := by
  have hdual := phiFromOmega_dom_sup_eq_inter (omegaDual ω) h1.dual
    ((satisfiesPS6Minus_dual_iff ω).mpr h6) h8.dual (OrderDual.toDual x) (OrderDual.toDual y)
  rw [phiFromOmega_omegaDual ω h1 h6
      (inf_le_left : OrderDual.toDual x ⊓ OrderDual.toDual y ≤ OrderDual.toDual x),
    phiFromOmega_omegaDual ω h1 h6
      (inf_le_right : OrderDual.toDual x ⊓ OrderDual.toDual y ≤ OrderDual.toDual y),
    phiFromOmega_omegaDual ω h1 h6
      ((inf_le_left : OrderDual.toDual x ⊓ OrderDual.toDual y ≤ OrderDual.toDual x).trans
        (le_sup_left : OrderDual.toDual x ≤ OrderDual.toDual x ⊔ OrderDual.toDual y))] at hdual
  ext u
  have hu := Set.ext_iff.mp hdual (OrderDual.toDual u)
  simp only [Set.mem_inter_iff, pequivDom_pequivDual, Set.mem_preimage] at hu
  exact hu

/-- General upper-bound form of `lem:PS11-jj-stronger`: for any `x ⊔ y ≤ z` in `S`,
`im φ_{x, z} ∩ im φ_{y, z} = im φ_{x ⊓ y, z}`. -/
theorem phiFromOmega_im_inf_eq_inter_of_le {S : Type*} [Lattice S] {L : S → Type*}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (h1 : IsLffc S)
    (h6 : SatisfiesPS6Minus ω) (h8 : SatisfiesPS8MinusJoin ω) {x y z : S} (hz : x ⊔ y ≤ z) :
    pequivIm (phiFromOmega ω h1 h6 (le_sup_left.trans hz)) ∩
        pequivIm (phiFromOmega ω h1 h6 (le_sup_right.trans hz)) =
      pequivIm (phiFromOmega ω h1 h6
        (((inf_le_left : x ⊓ y ≤ x).trans (le_sup_left : x ≤ x ⊔ y)).trans hz)) := by
  apply le_antisymm
  · have hsub := pequivIm_trans_inter_subset (phiFromOmega ω h1 h6 hz)
      (phiFromOmega_im_inf_eq_inter ω h1 h6 h8 x y).subset
    rwa [← phiFromOmega_trans ω h1 h6 le_sup_left hz,
      ← phiFromOmega_trans ω h1 h6 le_sup_right hz,
      ← phiFromOmega_trans ω h1 h6 (inf_le_left.trans le_sup_left) hz] at hsub
  · refine Set.subset_inter ?_ ?_
    · rw [phiFromOmega_trans ω h1 h6 inf_le_left (le_sup_left.trans hz)]
      exact pequivIm_trans_subset _ _
    · rw [phiFromOmega_trans ω h1 h6 inf_le_right (le_sup_right.trans hz)]
      exact pequivIm_trans_subset _ _

/-! ### Converse Composition Identity (`lem:im-dom-converse`) -/

/-- Converse composition identity (`lem:im-dom-converse`): under `(PS1⁻)`, `(PS6⁻)`, `(PS7⁻∧)`,
and `(PS8⁻∨)`, for all `x, y ∈ S`,
`φ_{x ⊓ y, y} ∘ φ_{x ⊓ y, x}⁻¹ = φ_{y, x ⊔ y}⁻¹ ∘ φ_{x, x ⊔ y}` as partial bijections
`L x ≃. L y`. -/
theorem phiFromOmega_symm_trans_eq_trans_symm {S : Type*} [Lattice S] {L : S → Type*}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (h1 : IsLffc S)
    (h6 : SatisfiesPS6Minus ω) (h7 : SatisfiesPS7MinusMeet ω) (h8 : SatisfiesPS8MinusJoin ω)
    (x y : S) :
    (phiFromOmega ω h1 h6 (inf_le_left : x ⊓ y ≤ x)).symm.trans
        (phiFromOmega ω h1 h6 (inf_le_right : x ⊓ y ≤ y)) =
      (phiFromOmega ω h1 h6 (le_sup_left : x ≤ x ⊔ y)).trans
        (phiFromOmega ω h1 h6 (le_sup_right : y ≤ x ⊔ y)).symm := by
  let fx := phiFromOmega ω h1 h6 (inf_le_left : x ⊓ y ≤ x)
  let fy := phiFromOmega ω h1 h6 (inf_le_right : x ⊓ y ≤ y)
  let gx := phiFromOmega ω h1 h6 (le_sup_left : x ≤ x ⊔ y)
  let gy := phiFromOmega ω h1 h6 (le_sup_right : y ≤ x ⊔ y)
  let fxy := phiFromOmega ω h1 h6 ((inf_le_left : x ⊓ y ≤ x).trans (le_sup_left : x ≤ x ⊔ y))
  have hcat_x : fxy = fx.trans gx := phiFromOmega_trans ω h1 h6 inf_le_left le_sup_left
  have hcat_y : fxy = fy.trans gy := phiFromOmega_trans ω h1 h6 inf_le_right le_sup_right
  ext a b
  rw [PEquiv.trans_eq_some, PEquiv.trans_eq_some]
  constructor
  · rintro ⟨w, hw_x, hw_y⟩
    have hw_dom_x : w ∈ pequivDom fx :=
      (mem_pequivDom_iff_exists fx w).mpr ⟨a, fx.eq_some_iff.mp hw_x⟩
    have hw_dom_y : w ∈ pequivDom fy :=
      (mem_pequivDom_iff_exists fy w).mpr ⟨b, hw_y⟩
    have hw_dom_xy : w ∈ pequivDom fxy := by
      rw [← phiFromOmega_dom_sup_eq_inter ω h1 h6 h7 x y]
      exact ⟨hw_dom_x, hw_dom_y⟩
    obtain ⟨c, hxy_c⟩ := (mem_pequivDom_iff_exists fxy w).mp hw_dom_xy
    have hcx : (fx.trans gx) w = some c := hcat_x ▸ hxy_c
    have hcy : (fy.trans gy) w = some c := hcat_y ▸ hxy_c
    rw [PEquiv.trans_eq_some] at hcx hcy
    obtain ⟨a', hfx_a', hgx_c⟩ := hcx
    obtain ⟨b', hfy_b', hgy_c⟩ := hcy
    have ha_eq : a' = a := Option.some.inj (hfx_a'.symm.trans (fx.eq_some_iff.mp hw_x))
    have hb_eq : b' = b := Option.some.inj (hfy_b'.symm.trans hw_y)
    subst ha_eq hb_eq
    exact ⟨c, hgx_c, gy.eq_some_iff.mpr hgy_c⟩
  · rintro ⟨c, hgx_c, hgy_b⟩
    have hc_im_x : c ∈ pequivIm gx := (mem_pequivIm_iff_exists gx c).mpr ⟨a, hgx_c⟩
    have hc_im_y : c ∈ pequivIm gy :=
      (mem_pequivIm_iff_exists gy c).mpr ⟨b, gy.eq_some_iff.mp hgy_b⟩
    have hc_im_xy : c ∈ pequivIm fxy := by
      rw [← phiFromOmega_im_inf_eq_inter ω h1 h6 h8 x y]
      exact ⟨hc_im_x, hc_im_y⟩
    obtain ⟨w, hxy_c⟩ := (mem_pequivIm_iff_exists fxy c).mp hc_im_xy
    have hcx : (fx.trans gx) w = some c := hcat_x ▸ hxy_c
    have hcy : (fy.trans gy) w = some c := hcat_y ▸ hxy_c
    rw [PEquiv.trans_eq_some] at hcx hcy
    obtain ⟨a', hfx_a', hgx_c'⟩ := hcx
    obtain ⟨b', hfy_b', hgy_c'⟩ := hcy
    have ha_eq : a' = a := gx.inj hgx_c' hgx_c
    have hb_eq : b' = b := gy.inj hgy_c' (gy.eq_some_iff.mp hgy_b)
    subst ha_eq hb_eq
    exact ⟨w, fx.eq_some_iff.mpr hfx_a', hfy_b'⟩

/-! ### Minimal System API, Ordered Tolerance `ξ`, and Overlap Tolerance `γ`
(`def:relxi`, `lem:xi-join-1`, `lem:xi-join-2`, `lem:xi-meet-2`, `def:gamma-from-xi`,
`lem:gamma-from-xi`) -/

namespace MinimalPolytoneSystem

variable {S : Type u} [Lattice S] {L : S → Type v} [∀ x, Lattice (L x)] [∀ x, BoundedOrder (L x)]

/-- Extended connection partial bijection `φ_{x, y}` (`def:phi-from-omega`) on a minimal polytone
system for any `x ≤ y` in `S`. -/
noncomputable abbrev phiExt (sys : MinimalPolytoneSystem S L) {x y : S} (hxy : x ≤ y) :
    L x ≃. L y :=
  phiFromOmega sys.omega sys.ps1 sys.ps6 hxy

/-- Stronger domain-intersection equality (`lem:PS11-mm-stronger`) on a minimal polytone system:
`dom φ_{x ⊓ y, x} ∩ dom φ_{x ⊓ y, y} = dom φ_{x ⊓ y, x ⊔ y}`. -/
theorem dom_sup_eq_inter (sys : MinimalPolytoneSystem S L) (x y : S) :
    pequivDom (phiFromOmega sys.omega sys.ps1 sys.ps6 (inf_le_left : x ⊓ y ≤ x)) ∩
        pequivDom (phiFromOmega sys.omega sys.ps1 sys.ps6 (inf_le_right : x ⊓ y ≤ y)) =
      pequivDom (phiFromOmega sys.omega sys.ps1 sys.ps6
        ((inf_le_left : x ⊓ y ≤ x).trans (le_sup_left : x ≤ x ⊔ y))) :=
  phiFromOmega_dom_sup_eq_inter sys.omega sys.ps1 sys.ps6 sys.ps7 x y

/-- Stronger image-intersection equality (`lem:PS11-jj-stronger`) on a minimal polytone system:
`im φ_{x, x ⊔ y} ∩ im φ_{y, x ⊔ y} = im φ_{x ⊓ y, x ⊔ y}`. -/
theorem im_inf_eq_inter (sys : MinimalPolytoneSystem S L) (x y : S) :
    pequivIm (phiFromOmega sys.omega sys.ps1 sys.ps6 (le_sup_left : x ≤ x ⊔ y)) ∩
        pequivIm (phiFromOmega sys.omega sys.ps1 sys.ps6 (le_sup_right : y ≤ x ⊔ y)) =
      pequivIm (phiFromOmega sys.omega sys.ps1 sys.ps6
        ((inf_le_left : x ⊓ y ≤ x).trans (le_sup_left : x ≤ x ⊔ y))) :=
  phiFromOmega_im_inf_eq_inter sys.omega sys.ps1 sys.ps6 sys.ps8 x y

/-- Converse composition identity (`lem:im-dom-converse`) on a minimal polytone system:
`φ_{x ⊓ y, y} ∘ φ_{x ⊓ y, x}⁻¹ = φ_{y, x ⊔ y}⁻¹ ∘ φ_{x, x ⊔ y}`. -/
theorem im_dom_converse (sys : MinimalPolytoneSystem S L) (x y : S) :
    (phiFromOmega sys.omega sys.ps1 sys.ps6 (inf_le_left : x ⊓ y ≤ x)).symm.trans
        (phiFromOmega sys.omega sys.ps1 sys.ps6 (inf_le_right : x ⊓ y ≤ y)) =
      (phiFromOmega sys.omega sys.ps1 sys.ps6 (le_sup_left : x ≤ x ⊔ y)).trans
        (phiFromOmega sys.omega sys.ps1 sys.ps6 (le_sup_right : y ≤ x ⊔ y)).symm :=
  phiFromOmega_symm_trans_eq_trans_symm sys.omega sys.ps1 sys.ps6 sys.ps7 sys.ps8 x y

/-- The comparable nonempty-overlap relation `x ξ y` (`def:relxi`) on a minimal polytone system,
holding when `x ≤ y` and `φ_{x, y} ≠ ⊥`. -/
def relXi (sys : MinimalPolytoneSystem S L) (x y : S) : Prop :=
  ∃ h : x ≤ y, phiFromOmega sys.omega sys.ps1 sys.ps6 h ≠ ⊥

/-- Definitional unfolding of `MinimalPolytoneSystem.relXi`. -/
theorem relXi_def (sys : MinimalPolytoneSystem S L) (x y : S) :
    sys.relXi x y ↔ ∃ h : x ≤ y, phiFromOmega sys.omega sys.ps1 sys.ps6 h ≠ ⊥ := by
  rfl

/-- Characterization of `MinimalPolytoneSystem.relXi`. -/
@[simp, grind =] theorem relXi_iff (sys : MinimalPolytoneSystem S L) (x y : S) :
    sys.relXi x y ↔ ∃ h : x ≤ y, phiFromOmega sys.omega sys.ps1 sys.ps6 h ≠ ⊥ := by
  rfl

/-- If `sys.relXi x y`, then `x ≤ y`. -/
theorem le_of_relXi {sys : MinimalPolytoneSystem S L} {x y : S} (h : sys.relXi x y) : x ≤ y :=
  h.1

/-- On comparable elements `hxy : x ≤ y`, `sys.relXi x y` holds iff `φ_{x, y} ≠ ⊥`. -/
theorem relXi_iff_of_le (sys : MinimalPolytoneSystem S L) {x y : S} (hxy : x ≤ y) :
    sys.relXi x y ↔ phiFromOmega sys.omega sys.ps1 sys.ps6 hxy ≠ ⊥ :=
  ⟨fun ⟨_, hne⟩ ↦ hne, fun hne ↦ ⟨hxy, hne⟩⟩

/-- Reflexivity of `MinimalPolytoneSystem.relXi` (`lem:gamma-from-xi`): `φ_{x, x} = refl ≠ ⊥`
since each bounded block `L x` contains `⊥`. -/
theorem relXi_refl (sys : MinimalPolytoneSystem S L) (x : S) : sys.relXi x x := by
  refine ⟨le_rfl, ?_⟩
  rw [phiFromOmega_refl]
  exact (pequivDom_nonempty_iff _).mp ⟨(⊥ : L x), by simp⟩

/-- Covering pairs satisfy `relXi` by `(PS3⁻)`. -/
theorem relXi_of_covBy (sys : MinimalPolytoneSystem S L) {x y : S} (h : x ⋖ y) :
    sys.relXi x y := by
  refine ⟨h.le, ?_⟩
  rw [phiFromOmega_of_covBy]
  exact ((satisfiesPS3Minus_iff sys.omega).mp sys.ps3 h).ne_bot

/-- Order-dual invariance of `MinimalPolytoneSystem.relXi`: `(dual sys).relXi x y` iff
`sys.relXi (OrderDual.ofDual y) (OrderDual.ofDual x)`. -/
theorem relXi_dual_iff (sys : MinimalPolytoneSystem S L) (x y : Sᵒᵈ) :
    (MinimalPolytoneSystem.dual sys).relXi x y ↔
      sys.relXi (OrderDual.ofDual y) (OrderDual.ofDual x) := by
  rw [relXi_iff, relXi_iff]
  have hphi_congr : ∀ {ω₁ ω₂ : ∀ ⦃u v : Sᵒᵈ⦄, u ⋖ v →
        ((L (OrderDual.ofDual u))ᵒᵈ ≃. (L (OrderDual.ofDual v))ᵒᵈ)}
      (hω : ω₁ = ω₂) (h1₁ h1₂ : IsLffc Sᵒᵈ) (h6₁ : SatisfiesPS6Minus ω₁)
      (h6₂ : SatisfiesPS6Minus ω₂) (hle : x ≤ y),
      phiFromOmega ω₁ h1₁ h6₁ hle = phiFromOmega ω₂ h1₂ h6₂ hle := by
    intro ω₁ ω₂ hω h1₁ h1₂ h6₁ h6₂ hle; subst hω; rfl
  constructor
  · rintro ⟨hxy, hne⟩
    refine ⟨OrderDual.ofDual_le_ofDual.mpr hxy, ?_⟩
    rw [hphi_congr (MinimalPolytoneSystem.dual_omega sys) _ sys.ps1.dual _
        ((satisfiesPS6Minus_dual_iff sys.omega).mpr sys.ps6) hxy,
      phiFromOmega_omegaDual sys.omega sys.ps1 sys.ps6 hxy,
      ne_eq, pequivDual_eq_bot_iff] at hne
    exact hne
  · rintro ⟨hyx, hne⟩
    have hxy : x ≤ y := OrderDual.ofDual_le_ofDual.mp hyx
    refine ⟨hxy, ?_⟩
    rw [hphi_congr (MinimalPolytoneSystem.dual_omega sys) _ sys.ps1.dual _
        ((satisfiesPS6Minus_dual_iff sys.omega).mpr sys.ps6) hxy,
      phiFromOmega_omegaDual sys.omega sys.ps1 sys.ps6 hxy,
      ne_eq, pequivDual_eq_bot_iff]
    exact hne

private theorem relXi_sup_of_covBy (sys : MinimalPolytoneSystem S L) {z w x' : S}
    (hzw : z ⋖ w) (hz : sys.relXi z (x' ⊔ z)) : sys.relXi w (x' ⊔ w) := by
  obtain ⟨h_le_z, hne_z⟩ := hz
  have hiso_z : IsPartialLatticeIso (phiFromOmega sys.omega sys.ps1 sys.ps6 h_le_z) :=
    isPartialLatticeIso_phiFromOmega sys.omega sys.ps1 sys.ps3 sys.ps6 h_le_z hne_z
  have htop_z : (⊤ : L z) ∈ pequivDom (phiFromOmega sys.omega sys.ps1 sys.ps6 h_le_z) :=
    hiso_z.top_mem_dom
  have hiso_zw : IsPartialLatticeIso
      (phiFromOmega sys.omega sys.ps1 sys.ps6 hzw.le) := by
    rw [phiFromOmega_of_covBy]
    exact (satisfiesPS3Minus_iff sys.omega).mp sys.ps3 hzw
  have htop_zw : (⊤ : L z) ∈ pequivDom (phiFromOmega sys.omega sys.ps1 sys.ps6 hzw.le) :=
    hiso_zw.top_mem_dom
  have hz_inf : z ≤ (x' ⊔ z) ⊓ w := le_inf le_sup_right hzw.le
  have hdom_inter := phiFromOmega_dom_sup_eq_inter_of_le sys.omega sys.ps1 sys.ps6 sys.ps7 hz_inf
  have htop_sup : (⊤ : L z) ∈ pequivDom (phiFromOmega sys.omega sys.ps1 sys.ps6
      (hz_inf.trans ((inf_le_left : (x' ⊔ z) ⊓ w ≤ x' ⊔ z).trans
        (le_sup_left : x' ⊔ z ≤ (x' ⊔ z) ⊔ w)))) := by
    rw [← hdom_inter]
    exact ⟨htop_z, htop_zw⟩
  have hsup_eq : (x' ⊔ z) ⊔ w = x' ⊔ w := by
    rw [sup_assoc, sup_of_le_right hzw.le]
  have hdom_congr : ∀ {u v : S} (huv : u = v) (hu : z ≤ u) (hv : z ≤ v),
      pequivDom (phiFromOmega sys.omega sys.ps1 sys.ps6 hu) =
        pequivDom (phiFromOmega sys.omega sys.ps1 sys.ps6 hv) := by
    intro u v huv hu hv; subst huv; rfl
  have hzw_le : w ≤ x' ⊔ w := le_sup_right
  rw [hdom_congr hsup_eq _ (hzw.le.trans hzw_le),
    phiFromOmega_trans sys.omega sys.ps1 sys.ps6 hzw.le hzw_le] at htop_sup
  refine ⟨hzw_le, fun hbot ↦ ?_⟩
  rw [hbot, PEquiv.trans_bot, pequivDom_bot] at htop_sup
  exact Set.notMem_empty _ htop_sup

/-- One-sided join stability of `relXi` (`lem:xi-join-1`): if `x ξ x'` and `x ≤ y`, then
`x ⊔ y ξ x' ⊔ y`. -/
theorem relXi_sup_left (sys : MinimalPolytoneSystem S L) {x x' y : S}
    (hxx' : sys.relXi x x') (hxy : x ≤ y) : sys.relXi (x ⊔ y) (x' ⊔ y) := by
  obtain ⟨s, hs₁, hs₂⟩ := sys.ps1.exists_satChain_of_le hxy
  have hmain : ∀ t : SatChain S, sys.relXi t.head (x' ⊔ t.head) →
      sys.relXi t.last (x' ⊔ t.last) := by
    intro t
    induction t using RelSeries.inductionOn' with
    | singleton z =>
      rw [RelSeries.head_singleton, RelSeries.last_singleton]
      exact id
    | snoc t w htw ih =>
      rw [RelSeries.head_snoc, RelSeries.last_snoc]
      intro ht
      exact relXi_sup_of_covBy sys htw (ih ht)
  have h0 : sys.relXi s.head (x' ⊔ s.head) := by
    rw [hs₁, sup_of_le_left hxx'.1]
    exact hxx'
  have hn := hmain s h0
  rw [hs₂] at hn
  rwa [sup_of_le_right hxy]

/-- Binary join compatibility of `relXi` (`lem:xi-join-2`): if `x ξ x'` and `y ξ y'`, then
`x ⊔ y ξ x' ⊔ y'`. -/
theorem relXi_sup (sys : MinimalPolytoneSystem S L) {x x' y y' : S}
    (hx : sys.relXi x x') (hy : sys.relXi y y') : sys.relXi (x ⊔ y) (x' ⊔ y') := by
  have hx₁ : sys.relXi (x ⊔ y) (x' ⊔ (x ⊔ y)) := by
    simpa [sup_idem, ← sup_assoc] using sys.relXi_sup_left hx (le_sup_left : x ≤ x ⊔ y)
  have hx₁' : sys.relXi (x ⊔ y) (x' ⊔ y) := by
    have heq : x' ⊔ (x ⊔ y) = x' ⊔ y := by
      rw [← sup_assoc, sup_of_le_left hx.1]
    rwa [heq] at hx₁
  have hy₁ : sys.relXi (x ⊔ y) (y' ⊔ (x ⊔ y)) := by
    have h := sys.relXi_sup_left hy (le_sup_right : y ≤ x ⊔ y)
    rwa [sup_left_comm y x y, sup_idem] at h
  have hy₁' : sys.relXi (x ⊔ y) (x ⊔ y') := by
    have heq : y' ⊔ (x ⊔ y) = x ⊔ y' := by
      rw [sup_left_comm y' x y, sup_of_le_left hy.1]
    rwa [heq] at hy₁
  obtain ⟨h_le₁, hne₁⟩ := hx₁'
  obtain ⟨h_le₂, hne₂⟩ := hy₁'
  have hiso₁ := isPartialLatticeIso_phiFromOmega sys.omega sys.ps1 sys.ps3 sys.ps6 h_le₁ hne₁
  have hiso₂ := isPartialLatticeIso_phiFromOmega sys.omega sys.ps1 sys.ps3 sys.ps6 h_le₂ hne₂
  have hz_inf : x ⊔ y ≤ (x' ⊔ y) ⊓ (x ⊔ y') := le_inf h_le₁ h_le₂
  have hdom_inter := phiFromOmega_dom_sup_eq_inter_of_le sys.omega sys.ps1 sys.ps6 sys.ps7 hz_inf
  have htop_mem : (⊤ : L (x ⊔ y)) ∈ pequivDom (phiFromOmega sys.omega sys.ps1 sys.ps6
      (hz_inf.trans ((inf_le_left : (x' ⊔ y) ⊓ (x ⊔ y') ≤ x' ⊔ y).trans
        (le_sup_left : x' ⊔ y ≤ (x' ⊔ y) ⊔ (x ⊔ y'))))) := by
    rw [← hdom_inter]
    exact ⟨hiso₁.top_mem_dom, hiso₂.top_mem_dom⟩
  have hsup_eq : (x' ⊔ y) ⊔ (x ⊔ y') = x' ⊔ y' := by
    apply le_antisymm
    · exact sup_le (sup_le le_sup_left (hy.1.trans le_sup_right))
        (sup_le (hx.1.trans le_sup_left) le_sup_right)
    · exact sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right)
  have hle_final : x ⊔ y ≤ x' ⊔ y' := sup_le_sup hx.1 hy.1
  have hdom_congr : ∀ {u v : S} (huv : u = v) (hu : x ⊔ y ≤ u) (hv : x ⊔ y ≤ v),
      pequivDom (phiFromOmega sys.omega sys.ps1 sys.ps6 hu) =
        pequivDom (phiFromOmega sys.omega sys.ps1 sys.ps6 hv) := by
    intro u v huv hu hv; subst huv; rfl
  rw [hdom_congr hsup_eq _ hle_final] at htop_mem
  exact ⟨hle_final, (pequivDom_nonempty_iff _).mp ⟨⊤, htop_mem⟩⟩

/-- Binary meet compatibility of `relXi` (`lem:xi-meet-2`), proved by order duality from
`MinimalPolytoneSystem.relXi_sup`: if `x ξ x'` and `y ξ y'`, then `x ⊓ y ξ x' ⊓ y'`. -/
theorem relXi_inf (sys : MinimalPolytoneSystem S L) {x x' y y' : S}
    (hx : sys.relXi x x') (hy : sys.relXi y y') : sys.relXi (x ⊓ y) (x' ⊓ y') := by
  have hx_dual : (MinimalPolytoneSystem.dual sys).relXi
      (OrderDual.toDual x') (OrderDual.toDual x) :=
    (sys.relXi_dual_iff (OrderDual.toDual x') (OrderDual.toDual x)).mpr hx
  have hy_dual : (MinimalPolytoneSystem.dual sys).relXi
      (OrderDual.toDual y') (OrderDual.toDual y) :=
    (sys.relXi_dual_iff (OrderDual.toDual y') (OrderDual.toDual y)).mpr hy
  exact (sys.relXi_dual_iff
    (OrderDual.toDual x' ⊔ OrderDual.toDual y')
    (OrderDual.toDual x ⊔ OrderDual.toDual y)).mp
    ((MinimalPolytoneSystem.dual sys).relXi_sup hx_dual hy_dual)

/-- Ordered tolerance `ξ` (`lem:gamma-from-xi`, part 1) associated to a minimal polytone system. -/
def toOrderedTolerance (sys : MinimalPolytoneSystem S L) : Order.OrderedTolerance S where
  rel := sys.relXi
  le_of_rel' h := h.1
  refl' := sys.relXi_refl
  sup_compat' h₁ h₂ := sys.relXi_sup h₁ h₂
  inf_compat' h₁ h₂ := sys.relXi_inf h₁ h₂

/-- Pointwise evaluation of `MinimalPolytoneSystem.toOrderedTolerance`. -/
@[simp, grind =] theorem toOrderedTolerance_apply (sys : MinimalPolytoneSystem S L) (x y : S) :
    sys.toOrderedTolerance x y ↔ sys.relXi x y := by
  rw [← Order.OrderedTolerance.rel_def]
  rfl

/-- Overlap lattice tolerance `γ` (`def:gamma-from-xi`, `lem:gamma-from-xi`, part 2) associated to
a minimal polytone system, defined by `x γ y ↔ (x ⊓ y) ξ (x ⊔ y)`. -/
def toLatticeTolerance (sys : MinimalPolytoneSystem S L) : Order.LatticeTolerance S :=
  sys.toOrderedTolerance.toLatticeTolerance

/-- Pointwise evaluation of `MinimalPolytoneSystem.toLatticeTolerance` (`def:gamma-from-xi`). -/
@[simp, grind =] theorem toLatticeTolerance_apply (sys : MinimalPolytoneSystem S L) (x y : S) :
    sys.toLatticeTolerance x y ↔ sys.relXi (x ⊓ y) (x ⊔ y) := by
  change sys.toOrderedTolerance.toLatticeTolerance x y ↔ sys.relXi (x ⊓ y) (x ⊔ y)
  rw [Order.OrderedTolerance.toLatticeTolerance_apply, toOrderedTolerance_apply]

/-- On comparable elements `x ≤ y`, `sys.toLatticeTolerance x y` agrees with `sys.relXi x y`. -/
theorem toLatticeTolerance_of_le (sys : MinimalPolytoneSystem S L) {x y : S} (hxy : x ≤ y) :
    sys.toLatticeTolerance x y ↔ sys.relXi x y := by
  rw [toLatticeTolerance_apply, inf_eq_left.mpr hxy, sup_eq_right.mpr hxy]

/-- Characterization of `sys.toLatticeTolerance.tolLe x y` as `sys.relXi x y`. -/
theorem toLatticeTolerance_tolLe_iff (sys : MinimalPolytoneSystem S L) (x y : S) :
    sys.toLatticeTolerance.tolLe x y ↔ sys.relXi x y := by
  rw [Order.LatticeTolerance.tolLe_iff]
  exact ⟨fun ⟨hxy, hγ⟩ ↦ (sys.toLatticeTolerance_of_le hxy).mp hγ,
    fun hξ ↦ ⟨hξ.1, (sys.toLatticeTolerance_of_le hξ.1).mpr hξ⟩⟩

/-- Construct a `BaselinePolytoneSystem` from a `MinimalPolytoneSystem` (`th:axioms-min`,
reverse direction), using `toLatticeTolerance` as the overlap tolerance `γ` and
`phiFromOmega` as the connection partial bijections on `γ.tolLe`. -/
noncomputable def toBaseline (sys : MinimalPolytoneSystem S L) : BaselinePolytoneSystem S L where
  gamma := sys.toLatticeTolerance
  phi := fun ⦃_ _⦄ h ↦ phiFromOmega sys.omega sys.ps1 sys.ps6 h.1
  ps1 := sys.ps1
  ps2 := sys.ps2
  ps3 := fun ⦃x y⦄ h ↦ by
    have hξ : sys.relXi x y := (sys.toLatticeTolerance_tolLe_iff x y).mp h
    exact isPartialLatticeIso_phiFromOmega sys.omega sys.ps1 sys.ps3 sys.ps6 h.1
      ((sys.relXi_iff_of_le h.1).mp hξ)
  ps4 x := phiFromOmega_refl sys.omega sys.ps1 sys.ps6 x
  ps5 := fun ⦃x y z⦄ hxy hyz hne ↦ by
    have hnd : ¬ Disjoint (pequivIm (phiFromOmega sys.omega sys.ps1 sys.ps6 hxy.1))
        (pequivDom (phiFromOmega sys.omega sys.ps1 sys.ps6 hyz.1)) :=
      Set.not_disjoint_iff_nonempty_inter.mpr hne
    have htrans_ne : (phiFromOmega sys.omega sys.ps1 sys.ps6 hxy.1).trans
        (phiFromOmega sys.omega sys.ps1 sys.ps6 hyz.1) ≠ ⊥ :=
      (trans_ne_bot_iff_not_disjoint _ _).mpr hnd
    rw [← phiFromOmega_trans sys.omega sys.ps1 sys.ps6 hxy.1 hyz.1] at htrans_ne
    exact (sys.toLatticeTolerance_of_le (hxy.1.trans hyz.1)).mpr ⟨hxy.1.trans hyz.1, htrans_ne⟩
  ps6 := fun ⦃_ _ _⦄ hxz hzy _ ↦ phiFromOmega_trans sys.omega sys.ps1 sys.ps6 hxz hzy
  ps7 := fun ⦃x y⦄ _ ↦ (sys.im_inf_eq_inter x y).subset
  ps8 := fun ⦃x y⦄ _ ↦ (sys.dom_sup_eq_inter x y).subset
  ps9 := fun ⦃x y⦄ h ↦ (sys.toLatticeTolerance_of_le h.le).mpr (sys.relXi_of_covBy h)

/-- The overlap tolerance of `sys.toBaseline` is `sys.toLatticeTolerance`. -/
@[simp] theorem toBaseline_gamma (sys : MinimalPolytoneSystem S L) :
    sys.toBaseline.gamma = sys.toLatticeTolerance := by
  rfl

/-- The connection maps of `sys.toBaseline` are `phiFromOmega`. -/
@[simp] theorem toBaseline_phi (sys : MinimalPolytoneSystem S L) {x y : S}
    (h : sys.toBaseline.gamma.tolLe x y) :
    sys.toBaseline.phi h = phiFromOmega sys.omega sys.ps1 sys.ps6 h.1 := by
  rfl

/-- Monotony `(MS)` is preserved by `MinimalPolytoneSystem.toBaseline`. -/
theorem isMonotone_toBaseline_iff (sys : MinimalPolytoneSystem S L) :
    sys.toBaseline.IsMonotone ↔ sys.IsMonotone := by
  rw [BaselinePolytoneSystem.isMonotone_iff, MinimalPolytoneSystem.isMonotone_iff,
    satisfiesMSCover_iff]
  refine forall₃_congr fun x y h ↦ ?_
  rw [sys.toBaseline_phi ⟨h.le, sys.toBaseline.ps9 h⟩,
    phiFromOmega_of_covBy sys.omega sys.ps1 sys.ps6 h]

end MinimalPolytoneSystem

/-! ### Baseline-to-Minimal Conversions and Chain Evaluation Agreement (`th:axioms-min`) -/

namespace BaselinePolytoneSystem

variable {S : Type u} [Lattice S] {L : S → Type v} [∀ x, Lattice (L x)] [∀ x, BoundedOrder (L x)]

/-- Cover-restricted connection family `ω_{x, y} = φ_{x, y}` (`x ⋖ y`) of a baseline polytone
system. -/
def coverOmega (sys : BaselinePolytoneSystem S L) : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y) :=
  fun ⦃_ _⦄ h ↦ sys.phi ⟨h.le, sys.ps9 h⟩

/-- Pointwise evaluation of `BaselinePolytoneSystem.coverOmega`. -/
theorem coverOmega_apply (sys : BaselinePolytoneSystem S L) {x y : S}
    (h : x ⋖ y) : sys.coverOmega h = sys.phi ⟨h.le, sys.ps9 h⟩ := by
  rfl

/-- Evaluating `sys.coverOmega` along any saturated chain from `a` to `b` yields
`sys.phiExt hab`. -/
theorem chainEvalBetween_coverOmega_eq_phiExt (sys : BaselinePolytoneSystem S L)
    (s : SatChain S) {a b : S} (ha : s.head = a) (hb : s.last = b) (hab : a ≤ b) :
    chainEvalBetween sys.coverOmega s ha hb = sys.phiExt hab := by
  induction s using RelSeries.inductionOn' generalizing a b with
  | singleton x =>
    have ha' : x = a := (RelSeries.head_singleton x).symm.trans ha
    have hb' : x = b := (RelSeries.last_singleton x).symm.trans hb
    subst ha' hb'
    rw [chainEvalBetween_eq_refl_of_eq sys.coverOmega _ ha hb, sys.phiExt_refl]
  | snoc s x hx ih =>
    have ha' : s.head = a := (RelSeries.head_snoc s x hx).symm.trans ha
    have hb' : x = b := (RelSeries.last_snoc s x hx).symm.trans hb
    subst hb'
    have hsl : a ≤ s.last := ha' ▸ head_le_last_sat s
    rw [chainEvalBetween_snoc_mid sys.coverOmega s hx ha rfl hb,
      ih ha' rfl hsl]
    have hprf : (RelSeries.last_snoc s x hx).symm.trans hb = rfl := Subsingleton.elim _ _
    rw [hprf, pequivCast_rfl, coverOmega_apply, ← sys.phiExt_of_rel hx.le (sys.ps9 hx)]
    by_cases hγs : sys.gamma a s.last
    · by_cases hγx : sys.gamma a x
      · rw [sys.phiExt_of_rel hsl hγs, sys.phiExt_of_rel hx.le (sys.ps9 hx),
          sys.phiExt_of_rel hab hγx]
        exact (sys.ps6 hsl hx.le ⟨hab, hγx⟩).symm
      · rw [sys.phiExt_of_not_rel hab hγx]
        by_contra hne
        have hnd := Set.not_disjoint_iff_nonempty_inter.mp
          ((trans_ne_bot_iff_not_disjoint _ _).mp hne)
        rw [sys.phiExt_of_rel hsl hγs, sys.phiExt_of_rel hx.le (sys.ps9 hx)] at hnd
        exact hγx (sys.ps5 ⟨hsl, hγs⟩ ⟨hx.le, sys.ps9 hx⟩ hnd)
    · have hnot : ¬ sys.gamma a x := fun hγx ↦
        hγs (sys.gamma.convex_left hγx hsl hx.le)
      rw [sys.phiExt_of_not_rel hsl hγs, sys.phiExt_of_not_rel hab hnot, PEquiv.bot_trans]

/-- Cover-restricted maps of a baseline polytone system satisfy `(PS6⁻∧)`. -/
theorem coverOmega_ps6MinusMeet (sys : BaselinePolytoneSystem S L) :
    SatisfiesPS6MinusMeet sys.coverOmega := by
  rw [satisfiesPS6MinusMeet_iff]
  intro x y hx hy
  obtain ⟨sx, hsx₁, hsx₂⟩ := sys.ps1.exists_satChain_of_le (le_sup_left : x ≤ x ⊔ y)
  obtain ⟨sy, hsy₁, hsy₂⟩ := sys.ps1.exists_satChain_of_le (le_sup_right : y ≤ x ⊔ y)
  have hγ_inf_sup : sys.gamma (x ⊓ y) (x ⊔ y) :=
    sys.gamma.rel_sup_of_le_inf (sys.ps9 hx) (sys.ps9 hy) le_rfl
  have hγ_x_sup : sys.gamma x (x ⊔ y) :=
    sys.gamma.convex_right hγ_inf_sup inf_le_left le_sup_left
  have hγ_y_sup : sys.gamma y (x ⊔ y) :=
    sys.gamma.convex_right hγ_inf_sup inf_le_right le_sup_right
  refine ⟨sx, sy, hsx₁, hsx₂, hsy₁, hsy₂, ?_⟩
  rw [sys.chainEvalBetween_coverOmega_eq_phiExt sx hsx₁ hsx₂ le_sup_left,
    sys.chainEvalBetween_coverOmega_eq_phiExt sy hsy₁ hsy₂ le_sup_right,
    sys.phiExt_of_rel le_sup_left hγ_x_sup,
    sys.phiExt_of_rel le_sup_right hγ_y_sup,
    coverOmega_apply, coverOmega_apply,
    ← sys.ps6 inf_le_left le_sup_left ⟨inf_le_sup, hγ_inf_sup⟩,
    ← sys.ps6 inf_le_right le_sup_right ⟨inf_le_sup, hγ_inf_sup⟩]

/-- Cover-restricted maps of a baseline polytone system satisfy `(PS6⁻∨)`. -/
theorem coverOmega_ps6MinusJoin (sys : BaselinePolytoneSystem S L) :
    SatisfiesPS6MinusJoin sys.coverOmega := by
  rw [satisfiesPS6MinusJoin_iff]
  intro x y hx hy
  obtain ⟨sx, hsx₁, hsx₂⟩ := sys.ps1.exists_satChain_of_le (inf_le_left : x ⊓ y ≤ x)
  obtain ⟨sy, hsy₁, hsy₂⟩ := sys.ps1.exists_satChain_of_le (inf_le_right : x ⊓ y ≤ y)
  have hγ_inf_sup : sys.gamma (x ⊓ y) (x ⊔ y) :=
    sys.gamma.symm (sys.gamma.rel_inf_of_sup_le
      (sys.gamma.symm (sys.ps9 hx)) (sys.gamma.symm (sys.ps9 hy)) le_rfl)
  have hγ_inf_x : sys.gamma (x ⊓ y) x :=
    sys.gamma.convex_left hγ_inf_sup inf_le_left le_sup_left
  have hγ_inf_y : sys.gamma (x ⊓ y) y :=
    sys.gamma.convex_left hγ_inf_sup inf_le_right le_sup_right
  refine ⟨sx, sy, hsx₁, hsx₂, hsy₁, hsy₂, ?_⟩
  rw [sys.chainEvalBetween_coverOmega_eq_phiExt sx hsx₁ hsx₂ inf_le_left,
    sys.chainEvalBetween_coverOmega_eq_phiExt sy hsy₁ hsy₂ inf_le_right,
    sys.phiExt_of_rel inf_le_left hγ_inf_x,
    sys.phiExt_of_rel inf_le_right hγ_inf_y,
    coverOmega_apply, coverOmega_apply,
    ← sys.ps6 inf_le_left le_sup_left ⟨inf_le_sup, hγ_inf_sup⟩,
    ← sys.ps6 inf_le_right le_sup_right ⟨inf_le_sup, hγ_inf_sup⟩]

/-- Cover-restricted maps of a baseline polytone system satisfy `(PS7⁻∧)`. -/
theorem coverOmega_ps7MinusMeet (sys : BaselinePolytoneSystem S L) :
    SatisfiesPS7MinusMeet sys.coverOmega := by
  rw [satisfiesPS7MinusMeet_iff]
  intro x y hx hy
  obtain ⟨sz, hz₁, hz₂⟩ := sys.ps1.exists_satChain_of_le (inf_le_sup : x ⊓ y ≤ x ⊔ y)
  have hγ_inf_sup : sys.gamma (x ⊓ y) (x ⊔ y) :=
    sys.gamma.rel_sup_of_le_inf (sys.ps9 hx) (sys.ps9 hy) le_rfl
  have hγ_xy : sys.gamma x y := (sys.gamma.rel_iff_inf_sup x y).mpr hγ_inf_sup
  refine ⟨sz, hz₁, hz₂, ?_⟩
  rw [sys.chainEvalBetween_coverOmega_eq_phiExt sz hz₁ hz₂ inf_le_sup,
    sys.phiExt_of_rel inf_le_sup hγ_inf_sup, coverOmega_apply, coverOmega_apply]
  exact sys.ps8 hγ_xy

/-- Cover-restricted maps of a baseline polytone system satisfy `(PS8⁻∨)`. -/
theorem coverOmega_ps8MinusJoin (sys : BaselinePolytoneSystem S L) :
    SatisfiesPS8MinusJoin sys.coverOmega := by
  rw [satisfiesPS8MinusJoin_iff]
  intro x y hx hy
  obtain ⟨sz, hz₁, hz₂⟩ := sys.ps1.exists_satChain_of_le (inf_le_sup : x ⊓ y ≤ x ⊔ y)
  have hγ_inf_sup : sys.gamma (x ⊓ y) (x ⊔ y) :=
    sys.gamma.symm (sys.gamma.rel_inf_of_sup_le
      (sys.gamma.symm (sys.ps9 hx)) (sys.gamma.symm (sys.ps9 hy)) le_rfl)
  have hγ_xy : sys.gamma x y := (sys.gamma.rel_iff_inf_sup x y).mpr hγ_inf_sup
  refine ⟨sz, hz₁, hz₂, ?_⟩
  rw [sys.chainEvalBetween_coverOmega_eq_phiExt sz hz₁ hz₂ inf_le_sup,
    sys.phiExt_of_rel inf_le_sup hγ_inf_sup, coverOmega_apply, coverOmega_apply]
  exact sys.ps7 hγ_xy

/-- Construct a `MinimalPolytoneSystemMeet` from a `BaselinePolytoneSystem` (`th:axioms-min`). -/
def toMinimalMeet (sys : BaselinePolytoneSystem S L) : MinimalPolytoneSystemMeet S L where
  omega := sys.coverOmega
  ps1 := sys.ps1
  ps2 := sys.ps2
  ps3 := (satisfiesPS3Minus_iff sys.coverOmega).mpr fun ⦃_ _⦄ h ↦ sys.ps3 ⟨h.le, sys.ps9 h⟩
  ps6 := sys.coverOmega_ps6MinusMeet
  ps7 := sys.coverOmega_ps7MinusMeet
  ps8 := sys.coverOmega_ps8MinusJoin

/-- Cover-map family of `sys.toMinimalMeet`. -/
@[simp] theorem toMinimalMeet_omega (sys : BaselinePolytoneSystem S L) :
    sys.toMinimalMeet.omega = sys.coverOmega := by
  rfl

/-- Construct a `MinimalPolytoneSystemJoin` from a `BaselinePolytoneSystem` (`th:axioms-min`). -/
def toMinimalJoin (sys : BaselinePolytoneSystem S L) : MinimalPolytoneSystemJoin S L where
  omega := sys.coverOmega
  ps1 := sys.ps1
  ps2 := sys.ps2
  ps3 := (satisfiesPS3Minus_iff sys.coverOmega).mpr fun ⦃_ _⦄ h ↦ sys.ps3 ⟨h.le, sys.ps9 h⟩
  ps6 := sys.coverOmega_ps6MinusJoin
  ps7 := sys.coverOmega_ps7MinusMeet
  ps8 := sys.coverOmega_ps8MinusJoin

/-- Cover-map family of `sys.toMinimalJoin`. -/
@[simp] theorem toMinimalJoin_omega (sys : BaselinePolytoneSystem S L) :
    sys.toMinimalJoin.omega = sys.coverOmega := by
  rfl

/-- Construct a `MinimalPolytoneSystem` from a `BaselinePolytoneSystem` (`th:axioms-min`). -/
def toMinimal (sys : BaselinePolytoneSystem S L) : MinimalPolytoneSystem S L :=
  sys.toMinimalMeet.toMinimal

/-- Cover-map family of `sys.toMinimal`. -/
@[simp] theorem toMinimal_omega (sys : BaselinePolytoneSystem S L) :
    sys.toMinimal.omega = sys.coverOmega :=
  (MinimalPolytoneSystemMeet.toMinimal_omega sys.toMinimalMeet).trans
    (toMinimalMeet_omega sys)

/-- On any comparable pair `hxy : x ≤ y`, `phiFromOmega` of `sys.toMinimal` recovers
`sys.phiExt hxy`. -/
theorem phiFromOmega_toMinimal_eq_phiExt (sys : BaselinePolytoneSystem S L)
    {x y : S} (hxy : x ≤ y) :
    phiFromOmega sys.toMinimal.omega sys.toMinimal.ps1 sys.toMinimal.ps6 hxy =
      sys.phiExt hxy := by
  obtain ⟨s, hs₁, hs₂⟩ := sys.ps1.exists_satChain_of_le hxy
  rw [phiFromOmega_eq_chainEvalBetween sys.toMinimal.omega sys.toMinimal.ps1 sys.toMinimal.ps6
    hxy s hs₁ hs₂, toMinimal_omega]
  exact sys.chainEvalBetween_coverOmega_eq_phiExt s hs₁ hs₂ hxy

/-- Monotony `(MS)` is preserved by `BaselinePolytoneSystem.toMinimal`. -/
theorem isMonotone_toMinimal_iff (sys : BaselinePolytoneSystem S L) :
    sys.toMinimal.IsMonotone ↔ sys.IsMonotone := by
  rw [MinimalPolytoneSystem.isMonotone_iff, toMinimal_omega, satisfiesMSCover_iff,
    BaselinePolytoneSystem.isMonotone_iff]
  rfl

/-- Monotony `(MS)` is preserved by `BaselinePolytoneSystem.toMinimalMeet`. -/
theorem isMonotone_toMinimalMeet_iff (sys : BaselinePolytoneSystem S L) :
    sys.toMinimalMeet.IsMonotone ↔ sys.IsMonotone := by
  rw [MinimalPolytoneSystemMeet.isMonotone_iff, toMinimalMeet_omega, satisfiesMSCover_iff,
    BaselinePolytoneSystem.isMonotone_iff]
  rfl

/-- Monotony `(MS)` is preserved by `BaselinePolytoneSystem.toMinimalJoin`. -/
theorem isMonotone_toMinimalJoin_iff (sys : BaselinePolytoneSystem S L) :
    sys.toMinimalJoin.IsMonotone ↔ sys.IsMonotone := by
  rw [MinimalPolytoneSystemJoin.isMonotone_iff, toMinimalJoin_omega, satisfiesMSCover_iff,
    BaselinePolytoneSystem.isMonotone_iff]
  rfl

end BaselinePolytoneSystem

/-! ### Canonical Equivalences of Baseline and Minimal Axiom Systems (`th:axioms-min`) -/

section MinimalEquivalences

variable {S : Type u} [Lattice S] {L : S → Type v} [∀ x, Lattice (L x)] [∀ x, BoundedOrder (L x)]

private theorem coverOmega_toBaseline_eq (sys : MinimalPolytoneSystem S L) :
    sys.toBaseline.coverOmega = sys.omega := by
  funext x y h
  have htol : sys.toBaseline.gamma.tolLe x y := ⟨h.le, sys.toBaseline.ps9 h⟩
  exact (sys.toBaseline.coverOmega_apply h).trans
    ((sys.toBaseline_phi htol).trans (phiFromOmega_of_covBy sys.omega sys.ps1 sys.ps6 h))

/-- Conversion from `MinimalPolytoneSystemMeet` to `BaselinePolytoneSystem`. -/
noncomputable def MinimalPolytoneSystemMeet.toBaseline
    (sys : MinimalPolytoneSystemMeet S L) : BaselinePolytoneSystem S L :=
  sys.toMinimal.toBaseline

/-- Monotony `(MS)` is preserved by `MinimalPolytoneSystemMeet.toBaseline`. -/
theorem MinimalPolytoneSystemMeet.isMonotone_toBaseline_iff
    (sys : MinimalPolytoneSystemMeet S L) :
    sys.toBaseline.IsMonotone ↔ sys.IsMonotone := by
  change sys.toMinimal.toBaseline.IsMonotone ↔ sys.IsMonotone
  rw [sys.toMinimal.isMonotone_toBaseline_iff, MinimalPolytoneSystem.isMonotone_iff,
    MinimalPolytoneSystemMeet.isMonotone_iff, MinimalPolytoneSystemMeet.toMinimal_omega]

/-- Conversion from `MinimalPolytoneSystemJoin` to `BaselinePolytoneSystem`. -/
noncomputable def MinimalPolytoneSystemJoin.toBaseline
    (sys : MinimalPolytoneSystemJoin S L) : BaselinePolytoneSystem S L :=
  sys.toMinimal.toBaseline

/-- Monotony `(MS)` is preserved by `MinimalPolytoneSystemJoin.toBaseline`. -/
theorem MinimalPolytoneSystemJoin.isMonotone_toBaseline_iff
    (sys : MinimalPolytoneSystemJoin S L) :
    sys.toBaseline.IsMonotone ↔ sys.IsMonotone := by
  change sys.toMinimal.toBaseline.IsMonotone ↔ sys.IsMonotone
  rw [sys.toMinimal.isMonotone_toBaseline_iff, MinimalPolytoneSystem.isMonotone_iff,
    MinimalPolytoneSystemJoin.isMonotone_iff, MinimalPolytoneSystemJoin.toMinimal_omega]

/-- Canonical bijection (`th:axioms-min`) between baseline polytone systems and disjunctive
minimal polytone systems. -/
noncomputable def baselineEquivMinimal :
    BaselinePolytoneSystem S L ≃ MinimalPolytoneSystem S L where
  toFun := BaselinePolytoneSystem.toMinimal
  invFun := MinimalPolytoneSystem.toBaseline
  left_inv sys := by
    refine BaselinePolytoneSystem.ext' ?_ fun x y h₁ h₂ ↦ ?_
    · ext u v
      rw [Order.LatticeTolerance.rel_def, Order.LatticeTolerance.rel_def,
        MinimalPolytoneSystem.toBaseline_gamma, MinimalPolytoneSystem.toLatticeTolerance_apply,
        sys.toMinimal.relXi_iff_of_le (inf_le_sup : u ⊓ v ≤ u ⊔ v),
        sys.phiFromOmega_toMinimal_eq_phiExt inf_le_sup,
        sys.phiExt_ne_bot_iff inf_le_sup, ← sys.gamma.rel_iff_inf_sup u v]
    · rw [MinimalPolytoneSystem.toBaseline_phi, sys.phiFromOmega_toMinimal_eq_phiExt h₁.1,
        sys.phiExt_of_rel h₂.1 h₂.2]
  right_inv sys := MinimalPolytoneSystem.ext <|
    (BaselinePolytoneSystem.toMinimal_omega sys.toBaseline).trans (coverOmega_toBaseline_eq sys)

/-- Forward evaluation of `baselineEquivMinimal`. -/
@[simp] theorem baselineEquivMinimal_apply (sys : BaselinePolytoneSystem S L) :
    baselineEquivMinimal sys = sys.toMinimal := by
  rfl

/-- Inverse evaluation of `baselineEquivMinimal`. -/
@[simp] theorem baselineEquivMinimal_symm_apply (sys : MinimalPolytoneSystem S L) :
    baselineEquivMinimal.symm sys = sys.toBaseline := by
  rfl

/-- Canonical bijection (`th:axioms-min`) between baseline polytone systems and meet-alternative
minimal polytone systems (`(PS6⁻∧)`). -/
noncomputable def baselineEquivMinimalMeet :
    BaselinePolytoneSystem S L ≃ MinimalPolytoneSystemMeet S L where
  toFun := BaselinePolytoneSystem.toMinimalMeet
  invFun := MinimalPolytoneSystemMeet.toBaseline
  left_inv sys := baselineEquivMinimal.left_inv sys
  right_inv sys := MinimalPolytoneSystemMeet.ext <|
    (coverOmega_toBaseline_eq sys.toMinimal).trans (MinimalPolytoneSystemMeet.toMinimal_omega sys)

/-- Forward evaluation of `baselineEquivMinimalMeet`. -/
@[simp] theorem baselineEquivMinimalMeet_apply (sys : BaselinePolytoneSystem S L) :
    baselineEquivMinimalMeet sys = sys.toMinimalMeet := by
  rfl

/-- Inverse evaluation of `baselineEquivMinimalMeet`. -/
@[simp] theorem baselineEquivMinimalMeet_symm_apply (sys : MinimalPolytoneSystemMeet S L) :
    baselineEquivMinimalMeet.symm sys = sys.toBaseline := by
  rfl

/-- Canonical bijection (`th:axioms-min`) between baseline polytone systems and join-alternative
minimal polytone systems (`(PS6⁻∨)`). -/
noncomputable def baselineEquivMinimalJoin :
    BaselinePolytoneSystem S L ≃ MinimalPolytoneSystemJoin S L where
  toFun := BaselinePolytoneSystem.toMinimalJoin
  invFun := MinimalPolytoneSystemJoin.toBaseline
  left_inv sys := by
    have heq : sys.toMinimalJoin.toMinimal = sys.toMinimal :=
      MinimalPolytoneSystem.ext <|
        (MinimalPolytoneSystemJoin.toMinimal_omega sys.toMinimalJoin).trans
          ((BaselinePolytoneSystem.toMinimalJoin_omega sys).trans
            (BaselinePolytoneSystem.toMinimal_omega sys).symm)
    change sys.toMinimalJoin.toMinimal.toBaseline = sys
    rw [heq]
    exact baselineEquivMinimal.left_inv sys
  right_inv sys := MinimalPolytoneSystemJoin.ext <|
    (coverOmega_toBaseline_eq sys.toMinimal).trans (MinimalPolytoneSystemJoin.toMinimal_omega sys)

/-- Forward evaluation of `baselineEquivMinimalJoin`. -/
@[simp] theorem baselineEquivMinimalJoin_apply (sys : BaselinePolytoneSystem S L) :
    baselineEquivMinimalJoin sys = sys.toMinimalJoin := by
  rfl

/-- Inverse evaluation of `baselineEquivMinimalJoin`. -/
@[simp] theorem baselineEquivMinimalJoin_symm_apply (sys : MinimalPolytoneSystemJoin S L) :
    baselineEquivMinimalJoin.symm sys = sys.toBaseline := by
  rfl

/-- Canonical bijection (`th:axioms-min`) between the two minimal axiom alternatives
`MinimalPolytoneSystemMeet` (`(PS6⁻∧)`) and `MinimalPolytoneSystemJoin` (`(PS6⁻∨)`), even when the
skeleton lattice `S` is not modular. -/
noncomputable def minimalMeetEquivMinimalJoin :
    MinimalPolytoneSystemMeet S L ≃ MinimalPolytoneSystemJoin S L :=
  baselineEquivMinimalMeet.symm.trans baselineEquivMinimalJoin

/-- Cover-map family preservation under `minimalMeetEquivMinimalJoin`. -/
@[simp] theorem minimalMeetEquivMinimalJoin_omega (sys : MinimalPolytoneSystemMeet S L) :
    (minimalMeetEquivMinimalJoin sys).omega = sys.omega :=
  (coverOmega_toBaseline_eq sys.toMinimal).trans (MinimalPolytoneSystemMeet.toMinimal_omega sys)

/-- Monotony `(MS)` is preserved under `minimalMeetEquivMinimalJoin`. -/
theorem MinimalPolytoneSystemMeet.isMonotone_minimalMeetEquivMinimalJoin_iff
    (sys : MinimalPolytoneSystemMeet S L) :
    (minimalMeetEquivMinimalJoin sys).IsMonotone ↔ sys.IsMonotone := by
  rw [MinimalPolytoneSystemJoin.isMonotone_iff, MinimalPolytoneSystemMeet.isMonotone_iff,
    minimalMeetEquivMinimalJoin_omega]

/-- Canonical bijection between monotone polytone systems (`BaselinePolytoneSystem` + `(MS)`) and
disjunctive minimal polytone systems satisfying `(MS)`. -/
noncomputable def monotoneEquivMinimalMonotone :
    MonotonePolytoneSystem S L ≃ { sys : MinimalPolytoneSystem S L // sys.IsMonotone } where
  toFun msys := ⟨msys.toBaselinePolytoneSystem.toMinimal,
    (BaselinePolytoneSystem.isMonotone_toMinimal_iff _).mpr msys.ms⟩
  invFun m := ⟨m.1.toBaseline, (MinimalPolytoneSystem.isMonotone_toBaseline_iff m.1).mpr m.2⟩
  left_inv msys := by
    cases msys
    simp only [MonotonePolytoneSystem.mk.injEq]
    exact baselineEquivMinimal.left_inv _
  right_inv m := by
    cases m
    simp only [Subtype.mk.injEq]
    exact baselineEquivMinimal.right_inv _

/-- Canonical bijection between monotone polytone systems and meet-alternative minimal polytone
systems satisfying `(MS)`. -/
noncomputable def monotoneEquivMinimalMeetMonotone :
    MonotonePolytoneSystem S L ≃ { sys : MinimalPolytoneSystemMeet S L // sys.IsMonotone } where
  toFun msys := ⟨msys.toBaselinePolytoneSystem.toMinimalMeet,
    (BaselinePolytoneSystem.isMonotone_toMinimalMeet_iff _).mpr msys.ms⟩
  invFun m := ⟨m.1.toBaseline, (MinimalPolytoneSystemMeet.isMonotone_toBaseline_iff m.1).mpr m.2⟩
  left_inv msys := by
    cases msys
    simp only [MonotonePolytoneSystem.mk.injEq]
    exact baselineEquivMinimalMeet.left_inv _
  right_inv m := by
    cases m
    simp only [Subtype.mk.injEq]
    exact baselineEquivMinimalMeet.right_inv _

/-- Canonical bijection between monotone polytone systems and join-alternative minimal polytone
systems satisfying `(MS)`. -/
noncomputable def monotoneEquivMinimalJoinMonotone :
    MonotonePolytoneSystem S L ≃ { sys : MinimalPolytoneSystemJoin S L // sys.IsMonotone } where
  toFun msys := ⟨msys.toBaselinePolytoneSystem.toMinimalJoin,
    (BaselinePolytoneSystem.isMonotone_toMinimalJoin_iff _).mpr msys.ms⟩
  invFun m := ⟨m.1.toBaseline, (MinimalPolytoneSystemJoin.isMonotone_toBaseline_iff m.1).mpr m.2⟩
  left_inv msys := by
    cases msys
    simp only [MonotonePolytoneSystem.mk.injEq]
    exact baselineEquivMinimalJoin.left_inv _
  right_inv m := by
    cases m
    simp only [Subtype.mk.injEq]
    exact baselineEquivMinimalJoin.right_inv _

end MinimalEquivalences

end Papers.arxiv_2504_05507
