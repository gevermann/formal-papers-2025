module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Klanderman, Chloe Lewis, Harlea
   Monson, Koki Shibata, Danika Van Niel, "Characterizing Transfer Systems for Non-Abelian
   Groups", arXiv:2511.13439 (v2), https://arxiv.org/abs/2511.13439v2. Original paper copyright
   (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2511_13439.TransferSystem

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.SetLike.Fintype
import Mathlib.Order.Preorder.Finite

/-!
# Transfer Width, Meet-Irreducible Subgroup Orbits, and Complexity

This module proves the meet-irreducible subgroup characterization of minimal generating sets of
the complete $G$-transfer system and defines the transfer width $w(G)$ and transfer complexity of
finite groups:

1. **Meet-irreducible characterization of minimal generating sets**: every minimal generating set
   of `(⊤ : TransferSystem G)` has cardinality equal to the number of conjugacy classes of
   meet-irreducible subgroups of $G$, and picking one edge `H → ⊤` per conjugacy class yields a
   minimal generating set.
2. **Transfer width and complexity**: `transferWidth G`, its invariance under group isomorphism
   `transferWidth_congr`, its equality with both the quotient of `{H // InfIrred H}` by
   `ConjAct G` and the orbit image `(MulAction.orbit (ConjAct G) ·) '' {H | InfIrred H}`, and
   `transferComplexity G` with `transferWidth_le_transferComplexity`.

## Main declarations

- `TransferSystem.card_eq_card_infIrred_conjClasses_of_isMinimalGeneratingSet_top`,
  `TransferSystem.isMinimalGeneratingSet_top_of_infIrred_rep`,
  `TransferSystem.infIrredTopGeneratingSet`,
  `TransferSystem.isMinimalGeneratingSet_top_infIrredTopGeneratingSet`
- `Papers.arxiv_2511_13439.transferWidth`,
  `Papers.arxiv_2511_13439.transferWidth_eq_of_isMinimalGeneratingSet_top`,
  `Papers.arxiv_2511_13439.transferWidth_eq_card_infIrred_conjClasses`,
  `Papers.arxiv_2511_13439.transferWidth_eq_card_infIrred_orbits`,
  `Papers.arxiv_2511_13439.transferWidth_congr`
- `Papers.arxiv_2511_13439.transferComplexity`,
  `Papers.arxiv_2511_13439.transferWidth_le_transferComplexity`

## Source correspondence

- `Characterizing_Transfer_Systems_for_Non_Abelian_Groups.tex`
  (arXiv:2511.13439v2):
  - `\label{def:width}` and complexity remark (lines 515–524): `transferWidth`,
    `transferComplexity`, `transferWidth_le_transferComplexity`.
  - `\label{thm: width is meet irred}` (`[rainbowMRC, Proposition 4.5]`, lines 617–623):
    `TransferSystem.card_eq_card_infIrred_conjClasses_of_isMinimalGeneratingSet_top`,
    `TransferSystem.isMinimalGeneratingSet_top_of_infIrred_rep`,
    `TransferSystem.isMinimalGeneratingSet_top_infIrredTopGeneratingSet`,
    `transferWidth_eq_card_infIrred_conjClasses`, `transferWidth_eq_card_infIrred_orbits`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_13439

open scoped Pointwise

/-! ### 1. Meet-Irreducible Classification of Minimal Generating Sets of `⊤` -/

namespace TransferSystem

section WidthTheorem

variable {G : Type*} [Group G]

/-- The proper transfer system avoiding non-trivial edges out of conjugates of a
meet-irreducible subgroup `M`. -/
private def avoidClassTS (M : Subgroup G) (hM : InfIrred M) : TransferSystem G where
  rel A B := A ≤ B ∧ (mkConjClass A = mkConjClass M → B = A)
  le_of_rel h := h.1
  refl A := ⟨le_rfl, fun _ ↦ rfl⟩
  trans hAB hBC := ⟨hAB.1.trans hBC.1, fun hA ↦
    have hBA := hAB.2 hA
    (hBC.2 (hBA ▸ hA)).trans hBA⟩
  conj g hAB := ⟨Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hAB.1, fun hA ↦ by
    rw [ConjClass.mkConjClass_toConjAct_smul] at hA
    exact congrArg (ConjAct.toConjAct g • ·) (hAB.2 hA)⟩
  restrict {A B L} hAB hLB := ⟨inf_le_right, fun hinf ↦ by
    obtain ⟨g, hg⟩ := ConjClass.mkConjClass_eq_iff.mp hinf.symm
    have h_irred : InfIrred (A ⊓ L) := hg ▸ infIrred_conjAct_smul (ConjAct.toConjAct g) hM
    rcases h_irred.2 rfl with hEq | hEq
    · have hBA : B = A := hAB.2 (by rw [hEq, hinf])
      exact (inf_of_le_right (hBA ▸ hLB)).symm
    · exact hEq⟩

private lemma avoidClassTS_ne_top (M : Subgroup G) (hM : InfIrred M) :
    avoidClassTS M hM ≠ ⊤ := fun heq ↦
  hM.1 (((heq.symm ▸ (le_top : M ≤ ⊤) : (avoidClassTS M hM).rel M ⊤).2 rfl) ▸ isMax_top)

private lemma generate_eq_top_of_forall_infIrred_orbit [Finite G]
    {S : Set (Subgroup G × Subgroup G)} (hS_le : ∀ p ∈ S, p.1 ≤ p.2)
    (hS_cov : ∀ c : MulAction.orbitRel.Quotient (ConjAct G) {H : Subgroup G // InfIrred H},
      ∃ p ∈ S, p.1 < p.2 ∧ ∃ h : InfIrred p.1, Quotient.mk'' ⟨p.1, h⟩ = c) :
    generate S = ⊤ := by
  rw [eq_top_iff_forall_rel_top]
  intro K
  induction K using WellFoundedGT.induction with
  | ind K ih =>
    by_cases hKtop : K = ⊤
    · subst hKtop; exact (generate S).refl ⊤
    · by_cases hK : InfIrred K
      · obtain ⟨p, hp, hplt, hp_irred, hpc⟩ := hS_cov (Quotient.mk'' ⟨K, hK⟩)
        have horb : (⟨p.1, hp_irred⟩ : {H : Subgroup G // InfIrred H}) ∈
            MulAction.orbit (ConjAct G) ⟨K, hK⟩ := by
          rw [← MulAction.orbitRel_apply, ← Quotient.eq'']; exact hpc
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp horb
        have hg' : g • K = p.1 := congrArg Subtype.val hg
        have hg_eq : g⁻¹ • p.1 = K := by rw [← hg', inv_smul_smul]
        have hrel_conj := (generate S).conj (ConjAct.ofConjAct g⁻¹)
          (rel_generate_of_mem hp (hS_le p hp))
        rw [ConjAct.toConjAct_ofConjAct, hg_eq] at hrel_conj
        have hK_lt : K < g⁻¹ • p.2 := by
          rw [← hg_eq]
          exact lt_of_le_of_ne (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hplt.le)
            fun heq ↦ hplt.ne (smul_left_cancel g⁻¹ heq)
        exact (generate S).trans hrel_conj (ih (g⁻¹ • p.2) hK_lt)
      · rw [not_infIrred] at hK
        rcases hK with hmax | ⟨L₁, L₂, hinf, hKL₁, hKL₂⟩
        · exact (hKtop (top_le_iff.mp (hmax le_top))).elim
        · have hres : (generate S).rel (L₁ ⊓ L₂) L₂ := (generate S).restrict (ih L₁ hKL₁) le_top
          rw [hinf] at hres
          exact (generate S).trans hres (ih L₂ hKL₂)

/-- Every minimal generating set of the complete $G$-transfer system of a finite group `G` has
cardinality equal to the number of conjugacy classes of meet-irreducible subgroups of `G`. -/
theorem card_eq_card_infIrred_conjClasses_of_isMinimalGeneratingSet_top [Finite G]
    {S : Set (Subgroup G × Subgroup G)} (hS : (⊤ : TransferSystem G).IsMinimalGeneratingSet S) :
    Nat.card S =
      Nat.card (MulAction.orbitRel.Quotient (ConjAct G) {H : Subgroup G // InfIrred H}) := by
  classical
  have horb_hit : ∀ c : MulAction.orbitRel.Quotient (ConjAct G) {H : Subgroup G // InfIrred H},
      ∃ p ∈ S, p.1 < p.2 ∧ ∃ h : InfIrred p.1, Quotient.mk'' ⟨p.1, h⟩ = c := by
    intro c
    obtain ⟨⟨M, hM⟩, hMc⟩ := Quotient.exists_rep c
    have hnot : ¬ generate S ≤ avoidClassTS M hM := by
      rw [hS.2.1]; exact fun hle ↦ avoidClassTS_ne_top M hM (le_antisymm le_top hle)
    rw [generate_le_iff] at hnot; push Not at hnot
    obtain ⟨p, hp, hple, hnrel⟩ := hnot
    have hM_cls : mkConjClass p.1 = mkConjClass M := by
      by_contra hne; exact hnrel ⟨hple, fun h ↦ (hne h).elim⟩
    have hne : p.1 ≠ p.2 := fun heq ↦ hnrel ⟨hple, fun _ ↦ heq.symm⟩
    obtain ⟨g, hg⟩ := ConjClass.mkConjClass_eq_iff.mp hM_cls.symm
    have hp_irred : InfIrred p.1 := hg ▸ infIrred_conjAct_smul (ConjAct.toConjAct g) hM
    have hpc : (Quotient.mk'' ⟨p.1, hp_irred⟩ :
        MulAction.orbitRel.Quotient (ConjAct G) {H : Subgroup G // InfIrred H}) = c := by
      rw [← hMc, Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      exact ⟨ConjAct.toConjAct g, Subtype.ext hg⟩
    exact ⟨p, hp, lt_of_le_of_ne hple hne, hp_irred, hpc⟩
  let f : MulAction.orbitRel.Quotient (ConjAct G) {H : Subgroup G // InfIrred H} →
      (Subgroup G × Subgroup G) := fun c ↦ Classical.choose (horb_hit c)
  have hspec := fun c ↦ Classical.choose_spec (horb_hit c)
  have hf_inj : Function.Injective f := fun c₁ c₂ heq ↦ by
    obtain ⟨h₁, hc₁⟩ := (hspec c₁).2.2; obtain ⟨h₂, hc₂⟩ := (hspec c₂).2.2
    have hsub : (⟨(f c₁).1, h₁⟩ : {H : Subgroup G // InfIrred H}) = ⟨(f c₂).1, h₂⟩ :=
      Subtype.ext (congrArg Prod.fst heq)
    rw [← hc₁, ← hc₂, hsub]
  have hS₀_gen : generate (Set.range f) = ⊤ :=
    generate_eq_top_of_forall_infIrred_orbit (fun _ ⟨c, hc⟩ ↦ hc ▸ (hspec c).2.1.le)
      fun c ↦ ⟨f c, ⟨c, rfl⟩, (hspec c).2.1, (hspec c).2.2⟩
  have hS_eq : S = Set.range f := by
    refine Set.Subset.antisymm (fun p hp ↦ ?_) (Set.range_subset_iff.mpr fun c ↦ (hspec c).1)
    by_contra hp_not
    have hsub : Set.range f ⊆ S \ {p} :=
      fun q ⟨c, hq⟩ ↦ ⟨hq ▸ (hspec c).1, fun heq ↦ hp_not ⟨c, hq.trans heq⟩⟩
    exact hS.2.2 p hp (le_antisymm le_top (hS₀_gen ▸ generate_mono hsub))
  rw [hS_eq]; exact (Nat.card_congr (Equiv.ofInjective f hf_inj)).symm

/-- Given any section picking one meet-irreducible subgroup per conjugacy orbit, the
corresponding edges into `⊤` form a minimal generating set for the complete $G$-transfer system. -/
theorem isMinimalGeneratingSet_top_of_infIrred_rep [Finite G]
    (rep : MulAction.orbitRel.Quotient (ConjAct G) {H : Subgroup G // InfIrred H} → Subgroup G)
    (hrep : ∀ c, ∃ h : InfIrred (rep c), Quotient.mk'' ⟨rep c, h⟩ = c) :
    (⊤ : TransferSystem G).IsMinimalGeneratingSet
      (Set.range fun c ↦ (rep c, (⊤ : Subgroup G))) := by
  let S := Set.range fun c ↦ (rep c, (⊤ : Subgroup G))
  refine ⟨fun _ ⟨_, hc⟩ ↦ hc ▸ le_top,
    generate_eq_top_of_forall_infIrred_orbit (fun _ ⟨_, hc⟩ ↦ hc ▸ le_top) fun c ↦ ?_, ?_⟩
  · obtain ⟨h_irred, hc⟩ := hrep c
    exact ⟨(rep c, ⊤), ⟨c, rfl⟩,
      lt_top_iff_ne_top.mpr fun h ↦ h_irred.1 (by dsimp at h; rw [h]; exact isMax_top), h_irred, hc⟩
  · rintro _ ⟨c, rfl⟩ hgen
    obtain ⟨h_irred, hc⟩ := hrep c
    have hle : generate (S \ {(rep c, ⊤)}) ≤ avoidClassTS (rep c) h_irred := by
      refine generate_le_iff.mpr fun q ⟨⟨c', hq⟩, hne⟩ _ ↦ ?_
      subst hq; refine ⟨le_top, fun hcls ↦ ?_⟩
      obtain ⟨h_irred', hc'⟩ := hrep c'
      obtain ⟨g, hg⟩ := ConjClass.mkConjClass_eq_iff.mp hcls
      have hc_eq : c' = c := by
        rw [← hc', ← hc, Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
        exact ⟨(ConjAct.toConjAct g)⁻¹, Subtype.ext (by dsimp; rw [← hg, inv_smul_smul])⟩
      exact (hne (by simp [hc_eq])).elim
    exact avoidClassTS_ne_top (rep c) h_irred (le_antisymm le_top (hgen ▸ hle))

end WidthTheorem

/-- Canonical minimal generating set of `(⊤ : TransferSystem G)` consisting of one edge
`H → ⊤` per conjugacy class of meet-irreducible subgroups. -/
noncomputable def infIrredTopGeneratingSet (G : Type*) [Group G] :
    Set (Subgroup G × Subgroup G) :=
  Set.range fun c : MulAction.orbitRel.Quotient (ConjAct G) {H : Subgroup G // InfIrred H} ↦
    ((Quotient.out c).1, (⊤ : Subgroup G))

/-- Definitional equation for `TransferSystem.infIrredTopGeneratingSet`. -/
theorem infIrredTopGeneratingSet_def (G : Type*) [Group G] :
    infIrredTopGeneratingSet G =
      Set.range fun c : MulAction.orbitRel.Quotient (ConjAct G) {H : Subgroup G // InfIrred H} ↦
        ((Quotient.out c).1, (⊤ : Subgroup G)) := rfl

/-- The canonical set `infIrredTopGeneratingSet G` is a minimal generating set for the complete
$G$-transfer system of any finite group `G`. -/
theorem isMinimalGeneratingSet_top_infIrredTopGeneratingSet {G : Type*} [Group G] [Finite G] :
    (⊤ : TransferSystem G).IsMinimalGeneratingSet (infIrredTopGeneratingSet G) :=
  isMinimalGeneratingSet_top_of_infIrred_rep
    (fun c ↦ (Quotient.out c).1) (fun c ↦ ⟨(Quotient.out c).2, Quotient.out_eq' c⟩)

end TransferSystem

/-! ### 2. Width and Complexity of Finite Groups -/

open TransferSystem

/-- The transfer width `w(G)` of a group `G`: the infimum of the cardinalities of minimal
generating sets of the complete $G$-transfer system. -/
noncomputable def transferWidth (G : Type*) [Group G] : ℕ :=
  sInf {n : ℕ | ∃ S : Set (Subgroup G × Subgroup G),
    (⊤ : TransferSystem G).IsMinimalGeneratingSet S ∧ Nat.card S = n}

/-- Definitional equation for `transferWidth`. -/
theorem transferWidth_def (G : Type*) [Group G] : transferWidth G = sInf {n : ℕ |
    ∃ S : Set (Subgroup G × Subgroup G),
      (⊤ : TransferSystem G).IsMinimalGeneratingSet S ∧ Nat.card S = n} := rfl

/-- The set of cardinalities of minimal generating sets of `(⊤ : TransferSystem G)`
is nonempty. -/
theorem transferWidth_set_nonempty (G : Type*) [Group G] [Finite G] :
    {n : ℕ | ∃ S : Set (Subgroup G × Subgroup G),
      (⊤ : TransferSystem G).IsMinimalGeneratingSet S ∧ Nat.card S = n}.Nonempty :=
  ⟨Nat.card ↥(infIrredTopGeneratingSet G), infIrredTopGeneratingSet G,
    isMinimalGeneratingSet_top_infIrredTopGeneratingSet, rfl⟩

/-- Every minimal generating set of the complete $G$-transfer system has cardinality equal to
`transferWidth G`. -/
theorem transferWidth_eq_of_isMinimalGeneratingSet_top {G : Type*} [Group G] [Finite G]
    {S : Set (Subgroup G × Subgroup G)}
    (hS : (⊤ : TransferSystem G).IsMinimalGeneratingSet S) :
    transferWidth G = Nat.card S := by
  rw [transferWidth_def]
  refine le_antisymm (Nat.sInf_le ⟨S, hS, rfl⟩) (le_csInf (transferWidth_set_nonempty G) ?_)
  rintro n ⟨S', hS', rfl⟩
  rw [card_eq_card_infIrred_conjClasses_of_isMinimalGeneratingSet_top hS,
    card_eq_card_infIrred_conjClasses_of_isMinimalGeneratingSet_top hS']

/-- Characterization of transfer width: for any finite group `G`, `transferWidth G` equals
the number of conjugacy classes of meet-irreducible subgroups of `G`. -/
theorem transferWidth_eq_card_infIrred_conjClasses (G : Type*) [Group G] [Finite G] :
    transferWidth G =
      Nat.card (MulAction.orbitRel.Quotient (ConjAct G) {H : Subgroup G // InfIrred H}) := by
  rw [transferWidth_eq_of_isMinimalGeneratingSet_top
    (isMinimalGeneratingSet_top_infIrredTopGeneratingSet (G := G))]
  exact card_eq_card_infIrred_conjClasses_of_isMinimalGeneratingSet_top
    isMinimalGeneratingSet_top_infIrredTopGeneratingSet

/-- Orbit-set formulation of `transferWidth`: `transferWidth G` equals the cardinality of the
set of `ConjAct G`-orbits of meet-irreducible subgroups of `G`. -/
theorem transferWidth_eq_card_infIrred_orbits (G : Type*) [Group G] [Finite G] :
    transferWidth G =
      Nat.card ((fun H : Subgroup G ↦ MulAction.orbit (ConjAct G) H) '' {H | InfIrred H}) := by
  rw [transferWidth_eq_card_infIrred_conjClasses]
  refine Nat.card_congr <| Equiv.ofBijective
    (Quotient.lift
      (fun H : {H : Subgroup G // InfIrred H} ↦
        (⟨MulAction.orbit (ConjAct G) H.1, H.1, H.2, rfl⟩ :
          (fun H : Subgroup G ↦ MulAction.orbit (ConjAct G) H) '' {H | InfIrred H}))
      fun a b hab ↦ Subtype.ext <| by
        dsimp only
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hab
        have hg' : g • b.1 = a.1 := congrArg Subtype.val hg
        rw [← hg', MulAction.orbit_smul])
    ⟨?_, ?_⟩
  · intro c₁ c₂ h
    obtain ⟨H₁, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨H₂, rfl⟩ := Quotient.exists_rep c₂
    have horb : MulAction.orbit (ConjAct G) H₁.1 = MulAction.orbit (ConjAct G) H₂.1 :=
      congrArg Subtype.val h
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (horb ▸ MulAction.mem_orbit_self H₁.1)
    exact Quotient.eq''.mpr (MulAction.mem_orbit_iff.mpr ⟨g, Subtype.ext hg⟩)
  · rintro ⟨_, H, hH, rfl⟩
    exact ⟨Quotient.mk'' ⟨H, hH⟩, rfl⟩

/-- Isomorphic finite groups have equal transfer width. -/
theorem transferWidth_congr {G G' : Type*} [Group G] [Finite G] [Group G'] [Finite G']
    (e : G ≃* G') : transferWidth G = transferWidth G' := by
  rw [transferWidth_eq_card_infIrred_conjClasses, transferWidth_eq_card_infIrred_conjClasses]
  let oIso : Subgroup G ≃o Subgroup G' := MulEquiv.mapSubgroup e
  have h_irred : ∀ H : Subgroup G, InfIrred H ↔ InfIrred (oIso H) := fun H ↦ by
    constructor
    · rintro ⟨hmax, hirr⟩
      refine ⟨fun hm ↦ hmax fun K hHK ↦ oIso.le_iff_le.mp (hm (oIso.le_iff_le.mpr hHK)),
        fun A B hAB ↦ ?_⟩
      have hpre : oIso.symm A ⊓ oIso.symm B = H := by
        apply oIso.injective
        rw [oIso.map_inf, oIso.apply_symm_apply, oIso.apply_symm_apply, hAB]
      rcases hirr hpre with hEq | hEq
      · left; rw [← hEq, oIso.apply_symm_apply]
      · right; rw [← hEq, oIso.apply_symm_apply]
    · rintro ⟨hmax, hirr⟩
      refine ⟨fun hm ↦ hmax fun K hHK ↦ ?_, fun A B hAB ↦ ?_⟩
      · simpa only [oIso.apply_symm_apply] using
          oIso.le_iff_le.mpr (hm (oIso.le_symm_apply.mpr hHK))
      · have himg : oIso A ⊓ oIso B = oIso H := by rw [← oIso.map_inf, hAB]
        rcases hirr himg with hEq | hEq
        · left; exact oIso.injective hEq
        · right; exact oIso.injective hEq
  have hsmul : ∀ (g : G) (H : Subgroup G),
      oIso (ConjAct.toConjAct g • H) = ConjAct.toConjAct (e g) • oIso H := fun g H ↦ by
    ext y
    change y ∈ Subgroup.map e.toMonoidHom (ConjAct.toConjAct g • H) ↔
      y ∈ ConjAct.toConjAct (e g) • Subgroup.map e.toMonoidHom H
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
      Subgroup.mem_smul_pointwise_iff_exists, ConjAct.toConjAct_smul]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, by simp [map_mul, map_inv]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨g * x * g⁻¹, ⟨x, hx, rfl⟩, by simp [map_mul, map_inv]⟩
  refine Nat.card_congr <| Equiv.ofBijective
    (Quotient.map' (fun H : {H : Subgroup G // InfIrred H} ↦ ⟨oIso H.1, (h_irred H.1).mp H.2⟩)
      fun a b hab ↦ by
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hab
        refine MulAction.mem_orbit_iff.mpr ⟨ConjAct.toConjAct (e (ConjAct.ofConjAct g)), ?_⟩
        apply Subtype.ext
        have hg' : g • b.1 = a.1 := congrArg Subtype.val hg
        dsimp only [val_conjAct_smul_infIrred]
        have h1 : oIso (g • b.1) = ConjAct.toConjAct (e (ConjAct.ofConjAct g)) • oIso b.1 := by
          simpa only [ConjAct.toConjAct_ofConjAct] using hsmul (ConjAct.ofConjAct g) b.1
        rw [← hg', h1])
    ⟨?_, ?_⟩
  · intro c₁ c₂ h
    obtain ⟨H₁, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨H₂, rfl⟩ := Quotient.exists_rep c₂
    obtain ⟨g', hg'⟩ := MulAction.mem_orbit_iff.mp (Quotient.eq''.mp h)
    refine Quotient.eq''.mpr (MulAction.mem_orbit_iff.mpr
      ⟨ConjAct.toConjAct (e.symm (ConjAct.ofConjAct g')), ?_⟩)
    apply Subtype.ext
    apply oIso.injective
    have hg'' : g' • oIso H₂.1 = oIso H₁.1 := congrArg Subtype.val hg'
    dsimp only [val_conjAct_smul_infIrred]
    rw [hsmul, e.apply_symm_apply, ConjAct.toConjAct_ofConjAct, hg'']
  · intro c'
    obtain ⟨⟨K, hK⟩, rfl⟩ := Quotient.exists_rep c'
    refine ⟨Quotient.mk'' ⟨oIso.symm K, (h_irred (oIso.symm K)).mpr (by simpa using hK)⟩, ?_⟩
    exact congrArg Quotient.mk'' (Subtype.ext (oIso.apply_symm_apply K))

/-- The transfer complexity of a group `G`: the supremum of the cardinalities of minimal
generating sets over all $G$-transfer systems. -/
noncomputable def transferComplexity (G : Type*) [Group G] : ℕ :=
  sSup {n : ℕ | ∃ (T : TransferSystem G) (S : Set (Subgroup G × Subgroup G)),
    T.IsMinimalGeneratingSet S ∧ Nat.card S = n}

/-- Definitional equation for `transferComplexity`. -/
theorem transferComplexity_def (G : Type*) [Group G] : transferComplexity G =
    sSup {n : ℕ | ∃ (T : TransferSystem G) (S : Set (Subgroup G × Subgroup G)),
      T.IsMinimalGeneratingSet S ∧ Nat.card S = n} := rfl

/-- The set of cardinalities of minimal generating sets over all $G$-transfer systems is
nonempty. -/
theorem transferComplexity_set_nonempty (G : Type*) [Group G] [Finite G] :
    {n : ℕ | ∃ (T : TransferSystem G) (S : Set (Subgroup G × Subgroup G)),
      T.IsMinimalGeneratingSet S ∧ Nat.card S = n}.Nonempty :=
  ⟨Nat.card ↥(infIrredTopGeneratingSet G), ⊤, infIrredTopGeneratingSet G,
    isMinimalGeneratingSet_top_infIrredTopGeneratingSet, rfl⟩

/-- The set of cardinalities of minimal generating sets over all $G$-transfer systems is bounded
above. -/
theorem transferComplexity_set_bddAbove (G : Type*) [Group G] [Finite G] :
    BddAbove {n : ℕ | ∃ (T : TransferSystem G) (S : Set (Subgroup G × Subgroup G)),
      T.IsMinimalGeneratingSet S ∧ Nat.card S = n} :=
  ⟨Nat.card (Subgroup G × Subgroup G), fun _ ⟨_, _, _, h⟩ ↦
    h ▸ Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective⟩

/-- Any minimal generating set of any $G$-transfer system has cardinality at most
`transferComplexity G`. -/
theorem le_transferComplexity_of_isMinimalGeneratingSet {G : Type*} [Group G] [Finite G]
    {T : TransferSystem G} {S : Set (Subgroup G × Subgroup G)}
    (hS : T.IsMinimalGeneratingSet S) : Nat.card S ≤ transferComplexity G :=
  le_csSup (transferComplexity_set_bddAbove G) ⟨T, S, hS, rfl⟩

/-- The transfer width of a finite group is at most its transfer complexity. -/
theorem transferWidth_le_transferComplexity (G : Type*) [Group G] [Finite G] :
    transferWidth G ≤ transferComplexity G := by
  rw [transferWidth_eq_of_isMinimalGeneratingSet_top
    (isMinimalGeneratingSet_top_infIrredTopGeneratingSet (G := G))]
  exact le_transferComplexity_of_isMinimalGeneratingSet
    isMinimalGeneratingSet_top_infIrredTopGeneratingSet

end Papers.arxiv_2511_13439
