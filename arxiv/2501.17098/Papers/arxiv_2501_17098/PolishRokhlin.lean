module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Doucha, Dominik Kwietniak, Maciej
   Malicki, Piotr Niemiec, "Automorphism groups of measures on the Cantor space. Part I: Good
   measures and Rokhlin properties", arXiv:2501.17098v1, https://arxiv.org/abs/2501.17098v1, DOI:
   https://doi.org/10.1090/proc/17680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

import PaperLib.SetTheory.Descriptive.SuslinBaire
import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
import Mathlib.Basic.Countable.Defs
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.Sets.Closeds
import TauCeti.Topology.Baire.KuratowskiUlam
import TauCeti.Topology.MetricSpace.Polish.GDelta

/-!
# Rokhlin and Strong Rokhlin Properties in Polish Groups

This module formalizes the topological group definitions and Baire-category criteria from
Sections 1 and 4 of Doucha, Kwietniak, Malicki, and Niemiec (`arXiv:2501.17098`):

1. **Conjugacy classes, Rokhlin property, and strong Rokhlin property**: definitions, invariance
   under topological group isomorphism (`ContinuousMulEquiv`), and equivalence between having both
   the Rokhlin property and a non-meager conjugacy class and having the strong Rokhlin property in
   any Polish group.
2. **Effros–Pettis $G_\delta$ theorem for dense non-meager conjugacy classes**: if a Polish
   topological group `G` has a dense non-meager conjugacy class, that conjugacy class is `Gδ`
   (by Effros's open-mapping argument via Pettis/Baire property for analytic sets together with
   Klee's completeness theorem for right-invariant metrics on quotients by closed subgroups).
3. **Rosendal's criterion** (Ben Yaacov–Melleray–Tsankov, *GAFA* 2017, Proposition 3.2): if for
   every open neighborhood `U` of `1` in a Polish group `G` and every nonempty open `W ⊆ G`, there
   is a nonempty open `V ⊆ W` whose nonempty open subsets can be conjugated into one another by
   elements of `U`, then `G` admits a non-meager conjugacy class.

## Main declarations

- `conjugacyClass`, `HasRokhlinProperty`, `HasStrongRokhlinProperty`
- `ContinuousMulEquiv.hasRokhlinProperty_iff`, `ContinuousMulEquiv.hasStrongRokhlinProperty_iff`
- `isGδ_conjugacyClass_of_not_isMeagre`
- `hasStrongRokhlinProperty_of_hasRokhlinProperty_and_exists_nonmeager`
- `exists_nonmeager_conjugacyClass_of_rosendal`

## Source correspondence

- `paper-arXiv-2025-01-28.tex` (`arXiv:2501.17098`):
  - Section 1 (Notation and terminology): `conjugacyClass`, `HasRokhlinProperty`,
    `HasStrongRokhlinProperty`.
  - Section 4 (`\label{th:CAMImpliesNonMeager}`, `\label{co:Directed&CAMImpliesNonMeager}`):
    `exists_nonmeager_conjugacyClass_of_rosendal`,
    `isGδ_conjugacyClass_of_not_isMeagre`,
    `hasStrongRokhlinProperty_of_hasRokhlinProperty_and_exists_nonmeager`.
-/

@[expose] public section

namespace Papers.arxiv_2501_17098

open Filter Function Set Topology

section RokhlinDefinitions

/-- The conjugacy class `{h * g * h⁻¹ | h : G}` of an element `g` in a group `G`. -/
def conjugacyClass {G : Type*} [Group G] (g : G) : Set G :=
  Set.range (fun h : G ↦ h * g * h⁻¹)

/-- Definitional unfolding of `conjugacyClass`. -/
theorem conjugacyClass_def {G : Type*} [Group G] (g : G) :
    conjugacyClass g = Set.range (fun h : G ↦ h * g * h⁻¹) :=
  rfl

theorem mem_conjugacyClass_self {G : Type*} [Group G] (g : G) : g ∈ conjugacyClass g :=
  ⟨1, by simp⟩

theorem conjugacyClass_eq_of_mem {G : Type*} [Group G] {g x : G} (hx : x ∈ conjugacyClass g) :
    conjugacyClass x = conjugacyClass g := by
  rcases hx with ⟨h, rfl⟩
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k * h, ?_⟩
    simp [mul_assoc]
  · rintro ⟨k, rfl⟩
    refine ⟨k * h⁻¹, ?_⟩
    simp [mul_assoc]

/-- A topological group `G` has the *Rokhlin property* if it admits a dense conjugacy class. -/
def HasRokhlinProperty (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ g : G, Dense (conjugacyClass g)

/-- Definitional unfolding of `HasRokhlinProperty`. -/
theorem hasRokhlinProperty_def (G : Type*) [Group G] [TopologicalSpace G] :
    HasRokhlinProperty G ↔ ∃ g : G, Dense (conjugacyClass g) :=
  Iff.rfl

/-- A topological group `G` has the *strong Rokhlin property* if it admits a dense `Gδ`
conjugacy class. -/
def HasStrongRokhlinProperty (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ g : G, IsGδ (conjugacyClass g) ∧ Dense (conjugacyClass g)

/-- Definitional unfolding of `HasStrongRokhlinProperty`. -/
theorem hasStrongRokhlinProperty_def (G : Type*) [Group G] [TopologicalSpace G] :
    HasStrongRokhlinProperty G ↔ ∃ g : G, IsGδ (conjugacyClass g) ∧ Dense (conjugacyClass g) :=
  Iff.rfl

theorem HasStrongRokhlinProperty.hasRokhlinProperty {G : Type*} [Group G] [TopologicalSpace G]
    (h : HasStrongRokhlinProperty G) : HasRokhlinProperty G :=
  let ⟨g, _, hdense⟩ := h
  ⟨g, hdense⟩

theorem HasStrongRokhlinProperty.exists_mem_residual {G : Type*} [Group G] [TopologicalSpace G]
    (h : HasStrongRokhlinProperty G) : ∃ g : G, conjugacyClass g ∈ residual G :=
  let ⟨g, hgδ, hdense⟩ := h
  ⟨g, residual_of_dense_Gδ hgδ hdense⟩

theorem ContinuousMulEquiv.hasRokhlinProperty_iff {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) :
    HasRokhlinProperty G ↔ HasRokhlinProperty H := by
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩
    refine ⟨e g, ?_⟩
    have himg : conjugacyClass (e g) = e '' conjugacyClass g := by
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨h, rfl⟩
        exact ⟨e.symm h * g * (e.symm h)⁻¹, ⟨e.symm h, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
        exact ⟨e h, by simp⟩
    rw [himg]
    exact e.toHomeomorph.surjective.denseRange.dense_image e.continuous hg
  · rintro ⟨g, hg⟩
    refine ⟨e.symm g, ?_⟩
    have himg : conjugacyClass (e.symm g) = e.symm '' conjugacyClass g := by
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨h, rfl⟩
        exact ⟨e h * g * (e h)⁻¹, ⟨e h, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
        exact ⟨e.symm h, by simp⟩
    rw [himg]
    exact e.symm.toHomeomorph.surjective.denseRange.dense_image e.symm.continuous hg

theorem ContinuousMulEquiv.hasStrongRokhlinProperty_iff {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) :
    HasStrongRokhlinProperty G ↔ HasStrongRokhlinProperty H := by
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hgδ, hgd⟩
    refine ⟨e g, ?_, ?_⟩
    · have himg : conjugacyClass (e g) = e.symm ⁻¹' conjugacyClass g := by
        ext y
        refine ⟨?_, ?_⟩
        · rintro ⟨h, rfl⟩
          exact ⟨e.symm h, by simp⟩
        · rintro ⟨h, hh⟩
          refine ⟨e h, ?_⟩
          have := congrArg e hh
          simpa using this
      rw [himg]
      exact hgδ.preimage e.symm.continuous
    · have himg : conjugacyClass (e g) = e '' conjugacyClass g := by
        ext y
        refine ⟨?_, ?_⟩
        · rintro ⟨h, rfl⟩
          exact ⟨e.symm h * g * (e.symm h)⁻¹, ⟨e.symm h, rfl⟩, by simp⟩
        · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
          exact ⟨e h, by simp⟩
      rw [himg]
      exact e.toHomeomorph.surjective.denseRange.dense_image e.continuous hgd
  · rintro ⟨g, hgδ, hgd⟩
    refine ⟨e.symm g, ?_, ?_⟩
    · have himg : conjugacyClass (e.symm g) = e ⁻¹' conjugacyClass g := by
        ext y
        refine ⟨?_, ?_⟩
        · rintro ⟨h, rfl⟩
          exact ⟨e h, by simp⟩
        · rintro ⟨h, hh⟩
          refine ⟨e.symm h, ?_⟩
          have := congrArg e.symm hh
          simpa using this
      rw [himg]
      exact hgδ.preimage e.continuous
    · have himg : conjugacyClass (e.symm g) = e.symm '' conjugacyClass g := by
        ext y
        refine ⟨?_, ?_⟩
        · rintro ⟨h, rfl⟩
          exact ⟨e h * g * (e h)⁻¹, ⟨e h, rfl⟩, by simp⟩
        · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
          exact ⟨e.symm h, by simp⟩
      rw [himg]
      exact e.symm.toHomeomorph.surjective.denseRange.dense_image e.symm.continuous hgd

end RokhlinDefinitions

section PolishGroupCriteria

/-- Cantor's intersection theorem for nested nonempty closed sets of vanishing diameter in a
completely metrizable space. -/
private lemma nonempty_iInter_of_nested_closed_diam {X : Type*} [TopologicalSpace X]
    (mC : MetricSpace X) (hmC_top : mC.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›)
    (hmC_comp : @CompleteSpace X mC.toUniformSpace) (F : ℕ → Set X)
    (hne : ∀ n : ℕ, (F n).Nonempty) (hclosed : ∀ n : ℕ, IsClosed (F n))
    (hanti : ∀ n : ℕ, F (n + 1) ⊆ F n)
    (hdiam : ∀ n : ℕ, ∀ x ∈ F n, ∀ y ∈ F n, @dist X mC.toDist x y < (1 / 2 : ℝ) ^ (n + 1)) :
    (⋂ n : ℕ, F n).Nonempty := by
  let x : ℕ → X := fun n ↦ (hne n).some
  have hx_mem : ∀ n : ℕ, x n ∈ F n := fun n ↦ (hne n).some_mem
  have hsub : ∀ {m n : ℕ}, m ≤ n → F n ⊆ F m := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact (hanti _).trans ih
  have hcauchy : @CauchySeq X ℕ mC.toUniformSpace _ x := by
    rw [@Metric.cauchySeq_iff X ℕ mC.toPseudoMetricSpace _ _]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hxm : x m ∈ F N := hsub hm (hx_mem m)
    have hxn : x n ∈ F N := hsub hn (hx_mem n)
    have hle : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)
    exact (hdiam N (x m) hxm (x n) hxn).trans (hle.trans_lt hN)
  obtain ⟨l, hl⟩ := @CompleteSpace.complete X mC.toUniformSpace hmC_comp _ hcauchy
  have hl' : Tendsto x atTop (𝓝 l) := by rwa [← hmC_top]
  refine ⟨l, mem_iInter.mpr fun m ↦ (hclosed m).mem_of_tendsto hl' ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  exact hsub hn (hx_mem n)

/-- In a Polish topological group `G`, if a conjugacy class is non-meager, then it is `Gδ`. -/
theorem isGδ_conjugacyClass_of_not_isMeagre {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] {g : G} (hnm : ¬ IsMeagre (conjugacyClass g)) :
    IsGδ (conjugacyClass g) := by
  let Φ : G → G := fun h ↦ h * g * h⁻¹
  have hΦ_cont : Continuous Φ := (continuous_id.mul continuous_const).mul continuous_inv
  have hΦ_range : Set.range Φ = conjugacyClass g := rfl
  -- Step 1 (Effros open-mapping at `1`): for every open neighborhood `W₀` of `1`, `Φ '' W₀`
  -- contains `O ∩ conjugacyClass g` for some open neighborhood `O` of `g`.
  have heffros_one : ∀ W₀ : Set G, IsOpen W₀ → (1 : G) ∈ W₀ →
      ∃ O : Set G, IsOpen O ∧ g ∈ O ∧ O ∩ conjugacyClass g ⊆ Φ '' W₀ := by
    intro W₀ hW₀o h1W₀
    -- Step 1a: Cover `G` by countably many open sets from a countable basis to fix a center `k₀`
    obtain ⟨B_bas, hB_cnt, -, hB_bas⟩ := TopologicalSpace.exists_countable_basis G
    let Bpos : Set (Set G) := { U ∈ B_bas | U.Nonempty }
    have hBpos_cnt : Bpos.Countable := hB_cnt.mono fun _ h ↦ h.1
    have hC_covB : conjugacyClass g = ⋃ U ∈ Bpos, Φ '' U := by
      rw [← hΦ_range, ← Set.image_iUnion₂]
      have huniv : (⋃ U ∈ Bpos, U) = Set.univ := by
        ext y
        simp only [mem_iUnion, mem_univ, iff_true]
        obtain ⟨U, ⟨hUB, hyU⟩, _⟩ :=
          hB_bas.nhds_hasBasis.mem_iff.mp (Filter.univ_mem : Set.univ ∈ 𝓝 y)
        exact ⟨U, ⟨hUB, ⟨y, hyU⟩⟩, hyU⟩
      rw [huniv, Set.image_univ]
    have hex_L₀ : ∃ U ∈ Bpos, ¬ IsMeagre (Φ '' U) := by
      by_contra hall
      push Not at hall
      have : Countable Bpos := hBpos_cnt.to_subtype
      have hmg_sub : IsMeagre (⋃ U : Bpos, Φ '' U.1) := isMeagre_iUnion fun U : Bpos ↦ hall U.1 U.2
      have hmg : IsMeagre (⋃ U ∈ Bpos, Φ '' U) := by
        convert hmg_sub using 1
        ext z
        simp
      rw [← hC_covB] at hmg
      exact hnm hmg
    obtain ⟨L₀, hL₀B, hL₀_nm⟩ := hex_L₀
    have hL₀o : IsOpen L₀ := hB_bas.isOpen hL₀B.1
    -- Step 1b: Cover `G` by countably many left translates `k * V₀` of an open neighborhood `V₀`
    -- of `1` with `a⁻¹ * b * c ∈ W₀` for all `a, b, c ∈ V₀`, fix `k₀` so `Φ '' (L₀ ∩ k₀ * V₀)`
    -- is non-meager, and then pick `V` around `1` with `k₀⁻¹ * V⁻¹ * k₀ ⊆ V₀`.
    have hcont3 : Continuous (fun p : (G × G) × G ↦ p.1.1⁻¹ * p.1.2 * p.2) :=
      (continuous_fst.fst.inv.mul continuous_fst.snd).mul continuous_snd
    have hnhds3 : (((1 : G), (1 : G)), (1 : G)) ∈
        (fun p : (G × G) × G ↦ p.1.1⁻¹ * p.1.2 * p.2) ⁻¹' W₀ := by
      simpa using h1W₀
    obtain ⟨U₁₂, V₀₃, hU₁₂o, hV₀₃o, h1U₁₂, h1V₀₃, hsub3⟩ :=
      isOpen_prod_iff.mp
        (hW₀o.preimage (f := fun p : (G × G) × G ↦ p.1.1⁻¹ * p.1.2 * p.2) hcont3)
        (1, 1) 1 hnhds3
    obtain ⟨V₀₁, V₀₂, hV₀₁o, hV₀₂o, h1V₀₁, h1V₀₂, hsub12⟩ := isOpen_prod_iff.mp hU₁₂o 1 1 h1U₁₂
    let V₀ : Set G := (V₀₁ ∩ V₀₂) ∩ V₀₃
    have hV₀o : IsOpen V₀ := (hV₀₁o.inter hV₀₂o).inter hV₀₃o
    have h1V₀ : (1 : G) ∈ V₀ := ⟨⟨h1V₀₁, h1V₀₂⟩, h1V₀₃⟩
    have hV₀₃_mem : ∀ a ∈ V₀, ∀ b ∈ V₀, ∀ c ∈ V₀, a⁻¹ * b * c ∈ W₀ := by
      intro a ha b hb c hc
      exact hsub3 (mk_mem_prod (hsub12 (mk_mem_prod ha.1.1 hb.1.2)) hc.2)
    have hcov_V₀ : (⋃ k : G, (fun y : G ↦ k⁻¹ * y) ⁻¹' V₀) = Set.univ := by
      ext y
      simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
      exact ⟨y, by simpa using h1V₀⟩
    obtain ⟨s, hs_cnt, hs_cov⟩ :=
      TopologicalSpace.isOpen_iUnion_countable (fun k : G ↦ (fun y : G ↦ k⁻¹ * y) ⁻¹' V₀)
        (fun k ↦ hV₀o.preimage (continuous_const.mul continuous_id))
    rw [hcov_V₀] at hs_cov
    have hL₀_cov : Φ '' L₀ = ⋃ k ∈ s, Φ '' (L₀ ∩ (fun y : G ↦ k⁻¹ * y) ⁻¹' V₀) := by
      ext z
      simp only [mem_image, mem_iUnion, mem_inter_iff, mem_preimage, exists_prop]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hyL₀, rfl⟩
        have hy_univ : y ∈ (Set.univ : Set G) := mem_univ y
        rw [← hs_cov] at hy_univ
        simp only [mem_iUnion, mem_preimage] at hy_univ
        obtain ⟨k, hks, hyV₀⟩ := hy_univ
        exact ⟨k, hks, y, ⟨hyL₀, hyV₀⟩, rfl⟩
      · rintro ⟨k, _, y, ⟨hyL₀, _⟩, rfl⟩
        exact ⟨y, hyL₀, rfl⟩
    have hex_k₀ : ∃ k ∈ s, ¬ IsMeagre (Φ '' (L₀ ∩ (fun y : G ↦ k⁻¹ * y) ⁻¹' V₀)) := by
      by_contra hall
      push Not at hall
      have : Countable s := hs_cnt.to_subtype
      have hmg_sub : IsMeagre (⋃ k : s, Φ '' (L₀ ∩ (fun y : G ↦ k.1⁻¹ * y) ⁻¹' V₀)) :=
        isMeagre_iUnion fun k : s ↦ hall k.1 k.2
      have hmg : IsMeagre (⋃ k ∈ s, Φ '' (L₀ ∩ (fun y : G ↦ k⁻¹ * y) ⁻¹' V₀)) := by
        convert hmg_sub using 1
        ext z
        simp
      rw [← hL₀_cov] at hmg
      exact hL₀_nm hmg
    obtain ⟨k₀, _, hA_nm⟩ := hex_k₀
    let L : Set G := L₀ ∩ (fun y : G ↦ k₀⁻¹ * y) ⁻¹' V₀
    have hLo : IsOpen L := hL₀o.inter (hV₀o.preimage (continuous_const.mul continuous_id))
    have : PolishSpace L := hLo.polishSpace
    let ΦL : L → G := fun y ↦ Φ y.1
    have hΦL_cont : Continuous ΦL := hΦ_cont.comp continuous_subtype_val
    have hA_eq : Φ '' L = Set.range ΦL := by ext z; simp [ΦL]
    have hA_ana : MeasureTheory.AnalyticSet (Φ '' L) := by
      rw [hA_eq]; exact MeasureTheory.analyticSet_range_of_polishSpace hΦL_cont
    obtain ⟨O₁, hO₁o, hres⟩ := hA_ana.baireMeasurableSet.residualEq_isOpen
    have hO₁ne : O₁.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      have hA_mg : IsMeagre (Φ '' L) := by
        refine hres.mono fun x hx ↦ ?_
        by_contra hxm
        simp [hxm] at hx
      exact hA_nm hA_mg
    -- Now `k₀` is fixed; choose open `V` around `1` with `k₀⁻¹ * V⁻¹ * k₀ ⊆ V₀`
    let V : Set G := (fun v : G ↦ k₀⁻¹ * v⁻¹ * k₀) ⁻¹' V₀
    have hVo : IsOpen V :=
      hV₀o.preimage ((continuous_const.mul continuous_inv).mul continuous_const)
    have h1V : (1 : G) ∈ V := by simpa [V] using h1V₀
    -- Every `y ∈ O₁ ∩ conjugacyClass g` lies in `Φ '' { z | ∃ v ∈ V, ∃ x ∈ L, z = v⁻¹ * x }`
    have hO₁_sub : O₁ ∩ conjugacyClass g ⊆
        Φ '' { z : G | ∃ v ∈ V, ∃ x ∈ L, z = v⁻¹ * x } := by
      rintro y ⟨hyO₁, m, rfl⟩
      let V' : Set G := V ∩ (fun v : G ↦ v * (Φ m) * v⁻¹) ⁻¹' O₁
      have hV'o : IsOpen V' :=
        hVo.inter (hO₁o.preimage ((continuous_id.mul continuous_const).mul continuous_inv))
      have h1V' : (1 : G) ∈ V' := ⟨h1V, by simpa [Φ] using hyO₁⟩
      have hcov_V' : (⋃ h : G, (fun x : G ↦ h⁻¹ * x) ⁻¹' V') = Set.univ := by
        ext x
        simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
        exact ⟨x, by simpa using h1V'⟩
      obtain ⟨t, ht_cnt, ht_cov⟩ :=
        TopologicalSpace.isOpen_iUnion_countable (fun h : G ↦ (fun x : G ↦ h⁻¹ * x) ⁻¹' V')
          (fun h ↦ hV'o.preimage (continuous_const.mul continuous_id))
      rw [hcov_V'] at ht_cov
      have hC_cov' : conjugacyClass g =
          ⋃ h ∈ t, (fun x : G ↦ h * x * h⁻¹) '' ((fun v : G ↦ v * (Φ m) * v⁻¹) '' V') := by
        ext z
        simp only [conjugacyClass, mem_iUnion, mem_image, exists_prop]
        refine ⟨?_, ?_⟩
        · rintro ⟨k, rfl⟩
          have hk_mem : k * m⁻¹ ∈ (Set.univ : Set G) := mem_univ _
          rw [← ht_cov] at hk_mem
          simp only [mem_iUnion, mem_preimage] at hk_mem
          obtain ⟨h, hht, hv'⟩ := hk_mem
          refine ⟨h, hht, (h⁻¹ * (k * m⁻¹)) * (Φ m) * (h⁻¹ * (k * m⁻¹))⁻¹,
            ⟨h⁻¹ * (k * m⁻¹), hv', rfl⟩, ?_⟩
          dsimp only [Φ]
          simp [mul_assoc]
        · rintro ⟨h, _, _, ⟨v', _, rfl⟩, rfl⟩
          refine ⟨h * v' * m, ?_⟩
          dsimp only [Φ]
          simp [mul_assoc]
      have hex_nm' : ∃ h ∈ t,
          ¬ IsMeagre ((fun x : G ↦ h * x * h⁻¹) '' ((fun v : G ↦ v * (Φ m) * v⁻¹) '' V')) := by
        by_contra hall
        push Not at hall
        have : Countable t := ht_cnt.to_subtype
        have hmg_sub : IsMeagre
            (⋃ h : t, (fun x : G ↦ h.1 * x * h.1⁻¹) '' ((fun v : G ↦ v * (Φ m) * v⁻¹) '' V')) :=
          isMeagre_iUnion fun h : t ↦ hall h.1 h.2
        have hmg : IsMeagre
            (⋃ h ∈ t, (fun x : G ↦ h * x * h⁻¹) '' ((fun v : G ↦ v * (Φ m) * v⁻¹) '' V')) := by
          convert hmg_sub using 1
          ext z
          simp
        rw [← hC_cov'] at hmg
        exact hnm hmg
      obtain ⟨h₁, _, hh₁_nm⟩ := hex_nm'
      let T₁ : G ≃ₜ G :=
        { toFun := fun x ↦ h₁ * x * h₁⁻¹
          invFun := fun x ↦ h₁⁻¹ * x * h₁
          left_inv := fun x ↦ by simp [mul_assoc]
          right_inv := fun x ↦ by simp [mul_assoc]
          continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
          continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
      have hV'm_nm : ¬ IsMeagre ((fun v : G ↦ v * (Φ m) * v⁻¹) '' V') := by
        intro hmg
        have heq : (fun x : G ↦ h₁ * x * h₁⁻¹) '' ((fun v : G ↦ v * (Φ m) * v⁻¹) '' V') =
            T₁.symm ⁻¹' ((fun v : G ↦ v * (Φ m) * v⁻¹) '' V') := by
          ext z
          refine ⟨?_, fun hz ↦ ⟨T₁.symm z, hz, T₁.apply_symm_apply z⟩⟩
          rintro ⟨u, hu, rfl⟩
          simpa [T₁, mul_assoc] using hu
        rw [heq] at hh₁_nm
        exact hh₁_nm (hmg.preimage_of_isOpenMap T₁.symm.continuous T₁.symm.isOpenMap)
      have hmeet : (((fun v : G ↦ v * (Φ m) * v⁻¹) '' V') ∩ (Φ '' L)).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        refine hV'm_nm (hres.mono fun z heq hz1 ↦ ?_)
        refine Exists.elim hz1 fun v' hv' ↦ ?_
        have hzO₁ : z ∈ O₁ := hv'.2 ▸ hv'.1.2
        have hzL : z ∈ Φ '' L := heq.mpr hzO₁
        have : z ∈ ((fun v : G ↦ v * (Φ m) * v⁻¹) '' V') ∩ (Φ '' L) :=
          ⟨⟨v', hv'.1, hv'.2⟩, hzL⟩
        rw [hemp] at this
        exact this
      obtain ⟨_, ⟨v', hv'V', hv'eq⟩, ⟨x, hxL, hx_eq⟩⟩ := hmeet
      have hconj_eq : v' * (Φ m) * v'⁻¹ = Φ x := hv'eq.trans hx_eq.symm
      refine ⟨v'⁻¹ * x, ⟨v', hv'V'.1, x, hxL, rfl⟩, ?_⟩
      dsimp only [Φ] at hconj_eq ⊢
      calc
        (v'⁻¹ * x) * g * (v'⁻¹ * x)⁻¹ = v'⁻¹ * (x * g * x⁻¹) * v' := by simp [mul_assoc]
        _ = v'⁻¹ * (v' * (m * g * m⁻¹) * v'⁻¹) * v' := by rw [← hconj_eq]
        _ = m * g * m⁻¹ := by simp [mul_assoc]
    -- Pick a point `Φ x₀` in `O₁ ∩ Φ '' L` to shift `O₁` to an open neighborhood `O` of `g`
    have hO₁L_ne : (O₁ ∩ Φ '' L).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      refine (not_isMeagre_of_isOpen hO₁o hO₁ne) (hres.mono fun u hu huO₁ ↦ ?_)
      have : u ∈ O₁ ∩ Φ '' L := ⟨huO₁, hu.mpr huO₁⟩
      rw [hemp] at this
      exact this
    obtain ⟨_, hy₀O₁, ⟨x₀, hx₀L, rfl⟩⟩ := hO₁L_ne
    let O : Set G := (fun z : G ↦ x₀ * z * x₀⁻¹) ⁻¹' O₁
    have hOo : IsOpen O := hO₁o.preimage ((continuous_const.mul continuous_id).mul continuous_const)
    have hgO : g ∈ O := by simpa [O, Φ] using hy₀O₁
    refine ⟨O, hOo, hgO, ?_⟩
    rintro z ⟨hzO, m, rfl⟩
    have hbz : x₀ * (Φ m) * x₀⁻¹ ∈ O₁ ∩ conjugacyClass g :=
      ⟨hzO, ⟨x₀ * m, by dsimp only [Φ]; simp [mul_assoc]⟩⟩
    obtain ⟨u, ⟨v', hv'V, x, hxL, rfl⟩, hu_eq⟩ := hO₁_sub hbz
    refine ⟨x₀⁻¹ * (v'⁻¹ * x), ?_, ?_⟩
    · have hcalc : x₀⁻¹ * (v'⁻¹ * x) = (k₀⁻¹ * x₀)⁻¹ * (k₀⁻¹ * v'⁻¹ * k₀) * (k₀⁻¹ * x) := by
        simp [mul_assoc]
      rw [hcalc]
      exact hV₀₃_mem (k₀⁻¹ * x₀) hx₀L.2 (k₀⁻¹ * v'⁻¹ * k₀) hv'V (k₀⁻¹ * x) hxL.2
    · dsimp only [Φ] at hu_eq ⊢
      calc
        (x₀⁻¹ * (v'⁻¹ * x)) * g * (x₀⁻¹ * (v'⁻¹ * x))⁻¹ =
            x₀⁻¹ * ((v'⁻¹ * x) * g * (v'⁻¹ * x)⁻¹) * x₀ := by simp [mul_assoc]
        _ = x₀⁻¹ * (x₀ * (m * g * m⁻¹) * x₀⁻¹) * x₀ := by rw [hu_eq]
        _ = m * g * m⁻¹ := by simp [mul_assoc]
  -- Step 2: `conjugacyClass g` is homeomorphic to `G ⧸ Z`, where `Z` is the centralizer of `g`
  let Z : Subgroup G :=
    { carrier := { z : G | z * g * z⁻¹ = g }
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        calc
          (a * b) * g * (a * b)⁻¹ = a * (b * g * b⁻¹) * a⁻¹ := by simp [mul_assoc]
          _ = a * g * a⁻¹ := by rw [hb]
          _ = g := ha
      inv_mem' := fun {a} ha ↦ by
        calc
          a⁻¹ * g * (a⁻¹)⁻¹ = a⁻¹ * (a * g * a⁻¹) * a := by rw [ha]; simp
          _ = g := by simp [mul_assoc] }
  let Q := G ⧸ Z
  let topQ : TopologicalSpace Q := inferInstance
  have : SecondCountableTopology Q := QuotientGroup.instSecondCountableTopology Z
  have hΦ_well : ∀ a b : G, QuotientGroup.leftRel Z a b →
      (⟨Φ a, a, rfl⟩ : conjugacyClass g) = ⟨Φ b, b, rfl⟩ := by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    ext
    have hcalc : b = a * (a⁻¹ * b) := by simp
    calc
      Φ a = a * g * a⁻¹ := rfl
      _ = a * ((a⁻¹ * b) * g * (a⁻¹ * b)⁻¹) * a⁻¹ := by rw [hab]
      _ = (a * (a⁻¹ * b)) * g * (a * (a⁻¹ * b))⁻¹ := by simp [mul_assoc]
      _ = Φ b := by rw [← hcalc]
  let ψ_fun : Q → conjugacyClass g :=
    Quotient.lift (fun a : G ↦ (⟨Φ a, a, rfl⟩ : conjugacyClass g)) hΦ_well
  have hψ_cont : Continuous ψ_fun :=
    Continuous.quotient_lift (hΦ_cont.subtype_mk fun a ↦ ⟨a, rfl⟩) hΦ_well
  have hψ_bij : Function.Bijective ψ_fun := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun ⟨_, m, rfl⟩ ↦ ⟨QuotientGroup.mk m, rfl⟩⟩
    refine Quotient.inductionOn₂' q₁ q₂ (fun a b hab ↦ ?_) hq
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    have h1 : a * g * a⁻¹ = b * g * b⁻¹ := congrArg Subtype.val hab
    calc
      (a⁻¹ * b) * g * (a⁻¹ * b)⁻¹ = a⁻¹ * (b * g * b⁻¹) * a := by simp [mul_assoc]
      _ = a⁻¹ * (a * g * a⁻¹) * a := by rw [← h1]
      _ = g := by simp [mul_assoc]
  have hψ_open : IsOpenMap ψ_fun := by
    intro U hUo
    rw [isOpen_induced_iff]
    let Vpre : Set G := QuotientGroup.mk ⁻¹' U
    have hVpre_o : IsOpen Vpre := hUo.preimage QuotientGroup.continuous_mk
    have hloc : ∀ a ∈ Vpre, ∃ O : Set G, IsOpen O ∧ Φ a ∈ O ∧ O ∩ conjugacyClass g ⊆ Φ '' Vpre := by
      intro a ha
      let W : Set G := (fun x : G ↦ a * x) ⁻¹' Vpre
      have hWo : IsOpen W := hVpre_o.preimage (continuous_const.mul continuous_id)
      have h1W : (1 : G) ∈ W := by simpa [W] using ha
      obtain ⟨O₀, hO₀o, hgO₀, hO₀_sub⟩ := heffros_one W hWo h1W
      let O : Set G := (fun x : G ↦ a⁻¹ * x * a) ⁻¹' O₀
      refine ⟨O, hO₀o.preimage ((continuous_const.mul continuous_id).mul continuous_const),
        by simpa [O, Φ, mul_assoc] using hgO₀, ?_⟩
      rintro z ⟨hzO, m, rfl⟩
      obtain ⟨w, hwW, hwΦ⟩ := hO₀_sub ⟨hzO, ⟨a⁻¹ * m, by simp [mul_assoc]⟩⟩
      refine ⟨a * w, hwW, ?_⟩
      have hcalc : Φ (a * w) = a * (Φ w) * a⁻¹ := by simp [Φ, mul_assoc]
      rw [hcalc, hwΦ]
      simp [mul_assoc]
    classical
    let O' : G → Set G := fun a ↦ if ha : a ∈ Vpre then Classical.choose (hloc a ha) else ∅
    have hO'_open : ∀ a ∈ Vpre, IsOpen (O' a) := fun a ha ↦ by
      simp only [O', ha, ↓reduceDIte]; exact (Classical.choose_spec (hloc a ha)).1
    have hΦaO' : ∀ a ∈ Vpre, Φ a ∈ O' a := fun a ha ↦ by
      simp only [O', ha, ↓reduceDIte]; exact (Classical.choose_spec (hloc a ha)).2.1
    have hO'_sub : ∀ a ∈ Vpre, O' a ∩ conjugacyClass g ⊆ Φ '' Vpre := fun a ha ↦ by
      simp only [O', ha, ↓reduceDIte]; exact (Classical.choose_spec (hloc a ha)).2.2
    refine ⟨⋃ a ∈ Vpre, O' a, isOpen_biUnion hO'_open, ?_⟩
    ext ⟨z, hzC⟩
    simp only [mem_preimage, mem_iUnion, exists_prop, mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, haV, hzO⟩
      obtain ⟨w, hwV, rfl⟩ := hO'_sub a haV ⟨hzO, hzC⟩
      exact ⟨QuotientGroup.mk w, hwV, rfl⟩
    · rintro ⟨q, hqU, hqz⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
      have haV : a ∈ Vpre := hqU
      have hza : z = Φ a := (congrArg Subtype.val hqz).symm
      rw [hza]
      exact ⟨a, haV, hΦaO' a haV⟩
  let e_bij : Q ≃ conjugacyClass g := Equiv.ofBijective ψ_fun hψ_bij
  let ψ : Q ≃ₜ conjugacyClass g :=
    { toEquiv := e_bij
      continuous_toFun := hψ_cont
      continuous_invFun := continuous_def.mpr fun U hUo ↦ by
        have heq : e_bij.invFun ⁻¹' U = ψ_fun '' U := by
          ext y
          refine ⟨fun hy ↦ ⟨e_bij.symm y, hy, e_bij.apply_symm_apply y⟩, ?_⟩
          rintro ⟨q, hqU, rfl⟩
          change e_bij.symm (e_bij q) ∈ U
          rwa [e_bij.symm_apply_apply]
        rw [heq]
        exact hψ_open U hUo }
  have : T2Space Q := ψ.symm.t2Space
  -- Step 3: `Q = G ⧸ Z` is completely metrizable via a right-invariant metric + Klee's lemma
  obtain ⟨mR, hmR_top, hmR_inv⟩ :=
    TopologicalGroup.exists_rightInvariant_metricSpace_toTopologicalSpace (G := G)
  let dR : G → G → ℝ := @dist G mR.toDist
  have hdR_nonneg : ∀ x y : G, 0 ≤ dR x y := @dist_nonneg G mR.toPseudoMetricSpace
  have hdR_comm : ∀ x y : G, dR x y = dR y x := @dist_comm G mR.toPseudoMetricSpace
  have hdR_tri : ∀ x y z : G, dR x z ≤ dR x y + dR y z := @dist_triangle G mR.toPseudoMetricSpace
  let dQ_raw (x y : G) : ℝ := sInf (Set.range fun z : Z ↦ dR x (y * z.1))
  have hdQ_bdd : ∀ x y : G, BddBelow (Set.range fun z : Z ↦ dR x (y * z.1)) :=
    fun x y ↦ ⟨0, by rintro _ ⟨z, rfl⟩; exact hdR_nonneg _ _⟩
  have hdQ_nonneg : ∀ x y : G, 0 ≤ dQ_raw x y :=
    fun x y ↦ le_csInf (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hdR_nonneg _ _)
  have hdQ_le : ∀ (x y : G) (z : Z), dQ_raw x y ≤ dR x (y * z.1) :=
    fun x y z ↦ csInf_le (hdQ_bdd x y) ⟨z, rfl⟩
  have hdQ_wd : ∀ a₁ b₁ a₂ b₂ : G,
      QuotientGroup.leftRel Z a₁ a₂ → QuotientGroup.leftRel Z b₁ b₂ →
        dQ_raw a₁ b₁ = dQ_raw a₂ b₂ := by
    intro a₁ b₁ a₂ b₂ ha hb
    rw [QuotientGroup.leftRel_apply] at ha hb
    let za : Z := ⟨a₁⁻¹ * a₂, ha⟩
    let zb : Z := ⟨b₁⁻¹ * b₂, hb⟩
    have ha_eq : a₂ = a₁ * za.1 := by simp [za]
    have hb_eq : b₂ = b₁ * zb.1 := by simp [zb]
    have hrng : (Set.range fun z : Z ↦ dR a₂ (b₂ * z.1)) =
        (Set.range fun z : Z ↦ dR a₁ (b₁ * z.1)) := by
      ext r
      refine ⟨?_, ?_⟩
      · rintro ⟨z, rfl⟩
        refine ⟨zb * z * za⁻¹, ?_⟩
        dsimp only
        symm
        calc
          dR a₂ (b₂ * z.1) = dR (a₁ * za.1) ((b₁ * (zb.1 * z.1 * za.1⁻¹)) * za.1) := by
            rw [ha_eq, hb_eq]; simp [mul_assoc]
          _ = dR a₁ (b₁ * (zb * z * za⁻¹).1) := hmR_inv _ _ _
      · rintro ⟨z, rfl⟩
        refine ⟨zb⁻¹ * z * za, ?_⟩
        dsimp only
        symm
        calc
          dR a₁ (b₁ * z.1) = dR (a₁ * za.1) ((b₁ * z.1) * za.1) := (hmR_inv _ _ _).symm
          _ = dR a₂ (b₂ * (zb⁻¹ * z * za).1) := by
            rw [ha_eq, hb_eq]; simp [mul_assoc]
    simp only [dQ_raw, hrng]
  let dQ : Q → Q → ℝ := Quotient.lift₂ dQ_raw hdQ_wd
  have hdQ_self : ∀ q : Q, dQ q q = 0 := by
    refine Quotient.ind' fun x ↦ le_antisymm ?_ (hdQ_nonneg x x)
    have h0 : dQ_raw x x ≤ dR x (x * (1 : Z).1) := hdQ_le x x 1
    have h0' : dQ_raw x x ≤ 0 := by simpa [dR, @dist_self G mR.toPseudoMetricSpace] using h0
    exact h0'
  have hdQ_comm : ∀ q₁ q₂ : Q, dQ q₁ q₂ = dQ q₂ q₁ := by
    intro q₁ q₂
    refine Quotient.inductionOn₂' q₁ q₂ fun x y ↦ ?_
    have hrng : (Set.range fun z : Z ↦ dR x (y * z.1)) =
        (Set.range fun z : Z ↦ dR y (x * z.1)) := by
      ext r
      refine ⟨?_, ?_⟩
      · rintro ⟨z, rfl⟩
        refine ⟨z⁻¹, ?_⟩
        dsimp only
        symm
        calc
          dR x (y * z.1) = dR (x * z.1⁻¹) (y * z.1 * z.1⁻¹) := (hmR_inv _ _ _).symm
          _ = dR y (x * (z⁻¹).1) := by rw [hdR_comm]; simp [mul_assoc]
      · rintro ⟨z, rfl⟩
        refine ⟨z⁻¹, ?_⟩
        dsimp only
        symm
        calc
          dR y (x * z.1) = dR (y * z.1⁻¹) (x * z.1 * z.1⁻¹) := (hmR_inv _ _ _).symm
          _ = dR x (y * (z⁻¹).1) := by rw [hdR_comm]; simp [mul_assoc]
    simp only [dQ, Quotient.lift₂_mk, dQ_raw, hrng]
  have hdQ_tri : ∀ q₁ q₂ q₃ : Q, dQ q₁ q₃ ≤ dQ q₁ q₂ + dQ q₂ q₃ := by
    intro q₁ q₂ q₃
    refine Quotient.inductionOn₃' q₁ q₂ q₃ fun x y w ↦ ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨z₁, rfl⟩, hz₁⟩ :=
      exists_lt_of_csInf_lt (Set.range_nonempty _) (lt_add_of_pos_right (dQ_raw x y) (half_pos hε))
    obtain ⟨_, ⟨z₂, rfl⟩, hz₂⟩ :=
      exists_lt_of_csInf_lt (Set.range_nonempty _) (lt_add_of_pos_right (dQ_raw y w) (half_pos hε))
    have hle : dQ_raw x w ≤ dR x (w * (z₂ * z₁).1) := hdQ_le x w (z₂ * z₁)
    have htri' : dR x (w * (z₂ * z₁).1) ≤ dR x (y * z₁.1) + dR y (w * z₂.1) := by
      calc
        dR x (w * (z₂ * z₁).1) ≤ dR x (y * z₁.1) + dR (y * z₁.1) ((w * z₂.1) * z₁.1) := by
          simpa [mul_assoc] using hdR_tri x (y * z₁.1) ((w * z₂.1) * z₁.1)
        _ = dR x (y * z₁.1) + dR y (w * z₂.1) := by
          congr 1
          exact hmR_inv y (w * z₂.1) z₁.1
    change dQ_raw x w ≤ dQ_raw x y + dQ_raw y w + ε
    linarith
  let pmQ : PseudoMetricSpace Q :=
    { dist := dQ
      dist_self := hdQ_self
      dist_comm := hdQ_comm
      dist_triangle := hdQ_tri
      edist_dist := fun _ _ ↦ rfl }
  have hpmQ_top : pmQ.toUniformSpace.toTopologicalSpace = topQ := by
    ext U
    rw [isOpen_coinduced, @Metric.isOpen_iff Q pmQ]
    refine ⟨fun hU ↦ ?_, fun hUo q hq ↦ ?_⟩
    · rw [← hmR_top, @Metric.isOpen_iff G mR.toPseudoMetricSpace]
      intro x hx
      obtain ⟨r, hr_pos, hr_sub⟩ := hU (QuotientGroup.mk x) hx
      refine ⟨r, hr_pos, fun y hy ↦ ?_⟩
      apply hr_sub
      rw [@Metric.mem_ball Q pmQ]
      calc
        dQ (QuotientGroup.mk y) (QuotientGroup.mk x) ≤ dR y (x * (1 : Z).1) := hdQ_le y x 1
        _ = dR y x := by simp
        _ < r := hy
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← hmR_top, @Metric.isOpen_iff G mR.toPseudoMetricSpace] at hUo
      obtain ⟨r, hr_pos, hr_sub⟩ := hUo x hq
      refine ⟨r, hr_pos, ?_⟩
      refine Quotient.ind' fun y hy ↦ ?_
      rw [@Metric.mem_ball Q pmQ] at hy
      obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hy
      have hz' : dR y (x * z.1) < r := hz
      have hz_inv : dR (y * z.1⁻¹) x < r := by
        have h1 : dR (y * z.1⁻¹) x = dR y (x * z.1) := by
          simpa [mul_assoc] using (hmR_inv (y * z.1⁻¹) x z.1).symm
        exact h1.trans_lt hz'
      have hyz_mem : y * z.1⁻¹ ∈ QuotientGroup.mk ⁻¹' U := hr_sub hz_inv
      have hrel : QuotientGroup.mk (y * z.1⁻¹) = (QuotientGroup.mk y : Q) := by
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        simp [z.2]
      change QuotientGroup.mk y ∈ U
      rwa [← hrel]
  have hQ_cm : @TopologicalSpace.IsCompletelyMetrizableSpace Q topQ := by
    classical
    obtain ⟨mC, hmC_top, hmC_comp⟩ :=
      TopologicalSpace.IsCompletelyMetrizableSpace.complete (X := G)
    let dC : G → G → ℝ := @dist G mC.toDist
    have hQ_t0_pm : @T0Space Q pmQ.toUniformSpace.toTopologicalSpace := by
      rw [hpmQ_top]; infer_instance
    let mQ0 : MetricSpace Q := @MetricSpace.ofT0PseudoMetricSpace Q pmQ hQ_t0_pm
    have hmQ0_top : mQ0.toUniformSpace.toTopologicalSpace = topQ := hpmQ_top
    let uQ : UniformSpace Q := mQ0.toUniformSpace
    let tQ : TopologicalSpace Q := uQ.toTopologicalSpace
    let Qhat := @UniformSpace.Completion Q uQ
    let uQhat : UniformSpace Qhat := @UniformSpace.Completion.uniformSpace Q uQ
    let tQhat : TopologicalSpace Qhat := uQhat.toTopologicalSpace
    let coeQ : Q → Qhat := @UniformSpace.Completion.coe' Q uQ
    have hcoeQ_uind : @IsUniformInducing Q Qhat uQ uQhat coeQ :=
      @UniformSpace.Completion.isUniformInducing_coe Q uQ
    have hcoeQ_ind : @IsInducing Q Qhat tQ tQhat coeQ :=
      hcoeQ_uind.isInducing
    have hcoeQ_dense : @DenseRange Qhat tQhat Q coeQ :=
      @UniformSpace.Completion.denseRange_coe Q uQ
    let mQhat : MetricSpace Qhat :=
      @UniformSpace.Completion.instMetricSpace Q mQ0.toPseudoMetricSpace
    let pmQhat : PseudoMetricSpace Qhat := mQhat.toPseudoMetricSpace
    have hT0Qhat : @T0Space Qhat tQhat :=
      (inferInstance : @T0Space Qhat mQhat.toUniformSpace.toTopologicalSpace)
    have hQhat_cm : @TopologicalSpace.IsCompletelyMetrizableSpace Qhat tQhat :=
      @TopologicalSpace.IsCompletelyMetrizableSpace_of_isCompletelyPseudoMetrizableSpace Qhat tQhat
        ⟨pmQhat, rfl, @UniformSpace.Completion.completeSpace Q uQ⟩ hT0Qhat
    -- Open ball exhaustion of open sets in `Qhat`
    let shrinkO (O : Set Qhat) (j : ℕ) : Set Qhat :=
      ⋃ (w : Qhat) (_ : @Metric.closedBall Qhat pmQhat w (2 * (1 / 2 : ℝ) ^ (j + 1)) ⊆ O),
        @Metric.ball Qhat pmQhat w ((1 / 2 : ℝ) ^ (j + 1))
    have hshrinkO_open : ∀ (O : Set Qhat) (j : ℕ), @IsOpen Qhat tQhat (shrinkO O j) := fun _ _ ↦
      @isOpen_iUnion Qhat Qhat tQhat _ fun _ ↦
        @isOpen_iUnion Qhat _ tQhat _ fun _ ↦ @Metric.isOpen_ball Qhat pmQhat _ _
    have hshrinkO_cl : ∀ (O : Set Qhat) (j : ℕ), @closure Qhat tQhat (shrinkO O j) ⊆ O := by
      intro O j z hz
      rw [@Metric.mem_closure_iff Qhat pmQhat] at hz
      obtain ⟨z', hz', hzz'⟩ := hz ((1 / 2 : ℝ) ^ (j + 1)) (by positivity)
      simp only [shrinkO, mem_iUnion, exists_prop, @Metric.mem_ball Qhat pmQhat] at hz'
      obtain ⟨w, hwO, hz'w⟩ := hz'
      apply hwO
      rw [@Metric.mem_closedBall Qhat pmQhat]
      have htri := @dist_triangle Qhat pmQhat z z' w
      linarith
    have hshrinkO_union : ∀ (O : Set Qhat), @IsOpen Qhat tQhat O → (⋃ j : ℕ, shrinkO O j) = O := by
      intro O hOo
      ext z
      simp only [mem_iUnion, shrinkO, exists_prop, @Metric.mem_ball Qhat pmQhat]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, w, hwO, hzw⟩
        apply hwO
        rw [@Metric.mem_closedBall Qhat pmQhat]
        have hr : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) := by positivity
        linarith
      · intro hzO
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := (@Metric.isOpen_iff Qhat pmQhat _).mp hOo z hzO
        obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (half_pos hδ_pos) (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨j + 1, z, fun y hy ↦ hδ_sub ?_, by simp⟩
        rw [@Metric.mem_closedBall Qhat pmQhat] at hy
        rw [@Metric.mem_ball Qhat pmQhat]
        linarith [pow_succ (1 / 2 : ℝ) j, pow_succ (1 / 2 : ℝ) (j + 1)]
    -- Enumerated countable open basis of `G` and open lifts to `Qhat`
    obtain ⟨ℬ, hℬ_cnt, -, hℬ_bas⟩ := TopologicalSpace.exists_countable_basis G
    let ℬ' : Set (Set G) := insert Set.univ ℬ
    have hℬ'_cnt : ℬ'.Countable := hℬ_cnt.insert Set.univ
    obtain ⟨B, hB_eq⟩ := hℬ'_cnt.exists_eq_range ⟨Set.univ, Or.inl rfl⟩
    have hB_open : ∀ n : ℕ, IsOpen (B n) := by
      intro n
      rcases hB_eq ▸ Set.mem_range_self n with h1 | hB
      · rw [h1]; exact isOpen_univ
      · exact hℬ_bas.isOpen hB
    have hB_nhds : ∀ (U : Set G), IsOpen U → ∀ x ∈ U, ∀ k : ℕ,
        ∃ m : ℕ, x ∈ B m ∧
          @closure G mC.toUniformSpace.toTopologicalSpace (B m) ⊆ U ∧
          ∀ a ∈ B m, ∀ b ∈ B m, dC a b ≤ (1 / 2 : ℝ) ^ (k + 2) := by
      intro U hUo x hxU k
      have hUoC : @IsOpen G mC.toUniformSpace.toTopologicalSpace U := by rwa [hmC_top]
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := (@Metric.isOpen_iff G mC.toPseudoMetricSpace _).mp hUoC x hxU
      let r := min (δ / 2) ((1 / 2 : ℝ) ^ (k + 3))
      have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by positivity)
      let V_ball : Set G := @Metric.ball G mC.toPseudoMetricSpace x r
      have hV_open : IsOpen V_ball := by
        rw [← hmC_top]
        exact @Metric.isOpen_ball G mC.toPseudoMetricSpace x r
      have hxV : x ∈ V_ball := by
        change @dist G mC.toDist x x < r
        simpa [@dist_self G mC.toPseudoMetricSpace] using hr_pos
      obtain ⟨O, ⟨hOB, hxO⟩, hOV⟩ := hℬ_bas.nhds_hasBasis.mem_iff.mp (hV_open.mem_nhds hxV)
      obtain ⟨m, hmO⟩ := (hB_eq ▸ Or.inr hOB : O ∈ Set.range B)
      rw [← hmO] at hxO hOV
      refine ⟨m, hxO, ?_, ?_⟩
      · intro y hy
        have hy_cl : y ∈ @Metric.closedBall G mC.toPseudoMetricSpace x r :=
          (@Metric.closure_ball_subset_closedBall G mC.toPseudoMetricSpace)
            ((@closure_mono G mC.toUniformSpace.toTopologicalSpace _ _ hOV) hy)
        rw [@Metric.mem_closedBall G mC.toPseudoMetricSpace] at hy_cl
        apply hδ_sub
        rw [@Metric.mem_ball G mC.toPseudoMetricSpace]
        exact hy_cl.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
      · intro a ha b hb
        have haV : a ∈ V_ball := hOV ha
        have hbV : b ∈ V_ball := hOV hb
        rw [@Metric.mem_ball G mC.toPseudoMetricSpace] at haV hbV
        rw [@dist_comm G mC.toPseudoMetricSpace] at hbV
        have hp : (1 / 2 : ℝ) ^ (k + 2) = 2 * (1 / 2 : ℝ) ^ (k + 3) := by rw [pow_succ]; ring
        have htri := @dist_triangle G mC.toPseudoMetricSpace a x b
        have hr_le : r ≤ (1 / 2 : ℝ) ^ (k + 3) := min_le_right _ _
        linarith
    let π : G → Q := QuotientGroup.mk
    have hπ_cont : @Continuous G Q ‹TopologicalSpace G› topQ π := continuous_quotient_mk'
    have hπ_open : @IsOpenMap G Q ‹TopologicalSpace G› topQ π := by
      intro V hVo
      rw [isOpen_coinduced]
      have heq : π ⁻¹' (π '' V) = ⋃ z : Z, (fun x : G ↦ x * z.1) ⁻¹' V := by
        ext x
        simp only [mem_preimage, mem_image, mem_iUnion]
        refine ⟨?_, ?_⟩
        · rintro ⟨y, hyV, hyx⟩
          have hrel := Quotient.exact' hyx
          rw [QuotientGroup.leftRel_apply] at hrel
          refine ⟨⟨x⁻¹ * y, by simpa using Z.inv_mem hrel⟩, ?_⟩
          simpa [mul_assoc] using hyV
        · rintro ⟨z, hxzV⟩
          refine ⟨x * z.1, hxzV, Quotient.sound' ?_⟩
          rw [QuotientGroup.leftRel_apply]
          simp [z.2]
      change IsOpen (π ⁻¹' (π '' V))
      rw [heq]
      exact isOpen_iUnion fun z ↦ hVo.preimage (continuous_id.mul continuous_const)
    have hex_lift : ∀ V : Set G, IsOpen V →
        ∃ W : Set Qhat, @IsOpen Qhat tQhat W ∧ coeQ ⁻¹' W = π '' V := by
      intro V hVo
      have hπVo : @IsOpen Q tQ (π '' V) := by
        change @IsOpen Q mQ0.toUniformSpace.toTopologicalSpace (π '' V)
        rw [hmQ0_top]; exact hπ_open V hVo
      exact (@IsInducing.isOpen_iff Q Qhat coeQ tQhat tQ hcoeQ_ind (π '' V)).mp hπVo
    let liftOpen (V : Set G) : Set Qhat :=
      if hV : V = Set.univ then Set.univ
      else if hVo : IsOpen V then (hex_lift V hVo).choose
      else ∅
    have hlift_univ : liftOpen Set.univ = Set.univ := by simp [liftOpen]
    have hlift_open : ∀ V : Set G, IsOpen V → @IsOpen Qhat tQhat (liftOpen V) := by
      intro V hVo
      by_cases hV : V = Set.univ
      · simp [liftOpen, hV]
      · simp only [liftOpen, hV, ↓reduceDIte, hVo]
        exact (hex_lift V hVo).choose_spec.1
    have hlift_pre : ∀ V : Set G, IsOpen V → coeQ ⁻¹' (liftOpen V) = π '' V := by
      intro V hVo
      by_cases hV : V = Set.univ
      · subst hV; simp [hlift_univ, π, Set.image_univ_of_surjective QuotientGroup.mk_surjective]
      · simp only [liftOpen, hV, ↓reduceDIte, hVo]
        exact (hex_lift V hVo).choose_spec.2
    let BF (F : Finset ℕ) : Set G := ⋂ n ∈ F, B n
    have hBF_open : ∀ F : Finset ℕ, IsOpen (BF F) :=
      fun F ↦ isOpen_biInter_finset fun n _ ↦ hB_open n
    have hBF_empty : BF ∅ = Set.univ := by simp [BF]
    have hBF_insert : ∀ (F : Finset ℕ) (m : ℕ), B m ⊆ BF F → BF (insert m F) = B m := by
      intro F m hsub
      ext x
      simp only [BF, Finset.mem_insert, mem_iInter]
      refine ⟨fun h ↦ h m (Or.inl rfl), fun hm n hn ↦ ?_⟩
      rcases hn with rfl | hnF
      · exact hm
      · exact mem_iInter₂.mp (hsub hm) n hnF
    have hQ_sep : @TopologicalSpace.SeparableSpace Q topQ :=
      @TopologicalSpace.SecondCountableTopology.to_separableSpace
        Q topQ ‹@SecondCountableTopology Q topQ›
    obtain ⟨DQ, -, hDQ_dense⟩ := @TopologicalSpace.exists_countable_dense Q topQ hQ_sep
    let W (p : ℕ × DQ × ℕ) : Set Qhat :=
      liftOpen (B p.1) ∩ @Metric.ball Qhat pmQhat (coeQ p.2.1.1) ((1 / 2 : ℝ) ^ (p.2.2 + 2))
    have hW_open : ∀ p : ℕ × DQ × ℕ, @IsOpen Qhat tQhat (W p) := fun p ↦
      @IsOpen.inter Qhat tQhat _ _
        (hlift_open _ (hB_open p.1)) (@Metric.isOpen_ball Qhat pmQhat _ _)
    have hW_sub : ∀ p : ℕ × DQ × ℕ, W p ⊆ liftOpen (B p.1) := fun _ ↦ inter_subset_left
    have hW_diam : ∀ (p : ℕ × DQ × ℕ) (w₁ w₂ : Qhat), w₁ ∈ W p → w₂ ∈ W p →
        @dist Qhat pmQhat.toDist w₁ w₂ ≤ (1 / 2 : ℝ) ^ (p.2.2 + 1) := by
      intro p w₁ w₂ hw₁ hw₂
      have h1 : @dist Qhat pmQhat.toDist w₁ (coeQ p.2.1.1) < (1 / 2 : ℝ) ^ (p.2.2 + 2) :=
        (@Metric.mem_ball Qhat pmQhat).mp hw₁.2
      have h2 : @dist Qhat pmQhat.toDist (coeQ p.2.1.1) w₂ < (1 / 2 : ℝ) ^ (p.2.2 + 2) := by
        rw [@dist_comm Qhat pmQhat]; exact (@Metric.mem_ball Qhat pmQhat).mp hw₂.2
      have hp : (1 / 2 : ℝ) ^ (p.2.2 + 1) = 2 * (1 / 2 : ℝ) ^ (p.2.2 + 2) := by rw [pow_succ]; ring
      have htri := @dist_triangle Qhat pmQhat w₁ (coeQ p.2.1.1) w₂
      linarith
    let ℐ (F : Finset ℕ) (k : ℕ) : Set (ℕ × DQ × ℕ) :=
      { p : ℕ × DQ × ℕ | p.2.2 = k ∧
        @closure G mC.toUniformSpace.toTopologicalSpace (B p.1) ⊆ BF F ∧
        ∀ a ∈ B p.1, ∀ b ∈ B p.1, dC a b ≤ (1 / 2 : ℝ) ^ (k + 2) }
    let U (idx : Finset ℕ × ℕ × ℕ) : Set Qhat :=
      (@closure Qhat tQhat (shrinkO (liftOpen (BF idx.1)) idx.2.2))ᶜ ∪
        ⋃ p ∈ ℐ idx.1 idx.2.1, W p
    have hU_open : ∀ idx : Finset ℕ × ℕ × ℕ, @IsOpen Qhat tQhat (U idx) := fun idx ↦
      @IsOpen.union Qhat _ _ tQhat (@isClosed_closure Qhat tQhat _).isOpen_compl
        (@isOpen_biUnion Qhat _ tQhat _ _ fun p _ ↦ hW_open p)
    have hrange_eq : Set.range coeQ = ⋂ idx : Finset ℕ × ℕ × ℕ, U idx := by
      ext z
      simp only [mem_range, mem_iInter]
      refine ⟨?_, ?_⟩
      · rintro ⟨q, rfl⟩ ⟨F, k, j⟩
        by_cases hcl : coeQ q ∈ @closure Qhat tQhat (shrinkO (liftOpen (BF F)) j)
        · right
          have hmem_img : q ∈ π '' BF F := by
            rw [← hlift_pre (BF F) (hBF_open F)]
            exact hshrinkO_cl _ j hcl
          obtain ⟨x, hxBF, rfl⟩ := hmem_img
          obtain ⟨m, hxm, hm_cl, hm_diam⟩ := hB_nhds (BF F) (hBF_open F) x hxBF k
          have hDQ_d' : @Dense Q tQ DQ := by
            change @Dense Q mQ0.toUniformSpace.toTopologicalSpace DQ
            rwa [hmQ0_top]
          have hball_ne : (@Metric.ball Q mQ0.toPseudoMetricSpace (π x)
              ((1 / 2 : ℝ) ^ (k + 2))).Nonempty :=
            ⟨π x, by simp⟩
          obtain ⟨d, hqd, hdDQ⟩ :=
            (@dense_iff_inter_open Q tQ DQ).mp hDQ_d'
              (@Metric.ball Q mQ0.toPseudoMetricSpace (π x) ((1 / 2 : ℝ) ^ (k + 2)))
              (@Metric.isOpen_ball Q mQ0.toPseudoMetricSpace _ _) hball_ne
          rw [@Metric.mem_ball Q mQ0.toPseudoMetricSpace, @dist_comm Q mQ0.toPseudoMetricSpace]
            at hqd
          refine Set.mem_iUnion₂.mpr ⟨(m, ⟨d, hdDQ⟩, k), ⟨rfl, hm_cl, hm_diam⟩, ?_, ?_⟩
          · change π x ∈ coeQ ⁻¹' liftOpen (B m)
            rw [hlift_pre (B m) (hB_open m)]
            exact ⟨x, hxm, rfl⟩
          · rw [@Metric.mem_ball Qhat pmQhat,
              @UniformSpace.Completion.dist_eq Q mQ0.toPseudoMetricSpace]
            exact hqd
        · exact Or.inl hcl
      · intro hzU
        have hstep_seq : ∀ (F : Finset ℕ) (k : ℕ), z ∈ liftOpen (BF F) →
            ∃ p ∈ ℐ F k, z ∈ W p := by
          intro F k hzF
          have hz_un : z ∈ ⋃ j : ℕ, shrinkO (liftOpen (BF F)) j := by
            rwa [hshrinkO_union _ (hlift_open _ (hBF_open F))]
          obtain ⟨j, hzj⟩ := mem_iUnion.mp hz_un
          rcases hzU (F, k, j) with hnot | hin
          · exact False.elim (hnot (@subset_closure Qhat tQhat _ _ hzj))
          · rcases Set.mem_iUnion₂.mp hin with ⟨p, hpI, hzWp⟩
            exact ⟨p, hpI, hzWp⟩
        have hinit_z : z ∈ liftOpen (BF ∅) := by
          rw [hBF_empty, hlift_univ]; exact mem_univ z
        let p₀ := (hstep_seq ∅ 0 hinit_z).choose
        let StepState (k : ℕ) :=
          Σ' (F : Finset ℕ) (p : ℕ × DQ × ℕ), z ∈ liftOpen (BF F) ∧ p ∈ ℐ F k ∧ z ∈ W p
        have hst0 : StepState 0 :=
          ⟨∅, p₀, hinit_z, (hstep_seq ∅ 0 hinit_z).choose_spec.1,
            (hstep_seq ∅ 0 hinit_z).choose_spec.2⟩
        let step_next : ∀ k : ℕ, StepState k → StepState (k + 1) := fun k st ↦ by
          rcases st with ⟨F, p, _, hpI, hzW⟩
          have hp_sub : B p.1 ⊆ BF F :=
            (@subset_closure G mC.toUniformSpace.toTopologicalSpace (B p.1)).trans hpI.2.1
          have hz_ins : z ∈ liftOpen (BF (insert p.1 F)) := by
            rw [hBF_insert F p.1 hp_sub]; exact hW_sub p hzW
          let p' := (hstep_seq (insert p.1 F) (k + 1) hz_ins).choose
          exact ⟨insert p.1 F, p', hz_ins,
            (hstep_seq (insert p.1 F) (k + 1) hz_ins).choose_spec.1,
            (hstep_seq (insert p.1 F) (k + 1) hz_ins).choose_spec.2⟩
        let st : ∀ k : ℕ, StepState k := Nat.rec hst0 step_next
        let p_seq : ℕ → ℕ × DQ × ℕ := fun k ↦ (st k).2.1
        have hp_mem : ∀ k : ℕ, p_seq k ∈ ℐ (st k).1 k := fun k ↦ (st k).2.2.2.1
        have hz_W : ∀ k : ℕ, z ∈ W (p_seq k) := fun k ↦ (st k).2.2.2.2
        have hF_succ : ∀ k : ℕ, (st (k + 1)).1 = insert (p_seq k).1 (st k).1 := fun _ ↦ rfl
        have hcl_nested : ∀ k : ℕ,
            @closure G mC.toUniformSpace.toTopologicalSpace (B (p_seq (k + 1)).1) ⊆
              B (p_seq k).1 := by
          intro k
          have hsub1 := (hp_mem (k + 1)).2.1
          rw [hF_succ k] at hsub1
          intro x hx
          exact (mem_iInter₂.mp (hsub1 hx)) (p_seq k).1 (Finset.mem_insert_self _ _)
        have hB_ne : ∀ k : ℕ, (B (p_seq k).1).Nonempty := by
          intro k
          obtain ⟨_, hqW, ⟨q, rfl⟩⟩ :=
            (@dense_iff_inter_open Qhat tQhat _).mp hcoeQ_dense (W (p_seq k))
              (hW_open _) ⟨z, hz_W k⟩
          have hq_pre : q ∈ coeQ ⁻¹' liftOpen (B (p_seq k).1) := hW_sub _ hqW
          rw [hlift_pre _ (hB_open _)] at hq_pre
          obtain ⟨y, hyB, _⟩ := hq_pre
          exact ⟨y, hyB⟩
        have hcl_diam : ∀ (k : ℕ) (a b : G),
            a ∈ @closure G mC.toUniformSpace.toTopologicalSpace (B (p_seq (k + 1)).1) →
            b ∈ @closure G mC.toUniformSpace.toTopologicalSpace (B (p_seq (k + 1)).1) →
            dC a b < (1 / 2 : ℝ) ^ (k + 1) := by
          intro k a b ha hb
          have hle := (hp_mem k).2.2 a (hcl_nested k ha) b (hcl_nested k hb)
          have hlt : (1 / 2 : ℝ) ^ (k + 2) < (1 / 2 : ℝ) ^ (k + 1) :=
            pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self _)
          exact hle.trans_lt hlt
        obtain ⟨x, hx_inter⟩ := nonempty_iInter_of_nested_closed_diam mC hmC_top hmC_comp
          (fun k ↦ @closure G mC.toUniformSpace.toTopologicalSpace (B (p_seq (k + 1)).1))
          (fun k ↦ @Set.Nonempty.closure G mC.toUniformSpace.toTopologicalSpace _ (hB_ne (k + 1)))
          (fun _ ↦ by
            rw [← hmC_top]; exact @isClosed_closure G mC.toUniformSpace.toTopologicalSpace _)
          (fun k ↦ @closure_mono G mC.toUniformSpace.toTopologicalSpace _ _
            ((@subset_closure G mC.toUniformSpace.toTopologicalSpace _).trans (hcl_nested (k + 1))))
          (fun k a ha b hb ↦ hcl_diam k a b ha hb)
        have hxB : ∀ k : ℕ, x ∈ B (p_seq k).1 :=
          fun k ↦ hcl_nested k (mem_iInter.mp hx_inter k)
        have hy_ex : ∀ k : ℕ, ∃ y ∈ B (p_seq k).1, coeQ (π y) ∈ W (p_seq k) := by
          intro k
          obtain ⟨_, hqW, ⟨q, rfl⟩⟩ :=
            (@dense_iff_inter_open Qhat tQhat _).mp hcoeQ_dense (W (p_seq k))
              (hW_open _) ⟨z, hz_W k⟩
          have hq_pre : q ∈ coeQ ⁻¹' liftOpen (B (p_seq k).1) := hW_sub _ hqW
          rw [hlift_pre _ (hB_open _)] at hq_pre
          obtain ⟨y, hyB, rfl⟩ := hq_pre
          exact ⟨y, hyB, hqW⟩
        choose y hyB hyW using hy_ex
        have hy_tendsto : Tendsto y atTop (𝓝 x) := by
          rw [← hmC_top,
            @Metric.tendsto_atTop G ℕ mC.toPseudoMetricSpace inferInstance inferInstance]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
          refine ⟨N, fun k hk ↦ ?_⟩
          have hle1 : dC (y k) x ≤ (1 / 2 : ℝ) ^ (k + 2) :=
            (hp_mem k).2.2 (y k) (hyB k) x (hxB k)
          have hle2 : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ N :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          exact (hle1.trans hle2).trans_lt hN
        have hlim1 :
            @Tendsto ℕ Qhat (fun k ↦ coeQ (π (y k))) atTop (@nhds Qhat tQhat (coeQ (π x))) := by
          have hcoe_cont : @Continuous Q Qhat topQ tQhat coeQ := by
            have h1 : @Continuous Q Qhat tQ tQhat coeQ := hcoeQ_ind.continuous
            change @Continuous Q Qhat mQ0.toUniformSpace.toTopologicalSpace tQhat coeQ at h1
            rwa [hmQ0_top] at h1
          have hcomp_cont : @Continuous G Qhat ‹TopologicalSpace G› tQhat (coeQ ∘ π) :=
            @Continuous.comp G Q Qhat ‹TopologicalSpace G› topQ tQhat π coeQ hcoe_cont hπ_cont
          exact (@Continuous.tendsto G Qhat ‹TopologicalSpace G› tQhat (coeQ ∘ π)
            hcomp_cont x).comp hy_tendsto
        have hlim2 : @Tendsto ℕ Qhat (fun k ↦ coeQ (π (y k))) atTop (@nhds Qhat tQhat z) := by
          rw [@Metric.tendsto_atTop Qhat ℕ pmQhat inferInstance inferInstance]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
          refine ⟨N, fun k hk ↦ ?_⟩
          have hle1 : @dist Qhat pmQhat.toDist (coeQ (π (y k))) z ≤ (1 / 2 : ℝ) ^ (k + 1) := by
            have hd := hW_diam (p_seq k) (coeQ (π (y k))) z (hyW k) (hz_W k)
            have hk_eq : (p_seq k).2.2 = k := (hp_mem k).1
            exact hd.trans_eq (congrArg (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) hk_eq)
          have hle2 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ N :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          exact (hle1.trans hle2).trans_lt hN
        exact ⟨π x, @tendsto_nhds_unique Qhat ℕ tQhat
          (inferInstance : @T2Space Qhat mQhat.toUniformSpace.toTopologicalSpace)
          _ _ _ _ atTop_neBot hlim1 hlim2⟩
    have hrange_gdelta : @IsGδ Qhat tQhat (Set.range coeQ) := by
      rw [hrange_eq]
      exact @IsGδ.iInter_of_isOpen Qhat (Finset ℕ × ℕ × ℕ) tQhat _ U hU_open
    have hrange_cm :
        @TopologicalSpace.IsCompletelyMetrizableSpace (Set.range coeQ)
          (@instTopologicalSpaceSubtype Qhat (· ∈ Set.range coeQ) tQhat) :=
      (@TauCeti.isGδ_iff_isCompletelyMetrizableSpace Qhat tQhat hQhat_cm (Set.range coeQ)).mp
        hrange_gdelta
    have hQ_t0 : @T0Space Q tQ := by
      change @T0Space Q mQ0.toUniformSpace.toTopologicalSpace
      rw [hmQ0_top]; infer_instance
    have hcoeQ_inj : Function.Injective coeQ :=
      @IsUniformInducing.injective Q Qhat uQ uQhat hQ_t0 coeQ hcoeQ_uind
    let tSub : TopologicalSpace (Set.range coeQ) :=
      @instTopologicalSpaceSubtype Qhat (· ∈ Set.range coeQ) tQhat
    let invQ : Set.range coeQ → Q := fun z ↦ z.2.choose
    have hinvQ_spec : ∀ z : Set.range coeQ, coeQ (invQ z) = z.1 := fun z ↦ z.2.choose_spec
    have hinvQ_coe : ∀ q : Q, invQ ⟨coeQ q, ⟨q, rfl⟩⟩ = q := fun q ↦ hcoeQ_inj (hinvQ_spec _)
    have hinvQ_cont0 : @Continuous (Set.range coeQ) Q tSub tQ invQ := by
      rw [@IsInducing.continuous_iff (Set.range coeQ) Q Qhat invQ coeQ tQ tSub tQhat hcoeQ_ind]
      have hcomp : coeQ ∘ invQ = Subtype.val := by ext z; exact hinvQ_spec z
      rw [hcomp]
      exact @continuous_subtype_val Qhat tQhat (· ∈ Set.range coeQ)
    have hinvQ_cont : @Continuous (Set.range coeQ) Q tSub topQ invQ := by
      change @Continuous (Set.range coeQ) Q tSub
        mQ0.toUniformSpace.toTopologicalSpace invQ at hinvQ_cont0
      rwa [hmQ0_top] at hinvQ_cont0
    have hfwdQ_cont0 : @Continuous Q (Set.range coeQ) tQ tSub
        (fun q : Q ↦ (⟨coeQ q, ⟨q, rfl⟩⟩ : Set.range coeQ)) :=
      @Continuous.subtype_mk Qhat Q tQhat tQ (fun x : Qhat ↦ x ∈ Set.range coeQ) coeQ
        hcoeQ_ind.continuous (fun q ↦ ⟨q, rfl⟩)
    have hfwdQ_cont : @Continuous Q (Set.range coeQ) topQ tSub
        (fun q : Q ↦ (⟨coeQ q, ⟨q, rfl⟩⟩ : Set.range coeQ)) := by
      change @Continuous Q (Set.range coeQ)
        mQ0.toUniformSpace.toTopologicalSpace tSub _ at hfwdQ_cont0
      rwa [hmQ0_top] at hfwdQ_cont0
    let e_eq : Set.range coeQ ≃ Q :=
      { toFun := invQ
        invFun := fun q ↦ ⟨coeQ q, ⟨q, rfl⟩⟩
        left_inv := fun z ↦ Subtype.ext (hinvQ_spec z)
        right_inv := hinvQ_coe }
    let eQ : @Homeomorph (Set.range coeQ) Q tSub topQ :=
      @Homeomorph.mk (Set.range coeQ) Q tSub topQ e_eq hinvQ_cont hfwdQ_cont
    let eQ_symm : @Homeomorph Q (Set.range coeQ) topQ tSub :=
      @Homeomorph.symm (Set.range coeQ) Q tSub topQ eQ
    have hrange_cm' : @TopologicalSpace.IsCompletelyMetrizableSpace (Set.range coeQ) tSub :=
      hrange_cm
    have heQ_ce : @Topology.IsClosedEmbedding Q (Set.range coeQ) topQ tSub eQ_symm :=
      @Homeomorph.isClosedEmbedding Q (Set.range coeQ) topQ tSub eQ_symm
    exact @Topology.IsClosedEmbedding.IsCompletelyMetrizableSpace
      Q (Set.range coeQ) topQ tSub hrange_cm' eQ_symm heQ_ce
  have hC_cm : TopologicalSpace.IsCompletelyMetrizableSpace (conjugacyClass g) := by
    have : @TopologicalSpace.IsCompletelyMetrizableSpace Q topQ := hQ_cm
    exact ψ.symm.isClosedEmbedding.IsCompletelyMetrizableSpace
  have : TopologicalSpace.IsCompletelyMetrizableSpace (conjugacyClass g) := hC_cm
  have hC_polish : PolishSpace (conjugacyClass g) := inferInstance
  exact TauCeti.isGδ_iff_polishSpace.mpr hC_polish

/-- In a Polish topological group `G`, if `G` has the Rokhlin property and admits a non-meager
conjugacy class, then `G` has the strong Rokhlin property
(`\label{co:Directed&CAMImpliesNonMeager}`). -/
theorem hasStrongRokhlinProperty_of_hasRokhlinProperty_and_exists_nonmeager
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    (hrokh : HasRokhlinProperty G) (hnm_ex : ∃ g : G, ¬ IsMeagre (conjugacyClass g)) :
    HasStrongRokhlinProperty G := by
  rcases hrokh with ⟨g₁, hd₁⟩
  rcases hnm_ex with ⟨g₂, hnm₂⟩
  let D : Set G := { f : G | Dense (conjugacyClass f) }
  obtain ⟨B, hB_cnt, -, hB_bas⟩ := TopologicalSpace.exists_countable_basis G
  let Bpos : Set (Set G) := { U ∈ B | U.Nonempty }
  have hBpos_cnt : Bpos.Countable := hB_cnt.mono fun _ h ↦ h.1
  have : Countable Bpos := hBpos_cnt.to_subtype
  have hD_eq : D = ⋂ U : Bpos, { f : G | ∃ h : G, h * f * h⁻¹ ∈ U.1 } := by
    ext f
    simp only [D, Set.mem_ofPred_eq, mem_iInter]
    refine ⟨fun hf U ↦ ?_, fun hf ↦ ?_⟩
    · obtain ⟨_, hhU, h, rfl⟩ := hf.inter_open_nonempty U.1 (hB_bas.isOpen U.2.1) U.2.2
      exact ⟨h, hhU⟩
    · rw [hB_bas.dense_iff]
      intro U hUB hUne
      obtain ⟨h, hhU⟩ := hf ⟨U, hUB, hUne⟩
      exact ⟨h * f * h⁻¹, hhU, h, rfl⟩
  have hD_gδ : IsGδ D := by
    rw [hD_eq]
    refine IsGδ.iInter_of_isOpen fun U : Bpos ↦ ?_
    have hUo : IsOpen U.1 := hB_bas.isOpen U.2.1
    have heqU : { f : G | ∃ h : G, h * f * h⁻¹ ∈ U.1 } =
        ⋃ h : G, (fun f : G ↦ h * f * h⁻¹) ⁻¹' U.1 := by
      ext f; simp
    rw [heqU]
    exact isOpen_iUnion fun h ↦
      hUo.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hD_dense : Dense D := by
    refine hd₁.mono ?_
    intro f hf
    change Dense (conjugacyClass f)
    rwa [conjugacyClass_eq_of_mem hf]
  have hD_res : D ∈ residual G := residual_of_dense_Gδ hD_gδ hD_dense
  have hDc_mg : IsMeagre Dᶜ := by
    rw [IsMeagre, compl_compl]
    exact hD_res
  have hex_g : ∃ g ∈ conjugacyClass g₂, g ∈ D := by
    by_contra hall
    push Not at hall
    have hsub : conjugacyClass g₂ ⊆ Dᶜ := fun g hg hgD ↦ hall g hg hgD
    exact hnm₂ (hDc_mg.mono hsub)
  obtain ⟨g, hgC₂, hgD⟩ := hex_g
  have hC_eq : conjugacyClass g = conjugacyClass g₂ := conjugacyClass_eq_of_mem hgC₂
  refine ⟨g, ?_, hgD⟩
  exact isGδ_conjugacyClass_of_not_isMeagre (hC_eq ▸ hnm₂)

/-- **Rosendal's criterion** (Ben Yaacov–Melleray–Tsankov 2017, Proposition 3.2): in a Polish
topological group `G`, if for every open neighborhood `U` of `1` and every nonempty open `W ⊆ G`
there exists a nonempty open `V ⊆ W` such that any two nonempty open subsets of `V` can be
conjugated into one another by an element of `U`, then `G` admits a non-meager conjugacy class. -/
theorem exists_nonmeager_conjugacyClass_of_rosendal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G]
    (hros : ∀ U : Set G, IsOpen U → (1 : G) ∈ U →
      ∀ W : Set G, IsOpen W → W.Nonempty →
        ∃ V : Set G, IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧
          ∀ W₁ : Set G, IsOpen W₁ → W₁.Nonempty → W₁ ⊆ V →
          ∀ W₂ : Set G, IsOpen W₂ → W₂.Nonempty → W₂ ⊆ V →
            ∃ u ∈ U, ((fun x : G ↦ u * x * u⁻¹) '' W₁ ∩ W₂).Nonempty) :
    ∃ g : G, ¬ IsMeagre (conjugacyClass g) := by
  by_contra hall_mg
  push Not at hall_mg
  -- Step 1: The conjugacy equivalence relation `E ⊆ G × G` is analytic, hence Baire-measurable,
  -- and has meager vertical fibers, so `E` is meager by Kuratowski–Ulam.
  let E : Set (G × G) := { p : G × G | ∃ h : G, h * p.1 * h⁻¹ = p.2 }
  have hE_eq : E = Set.range (fun p : G × G ↦ (p.1, p.2 * p.1 * p.2⁻¹)) := by
    ext ⟨x, y⟩
    simp only [E, Set.mem_ofPred_eq, mem_range, Prod.mk.injEq]
    refine ⟨fun ⟨h, hh⟩ ↦ ⟨(x, h), rfl, hh⟩, fun ⟨⟨x', h⟩, hx, hh⟩ ↦ ⟨h, hx ▸ hh⟩⟩
  have hE_ana : MeasureTheory.AnalyticSet E := by
    rw [hE_eq]
    refine MeasureTheory.analyticSet_range_of_polishSpace ?_
    exact continuous_fst.prodMk ((continuous_snd.mul continuous_fst).mul continuous_snd.inv)
  have hE_bm : BaireMeasurableSet E := hE_ana.baireMeasurableSet
  have hE_mg : IsMeagre E := by
    refine hE_bm.isMeagre_of_forall_isMeagre_curry_left fun x ↦ ?_
    have hslice : ((x, ·) ⁻¹' E) = conjugacyClass x := by
      ext y; rfl
    rw [hslice]
    exact hall_mg x
  have hEc_res : Eᶜ ∈ residual (G × G) := hE_mg
  obtain ⟨F, hF_sub, hF_gδ, hF_dense⟩ := (mem_residual (X := G × G)).mp hEc_res
  obtain ⟨O, hOo, rfl⟩ := hF_gδ.eq_iInter_nat
  have hOd : ∀ n : ℕ, Dense (O n) := fun n ↦ hF_dense.mono (Set.iInter_subset O n)
  have hO_sub : (⋂ n : ℕ, O n) ⊆ Eᶜ := hF_sub
  -- Step 2: Set up complete metric `mC` on `G`
  obtain ⟨mC, hmC_top, hmC_comp⟩ :=
    TopologicalSpace.IsCompletelyMetrizableSpace.complete (X := G)
  let dC : G → G → ℝ := @dist G mC.toDist
  -- Helper: shrink any nonempty open set `S` to a nonempty open `S'` with `closure S' ⊆ S` and
  -- `dC`-diameter `< r`
  have hshrink : ∀ (S : Set G) (r : ℝ), IsOpen S → S.Nonempty → 0 < r →
      ∃ S' : Set G, IsOpen S' ∧ S'.Nonempty ∧ closure S' ⊆ S ∧
        ∀ x ∈ S', ∀ y ∈ S', dC x y < r := by
    intro S r hSo ⟨x₀, hx₀⟩ hr
    have hSoC : @IsOpen G mC.toUniformSpace.toTopologicalSpace S := by rwa [hmC_top]
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := (@Metric.isOpen_iff G mC.toPseudoMetricSpace _).mp hSoC x₀ hx₀
    let ρ := min (δ / 2) (r / 4)
    have hρ_pos : 0 < ρ := lt_min (half_pos hδ_pos) (by positivity)
    let S' : Set G := @Metric.ball G mC.toPseudoMetricSpace x₀ ρ
    have hx₀_S' : x₀ ∈ S' := by
      change @dist G mC.toDist x₀ x₀ < ρ
      rw [@dist_self G mC.toPseudoMetricSpace]
      exact hρ_pos
    refine ⟨S', ?_, ⟨x₀, hx₀_S'⟩, ?_, ?_⟩
    · rw [← hmC_top]
      exact @Metric.isOpen_ball G mC.toPseudoMetricSpace x₀ ρ
    · intro z hz
      have hz_cl : z ∈ @Metric.closedBall G mC.toPseudoMetricSpace x₀ ρ := by
        have hcl_eq : closure S' = @closure G mC.toUniformSpace.toTopologicalSpace S' := by
          rw [hmC_top]
        rw [hcl_eq] at hz
        exact (@Metric.closure_ball_subset_closedBall G mC.toPseudoMetricSpace) hz
      rw [@Metric.mem_closedBall G mC.toPseudoMetricSpace] at hz_cl
      apply hδ_sub
      rw [@Metric.mem_ball G mC.toPseudoMetricSpace]
      exact hz_cl.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    · intro x hx y hy
      rw [@Metric.mem_ball G mC.toPseudoMetricSpace] at hx hy
      rw [@dist_comm G mC.toPseudoMetricSpace] at hx hy
      dsimp only [dC]
      calc
        @dist G mC.toDist x y ≤ @dist G mC.toDist x x₀ + @dist G mC.toDist x₀ y :=
          @dist_triangle G mC.toPseudoMetricSpace x x₀ y
        _ = @dist G mC.toDist x₀ x + @dist G mC.toDist x₀ y := by
          rw [@dist_comm G mC.toPseudoMetricSpace x x₀]
        _ < ρ + ρ := add_lt_add hx hy
        _ ≤ r / 4 + r / 4 := add_le_add (min_le_right _ _) (min_le_right _ _)
        _ < r := by linarith
  -- Conjugation homeomorphism helper
  let conjHomeo : G → (G ≃ₜ G) := fun g ↦
    { toFun := fun x ↦ g * x * g⁻¹
      invFun := fun x ↦ g⁻¹ * x * g
      left_inv := fun x ↦ by simp [mul_assoc]
      right_inv := fun x ↦ by simp [mul_assoc]
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  -- Step 3: Inductive step building `(A n, B n, h n)`
  -- First obtain `V_base` for `U = univ` so any two nonempty open subsets of `V_base` can be
  -- conjugated into one another.
  obtain ⟨V_base, hVb_o, hVb_ne, -, hVb_trans⟩ :=
    hros Set.univ isOpen_univ (mem_univ 1) Set.univ isOpen_univ Set.univ_nonempty
  -- Helper: given nonempty open `S, T ⊆ V` where `V` satisfies the local transitivity property for
  -- an open neighborhood `U` of `1`, and given `n : ℕ`, produce `A', B'`, `u ∈ U` with
  -- `closure A' ⊆ S`, `closure B' ⊆ T`, `dC`-diameters `< (1 / 2) ^ (n + 1)`, and
  -- `u * A' * u⁻¹ = B'`.
  have hrefine_pair : ∀ (U V S T : Set G) (n : ℕ),
      IsOpen U → (1 : G) ∈ U →
      (∀ W₁ : Set G, IsOpen W₁ → W₁.Nonempty → W₁ ⊆ V →
       ∀ W₂ : Set G, IsOpen W₂ → W₂.Nonempty → W₂ ⊆ V →
         ∃ u ∈ U, ((fun x : G ↦ u * x * u⁻¹) '' W₁ ∩ W₂).Nonempty) →
      IsOpen S → S.Nonempty → S ⊆ V →
      IsOpen T → T.Nonempty → T ⊆ V →
      ∃ (A' B' : Set G) (u : G),
        IsOpen A' ∧ A'.Nonempty ∧ closure A' ⊆ S ∧
        IsOpen B' ∧ B'.Nonempty ∧ closure B' ⊆ T ∧
        (∀ x ∈ A', ∀ y ∈ A', dC x y < (1 / 2 : ℝ) ^ (n + 1)) ∧
        (∀ x ∈ B', ∀ y ∈ B', dC x y < (1 / 2 : ℝ) ^ (n + 1)) ∧
        u ∈ U ∧ (fun x : G ↦ u * x * u⁻¹) '' A' = B' := by
    intro U V S T n _ _ hV_tr hSo hSne hSV hTo hTne hTV
    obtain ⟨S₁, hS₁o, hS₁ne, hS₁cl, hS₁d⟩ :=
      hshrink S ((1 / 2 : ℝ) ^ (n + 1)) hSo hSne (by positivity)
    obtain ⟨T₁, hT₁o, hT₁ne, hT₁cl, hT₁d⟩ :=
      hshrink T ((1 / 2 : ℝ) ^ (n + 1)) hTo hTne (by positivity)
    have hS₁V : S₁ ⊆ V := (subset_closure.trans hS₁cl).trans hSV
    have hT₁V : T₁ ⊆ V := (subset_closure.trans hT₁cl).trans hTV
    obtain ⟨u, huU, hmeet⟩ := hV_tr S₁ hS₁o hS₁ne hS₁V T₁ hT₁o hT₁ne hT₁V
    let B' : Set G := (conjHomeo u '' S₁) ∩ T₁
    have hB'o : IsOpen B' := ((conjHomeo u).isOpenMap S₁ hS₁o).inter hT₁o
    have hB'ne : B'.Nonempty := hmeet
    have hB'sub : B' ⊆ T₁ := inter_subset_right
    let A' : Set G := (conjHomeo u).symm '' B'
    have hA'o : IsOpen A' := (conjHomeo u).symm.isOpenMap B' hB'o
    have hA'ne : A'.Nonempty := hB'ne.image _
    have hA'sub : A' ⊆ S₁ := by
      rintro x ⟨y, hyB', rfl⟩
      rcases hyB'.1 with ⟨z, hzS₁, hz_eq⟩
      have hsymm : (conjHomeo u).symm (conjHomeo u z) = z := (conjHomeo u).symm_apply_apply z
      rwa [← hz_eq, hsymm]
    have himg_eq : (fun x : G ↦ u * x * u⁻¹) '' A' = B' := by
      change (conjHomeo u) '' ((conjHomeo u).symm '' B') = B'
      rw [← Set.image_comp]
      ext y
      simp
    refine ⟨A', B', u, hA'o, hA'ne, (closure_mono hA'sub).trans hS₁cl,
      hB'o, hB'ne, (closure_mono hB'sub).trans hT₁cl,
      fun x hx y hy ↦ hS₁d x (hA'sub hx) y (hA'sub hy),
      fun x hx y hy ↦ hT₁d x (hB'sub hx) y (hB'sub hy),
      huU, himg_eq⟩
  let State (n : ℕ) := Σ' (A : Set G) (B : Set G) (h : G),
    IsOpen A ∧ A.Nonempty ∧ IsOpen B ∧ B.Nonempty ∧
    A ×ˢ B ⊆ O n ∧
    (∀ x ∈ A, ∀ y ∈ A, dC x y < (1 / 2 : ℝ) ^ (n + 1)) ∧
    (∀ x ∈ B, ∀ y ∈ B, dC x y < (1 / 2 : ℝ) ^ (n + 1)) ∧
    (fun x : G ↦ h * x * h⁻¹) '' A = B
  have hex_init : Nonempty (State 0) := by
    have hVb2_o : IsOpen (V_base ×ˢ V_base) := hVb_o.prod hVb_o
    have hVb2_ne : (V_base ×ˢ V_base).Nonempty := hVb_ne.prod hVb_ne
    obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := (hOd 0).inter_open_nonempty (V_base ×ˢ V_base) hVb2_o hVb2_ne
    obtain ⟨U₀, V₀, hU₀, hV₀, hx₀, hy₀, hUV₀⟩ :=
      isOpen_prod_iff.mp ((hOo 0).inter hVb2_o) x₀ y₀ ⟨hxy₀.2, hxy₀.1⟩
    have hU₀V : U₀ ⊆ V_base := fun x hx ↦ (hUV₀ (mk_mem_prod hx hy₀)).2.1
    have hV₀V : V₀ ⊆ V_base := fun y hy ↦ (hUV₀ (mk_mem_prod hx₀ hy)).2.2
    obtain ⟨A₀, B₀, u₀, hA₀o, hA₀ne, hA₀cl, hB₀o, hB₀ne, hB₀cl, hA₀d, hB₀d, -, himg₀⟩ :=
      hrefine_pair Set.univ V_base U₀ V₀ 0 isOpen_univ (mem_univ 1) hVb_trans
        hU₀ ⟨x₀, hx₀⟩ hU₀V hV₀ ⟨y₀, hy₀⟩ hV₀V
    refine ⟨⟨A₀, B₀, u₀, hA₀o, hA₀ne, hB₀o, hB₀ne, ?_, hA₀d, hB₀d, himg₀⟩⟩
    have hsub0 : A₀ ×ˢ B₀ ⊆ U₀ ×ˢ V₀ :=
      prod_mono (subset_closure.trans hA₀cl) (subset_closure.trans hB₀cl)
    exact hsub0.trans (hUV₀.trans inter_subset_left)
  have hstep : ∀ (n : ℕ) (st : State n),
      ∃ st' : State (n + 1),
        closure st'.1 ⊆ st.1 ∧ closure st'.2.1 ⊆ st.2.1 ∧
        dC st'.2.2.1 st.2.2.1 < (1 / 2 : ℝ) ^ (n + 1) := by
    rintro n ⟨A, B, h, hAo, hAne, hBo, hBne, -, -, -, himg⟩
    -- Choose open neighborhood `U` of `1` with `dC (h * u) h < (1 / 2) ^ (n + 1)`
    let U : Set G := (fun u : G ↦ h * u) ⁻¹'
      @Metric.ball G mC.toPseudoMetricSpace h ((1 / 2 : ℝ) ^ (n + 1))
    have hUo : IsOpen U := by
      have hb : IsOpen (@Metric.ball G mC.toPseudoMetricSpace h ((1 / 2 : ℝ) ^ (n + 1))) := by
        rw [← hmC_top]
        exact @Metric.isOpen_ball G mC.toPseudoMetricSpace h ((1 / 2 : ℝ) ^ (n + 1))
      exact hb.preimage (continuous_const.mul continuous_id)
    have h1U : (1 : G) ∈ U := by
      simp [U, Metric.mem_ball, mul_one]
    -- Apply Rosendal's criterion inside `A`
    obtain ⟨V, hVo, hVne, hVA, hV_tr⟩ := hros U hUo h1U A hAo hAne
    let hV : Set G := (conjHomeo h) '' V
    have hhVo : IsOpen hV := (conjHomeo h).isOpenMap V hVo
    have hhVne : hV.Nonempty := hVne.image _
    obtain ⟨⟨x₁, y₁⟩, hxy₁⟩ :=
      (hOd (n + 1)).inter_open_nonempty (V ×ˢ hV) (hVo.prod hhVo) (hVne.prod hhVne)
    obtain ⟨S, T_B, hSo, hTBo, hx₁, hy₁, hST_sub⟩ :=
      isOpen_prod_iff.mp ((hOo (n + 1)).inter (hVo.prod hhVo)) x₁ y₁ ⟨hxy₁.2, hxy₁.1⟩
    have hSV : S ⊆ V := fun x hx ↦ (hST_sub (mk_mem_prod hx hy₁)).2.1
    have hTB_hV : T_B ⊆ hV := fun y hy ↦ (hST_sub (mk_mem_prod hx₁ hy)).2.2
    let T : Set G := (conjHomeo h).symm '' T_B
    have hTo : IsOpen T := (conjHomeo h).symm.isOpenMap T_B hTBo
    have hTne : T.Nonempty := ⟨(conjHomeo h).symm y₁, ⟨y₁, hy₁, rfl⟩⟩
    have hTV : T ⊆ V := by
      rintro x ⟨y, hyTB, rfl⟩
      rcases hTB_hV hyTB with ⟨v, hvV, hv_eq⟩
      have hsymm : (conjHomeo h).symm (conjHomeo h v) = v := (conjHomeo h).symm_apply_apply v
      rwa [← hv_eq, hsymm]
    obtain ⟨A', B'_pre, u, hA'o, hA'ne, hA'cl, hB'po, hB'pne, hB'pcl, hA'd, hB'pd, huU, himg'⟩ :=
      hrefine_pair U V S T (n + 1) hUo h1U hV_tr hSo ⟨x₁, hx₁⟩ hSV hTo hTne hTV
    let B' : Set G := (conjHomeo h) '' B'_pre
    have hB'o : IsOpen B' := (conjHomeo h).isOpenMap B'_pre hB'po
    have hB'ne : B'.Nonempty := hB'pne.image _
    have hB'cl : closure B' ⊆ B := by
      have hcl_eq : closure B' = (conjHomeo h) '' closure B'_pre :=
        ((conjHomeo h).image_closure B'_pre).symm
      rw [hcl_eq, ← himg]
      refine Set.image_mono ?_
      exact hB'pcl.trans (hTV.trans hVA)
    have hB'sub_TB : B' ⊆ T_B := by
      rintro _ ⟨x, hx, rfl⟩
      rcases hB'pcl (subset_closure hx) with ⟨y, hyTB, hy_eq⟩
      have happ : (conjHomeo h) ((conjHomeo h).symm y) = y := (conjHomeo h).apply_symm_apply y
      rwa [← hy_eq, happ]
    have hA'B'_O : A' ×ˢ B' ⊆ O (n + 1) :=
      (prod_mono (subset_closure.trans hA'cl) hB'sub_TB).trans (hST_sub.trans inter_subset_left)
    -- Shrink `B'` if needed so `dC`-diameter of `B'` is also `< (1 / 2) ^ (n + 2)`
    obtain ⟨B'', hB''o, hB''ne, hB''cl, hB''d⟩ :=
      hshrink B' ((1 / 2 : ℝ) ^ (n + 2)) hB'o hB'ne (by positivity)
    let A'' : Set G := (conjHomeo (h * u)).symm '' B''
    have hA''o : IsOpen A'' := (conjHomeo (h * u)).symm.isOpenMap B'' hB''o
    have hA''ne : A''.Nonempty := hB''ne.image _
    have hA''sub : A'' ⊆ A' := by
      rintro _ ⟨y, hyB'', rfl⟩
      rcases subset_closure hyB'' |> hB''cl with ⟨z, hzB'p, rfl⟩
      rw [← himg'] at hzB'p
      rcases hzB'p with ⟨w, hwA', rfl⟩
      have heq : (conjHomeo (h * u)).symm (conjHomeo h (u * w * u⁻¹)) = w := by
        simp [conjHomeo, mul_assoc]
      rwa [heq]
    have himg'' : (fun x : G ↦ (h * u) * x * (h * u)⁻¹) '' A'' = B'' := by
      change (conjHomeo (h * u)) '' ((conjHomeo (h * u)).symm '' B'') = B''
      rw [← Set.image_comp]
      ext y
      simp
    refine ⟨⟨A'', B'', h * u, hA''o, hA''ne, hB''o, hB''ne,
      (prod_mono hA''sub (subset_closure.trans hB''cl)).trans hA'B'_O,
      fun x hx y hy ↦ hA'd x (hA''sub hx) y (hA''sub hy),
      hB''d, himg''⟩, ?_, ?_, ?_⟩
    · exact (closure_mono hA''sub).trans (hA'cl.trans (hSV.trans hVA))
    · change closure B'' ⊆ B
      exact (closure_mono (subset_closure.trans hB''cl)).trans hB'cl
    · exact huU
  -- Build the dependent sequence `seq : ∀ n : ℕ, State n` by recursion
  let seq : ∀ n : ℕ, State n :=
    Nat.rec (Classical.choice hex_init) fun n prev ↦ Classical.choose (hstep n prev)
  let A : ℕ → Set G := fun n ↦ (seq n).1
  let B : ℕ → Set G := fun n ↦ (seq n).2.1
  let h : ℕ → G := fun n ↦ (seq n).2.2.1
  have hA_ne : ∀ n : ℕ, (A n).Nonempty := fun n ↦ (seq n).2.2.2.2.1
  have hB_ne : ∀ n : ℕ, (B n).Nonempty := fun n ↦ (seq n).2.2.2.2.2.2.1
  have hAB_O : ∀ n : ℕ, A n ×ˢ B n ⊆ O n := fun n ↦ (seq n).2.2.2.2.2.2.2.1
  have hA_diam : ∀ n : ℕ, ∀ x ∈ A n, ∀ y ∈ A n, dC x y < (1 / 2 : ℝ) ^ (n + 1) :=
    fun n ↦ (seq n).2.2.2.2.2.2.2.2.1
  have hB_diam : ∀ n : ℕ, ∀ x ∈ B n, ∀ y ∈ B n, dC x y < (1 / 2 : ℝ) ^ (n + 1) :=
    fun n ↦ (seq n).2.2.2.2.2.2.2.2.2.1
  have hh_img : ∀ n : ℕ, (fun x : G ↦ h n * x * (h n)⁻¹) '' A n = B n :=
    fun n ↦ (seq n).2.2.2.2.2.2.2.2.2.2
  have hA_cl : ∀ n : ℕ, closure (A (n + 1)) ⊆ A n :=
    fun n ↦ (Classical.choose_spec (hstep n (seq n))).1
  have hB_cl : ∀ n : ℕ, closure (B (n + 1)) ⊆ B n :=
    fun n ↦ (Classical.choose_spec (hstep n (seq n))).2.1
  have hh_step : ∀ n : ℕ, dC (h (n + 1)) (h n) < (1 / 2 : ℝ) ^ (n + 1) :=
    fun n ↦ (Classical.choose_spec (hstep n (seq n))).2.2
  -- Step 4: Pass to limits via completeness of `mC` and Cantor's intersection theorem
  have hh_cauchy : @CauchySeq G ℕ mC.toUniformSpace _ h :=
    @cauchySeq_of_dist_le_of_summable G mC.toPseudoMetricSpace h
      (fun n ↦ (1 / 2 : ℝ) ^ (n + 1))
      (fun n ↦ by
        have hle : dC (h (n + 1)) (h n) ≤ (1 / 2 : ℝ) ^ (n + 1) := (hh_step n).le
        dsimp only [dC] at hle ⊢
        rwa [@dist_comm G mC.toPseudoMetricSpace] at hle)
      ((summable_geometric_two).comp_injective (add_left_injective 1))
  obtain ⟨h_lim, hh_limC⟩ := @CompleteSpace.complete G mC.toUniformSpace hmC_comp _ hh_cauchy
  have hh_lim : Tendsto h atTop (𝓝 h_lim) := by rwa [← hmC_top]
  have hclA_diam : ∀ (n : ℕ) (x y : G), x ∈ closure (A (n + 1)) → y ∈ closure (A (n + 1)) →
      dC x y < (1 / 2 : ℝ) ^ (n + 1) :=
    fun n x y hx hy ↦ hA_diam n x (hA_cl n hx) y (hA_cl n hy)
  have hclB_diam : ∀ (n : ℕ) (x y : G), x ∈ closure (B (n + 1)) → y ∈ closure (B (n + 1)) →
      dC x y < (1 / 2 : ℝ) ^ (n + 1) :=
    fun n x y hx hy ↦ hB_diam n x (hB_cl n hx) y (hB_cl n hy)
  obtain ⟨x, hx_inter⟩ := nonempty_iInter_of_nested_closed_diam mC hmC_top hmC_comp
    (fun n ↦ closure (A (n + 1))) (fun n ↦ (hA_ne (n + 1)).closure)
    (fun _ ↦ isClosed_closure) (fun n ↦ closure_mono ((subset_closure).trans (hA_cl (n + 1))))
    (fun n x hx y hy ↦ hclA_diam n x y hx hy)
  obtain ⟨y, hy_inter⟩ := nonempty_iInter_of_nested_closed_diam mC hmC_top hmC_comp
    (fun n ↦ closure (B (n + 1))) (fun n ↦ (hB_ne (n + 1)).closure)
    (fun _ ↦ isClosed_closure) (fun n ↦ closure_mono ((subset_closure).trans (hB_cl (n + 1))))
    (fun n x hx y hy ↦ hclB_diam n x y hx hy)
  have hxA : ∀ n : ℕ, x ∈ A n := fun n ↦ hA_cl n (mem_iInter.mp hx_inter n)
  have hyB : ∀ n : ℕ, y ∈ B n := fun n ↦ hB_cl n (mem_iInter.mp hy_inter n)
  have hxy_notE : (x, y) ∈ Eᶜ :=
    hO_sub (mem_iInter.mpr fun n ↦ hAB_O n (mk_mem_prod (hxA n) (hyB n)))
  -- Yet `h_lim * x * h_lim⁻¹ = y`, contradiction!
  have hconj_tendsto : Tendsto (fun n : ℕ ↦ h n * x * (h n)⁻¹) atTop (𝓝 (h_lim * x * h_lim⁻¹)) :=
    ((hh_lim.mul tendsto_const_nhds).mul hh_lim.inv)
  have hconj_in_clB : ∀ n : ℕ, h_lim * x * h_lim⁻¹ ∈ closure (B (n + 1)) := by
    intro n
    have hstep_B : ∀ k : ℕ, B (n + 1 + k) ⊆ closure (B (n + 1)) := by
      intro k
      induction k with
      | zero => exact subset_closure
      | succ k ih => exact ((subset_closure).trans (hB_cl (n + 1 + k))).trans ih
    refine isClosed_closure.mem_of_tendsto hconj_tendsto ?_
    filter_upwards [eventually_ge_atTop (n + 1)] with m hm
    have hmem_Bm : h m * x * (h m)⁻¹ ∈ B m := by
      rw [← hh_img m]
      exact ⟨x, hxA m, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact hstep_B k hmem_Bm
  have hy_eq : h_lim * x * h_lim⁻¹ = y := by
    by_contra hne
    have hd_pos : 0 < dC (h_lim * x * h_lim⁻¹) y := (@dist_pos G mC).mpr hne
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hd_pos (by norm_num : (1 / 2 : ℝ) < 1)
    have hlt := hclB_diam N (h_lim * x * h_lim⁻¹) y (hconj_in_clB N) (mem_iInter.mp hy_inter N)
    have hpow : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)
    linarith
  exact hxy_notE ⟨h_lim, hy_eq⟩

end PolishGroupCriteria

end Papers.arxiv_2501_17098
