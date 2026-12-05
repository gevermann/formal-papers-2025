module

public import PaperLib.Topology.Homeomorph.Homogeneous
public import PaperLib.Topology.Maps.Condensation
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Instances.ZMod

import PaperLib.Topology.Cardinal.CechPospisil
import PaperLib.Topology.Circle.Classification
import PaperLib.Topology.Connected.SierpinskiContinuum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2511_13850.PositiveResults

/-!
# Condensations of Locally Compact Topological Groups

Lean 4 formalization with standard Lean axioms of the topological-group results (Abstract second
theorem and Section 4.3) of István Juhász, Jan van Mill, and Lajos Soukup,
*Condensations with extra properties*
(`arXiv:2511.13850v1`, `Condensations_4.tex`,
public-domain dedication `CC0`).

This module establishes the negative answer to the compact case of Question 2.8 of Arhangel'skii
and Buzyakova—asking whether every locally compact topological group that condenses onto a compact
space must condense onto a compact topological group—first at the singular cardinal
$\aleph_\omega$ via Comfort's cardinality theorem, and then across every exponential cardinality
$2^\kappa$ ($\kappa \ge \aleph_0$) via $\mathbb{R}$ (at cardinality $\mathfrak{c}$) and the
locally compact groups $\mathbb{Z} \times (\mathbb{S}^1)^\tau$:

1. **Discrete groups of cardinality $\aleph_\omega$ and Question 2.8 (`lines 273–276`)**:
   every discrete group $G$ of cardinality $\aleph_\omega$ is an infinite locally compact Tychonoff
   topological group condensing onto its compact Tychonoff one-point compactification
   `OnePoint G`, yet admits no condensation onto any compact Hausdorff topological group $H$. This
   is instantiated concretely on the multiplicative group of
   $\bigoplus_{\alpha < \mathrm{ord}(\aleph_\omega)} \mathrm{ZMod}\,2$, refuting
   `Papers.arxiv_2511_13850.ArhangelskiiBuzyakovaCompactGroupQuestion`.
2. **Proposition 4.1 (`\label{vierdestelling}`, `lines 277–291`)**:
   the additive topological group $\mathbb{R}$ condenses onto an infinite compact Tychonoff space
   (explicitly the figure-eight in $\mathbb{C}$), does not condense onto `Circle`, and therefore—by
   the Baire category theorem on $\bigcup_{n \in \mathbb{N}} f([-(n+1), n+1])$, topological
   homogeneity, and Gale's open-arc classification of `Circle`—cannot condense onto any compact
   Hausdorff topologically homogeneous space (nor onto any compact Hausdorff topological group).
3. **Products $\mathbb{Z} \times (\mathbb{S}^1)^\tau$ and every exponential cardinal $2^\kappa$
   (`lines 59–60` and `line 293`)**:
   using the continuum-sum clopen-component theorem from Section 3
   (`Papers.arxiv_2511_13850.infinite_clopen_component_homeomorph_of_continuum_condensesOnto`),
   no countable topological sum of continua—and in particular no product
   $\mathrm{Multiplicative}\,\mathbb{Z} \times (I \to \mathrm{Circle})$—condenses onto a compact
   Hausdorff topologically homogeneous space. For every infinite cardinal $\kappa \ge \aleph_0$
   (as required by the standing infinite-space convention of Section 1 `line 69` and matching
   `line 293`), this yields a locally compact Tychonoff topological group of cardinality $2^\kappa$
   that condenses onto a compact Tychonoff space, but not onto any compact Tychonoff topologically
   homogeneous space or compact Tychonoff topological group.

## Main declarations

- `Papers.arxiv_2511_13850.not_condensesOnto_compact_group_of_cardinalMk_eq_aleph_omega`,
  `Papers.arxiv_2511_13850.discrete_condensesOnto_onePoint_of_infinite`,
  `Papers.arxiv_2511_13850.discrete_group_aleph_omega_condensesOnto_compact_not_compact_group`,
  `Papers.arxiv_2511_13850.exists_discrete_group_aleph_omega_counterexample` (and
  `@[to_additive]` counterparts): discrete topological groups of cardinality $\aleph_\omega$
  condense onto compact Tychonoff spaces (`OnePoint G`) but never onto compact Hausdorff
  topological groups.
- `Papers.arxiv_2511_13850.ArhangelskiiBuzyakovaCompactGroupQuestion`,
  `Papers.arxiv_2511_13850.arhangelskiiBuzyakovaCompactGroupQuestion_def`,
  `Papers.arxiv_2511_13850.arhangelskiiBuzyakovaCompactGroupQuestion_iff`,
  `Papers.arxiv_2511_13850.not_arhangelskiiBuzyakovaCompactGroupQuestion`: formal statement and
  refutation of the compact case of Question 2.8 of Arhangel'skii and Buzyakova.
- `Papers.arxiv_2511_13850.real_condensesOnto_compact_space`,
  `Papers.arxiv_2511_13850.not_condensesOnto_real_circle`,
  `Papers.arxiv_2511_13850.not_real_condensesOnto_compact_homogeneous`,
  `Papers.arxiv_2511_13850.real_condensesOnto_compact_and_not_compact_homogeneous`,
  `Papers.arxiv_2511_13850.not_real_condensesOnto_compact_group`,
  `Papers.arxiv_2511_13850.not_real_condensesOnto_compact_addGroup`: Proposition 4.1 on
  condensations of $\mathbb{R}$.
- `Papers.arxiv_2511_13850.not_sigma_continuum_condensesOnto_compact_homogeneous`,
  `Papers.arxiv_2511_13850.locallyCompact_t35_group_int_prod_pi_circle`,
  `Papers.arxiv_2511_13850.cardinalMk_int_prod_pi_circle`,
  `Papers.arxiv_2511_13850.condensesOnto_compact_int_prod_pi_circle`,
  `Papers.arxiv_2511_13850.not_int_prod_pi_circle_condensesOnto_compact_homogeneous`,
  `Papers.arxiv_2511_13850.not_int_prod_pi_circle_condensesOnto_compact_group`, and
  (in `Papers.arxiv_2511_13850`)
  `exists_locallyCompact_group_two_pow_condensesOnto_compact_not_compact_group`
  (and additive counterpart): locally compact topological groups
  $\mathbb{Z} \times (\mathbb{S}^1)^\tau$ of cardinality $2^\kappa$ condensing onto compact
  Tychonoff spaces but not onto compact homogeneous spaces or compact topological groups.

## Source correspondence

In `Condensations_4.tex` (`arXiv:2511.13850v1`):

- Section 4.3 (`lines 273–276`, discrete group of cardinality $\aleph_\omega$ and Question 2.8):
  `Papers.arxiv_2511_13850.not_condensesOnto_compact_group_of_cardinalMk_eq_aleph_omega`,
  `Papers.arxiv_2511_13850.not_condensesOnto_compact_addGroup_of_cardinalMk_eq_aleph_omega`,
  `Papers.arxiv_2511_13850.discrete_condensesOnto_onePoint_of_infinite`,
  `Papers.arxiv_2511_13850.discrete_group_aleph_omega_condensesOnto_compact_not_compact_group`,
  and (in `Papers.arxiv_2511_13850`)
  `discrete_addGroup_aleph_omega_condensesOnto_compact_not_compact_addGroup`,
  `Papers.arxiv_2511_13850.exists_discrete_group_aleph_omega_counterexample`,
  `Papers.arxiv_2511_13850.exists_discrete_addGroup_aleph_omega_counterexample`,
  `Papers.arxiv_2511_13850.ArhangelskiiBuzyakovaCompactGroupQuestion`,
  `Papers.arxiv_2511_13850.arhangelskiiBuzyakovaCompactGroupQuestion_def`,
  `Papers.arxiv_2511_13850.arhangelskiiBuzyakovaCompactGroupQuestion_iff`,
  `Papers.arxiv_2511_13850.not_arhangelskiiBuzyakovaCompactGroupQuestion`.
- Section 4.3, Proposition 4.1 (`\label{vierdestelling}`, `lines 277–291`):
  `Papers.arxiv_2511_13850.real_condensesOnto_compact_space`,
  `Papers.arxiv_2511_13850.not_condensesOnto_real_circle`,
  `Papers.arxiv_2511_13850.not_real_condensesOnto_compact_homogeneous`,
  `Papers.arxiv_2511_13850.real_condensesOnto_compact_and_not_compact_homogeneous`,
  `Papers.arxiv_2511_13850.not_real_condensesOnto_compact_group`,
  `Papers.arxiv_2511_13850.not_real_condensesOnto_compact_addGroup`.
- Abstract (`lines 59–60`) and Section 4.3 (`line 293`, $\mathbb{Z} \times (\mathbb{S}^1)^\tau$ of
  cardinality $2^\tau$):
  `Papers.arxiv_2511_13850.not_sigma_continuum_condensesOnto_compact_homogeneous`,
  `Papers.arxiv_2511_13850.locallyCompact_t35_group_int_prod_pi_circle`,
  `Papers.arxiv_2511_13850.cardinalMk_int_prod_pi_circle`,
  `Papers.arxiv_2511_13850.condensesOnto_compact_int_prod_pi_circle`,
  `Papers.arxiv_2511_13850.not_int_prod_pi_circle_condensesOnto_compact_homogeneous`,
  `Papers.arxiv_2511_13850.not_addInt_prod_pi_circle_condensesOnto_compact_homogeneous`,
  `Papers.arxiv_2511_13850.not_int_prod_pi_circle_condensesOnto_compact_group`,
  `Papers.arxiv_2511_13850.not_int_prod_pi_circle_condensesOnto_compact_addGroup`, and
  (in `Papers.arxiv_2511_13850`)
  `exists_locallyCompact_group_two_pow_condensesOnto_compact_not_compact_group`,
  `exists_locallyCompact_addGroup_two_pow_condensesOnto_compact_not_addGroup`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2511_13850

open TopologicalSpace

/-! ### 1. Discrete Topological Groups of Cardinality $\aleph_\omega$ -/

section DiscreteAlephOmega

open Cardinal Set Topology

universe u v

/-- No topological space $X$ of cardinality $\aleph_\omega$ condenses onto a compact Hausdorff
topological group $H$ (in any universe). -/
@[to_additive /-- No topological space $X$ of cardinality $\aleph_\omega$ condenses onto a compact
Hausdorff additive topological group $H$ (in any universe). -/]
theorem not_condensesOnto_compact_group_of_cardinalMk_eq_aleph_omega {X : Type u}
    [TopologicalSpace X] (hX : #X = Cardinal.aleph Ordinal.omega0) (H : Type v) [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] :
    ¬ CondensesOnto X H := by
  intro hcond
  obtain ⟨f, hf⟩ := (condensesOnto_iff X H).mp hcond
  have hlift : Cardinal.lift.{v, u} #X = Cardinal.lift.{u, v} #H :=
    Cardinal.lift_mk_eq'.mpr ⟨Equiv.ofBijective f hf.bijective⟩
  rw [hX, Cardinal.lift_aleph, Ordinal.lift_omega0] at hlift
  have hH : Cardinal.lift.{u, v} (Cardinal.aleph Ordinal.omega0) = Cardinal.lift.{u, v} #H := by
    rw [Cardinal.lift_aleph, Ordinal.lift_omega0]
    exact hlift
  exact cardinalMk_ne_aleph_omega_of_compact_group H (Cardinal.lift_inj.mp hH).symm

/-- Every infinite discrete space $X$ condenses onto its Alexandroff one-point compactification
`OnePoint X`. -/
theorem discrete_condensesOnto_onePoint_of_infinite (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] [Infinite X] : CondensesOnto X (OnePoint X) := by
  have hcard : #X = #(OnePoint X) := by
    change #X = #(Option X)
    simp
  exact condensesOnto_iff_nonempty_equiv_of_discreteTopology.mpr (Cardinal.eq.mp hcard)

/-- Any discrete group $G$ of cardinality $\aleph_\omega$ is an infinite locally compact Tychonoff
topological group condensing onto the compact Tychonoff space `OnePoint G`, yet admits no
condensation onto any compact Hausdorff topological group $H$. -/
@[to_additive /-- Any discrete additive group $G$ of cardinality $\aleph_\omega$ is an infinite
locally compact Tychonoff additive topological group condensing onto the compact Tychonoff space
`OnePoint G`, yet admits no condensation onto any compact Hausdorff additive topological group
$H$. -/]
theorem discrete_group_aleph_omega_condensesOnto_compact_not_compact_group (G : Type u)
    [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (hG : #G = Cardinal.aleph Ordinal.omega0) :
    IsTopologicalGroup G ∧ LocallyCompactSpace G ∧ T35Space G ∧ Infinite G ∧
      CompactSpace (OnePoint G) ∧ T35Space (OnePoint G) ∧ CondensesOnto G (OnePoint G) ∧
      ∀ (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
        [T2Space H], ¬ CondensesOnto G H := by
  have hinf : Infinite G :=
    Cardinal.infinite_iff.mpr (hG ▸ Cardinal.aleph0_le_aleph Ordinal.omega0)
  let _ : T4Space (OnePoint G) := inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance, hinf, inferInstance, inferInstance,
    discrete_condensesOnto_onePoint_of_infinite G,
    fun H _ _ _ _ _ ↦ not_condensesOnto_compact_group_of_cardinalMk_eq_aleph_omega hG H⟩

/-- There exists an infinite discrete locally compact Tychonoff commutative topological group $G$
of cardinality $\aleph_\omega$ (witnessed by
`Multiplicative ((Cardinal.aleph Ordinal.omega0).ord.ToType →₀ ZMod 2)` with the discrete topology)
that condenses onto its compact Tychonoff one-point compactification `OnePoint G`, yet condenses
onto no compact Hausdorff topological group. -/
theorem exists_discrete_group_aleph_omega_counterexample :
    ∃ (G : Type u) (_ : CommGroup G) (_ : TopologicalSpace G) (_ : DiscreteTopology G)
      (_ : IsTopologicalGroup G) (_ : LocallyCompactSpace G) (_ : T35Space G) (_ : Infinite G),
      #G = Cardinal.aleph Ordinal.omega0 ∧ CompactSpace (OnePoint G) ∧ T35Space (OnePoint G) ∧
        CondensesOnto G (OnePoint G) ∧
        ∀ (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
          [T2Space H], ¬ CondensesOnto G H := by
  let A := (Cardinal.aleph.{u} Ordinal.omega0).ord.ToType →₀ ZMod 2
  let G := Multiplicative A
  let τ : TopologicalSpace G := ⊥
  have hdisc : @DiscreteTopology G τ := ⟨rfl⟩
  have hG_card : #G = Cardinal.aleph.{u} Ordinal.omega0 :=
    (Cardinal.mk_congr Multiplicative.toAdd).trans cardinalMk_finsupp_aleph_omega_zmod_two
  obtain ⟨hgrp, hloc, ht35, hinf, hcomp1, ht35_1, hcond, hnot⟩ :=
    @discrete_group_aleph_omega_condensesOnto_compact_not_compact_group.{u, v} G _ τ hdisc hG_card
  exact ⟨G, inferInstance, τ, hdisc, hgrp, hloc, ht35, hinf, hG_card, hcomp1, ht35_1, hcond, hnot⟩

/-- There exists an infinite discrete locally compact Tychonoff additive commutative topological
group $G$ of cardinality $\aleph_\omega$ (witnessed by
`(Cardinal.aleph Ordinal.omega0).ord.ToType →₀ ZMod 2` with the discrete topology) that condenses
onto its compact Tychonoff one-point compactification `OnePoint G`, yet condenses onto no compact
Hausdorff additive topological group. -/
theorem exists_discrete_addGroup_aleph_omega_counterexample :
    ∃ (G : Type u) (_ : AddCommGroup G) (_ : TopologicalSpace G) (_ : DiscreteTopology G)
      (_ : IsTopologicalAddGroup G) (_ : LocallyCompactSpace G) (_ : T35Space G) (_ : Infinite G),
      #G = Cardinal.aleph Ordinal.omega0 ∧ CompactSpace (OnePoint G) ∧ T35Space (OnePoint G) ∧
        CondensesOnto G (OnePoint G) ∧
        ∀ (H : Type v) [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
          [CompactSpace H] [T2Space H], ¬ CondensesOnto G H := by
  let G := (Cardinal.aleph.{u} Ordinal.omega0).ord.ToType →₀ ZMod 2
  let τ : TopologicalSpace G := ⊥
  have hdisc : @DiscreteTopology G τ := ⟨rfl⟩
  have hG_card : #G = Cardinal.aleph.{u} Ordinal.omega0 := cardinalMk_finsupp_aleph_omega_zmod_two
  obtain ⟨hgrp, hloc, ht35, hinf, hcomp1, ht35_1, hcond, hnot⟩ :=
    @discrete_addGroup_aleph_omega_condensesOnto_compact_not_compact_addGroup.{u, v}
      G _ τ hdisc hG_card
  exact ⟨G, inferInstance, τ, hdisc, hgrp, hloc, ht35, hinf, hG_card, hcomp1, ht35_1, hcond, hnot⟩

end DiscreteAlephOmega

section CompactGroupQuestion

universe u

/-- Compact case of Question 2.8 of Arhangel'skii and Buzyakova under the standing infinite
Tychonoff convention: whether every infinite locally compact Tychonoff topological group $G$
that condenses onto a compact Tychonoff space $K$ also condenses onto a compact Tychonoff
topological group $H$. -/
@[expose] def ArhangelskiiBuzyakovaCompactGroupQuestion : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [T35Space G] [Infinite G]
    [LocallyCompactSpace G] [IsTopologicalGroup G],
    (∃ (K : Type u) (_ : TopologicalSpace K) (_ : T35Space K) (_ : CompactSpace K),
      CondensesOnto G K) →
    ∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H) (_ : T35Space H)
      (_ : CompactSpace H) (_ : IsTopologicalGroup H), CondensesOnto G H

/-- Definitional unfolding of
`Papers.arxiv_2511_13850.ArhangelskiiBuzyakovaCompactGroupQuestion`. -/
lemma arhangelskiiBuzyakovaCompactGroupQuestion_def :
    ArhangelskiiBuzyakovaCompactGroupQuestion.{u} =
      (∀ (G : Type u) [Group G] [TopologicalSpace G] [T35Space G] [Infinite G]
        [LocallyCompactSpace G] [IsTopologicalGroup G],
        (∃ (K : Type u) (_ : TopologicalSpace K) (_ : T35Space K) (_ : CompactSpace K),
          CondensesOnto G K) →
        ∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H) (_ : T35Space H)
          (_ : CompactSpace H) (_ : IsTopologicalGroup H), CondensesOnto G H) :=
  rfl

/-- Logical characterization of
`Papers.arxiv_2511_13850.ArhangelskiiBuzyakovaCompactGroupQuestion`. -/
@[simp, grind =]
theorem arhangelskiiBuzyakovaCompactGroupQuestion_iff :
    ArhangelskiiBuzyakovaCompactGroupQuestion.{u} ↔
      ∀ (G : Type u) [Group G] [TopologicalSpace G] [T35Space G] [Infinite G]
        [LocallyCompactSpace G] [IsTopologicalGroup G],
        (∃ (K : Type u) (_ : TopologicalSpace K) (_ : T35Space K) (_ : CompactSpace K),
          CondensesOnto G K) →
        ∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H) (_ : T35Space H)
          (_ : CompactSpace H) (_ : IsTopologicalGroup H), CondensesOnto G H :=
  Iff.rfl

/-- Negative answer to the compact case of Question 2.8 of Arhangel'skii and Buzyakova
(`Papers.arxiv_2511_13850.ArhangelskiiBuzyakovaCompactGroupQuestion`): not every infinite locally
compact Tychonoff topological group that condenses onto a compact Tychonoff space condenses onto
a compact Tychonoff topological group. -/
theorem not_arhangelskiiBuzyakovaCompactGroupQuestion :
    ¬ ArhangelskiiBuzyakovaCompactGroupQuestion.{u} := by
  intro hQ
  obtain ⟨G, _, tG, _, hgrp, hloc, ht35, hinf, -, hcomp1, ht35_1, hcond, hnot⟩ :=
    exists_discrete_group_aleph_omega_counterexample.{u, u}
  obtain ⟨H, _, tH, ht35H, hcompH, hgrpH, hcondH⟩ :=
    hQ G ⟨OnePoint G, inferInstance, ht35_1, hcomp1, hcond⟩
  exact hnot H hcondH

end CompactGroupQuestion


/-! ### 2. Proposition 4.1: Condensations of $\mathbb{R}$ -/

section RealCondensations

open Set Topology

universe u

/-- $\mathbb{R}$ condenses onto an infinite compact Tychonoff space, witnessed explicitly by the
figure-eight `Metric.sphere (-1 : ℂ) 1 ∪ Metric.sphere (1 : ℂ) 1`. -/
theorem real_condensesOnto_compact_space :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T35Space Y) (_ : Infinite Y),
      CondensesOnto ℝ Y := by
  let Y : Type := ↥(Metric.sphere (-1 : ℂ) 1 ∪ Metric.sphere (1 : ℂ) 1)
  have hcomp : CompactSpace Y :=
    isCompact_iff_compactSpace.mp ((isCompact_sphere (-1 : ℂ) 1).union (isCompact_sphere (1 : ℂ) 1))
  obtain ⟨f, hf⟩ := (condensesOnto_iff ℝ Y).mp condensesOnto_real_figureEight
  have hinf : Infinite Y := Infinite.of_injective f hf.injective
  exact ⟨Y, inferInstance, hcomp, inferInstance, hinf, condensesOnto_real_figureEight⟩

private lemma not_exists_isMax_of_continuous_injective {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hinj : Function.Injective φ) {p : ℝ} (hmax : ∀ x : ℝ, φ x ≤ φ p) : False := by
  have hlt1 : φ (p - 1) < φ p := lt_of_le_of_ne (hmax (p - 1)) fun h ↦ by linarith [hinj h]
  have hlt2 : φ (p + 1) < φ p := lt_of_le_of_ne (hmax (p + 1)) fun h ↦ by linarith [hinj h]
  let v : ℝ := (max (φ (p - 1)) (φ (p + 1)) + φ p) / 2
  have hv_lt : v < φ p := by dsimp only [v]; linarith [max_lt hlt1 hlt2]
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Icc (by linarith : p - 1 ≤ p)
    hcont.continuousOn ⟨by dsimp only [v]; linarith [le_max_left (φ (p - 1)) (φ (p + 1))], hv_lt.le⟩
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_Icc' (by linarith : p ≤ p + 1)
    hcont.continuousOn
    ⟨by dsimp only [v]; linarith [le_max_right (φ (p - 1)) (φ (p + 1))], hv_lt.le⟩
  have hx₁_lt : x₁ < p := lt_of_le_of_ne hx₁_mem.2 fun h ↦ hv_lt.ne (hx₁_eq ▸ h ▸ rfl)
  have hx₂_gt : p < x₂ := lt_of_le_of_ne hx₂_mem.1 fun h ↦ hv_lt.ne (hx₂_eq ▸ h ▸ rfl)
  linarith [hinj (hx₁_eq.trans hx₂_eq.symm)]

private lemma not_continuous_bijective_bool_prod_real {H : Bool × ℝ → ℝ} (hcont : Continuous H)
    (hbij : Function.Bijective H) : False := by
  wlog hlt0 : H (true, 0) < H (false, 0) generalizing H
  · have hne0 : H (true, 0) ≠ H (false, 0) := hbij.injective.ne (by simp)
    have hgt0 : H (false, 0) < H (true, 0) := lt_of_le_of_ne (not_lt.mp hlt0) hne0.symm
    let flip : Bool × ℝ → Bool × ℝ := fun q ↦ (!q.1, q.2)
    have hflip_cont : Continuous flip := (continuous_of_discreteTopology.comp continuous_fst).prodMk
      continuous_snd
    have hflip_bij : Function.Bijective flip :=
      Function.Involutive.bijective fun ⟨b, x⟩ ↦ by cases b <;> rfl
    exact this (hcont.comp hflip_cont) (hbij.comp hflip_bij) hgt0
  let φ₁ : ℝ → ℝ := fun x ↦ H (true, x)
  let φ₂ : ℝ → ℝ := fun x ↦ H (false, x)
  have hφ₁_cont : Continuous φ₁ := hcont.comp (continuous_const.prodMk continuous_id)
  have hφ₂_cont : Continuous φ₂ := hcont.comp (continuous_const.prodMk continuous_id)
  have hφ₁_inj : Function.Injective φ₁ := fun x y h ↦ Prod.ext_iff.mp (hbij.injective h) |>.2
  have hφ₂_inj : Function.Injective φ₂ := fun x y h ↦ Prod.ext_iff.mp (hbij.injective h) |>.2
  let A : Set ℝ := Set.range φ₁
  let B : Set ℝ := Set.range φ₂
  have hA_ord : A.OrdConnected := (isPreconnected_range hφ₁_cont).ordConnected
  have hB_ord : B.OrdConnected := (isPreconnected_range hφ₂_cont).ordConnected
  have hAB_disj : Disjoint A B := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Bool.false_ne_true (Prod.ext_iff.mp (hbij.injective hy)).1
  have hAB_univ : A ∪ B = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨⟨b, x⟩, rfl⟩ := hbij.surjective y
    cases b
    · exact Or.inr ⟨x, rfl⟩
    · exact Or.inl ⟨x, rfl⟩
  have hA_bdd : BddAbove A := by
    refine ⟨φ₂ 0, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_contra! hgt
    have hmemA : φ₂ 0 ∈ A := hA_ord.out ⟨0, rfl⟩ ⟨x, rfl⟩ ⟨hlt0.le, hgt.le⟩
    exact Set.disjoint_left.mp hAB_disj hmemA ⟨0, rfl⟩
  let c : ℝ := sSup A
  have hc_mem : c ∈ A ∪ B := hAB_univ ▸ Set.mem_univ c
  rcases hc_mem with ⟨p, hp⟩ | ⟨q, hq⟩
  · exact not_exists_isMax_of_continuous_injective hφ₁_cont hφ₁_inj (p := p) fun x ↦
      hp.symm ▸ le_csSup hA_bdd ⟨x, rfl⟩
  · have hminB : ∀ x : ℝ, φ₂ q ≤ φ₂ x := fun x ↦ by
      rw [hq]
      by_contra! hlt
      obtain ⟨a, haA, ha_gt⟩ := exists_lt_of_lt_csSup (Set.range_nonempty φ₁) hlt
      have ha_le : a ≤ φ₂ q := hq ▸ le_csSup hA_bdd haA
      have haB : a ∈ B := hB_ord.out ⟨x, rfl⟩ ⟨q, rfl⟩ ⟨ha_gt.le, ha_le⟩
      exact Set.disjoint_left.mp hAB_disj haA haB
    exact not_exists_isMax_of_continuous_injective hφ₂_cont.neg (neg_injective.comp hφ₂_inj)
      (p := q) fun x ↦ neg_le_neg (hminB x)

private lemma centeredArc_pi_eq_compl_neg_one :
    Circle.centeredArc Real.pi = {(-1 : Circle)}ᶜ := by
  ext z
  rw [Circle.mem_centeredArc le_rfl, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨fun h hz ↦ ?_, fun hz ↦ ?_⟩
  · subst hz
    rw [Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one, abs_of_pos Real.pi_pos] at h
    exact lt_irrefl _ h
  · rw [abs_lt]
    refine ⟨Complex.neg_pi_lt_arg (z : ℂ),
      lt_of_le_of_ne (Complex.arg_le_pi (z : ℂ)) fun hπ ↦ hz ?_⟩
    exact Circle.arg_eq_arg.mp (by rw [hπ, Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one])

private noncomputable def iooNegPiPiHomeomorphCircleComplNegOne :
    Set.Ioo (-Real.pi) Real.pi ≃ₜ ({(-1 : Circle)}ᶜ : Set Circle) := by
  let j : Set.Ioo (-Real.pi) Real.pi → Circle := fun t ↦ Circle.exp t.1
  have hbij : Set.BijOn Circle.exp (Set.Ioo (-Real.pi) Real.pi) (Circle.centeredArc Real.pi) :=
    Circle.bijOn_exp_Ioo_centeredArc le_rfl
  have hj_cont : Continuous j := Circle.exp.continuous.comp continuous_subtype_val
  have hj_inj : Function.Injective j := fun t₁ t₂ h ↦ Subtype.ext (hbij.injOn t₁.2 t₂.2 h)
  have hj_open : IsOpenMap j :=
    isLocalHomeomorph_circleExp.isOpenMap.comp isOpen_Ioo.isOpenMap_subtype_val
  have hj_emb : Topology.IsOpenEmbedding j :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hj_cont hj_inj hj_open
  have hrange : Set.range j = ({(-1 : Circle)}ᶜ : Set Circle) := by
    rw [← centeredArc_pi_eq_compl_neg_one, ← hbij.image_eq]
    ext z
    simp [j]
  exact hj_emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)

/-- $\mathbb{R}$ does not condense onto `Circle`. -/
theorem not_condensesOnto_real_circle : ¬ CondensesOnto ℝ Circle := by
  intro hcond
  obtain ⟨f, hf⟩ := (condensesOnto_iff ℝ Circle).mp hcond
  let g : ℝ → Circle := fun t ↦ -((f 0)⁻¹ * f t)
  have hg_cont : Continuous g := ((Homeomorph.mulLeft (f 0)⁻¹).continuous.comp hf.continuous).neg
  have hg_bij : Function.Bijective g :=
    neg_bijective.comp ((Equiv.mulLeft (f 0)⁻¹).bijective.comp hf.bijective)
  have hg0 : g 0 = -1 := by simp [g]
  let ray : Bool × ℝ → ℝ := fun q ↦ if q.1 then Real.exp q.2 else -Real.exp q.2
  have hray_cont : Continuous ray := by
    refine Continuous.if (p := fun q : Bool × ℝ ↦ q.1 = true) ?_
      (Real.continuous_exp.comp continuous_snd) (Real.continuous_exp.comp continuous_snd).neg
    intro q hfr
    exfalso
    have hcl : IsClopen (Prod.fst ⁻¹' ({true} : Set Bool) : Set (Bool × ℝ)) :=
      ⟨(isClosed_discrete _).preimage continuous_fst, (isOpen_discrete _).preimage continuous_fst⟩
    change q ∈ frontier (Prod.fst ⁻¹' ({true} : Set Bool)) at hfr
    rw [hcl.frontier_eq] at hfr
    exact hfr
  have hray_ne : ∀ q : Bool × ℝ, ray q ≠ 0 := fun ⟨b, x⟩ ↦ by
    cases b <;> simp [ray, (Real.exp_pos x).ne']
  have hray_inj : Function.Injective ray := by
    rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ h
    cases b₁ <;> cases b₂
    · exact Prod.ext rfl (Real.exp_injective (neg_inj.mp (by simpa [ray] using h)))
    · exfalso; simp only [ray, Bool.false_eq_true, ↓reduceIte] at h
      linarith [Real.exp_pos x₁, Real.exp_pos x₂]
    · exfalso; simp only [ray, Bool.false_eq_true, ↓reduceIte] at h
      linarith [Real.exp_pos x₁, Real.exp_pos x₂]
    · exact Prod.ext rfl (Real.exp_injective (by simpa [ray] using h))
  let k : Bool × ℝ → ({(-1 : Circle)}ᶜ : Set Circle) := fun q ↦
    ⟨g (ray q), fun h ↦ hray_ne q (hg_bij.injective (h.trans hg0.symm))⟩
  have hk_cont : Continuous k := (hg_cont.comp hray_cont).subtype_mk _
  have hk_bij : Function.Bijective k := by
    refine ⟨fun q₁ q₂ h ↦ hray_inj (hg_bij.injective (congrArg Subtype.val h)), fun ⟨z, hz⟩ ↦ ?_⟩
    obtain ⟨t, rfl⟩ := hg_bij.surjective z
    have ht0 : t ≠ 0 := fun h ↦ hz (h ▸ hg0)
    rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
    · refine ⟨(false, Real.log (-t)), Subtype.ext ?_⟩
      simp only [k, ray, Bool.false_eq_true, ↓reduceIte, Real.exp_log (neg_pos.mpr ht_neg), neg_neg]
    · refine ⟨(true, Real.log t), Subtype.ext ?_⟩
      simp only [k, ray, ↓reduceIte, Real.exp_log ht_pos]
  let sc : Set.Ioo (-Real.pi) Real.pi → Set.Ioo (-1 : ℝ) 1 := fun x ↦
    ⟨x.1 / Real.pi, (lt_div_iff₀ Real.pi_pos).mpr (by linarith [x.2.1]),
      (div_lt_iff₀ Real.pi_pos).mpr (by linarith [x.2.2])⟩
  have hsc_cont : Continuous sc :=
    (continuous_subtype_val.div_const Real.pi).subtype_mk _
  have hsc_bij : Function.Bijective sc := by
    refine ⟨fun x₁ x₂ h ↦ Subtype.ext
      ((div_left_inj₀ Real.pi_ne_zero).mp (congrArg Subtype.val h)), fun ⟨u, hu⟩ ↦ ?_⟩
    refine ⟨⟨u * Real.pi, by nlinarith [hu.1, Real.pi_pos], by nlinarith [hu.2, Real.pi_pos]⟩, ?_⟩
    exact Subtype.ext (mul_div_cancel_right₀ u Real.pi_ne_zero)
  let H : Bool × ℝ → ℝ :=
    (orderIsoIooNegOneOne ℝ).toHomeomorph.symm ∘ sc ∘
      iooNegPiPiHomeomorphCircleComplNegOne.symm ∘ k
  have hH_cont : Continuous H :=
    (orderIsoIooNegOneOne ℝ).toHomeomorph.symm.continuous.comp
      (hsc_cont.comp (iooNegPiPiHomeomorphCircleComplNegOne.symm.continuous.comp hk_cont))
  have hH_bij : Function.Bijective H :=
    (orderIsoIooNegOneOne ℝ).toHomeomorph.symm.bijective.comp
      (hsc_bij.comp (iooNegPiPiHomeomorphCircleComplNegOne.symm.bijective.comp hk_bij))
  exact not_continuous_bijective_bool_prod_real hH_cont hH_bij

private noncomputable def realHomeomorphIoo {r s : ℝ} (hrs : r < s) : ℝ ≃ₜ Set.Ioo r s := by
  let mid : ℝ := (r + s) / 2
  let rad : ℝ := (s - r) / 2
  have hrad : 0 < rad := by dsimp only [rad]; linarith
  let aff : Set.Ioo (-1 : ℝ) 1 → Set.Ioo r s := fun u ↦
    ⟨mid + rad * u.1, by dsimp only [mid, rad]; nlinarith [u.2.1],
      by dsimp only [mid, rad]; nlinarith [u.2.2]⟩
  let affInv : Set.Ioo r s → Set.Ioo (-1 : ℝ) 1 := fun y ↦
    ⟨(y.1 - mid) / rad,
      (lt_div_iff₀ hrad).mpr (by dsimp only [mid, rad]; linarith [y.2.1]),
      (div_lt_iff₀ hrad).mpr (by dsimp only [mid, rad]; linarith [y.2.2])⟩
  have heq : Set.Ioo (-1 : ℝ) 1 ≃ₜ Set.Ioo r s :=
    { toFun := aff
      invFun := affInv
      left_inv := fun u ↦ Subtype.ext <| by
        dsimp only [aff, affInv]
        rw [add_sub_cancel_left, mul_div_cancel_left₀ u.1 hrad.ne']
      right_inv := fun y ↦ Subtype.ext <| by
        dsimp only [aff, affInv]
        rw [mul_div_cancel₀ _ hrad.ne', add_sub_cancel]
      continuous_toFun :=
        (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.sub continuous_const).div_const rad).subtype_mk _ }
  exact (orderIsoIooNegOneOne ℝ).toHomeomorph.trans heq

/-- The real line $\mathbb{R}$ does not condense onto any compact Hausdorff topologically
homogeneous space $X$. -/
theorem not_real_condensesOnto_compact_homogeneous (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [IsTopologicallyHomogeneous X] :
    ¬ CondensesOnto ℝ X := by
  intro hcond
  obtain ⟨f, hf⟩ := (condensesOnto_iff ℝ X).mp hcond
  have hneX : Nonempty X := ⟨f 0⟩
  have hconnX : ConnectedSpace X := by
    refine connectedSpace_iff_univ.mpr ?_
    have himg : f '' Set.univ = Set.univ := by
      rw [Set.image_univ, hf.surjective.range_eq]
    exact himg ▸ isConnected_univ.image f hf.continuous.continuousOn
  let K : ℕ → Set ℝ := fun n ↦ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
  let F : ℕ → Set X := fun n ↦ f '' K n
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦
    (isCompact_Icc.image hf.continuous).isClosed
  have hF_univ : (⋃ n : ℕ, F n) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨t, rfl⟩ := hf.surjective x
    obtain ⟨n, hn⟩ := exists_nat_ge |t|
    refine Set.mem_iUnion.mpr ⟨n, t, ?_, rfl⟩
    rw [Set.mem_Icc]
    exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  obtain ⟨n, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_univ
  let W : Set X := interior (F n)
  have hx₀F : x₀ ∈ F n := interior_subset hx₀
  obtain ⟨t₀, ht₀K, rfl⟩ := hx₀F
  have hpreW_sub : f ⁻¹' W ⊆ K n := fun t ht ↦ by
    obtain ⟨s, hsK, hsf⟩ := interior_subset ht
    exact hf.injective hsf ▸ hsK
  have hpreW_open : IsOpen (f ⁻¹' W) := isOpen_interior.preimage hf.continuous
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hpreW_open t₀ hx₀
  let r : ℝ := t₀ - δ / 2
  let s : ℝ := t₀ + δ / 2
  have hrs : r < s := by dsimp only [r, s]; linarith
  have hIoo_sub_W : Set.Ioo r s ⊆ f ⁻¹' W := fun t ht ↦ by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp only [r] at ht; linarith [ht.1], by dsimp only [s] at ht; linarith [ht.2]⟩
  have hIoo_sub_K : Set.Ioo r s ⊆ K n := hIoo_sub_W.trans hpreW_sub
  have _ : CompactSpace ↥(K n) := isCompact_iff_compactSpace.mp isCompact_Icc
  let fK : ↥(K n) → ↥(F n) := fun t ↦ ⟨f t.1, t.1, t.2, rfl⟩
  have hfK_cond : IsCondensation fK := by
    refine (isCondensation_iff fK).mpr ⟨(hf.continuous.comp continuous_subtype_val).subtype_mk _,
      fun t₁ t₂ h ↦ Subtype.ext (hf.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  let eK : ↥(K n) ≃ₜ ↥(F n) := hfK_cond.toHomeomorphOfCompactT2
  let jIoo : Set.Ioo r s → X := fun t ↦ f t.1
  have hjIoo_open : IsOpenMap jIoo := by
    intro U hUo
    obtain ⟨O, hOo, rfl⟩ := isOpen_induced_iff.mp hUo
    let O' : Set ℝ := O ∩ Set.Ioo r s
    have hO'_open : IsOpen O' := hOo.inter isOpen_Ioo
    have hO'_sub_W : O' ⊆ f ⁻¹' W := Set.inter_subset_right.trans hIoo_sub_W
    have hO'_sub_K : O' ⊆ K n := Set.inter_subset_right.trans hIoo_sub_K
    have himg_eq : jIoo '' (Subtype.val ⁻¹' O) = f '' O' := by
      ext y
      simp only [jIoo, O', Set.mem_image, Subtype.exists]
      exact ⟨fun ⟨t, htI, htO, hft⟩ ↦ ⟨t, ⟨htO, htI⟩, hft⟩,
        fun ⟨t, ⟨htO, htI⟩, hft⟩ ↦ ⟨t, htI, htO, hft⟩⟩
    rw [himg_eq]
    have heK_open : IsOpen (eK '' ((Subtype.val : ↥(K n) → ℝ) ⁻¹' O')) :=
      eK.isOpen_image.mpr (hO'_open.preimage continuous_subtype_val)
    obtain ⟨G, hGo, hGeq⟩ := isOpen_induced_iff.mp heK_open
    have hfO'_eq : f '' O' = G ∩ W := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨t, htO', rfl⟩
        refine ⟨?_, hO'_sub_W htO'⟩
        have hmem : eK ⟨t, hO'_sub_K htO'⟩ ∈ eK '' (Subtype.val ⁻¹' O') :=
          ⟨⟨t, hO'_sub_K htO'⟩, htO', rfl⟩
        rw [← hGeq] at hmem
        simpa [eK, fK] using hmem
      · rintro y ⟨hyG, hyW⟩
        have hyF : y ∈ F n := interior_subset hyW
        have hmem : (⟨y, hyF⟩ : ↥(F n)) ∈ Subtype.val ⁻¹' G := hyG
        rw [hGeq] at hmem
        obtain ⟨⟨t, htK⟩, htO', hteq⟩ := hmem
        have hval : (eK ⟨t, htK⟩).1 = y := congrArg Subtype.val hteq
        rw [hfK_cond.toHomeomorphOfCompactT2_apply] at hval
        exact ⟨t, htO', hval⟩
    rw [hfO'_eq]
    exact hGo.inter isOpen_interior
  have hjIoo_emb : Topology.IsOpenEmbedding jIoo :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hf.continuous.comp continuous_subtype_val)
      (hf.injective.comp Subtype.coe_injective) hjIoo_open
  let e₀ : ℝ → X := jIoo ∘ realHomeomorphIoo hrs
  have he₀_emb : Topology.IsOpenEmbedding e₀ :=
    hjIoo_emb.comp (realHomeomorphIoo hrs).isOpenEmbedding
  have hcov : ∀ x : X, ∃ e : ℝ → X, Topology.IsOpenEmbedding e ∧ x ∈ Set.range e := fun x ↦ by
    obtain ⟨h, hh⟩ := IsTopologicallyHomogeneous.exists_homeomorph_apply_eq (e₀ 0) x
    exact ⟨h ∘ e₀, h.isOpenEmbedding.comp he₀_emb, 0, hh⟩
  obtain ⟨eCircle⟩ := homeomorph_circle_of_compact_connected_openArcCover hcov
  exact not_condensesOnto_real_circle ((CondensesOnto.congr (Homeomorph.refl ℝ) eCircle).mp hcond)

/-- The real line $\mathbb{R}$ condenses onto an infinite compact Tychonoff space, yet does not
condense onto any compact Hausdorff topologically homogeneous space. -/
theorem real_condensesOnto_compact_and_not_compact_homogeneous :
    (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T35Space Y) (_ : Infinite Y),
      CondensesOnto ℝ Y) ∧
    ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [IsTopologicallyHomogeneous X], ¬ CondensesOnto ℝ X :=
  ⟨real_condensesOnto_compact_space, fun X _ _ _ _ ↦ not_real_condensesOnto_compact_homogeneous X⟩

/-- $\mathbb{R}$ does not condense onto any compact Hausdorff topological group $G$. -/
@[to_additive /-- $\mathbb{R}$ does not condense onto any compact Hausdorff additive topological
group $G$. -/]
theorem not_real_condensesOnto_compact_group (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] : ¬ CondensesOnto ℝ G := by
  have : IsTopologicallyHomogeneous G :=
    { exists_homeomorph_apply_eq := fun x y ↦
        ⟨Homeomorph.mulRight (x⁻¹ * y), mul_inv_cancel_left x y⟩ }
  exact not_real_condensesOnto_compact_homogeneous G

end RealCondensations


/-! ### 3. Products $\mathbb{Z} \times (\mathbb{S}^1)^\tau$ and Cardinalities $2^\kappa$ -/

section IntProdPiCircle

open Cardinal Function Set Topology

universe u v

/-- No countable topological sum $\bigoplus_{n \in \mathbb{N}} X_n$ of continua (compact connected
spaces) condenses onto a compact Hausdorff topologically homogeneous space $Y$. -/
theorem not_sigma_continuum_condensesOnto_compact_homogeneous {X : ℕ → Type*}
    [∀ n, TopologicalSpace (X n)] [∀ n, CompactSpace (X n)] [∀ n, ConnectedSpace (X n)]
    (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [IsTopologicallyHomogeneous Y] :
    ¬ CondensesOnto (Σ n : ℕ, X n) Y := by
  intro hcond
  obtain ⟨n₀, C₀, ⟨y₀, hy₀_eq⟩, hC₀_clopen, -⟩ :=
    (infinite_clopen_component_homeomorph_of_continuum_condensesOnto hcond).nonempty
  have hy₀_open : IsOpen (connectedComponent y₀) := hy₀_eq.symm ▸ hC₀_clopen.isOpen
  have hall_open : ∀ y : Y, IsOpen (connectedComponent y) := fun y ↦ by
    obtain ⟨h, hh⟩ := IsTopologicallyHomogeneous.exists_homeomorph_apply_eq y₀ y
    have himg : h '' connectedComponent y₀ = connectedComponent y := by
      refine Set.Subset.antisymm (hh ▸ h.continuous.image_connectedComponent_subset y₀)
        fun z hz ↦ ⟨h.symm z, ?_, h.apply_symm_apply z⟩
      have hmem := h.symm.continuous.mapsTo_connectedComponent y hz
      rwa [← hh, h.symm_apply_apply] at hmem
    exact himg ▸ h.isOpenMap _ hy₀_open
  obtain ⟨f, hf⟩ := (condensesOnto_iff (Σ n : ℕ, X n) Y).mp hcond
  let C : ℕ → Set Y := fun n ↦ (f ∘ Sigma.mk n) '' Set.univ
  have hC_cont : ∀ n : ℕ, IsContinuum (C n) := fun n ↦
    isContinuum_univ.image (hf.continuous.comp continuous_sigmaMk).continuousOn
  have hC_disj : Pairwise (Disjoint on C) := fun m n hmn ↦ by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x₁, -, rfl⟩ ⟨x₂, -, hx₂⟩
    exact hmn (Sigma.ext_iff.mp (hf.injective hx₂)).1.symm
  have hC_cov : (⋃ n : ℕ, C n) = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨⟨n, x⟩, rfl⟩ := hf.surjective y
    exact Set.mem_iUnion.mpr ⟨n, x, Set.mem_univ x, rfl⟩
  have hC_open : ∀ n : ℕ, IsOpen (C n) := fun n ↦ by
    let y : Y := f ⟨n, Classical.arbitrary (X n)⟩
    have hy : y ∈ C n := ⟨Classical.arbitrary (X n), Set.mem_univ _, rfl⟩
    rw [← connectedComponent_eq_of_continuum_partition hC_cont hC_disj hC_cov n hy]
    exact hall_open y
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover C hC_open
    (fun y _ ↦ hC_cov ▸ Set.mem_univ y)
  let m : ℕ := s.sup id + 1
  have hm_not : m ∉ s := fun hms ↦
    Nat.not_succ_le_self (s.sup id) (Finset.le_sup (f := id) hms)
  let z : Y := f ⟨m, Classical.arbitrary (X m)⟩
  have hzs := hs (Set.mem_univ z)
  simp only [Set.mem_iUnion] at hzs
  obtain ⟨n, hns, hzn⟩ := hzs
  have hmn : m ≠ n := fun hEq ↦ hm_not (hEq ▸ hns)
  exact Set.disjoint_left.mp (hC_disj hmn) ⟨Classical.arbitrary (X m), Set.mem_univ _, rfl⟩ hzn

private def sigmaNatHomeomorphDiscreteProd {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    (e : ℕ ≃ D) (Z : Type*) [TopologicalSpace Z] : (Σ _ : ℕ, Z) ≃ₜ D × Z where
  toFun p := (e p.1, p.2)
  invFun q := ⟨e.symm q.1, q.2⟩
  left_inv p := by cases p; simp
  right_inv q := by cases q; simp
  continuous_toFun := continuous_sigma fun _ ↦ by
    dsimp only
    exact continuous_const.prodMk continuous_id
  continuous_invFun := by
    rw [continuous_def]
    intro U hUo
    rw [isOpen_sigma_iff] at hUo
    have hpre : (fun q : D × Z ↦ (⟨e.symm q.1, q.2⟩ : Σ _ : ℕ, Z)) ⁻¹' U =
        ⋃ n : ℕ, ({e n} : Set D) ×ˢ (Sigma.mk n ⁻¹' U) := by
      ext ⟨d, z⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨e.symm d, (e.apply_symm_apply d).symm, h⟩,
        fun ⟨n, hd, hz⟩ ↦ by subst hd; simpa using hz⟩
    rw [hpre]
    exact isOpen_iUnion fun n ↦ (isOpen_discrete _).prod (hUo n)

/-- For every index type $I$, `Multiplicative ℤ × (I → Circle)` is an infinite locally compact
Tychonoff topological group. -/
theorem locallyCompact_t35_group_int_prod_pi_circle (I : Type u) :
    IsTopologicalGroup (Multiplicative ℤ × (I → Circle)) ∧
      LocallyCompactSpace (Multiplicative ℤ × (I → Circle)) ∧
      T35Space (Multiplicative ℤ × (I → Circle)) ∧
      Infinite (Multiplicative ℤ × (I → Circle)) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- For every infinite index type $I$, `#(Multiplicative ℤ × (I → Circle)) = 2 ^ #I`. -/
theorem cardinalMk_int_prod_pi_circle (I : Type u) [Infinite I] :
    #(Multiplicative ℤ × (I → Circle)) = (2 : Cardinal.{u}) ^ #I := by
  have hI : Cardinal.aleph0 ≤ #I := Cardinal.aleph0_le_mk I
  have hpow : Cardinal.aleph0 ≤ (2 : Cardinal.{u}) ^ #I := hI.trans (Cardinal.cantor #I).le
  have hZ : #(Multiplicative ℤ) = Cardinal.aleph0 :=
    (Cardinal.mk_congr Multiplicative.toAdd).trans Cardinal.mk_int
  have htorus : #(I → Circle) = (2 : Cardinal.{u}) ^ #I := by
    rw [Cardinal.mk_arrow, cardinalMk_circle, ← Cardinal.two_power_aleph0, Cardinal.lift_power,
      Cardinal.lift_ofNat, Cardinal.lift_aleph0, Cardinal.lift_id', ← Cardinal.power_mul,
      Cardinal.mul_eq_right hI hI Cardinal.aleph0_ne_zero]
  calc
    #(Multiplicative ℤ × (I → Circle)) =
        Cardinal.lift.{u, 0} #(Multiplicative ℤ) * Cardinal.lift.{0, u} #(I → Circle) :=
      Cardinal.mk_prod _ _
    _ = Cardinal.aleph0.{u} * (2 : Cardinal.{u}) ^ #I := by
      rw [hZ, Cardinal.lift_aleph0, Cardinal.lift_id', htorus]
    _ = (2 : Cardinal.{u}) ^ #I :=
      Cardinal.mul_eq_right hpow hpow Cardinal.aleph0_ne_zero

/-- For every infinite index type $I$, `#(ℤ × (I → Circle)) = 2 ^ #I`. -/
theorem cardinalMk_addInt_prod_pi_circle (I : Type u) [Infinite I] :
    #(ℤ × (I → Circle)) = (2 : Cardinal.{u}) ^ #I := by
  rw [← cardinalMk_int_prod_pi_circle I]
  exact Cardinal.mk_congr (Equiv.prodCongr Multiplicative.ofAdd (Equiv.refl _))

/-- For every index type $I$, `Multiplicative ℤ × (I → Circle)` condenses onto an infinite compact
Tychonoff space of the same cardinality (via Parhomenko's theorem). -/
theorem condensesOnto_compact_int_prod_pi_circle (I : Type u) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T35Space Y) (_ : Infinite Y),
      CondensesOnto (Multiplicative ℤ × (I → Circle)) Y ∧
        #Y = #(Multiplicative ℤ × (I → Circle)) := by
  obtain ⟨Y, tY, hcomp, _, ht35, hcond, hcard⟩ :=
    exists_compact_t2_condensesOnto_of_locallyCompact (Multiplicative ℤ × (I → Circle))
  obtain ⟨f, hf⟩ := (condensesOnto_iff (Multiplicative ℤ × (I → Circle)) Y).mp hcond
  have hinf : Infinite Y := Infinite.of_injective f hf.injective
  exact ⟨Y, tY, hcomp, ht35, hinf, hcond, hcard⟩

/-- For every index type $I$, `Multiplicative ℤ × (I → Circle)` does not condense onto any compact
Hausdorff topologically homogeneous space $X$. -/
theorem not_int_prod_pi_circle_condensesOnto_compact_homogeneous (I : Type u) (X : Type v)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [IsTopologicallyHomogeneous X] :
    ¬ CondensesOnto (Multiplicative ℤ × (I → Circle)) X := by
  intro hcond
  let e : (Σ _ : ℕ, (I → Circle)) ≃ₜ Multiplicative ℤ × (I → Circle) :=
    sigmaNatHomeomorphDiscreteProd (Equiv.intEquivNat.symm.trans Multiplicative.ofAdd) (I → Circle)
  exact not_sigma_continuum_condensesOnto_compact_homogeneous X
    ((CondensesOnto.congr e.symm (Homeomorph.refl X)).mp hcond)

/-- For every index type $I$, `ℤ × (I → Circle)` does not condense onto any compact Hausdorff
topologically homogeneous space $X$. -/
theorem not_addInt_prod_pi_circle_condensesOnto_compact_homogeneous (I : Type u) (X : Type v)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [IsTopologicallyHomogeneous X] :
    ¬ CondensesOnto (ℤ × (I → Circle)) X := by
  intro hcond
  let e : (Σ _ : ℕ, (I → Circle)) ≃ₜ ℤ × (I → Circle) :=
    sigmaNatHomeomorphDiscreteProd Equiv.intEquivNat.symm (I → Circle)
  exact not_sigma_continuum_condensesOnto_compact_homogeneous X
    ((CondensesOnto.congr e.symm (Homeomorph.refl X)).mp hcond)

/-- For every index type $I$, `Multiplicative ℤ × (I → Circle)` does not condense onto any compact
Hausdorff topological group $H$. -/
@[to_additive not_int_prod_pi_circle_condensesOnto_compact_addGroup
/-- For every index type $I$, `ℤ × (I → Circle)` does not condense onto any compact Hausdorff
additive topological group $H$. -/]
theorem not_int_prod_pi_circle_condensesOnto_compact_group (I : Type u) (H : Type v) [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] :
    ¬ CondensesOnto (Multiplicative ℤ × (I → Circle)) H := by
  have : IsTopologicallyHomogeneous H :=
    { exists_homeomorph_apply_eq := fun x y ↦
        ⟨Homeomorph.mulRight (x⁻¹ * y), mul_inv_cancel_left x y⟩ }
  exact not_int_prod_pi_circle_condensesOnto_compact_homogeneous I H

/-- For every infinite cardinal $\kappa \ge \aleph_0$, there exists an infinite locally compact
Tychonoff topological group $G$ of cardinality $2^\kappa$ that condenses onto a compact Tychonoff
space, but does not condense onto any compact Tychonoff topologically homogeneous space or compact
Tychonoff topological group. -/
theorem exists_locallyCompact_group_two_pow_condensesOnto_compact_not_compact_group
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) :
    ∃ (G : Type u) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T35Space G) (_ : Infinite G),
      #G = (2 : Cardinal.{u}) ^ κ ∧
      (∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T35Space Y),
        CondensesOnto G Y) ∧
      (∀ (H : Type u) [TopologicalSpace H] [CompactSpace H] [T35Space H]
        [IsTopologicallyHomogeneous H], ¬ CondensesOnto G H) ∧
      (∀ (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
        [T35Space H], ¬ CondensesOnto G H) := by
  let I : Type u := κ.ord.ToType
  have hI_card : #I = κ := Cardinal.mk_ord_toType κ
  have hI_inf : Infinite I := Cardinal.infinite_iff.mpr (hI_card ▸ hκ)
  let G : Type u := Multiplicative ℤ × (I → Circle)
  obtain ⟨Y, tY, hYcomp, hYt35, _, hYcond, -⟩ := condensesOnto_compact_int_prod_pi_circle I
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_, ⟨Y, tY, hYcomp, hYt35, hYcond⟩,
    fun H _ _ _ _ ↦ not_int_prod_pi_circle_condensesOnto_compact_homogeneous I H,
    fun H _ _ _ _ _ ↦ not_int_prod_pi_circle_condensesOnto_compact_group I H⟩
  rw [cardinalMk_int_prod_pi_circle I, hI_card]

/-- Additive counterpart in `Papers.arxiv_2511_13850` of
`exists_locallyCompact_group_two_pow_condensesOnto_compact_not_compact_group`,
witnessed by `Additive (Multiplicative ℤ × (κ.ord.ToType → Circle))`. -/
theorem exists_locallyCompact_addGroup_two_pow_condensesOnto_compact_not_addGroup
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) :
    ∃ (G : Type u) (_ : AddGroup G) (_ : TopologicalSpace G) (_ : IsTopologicalAddGroup G)
      (_ : LocallyCompactSpace G) (_ : T35Space G) (_ : Infinite G),
      #G = (2 : Cardinal.{u}) ^ κ ∧
      (∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T35Space Y),
        CondensesOnto G Y) ∧
      (∀ (H : Type u) [TopologicalSpace H] [CompactSpace H] [T35Space H]
        [IsTopologicallyHomogeneous H], ¬ CondensesOnto G H) ∧
      (∀ (H : Type u) [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [CompactSpace H]
        [T35Space H], ¬ CondensesOnto G H) := by
  obtain ⟨G, _, _, _, _, _, _, hcard, ⟨Y, tY, hYcomp, hYt35, hYcond⟩, hnhom, _⟩ :=
    exists_locallyCompact_group_two_pow_condensesOnto_compact_not_compact_group hκ
  let A : Type u := Additive G
  let e : A ≃ₜ G :=
    { toEquiv := Additive.toMul
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  have hA_loc : LocallyCompactSpace A := e.symm.isClosedEmbedding.locallyCompactSpace
  have hA_t35 : T35Space A := e.isEmbedding.t35Space
  have hA_inf : Infinite A := Infinite.of_injective e.symm e.symm.injective
  refine ⟨A, inferInstance, inferInstance, inferInstance, hA_loc, hA_t35, hA_inf,
    (Cardinal.mk_congr e.toEquiv).trans hcard,
    ⟨Y, tY, hYcomp, hYt35, e.condensesOnto.trans hYcond⟩,
    fun H _ _ _ _ hcond ↦ hnhom H (e.symm.condensesOnto.trans hcond),
    fun H _ _ _ _ _ hcond ↦ hnhom H (e.symm.condensesOnto.trans hcond)⟩

end IntProdPiCircle

end Papers.arxiv_2511_13850
