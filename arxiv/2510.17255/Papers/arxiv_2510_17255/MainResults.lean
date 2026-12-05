module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. Bautista, W. Jung, C. A. Morales,
"Characterizing expansivity through C*-algebras", arXiv:2510.17255 (v1),
https://arxiv.org/abs/2510.17255. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Dynamics.TopologicalAnosovRigidity.HyperbolicTorus.Hyperbolic
public import Papers.arxiv_2510_17255.PreliminaryLemmas
public import Papers.arxiv_2510_17255.SubalgebraAndConjugacy

import PaperLib.Dynamics.Topological.UtzFinite

/-!
# Main Theorems on Expansive Observables, Periodic Points, and Dynamical Witnesses

This module assembles the main structural theorems, periodic-point and continuum corollaries, and
concrete dynamical witnesses from Section 1 and Section 3 of S. Bautista, W. Jung, and
C. A. Morales, *Characterizing expansivity through $C^*$-algebras* (`arXiv:2510.17255v1`).

For any self-homeomorphism $f : X \simeq_t X$ of a compact metric space $X$, we establish the full
five-part structure theorem for the expansive-observable algebra $\mathrm{Exp}(f) \subseteq
C(X, \mathbb{C})$: its $\boldsymbol{\Sigma}^0_2$ ($F_\sigma$) subalgebra structure, the extreme
regimes $\mathrm{Exp}(f) = \mathrm{Const}(X)$ (under two-sided equicontinuity on preconnected
spaces) and $\mathrm{Exp}(f) = C(X, \mathbb{C})$ (under two-sided expansivity), topological
conjugacy invariance, countability of periodic-point level sets, and existence of distinct
observable-asymptotic points on infinite spaces. From this observable-algebraic framework we deduce
that every two-sided expansive homeomorphism of a compact metric space has countably many periodic
points, and that any continuum carrying a simultaneously expansive and equicontinuous homeomorphism
reduces to a singleton (with sharpness on a finite disconnected space). Finally, we instantiate the
positive and connected-equicontinuous regimes on Arnold's cat map on $\mathbb{T}^2$ and rigid
rotations on $\mathbb{R} / \mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2510_17255.expansiveSubalgebra_eq_bot_of_isTwoSidedEquicontinuous`: collapse of
  `Papers.arxiv_2510_17255.expansiveSubalgebra f` to $\bot$ under two-sided equicontinuity on a
  preconnected pseudometric space.
- `Papers.arxiv_2510_17255.periodicPts_eq_iUnion_fixedPoints_zpow`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.countable_image_periodicPts`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.countable_intersectingLevelSets_periodicPts`:
  decomposition $\mathrm{Per}(f) = \bigcup_{k > 0} \mathrm{Fix}(f^k)$ and countability of
  periodic-point values and intersecting level sets of any expansive observable on a compact
  pseudometric space.
- `Papers.arxiv_2510_17255.IsExpansiveObservable.exists_ne_mem_observableStableSet_of_infinite`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.exists_ne_mem_observableUnstableSet_of_infinite`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.exists_ne_tendsto_norm_sub_zero_of_infinite`:
  existence of distinct points in $W^s(x, \varphi)$ and $W^u(x, \varphi)$ on infinite compact
  metric spaces.
- `Papers.arxiv_2510_17255.expansiveObservables_properties`: bundled five-part structure theorem
  for $\mathrm{Exp}(f)$ on compact metric spaces.
- `Papers.arxiv_2510_17255.countable_periodicPts_of_isTwoSidedExpansive`: countability of
  $\mathrm{Per}(f)$ for two-sided expansive homeomorphisms of compact metric spaces via
  closed-subset observable-image countability and $\mathrm{Exp}(f) = C(X, \mathbb{C})$.
- `Papers.arxiv_2510_17255.subsingleton_of_isTwoSidedExpansive_of_isTwoSidedEquicontinuous`,
  `Papers.arxiv_2510_17255`
  `.exists_singleton_univ_of_isTwoSidedExpansive_of_isTwoSidedEquicontinuous`,
  `Papers.arxiv_2510_17255`
  `.exists_nontrivial_compact_isTwoSidedExpansive_and_isTwoSidedEquicontinuous`:
  degeneracy of preconnected/connected metric spaces (in particular continua) admitting an expansive
  equicontinuous homeomorphism, and disconnected two-point sharpness witness.
- `Papers.arxiv_2510_17255.expansiveObservables_toralAuto_catMap`,
  `Papers.arxiv_2510_17255.isPseudoexpansive_toralAuto_catMap`,
  `Papers.arxiv_2510_17255.countable_and_dense_periodicPts_toralAuto_catMap`,
  `Papers.arxiv_2510_17255.exists_ne_tendsto_norm_sub_zero_toralAuto_catMap`,
  `Papers.arxiv_2510_17255.toralAuto_catMap_observable_witness`,
  `Papers.arxiv_2510_17255.expansiveObservables_addLeft_unitAddCircle`: concrete intended-domain
  witnesses on Arnold's cat map (`Dynamics.EuclideanTorus 2`) and rigid circle rotations
  (`Dynamics.UnitAddCircle`).

## Source correspondence

Corresponds to `arXiv:2510.17255v1` (Section 1, lines 300–365, and Section 3, lines 765–800):

- Section 1 & Section 3, structure theorem for $\mathrm{Exp}(f)$ (`\label{perra}`, lines 300–321 &
  769–784; `\eqref{es}`, line 774; `\eqref{robador}`, line 317):
  `Papers.arxiv_2510_17255.expansiveSubalgebra_eq_bot_of_isTwoSidedEquicontinuous`,
  `Papers.arxiv_2510_17255.periodicPts_eq_iUnion_fixedPoints_zpow`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.countable_image_periodicPts`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.countable_intersectingLevelSets_periodicPts`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.exists_ne_mem_observableStableSet_of_infinite`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.exists_ne_mem_observableUnstableSet_of_infinite`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.exists_ne_tendsto_norm_sub_zero_of_infinite`,
  `Papers.arxiv_2510_17255.expansiveObservables_properties`.
- Section 1 & Section 3, countability of periodic points (`\label{c}`, line 325 & lines 788–792):
  `Papers.arxiv_2510_17255.countable_periodicPts_of_isTwoSidedExpansive`.
- Section 1 & Section 3, continuum degeneracy under expansivity and equicontinuity (`\label{c1}`,
  lines 330–335 & 795–797):
  `Papers.arxiv_2510_17255.subsingleton_of_isTwoSidedExpansive_of_isTwoSidedEquicontinuous`,
  `Papers.arxiv_2510_17255`
  `.exists_singleton_univ_of_isTwoSidedExpansive_of_isTwoSidedEquicontinuous`,
  `Papers.arxiv_2510_17255`
  `.exists_nontrivial_compact_isTwoSidedExpansive_and_isTwoSidedEquicontinuous`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_17255

open Dynamics PaperLib

/-! ### 1. Periodic-point level sets, asymptotic pairs, and bundled properties of
$\mathrm{Exp}(f)$ -/

section EquicontinuousSubalgebra

/-- On a preconnected pseudometric space, `Papers.arxiv_2510_17255.expansiveSubalgebra f` equals
$\bot$ whenever $f$ is two-sided equicontinuous. -/
theorem expansiveSubalgebra_eq_bot_of_isTwoSidedEquicontinuous {X : Type*} [PseudoMetricSpace X]
    [PreconnectedSpace X] {f : X ≃ₜ X} (hf : IsTwoSidedEquicontinuous f) :
    expansiveSubalgebra f = ⊥ := by
  apply SetLike.coe_injective
  rw [coe_expansiveSubalgebra, coe_bot_subalgebra_eq_constObservables]
  exact expansiveObservables_eq_constObservables_of_isTwoSidedEquicontinuous hf

end EquicontinuousSubalgebra

section PeriodicPointsUnion

variable {X : Type*} [TopologicalSpace X]

/-- For any self-homeomorphism $f : X \simeq_t X$, the set of periodic points of $f$ equals the
countable union $\bigcup_{k > 0} \mathrm{Fix}(f^k)$ over all positive integer iterates. -/
theorem periodicPts_eq_iUnion_fixedPoints_zpow (f : X ≃ₜ X) :
    Function.periodicPts ⇑f = ⋃ k : {k : ℕ // 0 < k}, Function.fixedPoints ⇑(f ^ (k.1 : ℤ)) := by
  ext x
  simp only [Function.mem_periodicPts, Set.mem_iUnion, Subtype.exists, Function.mem_fixedPoints,
    Function.IsPeriodicPt, Function.IsFixedPt, homeomorph_zpow_natCast_eq_iterate, gt_iff_lt,
    exists_prop]

end PeriodicPointsUnion

section PeriodicPointLevelSets

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- On a compact pseudometric space, every expansive observable $\varphi \in \mathrm{Exp}(f)$ of a
self-homeomorphism $f : X \simeq_t X$ takes at most countably many values on $\mathrm{Per}(f)$. -/
theorem IsExpansiveObservable.countable_image_periodicPts {f : X ≃ₜ X} {φ : C(X, ℂ)}
    (hφ : IsExpansiveObservable f φ) : (φ '' Function.periodicPts ⇑f).Countable := by
  rw [periodicPts_eq_iUnion_fixedPoints_zpow, Set.image_iUnion]
  exact Set.countable_iUnion fun k ↦
    (hφ.zpow (Nat.cast_ne_zero.mpr k.2.ne')).finite_image_fixedPoints.countable

/-- On a compact pseudometric space, the set $\mathrm{Per}(f)$ of periodic points of
$f : X \simeq_t X$ intersects at most countably many level sets of any expansive observable
$\varphi \in \mathrm{Exp}(f)$. -/
theorem IsExpansiveObservable.countable_intersectingLevelSets_periodicPts {f : X ≃ₜ X}
    {φ : C(X, ℂ)} (hφ : IsExpansiveObservable f φ) :
    (intersectingLevelSets φ (Function.periodicPts ⇑f)).Countable :=
  countable_intersectingLevelSets_iff_countable_image.mpr hφ.countable_image_periodicPts

end PeriodicPointLevelSets

section InfiniteObservableStablePairs

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Infinite X]

/-- On an infinite compact metric space, every expansive observable $\varphi \in \mathrm{Exp}(f)$ of
a self-homeomorphism $f : X \simeq_t X$ admits distinct points $x \ne y$ in $X$ with
$y \in W^s(x, \varphi)$. -/
theorem IsExpansiveObservable.exists_ne_mem_observableStableSet_of_infinite {f : X ≃ₜ X}
    {φ : C(X, ℂ)} (hφ : IsExpansiveObservable f φ) :
    ∃ x y : X, x ≠ y ∧ y ∈ observableStableSet f x φ := by
  obtain ⟨ε, hε, hsub⟩ := hφ.exists_pos_localStableSet_and_localUnstableSet_subset
  obtain ⟨x, y, hne, hy⟩ := exists_ne_mem_localStableSet_of_infinite f hε
  exact ⟨x, y, hne, (hsub x).1 hy⟩

/-- On an infinite compact metric space, every expansive observable $\varphi \in \mathrm{Exp}(f)$ of
a self-homeomorphism $f : X \simeq_t X$ admits distinct points $x \ne y$ in $X$ with
$y \in W^u(x, \varphi)$. -/
theorem IsExpansiveObservable.exists_ne_mem_observableUnstableSet_of_infinite {f : X ≃ₜ X}
    {φ : C(X, ℂ)} (hφ : IsExpansiveObservable f φ) :
    ∃ x y : X, x ≠ y ∧ y ∈ observableUnstableSet f x φ := by
  obtain ⟨ε, hε, hsub⟩ := hφ.exists_pos_localStableSet_and_localUnstableSet_subset
  obtain ⟨x, y, hne, hy⟩ := exists_ne_mem_localUnstableSet_of_infinite f hε
  exact ⟨x, y, hne, (hsub x).2 hy⟩

/-- On an infinite compact metric space, for every expansive observable
$\varphi \in \mathrm{Exp}(f)$ of $f : X \simeq_t X$ there exist distinct points $x \ne y$ in $X$
such that $\|\varphi(f^{[n]}(x)) - \varphi(f^{[n]}(y))\| \to 0$ as $n \to \infty$. -/
theorem IsExpansiveObservable.exists_ne_tendsto_norm_sub_zero_of_infinite {f : X ≃ₜ X}
    {φ : C(X, ℂ)} (hφ : IsExpansiveObservable f φ) :
    ∃ x y : X, x ≠ y ∧
      Filter.Tendsto (fun n : ℕ ↦ ‖φ ((⇑f)^[n] x) - φ ((⇑f)^[n] y)‖) Filter.atTop (nhds 0) := by
  obtain ⟨x, y, hne, hy⟩ := hφ.exists_ne_mem_observableStableSet_of_infinite
  refine ⟨x, y, hne, ?_⟩
  simpa only [mem_observableStableSet_iff, homeomorph_zpow_natCast_eq_iterate] using hy

end InfiniteObservableStablePairs

section BundledMainProperties

/-- Five-part structural summary for the expansive-observable algebra $\mathrm{Exp}(f)$ of a
self-homeomorphism $f : X \simeq_t X$ of a compact metric space $X$:
1. $\mathrm{Exp}(f)$ is an $F_\sigma$ (`Descriptive.IsBoldfaceSigma0 2`) $\mathbb{C}$-subalgebra of
   $C(X, \mathbb{C})$;
2. $\mathrm{Const}(X) \subseteq \mathrm{Exp}(f) \subseteq C(X, \mathbb{C})$, with
   $\mathrm{Exp}(f) = \mathrm{Const}(X)$ when $X$ is preconnected and $f$ is two-sided
   equicontinuous, and $\mathrm{Exp}(f) = C(X, \mathbb{C})$ when $f$ is two-sided expansive;
3. the subalgebra assignment $g \mapsto \mathrm{Exp}(g)$ on $X \simeq_t X$ is invariant under
   topological conjugacy;
4. $\mathrm{Per}(f)$ intersects at most countably many level sets of every $\varphi \in
   \mathrm{Exp}(f)$;
5. if $X$ is infinite, every $\varphi \in \mathrm{Exp}(f)$ admits distinct points $x \ne y$ with
   $\|\varphi(f^{[n]}(x)) - \varphi(f^{[n]}(y))\| \to 0$ as $n \to \infty$. -/
theorem expansiveObservables_properties {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X ≃ₜ X) :
    (Descriptive.IsBoldfaceSigma0 2 (expansiveObservables f) ∧
        (expansiveSubalgebra f : Set C(X, ℂ)) = expansiveObservables f) ∧
      (constObservables X ⊆ expansiveObservables f ∧
        expansiveObservables f ⊆ Set.univ ∧
        (PreconnectedSpace X → IsTwoSidedEquicontinuous f →
          expansiveObservables f = constObservables X) ∧
        (IsTwoSidedExpansive f → expansiveObservables f = Set.univ)) ∧
      IsConjugacyInvariantSubalgebraMap (expansiveSubalgebra (X := X)) ∧
      (∀ φ ∈ expansiveObservables f,
        (intersectingLevelSets φ (Function.periodicPts ⇑f)).Countable) ∧
      (Infinite X → ∀ φ ∈ expansiveObservables f, ∃ x y : X, x ≠ y ∧
        Filter.Tendsto (fun n : ℕ ↦ ‖φ ((⇑f)^[n] x) - φ ((⇑f)^[n] y)‖)
          Filter.atTop (nhds 0)) :=
  ⟨⟨isBoldfaceSigma0_two_expansiveObservables f, coe_expansiveSubalgebra f⟩,
    ⟨constObservables_subset_expansiveObservables f, Set.subset_univ _,
      fun _ hf ↦ expansiveObservables_eq_constObservables_of_isTwoSidedEquicontinuous hf,
      fun hf ↦ expansiveObservables_eq_univ_of_isTwoSidedExpansive hf⟩,
    isConjugacyInvariantSubalgebraMap_expansiveSubalgebra,
    fun _ hφ ↦ (mem_expansiveObservables_iff.mp hφ).countable_intersectingLevelSets_periodicPts,
    fun _ _ hφ ↦
      (mem_expansiveObservables_iff.mp hφ).exists_ne_tendsto_norm_sub_zero_of_infinite⟩

end BundledMainProperties

/-! ### 2. Countability of periodic points and continuum degeneracy -/

section PeriodicPointsAndContinuumCorollaries

/-- Every two-sided expansive self-homeomorphism $f : X \simeq_t X$ of a compact metric space $X$
has at most countably many periodic points. -/
theorem countable_periodicPts_of_isTwoSidedExpansive {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X ≃ₜ X} (hf : IsTwoSidedExpansive f) : (Function.periodicPts ⇑f).Countable := by
  have huniv : expansiveObservables f = Set.univ :=
    expansiveObservables_eq_univ_of_isTwoSidedExpansive hf
  rw [periodicPts_eq_iUnion_fixedPoints_zpow]
  refine Set.countable_iUnion fun k ↦ ?_
  have hclosed : IsClosed (Function.fixedPoints ⇑(f ^ (k.1 : ℤ))) :=
    isClosed_eq (f ^ (k.1 : ℤ)).continuous continuous_id
  refine countable_of_isClosed_of_forall_image_countable hclosed fun φ ↦ ?_
  have hφ : IsExpansiveObservable f φ :=
    mem_expansiveObservables_iff.mp (huniv ▸ Set.mem_univ φ)
  have hsub : Function.fixedPoints ⇑(f ^ (k.1 : ℤ)) ⊆ Function.periodicPts ⇑f := by
    rw [periodicPts_eq_iUnion_fixedPoints_zpow]
    exact Set.subset_iUnion (fun i : {n : ℕ // 0 < n} ↦ Function.fixedPoints ⇑(f ^ (i.1 : ℤ))) k
  exact countable_intersectingLevelSets_iff_countable_image.mp
    (hφ.countable_intersectingLevelSets_periodicPts.mono (intersectingLevelSets_mono hsub))

/-- Any preconnected metric space $X$ carrying a self-homeomorphism $f : X \simeq_t X$ that is
simultaneously two-sided expansive and two-sided equicontinuous is a subsingleton. -/
theorem subsingleton_of_isTwoSidedExpansive_of_isTwoSidedEquicontinuous {X : Type*} [MetricSpace X]
    [PreconnectedSpace X] {f : X ≃ₜ X} (hexp : IsTwoSidedExpansive f)
    (hequi : IsTwoSidedEquicontinuous f) : Subsingleton X := by
  have hconst : (Set.univ : Set C(X, ℂ)) = constObservables X :=
    (expansiveObservables_eq_univ_of_isTwoSidedExpansive hexp).symm.trans
      (expansiveObservables_eq_constObservables_of_isTwoSidedEquicontinuous hequi)
  refine ⟨fun x y ↦ ?_⟩
  let φ : C(X, ℂ) :=
    ⟨fun z ↦ (dist x z : ℂ), Complex.continuous_ofReal.comp (continuous_const.dist continuous_id)⟩
  have hφ_const : φ ∈ constObservables X := hconst ▸ Set.mem_univ φ
  have heq : φ x = φ y := mem_constObservables_iff_forall_eq.mp hφ_const x y
  have hdist : dist x y = 0 := by
    simpa only [φ, ContinuousMap.coe_mk, dist_self, Complex.ofReal_zero] using
      (Complex.ofReal_injective heq).symm
  exact dist_eq_zero.mp hdist

/-- Every connected metric space (in particular, every continuum) $X$ carrying a self-homeomorphism
$f : X \simeq_t X$ that is simultaneously two-sided expansive and two-sided equicontinuous reduces
to a single point. -/
theorem exists_singleton_univ_of_isTwoSidedExpansive_of_isTwoSidedEquicontinuous {X : Type*}
    [MetricSpace X] [ConnectedSpace X] {f : X ≃ₜ X}
    (hexp : IsTwoSidedExpansive f) (hequi : IsTwoSidedEquicontinuous f) :
    ∃ x : X, (Set.univ : Set X) = {x} := by
  have : Subsingleton X :=
    subsingleton_of_isTwoSidedExpansive_of_isTwoSidedEquicontinuous hexp hequi
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact ⟨x, Set.ext fun y ↦ ⟨fun _ ↦ Set.mem_singleton_iff.mpr (Subsingleton.elim y x),
    fun _ ↦ Set.mem_univ y⟩⟩

/-- Sharpness of the connectedness hypothesis: on the disconnected two-point compact metric space
`Set.Icc (0 : ℤ) 1`, the identity homeomorphism is simultaneously two-sided expansive and two-sided
equicontinuous while the ambient space is nontrivial. -/
theorem exists_nontrivial_compact_isTwoSidedExpansive_and_isTwoSidedEquicontinuous :
    Nontrivial (Set.Icc (0 : ℤ) 1) ∧
      IsTwoSidedExpansive (Homeomorph.refl (Set.Icc (0 : ℤ) 1)) ∧
      IsTwoSidedEquicontinuous (Homeomorph.refl (Set.Icc (0 : ℤ) 1)) := by
  refine ⟨⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩, fun h ↦
      zero_ne_one (congrArg Subtype.val h)⟩, ?_,
    isTwoSidedEquicontinuous_of_isometry (Isometry.of_dist_eq fun _ _ ↦ rfl)⟩
  refine isTwoSidedExpansive_iff.mpr ⟨1 / 2, isTwoSidedExpansiveWith_iff.mpr
    ⟨by norm_num, fun x y hxy ↦ Subtype.ext ?_⟩⟩
  by_contra hne
  have h0 : dist (x : ℤ) (y : ℤ) ≤ 1 / 2 := by
    simpa only [zpow_zero, Homeomorph.one_apply, Subtype.dist_eq] using hxy 0
  linarith [Int.pairwise_one_le_dist hne]

end PeriodicPointsAndContinuumCorollaries

/-! ### 3. Concrete intended-domain witnesses: Arnold's cat map and rigid circle rotations -/

section ConcreteWitnesses

private lemma infinite_euclideanTorus_two : Infinite (EuclideanTorus 2) := by
  have : Infinite UnitAddCircle :=
    Infinite.of_injective (fun n : ℕ ↦ (((1 : ℝ) / ((n : ℝ) + 2) : ℝ) : UnitAddCircle)) <| by
      intro m n hmn
      have hm_lt : (1 : ℝ) / ((m : ℝ) + 2) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have hn_lt : (1 : ℝ) / ((n : ℝ) + 2) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hmn)
      rw [zsmul_eq_mul, mul_one] at hk
      have hk_abs : |(k : ℝ)| < 1 := by
        rw [hk, abs_lt]
        refine ⟨by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity],
          by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]⟩
      have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hk_abs)
      have heq_real : (1 : ℝ) / ((m : ℝ) + 2) = (1 : ℝ) / ((n : ℝ) + 2) := by
        have : (1 : ℝ) / ((m : ℝ) + 2) - (1 : ℝ) / ((n : ℝ) + 2) = 0 := by
          rw [← hk, hk0, Int.cast_zero]
        linarith
      have hdenom : (m : ℝ) + 2 = (n : ℝ) + 2 := by
        simpa only [one_div] using inv_inj.mp (by simpa only [one_div] using heq_real)
      exact Nat.cast_injective (R := ℝ) (by linarith)
  exact Infinite.of_injective
    (fun z : UnitAddCircle ↦ (euclideanTorusHomeomorphUnitAddTorus 2).symm (fun _ ↦ z))
    fun a b hab ↦ congrFun ((euclideanTorusHomeomorphUnitAddTorus 2).symm.injective hab) 0

/-- Every continuous complex-valued observable on `Dynamics.EuclideanTorus 2` is expansive for
Arnold's cat map toral automorphism `Dynamics.toralAuto Dynamics.abs_det_catMap`. -/
theorem expansiveObservables_toralAuto_catMap :
    expansiveObservables (toralAuto abs_det_catMap) = Set.univ :=
  expansiveObservables_eq_univ_of_isTwoSidedExpansive isTwoSidedExpansive_toralAuto_catMap

/-- Arnold's cat map toral automorphism `Dynamics.toralAuto Dynamics.abs_det_catMap` on
`Dynamics.EuclideanTorus 2` is pseudoexpansive. -/
theorem isPseudoexpansive_toralAuto_catMap :
    IsPseudoexpansive (toralAuto abs_det_catMap) :=
  isPseudoexpansive_of_expansiveObservables_eq_univ expansiveObservables_toralAuto_catMap

/-- Periodic points of Arnold's cat map `Dynamics.toralAuto Dynamics.abs_det_catMap` on
`Dynamics.EuclideanTorus 2` are simultaneously countable and dense. -/
theorem countable_and_dense_periodicPts_toralAuto_catMap :
    (Function.periodicPts ⇑(toralAuto abs_det_catMap)).Countable ∧
      Dense (Function.periodicPts ⇑(toralAuto abs_det_catMap)) :=
  ⟨countable_periodicPts_of_isTwoSidedExpansive isTwoSidedExpansive_toralAuto_catMap,
    dense_periodicPts_toralAuto abs_det_catMap⟩

/-- For every continuous observable $\varphi \in C(\mathbb{T}^2, \mathbb{C})$ on
`Dynamics.EuclideanTorus 2`, there exist distinct points $x \ne y$ whose forward iterates under
Arnold's cat map satisfy $\|\varphi(F_P^{[n]}(x)) - \varphi(F_P^{[n]}(y))\| \to 0$ as
$n \to \infty$. -/
theorem exists_ne_tendsto_norm_sub_zero_toralAuto_catMap (φ : C(EuclideanTorus 2, ℂ)) :
    ∃ x y : EuclideanTorus 2, x ≠ y ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          ‖φ ((⇑(toralAuto abs_det_catMap))^[n] x) - φ ((⇑(toralAuto abs_det_catMap))^[n] y)‖)
        Filter.atTop (nhds 0) := by
  have : Infinite (EuclideanTorus 2) := infinite_euclideanTorus_two
  have hφ : IsExpansiveObservable (toralAuto abs_det_catMap) φ :=
    mem_expansiveObservables_iff.mp
      (expansiveObservables_toralAuto_catMap ▸ Set.mem_univ φ)
  exact hφ.exists_ne_tendsto_norm_sub_zero_of_infinite

/-- Joint intended-domain witness on `Dynamics.EuclideanTorus 2` for Arnold's cat map
`Dynamics.toralAuto Dynamics.abs_det_catMap`: the ambient torus is infinite, connected, and compact,
and the cat map is two-sided expansive, has full observable algebra $\mathrm{Exp}(F_P) =
C(\mathbb{T}^2, \mathbb{C})$, is pseudoexpansive, has countable dense periodic points, and admits
distinct observable-asymptotic forward trajectories for every continuous observable. -/
theorem toralAuto_catMap_observable_witness :
    Infinite (EuclideanTorus 2) ∧
      ConnectedSpace (EuclideanTorus 2) ∧
      CompactSpace (EuclideanTorus 2) ∧
      IsTwoSidedExpansive (toralAuto abs_det_catMap) ∧
      expansiveObservables (toralAuto abs_det_catMap) = Set.univ ∧
      IsPseudoexpansive (toralAuto abs_det_catMap) ∧
      ((Function.periodicPts ⇑(toralAuto abs_det_catMap)).Countable ∧
        Dense (Function.periodicPts ⇑(toralAuto abs_det_catMap))) ∧
      (∀ φ : C(EuclideanTorus 2, ℂ), ∃ x y : EuclideanTorus 2, x ≠ y ∧
        Filter.Tendsto
          (fun n : ℕ ↦
            ‖φ ((⇑(toralAuto abs_det_catMap))^[n] x) - φ ((⇑(toralAuto abs_det_catMap))^[n] y)‖)
          Filter.atTop (nhds 0)) := by
  have : Infinite (EuclideanTorus 2) := infinite_euclideanTorus_two
  exact ⟨inferInstance, inferInstance, inferInstance,
    isTwoSidedExpansive_toralAuto_catMap,
    expansiveObservables_toralAuto_catMap,
    isPseudoexpansive_toralAuto_catMap,
    countable_and_dense_periodicPts_toralAuto_catMap,
    exists_ne_tendsto_norm_sub_zero_toralAuto_catMap⟩

private lemma isometry_addLeft_unitAddCircle (c : UnitAddCircle) :
    Isometry ⇑(Homeomorph.addLeft c) :=
  Isometry.of_dist_eq fun x y ↦ dist_add_left c x y

/-- For every rigid rotation `Homeomorph.addLeft c` on the connected compact metric space
`Dynamics.UnitAddCircle`, the expansive observables coincide with the constant observables
`Papers.arxiv_2510_17255.constObservables Dynamics.UnitAddCircle`. -/
theorem expansiveObservables_addLeft_unitAddCircle (c : UnitAddCircle) :
    expansiveObservables (Homeomorph.addLeft c) = constObservables UnitAddCircle :=
  expansiveObservables_eq_constObservables_of_isTwoSidedEquicontinuous
    (isTwoSidedEquicontinuous_of_isometry (isometry_addLeft_unitAddCircle c))

end ConcreteWitnesses

end Papers.arxiv_2510_17255
