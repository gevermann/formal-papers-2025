module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. Bautista, W. Jung, C. A. Morales,
"Characterizing expansivity through C*-algebras", arXiv:2510.17255 (v1),
https://arxiv.org/abs/2510.17255. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2510_17255.BasicProperties

import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.TietzeExtension

/-!
# Preliminary Lemmas on Expansive Observables

This module establishes the structural and topological lemmas on expansive observables
$\mathrm{Exp}(f) \subseteq C(X, \mathbb{C})$ from Section 2 (Lemmas 1–5, Corollary 3, and Lemma 9)
of S. Bautista, W. Jung, and C. A. Morales, *Characterizing expansivity through $C^*$-algebras*
(`arXiv:2510.17255v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_17255.countable_of_isClosed_of_forall_real_preimage_nonempty_countable`,
  `Papers.arxiv_2510_17255.countable_of_isClosed_of_forall_image_countable`: countability of
  closed subsets of a compact metric space with countable observable level-value sets or images.
- `Papers.arxiv_2510_17255.intersectingLevelSets`,
  `Papers.arxiv_2510_17255.finite_intersectingLevelSets_iff_finite_image`,
  `Papers.arxiv_2510_17255.countable_intersectingLevelSets_iff_countable_image`,
  `Papers.arxiv_2510_17255.IsExpansiveObservableWith.eq_of_mem_fixedPoints`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.exists_pos_fixedPoints_eq_of_le`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.exists_pos_fixedPoints_eq`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.finite_image_fixedPoints`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.finite_intersectingLevelSets_fixedPoints`: level
  sets meeting $S \subseteq X$ and finiteness of fixed-point level sets on compact pseudometric
  spaces.
- `Papers.arxiv_2510_17255.IsExpansiveObservableWith.symm`,
  `Papers.arxiv_2510_17255.isExpansiveObservableWith_symm_iff`,
  `Papers.arxiv_2510_17255.isExpansiveObservable_symm_iff`,
  `Papers.arxiv_2510_17255.expansiveObservables_symm`,
  `Papers.arxiv_2510_17255.isPseudoexpansive_symm_iff`,
  `Papers.arxiv_2510_17255.IsExpansiveObservableWith.of_zpow`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.of_zpow`,
  `Papers.arxiv_2510_17255.expansiveObservables_zpow_subset`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.zpow`,
  `Papers.arxiv_2510_17255.isExpansiveObservable_zpow_iff`,
  `Papers.arxiv_2510_17255.expansiveObservables_zpow`,
  `Papers.arxiv_2510_17255.isPseudoexpansive_zpow_iff`: inversion and nonzero integer power
  invariance of $\mathrm{Exp}(f)$ and pseudoexpansivity.
- `Papers.arxiv_2510_17255.IsExpansiveObservable.isLocallyConstant_of_isTwoSidedEquicontinuous`,
  `Papers.arxiv_2510_17255.expansiveObservables_eq_constObservables_of_isTwoSidedEquicontinuous`:
  local constancy of expansive observables under two-sided equicontinuity and collapse
  $\mathrm{Exp}(f) = \mathrm{Const}(X)$ on preconnected spaces.
- `Papers.arxiv_2510_17255.IsExpansiveObservableWith.localStableSet_subset_observableStableSet`,
  `Papers.arxiv_2510_17255`
  `.IsExpansiveObservableWith.localUnstableSet_subset_observableUnstableSet`, and
  `Papers.arxiv_2510_17255`
  `.IsExpansiveObservable.exists_pos_localStableSet_and_localUnstableSet_subset`:
  inclusion $W^*_\varepsilon(x) \subseteq W^*(x, \varphi)$ of dynamical balls in observable
  stable and unstable sets.

## Source correspondence

Corresponds to `arXiv:2510.17255v1`, Section 2:
- Lemma 1 (`\label{passagem}`, lines 449–483):
  `Papers.arxiv_2510_17255.countable_of_isClosed_of_forall_real_preimage_nonempty_countable`,
  `Papers.arxiv_2510_17255.countable_of_isClosed_of_forall_image_countable`.
- Lemmas 2–3 (`\label{sonriso}`, lines 494–516):
  `Papers.arxiv_2510_17255.intersectingLevelSets`,
  `Papers.arxiv_2510_17255.finite_intersectingLevelSets_iff_finite_image`,
  `Papers.arxiv_2510_17255.countable_intersectingLevelSets_iff_countable_image`,
  `Papers.arxiv_2510_17255.IsExpansiveObservableWith.eq_of_mem_fixedPoints`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.exists_pos_fixedPoints_eq_of_le`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.exists_pos_fixedPoints_eq`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.finite_image_fixedPoints`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.finite_intersectingLevelSets_fixedPoints`.
- Lemma 4 (`\label{mata}`, line 522):
  `Papers.arxiv_2510_17255.IsExpansiveObservableWith.symm`,
  `Papers.arxiv_2510_17255.isExpansiveObservableWith_symm_iff`,
  `Papers.arxiv_2510_17255.isExpansiveObservable_symm_iff`,
  `Papers.arxiv_2510_17255.expansiveObservables_symm`,
  `Papers.arxiv_2510_17255.isPseudoexpansive_symm_iff`,
  `Papers.arxiv_2510_17255.IsExpansiveObservableWith.of_zpow`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.of_zpow`,
  `Papers.arxiv_2510_17255.expansiveObservables_zpow_subset`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable.zpow`,
  `Papers.arxiv_2510_17255.isExpansiveObservable_zpow_iff`,
  `Papers.arxiv_2510_17255.expansiveObservables_zpow`,
  `Papers.arxiv_2510_17255.isPseudoexpansive_zpow_iff`.
- Lemma 5 (`\label{egon}`, line 552) & Corollary 3 (`\label{llevarlo}`, line 567):
  `Papers.arxiv_2510_17255.IsExpansiveObservable.isLocallyConstant_of_isTwoSidedEquicontinuous`,
  `Papers.arxiv_2510_17255.expansiveObservables_eq_constObservables_of_isTwoSidedEquicontinuous`.
- Lemma 9 (`\label{inteligencia}`, line 726):
  `Papers.arxiv_2510_17255.IsExpansiveObservableWith.localStableSet_subset_observableStableSet`,
  `Papers.arxiv_2510_17255`
  `.IsExpansiveObservableWith.localUnstableSet_subset_observableUnstableSet`, and
  `Papers.arxiv_2510_17255`
  `.IsExpansiveObservable.exists_pos_localStableSet_and_localUnstableSet_subset`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_17255

open Dynamics

section CountableClosedSubset

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- If $P \subseteq X$ is closed in a compact metric space and $\{t \in \mathbb{R} \mid P \cap
\varphi^{-1}(\{t\}) \ne \emptyset\}$ is countable for all $\varphi \in C(X, \mathbb{C})$, then $P$
is countable. -/
theorem countable_of_isClosed_of_forall_real_preimage_nonempty_countable {P : Set X}
    (hP : IsClosed P)
    (hcount : ∀ φ : C(X, ℂ), {t : ℝ | (P ∩ φ ⁻¹' {(t : ℂ)}).Nonempty}.Countable) :
    P.Countable := by
  by_contra hunc
  obtain ⟨g₀, hg₀_range, hg₀_cont, hg₀_inj⟩ :=
    hP.exists_nat_bool_injection_of_not_countable hunc
  let g : cantorSet → X := g₀ ∘ cantorSetHomeomorphNatToBool
  have hg_cont : Continuous g := hg₀_cont.comp cantorSetHomeomorphNatToBool.continuous
  have hg_inj : Function.Injective g := hg₀_inj.comp cantorSetHomeomorphNatToBool.injective
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have hg_emb : Topology.IsClosedEmbedding g := hg_cont.isClosedEmbedding hg_inj
  let ψ : C(cantorSet, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨φ₀, hφ₀⟩ := ψ.exists_extension hg_emb
  let φ : C(X, ℂ) := (⟨Complex.ofReal, Complex.continuous_ofReal⟩ : C(ℝ, ℂ)).comp φ₀
  have hsub : cantorSet ⊆ {t : ℝ | (P ∩ φ ⁻¹' {(t : ℂ)}).Nonempty} := fun t ht ↦ by
    let z : cantorSet := ⟨t, ht⟩
    have hzP : g z ∈ P := hg₀_range ⟨cantorSetHomeomorphNatToBool z, rfl⟩
    have hφ₀_gz : φ₀ (g z) = t := by
      simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ψ] using
        DFunLike.congr_fun hφ₀ z
    exact ⟨g z, hzP, by simp only [Set.mem_preimage, Set.mem_singleton_iff, φ,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, hφ₀_gz]⟩
  have hcantor_count : Countable cantorSet := ((hcount φ).mono hsub).to_subtype
  have : Countable (ℕ → Bool) :=
    cantorSetHomeomorphNatToBool.toEquiv.countable_iff.mp hcantor_count
  obtain ⟨s, hs⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hs (fun k ↦ !(s k k))
  have hdiag : s n n = !(s n n) := congrFun hn n
  cases s n n <;> simp at hdiag

/-- If $P \subseteq X$ is closed in a compact metric space and $\varphi(P)$ is countable for every
$\varphi \in C(X, \mathbb{C})$, then $P$ is countable. -/
theorem countable_of_isClosed_of_forall_image_countable {P : Set X} (hP : IsClosed P)
    (hcount : ∀ φ : C(X, ℂ), (φ '' P).Countable) : P.Countable := by
  refine countable_of_isClosed_of_forall_real_preimage_nonempty_countable hP fun φ ↦ ?_
  refine ((hcount φ).preimage Complex.ofReal_injective).mono ?_
  rintro t ⟨x, hxP, hxφ⟩
  exact ⟨x, hxP, hxφ⟩

end CountableClosedSubset

section IntersectingLevelSets

variable {X : Type*} [TopologicalSpace X]

/-- Level sets $\varphi^{-1}(\{c\})$ ($c \in \mathbb{C}$) of $\varphi \in C(X, \mathbb{C})$ meeting
$S \subseteq X$. -/
def intersectingLevelSets (φ : C(X, ℂ)) (S : Set X) : Set (Set X) :=
  {L | (∃ c : ℂ, L = φ ⁻¹' {c}) ∧ (L ∩ S).Nonempty}

lemma intersectingLevelSets_def (φ : C(X, ℂ)) (S : Set X) :
    intersectingLevelSets φ S = {L | (∃ c : ℂ, L = φ ⁻¹' {c}) ∧ (L ∩ S).Nonempty} := by rfl

@[simp, grind =] lemma mem_intersectingLevelSets_iff {φ : C(X, ℂ)} {S L : Set X} :
    L ∈ intersectingLevelSets φ S ↔ (∃ c : ℂ, L = φ ⁻¹' {c}) ∧ (L ∩ S).Nonempty := Iff.rfl

/-- `Papers.arxiv_2510_17255.intersectingLevelSets φ` is monotone in $S \subseteq X$. -/
theorem intersectingLevelSets_mono {φ : C(X, ℂ)} {S₁ S₂ : Set X} (hS : S₁ ⊆ S₂) :
    intersectingLevelSets φ S₁ ⊆ intersectingLevelSets φ S₂ :=
  fun _ ⟨hc, hx⟩ ↦ ⟨hc, hx.mono (Set.inter_subset_inter_right _ hS)⟩

/-- `Papers.arxiv_2510_17255.intersectingLevelSets φ` distributes over indexed unions
$\bigcup_i S_i$. -/
theorem intersectingLevelSets_iUnion {ι : Sort*} (φ : C(X, ℂ)) (S : ι → Set X) :
    intersectingLevelSets φ (⋃ i : ι, S i) = ⋃ i : ι, intersectingLevelSets φ (S i) := by
  ext L
  simp only [mem_intersectingLevelSets_iff, Set.inter_iUnion, Set.nonempty_iUnion, Set.mem_iUnion]
  exact ⟨fun ⟨hc, i, hne⟩ ↦ ⟨i, hc, hne⟩, fun ⟨i, hc, hne⟩ ↦ ⟨hc, i, hne⟩⟩

private lemma intersectingLevelSets_eq_image (φ : C(X, ℂ)) (S : Set X) :
    intersectingLevelSets φ S = (fun c : ℂ ↦ φ ⁻¹' {c}) '' (φ '' S) := by
  ext L; simp only [mem_intersectingLevelSets_iff, Set.mem_image]
  constructor
  · rintro ⟨⟨c, hL⟩, ⟨x, hxL, hxS⟩⟩
    rw [hL] at hxL
    exact ⟨c, ⟨x, hxS, hxL⟩, hL.symm⟩
  · rintro ⟨c, ⟨x, hxS, hc⟩, hL⟩
    exact ⟨⟨φ x, by rw [← hL, hc]⟩, ⟨x, by rw [← hL, ← hc]; rfl, hxS⟩⟩

private lemma injOn_preimage_singleton_image (φ : C(X, ℂ)) (S : Set X) :
    Set.InjOn (fun c : ℂ ↦ φ ⁻¹' {c}) (φ '' S) := by
  rintro _ ⟨x, _, rfl⟩ c₂ _ hpre
  have hx : x ∈ (fun c : ℂ ↦ φ ⁻¹' {c}) (φ x) := rfl
  rw [hpre] at hx; exact hx

/-- $\varphi$ has finitely many level sets meeting $S$ if and only if $\varphi(S)$ is finite. -/
theorem finite_intersectingLevelSets_iff_finite_image {φ : C(X, ℂ)} {S : Set X} :
    (intersectingLevelSets φ S).Finite ↔ (φ '' S).Finite := by
  rw [intersectingLevelSets_eq_image]
  exact Set.finite_image_iff (injOn_preimage_singleton_image φ S)

/-- $\varphi$ has countably many level sets meeting $S$ if and only if $\varphi(S)$ is countable. -/
theorem countable_intersectingLevelSets_iff_countable_image {φ : C(X, ℂ)} {S : Set X} :
    (intersectingLevelSets φ S).Countable ↔ (φ '' S).Countable := by
  refine ⟨fun h ↦ ?_, fun h ↦ intersectingLevelSets_eq_image φ S ▸ h.image _⟩
  have : Countable (intersectingLevelSets φ S) := h.to_subtype
  let e : (φ '' S) → intersectingLevelSets φ S := fun c ↦
    ⟨φ ⁻¹' {c.1}, intersectingLevelSets_eq_image φ S ▸ ⟨c.1, c.2, rfl⟩⟩
  have he_inj : Function.Injective e := fun c₁ c₂ heq ↦
    Subtype.ext (injOn_preimage_singleton_image φ S c₁.2 c₂.2 (congrArg Subtype.val heq))
  exact Set.countable_coe_iff.mp he_inj.countable

end IntersectingLevelSets

section FixedPointsAndLevelSets

variable {X : Type*} [PseudoMetricSpace X]

/-- If $\varphi$ is expansive for $f$ with constant $\delta$, then any $x, y \in \mathrm{Fix}(f)$
with $\mathrm{dist}(x, y) \le \delta$ satisfy $\varphi(x) = \varphi(y)$. -/
theorem IsExpansiveObservableWith.eq_of_mem_fixedPoints {f : X ≃ₜ X} {δ : ℝ} {φ : C(X, ℂ)}
    (hφ : IsExpansiveObservableWith f δ φ) {x y : X} (hx : x ∈ Function.fixedPoints ⇑f)
    (hy : y ∈ Function.fixedPoints ⇑f) (hxy : dist x y ≤ δ) : φ x = φ y :=
  (isExpansiveObservableWith_iff.mp hφ).2 fun i ↦ by
    rw [homeomorph_zpow_fixed_of_fixed hx i, homeomorph_zpow_fixed_of_fixed hy i]; exact hxy

/-- Every expansive observable $\varphi$ of $f$ admits $\delta > 0$ identifying fixed points within
distance $\le \delta$. -/
theorem IsExpansiveObservable.exists_pos_fixedPoints_eq_of_le {f : X ≃ₜ X} {φ : C(X, ℂ)}
    (hφ : IsExpansiveObservable f φ) :
    ∃ δ > 0, ∀ ⦃x : X⦄, x ∈ Function.fixedPoints ⇑f →
      ∀ ⦃y : X⦄, y ∈ Function.fixedPoints ⇑f → dist x y ≤ δ → φ x = φ y := by
  obtain ⟨δ, hδ⟩ := isExpansiveObservable_iff.mp hφ
  exact ⟨δ, (isExpansiveObservableWith_iff.mp hδ).1,
    fun _ hx _ hy hxy ↦ hδ.eq_of_mem_fixedPoints hx hy hxy⟩

/-- Every expansive observable $\varphi$ of $f$ admits $\delta > 0$ identifying fixed points at
strictly smaller distance $\mathrm{dist}(x, y) < \delta$. -/
theorem IsExpansiveObservable.exists_pos_fixedPoints_eq {f : X ≃ₜ X} {φ : C(X, ℂ)}
    (hφ : IsExpansiveObservable f φ) :
    ∃ δ > 0, ∀ ⦃x : X⦄, x ∈ Function.fixedPoints ⇑f →
      ∀ ⦃y : X⦄, y ∈ Function.fixedPoints ⇑f → dist x y < δ → φ x = φ y := by
  obtain ⟨δ, hδ, hfix⟩ := hφ.exists_pos_fixedPoints_eq_of_le
  exact ⟨δ, hδ, fun _ hx _ hy hlt ↦ hfix hx hy hlt.le⟩

section Compact

variable [CompactSpace X]

/-- On a compact pseudometric space, every $\varphi \in \mathrm{Exp}(f)$ takes finitely many values
on $\mathrm{Fix}(f)$. -/
theorem IsExpansiveObservable.finite_image_fixedPoints {f : X ≃ₜ X} {φ : C(X, ℂ)}
    (hφ : IsExpansiveObservable f φ) : (φ '' Function.fixedPoints ⇑f).Finite := by
  obtain ⟨δ, hδ, hfix⟩ := hφ.exists_pos_fixedPoints_eq
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun z : X ↦ Metric.ball z (δ / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hδ)⟩)
  let S : Set X := {z | z ∈ t ∧ (Metric.ball z (δ / 2) ∩ Function.fixedPoints ⇑f).Nonempty}
  have hS_fin : S.Finite := t.finite_toSet.subset fun _ hz ↦ hz.1
  have : Finite S := hS_fin.to_subtype
  refine (Set.finite_range (fun z : S ↦ φ z.2.2.choose)).subset ?_
  rintro _ ⟨x, hx_fix, rfl⟩
  obtain ⟨z, hz_mem, hx_ball⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  let z' : S := ⟨z, hz_mem, ⟨x, hx_ball, hx_fix⟩⟩
  obtain ⟨hw_ball, hw_fix⟩ := z'.2.2.choose_spec
  refine ⟨z', hfix hw_fix hx_fix ?_⟩
  calc dist z'.2.2.choose x
      ≤ dist z'.2.2.choose z + dist z x := dist_triangle _ z _
    _ = dist z'.2.2.choose z + dist x z := by rw [dist_comm z x]
    _ < δ / 2 + δ / 2 := add_lt_add (Metric.mem_ball.mp hw_ball) (Metric.mem_ball.mp hx_ball)
    _ = δ := add_halves δ

/-- On a compact pseudometric space, every $\varphi \in \mathrm{Exp}(f)$ has finitely many level
sets intersecting $\mathrm{Fix}(f)$. -/
theorem IsExpansiveObservable.finite_intersectingLevelSets_fixedPoints {f : X ≃ₜ X} {φ : C(X, ℂ)}
    (hφ : IsExpansiveObservable f φ) :
    (intersectingLevelSets φ (Function.fixedPoints ⇑f)).Finite :=
  finite_intersectingLevelSets_iff_finite_image.mpr hφ.finite_image_fixedPoints

end Compact

end FixedPointsAndLevelSets

section IterateInvariance

variable {X : Type*} [PseudoMetricSpace X]

/-- Fixed-constant observable expansivity is preserved under $f \mapsto f^{-1}$. -/
theorem IsExpansiveObservableWith.symm {f : X ≃ₜ X} {δ : ℝ} {φ : C(X, ℂ)}
    (hφ : IsExpansiveObservableWith f δ φ) : IsExpansiveObservableWith f.symm δ φ := by
  obtain ⟨hδ, hexp⟩ := isExpansiveObservableWith_iff.mp hφ
  refine isExpansiveObservableWith_iff.mpr ⟨hδ, fun x y hxy ↦ hexp fun i ↦ ?_⟩
  simpa only [homeomorph_symm_zpow_apply, neg_neg] using hxy (-i)

/-- Equivalence of `Papers.arxiv_2510_17255.IsExpansiveObservableWith` between $f^{-1}$ and
$f$. -/
theorem isExpansiveObservableWith_symm_iff {f : X ≃ₜ X} {δ : ℝ} {φ : C(X, ℂ)} :
    IsExpansiveObservableWith f.symm δ φ ↔ IsExpansiveObservableWith f δ φ :=
  ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Equivalence of `Papers.arxiv_2510_17255.IsExpansiveObservable` between $f^{-1}$ and $f$. -/
theorem isExpansiveObservable_symm_iff {f : X ≃ₜ X} {φ : C(X, ℂ)} :
    IsExpansiveObservable f.symm φ ↔ IsExpansiveObservable f φ := by
  simp only [isExpansiveObservable_iff, isExpansiveObservableWith_symm_iff]

/-- Inversion symmetry $\mathrm{Exp}(f^{-1}) = \mathrm{Exp}(f)$ on any pseudometric space. -/
theorem expansiveObservables_symm (f : X ≃ₜ X) :
    expansiveObservables f.symm = expansiveObservables f := by
  ext φ; simp only [mem_expansiveObservables_iff, isExpansiveObservable_symm_iff]

/-- Equivalence of `Papers.arxiv_2510_17255.IsPseudoexpansive` between $f^{-1}$ and $f$. -/
theorem isPseudoexpansive_symm_iff {f : X ≃ₜ X} :
    IsPseudoexpansive f.symm ↔ IsPseudoexpansive f := by
  rw [isPseudoexpansive_iff, isPseudoexpansive_iff, expansiveObservables_symm]

/-- Observable expansivity for $f^k$ with constant $\delta$ implies observable expansivity for $f$
with constant $\delta$. -/
theorem IsExpansiveObservableWith.of_zpow {f : X ≃ₜ X} {k : ℤ} {δ : ℝ} {φ : C(X, ℂ)}
    (hφ : IsExpansiveObservableWith (f ^ k) δ φ) : IsExpansiveObservableWith f δ φ := by
  obtain ⟨hδ, hexp⟩ := isExpansiveObservableWith_iff.mp hφ
  refine isExpansiveObservableWith_iff.mpr ⟨hδ, fun x y hxy ↦ hexp fun i ↦ ?_⟩
  rw [← zpow_mul]; exact hxy (k * i)

/-- Every observable expansive for $f^k$ ($k \in \mathbb{Z}$) is expansive for $f$. -/
theorem IsExpansiveObservable.of_zpow {f : X ≃ₜ X} {k : ℤ} {φ : C(X, ℂ)}
    (hφ : IsExpansiveObservable (f ^ k) φ) : IsExpansiveObservable f φ := by
  obtain ⟨δ, hδ⟩ := isExpansiveObservable_iff.mp hφ
  exact isExpansiveObservable_iff.mpr ⟨δ, hδ.of_zpow⟩

/-- Inclusion $\mathrm{Exp}(f^k) \subseteq \mathrm{Exp}(f)$ for all $k \in \mathbb{Z}$. -/
theorem expansiveObservables_zpow_subset (f : X ≃ₜ X) (k : ℤ) :
    expansiveObservables (f ^ k) ⊆ expansiveObservables f := fun _ hφ ↦
  mem_expansiveObservables_iff.mpr (mem_expansiveObservables_iff.mp hφ).of_zpow

section Compact

variable [CompactSpace X]

private lemma isExpansiveObservable_zpow_natCast {f : X ≃ₜ X} {φ : C(X, ℂ)}
    (hφ : IsExpansiveObservable f φ) {m : ℕ} (hm : 0 < m) :
    IsExpansiveObservable (f ^ (m : ℤ)) φ := by
  obtain ⟨e, he_with⟩ := isExpansiveObservable_iff.mp hφ
  obtain ⟨he, hexp⟩ := isExpansiveObservableWith_iff.mp he_with
  have huc : ∀ r : ℕ, ∃ d > 0, ∀ ⦃a b : X⦄,
      dist a b < d → dist ((f ^ (r : ℤ)) a) ((f ^ (r : ℤ)) b) < e := fun r ↦
    Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (f ^ (r : ℤ)).continuous) e he
  choose d hd_pos hd_lt using huc
  have hne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
  let δ₀ : ℝ := (Finset.range m).inf' hne d
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hne).mpr fun r _ ↦ hd_pos r
  refine isExpansiveObservable_iff.mpr ⟨δ₀ / 2, isExpansiveObservableWith_iff.mpr
    ⟨half_pos hδ₀, fun x y hxy ↦ hexp fun n ↦ ?_⟩⟩
  have hm_int : (0 : ℤ) < m := Nat.cast_pos.mpr hm
  let q : ℤ := n / (m : ℤ)
  let r : ℕ := (n % (m : ℤ)).toNat
  have hr_cast : (r : ℤ) = n % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg n hm_int.ne')
  have hr_lt : n % (m : ℤ) < m := Int.emod_lt_of_pos n hm_int
  have hr_mem : r ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hn_eq : n = (r : ℤ) + (m : ℤ) * q := by rw [hr_cast, Int.emod_add_mul_ediv]
  have hstep : ∀ z : X, (f ^ n) z = (f ^ (r : ℤ)) (((f ^ (m : ℤ)) ^ q) z) := fun z ↦ by
    conv_lhs => rw [hn_eq]
    rw [homeomorph_zpow_add_apply, ← zpow_mul]
  rw [hstep x, hstep y]
  exact (hd_lt r
    (lt_of_le_of_lt (hxy q) (lt_of_lt_of_le (half_lt_self hδ₀) (Finset.inf'_le d hr_mem)))).le

/-- On a compact pseudometric space, every expansive observable of $f$ is expansive for $f^k$
whenever $k \ne 0$. -/
theorem IsExpansiveObservable.zpow {f : X ≃ₜ X} {φ : C(X, ℂ)}
    (hφ : IsExpansiveObservable f φ) {k : ℤ} (hk : k ≠ 0) :
    IsExpansiveObservable (f ^ k) φ := by
  have hpos := isExpansiveObservable_zpow_natCast hφ (Int.natAbs_pos.mpr hk)
  rcases le_or_gt 0 k with hk_nn | hk_neg
  · rwa [Int.natAbs_of_nonneg hk_nn] at hpos
  · rw [show k = -(k.natAbs : ℤ) by omega, zpow_neg]
    exact isExpansiveObservable_symm_iff.mpr hpos

/-- On a compact pseudometric space, $\varphi$ is expansive for $f^k$ ($k \ne 0$) iff expansive for
$f$. -/
theorem isExpansiveObservable_zpow_iff {f : X ≃ₜ X} {k : ℤ} (hk : k ≠ 0) {φ : C(X, ℂ)} :
    IsExpansiveObservable (f ^ k) φ ↔ IsExpansiveObservable f φ :=
  ⟨fun h ↦ h.of_zpow, fun h ↦ h.zpow hk⟩

/-- On a compact pseudometric space, $\mathrm{Exp}(f^k) = \mathrm{Exp}(f)$ for all $k \ne 0$. -/
theorem expansiveObservables_zpow (f : X ≃ₜ X) {k : ℤ} (hk : k ≠ 0) :
    expansiveObservables (f ^ k) = expansiveObservables f := by
  ext φ; simp only [mem_expansiveObservables_iff, isExpansiveObservable_zpow_iff hk]

/-- On a compact pseudometric space, $f^k$ ($k \ne 0$) is pseudoexpansive iff $f$ is
pseudoexpansive. -/
theorem isPseudoexpansive_zpow_iff {f : X ≃ₜ X} {k : ℤ} (hk : k ≠ 0) :
    IsPseudoexpansive (f ^ k) ↔ IsPseudoexpansive f := by
  rw [isPseudoexpansive_iff, isPseudoexpansive_iff, expansiveObservables_zpow f hk]

end Compact

end IterateInvariance

section EquicontinuousObservables

variable {X : Type*} [PseudoMetricSpace X]

/-- Every expansive observable of a two-sided equicontinuous homeomorphism is locally constant. -/
theorem IsExpansiveObservable.isLocallyConstant_of_isTwoSidedEquicontinuous {f : X ≃ₜ X}
    {φ : C(X, ℂ)} (hf : IsTwoSidedEquicontinuous f) (hφ : IsExpansiveObservable f φ) :
    IsLocallyConstant φ := by
  obtain ⟨ε, hε_with⟩ := isExpansiveObservable_iff.mp hφ
  obtain ⟨hε, hexp⟩ := isExpansiveObservableWith_iff.mp hε_with
  obtain ⟨δ, hδ, heq⟩ := isTwoSidedEquicontinuous_iff.mp hf ε hε
  exact (IsLocallyConstant.iff_exists_open φ).mpr fun x ↦
    ⟨Metric.ball x δ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
      fun y hy ↦ hexp (heq (Metric.mem_ball.mp hy).le)⟩

/-- On a preconnected pseudometric space, $\mathrm{Exp}(f) = \mathrm{Const}(X)$ whenever $f$ is
two-sided equicontinuous. -/
theorem expansiveObservables_eq_constObservables_of_isTwoSidedEquicontinuous
    [PreconnectedSpace X] {f : X ≃ₜ X} (hf : IsTwoSidedEquicontinuous f) :
    expansiveObservables f = constObservables X := by
  refine Set.Subset.antisymm (fun φ hφ ↦ ?_) (constObservables_subset_expansiveObservables f)
  have hlc := (mem_expansiveObservables_iff.mp hφ).isLocallyConstant_of_isTwoSidedEquicontinuous hf
  exact mem_constObservables_iff_forall_eq.mpr fun x y ↦ hlc.apply_eq_of_preconnectedSpace x y

end EquicontinuousObservables

section DynamicalBallsObservableStable

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

private def strictSubseqAux (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => g 0
  | m + 1 => g (strictSubseqAux g m + 1)

/-- On a compact pseudometric space, if $\varphi$ is expansive for $f$ with constant $\varepsilon$,
then $W^s_\varepsilon(x) \subseteq W^s(x, \varphi)$ for every $x \in X$. -/
theorem IsExpansiveObservableWith.localStableSet_subset_observableStableSet {f : X ≃ₜ X} {ε : ℝ}
    {φ : C(X, ℂ)} (hφ : IsExpansiveObservableWith f ε φ) (x : X) :
    localStableSet f ε x ⊆ observableStableSet f x φ := by
  obtain ⟨_, hexp⟩ := isExpansiveObservableWith_iff.mp hφ
  intro y hy
  rw [mem_localStableSet_iff] at hy
  rw [mem_observableStableSet_iff]
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hfreq⟩ := hnot
  have hfreq' : ∀ N : ℕ, ∃ n ≥ N, δ ≤ ‖φ ((f ^ (n : ℤ)) x) - φ ((f ^ (n : ℤ)) y)‖ := fun N ↦ by
    obtain ⟨n, hn, hge⟩ := hfreq N
    exact ⟨n, hn, by simpa only [Real.dist_eq, sub_zero, abs_norm] using hge⟩
  choose g hg_ge hg_norm using hfreq'
  let k : ℕ → ℕ := strictSubseqAux g
  have hk_mono : StrictMono k :=
    strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_succ_le (hg_ge (k m + 1))
  have hk_norm : ∀ m : ℕ, δ ≤ ‖φ ((f ^ (k m : ℤ)) x) - φ ((f ^ (k m : ℤ)) y)‖ := fun m ↦ by
    cases m with
    | zero => exact hg_norm 0
    | succ m => exact hg_norm (k m + 1)
  obtain ⟨⟨a, b⟩, -, ψ, hψ_mono, hψ_tend⟩ :=
    isCompact_univ.tendsto_subseq
      (x := fun m : ℕ ↦ ((f ^ (k m : ℤ)) x, (f ^ (k m : ℤ)) y)) (fun _ ↦ Set.mem_univ _)
  have hcont_norm : Continuous (fun p : X × X ↦ ‖φ p.1 - φ p.2‖) :=
    ((φ.continuous.comp continuous_fst).sub (φ.continuous.comp continuous_snd)).norm
  have hab_ge : δ ≤ ‖φ a - φ b‖ :=
    ge_of_tendsto (hcont_norm.continuousAt.tendsto.comp hψ_tend)
      (Filter.Eventually.of_forall fun i ↦ hk_norm (ψ i))
  have horb : ∀ m : ℤ, dist ((f ^ m) a) ((f ^ m) b) ≤ ε := fun m ↦ by
    have hcont_m : Continuous (fun p : X × X ↦ dist ((f ^ m) p.1) ((f ^ m) p.2)) :=
      ((f ^ m).continuous.comp continuous_fst).dist ((f ^ m).continuous.comp continuous_snd)
    refine le_of_tendsto (hcont_m.continuousAt.tendsto.comp hψ_tend) ?_
    filter_upwards [Filter.eventually_ge_atTop m.natAbs] with i hi
    have h_id : m.natAbs ≤ k (ψ i) := hi.trans ((hk_mono.comp hψ_mono).id_le i)
    have habs : |m| = (m.natAbs : ℤ) := Int.abs_eq_natAbs m
    have hnonneg : 0 ≤ m + (k (ψ i) : ℤ) := by have := neg_abs_le m; omega
    have hto : ((m + (k (ψ i) : ℤ)).toNat : ℤ) = m + (k (ψ i) : ℤ) :=
      Int.toNat_of_nonneg hnonneg
    have hstep : ∀ z : X, (f ^ m) ((f ^ (k (ψ i) : ℤ)) z) =
        (f ^ ((m + (k (ψ i) : ℤ)).toNat : ℤ)) z := fun z ↦ by
      rw [← homeomorph_zpow_add_apply, hto]
    dsimp only [Function.comp_apply]
    rw [hstep x, hstep y]
    exact hy (m + (k (ψ i) : ℤ)).toNat
  have heq : φ a = φ b := hexp horb
  rw [heq, sub_self, norm_zero] at hab_ge
  linarith

/-- On a compact pseudometric space, if $\varphi$ is expansive for $f$ with constant $\varepsilon$,
then $W^u_\varepsilon(x) \subseteq W^u(x, \varphi)$ for every $x \in X$. -/
theorem IsExpansiveObservableWith.localUnstableSet_subset_observableUnstableSet {f : X ≃ₜ X} {ε : ℝ}
    {φ : C(X, ℂ)} (hφ : IsExpansiveObservableWith f ε φ) (x : X) :
    localUnstableSet f ε x ⊆ observableUnstableSet f x φ := by
  rw [localUnstableSet_eq_localStableSet_symm, observableUnstableSet_eq_observableStableSet_symm]
  exact hφ.symm.localStableSet_subset_observableStableSet x

/-- On a compact pseudometric space, every $\varphi \in \mathrm{Exp}(f)$ admits $\varepsilon > 0$
such that $W^s_\varepsilon(x) \subseteq W^s(x, \varphi)$ and $W^u_\varepsilon(x) \subseteq
W^u(x, \varphi)$ for all $x \in X$. -/
theorem IsExpansiveObservable.exists_pos_localStableSet_and_localUnstableSet_subset {f : X ≃ₜ X}
    {φ : C(X, ℂ)} (hφ : IsExpansiveObservable f φ) :
    ∃ ε > 0, ∀ x : X,
      localStableSet f ε x ⊆ observableStableSet f x φ ∧
        localUnstableSet f ε x ⊆ observableUnstableSet f x φ := by
  obtain ⟨ε, hε⟩ := isExpansiveObservable_iff.mp hφ
  exact ⟨ε, (isExpansiveObservableWith_iff.mp hε).1, fun x ↦
    ⟨hε.localStableSet_subset_observableStableSet x,
      hε.localUnstableSet_subset_observableUnstableSet x⟩⟩

end DynamicalBallsObservableStable

end Papers.arxiv_2510_17255
