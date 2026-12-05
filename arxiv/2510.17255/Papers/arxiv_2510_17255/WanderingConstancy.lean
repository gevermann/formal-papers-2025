module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. Bautista, W. Jung, C. A. Morales,
"Characterizing expansivity through C*-algebras", arXiv:2510.17255 (v1),
https://arxiv.org/abs/2510.17255. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2510_17255.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Wandering-Locus Local Constancy of Expansive Observables

This module formalizes Property `(P)`
(`Papers.arxiv_2510_17255.HasShrinkingDisjointConnectedIterates`), the two-sided wandering-locus
local constancy criterion from Section 2, its one-dimensional verifications on
$[0, 1]$, $\mathbb{R} / \mathbb{Z}$, and $S^1$ from Section 3, and a non-vacuity witness on
$[0, 1]$ for S. Bautista, W. Jung, and C. A. Morales, *Characterizing expansivity through
$C^*$-algebras* (`arXiv:2510.17255v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_17255`:

- `HasShrinkingDisjointConnectedIterates`,
  `pairwise_disjoint_iterate_image_iff_forall_disjoint`,
  `pairwise_disjoint_zpow_image_iff_forall_disjoint`,
  `pairwise_disjoint_iterate_image_iff_zpow`,
  `hasShrinkingDisjointConnectedIterates_iff_forall_disjoint`,
  `hasShrinkingDisjointConnectedIterates_iff_zpow`,
  `hasShrinkingDisjointConnectedIterates_iff_ediam`,
  `hasShrinkingDisjointConnectedIterates_iff_of_homeomorph`: Property `(P)`, characterizations of
  pairwise disjoint iterates, `ediam` equivalence, and conjugacy invariance.
- `IsExpansiveObservable.isLocallyConstantOnSubspace_compl_nonwanderingSet`: sharp two-sided
  wandering-locus local constancy theorem for expansive observables.
- `hasShrinkingDisjointConnectedIterates_unitInterval`,
  `hasShrinkingDisjointConnectedIterates_unitAddCircle`,
  `hasShrinkingDisjointConnectedIterates_circle`,
  `IsExpansiveObservable.isLocallyConstantOnSubspace_compl_nonwanderingSet_unitInterval`,
  `IsExpansiveObservable.isLocallyConstantOnSubspace_compl_nonwanderingSet_unitAddCircle`,
  `IsExpansiveObservable.isLocallyConstantOnSubspace_compl_nonwanderingSet_circle`: Property `(P)`
  and wandering-locus local constancy on $[0, 1]$, $\mathbb{R} / \mathbb{Z}$, and $S^1$.
- `exists_twoSided_shrinkingDisjointConnectedIterates_nonempty_wandering`: non-vacuity witness
  showing that the squaring homeomorphism on $[0, 1]$ satisfies two-sided Property `(P)` with
  nonempty wandering locus.

## Source correspondence

Corresponds to `arXiv:2510.17255v1` (Section 2, lines 663–694, and Section 3, lines 804–816):

- Section 2, Property `(P)` (lines 676–677):
  `Papers.arxiv_2510_17255.HasShrinkingDisjointConnectedIterates` and its disjoint-iterate and
  conjugacy-invariance characterizations.
- Section 2, wandering-locus local constancy (`\label{ulrich}`, lines 672–694):
  `IsExpansiveObservable.isLocallyConstantOnSubspace_compl_nonwanderingSet`.
- Section 3, one-dimensional Property `(P)` (lines 805, 812–814):
  `Papers.arxiv_2510_17255.hasShrinkingDisjointConnectedIterates_unitInterval`,
  `Papers.arxiv_2510_17255.hasShrinkingDisjointConnectedIterates_unitAddCircle`,
  `Papers.arxiv_2510_17255.hasShrinkingDisjointConnectedIterates_circle`, and their
  wandering-constancy corollaries.

## Formalization notes

Statement-versus-proof note in Lemma 8 (`\label{ulrich}`, lines 672–694 of `arXiv:2510.17255v1`):
the statement assumes Property `(P)` only for forward iterates $n \to +\infty$, whereas line 688 of
the proof passes to $\mathrm{diam}(f^n(O)) < \delta$ for all $n \in \mathbb{Z}$ with $|n| \ge N$,
which also requires Property `(P)` for $f^{-1}$ (an explicit compact, connected, locally connected,
infinite metric counterexample on `Papers.arxiv_2510_17255.FinnedCatSpace` refuting the one-sided
formulation is constructed in `Papers.arxiv_2510_17255.FinnedCatSpace` and
`Papers.arxiv_2510_17255.FinnedCatCounterexample`). Assuming Property `(P)` for both $f$ and
$f^{-1}$ yields `IsExpansiveObservable.isLocallyConstantOnSubspace_compl_nonwanderingSet`, and on
$[0, 1]$, $\mathbb{R}/\mathbb{Z}$, and $S^1$ every self-homeomorphism (and its inverse) satisfies
Property `(P)`.
-/

public section

namespace Papers.arxiv_2510_17255

open Dynamics Filter Function Metric Set
open scoped Topology

/-! ### 1. Property `(P)` and disjoint-iterate characterizations -/

section PropertyP

/-- A self-homeomorphism $f : X \simeq_t X$ of a pseudometric space satisfies Property `(P)` if
$\mathrm{diam}(f^n(O)) \to 0$ as $n \to \infty$ whenever $O \subseteq X$ is an open connected set
whose positive forward iterates $\{f^k(O)\}_{k \ge 1}$ are pairwise disjoint. -/
def HasShrinkingDisjointConnectedIterates {X : Type*} [PseudoMetricSpace X]
    (f : X ≃ₜ X) : Prop :=
  ∀ O : Set X, IsOpen O → IsConnected O →
    Pairwise (fun m n : {k : ℕ // 0 < k} ↦ Disjoint ((⇑f)^[m.1] '' O) ((⇑f)^[n.1] '' O)) →
    Filter.Tendsto (fun n : ℕ ↦ Metric.diam ((⇑f)^[n] '' O)) Filter.atTop (nhds 0)

lemma hasShrinkingDisjointConnectedIterates_def {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) :
    HasShrinkingDisjointConnectedIterates f =
      (∀ O : Set X, IsOpen O → IsConnected O →
        Pairwise (fun m n : {k : ℕ // 0 < k} ↦ Disjoint ((⇑f)^[m.1] '' O) ((⇑f)^[n.1] '' O)) →
        Filter.Tendsto (fun n : ℕ ↦ Metric.diam ((⇑f)^[n] '' O)) Filter.atTop (nhds 0)) := by rfl

@[simp, grind =]
lemma hasShrinkingDisjointConnectedIterates_iff {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X} :
    HasShrinkingDisjointConnectedIterates f ↔
      ∀ O : Set X, IsOpen O → IsConnected O →
        Pairwise (fun m n : {k : ℕ // 0 < k} ↦ Disjoint ((⇑f)^[m.1] '' O) ((⇑f)^[n.1] '' O)) →
        Filter.Tendsto (fun n : ℕ ↦ Metric.diam ((⇑f)^[n] '' O)) Filter.atTop (nhds 0) := Iff.rfl

/-- For a bijection $f : X \to X$, the positive forward images $\{f^{[k]}(O)\}_{k \ge 1}$ are
pairwise disjoint if and only if $f^{[k]}(O)$ is disjoint from $O$ for every $k \ge 1$. -/
theorem pairwise_disjoint_iterate_image_iff_forall_disjoint {X : Type*} {f : X → X}
    (hf : Function.Bijective f) (O : Set X) :
    Pairwise (fun m n : {k : ℕ // 0 < k} ↦ Disjoint (f^[m.1] '' O) (f^[n.1] '' O)) ↔
      ∀ k ≥ 1, Disjoint (f^[k] '' O) O := by
  refine ⟨fun hpair k hk ↦ ?_, fun hall m n hmn ↦ ?_⟩
  · have hne : (⟨k + 1, by omega⟩ : {j : ℕ // 0 < j}) ≠ ⟨1, zero_lt_one⟩ := by
      simp only [ne_eq, Subtype.mk.injEq]; omega
    have hd : Disjoint (f^[k + 1] '' O) (f^[1] '' O) := hpair hne
    rw [Function.iterate_succ', Set.image_comp, Function.iterate_one] at hd
    exact Set.disjoint_iff.mpr fun x ⟨hxk, hxO⟩ ↦
      Set.disjoint_left.mp hd (Set.mem_image_of_mem f hxk) (Set.mem_image_of_mem f hxO)
  · wlog hlt : m.1 < n.1 generalizing m n
    · exact (this n m hmn.symm (Nat.lt_of_le_of_ne (not_lt.mp hlt)
        (Subtype.coe_ne_coe.mpr hmn.symm))).symm
    have hsplit : f^[n.1] '' O = f^[m.1] '' (f^[n.1 - m.1] '' O) := by
      conv_lhs => rw [show n.1 = m.1 + (n.1 - m.1) by omega, Function.iterate_add, Set.image_comp]
    rw [hsplit]
    exact (Set.disjoint_image_of_injective (hf.injective.iterate m.1)
      (hall (n.1 - m.1) (by omega))).symm

/-- For $f : X \simeq_t X$, the full integer-iterate images $\{f^i(O)\}_{i \in \mathbb{Z}}$ are
pairwise disjoint if and only if $f^{[k]}(O)$ is disjoint from $O$ for every $k \ge 1$. -/
theorem pairwise_disjoint_zpow_image_iff_forall_disjoint {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) (O : Set X) :
    Pairwise (fun i j : ℤ ↦ Disjoint (⇑(f ^ i) '' O) (⇑(f ^ j) '' O)) ↔
      ∀ k ≥ 1, Disjoint ((⇑f)^[k] '' O) O := by
  refine ⟨fun hpair k hk ↦ ?_, fun hall i j hij ↦ ?_⟩
  · have hd : Disjoint (⇑(f ^ (k : ℤ)) '' O) (⇑(f ^ (0 : ℤ)) '' O) := hpair (by omega)
    have himg : ⇑(f ^ (k : ℤ)) '' O = (⇑f)^[k] '' O := by
      ext x; simp only [Set.mem_image, homeomorph_zpow_natCast_eq_iterate]
    have h0 : ⇑(f ^ (0 : ℤ)) '' O = O := by
      ext x; simp only [zpow_zero, Homeomorph.one_apply, Set.mem_image, exists_eq_right]
    rwa [himg, h0] at hd
  · wlog hlt : j < i generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij)).symm
    let k : ℕ := (i - j).toNat
    have hi_eq : i = j + (k : ℤ) := by omega
    have hsplit : ⇑(f ^ i) '' O = ⇑(f ^ j) '' ((⇑f)^[k] '' O) := by
      ext x
      simp only [hi_eq, Set.mem_image, homeomorph_zpow_add_apply,
        homeomorph_zpow_natCast_eq_iterate]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨(⇑f)^[k] y, ⟨y, hy, rfl⟩, hxy⟩,
        fun ⟨_, ⟨y, hy, rfl⟩, hxy⟩ ↦ ⟨y, hy, hxy⟩⟩
    rw [hsplit]
    exact Set.disjoint_image_of_injective (f ^ j).injective (hall k (by omega))

/-- For $f : X \simeq_t X$, pairwise disjointness of $\{f^{[k]}(O)\}_{k \ge 1}$ is equivalent to
pairwise disjointness of $\{f^i(O)\}_{i \in \mathbb{Z}}$. -/
theorem pairwise_disjoint_iterate_image_iff_zpow {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) (O : Set X) :
    Pairwise (fun m n : {k : ℕ // 0 < k} ↦ Disjoint ((⇑f)^[m.1] '' O) ((⇑f)^[n.1] '' O)) ↔
      Pairwise (fun i j : ℤ ↦ Disjoint (⇑(f ^ i) '' O) (⇑(f ^ j) '' O)) :=
  (pairwise_disjoint_iterate_image_iff_forall_disjoint f.bijective O).trans
    (pairwise_disjoint_zpow_image_iff_forall_disjoint f O).symm

/-- Characterization of `Papers.arxiv_2510_17255.HasShrinkingDisjointConnectedIterates` via
disjointness $f^{[k]}(O) \cap O = \emptyset$ for all $k \ge 1$. -/
theorem hasShrinkingDisjointConnectedIterates_iff_forall_disjoint {X : Type*}
    [PseudoMetricSpace X] {f : X ≃ₜ X} :
    HasShrinkingDisjointConnectedIterates f ↔
      ∀ O : Set X, IsOpen O → IsConnected O → (∀ k ≥ 1, Disjoint ((⇑f)^[k] '' O) O) →
        Filter.Tendsto (fun n : ℕ ↦ Metric.diam ((⇑f)^[n] '' O)) Filter.atTop (nhds 0) := by
  rw [hasShrinkingDisjointConnectedIterates_iff]
  exact forall₃_congr fun O _ _ ↦ imp_congr_left
    (pairwise_disjoint_iterate_image_iff_forall_disjoint f.bijective O)

/-- Characterization of `Papers.arxiv_2510_17255.HasShrinkingDisjointConnectedIterates` via
pairwise disjoint full integer-iterate images $\{f^i(O)\}_{i \in \mathbb{Z}}$. -/
theorem hasShrinkingDisjointConnectedIterates_iff_zpow {X : Type*}
    [PseudoMetricSpace X] {f : X ≃ₜ X} :
    HasShrinkingDisjointConnectedIterates f ↔
      ∀ O : Set X, IsOpen O → IsConnected O →
        Pairwise (fun i j : ℤ ↦ Disjoint (⇑(f ^ i) '' O) (⇑(f ^ j) '' O)) →
        Filter.Tendsto (fun n : ℕ ↦ Metric.diam ((⇑f)^[n] '' O)) Filter.atTop (nhds 0) := by
  rw [hasShrinkingDisjointConnectedIterates_iff]
  exact forall₃_congr fun O _ _ ↦ imp_congr_left (pairwise_disjoint_iterate_image_iff_zpow f O)

/-- On a bounded pseudometric space,
`Papers.arxiv_2510_17255.HasShrinkingDisjointConnectedIterates` is equivalent to shrinking of the
extended diameter `Metric.ediam ((⇑f)^[n] '' O) → 0`. -/
theorem hasShrinkingDisjointConnectedIterates_iff_ediam {X : Type*} [PseudoMetricSpace X]
    [BoundedSpace X] {f : X ≃ₜ X} :
    HasShrinkingDisjointConnectedIterates f ↔
      ∀ O : Set X, IsOpen O → IsConnected O →
        Pairwise (fun m n : {k : ℕ // 0 < k} ↦ Disjoint ((⇑f)^[m.1] '' O) ((⇑f)^[n.1] '' O)) →
        Filter.Tendsto (fun n : ℕ ↦ Metric.ediam ((⇑f)^[n] '' O)) Filter.atTop (nhds 0) := by
  rw [hasShrinkingDisjointConnectedIterates_iff]
  refine forall₄_congr fun O _ _ _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq : (fun n : ℕ ↦ Metric.ediam ((⇑f)^[n] '' O)) =
        fun n : ℕ ↦ ENNReal.ofReal (Metric.diam ((⇑f)^[n] '' O)) := funext fun n ↦
      (ENNReal.ofReal_toReal (BoundedSpace.bounded_univ.subset (Set.subset_univ _)).ediam_ne_top
        ).symm
    rw [heq, ← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  · have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
    rwa [ENNReal.toReal_zero] at hcomp

private lemma hasShrinkingDisjointConnectedIterates_of_semiconj_compactSpace {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] {h : X ≃ₜ Y}
    {f : X ≃ₜ X} {g : Y ≃ₜ Y} (hconj : Function.Semiconj h f g)
    (hf : HasShrinkingDisjointConnectedIterates f) :
    HasShrinkingDisjointConnectedIterates g := by
  intro O hO_open hO_conn hdisj
  let O' : Set X := h.symm '' O
  have himg : ∀ n : ℕ, h '' ((⇑f)^[n] '' O') = (⇑g)^[n] '' O := fun n ↦ by
    have hO' : h '' O' = O := by ext y; simp [O']
    rw [← Set.image_comp, (hconj.iterate_right n).comp_eq, Set.image_comp, hO']
  have hdisj' :
      Pairwise (fun m n : {k : ℕ // 0 < k} ↦ Disjoint ((⇑f)^[m.1] '' O') ((⇑f)^[n.1] '' O')) :=
    fun m n hmn ↦ Set.disjoint_left.mpr fun x hxm hxn ↦ Set.disjoint_left.mp (hdisj hmn)
      (himg m.1 ▸ Set.mem_image_of_mem h hxm) (himg n.1 ▸ Set.mem_image_of_mem h hxn)
  have htend := hf O' (h.symm.isOpenMap O hO_open) (hO_conn.image _ h.symm.continuous.continuousOn)
    hdisj'
  rw [Metric.tendsto_atTop] at htend ⊢
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous h.continuous) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := htend δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdiam_lt : Metric.diam ((⇑f)^[n] '' O') < δ := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] using hN n hn
  have hdiam_le : Metric.diam ((⇑g)^[n] '' O) ≤ ε / 2 := by
    rw [← himg n]
    refine Metric.diam_le_of_forall_dist_le (half_pos hε).le ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have hbnd := BoundedSpace.bounded_univ.subset (Set.subset_univ ((⇑f)^[n] '' O'))
    exact (huc ((Metric.dist_le_diam_of_mem hbnd ha hb).trans_lt hdiam_lt)).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
  exact hdiam_le.trans_lt (half_lt_self hε)

/-- On compact pseudometric spaces,
`Papers.arxiv_2510_17255.HasShrinkingDisjointConnectedIterates` is invariant under topological
conjugacy by a homeomorphism $h : X \simeq_t Y$. -/
theorem hasShrinkingDisjointConnectedIterates_iff_of_homeomorph {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    {h : X ≃ₜ Y} {f : X ≃ₜ X} {g : Y ≃ₜ Y} (hconj : Function.Semiconj h f g) :
    HasShrinkingDisjointConnectedIterates f ↔ HasShrinkingDisjointConnectedIterates g :=
  ⟨hasShrinkingDisjointConnectedIterates_of_semiconj_compactSpace hconj,
    hasShrinkingDisjointConnectedIterates_of_semiconj_compactSpace (h := h.symm)
      (fun y ↦ h.injective (by rw [h.apply_symm_apply, hconj, h.apply_symm_apply]))⟩

end PropertyP

/-! ### 2. Repaired two-sided wandering-locus local constancy theorem -/

section WanderingConstancy

variable {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] [LocallyConnectedSpace X]

/-- On a bounded locally connected pseudometric space (in particular, any compact locally connected
metric space), if both $f : X \simeq_t X$ and $f^{-1}$ satisfy
`Papers.arxiv_2510_17255.HasShrinkingDisjointConnectedIterates`, then every expansive observable
$\varphi \in \mathrm{Exp}(f)$ is locally constant on the wandering locus $X \setminus \Omega(f)$.
-/
theorem IsExpansiveObservable.isLocallyConstantOnSubspace_compl_nonwanderingSet
    {f : X ≃ₜ X} {φ : C(X, ℂ)} (hφ : IsExpansiveObservable f φ)
    (hf : HasShrinkingDisjointConnectedIterates f)
    (hfsymm : HasShrinkingDisjointConnectedIterates f.symm) :
    IsLocallyConstantOnSubspace (nonwanderingSet ⇑f)ᶜ φ := by
  obtain ⟨δ, hδ_exp⟩ := isExpansiveObservable_iff.mp hφ
  obtain ⟨hδ, hexp⟩ := isExpansiveObservableWith_iff.mp hδ_exp
  rw [isLocallyConstantOnSubspace_iff]
  intro x hx
  have hx_nw : ¬ IsNonwanderingPt (⇑f) x := by
    rwa [Set.mem_compl_iff, mem_nonwanderingSet_iff] at hx
  rw [isNonwanderingPt_iff_image] at hx_nw
  push Not at hx_nw
  obtain ⟨W, hW_nhds, hW_disj⟩ := hx_nw
  obtain ⟨O, hOW, hO_open, hxO, hO_conn⟩ :=
    (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance) x W hW_nhds
  have hO_zpow : Pairwise (fun i j : ℤ ↦ Disjoint (⇑(f ^ i) '' O) (⇑(f ^ j) '' O)) :=
    (pairwise_disjoint_zpow_image_iff_forall_disjoint f O).mpr fun k hk ↦
      (Set.disjoint_iff_inter_eq_empty.mpr (hW_disj k hk)).mono (Set.image_mono hOW) hOW
  have hO_zpow_symm :
      Pairwise (fun i j : ℤ ↦ Disjoint (⇑(f.symm ^ i) '' O) (⇑(f.symm ^ j) '' O)) := by
    intro i j hij
    have heq : ∀ m : ℤ, ⇑(f.symm ^ m) '' O = ⇑(f ^ (-m)) '' O := fun m ↦ by
      ext z; simp only [Set.mem_image, homeomorph_symm_zpow_apply]
    rw [heq i, heq j]
    exact hO_zpow fun h ↦ hij (neg_inj.mp h)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (hasShrinkingDisjointConnectedIterates_iff_zpow.mp hf O hO_open hO_conn hO_zpow) δ hδ
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (hasShrinkingDisjointConnectedIterates_iff_zpow.mp hfsymm O hO_open hO_conn hO_zpow_symm) δ hδ
  let N : ℕ := max N₁ N₂
  let U : Set X := O ∩ ⋂ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ⇑(f ^ i) ⁻¹' Metric.ball ((f ^ i) x) δ
  have hU_nhds : U ∈ nhds x := Filter.inter_mem (hO_open.mem_nhds hxO)
    ((Filter.biInter_finset_mem _).mpr fun i _ ↦
      (f ^ i).continuous.continuousAt (Metric.ball_mem_nhds _ hδ))
  refine ⟨U, hU_nhds, fun y hy ↦ hexp fun i ↦ ?_⟩
  rcases hy.1 with ⟨hyO, hy_fin⟩
  by_cases hi : i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
  · exact (Metric.mem_ball.mp (Set.mem_iInter₂.mp hy_fin i hi)).le
  · rw [Finset.mem_Icc, not_and_or] at hi
    rcases hi with hlt_neg | hgt_pos
    · let m : ℕ := (-i).toNat
      have hi_eq : i = -(m : ℤ) := by omega
      have hdiam : Metric.diam ((⇑f.symm)^[m] '' O) < δ := by
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] using
          hN₂ m (by omega)
      rw [hi_eq, ← homeomorph_symm_zpow_apply, ← homeomorph_symm_zpow_apply,
        homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate]
      exact (Metric.dist_le_diam_of_mem (BoundedSpace.bounded_univ.subset (Set.subset_univ _))
        (Set.mem_image_of_mem _ hyO) (Set.mem_image_of_mem _ hxO)).trans hdiam.le
    · let m : ℕ := i.toNat
      have hi_eq : i = (m : ℤ) := by omega
      have hdiam : Metric.diam ((⇑f)^[m] '' O) < δ := by
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] using
          hN₁ m (by omega)
      rw [hi_eq, homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate]
      exact (Metric.dist_le_diam_of_mem (BoundedSpace.bounded_univ.subset (Set.subset_univ _))
        (Set.mem_image_of_mem _ hyO) (Set.mem_image_of_mem _ hxO)).trans hdiam.le

end WanderingConstancy

/-! ### 3. One-dimensional Property `(P)` on $[0, 1]$, $\mathbb{R} / \mathbb{Z}$, and $S^1$ -/

section OneDimensionalPropertyP

private lemma tendsto_diam_zero_of_pairwise_disjoint_isPreconnected_subset_Icc
    {I : ℕ → Set ℝ} (N₀ : ℕ) (hsub : ∀ n ≥ N₀, I n ⊆ Set.Icc (0 : ℝ) 1)
    (hconn : ∀ n ≥ N₀, IsPreconnected (I n))
    (hdisj : Pairwise (fun m n : {k : ℕ // N₀ ≤ k} ↦ Disjoint (I m.1) (I n.1))) :
    Filter.Tendsto (fun n : ℕ ↦ Metric.diam (I n)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let S : Set ℕ := {n : ℕ | N₀ ≤ n ∧ ε ≤ Metric.diam (I n)}
  have hfin : S.Finite := by
    by_contra hinf
    have : Infinite S := Set.infinite_coe_iff.mpr hinf
    have hex : ∀ s : S, ∃ a ∈ I s.1, ∃ b ∈ I s.1, ε / 2 ≤ b - a := fun s ↦ by
      by_contra! hsmall
      have hle : Metric.diam (I s.1) ≤ ε / 2 :=
        Metric.diam_le_of_forall_dist_le (half_pos hε).le fun x hx y hy ↦ by
          rw [Real.dist_eq]
          rcases le_total x y with hxy | hyx
          · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]; exact (hsmall x hx y hy).le
          · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; exact (hsmall y hy x hx).le
      linarith [s.2.2]
    choose a ha b hb hlen using hex
    have hIoo_sub : ∀ s : S, Set.Ioo (a s) (b s) ⊆ I s.1 := fun s ↦
      Set.Ioo_subset_Icc_self.trans ((hconn s.1 s.2.1).Icc_subset (ha s) (hb s))
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / (ε / 2))
    obtain ⟨F, hF_card⟩ := Infinite.exists_subset_card_eq S K
    have hF_disj : (F : Set S).PairwiseDisjoint (fun s : S ↦ Set.Ioo (a s) (b s)) :=
      fun s₁ _ s₂ _ hne ↦ (@hdisj ⟨s₁.1, s₁.2.1⟩ ⟨s₂.1, s₂.2.1⟩
        fun heq ↦ hne (Subtype.ext (Subtype.mk.inj heq))).mono (hIoo_sub s₁) (hIoo_sub s₂)
    have hvol_eq : MeasureTheory.volume (⋃ s ∈ F, Set.Ioo (a s) (b s)) =
        ∑ s ∈ F, MeasureTheory.volume (Set.Ioo (a s) (b s)) :=
      MeasureTheory.measure_biUnion_finset hF_disj fun _ _ ↦ measurableSet_Ioo
    have hvol_le : MeasureTheory.volume (⋃ s ∈ F, Set.Ioo (a s) (b s)) ≤ ENNReal.ofReal 1 := by
      have hmono := MeasureTheory.measure_mono (μ := MeasureTheory.volume)
        (Set.iUnion₂_subset fun s (_ : s ∈ F) ↦ (hIoo_sub s).trans (hsub s.1 s.2.1))
      rwa [Real.volume_Icc, sub_zero] at hmono
    have hsum_ge : ENNReal.ofReal ((K : ℝ) * (ε / 2)) ≤
        ∑ s ∈ F, MeasureTheory.volume (Set.Ioo (a s) (b s)) :=
      calc ENNReal.ofReal ((K : ℝ) * (ε / 2))
          = ∑ _s ∈ F, ENNReal.ofReal (ε / 2) := by
            rw [Finset.sum_const, hF_card, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
        _ ≤ ∑ s ∈ F, MeasureTheory.volume (Set.Ioo (a s) (b s)) :=
            Finset.sum_le_sum fun s _ ↦ Real.volume_Ioo ▸ ENNReal.ofReal_le_ofReal (hlen s)
    have hle_one :=
      (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (hsum_ge.trans (hvol_eq ▸ hvol_le))
    linarith [(div_lt_iff₀ (half_pos hε)).mp hK]
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨max N₀ (M + 1), fun n hn ↦ ?_⟩
  have hlt : Metric.diam (I n) < ε := by
    by_contra! hge; have hle := hM ⟨le_trans (le_max_left _ _) hn, hge⟩; omega
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]

/-- Every self-homeomorphism $f : [0, 1] \simeq_t [0, 1]$ of `unitInterval` satisfies Property `(P)`
(`Papers.arxiv_2510_17255.HasShrinkingDisjointConnectedIterates`). -/
theorem hasShrinkingDisjointConnectedIterates_unitInterval (f : unitInterval ≃ₜ unitInterval) :
    HasShrinkingDisjointConnectedIterates f := by
  intro O _ hO_conn hdisj
  let I : ℕ → Set ℝ := fun n ↦ Subtype.val '' ((⇑f)^[n] '' O)
  have hiso : Isometry (Subtype.val : unitInterval → ℝ) := Isometry.of_dist_eq fun _ _ ↦ rfl
  rw [show (fun n : ℕ ↦ Metric.diam ((⇑f)^[n] '' O)) = fun n : ℕ ↦ Metric.diam (I n) from
    funext fun _ ↦ (hiso.diam_image _).symm]
  refine tendsto_diam_zero_of_pairwise_disjoint_isPreconnected_subset_Icc 1 (fun _ _ ↦ ?_)
    (fun n _ ↦ ((hO_conn.image _ (f.continuous.iterate n).continuousOn).image _
      continuous_subtype_val.continuousOn).isPreconnected)
    fun m n hmn ↦ Set.disjoint_image_of_injective Subtype.val_injective <|
      @hdisj ⟨m.1, m.2⟩ ⟨n.1, n.2⟩ fun h ↦ hmn (Subtype.ext (Subtype.mk.inj h))
  rintro _ ⟨x, _, rfl⟩; exact x.2

/-- Every self-homeomorphism $f : \mathbb{R}/\mathbb{Z} \simeq_t \mathbb{R}/\mathbb{Z}$ of
`UnitAddCircle` satisfies Property `(P)`
(`Papers.arxiv_2510_17255.HasShrinkingDisjointConnectedIterates`). -/
theorem hasShrinkingDisjointConnectedIterates_unitAddCircle (f : UnitAddCircle ≃ₜ UnitAddCircle) :
    HasShrinkingDisjointConnectedIterates f := by
  intro O _ hO_conn hdisj
  let U : ℕ → Set UnitAddCircle := fun n ↦ (⇑f)^[n] '' O
  have hex_avoid : ∃ N₀ ≥ 1, ∀ n ≥ N₀, (0 : UnitAddCircle) ∉ U n := by
    by_cases h0 : ∃ k : {k : ℕ // 0 < k}, (0 : UnitAddCircle) ∈ U k.1
    · obtain ⟨k₀, hk₀⟩ := h0
      refine ⟨k₀.1 + 1, by omega, fun n hn hn0 ↦ Set.disjoint_left.mp
        (@hdisj ⟨n, by omega⟩ k₀ fun h ↦ ?_) hn0 hk₀⟩
      have hval : n = k₀.1 := congrArg Subtype.val h; omega
    · push Not at h0; exact ⟨1, le_rfl, fun n hn ↦ h0 ⟨n, hn⟩⟩
  obtain ⟨N₀, _, hN₀⟩ := hex_avoid
  let g : UnitAddCircle → ℝ := fun x ↦ (AddCircle.equivIco (1 : ℝ) (0 : ℝ) x : ℝ)
  have hg_left : Function.LeftInverse ((↑) : ℝ → UnitAddCircle) g := fun _ ↦
    AddCircle.coe_equivIco (p := (1 : ℝ)) (a := (0 : ℝ))
  let I : ℕ → Set ℝ := fun n ↦ g '' U n
  have hsub : ∀ n ≥ N₀, I n ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro n _ _ ⟨x, _, rfl⟩
    have hmem := (AddCircle.equivIco (1 : ℝ) (0 : ℝ) x).2; exact ⟨hmem.1, by linarith [hmem.2]⟩
  have hconn : ∀ n ≥ N₀, IsPreconnected (I n) := fun n hn ↦ by
    have hg_cont : ContinuousOn g (U n) := fun x hx ↦ by
      have hx0 : x ≠ ((0 : ℝ) : UnitAddCircle) := fun h ↦ by
        rw [AddCircle.coe_zero (1 : ℝ)] at h; exact hN₀ n hn (h ▸ hx)
      exact (continuousAt_subtype_val.comp
        (AddCircle.continuousAt_equivIco (1 : ℝ) (0 : ℝ) hx0)).continuousWithinAt
    exact ((hO_conn.image _ (f.continuous.iterate n).continuousOn).image g hg_cont).isPreconnected
  have hdisj_I : Pairwise (fun m n : {k : ℕ // N₀ ≤ k} ↦ Disjoint (I m.1) (I n.1)) :=
    fun m n hmn ↦ Set.disjoint_image_of_injective hg_left.injective <|
      @hdisj ⟨m.1, by omega⟩ ⟨n.1, by omega⟩ fun h ↦ hmn (Subtype.ext (Subtype.mk.inj h))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ Metric.diam_nonneg) ?_
    (tendsto_diam_zero_of_pairwise_disjoint_isPreconnected_subset_Icc N₀ hsub hconn hdisj_I)
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦
    Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun x hx y hy ↦ ?_⟩
  have hdist_le : dist x y ≤ dist (g x) (g y) := by
    conv_lhs => rw [← hg_left x, ← hg_left y]
    rw [dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub]; exact QuotientAddGroup.norm_mk_le_norm
  exact hdist_le.trans (Metric.dist_le_diam_of_mem ((Metric.isBounded_Icc (0 : ℝ) 1).subset
    (hsub n hn)) (Set.mem_image_of_mem g hx) (Set.mem_image_of_mem g hy))

/-- Every self-homeomorphism $f : S^1 \simeq_t S^1$ of `Circle` satisfies Property `(P)`
(`Papers.arxiv_2510_17255.HasShrinkingDisjointConnectedIterates`). -/
theorem hasShrinkingDisjointConnectedIterates_circle (f : Circle ≃ₜ Circle) :
    HasShrinkingDisjointConnectedIterates f := by
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let f₀ : UnitAddCircle ≃ₜ UnitAddCircle := e.trans (f.trans e.symm)
  exact (hasShrinkingDisjointConnectedIterates_iff_of_homeomorph
    (h := e) (f := f₀) (g := f) (fun x ↦ e.apply_symm_apply (f (e x)))).mp
    (hasShrinkingDisjointConnectedIterates_unitAddCircle f₀)

namespace IsExpansiveObservable

/-- Every expansive observable $\varphi \in \mathrm{Exp}(f)$ of $f : [0, 1] \simeq_t [0, 1]$ on
`unitInterval` is locally constant on $[0, 1] \setminus \Omega(f)$. -/
theorem isLocallyConstantOnSubspace_compl_nonwanderingSet_unitInterval
    {f : unitInterval ≃ₜ unitInterval} {φ : C(unitInterval, ℂ)} (hφ : IsExpansiveObservable f φ) :
    IsLocallyConstantOnSubspace (nonwanderingSet ⇑f)ᶜ φ := by
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  exact hφ.isLocallyConstantOnSubspace_compl_nonwanderingSet
    (hasShrinkingDisjointConnectedIterates_unitInterval f)
    (hasShrinkingDisjointConnectedIterates_unitInterval f.symm)

/-- Every expansive observable $\varphi \in \mathrm{Exp}(f)$ of
$f : \mathbb{R}/\mathbb{Z} \simeq_t \mathbb{R}/\mathbb{Z}$ on `UnitAddCircle` is locally constant
on $(\mathbb{R}/\mathbb{Z}) \setminus \Omega(f)$. -/
theorem isLocallyConstantOnSubspace_compl_nonwanderingSet_unitAddCircle
    {f : UnitAddCircle ≃ₜ UnitAddCircle} {φ : C(UnitAddCircle, ℂ)}
    (hφ : IsExpansiveObservable f φ) :
    IsLocallyConstantOnSubspace (nonwanderingSet ⇑f)ᶜ φ := by
  have : LocallyConnectedSpace UnitAddCircle :=
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.isCoinducing.locallyConnectedSpace
  exact hφ.isLocallyConstantOnSubspace_compl_nonwanderingSet
    (hasShrinkingDisjointConnectedIterates_unitAddCircle f)
    (hasShrinkingDisjointConnectedIterates_unitAddCircle f.symm)

/-- Every expansive observable $\varphi \in \mathrm{Exp}(f)$ of $f : S^1 \simeq_t S^1$ on `Circle`
is locally constant on $S^1 \setminus \Omega(f)$. -/
theorem isLocallyConstantOnSubspace_compl_nonwanderingSet_circle
    {f : Circle ≃ₜ Circle} {φ : C(Circle, ℂ)} (hφ : IsExpansiveObservable f φ) :
    IsLocallyConstantOnSubspace (nonwanderingSet ⇑f)ᶜ φ := by
  have : LocallyConnectedSpace UnitAddCircle :=
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.isCoinducing.locallyConnectedSpace
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have : LocallyConnectedSpace Circle :=
    (e.isOpenMap.isQuotientMap e.continuous e.surjective).isCoinducing.locallyConnectedSpace
  exact hφ.isLocallyConstantOnSubspace_compl_nonwanderingSet
    (hasShrinkingDisjointConnectedIterates_circle f)
    (hasShrinkingDisjointConnectedIterates_circle f.symm)

end IsExpansiveObservable

/-- Non-vacuity witness for the two-sided wandering-locus local constancy theorem: the squaring
self-homeomorphism $x \mapsto x^2$ on `unitInterval` satisfies Property `(P)` in both directions
and has nonempty wandering locus $[0, 1] \setminus \Omega(f)$. -/
theorem exists_twoSided_shrinkingDisjointConnectedIterates_nonempty_wandering :
    ∃ f : unitInterval ≃ₜ unitInterval,
      HasShrinkingDisjointConnectedIterates f ∧
      HasShrinkingDisjointConnectedIterates f.symm ∧
      (nonwanderingSet ⇑f)ᶜ.Nonempty := by
  let f : unitInterval ≃ₜ unitInterval :=
    { toFun := fun x ↦ ⟨(x : ℝ) ^ 2, ⟨sq_nonneg x.1, by nlinarith [x.2.1, x.2.2]⟩⟩
      invFun := fun x ↦ ⟨Real.sqrt (x : ℝ), ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr x.2.2⟩⟩
      left_inv := fun x ↦ Subtype.ext (Real.sqrt_sq x.2.1)
      right_inv := fun x ↦ Subtype.ext (Real.sq_sqrt x.2.1)
      continuous_toFun := (continuous_subtype_val.pow 2).subtype_mk _
      continuous_invFun := (Real.continuous_sqrt.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨f, hasShrinkingDisjointConnectedIterates_unitInterval f,
    hasShrinkingDisjointConnectedIterates_unitInterval f.symm, ⟨1 / 2, by norm_num⟩, ?_⟩
  rw [Set.mem_compl_iff, mem_nonwanderingSet_iff, isNonwanderingPt_iff_image]
  push Not
  let U : Set unitInterval := {x | (2 / 5 : ℝ) < x} ∩ {x | (x : ℝ) < 3 / 5}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hdec : ∀ k : ℕ, ∀ y : unitInterval, (((⇑f)^[k] y : unitInterval) : ℝ) ≤ (y : ℝ) := by
    intro k
    induction k with
    | zero => intro y; exact le_rfl
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply']
      have hsq : ((((⇑f)^[k] y : unitInterval) : ℝ)) ^ 2 ≤ ((⇑f)^[k] y : unitInterval) := by
        nlinarith [((⇑f)^[k] y).2.1, ((⇑f)^[k] y).2.2]
      exact hsq.trans (ih y)
  refine ⟨U, hU_open.mem_nhds ⟨by norm_num, by norm_num⟩, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  ext z
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨y, hyU, rfl⟩ hzy
  have hle : (((⇑f)^[m + 1] y : unitInterval) : ℝ) ≤ (y : ℝ) ^ 2 := by
    rw [Function.iterate_succ_apply]
    exact hdec m (f y)
  have hy_nonneg : (0 : ℝ) ≤ y := y.2.1
  have hy_lt : (y : ℝ) < 3 / 5 := hyU.2
  have hz_gt : (2 / 5 : ℝ) < (((⇑f)^[m + 1] y : unitInterval) : ℝ) := hzy.1
  nlinarith

end OneDimensionalPropertyP

end Papers.arxiv_2510_17255
