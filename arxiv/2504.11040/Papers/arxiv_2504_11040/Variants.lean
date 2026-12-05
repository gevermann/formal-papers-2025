module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "Infinite topological
   entropy, positive mean dimension, and factors of subshifts", arXiv:2504.11040v1,
   https://arxiv.org/abs/2504.11040v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11040.MainTheorem

import PaperLib.Dynamics.TopologicalEntropy.IterateProduct

/-!
# Variants of the Main Theorem and Conjecture Confirmation (`arXiv:2504.11040`, §3.2–§3.3)

This module formalizes Section 3.2 (Theorems 3.1 and 3.2) and the subshift-of-block-type case of
Section 3.3 (Conjecture 3.3) of Lei Jin and Yixiao Qiao, *"Infinite topological entropy, positive
mean dimension, and factors of subshifts"* (`arXiv:2504.11040v1`):

1. **Factor dichotomy for arbitrary subshifts of block type (`\label{main3}`, `main.tex:120–122`)**:
   - `dichotomy_factor_of_blockSubshift` and `theorem_main3`: for any compact metrizable alphabet
     $A$, positive integer $n > 0$, and path-connected closed subset $B \subseteq A^n$, every
     compact metrizable factor $(Z, R)$ of the subshift of block type $(X, \sigma)$ associated
     with $(n, B)$ has either zero topological entropy (and zero mean dimension, indeed finite
     carrier) or strictly positive mean dimension and infinite topological entropy.
2. **Equivalence for arbitrary subshifts of block type (`\label{main2}`, `main.tex:114–116`)**:
   - `hasCompletelyInfiniteEntropy_iff_hasCompletelyPositiveMeanDim_blockSubshift`: for any
     compact metrizable alphabet $A$, $n > 0$, and path-connected closed $B \subseteq A^n$,
     $(X, \sigma)$ has completely infinite topological entropy if and only if it has completely
     positive mean dimension.
3. **Conjecture 3.3 (`\label{conjecture}`, `main.tex:127–135`)**:
   - `Dynamics.FactorEntropyMeanDimConjecture` (`PaperLib.Dynamics.Amenable.FullShiftFactor`)
     formalizes Conjecture 3.3; `factorEntropyMeanDim_blockSubshiftHomeomorph` confirms it for
     every subshift of block type $(X, \sigma)$ associated with a path-connected closed block $B$.
-/

public section

open Dynamics Filter Function Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2504_11040

universe u v

private lemma akmEntropy_eq_top_of_iterate_eq_top {Z : Type v}
    [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace.MetrizableSpace Z]
    {R : Z → Z} (hR : Continuous R) {n : ℕ} (hn : 0 < n)
    (htop : akmEntropy (R^[n]) Set.univ = ⊤) :
    akmEntropy R Set.univ = ⊤ := by
  let uZ : UniformSpace Z := (TopologicalSpace.metrizableSpaceMetric Z).toUniformSpace
  have hcov_top : @coverEntropy Z uZ (R^[n]) Set.univ = ⊤ := by
    rw [← @akmEntropy_eq_coverEntropy Z uZ (R^[n]) Set.univ isCompact_univ
      (mapsTo_univ (R^[n]) Set.univ)]
    exact htop
  rw [@akmEntropy_eq_coverEntropy Z uZ R Set.univ isCompact_univ (mapsTo_univ R Set.univ)]
  rw [@coverEntropy_iterate_of_compactSpace Z uZ _ R hR Set.univ n hn] at hcov_top
  by_contra hne
  rcases eq_bot_or_bot_lt (@coverEntropy Z uZ R Set.univ) with hbot | hbot_lt
  · have hn_pos : (0 : EReal) < (n : EReal) := by exact_mod_cast hn
    rw [hbot, EReal.mul_bot_of_pos hn_pos] at hcov_top
    exact bot_ne_top hcov_top
  · lift (@coverEntropy Z uZ R Set.univ) to ℝ using ⟨hne, hbot_lt.ne'⟩ with r
    have hn_coe : (n : EReal) = ((n : ℝ) : EReal) := (EReal.coe_natCast (n := n)).symm
    rw [hn_coe, ← EReal.coe_mul] at hcov_top
    exact EReal.coe_ne_top _ hcov_top

/-- **Strong dichotomy for factors of subshifts of block type (`\label{main3}`,
`main.tex:120–122`)**: let $A$ be a compact metrizable space, $n > 0$, and $B \subseteq A^n$ a
path-connected closed subset. Every compact metrizable factor $(Z, R)$ of the subshift of block
type $(X, \sigma)$ associated with $(n, B)$ satisfies either
$h_{\mathrm{AKM}}(R, Z) = 0 \land \mathrm{mdim}(Z, R) = 0$ (when every phase image $\pi(X_r)$ is a
subsingleton, forcing $Z$ to be finite) or
$\mathrm{mdim}(Z, R) > 0 \land h_{\mathrm{AKM}}(R, Z) = \infty$. -/
theorem dichotomy_factor_of_blockSubshift {A : Type u} {Z : Type v}
    [TopologicalSpace A] [CompactSpace A] [TopologicalSpace.MetrizableSpace A]
    [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace.MetrizableSpace Z]
    {n : ℕ} (hn : 0 < n) {B : Set (Fin n → A)}
    (hB_closed : IsClosed B) (hB_path : IsPathConnected B)
    {R : Z → Z} (hR : Continuous R)
    {π : blockSubshiftSet n B → Z}
    (hπ : IsTopologicalSemiconj π (blockSubshift n B) R) :
    (akmEntropy R Set.univ = 0 ∧ meanDim R = 0) ∨
      (0 < meanDim R ∧ akmEntropy R Set.univ = ⊤) := by
  have : CompactSpace (blockSubshiftSet n B) :=
    isCompact_iff_compactSpace.mp (isClosed_blockSubshiftSet hn hB_closed).isCompact
  have hX_ne : Nonempty (blockSubshiftSet n B) :=
    Set.nonempty_coe_sort.mpr (nonempty_blockSubshiftSet hn hB_path.nonempty)
  have hZ_ne : Nonempty Z := ⟨π (Classical.arbitrary _)⟩
  let F : Fin n → Set (blockSubshiftSet n B) := fun r ↦ blockPhaseInSubshift n B (r.1 : ℤ)
  have hcov : (⋃ r : Fin n, π '' F r) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨x, rfl⟩ := hπ.surjective z
    have hx : x.1 ∈ ⋃ r : Fin n, blockPhaseSet n B (r.1 : ℤ) :=
      blockSubshiftSet_eq_iUnion_fin hn B ▸ x.2
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hx
    exact ⟨r, x, mem_blockPhaseInSubshift_iff.mpr hr, rfl⟩
  by_cases hall : ∀ r : Fin n, (π '' F r).Subsingleton
  · have hfin_univ : (Set.univ : Set Z).Finite := by
      rw [← hcov]
      exact Set.finite_iUnion fun r ↦ (hall r).finite
    have : Finite Z := Set.finite_univ_iff.mp hfin_univ
    exact Or.inl ⟨akmEntropy_eq_zero_of_finite, meanDim_eq_zero_of_finite R⟩
  · push Not at hall
    rcases hall with ⟨r, hr_not_sub⟩
    have : Nontrivial (π '' F r) := Set.nontrivial_coe_sort.mpr hr_not_sub
    have hFr : IsClosedInvariant ((blockSubshift n B)^[n]) (F r) :=
      isClosedInvariant_blockPhaseInSubshift hB_closed (r.1 : ℤ)
    have hπn : IsTopologicalSemiconj π ((blockSubshift n B)^[n]) (R^[n]) := hπ.iterate n
    have hZr : IsClosedInvariant (R^[n]) (π '' F r) := by
      refine ⟨(hFr.1.isCompact.image hπn.continuous).isClosed, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨(blockSubshift n B)^[n] x, hFr.2 hx, hπn.semiconj x⟩
    have : CompactSpace (π '' F r) := isCompact_iff_compactSpace.mp hZr.1.isCompact
    let Rr : (π '' F r) → (π '' F r) := hZr.2.restrict (R^[n]) (π '' F r) (π '' F r)
    have hRr_cont : Continuous Rr := ((hR.iterate n).comp continuous_subtype_val).subtype_mk _
    let πr : F r → (π '' F r) := fun x ↦ ⟨π x.1, x.1, x.2, rfl⟩
    have hπr : IsTopologicalSemiconj πr
        (hFr.2.restrict ((blockSubshift n B)^[n]) (F r) (F r)) Rr := by
      rw [isTopologicalSemiconj_iff]
      refine ⟨(hπn.continuous.comp continuous_subtype_val).subtype_mk _, ?_, fun x ↦
        Subtype.ext (hπn.semiconj x.1)⟩
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have hconj := isTopologicallyConjugate_blockPhaseInSubshift hB_closed (r.1 : ℤ)
    have hmdim_Fr : HasCompletelyPositiveMeanDim
        (hFr.2.restrict ((blockSubshift n B)^[n]) (F r) (F r)) :=
      hconj.hasCompletelyPositiveMeanDim_iff.mpr
        (hasCompletelyPositiveMeanDim_blockPhaseIterateMap hn hB_closed hB_path (r.1 : ℤ))
    have hent_Fr : HasCompletelyInfiniteEntropy
        (hFr.2.restrict ((blockSubshift n B)^[n]) (F r) (F r)) :=
      hconj.hasCompletelyInfiniteEntropy_iff.mpr
        (hasCompletelyInfiniteEntropy_blockPhaseIterateMap hn hB_closed hB_path (r.1 : ℤ))
    have hmdim_pos_n : 0 < meanDim (R^[n]) :=
      (hmdim_Fr.meanDim_pos hRr_cont hπr).trans_le
        (meanDim_le_of_semiconj_injective continuous_subtype_val Subtype.val_injective
          (fun _ ↦ rfl))
    have hmdim_pos : 0 < meanDim R := by
      rw [meanDim_iterate hR n] at hmdim_pos_n
      exact pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hmdim_pos_n
    have hent_top_n : akmEntropy (R^[n]) Set.univ = ⊤ :=
      top_unique (hent_Fr.akmEntropy_eq_top hRr_cont hπr ▸ akmEntropy_restrict_le hZr)
    exact Or.inr ⟨hmdim_pos, akmEntropy_eq_top_of_iterate_eq_top hR hn hent_top_n⟩

/-- **Theorem 3.2 (`\label{main3}`, `main.tex:120–122`)**:
Let $A$ be a compact metrizable space, $n$ a positive integer, and $B \subseteq A^n$ a
path-connected closed subset. Then every compact metrizable factor $(Z, R)$ of the subshift of
block type $(X, \sigma)$ associated with $(n, B)$ has either zero topological entropy or positive
mean dimension (and hence infinite topological entropy). -/
theorem theorem_main3 {A : Type u} {Z : Type v}
    [TopologicalSpace A] [CompactSpace A] [TopologicalSpace.MetrizableSpace A]
    [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace.MetrizableSpace Z]
    {n : ℕ} (hn : 0 < n) {B : Set (Fin n → A)}
    (hB_closed : IsClosed B) (hB_path : IsPathConnected B)
    {R : Z → Z} (hR : Continuous R)
    {π : blockSubshiftSet n B → Z}
    (hπ : IsTopologicalSemiconj π (blockSubshift n B) R) :
    akmEntropy R Set.univ = 0 ∨ (0 < meanDim R ∧ akmEntropy R Set.univ = ⊤) :=
  (dichotomy_factor_of_blockSubshift hn hB_closed hB_path hR hπ).imp And.left id

/-- **Theorem 3.1 (`\label{main2}`, `main.tex:114–116`)**:
Let $A$ be a compact metrizable space, $n$ a positive integer, and $B \subseteq A^n$ a
path-connected closed subset. For the subshift of block type $(X, \sigma)$ of $(A^\mathbb{Z},
\sigma)$ associated with $(n, B)$, every nontrivial factor has infinite topological entropy if and
only if every nontrivial factor has positive mean dimension. -/
theorem hasCompletelyInfiniteEntropy_iff_hasCompletelyPositiveMeanDim_blockSubshift
    {A : Type u} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace.MetrizableSpace A]
    {n : ℕ} (hn : 0 < n) {B : Set (Fin n → A)}
    (hB_closed : IsClosed B) (hB_path : IsPathConnected B) :
    HasCompletelyInfiniteEntropy (blockSubshift n B) ↔
      HasCompletelyPositiveMeanDim (blockSubshift n B) := by
  constructor
  · intro hent
    rw [hasCompletelyPositiveMeanDim_iff]
    intro Z _ _ _ _ R hR ⟨π, hπ⟩
    rcases dichotomy_factor_of_blockSubshift hn hB_closed hB_path hR hπ with ⟨h0, _⟩ | ⟨hpos, _⟩
    · have htop := hent.akmEntropy_eq_top hR hπ
      rw [h0] at htop
      exact False.elim (EReal.zero_ne_top htop)
    · exact hpos
  · intro hmdim
    rw [hasCompletelyInfiniteEntropy_iff]
    intro Z _ _ _ _ R hR ⟨π, hπ⟩
    rcases dichotomy_factor_of_blockSubshift hn hB_closed hB_path hR hπ with ⟨_, h0⟩ | ⟨_, htop⟩
    · have hpos := hmdim.meanDim_pos hR hπ
      rw [h0] at hpos
      exact False.elim (lt_irrefl 0 hpos)
    · exact htop

/-- **Verification of Conjecture 3.3 (`\label{conjecture}`, `main.tex:127–135`) for subshifts of
block type**: the self-homeomorphism `blockSubshiftHomeomorph n B` satisfies the equivalence of
`Dynamics.FactorEntropyMeanDimConjecture`. -/
theorem factorEntropyMeanDim_blockSubshiftHomeomorph
    {A : Type u} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace.MetrizableSpace A]
    {n : ℕ} (hn : 0 < n) {B : Set (Fin n → A)}
    (hB_closed : IsClosed B) (hB_path : IsPathConnected B) :
    HasCompletelyInfiniteEntropy ⇑(blockSubshiftHomeomorph n B) ↔
      HasCompletelyPositiveMeanDim ⇑(blockSubshiftHomeomorph n B) := by
  rw [coe_blockSubshiftHomeomorph]
  exact hasCompletelyInfiniteEntropy_iff_hasCompletelyPositiveMeanDim_blockSubshift hn hB_closed
    hB_path

end Papers.arxiv_2504_11040
