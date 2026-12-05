module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loic Foissy, Xiao-Song Peng, Yunzhou Xie,
   Yi Zhang, "Moerdijk Hopf algebras of decorated rooted forests: an operated algebra approach",
   arXiv:2508.18658 (v1), https://arxiv.org/abs/2508.18658. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18658.DualProductExamples

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# `(1, 2)`-Quasi-Shuffle Matrices and Deformed Dual Product Examples

This module formalizes in Lean with standard axioms the complete `(1, 2)`-quasi-shuffle matrix
calculations for `F = leafXForest x` and `G = graftForest α (leafXForest x)`, the resulting
`5`-term expansion of the deformed dual product `bullet_x ★_μ B_α^+(bullet_x)` (Remark 2.24), and
formal refutations of the invalid internal-`X` tree and `(312)`-matrix claims printed in the
compiled source.

## Main declarations

- `Papers.«arxiv-2508.18658».example_quasiShuffleMatrices_one_two`: complete computation of
  `quasiShuffleMatrices σ A B` across all five `(1, 2)`-quasi-shuffles in `QuasiShuffle 1 2`
  (`1`, `1`, `2`, `0`, and `1` matrices).
- `Papers.«arxiv-2508.18658».example_deformedDualMul_leafX_graft_leafX`: corrected `5`-term
  deformed dual product expansion `jX R μ x ★_μ B_α^+(bullet_x)` over any `[CommSemiring R]`.
- `Papers.«arxiv-2508.18658».example_quasiShuffle_erratum_not_internal_omega`,
  `example_quasiShuffle_erratum_matrix_card`, `example_quasiShuffle_erratum_ne`: formal refutations
  of the invalid internal-`X` three-vertex chain (`¬ IsInternalOmegaTree`), the non-representable
  `(312)`-matrix (`¬ IsForestRepresentable`, `card = 2`, total count `5`), and the `6`-term sum.

## Source correspondence

- `MHopfalgebra-26Aug26.tex` (`arXiv:2508.18658v1`):
  - Section 2.5, Remark 2.24 (lines 1760–1769): `example_quasiShuffleMatrices_one_two`,
    `example_deformedDualMul_leafX_graft_leafX`, and the erratum refutations.

## Formalization notes

All compiled source discrepancies below refer to `MHopfalgebra-26Aug26.tex` (`arXiv:2508.18658v1`):

1. Section 2.5, Remark 2.24, lines 1764 and 1767: prints the three-vertex chain
   `\tdtroisdeux{$\alpha$}{$x$}{$x$}` with an `X`-decorated internal vertex, giving `6` terms
   (counting multiplicity) at `λ = 1`. By `IsInternalOmegaTree` (Section 2.1) and `leafX_rightR`,
   internal vertices must lie in `Ω` (`badTree` fails `IsInternalOmegaTree`, `badQuasi312` fails
   `IsForestRepresentable`), so `(312)` has cardinality `2` and the true expansion has `5` terms.
-/

public section

namespace Papers.arxiv_2508_18658

/-! ### 1. Quasi-Shuffle Matrix Sets and Deformed Dual Product Expansion -/

section QuasiShuffleProductExamples

private def qshRelTuple3 {X Ω : Type*} (C : ForestRepMatrixN X Ω (1 + 2)) :
    ForestRelSym × ForestRelSym × ForestRelSym :=
  (relAt C 0 1, relAt C 0 2, relAt C 1 2)

private lemma ext_qshRelTuple3 {X Ω : Type*} {C₁ C₂ : ForestRepMatrixN X Ω (1 + 2)}
    (hd : ∀ i : Fin (1 + 2), decorAt C₁ i = decorAt C₂ i)
    (hr : qshRelTuple3 C₁ = qshRelTuple3 C₂) : C₁ = C₂ := by
  refine ForestRepMatrixN.ext_decorAt_relAt hd fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (relAt_diag C₁ _).trans (relAt_diag C₂ _).symm
    | exact (relAt_of_gt C₁ (by decide)).trans (relAt_of_gt C₂ (by decide)).symm
    | exact congrArg Prod.fst hr
    | exact congrArg (fun p ↦ p.2.1) hr
    | exact congrArg (fun p ↦ p.2.2) hr

private lemma coe_quasiShuffle_ofShuffle_eq {X Ω : Type*} {k l : ℕ}
    (σ : Equiv.Perm (Fin (k + l))) (hσ : IsShuffle k l σ)
    {A : ForestRepMatrixN X Ω k} {B : ForestRepMatrixN X Ω l}
    {S : Set (ForestRepMatrixN X Ω (k + l))}
    (h : (shuffleMatrices σ A B : Set (ForestRepMatrixN X Ω (k + l))) = S) :
    (quasiShuffleMatrices (QuasiShuffle.ofShuffle σ hσ) A B :
      Set (ForestRepMatrixN X Ω (QuasiShuffle.ofShuffle σ hσ).1)) = S := by
  ext C
  have hmem : C ∈ quasiShuffleMatrices (QuasiShuffle.ofShuffle σ hσ) A B ↔
      C ∈ shuffleMatrices σ A B := by
    rw [quasiShuffleMatrices_ofShuffle]
    exact Iff.rfl
  exact Finset.mem_coe.trans (hmem.trans (Finset.mem_coe.symm.trans (Set.ext_iff.mp h C)))

private lemma coe_quasiShuffle_qshOne12_eq {X Ω : Type*}
    {A : ForestRepMatrixN X Ω 1} {B : ForestRepMatrixN X Ω 2}
    {S : Set (ForestRepMatrixN X Ω 2)}
    (h : ∀ C : ForestRepMatrixN X Ω 2,
      IsQuasiShuffleMatrixMatch qshOne12 A B C ↔ C ∈ S) :
    (quasiShuffleMatrices qshOne12 A B : Set (ForestRepMatrixN X Ω qshOne12.1)) = S := by
  ext C
  exact Finset.mem_coe.trans ((mem_quasiShuffleMatrices_iff (σ := qshOne12) (C := C)).trans (h C))

/-- Complete calculation of all five `(1, 2)`-quasi-shuffle matrix sets for `F = leafXForest x`
and `G = graftForest α (leafXForest x)` (`1 + 1 + 2 + 0 + 1 = 5` matrices). -/
theorem example_quasiShuffleMatrices_one_two {X Ω : Type*} (x : X) (α : Ω) :
    let F : DecoratedForest X Ω := leafXForest x
    let G : DecoratedForest X Ω := graftForest α (leafXForest x)
    let A : ForestRepMatrixN X Ω 1 := (toForestMatrixN F).castWeight (by simp [F])
    let B : ForestRepMatrixN X Ω 2 := (toForestMatrixN G).castWeight (by simp [G])
    let H₁ : DecoratedForest X Ω := leafXForest x * graftForest α (leafXForest x)
    let H₂ : DecoratedForest X Ω := graftForest α (leafXForest x * leafXForest x)
    let H₃ : DecoratedForest X Ω := graftForest α (leafXForest x) * leafXForest x
    let H₄ : DecoratedForest X Ω := graftForest α (leafXForest x)
    ((quasiShuffleMatrices (QuasiShuffle.ofShuffle perm123 isShuffle_perm123) A B :
        Finset (ForestRepMatrixN X Ω (QuasiShuffle.ofShuffle perm123 isShuffle_perm123).1)) :
        Set (ForestRepMatrixN X Ω (QuasiShuffle.ofShuffle perm123 isShuffle_perm123).1)) =
      {(toForestMatrixN H₁).castWeight (by simp [H₁]; rfl)} ∧
    ((quasiShuffleMatrices (QuasiShuffle.ofShuffle perm213 isShuffle_perm213) A B :
        Finset (ForestRepMatrixN X Ω (QuasiShuffle.ofShuffle perm213 isShuffle_perm213).1)) :
        Set (ForestRepMatrixN X Ω (QuasiShuffle.ofShuffle perm213 isShuffle_perm213).1)) =
      {(toForestMatrixN H₂).castWeight (by simp [H₂]; rfl)} ∧
    ((quasiShuffleMatrices (QuasiShuffle.ofShuffle perm312 isShuffle_perm312) A B :
        Finset (ForestRepMatrixN X Ω (QuasiShuffle.ofShuffle perm312 isShuffle_perm312).1)) :
        Set (ForestRepMatrixN X Ω (QuasiShuffle.ofShuffle perm312 isShuffle_perm312).1)) =
      {(toForestMatrixN H₂).castWeight (by simp [H₂]; rfl),
        (toForestMatrixN H₃).castWeight (by simp [H₃]; rfl)} ∧
    ((quasiShuffleMatrices qshZero12 A B :
        Finset (ForestRepMatrixN X Ω qshZero12.1)) :
        Set (ForestRepMatrixN X Ω qshZero12.1)) = ∅ ∧
    ((quasiShuffleMatrices qshOne12 A B :
        Finset (ForestRepMatrixN X Ω qshOne12.1)) :
        Set (ForestRepMatrixN X Ω qshOne12.1)) =
      {(toForestMatrixN H₄).castWeight (by simp [H₄]; rfl)} := by
  intro F G A B H₁ H₂ H₃ H₄
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hset : (shuffleMatrices perm123 A B : Set (ForestRepMatrixN X Ω (1 + 2))) =
        {(toForestMatrixN H₁).castWeight (by simp [H₁])} := by
      ext C
      simp only [Finset.mem_coe, mem_shuffleMatrices_one_two_iff isShuffle_perm123,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hd0, hd1, hd2, hr12⟩
        have hd0' : decorAt C 0 = .inl x := hd0
        have hd1' : decorAt C 1 = .inr α := hd1
        have hd2' : decorAt C 2 = .inl x := hd2
        have hr12' : relAt C 1 2 = .ancH := hr12
        have h01 : relAt C 0 1 = .rightR :=
          relAt_leafX_rightR C hd0' (by decide : (0 : Fin (1 + 2)) < 1)
        have h02 : relAt C 0 2 = .rightR :=
          relAt_leafX_rightR C hd0' (by decide : (0 : Fin (1 + 2)) < 2)
        refine ext_qshRelTuple3
          (fun i ↦ by fin_cases i <;> first | exact hd0' | exact hd1' | exact hd2') ?_
        simp only [qshRelTuple3, h01, h02, hr12']; rfl
      · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
    exact coe_quasiShuffle_ofShuffle_eq perm123 isShuffle_perm123 hset
  · have hset : (shuffleMatrices perm213 A B : Set (ForestRepMatrixN X Ω (1 + 2))) =
        {(toForestMatrixN H₂).castWeight (by simp [H₂])} := by
      ext C
      simp only [Finset.mem_coe, mem_shuffleMatrices_one_two_iff isShuffle_perm213,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hd0, hd1, hd2, hr02⟩
        have hd0' : decorAt C 1 = .inl x := hd0
        have hd1' : decorAt C 0 = .inr α := hd1
        have hd2' : decorAt C 2 = .inl x := hd2
        have hr02' : relAt C 0 2 = .ancH := hr02
        have h12 : relAt C 1 2 = .rightR :=
          relAt_leafX_rightR C hd0' (by decide : (1 : Fin (1 + 2)) < 2)
        have h01 : relAt C 0 1 = .ancH := by
          rcases relAt_of_lt C (by decide : (0 : Fin (1 + 2)) < 1) with h | h
          · exact h
          · exfalso
            have hbad := relAt_rightR_right C (by decide : (0 : Fin (1 + 2)) < 1)
              (by decide : (1 : Fin (1 + 2)) < 2) h
            rw [hr02'] at hbad; cases hbad
        refine ext_qshRelTuple3
          (fun i ↦ by fin_cases i <;> first | exact hd1' | exact hd0' | exact hd2') ?_
        simp only [qshRelTuple3, h01, hr02', h12]; rfl
      · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
    exact coe_quasiShuffle_ofShuffle_eq perm213 isShuffle_perm213 hset
  · have hset : (shuffleMatrices perm312 A B : Set (ForestRepMatrixN X Ω (1 + 2))) =
        {(toForestMatrixN H₂).castWeight (by simp [H₂]),
          (toForestMatrixN H₃).castWeight (by simp [H₃])} := by
      ext C
      simp only [Finset.mem_coe, mem_shuffleMatrices_one_two_iff isShuffle_perm312,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hd0, hd1, hd2, hr01⟩
        have hd0' : decorAt C 2 = .inl x := hd0
        have hd1' : decorAt C 0 = .inr α := hd1
        have hd2' : decorAt C 1 = .inl x := hd2
        have hr01' : relAt C 0 1 = .ancH := hr01
        have h12 : relAt C 1 2 = .rightR :=
          relAt_leafX_rightR C hd2' (by decide : (1 : Fin (1 + 2)) < 2)
        rcases relAt_of_lt C (by decide : (0 : Fin (1 + 2)) < 2) with h02 | h02
        · left
          refine ext_qshRelTuple3
            (fun i ↦ by fin_cases i <;> first | exact hd1' | exact hd2' | exact hd0') ?_
          simp only [qshRelTuple3, hr01', h02, h12]; rfl
        · right
          refine ext_qshRelTuple3
            (fun i ↦ by fin_cases i <;> first | exact hd1' | exact hd2' | exact hd0') ?_
          simp only [qshRelTuple3, hr01', h02, h12]; rfl
      · rintro (rfl | rfl) <;> exact ⟨rfl, rfl, rfl, rfl⟩
    exact coe_quasiShuffle_ofShuffle_eq perm312 isShuffle_perm312 hset
  · ext C
    simp only [Finset.mem_coe, mem_quasiShuffleMatrices_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, _, _, hX⟩
    obtain ⟨y, _, hyB⟩ := hX 0 0 rfl
    cases hyB
  · have hset : ∀ C : ForestRepMatrixN X Ω 2,
        IsQuasiShuffleMatrixMatch qshOne12 A B C ↔
          C ∈ ({(toForestMatrixN H₄).castWeight (by simp [H₄])} :
            Set (ForestRepMatrixN X Ω 2)) := by
      intro C
      simp only [Set.mem_singleton_iff]
      constructor
      · rintro ⟨hA₀, hB₀, _, hB₁, _⟩
        have hd0 : decorAt C 0 = .inr α :=
          (decorAt_eq_iff C 0 (.inr α)).mpr (hB₀ 0)
        have hd1 : decorAt C 1 = .inl x :=
          (decorAt_eq_iff C 1 (.inl x)).mpr (hA₀ 0)
        have hr01 : relAt C 0 1 = .ancH :=
          (relAt_eq_iff C 0 1 .ancH).mpr (hB₁ 0 1)
        refine ForestRepMatrixN.ext_decorAt_relAt
          (fun i ↦ by fin_cases i <;> first | exact hd0 | exact hd1) fun i j ↦ ?_
        fin_cases i <;> fin_cases j
        · exact (relAt_diag C _).trans (relAt_diag _ _).symm
        · exact hr01
        · exact (relAt_of_gt C (by decide : (0 : Fin 2) < 1)).trans
            (relAt_of_gt _ (by decide : (0 : Fin 2) < 1)).symm
        · exact (relAt_diag C _).trans (relAt_diag _ _).symm
      · rintro rfl
        have hq0 : qshOne12.2.1 (Fin.natAdd 1 (0 : Fin 2)) = (0 : Fin 2) := rfl
        have hq1 : qshOne12.2.1 (Fin.natAdd 1 (1 : Fin 2)) = (1 : Fin 2) := rfl
        refine ⟨fun i ↦ by fin_cases i; rfl,
          fun j ↦ by
            have hj : j = 0 ∨ j = 1 := by fin_cases j <;> [left; right] <;> rfl
            rcases hj with rfl | rfl
            · rw [hq0]; rfl
            · rw [hq1]; rfl,
          fun i j ↦ by fin_cases i; fin_cases j; rfl,
          fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
          fun i j hij ↦ by
            fin_cases i; fin_cases j
            · cases hij
            · exact ⟨x, rfl, rfl⟩⟩
    exact coe_quasiShuffle_qshOne12_eq hset

private noncomputable def sumQuasiShuffle {R X Ω : Type*} [CommSemiring R] (μ : R) {k l : ℕ}
    (A : ForestRepMatrixN X Ω k) (B : ForestRepMatrixN X Ω l)
    (σ : QuasiShuffle k l) : MoerdijkBialg R μ X Ω :=
  ∑ C ∈ quasiShuffleMatrices σ A B, μ ^ (k + l - σ.1) • basisForest R μ (ofForestMatrixN C)

private lemma sumQuasiShuffle_coe_empty {R X Ω : Type*} [CommSemiring R] {μ : R} {k l : ℕ}
    {A : ForestRepMatrixN X Ω k} {B : ForestRepMatrixN X Ω l} {σ : QuasiShuffle k l}
    (hs : (quasiShuffleMatrices σ A B : Set (ForestRepMatrixN X Ω σ.1)) = ∅) :
    sumQuasiShuffle μ A B σ = 0 := by
  classical
  have hs' : quasiShuffleMatrices σ A B = ∅ := by
    ext C; simpa only [Finset.mem_coe, Set.mem_empty_iff_false, Finset.notMem_empty] using
      Set.ext_iff.mp hs C
  rw [sumQuasiShuffle, hs', Finset.sum_empty]

private lemma sumQuasiShuffle_coe_1 {R X Ω : Type*} [CommSemiring R] {μ : R} {k l : ℕ}
    {A : ForestRepMatrixN X Ω k} {B : ForestRepMatrixN X Ω l} {σ : QuasiShuffle k l}
    {C₁ : ForestRepMatrixN X Ω σ.1}
    (hs : (quasiShuffleMatrices σ A B : Set (ForestRepMatrixN X Ω σ.1)) = {C₁}) :
    sumQuasiShuffle μ A B σ = μ ^ (k + l - σ.1) • basisForest R μ (ofForestMatrixN C₁) := by
  classical
  have hs' : quasiShuffleMatrices σ A B = {C₁} := by
    ext C; simpa only [Finset.mem_coe, Set.mem_singleton_iff, Finset.mem_singleton] using
      Set.ext_iff.mp hs C
  rw [sumQuasiShuffle, hs', Finset.sum_singleton]

private lemma sumQuasiShuffle_coe_2 {R X Ω : Type*} [CommSemiring R] {μ : R} {k l : ℕ}
    {A : ForestRepMatrixN X Ω k} {B : ForestRepMatrixN X Ω l} {σ : QuasiShuffle k l}
    {C₁ C₂ : ForestRepMatrixN X Ω σ.1}
    (hs : (quasiShuffleMatrices σ A B : Set (ForestRepMatrixN X Ω σ.1)) = {C₁, C₂})
    (h12 : C₁ ≠ C₂) :
    sumQuasiShuffle μ A B σ =
      μ ^ (k + l - σ.1) • basisForest R μ (ofForestMatrixN C₁) +
      μ ^ (k + l - σ.1) • basisForest R μ (ofForestMatrixN C₂) := by
  classical
  have hs' : quasiShuffleMatrices σ A B = {C₁, C₂} := by
    ext C
    simpa only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton] using Set.ext_iff.mp hs C
  rw [sumQuasiShuffle, hs', Finset.sum_pair h12]

private lemma sum_quasiShuffle_one_two_add {M : Type*} [AddCommMonoid M]
    (g : QuasiShuffle 1 2 → M) :
    ∑ σ : QuasiShuffle 1 2, g σ =
      g (QuasiShuffle.ofShuffle perm123 isShuffle_perm123) +
      g (QuasiShuffle.ofShuffle perm213 isShuffle_perm213) +
      g (QuasiShuffle.ofShuffle perm312 isShuffle_perm312) +
      g qshZero12 + g qshOne12 := by
  have hn123 : QuasiShuffle.ofShuffle perm123 isShuffle_perm123 ∉
      ({QuasiShuffle.ofShuffle perm213 isShuffle_perm213,
        QuasiShuffle.ofShuffle perm312 isShuffle_perm312, qshZero12, qshOne12} :
        Finset (QuasiShuffle 1 2)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h)
    · have := congrArg (fun q : QuasiShuffle 1 2 ↦ (q.2.1 0).1) h
      exact absurd this (by decide)
    · have := congrArg (fun q : QuasiShuffle 1 2 ↦ (q.2.1 0).1) h
      exact absurd this (by decide)
    · have := congrArg Sigma.fst h; exact absurd this (by decide)
    · have := congrArg Sigma.fst h; exact absurd this (by decide)
  have hn213 : QuasiShuffle.ofShuffle perm213 isShuffle_perm213 ∉
      ({QuasiShuffle.ofShuffle perm312 isShuffle_perm312, qshZero12, qshOne12} :
        Finset (QuasiShuffle 1 2)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · have := congrArg (fun q : QuasiShuffle 1 2 ↦ (q.2.1 0).1) h
      exact absurd this (by decide)
    · have := congrArg Sigma.fst h; exact absurd this (by decide)
    · have := congrArg Sigma.fst h; exact absurd this (by decide)
  have hn312 : QuasiShuffle.ofShuffle perm312 isShuffle_perm312 ∉
      ({qshZero12, qshOne12} : Finset (QuasiShuffle 1 2)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> [have := congrArg Sigma.fst h; have := congrArg Sigma.fst h] <;>
      exact absurd this (by decide)
  have hnq : qshZero12 ≠ qshOne12 := fun h ↦ by
    have := congrArg (fun q : QuasiShuffle 1 2 ↦ (q.2.1 0).1) h
    exact absurd this (by decide)
  rw [univ_quasiShuffle_one_two, Finset.sum_insert hn123, Finset.sum_insert hn213,
    Finset.sum_insert hn312, Finset.sum_pair hnq]
  simp only [add_assoc]

private lemma deformedDualMul_basisForest_eq_sum_quasiShuffles_one_two (R : Type*) (μ : R)
    [CommSemiring R] {X Ω : Type*} {F G : DecoratedForest X Ω}
    (hF : F.weight = 1) (hG : G.weight = 2) :
    deformedDualMul R μ (basisForest R μ F) (basisForest R μ G) =
      sumQuasiShuffle μ ((toForestMatrixN F).castWeight hF) ((toForestMatrixN G).castWeight hG)
        (QuasiShuffle.ofShuffle perm123 isShuffle_perm123) +
      sumQuasiShuffle μ ((toForestMatrixN F).castWeight hF) ((toForestMatrixN G).castWeight hG)
        (QuasiShuffle.ofShuffle perm213 isShuffle_perm213) +
      sumQuasiShuffle μ ((toForestMatrixN F).castWeight hF) ((toForestMatrixN G).castWeight hG)
        (QuasiShuffle.ofShuffle perm312 isShuffle_perm312) +
      sumQuasiShuffle μ ((toForestMatrixN F).castWeight hF) ((toForestMatrixN G).castWeight hG)
        qshZero12 +
      sumQuasiShuffle μ ((toForestMatrixN F).castWeight hF) ((toForestMatrixN G).castWeight hG)
        qshOne12 := by
  rw [deformedDualMul_basisForest_eq_sum_quasiShuffles, sum_quasiShuffles_castWeight μ hF hG]
  exact sum_quasiShuffle_one_two_add
    (sumQuasiShuffle μ ((toForestMatrixN F).castWeight hF) ((toForestMatrixN G).castWeight hG))

private lemma ne_perm312_pair {X Ω : Type*} (x : X) (α : Ω) :
    ((toForestMatrixN (graftForest (X := X) α (leafXForest x * leafXForest x))).castWeight
        (by simp; rfl) :
      ForestRepMatrixN X Ω (QuasiShuffle.ofShuffle perm312 isShuffle_perm312).1) ≠
      (toForestMatrixN (graftForest (X := X) α (leafXForest x) * leafXForest x)).castWeight
        (by simp; rfl) :=
  ne_of_relAt_ne (i := (0 : Fin (1 + 2))) (j := (2 : Fin (1 + 2)))
    .ancH .rightR rfl rfl (by decide)

/-- Deformed `5`-term dual product expansion of
`jX R μ x ★_μ basisForest R μ (graftForest α (leafXForest x))`. -/
theorem example_deformedDualMul_leafX_graft_leafX (R : Type*) (μ : R) [CommSemiring R]
    {X Ω : Type*} (x : X) (α : Ω) :
    deformedDualMul R μ (jX R μ x) (basisForest R μ (graftForest α (leafXForest x))) =
      basisForest R μ (leafXForest x * graftForest α (leafXForest x)) +
      (2 : R) • basisForest R μ (graftForest α (leafXForest x * leafXForest x)) +
      basisForest R μ (graftForest α (leafXForest x) * leafXForest x) +
      μ • basisForest R μ (graftForest α (leafXForest x)) := by
  have ⟨hs1, hs2, hs3, hs4, hs5⟩ := example_quasiShuffleMatrices_one_two (X := X) x α
  rw [jX_def, deformedDualMul_basisForest_eq_sum_quasiShuffles_one_two R μ
      (show (leafXForest (Ω := Ω) x).weight = 1 by simp)
      (show (graftForest α (leafXForest (Ω := Ω) x)).weight = 2 by simp),
    sumQuasiShuffle_coe_1 hs1,
    sumQuasiShuffle_coe_1 hs2,
    sumQuasiShuffle_coe_2 hs3 (ne_perm312_pair x α),
    sumQuasiShuffle_coe_empty hs4,
    sumQuasiShuffle_coe_1 hs5]
  simp only [ofForestMatrixN_castWeight, ofForestMatrixN_toForestMatrixN,
    show 1 + 2 - (QuasiShuffle.ofShuffle perm123 isShuffle_perm123).1 = 0 by rfl,
    show 1 + 2 - (QuasiShuffle.ofShuffle perm213 isShuffle_perm213).1 = 0 by rfl,
    show 1 + 2 - (QuasiShuffle.ofShuffle perm312 isShuffle_perm312).1 = 0 by rfl,
    show 1 + 2 - qshOne12.1 = 1 by rfl,
    pow_zero, one_smul, pow_one, add_zero, two_smul]
  abel

end QuasiShuffleProductExamples

/-! ### 2. Refutation of Remark 2.24 Errata -/

section QuasiShuffleErrata

private lemma card_of_coe_empty {α : Type*} {s : Finset α}
    (hs : (s : Set α) = ∅) : s.card = 0 := by
  classical
  have hs' : s = ∅ := by
    ext x; simpa only [Finset.mem_coe, Set.mem_empty_iff_false, Finset.notMem_empty] using
      Set.ext_iff.mp hs x
  rw [hs', Finset.card_empty]

private lemma card_of_coe_singleton {α : Type*} {s : Finset α} {a : α}
    (hs : (s : Set α) = {a}) : s.card = 1 := by
  classical
  have hs' : s = {a} := by
    ext x; simpa only [Finset.mem_coe, Set.mem_singleton_iff, Finset.mem_singleton] using
      Set.ext_iff.mp hs x
  rw [hs', Finset.card_singleton]

private lemma card_of_coe_pair {α : Type*} {s : Finset α} {a b : α}
    (hs : (s : Set α) = {a, b}) (hab : a ≠ b) : s.card = 2 := by
  classical
  have hs' : s = {a, b} := by
    ext x
    simpa only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton] using Set.ext_iff.mp hs x
  rw [hs', Finset.card_pair hab]

/-- The three-vertex chain `OrderedTree.node (.inr α) [.node (.inl x) [.node (.inl x) []]]` has an
`X`-decorated internal vertex and therefore fails `IsInternalOmegaTree`. -/
theorem example_quasiShuffle_erratum_not_internal_omega {X Ω : Type*} (α : Ω) (x : X) :
    let badTree : OrderedTree (X ⊕ Ω) :=
      .node (.inr α) [.node (.inl x) [.node (.inl x) []]]
    ¬ IsInternalOmegaTree badTree := by
  intro badTree h
  simp [badTree] at h

/-- Disproves representability of the third `(312)`-matrix `[[α, =, h, h], [x, 0, =, h], [x, 0, 0,
=]]` corresponding to `\tdtroisdeux{$\alpha$}{$x$}{$x$}` and proves the true `(312)` and total
`(1, 2)`-quasi-shuffle matrix counts (`2` and `5`, rather than `3` and `6`). -/
theorem example_quasiShuffle_erratum_matrix_card {X Ω : Type*} (x : X) (α : Ω) :
    let F : DecoratedForest X Ω := leafXForest x
    let G : DecoratedForest X Ω := graftForest α (leafXForest x)
    let A : ForestRepMatrixN X Ω 1 := (toForestMatrixN F).castWeight (by simp [F])
    let B : ForestRepMatrixN X Ω 2 := (toForestMatrixN G).castWeight (by simp [G])
    let badQuasi312 : RawForestMatrix X Ω 3 := Matrix.of fun r c ↦
      match r.1, c.1 with
      | 0, 0 => .inl (.inr α)
      | 0, 1 => .inr .eqSym
      | 0, 2 => .inr .ancH
      | 0, 3 => .inr .ancH
      | 1, 0 => .inl (.inl x)
      | 1, 1 => .inr .zero
      | 1, 2 => .inr .eqSym
      | 1, 3 => .inr .ancH
      | 2, 0 => .inl (.inl x)
      | 2, 1 => .inr .zero
      | 2, 2 => .inr .zero
      | _, _ => .inr .eqSym
    ¬ IsForestRepresentable badQuasi312 ∧
    (quasiShuffleMatrices (QuasiShuffle.ofShuffle perm312 isShuffle_perm312) A B).card = 2 ∧
    (∑ σ : QuasiShuffle 1 2, (quasiShuffleMatrices σ A B).card) = 5 := by
  intro F G A B badQuasi312
  have hnot : ¬ IsForestRepresentable badQuasi312 := by
    intro hrep
    have h := hrep.leafX_rightR (i := 1) (j := 2) (x := x) rfl (by decide)
    cases h
  have ⟨hs1, hs2, hs3, hs4, hs5⟩ := example_quasiShuffleMatrices_one_two (X := X) x α
  have hc1 := card_of_coe_singleton hs1
  have hc2 := card_of_coe_singleton hs2
  have hc3 := card_of_coe_pair hs3 (ne_perm312_pair x α)
  have hc4 := card_of_coe_empty hs4
  have hc5 := card_of_coe_singleton hs5
  refine ⟨hnot, hc3, ?_⟩
  rw [sum_quasiShuffle_one_two_add (fun σ ↦ (quasiShuffleMatrices σ A B).card),
    hc1, hc2, hc3, hc4, hc5]

/-- Over every nontrivial commutative ring `R`, adding any basis tree `basisForest R μ (.ofTree T)`
to `jX R μ x ★_μ basisForest R μ (graftForest α (leafXForest x))` yields a strictly different
element, and at `R = ℤ`, `μ = 1` the coefficient sum across the four valid terms equals `5 ≠ 6`. -/
theorem example_quasiShuffle_erratum_ne (R : Type*) (μ : R) [CommRing R] [Nontrivial R]
    {X Ω : Type*} (x : X) (α : Ω) :
    (∀ T : DecoratedTree X Ω,
      deformedDualMul R μ (jX R μ x) (basisForest R μ (graftForest α (leafXForest x))) +
          basisForest R μ (.ofTree T) ≠
        deformedDualMul R μ (jX R μ x) (basisForest R μ (graftForest α (leafXForest x)))) ∧
    (let lhs :=
        deformedDualMul ℤ (1 : ℤ) (jX ℤ (1 : ℤ) x)
          (basisForest ℤ (1 : ℤ) (graftForest α (leafXForest x)));
      coeffForest ℤ 1 (leafXForest x * graftForest α (leafXForest x)) lhs +
        coeffForest ℤ 1 (graftForest α (leafXForest x * leafXForest x)) lhs +
        coeffForest ℤ 1 (graftForest α (leafXForest x) * leafXForest x) lhs +
        coeffForest ℤ 1 (graftForest α (leafXForest x)) lhs = 5 ∧ (5 : ℤ) ≠ 6) := by
  refine ⟨fun T h ↦ ?_, ?_⟩
  · have hzero : basisForest R μ (.ofTree T) = 0 := add_eq_left.mp h
    have hc := congrArg (coeffForest R μ (.ofTree T)) hzero
    simp only [coeffForest_basisForest_self, map_zero] at hc
    exact one_ne_zero hc
  · dsimp only
    rw [example_deformedDualMul_leafX_graft_leafX ℤ (1 : ℤ) x α]
    have h12 : leafXForest (Ω := Ω) x * graftForest α (leafXForest x) ≠
        graftForest α (leafXForest x * leafXForest x) := by
      intro h; exact absurd (congrArg DecoratedForest.breadth h) (by simp)
    have h13 : leafXForest (Ω := Ω) x * graftForest α (leafXForest x) ≠
        graftForest α (leafXForest x) * leafXForest x := by
      intro h
      have hhead := congrArg (fun F ↦ F.toList.head?) h
      rw [leafXForest_def, graftForest_def] at hhead
      simp at hhead
    have h14 : leafXForest (Ω := Ω) x * graftForest α (leafXForest x) ≠
        graftForest α (leafXForest x) := by
      intro h; exact absurd (congrArg DecoratedForest.breadth h) (by simp)
    have h23 : graftForest α (leafXForest (Ω := Ω) x * leafXForest x) ≠
        graftForest α (leafXForest x) * leafXForest x := by
      intro h; exact absurd (congrArg DecoratedForest.breadth h) (by simp)
    have h24 : graftForest α (leafXForest (Ω := Ω) x * leafXForest x) ≠
        graftForest α (leafXForest x) := by
      intro h; exact absurd (congrArg DecoratedForest.weight h) (by simp)
    have h34 : graftForest α (leafXForest (Ω := Ω) x) * leafXForest x ≠
        graftForest α (leafXForest x) := by
      intro h; exact absurd (congrArg DecoratedForest.breadth h) (by simp)
    simp only [map_add, map_smul, smul_eq_mul, one_mul, mul_one,
      coeffForest_basisForest_self,
      coeffForest_basisForest_of_ne ℤ 1 h12, coeffForest_basisForest_of_ne ℤ 1 h13,
      coeffForest_basisForest_of_ne ℤ 1 h14, coeffForest_basisForest_of_ne ℤ 1 h23,
      coeffForest_basisForest_of_ne ℤ 1 h24, coeffForest_basisForest_of_ne ℤ 1 h34,
      coeffForest_basisForest_of_ne' ℤ 1 h12, coeffForest_basisForest_of_ne' ℤ 1 h13,
      coeffForest_basisForest_of_ne' ℤ 1 h14, coeffForest_basisForest_of_ne' ℤ 1 h23,
      coeffForest_basisForest_of_ne' ℤ 1 h24, coeffForest_basisForest_of_ne' ℤ 1 h34]
    decide

end QuasiShuffleErrata

end Papers.arxiv_2508_18658
