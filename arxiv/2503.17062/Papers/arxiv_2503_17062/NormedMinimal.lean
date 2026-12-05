module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Spěvák, "Topologically independent
   sets in topological groups and vector spaces", arXiv:2503.17062,
   https://arxiv.org/abs/2503.17062. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17062.InvariantSpan
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Biorthogonal
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Semibiorthogonal
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.SetTheory.BanachBiorthogonalConsistency.KunenLine
import PaperLib.Analysis.NormedSpace.WeakTopology
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Real.Cardinality

/-!
# Uniformly Minimal Sets and Topologically Linearly Independent Sets in Normed Spaces

This module formalizes the first part of Section 4 (`main.tex` lines 481–547) of Jan Spěvák's
preprint *"Topologically independent sets in topological groups and vector spaces"*
(`arXiv:2503.17062v1`), connecting topological linear independence in real normed spaces with
uniform minimality and bounded biorthogonal systems under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `UniformlyMinimal`, `UniformlyMinimal.not_zero_mem`, `UniformlyMinimal.minimalSet`,
  `UniformlyMinimal.linearIndependent`, `UniformlyMinimal.mono`: uniformly minimal subsets of real
  normed spaces and their basic properties.
* `exists_isBiorthogonal_iff_minimalSet`, `exists_isBiorthogonal_iff_injective_minimalSet`,
  `exists_bounded_isBiorthogonal_iff_uniformlyMinimal`,
  `exists_unit_isBoundedBiorthogonal_iff_uniformlyMinimal`,
  `exists_bounded_isBiorthogonal_iff_injective_uniformlyMinimal`: Hahn–Banach equivalences between
  minimal (resp. uniformly minimal) sets and continuous (resp. bounded) biorthogonal systems.
* `topologicallyLinearlyIndependent_iff_exists_norm_lt` and
  `topologicallyLinearlyIndependent_iff_uniformlyMinimal`: norm-bound characterization of
  topological linear independence and its equivalence with uniform minimality in real normed
  spaces, together with Markushevich basis boundedness equivalences
  `isBounded_of_isMarkushevichBasis_iff_uniformlyMinimal` and
  `isBounded_of_isMarkushevichBasis_iff_topologicallyLinearlyIndependent`.
* `exists_countable_infinite_topologicallyLinearlyIndependent_of_not_finiteDimensional`,
  `exists_countablyInfinite_set_topologicallyLinearlyIndependent_of_not_finiteDimensional`,
  `exists_nonSeparable_banach_forall_minimalSet_countable_of_ch`,
  `exists_uncountable_topologicallyLinearlyIndependent_of_uncountable_isBiorthogonal`,
  `exists_uncountable_topologicallyLinearlyIndependent_of_isMarkushevichBasis`, and
  `exists_uncountable_topologicallyLinearlyIndependent_lp_one`: cardinality results for
  topologically linearly independent sets in normed and Banach spaces.

## Source correspondence

* Remark 4.1 (`\label{rem:bounded=unif:minimal}`, `main.tex` lines 487–491 of
  `arXiv:2503.17062v1`): `exists_isBiorthogonal_iff_minimalSet`,
  `exists_isBiorthogonal_iff_injective_minimalSet`,
  `exists_bounded_isBiorthogonal_iff_uniformlyMinimal`,
  `exists_unit_isBoundedBiorthogonal_iff_uniformlyMinimal`,
  `exists_bounded_isBiorthogonal_iff_injective_uniformlyMinimal`.
* Definition 4.2 (`\label{def:unif:min}`, `main.tex` lines 495–501): `UniformlyMinimal`.
* Proposition 4.4 (`\label{lemma:top:ind:in:banach}`, `main.tex` lines 508–511):
  `topologicallyLinearlyIndependent_iff_exists_norm_lt`.
* Theorem 4.5 (`\label{thm:top:lin:ind:iff:unif:minimal}`, `main.tex` lines 514–530):
  `topologicallyLinearlyIndependent_iff_uniformlyMinimal`.
* Remark 4.6(i)–(iii) (`\label{rem:card:of:top:lin:ind}`, `main.tex` lines 532–544):
  `isBounded_of_isMarkushevichBasis_iff_topologicallyLinearlyIndependent`,
  `exists_countable_infinite_topologicallyLinearlyIndependent_of_not_finiteDimensional`,
  `exists_countablyInfinite_set_topologicallyLinearlyIndependent_of_not_finiteDimensional`,
  `exists_nonSeparable_banach_forall_minimalSet_countable_of_ch` (assuming
  `Cardinal.ContinuumHypothesis`),
  `exists_uncountable_topologicallyLinearlyIndependent_of_uncountable_isBiorthogonal`,
  `exists_uncountable_topologicallyLinearlyIndependent_of_isMarkushevichBasis`,
  `exists_uncountable_topologicallyLinearlyIndependent_lp_one`.

## Formalization Notes

* In Proposition 4.4 of `arXiv:2503.17062v1`, the norm bound
  side explicitly retains `(0 : X) ∉ A` to match `TopologicallyLinearlyIndependent` and the proof
  of Proposition 4.7 (`\label{PUB}`, `main.tex` line 559); on `X = ℝ`, `{0}` satisfies the bare
  norm bound with `K = 1` while failing `UniformlyMinimal` (verified by
  `counterexample_zero_singleton_topologicallyLinearlyIndependent` in
  `Papers/arxiv_2503_17062/FreeBasis.lean`).
-/

public section

open Filter Function Set Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2503_17062

/-! ### Uniformly Minimal Sets -/

section UniformlyMinimal

/-- A subset `A` of a real normed space `X` is **uniformly minimal** if there exists `K > 0`
such that the normalized vector `‖a‖⁻¹ • a` is at distance at least `K` from the closed real
linear span of `A \ {a}` for every `a ∈ A`. -/
def UniformlyMinimal (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (A : Set X) : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ a ∈ A, K ≤ Metric.infDist (‖a‖⁻¹ • a) (closure (Submodule.span ℝ (A \ {a}) : Set X))

/-- Definitional unfolding of `UniformlyMinimal`. -/
theorem uniformlyMinimal_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (A : Set X) :
    UniformlyMinimal X A =
      (∃ K : ℝ, 0 < K ∧
        ∀ a ∈ A, K ≤ Metric.infDist (‖a‖⁻¹ • a) (closure (Submodule.span ℝ (A \ {a}) : Set X))) :=
  propext Iff.rfl

/-- Characterization of `UniformlyMinimal`. -/
@[simp]
theorem uniformlyMinimal_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : Set X} :
    UniformlyMinimal X A ↔
      ∃ K : ℝ, 0 < K ∧
        ∀ a ∈ A, K ≤ Metric.infDist (‖a‖⁻¹ • a) (closure (Submodule.span ℝ (A \ {a}) : Set X)) :=
  Iff.rfl

/-- Every uniformly minimal subset of a real normed space avoids `0`. -/
theorem UniformlyMinimal.not_zero_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} (hA : UniformlyMinimal X A) : (0 : X) ∉ A := by
  intro h0
  obtain ⟨K, hK, hle⟩ := hA
  have hdist := hle 0 h0
  have hmem : (0 : X) ∈ closure (Submodule.span ℝ (A \ {0}) : Set X) :=
    subset_closure (Submodule.span ℝ (A \ {0})).zero_mem
  rw [smul_zero, Metric.infDist_zero_of_mem hmem] at hdist
  linarith

/-- Every uniformly minimal subset of a real normed space is minimal. -/
theorem UniformlyMinimal.minimalSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} (hA : UniformlyMinimal X A) : MinimalSet X A := by
  intro a ha hmem
  obtain ⟨K, hK, hle⟩ := hA
  have hmem_unit : ‖a‖⁻¹ • a ∈ closure (Submodule.span ℝ (A \ {a}) : Set X) := by
    rw [← Submodule.topologicalClosure_coe] at hmem ⊢
    exact (Submodule.span ℝ (A \ {a})).topologicalClosure.smul_mem ‖a‖⁻¹ hmem
  have hdist := hle a ha
  rw [Metric.infDist_zero_of_mem hmem_unit] at hdist
  linarith

/-- Every uniformly minimal subset of a real normed space is linearly independent over `ℝ`. -/
theorem UniformlyMinimal.linearIndependent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} (hA : UniformlyMinimal X A) :
    LinearIndependent ℝ (Subtype.val : A → X) :=
  hA.minimalSet.linearIndependent

/-- Any subset of a uniformly minimal set is uniformly minimal. -/
theorem UniformlyMinimal.mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A B : Set X} (hBA : B ⊆ A) (hA : UniformlyMinimal X A) : UniformlyMinimal X B := by
  obtain ⟨K, hK, hle⟩ := hA
  refine ⟨K, hK, fun b hb ↦ (hle b (hBA hb)).trans ?_⟩
  refine Metric.infDist_le_infDist_of_subset ?_ ⟨0, subset_closure (Submodule.zero_mem _)⟩
  exact closure_mono (Submodule.span_mono (Set.sdiff_subset_sdiff_left hBA))

end UniformlyMinimal

/-! ### Minimal, Biorthogonal, and Uniformly Minimal Bridges -/

section BiorthogonalBridges

private theorem subtypeVal_image_compl_singleton {X : Type*} (A : Set X) (a : A) :
    (Subtype.val : A → X) '' ({a}ᶜ : Set A) = A \ {(a : X)} := by
  ext x
  simp only [mem_image, mem_compl_iff, mem_singleton_iff, Set.mem_sdiff, Subtype.exists]
  constructor
  · rintro ⟨y, hy, hne, rfl⟩
    exact ⟨hy, fun hxy ↦ hne (Subtype.ext hxy)⟩
  · rintro ⟨hx, hne⟩
    exact ⟨x, hx, fun hxy ↦ hne (congrArg Subtype.val hxy), rfl⟩

private theorem infDist_smul_submodule {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) {c : ℝ} (hc : 0 < c) (x : X) :
    Metric.infDist (c • x) (S : Set X) = c * Metric.infDist x (S : Set X) := by
  have hne : (S : Set X).Nonempty := ⟨0, S.zero_mem⟩
  apply le_antisymm
  · rw [← div_le_iff₀' hc]
    refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
    rw [div_le_iff₀ hc]
    have hy' : c • y ∈ (S : Set X) := S.smul_mem c hy
    refine (Metric.infDist_le_dist_of_mem hy').trans_eq ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, mul_comm]
  · refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
    have hy' : c⁻¹ • y ∈ (S : Set X) := S.smul_mem c⁻¹ hy
    have hle := Metric.infDist_le_dist_of_mem (x := x) hy'
    calc
      c * Metric.infDist x (S : Set X) ≤ c * dist x (c⁻¹ • y) :=
        mul_le_mul_of_nonneg_left hle hc.le
      _ = dist (c • x) y := by
        rw [dist_eq_norm, dist_eq_norm, ← Real.norm_of_nonneg hc.le, ← norm_smul,
          Real.norm_of_nonneg hc.le, smul_sub, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- A subset `A` of a real seminormed space is minimal if and only if its subtype inclusion
`Subtype.val : A → X` is a minimal family. -/
theorem minimalSet_iff_isMinimalFamily {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Set X) :
    MinimalSet X A ↔ NormedSpace.IsMinimalFamily ℝ (Subtype.val : A → X) := by
  rw [minimalSet_def, NormedSpace.isMinimalFamily_iff]
  constructor
  · intro hA a hmem
    rw [subtypeVal_image_compl_singleton, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      at hmem
    exact hA a.1 a.2 hmem
  · intro hfam a ha hmem
    refine hfam ⟨a, ha⟩ ?_
    rw [subtypeVal_image_compl_singleton, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact hmem

/-- An indexed family `x : ι → X` in a real seminormed space is minimal if and only if `x` is
injective and its range `Set.range x` is a minimal set. -/
theorem injective_and_minimalSet_iff_isMinimalFamily {X ι : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (x : ι → X) :
    (Function.Injective x ∧ MinimalSet X (Set.range x)) ↔ NormedSpace.IsMinimalFamily ℝ x := by
  rw [NormedSpace.isMinimalFamily_iff]
  constructor
  · rintro ⟨hinj, hmin⟩ i hmem
    have himg : x '' ({i}ᶜ : Set ι) = Set.range x \ {x i} := by
      ext y
      simp only [mem_image, mem_compl_iff, mem_singleton_iff, Set.mem_sdiff]
      constructor
      · rintro ⟨j, hji, rfl⟩
        exact ⟨⟨j, rfl⟩, fun hxy ↦ hji (hinj hxy)⟩
      · rintro ⟨⟨j, rfl⟩, hne⟩
        exact ⟨j, fun hji ↦ hne (congrArg x hji), rfl⟩
    rw [himg, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem
    exact hmin (x i) ⟨i, rfl⟩ hmem
  · intro hfam
    have hinj : Function.Injective x := fun i j hij ↦ by
      by_contra hne
      refine hfam i ?_
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, Ne.symm hne, hij.symm⟩)
    refine ⟨hinj, fun a ha hmem ↦ ?_⟩
    obtain ⟨i, rfl⟩ := ha
    refine hfam i ?_
    have himg : Set.range x \ {x i} = x '' ({i}ᶜ : Set ι) := by
      ext y
      simp only [Set.mem_sdiff, mem_singleton_iff, mem_image, mem_compl_iff]
      constructor
      · rintro ⟨⟨j, rfl⟩, hne⟩
        exact ⟨j, fun hji ↦ hne (congrArg x hji), rfl⟩
      · rintro ⟨j, hji, rfl⟩
        exact ⟨⟨j, rfl⟩, fun hxy ↦ hji (hinj hxy)⟩
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, ← himg]
    exact hmem

/-- A subset `A` of a real normed space admits a continuous biorthogonal dual family indexed by
`A` if and only if `A` is minimal. -/
theorem exists_isBiorthogonal_iff_minimalSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Set X) :
    (∃ f : A → StrongDual ℝ X, NormedSpace.IsBiorthogonal (Subtype.val : A → X) f) ↔
      MinimalSet X A :=
  NormedSpace.exists_isBiorthogonal_iff_isMinimalFamily.trans
    (minimalSet_iff_isMinimalFamily A).symm

/-- An indexed family `x : ι → X` in a real normed space admits a continuous biorthogonal dual
family if and only if `x` is injective and `Set.range x` is minimal. -/
theorem exists_isBiorthogonal_iff_injective_minimalSet {X ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (x : ι → X) :
    (∃ f : ι → StrongDual ℝ X, NormedSpace.IsBiorthogonal x f) ↔
      Function.Injective x ∧ MinimalSet X (Set.range x) :=
  NormedSpace.exists_isBiorthogonal_iff_isMinimalFamily.trans
    (injective_and_minimalSet_iff_isMinimalFamily x).symm

/-- A subset `A` of a real normed space admits a bounded continuous biorthogonal dual family
(`‖a‖ * ‖f a‖ ≤ C` for all `a ∈ A`) if and only if `A` is uniformly minimal. -/
theorem exists_bounded_isBiorthogonal_iff_uniformlyMinimal {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (A : Set X) :
    (∃ f : A → StrongDual ℝ X, NormedSpace.IsBiorthogonal (Subtype.val : A → X) f ∧
      ∃ C : ℝ, 0 < C ∧ ∀ a : A, ‖(a : X)‖ * ‖f a‖ ≤ C) ↔
      UniformlyMinimal X A := by
  constructor
  · rintro ⟨f, hbio, C, hC, hbound⟩
    refine ⟨C⁻¹, inv_pos.mpr hC, fun a ha ↦ ?_⟩
    let a' : A := ⟨a, ha⟩
    have ha_pos : 0 < ‖a‖ := hbio.norm_pos_left a'
    rw [Metric.infDist_closure]
    refine (Metric.le_infDist ⟨0, (Submodule.span ℝ (A \ {a})).zero_mem⟩).mpr fun y hy ↦ ?_
    have hle_ker : Submodule.span ℝ (A \ {a}) ≤ LinearMap.ker (f a' : X →ₗ[ℝ] ℝ) := by
      rw [Submodule.span_le]
      rintro b ⟨hb, hba⟩
      exact hbio.apply_ne (i := a') (j := ⟨b, hb⟩)
        (fun h ↦ hba (mem_singleton_iff.mpr (congrArg Subtype.val h.symm)))
    have hfy : f a' y = 0 := hle_ker hy
    have h1 : (1 : ℝ) ≤ C * dist (‖a‖⁻¹ • a) y := by
      calc
        (1 : ℝ) = f a' a := (hbio.apply_same a').symm
        _ = ‖a‖ * f a' (‖a‖⁻¹ • a - y) := by
          rw [map_sub, hfy, sub_zero, map_smul, smul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ ha_pos.ne', one_mul]
        _ ≤ ‖a‖ * (‖f a'‖ * ‖‖a‖⁻¹ • a - y‖) := by
          gcongr
          calc
            f a' (‖a‖⁻¹ • a - y) ≤ |f a' (‖a‖⁻¹ • a - y)| := le_abs_self _
            _ = ‖f a' (‖a‖⁻¹ • a - y)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖f a'‖ * ‖‖a‖⁻¹ • a - y‖ := (f a').le_opNorm _
        _ = (‖a‖ * ‖f a'‖) * dist (‖a‖⁻¹ • a) y := by rw [dist_eq_norm, mul_assoc]
        _ ≤ C * dist (‖a‖⁻¹ • a) y := by gcongr; exact hbound a'
    rwa [inv_le_iff_one_le_mul₀' hC]
  · intro hU
    obtain ⟨K, hK, hle⟩ := hU
    have hfam : NormedSpace.IsMinimalFamily ℝ (Subtype.val : A → X) :=
      (minimalSet_iff_isMinimalFamily A).mp (UniformlyMinimal.minimalSet ⟨K, hK, hle⟩)
    obtain ⟨f, hbio, _, hnorm⟩ := hfam.exists_isBiorthogonal_norm_eq
    refine ⟨f, hbio, K⁻¹, inv_pos.mpr hK, fun a ↦ ?_⟩
    have ha_pos : 0 < ‖(a : X)‖ := hbio.norm_pos_left a
    have hK_unit : K ≤ Metric.infDist (‖(a : X)‖⁻¹ • (a : X))
        (Submodule.span ℝ ((Subtype.val : A → X) '' ({a}ᶜ : Set A)) : Set X) := by
      rw [subtypeVal_image_compl_singleton, ← Metric.infDist_closure]
      exact hle a.1 a.2
    have hdist_eq : Metric.infDist (a : X)
        (Submodule.span ℝ ((Subtype.val : A → X) '' ({a}ᶜ : Set A)) : Set X) =
        ‖(a : X)‖ * Metric.infDist (‖(a : X)‖⁻¹ • (a : X))
          (Submodule.span ℝ ((Subtype.val : A → X) '' ({a}ᶜ : Set A)) : Set X) := by
      have hscale := infDist_smul_submodule
        (Submodule.span ℝ ((Subtype.val : A → X) '' ({a}ᶜ : Set A))) ha_pos
        (‖(a : X)‖⁻¹ • (a : X))
      rwa [smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul] at hscale
    have hprod_le : ‖(a : X)‖ * K ≤ Metric.infDist (a : X)
        (Submodule.span ℝ ((Subtype.val : A → X) '' ({a}ᶜ : Set A)) : Set X) := by
      rw [hdist_eq]
      exact mul_le_mul_of_nonneg_left hK_unit ha_pos.le
    rw [hnorm a]
    have hAK_pos : 0 < ‖(a : X)‖ * K := mul_pos ha_pos hK
    calc
      ‖(a : X)‖ * (Metric.infDist (a : X)
          (Submodule.span ℝ ((Subtype.val : A → X) '' ({a}ᶜ : Set A)) : Set X))⁻¹
        ≤ ‖(a : X)‖ * (‖(a : X)‖ * K)⁻¹ := by gcongr
      _ = K⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul]

/-- A subset `A` of a real normed space is uniformly minimal if and only if its normalized vectors
`‖a‖⁻¹ • a` admit `(1, C)`-bounded biorthogonal dual functionals `‖a‖ • f a`. -/
theorem exists_unit_isBoundedBiorthogonal_iff_uniformlyMinimal {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (A : Set X) :
    (∃ (f : A → StrongDual ℝ X) (C : ℝ), 0 < C ∧
      NormedSpace.IsBoundedBiorthogonal 1 C
        (fun a : A ↦ ‖(a : X)‖⁻¹ • (a : X)) (fun a : A ↦ ‖(a : X)‖ • f a)) ↔
      UniformlyMinimal X A := by
  rw [← exists_bounded_isBiorthogonal_iff_uniformlyMinimal]
  constructor
  · rintro ⟨f, C, hC, hbb⟩
    obtain ⟨hbio, _, hdual⟩ := NormedSpace.isBoundedBiorthogonal_iff.mp hbb
    have hnorm_ne : ∀ a : A, ‖(a : X)‖ ≠ 0 := fun a h0 ↦ by
      have hpos := hbio.norm_pos_left a
      simp only [h0, inv_zero, zero_smul, norm_zero, lt_self_iff_false] at hpos
    have hbio' : NormedSpace.IsBiorthogonal (Subtype.val : A → X) f := by
      rw [NormedSpace.isBiorthogonal_iff]
      refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
      · have hs := hbio.apply_same a
        simp only [smul_apply, map_smul, smul_eq_mul] at hs
        rw [← mul_assoc, inv_mul_cancel₀ (hnorm_ne a), one_mul] at hs
        exact hs
      · have hn := hbio.apply_ne hab
        simp only [smul_apply, map_smul, smul_eq_mul] at hn
        have hpos : 0 < ‖(a : X)‖ := lt_of_le_of_ne (norm_nonneg _) (hnorm_ne a).symm
        have hposb : 0 < ‖(b : X)‖ := lt_of_le_of_ne (norm_nonneg _) (hnorm_ne b).symm
        rcases mul_eq_zero.mp hn with hb0 | hmul0
        · exact absurd (inv_eq_zero.mp hb0) hposb.ne'
        · rcases mul_eq_zero.mp hmul0 with ha0 | hfab
          · exact absurd ha0 hpos.ne'
          · exact hfab
    refine ⟨f, hbio', C, hC, fun a ↦ ?_⟩
    simpa only [norm_smul, Real.norm_of_nonneg (norm_nonneg _)] using hdual a
  · rintro ⟨f, hbio, C, hC, hbound⟩
    have hne : ∀ a : A, ‖(a : X)‖ ≠ 0 := fun a ↦ (hbio.norm_pos_left a).ne'
    refine ⟨f, C, hC, NormedSpace.isBoundedBiorthogonal_iff.mpr
      ⟨hbio.smul_inv_left_smul_right hne, fun a ↦ ?_, fun a ↦ ?_⟩⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (hne a)]
    · rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      exact hbound a

/-- An indexed family `x : ι → X` in a real normed space admits a bounded continuous biorthogonal
dual family (`‖x i‖ * ‖f i‖ ≤ C`) if and only if `x` is injective and `Set.range x` is uniformly
minimal. -/
theorem exists_bounded_isBiorthogonal_iff_injective_uniformlyMinimal {X ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (x : ι → X) :
    (∃ f : ι → StrongDual ℝ X, NormedSpace.IsBiorthogonal x f ∧
      ∃ C : ℝ, 0 < C ∧ ∀ i : ι, ‖x i‖ * ‖f i‖ ≤ C) ↔
      Function.Injective x ∧ UniformlyMinimal X (Set.range x) := by
  constructor
  · rintro ⟨f, hbio, C, hC, hbound⟩
    have hinj : Function.Injective x := hbio.toModule.injective_left
    refine ⟨hinj, (exists_bounded_isBiorthogonal_iff_uniformlyMinimal (Set.range x)).mp ?_⟩
    let g : Set.range x → ι := fun a ↦ Classical.choose a.2
    have hg_eq : ∀ a : Set.range x, x (g a) = a.1 := fun a ↦ Classical.choose_spec a.2
    have hg_inj : Function.Injective g := fun a b hab ↦
      Subtype.ext ((hg_eq a).symm.trans ((congrArg x hab).trans (hg_eq b)))
    refine ⟨fun a ↦ f (g a), NormedSpace.isBiorthogonal_iff.mpr ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩,
      C, hC, fun a ↦ ?_⟩
    · rw [← hg_eq a]
      exact hbio.apply_same (g a)
    · rw [← hg_eq b]
      exact hbio.apply_ne (hg_inj.ne hab)
    · rw [← hg_eq a]
      exact hbound (g a)
  · rintro ⟨hinj, hU⟩
    obtain ⟨f, hbio, C, hC, hbound⟩ :=
      (exists_bounded_isBiorthogonal_iff_uniformlyMinimal (Set.range x)).mpr hU
    refine ⟨fun i ↦ f ⟨x i, ⟨i, rfl⟩⟩,
      NormedSpace.isBiorthogonal_iff.mpr ⟨fun i ↦ hbio.apply_same ⟨x i, ⟨i, rfl⟩⟩,
        fun i j hij ↦ hbio.apply_ne (i := ⟨x i, ⟨i, rfl⟩⟩) (j := ⟨x j, ⟨j, rfl⟩⟩)
          (fun h ↦ hij (hinj (congrArg Subtype.val h)))⟩,
      C, hC, fun i ↦ hbound ⟨x i, ⟨i, rfl⟩⟩⟩

/-- Any two continuous biorthogonal dual families for the same fundamental primal family coincide
pointwise. -/
theorem eq_of_isBiorthogonal_of_isFundamental {X ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x : ι → X} {f g : ι → StrongDual ℝ X}
    (hfund : NormedSpace.IsFundamental ℝ x)
    (hf : NormedSpace.IsBiorthogonal x f) (hg : NormedSpace.IsBiorthogonal x g) :
    f = g := by
  classical
  ext i v
  have hle : Submodule.span ℝ (Set.range x) ≤ LinearMap.ker ((f i - g i : StrongDual ℝ X) :
      X →ₗ[ℝ] ℝ) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change (f i - g i) (x j) = 0
    rw [sub_apply]
    by_cases hij : i = j
    · subst hij
      rw [hf.apply_same i, hg.apply_same i, sub_self]
    · rw [hf.apply_ne hij, hg.apply_ne hij, sub_self]
  have hmem : v ∈ (Submodule.span ℝ (Set.range x)).topologicalClosure := by
    rw [NormedSpace.isFundamental_iff.mp hfund]
    trivial
  have hker := Submodule.topologicalClosure_minimal _ hle (f i - g i).isClosed_ker hmem
  exact sub_eq_zero.mp hker

/-- A Markushevich basis `(x, f)` is bounded (`‖x i‖ * ‖f i‖ ≤ C`) if and only if its primal range
`Set.range x` is uniformly minimal. -/
theorem isBounded_of_isMarkushevichBasis_iff_uniformlyMinimal {X ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x : ι → X} {f : ι → StrongDual ℝ X}
    (hM : NormedSpace.IsMarkushevichBasis x f) :
    (∃ C : ℝ, 0 < C ∧ ∀ i : ι, ‖x i‖ * ‖f i‖ ≤ C) ↔ UniformlyMinimal X (Set.range x) := by
  constructor
  · intro hC
    exact ((exists_bounded_isBiorthogonal_iff_injective_uniformlyMinimal x).mp
      ⟨f, hM.isBiorthogonal, hC⟩).2
  · intro hU
    obtain ⟨g, hg, C, hC, hbound⟩ :=
      (exists_bounded_isBiorthogonal_iff_injective_uniformlyMinimal x).mpr
        ⟨hM.isBiorthogonal.toModule.injective_left, hU⟩
    obtain rfl := eq_of_isBiorthogonal_of_isFundamental hM.isFundamental hM.isBiorthogonal hg
    exact ⟨C, hC, hbound⟩

end BiorthogonalBridges

/-! ### Norm Characterization and Equivalence with Uniform Minimality -/

section NormCharacterization

/-- Necessary norm bound for a topologically linearly independent subset of a real normed
space. -/
theorem TopologicallyLinearlyIndependent.exists_norm_lt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {A : Set X} (hA : TopologicallyLinearlyIndependent X A) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (F : Finset A) (r : F → ℝ),
        ‖∑ a : F, r a • (a.1 : X)‖ < K → ∀ a : F, ‖r a • (a.1 : X)‖ < 1 := by
  obtain ⟨U, hU, hUw⟩ := hA.witness (Metric.ball_mem_nhds (0 : X) zero_lt_one)
  obtain ⟨K, hK, hKsub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨K, hK, fun F r hr a ↦ ?_⟩
  have hUmem : (∑ b : F, r b • (b.1 : X)) ∈ U := hKsub (by simpa [mem_ball_zero_iff] using hr)
  simpa [mem_ball_zero_iff] using hUw F r hUmem a

/-- Sufficient norm bound (together with `(0 : X) ∉ A`) for a subset of a real normed space to be
topologically linearly independent. -/
theorem topologicallyLinearlyIndependent_of_exists_norm_lt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {A : Set X} (h0 : (0 : X) ∉ A) {K : ℝ} (hK : 0 < K)
    (hbound : ∀ (F : Finset A) (r : F → ℝ),
      ‖∑ a : F, r a • (a.1 : X)‖ < K → ∀ a : F, ‖r a • (a.1 : X)‖ < 1) :
    TopologicallyLinearlyIndependent X A := by
  refine ⟨h0, fun W hW ↦ ?_⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨Metric.ball (0 : X) (K * ε), Metric.ball_mem_nhds 0 (mul_pos hK hε),
    fun F r hsum a ↦ ?_⟩
  rw [mem_ball_zero_iff] at hsum
  have hr' : ‖∑ b : F, (ε⁻¹ * r b) • (b.1 : X)‖ < K := by
    have hrewrite : (∑ b : F, (ε⁻¹ * r b) • (b.1 : X)) = ε⁻¹ • ∑ b : F, r b • (b.1 : X) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [smul_smul]
    rw [hrewrite, norm_smul, norm_inv, Real.norm_of_nonneg hε.le]
    calc
      ε⁻¹ * ‖∑ b : F, r b • (b.1 : X)‖ < ε⁻¹ * (K * ε) :=
        mul_lt_mul_of_pos_left hsum (inv_pos.mpr hε)
      _ = K := by rw [mul_comm K ε, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  have hterm := hbound F (fun b ↦ ε⁻¹ * r b) hr' a
  rw [← smul_smul, norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_lt_iff₀ hε, mul_one]
    at hterm
  exact hεsub (by simpa [mem_ball_zero_iff] using hterm)

/-- A subset `A` of a real normed space is topologically linearly independent if and only if
`0 ∉ A` and there exists `K > 0` such that `‖∑ a : F, r a • a‖ < K` implies `‖r a • a‖ < 1`
for all `a ∈ F`. -/
theorem topologicallyLinearlyIndependent_iff_exists_norm_lt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {A : Set X} :
    TopologicallyLinearlyIndependent X A ↔
      (0 : X) ∉ A ∧
        ∃ K : ℝ, 0 < K ∧
          ∀ (F : Finset A) (r : F → ℝ),
            ‖∑ a : F, r a • (a.1 : X)‖ < K → ∀ a : F, ‖r a • (a.1 : X)‖ < 1 :=
  ⟨fun hA ↦ ⟨hA.not_zero_mem, hA.exists_norm_lt⟩,
    fun ⟨h0, _, hK, hbound⟩ ↦ topologicallyLinearlyIndependent_of_exists_norm_lt h0 hK hbound⟩

/-- A subset `A` of a real normed space is topologically linearly independent if and only if it is
uniformly minimal. -/
theorem topologicallyLinearlyIndependent_iff_uniformlyMinimal {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {A : Set X} :
    TopologicallyLinearlyIndependent X A ↔ UniformlyMinimal X A := by
  classical
  constructor
  · intro hA
    have h0 : (0 : X) ∉ A := hA.not_zero_mem
    obtain ⟨K, hK, hbound⟩ := hA.exists_norm_lt
    refine ⟨K, hK, fun a ha ↦ ?_⟩
    have ha_ne : a ≠ 0 := fun h ↦ h0 (h ▸ ha)
    rw [Metric.infDist_closure]
    refine (Metric.le_infDist ⟨0, (Submodule.span ℝ (A \ {a})).zero_mem⟩).mpr fun y hy ↦ ?_
    rw [SetLike.mem_coe, Submodule.mem_span_set] at hy
    obtain ⟨c, hc_supp, rfl⟩ := hy
    have hsA : (c.support : Set X) ⊆ A := fun b hb ↦ (hc_supp hb).1
    let sA : Finset A := c.support.subtype (· ∈ A)
    have ha_notMem : ⟨a, ha⟩ ∉ sA := by
      simp only [sA, Finset.mem_subtype, Finsupp.mem_support_iff, ne_eq, not_not]
      by_contra hca
      exact (hc_supp (Finsupp.mem_support_iff.mpr hca)).2 rfl
    let F : Finset A := insert ⟨a, ha⟩ sA
    let r₀ : A → ℝ := fun u ↦ if (u : X) = a then ‖a‖⁻¹ else -c u
    let r : F → ℝ := fun u ↦ r₀ u.1
    have hsum : (∑ u : F, r u • (u.1 : X)) = ‖a‖⁻¹ • a - c.sum fun b q ↦ q • b := by
      rw [Finset.sum_coe_sort F (fun u : A ↦ r₀ u • (u : X)), Finset.sum_insert ha_notMem]
      have hfirst : r₀ ⟨a, ha⟩ • a = ‖a‖⁻¹ • a := by simp [r₀]
      rw [hfirst, sub_eq_add_neg]
      congr 1
      have hneg : -(c.sum fun b q ↦ q • b) = ∑ b ∈ c.support, (-c b) • b := by
        rw [Finsupp.sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ (neg_smul _ _).symm
      rw [hneg]
      have hsub_sum : ∑ u ∈ sA, r₀ u • (u : X) = ∑ u ∈ sA, (-c u.1) • (u.1 : X) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hua : (u : X) ≠ a := fun h ↦
          (hc_supp (Finset.mem_subtype.mp hu)).2 (mem_singleton_iff.mpr h)
        simp only [r₀]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hua)]
      rw [hsub_sum]
      exact Finset.sum_subtype_of_mem (s := c.support) (p := (· ∈ A)) (fun b : X ↦ (-c b) • b)
        (fun b hb ↦ hsA hb)
    rw [dist_eq_norm]
    by_contra hlt
    push Not at hlt
    have hterm := hbound F r (hsum.symm ▸ hlt) ⟨⟨a, ha⟩, Finset.mem_insert_self _ _⟩
    have hr0 : r ⟨⟨a, ha⟩, Finset.mem_insert_self _ _⟩ = ‖a‖⁻¹ := by simp [r, r₀]
    rw [hr0, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha_ne)]
      at hterm
    exact lt_irrefl (1 : ℝ) hterm
  · intro hU
    have h0 : (0 : X) ∉ A := hU.not_zero_mem
    obtain ⟨K, hK, hle⟩ := hU
    refine topologicallyLinearlyIndependent_of_exists_norm_lt h0 hK fun F r hsum b ↦ ?_
    by_cases hrb : r b = 0
    · rw [hrb, zero_smul, norm_zero]
      exact zero_lt_one
    · have hb_ne : (b.1 : X) ≠ 0 := fun h ↦ h0 (h ▸ b.1.2)
      have hbnorm_pos : 0 < ‖(b.1 : X)‖ := norm_pos_iff.mpr hb_ne
      let c : ℝ := r b * ‖(b.1 : X)‖
      have hc_ne : c ≠ 0 := mul_ne_zero hrb hbnorm_pos.ne'
      have hcnorm : |c| = ‖r b • (b.1 : X)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hbnorm_pos]
      have hc_pos : 0 < |c| := abs_pos.mpr hc_ne
      let y : X := -∑ a ∈ (Finset.univ : Finset F).erase b, (c⁻¹ * r a) • (a.1 : X)
      have hy_mem : y ∈ closure (Submodule.span ℝ (A \ {(b.1 : X)}) : Set X) := by
        refine subset_closure (Submodule.neg_mem _ (Submodule.sum_mem _ fun a ha ↦ ?_))
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨a.1.2, fun h ↦ ?_⟩)
        exact (Finset.mem_erase.mp ha).1 (Subtype.ext (Subtype.ext (mem_singleton_iff.mp h)))
      have hdecomp : c⁻¹ • (∑ a : F, r a • (a.1 : X)) = ‖(b.1 : X)‖⁻¹ • (b.1 : X) - y := by
        rw [sub_neg_eq_add, Finset.smul_sum]
        have hF : ∑ a : F, c⁻¹ • (r a • (a.1 : X)) =
            c⁻¹ • (r b • (b.1 : X)) +
              ∑ a ∈ (Finset.univ : Finset F).erase b, c⁻¹ • (r a • (a.1 : X)) :=
          (Finset.add_sum_erase (Finset.univ : Finset F) (fun a : F ↦ c⁻¹ • (r a • (a.1 : X)))
            (Finset.mem_univ b)).symm
        rw [hF]
        congr 1
        · rw [smul_smul]
          congr 1
          simp only [c, mul_inv]
          rw [mul_right_comm, inv_mul_cancel₀ hrb, one_mul]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [smul_smul]
      have hdist : K ≤ ‖c⁻¹ • ∑ a : F, r a • (a.1 : X)‖ := by
        calc
          K ≤ Metric.infDist (‖(b.1 : X)‖⁻¹ • (b.1 : X))
                (closure (Submodule.span ℝ (A \ {(b.1 : X)}) : Set X)) := hle b.1.1 b.1.2
          _ ≤ dist (‖(b.1 : X)‖⁻¹ • (b.1 : X)) y := Metric.infDist_le_dist_of_mem hy_mem
          _ = ‖‖(b.1 : X)‖⁻¹ • (b.1 : X) - y‖ := dist_eq_norm _ _
          _ = ‖c⁻¹ • ∑ a : F, r a • (a.1 : X)‖ := by rw [hdecomp]
      have hlt : ‖c⁻¹ • ∑ a : F, r a • (a.1 : X)‖ < |c|⁻¹ * K := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv]
        exact mul_lt_mul_of_pos_left hsum (inv_pos.mpr hc_pos)
      have hK_lt : K < |c|⁻¹ * K := lt_of_le_of_lt hdist hlt
      have hcK_lt : |c| * K < K := by
        calc
          |c| * K < |c| * (|c|⁻¹ * K) := mul_lt_mul_of_pos_left hK_lt hc_pos
          _ = K := by rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
      rw [← hcnorm]
      exact (mul_lt_iff_lt_one_left hK).mp hcK_lt

/-- A Markushevich basis `(x, f)` is bounded (`‖x i‖ * ‖f i‖ ≤ C`) if and only if its primal range
`Set.range x` is topologically linearly independent. -/
theorem isBounded_of_isMarkushevichBasis_iff_topologicallyLinearlyIndependent {X ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {x : ι → X} {f : ι → StrongDual ℝ X}
    (hM : NormedSpace.IsMarkushevichBasis x f) :
    (∃ C : ℝ, 0 < C ∧ ∀ i : ι, ‖x i‖ * ‖f i‖ ≤ C) ↔
      TopologicallyLinearlyIndependent X (Set.range x) :=
  (isBounded_of_isMarkushevichBasis_iff_uniformlyMinimal hM).trans
    topologicallyLinearlyIndependent_iff_uniformlyMinimal.symm

/-- A Markushevich basis `(x, f)` is bounded if and only if its normalized rescaling forms a
`(1, C)`-bounded biorthogonal system for some `C > 0`. -/
theorem isBounded_isMarkushevichBasis_iff_isBoundedBiorthogonal {X ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {x : ι → X} {f : ι → StrongDual ℝ X}
    (hM : NormedSpace.IsMarkushevichBasis x f) :
    (∃ C : ℝ, 0 < C ∧ ∀ i : ι, ‖x i‖ * ‖f i‖ ≤ C) ↔
      ∃ C : ℝ, 0 < C ∧
        NormedSpace.IsBoundedBiorthogonal 1 C
          (fun i ↦ ‖x i‖⁻¹ • x i) (fun i ↦ ‖x i‖ • f i) := by
  have hne : ∀ i : ι, ‖x i‖ ≠ 0 := fun i ↦ (hM.isBiorthogonal.norm_pos_left i).ne'
  refine ⟨fun ⟨C, hC, hbound⟩ ↦ ⟨C, hC, NormedSpace.isBoundedBiorthogonal_iff.mpr
    ⟨hM.isBiorthogonal.smul_inv_left_smul_right hne, ?_, ?_⟩⟩,
    fun ⟨C, hC, hbb⟩ ↦ ⟨C, hC, ?_⟩⟩
  · intro i
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (hne i)]
  · intro i
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    exact hbound i
  · intro i
    have hdual := (NormedSpace.isBoundedBiorthogonal_iff.mp hbb).2.2 i
    simpa only [norm_smul, Real.norm_of_nonneg (norm_nonneg _)] using hdual

end NormCharacterization

/-! ### Cardinality of Topologically Linearly Independent Sets -/

section Cardinality

private lemma exists_unit_norm_mazur_step {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : X, ‖x‖ = 1 ∧ ∀ y ∈ E, ∀ t : ℝ, (1 - ε) * ‖y‖ ≤ ‖y + t • x‖ := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨T, hTsub, hTfin, hTcov⟩ :=
    Metric.finite_approx_of_totallyBounded (isCompact_sphere (0 : E) 1).totallyBounded ε hε
  have hdual : ∀ y : E, ∃ f : StrongDual ℝ X, ‖f‖ ≤ 1 ∧ f (y : X) = ‖(y : X)‖ := by
    intro y
    by_cases hy : (y : X) = 0
    · exact ⟨0, by norm_num, by simp [hy]⟩
    · obtain ⟨f, hf1, hfy⟩ := exists_dual_vector ℝ (y : X) (norm_ne_zero_iff.mpr hy)
      exact ⟨f, hf1.le, hfy⟩
  choose φ hφ_norm hφ_val using hdual
  let F : Finset (StrongDual ℝ X) := hTfin.toFinset.image φ
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    NormedSpace.exists_ne_zero_mem_iInter_ker_of_not_finiteDimensional hinf F
  let x : X := ‖v‖⁻¹ • v
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  have hx_ker : ∀ w ∈ T, φ w x = 0 := fun w hw ↦ by
    have hmem : φ w ∈ F := Finset.mem_image_of_mem φ (hTfin.mem_toFinset.mpr hw)
    rw [map_smul, hv_ker _ hmem, smul_zero]
  refine ⟨x, hx_norm, fun y hy t ↦ ?_⟩
  by_cases hy0 : y = 0
  · simp only [hy0, norm_zero, mul_zero, zero_add, norm_nonneg]
  · have hynorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let u : E := ⟨‖y‖⁻¹ • y, E.smul_mem ‖y‖⁻¹ hy⟩
    have hu_sphere : u ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm]
      change ‖‖y‖⁻¹ • y‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hynorm_pos.ne']
    have hu_cov := hTcov hu_sphere
    simp only [mem_iUnion, exists_prop, Metric.mem_ball] at hu_cov
    obtain ⟨w, hwT, hdist⟩ := hu_cov
    have hw_sphere : w ∈ Metric.sphere (0 : E) 1 := hTsub hwT
    have hw_norm : ‖(w : X)‖ = 1 := by
      simpa [mem_sphere_zero_iff_norm, AddSubgroupClass.coe_norm] using hw_sphere
    have hfw : φ w (w : X) = 1 := by rw [hφ_val w, hw_norm]
    have hdiff_norm : ‖(u : X) - (w : X)‖ < ε := by
      simpa [dist_eq_norm, AddSubgroupClass.coe_norm] using hdist
    have h1 : 1 - ε ≤ ‖(u : X) + (‖y‖⁻¹ * t) • x‖ := by
      have hφ_diff : -‖(u : X) - (w : X)‖ ≤ φ w ((u : X) - (w : X)) := by
        have hle1 : φ w ((u : X) - (w : X)) ≥ -‖φ w ((u : X) - (w : X))‖ := by
          rw [Real.norm_eq_abs]
          exact neg_abs_le _
        have hle2 : ‖φ w ((u : X) - (w : X))‖ ≤ ‖(u : X) - (w : X)‖ := by
          calc
            ‖φ w ((u : X) - (w : X))‖ ≤ ‖φ w‖ * ‖(u : X) - (w : X)‖ := (φ w).le_opNorm _
            _ ≤ 1 * ‖(u : X) - (w : X)‖ := mul_le_mul_of_nonneg_right (hφ_norm w) (norm_nonneg _)
            _ = ‖(u : X) - (w : X)‖ := one_mul _
        linarith
      have hφ_u : 1 - ε ≤ φ w (u : X) := by
        have heq : φ w (u : X) = φ w (w : X) + φ w ((u : X) - (w : X)) := by
          rw [map_sub]
          ring
        linarith
      have hφ_shift : φ w (u : X) = φ w ((u : X) + (‖y‖⁻¹ * t) • x) := by
        have hadd := (φ w).map_add (u : X) ((‖y‖⁻¹ * t) • x)
        have hsmul := (φ w).map_smul (‖y‖⁻¹ * t) x
        rw [hadd, hsmul, hx_ker w hwT, smul_zero, add_zero]
      have hφ_le : φ w ((u : X) + (‖y‖⁻¹ * t) • x) ≤ ‖(u : X) + (‖y‖⁻¹ * t) • x‖ := by
        calc
          φ w ((u : X) + (‖y‖⁻¹ * t) • x) ≤ |φ w ((u : X) + (‖y‖⁻¹ * t) • x)| := le_abs_self _
          _ = ‖φ w ((u : X) + (‖y‖⁻¹ * t) • x)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖φ w‖ * ‖(u : X) + (‖y‖⁻¹ * t) • x‖ := (φ w).le_opNorm _
          _ ≤ 1 * ‖(u : X) + (‖y‖⁻¹ * t) • x‖ :=
            mul_le_mul_of_nonneg_right (hφ_norm w) (norm_nonneg _)
          _ = ‖(u : X) + (‖y‖⁻¹ * t) • x‖ := one_mul _
      linarith
    have hscale : ‖(u : X) + (‖y‖⁻¹ * t) • x‖ = ‖y‖⁻¹ * ‖y + t • x‖ := by
      have heq : (u : X) + (‖y‖⁻¹ * t) • x = ‖y‖⁻¹ • (y + t • x) := by
        simp only [u, smul_add, smul_smul]
      rw [heq, norm_smul, norm_inv, norm_norm]
    rw [hscale] at h1
    calc
      (1 - ε) * ‖y‖ ≤ (‖y‖⁻¹ * ‖y + t • x‖) * ‖y‖ :=
        mul_le_mul_of_nonneg_right h1 hynorm_pos.le
      _ = ‖y + t • x‖ := by
        rw [mul_assoc, mul_comm ‖y + t • x‖ ‖y‖, ← mul_assoc, inv_mul_cancel₀ hynorm_pos.ne',
          one_mul]

private noncomputable def mazurChoose {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) (l : List X) (ε : ℝ) (hε : 0 < ε) : X :=
  have := Classical.decEq X
  have : FiniteDimensional ℝ (Submodule.span ℝ (l.toFinset : Set X)) :=
    FiniteDimensional.span_of_finite ℝ (l.toFinset.finite_toSet)
  Classical.choose (exists_unit_norm_mazur_step hinf
    (Submodule.span ℝ (l.toFinset : Set X)) hε)

private lemma mazurChoose_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) (l : List X) (ε : ℝ) (hε : 0 < ε) :
    ‖mazurChoose hinf l ε hε‖ = 1 := by
  classical
  exact (Classical.choose_spec (exists_unit_norm_mazur_step hinf
    (Submodule.span ℝ (l.toFinset : Set X)) hε)).1

private lemma mazurChoose_step {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) (l : List X) (ε : ℝ) (hε : 0 < ε)
    {y : X} (hy_span : y ∈ Submodule.span ℝ {z : X | z ∈ l}) (t : ℝ) :
    (1 - ε) * ‖y‖ ≤ ‖y + t • mazurChoose hinf l ε hε‖ := by
  classical
  have hset : (l.toFinset : Set X) = {z : X | z ∈ l} := by
    ext z
    simp
  have hy' : y ∈ Submodule.span ℝ (l.toFinset : Set X) := hset.symm ▸ hy_span
  exact (Classical.choose_spec (exists_unit_norm_mazur_step hinf
    (Submodule.span ℝ (l.toFinset : Set X)) hε)).2 y hy' t

private noncomputable def mazurSeq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) : ℕ → List X
  | 0 => []
  | n + 1 =>
    let l := mazurSeq hinf n
    l ++ [mazurChoose hinf l (1 / 2 ^ (n + 2)) (by positivity)]

private lemma mazurSeq_length {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) (n : ℕ) : (mazurSeq hinf n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [mazurSeq, List.length_append, List.length_cons, List.length_nil, ih]

private lemma mazurSeq_getElem_of_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    (hk : k < (mazurSeq hinf m).length) :
    (mazurSeq hinf m)[k] = (mazurSeq hinf n)[k]'(lt_of_lt_of_le hk (by
      rw [mazurSeq_length, mazurSeq_length]; exact hmn)) := by
  induction hmn with
  | refl => rfl
  | @step n hmn ih =>
    rw [ih]
    have hk' : k < (mazurSeq hinf n).length := by
      rw [mazurSeq_length]
      exact lt_of_lt_of_le (by rwa [mazurSeq_length] at hk) hmn
    exact (List.getElem_append_left hk').symm

private noncomputable def mazurVec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) (n : ℕ) : X :=
  (mazurSeq hinf (n + 1))[n]'(by rw [mazurSeq_length]; exact Nat.lt_succ_self n)

private lemma mazurVec_eq_mazurChoose {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) (n : ℕ) :
    mazurVec hinf n = mazurChoose hinf (mazurSeq hinf n) (1 / 2 ^ (n + 2)) (by positivity) := by
  simp only [mazurVec, mazurSeq]
  rw [List.getElem_append_right (by rw [mazurSeq_length])]
  simp only [mazurSeq_length, Nat.sub_self, List.getElem_cons_zero]

private lemma mazurVec_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) (n : ℕ) : ‖mazurVec hinf n‖ = 1 := by
  rw [mazurVec_eq_mazurChoose]
  exact mazurChoose_norm hinf _ _ _

private lemma mazurVec_step {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) (n : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    (1 - (1 / 2 ^ (n + 2) : ℝ)) * ‖∑ i ∈ Finset.range n, c i • mazurVec hinf i‖ ≤
      ‖(∑ i ∈ Finset.range n, c i • mazurVec hinf i) + t • mazurVec hinf n‖ := by
  have hmem : (∑ i ∈ Finset.range n, c i • mazurVec hinf i) ∈
      Submodule.span ℝ {z : X | z ∈ mazurSeq hinf n} := by
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hin : i < n := Finset.mem_range.mp hi
    have hget := mazurSeq_getElem_of_le hinf (Nat.succ_le_of_lt hin) i
      (by rw [mazurSeq_length]; exact Nat.lt_succ_self i)
    rw [mazurVec, hget]
    exact List.getElem_mem _
  rw [mazurVec_eq_mazurChoose]
  exact mazurChoose_step hinf (mazurSeq hinf n) (1 / 2 ^ (n + 2)) (by positivity) hmem t

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hi0 : 0 ≤ a i := ha0 i (Finset.mem_insert_self _ _)
    have hi1 : 0 ≤ 1 - a i := sub_nonneg.mpr (ha1 i (Finset.mem_insert_self _ _))
    have hs0 : 0 ≤ ∑ j ∈ s, a j :=
      Finset.sum_nonneg fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj)
    have ih' := ih (fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj))
    calc
      1 - (a i + ∑ j ∈ s, a j) ≤ (1 - a i) * (1 - ∑ j ∈ s, a j) := by nlinarith
      _ ≤ (1 - a i) * ∏ j ∈ s, (1 - a j) := mul_le_mul_of_nonneg_left ih' hi1

private lemma sum_range_inv_two_pow_add_two (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / 2 ^ (j + 2) : ℝ) = 1 / 2 - 1 / 2 ^ (N + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma sum_range_mazurVec_norm_le_two_mul {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hinf : ¬ FiniteDimensional ℝ X) (c : ℕ → ℝ) {k m : ℕ} (hkm : k ≤ m) :
    ‖∑ i ∈ Finset.range k, c i • mazurVec hinf i‖ ≤
      2 * ‖∑ i ∈ Finset.range m, c i • mazurVec hinf i‖ := by
  have hprod : ∀ d : ℕ,
      (∏ j ∈ Finset.Ico k (k + d), (1 - (1 / 2 ^ (j + 2) : ℝ))) *
          ‖∑ i ∈ Finset.range k, c i • mazurVec hinf i‖ ≤
        ‖∑ i ∈ Finset.range (k + d), c i • mazurVec hinf i‖ := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hk_le : k ≤ k + d := Nat.le_add_right k d
      rw [← Nat.add_assoc, Finset.prod_Ico_succ_top hk_le]
      have hfactor_nonneg : (0 : ℝ) ≤ 1 - 1 / 2 ^ (k + d + 2) := by
        have hpow : (1 : ℝ) ≤ 2 ^ (k + d + 2) := one_le_pow₀ (by norm_num)
        have hle1 : (1 / 2 ^ (k + d + 2) : ℝ) ≤ 1 := div_le_one_of_le₀ hpow (by positivity)
        linarith
      have hstep := mazurVec_step hinf (k + d) c (c (k + d))
      rw [← Finset.sum_range_succ (fun i ↦ c i • mazurVec hinf i) (k + d)] at hstep
      calc
        ((∏ j ∈ Finset.Ico k (k + d), (1 - (1 / 2 ^ (j + 2) : ℝ))) *
              (1 - 1 / 2 ^ (k + d + 2))) *
            ‖∑ i ∈ Finset.range k, c i • mazurVec hinf i‖
          = (1 - 1 / 2 ^ (k + d + 2)) *
              ((∏ j ∈ Finset.Ico k (k + d), (1 - (1 / 2 ^ (j + 2) : ℝ))) *
                ‖∑ i ∈ Finset.range k, c i • mazurVec hinf i‖) := by ring
        _ ≤ (1 - 1 / 2 ^ (k + d + 2)) * ‖∑ i ∈ Finset.range (k + d), c i • mazurVec hinf i‖ :=
          mul_le_mul_of_nonneg_left ih hfactor_nonneg
        _ ≤ ‖∑ i ∈ Finset.range (k + d + 1), c i • mazurVec hinf i‖ := hstep
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  have hsum_le : ∑ j ∈ Finset.Ico k (k + d), (1 / 2 ^ (j + 2) : ℝ) ≤ 1 / 2 := by
    calc
      ∑ j ∈ Finset.Ico k (k + d), (1 / 2 ^ (j + 2) : ℝ)
        ≤ ∑ j ∈ Finset.range (k + d), (1 / 2 ^ (j + 2) : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ by positivity)
          intro j hj
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      _ = 1 / 2 - 1 / 2 ^ (k + d + 1) := sum_range_inv_two_pow_add_two (k + d)
      _ ≤ 1 / 2 := sub_le_self _ (by positivity)
  have hge_half : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.Ico k (k + d), (1 - (1 / 2 ^ (j + 2) : ℝ)) := by
    have hbern := prod_one_sub_ge_one_sub_sum (Finset.Ico k (k + d))
      (fun j ↦ (1 / 2 ^ (j + 2) : ℝ))
      (fun _ _ ↦ by positivity)
      (fun j _ ↦ div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
    linarith
  have hmul : (1 / 2 : ℝ) * ‖∑ i ∈ Finset.range k, c i • mazurVec hinf i‖ ≤
      ‖∑ i ∈ Finset.range (k + d), c i • mazurVec hinf i‖ := by
    calc
      (1 / 2 : ℝ) * ‖∑ i ∈ Finset.range k, c i • mazurVec hinf i‖
        ≤ (∏ j ∈ Finset.Ico k (k + d), (1 - (1 / 2 ^ (j + 2) : ℝ))) *
            ‖∑ i ∈ Finset.range k, c i • mazurVec hinf i‖ :=
          mul_le_mul_of_nonneg_right hge_half (norm_nonneg _)
      _ ≤ ‖∑ i ∈ Finset.range (k + d), c i • mazurVec hinf i‖ := hprod d
  linarith

/-- Every infinite-dimensional real normed space contains an injective sequence whose range is
topologically linearly independent. -/
theorem exists_countable_infinite_topologicallyLinearlyIndependent_of_not_finiteDimensional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (hinf : ¬ FiniteDimensional ℝ X) :
    ∃ x : ℕ → X, Function.Injective x ∧ TopologicallyLinearlyIndependent X (Set.range x) := by
  classical
  let x : ℕ → X := mazurVec hinf
  have hx_lt : ∀ {i j : ℕ}, i < j → x i ≠ x j := by
    intro i j hlt hij
    let c : ℕ → ℝ := fun n ↦ if n = i then 1 else if n = j then -1 else 0
    have hsi : ∑ n ∈ Finset.range (i + 1), c n • x n = x i := by
      rw [Finset.sum_range_succ]
      have hpre : ∑ n ∈ Finset.range i, c n • x n = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hni : n ≠ i := (Finset.mem_range.mp hn).ne
        have hnj : n ≠ j := (lt_trans (Finset.mem_range.mp hn) hlt).ne
        simp only [c]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hni),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnj), zero_smul]
      have hci : c i = 1 := ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
      rw [hpre, zero_add, hci, one_smul]
    have hsj : ∑ n ∈ Finset.range (j + 1), c n • x n = 0 := by
      have hij_sub : ({i, j} : Finset ℕ) ⊆ Finset.range (j + 1) := by
        intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt)
        · exact Finset.mem_range.mpr (Nat.lt_succ_self _)
      have hsum_eq : ∑ n ∈ Finset.range (j + 1), c n • x n =
          (∑ n ∈ ({i, j} : Finset ℕ), c n • x n) +
            ∑ n ∈ Finset.range (j + 1) \ {i, j}, c n • x n :=
        (Finset.sum_sdiff hij_sub).symm.trans (add_comm _ _)
      have hrest : ∑ n ∈ Finset.range (j + 1) \ {i, j}, c n • x n = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp only [c]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn.2.1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn.2.2), zero_smul]
      have hpair : ∑ n ∈ ({i, j} : Finset ℕ), c n • x n = 0 := by
        rw [Finset.sum_pair hlt.ne]
        have hci : c i = 1 := ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
        have hcj : c j = -1 := by simp [c, hlt.ne']
        rw [hci, hcj, one_smul, neg_one_smul, hij, add_neg_cancel]
      rw [hsum_eq, hpair, hrest, add_zero]
    have hbound := sum_range_mazurVec_norm_le_two_mul hinf c (Nat.succ_le_succ hlt.le)
    rw [hsi, hsj, norm_zero, mul_zero, mazurVec_norm] at hbound
    linarith
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hx_lt hlt)
    · rfl
    · exact absurd hij.symm (hx_lt hgt)
  refine ⟨x, hx_inj, ?_⟩
  have h0 : (0 : X) ∉ Set.range x := by
    rintro ⟨n, hn⟩
    have hn1 := mazurVec_norm hinf n
    change ‖x n‖ = 1 at hn1
    rw [hn, norm_zero] at hn1
    linarith
  refine topologicallyLinearlyIndependent_of_exists_norm_lt h0 (by positivity : (0 : ℝ) < 1 / 4)
    fun F r hsum a₀ ↦ ?_
  let idx : F → ℕ := fun a ↦ Classical.choose a.1.2
  have hidx_eq : ∀ a : F, x (idx a) = a.1 := fun a ↦ Classical.choose_spec a.1.2
  have hidx_inj : Function.Injective idx := fun a b hab ↦
    Subtype.ext (Subtype.ext ((hidx_eq a).symm.trans ((congrArg x hab).trans (hidx_eq b))))
  let m : ℕ := (Finset.univ : Finset F).sup idx + 1
  have hidx_lt : ∀ a : F, idx a < m := fun a ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := idx) (Finset.mem_univ a))
  let c : ℕ → ℝ := fun n ↦ ∑ a : F, if idx a = n then r a else 0
  have hsum_eq : (∑ n ∈ Finset.range m, c n • x n) = ∑ a : F, r a • (a.1 : X) := by
    have hc_smul : ∀ n, c n • x n = ∑ a : F, (if idx a = n then r a else 0) • x n := fun n ↦ by
      simp only [c, Finset.sum_smul]
    simp_rw [hc_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single (idx a)]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hidx_eq]
    · intro n _ hne
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne), zero_smul]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (hidx_lt a)) hnot
  have hc_a₀ : c (idx a₀) = r a₀ := by
    simp only [c]
    rw [Finset.sum_eq_single a₀]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    · intro b _ hba
      exact ite_eq_right_iff.mpr fun h ↦ absurd (hidx_inj h) hba
    · intro hnot
      exact absurd (Finset.mem_univ a₀) hnot
  have hdiff : r a₀ • (a₀.1 : X) =
      (∑ n ∈ Finset.range (idx a₀ + 1), c n • x n) - ∑ n ∈ Finset.range (idx a₀), c n • x n := by
    rw [Finset.sum_range_succ, hc_a₀, hidx_eq a₀, add_sub_cancel_left]
  have h1 := sum_range_mazurVec_norm_le_two_mul hinf c (Nat.succ_le_of_lt (hidx_lt a₀))
  have h2 := sum_range_mazurVec_norm_le_two_mul hinf c (hidx_lt a₀).le
  rw [hsum_eq] at h1 h2
  calc
    ‖r a₀ • (a₀.1 : X)‖
      = ‖(∑ n ∈ Finset.range (idx a₀ + 1), c n • x n) -
          ∑ n ∈ Finset.range (idx a₀), c n • x n‖ := by rw [hdiff]
    _ ≤ ‖∑ n ∈ Finset.range (idx a₀ + 1), c n • x n‖ +
          ‖∑ n ∈ Finset.range (idx a₀), c n • x n‖ := norm_sub_le _ _
    _ ≤ 2 * ‖∑ a : F, r a • (a.1 : X)‖ + 2 * ‖∑ a : F, r a • (a.1 : X)‖ := add_le_add h1 h2
    _ < 2 * (1 / 4) + 2 * (1 / 4) := by linarith
    _ = 1 := by norm_num

/-- Every infinite-dimensional real normed space contains a countably infinite topologically
linearly independent subset. -/
theorem exists_countablyInfinite_set_topologicallyLinearlyIndependent_of_not_finiteDimensional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (hinf : ¬ FiniteDimensional ℝ X) :
    ∃ A : Set X, A.Countable ∧ A.Infinite ∧ TopologicallyLinearlyIndependent X A := by
  obtain ⟨x, hx_inj, hx_tli⟩ :=
    exists_countable_infinite_topologicallyLinearlyIndependent_of_not_finiteDimensional hinf
  exact ⟨Set.range x, Set.countable_range x, Set.infinite_range_of_injective hx_inj, hx_tli⟩

/-- Every minimal subset of the continuous-function Banach space `C(K, ℝ)` over a Kunen compactum
is countable. -/
theorem forall_minimalSet_countable_of_isKunenCompactum {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (hK : ContinuousMap.IsKunenCompactum K) (A : Set C(K, ℝ))
    (hA : MinimalSet C(K, ℝ) A) : A.Countable := by
  obtain ⟨f, hbio⟩ := (exists_isBiorthogonal_iff_minimalSet A).mpr hA
  exact Set.countable_coe_iff.mp (hK.countable_of_isBiorthogonal hbio)

/-- Under the Continuum Hypothesis, there exists a non-separable real Banach space in which every
minimal (and in particular every topologically linearly independent) subset is countable. -/
theorem exists_nonSeparable_banach_forall_minimalSet_countable_of_ch.{u}
    (hch : Cardinal.ContinuumHypothesis) :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
      ¬ TopologicalSpace.SeparableSpace X ∧
        (∀ A : Set X, MinimalSet X A → A.Countable) ∧
          (∀ A : Set X, TopologicallyLinearlyIndependent X A → A.Countable) := by
  rcases ContinuousMap.exists_isKunenCompactum_of_ch.{u} hch with ⟨K, _, hK⟩
  have : CompactSpace K := hK.compactSpace
  have : T2Space K := hK.t2Space
  refine ⟨C(K, ℝ), inferInstance, inferInstance, inferInstance,
    hK.not_separableSpace_continuousMap,
    fun A hA ↦ forall_minimalSet_countable_of_isKunenCompactum hK A hA,
    fun A hA ↦ forall_minimalSet_countable_of_isKunenCompactum hK A
      (UniformlyMinimal.minimalSet (topologicallyLinearlyIndependent_iff_uniformlyMinimal.mp hA))⟩

/-- Every uncountable continuous biorthogonal system in a real normed space produces an
uncountable topologically linearly independent subset. -/
theorem exists_uncountable_topologicallyLinearlyIndependent_of_uncountable_isBiorthogonal
    {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hι : ¬ Countable ι) {x : ι → X} {f : ι → StrongDual ℝ X}
    (hbio : NormedSpace.IsBiorthogonal x f) :
    ∃ A : Set X, ¬ A.Countable ∧ TopologicallyLinearlyIndependent X A := by
  obtain ⟨K, J, hK1, hJ, hbound, -, -⟩ := hbio.exists_uncountable_unit_isBoundedBiorthogonal hι
  obtain ⟨hbio_u, hunit_u, hdual_u⟩ := NormedSpace.isBoundedBiorthogonal_iff.mp hbound
  let u : J → X := fun i ↦ ‖x i.1‖⁻¹ • x i.1
  let g : J → StrongDual ℝ X := fun i ↦ ‖x i.1‖ • f i.1
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hU : UniformlyMinimal X (Set.range u) := by
    refine ((exists_bounded_isBiorthogonal_iff_injective_uniformlyMinimal u).mp ?_).2
    refine ⟨g, hbio_u, (K : ℝ), hKpos, fun i ↦ ?_⟩
    calc
      ‖u i‖ * ‖g i‖ ≤ 1 * (K : ℝ) :=
        mul_le_mul (hunit_u i) (hdual_u i) (norm_nonneg _) zero_le_one
      _ = (K : ℝ) := one_mul _
  have hnot : ¬ (Set.range u).Countable := by
    intro hcnt
    have : Countable (Set.range u) := Set.countable_coe_iff.mp hcnt
    have hJcnt : Countable J :=
      Function.Injective.countable (f := fun i : J ↦ (⟨u i, ⟨i, rfl⟩⟩ : Set.range u))
        fun i j hij ↦ hbio_u.toModule.injective_left (congrArg Subtype.val hij)
    exact hJ (Set.countable_coe_iff.mpr hJcnt)
  exact ⟨Set.range u, hnot, topologicallyLinearlyIndependent_iff_uniformlyMinimal.mpr hU⟩

/-- Every Markushevich basis in a non-separable real normed space produces an uncountable
topologically linearly independent subset. -/
theorem exists_uncountable_topologicallyLinearlyIndependent_of_isMarkushevichBasis
    {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hnonsep : ¬ TopologicalSpace.SeparableSpace X) {x : ι → X} {f : ι → StrongDual ℝ X}
    (hM : NormedSpace.IsMarkushevichBasis x f) :
    ∃ A : Set X, ¬ A.Countable ∧ TopologicallyLinearlyIndependent X A := by
  have hι : ¬ Countable ι := by
    intro hcnt
    have hsep_span : TopologicalSpace.IsSeparable (Submodule.span ℝ (Set.range x) : Set X) :=
      (Set.countable_range x).isSeparable.span
    have hsep_univ : TopologicalSpace.IsSeparable (Set.univ : Set X) := by
      have hcl := hsep_span.closure
      rw [← Submodule.topologicalClosure_coe, NormedSpace.isFundamental_iff.mp hM.isFundamental,
        Submodule.top_coe] at hcl
      exact hcl
    exact hnonsep (TopologicalSpace.isSeparable_univ_iff.mp hsep_univ)
  exact exists_uncountable_topologicallyLinearlyIndependent_of_uncountable_isBiorthogonal hι
    hM.isBiorthogonal

/-- For any uncountable index type `I`, the standard unit vectors in `lp (fun _ : I ↦ ℝ) 1` form
an uncountable topologically linearly independent set. -/
theorem lp_one_single_topologicallyLinearlyIndependent (I : Type*) [Uncountable I] :
    ∃ A : Set (lp (fun _ : I ↦ ℝ) 1),
      ¬ A.Countable ∧ TopologicallyLinearlyIndependent (lp (fun _ : I ↦ ℝ) 1) A := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let x : I → lp (fun _ : I ↦ ℝ) 1 := fun i ↦ lp.single 1 i (1 : ℝ)
  let f : I → StrongDual ℝ (lp (fun _ : I ↦ ℝ) 1) :=
    fun i ↦ lp.evalCLM ℝ (fun _ : I ↦ ℝ) 1 i
  have heval : ∀ i v, f i v = v i := fun _ _ ↦ rfl
  have hbio : NormedSpace.IsBiorthogonal x f := by
    rw [NormedSpace.isBiorthogonal_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [heval]
      dsimp only [x]
      exact lp.single_apply_self (E := fun _ : I ↦ ℝ) 1 i (1 : ℝ)
    · rw [heval]
      dsimp only [x]
      exact lp.single_apply_ne (E := fun _ : I ↦ ℝ) 1 j (1 : ℝ) hij
  have hbound : ∀ i : I, ‖x i‖ * ‖f i‖ ≤ 1 := fun i ↦ by
    have hx : ‖x i‖ = 1 := by
      simp [x]
    have hf : ‖f i‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [heval, one_mul]
      exact lp.norm_apply_le_norm (E := fun _ : I ↦ ℝ) (p := 1) one_ne_zero v i
    rw [hx, one_mul]
    exact hf
  have hU : UniformlyMinimal (lp (fun _ : I ↦ ℝ) 1) (Set.range x) :=
    ((exists_bounded_isBiorthogonal_iff_injective_uniformlyMinimal x).mp
      ⟨f, hbio, 1, zero_lt_one, hbound⟩).2
  have hnot : ¬ (Set.range x).Countable := by
    intro hcnt
    have : Countable (Set.range x) := Set.countable_coe_iff.mp hcnt
    have hIcnt : Countable I :=
      Function.Injective.countable (f := fun i : I ↦ (⟨x i, ⟨i, rfl⟩⟩ : Set.range x))
        fun i j hij ↦ hbio.toModule.injective_left (congrArg Subtype.val hij)
    exact not_countable hIcnt
  exact ⟨Set.range x, hnot, topologicallyLinearlyIndependent_iff_uniformlyMinimal.mpr hU⟩

/-- Concrete unconditional witness: the Banach space `lp (fun _ : ℝ ↦ ℝ) 1` contains an
uncountable topologically linearly independent set. -/
theorem exists_uncountable_topologicallyLinearlyIndependent_lp_one :
    ∃ A : Set (lp (fun _ : ℝ ↦ ℝ) 1),
      ¬ A.Countable ∧ TopologicallyLinearlyIndependent (lp (fun _ : ℝ ↦ ℝ) 1) A :=
  lp_one_single_topologicallyLinearlyIndependent ℝ

end Cardinality

end Papers.arxiv_2503_17062
