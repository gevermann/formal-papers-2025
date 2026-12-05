module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saak Gabriyelyan, Evgenii Reznichenko,
   "Functions on products $X \times Y$ with applications to Ascoli spaces,
   $k_{\mathbb{R}}$-spaces and $s_{\mathbb{R}}$-spaces", arXiv:2507.09670,
   https://arxiv.org/abs/2507.09670. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.AscoliSpace
public import PaperLib.Topology.Compactification.DieudonneCompletion
public import PaperLib.Topology.Compactness.SelectiveCompactness
public import PaperLib.Topology.Compactness.FeeblyCompact
public import PaperLib.Topology.Compactness.CountablyParacompact
public import PaperLib.Topology.ContinuousMap.SupportIdeal
public import PaperLib.Topology.Cardinal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Sequences

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.TietzeExtension

/-!
# Preliminaries on Ascoli, $k_{\mathbb{R}}$, and $s_{\mathbb{R}}$ Spaces (Sections 1 and 2)

This module formalizes Sections 1 and 2 of Gabriyelyan and Reznichenko
(*Functions on products $X \times Y$ with applications to Ascoli spaces, $k_{\mathbb{R}}$-spaces
and $s_{\mathbb{R}}$-spaces*, `arXiv:2507.09670`), working unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2507_09670.ConvergentSeqSpace` and
  `Papers.arxiv_2507_09670.convergentSeqSpaceHomeomorphOnePointNat`: the canonical convergent
  sequence $\mathbf{s} = \{1/(n+1) : n \in \mathbb{N}\} \cup \{0\} \subseteq \mathbb{R}$ and its
  homeomorphism with $\mathbb{N} \cup \{\infty\}$.
- `Papers.arxiv_2507_09670.IsSeparatelyContinuous`,
  `Papers.arxiv_2507_09670.IsCStarEmbedding`, `Papers.arxiv_2507_09670.IsCEmbedding`,
  `Papers.arxiv_2507_09670.IsStronglyFunctionallyGenerated`, and
  `Papers.arxiv_2507_09670.IsSequentialCardinal`.
- `Papers.arxiv_2507_09670.t_kR_classical`: completeness of $C_k(X)$
  characterizes Tychonoff $k_{\mathbb{R}}$-spaces.
- `Papers.arxiv_2507_09670.intro_sequential_to_kSpace`,
  `Papers.arxiv_2507_09670.intro_kSpace_to_kR`,
  `Papers.arxiv_2507_09670.intro_kR_to_Ascoli`,
  `Papers.arxiv_2507_09670.intro_Ascoli_to_seqAscoli`,
  `Papers.arxiv_2507_09670.intro_sequential_to_sR`, and
  `Papers.arxiv_2507_09670.intro_sR_to_seqAscoli`: the six implications of the Introduction
  diagram.
- `Papers.arxiv_2507_09670.p_R_quotient_characterization` and `Papers.arxiv_2507_09670.t_rq_prod`.
- `Papers.arxiv_2507_09670.t_characterization_kR` and
  `Papers.arxiv_2507_09670.t_characterization_sR`.
- `Papers.arxiv_2507_09670.p_noble_fc_prod`,
  `Papers.arxiv_2507_09670.not_isSequentialCardinal_aleph_nat`,
  `Papers.arxiv_2507_09670.isSRSpace_pi_real_aleph_nat`, and
  `Papers.arxiv_2507_09670.isSRSpace_pi_omega1_aleph_nat`.
-/

public section

namespace Papers.arxiv_2507_09670

universe u v

open TopologicalSpace Filter Topology Set
open scoped OnePoint Cardinal

/-! ### 1. Core definitions from Sections 1 and 2 -/

section Definitions

/-- The convergent sequence space $\mathbf{s} = \{1/(n+1) : n \in \mathbb{N}\} \cup \{0\}$
equipped with the subspace topology induced from $\mathbb{R}$. -/
abbrev ConvergentSeqSpace : Type :=
  {x : ℝ | x = 0 ∨ ∃ n : ℕ, x = 1 / ((n : ℝ) + 1)}

private noncomputable def onePointNatToConvergentSeqSpace : OnePoint ℕ → ConvergentSeqSpace
  | ∞ => ⟨0, Or.inl rfl⟩
  | (n : ℕ) => ⟨1 / ((n : ℝ) + 1), Or.inr ⟨n, rfl⟩⟩

private lemma onePointNatToConvergentSeqSpace_bijective :
    Function.Bijective onePointNatToConvergentSeqSpace := by
  constructor
  · intro a b hab
    cases a with
    | infty =>
      cases b with
      | infty => rfl
      | coe n =>
        have hval : (0 : ℝ) = 1 / ((n : ℝ) + 1) := congrArg Subtype.val hab
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    | coe n =>
      cases b with
      | infty =>
        have hval : 1 / ((n : ℝ) + 1) = (0 : ℝ) := congrArg Subtype.val hab
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      | coe m =>
        have hval : (1 : ℝ) / ((n : ℝ) + 1) = 1 / ((m : ℝ) + 1) := congrArg Subtype.val hab
        have hcast : (n : ℝ) + 1 = (m : ℝ) + 1 := by
          have h1 := congrArg Inv.inv hval
          simpa using h1
        have hnm : n = m := Nat.cast_injective (add_right_cancel hcast)
        rw [hnm]
  · rintro ⟨x, rfl | ⟨n, rfl⟩⟩
    · exact ⟨∞, rfl⟩
    · exact ⟨(n : ℕ), rfl⟩

private lemma onePointNatToConvergentSeqSpace_continuous :
    Continuous onePointNatToConvergentSeqSpace := by
  rw [OnePoint.continuous_iff_from_nat]
  refine tendsto_subtype_rng.mpr ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The canonical homeomorphism between $\mathbf{s} \subseteq \mathbb{R}$ and the one-point
compactification $\mathbb{N} \cup \{\infty\}$. -/
noncomputable def convergentSeqSpaceHomeomorphOnePointNat : ConvergentSeqSpace ≃ₜ OnePoint ℕ :=
  (onePointNatToConvergentSeqSpace_continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective onePointNatToConvergentSeqSpace
      onePointNatToConvergentSeqSpace_bijective)).symm

@[simp]
theorem convergentSeqSpaceHomeomorphOnePointNat_symm_infty :
    (convergentSeqSpaceHomeomorphOnePointNat.symm ∞).1 = (0 : ℝ) := by
  rw [convergentSeqSpaceHomeomorphOnePointNat]
  rfl

@[simp]
theorem convergentSeqSpaceHomeomorphOnePointNat_symm_coe (n : ℕ) :
    (convergentSeqSpaceHomeomorphOnePointNat.symm (n : OnePoint ℕ)).1 =
      (1 : ℝ) / ((n : ℝ) + 1) := by
  rw [convergentSeqSpaceHomeomorphOnePointNat]
  rfl

instance instCompactSpaceConvergentSeqSpace : CompactSpace ConvergentSeqSpace :=
  convergentSeqSpaceHomeomorphOnePointNat.symm.compactSpace

instance instMetrizableSpaceConvergentSeqSpace : MetrizableSpace ConvergentSeqSpace :=
  inferInstance

instance instSequentialSpaceConvergentSeqSpace : SequentialSpace ConvergentSeqSpace :=
  inferInstance

/-- A function $\Phi : X \times Y \to Z$ is *separately continuous* if all horizontal and
vertical sections $y \mapsto \Phi(x, y)$ and $x \mapsto \Phi(x, y)$ are continuous. -/
def IsSeparatelyContinuous {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (Φ : X × Y → Z) : Prop :=
  (∀ x : X, Continuous fun y : Y ↦ Φ (x, y)) ∧ (∀ y : Y, Continuous fun x : X ↦ Φ (x, y))

lemma isSeparatelyContinuous_def {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (Φ : X × Y → Z) :
    IsSeparatelyContinuous Φ =
      ((∀ x : X, Continuous fun y : Y ↦ Φ (x, y)) ∧
        (∀ y : Y, Continuous fun x : X ↦ Φ (x, y))) := by
  delta IsSeparatelyContinuous; rfl

@[simp, grind =]
theorem isSeparatelyContinuous_iff {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {Φ : X × Y → Z} :
    IsSeparatelyContinuous Φ ↔
      (∀ x : X, Continuous fun y : Y ↦ Φ (x, y)) ∧
        (∀ y : Y, Continuous fun x : X ↦ Φ (x, y)) := Iff.rfl

theorem Continuous.isSeparatelyContinuous {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {Φ : X × Y → Z} (hΦ : Continuous Φ) :
    IsSeparatelyContinuous Φ :=
  ⟨fun _ ↦ hΦ.comp (continuous_const.prodMk continuous_id),
    fun _ ↦ hΦ.comp (continuous_id.prodMk continuous_const)⟩

/-- A map $f : X \to Y$ is a *$C^*$-embedding* if it is a topological embedding and every
bounded continuous real-valued function on $X$ extends continuously to $Y$. -/
def IsCStarEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  IsEmbedding f ∧
    ∀ g : C(X, ℝ), Bornology.IsBounded (Set.range g) → ∃ G : C(Y, ℝ), ∀ x : X, G (f x) = g x

lemma isCStarEmbedding_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    IsCStarEmbedding f =
      (IsEmbedding f ∧
        ∀ g : C(X, ℝ), Bornology.IsBounded (Set.range g) → ∃ G : C(Y, ℝ), ∀ x : X, G (f x) = g x) :=
  by delta IsCStarEmbedding; rfl

@[simp, grind =]
theorem isCStarEmbedding_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} :
    IsCStarEmbedding f ↔
      IsEmbedding f ∧
        ∀ g : C(X, ℝ), Bornology.IsBounded (Set.range g) → ∃ G : C(Y, ℝ), ∀ x : X, G (f x) = g x :=
  Iff.rfl

theorem IsCStarEmbedding.exists_bounded_extension {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsCStarEmbedding f) {g : C(X, ℝ)}
    (hg : Bornology.IsBounded (Set.range g)) :
    ∃ G : C(Y, ℝ), Bornology.IsBounded (Set.range G) ∧ ∀ x : X, G (f x) = g x := by
  by_cases hX : Nonempty X
  · obtain ⟨M, hM⟩ := hg.subset_closedBall (0 : ℝ)
    obtain ⟨x₀⟩ := hX
    have hx₀ : g x₀ ∈ Metric.closedBall (0 : ℝ) M := hM (mem_range_self x₀)
    rw [Metric.mem_closedBall, dist_zero_right] at hx₀
    have hM0 : 0 ≤ M := (abs_nonneg _).trans hx₀
    obtain ⟨G, hG⟩ := hf.2 g hg
    let G' : C(Y, ℝ) :=
      ⟨fun y ↦ max (-M) (min M (G y)),
        continuous_const.max (continuous_const.min G.continuous)⟩
    refine ⟨G', ?_, fun x ↦ ?_⟩
    · refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := M)).subset ?_
      rintro _ ⟨y, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
      refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    · have hx : g x ∈ Metric.closedBall (0 : ℝ) M := hM (mem_range_self x)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx
      change max (-M) (min M (G (f x))) = g x
      rw [hG x, min_eq_right hx.2, max_eq_right hx.1]
  · refine ⟨0, ?_, fun x ↦ False.elim (hX ⟨x⟩)⟩
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 0)).subset ?_
    rintro _ ⟨y, rfl⟩
    simp

theorem isCStarEmbedding_stoneCechUnit (X : Type u) [TopologicalSpace X] [T35Space X] :
    IsCStarEmbedding (stoneCechUnit : X → StoneCech X) := by
  refine ⟨isEmbedding_stoneCechUnit, fun g hg ↦ ?_⟩
  by_cases hX : Nonempty X
  · obtain ⟨M, hM⟩ := hg.subset_closedBall (0 : ℝ)
    obtain ⟨x₀⟩ := hX
    have hx₀ : g x₀ ∈ Metric.closedBall (0 : ℝ) M := hM (mem_range_self x₀)
    rw [Metric.mem_closedBall, dist_zero_right] at hx₀
    have hM0 : 0 ≤ M := (abs_nonneg _).trans hx₀
    have hmem : ∀ x : X, g x ∈ Set.Icc (-M) M := by
      intro x
      have hx := hM (mem_range_self x)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx
      exact hx
    let gIcc : X → Set.Icc (-M) M := fun x ↦ ⟨g x, hmem x⟩
    have hgIcc_cont : Continuous gIcc := g.continuous.subtype_mk hmem
    have : CompactSpace (Set.Icc (-M) M) := isCompact_iff_compactSpace.mp isCompact_Icc
    let ext := stoneCechExtend hgIcc_cont
    refine ⟨⟨fun p ↦ (ext p : ℝ),
      continuous_subtype_val.comp (continuous_stoneCechExtend hgIcc_cont)⟩, fun x ↦ ?_⟩
    exact congrArg Subtype.val (congrFun (stoneCechExtend_extends hgIcc_cont) x)
  · exact ⟨0, fun x ↦ False.elim (hX ⟨x⟩)⟩

/-- A map $f : X \to Y$ is a *$C$-embedding* if it is a topological embedding and every
continuous real-valued function on $X$ extends continuously to $Y$. -/
def IsCEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  IsEmbedding f ∧ ∀ g : C(X, ℝ), ∃ G : C(Y, ℝ), ∀ x : X, G (f x) = g x

lemma isCEmbedding_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    IsCEmbedding f =
      (IsEmbedding f ∧ ∀ g : C(X, ℝ), ∃ G : C(Y, ℝ), ∀ x : X, G (f x) = g x) := by
  delta IsCEmbedding; rfl

@[simp, grind =]
theorem isCEmbedding_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    IsCEmbedding f ↔ IsEmbedding f ∧ ∀ g : C(X, ℝ), ∃ G : C(Y, ℝ), ∀ x : X, G (f x) = g x :=
  Iff.rfl

theorem IsCEmbedding.isCStarEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsCEmbedding f) : IsCStarEmbedding f :=
  ⟨hf.1, fun g _ ↦ hf.2 g⟩

/-- A topological space $X$ is *strongly functionally generated* by a family $\mathcal{M}$ of
subsets of $X$ if $\bigcup \mathcal{M} = X$ and every function $f : X \to \mathbb{R}$ whose
restriction to each $M \in \mathcal{M}$ is continuous is continuous on $X$. -/
def IsStronglyFunctionallyGenerated (X : Type*) [TopologicalSpace X] (ℳ : Set (Set X)) : Prop :=
  ⋃₀ ℳ = Set.univ ∧ ∀ f : X → ℝ, (∀ M ∈ ℳ, ContinuousOn f M) → Continuous f

lemma isStronglyFunctionallyGenerated_def (X : Type*) [TopologicalSpace X] (ℳ : Set (Set X)) :
    IsStronglyFunctionallyGenerated X ℳ =
      (⋃₀ ℳ = Set.univ ∧ ∀ f : X → ℝ, (∀ M ∈ ℳ, ContinuousOn f M) → Continuous f) := by
  delta IsStronglyFunctionallyGenerated; rfl

@[simp, grind =]
theorem isStronglyFunctionallyGenerated_iff {X : Type*} [TopologicalSpace X]
    {ℳ : Set (Set X)} :
    IsStronglyFunctionallyGenerated X ℳ ↔
      ⋃₀ ℳ = Set.univ ∧ ∀ f : X → ℝ, (∀ M ∈ ℳ, ContinuousOn f M) → Continuous f :=
  Iff.rfl

theorem isStronglyFunctionallyGenerated_iff_isRQuotientMap {X : Type*} [TopologicalSpace X]
    {ℳ : Set (Set X)} :
    IsStronglyFunctionallyGenerated X ℳ ↔
      IsRQuotientMap (fun q : Σ M : ℳ, M.1 ↦ (q.2 : X)) := by
  rw [isRQuotientMap_iff]
  constructor
  · rintro ⟨hcov, hgen⟩
    refine ⟨continuous_sigma_iff.mpr fun _ ↦ continuous_subtype_val, fun x ↦ ?_, fun f hf ↦ ?_⟩
    · have hx : x ∈ ⋃₀ ℳ := hcov ▸ mem_univ x
      obtain ⟨M, hM, hxM⟩ := mem_sUnion.mp hx
      exact ⟨⟨⟨M, hM⟩, ⟨x, hxM⟩⟩, rfl⟩
    · refine hgen f fun M hM ↦ ?_
      rw [continuousOn_iff_continuous_domRestrict]
      exact hf.comp (continuous_sigmaMk (i := ⟨M, hM⟩))
  · rintro ⟨_, hsurj, hquot⟩
    refine ⟨eq_univ_iff_forall.mpr fun x ↦ ?_, fun f hf ↦ hquot f ?_⟩
    · obtain ⟨⟨⟨M, hM⟩, ⟨y, hyM⟩⟩, rfl⟩ := hsurj x
      exact mem_sUnion.mpr ⟨M, hM, hyM⟩
    · refine continuous_sigma_iff.mpr fun M ↦ ?_
      exact continuousOn_iff_continuous_domRestrict.mp (hf M.1 M.2)

theorem isStronglyFunctionallyGenerated_singleton_univ (X : Type*) [TopologicalSpace X] :
    IsStronglyFunctionallyGenerated X {Set.univ} :=
  ⟨sUnion_singleton _, fun _ hf ↦ continuousOn_univ.mp (hf Set.univ (mem_singleton _))⟩

/-- A cardinal $\kappa$ is *sequential* if there exists a sequentially continuous function
$f : 2^\kappa \to \mathbb{R}$ which is discontinuous. -/
def IsSequentialCardinal (κ : Cardinal.{u}) : Prop :=
  ∃ f : (κ.out → Bool) → ℝ, SeqContinuous f ∧ ¬ Continuous f

lemma isSequentialCardinal_def (κ : Cardinal.{u}) :
    IsSequentialCardinal κ = ∃ f : (κ.out → Bool) → ℝ, SeqContinuous f ∧ ¬ Continuous f := by
  delta IsSequentialCardinal; rfl

@[simp, grind =]
theorem isSequentialCardinal_iff {κ : Cardinal.{u}} :
    IsSequentialCardinal κ ↔ ∃ f : (κ.out → Bool) → ℝ, SeqContinuous f ∧ ¬ Continuous f :=
  Iff.rfl

end Definitions

/-! ### Introduction theorems and hierarchy diagram -/

section Introduction

variable {X : Type*} [TopologicalSpace X]

/-- A Tychonoff space $X$ is a $k_{\mathbb{R}}$-space if and only if $C_k(X)$ is complete. -/
theorem t_kR_classical [T35Space X] : IsKRSpace X ↔ CompleteSpace C(X, ℝ) :=
  TopologicalSpace.isKRSpace_iff_completeSpace_compactOpen

/-- Every sequential space is a $k$-space (compactly generated). -/
theorem intro_sequential_to_kSpace [SequentialSpace X] : CompactlyGeneratedSpace X :=
  TopologicalSpace.CompactlyGeneratedSpace.of_sequentialSpace

/-- Every $k$-space (compactly generated space) is a $k_{\mathbb{R}}$-space. -/
theorem intro_kSpace_to_kR [CompactlyGeneratedSpace X] : IsKRSpace X :=
  TopologicalSpace.IsKRSpace.of_compactlyGeneratedSpace

/-- Every Tychonoff $k_{\mathbb{R}}$-space is an Ascoli space. -/
theorem intro_kR_to_Ascoli [T35Space X] (hX : IsKRSpace X) : IsAscoliSpace X :=
  hX.isAscoliSpace

/-- Every Ascoli space is sequentially Ascoli. -/
theorem intro_Ascoli_to_seqAscoli (hX : IsAscoliSpace X) : IsSeqAscoliSpace X :=
  hX.isSeqAscoliSpace

/-- Every sequential space is an $s_{\mathbb{R}}$-space. -/
theorem intro_sequential_to_sR [SequentialSpace X] : IsSRSpace X :=
  TopologicalSpace.IsSRSpace.of_sequentialSpace

/-- Every Tychonoff $s_{\mathbb{R}}$-space is sequentially Ascoli. -/
theorem intro_sR_to_seqAscoli [T35Space X] (hX : IsSRSpace X) : IsSeqAscoliSpace X :=
  hX.isSeqAscoliSpace

end Introduction

/-! ### $\mathbb{R}$-quotient maps and characterizations of $k_{\mathbb{R}}$ and
$s_{\mathbb{R}}$ spaces -/

section RQuotientSection

/-- The adjoint pullback map $f^{\#} : C(Y, \mathbb{R}) \to C(X, \mathbb{R})$,
$f^{\#}(g) = g \circ f$. -/
def adjointMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(Y, ℝ) → C(X, ℝ) :=
  fun g ↦ g.comp f

lemma adjointMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    adjointMap f = fun g ↦ g.comp f := by
  delta adjointMap; rfl

@[simp, grind =]
theorem adjointMap_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (g : C(Y, ℝ)) :
    adjointMap f g = g.comp f := by
  rw [adjointMap_def]

/-- A continuous surjective mapping $p : X \to Y$ into a Tychonoff space $Y$ is
$\mathbb{R}$-quotient if and only if $p^{\#}(C(Y, \mathbb{R}))$ is closed in $C_p(X)$. -/
theorem p_R_quotient_characterization {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T35Space Y] {p : X → Y} (hp : Continuous p) :
    IsRQuotientMap p ↔
      Function.Surjective p ∧
        @IsClosed C(X, ℝ)
          (TopologicalSpace.induced (DFunLike.coe : C(X, ℝ) → X → ℝ) Pi.topologicalSpace)
          (Set.range (adjointMap ⟨p, hp⟩)) :=
  TopologicalSpace.isRQuotientMap_iff_isClosed_range_comp hp

/-- If $p : X \to Y$ is an $\mathbb{R}$-quotient map and $Z$ is weakly locally compact, then
$p \times \mathrm{id}_Z : X \times Z \to Y \times Z$ is an $\mathbb{R}$-quotient map. -/
theorem t_rq_prod {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [WeaklyLocallyCompactSpace Z] {p : X → Y} (hp : IsRQuotientMap p) :
    IsRQuotientMap (Prod.map p (_root_.id : Z → Z)) :=
  hp.prod_id_of_weaklyLocallyCompactSpace

private theorem t35Space_sigma_family {ι : Type*} {K : ι → Type*} [∀ i, TopologicalSpace (K i)]
    [∀ i, T35Space (K i)] : T35Space (Σ i, K i) := by
  classical
  refine { toCompletelyRegularSpace := completelyRegularSpace_iff_isOpen.mpr ?_ }
  rintro ⟨i, x⟩ U hU hxU
  have hUi : IsOpen (Sigma.mk i ⁻¹' U) := hU.preimage continuous_sigmaMk
  obtain ⟨g, hgcont, hgx, hgU⟩ :=
    CompletelyRegularSpace.completely_regular_isOpen x (Sigma.mk i ⁻¹' U) hUi hxU
  let G : (Σ j, K j) → unitInterval := fun q ↦
    if h : q.1 = i then g (h ▸ q.2) else 1
  have hG_cont : Continuous G := by
    refine continuous_sigma_iff.mpr fun j ↦ ?_
    by_cases hji : j = i
    · subst hji
      simpa [G] using hgcont
    · have heq : (fun y : K j ↦ G ⟨j, y⟩) = fun _ ↦ (1 : unitInterval) := by
        ext y
        simp [G, hji]
      rw [heq]
      exact continuous_const
  refine ⟨G, hG_cont, ?_, ?_⟩
  · simp [G, hgx]
  · intro q hqU
    by_cases hqi : q.1 = i
    · obtain ⟨j, y⟩ := q
      dsimp at hqi
      subst hqi
      simpa [G] using hgU hqU
    · simp [G, hqi]

/-- **Theorem 2.3.** For a Tychonoff space $X$, the following
are equivalent:
(i) $X$ is a $k_{\mathbb{R}}$-space;
(ii) $X$ is an $\mathbb{R}$-quotient image of a topological sum of compact Hausdorff spaces;
(iii) $X$ is an $\mathbb{R}$-quotient image of a Tychonoff $k_{\mathbb{R}}$-space. -/
theorem t_characterization_kR (X : Type u) [TopologicalSpace X] [T35Space X] :
    List.TFAE [
      IsKRSpace X,
      ∃ (ι : Type u) (K : ι → Type u) (_ : ∀ i, TopologicalSpace (K i))
        (_ : ∀ i, CompactSpace (K i)) (_ : ∀ i, T2Space (K i)) (p : (Σ i, K i) → X),
        IsRQuotientMap p,
      ∃ (Z : Type u) (_ : TopologicalSpace Z),
        T35Space Z ∧ IsKRSpace Z ∧ ∃ p : Z → X, IsRQuotientMap p
    ] := by
  tfae_have 1 → 2 := TopologicalSpace.isKRSpace_iff_exists_rQuotient_sigma_compact.mp
  tfae_have 2 → 3 := by
    rintro ⟨ι, K, htop, hcomp, ht2, p, hp⟩
    have : ∀ i, NormalSpace (K i) := fun _ ↦ inferInstance
    have : ∀ i, T35Space (K i) := fun _ ↦ inferInstance
    refine ⟨Σ i, K i, inferInstance, t35Space_sigma_family,
      TopologicalSpace.IsKRSpace.sigma fun _ ↦ TopologicalSpace.IsKRSpace.of_compactSpace, p, hp⟩
  tfae_have 3 → 1 := by
    rintro ⟨Z, _, _, hZ, p, hp⟩
    exact hZ.of_isRQuotientMap hp
  tfae_finish

private lemma dist_convergentSeqSpace_le_one (x y : ConvergentSeqSpace) : dist x y ≤ 1 := by
  have hx0 : 0 ≤ x.1 := by
    rcases x.2 with h | ⟨n, h⟩
    · linarith
    · rw [h]
      positivity
  have hx1 : x.1 ≤ 1 := by
    rcases x.2 with h | ⟨n, h⟩
    · linarith
    · rw [h]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hy0 : 0 ≤ y.1 := by
    rcases y.2 with h | ⟨n, h⟩
    · linarith
    · rw [h]
      positivity
  have hy1 : y.1 ≤ 1 := by
    rcases y.2 with h | ⟨n, h⟩
    · linarith
    · rw [h]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  constructor <;> linarith

@[instance_reducible]
private noncomputable def sigmaConvergentMetric (ι : Type u) :
    MetricSpace (Σ _ : ι, ConvergentSeqSpace) := by
  classical
  refine
    { dist := fun p q ↦ if p.1 = q.1 then dist p.2 q.2 else 1
      dist_self := fun p ↦ by simp
      dist_comm := fun p q ↦ by
        by_cases hpq : p.1 = q.1
        · simp only [hpq, ↓reduceIte, dist_comm]
        · have hqp : q.1 ≠ p.1 := fun h ↦ hpq h.symm
          simp only [hpq, hqp, ↓reduceIte]
      dist_triangle := fun p q r ↦ by
        by_cases hpr : p.1 = r.1
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpr))]
          by_cases hpq : p.1 = q.1
          · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpq)),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hpq.symm.trans hpr)))]
            exact dist_triangle p.2 q.2 r.2
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpq h)),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hpq (hpr.trans h.symm)))]
            linarith [dist_convergentSeqSpace_le_one p.2 r.2]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpr h))]
          by_cases hpq : p.1 = q.1
          · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpq)),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hpr (hpq.trans h)))]
            linarith [dist_nonneg (x := p.2) (y := q.2)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpq h))]
            by_cases hqr : q.1 = r.1
            · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hqr))]
              linarith [dist_nonneg (x := q.2) (y := r.2)]
            · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hqr h))]
              norm_num
      eq_of_dist_eq_zero := fun {p q} h ↦ by
        by_cases hpq : p.1 = q.1
        · simp only [hpq, ↓reduceIte] at h
          rcases p with ⟨i, x⟩
          rcases q with ⟨j, y⟩
          dsimp at hpq
          subst hpq
          exact Sigma.ext rfl (heq_of_eq (eq_of_dist_eq_zero h))
        · simp [hpq] at h }

private theorem metrizableSpace_sigma_onePointNat (ι : Type u) :
    MetrizableSpace (Σ _ : ι, OnePoint ℕ) := by
  classical
  let e : (Σ _ : ι, ConvergentSeqSpace) ≃ₜ (Σ _ : ι, OnePoint ℕ) :=
    { toFun := fun p ↦ ⟨p.1, convergentSeqSpaceHomeomorphOnePointNat p.2⟩
      invFun := fun q ↦ ⟨q.1, convergentSeqSpaceHomeomorphOnePointNat.symm q.2⟩
      left_inv := fun ⟨i, x⟩ ↦ by simp
      right_inv := fun ⟨i, x⟩ ↦ by simp
      continuous_toFun := continuous_sigma_iff.mpr fun i ↦
        continuous_sigmaMk.comp convergentSeqSpaceHomeomorphOnePointNat.continuous
      continuous_invFun := continuous_sigma_iff.mpr fun i ↦
        continuous_sigmaMk.comp convergentSeqSpaceHomeomorphOnePointNat.symm.continuous }
  let m : MetricSpace (Σ _ : ι, ConvergentSeqSpace) := sigmaConvergentMetric ι
  let t0 : TopologicalSpace (Σ _ : ι, ConvergentSeqSpace) := inferInstance
  have htop : m.toUniformSpace.toTopologicalSpace = t0 := by
    ext U
    conv_lhs => rw [@Metric.isOpen_iff _ m.toPseudoMetricSpace U]
    conv_rhs => rw [@isOpen_sigma_iff ι (fun _ ↦ ConvergentSeqSpace) (fun _ ↦ inferInstance) U]
    constructor
    · intro h i
      rw [Metric.isOpen_iff]
      intro x hxU
      obtain ⟨ε, hε, hball⟩ := h ⟨i, x⟩ hxU
      refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun y hy ↦ hball ?_⟩
      change @dist _ m.toPseudoMetricSpace.toDist ⟨i, y⟩ ⟨i, x⟩ < ε
      change (if i = i then dist y x else 1) < ε
      simp only [↓reduceIte]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _)
    · rintro h ⟨i, x⟩ hxU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (h i) x hxU
      refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun q hq ↦ ?_⟩
      change @dist _ m.toPseudoMetricSpace.toDist q ⟨i, x⟩ < min ε (1 / 2) at hq
      have hq' : (if q.1 = i then dist q.2 x else 1) < min ε (1 / 2) := hq
      by_cases hqi : q.1 = i
      · rcases q with ⟨j, y⟩
        dsimp at hqi
        subst hqi
        simp only [↓reduceIte] at hq'
        exact hball (Metric.mem_ball.mpr (lt_of_lt_of_le hq' (min_le_left _ _)))
      · simp only [hqi, ↓reduceIte] at hq'
        linarith [min_le_right ε (1 / 2 : ℝ)]
  have hmet : MetrizableSpace (Σ _ : ι, ConvergentSeqSpace) := by constructor
  exact e.symm.isEmbedding.metrizableSpace

private theorem locallyCompactSpace_sigma_onePointNat (ι : Type u) :
    LocallyCompactSpace (Σ _ : ι, OnePoint ℕ) :=
  have _ : WeaklyLocallyCompactSpace (Σ _ : ι, OnePoint ℕ) :=
    ⟨fun ⟨i, x⟩ ↦ ⟨Set.range (Sigma.mk i), Set.image_univ (f := Sigma.mk i) ▸
      isCompact_univ.image continuous_sigmaMk, isOpen_range_sigmaMk.mem_nhds ⟨x, rfl⟩⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

/-- For a topological space $X$, the following are equivalent:
(i) $X$ is an $s_{\mathbb{R}}$-space;
(ii) $X$ is an $\mathbb{R}$-quotient image of a metrizable locally compact space;
(iii) $X$ is an $\mathbb{R}$-quotient image of a Tychonoff $s_{\mathbb{R}}$-space. -/
theorem t_characterization_sR (X : Type u) [TopologicalSpace X] :
    List.TFAE [
      IsSRSpace X,
      ∃ (Z : Type u) (_ : TopologicalSpace Z),
        MetrizableSpace Z ∧ LocallyCompactSpace Z ∧ ∃ p : Z → X, IsRQuotientMap p,
      ∃ (Z : Type u) (_ : TopologicalSpace Z),
        T35Space Z ∧ IsSRSpace Z ∧ ∃ p : Z → X, IsRQuotientMap p
    ] := by
  tfae_have 1 → 2 := fun hX ↦
    let ⟨ι, p, hp⟩ := TopologicalSpace.isSRSpace_iff_exists_rQuotient_sigma_onePointNat.mp hX
    ⟨Σ _ : ι, OnePoint ℕ, inferInstance, metrizableSpace_sigma_onePointNat ι,
      locallyCompactSpace_sigma_onePointNat ι, p, hp⟩
  tfae_have 2 → 3 := by
    rintro ⟨Z, _, hmet, _, p, hp⟩
    have : MetrizableSpace Z := hmet
    have : FirstCountableTopology Z := inferInstance
    have : SequentialSpace Z := inferInstance
    refine ⟨Z, inferInstance, inferInstance,
      TopologicalSpace.IsSRSpace.of_sequentialSpace, p, hp⟩
  tfae_have 3 → 1 := fun ⟨_, _, _, hZ, _, hp⟩ ↦ hZ.of_isRQuotientMap hp
  tfae_finish

end RQuotientSection

/-! ### Noble's product theorem and Mazur's theorem on $\aleph_n$ -/

section NobleAndMazur

private theorem isSequentialCardinal_mono {μ ν : Cardinal.{u}} (hμν : μ ≤ ν)
    (hμ : IsSequentialCardinal μ) : IsSequentialCardinal ν := by
  classical
  obtain ⟨f, hf_seq, hf_ncont⟩ := hμ
  obtain ⟨ι⟩ := (Cardinal.le_def μ.out ν.out).mp
    (by simpa [Cardinal.mk_out] using hμν)
  let π : (ν.out → Bool) → (μ.out → Bool) := fun y i ↦ y (ι i)
  have hπ_cont : Continuous π := continuous_pi fun i ↦ continuous_apply (ι i)
  refine ⟨f ∘ π, fun u y huy ↦ hf_seq (hπ_cont.continuousAt.tendsto.comp huy), fun hcont ↦ ?_⟩
  let σ : (μ.out → Bool) → (ν.out → Bool) := fun x j ↦
    if h : ∃ i : μ.out, ι i = j then x (Classical.choose h) else false
  have hσ_cont : Continuous σ := by
    refine continuous_pi fun j ↦ ?_
    by_cases hj : ∃ i : μ.out, ι i = j
    · have heq : (fun x : μ.out → Bool ↦ σ x j) = fun x ↦ x (Classical.choose hj) := by
        ext x
        simp [σ, hj]
      rw [heq]
      exact continuous_apply _
    · have heq : (fun x : μ.out → Bool ↦ σ x j) = fun _ ↦ false := by
        ext x
        simp [σ, hj]
      rw [heq]
      exact continuous_const
  have hπσ : π ∘ σ = _root_.id := by
    ext x i
    have hi : ∃ i' : μ.out, ι i' = ι i := ⟨i, rfl⟩
    have hch : Classical.choose hi = i := ι.injective (Classical.choose_spec hi)
    simp [π, σ]
  have hf_cont : Continuous f := by
    have hcomp : Continuous ((f ∘ π) ∘ σ) := hcont.comp hσ_cont
    rwa [Function.comp_assoc, hπσ, Function.comp_id] at hcomp
  exact hf_ncont hf_cont

private theorem not_isSequentialCardinal_of_mk_eq {α : Type u} {κ : Cardinal.{u}}
    (hα : #α = κ) (hκ : ¬ IsSequentialCardinal κ) (f : (α → Bool) → ℝ)
    (hf : SeqContinuous f) : Continuous f := by
  by_contra hcont
  obtain ⟨e⟩ := Cardinal.eq.mp (hα.trans (Cardinal.mk_out κ).symm)
  let Φ : (κ.out → Bool) → (α → Bool) := fun x a ↦ x (e a)
  have hΦ_cont : Continuous Φ := continuous_pi fun a ↦ continuous_apply (e a)
  let Ψ : (α → Bool) → (κ.out → Bool) := fun y i ↦ y (e.symm i)
  have hΨ_cont : Continuous Ψ := continuous_pi fun i ↦ continuous_apply (e.symm i)
  have hΦΨ : Φ ∘ Ψ = _root_.id := by
    ext y a
    simp [Φ, Ψ]
  refine hκ ⟨f ∘ Φ, fun u x hux ↦ hf (hΦ_cont.continuousAt.tendsto.comp hux), fun hcomp ↦ ?_⟩
  have hf' : Continuous ((f ∘ Φ) ∘ Ψ) := hcomp.comp hΨ_cont
  rw [Function.comp_assoc, hΦΨ, Function.comp_id] at hf'
  exact hcont hf'

/-- **Proposition 2.5.**
Let $X = \prod_{\alpha \in \mathcal{A}} X_\alpha$ be a product of first-countable spaces.
If $|\mathcal{A}|$ is not a sequential cardinal, then $X$ is an $s_{\mathbb{R}}$-space. -/
theorem p_noble_fc_prod {A : Type u} {X : A → Type v} [∀ α : A, TopologicalSpace (X α)]
    [∀ α : A, FirstCountableTopology (X α)] (hA : ¬ IsSequentialCardinal #A) :
    IsSRSpace (∀ α : A, X α) := by
  classical
  rw [isSRSpace_iff]
  intro f hf_seq
  by_cases hEmpty : IsEmpty A
  · have : Subsingleton (∀ α : A, X α) := ⟨fun a b ↦ funext fun α ↦ isEmptyElim α⟩
    exact continuous_of_discreteTopology
  rw [continuous_iff_continuousAt]
  intro x₀
  choose U hU using fun α : A ↦ Filter.exists_antitone_basis (𝓝 (x₀ α))
  by_contra hnot
  rw [Metric.continuousAt_iff'] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hstep : ∀ (G : Finset A) (n : ℕ),
      ∃ (F : Finset A) (z : ∀ α : A, X α),
        ε / 2 < |f z - f x₀| ∧ (∀ α ∈ G, z α ∈ U α n) ∧ (∀ α ∉ F, z α = x₀ α) := by
    intro G n
    let V : Set (∀ α : A, X α) := {x | ∀ α ∈ G, x α ∈ U α n}
    have hV : V ∈ 𝓝 x₀ := set_pi_mem_nhds G.finite_toSet fun α _ ↦ (hU α).mem n
    obtain ⟨y, hy_far, hyV⟩ := (hbad.and_eventually hV).exists
    let φ : (A → Bool) → (∀ α : A, X α) := fun c α ↦ if c α then y α else x₀ α
    have hφ_cont : Continuous φ := by
      refine continuous_pi fun α ↦ ?_
      have : Continuous (fun b : Bool ↦ if b then y α else x₀ α) := continuous_of_discreteTopology
      exact this.comp (continuous_apply α)
    have hfφ_cont : Continuous (f ∘ φ) :=
      not_isSequentialCardinal_of_mk_eq rfl hA (f ∘ φ)
        (fun u c huc ↦ hf_seq (hφ_cont.continuousAt.tendsto.comp huc))
    have hAt := Metric.continuousAt_iff'.mp (hfφ_cont.continuousAt (x := fun _ : A ↦ true))
      (ε / 2) (half_pos hε)
    rw [nhds_pi] at hAt
    change {x | _} ∈ Filter.pi _ at hAt
    rw [Filter.mem_pi] at hAt
    obtain ⟨S, hSfin, t, htopen, hSt⟩ := hAt
    let F : Finset A := hSfin.toFinset
    let c₀ : A → Bool := fun α ↦ decide (α ∈ F)
    have hc₀ : c₀ ∈ S.pi t := by
      intro α hαS
      have hαF : α ∈ F := hSfin.mem_toFinset.mpr hαS
      have hc₀α : c₀ α = true := decide_eq_true hαF
      simpa [hc₀α] using mem_of_mem_nhds (htopen α)
    have hdist : dist ((f ∘ φ) c₀) ((f ∘ φ) fun _ : A ↦ true) < ε / 2 := hSt hc₀
    have hφ_true : φ (fun _ : A ↦ true) = y := by
      ext α
      simp [φ]
    rw [Function.comp_apply, Function.comp_apply, hφ_true, Real.dist_eq] at hdist
    refine ⟨F, φ c₀, ?_, ?_, ?_⟩
    · rw [Real.dist_eq] at hy_far
      have htri : |f y - f x₀| ≤ |f (φ c₀) - f y| + |f (φ c₀) - f x₀| := by
        rw [abs_sub_comm (f (φ c₀)) (f y)]
        exact abs_sub_le (f y) (f (φ c₀)) (f x₀)
      linarith
    · intro α hαG
      by_cases hαF : α ∈ F
      · have hc₀α : c₀ α = true := decide_eq_true hαF
        simpa [φ, hc₀α] using hyV α hαG
      · have hc₀α : c₀ α = false := decide_eq_false hαF
        simpa [φ, hc₀α] using mem_of_mem_nhds ((hU α).mem n)
    · intro α hαF
      have hc₀α : c₀ α = false := decide_eq_false hαF
      simp [φ, hc₀α]
  let seqData : ℕ → Σ (F : Finset A), ∀ α : A, X α :=
    Nat.rec ⟨(hstep ∅ 0).choose, (hstep ∅ 0).choose_spec.choose⟩ fun k prev ↦
      ⟨prev.1 ∪ (hstep prev.1 (k + 1)).choose, (hstep prev.1 (k + 1)).choose_spec.choose⟩
  have hseq_far : ∀ k : ℕ, ε / 2 < |f (seqData k).2 - f x₀|
    | 0 => (hstep ∅ 0).choose_spec.choose_spec.1
    | k + 1 => (hstep (seqData k).1 (k + 1)).choose_spec.choose_spec.1
  have hseq_mem : ∀ (k : ℕ) (α : A), α ∈ (seqData k).1 → (seqData (k + 1)).2 α ∈ U α (k + 1) :=
    fun k α hα ↦ (hstep (seqData k).1 (k + 1)).choose_spec.choose_spec.2.1 α hα
  have hseq_supp : ∀ (k : ℕ) (α : A), α ∉ (seqData k).1 → (seqData k).2 α = x₀ α
    | 0, α, hβ => (hstep ∅ 0).choose_spec.choose_spec.2.2 α hβ
    | k + 1, α, hβ => (hstep (seqData k).1 (k + 1)).choose_spec.choose_spec.2.2 α fun h ↦
        hβ (Finset.mem_union_right _ h)
  have hseq_mono : ∀ {j k : ℕ}, j ≤ k → (seqData j).1 ⊆ (seqData k).1 := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact Subset.rfl
    | succ m _ ih => exact ih.trans Finset.subset_union_left
  have htend : Tendsto (fun k : ℕ ↦ (seqData k).2) atTop (𝓝 x₀) := by
    refine tendsto_pi_nhds.mpr fun α ↦ ?_
    by_cases hex : ∃ k₀ : ℕ, α ∈ (seqData k₀).1
    · obtain ⟨k₀, hk₀⟩ := hex
      refine (hU α).toHasBasis.tendsto_right_iff.mpr fun m _ ↦ ?_
      refine eventually_atTop.mpr ⟨max (k₀ + 1) m, fun k hk ↦ ?_⟩
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_of_gt (lt_of_lt_of_le (Nat.zero_lt_succ k₀) (le_of_max_le_left hk)))
      have hαr : α ∈ (seqData r).1 :=
        hseq_mono (Nat.le_of_succ_le_succ (le_of_max_le_left hk)) hk₀
      exact (hU α).antitone (le_of_max_le_right hk) (hseq_mem r α hαr)
    · push Not at hex
      have heq : (fun k : ℕ ↦ (seqData k).2 α) = fun _ ↦ x₀ α :=
        funext fun k ↦ hseq_supp k α (hex k)
      rw [heq]
      exact tendsto_const_nhds
  have hflim : Tendsto (fun k : ℕ ↦ f (seqData k).2) atTop (𝓝 (f x₀)) := hf_seq htend
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hflim (ε / 2) (half_pos hε)
  have hk0 := hk k le_rfl
  rw [Real.dist_eq] at hk0
  linarith [hseq_far k]

private theorem exists_upper_bound_nat_of_aleph_succ {n : ℕ}
    (α : ℕ → (Cardinal.aleph.{u} (n + 1)).ord.ToType) :
    ∃ β : (Cardinal.aleph.{u} (n + 1)).ord.ToType, ∀ k : ℕ, α k ≤ β := by
  let κ := Cardinal.aleph.{u} (n + 1)
  have hreg : κ.IsRegular := by
    have heq : ((n + 1 : ℕ) : Ordinal.{u}) = (n : Ordinal.{u}) + 1 := Nat.cast_succ n
    simpa [κ, heq] using Cardinal.isRegular_aleph_add_one.{u} (n : Ordinal.{u})
  have hcof_ord : κ.ord.cof = κ := hreg.cof_ord
  have hlt_cof : Cardinal.aleph0.{u} < κ.ord.cof := by
    rw [hcof_ord]
    have hpos : (0 : Ordinal.{u}) < ((n + 1 : ℕ) : Ordinal.{u}) := by positivity
    exact Cardinal.aleph0_lt_aleph.mpr hpos
  have hcof_type : Order.cof κ.ord.ToType = κ.ord.cof := Ordinal.cof_toType κ.ord
  by_contra hall
  push Not at hall
  have hcof : IsCofinal (Set.range α) := fun b ↦ by
    obtain ⟨k, hk⟩ := hall b
    exact ⟨α k, mem_range_self k, le_of_lt hk⟩
  have hle : Order.cof κ.ord.ToType ≤ #(Set.range α) := Order.cof_le hcof
  have hrng : #(Set.range α) ≤ Cardinal.aleph0.{u} := by
    have h1 : Cardinal.lift.{0, u} #(Set.range α) ≤ Cardinal.lift.{u, 0} #ℕ :=
      Cardinal.mk_range_le_lift
    simpa using h1
  rw [hcof_type] at hle
  exact not_lt_of_ge (hle.trans hrng) hlt_cof

private theorem mk_Iic_le_aleph {n : ℕ} (α : (Cardinal.aleph.{u} (n + 1)).ord.ToType) :
    #(Set.Iic α) ≤ Cardinal.aleph.{u} n := by
  let κ := Cardinal.aleph.{u} (n + 1)
  let o : Ordinal.{u} := α.toOrd.1
  have ho_lt : o < κ.ord := α.toOrd.2
  have hsucc_lt : Order.succ o < κ.ord :=
    (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph (n + 1))).succ_lt ho_lt
  have hsucc_card : (Order.succ o).card ≤ Cardinal.aleph.{u} n := by
    have h1 : (Order.succ o).card < κ := Cardinal.lt_ord.mp hsucc_lt
    have hsucc : κ = Order.succ (Cardinal.aleph.{u} n) :=
      (Cardinal.succ_aleph (n : Ordinal.{u})).symm
    rw [hsucc, Order.lt_succ_iff] at h1
    exact h1
  have hsub : Set.Iic α ⊆ Set.Iio (Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩) := by
    intro β hβ
    have hβ' : β.toOrd ≤ α.toOrd := Ordinal.ToType.mk.symm.le_iff_le.mp hβ
    have hlt' : β.toOrd < ⟨Order.succ o, hsucc_lt⟩ :=
      Subtype.mk_lt_mk.mpr (Order.lt_succ_of_le hβ')
    have hlt'' : Ordinal.ToType.mk β.toOrd < Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩ :=
      Ordinal.ToType.mk.lt_iff_lt.mpr hlt'
    simpa [Ordinal.ToType.mk.apply_symm_apply] using hlt''
  let g : ULift.{u + 1, u} (Set.Iio (Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩)) →
      Set.Iio (Order.succ o) :=
    fun x ↦ ⟨x.down.1.toOrd.1, by
      have hx : Ordinal.ToType.mk x.down.1.toOrd <
          Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩ := by
        simpa [Ordinal.ToType.mk.apply_symm_apply] using x.down.2
      exact Subtype.mk_lt_mk.mp (Ordinal.ToType.mk.lt_iff_lt.mp hx)⟩
  have hinj : Function.Injective g := fun _ _ hab ↦
    ULift.ext (Subtype.ext (Ordinal.ToType.mk.symm.injective
      (Subtype.ext (congrArg (fun z : Set.Iio (Order.succ o) ↦ z.1) hab))))
  have h1 : #(Set.Iic α) ≤ #(Set.Iio (Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩)) :=
    Cardinal.mk_le_mk_of_subset hsub
  have h2 : #(Set.Iio (Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩)) ≤ (Order.succ o).card := by
    have hlift : #(ULift.{u + 1, u} (Set.Iio (Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩))) ≤
        #(Set.Iio (Order.succ o)) := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_uLift, Ordinal.cardinalMk_Iio, Cardinal.lift_le] at hlift
    exact hlift
  exact (h1.trans h2).trans hsucc_card

private theorem mazur_succ_step {n : ℕ} (ih : ¬ IsSequentialCardinal (Cardinal.aleph.{u} n)) :
    ¬ IsSequentialCardinal (Cardinal.aleph.{u} (n + 1)) := by
  let _ := Classical.propDecidable
  let κ := Cardinal.aleph.{u} (n + 1)
  let Ω := κ.ord.ToType
  have hΩ_mk : #Ω = κ := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  refine fun hseq ↦ ?_
  obtain ⟨f₀, hf₀_seq, hf₀_ncont⟩ := hseq
  obtain ⟨e⟩ := Cardinal.eq.mp ((Cardinal.mk_out κ).trans hΩ_mk.symm)
  let f : (Ω → Bool) → ℝ := fun u ↦ f₀ (fun i ↦ u (e i))
  have hf_seq : SeqContinuous f := by
    intro u x hux
    refine hf₀_seq (tendsto_pi_nhds.mpr fun i ↦ ?_)
    exact (tendsto_pi_nhds.mp hux) (e i)
  have hf_ncont : ¬ Continuous f := by
    intro hcont
    let ψ : (κ.out → Bool) → (Ω → Bool) := fun y a ↦ y (e.symm a)
    have hψ_cont : Continuous ψ := continuous_pi fun a ↦ continuous_apply (e.symm a)
    have hcomp : Continuous (f ∘ ψ) := hcont.comp hψ_cont
    have heq : f ∘ ψ = f₀ := by
      ext y
      simp [f, ψ]
    exact hf₀_ncont (heq ▸ hcomp)
  have hΩ_ne : Nonempty Ω := by
    have hpos : (0 : Ordinal.{u}) < κ.ord :=
      (Cardinal.isRegular_aleph_add_one.{u} (n : Ordinal.{u})).ord_pos
    exact ⟨Ordinal.ToType.mk ⟨0, hpos⟩⟩
  suffices hcont_zero : ∀ (f : (Ω → Bool) → ℝ),
      SeqContinuous f → ContinuousAt f (fun _ : Ω ↦ false) by
    let shiftBy : (Ω → Bool) → (Ω → Bool) → (Ω → Bool) := fun z₀ u β ↦ bne (u β) (z₀ β)
    have hshiftBy_cont (z₀ : Ω → Bool) : Continuous (shiftBy z₀) := continuous_pi fun β ↦
      (continuous_of_discreteTopology (α := Bool) (f := fun b ↦ bne b (z₀ β))).comp
        (continuous_apply β)
    have hshiftBy_invol (z₀ u : Ω → Bool) : shiftBy z₀ (shiftBy z₀ u) = u :=
      funext fun β ↦ by dsimp [shiftBy]; cases u β <;> cases z₀ β <;> simp
    have hshiftBy_self (z₀ : Ω → Bool) : shiftBy z₀ z₀ = fun _ : Ω ↦ false :=
      funext fun β ↦ by dsimp [shiftBy]; cases z₀ β <;> simp
    refine hf_ncont (continuous_iff_continuousAt.mpr fun x₀ ↦ ?_)
    have hc0 : ContinuousAt (f ∘ shiftBy x₀) (fun _ : Ω ↦ false) :=
      hcont_zero (f ∘ shiftBy x₀) fun u x hux ↦ hf_seq ((hshiftBy_cont x₀).seqContinuous hux)
    have hc' : ContinuousAt (f ∘ shiftBy x₀) (shiftBy x₀ x₀) := by rwa [hshiftBy_self x₀]
    have hc2 : ContinuousAt ((f ∘ shiftBy x₀) ∘ shiftBy x₀) x₀ :=
      hc'.comp ((hshiftBy_cont x₀).continuousAt (x := x₀))
    have hfeq : (f ∘ shiftBy x₀) ∘ shiftBy x₀ = f :=
      funext fun u ↦ congrArg f (hshiftBy_invol x₀ u)
    rwa [hfeq] at hc2
  clear f hf_seq hf_ncont
  intro f hf_seq
  let trunc : Ω → (Ω → Bool) → (Ω → Bool) := fun α u β ↦ if β < α then u β else false
  have htrunc_cont : ∀ α : Ω, Continuous (f ∘ trunc α) := by
    intro α
    let emb : (Set.Iic α → Bool) → (Ω → Bool) := fun y β ↦
      if h : β < α then y ⟨β, le_of_lt h⟩ else false
    have hemb_cont : Continuous emb := by
      refine continuous_pi fun β ↦ ?_
      by_cases hβ : β < α
      · have heq : (fun y : Set.Iic α → Bool ↦ emb y β) = fun y ↦ y ⟨β, le_of_lt hβ⟩ := by
          ext y
          simp [emb, hβ]
        rw [heq]
        exact continuous_apply _
      · have heq : (fun y : Set.Iic α → Bool ↦ emb y β) = fun _ ↦ false := by
          ext y
          simp [emb, hβ]
        rw [heq]
        exact continuous_const
    have hseg_nseq : ¬ IsSequentialCardinal #(Set.Iic α) := fun h ↦
      ih (isSequentialCardinal_mono (mk_Iic_le_aleph α) h)
    have hfemb_cont : Continuous (f ∘ emb) :=
      not_isSequentialCardinal_of_mk_eq rfl hseg_nseq (f ∘ emb)
        (fun u x hux ↦ hf_seq (hemb_cont.continuousAt.tendsto.comp hux))
    let proj : (Ω → Bool) → (Set.Iic α → Bool) := fun u β ↦ u β.1
    have hproj_cont : Continuous proj := continuous_pi fun β ↦ continuous_apply β.1
    have hfac : f ∘ trunc α = (f ∘ emb) ∘ proj := rfl
    rw [hfac]
    exact hfemb_cont.comp hproj_cont
  have hstab : ∀ u : Ω → Bool, ∃ α₀ : Ω, ∃ c : ℝ, ∀ α ≥ α₀, f (trunc α u) = c := by
    intro u
    by_contra hnot
    have hex_m : ∃ m : ℕ, ∀ (α : Ω) (c : ℝ),
        ∃ β ≥ α, (1 : ℝ) / ((m : ℝ) + 1) ≤ |f (trunc β u) - c| := by
      by_contra hall_m
      push Not at hall_m
      choose αm cm hαm using hall_m
      obtain ⟨αStar, hαStar⟩ := exists_upper_bound_nat_of_aleph_succ αm
      let cStar := f (trunc αStar u)
      refine hnot ⟨αStar, cStar, fun β hβ ↦ ?_⟩
      refine eq_of_abs_sub_lt_all fun ε hε ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h1 : |f (trunc β u) - cm m| < 1 / ((m : ℝ) + 1) :=
        hαm m β ((hαStar m).trans hβ)
      have h2 : |cStar - cm m| < 1 / ((m : ℝ) + 1) :=
        hαm m αStar (hαStar m)
      have h3 : 2 / ((m : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hm_pos]
        have h2e : 2 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
        nlinarith
      calc
        |f (trunc β u) - cStar| = |(f (trunc β u) - cm m) - (cStar - cm m)| := by ring_nf
        _ ≤ |f (trunc β u) - cm m| + |cStar - cm m| := abs_sub _ _
        _ < 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := add_lt_add h1 h2
        _ = 2 / ((m : ℝ) + 1) := by ring
        _ < ε := h3
    obtain ⟨m, hm⟩ := hex_m
    let ε : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hstep : ∀ α : Ω, ∃ β : Ω, α < β ∧ ε ≤ |f (trunc β u) - f (trunc α u)| := by
      intro α
      have hsucc_lt : Order.succ α.toOrd.1 < κ.ord :=
        (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph (n + 1))).succ_lt α.toOrd.2
      let α' : Ω := Ordinal.ToType.mk ⟨Order.succ α.toOrd.1, hsucc_lt⟩
      have hα' : α < α' := by
        have hlt : Ordinal.ToType.mk α.toOrd < α' :=
          Ordinal.ToType.mk.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr (Order.lt_succ α.toOrd.1))
        simpa [Ordinal.ToType.mk.apply_symm_apply] using hlt
      obtain ⟨β, hβ, hfar⟩ := hm α' (f (trunc α u))
      exact ⟨β, lt_of_lt_of_le hα' hβ, hfar⟩
    obtain ⟨α₀⟩ := hΩ_ne
    let seq : ℕ → Ω := Nat.rec α₀ fun _ prev ↦ (hstep prev).choose
    have hseq_lt : ∀ k : ℕ, seq k < seq (k + 1) := fun k ↦ (hstep (seq k)).choose_spec.1
    have hseq_far : ∀ k : ℕ, ε ≤ |f (trunc (seq (k + 1)) u) - f (trunc (seq k) u)| :=
      fun k ↦ (hstep (seq k)).choose_spec.2
    have hseq_mono : Monotone seq := monotone_nat_of_le_succ fun k ↦ le_of_lt (hseq_lt k)
    let w_lim : Ω → Bool := fun β ↦ if ∃ k : ℕ, β < seq k then u β else false
    have htend : Tendsto (fun k : ℕ ↦ trunc (seq k) u) atTop (𝓝 w_lim) := by
      refine tendsto_pi_nhds.mpr fun β ↦ ?_
      by_cases hex : ∃ k₀ : ℕ, β < seq k₀
      · obtain ⟨k₀, hk₀⟩ := hex
        have hev : ∀ᶠ k : ℕ in atTop, trunc (seq k) u β = u β :=
          eventually_atTop.mpr ⟨k₀, fun k hk ↦
            ite_eq_left_iff.mpr fun hnot ↦
              False.elim (hnot (lt_of_lt_of_le hk₀ (hseq_mono hk)))⟩
        have hval : w_lim β = u β :=
          ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨k₀, hk₀⟩)
        rw [hval]
        exact tendsto_nhds_of_eventually_eq hev
      · have hev : ∀ᶠ k : ℕ in atTop, trunc (seq k) u β = false :=
          eventually_atTop.mpr ⟨0, fun k _ ↦
            ite_eq_right_iff.mpr fun hlt ↦ False.elim (hex ⟨k, hlt⟩)⟩
        have hval : w_lim β = false := ite_eq_right_iff.mpr fun h ↦ False.elim (hex h)
        rw [hval]
        exact tendsto_nhds_of_eventually_eq hev
    have hlim := hf_seq htend
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
    have h1 := hN N le_rfl
    have h2 := hN (N + 1) (Nat.le_succ N)
    dsimp only [Function.comp_apply] at h1 h2
    rw [Real.dist_eq] at h1 h2
    have htri : |f (trunc (seq (N + 1)) u) - f (trunc (seq N) u)| ≤
        |f (trunc (seq (N + 1)) u) - f w_lim| + |f (trunc (seq N) u) - f w_lim| := by
      calc
        |f (trunc (seq (N + 1)) u) - f (trunc (seq N) u)| =
            |(f (trunc (seq (N + 1)) u) - f w_lim) - (f (trunc (seq N) u) - f w_lim)| := by
          ring_nf
        _ ≤ |f (trunc (seq (N + 1)) u) - f w_lim| + |f (trunc (seq N) u) - f w_lim| :=
          abs_sub _ _
    linarith [hseq_far N]
  let g : (Ω → Bool) → ℝ := fun u ↦ (hstab u).choose_spec.choose
  have hg_spec : ∀ (u : Ω → Bool) (α : Ω), (hstab u).choose ≤ α → f (trunc α u) = g u :=
    fun u α hα ↦ (hstab u).choose_spec.choose_spec α hα
  have hg_trunc : ∀ (α : Ω) (u : Ω → Bool), g (trunc α u) = f (trunc α u) := by
    intro α u
    let β := max α (hstab (trunc α u)).choose
    have htr : trunc β (trunc α u) = trunc α u := by
      ext γ
      by_cases hγα : γ < α
      · have hγβ : γ < β := lt_of_lt_of_le hγα (le_max_left _ _)
        simp [trunc, hγα, hγβ]
      · simp [trunc, hγα]
    rw [← hg_spec (trunc α u) β (le_max_right _ _)]
    congr 1
  have hg_seq : SeqContinuous g := by
    intro u x hux
    let αseq : ℕ → Ω := Nat.rec (hstab x).choose fun m _ ↦ (hstab (u m)).choose
    obtain ⟨αStar, hαStar⟩ := exists_upper_bound_nat_of_aleph_succ αseq
    have hgx : g x = (f ∘ trunc αStar) x :=
      (hg_spec x αStar (hαStar 0)).symm
    have hgu : ∀ m : ℕ, g (u m) = (f ∘ trunc αStar) (u m) :=
      fun m ↦ (hg_spec (u m) αStar (hαStar (m + 1))).symm
    have heq_fn : g ∘ u = (f ∘ trunc αStar) ∘ u := funext hgu
    rw [heq_fn, hgx]
    exact (htrunc_cont αStar).continuousAt.tendsto.comp hux
  let h : (Ω → Bool) → ℝ := fun u ↦ f u - g u
  have hh_seq : SeqContinuous h := fun u x hux ↦ (hf_seq hux).sub (hg_seq hux)
  have hh_trunc : ∀ (α : Ω) (u : Ω → Bool), h (trunc α u) = 0 := by
    intro α u
    dsimp [h]
    rw [hg_trunc α u, sub_self]
  let I_n := (Cardinal.aleph.{u} n).ord.ToType
  have hIn_mk : #I_n = Cardinal.aleph.{u} n := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  have hIn_ne : Nonempty I_n := by
    have hpos : (0 : Ordinal.{u}) < (Cardinal.aleph.{u} n).ord :=
      Cardinal.ord_pos.mpr (Cardinal.aleph_pos _)
    exact ⟨Ordinal.ToType.mk ⟨0, hpos⟩⟩
  have hIn_inf : Infinite I_n := by
    rw [← Cardinal.aleph0_le_mk_iff, hIn_mk]
    exact Cardinal.aleph0_le_aleph n
  have hex_surj : ∀ β : Ω, ∃ φ : I_n → Ω, Set.Iic β ⊆ Set.range φ := by
    intro β
    obtain ⟨ι⟩ := (Cardinal.le_def (Set.Iic β) I_n).mp (hIn_mk.symm ▸ mk_Iic_le_aleph β)
    let inv := Function.invFun ι
    refine ⟨fun ξ ↦ (inv ξ).1, ?_⟩
    rintro γ hγ
    refine ⟨ι ⟨γ, hγ⟩, ?_⟩
    exact congrArg Subtype.val (Function.leftInverse_invFun ι.injective ⟨γ, hγ⟩)
  choose φ hφ using hex_surj
  let M : I_n → Ω → Set Ω := fun ξ α ↦
    {β : Ω | α ≤ β ∧ φ β ξ = α ∧ ∀ ξ' : I_n, φ β ξ' = α → ξ ≤ ξ'}
  have hM_disj : ∀ {ξ₁ ξ₂ : I_n} {α : Ω}, ξ₁ ≠ ξ₂ → Disjoint (M ξ₁ α) (M ξ₂ α) := by
    intro ξ₁ ξ₂ α hne
    rw [Set.disjoint_left]
    intro β h1 h2
    exact hne (le_antisymm (h1.2.2 ξ₂ h2.2.1) (h2.2.2 ξ₁ h1.2.1))
  have hM_union : ∀ α : Ω, (⋃ ξ : I_n, M ξ α) = Set.Ici α := by
    intro α
    ext β
    simp only [mem_iUnion, mem_Ici, M, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ξ, hle, _, _⟩
      exact hle
    · intro hle
      obtain ⟨ξ₀, hξ₀⟩ := hφ β hle
      let S : Set I_n := {ξ : I_n | φ β ξ = α}
      have hSne : S.Nonempty := ⟨ξ₀, hξ₀⟩
      let ξ_min := WellFounded.min wellFounded_lt S hSne
      refine ⟨ξ_min, hle, WellFounded.min_mem wellFounded_lt S hSne, fun ξ' hξ' ↦ ?_⟩
      exact le_of_not_gt (WellFounded.not_lt_min wellFounded_lt S hξ')
  have hh_zero : ∀ u : Ω → Bool, h u = 0 := by
    intro u
    let Bad : Finset I_n → ℕ → Set Ω := fun F m ↦
      {α : Ω | (1 : ℝ) / ((m : ℝ) + 1) ≤
        |h (fun β ↦ if β < α ∨ β ∈ ⋃ ξ ∈ F, M ξ α then u β else false)|}
    have hBad_fin : ∀ (F : Finset I_n) (m : ℕ), (Bad F m).Finite := by
      intro F m
      by_contra hinf
      have hinf' : (Bad F m).Infinite := hinf
      let remSet : ∀ k : ℕ, (Fin k → Ω) → Set Ω := fun k prev ↦
        Bad F m \ ↑(Finset.univ.image prev)
      have hrem_ne : ∀ (k : ℕ) (prev : Fin k → Ω), (remSet k prev).Nonempty := fun k prev ↦
        (hinf'.sdiff (Finset.finite_toSet _)).nonempty
      let chooseNext : ∀ k : ℕ, (Fin k → Ω) → Ω := fun k prev ↦
        WellFounded.min wellFounded_lt (remSet k prev) (hrem_ne k prev)
      let αseq : ℕ → Ω := wellFounded_lt.fix fun k ih ↦ chooseNext k fun j ↦ ih j.1 j.2
      have hα_unfold : ∀ k : ℕ, αseq k = chooseNext k fun j ↦ αseq j.1 := fun k ↦
        wellFounded_lt.fix_eq _ k
      have hα_mem : ∀ k : ℕ, αseq k ∈ Bad F m := by
        intro k
        rw [hα_unfold k]
        exact (WellFounded.min_mem wellFounded_lt (remSet k _) (hrem_ne k _)).1
      have hα_strict : StrictMono αseq := by
        refine strictMono_nat_of_lt_succ fun k ↦ ?_
        have hmem_succ : αseq (k + 1) ∈ remSet (k + 1) fun j : Fin (k + 1) ↦ αseq j.1 := by
          rw [hα_unfold (k + 1)]
          exact WellFounded.min_mem wellFounded_lt (remSet (k + 1) _) (hrem_ne (k + 1) _)
        have hne : αseq (k + 1) ≠ αseq k := fun heq ↦
          hmem_succ.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨⟨k, Nat.lt_succ_self k⟩, Finset.mem_univ _, heq.symm⟩))
        have hmem_k : αseq (k + 1) ∈ remSet k fun j : Fin k ↦ αseq j.1 := by
          refine ⟨hmem_succ.1, fun hmem ↦ hmem_succ.2 ?_⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨j, _, hj⟩
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, Finset.mem_univ _, hj⟩)
        have hnot_lt : ¬ αseq (k + 1) < αseq k := by
          rw [hα_unfold k]
          exact WellFounded.not_lt_min wellFounded_lt (remSet k _) hmem_k
        exact lt_of_le_of_ne (le_of_not_gt hnot_lt) hne.symm
      obtain ⟨α_ub, hα_ub⟩ := exists_upper_bound_nat_of_aleph_succ αseq
      let o_sup : Ordinal.{u} := sSup (Set.range fun k : ℕ ↦ (αseq k).toOrd.1)
      have ho_sup_le : o_sup ≤ α_ub.toOrd.1 :=
        csSup_le (Set.range_nonempty _) (by
          rintro _ ⟨k, rfl⟩
          exact Ordinal.ToType.mk.symm.le_iff_le.mp (hα_ub k))
      let α_sup : Ω := Ordinal.ToType.mk ⟨o_sup, lt_of_le_of_lt ho_sup_le α_ub.toOrd.2⟩
      have hlt_sup : ∀ β : Ω, β < α_sup ↔ ∃ k : ℕ, β < αseq k := by
        intro β
        have h1 : β < α_sup ↔ β.toOrd.1 < o_sup := by
          conv_lhs => rw [← Ordinal.ToType.mk.apply_symm_apply β]
          exact Ordinal.ToType.mk.lt_iff_lt.trans Subtype.mk_lt_mk
        rw [h1]
        constructor
        · intro hlt
          by_contra hnot
          push Not at hnot
          have hle : o_sup ≤ β.toOrd.1 :=
            csSup_le (Set.range_nonempty _) (by
              rintro _ ⟨k, rfl⟩
              exact Subtype.mk_le_mk.mp (Ordinal.ToType.mk.symm.le_iff_le.mp (hnot k)))
          exact not_lt_of_ge hle hlt
        · rintro ⟨k, hk⟩
          have hk' : β.toOrd.1 < (αseq k).toOrd.1 :=
            Subtype.mk_lt_mk.mp (Ordinal.ToType.mk.symm.lt_iff_lt.mp hk)
          have hbdd : BddAbove (Set.range fun k : ℕ ↦ (αseq k).toOrd.1) :=
            ⟨α_ub.toOrd.1, by
              rintro _ ⟨j, rfl⟩
              exact Subtype.mk_le_mk.mp (Ordinal.ToType.mk.symm.le_iff_le.mp (hα_ub j))⟩
          exact lt_of_lt_of_le hk' (le_csSup hbdd (Set.mem_range_self k))
      let w : ℕ → (Ω → Bool) := fun k β ↦
        if β < αseq k ∨ β ∈ ⋃ ξ ∈ F, M ξ (αseq k) then u β else false
      have htend : Tendsto w atTop (𝓝 (trunc α_sup u)) := by
        refine tendsto_pi_nhds.mpr fun β ↦ ?_
        by_cases hβsup : β < α_sup
        · obtain ⟨k₀, hk₀⟩ := (hlt_sup β).mp hβsup
          have htr : trunc α_sup u β = u β := ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hβsup)
          rw [htr]
          refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩)
          exact ite_eq_left_iff.mpr fun hnot ↦
            False.elim (hnot (Or.inl (lt_of_lt_of_le hk₀ (hα_strict.monotone hk))))
        · have htr : trunc α_sup u β = false :=
            ite_eq_right_iff.mpr fun hlt ↦ False.elim (hβsup hlt)
          rw [htr]
          let Sβ : Finset Ω := F.image (φ β)
          have hpre : {k : ℕ | αseq k ∈ (Sβ : Set Ω)}.Finite :=
            Sβ.finite_toSet.preimage fun a _ b _ hab ↦ hα_strict.injective hab
          let N := sSup {k : ℕ | αseq k ∈ (Sβ : Set Ω)} + 1
          refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
          refine ite_eq_right_iff.mpr fun hor ↦ ?_
          rcases hor with hlt | hmem
          · exact False.elim (hβsup ((hlt_sup β).mpr ⟨k, hlt⟩))
          · simp only [mem_iUnion, M, Set.mem_ofPred_eq] at hmem
            obtain ⟨ξ, hξF, _, hφξ, _⟩ := hmem
            have hmemS : αseq k ∈ (Sβ : Set Ω) :=
              Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ξ, hξF, hφξ⟩)
            have hleN : k ≤ sSup {k : ℕ | αseq k ∈ (Sβ : Set Ω)} := le_csSup hpre.bddAbove hmemS
            exact False.elim (Nat.not_lt_of_ge hleN (Nat.lt_of_succ_le hk))
      have hlim := hh_seq htend
      rw [hh_trunc α_sup u] at hlim
      let ε : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
      have hε : 0 < ε := by positivity
      obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hlim ε hε
      have hk0 := hk k le_rfl
      rw [Real.dist_eq, sub_zero] at hk0
      exact not_lt_of_ge (hα_mem k) hk0
    let AllBad : Set Ω := ⋃ p : Finset I_n × ℕ, Bad p.1 p.2
    have hAllBad_card : #AllBad ≤ Cardinal.aleph.{u} n := by
      have hidx : #(Finset I_n × ℕ) = Cardinal.aleph.{u} n := by
        rw [Cardinal.mk_prod, Cardinal.mk_finset_of_infinite, hIn_mk, Cardinal.mk_denumerable]
        simp
      calc
        #AllBad ≤ Cardinal.sum fun p : Finset I_n × ℕ ↦ #(Bad p.1 p.2) :=
          Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum fun _ : Finset I_n × ℕ ↦ Cardinal.aleph.{u} n :=
          Cardinal.sum_le_sum _ _ fun p ↦
            ((hBad_fin p.1 p.2).lt_aleph0.le).trans (Cardinal.aleph0_le_aleph n)
        _ = #(Finset I_n × ℕ) * Cardinal.aleph.{u} n := by simp
        _ = Cardinal.aleph.{u} n * Cardinal.aleph.{u} n := by rw [hidx]
        _ = Cardinal.aleph.{u} n := Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph n)
    have hlt_Ω : #AllBad < #Ω := by
      rw [hΩ_mk]
      exact lt_of_le_of_lt hAllBad_card (Cardinal.aleph_lt_aleph.mpr (Order.lt_succ _))
    have hex_notMem : ∃ αStar : Ω, αStar ∉ AllBad := by
      by_contra hall
      push Not at hall
      have h_eq : AllBad = Set.univ := eq_univ_iff_forall.mpr hall
      rw [h_eq, Cardinal.mk_univ] at hlt_Ω
      exact lt_irrefl _ hlt_Ω
    obtain ⟨αStar, hαStar⟩ := hex_notMem
    have hnot_bad : ∀ (F : Finset I_n) (m : ℕ), αStar ∉ Bad F m :=
      fun F m hm ↦ hαStar (mem_iUnion.mpr ⟨(F, m), hm⟩)
    let Ψ : (I_n → Bool) → (Ω → Bool) := fun c β ↦
      if β < αStar then u β
      else if hex : ∃ ξ : I_n, β ∈ M ξ αStar then
        if c (Classical.choose hex) then u β else false
      else false
    have hΨ_cont : Continuous Ψ := by
      refine continuous_pi fun β ↦ ?_
      by_cases hβα : β < αStar
      · have heq : (fun c : I_n → Bool ↦ Ψ c β) = fun _ ↦ u β := funext fun c ↦ by simp [Ψ, hβα]
        rw [heq]
        exact continuous_const
      · by_cases hex : ∃ ξ : I_n, β ∈ M ξ αStar
        · have heq : (fun c : I_n → Bool ↦ Ψ c β) =
              fun c ↦ if c (Classical.choose hex) then u β else false :=
            funext fun c ↦ by simp [Ψ, hβα, hex]
          rw [heq]
          have hdisc : Continuous (fun b : Bool ↦ if b then u β else false) :=
            continuous_of_discreteTopology
          exact hdisc.comp (continuous_apply _)
        · have heq : (fun c : I_n → Bool ↦ Ψ c β) = fun _ ↦ false :=
            funext fun c ↦ by simp [Ψ, hβα, hex]
          rw [heq]
          exact continuous_const
    have hhΨ_cont : Continuous (h ∘ Ψ) :=
      not_isSequentialCardinal_of_mk_eq hIn_mk ih (h ∘ Ψ)
        (fun s c hsc ↦ hh_seq (hΨ_cont.continuousAt.tendsto.comp hsc))
    have hΨ_fin : ∀ F : Finset I_n,
        Ψ (fun ξ : I_n ↦ decide (ξ ∈ F)) =
          fun β : Ω ↦ if β < αStar ∨ β ∈ ⋃ ξ ∈ F, M ξ αStar then u β else false := by
      intro F
      ext β
      by_cases hβα : β < αStar
      · simp [Ψ, hβα]
      · by_cases hex : ∃ ξ : I_n, β ∈ M ξ αStar
        · have hch_mem : β ∈ M (Classical.choose hex) αStar := Classical.choose_spec hex
          by_cases hmemF : β ∈ ⋃ ξ ∈ F, M ξ αStar
          · simp only [mem_iUnion] at hmemF
            obtain ⟨ξ, hξF, hβξ⟩ := hmemF
            have hξeq : Classical.choose hex = ξ := by
              by_contra hne
              exact Set.disjoint_left.mp (hM_disj hne) hch_mem hβξ
            have hdec : decide (Classical.choose hex ∈ F) = true := decide_eq_true (hξeq ▸ hξF)
            have hmem' : β ∈ ⋃ ξ ∈ F, M ξ αStar := mem_iUnion.mpr ⟨ξ, mem_iUnion.mpr ⟨hξF, hβξ⟩⟩
            simp [Ψ, hβα, hex, hdec, hmem']
          · have hnotF : Classical.choose hex ∉ F := fun hchF ↦
              hmemF (mem_iUnion.mpr ⟨Classical.choose hex, mem_iUnion.mpr ⟨hchF, hch_mem⟩⟩)
            have hdec : decide (Classical.choose hex ∈ F) = false := decide_eq_false hnotF
            simp [Ψ, hβα, hex, hdec, hmemF]
        · have hnotF : β ∉ ⋃ ξ ∈ F, M ξ αStar := by
            simp only [mem_iUnion, not_exists]
            intro ξ _ hβξ
            exact hex ⟨ξ, hβξ⟩
          simp [Ψ, hβα, hex, hnotF]
    have hfin_zero (F : Finset I_n) : (h ∘ Ψ) (fun ξ : I_n ↦ decide (ξ ∈ F)) = 0 := by
      rw [Function.comp_apply, hΨ_fin F]
      refine eq_of_abs_sub_lt_all fun ε hε ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hnb := hnot_bad F m
      simp only [Bad, Set.mem_ofPred_eq, not_le, sub_zero] at hnb ⊢
      have h1e : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
      exact hnb.trans ((div_lt_iff₀ hm_pos).mpr (by nlinarith))
    have hΨ_true : Ψ (fun _ : I_n ↦ true) = u := by
      ext β
      by_cases hβα : β < αStar
      · simp [Ψ, hβα]
      · have hex : ∃ ξ : I_n, β ∈ M ξ αStar :=
          mem_iUnion.mp ((hM_union αStar).symm ▸ le_of_not_gt hβα)
        simp [Ψ, hβα, hex]
    rw [← hΨ_true]
    refine eq_of_abs_sub_lt_all fun ε hε ↦ ?_
    change |(h ∘ Ψ) (fun _ : I_n ↦ true) - 0| < ε
    rw [sub_zero]
    have hAt := Metric.continuousAt_iff'.mp (hhΨ_cont.continuousAt (x := fun _ : I_n ↦ true)) ε hε
    rw [nhds_pi] at hAt
    change {x | _} ∈ Filter.pi _ at hAt
    rw [Filter.mem_pi] at hAt
    obtain ⟨S, hSfin, t, htopen, hSt⟩ := hAt
    let F : Finset I_n := hSfin.toFinset
    let cF : I_n → Bool := fun ξ ↦ decide (ξ ∈ F)
    have hcF : cF ∈ S.pi t := fun ξ hξS ↦ by
      have hcFξ : cF ξ = true := decide_eq_true (hSfin.mem_toFinset.mpr hξS)
      simpa [hcFξ] using mem_of_mem_nhds (htopen ξ)
    have hdist : dist ((h ∘ Ψ) cF) ((h ∘ Ψ) fun _ : I_n ↦ true) < ε := hSt hcF
    rwa [Real.dist_eq, hfin_zero F, zero_sub, abs_neg] at hdist
  have hfg : f = g := funext fun u ↦ sub_eq_zero.mp (hh_zero u)
  by_contra hnot'
  rw [Metric.continuousAt_iff'] at hnot'
  push Not at hnot'
  obtain ⟨ε, hε, hbad⟩ := hnot'
  let x₀ : Ω → Bool := fun _ ↦ false
  have hstep : ∀ G : Finset Ω,
      ∃ (F : Finset Ω) (z : Ω → Bool),
        ε / 2 < |f z - f x₀| ∧
          (∀ β ∈ G, z β = x₀ β) ∧ (∀ β ∉ F, z β = x₀ β) := by
    intro G
    let V : Set (Ω → Bool) := (G : Set Ω).pi fun β ↦ {x₀ β}
    have hV : V ∈ 𝓝 x₀ := set_pi_mem_nhds G.finite_toSet
      fun β _ ↦ (isOpen_discrete ({x₀ β} : Set Bool)).mem_nhds rfl
    obtain ⟨y, hy_far, hyV⟩ := (hbad.and_eventually hV).exists
    let αStar := max (hstab y).choose (hstab x₀).choose
    have hfy : f y = f (trunc αStar y) :=
      (congrFun hfg y).trans (hg_spec y αStar (le_max_left _ _)).symm
    have hAt := Metric.continuousAt_iff'.mp ((htrunc_cont αStar).continuousAt (x := y))
      (ε / 2) (half_pos hε)
    rw [nhds_pi] at hAt
    change {x | _} ∈ Filter.pi _ at hAt
    rw [Filter.mem_pi] at hAt
    obtain ⟨S, hSfin, t, htopen, hSt⟩ := hAt
    let F : Finset Ω := hSfin.toFinset
    let w : Ω → Bool := fun β ↦ if β ∈ F then y β else false
    have hw : w ∈ S.pi t := by
      intro β hβS
      have hwβ : w β = y β :=
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hSfin.mem_toFinset.mpr hβS))
      simpa [hwβ] using mem_of_mem_nhds (htopen β)
    have hdist : dist (f (trunc αStar w)) (f (trunc αStar y)) < ε / 2 := hSt hw
    rw [← hfy, Real.dist_eq] at hdist
    let z : Ω → Bool := trunc αStar w
    refine ⟨F, z, ?_, ?_, ?_⟩
    · rw [Real.dist_eq] at hy_far
      change ε ≤ |f y - f x₀| at hy_far
      have htri : |f y - f x₀| ≤ |f z - f y| + |f z - f x₀| := by
        rw [abs_sub_comm (f z) (f y)]
        exact abs_sub_le (f y) (f z) (f x₀)
      linarith
    · intro β hβG
      have hyβ : y β = x₀ β := hyV β hβG
      by_cases hβα : β < αStar
      · by_cases hβF : β ∈ F <;> simp [z, trunc, w, x₀, hβα, hβF, hyβ]
      · simp [z, trunc, x₀, hβα]
    · intro β hβF
      by_cases hβα : β < αStar <;> simp [z, trunc, w, x₀, hβα, hβF]
  let seqData : ℕ → Σ (F : Finset Ω), (Ω → Bool) :=
    Nat.rec ⟨(hstep ∅).choose, (hstep ∅).choose_spec.choose⟩ fun _ prev ↦
      ⟨prev.1 ∪ (hstep prev.1).choose, (hstep prev.1).choose_spec.choose⟩
  have hseq_far : ∀ k : ℕ, ε / 2 < |f (seqData k).2 - f x₀|
    | 0 => (hstep ∅).choose_spec.choose_spec.1
    | k + 1 => (hstep (seqData k).1).choose_spec.choose_spec.1
  have hseq_mem : ∀ (k : ℕ) (β : Ω), β ∈ (seqData k).1 → (seqData (k + 1)).2 β = x₀ β :=
    fun k β hβ ↦ (hstep (seqData k).1).choose_spec.choose_spec.2.1 β hβ
  have hseq_supp : ∀ (k : ℕ) (β : Ω), β ∉ (seqData k).1 → (seqData k).2 β = x₀ β
    | 0, β, hβ => (hstep ∅).choose_spec.choose_spec.2.2 β hβ
    | k + 1, β, hβ => (hstep (seqData k).1).choose_spec.choose_spec.2.2 β fun h ↦
        hβ (Finset.mem_union_right _ h)
  have hseq_mono : ∀ {j k : ℕ}, j ≤ k → (seqData j).1 ⊆ (seqData k).1 := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact Subset.rfl
    | succ m _ ih => exact ih.trans Finset.subset_union_left
  have htend : Tendsto (fun k : ℕ ↦ (seqData k).2) atTop (𝓝 x₀) := by
    refine tendsto_pi_nhds.mpr fun β ↦ ?_
    by_cases hex : ∃ k₀ : ℕ, β ∈ (seqData k₀).1
    · obtain ⟨k₀, hk₀⟩ := hex
      have hev : ∀ᶠ k : ℕ in atTop, (seqData k).2 β = x₀ β := by
        refine eventually_atTop.mpr ⟨k₀ + 1, fun k hk ↦ ?_⟩
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
          (Nat.ne_of_gt (lt_of_lt_of_le (Nat.zero_lt_succ k₀) hk))
        exact hseq_mem r β (hseq_mono (Nat.le_of_succ_le_succ hk) hk₀)
      exact tendsto_nhds_of_eventually_eq hev
    · push Not at hex
      rw [show (fun k : ℕ ↦ (seqData k).2 β) = fun _ ↦ x₀ β from
        funext fun k ↦ hseq_supp k β (hex k)]
      exact tendsto_const_nhds
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp (hf_seq htend) (ε / 2) (half_pos hε)
  have hk0 : |f (seqData k).2 - f x₀| < ε / 2 := Real.dist_eq _ _ ▸ hk k le_rfl
  linarith [hseq_far k]

/-- **Mazur's theorem on $\aleph_n$.** For every natural number $n \in \mathbb{N}$, the cardinal
$\aleph_n$ is not a sequential cardinal. -/
theorem not_isSequentialCardinal_aleph_nat (n : ℕ) :
    ¬ IsSequentialCardinal (Cardinal.aleph.{u} n) := by
  induction n with
  | zero =>
    intro ⟨f, hf_seq, hf_ncont⟩
    let α0 := (Cardinal.aleph.{u} 0).out
    let _ := Classical.decEq α0
    have hcount : Countable α0 := by
      rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_out, Cardinal.aleph_zero]
    have hne : Nonempty α0 := Cardinal.mk_ne_zero_iff.mp
      (by rw [Cardinal.mk_out, Cardinal.aleph_zero]; exact Cardinal.aleph0_ne_zero)
    obtain ⟨enum, henum⟩ := @exists_surjective_nat α0 hne hcount
    refine hf_ncont (continuous_iff_continuousAt.mpr fun x₀ ↦ ?_)
    by_contra hnot
    rw [Metric.continuousAt_iff'] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    have hstep : ∀ k : ℕ, ∃ y : α0 → Bool,
        ε ≤ dist (f y) (f x₀) ∧ ∀ j ≤ k, y (enum j) = x₀ (enum j) := by
      intro k
      let S_k : Finset α0 := (Finset.range (k + 1)).image enum
      let V : Set (α0 → Bool) := (S_k : Set α0).pi fun a ↦ {x₀ a}
      have hV : V ∈ 𝓝 x₀ := set_pi_mem_nhds S_k.finite_toSet
        fun a _ ↦ (isOpen_discrete ({x₀ a} : Set Bool)).mem_nhds rfl
      obtain ⟨y, hy_far, hyV⟩ := (hbad.and_eventually hV).exists
      refine ⟨y, hy_far, fun j hj ↦ hyV (enum j) ?_⟩
      exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩)
    let y : ℕ → α0 → Bool := fun k ↦ (hstep k).choose
    have htend : Tendsto y atTop (𝓝 x₀) := tendsto_pi_nhds.mpr fun a ↦ by
      obtain ⟨m, rfl⟩ := henum a
      exact tendsto_nhds_of_eventually_eq
        (eventually_atTop.mpr ⟨m, fun k hk ↦ (hstep k).choose_spec.2 m hk⟩)
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp (hf_seq htend) ε hε
    have hk0 : dist (f (y k)) (f x₀) < ε := hk k le_rfl
    linarith [hk0, (hstep k).choose_spec.1]
  | succ n ih => exact mazur_succ_step ih

/-- The space `FirstUncountableOrdinal` ($\omega_1$ with the order topology) is first-countable. -/
theorem firstCountableTopology_firstUncountableOrdinal :
    FirstCountableTopology FirstUncountableOrdinal := by
  refine ⟨fun x ↦ ?_⟩
  by_cases hx0 : x.1 = 0
  · have hopen : IsOpen ({x} : Set FirstUncountableOrdinal) := by
      have h1 : (1 : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
        rw [Cardinal.lt_ord, Ordinal.card_one]
        exact (Cardinal.natCast_lt_aleph0 (n := 1)).trans (by simp)
      have heq : ({x} : Set FirstUncountableOrdinal) =
          Set.Iio (⟨1, h1⟩ : FirstUncountableOrdinal) := by
        ext y
        simp only [mem_singleton_iff, mem_Iio, Subtype.ext_iff, hx0]
        change y.1 = 0 ↔ y.1 < 1
        refine ⟨fun h ↦ h ▸ zero_lt_one, fun hlt ↦ ?_⟩
        by_contra hne
        have hsucc0 : Order.succ (0 : Ordinal.{0}) = 1 := by simp
        conv_rhs at hlt => rw [← hsucc0]
        exact hne (nonpos_iff_eq_zero.mp (Order.lt_succ_iff.mp hlt))
      rw [heq]
      exact isOpen_Iio
    rw [(isOpen_singleton_iff_nhds_eq_pure x).mp hopen]
    infer_instance
  · have hpos : (0 : Ordinal.{0}) < x.1 := pos_iff_ne_zero.mpr hx0
    have hbasis := SuccOrder.hasBasis_nhds_Ioc_of_exists_lt
      (⟨⟨0, lt_trans hpos x.2⟩, hpos⟩ : ∃ l : FirstUncountableOrdinal, l < x)
    have hsucc : Order.succ x.1 < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
      (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt x.2
    have hcard : (Order.succ x.1).card ≤ Cardinal.aleph0 :=
      Order.lt_succ_iff.mp (by simpa [Cardinal.succ_aleph0] using Cardinal.lt_ord.mp hsucc)
    have hcount : Countable {l : FirstUncountableOrdinal | l < x} := by
      rw [← Cardinal.mk_le_aleph0_iff]
      let g : {l : FirstUncountableOrdinal | l < x} → Set.Iio (Order.succ x.1) :=
        fun l ↦ ⟨l.1.1, lt_trans l.2 (Order.lt_succ x.1)⟩
      calc
        #{l : FirstUncountableOrdinal | l < x} ≤ #(Set.Iio (Order.succ x.1)) :=
          Cardinal.mk_le_of_injective (f := g) fun _ _ hab ↦
            Subtype.ext (Subtype.ext (congrArg (fun z : Set.Iio (Order.succ x.1) ↦ z.1) hab))
        _ = Cardinal.lift.{1, 0} (Order.succ x.1).card := Ordinal.cardinalMk_Iio _
        _ ≤ Cardinal.lift.{1, 0} Cardinal.aleph0 := Cardinal.lift_le.mpr hcard
        _ = Cardinal.aleph0 := Cardinal.lift_aleph0
    exact Filter.HasCountableBasis.isCountablyGenerated ⟨hbasis, hcount⟩

/-- For every $n \in \mathbb{N}$, the product $\mathbb{R}^{\aleph_n}$ is an
$s_{\mathbb{R}}$-space. -/
theorem isSRSpace_pi_real_aleph_nat (n : ℕ) : IsSRSpace ((Cardinal.aleph.{u} n).out → ℝ) :=
  p_noble_fc_prod (by rw [Cardinal.mk_out]; exact not_isSequentialCardinal_aleph_nat n)

/-- For every $n \in \mathbb{N}$, the product $\omega_1^{\aleph_n}$ is an
$s_{\mathbb{R}}$-space. -/
theorem isSRSpace_pi_omega1_aleph_nat (n : ℕ) :
    IsSRSpace ((Cardinal.aleph.{u} n).out → FirstUncountableOrdinal) :=
  @p_noble_fc_prod _ (fun _ ↦ FirstUncountableOrdinal) _
    (fun _ ↦ firstCountableTopology_firstUncountableOrdinal)
    (by rw [Cardinal.mk_out]; exact not_isSequentialCardinal_aleph_nat n)
end NobleAndMazur
end Papers.arxiv_2507_09670
