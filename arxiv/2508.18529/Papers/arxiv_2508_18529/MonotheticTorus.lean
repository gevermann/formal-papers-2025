module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignon Oussa, "Translation--Modulation
   Identities, Ergodic Log-Products and a Conditional Obstruction for Schwartz Functions",
   arXiv:2508.18529, https://arxiv.org/abs/2508.18529. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.Group.Subgroup

import PaperLib.Analysis.ErgodicDualityPrinciple.MeasureDuality
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Compact Monothetic Torus Subgroup, Haar Measure, and Unique Ergodicity

This module develops the compact abelian subgroup dynamics on $(S^1)^n$ (`Fin n → Circle`)
underlying the compact rotation model for translation--modulation identities, using the canonical
closed cyclic subgroup `TauCeti.closedZpowers u` ($H = \overline{\langle u \rangle}$) and its
normalized Haar probability measure `TauCeti.haarProb (TauCeti.closedZpowers u)`:

1. **Forward and inverse rotations**: `monotheticRotation` and `monotheticInvRotation` act on
   `TauCeti.closedZpowers u` by left multiplication by `⟨u, TauCeti.mem_closedZpowers u⟩` and its
   inverse, preserving `TauCeti.haarProb (TauCeti.closedZpowers u)`.
2. **Minimality, strict ergodicity, and uniform Birkhoff convergence**: combining
   `TauCeti.topologicallyGenerates_closedZpowers` with Mathlib's `denseRange_zpow_iff_pow` shows
   that `monotheticRotation u` and `monotheticInvRotation u` are minimal, uniquely ergodic, and
   strictly ergodic with unique invariant probability measure
   `TauCeti.haarProb (TauCeti.closedZpowers u)` and uniform Birkhoff convergence for continuous
   real-valued observables.

## Main declarations

* `Papers.«arxiv-2508.18529».monotheticRotation`,
  `Papers.«arxiv-2508.18529».monotheticInvRotation`: forward and inverse rotations on
  `TauCeti.closedZpowers u`, with `continuous_*` and `measurePreserving_*` lemmas.
* `Papers.«arxiv-2508.18529».isMinimalSubset_monotheticRotation`,
  `Papers.«arxiv-2508.18529».isUniquelyErgodic_monotheticRotation`,
  `Papers.«arxiv-2508.18529».uniqueErgodicMeasure_monotheticRotation`,
  `Papers.«arxiv-2508.18529».isStrictlyErgodic_monotheticRotation`,
  `Papers.«arxiv-2508.18529».ergodic_monotheticRotation`,
  `Papers.«arxiv-2508.18529».isMinimalSubset_monotheticInvRotation`,
  `Papers.«arxiv-2508.18529».isUniquelyErgodic_monotheticInvRotation`,
  `Papers.«arxiv-2508.18529».uniqueErgodicMeasure_monotheticInvRotation`,
  `Papers.«arxiv-2508.18529».isStrictlyErgodic_monotheticInvRotation`,
  `Papers.«arxiv-2508.18529».ergodic_monotheticInvRotation`,
  `Papers.«arxiv-2508.18529».tendstoUniformly_birkhoffAverage_monotheticRotation`,
  `Papers.«arxiv-2508.18529».tendstoUniformly_birkhoffAverage_monotheticInvRotation`:
  minimality, unique/strict ergodicity, and uniform Birkhoff convergence.

## Source correspondence

* `hrt.tex` (`arXiv:2508.18529`, 2025-12-13 revision, Section 2):
  - Compact subgroup $H = \overline{\langle u \rangle} \subseteq (S^1)^n$, Haar probability $\mu$,
    and rotation $T(h) = u h$ (lines 128--149): `TauCeti.closedZpowers`, `TauCeti.haarProb`,
    `monotheticRotation`, `monotheticInvRotation`, `isMinimalSubset_monotheticRotation`,
    `isUniquelyErgodic_monotheticRotation`, `uniqueErgodicMeasure_monotheticRotation`,
    `isStrictlyErgodic_monotheticRotation`, `tendstoUniformly_birkhoffAverage_monotheticRotation`.
-/

@[expose] public section
noncomputable section

open Filter Set Function MeasureTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2508_18529

/-! ### Forward and inverse rotations on `TauCeti.closedZpowers u` -/

section MonotheticRotations

private example {n : ℕ} (u : Fin n → Circle) :
    CompactSpace (TauCeti.closedZpowers u) ∧
      Nonempty (CommGroup (TauCeti.closedZpowers u)) ∧
      IsTopologicalGroup (TauCeti.closedZpowers u) ∧
      Nonempty (MetricSpace (TauCeti.closedZpowers u)) ∧
      SecondCountableTopology (TauCeti.closedZpowers u) ∧
      BorelSpace (TauCeti.closedZpowers u) ∧
      PolishSpace (TauCeti.closedZpowers u) ∧
      IsProbabilityMeasure (TauCeti.haarProb (TauCeti.closedZpowers u)) ∧
      (TauCeti.haarProb (TauCeti.closedZpowers u)).IsHaarMeasure ∧
      (TauCeti.haarProb (TauCeti.closedZpowers u)).IsOpenPosMeasure ∧
      (TauCeti.haarProb (TauCeti.closedZpowers u)).IsMulRightInvariant ∧
      (TauCeti.haarProb (TauCeti.closedZpowers u)).IsInvInvariant :=
  ⟨inferInstance, ⟨inferInstance⟩, inferInstance, ⟨inferInstance⟩, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Forward left rotation $T(h) = u h$ on `TauCeti.closedZpowers u`. -/
def monotheticRotation {n : ℕ} (u : Fin n → Circle) (h : TauCeti.closedZpowers u) :
    TauCeti.closedZpowers u :=
  ⟨u, TauCeti.mem_closedZpowers u⟩ * h

/-- Definitional formula for `monotheticRotation`. -/
lemma monotheticRotation_def {n : ℕ} (u : Fin n → Circle) :
    monotheticRotation u = fun h ↦ ⟨u, TauCeti.mem_closedZpowers u⟩ * h :=
  rfl

/-- Evaluation of `monotheticRotation u` at $h \in \overline{\langle u \rangle}$. -/
@[simp, grind =]
lemma monotheticRotation_apply {n : ℕ} (u : Fin n → Circle) (h : TauCeti.closedZpowers u) :
    monotheticRotation u h = ⟨u, TauCeti.mem_closedZpowers u⟩ * h :=
  rfl

/-- The $k$-th iterate of `monotheticRotation u` multiplies on the left by
`(⟨u, TauCeti.mem_closedZpowers u⟩ : TauCeti.closedZpowers u) ^ k`. -/
@[simp, grind =]
lemma monotheticRotation_iterate_apply {n : ℕ} (u : Fin n → Circle) (k : ℕ)
    (h : TauCeti.closedZpowers u) :
    (monotheticRotation u)^[k] h =
      (⟨u, TauCeti.mem_closedZpowers u⟩ : TauCeti.closedZpowers u) ^ k * h := by
  induction k generalizing h with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, monotheticRotation_apply, ← mul_assoc, ← pow_succ]

/-- Continuity of `monotheticRotation u`. -/
@[fun_prop]
theorem continuous_monotheticRotation {n : ℕ} (u : Fin n → Circle) :
    Continuous (monotheticRotation u) :=
  continuous_const.mul continuous_id

/-- `monotheticRotation u` preserves `TauCeti.haarProb (TauCeti.closedZpowers u)`. -/
theorem measurePreserving_monotheticRotation {n : ℕ} (u : Fin n → Circle) :
    MeasurePreserving (monotheticRotation u) (TauCeti.haarProb (TauCeti.closedZpowers u))
      (TauCeti.haarProb (TauCeti.closedZpowers u)) :=
  measurePreserving_mul_left (TauCeti.haarProb (TauCeti.closedZpowers u))
    ⟨u, TauCeti.mem_closedZpowers u⟩

/-- Inverse left rotation $T^{-1}(h) = u^{-1} h$ on `TauCeti.closedZpowers u`. -/
def monotheticInvRotation {n : ℕ} (u : Fin n → Circle) (h : TauCeti.closedZpowers u) :
    TauCeti.closedZpowers u :=
  (⟨u, TauCeti.mem_closedZpowers u⟩ : TauCeti.closedZpowers u)⁻¹ * h

/-- Definitional formula for `monotheticInvRotation`. -/
lemma monotheticInvRotation_def {n : ℕ} (u : Fin n → Circle) :
    monotheticInvRotation u =
      fun h ↦ (⟨u, TauCeti.mem_closedZpowers u⟩ : TauCeti.closedZpowers u)⁻¹ * h :=
  rfl

/-- Evaluation of `monotheticInvRotation u` at $h \in \overline{\langle u \rangle}$. -/
@[simp, grind =]
lemma monotheticInvRotation_apply {n : ℕ} (u : Fin n → Circle) (h : TauCeti.closedZpowers u) :
    monotheticInvRotation u h =
      (⟨u, TauCeti.mem_closedZpowers u⟩ : TauCeti.closedZpowers u)⁻¹ * h :=
  rfl

/-- The $k$-th iterate of `monotheticInvRotation u` multiplies on the left by
`((⟨u, TauCeti.mem_closedZpowers u⟩ : TauCeti.closedZpowers u) ^ k)⁻¹`. -/
@[simp, grind =]
lemma monotheticInvRotation_iterate_apply {n : ℕ} (u : Fin n → Circle) (k : ℕ)
    (h : TauCeti.closedZpowers u) :
    (monotheticInvRotation u)^[k] h =
      ((⟨u, TauCeti.mem_closedZpowers u⟩ : TauCeti.closedZpowers u) ^ k)⁻¹ * h := by
  induction k generalizing h with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, monotheticInvRotation_apply, ← mul_assoc, ← inv_pow,
      ← pow_succ, inv_pow]

/-- Continuity of `monotheticInvRotation u`. -/
@[fun_prop]
theorem continuous_monotheticInvRotation {n : ℕ} (u : Fin n → Circle) :
    Continuous (monotheticInvRotation u) :=
  continuous_const.mul continuous_id

/-- `monotheticInvRotation u` preserves `TauCeti.haarProb (TauCeti.closedZpowers u)`. -/
theorem measurePreserving_monotheticInvRotation {n : ℕ} (u : Fin n → Circle) :
    MeasurePreserving (monotheticInvRotation u) (TauCeti.haarProb (TauCeti.closedZpowers u))
      (TauCeti.haarProb (TauCeti.closedZpowers u)) :=
  measurePreserving_mul_left (TauCeti.haarProb (TauCeti.closedZpowers u))
    (⟨u, TauCeti.mem_closedZpowers u⟩ : TauCeti.closedZpowers u)⁻¹

end MonotheticRotations

/-! ### Orbit density, minimality, strict ergodicity, and uniform Birkhoff convergence -/

section Dynamics

private lemma denseRange_zpow_closedZpowers {n : ℕ} (u : Fin n → Circle) :
    DenseRange (fun m : ℤ ↦ (⟨u, TauCeti.mem_closedZpowers u⟩ : TauCeti.closedZpowers u) ^ m) := by
  simpa [DenseRange, Subgroup.coe_zpowers] using
    Subgroup.dense_iff_topologicalClosure_eq_top.mpr
      (TauCeti.topologicallyGenerates_closedZpowers u)

private lemma denseRange_zpow_inv_closedZpowers {n : ℕ} (u : Fin n → Circle) :
    DenseRange
      (fun m : ℤ ↦ (⟨u, TauCeti.mem_closedZpowers u⟩ : TauCeti.closedZpowers u)⁻¹ ^ m) := by
  have heq :
      (fun m : ℤ ↦ (⟨u, TauCeti.mem_closedZpowers u⟩ : TauCeti.closedZpowers u)⁻¹ ^ m) =
        (fun m : ℤ ↦ (⟨u, TauCeti.mem_closedZpowers u⟩ : TauCeti.closedZpowers u) ^ m) ∘
          Equiv.neg ℤ := by
    ext m
    simp [zpow_neg]
  rw [heq]
  exact (denseRange_zpow_closedZpowers u).comp (Equiv.neg ℤ).surjective.denseRange continuous_bot

private lemma isMinimalSubset_mul_left_of_denseRange_zpow {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {g : G}
    (hd : DenseRange (fun m : ℤ ↦ g ^ m)) :
    Dynamics.IsMinimalSubset (g * ·) (Set.univ : Set G) := by
  have hcont : Continuous (g * · : G → G) := continuous_const.mul continuous_id
  rw [Dynamics.isMinimalSubset_univ_iff hcont]
  refine ⟨⟨1⟩, fun x ↦ ?_⟩
  have hiter : (fun k : ℕ ↦ (g * ·)^[k] x) = (Homeomorph.mulRight x) ∘ (fun k : ℕ ↦ g ^ k) := by
    ext k
    change (g * ·)^[k] x = g ^ k * x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, ← mul_assoc, ← pow_succ']
  rw [hiter]
  exact ((Homeomorph.mulRight x).surjective.denseRange.comp
    (denseRange_zpow_iff_pow.mp hd) (Homeomorph.mulRight x).continuous)

private lemma eq_haarProb_of_measurePreserving_mul_left {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {g : G} (hd : DenseRange (fun m : ℤ ↦ g ^ m))
    {ν : Measure G} (hmp : MeasurePreserving (g * ·) ν ν) [IsProbabilityMeasure ν] :
    ν = TauCeti.haarProb G := by
  have hmp_inv : MeasurePreserving (g⁻¹ * ·) ν ν :=
    hmp.symm (Homeomorph.mulLeft g).toMeasurableEquiv
  have hmp_zpow : ∀ m : ℤ, MeasurePreserving (g ^ m * ·) ν ν := fun m ↦ by
    induction m with
    | zero =>
      convert MeasurePreserving.id ν
      simp
    | succ k ih =>
      have hcomp : (g ^ ((k : ℤ) + 1) * ·) = (g * ·) ∘ (g ^ (k : ℤ) * ·) := by
        ext x
        rw [Function.comp_apply, ← mul_assoc, ← zpow_one_add, add_comm]
      exact hcomp ▸ hmp.comp ih
    | pred k ih =>
      have hcomp : (g ^ (-(k : ℤ) - 1) * ·) = (g⁻¹ * ·) ∘ (g ^ (-(k : ℤ)) * ·) := by
        ext x
        rw [Function.comp_apply, ← mul_assoc, ← zpow_neg_one, ← zpow_add,
          show (-1 : ℤ) + -(k : ℤ) = -(k : ℤ) - 1 by omega]
      exact hcomp ▸ hmp_inv.comp ih
  have hcont_int : ∀ f : C(G, ℝ), Continuous (fun x : G ↦ ∫ y, f (x * y) ∂ν) := fun f ↦ by
    have hcont2 : Continuous (fun p : G × G ↦ f (p.1 * p.2)) :=
      f.continuous.comp continuous_mul
    have hc := continuousOn_integral_of_compact_support (k := Set.univ) isCompact_univ
      (s := Set.univ) (μ := ν) (f := fun x y ↦ f (x * y))
      hcont2.continuousOn (fun _ _ _ hy ↦ False.elim (hy trivial))
    rwa [continuousOn_univ] at hc
  have hint_eq : ∀ (x : G) (f : C(G, ℝ)), ∫ y, f (x * y) ∂ν = ∫ y, f y ∂ν := fun x f ↦ by
    have hfun : (fun z : G ↦ ∫ y, f (z * y) ∂ν) = fun _ ↦ ∫ y, f y ∂ν :=
      hd.equalizer (hcont_int f) continuous_const <| funext fun m ↦ by
        calc
          ∫ y, f (g ^ m * y) ∂ν = ∫ y, f y ∂(ν.map (g ^ m * ·)) :=
            (integral_map (measurable_const_mul _).aemeasurable
              f.continuous.aestronglyMeasurable).symm
          _ = ∫ y, f y ∂ν := by rw [(hmp_zpow m).map_eq]
    exact congr_fun hfun x
  have hleft : ν.IsMulLeftInvariant := ⟨fun x ↦ by
    have : (ν.map (x * ·)).Regular := Measure.Regular.map (Homeomorph.mulLeft x)
    refine eq_of_regular_forall_integral_continuousMap_eq fun f ↦ ?_
    rw [integral_map (measurable_const_mul x).aemeasurable f.continuous.aestronglyMeasurable]
    exact hint_eq x f⟩
  let μ₀ : Measure G := TauCeti.haarProb G
  have hsmul : ν = Measure.haarScalarFactor ν μ₀ • μ₀ :=
    Measure.isMulLeftInvariant_eq_smul ν μ₀
  have h1 : (Measure.haarScalarFactor ν μ₀ : ℝ≥0∞) = 1 := by
    have huniv := congr_arg (fun ρ : Measure G ↦ ρ Set.univ) hsmul
    simpa [μ₀] using huniv.symm
  calc
    ν = (Measure.haarScalarFactor ν μ₀ : ℝ≥0∞) • μ₀ := by rwa [ENNReal.smul_def] at hsmul
    _ = μ₀ := by rw [h1, one_smul]

private lemma isUniquelyErgodic_mul_left_of_denseRange_zpow {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {g : G}
    (hd : DenseRange (fun m : ℤ ↦ g ^ m)) :
    IsUniquelyErgodic (g * · : G → G) := by
  rw [isUniquelyErgodic_iff]
  refine ⟨TauCeti.haarProb G, ⟨measurePreserving_mul_left (TauCeti.haarProb G) g, inferInstance⟩,
    ?_⟩
  rintro ν ⟨hν_mp, hν_prob⟩
  have : IsProbabilityMeasure ν := hν_prob
  exact eq_haarProb_of_measurePreserving_mul_left hd hν_mp

/-- Forward rotation `monotheticRotation u` is minimal on `TauCeti.closedZpowers u`. -/
theorem isMinimalSubset_monotheticRotation {n : ℕ} (u : Fin n → Circle) :
    Dynamics.IsMinimalSubset (monotheticRotation u) Set.univ :=
  isMinimalSubset_mul_left_of_denseRange_zpow (denseRange_zpow_closedZpowers u)

/-- Inverse rotation `monotheticInvRotation u` is minimal on `TauCeti.closedZpowers u`. -/
theorem isMinimalSubset_monotheticInvRotation {n : ℕ} (u : Fin n → Circle) :
    Dynamics.IsMinimalSubset (monotheticInvRotation u) Set.univ :=
  isMinimalSubset_mul_left_of_denseRange_zpow (denseRange_zpow_inv_closedZpowers u)

/-- Forward rotation `monotheticRotation u` on `TauCeti.closedZpowers u` is uniquely ergodic. -/
theorem isUniquelyErgodic_monotheticRotation {n : ℕ} (u : Fin n → Circle) :
    IsUniquelyErgodic (monotheticRotation u) :=
  isUniquelyErgodic_mul_left_of_denseRange_zpow (denseRange_zpow_closedZpowers u)

/-- The unique invariant probability measure of `monotheticRotation u` is
`TauCeti.haarProb (TauCeti.closedZpowers u)`. -/
theorem uniqueErgodicMeasure_monotheticRotation {n : ℕ} (u : Fin n → Circle) :
    (isUniquelyErgodic_monotheticRotation u).uniqueErgodicMeasure =
      TauCeti.haarProb (TauCeti.closedZpowers u) :=
  ((isUniquelyErgodic_monotheticRotation u).eq_uniqueErgodicMeasure
    (measurePreserving_monotheticRotation u) inferInstance).symm

/-- Forward rotation `monotheticRotation u` on `TauCeti.closedZpowers u` is strictly ergodic. -/
theorem isStrictlyErgodic_monotheticRotation {n : ℕ} (u : Fin n → Circle) :
    IsStrictlyErgodic (monotheticRotation u) :=
  isStrictlyErgodic_iff.mpr ⟨continuous_monotheticRotation u,
    isMinimalSubset_monotheticRotation u, isUniquelyErgodic_monotheticRotation u⟩

/-- Forward rotation `monotheticRotation u` is ergodic with respect to
`TauCeti.haarProb (TauCeti.closedZpowers u)`. -/
theorem ergodic_monotheticRotation {n : ℕ} (u : Fin n → Circle) :
    Ergodic (monotheticRotation u) (TauCeti.haarProb (TauCeti.closedZpowers u)) :=
  (isUniquelyErgodic_monotheticRotation u).ergodic_of_measurePreserving
    (measurePreserving_monotheticRotation u)

/-- Inverse rotation `monotheticInvRotation u` on `TauCeti.closedZpowers u` is uniquely ergodic.
-/
theorem isUniquelyErgodic_monotheticInvRotation {n : ℕ} (u : Fin n → Circle) :
    IsUniquelyErgodic (monotheticInvRotation u) :=
  isUniquelyErgodic_mul_left_of_denseRange_zpow (denseRange_zpow_inv_closedZpowers u)

/-- The unique invariant probability measure of `monotheticInvRotation u` is
`TauCeti.haarProb (TauCeti.closedZpowers u)`. -/
theorem uniqueErgodicMeasure_monotheticInvRotation {n : ℕ} (u : Fin n → Circle) :
    (isUniquelyErgodic_monotheticInvRotation u).uniqueErgodicMeasure =
      TauCeti.haarProb (TauCeti.closedZpowers u) :=
  ((isUniquelyErgodic_monotheticInvRotation u).eq_uniqueErgodicMeasure
    (measurePreserving_monotheticInvRotation u) inferInstance).symm

/-- Inverse rotation `monotheticInvRotation u` on `TauCeti.closedZpowers u` is strictly ergodic.
-/
theorem isStrictlyErgodic_monotheticInvRotation {n : ℕ} (u : Fin n → Circle) :
    IsStrictlyErgodic (monotheticInvRotation u) :=
  isStrictlyErgodic_iff.mpr ⟨continuous_monotheticInvRotation u,
    isMinimalSubset_monotheticInvRotation u, isUniquelyErgodic_monotheticInvRotation u⟩

/-- Inverse rotation `monotheticInvRotation u` is ergodic with respect to
`TauCeti.haarProb (TauCeti.closedZpowers u)`. -/
theorem ergodic_monotheticInvRotation {n : ℕ} (u : Fin n → Circle) :
    Ergodic (monotheticInvRotation u) (TauCeti.haarProb (TauCeti.closedZpowers u)) :=
  (isUniquelyErgodic_monotheticInvRotation u).ergodic_of_measurePreserving
    (measurePreserving_monotheticInvRotation u)

/-- For every continuous observable $f \in C(H, \mathbb{R})$ on `TauCeti.closedZpowers u`, the
Birkhoff averages under `monotheticRotation u` converge uniformly to $\int_H f\, d\mu$. -/
theorem tendstoUniformly_birkhoffAverage_monotheticRotation {n : ℕ} (u : Fin n → Circle)
    (f : C(TauCeti.closedZpowers u, ℝ)) :
    TendstoUniformly (fun k h ↦ birkhoffAverage ℝ (monotheticRotation u) f k h)
      (fun _ ↦ ∫ h, f h ∂TauCeti.haarProb (TauCeti.closedZpowers u)) atTop := by
  simpa [uniqueErgodicMeasure_monotheticRotation u] using
    (isUniquelyErgodic_monotheticRotation u).tendstoUniformly_birkhoffAverage_integral
      (continuous_monotheticRotation u) f

/-- For every continuous observable $f \in C(H, \mathbb{R})$ on `TauCeti.closedZpowers u`, the
Birkhoff averages under `monotheticInvRotation u` converge uniformly to $\int_H f\, d\mu$. -/
theorem tendstoUniformly_birkhoffAverage_monotheticInvRotation {n : ℕ} (u : Fin n → Circle)
    (f : C(TauCeti.closedZpowers u, ℝ)) :
    TendstoUniformly (fun k h ↦ birkhoffAverage ℝ (monotheticInvRotation u) f k h)
      (fun _ ↦ ∫ h, f h ∂TauCeti.haarProb (TauCeti.closedZpowers u)) atTop := by
  simpa [uniqueErgodicMeasure_monotheticInvRotation u] using
    (isUniquelyErgodic_monotheticInvRotation u).tendstoUniformly_birkhoffAverage_integral
      (continuous_monotheticInvRotation u) f

end Dynamics

end Papers.arxiv_2508_18529

end
