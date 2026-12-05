module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "Critical point
   localization and multiplicity results in Banach spaces via Nehari manifold technique",
   arXiv:2505.08678, https://arxiv.org/abs/2505.08678, DOI:
   https://doi.org/10.1007/s00030-025-01185-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2505_08678.DualityMapping
public import Papers.arxiv_2505_08678.BirkhoffKelloggCone

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Critical Point Localization and Multiplicity via the Conical Nehari Manifold

This module formalizes Section 3 of Radu Precup and Andrei Stan, *"Critical point localization and
multiplicity results in Banach spaces via Nehari manifold technique"* (`arXiv:2505.08678`),
combining the conical Nehari manifold $\mathcal{N}_{r,R}$, the dual operator
$N(u) = J_\varphi(u) - E'(u)$, the fixed-point operator $T = J_\varphi^{-1} N$, and the
Krasnosel'skii--Ladyzhenskaya invariant-direction theorem (`krasnoselskii_ladyzhenskaya_rel`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

As in `DualityMapping` and `BirkhoffKelloggCone`, completeness of `X` is not required by the
proofs (and reflexivity `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)` already
entails completeness), so `CompleteSpace X` is omitted from the theorem signatures and all
results specialize immediately to real Banach spaces. Continuity of `nehariFixedPointOp` itself
additionally requires the Kadec--Klee property on `StrongDual ℝ X` (`dualityMapPhi` is
norm-to-weak continuous in general), while the main existence and multiplicity theorems already
receive continuity of `T` directly from hypothesis `(H1)`.

## Main declarations

* `Papers.«arxiv-2505.08678».nehariConeAnnulus`: Nehari manifold restricted to a conical annulus,
  $\mathcal{N}_{r,R} = \{u \in K_{r,R} \mid \langle E'(u), u \rangle = 0\}$.
* `Papers.«arxiv-2505.08678».nehariDualOp`: operator $N(u) = J_\varphi(u) - E'(u)$ into
  `StrongDual ℝ X`.
* `Papers.«arxiv-2505.08678».nehariFixedPointOp`: fixed-point operator $T = J_\varphi^{-1} N$.
* `Papers.«arxiv-2505.08678».rayEnergy`: ray energy $\alpha_u(\sigma) = E(\sigma u)$.
* `Papers.«arxiv-2505.08678».IsCompletelyContinuous`, `Papers.«arxiv-2505.08678».HypH1`,
  `Papers.«arxiv-2505.08678».HypH2`, `Papers.«arxiv-2505.08678».HypH3`: structural hypotheses
  `(H1)`--`(H3)` and complete continuity.
* `Papers.«arxiv-2505.08678».nehariRayScale`: canonical ray scaling
  $s(u) \in (r / \|u\|, R / \|u\|)$ extracted from `(H3)`.
* `Papers.«arxiv-2505.08678».lemma_lc`: continuity of `nehariRayScale` on $K \setminus \{0\}$.
* `Papers.«arxiv-2505.08678».theorem_t1`, `Papers.«arxiv-2505.08678».theorem_t1_strict_norm`:
  critical point existence and strict norm localization in $\mathcal{N}_{r,R}$.
* `Papers.«arxiv-2505.08678».theorem_t2_part1`, `Papers.«arxiv-2505.08678».theorem_t2_part2`,
  `Papers.«arxiv-2505.08678».theorem_t2_part3`: finite, unbounded, and zero-accumulating
  multiplicity principles across disjoint conical annuli.
* `Papers.«arxiv-2505.08678».nonvacuity_nehariCone`: joint non-vacuity witness on `ℝ` with
  `E x = x ^ 2 / 2 - x ^ 4 / 4`.

## Source correspondence

* Specification file: `main.tex` (Section 3, lines 289--563).
* `coneAnnulus`, `nehariConeAnnulus`, `nehariDualOp`, `nehariFixedPointOp`: lines 305--321.
* `(H1)`, `(H2)`, `(H3)`, `\eqref{alpha}`: `IsCompletelyContinuous`, `HypH1`, `HypH2`, `HypH3`,
  `rayEnergy`, `nehariRayScale` (lines 324--360).
* `\label{lc}`: `lemma_lc` (lines 364--395).
* `\label{t1}`: `theorem_t1`, `theorem_t1_strict_norm` (lines 400--500).
* `\label{t2}`: `theorem_t2_part1`, `theorem_t2_part2`, `theorem_t2_part3` (lines 508--562).

-/

public section

namespace Papers.arxiv_2505_08678

open Metric Set Topology Filter

/-! ### Conical Nehari manifold, operators, and ray energy -/

section OperatorsAndSets

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The **conical Nehari manifold** $\mathcal{N}_{r,R} = \{u \in K_{r,R} \mid
\langle E'(u), u \rangle = 0\}$ for a functional `E : X → ℝ`, cone `K : Set X`, and radii
`r R : ℝ`. -/
noncomputable def nehariConeAnnulus (E : X → ℝ) (K : Set X) (r R : ℝ) : Set X :=
  {u ∈ coneAnnulus K r R | fderiv ℝ E u u = 0}

/-- Definitional equality expanding `nehariConeAnnulus`. -/
theorem nehariConeAnnulus_def (E : X → ℝ) (K : Set X) (r R : ℝ) :
    nehariConeAnnulus E K r R = {u ∈ coneAnnulus K r R | fderiv ℝ E u u = 0} := by
  rfl

/-- Membership characterization for `nehariConeAnnulus`. -/
@[simp]
theorem mem_nehariConeAnnulus_iff {E : X → ℝ} {K : Set X} {r R : ℝ} {u : X} :
    u ∈ nehariConeAnnulus E K r R ↔ u ∈ coneAnnulus K r R ∧ fderiv ℝ E u u = 0 := by
  exact Iff.rfl

/-- Every element of `nehariConeAnnulus E K r R` lies in `coneAnnulus K r R`. -/
theorem nehariConeAnnulus_subset_coneAnnulus (E : X → ℝ) (K : Set X) (r R : ℝ) :
    nehariConeAnnulus E K r R ⊆ coneAnnulus K r R :=
  fun _ hu ↦ hu.1

/-- Every element of `nehariConeAnnulus E K r R` lies in `K`. -/
theorem nehariConeAnnulus_subset_cone (E : X → ℝ) (K : Set X) (r R : ℝ) :
    nehariConeAnnulus E K r R ⊆ K :=
  (nehariConeAnnulus_subset_coneAnnulus E K r R).trans (coneAnnulus_subset_cone K r R)

/-- Every element of `nehariConeAnnulus E K r R` is nonzero when `0 < r`. -/
theorem ne_zero_of_mem_nehariConeAnnulus {E : X → ℝ} {K : Set X} {r R : ℝ} (hr : 0 < r)
    {u : X} (hu : u ∈ nehariConeAnnulus E K r R) : u ≠ 0 :=
  ne_zero_of_mem_coneAnnulus hr hu.1

/-- `nehariConeAnnulus E K r R` is closed when `E` is `C^1` and `K` is a proper closed convex
cone, under standard Lean axioms. -/
theorem isClosed_nehariConeAnnulus {E : X → ℝ} (hE : ContDiff ℝ 1 E) {K : Set X}
    (hK : IsProperConvexCone K) (r R : ℝ) : IsClosed (nehariConeAnnulus E K r R) := by
  have heq :
      nehariConeAnnulus E K r R =
        coneAnnulus K r R ∩ (fun u : X ↦ fderiv ℝ E u u) ⁻¹' {(0 : ℝ)} := by
    ext u
    simp [mem_nehariConeAnnulus_iff]
  rw [heq]
  have hcont : Continuous (fun u : X ↦ fderiv ℝ E u u) :=
    (hE.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_id)
  exact (isClosed_coneAnnulus hK r R).inter (isClosed_singleton.preimage hcont)

/-- The **Nehari dual operator** $N(u) = J_\varphi(u) - E'(u)$ mapping `X` into
`StrongDual ℝ X`. -/
noncomputable def nehariDualOp (φ : ℝ → ℝ) (hφ : IsNormalizationFn φ) (E : X → ℝ) (u : X) :
    StrongDual ℝ X :=
  dualityMapPhi φ hφ u - fderiv ℝ E u

/-- Definitional equality expanding `nehariDualOp`. -/
theorem nehariDualOp_def (φ : ℝ → ℝ) (hφ : IsNormalizationFn φ) (E : X → ℝ) (u : X) :
    nehariDualOp φ hφ E u = dualityMapPhi φ hφ u - fderiv ℝ E u := by
  rfl

/-- Pointwise evaluation formula for `nehariDualOp`. -/
@[simp]
theorem nehariDualOp_apply (φ : ℝ → ℝ) (hφ : IsNormalizationFn φ) (E : X → ℝ) (u v : X) :
    nehariDualOp φ hφ E u v = dualityMapPhi φ hφ u v - fderiv ℝ E u v := by
  rfl

/-- The **Nehari fixed-point operator** $T = J_\varphi^{-1} N : X \to X$ associated with a
normalization function `φ` and functional `E`. -/
noncomputable def nehariFixedPointOp (φ : ℝ → ℝ) (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    [NormedSpace.IsLocallyUniformlyConvex X]
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton) (E : X → ℝ) (u : X) : X :=
  dualityInvPhi φ hφ h_refl h_sv (nehariDualOp φ hφ E u)

/-- Definitional equality expanding `nehariFixedPointOp`. -/
theorem nehariFixedPointOp_def (φ : ℝ → ℝ) (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    [NormedSpace.IsLocallyUniformlyConvex X]
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton) (E : X → ℝ) (u : X) :
    nehariFixedPointOp φ hφ h_refl h_sv E u =
      dualityInvPhi φ hφ h_refl h_sv (nehariDualOp φ hφ E u) := by
  rfl

/-- Applying `dualityMapPhi` cancels `dualityInvPhi` in `nehariFixedPointOp`. -/
@[simp]
theorem dualityMapPhi_nehariFixedPointOp (φ : ℝ → ℝ) (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    [NormedSpace.IsLocallyUniformlyConvex X]
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton) (E : X → ℝ) (u : X) :
    dualityMapPhi φ hφ (nehariFixedPointOp φ hφ h_refl h_sv E u) = nehariDualOp φ hφ E u :=
  dualityMapPhi_dualityInvPhi hφ h_refl h_sv (nehariDualOp φ hφ E u)

/-- Continuity of `nehariFixedPointOp` when `E` is `C^1` and `StrongDual ℝ X` satisfies the
Kadec--Klee property, under standard Lean axioms. -/
theorem nehariFixedPointOp_continuous (φ : ℝ → ℝ) (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    [NormedSpace.IsLocallyUniformlyConvex X] [NormedSpace.HasKadecKlee ℝ (StrongDual ℝ X)]
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton) {E : X → ℝ} (hE : ContDiff ℝ 1 E) :
    Continuous (nehariFixedPointOp φ hφ h_refl h_sv E) := by
  have hJ : Continuous (dualityMapPhi φ (X := X) hφ) :=
    dualityMapPhi_continuous_of_hasKadecKlee hφ h_refl h_sv
  have hN : Continuous (nehariDualOp φ hφ E) :=
    hJ.sub (hE.continuous_fderiv one_ne_zero)
  exact (pdm_inv_continuous hφ h_refl h_sv).comp hN

end OperatorsAndSets

section RayEnergy

/-- The **ray energy** $\alpha_u(\sigma) = E(\sigma u)$ along the ray generated by `u`. -/
def rayEnergy {X : Type*} [SMul ℝ X] (E : X → ℝ) (u : X) (σ : ℝ) : ℝ :=
  E (σ • u)

/-- Definitional function equality for `rayEnergy`. -/
theorem rayEnergy_def {X : Type*} [SMul ℝ X] (E : X → ℝ) (u : X) :
    rayEnergy E u = fun σ ↦ E (σ • u) := by
  rfl

/-- Pointwise evaluation formula for `rayEnergy`. -/
@[simp]
theorem rayEnergy_apply {X : Type*} [SMul ℝ X] (E : X → ℝ) (u : X) (σ : ℝ) :
    rayEnergy E u σ = E (σ • u) := by
  rfl

/-- Derivative witness `HasDerivAt` for `rayEnergy E u` at `σ`, under differentiability of `E`
at `σ • u`, under standard Lean axioms. -/
theorem hasDerivAt_rayEnergy {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : X → ℝ} {u : X} {σ : ℝ} (hE : DifferentiableAt ℝ E (σ • u)) :
    HasDerivAt (rayEnergy E u) (fderiv ℝ E (σ • u) u) σ := by
  have hray : HasDerivAt (fun t : ℝ ↦ t • u) ((1 : ℝ) • u) σ :=
    (hasDerivAt_id σ).smul_const u
  have hcomp := hE.hasFDerivAt.comp_hasDerivAt σ hray
  convert hcomp <;> [rfl; simp]

/-- Formula `deriv (rayEnergy E u) σ = fderiv ℝ E (σ • u) u` when `E` is differentiable at
`σ • u`, under standard Lean axioms. -/
theorem deriv_rayEnergy {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : X → ℝ} {u : X} {σ : ℝ} (hE : DifferentiableAt ℝ E (σ • u)) :
    deriv (rayEnergy E u) σ = fderiv ℝ E (σ • u) u :=
  (hasDerivAt_rayEnergy hE).deriv

/-- Specialization of `deriv_rayEnergy` for a `C^1` functional `E`. -/
theorem deriv_rayEnergy_of_contDiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : X → ℝ} (hE : ContDiff ℝ 1 E) (u : X) (σ : ℝ) :
    deriv (rayEnergy E u) σ = fderiv ℝ E (σ • u) u :=
  deriv_rayEnergy (hE.differentiable_one.differentiableAt)

end RayEnergy

/-! ### Hypotheses `(H1)`--`(H3)` and the ray scale `nehariRayScale` -/

section Hypotheses

/-- An operator `T : Y → Y` on a normed additive commutative group is **completely continuous**
if it is continuous and sends every bounded subset of `Y` to a relatively compact subset. -/
def IsCompletelyContinuous {Y : Type*} [NormedAddCommGroup Y] (T : Y → Y) : Prop :=
  Continuous T ∧ ∀ s : Set Y, Bornology.IsBounded s → IsCompact (closure (T '' s))

/-- Definitional equality expanding `IsCompletelyContinuous`. -/
theorem isCompletelyContinuous_def {Y : Type*} [NormedAddCommGroup Y] (T : Y → Y) :
    IsCompletelyContinuous T =
      (Continuous T ∧ ∀ s : Set Y, Bornology.IsBounded s → IsCompact (closure (T '' s))) := by
  rfl

/-- Equivalence characterizing `IsCompletelyContinuous`. -/
theorem isCompletelyContinuous_iff {Y : Type*} [NormedAddCommGroup Y] {T : Y → Y} :
    IsCompletelyContinuous T ↔
      Continuous T ∧ ∀ s : Set Y, Bornology.IsBounded s → IsCompact (closure (T '' s)) := by
  exact Iff.rfl

/-- A completely continuous operator is continuous. -/
theorem IsCompletelyContinuous.continuous {Y : Type*} [NormedAddCommGroup Y] {T : Y → Y}
    (hT : IsCompletelyContinuous T) : Continuous T :=
  hT.1

/-- A completely continuous operator maps bounded sets to relatively compact sets. -/
theorem IsCompletelyContinuous.isCompact_closure_image {Y : Type*} [NormedAddCommGroup Y]
    {T : Y → Y} (hT : IsCompletelyContinuous T) {s : Set Y} (hs : Bornology.IsBounded s) :
    IsCompact (closure (T '' s)) :=
  hT.2 s hs

/-- **Hypothesis `(H1)`**: `T : X → X` is completely continuous and preserves the cone `K`. -/
def HypH1 {X : Type*} [NormedAddCommGroup X] (T : X → X) (K : Set X) : Prop :=
  IsCompletelyContinuous T ∧ Set.MapsTo T K K

/-- Definitional equality expanding `HypH1`. -/
theorem hypH1_def {X : Type*} [NormedAddCommGroup X] (T : X → X) (K : Set X) :
    HypH1 T K = (IsCompletelyContinuous T ∧ Set.MapsTo T K K) := by
  rfl

/-- Equivalence characterizing `HypH1`. -/
theorem hypH1_iff {X : Type*} [NormedAddCommGroup X] {T : X → X} {K : Set X} :
    HypH1 T K ↔ IsCompletelyContinuous T ∧ Set.MapsTo T K K := by
  exact Iff.rfl

/-- Hypothesis `(H1)` yields complete continuity of `T`. -/
theorem HypH1.isCompletelyContinuous {X : Type*} [NormedAddCommGroup X] {T : X → X} {K : Set X}
    (h : HypH1 T K) : IsCompletelyContinuous T :=
  h.1

/-- Hypothesis `(H1)` yields continuity of `T`. -/
theorem HypH1.continuous {X : Type*} [NormedAddCommGroup X] {T : X → X} {K : Set X}
    (h : HypH1 T K) : Continuous T :=
  h.1.1

/-- Hypothesis `(H1)` yields cone invariance `Set.MapsTo T K K`. -/
theorem HypH1.mapsTo {X : Type*} [NormedAddCommGroup X] {T : X → X} {K : Set X}
    (h : HypH1 T K) : Set.MapsTo T K K :=
  h.2

/-- **Hypothesis `(H2)`**: `T` is bounded away from zero on `nehariConeAnnulus E K r R`, i.e.,
`0 < sInf ((fun u ↦ ‖T u‖) '' nehariConeAnnulus E K r R)`. -/
noncomputable def HypH2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X → X) (E : X → ℝ) (K : Set X) (r R : ℝ) : Prop :=
  0 < sInf ((fun u ↦ ‖T u‖) '' nehariConeAnnulus E K r R)

/-- Definitional equality expanding `HypH2`. -/
theorem hypH2_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X → X) (E : X → ℝ) (K : Set X) (r R : ℝ) :
    HypH2 T E K r R = (0 < sInf ((fun u ↦ ‖T u‖) '' nehariConeAnnulus E K r R)) := by
  rfl

/-- Equivalence characterizing `HypH2`. -/
theorem hypH2_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} {E : X → ℝ} {K : Set X} {r R : ℝ} :
    HypH2 T E K r R ↔ 0 < sInf ((fun u ↦ ‖T u‖) '' nehariConeAnnulus E K r R) := by
  exact Iff.rfl

/-- When `nehariConeAnnulus E K r R` is nonempty, `HypH2 T E K r R` is equivalent to a uniform
positive lower bound `‖T u‖ ≥ δ > 0` on `nehariConeAnnulus E K r R`, under standard Lean
axioms. -/
theorem hypH2_iff_exists_pos_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} {E : X → ℝ} {K : Set X} {r R : ℝ}
    (hne : (nehariConeAnnulus E K r R).Nonempty) :
    HypH2 T E K r R ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ nehariConeAnnulus E K r R, δ ≤ ‖T u‖ := by
  constructor
  · intro hinf
    refine ⟨sInf ((fun u ↦ ‖T u‖) '' nehariConeAnnulus E K r R), hinf, fun u hu ↦ ?_⟩
    exact csInf_le ⟨0, by rintro _ ⟨v, -, rfl⟩; exact norm_nonneg _⟩ ⟨u, hu, rfl⟩
  · rintro ⟨δ, hδ, hle⟩
    refine lt_of_lt_of_le hδ (le_csInf (hne.image _) ?_)
    rintro _ ⟨u, hu, rfl⟩
    exact hle u hu

/-- **Hypothesis `(H3)`**: for every `u ∈ K \ {0}`, there exists `s ∈ (r / ‖u‖, R / ‖u‖)` where
`deriv (rayEnergy E u) s = 0`, `deriv (rayEnergy E u)` is strictly positive on `[r / ‖u‖, s)`,
and strictly negative on `(s, R / ‖u‖]` (which automatically forces uniqueness of `s`). -/
noncomputable def HypH3 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : X → ℝ) (K : Set X) (r R : ℝ) : Prop :=
  ∀ u ∈ K \ {(0 : X)}, ∃ s ∈ Set.Ioo (r / ‖u‖) (R / ‖u‖),
    deriv (rayEnergy E u) s = 0 ∧
      (∀ σ ∈ Set.Ico (r / ‖u‖) s, 0 < deriv (rayEnergy E u) σ) ∧
      (∀ σ ∈ Set.Ioc s (R / ‖u‖), deriv (rayEnergy E u) σ < 0)

/-- Definitional equality expanding `HypH3`. -/
theorem hypH3_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : X → ℝ) (K : Set X) (r R : ℝ) :
    HypH3 E K r R =
      (∀ u ∈ K \ {(0 : X)}, ∃ s ∈ Set.Ioo (r / ‖u‖) (R / ‖u‖),
        deriv (rayEnergy E u) s = 0 ∧
          (∀ σ ∈ Set.Ico (r / ‖u‖) s, 0 < deriv (rayEnergy E u) σ) ∧
          (∀ σ ∈ Set.Ioc s (R / ‖u‖), deriv (rayEnergy E u) σ < 0)) := by
  rfl

/-- Equivalence characterizing `HypH3`. -/
theorem hypH3_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : X → ℝ} {K : Set X} {r R : ℝ} :
    HypH3 E K r R ↔
      ∀ u ∈ K \ {(0 : X)}, ∃ s ∈ Set.Ioo (r / ‖u‖) (R / ‖u‖),
        deriv (rayEnergy E u) s = 0 ∧
          (∀ σ ∈ Set.Ico (r / ‖u‖) s, 0 < deriv (rayEnergy E u) σ) ∧
          (∀ σ ∈ Set.Ioc s (R / ‖u‖), deriv (rayEnergy E u) σ < 0) := by
  exact Iff.rfl

section RayScaleAPI

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Canonical selector for the unique ray scaling `s(u) ∈ (r / ‖u‖, R / ‖u‖)` guaranteed by
hypothesis `(H3)` on `K \ {0}`, totalized to `0` outside `K \ {0}`. -/
noncomputable def nehariRayScale (E : X → ℝ) (K : Set X) (r R : ℝ) (hH3 : HypH3 E K r R)
    (u : X) : ℝ := by
  classical
  exact if hu : u ∈ K \ {(0 : X)} then Classical.choose (hH3 u hu) else 0

/-- Outside `K \ {0}`, `nehariRayScale` takes the totalized default `0`. -/
theorem nehariRayScale_eq_zero_of_not_mem (E : X → ℝ) (K : Set X) (r R : ℝ)
    (hH3 : HypH3 E K r R) {u : X} (hu : u ∉ K \ {(0 : X)}) :
    nehariRayScale E K r R hH3 u = 0 := by
  classical
  dsimp [nehariRayScale]
  split_ifs
  rfl

private lemma nehariRayScale_spec {E : X → ℝ} {K : Set X} {r R : ℝ} (hH3 : HypH3 E K r R)
    {u : X} (hu : u ∈ K \ {(0 : X)}) :
    nehariRayScale E K r R hH3 u ∈ Set.Ioo (r / ‖u‖) (R / ‖u‖) ∧
      deriv (rayEnergy E u) (nehariRayScale E K r R hH3 u) = 0 ∧
      (∀ σ ∈ Set.Ico (r / ‖u‖) (nehariRayScale E K r R hH3 u),
        0 < deriv (rayEnergy E u) σ) ∧
      (∀ σ ∈ Set.Ioc (nehariRayScale E K r R hH3 u) (R / ‖u‖),
        deriv (rayEnergy E u) σ < 0) := by
  classical
  have heq : nehariRayScale E K r R hH3 u = Classical.choose (hH3 u hu) := by
    dsimp [nehariRayScale]
    split_ifs
    rfl
  rw [heq]
  exact Classical.choose_spec (hH3 u hu)

/-- For `u ∈ K \ {0}`, `nehariRayScale E K r R hH3 u` lies in `(r / ‖u‖, R / ‖u‖)`. -/
theorem nehariRayScale_mem_Ioo {E : X → ℝ} {K : Set X} {r R : ℝ} (hH3 : HypH3 E K r R)
    {u : X} (hu : u ∈ K \ {(0 : X)}) :
    nehariRayScale E K r R hH3 u ∈ Set.Ioo (r / ‖u‖) (R / ‖u‖) :=
  (nehariRayScale_spec hH3 hu).1

/-- For `u ∈ K \ {0}` and `0 ≤ r`, `nehariRayScale E K r R hH3 u` is strictly positive. -/
theorem nehariRayScale_pos {E : X → ℝ} {K : Set X} {r R : ℝ} (hr : 0 ≤ r)
    (hH3 : HypH3 E K r R) {u : X} (hu : u ∈ K \ {(0 : X)}) :
    0 < nehariRayScale E K r R hH3 u :=
  lt_of_le_of_lt (div_nonneg hr (norm_nonneg u)) (nehariRayScale_mem_Ioo hH3 hu).1

/-- For `u ∈ K \ {0}`, `deriv (rayEnergy E u) (nehariRayScale E K r R hH3 u) = 0`. -/
theorem deriv_rayEnergy_nehariRayScale {E : X → ℝ} {K : Set X} {r R : ℝ} (hH3 : HypH3 E K r R)
    {u : X} (hu : u ∈ K \ {(0 : X)}) :
    deriv (rayEnergy E u) (nehariRayScale E K r R hH3 u) = 0 :=
  (nehariRayScale_spec hH3 hu).2.1

/-- For `u ∈ K \ {0}` and differentiable `E`, `fderiv ℝ E (s u • u) u = 0`. -/
theorem fderiv_nehariRayScale_smul_self {E : X → ℝ} (hE : Differentiable ℝ E) {K : Set X}
    {r R : ℝ} (hH3 : HypH3 E K r R) {u : X} (hu : u ∈ K \ {(0 : X)}) :
    fderiv ℝ E (nehariRayScale E K r R hH3 u • u) u = 0 := by
  rw [← deriv_rayEnergy hE.differentiableAt]
  exact deriv_rayEnergy_nehariRayScale hH3 hu

/-- Positivity of `deriv (rayEnergy E u) σ` on `[r / ‖u‖, nehariRayScale E K r R hH3 u)`. -/
theorem deriv_rayEnergy_pos_of_lt {E : X → ℝ} {K : Set X} {r R : ℝ} (hH3 : HypH3 E K r R)
    {u : X} (hu : u ∈ K \ {(0 : X)}) {σ : ℝ}
    (hσ : σ ∈ Set.Ico (r / ‖u‖) (nehariRayScale E K r R hH3 u)) :
    0 < deriv (rayEnergy E u) σ :=
  (nehariRayScale_spec hH3 hu).2.2.1 σ hσ

/-- Negativity of `deriv (rayEnergy E u) σ` on `(nehariRayScale E K r R hH3 u, R / ‖u‖]`. -/
theorem deriv_rayEnergy_neg_of_gt {E : X → ℝ} {K : Set X} {r R : ℝ} (hH3 : HypH3 E K r R)
    {u : X} (hu : u ∈ K \ {(0 : X)}) {σ : ℝ}
    (hσ : σ ∈ Set.Ioc (nehariRayScale E K r R hH3 u) (R / ‖u‖)) :
    deriv (rayEnergy E u) σ < 0 :=
  (nehariRayScale_spec hH3 hu).2.2.2 σ hσ

/-- **Uniqueness on the closed interval**: any `σ ∈ [r / ‖u‖, R / ‖u‖]` satisfying
`deriv (rayEnergy E u) σ = 0` must equal `nehariRayScale E K r R hH3 u`, under standard Lean
axioms. -/
theorem eq_nehariRayScale_of_mem_Icc_deriv_eq_zero {E : X → ℝ} {K : Set X} {r R : ℝ}
    (hH3 : HypH3 E K r R) {u : X} (hu : u ∈ K \ {(0 : X)}) {σ : ℝ}
    (hσ : σ ∈ Set.Icc (r / ‖u‖) (R / ‖u‖)) (hd : deriv (rayEnergy E u) σ = 0) :
    σ = nehariRayScale E K r R hH3 u := by
  rcases lt_trichotomy σ (nehariRayScale E K r R hH3 u) with hlt | heq | hgt
  · exact absurd hd (deriv_rayEnergy_pos_of_lt hH3 hu ⟨hσ.1, hlt⟩).ne'
  · exact heq
  · exact absurd hd (deriv_rayEnergy_neg_of_gt hH3 hu ⟨hgt, hσ.2⟩).ne

/-- Positive homogeneity of `nehariRayScale`: for `c > 0` and `u ∈ K \ {0}`,
`nehariRayScale E K r R hH3 (c • u) = nehariRayScale E K r R hH3 u / c`, under standard Lean
axioms. -/
theorem nehariRayScale_smul {E : X → ℝ} (hE : Differentiable ℝ E) {K : Set X}
    (hK : IsProperConvexCone K) {r R : ℝ} (hH3 : HypH3 E K r R) {u : X}
    (hu : u ∈ K \ {(0 : X)}) {c : ℝ} (hc : 0 < c) :
    nehariRayScale E K r R hH3 (c • u) = nehariRayScale E K r R hH3 u / c := by
  have hcu_mem : c • u ∈ K \ {(0 : X)} :=
    ⟨hK.smul_mem hc.le hu.1, smul_ne_zero hc.ne' hu.2⟩
  have hcu_norm : ‖c • u‖ = c * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
  have hs_mem := nehariRayScale_mem_Ioo hH3 hu
  have hIcc : nehariRayScale E K r R hH3 u / c ∈
      Set.Icc (r / ‖c • u‖) (R / ‖c • u‖) := by
    rw [hcu_norm, div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
    exact ⟨div_le_div_of_nonneg_right hs_mem.1.le hc.le,
      div_le_div_of_nonneg_right hs_mem.2.le hc.le⟩
  have hderiv : deriv (rayEnergy E (c • u)) (nehariRayScale E K r R hH3 u / c) = 0 := by
    rw [deriv_rayEnergy hE.differentiableAt, smul_smul, div_mul_cancel₀ _ hc.ne']
    rw [(fderiv ℝ E (nehariRayScale E K r R hH3 u • u)).map_smul, smul_eq_mul]
    rw [fderiv_nehariRayScale_smul_self hE hH3 hu, mul_zero]
  exact (eq_nehariRayScale_of_mem_Icc_deriv_eq_zero hH3 hcu_mem hIcc hderiv).symm

/-- Any point `u ∈ nehariConeAnnulus E K r R` (when `0 < r`) satisfies
`nehariRayScale E K r R hH3 u = 1`, under standard Lean axioms. -/
theorem nehariRayScale_eq_one_of_mem {E : X → ℝ} (hE : Differentiable ℝ E) {K : Set X}
    {r R : ℝ} (hr : 0 < r) (hH3 : HypH3 E K r R) {u : X}
    (hu : u ∈ nehariConeAnnulus E K r R) :
    nehariRayScale E K r R hH3 u = 1 := by
  have hu_ne : u ≠ 0 := ne_zero_of_mem_nehariConeAnnulus hr hu
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hu_mem : u ∈ K \ {(0 : X)} := ⟨hu.1.1, hu_ne⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (r / ‖u‖) (R / ‖u‖) :=
    ⟨(div_le_one hu_pos).mpr hu.1.2.1, (one_le_div hu_pos).mpr hu.1.2.2⟩
  have hderiv : deriv (rayEnergy E u) 1 = 0 := by
    rw [deriv_rayEnergy hE.differentiableAt, one_smul]
    exact hu.2
  exact (eq_nehariRayScale_of_mem_Icc_deriv_eq_zero hH3 hu_mem h1_mem hderiv).symm

/-- Every element of `nehariConeAnnulus E K r R` lies in the open norm shell `(r, R)` when
`0 < r` and `(H3)` holds, under standard Lean axioms. -/
theorem norm_mem_Ioo_of_mem_nehariConeAnnulus {E : X → ℝ} (hE : Differentiable ℝ E)
    {K : Set X} {r R : ℝ} (hr : 0 < r) (hH3 : HypH3 E K r R) {u : X}
    (hu : u ∈ nehariConeAnnulus E K r R) :
    r < ‖u‖ ∧ ‖u‖ < R := by
  have hu_ne : u ≠ 0 := ne_zero_of_mem_nehariConeAnnulus hr hu
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hs := nehariRayScale_mem_Ioo hH3 ⟨hu.1.1, hu_ne⟩
  rw [nehariRayScale_eq_one_of_mem hE hr hH3 hu] at hs
  exact ⟨(div_lt_one hu_pos).mp hs.1, (one_lt_div hu_pos).mp hs.2⟩

/-- For every `u ∈ K \ {0}`, the scaled point `nehariRayScale E K r R hH3 u • u` lies in
`nehariConeAnnulus E K r R` (when `0 ≤ r`), under standard Lean axioms. -/
theorem nehariRayScale_smul_mem_nehariConeAnnulus {E : X → ℝ} (hE : Differentiable ℝ E)
    {K : Set X} (hK : IsProperConvexCone K) {r R : ℝ} (hr : 0 ≤ r) (hH3 : HypH3 E K r R)
    {u : X} (hu : u ∈ K \ {(0 : X)}) :
    nehariRayScale E K r R hH3 u • u ∈ nehariConeAnnulus E K r R := by
  have hs_pos : 0 < nehariRayScale E K r R hH3 u := nehariRayScale_pos hr hH3 hu
  have hs_mem := nehariRayScale_mem_Ioo hH3 hu
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu.2
  have hnorm_eq : ‖nehariRayScale E K r R hH3 u • u‖ = nehariRayScale E K r R hH3 u * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
  have hr_lt : r < ‖nehariRayScale E K r R hH3 u • u‖ := by
    rw [hnorm_eq]
    exact (div_lt_iff₀ hu_norm_pos).mp hs_mem.1
  have hR_lt : ‖nehariRayScale E K r R hH3 u • u‖ < R := by
    rw [hnorm_eq]
    exact (lt_div_iff₀ hu_norm_pos).mp hs_mem.2
  refine ⟨⟨hK.smul_mem hs_pos.le hu.1, hr_lt.le, hR_lt.le⟩, ?_⟩
  rw [(fderiv ℝ E (nehariRayScale E K r R hH3 u • u)).map_smul, smul_eq_mul]
  rw [fderiv_nehariRayScale_smul_self hE hH3 hu, mul_zero]

/-- Representation of the conical Nehari manifold as the ray-projection image
`{s(u) • u | u ∈ K \ {0}}`, under standard Lean axioms. -/
theorem nehariConeAnnulus_eq_image_nehariRayScale {E : X → ℝ} (hE : Differentiable ℝ E)
    {K : Set X} (hK : IsProperConvexCone K) {r R : ℝ} (hr : 0 < r) (hH3 : HypH3 E K r R) :
    nehariConeAnnulus E K r R =
      (fun u : X ↦ nehariRayScale E K r R hH3 u • u) '' (K \ {(0 : X)}) := by
  ext w
  constructor
  · intro hw
    have hw_ne : w ≠ 0 := ne_zero_of_mem_nehariConeAnnulus hr hw
    refine ⟨w, ⟨hw.1.1, hw_ne⟩, ?_⟩
    dsimp only
    rw [nehariRayScale_eq_one_of_mem hE hr hH3 hw, one_smul]
  · rintro ⟨u, hu, rfl⟩
    exact nehariRayScale_smul_mem_nehariConeAnnulus hE hK hr.le hH3 hu

/-- Under `(H3)` and nondegeneracy `(K \ {0}).Nonempty`, `nehariConeAnnulus E K r R` is nonempty
(when `0 ≤ r` and `E` is differentiable), under standard Lean axioms. -/
theorem nonempty_nehariConeAnnulus {E : X → ℝ} (hE : Differentiable ℝ E) {K : Set X}
    (hK : IsProperConvexCone K) (hK_ne : (K \ {(0 : X)}).Nonempty) {r R : ℝ} (hr : 0 ≤ r)
    (hH3 : HypH3 E K r R) :
    (nehariConeAnnulus E K r R).Nonempty := by
  obtain ⟨u, hu⟩ := hK_ne
  exact ⟨nehariRayScale E K r R hH3 u • u,
    nehariRayScale_smul_mem_nehariConeAnnulus hE hK hr hH3 hu⟩

end RayScaleAPI

end Hypotheses

/-! ### Continuity of `nehariRayScale` and main theorems -/

section MainTheorems

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Continuity of the ray scaling `nehariRayScale E K r R hH3` on `K \ {0}` for a `C^1`
functional `E`, under standard Lean axioms. Cone structure and geometry of `X` are not needed
for this lemma. -/
theorem lemma_lc {E : X → ℝ} (hE : ContDiff ℝ 1 E) {K : Set X} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hH3 : HypH3 E K r R) :
    ContinuousOn (nehariRayScale E K r R hH3) (K \ {(0 : X)}) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro v w hv
  let u : X := w.1
  have hu : u ∈ K \ {(0 : X)} := w.2
  have hu_ne : u ≠ 0 := hu.2
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hR_pos : 0 < R := hr.trans hrR
  let u_k : ℕ → X := fun k ↦ (v k).1
  have hu_k : ∀ k : ℕ, u_k k ∈ K \ {(0 : X)} := fun k ↦ (v k).2
  have hu_tend : Tendsto u_k atTop (𝓝 u) := (continuous_subtype_val.tendsto w).comp hv
  have hnorm_tend : Tendsto (fun k ↦ ‖u_k k‖) atTop (𝓝 ‖u‖) := hu_tend.norm
  have hr_tend : Tendsto (fun k ↦ r / ‖u_k k‖) atTop (𝓝 (r / ‖u‖)) :=
    tendsto_const_nhds.div hnorm_tend hu_norm_pos.ne'
  have hR_tend : Tendsto (fun k ↦ R / ‖u_k k‖) atTop (𝓝 (R / ‖u‖)) :=
    tendsto_const_nhds.div hnorm_tend hu_norm_pos.ne'
  have hlow_lt : r / (2 * ‖u‖) < r / ‖u‖ := by
    have : r / ‖u‖ / 2 < r / ‖u‖ := half_lt_self (div_pos hr hu_norm_pos)
    simpa [div_mul_eq_div_div_swap] using this
  have hhigh_lt : R / ‖u‖ < 2 * R / ‖u‖ := by
    have : R / ‖u‖ < 2 * (R / ‖u‖) := lt_two_mul_self (div_pos hR_pos hu_norm_pos)
    simpa [mul_div_assoc] using this
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    ((hr_tend.eventually (Ioi_mem_nhds hlow_lt)).and
      (hR_tend.eventually (Iio_mem_nhds hhigh_lt)))
  let s := nehariRayScale E K r R hH3
  change Tendsto (fun k ↦ s (u_k k)) atTop (𝓝 (s u))
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hinf⟩ := hnot
  choose nxt hnxt using hinf
  let ψ : ℕ → ℕ := Nat.rec (nxt k₀) (fun _ prev ↦ nxt (prev + 1))
  have hψ_ge_k0 : ∀ n : ℕ, k₀ ≤ ψ n := by
    intro n
    induction n with
    | zero => exact (hnxt k₀).1
    | succ n ih => exact ih.trans (Nat.le_trans (Nat.le_succ _) (hnxt (ψ n + 1)).1)
  have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (ψ n)) (hnxt (ψ n + 1)).1
  have hψ_dist : ∀ n : ℕ, ε ≤ dist (s (u_k (ψ n))) (s u) := fun n ↦ by
    cases n with
    | zero => exact (hnxt k₀).2
    | succ n => exact (hnxt (ψ n + 1)).2
  have hψ_mem : ∀ n : ℕ, s (u_k (ψ n)) ∈ Set.Icc (r / (2 * ‖u‖)) (2 * R / ‖u‖) := by
    intro n
    have hbounds := hk₀ (ψ n) (hψ_ge_k0 n)
    have hs_mem := nehariRayScale_mem_Ioo hH3 (hu_k (ψ n))
    exact ⟨hbounds.1.le.trans hs_mem.1.le, hs_mem.2.le.trans hbounds.2.le⟩
  obtain ⟨s_lim, -, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hψ_mem
  let sub : ℕ → ℕ := fun n ↦ ψ (φ n)
  have hsub_tend : Tendsto sub atTop atTop := hψ_strict.tendsto_atTop.comp hφ_mono.tendsto_atTop
  have hu_sub : Tendsto (fun n ↦ u_k (sub n)) atTop (𝓝 u) := hu_tend.comp hsub_tend
  have hr_sub : Tendsto (fun n ↦ r / ‖u_k (sub n)‖) atTop (𝓝 (r / ‖u‖)) :=
    hr_tend.comp hsub_tend
  have hR_sub : Tendsto (fun n ↦ R / ‖u_k (sub n)‖) atTop (𝓝 (R / ‖u‖)) :=
    hR_tend.comp hsub_tend
  have hs_lo : r / ‖u‖ ≤ s_lim := le_of_tendsto_of_tendsto hr_sub hφ_tend
    (Eventually.of_forall fun n ↦ (nehariRayScale_mem_Ioo hH3 (hu_k (sub n))).1.le)
  have hs_hi : s_lim ≤ R / ‖u‖ := le_of_tendsto_of_tendsto hφ_tend hR_sub
    (Eventually.of_forall fun n ↦ (nehariRayScale_mem_Ioo hH3 (hu_k (sub n))).2.le)
  have hderiv_cont : Continuous (fun p : ℝ × X ↦ fderiv ℝ E (p.1 • p.2) p.2) :=
    (hE.continuous_fderiv_apply one_ne_zero).comp
      ((continuous_fst.smul continuous_snd).prodMk continuous_snd)
  have hderiv_tend :
      Tendsto (fun n ↦ fderiv ℝ E (s (u_k (sub n)) • u_k (sub n)) (u_k (sub n)))
        atTop (𝓝 (fderiv ℝ E (s_lim • u) u)) :=
    (hderiv_cont.tendsto (s_lim, u)).comp (hφ_tend.prodMk_nhds hu_sub)
  have hderiv_zero :
      ∀ n : ℕ, fderiv ℝ E (s (u_k (sub n)) • u_k (sub n)) (u_k (sub n)) = 0 :=
    fun n ↦ fderiv_nehariRayScale_smul_self hE.differentiable_one hH3 (hu_k (sub n))
  have hderiv_lim : fderiv ℝ E (s_lim • u) u = 0 :=
    tendsto_nhds_unique hderiv_tend (by simp only [hderiv_zero]; exact tendsto_const_nhds)
  have hs_lim_eq : s_lim = s u := by
    refine eq_nehariRayScale_of_mem_Icc_deriv_eq_zero hH3 hu ⟨hs_lo, hs_hi⟩ ?_
    rw [deriv_rayEnergy_of_contDiff hE]
    exact hderiv_lim
  have hdist_tend :
      Tendsto (fun n ↦ dist (s (u_k (sub n))) (s u)) atTop (𝓝 (dist s_lim (s u))) :=
    (continuous_id.dist continuous_const).tendsto s_lim |>.comp hφ_tend
  rw [hs_lim_eq, dist_self] at hdist_tend
  have heps_le : ε ≤ 0 :=
    ge_of_tendsto hdist_tend (Eventually.of_forall fun n ↦ hψ_dist (φ n))
  linarith

private def nehariInnerRegion (E : X → ℝ) (K : Set X) (r R : ℝ) : Set ↥K :=
  {w : ↥K | ∃ u ∈ nehariConeAnnulus E K r R, ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ w.1 = σ • u}

private lemma nehariInnerRegion_zero_mem {E : X → ℝ} (hE : ContDiff ℝ 1 E) {K : Set X}
    (hK : IsProperConvexCone K) (hK_ne : (K \ {(0 : X)}).Nonempty) {r R : ℝ} (hr : 0 < r)
    (hH3 : HypH3 E K r R) :
    (⟨0, hK.zero_mem⟩ : ↥K) ∈ nehariInnerRegion E K r R := by
  obtain ⟨u, hu⟩ := nonempty_nehariConeAnnulus hE.differentiable_one hK hK_ne hr.le hH3
  exact ⟨u, hu, 0, le_rfl, zero_lt_one, by simp⟩

private lemma nehariInnerRegion_isBounded {E : X → ℝ} {K : Set X} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    Bornology.IsBounded (((↑) : ↥K → X) '' nehariInnerRegion E K r R) := by
  have hR_pos : 0 < R := hr.trans hrR
  refine (Metric.isBounded_ball (x := (0 : X)) (r := R)).subset ?_
  rintro _ ⟨w, ⟨u, hu, σ, hσ0, hσ1, hwu⟩, rfl⟩
  rw [Metric.mem_ball, dist_zero_right, hwu, norm_smul, Real.norm_of_nonneg hσ0]
  have h1 : σ * ‖u‖ ≤ σ * R := mul_le_mul_of_nonneg_left hu.1.2.2 hσ0
  have h2 : σ * R < 1 * R := mul_lt_mul_of_pos_right hσ1 hR_pos
  linarith

private lemma mem_nehariInnerRegion_iff_one_lt_scale {E : X → ℝ} (hE : ContDiff ℝ 1 E)
    {K : Set X} (hK : IsProperConvexCone K) {r R : ℝ} (hr : 0 < r) (hH3 : HypH3 E K r R)
    {w : ↥K} (hw_ne : w.1 ≠ 0) :
    w ∈ nehariInnerRegion E K r R ↔ 1 < nehariRayScale E K r R hH3 w.1 := by
  have hw_mem : w.1 ∈ K \ {(0 : X)} := ⟨w.2, hw_ne⟩
  constructor
  · rintro ⟨u, hu, σ, hσ0, hσ1, hwu⟩
    have hσ_pos : 0 < σ := by
      refine lt_of_le_of_ne hσ0 fun h0 ↦ ?_
      rw [← h0, zero_smul] at hwu
      exact hw_ne hwu
    have hu_mem : u ∈ K \ {(0 : X)} := ⟨hu.1.1, ne_zero_of_mem_nehariConeAnnulus hr hu⟩
    have hs_smul : nehariRayScale E K r R hH3 w.1 = nehariRayScale E K r R hH3 u / σ := by
      rw [hwu]
      exact nehariRayScale_smul hE.differentiable_one hK hH3 hu_mem hσ_pos
    rw [hs_smul, nehariRayScale_eq_one_of_mem hE.differentiable_one hr hH3 hu]
    exact (one_lt_div hσ_pos).mpr hσ1
  · intro hs_gt
    have hs_pos : 0 < nehariRayScale E K r R hH3 w.1 := zero_lt_one.trans hs_gt
    refine ⟨nehariRayScale E K r R hH3 w.1 • w.1,
      nehariRayScale_smul_mem_nehariConeAnnulus hE.differentiable_one hK hr.le hH3 hw_mem,
      (nehariRayScale E K r R hH3 w.1)⁻¹, (inv_pos.mpr hs_pos).le,
      inv_lt_one_of_one_lt₀ hs_gt, ?_⟩
    rw [smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]

private lemma preimage_ball_subset_nehariInnerRegion {E : X → ℝ} (hE : ContDiff ℝ 1 E)
    {K : Set X} (hK : IsProperConvexCone K) (hK_ne : (K \ {(0 : X)}).Nonempty)
    {r R : ℝ} (hr : 0 < r) (hH3 : HypH3 E K r R) :
    ((↑) : ↥K → X) ⁻¹' Metric.ball (0 : X) r ⊆ nehariInnerRegion E K r R := by
  intro w hw
  rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hw
  rcases eq_or_ne w.1 0 with hw0 | hw_ne
  · have hwz : w = ⟨0, hK.zero_mem⟩ := Subtype.ext hw0
    rw [hwz]
    exact nehariInnerRegion_zero_mem hE hK hK_ne hr hH3
  · have hs_gt : 1 < nehariRayScale E K r R hH3 w.1 :=
      ((one_lt_div (norm_pos_iff.mpr hw_ne)).mpr hw).trans
        (nehariRayScale_mem_Ioo hH3 ⟨w.2, hw_ne⟩).1
    exact (mem_nehariInnerRegion_iff_one_lt_scale hE hK hr hH3 hw_ne).mpr hs_gt

private lemma isOpen_nehariInnerRegion {E : X → ℝ} (hE : ContDiff ℝ 1 E)
    {K : Set X} (hK : IsProperConvexCone K) (hK_ne : (K \ {(0 : X)}).Nonempty)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hH3 : HypH3 E K r R) :
    IsOpen (nehariInnerRegion E K r R) := by
  let S : Set ↥K := {w : ↥K | w.1 ≠ 0}
  have hS_open : IsOpen S := by
    have heq : S = ((↑) : ↥K → X) ⁻¹' ({(0 : X)}ᶜ) := rfl
    rw [heq]
    exact isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
  let f : ↥S → ℝ := fun w ↦ nehariRayScale E K r R hH3 w.1.1
  have hf_cont : Continuous f := by
    have hres : Continuous ((K \ {(0 : X)}).domRestrict (nehariRayScale E K r R hH3)) :=
      continuousOn_iff_continuous_domRestrict.mp (lemma_lc hE hr hrR hH3)
    let g : ↥S → ↥(K \ {(0 : X)}) := fun w ↦ ⟨w.1.1, w.1.2, w.2⟩
    have hg_cont : Continuous g := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact hres.comp hg_cont
  have hpart2_open : IsOpen (((↑) : ↥S → ↥K) '' (f ⁻¹' Set.Ioi 1)) :=
    hS_open.isOpenMap_subtype_val _ (isOpen_Ioi.preimage hf_cont)
  have hpart1_open : IsOpen (((↑) : ↥K → X) ⁻¹' Metric.ball (0 : X) r) :=
    Metric.isOpen_ball.preimage continuous_subtype_val
  have heq_union :
      nehariInnerRegion E K r R =
        (((↑) : ↥K → X) ⁻¹' Metric.ball (0 : X) r) ∪
          (((↑) : ↥S → ↥K) '' (f ⁻¹' Set.Ioi 1)) := by
    ext w
    constructor
    · intro hw
      rcases eq_or_ne w.1 0 with hw0 | hw_ne
      · left
        rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, hw0, norm_zero]
        exact hr
      · right
        refine ⟨⟨w, hw_ne⟩, ?_, rfl⟩
        exact (mem_nehariInnerRegion_iff_one_lt_scale hE hK hr hH3 hw_ne).mp hw
    · rintro (hw1 | ⟨⟨w', hw'_ne⟩, hw2, rfl⟩)
      · exact preimage_ball_subset_nehariInnerRegion hE hK hK_ne hr hH3 hw1
      · exact (mem_nehariInnerRegion_iff_one_lt_scale hE hK hr hH3 hw'_ne).mpr hw2
  rw [heq_union]
  exact hpart1_open.union hpart2_open

private lemma frontier_nehariInnerRegion_eq {E : X → ℝ} (hE : ContDiff ℝ 1 E)
    {K : Set X} (hK : IsProperConvexCone K) (hK_ne : (K \ {(0 : X)}).Nonempty)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hH3 : HypH3 E K r R) :
    frontier (nehariInnerRegion E K r R) = {w : ↥K | w.1 ∈ nehariConeAnnulus E K r R} := by
  have hV_open := isOpen_nehariInnerRegion hE hK hK_ne hr hrR hH3
  rw [frontier, hV_open.interior_eq]
  ext w
  constructor
  · rintro ⟨hw_cl, hw_not⟩
    have hw_not_ball : w ∉ ((↑) : ↥K → X) ⁻¹' Metric.ball (0 : X) r := fun hb ↦
      hw_not (preimage_ball_subset_nehariInnerRegion hE hK hK_ne hr hH3 hb)
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, not_lt] at hw_not_ball
    have hw_ne : w.1 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw_not_ball
      linarith
    have hs_le : nehariRayScale E K r R hH3 w.1 ≤ 1 := by
      by_contra hgt
      rw [not_le] at hgt
      exact hw_not ((mem_nehariInnerRegion_iff_one_lt_scale hE hK hr hH3 hw_ne).mpr hgt)
    obtain ⟨w_n, hw_n_mem, hw_n_tend⟩ := mem_closure_iff_seq_limit.mp hw_cl
    let S : Set ↥K := {y : ↥K | y.1 ≠ 0}
    have hS_open : IsOpen S := by
      have heq : S = ((↑) : ↥K → X) ⁻¹' ({(0 : X)}ᶜ) := rfl
      rw [heq]
      exact isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hw_n_tend.eventually (hS_open.mem_nhds hw_ne))
    let y_n : ℕ → ↥(K \ {(0 : X)}) :=
      fun k ↦ ⟨(w_n (k + N)).1, (w_n (k + N)).2, hN (k + N) (Nat.le_add_left N k)⟩
    have hy_tend : Tendsto y_n atTop (𝓝 (⟨w.1, w.2, hw_ne⟩ : ↥(K \ {(0 : X)}))) := by
      rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
      exact ((continuous_subtype_val.tendsto w).comp hw_n_tend).comp (tendsto_add_atTop_nat N)
    have hs_res : Continuous ((K \ {(0 : X)}).domRestrict (nehariRayScale E K r R hH3)) :=
      continuousOn_iff_continuous_domRestrict.mp (lemma_lc hE hr hrR hH3)
    have hs_tend :
        Tendsto (fun k : ℕ ↦ nehariRayScale E K r R hH3 (y_n k).1) atTop
          (𝓝 (nehariRayScale E K r R hH3 w.1)) :=
      (hs_res.tendsto ⟨w.1, w.2, hw_ne⟩).comp hy_tend
    have hs_ge : 1 ≤ nehariRayScale E K r R hH3 w.1 := by
      refine ge_of_tendsto hs_tend (Eventually.of_forall fun k ↦ ?_)
      have hne_k : (w_n (k + N)).1 ≠ 0 := hN (k + N) (Nat.le_add_left N k)
      exact ((mem_nehariInnerRegion_iff_one_lt_scale hE hK hr hH3 hne_k).mp
        (hw_n_mem (k + N))).le
    have hs_eq : nehariRayScale E K r R hH3 w.1 = 1 := le_antisymm hs_le hs_ge
    change w.1 ∈ nehariConeAnnulus E K r R
    have hmem := nehariRayScale_smul_mem_nehariConeAnnulus hE.differentiable_one hK hr.le hH3
      ⟨w.2, hw_ne⟩
    rwa [hs_eq, one_smul] at hmem
  · intro hw
    change w.1 ∈ nehariConeAnnulus E K r R at hw
    have hw_ne : w.1 ≠ 0 := ne_zero_of_mem_nehariConeAnnulus hr hw
    have hs_eq : nehariRayScale E K r R hH3 w.1 = 1 :=
      nehariRayScale_eq_one_of_mem hE.differentiable_one hr hH3 hw
    have hw_not : w ∉ nehariInnerRegion E K r R := by
      intro hin
      have h1 := (mem_nehariInnerRegion_iff_one_lt_scale hE hK hr hH3 hw_ne).mp hin
      linarith
    have hfac_nonneg : ∀ n : ℕ, 0 ≤ (1 : ℝ) - 1 / ((n : ℝ) + 2) := fun n ↦
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
    have hfac_lt : ∀ n : ℕ, (1 : ℝ) - 1 / ((n : ℝ) + 2) < 1 := fun n ↦
      sub_lt_self _ (by positivity)
    let seq : ℕ → ↥K :=
      fun n ↦ ⟨(1 - 1 / ((n : ℝ) + 2)) • w.1, hK.smul_mem (hfac_nonneg n) w.2⟩
    have hseq_mem : ∀ n : ℕ, seq n ∈ nehariInnerRegion E K r R := fun n ↦
      ⟨w.1, hw, 1 - 1 / ((n : ℝ) + 2), hfac_nonneg n, hfac_lt n, rfl⟩
    have hdiv_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp; ring_nf
    have hseq_tend : Tendsto seq atTop (𝓝 w) := by
      rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
      have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub hdiv_tend
      rw [sub_zero] at hsub
      have hsm := hsub.smul (tendsto_const_nhds (x := w.1))
      rwa [one_smul] at hsm
    exact ⟨mem_closure_of_tendsto hseq_tend (Eventually.of_forall hseq_mem), hw_not⟩

/-- **Existence and conical localization of a critical point**: under hypotheses `(H1)`--`(H3)`
for `T = nehariFixedPointOp φ hφ h_refl h_sv E` on a proper closed convex cone `K` with
`(K \ {0}).Nonempty` and `0 < r < R`, there exists `uStar ∈ nehariConeAnnulus E K r R` such that
`fderiv ℝ E uStar = 0`, under standard Lean axioms. -/
theorem theorem_t1
    {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    [NormedSpace.IsLocallyUniformlyConvex X]
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton)
    {E : X → ℝ} (hE : ContDiff ℝ 1 E)
    {K : Set X} (hK : IsProperConvexCone K) (hK_ne : (K \ {(0 : X)}).Nonempty)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hH1 : HypH1 (nehariFixedPointOp φ hφ h_refl h_sv E) K)
    (hH2 : HypH2 (nehariFixedPointOp φ hφ h_refl h_sv E) E K r R)
    (hH3 : HypH3 E K r R) :
    ∃ uStar ∈ nehariConeAnnulus E K r R, fderiv ℝ E uStar = 0 := by
  let T := nehariFixedPointOp φ hφ h_refl h_sv E
  let V := nehariInnerRegion E K r R
  have hV_open : IsOpen V := isOpen_nehariInnerRegion hE hK hK_ne hr hrR hH3
  have hV_bdd : Bornology.IsBounded (((↑) : ↥K → X) '' V) :=
    nehariInnerRegion_isBounded hr hrR
  have hV_zero : (⟨0, hK.zero_mem⟩ : ↥K) ∈ V :=
    nehariInnerRegion_zero_mem hE hK hK_ne hr hH3
  have hcl_sub_K : ((↑) : ↥K → X) '' closure V ⊆ K := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  have hT_maps : Set.MapsTo T (((↑) : ↥K → X) '' closure V) K :=
    hH1.mapsTo.mono_left hcl_sub_K
  have hT_cont : ContinuousOn T (((↑) : ↥K → X) '' closure V) :=
    hH1.continuous.continuousOn
  have hcl_bdd : Bornology.IsBounded (((↑) : ↥K → X) '' closure V) :=
    hV_bdd.closure.subset (image_closure_subset_closure_image continuous_subtype_val)
  have hT_compact : IsCompact (closure (T '' (((↑) : ↥K → X) '' closure V))) :=
    hH1.isCompletelyContinuous.isCompact_closure_image hcl_bdd
  have hne_N : (nehariConeAnnulus E K r R).Nonempty :=
    nonempty_nehariConeAnnulus hE.differentiable_one hK hK_ne hr.le hH3
  obtain ⟨δ, hδ, hT_ge_N⟩ := (hypH2_iff_exists_pos_le hne_N).mp hH2
  have hfront : frontier V = {w : ↥K | w.1 ∈ nehariConeAnnulus E K r R} :=
    frontier_nehariInnerRegion_eq hE hK hK_ne hr hrR hH3
  have hT_ge : ∀ x ∈ frontier V, δ ≤ ‖T x.1‖ := by
    intro x hx
    rw [hfront] at hx
    exact hT_ge_N x.1 hx
  obtain ⟨lam, hlam, x₀, hx₀_front, hx₀_eq⟩ := krasnoselskii_ladyzhenskaya_rel
    hK hK_ne hV_open hV_bdd hV_zero hT_maps hT_cont hT_compact hδ hT_ge
  let uStar : X := x₀.1
  have huStar_mem : uStar ∈ nehariConeAnnulus E K r R := by
    rw [hfront] at hx₀_front
    exact hx₀_front
  let μ : ℝ := lam⁻¹
  have hTu : T uStar = μ • uStar := by
    have h1 := congrArg (lam⁻¹ • ·) hx₀_eq.symm
    rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul] at h1
    exact h1
  have hNu : nehariDualOp φ hφ E uStar = dualityMapPhi φ hφ (μ • uStar) := by
    dsimp only [T] at hTu
    rw [← dualityMapPhi_nehariFixedPointOp φ hφ h_refl h_sv E uStar, hTu]
  have hfderiv_eq : fderiv ℝ E uStar = dualityMapPhi φ hφ uStar - dualityMapPhi φ hφ (μ • uStar) :=
    by
    rw [← hNu, nehariDualOp_def]
    abel
  have hpair_u : (dualityMapPhi φ hφ uStar - dualityMapPhi φ hφ (μ • uStar)) uStar = 0 := by
    rw [← hfderiv_eq]
    exact huStar_mem.2
  have hpair_diff :
      (dualityMapPhi φ hφ uStar - dualityMapPhi φ hφ (μ • uStar)) (uStar - μ • uStar) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, hpair_u, mul_zero, sub_zero]
  have hu_eq_mu : uStar = μ • uStar := by
    by_contra hne
    have hpos := dualityMapPhi_strictMono (X := X) hφ hne
    rw [hpair_diff] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨uStar, huStar_mem, ?_⟩
  rw [hfderiv_eq, ← hu_eq_mu, sub_self]

/-- Strict norm-shell localization corollary of `theorem_t1`: the critical point `uStar` lies
in `coneAnnulus K r R` with strict inequalities `r < ‖uStar‖` and `‖uStar‖ < R`, under standard
Lean axioms. -/
theorem theorem_t1_strict_norm
    {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    [NormedSpace.IsLocallyUniformlyConvex X]
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton)
    {E : X → ℝ} (hE : ContDiff ℝ 1 E)
    {K : Set X} (hK : IsProperConvexCone K) (hK_ne : (K \ {(0 : X)}).Nonempty)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hH1 : HypH1 (nehariFixedPointOp φ hφ h_refl h_sv E) K)
    (hH2 : HypH2 (nehariFixedPointOp φ hφ h_refl h_sv E) E K r R)
    (hH3 : HypH3 E K r R) :
    ∃ uStar ∈ coneAnnulus K r R, r < ‖uStar‖ ∧ ‖uStar‖ < R ∧ fderiv ℝ E uStar = 0 := by
  obtain ⟨uStar, huStar, hcrit⟩ := theorem_t1 hφ h_refl h_sv hE hK hK_ne hr hrR hH1 hH2 hH3
  obtain ⟨hlo, hhi⟩ := norm_mem_Ioo_of_mem_nehariConeAnnulus hE.differentiable_one hr hH3 huStar
  exact ⟨uStar, huStar.1, hlo, hhi, hcrit⟩

/-- **Multiplicity principle, finite case**: under `(H1)` and finitely many disjoint annular
pairs `0 < r k < R k` (`R k < r (k + 1)`) each satisfying `(H2)` and `(H3)`, there exist `m`
distinct critical points in `K` with strictly increasing norms in `(r k, R k)`, under standard
Lean axioms. -/
theorem theorem_t2_part1
    {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    [NormedSpace.IsLocallyUniformlyConvex X]
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton)
    {E : X → ℝ} (hE : ContDiff ℝ 1 E)
    {K : Set X} (hK : IsProperConvexCone K) (hK_ne : (K \ {(0 : X)}).Nonempty)
    (hH1 : HypH1 (nehariFixedPointOp φ hφ h_refl h_sv E) K)
    {m : ℕ} {r R : Fin m → ℝ}
    (hr_pos : ∀ k : Fin m, 0 < r k) (hrR : ∀ k : Fin m, r k < R k)
    (hR_lt : ∀ k : ℕ, ∀ hk : k + 1 < m, R ⟨k, Nat.lt_of_succ_lt hk⟩ < r ⟨k + 1, hk⟩)
    (hH2 : ∀ k : Fin m, HypH2 (nehariFixedPointOp φ hφ h_refl h_sv E) E K (r k) (R k))
    (hH3 : ∀ k : Fin m, HypH3 E K (r k) (R k)) :
    ∃ xStar : Fin m → X,
      (∀ k : Fin m, fderiv ℝ E (xStar k) = 0 ∧ xStar k ∈ K ∧
        r k < ‖xStar k‖ ∧ ‖xStar k‖ < R k) ∧
      StrictMono (fun k : Fin m ↦ ‖xStar k‖) ∧ Function.Injective xStar := by
  have hex : ∀ k : Fin m,
      ∃ x : X, fderiv ℝ E x = 0 ∧ x ∈ K ∧ r k < ‖x‖ ∧ ‖x‖ < R k := fun k ↦ by
    obtain ⟨x, hx_ann, hlo, hhi, hcrit⟩ := theorem_t1_strict_norm hφ h_refl h_sv hE hK hK_ne
      (hr_pos k) (hrR k) hH1 (hH2 k) (hH3 k)
    exact ⟨x, hcrit, hx_ann.1, hlo, hhi⟩
  choose xStar hxStar using hex
  have hR_lt_r : ∀ {i j : Fin m}, i < j → R i < r j := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i < j at hij
    induction j with
    | zero => exact absurd hij (Nat.not_lt_zero i)
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hij' | rfl
      · have hj' : j < m := Nat.lt_of_succ_lt hj
        exact ((ih hj' hij').trans (hrR ⟨j, hj'⟩)).trans (hR_lt j hj)
      · exact hR_lt i hj
  have hmono : StrictMono (fun k : Fin m ↦ ‖xStar k‖) := fun i j hij ↦
    ((hxStar i).2.2.2.trans (hR_lt_r hij)).trans (hxStar j).2.2.1
  have hinj : Function.Injective xStar := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hmono h).ne (congrArg norm hij)
    · exact (hmono h).ne' (congrArg norm hij)
  exact ⟨xStar, hxStar, hmono, hinj⟩

/-- **Multiplicity principle, unbounded sequence case**: under `(H1)` and an increasing sequence
of annular pairs `0 < r k < R k < r (k + 1)` with `r k → ∞`, each satisfying `(H2)` and `(H3)`,
there exists a sequence of distinct critical points in `K` with `r k < ‖xStar k‖ < R k` and
`‖xStar k‖ → ∞`, under standard Lean axioms. -/
theorem theorem_t2_part2
    {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    [NormedSpace.IsLocallyUniformlyConvex X]
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton)
    {E : X → ℝ} (hE : ContDiff ℝ 1 E)
    {K : Set X} (hK : IsProperConvexCone K) (hK_ne : (K \ {(0 : X)}).Nonempty)
    (hH1 : HypH1 (nehariFixedPointOp φ hφ h_refl h_sv E) K)
    {r R : ℕ → ℝ}
    (hr_pos : ∀ k : ℕ, 0 < r k) (hrR : ∀ k : ℕ, r k < R k) (hR_lt : ∀ k : ℕ, R k < r (k + 1))
    (hr_tend : Tendsto r atTop atTop)
    (hH2 : ∀ k : ℕ, HypH2 (nehariFixedPointOp φ hφ h_refl h_sv E) E K (r k) (R k))
    (hH3 : ∀ k : ℕ, HypH3 E K (r k) (R k)) :
    ∃ xStar : ℕ → X,
      (∀ k : ℕ, fderiv ℝ E (xStar k) = 0 ∧ xStar k ∈ K ∧
        r k < ‖xStar k‖ ∧ ‖xStar k‖ < R k) ∧
      StrictMono (fun k : ℕ ↦ ‖xStar k‖) ∧ Function.Injective xStar ∧
      Tendsto (fun k : ℕ ↦ ‖xStar k‖) atTop atTop := by
  have hex : ∀ k : ℕ,
      ∃ x : X, fderiv ℝ E x = 0 ∧ x ∈ K ∧ r k < ‖x‖ ∧ ‖x‖ < R k := fun k ↦ by
    obtain ⟨x, hx_ann, hlo, hhi, hcrit⟩ := theorem_t1_strict_norm hφ h_refl h_sv hE hK hK_ne
      (hr_pos k) (hrR k) hH1 (hH2 k) (hH3 k)
    exact ⟨x, hcrit, hx_ann.1, hlo, hhi⟩
  choose xStar hxStar using hex
  have hmono : StrictMono (fun k : ℕ ↦ ‖xStar k‖) := strictMono_nat_of_lt_succ fun k ↦
    ((hxStar k).2.2.2.trans (hR_lt k)).trans (hxStar (k + 1)).2.2.1
  have hinj : Function.Injective xStar := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hmono h).ne (congrArg norm hij)
    · exact (hmono h).ne' (congrArg norm hij)
  have htend : Tendsto (fun k : ℕ ↦ ‖xStar k‖) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hxStar k).2.2.1.le) hr_tend
  exact ⟨xStar, hxStar, hmono, hinj, htend⟩

/-- **Multiplicity principle, zero-accumulating sequence case**: under `(H1)` and a decreasing
sequence of annular pairs `0 < R (k + 1) < r k < R k` with `R k → 0`, each satisfying `(H2)`
and `(H3)`, there exists a sequence of distinct critical points in `K` with
`r k < ‖xStar k‖ < R k` and `xStar k → 0`, under standard Lean axioms. -/
theorem theorem_t2_part3
    {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    [NormedSpace.IsLocallyUniformlyConvex X]
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton)
    {E : X → ℝ} (hE : ContDiff ℝ 1 E)
    {K : Set X} (hK : IsProperConvexCone K) (hK_ne : (K \ {(0 : X)}).Nonempty)
    (hH1 : HypH1 (nehariFixedPointOp φ hφ h_refl h_sv E) K)
    {r R : ℕ → ℝ}
    (hR_pos : ∀ k : ℕ, 0 < R (k + 1)) (hR_lt : ∀ k : ℕ, R (k + 1) < r k)
    (hrR : ∀ k : ℕ, r k < R k)
    (hR_tend : Tendsto R atTop (𝓝 0))
    (hH2 : ∀ k : ℕ, HypH2 (nehariFixedPointOp φ hφ h_refl h_sv E) E K (r k) (R k))
    (hH3 : ∀ k : ℕ, HypH3 E K (r k) (R k)) :
    ∃ xStar : ℕ → X,
      (∀ k : ℕ, fderiv ℝ E (xStar k) = 0 ∧ xStar k ∈ K ∧
        r k < ‖xStar k‖ ∧ ‖xStar k‖ < R k) ∧
      StrictAnti (fun k : ℕ ↦ ‖xStar k‖) ∧ Function.Injective xStar ∧
      Tendsto xStar atTop (𝓝 0) := by
  have hex : ∀ k : ℕ,
      ∃ x : X, fderiv ℝ E x = 0 ∧ x ∈ K ∧ r k < ‖x‖ ∧ ‖x‖ < R k := fun k ↦ by
    obtain ⟨x, hx_ann, hlo, hhi, hcrit⟩ := theorem_t1_strict_norm hφ h_refl h_sv hE hK hK_ne
      ((hR_pos k).trans (hR_lt k)) (hrR k) hH1 (hH2 k) (hH3 k)
    exact ⟨x, hcrit, hx_ann.1, hlo, hhi⟩
  choose xStar hxStar using hex
  have hanti : StrictAnti (fun k : ℕ ↦ ‖xStar k‖) := strictAnti_nat_of_succ_lt fun k ↦
    ((hxStar (k + 1)).2.2.2.trans (hR_lt k)).trans (hxStar k).2.2.1
  have hinj : Function.Injective xStar := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hanti h).ne (congrArg norm hij.symm)
    · exact (hanti h).ne' (congrArg norm hij.symm)
  have htend : Tendsto xStar atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR_tend
      (fun _ ↦ norm_nonneg _) (fun k ↦ (hxStar k).2.2.2.le)
  exact ⟨xStar, hxStar, hanti, hinj, htend⟩

end MainTheorems

/-! ### Non-vacuity witness -/

section NonVacuity

private lemma dualityMapPhi_id_real (u : ℝ) :
    dualityMapPhi id IsNormalizationFn.id u = u • ContinuousLinearMap.id ℝ ℝ := by
  have h_sv : ∀ x : ℝ, (dualitySetPhi id x).Subsingleton :=
    nonvacuity_dualityMapping.2.2.2.2.2.2.2.1
  symm
  refine eq_dualityMapPhi_of_mem_dualitySetPhi IsNormalizationFn.id (h_sv u) ?_
  rw [mem_dualitySetPhi_iff]
  refine ⟨?_, ?_⟩
  · simp [smul_eq_mul, Real.norm_eq_abs, abs_mul_abs_self]
  · rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
    rfl

private lemma hasDerivAt_quartic (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - x ^ 4 / 4) (u - u ^ 3) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := by
    have hpow := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
    convert hpow using 1
    ring
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 4) (u ^ 3) u := by
    have hpow := (hasDerivAt_pow 4 u).div_const (4 : ℝ)
    convert hpow using 1
    ring
  convert HasDerivAt.fun_sub h1 h2

private lemma fderiv_quartic_real (u : ℝ) :
    fderiv ℝ (fun x : ℝ ↦ x ^ 2 / 2 - x ^ 4 / 4) u =
      (u - u ^ 3) • ContinuousLinearMap.id ℝ ℝ := by
  ext
  have hd := (hasDerivAt_quartic u).hasFDerivAt.fderiv
  rw [hd]
  simp [smul_eq_mul, mul_comm]

private lemma nehariFixedPointOp_quartic_real
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ))
    (h_luc : NormedSpace.IsLocallyUniformlyConvex ℝ)
    (h_sv : ∀ x : ℝ, (dualitySetPhi id x).Subsingleton) (u : ℝ) :
    @nehariFixedPointOp ℝ _ _ id IsNormalizationFn.id h_refl h_luc h_sv
      (fun x : ℝ ↦ x ^ 2 / 2 - x ^ 4 / 4) u = u ^ 3 := by
  rw [@nehariFixedPointOp_def ℝ _ _ id IsNormalizationFn.id h_refl h_luc h_sv,
    nehariDualOp_def, dualityMapPhi_id_real, fderiv_quartic_real]
  have heq :
      u • ContinuousLinearMap.id ℝ ℝ - (u - u ^ 3) • ContinuousLinearMap.id ℝ ℝ =
        dualityMapPhi id IsNormalizationFn.id (u ^ 3) := by
    rw [dualityMapPhi_id_real, ← sub_smul]
    congr 1
    ring
  rw [heq, @dualityInvPhi_dualityMapPhi ℝ _ _ id IsNormalizationFn.id h_refl h_luc h_sv]

/-- Joint non-vacuity witness on `(ℝ, id, Set.Ici 0, 1 / 2, 2, x ↦ x ^ 2 / 2 - x ^ 4 / 4)`:
all hypotheses of `theorem_t1` (together with `CompleteSpace ℝ` and
`HasKadecKlee ℝ (StrongDual ℝ ℝ)`) hold simultaneously and produce the critical point
`uStar = 1`, under standard Lean axioms. -/
theorem nonvacuity_nehariCone :
    ∃ (φ : ℝ → ℝ) (hφ : IsNormalizationFn φ)
      (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ))
      (h_luc : NormedSpace.IsLocallyUniformlyConvex ℝ)
      (h_sv : ∀ x : ℝ, (dualitySetPhi φ x).Subsingleton)
      (E : ℝ → ℝ) (K : Set ℝ) (r R : ℝ),
      CompleteSpace ℝ ∧
      NormedSpace.HasKadecKlee ℝ (StrongDual ℝ ℝ) ∧
      ContDiff ℝ 1 E ∧
      IsProperConvexCone K ∧
      (K \ {(0 : ℝ)}).Nonempty ∧
      0 < r ∧ r < R ∧
      HypH1 (@nehariFixedPointOp ℝ _ _ φ hφ h_refl h_luc h_sv E) K ∧
      HypH2 (@nehariFixedPointOp ℝ _ _ φ hφ h_refl h_luc h_sv E) E K r R ∧
      HypH3 E K r R ∧
      (∃ uStar ∈ nehariConeAnnulus E K r R, fderiv ℝ E uStar = 0) := by
  have h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) :=
    nonvacuity_dualityMapping.2.2.2.2.1
  have h_luc : NormedSpace.IsLocallyUniformlyConvex ℝ :=
    NormedSpace.isLocallyUniformlyConvex_real
  have h_kk : NormedSpace.HasKadecKlee ℝ (StrongDual ℝ ℝ) :=
    nonvacuity_dualityMapping.2.2.2.2.2.2.1
  have h_sv : ∀ x : ℝ, (dualitySetPhi id x).Subsingleton :=
    nonvacuity_dualityMapping.2.2.2.2.2.2.2.1
  let E : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - x ^ 4 / 4
  let K : Set ℝ := Set.Ici (0 : ℝ)
  let r : ℝ := 1 / 2
  let R : ℝ := 2
  have hE : ContDiff ℝ 1 E :=
    ((contDiff_id.pow 2).div_const 2).sub ((contDiff_id.pow 4).div_const 4)
  have hK : IsProperConvexCone K := isProperConvexCone_Ici
  have hK_ne : (K \ {(0 : ℝ)}).Nonempty := ⟨1, zero_le_one, one_ne_zero⟩
  have hr : 0 < r := by norm_num [r]
  have hrR : r < R := by norm_num [r, R]
  have hT_eq :
      @nehariFixedPointOp ℝ _ _ id IsNormalizationFn.id h_refl h_luc h_sv E =
        fun u : ℝ ↦ u ^ 3 :=
    funext (@nehariFixedPointOp_quartic_real h_refl h_luc h_sv)
  have hH1 :
      HypH1 (@nehariFixedPointOp ℝ _ _ id IsNormalizationFn.id h_refl h_luc h_sv E) K := by
    rw [hypH1_iff, hT_eq]
    refine ⟨⟨continuous_pow 3, fun s hs ↦ ?_⟩, fun x hx ↦ pow_nonneg hx 3⟩
    obtain ⟨M, hM⟩ := isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hs
    have himg : IsCompact ((fun u : ℝ ↦ u ^ 3) '' closedBall (0 : ℝ) M) :=
      (isCompact_closedBall (0 : ℝ) M).image (continuous_pow 3)
    exact himg.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono hM) himg.isClosed)
  have hN_eq : nehariConeAnnulus E K r R = {(1 : ℝ)} := by
    ext u
    dsimp only [E, K]
    simp only [mem_nehariConeAnnulus_iff, mem_coneAnnulus_iff, mem_Ici, Real.norm_eq_abs,
      fderiv_quartic_real, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      mem_singleton_iff]
    constructor
    · rintro ⟨⟨hu0, hur, _⟩, hcrit⟩
      rw [abs_of_nonneg hu0] at hur
      have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num [r]) hur
      have hfac : u ^ 2 * (1 - u ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact absurd h0 (pow_ne_zero 2 hu_pos.ne')
      · nlinarith
    · rintro rfl
      simp [r, R]
      norm_num
  have hH2 :
      HypH2 (@nehariFixedPointOp ℝ _ _ id IsNormalizationFn.id h_refl h_luc h_sv E)
        E K r R := by
    rw [hypH2_iff, hT_eq, hN_eq]
    simp
  have hH3 : HypH3 E K r R := by
    intro u hu
    have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu.2)
    have hu_norm : ‖u‖ = u := Real.norm_of_nonneg hu_pos.le
    have hderiv_eq : ∀ σ : ℝ, deriv (rayEnergy E u) σ = (σ * u - (σ * u) ^ 3) * u := by
      intro σ
      rw [deriv_rayEnergy_of_contDiff hE, fderiv_quartic_real]
      simp [smul_eq_mul]
    refine ⟨u⁻¹, ?_, ?_, ?_, ?_⟩
    · rw [hu_norm, mem_Ioo, div_eq_mul_inv, div_eq_mul_inv]
      constructor
      · nlinarith [inv_pos.mpr hu_pos]
      · nlinarith [inv_pos.mpr hu_pos]
    · rw [hderiv_eq, inv_mul_cancel₀ hu_pos.ne']
      ring
    · intro σ hσ
      rw [hu_norm] at hσ
      have hσ_pos : 0 < σ := lt_of_lt_of_le (div_pos hr hu_pos) hσ.1
      have hσu_pos : 0 < σ * u := mul_pos hσ_pos hu_pos
      have hσu_lt : σ * u < 1 := by
        simpa [inv_mul_cancel₀ hu_pos.ne'] using mul_lt_mul_of_pos_right hσ.2 hu_pos
      rw [hderiv_eq]
      have hfac : 0 < 1 - (σ * u) ^ 2 := by nlinarith
      have heq : (σ * u - (σ * u) ^ 3) * u = (σ * u) * (1 - (σ * u) ^ 2) * u := by ring
      rw [heq]
      positivity
    · intro σ hσ
      have hσu_gt : 1 < σ * u := by
        simpa [inv_mul_cancel₀ hu_pos.ne'] using mul_lt_mul_of_pos_right hσ.1 hu_pos
      have hσu_pos : 0 < σ * u := zero_lt_one.trans hσu_gt
      rw [hderiv_eq]
      have hfac : 1 - (σ * u) ^ 2 < 0 := by nlinarith
      have heq : (σ * u - (σ * u) ^ 3) * u = (σ * u) * (1 - (σ * u) ^ 2) * u := by ring
      rw [heq]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hσu_pos hfac) hu_pos
  exact ⟨id, IsNormalizationFn.id, h_refl, h_luc, h_sv, E, K, r, R, inferInstance,
    h_kk, hE, hK, hK_ne, hr, hrR, hH1, hH2, hH3,
    @theorem_t1 ℝ _ _ id IsNormalizationFn.id h_refl h_luc h_sv E hE K hK hK_ne r R hr hrR
      hH1 hH2 hH3⟩

end NonVacuity

end Papers.arxiv_2505_08678
