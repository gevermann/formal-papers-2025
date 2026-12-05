module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svetlana Gorokhova, "On ortho and
   disjointly compact operators acting to Frechet spaces", arXiv:2512.09857,
   https://arxiv.org/abs/2512.09857. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Disjointly Compact and Disjointly Weakly Compact Operators

Formalization of Section 4 of Svetlana Gorokhova, *"On ortho and disjointly compact operators
acting to Fréchet spaces"*, `arXiv:2512.09857`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

We define disjoint sets (`IsDisjointSet`), disjoint bounded sequences (`IsDisjointBoundedSeq`),
disjointly compact (`d`-compact) operators into locally convex spaces (`IsDisjointlyCompact`), and
disjointly weakly compact (`d`-weakly compact) operators into normed spaces
(`IsDisjointlyWeaklyCompact`). We then prove the equivalence characterization for sets of linear
operators (and continuous linear operators) from a normed real Riesz space with solid norm (in
particular, any real Banach lattice) into a Fréchet space (`disjoint_compact_set_frechet_tfae`,
`disjoint_compact_set_clm_frechet_tfae`, and the countable-seminorm form
`disjoint_compact_set_withSeminorms_tfae`), deduce the single-operator characterization
(`isDisjointlyCompact_banach_tfae`), and verify intended-domain non-vacuity and sharpness on the
infinite-dimensional real Banach lattice `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations

- `IsDisjointSet`, `isDisjointSet_def`, `isDisjointSet_iff`
- `IsDisjointBoundedSeq`, `isDisjointBoundedSeq_def`, `isDisjointBoundedSeq_iff`
- `IsDisjointlyCompact`, `isDisjointlyCompact_def`, `isDisjointlyCompact_iff`,
  `isDisjointlyCompact_iff_continuous`, `isDisjointlyCompact_coe_clm_iff`
- `IsDisjointlyWeaklyCompact`, `isDisjointlyWeaklyCompact_def`, `isDisjointlyWeaklyCompact_iff`,
  `isDisjointlyWeaklyCompact_iff_of_continuous`, `isDisjointlyWeaklyCompact_coe_clm_iff`
- `disjoint_compact_set_frechet_tfae`, `disjoint_compact_set_clm_frechet_tfae`,
  `disjoint_compact_set_withSeminorms_tfae`
- `isDisjointlyCompact_banach_tfae`
- `not_finiteDimensional_lpTwo`, `lpTwoRankOneCLM`, `lpTwoRankOneCLM_apply`,
  `lpTwoRankOneCLM_ne_zero`, `isDisjointlyCompact_lpTwoRankOne`,
  `isDisjointlyWeaklyCompact_lpTwoRankOne`, `disjoint_compact_lpTwo_benchmark`,
  `not_isDisjointlyCompact_id_lpTwo`

## Source correspondence

- Section 4, Definition 4.1: `IsDisjointlyCompact`.
- Section 4, Proposition 4.1: `isDisjointlyCompact_banach_tfae`.
- Section 4, Theorem 4.1: `disjoint_compact_set_frechet_tfae`,
  `disjoint_compact_set_clm_frechet_tfae`, `disjoint_compact_set_withSeminorms_tfae`.
- Section 4, `d`-weakly compact operators: `IsDisjointlyWeaklyCompact`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2512_09857

/-! ### 1. Disjoint Sets and Disjoint Bounded Sequences -/

section DisjointDefs

/-- A subset `D` of a lattice-ordered group `E` is *disjoint* (`IsDisjointSet D`) if any two
distinct elements `x, y ∈ D` satisfy `|x| ⊓ |y| = 0`. -/
def IsDisjointSet {E : Type*} [AddCommGroup E] [Lattice E] (D : Set E) : Prop :=
  D.Pairwise fun x y ↦ |x| ⊓ |y| = 0

/-- Definitional unfolding of `IsDisjointSet`. -/
theorem isDisjointSet_def {E : Type*} [AddCommGroup E] [Lattice E] (D : Set E) :
    IsDisjointSet D = (D.Pairwise fun x y ↦ |x| ⊓ |y| = 0) :=
  rfl

/-- Characterization of `IsDisjointSet D`. -/
@[simp, grind =]
theorem isDisjointSet_iff {E : Type*} [AddCommGroup E] [Lattice E] {D : Set E} :
    IsDisjointSet D ↔ D.Pairwise fun x y ↦ |x| ⊓ |y| = 0 :=
  Iff.rfl

/-- Subsets of disjoint sets are disjoint. -/
theorem IsDisjointSet.subset {E : Type*} [AddCommGroup E] [Lattice E] {D₁ D₂ : Set E}
    (hsub : D₁ ⊆ D₂) (hD₂ : IsDisjointSet D₂) : IsDisjointSet D₁ :=
  hD₂.mono hsub

/-- A sequence `x : ℕ → E` is a *disjoint bounded sequence* (`d`-bdd-sequence) if its terms are
pairwise disjoint (`|x m| ⊓ |x n| = 0` for `m ≠ n`) and `Set.range x` is norm-bounded. -/
def IsDisjointBoundedSeq {E : Type*} [SeminormedAddCommGroup E] [Lattice E] (x : ℕ → E) : Prop :=
  Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0) ∧ Bornology.IsBounded (Set.range x)

/-- Definitional unfolding of `IsDisjointBoundedSeq`. -/
theorem isDisjointBoundedSeq_def {E : Type*} [SeminormedAddCommGroup E] [Lattice E]
    (x : ℕ → E) :
    IsDisjointBoundedSeq x =
      (Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0) ∧ Bornology.IsBounded (Set.range x)) :=
  rfl

/-- Characterization of `IsDisjointBoundedSeq`. -/
@[simp, grind =]
theorem isDisjointBoundedSeq_iff {E : Type*} [SeminormedAddCommGroup E] [Lattice E]
    {x : ℕ → E} :
    IsDisjointBoundedSeq x ↔
      Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0) ∧ Bornology.IsBounded (Set.range x) :=
  Iff.rfl

/-- The range of a disjoint bounded sequence is a disjoint set. -/
theorem IsDisjointBoundedSeq.isDisjointSet_range {E : Type*} [SeminormedAddCommGroup E]
    [Lattice E] {x : ℕ → E} (hx : IsDisjointBoundedSeq x) : IsDisjointSet (Set.range x) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
  exact hx.1 fun hmn ↦ hne (congrArg x hmn)

end DisjointDefs

/-! ### 2. `d`-Compact and `d`-Weakly Compact Operators -/

section DisjointCompactDefs

/-- A linear operator `T : E →ₗ[ℝ] Y` from a real normed lattice to a topological vector space is
*disjointly compact* (`d`-compact) if it is topologically bounded (maps von Neumann bounded sets to
von Neumann bounded sets) and maps every disjoint bounded sequence to a relatively compact set. -/
def IsDisjointlyCompact {E Y : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (T : E →ₗ[ℝ] Y) : Prop :=
  (∀ B : Set E, Bornology.IsVonNBounded ℝ B → Bornology.IsVonNBounded ℝ (T '' B)) ∧
    ∀ x : ℕ → E, IsDisjointBoundedSeq x → IsCompact (closure (Set.range (T ∘ x)))

/-- Definitional unfolding of `IsDisjointlyCompact`. -/
theorem isDisjointlyCompact_def {E Y : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (T : E →ₗ[ℝ] Y) :
    IsDisjointlyCompact T =
      ((∀ B : Set E, Bornology.IsVonNBounded ℝ B → Bornology.IsVonNBounded ℝ (T '' B)) ∧
        ∀ x : ℕ → E, IsDisjointBoundedSeq x → IsCompact (closure (Set.range (T ∘ x)))) :=
  rfl

/-- Characterization of `IsDisjointlyCompact`. -/
@[simp, grind =]
theorem isDisjointlyCompact_iff {E Y : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] {T : E →ₗ[ℝ] Y} :
    IsDisjointlyCompact T ↔
      (∀ B : Set E, Bornology.IsVonNBounded ℝ B → Bornology.IsVonNBounded ℝ (T '' B)) ∧
        ∀ x : ℕ → E, IsDisjointBoundedSeq x → IsCompact (closure (Set.range (T ∘ x))) :=
  Iff.rfl

/-- A linear map from a real seminormed space to an `ℝ`-module with a topological additive group
structure maps von Neumann bounded sets to von Neumann bounded sets if and only if it is
continuous. -/
theorem forall_isVonNBounded_image_iff_continuous {E Y : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    (T : E →ₗ[ℝ] Y) :
    (∀ B : Set E, Bornology.IsVonNBounded ℝ B → Bornology.IsVonNBounded ℝ (T '' B)) ↔
      Continuous T := by
  constructor
  · intro hB
    refine continuous_of_continuousAt_zero T ?_
    rw [ContinuousAt, map_zero]
    refine Filter.tendsto_iff_forall_eventually_mem.mpr fun U hU ↦ ?_
    by_contra hnot
    have hex : ∀ n : ℕ, ∃ x : E, ‖x‖ < ((n : ℝ) + 1)⁻¹ ∧ T x ∉ U := fun n ↦ by
      have hmem : Metric.ball (0 : E) ((n : ℝ) + 1)⁻¹ ∈ 𝓝 (0 : E) :=
        Metric.ball_mem_nhds 0 (inv_pos.mpr (by positivity))
      by_contra! hball
      exact hnot (Filter.mem_of_superset hmem fun x hx ↦
        hball x (by simpa [dist_zero_right] using hx))
    choose x hx_norm hxU using hex
    let y : ℕ → E := fun n ↦ ((n : ℝ) + 1) • x n
    have hy_bdd : Bornology.IsBounded (Set.range y) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp [y]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact ((mul_lt_mul_of_pos_left (hx_norm n) hpos).trans_eq
        (mul_inv_cancel₀ hpos.ne')).le
    have hTy_vN : Bornology.IsVonNBounded ℝ (T '' Set.range y) :=
      hB (Set.range y) ((NormedSpace.isVonNBounded_iff ℝ).mpr hy_bdd)
    have hε : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa only [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • T (y n)) atTop (𝓝 (0 : Y)) :=
      hTy_vN.smul_tendsto_zero (Eventually.of_forall fun n ↦ ⟨y n, ⟨n, rfl⟩, rfl⟩) hε
    have heq : (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • T (y n)) = fun n ↦ T (x n) := by
      ext n
      dsimp [y]
      rw [← map_smul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [heq] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually hU).exists
    exact hxU n hn
  · intro hT B hB
    exact hB.image ({ toLinearMap := T, cont := hT } : E →L[ℝ] Y)

/-- Characterization of `IsDisjointlyCompact T` in terms of continuity of `T` and relative
compactness of images of disjoint bounded sequences. -/
theorem isDisjointlyCompact_iff_continuous {E Y : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    {T : E →ₗ[ℝ] Y} :
    IsDisjointlyCompact T ↔
      Continuous T ∧
        ∀ x : ℕ → E, IsDisjointBoundedSeq x → IsCompact (closure (Set.range (T ∘ x))) := by
  rw [isDisjointlyCompact_iff, forall_isVonNBounded_image_iff_continuous]

/-- A continuous linear map `T : E →L[ℝ] Y` is disjointly compact if and only if it maps every
disjoint bounded sequence to a relatively compact set. -/
theorem isDisjointlyCompact_coe_clm_iff {E Y : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (T : E →L[ℝ] Y) :
    IsDisjointlyCompact (T : E →ₗ[ℝ] Y) ↔
      ∀ x : ℕ → E, IsDisjointBoundedSeq x → IsCompact (closure (Set.range (T ∘ x))) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ hB ↦ hB.image T, h⟩⟩

/-- Every compact continuous linear operator from a real normed lattice to a Hausdorff locally
convex topological vector space is disjointly compact. -/
theorem isDisjointlyCompact_of_isCompactOperator {E Y : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [ContinuousConstSMul ℝ Y] [T2Space Y]
    {T : E →L[ℝ] Y} (hT : IsCompactOperator T) :
    IsDisjointlyCompact (T : E →ₗ[ℝ] Y) := by
  rw [isDisjointlyCompact_coe_clm_iff]
  intro x hx
  have hsub : Set.range (T ∘ x) ⊆ T '' Set.range x := by
    rintro _ ⟨n, rfl⟩
    exact ⟨x n, ⟨n, rfl⟩, rfl⟩
  exact (hT.isCompact_closure_image_of_bounded hx.2).of_isClosed_subset isClosed_closure
    (closure_mono hsub)

/-- A linear operator `T : E →ₗ[ℝ] X` from a real normed lattice to a normed space is
*disjointly weakly compact* (`d`-weakly compact) if it is disjointly compact when `X` is equipped
with its weak topology `WeakSpace ℝ X`. -/
def IsDisjointlyWeaklyCompact {E X : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (T : E →ₗ[ℝ] X) : Prop :=
  IsDisjointlyCompact ((toWeakSpace ℝ X).toLinearMap.comp T)

/-- Definitional unfolding of `IsDisjointlyWeaklyCompact`. -/
theorem isDisjointlyWeaklyCompact_def {E X : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (T : E →ₗ[ℝ] X) :
    IsDisjointlyWeaklyCompact T =
      IsDisjointlyCompact ((toWeakSpace ℝ X).toLinearMap.comp T) :=
  rfl

/-- Characterization of `IsDisjointlyWeaklyCompact`. -/
@[simp, grind =]
theorem isDisjointlyWeaklyCompact_iff {E X : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {T : E →ₗ[ℝ] X} :
    IsDisjointlyWeaklyCompact T ↔
      IsDisjointlyCompact ((toWeakSpace ℝ X).toLinearMap.comp T) :=
  Iff.rfl

/-- A continuous linear operator `T : E →ₗ[ℝ] X` is disjointly weakly compact if and only if
every disjoint bounded sequence maps to a relatively weakly compact subset of `X`. -/
theorem isDisjointlyWeaklyCompact_iff_of_continuous {E X : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {T : E →ₗ[ℝ] X} (hT : Continuous T) :
    IsDisjointlyWeaklyCompact T ↔
      ∀ x : ℕ → E, IsDisjointBoundedSeq x →
        IsCompact (closure (toWeakSpace ℝ X '' Set.range (T ∘ x))) := by
  have hcomp_cont : Continuous ((toWeakSpace ℝ X).toLinearMap.comp T) :=
    (toWeakSpaceCLM ℝ X).continuous.comp hT
  rw [isDisjointlyWeaklyCompact_iff, isDisjointlyCompact_iff_continuous]
  have himg : ∀ x : ℕ → E,
      Set.range (((toWeakSpace ℝ X).toLinearMap.comp T) ∘ x) =
        toWeakSpace ℝ X '' Set.range (T ∘ x) := fun x ↦ by
    ext y
    simp only [Set.mem_range, Set.mem_image, Function.comp_apply, LinearMap.coe_comp,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨T (x n), ⟨n, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ⟨hcomp_cont, fun x hx ↦ ?_⟩⟩
  · rw [← himg x]
    exact h.2 x hx
  · rw [himg x]
    exact h x hx

/-- A continuous linear map `T : E →L[ℝ] X` is disjointly weakly compact if and only if every
disjoint bounded sequence maps to a relatively weakly compact subset of `X`. -/
theorem isDisjointlyWeaklyCompact_coe_clm_iff {E X : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (T : E →L[ℝ] X) :
    IsDisjointlyWeaklyCompact (T : E →ₗ[ℝ] X) ↔
      ∀ x : ℕ → E, IsDisjointBoundedSeq x →
        IsCompact (closure (toWeakSpace ℝ X '' Set.range (T ∘ x))) :=
  isDisjointlyWeaklyCompact_iff_of_continuous T.continuous

/-- A norm-bounded linear operator `T : E →ₗ[ℝ] X` into a normed space `X` is disjointly
weakly compact if and only if every disjoint bounded sequence maps to a relatively weakly compact
subset of `X`. -/
theorem isDisjointlyWeaklyCompact_iff_of_isBounded {E X : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {T : E →ₗ[ℝ] X} (hT : Bornology.IsBounded (T '' Metric.closedBall 0 1)) :
    IsDisjointlyWeaklyCompact T ↔
      ∀ x : ℕ → E, IsDisjointBoundedSeq x →
        IsCompact (closure (toWeakSpace ℝ X '' Set.range (T ∘ x))) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hT
  have hbound : ∀ x : E, ‖T x‖ ≤ max C 0 * ‖x‖ := fun x ↦ by
    by_cases hx : ‖x‖ = 0
    · have h0 : ‖T x‖ = 0 := by
        have hmem : ∀ n : ℕ, ((n : ℝ) + 1) • x ∈ Metric.closedBall (0 : E) 1 := fun n ↦ by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hx, mul_zero]
          exact zero_le_one
        have hle : ∀ n : ℕ, ((n : ℝ) + 1) * ‖T x‖ ≤ max C 0 := fun n ↦ by
          have := (hC _ ⟨_, hmem n, rfl⟩).trans (le_max_left C 0)
          rwa [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at this
        by_contra hTx
        have hpos : 0 < ‖T x‖ := (norm_nonneg _).lt_of_ne' hTx
        obtain ⟨n, hn⟩ := exists_nat_gt (max C 0 / ‖T x‖)
        have h1 := hle n
        have h2 : max C 0 < (n : ℝ) * ‖T x‖ := (div_lt_iff₀ hpos).mp hn
        nlinarith
      rw [h0, hx, mul_zero]
    · have hnorm_pos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx
      have hu : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hTu : ‖T (‖x‖⁻¹ • x)‖ ≤ max C 0 :=
        (hC _ ⟨_, hu, rfl⟩).trans (le_max_left C 0)
      rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ hnorm_pos] at hTu
      exact hTu.trans (le_of_eq (mul_comm _ _))
  exact isDisjointlyWeaklyCompact_iff_of_continuous (T.mkContinuous (max C 0) hbound).continuous

end DisjointCompactDefs

/-! ### 3. Private Lattice, Scaling, and Metrizable Compactness Helpers -/

section Helpers

private lemma posPart_le_abs_local {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] (x : E) : x⁺ ≤ |x| := by
  calc
    x⁺ = x⁺ + 0 := (add_zero x⁺).symm
    _ ≤ x⁺ + x⁻ := add_le_add_right (negPart_nonneg x) x⁺
    _ = |x| := posPart_add_negPart x

private lemma negPart_le_abs_local {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] (x : E) : x⁻ ≤ |x| := by
  calc
    x⁻ = 0 + x⁻ := (zero_add x⁻).symm
    _ ≤ x⁺ + x⁻ := add_le_add_left (posPart_nonneg x) x⁻
    _ = |x| := posPart_add_negPart x

private lemma smul_le_smul_of_nonneg_right_local {E : Type*} [AddCommGroup E] [Module ℝ E]
    [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    {a b : ℝ} {x : E} (hab : a ≤ b) (hx : 0 ≤ x) : a • x ≤ b • x := by
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr hab) hx

private lemma smul_inf_of_pos_local {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Lattice E] [PosSMulMono ℝ E] {c : ℝ} (hc : 0 < c) (x y : E) :
    c • (x ⊓ y) = (c • x) ⊓ (c • y) := by
  refine le_antisymm (le_inf (smul_le_smul_of_nonneg_left inf_le_left hc.le)
    (smul_le_smul_of_nonneg_left inf_le_right hc.le)) ?_
  have h1 : c⁻¹ • ((c • x) ⊓ (c • y)) ≤ x := by
    calc
      c⁻¹ • ((c • x) ⊓ (c • y)) ≤ c⁻¹ • (c • x) :=
        smul_le_smul_of_nonneg_left inf_le_left (inv_nonneg.mpr hc.le)
      _ = x := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have h2 : c⁻¹ • ((c • x) ⊓ (c • y)) ≤ y := by
    calc
      c⁻¹ • ((c • x) ⊓ (c • y)) ≤ c⁻¹ • (c • y) :=
        smul_le_smul_of_nonneg_left inf_le_right (inv_nonneg.mpr hc.le)
      _ = y := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hle : c • (c⁻¹ • ((c • x) ⊓ (c • y))) ≤ c • (x ⊓ y) :=
    smul_le_smul_of_nonneg_left (le_inf h1 h2) hc.le
  simpa only [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] using hle

private lemma abs_smul_of_nonneg_local {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] {c : ℝ} (hc : 0 ≤ c) (x : E) :
    |c • x| = c • |x| := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp only [zero_smul, abs_zero]
  · refine le_antisymm (sup_le (smul_le_smul_of_nonneg_left (le_abs_self x) hc) ?_) ?_
    · rw [← smul_neg]
      exact smul_le_smul_of_nonneg_left (neg_le_abs x) hc
    · have h1 : x ≤ c⁻¹ • |c • x| := by
        calc
          x = c⁻¹ • (c • x) := by rw [smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul]
          _ ≤ c⁻¹ • |c • x| :=
            smul_le_smul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr hc)
      have h2 : -x ≤ c⁻¹ • |c • x| := by
        calc
          -x = c⁻¹ • (-(c • x)) := by
            rw [← smul_neg, smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul]
          _ ≤ c⁻¹ • |c • x| :=
            smul_le_smul_of_nonneg_left (neg_le_abs _) (inv_nonneg.mpr hc)
      have hle : c • |x| ≤ c • (c⁻¹ • |c • x|) :=
        smul_le_smul_of_nonneg_left (sup_le h1 h2) hc
      simpa only [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul] using hle

private lemma isDisjointSet_smul_local {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] {c : ℝ} (hc : 0 < c) {D : Set E}
    (hD : IsDisjointSet D) : IsDisjointSet (c • D) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun h ↦ hne (congrArg (c • ·) h)
  rw [abs_smul_of_nonneg_local hc.le, abs_smul_of_nonneg_local hc.le, ← smul_inf_of_pos_local hc,
    hD hx hy hxy, smul_zero]

private lemma isDisjointSet_neg_local {E : Type*} [AddCommGroup E] [Lattice E]
    {D : Set E} (hD : IsDisjointSet D) : IsDisjointSet (-D) := by
  intro x hx y hy hne
  have hxy : -x ≠ -y := fun h ↦ hne (neg_inj.mp h)
  simpa only [abs_neg] using hD hx hy hxy

private lemma isDisjointSet_posPart_normalized_local {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] {D : Set E} (hD : IsDisjointSet D) :
    IsDisjointSet {u : E | ∃ x ∈ D, x⁺ ≠ 0 ∧ u = ‖x⁺‖⁻¹ • x⁺} := by
  rintro u ⟨x, hx, hx0, rfl⟩ v ⟨y, hy, hy0, rfl⟩ huv
  have hxy : x ≠ y := by
    intro h
    subst h
    exact huv rfl
  have hinf0 : x⁺ ⊓ y⁺ = 0 := by
    refine le_antisymm ?_ (le_inf (posPart_nonneg x) (posPart_nonneg y))
    calc
      x⁺ ⊓ y⁺ ≤ |x| ⊓ |y| := inf_le_inf (posPart_le_abs_local x) (posPart_le_abs_local y)
      _ = 0 := hD hx hy hxy
  let c : ℝ := max ‖x⁺‖⁻¹ ‖y⁺‖⁻¹
  have hc : 0 < c := lt_max_of_lt_left (inv_pos.mpr (norm_pos_iff.mpr hx0))
  have hu0 : 0 ≤ ‖x⁺‖⁻¹ • x⁺ := smul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (posPart_nonneg x)
  have hv0 : 0 ≤ ‖y⁺‖⁻¹ • y⁺ := smul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (posPart_nonneg y)
  rw [abs_of_nonneg hu0, abs_of_nonneg hv0]
  refine le_antisymm ?_ (le_inf hu0 hv0)
  calc
    (‖x⁺‖⁻¹ • x⁺) ⊓ (‖y⁺‖⁻¹ • y⁺)
        ≤ (c • x⁺) ⊓ (c • y⁺) :=
      inf_le_inf (smul_le_smul_of_nonneg_right_local (le_max_left _ _) (posPart_nonneg x))
        (smul_le_smul_of_nonneg_right_local (le_max_right _ _) (posPart_nonneg y))
    _ = c • (x⁺ ⊓ y⁺) := (smul_inf_of_pos_local hc x⁺ y⁺).symm
    _ = 0 := by rw [hinf0, smul_zero]

private lemma isCompact_closure_of_seq_subseq_metrizable {F : Type*}
    [TopologicalSpace F] [TopologicalSpace.MetrizableSpace F] {A : Set F}
    (hseq : ∀ y : ℕ → F, (∀ n, y n ∈ A) →
      ∃ L : F, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 L)) :
    IsCompact (closure A) := by
  let _ : MetricSpace F := TopologicalSpace.metrizableSpaceMetric F
  refine IsSeqCompact.isCompact fun z hz ↦ ?_
  have hex : ∀ n : ℕ, ∃ y ∈ A, dist (z n) y < ((n : ℝ) + 1)⁻¹ := fun n ↦
    Metric.mem_closure_iff.mp (hz n) ((n : ℝ) + 1)⁻¹ (inv_pos.mpr (by positivity))
  choose y hyA hy_dist using hex
  obtain ⟨L, φ, hφ, hlim⟩ := hseq y hyA
  have hL : L ∈ closure A := mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ hyA (φ n))
  refine ⟨L, hL, φ, hφ, ?_⟩
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hlim (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  have h1 : dist (z (φ n)) (y (φ n)) < ε / 2 := by
    refine (hy_dist (φ n)).trans ?_
    have hφn : (N₂ : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hn₂.trans (hφ.id_le n)
    have hgt : 2 / ε < (φ n : ℝ) + 1 := by linarith
    exact (inv_lt_of_inv_lt₀ (half_pos hε) (by simpa [one_div] using hgt))
  have h2 : dist (y (φ n)) L < ε / 2 := hN₁ n hn₁
  exact (dist_triangle (z (φ n)) (y (φ n)) L).trans_lt (by linarith)

private lemma isCompact_closure_biUnion_of_seq_nonneg {E F : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F] [TopologicalSpace.MetrizableSpace F]
    {𝒯 : Set (E →ₗ[ℝ] F)}
    (h : ∀ x : ℕ → E, (∀ n, 0 ≤ x n) → IsDisjointBoundedSeq x →
      IsCompact (closure {y | ∃ T ∈ 𝒯, ∃ n : ℕ, T (x n) = y}))
    {D : Set E} (hD_nonneg : ∀ x ∈ D, 0 ≤ x) (hD_disj : IsDisjointSet D)
    (hD_norm : ∀ x ∈ D, ‖x‖ = 1) :
    IsCompact (closure (⋃ T ∈ 𝒯, T '' D)) := by
  classical
  refine isCompact_closure_of_seq_subseq_metrizable fun y hy ↦ ?_
  have hex : ∀ n : ℕ, ∃ T ∈ 𝒯, ∃ d ∈ D, T d = y n := fun n ↦ by
    simpa only [mem_iUnion, mem_image, exists_prop] using hy n
  choose T hT d hdD hTd using hex
  let x : ℕ → E := fun k ↦ if ∀ j < k, d j ≠ d k then d k else 0
  have hx_nonneg : ∀ k : ℕ, 0 ≤ x k := fun k ↦ by
    dsimp [x]
    split_ifs
    · exact hD_nonneg (d k) (hdD k)
    · exact le_rfl
  have hx_disj : Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0) := by
    have hlt : ∀ {m n : ℕ}, m < n → |x m| ⊓ |x n| = 0 := fun {m n} hmn ↦ by
      dsimp [x]
      split_ifs with hm hn
      · exact hD_disj (hdD m) (hdD n) (hn m hmn)
      · rw [abs_zero, inf_of_le_right (abs_nonneg _)]
      · rw [abs_zero, inf_of_le_left (abs_nonneg _)]
      · simp only [abs_zero, inf_idem]
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with hmn' | hnm'
    · exact hlt hmn'
    · rw [inf_comm]
      exact hlt hnm'
  have hx_bdd : Bornology.IsBounded (Set.range x) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp [x]
    split_ifs
    · exact (hD_norm (d k) (hdD k)).le
    · simp
  have hK_cpt : IsCompact (closure {w | ∃ S ∈ 𝒯, ∃ k : ℕ, S (x k) = w}) :=
    h x hx_nonneg ⟨hx_disj, hx_bdd⟩
  have hy_mem : ∀ n : ℕ, y n ∈ closure {w | ∃ S ∈ 𝒯, ∃ k : ℕ, S (x k) = w} := fun n ↦ by
    refine subset_closure ⟨T n, hT n, ?_⟩
    let k : ℕ := Nat.find (⟨n, rfl⟩ : ∃ m, d m = d n)
    have hk_eq : d k = d n := Nat.find_spec (⟨n, rfl⟩ : ∃ m, d m = d n)
    have hk_min : ∀ j < k, d j ≠ d k := fun j hj hjk ↦
      Nat.find_min (⟨n, rfl⟩ : ∃ m, d m = d n) hj (hjk.trans hk_eq)
    refine ⟨k, ?_⟩
    dsimp [x]
    rw [ite_eq_left hk_min, hk_eq, hTd n]
  obtain ⟨L, -, φ, hφ, hlim⟩ := hK_cpt.isSeqCompact hy_mem
  exact ⟨L, φ, hφ, hlim⟩

private lemma exists_compact_posPart_cover {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsUniformAddGroup F]
    [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T1Space F] [QuasiCompleteSpace ℝ F]
    {𝒯 : Set (E →ₗ[ℝ] F)}
    (h : ∀ D : Set E, (∀ x ∈ D, 0 ≤ x) → IsDisjointSet D → (∀ x ∈ D, ‖x‖ = 1) →
      IsCompact (closure (⋃ T ∈ 𝒯, T '' D)))
    {D₁ : Set E} (hD₁_disj : IsDisjointSet D₁) (hD₁_norm : ∀ x ∈ D₁, ‖x‖ ≤ 1) :
    ∃ K : Set F, IsCompact K ∧ ∀ T ∈ 𝒯, ∀ x ∈ D₁, T x⁺ ∈ K := by
  let N : Set E := {u : E | ∃ x ∈ D₁, x⁺ ≠ 0 ∧ u = ‖x⁺‖⁻¹ • x⁺}
  have hN_nonneg : ∀ u ∈ N, 0 ≤ u := by
    rintro u ⟨x, _, _, rfl⟩
    exact smul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (posPart_nonneg x)
  have hN_disj : IsDisjointSet N := isDisjointSet_posPart_normalized_local hD₁_disj
  have hN_norm : ∀ u ∈ N, ‖u‖ = 1 := by
    rintro u ⟨x, _, hx0, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  have hA_cpt : IsCompact (closure (⋃ S ∈ 𝒯, S '' N)) := h N hN_nonneg hN_disj hN_norm
  have hIns_cpt : IsCompact (closure (insert (0 : F) (⋃ S ∈ 𝒯, S '' N))) := by
    rw [← Set.singleton_union, closure_union, closure_singleton]
    exact isCompact_singleton.union hA_cpt
  let K : Set F := closedAbsConvexHull ℝ (insert (0 : F) (⋃ S ∈ 𝒯, S '' N))
  have hK_cpt : IsCompact K :=
    isCompact_closedAbsConvexHull_of_totallyBounded (hIns_cpt.totallyBounded.subset subset_closure)
  refine ⟨K, hK_cpt, fun T hT x hxD₁ ↦ ?_⟩
  by_cases hx0 : x⁺ = 0
  · rw [hx0, map_zero]
    exact subset_closedAbsConvexHull (mem_insert 0 _)
  · have huN : ‖x⁺‖⁻¹ • x⁺ ∈ N := ⟨x, hxD₁, hx0, rfl⟩
    have hTu : T (‖x⁺‖⁻¹ • x⁺) ∈ K :=
      subset_closedAbsConvexHull (mem_insert_of_mem 0 (mem_biUnion hT ⟨_, huN, rfl⟩))
    have hnorm_le : ‖x⁺‖ ≤ 1 := by
      have hle1 : ‖x⁺‖ ≤ ‖|x|‖ :=
        norm_le_norm_of_nonneg_of_le (posPart_nonneg x) (posPart_le_abs_local x)
      rw [norm_abs_eq_norm] at hle1
      exact hle1.trans (hD₁_norm x hxD₁)
    have hbal : ‖x⁺‖ • T (‖x⁺‖⁻¹ • x⁺) ∈ K :=
      absConvex_convexClosedHull.1.smul_mem
        (by simpa [abs_of_nonneg (norm_nonneg _)] using hnorm_le) hTu
    have heq : ‖x⁺‖ • T (‖x⁺‖⁻¹ • x⁺) = T x⁺ := by
      rw [← map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]
    rwa [heq] at hbal

private lemma isCompact_closure_biUnion_of_norm_le_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsUniformAddGroup F]
    [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] [QuasiCompleteSpace ℝ F]
    {𝒯 : Set (E →ₗ[ℝ] F)}
    (h : ∀ D : Set E, (∀ x ∈ D, 0 ≤ x) → IsDisjointSet D → (∀ x ∈ D, ‖x‖ = 1) →
      IsCompact (closure (⋃ T ∈ 𝒯, T '' D)))
    {D₀ : Set E} (hD₀_disj : IsDisjointSet D₀) (hD₀_norm : ∀ x ∈ D₀, ‖x‖ ≤ 1) :
    IsCompact (closure (⋃ T ∈ 𝒯, T '' D₀)) := by
  obtain ⟨K₁, hK₁_cpt, hK₁⟩ := exists_compact_posPart_cover h hD₀_disj hD₀_norm
  obtain ⟨K₂, hK₂_cpt, hK₂⟩ :=
    exists_compact_posPart_cover h (isDisjointSet_neg_local hD₀_disj) fun x hx ↦ by
      simpa only [norm_neg] using hD₀_norm (-x) hx
  let K : Set F := (fun p : F × F ↦ p.1 - p.2) '' (K₁ ×ˢ K₂)
  have hK_cpt : IsCompact K := (hK₁_cpt.prod hK₂_cpt).image (continuous_fst.sub continuous_snd)
  refine hK_cpt.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK_cpt.isClosed)
  intro y hy
  simp only [mem_iUnion, mem_image, exists_prop] at hy
  obtain ⟨T, hT, x, hxD₀, rfl⟩ := hy
  have h1 : T x⁺ ∈ K₁ := hK₁ T hT x hxD₀
  have h2 : T x⁻ ∈ K₂ := by
    simpa only [posPart_neg] using hK₂ T hT (-x) (Set.neg_mem_neg.mpr hxD₀)
  refine ⟨(T x⁺, T x⁻), ⟨h1, h2⟩, ?_⟩
  dsimp only
  rw [← map_sub, posPart_sub_negPart]

end Helpers

/-! ### 4. Main Equivalences: Theorem 4.1 and Proposition 4.1 -/

section MainTheorems

/-- Characterization of sets `𝒯` of linear operators from a normed real Riesz space `E` with
solid norm (in particular, any real Banach lattice) into a real Fréchet space `F` that are
collectively compact along disjoint bounded sequences:
1. `⋃ T ∈ 𝒯, T '' D` is relatively compact for every disjoint bounded `D ⊆ E`;
2. `⋃ T ∈ 𝒯, T '' D` is relatively compact for every disjoint normalized `D ⊆ E₊`;
3. `{T (x n) | T ∈ 𝒯, n ∈ ℕ}` is relatively compact for every disjoint bounded sequence `(x_n)` in
   `E`;
4. `{T (x n) | T ∈ 𝒯, n ∈ ℕ}` is relatively compact for every disjoint bounded sequence `(x_n)` in
   `E₊`. -/
theorem disjoint_compact_set_frechet_tfae {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsFrechetSpace ℝ F]
    (𝒯 : Set (E →ₗ[ℝ] F)) :
    List.TFAE
      [ ∀ D : Set E, IsDisjointSet D → Bornology.IsBounded D →
          IsCompact (closure (⋃ T ∈ 𝒯, T '' D)),
        ∀ D : Set E, (∀ x ∈ D, 0 ≤ x) → IsDisjointSet D → (∀ x ∈ D, ‖x‖ = 1) →
          IsCompact (closure (⋃ T ∈ 𝒯, T '' D)),
        ∀ x : ℕ → E, IsDisjointBoundedSeq x →
          IsCompact (closure {y | ∃ T ∈ 𝒯, ∃ n : ℕ, T (x n) = y}),
        ∀ x : ℕ → E, (∀ n, 0 ≤ x n) → IsDisjointBoundedSeq x →
          IsCompact (closure {y | ∃ T ∈ 𝒯, ∃ n : ℕ, T (x n) = y}) ] := by
  have := ‹IsFrechetSpace ℝ F›.isUniformAddGroup
  have := ‹IsFrechetSpace ℝ F›.firstCountableTopology
  have := ‹IsFrechetSpace ℝ F›.t2Space
  have := ‹IsFrechetSpace ℝ F›.completeSpace
  have := IsFrechetSpace.locallyConvexSpace (𝕜 := ℝ) (E := F)
  have := IsFrechetSpace.isCompletelyMetrizableSpace (𝕜 := ℝ) (E := F)
  have : ContinuousSMul ℝ F := (PolynormableSpace.withSeminorms ℝ F).continuousSMul
  tfae_have 1 → 2 := fun h D _ hD hnorm ↦
    h D hD (isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ (hnorm x hx).le⟩)
  tfae_have 1 → 3 := fun h x hx ↦ by
    have heq : {y | ∃ T ∈ 𝒯, ∃ n : ℕ, T (x n) = y} = ⋃ T ∈ 𝒯, T '' Set.range x := by
      ext y
      simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_range, exists_prop]
      constructor
      · rintro ⟨T, hT, n, rfl⟩
        exact ⟨T, hT, x n, ⟨n, rfl⟩, rfl⟩
      · rintro ⟨T, hT, _, ⟨n, rfl⟩, rfl⟩
        exact ⟨T, hT, n, rfl⟩
    rw [heq]
    exact h (Set.range x) hx.isDisjointSet_range hx.2
  tfae_have 3 → 4 := fun h x _ hx ↦ h x hx
  tfae_have 4 → 2 := fun h _ hD_nonneg hD_disj hD_norm ↦
    isCompact_closure_biUnion_of_seq_nonneg h hD_nonneg hD_disj hD_norm
  tfae_have 2 → 1 := fun h D hD_disj hD_bdd ↦ by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hD_bdd
    let M : ℝ := max R 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    let D' : Set E := M⁻¹ • D
    have hD'_disj : IsDisjointSet D' := isDisjointSet_smul_local (inv_pos.mpr hM) hD_disj
    have hD'_norm : ∀ z ∈ D', ‖z‖ ≤ 1 := by
      rintro z ⟨x, hx, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
      have hxM : ‖x‖ ≤ M := (hR x hx).trans (le_max_left R 1)
      exact (mul_le_mul_of_nonneg_left hxM (inv_nonneg.mpr hM.le)).trans_eq
        (inv_mul_cancel₀ hM.ne')
    have hD'_cpt : IsCompact (closure (⋃ T ∈ 𝒯, T '' D')) :=
      isCompact_closure_biUnion_of_norm_le_one h hD'_disj hD'_norm
    let e : F ≃ₜ F :=
      { toFun := (M • ·)
        invFun := (M⁻¹ • ·)
        left_inv := fun y ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hM.ne', one_smul]
        right_inv := fun y ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
        continuous_toFun := continuous_const_smul M
        continuous_invFun := continuous_const_smul M⁻¹ }
    have himg : (⋃ T ∈ 𝒯, T '' D) = e '' (⋃ T ∈ 𝒯, T '' D') := by
      ext y
      simp only [e, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, mem_image, mem_iUnion,
        exists_prop]
      constructor
      · rintro ⟨T, hT, x, hxD, rfl⟩
        refine ⟨T (M⁻¹ • x), ⟨T, hT, M⁻¹ • x, ⟨x, hxD, rfl⟩, rfl⟩, ?_⟩
        rw [← map_smul, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
      · rintro ⟨_, ⟨T, hT, z, ⟨x, hxD, rfl⟩, rfl⟩, rfl⟩
        refine ⟨T, hT, x, hxD, ?_⟩
        rw [← map_smul, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
    rw [himg, ← e.image_closure]
    exact hD'_cpt.image e.continuous
  tfae_finish

/-- Characterization of sets `𝒯` of continuous linear operators from a normed real Riesz space `E`
with solid norm (in particular, any real Banach lattice) into a real Fréchet space `F` that are
collectively compact along disjoint bounded sequences:
1. `⋃ T ∈ 𝒯, T '' D` is relatively compact for every disjoint bounded `D ⊆ E`;
2. `⋃ T ∈ 𝒯, T '' D` is relatively compact for every disjoint normalized `D ⊆ E₊`;
3. `{T (x n) | T ∈ 𝒯, n ∈ ℕ}` is relatively compact for every disjoint bounded sequence `(x_n)` in
   `E`;
4. `{T (x n) | T ∈ 𝒯, n ∈ ℕ}` is relatively compact for every disjoint bounded sequence `(x_n)` in
   `E₊`. -/
theorem disjoint_compact_set_clm_frechet_tfae {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsFrechetSpace ℝ F]
    (𝒯 : Set (E →L[ℝ] F)) :
    List.TFAE
      [ ∀ D : Set E, IsDisjointSet D → Bornology.IsBounded D →
          IsCompact (closure (⋃ T ∈ 𝒯, T '' D)),
        ∀ D : Set E, (∀ x ∈ D, 0 ≤ x) → IsDisjointSet D → (∀ x ∈ D, ‖x‖ = 1) →
          IsCompact (closure (⋃ T ∈ 𝒯, T '' D)),
        ∀ x : ℕ → E, IsDisjointBoundedSeq x →
          IsCompact (closure {y | ∃ T ∈ 𝒯, ∃ n : ℕ, T (x n) = y}),
        ∀ x : ℕ → E, (∀ n, 0 ≤ x n) → IsDisjointBoundedSeq x →
          IsCompact (closure {y | ∃ T ∈ 𝒯, ∃ n : ℕ, T (x n) = y}) ] := by
  have htfae :=
    disjoint_compact_set_frechet_tfae ((fun T : E →L[ℝ] F ↦ (T : E →ₗ[ℝ] F)) '' 𝒯)
  have himg : ∀ D : Set E,
      (⋃ S ∈ (fun T : E →L[ℝ] F ↦ (T : E →ₗ[ℝ] F)) '' 𝒯, S '' D) = ⋃ T ∈ 𝒯, T '' D :=
    fun D ↦ by simp only [Set.biUnion_image, ContinuousLinearMap.coe_coe]
  have hseq : ∀ x : ℕ → E,
      {y | ∃ S ∈ (fun T : E →L[ℝ] F ↦ (T : E →ₗ[ℝ] F)) '' 𝒯, ∃ n : ℕ, S (x n) = y} =
        {y | ∃ T ∈ 𝒯, ∃ n : ℕ, T (x n) = y} := fun x ↦ by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image, exists_exists_and_eq_and,
      ContinuousLinearMap.coe_coe]
  simpa only [himg, hseq] using htfae

/-- Explicit countable-seminorm formulation of `disjoint_compact_set_frechet_tfae` for a complete
Hausdorff locally convex space whose topology is generated by a sequence of seminorms
`q : ℕ → Seminorm ℝ F`. -/
theorem disjoint_compact_set_withSeminorms_tfae {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [IsUniformAddGroup F] [T2Space F] [CompleteSpace F]
    {q : ℕ → Seminorm ℝ F} (hq : WithSeminorms q)
    (𝒯 : Set (E →ₗ[ℝ] F)) :
    List.TFAE
      [ ∀ D : Set E, IsDisjointSet D → Bornology.IsBounded D →
          IsCompact (closure (⋃ T ∈ 𝒯, T '' D)),
        ∀ D : Set E, (∀ x ∈ D, 0 ≤ x) → IsDisjointSet D → (∀ x ∈ D, ‖x‖ = 1) →
          IsCompact (closure (⋃ T ∈ 𝒯, T '' D)),
        ∀ x : ℕ → E, IsDisjointBoundedSeq x →
          IsCompact (closure {y | ∃ T ∈ 𝒯, ∃ n : ℕ, T (x n) = y}),
        ∀ x : ℕ → E, (∀ n, 0 ≤ x n) → IsDisjointBoundedSeq x →
          IsCompact (closure {y | ∃ T ∈ 𝒯, ∃ n : ℕ, T (x n) = y}) ] := by
  have : IsFrechetSpace ℝ F := IsFrechetSpace.of_withSeminorms hq
  exact disjoint_compact_set_frechet_tfae 𝒯

/-- Characterization of disjointly compact bounded linear operators from a normed real Riesz space
`E` with solid norm (in particular, any real Banach lattice) into a real Banach space `X`:
1. `T` is disjointly compact;
2. `T` maps every disjoint bounded sequence in `E₊` to a relatively compact set;
3. `T(D)` is relatively compact for every disjoint normalized subset `D` of the closed unit ball
   `Metric.closedBall 0 1`;
4. `T(D)` is relatively compact for every disjoint normalized subset `D` of `E₊`. -/
theorem isDisjointlyCompact_banach_tfae {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : E →ₗ[ℝ] X) (hT : Bornology.IsBounded (T '' Metric.closedBall 0 1)) :
    List.TFAE
      [ IsDisjointlyCompact T,
        ∀ x : ℕ → E, (∀ n, 0 ≤ x n) → IsDisjointBoundedSeq x →
          IsCompact (closure (Set.range (T ∘ x))),
        ∀ D : Set E, D ⊆ Metric.closedBall 0 1 → IsDisjointSet D → (∀ x ∈ D, ‖x‖ = 1) →
          IsCompact (closure (T '' D)),
        ∀ D : Set E, (∀ x ∈ D, 0 ≤ x) → IsDisjointSet D → (∀ x ∈ D, ‖x‖ = 1) →
          IsCompact (closure (T '' D)) ] := by
  have : IsFrechetSpace ℝ X := IsFrechetSpace.of_normed
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hT
  have hbound : ∀ x : E, ‖T x‖ ≤ max C 0 * ‖x‖ := fun x ↦ by
    by_cases hx : ‖x‖ = 0
    · have h0 : ‖T x‖ = 0 := by
        have hmem : ∀ n : ℕ, ((n : ℝ) + 1) • x ∈ Metric.closedBall (0 : E) 1 := fun n ↦ by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hx, mul_zero]
          exact zero_le_one
        have hle : ∀ n : ℕ, ((n : ℝ) + 1) * ‖T x‖ ≤ max C 0 := fun n ↦ by
          have := (hC _ ⟨_, hmem n, rfl⟩).trans (le_max_left C 0)
          rwa [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at this
        by_contra hTx
        have hpos : 0 < ‖T x‖ := (norm_nonneg _).lt_of_ne' hTx
        obtain ⟨n, hn⟩ := exists_nat_gt (max C 0 / ‖T x‖)
        have h1 := hle n
        have h2 : max C 0 < (n : ℝ) * ‖T x‖ := (div_lt_iff₀ hpos).mp hn
        nlinarith
      rw [h0, hx, mul_zero]
    · have hnorm_pos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx
      have hu : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hTu : ‖T (‖x‖⁻¹ • x)‖ ≤ max C 0 :=
        (hC _ ⟨_, hu, rfl⟩).trans (le_max_left C 0)
      rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ hnorm_pos] at hTu
      exact hTu.trans (le_of_eq (mul_comm _ _))
  have hT_vN : ∀ B : Set E, Bornology.IsVonNBounded ℝ B → Bornology.IsVonNBounded ℝ (T '' B) :=
    fun B hB ↦ hB.image (T.mkContinuous (max C 0) hbound)
  have htfae := disjoint_compact_set_frechet_tfae ({T} : Set (E →ₗ[ℝ] X))
  have h13 := htfae.out 1 3
  have h24 := htfae.out 2 4
  have h43 := htfae.out 4 3
  have h_img_eq : ∀ D : Set E, (⋃ S ∈ ({T} : Set (E →ₗ[ℝ] X)), S '' D) = T '' D :=
    fun D ↦ Set.biUnion_singleton T (· '' D)
  have h_seq_eq : ∀ x : ℕ → E,
      {y | ∃ S ∈ ({T} : Set (E →ₗ[ℝ] X)), ∃ n : ℕ, S (x n) = y} = Set.range (T ∘ x) := by
    intro x
    ext y
    simp [Set.mem_range]
  tfae_have 1 → 3 := fun h D _ hD_disj hD_norm ↦ by
    have h3 : ∀ x : ℕ → E, IsDisjointBoundedSeq x →
        IsCompact (closure {y | ∃ S ∈ ({T} : Set (E →ₗ[ℝ] X)), ∃ n : ℕ, S (x n) = y}) :=
      fun x hx ↦ by rw [h_seq_eq]; exact h.2 x hx
    have h1 := h13.mpr h3
    rw [← h_img_eq D]
    exact h1 D hD_disj (isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ (hD_norm x hx).le⟩)
  tfae_have 3 → 4 := fun h D _ hD_disj hD_norm ↦
    h D (fun x hx ↦ by simp [Metric.mem_closedBall, dist_zero_right, hD_norm x hx])
      hD_disj hD_norm
  tfae_have 4 → 2 := fun h x hx_nonneg hx ↦ by
    have h2 : ∀ D : Set E, (∀ x ∈ D, 0 ≤ x) → IsDisjointSet D → (∀ x ∈ D, ‖x‖ = 1) →
        IsCompact (closure (⋃ S ∈ ({T} : Set (E →ₗ[ℝ] X)), S '' D)) := fun D h1 h2 h3 ↦ by
      rw [h_img_eq]
      exact h D h1 h2 h3
    simpa only [h_seq_eq] using h24.mp h2 x hx_nonneg hx
  tfae_have 2 → 1 := fun h ↦ by
    have h4 : ∀ x : ℕ → E, (∀ n, 0 ≤ x n) → IsDisjointBoundedSeq x →
        IsCompact (closure {y | ∃ S ∈ ({T} : Set (E →ₗ[ℝ] X)), ∃ n : ℕ, S (x n) = y}) :=
      fun x hx0 hx ↦ by
        rw [h_seq_eq]
        exact h x hx0 hx
    refine ⟨hT_vN, fun x hx ↦ ?_⟩
    simpa only [h_seq_eq] using h43.mp h4 x hx
  tfae_finish

end MainTheorems

/-! ### 5. Concrete Intended-Domain Non-Vacuity and Sharpness Benchmarks on `ℓ²(ℕ)` -/

section ConcreteBenchmarks

/-- The real Banach lattice `lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lpTwo : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun i ↦ lp.single 2 i (1 : ℝ)
  have hlin : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro s c hsum k hk
    have heval : (∑ i ∈ s, c i • e i) k = 0 := by rw [hsum]; rfl
    rw [lp.coeFn_sum, Finset.sum_apply] at heval
    have hsingle : ∑ i ∈ s, (c i • e i) k = c k := by
      rw [Finset.sum_eq_single k]
      · simp [e]
      · intro i _ hik
        simp [e, Pi.single_eq_of_ne hik.symm]
      · intro hnot
        exact (hnot hk).elim
    rwa [hsingle] at heval
  intro hfin
  exact Module.Finite.not_linearIndependent_of_infinite e hlin

/-- Concrete rank-one continuous linear projection onto the `0`-th coordinate in `ℓ²(ℕ)`. -/
noncomputable def lpTwoRankOneCLM : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  let eval0 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ :=
    { toFun := fun x ↦ x 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (lp.lipschitzWith_one_eval 2 0).continuous }
  (ContinuousLinearMap.id ℝ ℝ).smulRight (lp.single 2 0 (1 : ℝ)) |>.comp eval0

/-- Evaluation formula for `lpTwoRankOneCLM`. -/
@[simp, grind =]
theorem lpTwoRankOneCLM_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    lpTwoRankOneCLM x = (x 0) • lp.single 2 0 (1 : ℝ) :=
  rfl

/-- `lpTwoRankOneCLM` is nonzero on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem lpTwoRankOneCLM_ne_zero : lpTwoRankOneCLM ≠ 0 := by
  intro h
  have h0 : lpTwoRankOneCLM (lp.single 2 0 (1 : ℝ)) = 0 := by rw [h]; rfl
  rw [lpTwoRankOneCLM_apply, lp.single_apply_self, one_smul] at h0
  have hval : (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) 0 = 0 := by rw [h0]; rfl
  simp at hval

/-- `lpTwoRankOneCLM` is disjointly compact on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isDisjointlyCompact_lpTwoRankOne :
    IsDisjointlyCompact (lpTwoRankOneCLM : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
  rw [isDisjointlyCompact_coe_clm_iff]
  intro x hx
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hx.2
  let K : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
    (fun t : ℝ ↦ t • lp.single 2 0 (1 : ℝ)) '' Metric.closedBall 0 (max R 0)
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall (0 : ℝ) (max R 0)).image (continuous_id.smul continuous_const)
  refine hK_cpt.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK_cpt.isClosed)
  rintro _ ⟨n, rfl⟩
  refine ⟨x n 0, ?_, (lpTwoRankOneCLM_apply (x n)).symm⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  have h0 : |x n 0| ≤ ‖x n‖ := by
    rw [← Real.norm_eq_abs]
    exact lp.norm_apply_le_norm two_ne_zero (x n) 0
  exact h0.trans ((hR (x n) ⟨n, rfl⟩).trans (le_max_left R 0))

/-- `lpTwoRankOneCLM` is disjointly weakly compact on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isDisjointlyWeaklyCompact_lpTwoRankOne :
    IsDisjointlyWeaklyCompact
      (lpTwoRankOneCLM : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
  rw [isDisjointlyWeaklyCompact_coe_clm_iff]
  intro x hx
  have hcpt := isDisjointlyCompact_lpTwoRankOne.2 x hx
  have himg : closure (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) '' Set.range (lpTwoRankOneCLM ∘ x)) ⊆
      toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) '' closure (Set.range (lpTwoRankOneCLM ∘ x)) := by
    refine closure_minimal (Set.image_mono subset_closure) ?_
    exact (hcpt.image (toWeakSpaceCLM ℝ _).continuous).isClosed
  exact (hcpt.image (toWeakSpaceCLM ℝ _).continuous).of_isClosed_subset isClosed_closure himg

/-- Intended-domain non-vacuity benchmark: the singleton `{lpTwoRankOneCLM}` on the
infinite-dimensional real Banach lattice `lp (fun _ : ℕ ↦ ℝ) 2` jointly satisfies all hypotheses
and all four equivalent conditions of the Fréchet (linear-map and continuous-linear-map) and
Banach characterizations. -/
theorem disjoint_compact_lpTwo_benchmark :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      lpTwoRankOneCLM ≠ 0 ∧
      IsDisjointlyCompact
        (lpTwoRankOneCLM : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ∧
      IsDisjointlyWeaklyCompact
        (lpTwoRankOneCLM : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ∧
      (∀ D : Set (lp (fun _ : ℕ ↦ ℝ) 2), IsDisjointSet D → Bornology.IsBounded D →
        IsCompact (closure (⋃ T ∈
          ({(lpTwoRankOneCLM : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)} :
            Set (lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)),
          T '' D))) ∧
      (∀ D : Set (lp (fun _ : ℕ ↦ ℝ) 2), IsDisjointSet D → Bornology.IsBounded D →
        IsCompact (closure (⋃ T ∈
          ({lpTwoRankOneCLM} : Set (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)),
          T '' D))) ∧
      (∀ D : Set (lp (fun _ : ℕ ↦ ℝ) 2), D ⊆ Metric.closedBall 0 1 → IsDisjointSet D →
        (∀ x ∈ D, ‖x‖ = 1) →
        IsCompact (closure
          ((lpTwoRankOneCLM : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) '' D))) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : IsFrechetSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := IsFrechetSpace.of_normed
  let T₀ : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    (lpTwoRankOneCLM : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
  let 𝒯 : Set (lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := {T₀}
  have hfrechet := disjoint_compact_set_frechet_tfae 𝒯
  have h31 := hfrechet.out 3 1
  have hseq : ∀ x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2, IsDisjointBoundedSeq x →
      IsCompact (closure {y | ∃ S ∈ 𝒯, ∃ n : ℕ, S (x n) = y}) := fun x hx ↦ by
    have heq : {y | ∃ S ∈ 𝒯, ∃ n : ℕ, S (x n) = y} = Set.range (T₀ ∘ x) := by
      ext y
      simp [𝒯, T₀, Set.mem_range]
    rw [heq]
    exact isDisjointlyCompact_lpTwoRankOne.2 x hx
  have h1 : ∀ D : Set (lp (fun _ : ℕ ↦ ℝ) 2), IsDisjointSet D → Bornology.IsBounded D →
      IsCompact (closure (⋃ T ∈ 𝒯, T '' D)) := h31.mp hseq
  let 𝒯_clm : Set (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := {lpTwoRankOneCLM}
  have hclm := disjoint_compact_set_clm_frechet_tfae 𝒯_clm
  have h31_clm := hclm.out 3 1
  have hseq_clm : ∀ x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2, IsDisjointBoundedSeq x →
      IsCompact (closure {y | ∃ S ∈ 𝒯_clm, ∃ n : ℕ, S (x n) = y}) := fun x hx ↦ by
    have heq : {y | ∃ S ∈ 𝒯_clm, ∃ n : ℕ, S (x n) = y} =
        Set.range (lpTwoRankOneCLM ∘ x) := by
      ext y
      simp [𝒯_clm, Set.mem_range]
    rw [heq]
    exact isDisjointlyCompact_lpTwoRankOne.2 x hx
  have h1_clm : ∀ D : Set (lp (fun _ : ℕ ↦ ℝ) 2), IsDisjointSet D → Bornology.IsBounded D →
      IsCompact (closure (⋃ T ∈ 𝒯_clm, T '' D)) := h31_clm.mp hseq_clm
  have hT_bdd : Bornology.IsBounded (T₀ '' Metric.closedBall 0 1) :=
    (NormedSpace.isVonNBounded_iff ℝ).mp
      ((NormedSpace.isVonNBounded_closedBall ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 1).image lpTwoRankOneCLM)
  have hbanach := isDisjointlyCompact_banach_tfae T₀ hT_bdd
  have h3 : ∀ D : Set (lp (fun _ : ℕ ↦ ℝ) 2), D ⊆ Metric.closedBall 0 1 → IsDisjointSet D →
      (∀ x ∈ D, ‖x‖ = 1) → IsCompact (closure (T₀ '' D)) :=
    (hbanach.out 1 3).mp isDisjointlyCompact_lpTwoRankOne
  exact ⟨not_finiteDimensional_lpTwo, lpTwoRankOneCLM_ne_zero, isDisjointlyCompact_lpTwoRankOne,
    isDisjointlyWeaklyCompact_lpTwoRankOne, h1, h1_clm, h3⟩

/-- Sharpness witness: the identity operator on `lp (fun _ : ℕ ↦ ℝ) 2` is topologically bounded
but not disjointly compact, witnessed by the disjoint normalized standard unit vectors
`n ↦ lp.single 2 n 1`. -/
theorem not_isDisjointlyCompact_id_lpTwo :
    ¬ IsDisjointlyCompact (LinearMap.id : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hid
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_disj : Pairwise (fun m n ↦ |e m| ⊓ |e n| = 0) := fun m n hmn ↦ by
    ext k
    rw [lp.inf_apply, lp.abs_apply, lp.abs_apply, lp.coeFn_zero, Pi.zero_apply]
    dsimp [e]
    rcases eq_or_ne k m with rfl | hkm
    · simp [Pi.single_eq_of_ne hmn]
    · simp [Pi.single_eq_of_ne hkm]
  have he_bdd : Bornology.IsBounded (Set.range e) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp [e]
  have hcomp : IsCompact (closure (Set.range e)) := by
    simpa [Function.comp_def] using hid.2 e ⟨he_disj, he_bdd⟩
  obtain ⟨_, -, φ, hφ, hlim⟩ :=
    hcomp.isSeqCompact fun n ↦ subset_closure ⟨n, rfl⟩
  have hdiff : Tendsto (fun n ↦ ‖e (φ (n + 1)) - e (φ n)‖) atTop (𝓝 0) := by
    simpa [sub_self] using ((hlim.comp (tendsto_add_atTop_nat 1)).sub hlim).norm
  have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ ‖e (φ (n + 1)) - e (φ n)‖ := fun n ↦ by
    have hne : φ (n + 1) ≠ φ n := (hφ (Nat.lt_succ_self n)).ne'
    have hle : ‖e (φ (n + 1)) (φ (n + 1)) - e (φ n) (φ (n + 1))‖ ≤
        ‖e (φ (n + 1)) - e (φ n)‖ :=
      lp.norm_apply_le_norm two_ne_zero (e (φ (n + 1)) - e (φ n)) (φ (n + 1))
    simpa [e, Pi.single_eq_of_ne hne] using hle
  linarith [ge_of_tendsto' hdiff hge1]

end ConcreteBenchmarks

end Papers.arxiv_2512_09857
