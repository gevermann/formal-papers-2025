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

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Sequences
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Preliminaries: Orthonormal Sets, Boundedness, and Fréchet Metrics

This module formalizes the Section 2 preliminaries and standing countable-seminorm Fréchet metric
infrastructure from Svetlana Gorokhova, "On ortho and disjointly compact operators acting to
Frechet spaces" (`arXiv:2512.09857`), proved under standard Lean axioms.

## Main declarations

- `IsOrthonormalBasisSet`, `isOrthonormalBasisSet_iff_exists_hilbertBasis`,
  `Orthonormal.exists_isOrthonormalBasisSet_extension`, `exists_isOrthonormalBasisSet`,
  `isOrthonormalBasisSet_range`, `exists_orthonormal_seq_zero_eq`
- `IsBoundedOrthogonalSeq`, `Orthonormal.isBoundedOrthogonalSeq`
- `IsTopologicallyBoundedSet`, `IsTopologicallyBoundedOp`,
  `isTopologicallyBoundedOp_iff_closedBall`, `isTopologicallyBoundedOp_iff_continuous`,
  `isTopologicallyBoundedSet_singleton_iff`
- `seminormDist`, `seminormMetricSpace`, `seminormMetricSpace_toUniformSpace_eq`,
  `mul_seminormDist_le_seminormDist_inv_smul`, `isCompact_closure_iff_forall_seq_tendsto`,
  `not_isCompact_closure_iff_exists_seminormDist_ge`, `IsEquiSeminormDistContinuous`,
  `exists_withSeminorms_nat_of_metrizable`
- `isBounded_image_closedBall_iff_orthonormal`, `continuous_iff_isBounded_orthonormal`,
  `isTopologicallyBoundedSet_tfae`, `isTopologicallyBoundedSet_metrizable_tfae`,
  `isTopologicallyBoundedOp_hilbert_tfae`, `exists_subseq_inner_tendsto_zero_of_weaklyNull`

## Source correspondence

- Standing Fréchet metric `p(x, y)` (Section 2, Section 3): `seminormDist`,
  `mem_nhds_iff_seminormDist`, `seminormMetricSpace`,
  `not_isCompact_closure_iff_exists_seminormDist_ge`.
- `\label{b-prop-G2024}` (Proposition 2.2): `isBounded_image_closedBall_iff_orthonormal`,
  `continuous_iff_isBounded_orthonormal`.
- `\label{set bounded to TVS}` (Theorem 2.3): `isTopologicallyBoundedSet_tfae`,
  `isTopologicallyBoundedSet_metrizable_tfae`.
- `\label{bounded to TVS}` (Corollary 2.4): `isTopologicallyBoundedOp_hilbert_tfae`.
- `\label{wc-prop}` (Lemma 2.5): `exists_subseq_inner_tendsto_zero_of_weaklyNull`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Function Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2512_09857

/-! ### Orthonormal Basis Sets and Bounded Orthogonal Sequences -/

section OrthonormalSets

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A subset `ℰ` of a real inner product space `H` is an *orthonormal basis set* if it is
orthonormal and its linear span has trivial orthogonal complement. -/
def IsOrthonormalBasisSet (ℰ : Set H) : Prop :=
  Orthonormal ℝ ((↑) : ℰ → H) ∧ (Submodule.span ℝ ℰ)ᗮ = ⊥

theorem isOrthonormalBasisSet_def (ℰ : Set H) :
    IsOrthonormalBasisSet ℰ = (Orthonormal ℝ ((↑) : ℰ → H) ∧ (Submodule.span ℝ ℰ)ᗮ = ⊥) :=
  rfl

@[simp, grind =]
theorem isOrthonormalBasisSet_iff {ℰ : Set H} :
    IsOrthonormalBasisSet ℰ ↔ Orthonormal ℝ ((↑) : ℰ → H) ∧ (Submodule.span ℝ ℰ)ᗮ = ⊥ :=
  Iff.rfl

/-- An orthonormal basis set in a Hilbert space `H` is equivalently the range of the canonical
inclusion of a `HilbertBasis ℰ ℝ H`. -/
theorem isOrthonormalBasisSet_iff_exists_hilbertBasis [CompleteSpace H] {ℰ : Set H} :
    IsOrthonormalBasisSet ℰ ↔ ∃ b : HilbertBasis ℰ ℝ H, ⇑b = ((↑) : ℰ → H) := by
  constructor
  · rintro ⟨h_ortho, h_orth⟩
    refine ⟨HilbertBasis.mkOfOrthogonalEqBot h_ortho ?_,
      HilbertBasis.coe_mkOfOrthogonalEqBot h_ortho _⟩
    simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using h_orth
  · rintro ⟨b, hb⟩
    refine ⟨hb ▸ b.orthonormal, ?_⟩
    have hrange : Set.range b = ℰ := by
      rw [hb, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    rw [← Submodule.orthogonal_eq_top_iff, Submodule.orthogonal_orthogonal_eq_closure, ← hrange]
    exact b.dense_span

/-- Any orthonormal subset of a Hilbert space extends to an orthonormal basis set. -/
theorem Orthonormal.exists_isOrthonormalBasisSet_extension [CompleteSpace H] {s : Set H}
    (hs : Orthonormal ℝ ((↑) : s → H)) :
    ∃ ℰ : Set H, s ⊆ ℰ ∧ IsOrthonormalBasisSet ℰ := by
  obtain ⟨ℰ, b, hsℰ, hb⟩ := hs.exists_hilbertBasis_extension
  exact ⟨ℰ, hsℰ, isOrthonormalBasisSet_iff_exists_hilbertBasis.mpr ⟨b, hb⟩⟩

/-- Every real Hilbert space admits an orthonormal basis set. -/
theorem exists_isOrthonormalBasisSet [CompleteSpace H] :
    ∃ ℰ : Set H, IsOrthonormalBasisSet ℰ := by
  obtain ⟨ℰ, -, hℰ⟩ :=
    Orthonormal.exists_isOrthonormalBasisSet_extension (orthonormal_empty ℝ H)
  exact ⟨ℰ, hℰ⟩

/-- The range of any `HilbertBasis ι ℝ H` is an orthonormal basis set. -/
theorem isOrthonormalBasisSet_range [CompleteSpace H] {ι : Type*} (b : HilbertBasis ι ℝ H) :
    IsOrthonormalBasisSet (Set.range b) := by
  refine ⟨b.orthonormal.toSubtypeRange, ?_⟩
  rw [← Submodule.orthogonal_eq_top_iff, Submodule.orthogonal_orthogonal_eq_closure]
  exact b.dense_span

/-- A sequence `x : ℕ → H` is a *bounded orthogonal sequence* if its range is norm-bounded and
distinct terms are pairwise orthogonal. -/
def IsBoundedOrthogonalSeq (x : ℕ → H) : Prop :=
  Bornology.IsBounded (Set.range x) ∧ Pairwise fun m n ↦ ⟪x m, x n⟫_ℝ = 0

theorem isBoundedOrthogonalSeq_def (x : ℕ → H) :
    IsBoundedOrthogonalSeq x =
      (Bornology.IsBounded (Set.range x) ∧ Pairwise fun m n ↦ ⟪x m, x n⟫_ℝ = 0) :=
  rfl

@[simp, grind =]
theorem isBoundedOrthogonalSeq_iff {x : ℕ → H} :
    IsBoundedOrthogonalSeq x ↔
      Bornology.IsBounded (Set.range x) ∧ Pairwise fun m n ↦ ⟪x m, x n⟫_ℝ = 0 :=
  Iff.rfl

/-- Every orthonormal sequence in an inner product space is a bounded orthogonal sequence. -/
theorem Orthonormal.isBoundedOrthogonalSeq {x : ℕ → H} (hx : Orthonormal ℝ x) :
    IsBoundedOrthogonalSeq x := by
  refine ⟨(Metric.isBounded_closedBall (x := (0 : H)) (r := 1)).subset ?_,
    fun _ _ hmn ↦ hx.inner_eq_zero hmn⟩
  rintro _ ⟨n, rfl⟩
  simp only [Metric.mem_closedBall, dist_zero_right, hx.norm_eq_one n, le_rfl]

/-- Every unit vector `w` in an infinite-dimensional real Hilbert space `H` is the initial term
of an orthonormal sequence `u : ℕ → H`. -/
theorem exists_orthonormal_seq_zero_eq [CompleteSpace H] (hH : ¬ FiniteDimensional ℝ H)
    {w : H} (hw : ‖w‖ = 1) :
    ∃ u : ℕ → H, Orthonormal ℝ u ∧ u 0 = w := by
  have hs : Orthonormal ℝ ((↑) : ({w} : Set H) → H) := by
    rw [orthonormal_iff_ite]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rw [Set.mem_singleton_iff] at hx hy
    subst hx; subst hy
    simp [hw]
  obtain ⟨ℰ, hwℰ, hℰ_ortho, hℰ_orth⟩ :=
    Orthonormal.exists_isOrthonormalBasisSet_extension hs
  have hℰ_inf : ℰ.Infinite := by
    intro hfin
    have hfd : FiniteDimensional ℝ (Submodule.span ℝ ℰ) :=
      FiniteDimensional.span_of_finite ℝ hfin
    have hclosed : IsClosed (Submodule.span ℝ ℰ : Set H) :=
      (Submodule.span ℝ ℰ).isClosed_of_finiteDimensional
    have htop : Submodule.span ℝ ℰ = ⊤ := by
      rw [← hclosed.submodule_topologicalClosure_eq,
        ← Submodule.orthogonal_orthogonal_eq_closure, hℰ_orth]
      exact (Submodule.orthogonal_eq_top_iff _).mpr rfl
    have : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := htop ▸ hfd
    exact hH (Submodule.topEquiv (R := ℝ) (M := H)).finiteDimensional
  have hdiff_inf : (ℰ \ {w}).Infinite := hℰ_inf.sdiff (Set.finite_singleton w)
  let _ : Infinite ↥(ℰ \ {w}) := hdiff_inf.to_subtype
  let e : ℕ ↪ ↥(ℰ \ {w}) := Infinite.natEmbedding ↥(ℰ \ {w})
  let u : ℕ → H := fun n ↦ match n with | 0 => w | n + 1 => (e n : H)
  have hu_mem (n : ℕ) : u n ∈ ℰ := by
    cases n with
    | zero => exact hwℰ (Set.mem_singleton w)
    | succ n => exact (e n).2.1
  have hu_inj : Function.Injective u := by
    intro i j hij
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact False.elim ((e j).2.2 (by simpa [u] using hij.symm))
    | succ i =>
      cases j with
      | zero => exact False.elim ((e i).2.2 (by simpa [u] using hij))
      | succ j =>
        congr 1
        exact e.injective (Subtype.ext (by simpa [u] using hij))
  refine ⟨u, ?_, rfl⟩
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst hij
    simp [hℰ_ortho.norm_eq_one ⟨u i, hu_mem i⟩]
  · have hsub_ne : (⟨u i, hu_mem i⟩ : ℰ) ≠ ⟨u j, hu_mem j⟩ :=
      fun h ↦ hij (hu_inj (congrArg Subtype.val h))
    simpa [hij] using hℰ_ortho.inner_eq_zero hsub_ne

end OrthonormalSets

/-! ### Topologically Bounded Sets and Operators -/

section TopologicallyBounded

/-- A set `𝒯` of linear operators from a normed space `H` to a topological vector space `Y` is
*topologically bounded* if `⋃ T ∈ 𝒯, T (closedBall 0 1)` is von Neumann bounded in `Y`. -/
def IsTopologicallyBoundedSet {H Y : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (𝒯 : Set (H →ₗ[ℝ] Y)) : Prop :=
  Bornology.IsVonNBounded ℝ (⋃ T ∈ 𝒯, T '' Metric.closedBall 0 1)

theorem isTopologicallyBoundedSet_def {H Y : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (𝒯 : Set (H →ₗ[ℝ] Y)) :
    IsTopologicallyBoundedSet 𝒯 =
      Bornology.IsVonNBounded ℝ (⋃ T ∈ 𝒯, T '' Metric.closedBall 0 1) :=
  rfl

@[simp, grind =]
theorem isTopologicallyBoundedSet_iff {H Y : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] {𝒯 : Set (H →ₗ[ℝ] Y)} :
    IsTopologicallyBoundedSet 𝒯 ↔
      Bornology.IsVonNBounded ℝ (⋃ T ∈ 𝒯, T '' Metric.closedBall 0 1) :=
  Iff.rfl

/-- A linear operator `T : E →ₗ[ℝ] Y` between topological vector spaces is *topologically
bounded* if it maps every von Neumann bounded set in `E` to a von Neumann bounded set in `Y`. -/
def IsTopologicallyBoundedOp {E Y : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (T : E →ₗ[ℝ] Y) : Prop :=
  ∀ B : Set E, Bornology.IsVonNBounded ℝ B → Bornology.IsVonNBounded ℝ (T '' B)

theorem isTopologicallyBoundedOp_def {E Y : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (T : E →ₗ[ℝ] Y) :
    IsTopologicallyBoundedOp T =
      ∀ B : Set E, Bornology.IsVonNBounded ℝ B → Bornology.IsVonNBounded ℝ (T '' B) :=
  rfl

@[simp, grind =]
theorem isTopologicallyBoundedOp_iff {E Y : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] {T : E →ₗ[ℝ] Y} :
    IsTopologicallyBoundedOp T ↔
      ∀ B : Set E, Bornology.IsVonNBounded ℝ B → Bornology.IsVonNBounded ℝ (T '' B) :=
  Iff.rfl

/-- A linear operator from a normed space `E` to a real vector space `Y` with a topology and
continuous constant scalar multiplication is topologically bounded if and only if the image of the
closed unit ball is von Neumann bounded. -/
theorem isTopologicallyBoundedOp_iff_closedBall {E Y : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [ContinuousConstSMul ℝ Y] (T : E →ₗ[ℝ] Y) :
    IsTopologicallyBoundedOp T ↔ Bornology.IsVonNBounded ℝ (T '' Metric.closedBall 0 1) := by
  constructor
  · exact fun hT ↦ hT _ (NormedSpace.isVonNBounded_closedBall ℝ E 1)
  · intro h_ball B hB
    rw [NormedSpace.isVonNBounded_iff, NormedSpace.isBounded_iff_subset_smul_closedBall ℝ] at hB
    obtain ⟨a, ha⟩ := hB
    have hsub : T '' B ⊆ a • (T '' Metric.closedBall 0 1) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := ha hx
      exact ⟨T y, Set.mem_image_of_mem T hy, (T.map_smul a y).symm⟩
    let f : Y →L[ℝ] Y := a • ContinuousLinearMap.id ℝ Y
    exact Bornology.IsVonNBounded.subset hsub (by simpa [f, Set.image_smul] using h_ball.image f)

/-- A linear operator from a normed space `E` to a topological additive group `Y` is
topologically bounded if and only if it is continuous. -/
theorem isTopologicallyBoundedOp_iff_continuous {E Y : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] (T : E →ₗ[ℝ] Y) :
    IsTopologicallyBoundedOp T ↔ Continuous T := by
  constructor
  · intro hT
    exact (T.clmOfExistsBoundedImage ⟨Metric.closedBall 0 1,
      Metric.closedBall_mem_nhds 0 zero_lt_one,
      hT _ (NormedSpace.isVonNBounded_closedBall ℝ E 1)⟩).continuous
  · intro hcont B hB
    exact hB.image (⟨T, hcont⟩ : E →L[ℝ] Y)

/-- A singleton operator set `{T}` is topologically bounded if and only if `T` is topologically
bounded. -/
theorem isTopologicallyBoundedSet_singleton_iff {H Y : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [ContinuousConstSMul ℝ Y] (T : H →ₗ[ℝ] Y) :
    IsTopologicallyBoundedSet {T} ↔ IsTopologicallyBoundedOp T := by
  rw [isTopologicallyBoundedSet_iff, isTopologicallyBoundedOp_iff_closedBall]
  simp

end TopologicallyBounded

/-! ### Countable-Seminorm Fréchet Metric `seminormDist` -/

section SeminormDist

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- The canonical Fréchet distance induced by a countable family of seminorms
`q : ℕ → Seminorm ℝ Y`: `∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) * (q k (x - y) / (1 + q k (x - y)))`. -/
noncomputable def seminormDist (q : ℕ → Seminorm ℝ Y) (x y : Y) : ℝ :=
  ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) * (q k (x - y) / (1 + q k (x - y)))

theorem seminormDist_def (q : ℕ → Seminorm ℝ Y) (x y : Y) :
    seminormDist q x y =
      ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) * (q k (x - y) / (1 + q k (x - y))) :=
  rfl

private lemma summable_half_pow_succ : Summable (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1)) := by
  simpa only [pow_succ'] using
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left _

private lemma tsum_half_pow_succ : (∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1)) = 1 := by
  simp_rw [pow_succ', ← one_div]
  rw [tsum_mul_left, tsum_geometric_two]
  norm_num

private lemma div_one_add_lt_one {t : ℝ} (ht : 0 ≤ t) : t / (1 + t) < 1 := by
  rw [div_lt_one (by positivity)]; linarith

private lemma div_one_add_le_div_one_add {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  have hb : 0 ≤ b := ha.trans hab
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma div_one_add_lt_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a / (1 + a) < b / (1 + b) ↔ a < b := by
  have ha1 : 0 < 1 + a := by linarith
  have hb1 : 0 < 1 + b := by linarith
  rw [div_lt_div_iff₀ ha1 hb1]
  constructor <;> intro h <;> nlinarith

private lemma div_one_add_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) / (1 + (a + b)) ≤ a / (1 + a) + b / (1 + b) := by
  rw [add_div]
  exact add_le_add
    (div_le_div_of_nonneg_left ha (by linarith) (by linarith))
    (div_le_div_of_nonneg_left hb (by linarith) (by linarith))

/-- Every summand of `seminormDist q x y` is summable over `k : ℕ`. -/
theorem summable_seminormDist_term (q : ℕ → Seminorm ℝ Y) (x y : Y) :
    Summable fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1) * (q k (x - y) / (1 + q k (x - y))) :=
  summable_half_pow_succ.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (by positivity) (div_nonneg (apply_nonneg _ _) (by positivity)))
    (fun _ ↦ mul_le_of_le_one_right (by positivity) (div_one_add_lt_one (apply_nonneg _ _)).le)

private lemma seminormDist_tail_le (q : ℕ → Seminorm ℝ Y) (x y : Y) (N : ℕ) :
    ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + N + 1) * (q (k + N) (x - y) / (1 + q (k + N) (x - y))) ≤
      (2⁻¹ : ℝ) ^ N := by
  have hsumm_tail : Summable (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + N + 1)) := by
    simpa [add_assoc] using (summable_nat_add_iff N).mpr summable_half_pow_succ
  have hsumm_d := (summable_nat_add_iff N).mpr (summable_seminormDist_term q x y)
  have hle : (∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + N + 1) *
      (q (k + N) (x - y) / (1 + q (k + N) (x - y)))) ≤ ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + N + 1) :=
    hsumm_d.tsum_le_tsum
      (fun _ ↦ mul_le_of_le_one_right (by positivity)
        (div_one_add_lt_one (apply_nonneg _ _)).le) hsumm_tail
  have heq : ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + N + 1) = (2⁻¹ : ℝ) ^ N := by
    have hrew : ∀ k : ℕ, (2⁻¹ : ℝ) ^ (k + N + 1) = (2⁻¹ : ℝ) ^ N * (2⁻¹ : ℝ) ^ (k + 1) :=
      fun k ↦ by rw [← pow_add]; congr 1; omega
    simp_rw [hrew, tsum_mul_left, tsum_half_pow_succ, mul_one]
  exact hle.trans_eq heq

/-- `seminormDist q x y` is nonnegative for any countable family of seminorms `q`. -/
theorem seminormDist_nonneg (q : ℕ → Seminorm ℝ Y) (x y : Y) : 0 ≤ seminormDist q x y :=
  tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (div_nonneg (apply_nonneg _ _) (by positivity))

@[simp]
theorem seminormDist_self (q : ℕ → Seminorm ℝ Y) (x : Y) : seminormDist q x x = 0 := by
  simp [seminormDist]

/-- `seminormDist q` is symmetric: `seminormDist q x y = seminormDist q y x`. -/
theorem seminormDist_comm (q : ℕ → Seminorm ℝ Y) (x y : Y) :
    seminormDist q x y = seminormDist q y x := by
  simp only [seminormDist]
  congr 1; ext k; rw [← neg_sub x y, map_neg_eq_map]

/-- `seminormDist q` satisfies the triangle inequality. -/
theorem seminormDist_triangle (q : ℕ → Seminorm ℝ Y) (x y z : Y) :
    seminormDist q x z ≤ seminormDist q x y + seminormDist q y z := by
  have hterm (k : ℕ) :
      (2⁻¹ : ℝ) ^ (k + 1) * (q k (x - z) / (1 + q k (x - z))) ≤
        (2⁻¹ : ℝ) ^ (k + 1) * (q k (x - y) / (1 + q k (x - y))) +
          (2⁻¹ : ℝ) ^ (k + 1) * (q k (y - z) / (1 + q k (y - z))) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have htri : q k (x - z) ≤ q k (x - y) + q k (y - z) := by
      calc q k (x - z) = q k ((x - y) + (y - z)) := by rw [sub_add_sub_cancel]
        _ ≤ q k (x - y) + q k (y - z) := map_add_le_add _ _ _
    exact (div_one_add_le_div_one_add (apply_nonneg _ _) htri).trans
      (div_one_add_add_le (apply_nonneg _ _) (apply_nonneg _ _))
  calc
    seminormDist q x z ≤ ∑' k : ℕ,
        ((2⁻¹ : ℝ) ^ (k + 1) * (q k (x - y) / (1 + q k (x - y))) +
          (2⁻¹ : ℝ) ^ (k + 1) * (q k (y - z) / (1 + q k (y - z)))) :=
      (summable_seminormDist_term q x z).tsum_le_tsum hterm
        ((summable_seminormDist_term q x y).add (summable_seminormDist_term q y z))
    _ = seminormDist q x y + seminormDist q y z :=
      (summable_seminormDist_term q x y).tsum_add (summable_seminormDist_term q y z)

/-- `seminormDist q` is translation-invariant under subtraction. -/
theorem seminormDist_sub_eq (q : ℕ → Seminorm ℝ Y) (x y z : Y) :
    seminormDist q (x - z) (y - z) = seminormDist q x y := by
  simp [seminormDist, sub_sub_sub_cancel_right]

/-- `seminormDist q x y` equals `seminormDist q (x - y) 0`. -/
theorem seminormDist_sub_zero (q : ℕ → Seminorm ℝ Y) (x y : Y) :
    seminormDist q x y = seminormDist q (x - y) 0 := by
  simp [seminormDist]

/-- `seminormDist q x y` is bounded above by `1`. -/
theorem seminormDist_le_one (q : ℕ → Seminorm ℝ Y) (x y : Y) :
    seminormDist q x y ≤ 1 := by
  rw [seminormDist]
  simpa using seminormDist_tail_le q x y 0

/-- Scaling estimate for `seminormDist` under positive scalar inversion: for every `β > 0`,
`(β⁻¹ / (β + β⁻¹)) * seminormDist q x y ≤ seminormDist q (β⁻¹ • x) (β⁻¹ • y)`. -/
theorem mul_seminormDist_le_seminormDist_inv_smul (q : ℕ → Seminorm ℝ Y) {β : ℝ} (hβ : 0 < β)
    (x y : Y) :
    (β⁻¹ / (β + β⁻¹)) * seminormDist q x y ≤ seminormDist q (β⁻¹ • x) (β⁻¹ • y) := by
  rw [seminormDist, seminormDist, ← tsum_mul_left]
  refine ((summable_seminormDist_term q x y).mul_left _).tsum_le_tsum ?_
    (summable_seminormDist_term q (β⁻¹ • x) (β⁻¹ • y))
  intro k
  have hqk : q k (β⁻¹ • x - β⁻¹ • y) = β⁻¹ * q k (x - y) := by
    rw [← smul_sub, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le)]
  rw [hqk]
  have h1 : (β⁻¹ / (β + β⁻¹)) * ((2⁻¹ : ℝ) ^ (k + 1) * (q k (x - y) / (1 + q k (x - y)))) =
      (2⁻¹ : ℝ) ^ (k + 1) * ((β⁻¹ * q k (x - y)) / ((β + β⁻¹) * (1 + q k (x - y)))) := by
    field_simp
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : 1 + β⁻¹ * q k (x - y) ≤ (β + β⁻¹) * (1 + q k (x - y)) := by
    have h2 : (2 : ℝ) ≤ β + β⁻¹ := by
      have : 0 ≤ (β - 1) ^ 2 := sq_nonneg (β - 1)
      rw [← mul_le_mul_iff_right₀ hβ]
      nlinarith [mul_inv_cancel₀ hβ.ne']
    have h3 : 0 ≤ β * q k (x - y) := mul_nonneg hβ.le (apply_nonneg _ _)
    nlinarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle

section Topology

variable [TopologicalSpace Y]

/-- Neighborhoods of `x` in a topology generated by `q : ℕ → Seminorm ℝ Y` are characterized by
`seminormDist q`-balls. -/
theorem mem_nhds_iff_seminormDist {q : ℕ → Seminorm ℝ Y} (hq : WithSeminorms q) {x : Y}
    {s : Set Y} :
    s ∈ 𝓝 x ↔ ∃ ε > 0, ∀ y, seminormDist q x y < ε → y ∈ s := by
  constructor
  · intro hs
    obtain ⟨F, r, hr, hFr⟩ := (hq.mem_nhds_iff x s).mp hs
    by_cases hF : F = ∅
    · exact ⟨1, zero_lt_one, fun y _ ↦ hFr (by simp [hF, hr])⟩
    · set K : ℕ := F.sup id
      refine ⟨(2⁻¹ : ℝ) ^ (K + 1) * (r / (1 + r)), by positivity, fun y hy ↦ hFr ?_⟩
      rw [Seminorm.mem_ball]
      refine Seminorm.finset_sup_apply_lt hr fun k hk ↦ ?_
      have hpow : (2⁻¹ : ℝ) ^ (K + 1) ≤ (2⁻¹ : ℝ) ^ (k + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num)
          (Nat.add_le_add_right (Finset.le_sup (f := id) hk) 1)
      have hterm_le : (2⁻¹ : ℝ) ^ (k + 1) * (q k (x - y) / (1 + q k (x - y))) ≤
          seminormDist q x y :=
        (summable_seminormDist_term q x y).le_tsum k fun _ _ ↦
          mul_nonneg (by positivity) (div_nonneg (apply_nonneg _ _) (by positivity))
      have hmul_le : (2⁻¹ : ℝ) ^ (K + 1) * (q k (x - y) / (1 + q k (x - y))) ≤
          (2⁻¹ : ℝ) ^ (k + 1) * (q k (x - y) / (1 + q k (x - y))) :=
        mul_le_mul_of_nonneg_right hpow (div_nonneg (apply_nonneg _ _) (by positivity))
      have hlt : q k (x - y) / (1 + q k (x - y)) < r / (1 + r) :=
        lt_of_mul_lt_mul_left ((hmul_le.trans hterm_le).trans_lt hy) (by positivity)
      rw [div_one_add_lt_iff (apply_nonneg _ _) hr.le] at hlt
      simpa only [← neg_sub x y, map_neg_eq_map] using hlt
  · rintro ⟨ε, hε, hball⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp <|
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (gt_mem_nhds (half_pos hε))
    have hU : (Finset.range N |>.sup q).ball x (ε / 2) ∈ 𝓝 x :=
      (hq.mem_nhds_iff x _).mpr ⟨Finset.range N, ε / 2, half_pos hε, subset_rfl⟩
    refine Filter.mem_of_superset hU fun y hy ↦ hball y ?_
    rw [Seminorm.mem_ball] at hy
    rw [seminormDist, ← (summable_seminormDist_term q x y).sum_add_tsum_nat_add N]
    have hhead : ∑ k ∈ Finset.range N,
        (2⁻¹ : ℝ) ^ (k + 1) * (q k (x - y) / (1 + q k (x - y))) ≤ ε / 2 := calc
      _ ≤ ∑ k ∈ Finset.range N, (2⁻¹ : ℝ) ^ (k + 1) * (ε / 2) := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hnn : 0 ≤ q k (x - y) := apply_nonneg _ _
          refine (div_le_self hnn (by linarith)).trans ?_
          rw [← neg_sub y x, map_neg_eq_map]
          exact ((Finset.le_sup (f := q) hk : q k ≤ (Finset.range N).sup q) (y - x)).trans hy.le
      _ = (∑ k ∈ Finset.range N, (2⁻¹ : ℝ) ^ (k + 1)) * (ε / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
          (tsum_half_pow_succ ▸ summable_half_pow_succ.sum_le_tsum (Finset.range N) fun _ _ ↦
            by positivity) (half_pos hε).le
      _ = ε / 2 := one_mul _
    have htail := (seminormDist_tail_le q x y N).trans_lt (hN N le_rfl)
    linarith

/-- A set `s` in a topology generated by `q : ℕ → Seminorm ℝ Y` is open if and only if around
each point of `s` it contains an open `seminormDist q`-ball. -/
theorem isOpen_iff_seminormDist {q : ℕ → Seminorm ℝ Y} (hq : WithSeminorms q) (s : Set Y) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, seminormDist q x y < ε → y ∈ s := by
  rw [isOpen_iff_mem_nhds]
  exact forall₂_congr fun _ _ ↦ mem_nhds_iff_seminormDist hq

@[simp]
theorem seminormDist_eq_zero_iff [T2Space Y] {q : ℕ → Seminorm ℝ Y} (hq : WithSeminorms q)
    {x y : Y} :
    seminormDist q x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hzero : x - y = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := hq.separating_of_T1 (x - y) hne
      have hk_le : (2⁻¹ : ℝ) ^ (k + 1) * (q k (x - y) / (1 + q k (x - y))) ≤
          seminormDist q x y :=
        (summable_seminormDist_term q x y).le_tsum k fun _ _ ↦
          mul_nonneg (by positivity) (div_nonneg (apply_nonneg _ _) (by positivity))
      have hqpos : 0 < q k (x - y) := lt_of_le_of_ne (apply_nonneg _ _) hk.symm
      linarith [mul_pos (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1))
        (by positivity : 0 < q k (x - y) / (1 + q k (x - y)))]
    exact sub_eq_zero.mp hzero
  · rintro rfl
    exact seminormDist_self q _

/-- In a topology generated by `q : ℕ → Seminorm ℝ Y`, a map `u : α → Y` tends to `y` along a
filter `l` if and only if `seminormDist q (u n) y` tends to `0` along `l`. -/
theorem tendsto_seminormDist_iff {q : ℕ → Seminorm ℝ Y} (hq : WithSeminorms q) {α : Type*}
    {l : Filter α} {u : α → Y} {y : Y} :
    Tendsto (fun n ↦ seminormDist q (u n) y) l (𝓝 0) ↔ Tendsto u l (𝓝 y) := by
  rw [Metric.tendsto_nhds, tendsto_nhds]
  constructor
  · intro h s hs hys
    obtain ⟨ε, hε, hball⟩ := (mem_nhds_iff_seminormDist hq).mp (hs.mem_nhds hys)
    filter_upwards [h ε hε] with n hn
    apply hball
    rw [seminormDist_comm]
    simpa [Real.dist_eq, abs_of_nonneg (seminormDist_nonneg q (u n) y)] using hn
  · intro h ε hε
    have hmem : {z : Y | seminormDist q y z < ε} ∈ 𝓝 y :=
      (mem_nhds_iff_seminormDist hq).mpr ⟨ε, hε, fun _ hz ↦ hz⟩
    obtain ⟨s, hs_sub, hs_open, hys⟩ := mem_nhds_iff.mp hmem
    filter_upwards [h s hs_open hys] with n hn
    have hdist : seminormDist q (u n) y < ε := by
      rw [seminormDist_comm]
      exact hs_sub hn
    simpa [Real.dist_eq, abs_of_nonneg (seminormDist_nonneg q (u n) y)] using hdist

/-- In a topology generated by `q : ℕ → Seminorm ℝ Y`, a map `u : α → Y` tends to `0` along a
filter `l` if and only if `seminormDist q (u n) 0` tends to `0` along `l`. -/
theorem tendsto_seminormDist_zero_iff {q : ℕ → Seminorm ℝ Y} (hq : WithSeminorms q) {α : Type*}
    {l : Filter α} {u : α → Y} :
    Tendsto (fun n ↦ seminormDist q (u n) 0) l (𝓝 0) ↔ Tendsto u l (𝓝 0) :=
  tendsto_seminormDist_iff hq

/-- Explicit pseudo-metric space structure on `Y` induced by `seminormDist q` whose underlying
topology agrees definitionally with `‹TopologicalSpace Y›`. -/
@[instance_reducible]
noncomputable def seminormPseudoMetricSpace {q : ℕ → Seminorm ℝ Y} (hq : WithSeminorms q) :
    PseudoMetricSpace Y :=
  PseudoMetricSpace.ofDistTopology (seminormDist q) (seminormDist_self q) (seminormDist_comm q)
    (seminormDist_triangle q) (isOpen_iff_seminormDist hq)

/-- The topology underlying `seminormPseudoMetricSpace hq` equals `‹TopologicalSpace Y›`. -/
theorem seminormPseudoMetricSpace_toTopologicalSpace {q : ℕ → Seminorm ℝ Y}
    (hq : WithSeminorms q) :
    (seminormPseudoMetricSpace hq).toUniformSpace.toTopologicalSpace = ‹TopologicalSpace Y› :=
  rfl

/-- Explicit metric space structure on a Hausdorff `WithSeminorms q` space `Y` induced by
`seminormDist q`, whose underlying topology agrees definitionally with `‹TopologicalSpace Y›`. -/
@[instance_reducible]
noncomputable def seminormMetricSpace [T2Space Y] {q : ℕ → Seminorm ℝ Y} (hq : WithSeminorms q) :
    MetricSpace Y :=
  MetricSpace.ofDistTopology (seminormDist q) (seminormDist_self q) (seminormDist_comm q)
    (seminormDist_triangle q) (isOpen_iff_seminormDist hq)
    (fun _ _ h ↦ (seminormDist_eq_zero_iff hq).mp h)

/-- On a Hausdorff space `Y`, the topology underlying `seminormMetricSpace hq` equals
`‹TopologicalSpace Y›`. -/
theorem seminormMetricSpace_toTopologicalSpace [T2Space Y] {q : ℕ → Seminorm ℝ Y}
    (hq : WithSeminorms q) :
    (seminormMetricSpace hq).toUniformSpace.toTopologicalSpace = ‹TopologicalSpace Y› :=
  rfl

/-- Any Hausdorff space whose topology is generated by a countable family of seminorms is
metrizable. -/
theorem metrizableSpace_of_withSeminorms [T2Space Y] {q : ℕ → Seminorm ℝ Y}
    (hq : WithSeminorms q) : TopologicalSpace.MetrizableSpace Y := by
  let _ : MetricSpace Y := seminormMetricSpace hq
  infer_instance

private lemma seminormPseudoMetricSpace_isUniformAddGroup {q : ℕ → Seminorm ℝ Y}
    (hq : WithSeminorms q) :
    @IsUniformAddGroup Y (seminormPseudoMetricSpace hq).toUniformSpace _ := by
  let _ : PseudoMetricSpace Y := seminormPseudoMetricSpace hq
  refine @IsUniformAddGroup.mk Y (seminormPseudoMetricSpace hq).toUniformSpace _ ?_
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε / 2, half_pos hε, fun a b hab ↦ ?_⟩
  have h1 : seminormDist q a.1 b.1 < ε / 2 := (le_max_left _ _).trans_lt hab
  have h2 : seminormDist q a.2 b.2 < ε / 2 := (le_max_right _ _).trans_lt hab
  change seminormDist q (a.1 - a.2) (b.1 - b.2) < ε
  calc
    seminormDist q (a.1 - a.2) (b.1 - b.2)
      = seminormDist q ((a.1 - b.1) - (a.2 - b.2)) 0 := by
          rw [seminormDist_sub_zero]; congr 1; abel
    _ = seminormDist q (a.1 - b.1) (a.2 - b.2) := (seminormDist_sub_zero q _ _).symm
    _ ≤ seminormDist q (a.1 - b.1) 0 + seminormDist q 0 (a.2 - b.2) :=
          seminormDist_triangle q _ _ _
    _ = seminormDist q a.1 b.1 + seminormDist q a.2 b.2 := by
          rw [← seminormDist_sub_zero, seminormDist_comm q 0, ← seminormDist_sub_zero]
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- In any Hausdorff space whose topology is generated by a countable family of seminorms `q`,
a set `S` has compact closure if and only if every sequence in `S` admits a subsequence converging
to a point of `closure S`. -/
theorem isCompact_closure_iff_forall_seq_tendsto [T2Space Y] {q : ℕ → Seminorm ℝ Y}
    (hq : WithSeminorms q) {S : Set Y} :
    IsCompact (closure S) ↔
      ∀ u : ℕ → Y, (∀ n, u n ∈ S) →
        ∃ y ∈ closure S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 y) := by
  have _ : TopologicalSpace.MetrizableSpace Y := metrizableSpace_of_withSeminorms hq
  rw [isCompact_iff_isSeqCompact]
  constructor
  · exact fun hseq u hu ↦ hseq (fun n ↦ subset_closure (hu n))
  · intro h w hw
    have hmem (n : ℕ) : ∃ u_n ∈ S, seminormDist q (w n) u_n < (2⁻¹ : ℝ) ^ (n + 1) := by
      have hnhds : {y : Y | seminormDist q (w n) y < (2⁻¹ : ℝ) ^ (n + 1)} ∈ 𝓝 (w n) :=
        (mem_nhds_iff_seminormDist hq).mpr ⟨(2⁻¹ : ℝ) ^ (n + 1), by positivity, fun _ hy ↦ hy⟩
      obtain ⟨u_n, hu_dist, huS⟩ := mem_closure_iff_nhds.mp (hw n) _ hnhds
      exact ⟨u_n, huS, hu_dist⟩
    choose u huS huw using hmem
    obtain ⟨y, hy, φ, hφ, hlim⟩ := h u huS
    refine ⟨y, hy, φ, hφ, (tendsto_seminormDist_iff hq).mp ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp <|
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (gt_mem_nhds (half_pos hε))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp <|
      (Metric.tendsto_nhds.mp ((tendsto_seminormDist_iff hq).mpr hlim)) (ε / 2) (half_pos hε)
    rw [eventually_atTop]
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have htri := seminormDist_triangle q (w (φ k)) (u (φ k)) y
    have h1 : seminormDist q (w (φ k)) (u (φ k)) < ε / 2 := (huw (φ k)).trans_le <|
      (pow_le_pow_of_le_one (by positivity) (by norm_num)
        ((le_max_left N₁ N₂).trans hk |>.trans ((hφ.id_le k).trans (Nat.le_succ _)))).trans
        (hN₁ N₁ le_rfl).le
    have h2 : seminormDist q (u (φ k)) y < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (seminormDist_nonneg q (u (φ k)) y)] using
        hN₂ k ((le_max_right N₁ N₂).trans hk)
    simpa [Real.dist_eq, abs_of_nonneg (seminormDist_nonneg q (w (φ k)) y)] using
      (htri.trans_lt (add_lt_add h1 h2))

end Topology

section Uniformity

/-- For a uniform additive group `Y` whose topology is generated by `q : ℕ → Seminorm ℝ Y`,
the uniformity induced by `seminormPseudoMetricSpace hq` equals the given uniformity `u`. -/
theorem seminormPseudoMetricSpace_toUniformSpace_eq
    [u : UniformSpace Y] [IsUniformAddGroup Y] {q : ℕ → Seminorm ℝ Y} (hq : WithSeminorms q) :
    (seminormPseudoMetricSpace hq).toUniformSpace = u := by
  have hu' : @IsUniformAddGroup Y (seminormPseudoMetricSpace hq).toUniformSpace _ :=
    seminormPseudoMetricSpace_isUniformAddGroup hq
  rw [IsUniformAddGroup.ext_iff hu' ‹IsUniformAddGroup Y›]

/-- For a Hausdorff uniform additive group `Y` whose topology is generated by
`q : ℕ → Seminorm ℝ Y`, the uniformity induced by `seminormMetricSpace hq` equals `u`. -/
theorem seminormMetricSpace_toUniformSpace_eq
    [u : UniformSpace Y] [IsUniformAddGroup Y] [T2Space Y] {q : ℕ → Seminorm ℝ Y}
    (hq : WithSeminorms q) :
    (seminormMetricSpace hq).toUniformSpace = u :=
  seminormPseudoMetricSpace_toUniformSpace_eq hq

/-- In a complete space whose topology is generated by a countable family of seminorms `q`,
a set `S` fails to be relatively compact if and only if it contains a `seminormDist q`-separated
sequence. -/
theorem not_isCompact_closure_iff_exists_seminormDist_ge
    [u : UniformSpace Y] [IsUniformAddGroup Y] [CompleteSpace Y]
    {q : ℕ → Seminorm ℝ Y} (hq : WithSeminorms q) {S : Set Y} :
    ¬ IsCompact (closure S) ↔
      ∃ α > 0, ∃ x : ℕ → Y, (∀ n, x n ∈ S) ∧
        Pairwise fun m n ↦ α ≤ seminormDist q (x m) (x n) := by
  classical
  have hu : (seminormPseudoMetricSpace hq).toUniformSpace = u :=
    seminormPseudoMetricSpace_toUniformSpace_eq hq
  constructor
  · intro hnc
    have hntb : ¬ TotallyBounded S := fun htb ↦
      hnc (htb.closure.isCompact_of_isComplete isClosed_closure.isComplete)
    let _ : PseudoMetricSpace Y := seminormPseudoMetricSpace hq
    rw [← hu, Metric.totallyBounded_iff] at hntb
    push Not at hntb
    obtain ⟨α, hα, hcov⟩ := hntb
    have h_step : ∀ t : Finset Y, ∃ y ∈ S, ∀ z ∈ t, α ≤ seminormDist q z y := by
      intro t
      obtain ⟨y, hyS, hy_not⟩ := Set.not_subset.mp (hcov (t : Set Y) t.finite_toSet)
      refine ⟨y, hyS, fun z hz ↦ ?_⟩
      by_contra hlt
      apply hy_not
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨z, hz, ?_⟩
      change seminormDist q y z < α
      rw [seminormDist_comm]
      exact not_le.mp hlt
    let next (t : Finset Y) : Y := Classical.choose (h_step t)
    let x : ℕ → Y := Nat.lt_wfRel.wf.fix fun n ih ↦
      next ((Finset.range n).attach.image fun k ↦ ih k.1 (Finset.mem_range.1 k.2))
    have hx_eq (n : ℕ) : x n = next ((Finset.range n).image x) := by
      conv_lhs => dsimp only [x]; rw [WellFounded.fix_eq]
      congr 1; ext y
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
    refine ⟨α, hα, x, fun n ↦ (hx_eq n) ▸ (Classical.choose_spec (h_step _)).1, ?_⟩
    intro m n hmn
    rcases hmn.lt_or_gt with hlt | hgt
    · rw [hx_eq n]
      exact (Classical.choose_spec (h_step _)).2 (x m)
        (Finset.mem_image_of_mem x (Finset.mem_range.mpr hlt))
    · rw [seminormDist_comm, hx_eq m]
      exact (Classical.choose_spec (h_step _)).2 (x n)
        (Finset.mem_image_of_mem x (Finset.mem_range.mpr hgt))
  · rintro ⟨α, hα, x, hxS, hsep⟩ hcomp
    have htb : TotallyBounded S := hcomp.totallyBounded.subset subset_closure
    let _ : PseudoMetricSpace Y := seminormPseudoMetricSpace hq
    rw [← hu] at htb
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb (α / 2) (half_pos hα)
    have hf_ex (n : ℕ) : ∃ z ∈ t, seminormDist q (x n) z < α / 2 := by
      obtain ⟨z, hzt, hz⟩ := Set.mem_iUnion₂.mp (ht_cov (hxS n))
      exact ⟨z, hzt, hz⟩
    let f : ℕ → t := fun n ↦
      ⟨Classical.choose (hf_ex n), (Classical.choose_spec (hf_ex n)).1⟩
    let _ : Finite t := ht_fin.to_subtype
    obtain ⟨m, n, hmn, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have h1 : seminormDist q (x m) (f m : Y) < α / 2 := (Classical.choose_spec (hf_ex m)).2
    have h2 : seminormDist q (f m : Y) (x n) < α / 2 := by
      rw [hfeq, seminormDist_comm]
      exact (Classical.choose_spec (hf_ex n)).2
    linarith [hsep hmn, seminormDist_triangle q (x m) (f m : Y) (x n)]

end Uniformity

/-- A family `𝒯` of linear operators `H →ₗ[ℝ] Y` is *equi-`seminormDist q`-continuous* if for
every `ε > 0` there is `δ > 0` such that `‖x - y‖ ≤ δ` implies `seminormDist q (T x) (T y) ≤ ε`
for all `T ∈ 𝒯`. -/
def IsEquiSeminormDistContinuous {H : Type*} [SeminormedAddCommGroup H] [Module ℝ H]
    (q : ℕ → Seminorm ℝ Y) (𝒯 : Set (H →ₗ[ℝ] Y)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : H, ‖x - y‖ ≤ δ → ∀ T ∈ 𝒯, seminormDist q (T x) (T y) ≤ ε

theorem isEquiSeminormDistContinuous_def {H : Type*} [SeminormedAddCommGroup H] [Module ℝ H]
    (q : ℕ → Seminorm ℝ Y) (𝒯 : Set (H →ₗ[ℝ] Y)) :
    IsEquiSeminormDistContinuous q 𝒯 =
      ∀ ε > 0, ∃ δ > 0, ∀ x y : H, ‖x - y‖ ≤ δ → ∀ T ∈ 𝒯, seminormDist q (T x) (T y) ≤ ε :=
  rfl

@[simp, grind =]
theorem isEquiSeminormDistContinuous_iff {H : Type*} [SeminormedAddCommGroup H] [Module ℝ H]
    {q : ℕ → Seminorm ℝ Y} {𝒯 : Set (H →ₗ[ℝ] Y)} :
    IsEquiSeminormDistContinuous q 𝒯 ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : H, ‖x - y‖ ≤ δ → ∀ T ∈ 𝒯, seminormDist q (T x) (T y) ≤ ε :=
  Iff.rfl

end SeminormDist

/-- Every first-countable locally convex real topological vector space has its topology induced
by a countable family of seminorms `q : ℕ → Seminorm ℝ Y`. -/
theorem exists_withSeminorms_nat_of_metrizable {Y : Type*}
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [FirstCountableTopology Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] :
    ∃ q : ℕ → Seminorm ℝ Y, WithSeminorms q := by
  obtain ⟨u, hu_basis, hu_props⟩ :=
    exists_nhds_hasAntitoneBasis_absConvex_open_add_closure_subset (𝕜 := ℝ) (E := Y)
  let s (n : ℕ) : AbsConvexOpenSets ℝ Y :=
    ⟨u n, mem_of_mem_nhds (hu_basis.mem_of_mem trivial), (hu_props n).1, (hu_props n).2.1⟩
  let q : SeminormFamily ℝ Y ℕ := fun n ↦ gaugeSeminormFamily ℝ Y (s n)
  have hq_ball (n : ℕ) : (q n).ball 0 1 = u n := gaugeSeminormFamily_ball (s n)
  refine ⟨q, SeminormFamily.withSeminorms_of_hasBasis q ?_⟩
  refine hu_basis.toHasBasis.to_hasBasis (fun n _ ↦ ?_) (fun V hV ↦ ?_)
  · refine ⟨u n, ?_, Set.Subset.rfl⟩
    have hmem : (q n).ball 0 1 ∈ q.basisSets := q.basisSets_singleton_mem n one_pos
    rwa [hq_ball n] at hmem
  · rw [SeminormFamily.basisSets_iff] at hV
    rcases hV with ⟨t, r, hr, rfl⟩
    have hball_nhds : ∀ n ∈ t, (q n).ball (0 : Y) r ∈ 𝓝 (0 : Y) := fun n _ ↦ by
      have hr' : (r : ℝ) = ‖(r : ℝ)‖ * 1 := by simp [abs_of_pos hr]
      rw [hr', ← Seminorm.smul_ball_zero hr.ne', hq_ball n]
      exact ((hu_props n).1.smul₀ hr.ne').mem_nhds
        ⟨0, mem_of_mem_nhds (hu_basis.mem_of_mem trivial), smul_zero _⟩
    rw [Seminorm.ball_finset_sup_eq_iInter _ _ _ hr]
    have hbi : (⋂ n ∈ t, (q n).ball (0 : Y) r) ∈ 𝓝 (0 : Y) :=
      (Filter.biInter_mem t.finite_toSet).mpr hball_nhds
    obtain ⟨n, -, hn⟩ := hu_basis.toHasBasis.mem_iff.mp hbi
    exact ⟨n, trivial, hn⟩

/-! ### Boundedness Criteria and Weakly Null Inner-Product Subsequences -/

section BoundednessCriteria

private lemma linearIndependent_of_notMem_span {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x : ℕ → H}
    (hx : ∀ n : ℕ, x n ∉ Submodule.span ℝ (x '' Set.Iio n)) :
    LinearIndependent ℝ x := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i his
  by_contra hci
  let t : Finset ℕ := s.filter (fun j ↦ c j ≠ 0)
  have ht_ne : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨his, hci⟩⟩
  let m : ℕ := t.max' ht_ne
  have hm_mem : m ∈ t := Finset.max'_mem t ht_ne
  have hcm : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  have hsum_t : ∑ j ∈ t, c j • x j = 0 := by
    rw [← hc, Finset.sum_filter]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm
    split_ifs with hcj
    · rfl
    · simp [not_not.mp hcj]
  have hsplit : c m • x m + ∑ j ∈ t.erase m, c j • x j = 0 := by
    simpa [Finset.add_sum_erase t (fun j ↦ c j • x j) hm_mem] using hsum_t
  have hxm : x m = ∑ j ∈ t.erase m, (-((c m)⁻¹ * c j)) • x j := by
    have hsmul : x m = -((c m)⁻¹ • ∑ j ∈ t.erase m, c j • x j) := by
      calc x m = (c m)⁻¹ • (c m • x m) := by rw [inv_smul_smul₀ hcm]
        _ = -((c m)⁻¹ • ∑ j ∈ t.erase m, c j • x j) := by
            rw [eq_neg_of_add_eq_zero_left hsplit, smul_neg]
    rw [hsmul, Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, neg_smul]
  refine hx m ?_
  rw [hxm]
  refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨j, lt_of_le_of_ne (Finset.le_max' t j (Finset.mem_of_mem_erase hj))
    (Finset.ne_of_mem_erase hj), rfl⟩

private lemma exists_unit_notMem_span_and_notMem_pow_smul {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hH : ¬ FiniteDimensional ℝ H)
    [AddCommGroup Y] [Module ℝ Y]
    {𝒯 : Set (H →ₗ[ℝ] Y)} {U : Set Y} (hU0 : (0 : Y) ∈ U)
    (hU_bal : Balanced ℝ U) (hU_conv : Convex ℝ U)
    (hU_not : ¬ Absorbs ℝ U (⋃ T ∈ 𝒯, T '' Metric.closedBall 0 1))
    (F : Finset H) (n : ℕ) :
    ∃ (x : H) (T : H →ₗ[ℝ] Y),
      T ∈ 𝒯 ∧ ‖x‖ = 1 ∧ x ∉ Submodule.span ℝ (F : Set H) ∧ T x ∉ (2 : ℝ) ^ (n + 1) • U := by
  rw [absorbs_iff_norm] at hU_not
  push Not at hU_not
  obtain ⟨c, hc_norm, hc_not⟩ := hU_not ((2 : ℝ) ^ (n + 2))
  have hsub_pow : (2 : ℝ) ^ (n + 2) • U ⊆ c • U := hU_bal.smul_mono
    (by simpa [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 2))] using hc_norm)
  have hnot_pow : ¬ (⋃ T ∈ 𝒯, T '' Metric.closedBall 0 1) ⊆ (2 : ℝ) ^ (n + 2) • U :=
    fun h ↦ hc_not (h.trans hsub_pow)
  rw [Set.not_subset] at hnot_pow
  obtain ⟨z, hz_mem, hz_not⟩ := hnot_pow
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hz_mem
  obtain ⟨T, hT, y, hy_ball, rfl⟩ := hz_mem
  have hy_ne : y ≠ 0 := by
    rintro rfl
    exact hz_not (by rw [LinearMap.map_zero]; exact ⟨0, hU0, smul_zero _⟩)
  have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hy_norm_le : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy_ball
  let w : H := ‖y‖⁻¹ • y
  have hw_norm : ‖w‖ = 1 := norm_smul_inv_norm hy_ne
  have hw_not : T w ∉ (2 : ℝ) ^ (n + 2) • U := by
    intro ⟨u, huU, hTw⟩
    apply hz_not
    have hy_eq : T y = ‖y‖ • T w := by
      rw [← LinearMap.map_smul]; congr 1
      dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hy_norm_pos.ne', one_smul]
    have hbal_le : ‖‖y‖‖ ≤ 1 := by rw [Real.norm_of_nonneg (norm_nonneg y)]; exact hy_norm_le
    refine ⟨‖y‖ • u, hU_bal.smul_mem hbal_le huU, ?_⟩
    rw [hy_eq, ← hTw, smul_comm]
  set V : Submodule ℝ H := Submodule.span ℝ (F : Set H)
  by_cases hwV : w ∈ V
  · have hV_fd : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ F.finite_toSet
    have hV_complete : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
    have hV_orth_ne : Vᗮ ≠ ⊥ := by
      intro hbot
      have : FiniteDimensional ℝ (⊤ : Submodule ℝ H) :=
        (Submodule.orthogonal_eq_bot_iff.mp hbot) ▸ hV_fd
      exact hH (Submodule.topEquiv (R := ℝ) (M := H)).finiteDimensional
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_orth_ne
    let v : H := ‖v₀‖⁻¹ • v₀
    have hv_mem : v ∈ Vᗮ := Vᗮ.smul_mem _ hv₀_mem
    have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hv₀_ne
    have hwv : ⟪w, v⟫_ℝ = 0 := (Submodule.mem_orthogonal V v).mp hv_mem w hwV
    have hv_notV : v ∉ V := fun hvV ↦ by
      have h0 := (Submodule.mem_orthogonal V v).mp hv_mem v hvV
      rw [real_inner_self_eq_norm_sq, hv_norm] at h0; norm_num at h0
    let s2 : ℝ := Real.sqrt 2
    have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by positivity)
    let w₁ : H := s2⁻¹ • (w + v)
    let w₂ : H := s2⁻¹ • (w - v)
    have hw1_norm : ‖w₁‖ = 1 := by
      have hsq : ‖w + v‖ ^ 2 = 2 := by rw [norm_add_sq_real, hw_norm, hv_norm, hwv]; ring
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs2_pos.le),
        ← Real.sqrt_sq (norm_nonneg (w + v)), hsq, inv_mul_cancel₀ hs2_pos.ne']
    have hw2_norm : ‖w₂‖ = 1 := by
      have hsq : ‖w - v‖ ^ 2 = 2 := by rw [norm_sub_sq_real, hw_norm, hv_norm, hwv]; ring
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs2_pos.le),
        ← Real.sqrt_sq (norm_nonneg (w - v)), hsq, inv_mul_cancel₀ hs2_pos.ne']
    have hw1_notV : w₁ ∉ V := fun hw1V ↦ hv_notV <| by
      have heq : v = s2 • w₁ - w := by
        dsimp [w₁]; rw [smul_smul, mul_inv_cancel₀ hs2_pos.ne', one_smul, add_sub_cancel_left]
      exact heq ▸ V.sub_mem (V.smul_mem _ hw1V) hwV
    have hw2_notV : w₂ ∉ V := fun hw2V ↦ hv_notV <| by
      have heq : v = w - s2 • w₂ := by
        dsimp [w₂]; rw [smul_smul, mul_inv_cancel₀ hs2_pos.ne', one_smul, sub_sub_cancel]
      exact heq ▸ V.sub_mem hwV (V.smul_mem _ hw2V)
    have hw_comb : w = s2 • ((2⁻¹ : ℝ) • w₁ + (2⁻¹ : ℝ) • w₂) := by
      have hcoef : s2 * (2⁻¹ * s2⁻¹) = (2⁻¹ : ℝ) := by field_simp [hs2_pos.ne']
      calc
        w = (2⁻¹ : ℝ) • (w + v) + (2⁻¹ : ℝ) • (w - v) := by module
        _ = (s2 * (2⁻¹ * s2⁻¹)) • (w + v) + (s2 * (2⁻¹ * s2⁻¹)) • (w - v) := by rw [hcoef]
        _ = s2 • ((2⁻¹ : ℝ) • w₁ + (2⁻¹ : ℝ) • w₂) := by
            dsimp [w₁, w₂]; simp only [smul_add, smul_smul]
    by_cases h1 : T w₁ ∈ (2 : ℝ) ^ (n + 1) • U
    · refine ⟨w₂, T, hT, hw2_norm, hw2_notV, fun h2 ↦ hw_not ?_⟩
      obtain ⟨u, huU, hu_eq⟩ := (hU_conv.smul ((2 : ℝ) ^ (n + 1))) h1 h2
        (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ)) (by positivity) (by positivity) (by norm_num)
      dsimp only at hu_eq
      have hTw : T w = (2 : ℝ) ^ (n + 2) • ((s2 / 2) • u) := by
        calc T w = s2 • ((2⁻¹ : ℝ) • T w₁ + (2⁻¹ : ℝ) • T w₂) := by
              conv_lhs => rw [hw_comb]; simp only [map_smul, map_add]
          _ = s2 • ((2 : ℝ) ^ (n + 1) • u) := by rw [← hu_eq]
          _ = (2 : ℝ) ^ (n + 2) • ((s2 / 2) • u) := by
              rw [smul_smul, smul_smul, pow_succ']; congr 1; ring
      have hbal_coeff : ‖s2 / 2‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (by positivity)]
        have hs2_le : s2 ≤ 2 := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      exact hTw ▸ ⟨(s2 / 2) • u, hU_bal.smul_mem hbal_coeff huU, rfl⟩
    · exact ⟨w₁, T, hT, hw1_norm, hw1_notV, h1⟩
  · refine ⟨w, T, hT, hw_norm, hwV, fun hmem ↦ hw_not ?_⟩
    refine (hU_bal.smul_mono ?_) hmem
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)

private lemma isTopologicallyBoundedSet_of_orthonormal_seq {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hH : ¬ FiniteDimensional ℝ H)
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    {𝒯 : Set (H →ₗ[ℝ] Y)}
    (h_ortho : ∀ x : ℕ → H, Orthonormal ℝ x →
      Bornology.IsVonNBounded ℝ {y | ∃ T ∈ 𝒯, ∃ n : ℕ, T (x n) = y}) :
    IsTopologicallyBoundedSet 𝒯 := by
  classical
  by_contra h_not
  rw [isTopologicallyBoundedSet_iff, (nhds_hasBasis_absConvex ℝ Y).isVonNBounded_iff] at h_not
  push Not at h_not
  obtain ⟨U, ⟨hU_nhds, hU_bal, hU_conv⟩, hU_not⟩ := h_not
  have hU0 : (0 : Y) ∈ U := mem_of_mem_nhds hU_nhds
  have hstep (n : ℕ) (F : Finset H) :
      ∃ p : H × (H →ₗ[ℝ] Y), p.2 ∈ 𝒯 ∧ ‖p.1‖ = 1 ∧
        p.1 ∉ Submodule.span ℝ (F : Set H) ∧ p.2 p.1 ∉ (2 : ℝ) ^ (n + 1) • U := by
    obtain ⟨x, T, hT, hx1, hxspan, hTx⟩ :=
      exists_unit_notMem_span_and_notMem_pow_smul hH hU0 hU_bal hU_conv hU_not F n
    exact ⟨⟨x, T⟩, hT, hx1, hxspan, hTx⟩
  let next (n : ℕ) (F : Finset H) : H × (H →ₗ[ℝ] Y) := Classical.choose (hstep n F)
  let seq : ℕ → H × (H →ₗ[ℝ] Y) := Nat.lt_wfRel.wf.fix fun n ih ↦
    next n ((Finset.range n).attach.image fun k ↦ (ih k.1 (Finset.mem_range.1 k.2)).1)
  let x : ℕ → H := fun n ↦ (seq n).1
  let T_seq : ℕ → H →ₗ[ℝ] Y := fun n ↦ (seq n).2
  have hseq_eq (n : ℕ) : seq n = next n ((Finset.range n).image x) := by
    conv_lhs => dsimp only [seq]; rw [WellFounded.fix_eq]
    congr 1; ext z
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, x]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
  have hspec (n : ℕ) := Classical.choose_spec (hstep n ((Finset.range n).image x))
  have hT_mem (n : ℕ) : T_seq n ∈ 𝒯 := by dsimp [T_seq]; rw [hseq_eq n]; exact (hspec n).1
  have hx_norm (n : ℕ) : ‖x n‖ = 1 := by dsimp [x]; rw [hseq_eq n]; exact (hspec n).2.1
  have hx_notMem (n : ℕ) : x n ∉ Submodule.span ℝ (x '' Set.Iio n) := by
    have him : ((Finset.range n).image x : Set H) = x '' Set.Iio n := by
      ext z; simp [Finset.coe_image]
    rw [← him]; dsimp [x]; rw [hseq_eq n]; exact (hspec n).2.2.1
  have hTx_notMem (n : ℕ) : T_seq n (x n) ∉ (2 : ℝ) ^ (n + 1) • U := by
    dsimp [T_seq, x]; rw [hseq_eq n]; exact (hspec n).2.2.2
  have h_li : LinearIndependent ℝ x := linearIndependent_of_notMem_span hx_notMem
  let u : ℕ → H := InnerProductSpace.gramSchmidtNormed ℝ x
  have hu_ortho : Orthonormal ℝ u := InnerProductSpace.gramSchmidtNormed_orthonormal h_li
  obtain ⟨r, -, hr_abs⟩ := ((h_ortho u hu_ortho) hU_nhds).exists_pos
  let M : ℝ := max r 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have hTu_mem (T : H →ₗ[ℝ] Y) (hT : T ∈ 𝒯) (k : ℕ) : M⁻¹ • T (u k) ∈ U := by
    have hsub := hr_abs M (by rw [Real.norm_of_nonneg hM_pos.le]; exact le_max_left r 1)
    obtain ⟨v, hvU, hv_eq⟩ := hsub ⟨T, hT, k, rfl⟩
    rw [← hv_eq, inv_smul_smul₀ hM_pos.ne']
    exact hvU
  have hx_expand (n : ℕ) : x n = ∑ k : Fin (n + 1), ⟪u k.1, x n⟫_ℝ • u k.1 := by
    have hmem_gs : x n ∈ Submodule.span ℝ (InnerProductSpace.gramSchmidt ℝ x '' Set.Iic n) :=
      InnerProductSpace.mem_span_gramSchmidt ℝ x (le_refl n)
    rw [← InnerProductSpace.span_gramSchmidtNormed x (Set.Iic n)] at hmem_gs
    let v : Fin (n + 1) → H := fun k ↦ u k.1
    have hrange : u '' Set.Iic n = Set.range v := by
      ext z; simp only [Set.mem_image, Set.mem_Iic, Set.mem_range, v]
      exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, h⟩,
        fun ⟨k, h⟩ ↦ ⟨k.1, Nat.lt_succ_iff.mp k.2, h⟩⟩
    rw [hrange, Submodule.mem_span_range_iff_exists_fun] at hmem_gs
    obtain ⟨c, hc⟩ := hmem_gs
    have hcj (j : Fin (n + 1)) : c j = ⟪u j.1, x n⟫_ℝ := by
      rw [← hc]
      simp only [inner_sum, inner_smul_right]
      rw [Finset.sum_eq_single j]
      · dsimp [v]; rw [real_inner_self_eq_norm_sq, hu_ortho.norm_eq_one j.1]; norm_num
      · intro k _ hkj
        dsimp [v]
        rw [hu_ortho.inner_eq_zero (fun h ↦ hkj (Fin.ext h).symm), mul_zero]
      · simp
    calc
      x n = ∑ k : Fin (n + 1), c k • v k := hc.symm
      _ = ∑ k : Fin (n + 1), ⟪u k.1, x n⟫_ℝ • u k.1 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hcj k]
  obtain ⟨K, hMK⟩ : ∃ K : ℕ, M ≤ (2 : ℝ) ^ K :=
    ⟨Nat.ceil M, le_trans (Nat.le_ceil M)
      (by exact_mod_cast (Nat.lt_two_pow_self (n := Nat.ceil M)).le)⟩
  let n : ℕ := 2 * K + 1
  have h_avg : (∑ k : Fin (n + 1),
      ((n + 1 : ℝ))⁻¹ • (⟪u k.1, x n⟫_ℝ • (M⁻¹ • T_seq n (u k.1)))) ∈ U := by
    refine hU_conv.sum_mem (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp) fun k _ ↦ ?_
    have hnorm_in : ‖⟪u k.1, x n⟫_ℝ‖ ≤ 1 :=
      (norm_inner_le_norm _ _).trans_eq (by rw [hu_ortho.norm_eq_one k.1, hx_norm n, mul_one])
    exact hU_bal.smul_mem hnorm_in (hTu_mem (T_seq n) (hT_mem n) k.1)
  have hTx_in : T_seq n (x n) ∈ ((n + 1 : ℝ) * M) • U := by
    refine ⟨_, h_avg, ?_⟩
    calc
      ((n + 1 : ℝ) * M) • (∑ k : Fin (n + 1),
          ((n + 1 : ℝ))⁻¹ • (⟪u k.1, x n⟫_ℝ • (M⁻¹ • T_seq n (u k.1))))
        = ∑ k : Fin (n + 1), ⟪u k.1, x n⟫_ℝ • T_seq n (u k.1) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [smul_smul, smul_smul, smul_smul]
            congr 1
            have hn0 : (n + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hn0, hM_pos.ne']
      _ = T_seq n (x n) := by conv_rhs => rw [hx_expand n]; simp only [map_sum, map_smul]
  have hpow_le : (n + 1 : ℝ) * M ≤ (2 : ℝ) ^ (n + 1) := by
    have h1 : (K + 1 : ℝ) ≤ (2 : ℝ) ^ K := by
      exact_mod_cast (Nat.lt_two_pow_self (n := K) : K < 2 ^ K)
    have h2 : (n + 1 : ℝ) * M ≤ (2 * (K + 1 : ℝ)) * (2 : ℝ) ^ K := by
      have hn_eq : (n + 1 : ℝ) = 2 * (K + 1 : ℝ) := by dsimp [n]; push_cast; ring
      rw [hn_eq]; exact mul_le_mul_of_nonneg_left hMK (by positivity)
    have h3 : (2 * (K + 1 : ℝ)) * (2 : ℝ) ^ K ≤ (2 : ℝ) * (2 : ℝ) ^ K * (2 : ℝ) ^ K := by
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ K by positivity]
    have h4 : (2 : ℝ) * (2 : ℝ) ^ K * (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (n + 1) := by
      have hexp : (2 : ℝ) ^ (n + 1) = 2 * ((2 : ℝ) * (2 : ℝ) ^ K * (2 : ℝ) ^ K) := by
        have : n + 1 = 1 + (1 + K + K) := by dsimp [n]; omega
        rw [this, pow_add, pow_add, pow_add]; ring
      linarith [show 0 ≤ (2 : ℝ) * (2 : ℝ) ^ K * (2 : ℝ) ^ K by positivity]
    exact h2.trans (h3.trans h4)
  exact hTx_notMem n ((hU_bal.smul_mono (by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]; exact hpow_le))
    hTx_in)

/-- Equivalence of topological boundedness for a set `𝒯` of linear operators from an
infinite-dimensional real Hilbert space `H` to a locally convex space `Y`: boundedness on the
closed unit ball, on every orthonormal basis set, along every orthonormal sequence, and along
every bounded orthogonal sequence are all equivalent. -/
theorem isTopologicallyBoundedSet_tfae {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℝ H)
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    (𝒯 : Set (H →ₗ[ℝ] Y)) :
    List.TFAE
      [ IsTopologicallyBoundedSet 𝒯,
        ∀ ℰ : Set H, IsOrthonormalBasisSet ℰ →
          Bornology.IsVonNBounded ℝ (⋃ T ∈ 𝒯, T '' ℰ),
        ∀ x : ℕ → H, Orthonormal ℝ x →
          Bornology.IsVonNBounded ℝ {y | ∃ T ∈ 𝒯, ∃ n : ℕ, T (x n) = y},
        ∀ x : ℕ → H, IsBoundedOrthogonalSeq x →
          Bornology.IsVonNBounded ℝ {y | ∃ T ∈ 𝒯, ∃ n : ℕ, T (x n) = y} ] := by
  classical
  tfae_have 1 → 2 := by
    intro hbdd ℰ hℰ
    refine hbdd.subset (Set.iUnion₂_mono fun T _ ↦ Set.image_mono fun v hv ↦ ?_)
    simp [Metric.mem_closedBall, dist_zero_right, hℰ.1.norm_eq_one ⟨v, hv⟩]
  tfae_have 2 → 3 := by
    intro h_basis x hx
    obtain ⟨ℰ, hxℰ, hℰ⟩ :=
      Orthonormal.exists_isOrthonormalBasisSet_extension hx.toSubtypeRange
    refine (h_basis ℰ hℰ).subset ?_
    rintro y ⟨T, hT, n, rfl⟩
    exact Set.mem_biUnion hT ⟨x n, hxℰ ⟨n, rfl⟩, rfl⟩
  tfae_have 3 → 4 := by
    intro h_ortho x hx
    obtain ⟨M, hM_le⟩ := isBounded_iff_forall_norm_le.mp hx.1
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hx_norm (n : ℕ) : ‖x n‖ ≤ M' := (hM_le (x n) ⟨n, rfl⟩).trans (le_max_left M 1)
    let S : Set ℕ := {n : ℕ | x n ≠ 0}
    by_cases hS : S.Infinite
    · let _ : Infinite S := hS.to_subtype
      let e : ℕ ≃o S := Nat.Subtype.orderIsoOfNat S
      let u : ℕ → H := fun k ↦ ‖x (e k)‖⁻¹ • x (e k)
      have hu : Orthonormal ℝ u := by
        rw [orthonormal_iff_ite]
        intro j k
        by_cases hjk : j = k
        · subst hjk
          have hn : ‖u j‖ = 1 := norm_smul_inv_norm (e j).2
          rw [real_inner_self_eq_norm_sq, hn]
          norm_num
        · have hejk : (e j : ℕ) ≠ (e k : ℕ) := fun h ↦ hjk (e.injective (Subtype.ext h))
          simp [u, inner_smul_left, inner_smul_right, hx.2 hejk, hjk]
      rw [(nhds_basis_balanced ℝ Y).isVonNBounded_iff]
      intro U ⟨hU_nhds, hU_bal⟩
      obtain ⟨r, hr_pos, hr_abs⟩ := ((h_ortho u hu) hU_nhds).exists_pos
      refine Absorbs.of_norm ⟨r * M', fun c hc ↦ ?_⟩
      have hc_div : r ≤ ‖c / M'‖ := by
        rw [norm_div, Real.norm_of_nonneg hM'_pos.le, le_div_iff₀ hM'_pos]; exact hc
      rintro y ⟨T, hT, n, rfl⟩
      by_cases hn : x n = 0
      · rw [hn, LinearMap.map_zero]
        exact ⟨0, mem_of_mem_nhds hU_nhds, smul_zero _⟩
      · let k : ℕ := e.symm ⟨n, hn⟩
        have hek : (e k : ℕ) = n := by simp [k]
        obtain ⟨v, hvU, hv_eq⟩ := hr_abs (c / M') hc_div ⟨T, hT, k, rfl⟩
        have hxn_eq : x n = ‖x n‖ • u k := by
          dsimp [u]; rw [hek, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn), one_smul]
        have hTx_eq : T (x n) = c • ((‖x n‖ / M') • v) := by
          calc T (x n) = ‖x n‖ • T (u k) := by conv_lhs => rw [hxn_eq]; rw [map_smul]
            _ = ‖x n‖ • ((c / M') • v) := by rw [← hv_eq]
            _ = c • ((‖x n‖ / M') • v) := by rw [smul_smul, smul_smul]; congr 1; ring
        have hcoeff : ‖‖x n‖ / M'‖ ≤ 1 := by
          rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hM'_pos.le), div_le_one hM'_pos]
          exact hx_norm n
        exact hTx_eq ▸ ⟨(‖x n‖ / M') • v, hU_bal.smul_mem hcoeff hvU, rfl⟩
    · have hS_fin : S.Finite := Set.not_infinite.mp hS
      have hsub : {y | ∃ T ∈ 𝒯, ∃ n : ℕ, T (x n) = y} ⊆
          insert 0 (⋃ n ∈ S, {y | ∃ T ∈ 𝒯, T (x n) = y}) := by
        rintro y ⟨T, hT, n, rfl⟩
        by_cases hn : x n = 0
        · left; rw [hn, map_zero]
        · right; exact Set.mem_biUnion hn ⟨T, hT, rfl⟩
      refine Bornology.IsVonNBounded.subset hsub ?_
      rw [isVonNBounded_insert, isVonNBounded_biUnion hS_fin]
      intro n hn
      have hunit : ‖‖x n‖⁻¹ • x n‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
      obtain ⟨u, hu_ortho, hu0⟩ := exists_orthonormal_seq_zero_eq hH hunit
      have h0_bdd : Bornology.IsVonNBounded ℝ {y | ∃ T ∈ 𝒯, T (u 0) = y} :=
        (h_ortho u hu_ortho).subset fun y hy ↦ by
          obtain ⟨T, hT, rfl⟩ := hy
          exact ⟨T, hT, 0, rfl⟩
      have hsc (T : H →ₗ[ℝ] Y) : ‖x n‖ • T (u 0) = T (x n) := by
        rw [hu0, ← map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn), one_smul]
      have him_eq : {y | ∃ T ∈ 𝒯, T (x n) = y} = ‖x n‖ • {y | ∃ T ∈ 𝒯, T (u 0) = y} := by
        ext y
        simp only [Set.mem_smul_set]
        constructor
        · rintro ⟨T, hT, rfl⟩
          refine ⟨T (u 0), ?_, hsc T⟩
          exact ⟨T, hT, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨T, hT, rfl⟩ := hz
          exact ⟨T, hT, (hsc T).symm⟩
      let f : Y →L[ℝ] Y := ‖x n‖ • ContinuousLinearMap.id ℝ Y
      rw [him_eq]
      simpa [f, Set.image_smul] using h0_bdd.image f
  tfae_have 4 → 3 := fun h x hx ↦ h x (Orthonormal.isBoundedOrthogonalSeq hx)
  tfae_have 3 → 1 := isTopologicallyBoundedSet_of_orthonormal_seq hH
  tfae_finish

/-- Extension of `isTopologicallyBoundedSet_tfae` when the codomain topology is generated by a
countable family of seminorms `q : ℕ → Seminorm ℝ Y`: all four boundedness conditions are
additionally equivalent to equi-`seminormDist q`-continuity of `𝒯`. -/
theorem isTopologicallyBoundedSet_metrizable_tfae {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℝ H)
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {q : ℕ → Seminorm ℝ Y} (hq : WithSeminorms q)
    (𝒯 : Set (H →ₗ[ℝ] Y)) :
    List.TFAE
      [ IsTopologicallyBoundedSet 𝒯,
        ∀ ℰ : Set H, IsOrthonormalBasisSet ℰ →
          Bornology.IsVonNBounded ℝ (⋃ T ∈ 𝒯, T '' ℰ),
        ∀ x : ℕ → H, Orthonormal ℝ x →
          Bornology.IsVonNBounded ℝ {y | ∃ T ∈ 𝒯, ∃ n : ℕ, T (x n) = y},
        ∀ x : ℕ → H, IsBoundedOrthogonalSeq x →
          Bornology.IsVonNBounded ℝ {y | ∃ T ∈ 𝒯, ∃ n : ℕ, T (x n) = y},
        IsEquiSeminormDistContinuous q 𝒯 ] := by
  have : LocallyConvexSpace ℝ Y := hq.toLocallyConvexSpace
  have : ContinuousSMul ℝ Y := hq.continuousSMul
  have htfae4 := isTopologicallyBoundedSet_tfae hH 𝒯
  tfae_have 1 ↔ 2 := htfae4.out 1 2
  tfae_have 2 ↔ 3 := htfae4.out 2 3
  tfae_have 3 ↔ 4 := htfae4.out 3 4
  tfae_have 1 → 5 := by
    intro hbdd ε hε
    rw [isTopologicallyBoundedSet_iff, hq.isVonNBounded_iff_seminorm_bounded] at hbdd
    choose R hR_pos hR_lt using hbdd
    have hq_le (k : ℕ) (T : H →ₗ[ℝ] Y) (hT : T ∈ 𝒯) (z : H) : q k (T z) ≤ R k * ‖z‖ := by
      by_cases hz : z = 0
      · simp [hz]
      · have hunit : ‖z‖⁻¹ • z ∈ Metric.closedBall (0 : H) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
            Real.norm_of_nonneg (norm_nonneg z), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
        have hlt : q k (T (‖z‖⁻¹ • z)) < R k :=
          hR_lt k _ (Set.mem_biUnion hT ⟨‖z‖⁻¹ • z, hunit, rfl⟩)
        have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hscale : q k (T (‖z‖⁻¹ • z)) = ‖z‖⁻¹ * q k (T z) := by
          rw [map_smul, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le)]
        rw [hscale, inv_mul_lt_iff₀ hz_pos, mul_comm] at hlt
        exact hlt.le
    obtain ⟨N, hN⟩ := eventually_atTop.mp <|
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (gt_mem_nhds (half_pos hε))
    let M : ℝ := (Finset.range N).sum R + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ (Finset.range N).sum R := Finset.sum_nonneg fun k _ ↦ (hR_pos k).le
      linarith
    have hR_le_M {k : ℕ} (hk : k ∈ Finset.range N) : R k ≤ M := by
      have : R k ≤ (Finset.range N).sum R :=
        Finset.single_le_sum (fun j _ ↦ (hR_pos j).le) hk
      linarith
    refine ⟨(ε / 2) / M, by positivity, fun x y hxy T hT ↦ ?_⟩
    rw [seminormDist, ← (summable_seminormDist_term q (T x) (T y)).sum_add_tsum_nat_add N]
    have hhead : ∑ k ∈ Finset.range N,
        (2⁻¹ : ℝ) ^ (k + 1) * (q k (T x - T y) / (1 + q k (T x - T y))) ≤ ε / 2 := calc
      _ ≤ ∑ k ∈ Finset.range N, (2⁻¹ : ℝ) ^ (k + 1) * (ε / 2) := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hnn : 0 ≤ q k (T x - T y) := apply_nonneg _ _
          refine (div_le_self hnn (by linarith)).trans ?_
          calc q k (T x - T y) = q k (T (x - y)) := by rw [← T.map_sub]
            _ ≤ R k * ‖x - y‖ := hq_le k T hT (x - y)
            _ ≤ M * ((ε / 2) / M) := mul_le_mul (hR_le_M hk) hxy (norm_nonneg _) hM_pos.le
            _ = ε / 2 := by field_simp [hM_pos.ne']
      _ = (∑ k ∈ Finset.range N, (2⁻¹ : ℝ) ^ (k + 1)) * (ε / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
          (tsum_half_pow_succ ▸ summable_half_pow_succ.sum_le_tsum (Finset.range N)
            fun _ _ ↦ by positivity) (half_pos hε).le
      _ = ε / 2 := one_mul _
    exact add_le_add hhead ((seminormDist_tail_le q (T x) (T y) N).trans (hN N le_rfl).le) |>.trans
      (by linarith)
  tfae_have 5 → 1 := by
    intro heq
    rw [isTopologicallyBoundedSet_iff, hq.isVonNBounded_iff_seminorm_bounded]
    intro k₀
    obtain ⟨δ, hδ_pos, hδ⟩ := heq ((2⁻¹ : ℝ) ^ (k₀ + 2)) (by positivity)
    refine ⟨δ⁻¹ + 1, by positivity, ?_⟩
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    rintro _ ⟨T, hT, x, hx_ball, rfl⟩
    have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball
    have hsmul_norm : ‖δ • x - 0‖ ≤ δ := by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg hδ_pos.le]
      exact mul_le_of_le_one_right hδ_pos.le hx_norm
    have hdist := hδ (δ • x) 0 hsmul_norm T hT
    rw [map_zero] at hdist
    have hterm_le : (2⁻¹ : ℝ) ^ (k₀ + 1) * (q k₀ (T (δ • x)) / (1 + q k₀ (T (δ • x)))) ≤
        seminormDist q (T (δ • x)) 0 := by
      rw [seminormDist]
      simpa only [sub_zero] using (summable_seminormDist_term q (T (δ • x)) 0).le_tsum k₀
        fun _ _ ↦ mul_nonneg (by positivity) (div_nonneg (apply_nonneg _ _) (by positivity))
    have hfrac : q k₀ (T (δ • x)) / (1 + q k₀ (T (δ • x))) ≤ (2⁻¹ : ℝ) :=
      le_of_mul_le_mul_left
        ((hterm_le.trans hdist).trans_eq (by rw [pow_succ])) (by positivity)
    have hq_smul_le : q k₀ (T (δ • x)) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)] at hfrac; linarith
    have hq_eq : q k₀ (T (δ • x)) = δ * q k₀ (T x) := by
      rw [map_smul, map_smul_eq_mul, Real.norm_of_nonneg hδ_pos.le]
    rw [hq_eq] at hq_smul_le
    have hqx : q k₀ (T x) ≤ δ⁻¹ := calc
      q k₀ (T x) = δ⁻¹ * (δ * q k₀ (T x)) := by field_simp [hδ_pos.ne']
      _ ≤ δ⁻¹ * 1 := by gcongr
      _ = δ⁻¹ := mul_one _
    linarith
  tfae_finish

/-- Topological boundedness of a single linear operator from a Hilbert space `H` to a locally
convex space `Y` is equivalent to boundedness on every orthonormal basis set, along every
bounded orthogonal sequence, and along every orthonormal sequence (without requiring `H` to be
infinite-dimensional). -/
theorem isTopologicallyBoundedOp_hilbert_tfae {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    (T : H →ₗ[ℝ] Y) :
    List.TFAE
      [ IsTopologicallyBoundedOp T,
        ∀ ℰ : Set H, IsOrthonormalBasisSet ℰ → Bornology.IsVonNBounded ℝ (T '' ℰ),
        ∀ x : ℕ → H, IsBoundedOrthogonalSeq x →
          Bornology.IsVonNBounded ℝ (Set.range (T ∘ x)),
        ∀ x : ℕ → H, Orthonormal ℝ x →
          Bornology.IsVonNBounded ℝ (Set.range (T ∘ x)) ] := by
  by_cases hH : FiniteDimensional ℝ H
  · have hT_bdd : IsTopologicallyBoundedOp T :=
      (isTopologicallyBoundedOp_iff_continuous T).mpr T.continuous_of_finiteDimensional
    tfae_have 1 → 2 := fun h _ hℰ ↦
      h _ ((NormedSpace.isVonNBounded_closedBall ℝ H 1).subset fun v hv ↦ by
        simp [Metric.mem_closedBall, dist_zero_right, hℰ.1.norm_eq_one ⟨v, hv⟩])
    tfae_have 2 → 3 := fun _ x hx ↦ by
      rw [Set.range_comp]; exact hT_bdd _ ((NormedSpace.isVonNBounded_iff ℝ).mpr hx.1)
    tfae_have 3 → 4 := fun h x hx ↦ h x (Orthonormal.isBoundedOrthogonalSeq hx)
    tfae_have 4 → 1 := fun _ ↦ hT_bdd
    tfae_finish
  · have htfae := isTopologicallyBoundedSet_tfae hH ({T} : Set (H →ₗ[ℝ] Y))
    have h01 := htfae.out 1 2
    have h12 := htfae.out 2 3
    have h23 := htfae.out 3 4
    simp only [isTopologicallyBoundedSet_singleton_iff, Set.mem_singleton_iff,
      Set.iUnion_iUnion_eq_left, exists_eq_left] at h01 h12 h23
    have hset (x : ℕ → H) : {y | ∃ n : ℕ, T (x n) = y} = Set.range (T ∘ x) := by
      ext y; simp [Function.comp_apply, eq_comm]
    simp only [hset] at h12 h23
    tfae_have 1 ↔ 2 := h01
    tfae_have 2 ↔ 4 := h12
    tfae_have 4 ↔ 3 := h23
    tfae_finish

/-- A linear operator from a Hilbert space `H` to a normed space `X` maps the closed unit ball
to a bounded set if and only if it is bounded along every orthonormal sequence. -/
theorem isBounded_image_closedBall_iff_orthonormal {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (T : H →ₗ[ℝ] X) :
    Bornology.IsBounded (T '' Metric.closedBall 0 1) ↔
      ∀ x : ℕ → H, Orthonormal ℝ x → Bornology.IsBounded (Set.range (T ∘ x)) := by
  have h03 := (isTopologicallyBoundedOp_hilbert_tfae T).out 1 4
  rw [isTopologicallyBoundedOp_iff_closedBall] at h03
  simpa only [NormedSpace.isVonNBounded_iff ℝ] using h03

/-- A linear operator from a Hilbert space `H` to a normed space `X` is continuous if and only if
it is bounded along every orthonormal sequence. -/
theorem continuous_iff_isBounded_orthonormal {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (T : H →ₗ[ℝ] X) :
    Continuous T ↔ ∀ x : ℕ → H, Orthonormal ℝ x → Bornology.IsBounded (Set.range (T ∘ x)) := by
  rw [← isTopologicallyBoundedOp_iff_continuous, isTopologicallyBoundedOp_iff_closedBall,
    NormedSpace.isVonNBounded_iff]
  exact isBounded_image_closedBall_iff_orthonormal T

/-- Every weakly null sequence `(x n)` in a real inner product space admits a subsequence
`(x (φ k))` whose off-diagonal inner products `⟪x (φ k₁), x (φ k₂)⟫_ℝ` converge to `0` as
`k₁, k₂ → ∞` with `k₁ ≠ k₂`. -/
theorem exists_subseq_inner_tendsto_zero_of_weaklyNull {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x : ℕ → H} (hx : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε > 0, ∃ K : ℕ, ∀ k₁ ≥ K, ∀ k₂ ≥ K, k₁ ≠ k₂ →
        |⟪x (φ k₁), x (φ k₂)⟫_ℝ| < ε := by
  have h_inner_zero (v : H) : Tendsto (fun n ↦ ⟪v, x n⟫_ℝ) atTop (𝓝 0) := by
    have hx' : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H 0)) := by
      simpa using hx
    have hfun := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx') (innerSL ℝ v)
    simpa [innerSL_apply_apply] using hfun
  have h_step : ∀ (k : ℕ) (f : ℕ → ℕ),
      ∃ m > f k, ∀ j ≤ k, |⟪x (f j), x m⟫_ℝ| < (2⁻¹ : ℝ) ^ k := by
    intro k f
    have h_ev : ∀ j ∈ Finset.range (k + 1),
        ∀ᶠ m in atTop, |⟪x (f j), x m⟫_ℝ| < (2⁻¹ : ℝ) ^ k := by
      intro j _
      have hlim := (h_inner_zero (x (f j))).abs
      rw [abs_zero] at hlim
      exact hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ k))
    have h_all : ∀ᶠ m in atTop,
        f k < m ∧ ∀ j ∈ Finset.range (k + 1), |⟪x (f j), x m⟫_ℝ| < (2⁻¹ : ℝ) ^ k :=
      (eventually_gt_atTop (f k)).and ((Finset.range (k + 1)).eventually_all.mpr h_ev)
    obtain ⟨m, hm_gt, hm_lt⟩ := h_all.exists
    exact ⟨m, hm_gt, fun j hj ↦ hm_lt j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  let φ : ℕ → ℕ := Nat.lt_wfRel.wf.fix fun n ih ↦ match n with
    | 0 => 0
    | k + 1 => Classical.choose
        (h_step k (fun j ↦ if hj : j < k + 1 then ih j hj else 0))
  have hφ_succ (k : ℕ) :
      φ (k + 1) = Classical.choose
        (h_step k (fun j ↦ if hj : j < k + 1 then φ j else 0)) := by
    dsimp only [φ]
    rw [WellFounded.fix_eq]
  have hφ_gt (k : ℕ) : φ k < φ (k + 1) := by
    rw [hφ_succ k]
    have hspec := (Classical.choose_spec
      (h_step k (fun j ↦ if hj : j < k + 1 then φ j else 0))).1
    simpa [Nat.lt_succ_self k] using hspec
  have hφ_inner {j k : ℕ} (hjk : j ≤ k) :
      |⟪x (φ j), x (φ (k + 1))⟫_ℝ| < (2⁻¹ : ℝ) ^ k := by
    rw [hφ_succ k]
    have hspec := (Classical.choose_spec
      (h_step k (fun j ↦ if hj : j < k + 1 then φ j else 0))).2 j hjk
    simpa [Nat.lt_succ_of_le hjk] using hspec
  refine ⟨φ, strictMono_nat_of_lt_succ hφ_gt, fun ε hε ↦ ?_⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp <|
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (gt_mem_nhds hε)
  refine ⟨K₀ + 1, fun k₁ hk₁ k₂ hk₂ hne ↦ ?_⟩
  rcases hne.lt_or_gt with hlt | hgt
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
    have hpow : (2⁻¹ : ℝ) ^ m ≤ (2⁻¹ : ℝ) ^ K₀ :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    exact (hφ_inner (by omega : k₁ ≤ m)).trans (hpow.trans_lt (hK₀ K₀ le_rfl))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₁ ≠ 0)
    have hpow : (2⁻¹ : ℝ) ^ m ≤ (2⁻¹ : ℝ) ^ K₀ :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    rw [real_inner_comm]
    exact (hφ_inner (by omega : k₂ ≤ m)).trans (hpow.trans_lt (hK₀ K₀ le_rfl))

end BoundednessCriteria

end Papers.arxiv_2512_09857
