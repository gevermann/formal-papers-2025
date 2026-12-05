module

public import PaperLib.Analysis.Fourier.BohrAlmostPeriodic
public import PaperLib.Probability.PointProcess.PointConfiguration.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Basic Definitions for Uniformly Spread and Roughly Shift-Invariant Sets

Foundational definitions and structural lemmas for A. Dudko and S. Favorov,
*A new description of uniformly spread discrete sets*
(`arXiv:2510.11061`, `PPF63.tex`, Sections 1–3, lines 88–208),
worked over the canonical Euclidean space `EuclideanSpace ℝ (Fin d)` using the shared carriers
`ProbabilityTheory.IsLocallyFiniteSet` and `Fourier.IsRelativelyDense`.

## Main declarations

- **Locally finite (discrete) sets in `ℝ^d` (`ProbabilityTheory.IsLocallyFiniteSet`)**:
  `Papers.arxiv_2510_11061.isLocallyFiniteSet_iff_forall_ball_finite`,
  `Papers.arxiv_2510_11061.inter_ball_finite_of_isLocallyFiniteSet`,
  `Papers.arxiv_2510_11061.isLocallyFiniteSet_iff_forall_isCompact_inter_finite`,
  `Papers.arxiv_2510_11061.countable_of_isLocallyFiniteSet`,
  `Papers.arxiv_2510_11061.isLocallyFiniteSet_image_smul`,
  `Papers.arxiv_2510_11061.isLocallyFiniteSet_image_add_left`.
- **Unit diagonal vector and integer lattices**:
  `Papers.arxiv_2510_11061.onesVec`, `Papers.arxiv_2510_11061.onesVec_def`,
  `Papers.arxiv_2510_11061.onesVec_apply`,
  `Papers.arxiv_2510_11061.intLatticeVec`, `Papers.arxiv_2510_11061.intLatticeVec_def`,
  `Papers.arxiv_2510_11061.intLatticeVec_apply`, `Papers.arxiv_2510_11061.intLatticeVec_zero`,
  `Papers.arxiv_2510_11061.intLatticeVec_add`, `Papers.arxiv_2510_11061.intLatticeVec_sub`,
  `Papers.arxiv_2510_11061.intLatticeVec_neg`,
  `Papers.arxiv_2510_11061.intLatticeVec_injective`,
  `Papers.arxiv_2510_11061.scaledIntLattice`, `Papers.arxiv_2510_11061.scaledIntLattice_def`,
  `Papers.arxiv_2510_11061.mem_scaledIntLattice_iff`,
  `Papers.arxiv_2510_11061.scaledIntLattice_nonempty`,
  `Papers.arxiv_2510_11061.scaledIntLattice_eq_image_smul`,
  `Papers.arxiv_2510_11061.image_smul_scaledIntLattice`,
  `Papers.arxiv_2510_11061.isLocallyFiniteSet_scaledIntLattice`.
- **Half-closed cubes and lattice tilings**:
  `Papers.arxiv_2510_11061.halfClosedCube`, `Papers.arxiv_2510_11061.halfClosedCube_def`,
  `Papers.arxiv_2510_11061.mem_halfClosedCube_iff`,
  `Papers.arxiv_2510_11061.halfClosedCube_eq_empty_of_nonpos`,
  `Papers.arxiv_2510_11061.isBounded_halfClosedCube`,
  `Papers.arxiv_2510_11061.inter_halfClosedCube_finite_of_isLocallyFiniteSet`,
  `Papers.arxiv_2510_11061.measurableSet_halfClosedCube`,
  `Papers.arxiv_2510_11061.volume_halfClosedCube`,
  `Papers.arxiv_2510_11061.halfClosedCube_subset_halfClosedCube`,
  `Papers.arxiv_2510_11061.halfClosedCube_subset_expand`,
  `Papers.arxiv_2510_11061.dist_le_of_mem_halfClosedCube`,
  `Papers.arxiv_2510_11061.halfClosedCube_add_translate`,
  `Papers.arxiv_2510_11061.halfClosedCube_smul_zero`,
  `Papers.arxiv_2510_11061.pairwiseDisjoint_halfClosedCube_intLattice`,
  `Papers.arxiv_2510_11061.halfClosedCube_nat_mul_eq_biUnion`,
  `Papers.arxiv_2510_11061.pairwiseDisjoint_halfClosedCube_nat_mul`,
  `Papers.arxiv_2510_11061.ncard_inter_halfClosedCube_nat_mul`,
  `Papers.arxiv_2510_11061.halfClosedCube_expand_sdiff_eq_biUnion`,
  `Papers.arxiv_2510_11061.ncard_inter_halfClosedCube_expand_sdiff_le`,
  `Papers.arxiv_2510_11061.ncard_inter_halfClosedCube_le_of_shift`,
  `Papers.arxiv_2510_11061.ncard_scaledIntLattice_one_inter_halfClosedCube`.
- **Uniformly spread and roughly shift-invariant sets**:
  `Papers.arxiv_2510_11061.IsUniformlySpread`,
  `Papers.arxiv_2510_11061.isUniformlySpread_def`,
  `Papers.arxiv_2510_11061.isUniformlySpread_iff`,
  `Papers.arxiv_2510_11061.isUniformlySpread_iff_supNorm`,
  `Papers.arxiv_2510_11061.isUniformlySpread_scaledIntLattice`,
  `Papers.arxiv_2510_11061.isUniformlySpread_scaledIntLattice_of_pos`,
  `Papers.arxiv_2510_11061.IsUniformlySpread.nonempty`,
  `Papers.arxiv_2510_11061.IsUniformlySpread.image_smul`,
  `Papers.arxiv_2510_11061.isUniformlySpread_image_smul_iff`,
  `Papers.arxiv_2510_11061.IsRoughlyShiftInvariant`,
  `Papers.arxiv_2510_11061.isRoughlyShiftInvariant_def`,
  `Papers.arxiv_2510_11061.isRoughlyShiftInvariant_iff`,
  `Papers.arxiv_2510_11061.IsRoughlyShiftInvariant.isLocallyFiniteSet`,
  `Papers.arxiv_2510_11061.isRoughlyShiftInvariant_iff_supNorm_nat`,
  `Papers.arxiv_2510_11061.isRoughlyShiftInvariant_iff_relativelyDense`,
  `Papers.arxiv_2510_11061.isRoughlyShiftInvariant_scaledIntLattice`,
  `Papers.arxiv_2510_11061.IsUniformlySpread.isRoughlyShiftInvariant`,
  `Papers.arxiv_2510_11061.IsRoughlyShiftInvariant.image_smul`.

## Source correspondence

Corresponds to `PPF63.tex` (`arXiv:2510.11061`):
- Section 1 (`lines 98–117`): discrete (locally finite) sets
  (`ProbabilityTheory.IsLocallyFiniteSet`,
  `Papers.arxiv_2510_11061.isLocallyFiniteSet_iff_forall_ball_finite`) and uniformly spread sets
  `a)` / `a')` (`Papers.arxiv_2510_11061.IsUniformlySpread`).
- Section 2 (`\label{D1}`, `lines 145–162`): roughly shift-invariant sets
  (`Papers.arxiv_2510_11061.IsRoughlyShiftInvariant`), norm-independence remark (`line 151`,
  `Papers.arxiv_2510_11061.isUniformlySpread_iff_supNorm`,
  `Papers.arxiv_2510_11061.isRoughlyShiftInvariant_iff_supNorm_nat`), half-closed cubes `Q(b, r)`
  (`lines 154–158`, `Papers.arxiv_2510_11061.halfClosedCube`), relatively dense sets (`line 159`,
  `Fourier.IsRelativelyDense`), verification on relatively dense subsets (`line 160`,
  `Papers.arxiv_2510_11061.isRoughlyShiftInvariant_iff_relativelyDense`), and implication from
  uniformly spread to roughly shift-invariant (`line 162`,
  `Papers.arxiv_2510_11061.IsUniformlySpread.isRoughlyShiftInvariant`).
- Section 3 (`\label{d}`, `lines 202–207`): integer-bound $\ell^\infty$ formulation
  (`Papers.arxiv_2510_11061.isRoughlyShiftInvariant_iff_supNorm_nat`) and vector $\mathbf{1}$
  (`Papers.arxiv_2510_11061.onesVec`).

## Formalization Notes

In `PPF63.tex` (`arXiv:2510.11061`), Definition 1 (`\label{D1}`,
lines 146–149) introduces `L < ∞` in prose and then prints `sup_{a ∈ A} |a + x - σ_x(a)| < ∞` in
equation `\label{def}` rather than the uniform bound `< L` used in Section 3 (equation `\label{d}`,
line 204). Here `Papers.arxiv_2510_11061.IsRoughlyShiftInvariant` formalizes the uniform bound
`< L`; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2510_11061

open MeasureTheory

/-! ### Private norm and cardinality utilities -/

private lemma norm_ofLp_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.ofLp x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j ↦ ?_
  exact PiLp.norm_apply_le x j

private lemma norm_le_sqrt_mul_norm_ofLp {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ Real.sqrt d * ‖WithLp.ofLp x‖ := by
  rw [EuclideanSpace.norm_eq]
  have hM : 0 ≤ ‖WithLp.ofLp x‖ := norm_nonneg _
  have hsum : ∑ j : Fin d, ‖x j‖ ^ 2 ≤ (d : ℝ) * ‖WithLp.ofLp x‖ ^ 2 := by
    calc ∑ j : Fin d, ‖x j‖ ^ 2
        ≤ ∑ _j : Fin d, ‖WithLp.ofLp x‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj : ‖x j‖ ≤ ‖WithLp.ofLp x‖ := norm_le_pi_norm (WithLp.ofLp x) j
          exact pow_le_pow_left₀ (norm_nonneg _) hj 2
      _ = (d : ℝ) * ‖WithLp.ofLp x‖ ^ 2 := by
          simp
  calc Real.sqrt (∑ j : Fin d, ‖x j‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * ‖WithLp.ofLp x‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * Real.sqrt (‖WithLp.ofLp x‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = Real.sqrt d * ‖WithLp.ofLp x‖ := by rw [Real.sqrt_sq hM]

private lemma ncard_biUnion_finset_of_pairwiseDisjoint {α β : Type*}
    (s : Finset α) (f : α → Set β)
    (hdisj : Set.Pairwise (s : Set α) (Function.onFun Disjoint f))
    (hfin : ∀ i, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  have hunion : (⋃ i ∈ s, f i).Finite := s.finite_toSet.biUnion fun i _ ↦ hfin i
  rw [Set.ncard_eq_toFinset_card _ hunion]
  have htoFinset : hunion.toFinset = s.biUnion (fun i ↦ (hfin i).toFinset) := by
    ext x
    simp
  have hdisj' : Set.Pairwise (s : Set α) (Function.onFun Disjoint fun i ↦ (hfin i).toFinset) := by
    intro i hi j hj hij
    change Disjoint (hfin i).toFinset (hfin j).toFinset
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [Set.Finite.mem_toFinset] at hxi hxj
    exact Set.disjoint_left.mp (hdisj hi hj hij) hxi hxj
  rw [htoFinset, Finset.card_biUnion hdisj']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card _ (hfin i)]

/-! ### Locally finite (discrete) sets in `ℝ^d` -/

/-- A subset `A ⊆ ℝ^d` is locally finite (`ProbabilityTheory.IsLocallyFiniteSet A`, called
"discrete" in Dudko–Favorov) if and only if its intersection with every open Euclidean ball is
finite. -/
theorem isLocallyFiniteSet_iff_forall_ball_finite {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} :
    ProbabilityTheory.IsLocallyFiniteSet A ↔
      ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), (A ∩ Metric.ball x r).Finite := by
  rw [ProbabilityTheory.isLocallyFiniteSet_iff]
  refine ⟨fun hA x r ↦ hA Metric.isBounded_ball, fun hA S hS ↦ ?_⟩
  obtain ⟨r, hr⟩ := hS.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  exact (hA 0 r).subset (Set.inter_subset_inter_right A hr)

/-- A locally finite subset of `ℝ^d` has finite intersection with every open Euclidean ball. -/
theorem inter_ball_finite_of_isLocallyFiniteSet {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : ProbabilityTheory.IsLocallyFiniteSet A) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (A ∩ Metric.ball x r).Finite :=
  ProbabilityTheory.isLocallyFiniteSet_iff.mp hA Metric.isBounded_ball

/-- A subset of `ℝ^d` is locally finite if and only if its intersection with every compact set is
finite. -/
theorem isLocallyFiniteSet_iff_forall_isCompact_inter_finite {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} :
    ProbabilityTheory.IsLocallyFiniteSet A ↔
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → (A ∩ K).Finite := by
  rw [isLocallyFiniteSet_iff_forall_ball_finite]
  refine ⟨fun hA K hK ↦
      ProbabilityTheory.isLocallyFiniteSet_iff.mp
        (isLocallyFiniteSet_iff_forall_ball_finite.mpr hA) hK.isBounded,
    fun hK x r ↦ ?_⟩
  exact (hK (Metric.closedBall x r) (isCompact_closedBall x r)).subset
    (Set.inter_subset_inter_right A Metric.ball_subset_closedBall)

/-- Every locally finite subset of `ℝ^d` is countable. -/
theorem countable_of_isLocallyFiniteSet {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : ProbabilityTheory.IsLocallyFiniteSet A) :
    A.Countable := by
  have hcov : A = ⋃ n : ℕ, A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) n := by
    ext a
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
    refine ⟨fun ha ↦ ?_, fun ⟨_, ha, _⟩ ↦ ha⟩
    refine ⟨Nat.floor ‖a‖ + 1, ha, ?_⟩
    exact_mod_cast Nat.lt_floor_add_one ‖a‖
  rw [hcov]
  exact Set.countable_iUnion fun n ↦ (inter_ball_finite_of_isLocallyFiniteSet hA 0 n).countable

/-- Scaling a locally finite set by any nonzero real number preserves local finiteness. -/
theorem isLocallyFiniteSet_image_smul {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : ProbabilityTheory.IsLocallyFiniteSet A) {c : ℝ} (hc : c ≠ 0) :
    ProbabilityTheory.IsLocallyFiniteSet ((c • ·) '' A) := by
  rw [isLocallyFiniteSet_iff_forall_ball_finite]
  intro x r
  have hsub : ((c • ·) '' A) ∩ Metric.ball x r ⊆
      (c • ·) '' (A ∩ Metric.ball (c⁻¹ • x) (r / |c|)) := by
    rintro y ⟨⟨a, ha, rfl⟩, hy⟩
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have hpos : 0 < |c| := abs_pos.mpr hc
    have hEq : c • a - x = c • (a - c⁻¹ • x) := by
      rw [smul_sub, smul_inv_smul₀ hc]
    rw [hEq, norm_smul, Real.norm_eq_abs] at hy
    exact (lt_div_iff₀' hpos).mpr hy
  exact ((inter_ball_finite_of_isLocallyFiniteSet hA (c⁻¹ • x) (r / |c|)).image (c • ·)).subset hsub

/-- Translating a locally finite set preserves local finiteness. -/
theorem isLocallyFiniteSet_image_add_left {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : ProbabilityTheory.IsLocallyFiniteSet A) (v : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.IsLocallyFiniteSet ((v + ·) '' A) := by
  rw [isLocallyFiniteSet_iff_forall_ball_finite]
  intro x r
  have hsub : ((v + ·) '' A) ∩ Metric.ball x r ⊆
      (v + ·) '' (A ∩ Metric.ball (x - v) r) := by
    rintro y ⟨⟨a, ha, rfl⟩, hy⟩
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have hEq : a - (x - v) = v + a - x := by abel
    rwa [hEq]
  exact ((inter_ball_finite_of_isLocallyFiniteSet hA (x - v) r).image (v + ·)).subset hsub

/-! ### Diagonal vector and scaled integer lattices -/

/-- The vector `𝟏 = (1, …, 1) ∈ ℝ^d`. -/
def onesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- Definitional equality for `onesVec`. -/
theorem onesVec_def (d : ℕ) :
    onesVec d = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) :=
  rfl

/-- Every coordinate of `onesVec d` equals `1`. -/
@[simp, grind =]
theorem onesVec_apply (d : ℕ) (j : Fin d) : onesVec d j = 1 :=
  rfl

/-- Embedding of an integer lattice vector `z : Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
def intLatticeVec {d : ℕ} (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ (z j : ℝ))

/-- Definitional equality for `intLatticeVec`. -/
theorem intLatticeVec_def {d : ℕ} (z : Fin d → ℤ) :
    intLatticeVec z = WithLp.toLp 2 (fun j ↦ (z j : ℝ)) :=
  rfl

/-- Coordinate evaluation of `intLatticeVec`. -/
@[simp, grind =]
theorem intLatticeVec_apply {d : ℕ} (z : Fin d → ℤ) (j : Fin d) :
    intLatticeVec z j = (z j : ℝ) :=
  rfl

/-- The zero integer vector embeds to `0`. -/
@[simp]
theorem intLatticeVec_zero {d : ℕ} :
    intLatticeVec (0 : Fin d → ℤ) = 0 := by
  ext j
  simp

/-- `intLatticeVec` preserves addition. -/
theorem intLatticeVec_add {d : ℕ} (z w : Fin d → ℤ) :
    intLatticeVec (z + w) = intLatticeVec z + intLatticeVec w := by
  ext j
  simp

/-- `intLatticeVec` preserves subtraction. -/
theorem intLatticeVec_sub {d : ℕ} (z w : Fin d → ℤ) :
    intLatticeVec (z - w) = intLatticeVec z - intLatticeVec w := by
  ext j
  simp

/-- `intLatticeVec` preserves negation. -/
theorem intLatticeVec_neg {d : ℕ} (z : Fin d → ℤ) :
    intLatticeVec (-z) = -intLatticeVec z := by
  ext j
  simp

/-- `intLatticeVec` is injective. -/
theorem intLatticeVec_injective {d : ℕ} :
    Function.Injective (@intLatticeVec d) := by
  intro z w h
  funext j
  have hj : (z j : ℝ) = (w j : ℝ) := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) h
    simpa only [intLatticeVec_apply] using this
  exact_mod_cast hj

/-- The scaled integer lattice `c · ℤ^d ⊆ ℝ^d`. -/
def scaledIntLattice {d : ℕ} (c : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range (fun z : Fin d → ℤ ↦ c • intLatticeVec z)

/-- Definitional equality for `scaledIntLattice`. -/
theorem scaledIntLattice_def {d : ℕ} (c : ℝ) :
    scaledIntLattice (d := d) c = Set.range (fun z : Fin d → ℤ ↦ c • intLatticeVec z) :=
  rfl

/-- Membership characterization for `scaledIntLattice`. -/
@[simp, grind =]
theorem mem_scaledIntLattice_iff {d : ℕ} {c : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ scaledIntLattice c ↔ ∃ z : Fin d → ℤ, c • intLatticeVec z = x :=
  Iff.rfl

/-- Every scaled integer lattice is nonempty (it contains `0`). -/
theorem scaledIntLattice_nonempty {d : ℕ} (c : ℝ) :
    (scaledIntLattice (d := d) c).Nonempty :=
  ⟨0, 0, by simp⟩

/-- `scaledIntLattice c` is the image of `scaledIntLattice 1` under scaling by `c`. -/
theorem scaledIntLattice_eq_image_smul {d : ℕ} (c : ℝ) :
    scaledIntLattice (d := d) c = (c • ·) '' scaledIntLattice 1 := by
  ext x
  simp [mem_scaledIntLattice_iff]

/-- Scaling `scaledIntLattice c₂` by `c₁` yields `scaledIntLattice (c₁ * c₂)`. -/
theorem image_smul_scaledIntLattice {d : ℕ} (c₁ c₂ : ℝ) :
    (c₁ • ·) '' scaledIntLattice (d := d) c₂ = scaledIntLattice (c₁ * c₂) := by
  ext x
  simp only [Set.mem_image, mem_scaledIntLattice_iff]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, by rw [smul_smul]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨c₂ • intLatticeVec z, ⟨z, rfl⟩, by rw [smul_smul]⟩

/-- For every nonzero scalar `c`, the scaled integer lattice `c · ℤ^d` is locally finite. -/
theorem isLocallyFiniteSet_scaledIntLattice {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    ProbabilityTheory.IsLocallyFiniteSet (scaledIntLattice (d := d) c) := by
  rw [scaledIntLattice_eq_image_smul]
  refine isLocallyFiniteSet_image_smul ?_ hc
  rw [isLocallyFiniteSet_iff_forall_ball_finite]
  intro x r
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun j ↦ Finset.Icc ⌊x j - r⌋ ⌈x j + r⌉
  have hsub : scaledIntLattice 1 ∩ Metric.ball x r ⊆
      intLatticeVec '' (box : Set (Fin d → ℤ)) := by
    rintro y ⟨⟨z, rfl⟩, hy⟩
    refine ⟨z, ?_, (one_smul ℝ (intLatticeVec z)).symm⟩
    simp only [Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Icc]
    intro j
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hj : |(z j : ℝ) - x j| < r := by
      have hle : ‖(1 : ℝ) • intLatticeVec z - x‖ ≥ ‖((1 : ℝ) • intLatticeVec z - x) j‖ :=
        PiLp.norm_apply_le _ j
      have hcoord : ((1 : ℝ) • intLatticeVec z - x) j = (z j : ℝ) - x j := by simp
      rw [hcoord, Real.norm_eq_abs] at hle
      exact lt_of_le_of_lt hle hy
    have hlo : x j - r < (z j : ℝ) := by linarith [(abs_lt.mp hj).1]
    have hhi : (z j : ℝ) < x j + r := by linarith [(abs_lt.mp hj).2]
    refine ⟨?_, ?_⟩
    · exact Int.floor_le_iff.mpr (by linarith)
    · exact Int.le_ceil_iff.mpr (by linarith)
  exact (box.finite_toSet.image intLatticeVec).subset hsub

/-! ### Half-closed cubes and lattice tilings -/

/-- The half-closed cube `Q(b, r) = {x ∈ ℝ^d : ∀ j, b_j ≤ x_j < b_j + r}` of edge length `r`
with minimal-coordinate vertex `b`. -/
def halfClosedCube {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, b j ≤ x j ∧ x j < b j + r}

/-- Definitional equality for `halfClosedCube`. -/
theorem halfClosedCube_def {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    halfClosedCube b r = {x | ∀ j : Fin d, b j ≤ x j ∧ x j < b j + r} :=
  rfl

/-- Coordinate characterization of membership in `halfClosedCube`. -/
@[simp, grind =]
theorem mem_halfClosedCube_iff {d : ℕ} {b x : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    x ∈ halfClosedCube b r ↔ ∀ j : Fin d, b j ≤ x j ∧ x j < b j + r :=
  Iff.rfl

/-- In positive dimension `d ≥ 1`, any half-closed cube of nonpositive side length is empty. -/
theorem halfClosedCube_eq_empty_of_nonpos {d : ℕ} [NeZero d]
    (b : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : r ≤ 0) :
    halfClosedCube b r = ∅ := by
  ext x
  simp only [mem_halfClosedCube_iff, Set.mem_empty_iff_false, iff_false, not_forall]
  refine ⟨0, ?_⟩
  intro ⟨h1, h2⟩
  linarith

/-- Every half-closed cube in `ℝ^d` is bounded. -/
theorem isBounded_halfClosedCube {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Bornology.IsBounded (halfClosedCube b r) := by
  refine (Metric.isBounded_closedBall (x := b) (r := Real.sqrt d * max r 0)).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hinf : ‖WithLp.ofLp (x - b)‖ ≤ max r 0 := by
    refine (pi_norm_le_iff_of_nonneg (le_max_right r 0)).mpr fun j ↦ ?_
    obtain ⟨hlo, hhi⟩ := hx j
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlo)]
    exact le_trans (le_of_lt (by linarith)) (le_max_left r 0)
  exact (norm_le_sqrt_mul_norm_ofLp (x - b)).trans
    (mul_le_mul_of_nonneg_left hinf (Real.sqrt_nonneg d))

/-- A locally finite set intersects every half-closed cube in a finite set. -/
theorem inter_halfClosedCube_finite_of_isLocallyFiniteSet {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : ProbabilityTheory.IsLocallyFiniteSet A)
    (b : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (A ∩ halfClosedCube b r).Finite :=
  ProbabilityTheory.isLocallyFiniteSet_iff.mp hA (isBounded_halfClosedCube b r)

/-- Every half-closed cube in `ℝ^d` is Borel measurable. -/
theorem measurableSet_halfClosedCube {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasurableSet (halfClosedCube b r) := by
  have hEq : halfClosedCube b r =
      ⋂ j : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) ⁻¹' Set.Ico (b j) (b j + r) := by
    ext x
    simp [mem_halfClosedCube_iff, Set.mem_Ico]
  rw [hEq]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable

/-- The Lebesgue volume of a half-closed cube of side length `r ≥ 0` in `ℝ^d` equals `r ^ d`. -/
theorem volume_halfClosedCube {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    volume (halfClosedCube b r) = ENNReal.ofReal (r ^ d) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_halfClosedCube b r).nullMeasurableSet]
  have hpre : WithLp.toLp 2 ⁻¹' halfClosedCube b r =
      Set.univ.pi (fun j : Fin d ↦ Set.Ico (b j) (b j + r)) := by
    ext x
    simp [mem_halfClosedCube_iff, Set.mem_pi, Set.mem_Ico]
  rw [hpre, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow hr]

/-- Monotonicity of half-closed cubes in the side length `r`. -/
theorem halfClosedCube_subset_halfClosedCube {d : ℕ} (b : EuclideanSpace ℝ (Fin d))
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    halfClosedCube b r₁ ⊆ halfClosedCube b r₂ := by
  intro x hx j
  obtain ⟨hlo, hhi⟩ := hx j
  exact ⟨hlo, lt_of_lt_of_le hhi (by linarith)⟩

/-- Expanding a half-closed cube by `L ≥ 0` in every coordinate contains the original cube:
`Q(b, r) ⊆ Q(b - L · 𝟏, r + 2 L)`. -/
theorem halfClosedCube_subset_expand {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    {L : ℝ} (hL : 0 ≤ L) :
    halfClosedCube b r ⊆ halfClosedCube (b - L • onesVec d) (r + 2 * L) := by
  intro x hx j
  obtain ⟨hlo, hhi⟩ := hx j
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
  exact ⟨by linarith, by linarith⟩

/-- Any two points in a half-closed cube of side length `r ≥ 0` in `ℝ^d` are at Euclidean distance
at most `r * √d`. -/
theorem dist_le_of_mem_halfClosedCube {d : ℕ} {b : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 ≤ r)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ halfClosedCube b r) (hy : y ∈ halfClosedCube b r) :
    dist x y ≤ r * Real.sqrt d := by
  rw [dist_eq_norm]
  have hinf : ‖WithLp.ofLp (x - y)‖ ≤ r := by
    refine (pi_norm_le_iff_of_nonneg hr).mpr fun j ↦ ?_
    obtain ⟨hx1, hx2⟩ := hx j
    obtain ⟨hy1, hy2⟩ := hy j
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  calc ‖x - y‖
      ≤ Real.sqrt d * ‖WithLp.ofLp (x - y)‖ := norm_le_sqrt_mul_norm_ofLp (x - y)
    _ ≤ Real.sqrt d * r := mul_le_mul_of_nonneg_left hinf (Real.sqrt_nonneg d)
    _ = r * Real.sqrt d := mul_comm _ _

/-- Translating a half-closed cube by `v` translates its base vertex by `v`. -/
theorem halfClosedCube_add_translate {d : ℕ} (b v : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (fun y ↦ y + v) '' halfClosedCube b r = halfClosedCube (b + v) r := by
  ext x
  simp only [Set.mem_image, mem_halfClosedCube_iff, PiLp.add_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    obtain ⟨h1, h2⟩ := hy j
    simp only [PiLp.add_apply]
    exact ⟨by linarith, by linarith⟩
  · intro hx
    refine ⟨x - v, fun j ↦ ?_, sub_add_cancel x v⟩
    obtain ⟨h1, h2⟩ := hx j
    simp only [PiLp.sub_apply]
    exact ⟨by linarith, by linarith⟩

/-- Scaling a cube anchored at `0` by `c > 0` multiplies its side length by `c`. -/
theorem halfClosedCube_smul_zero {d : ℕ} {c : ℝ} (hc : 0 < c) (r : ℝ) :
    (c • ·) '' halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) r =
      halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) (c * r) := by
  ext x
  simp only [Set.mem_image, mem_halfClosedCube_iff, PiLp.zero_apply, zero_add]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    obtain ⟨h1, h2⟩ := hy j
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg hc.le h1, mul_lt_mul_of_pos_left h2 hc⟩
  · intro hx
    refine ⟨c⁻¹ • x, fun j ↦ ?_, smul_inv_smul₀ hc.ne' x⟩
    obtain ⟨h1, h2⟩ := hx j
    simp only [PiLp.smul_apply, smul_eq_mul]
    refine ⟨mul_nonneg (inv_nonneg.mpr hc.le) h1, ?_⟩
    rw [inv_mul_lt_iff₀ hc]
    exact h2

/-- Lattice translates `Q(b + r · z, r)` for `z : Fin d → ℤ` and `0 ≤ r` are pairwise disjoint. -/
theorem pairwiseDisjoint_halfClosedCube_intLattice {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    Pairwise (Function.onFun Disjoint
      fun z : Fin d → ℤ ↦ halfClosedCube (b + r • intLatticeVec z) r) := by
  intro z₁ z₂ hne
  change Disjoint (halfClosedCube (b + r • intLatticeVec z₁) r)
    (halfClosedCube (b + r • intLatticeVec z₂) r)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hex : ∃ j : Fin d, z₁ j ≠ z₂ j := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨j, hj⟩ := hex
  obtain ⟨h₁lo, h₁hi⟩ := hx₁ j
  obtain ⟨h₂lo, h₂hi⟩ := hx₂ j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intLatticeVec_apply]
    at h₁lo h₁hi h₂lo h₂hi
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have hstep : (z₁ j : ℝ) + 1 ≤ (z₂ j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    nlinarith
  · have hstep : (z₂ j : ℝ) + 1 ≤ (z₁ j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    nlinarith

/-- Pairwise disjointness of the `N ^ d` subcubes of side `r ≥ 0` tiling `Q(b, N * r)`. -/
theorem pairwiseDisjoint_halfClosedCube_nat_mul {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d)) (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Pairwise (Function.onFun Disjoint
      fun k : Fin d → Fin N ↦
        halfClosedCube (b + WithLp.toLp 2 (fun j ↦ (k j : ℝ) * r)) r) := by
  intro k₁ k₂ hne
  have hEq : ∀ k : Fin d → Fin N,
      b + WithLp.toLp 2 (fun j ↦ (k j : ℝ) * r) =
        b + r • intLatticeVec (fun j ↦ (k j : ℤ)) := by
    intro k
    ext j
    simp [mul_comm]
  rw [Function.onFun, hEq k₁, hEq k₂]
  refine pairwiseDisjoint_halfClosedCube_intLattice b hr ?_
  intro hcast
  apply hne
  funext j
  have := congrFun hcast j
  exact Fin.ext (by exact_mod_cast this)

/-- Partition of a half-closed cube `Q(b, N * r)` into `N ^ d` pairwise disjoint subcubes of
side length `r ≥ 0`. -/
theorem halfClosedCube_nat_mul_eq_biUnion {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d)) (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    halfClosedCube b ((N : ℝ) * r) =
      ⋃ k : Fin d → Fin N,
        halfClosedCube (b + WithLp.toLp 2 (fun j ↦ (k j : ℝ) * r)) r := by
  ext x
  simp only [mem_halfClosedCube_iff, Set.mem_iUnion, PiLp.add_apply]
  constructor
  · intro hx
    rcases hr.eq_or_lt with rfl | hrpos
    · by_cases hd : d = 0
      · subst hd
        exact ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
      · exfalso
        have hpos : 0 < d := Nat.pos_of_ne_zero hd
        obtain ⟨h1, h2⟩ := hx ⟨0, hpos⟩
        linarith
    · have hk_lt : ∀ j : Fin d, Nat.floor ((x j - b j) / r) < N := by
        intro j
        obtain ⟨h1, h2⟩ := hx j
        rw [Nat.floor_lt (div_nonneg (sub_nonneg.mpr h1) hrpos.le)]
        exact (div_lt_iff₀ hrpos).mpr (by linarith)
      refine ⟨fun j ↦ ⟨Nat.floor ((x j - b j) / r), hk_lt j⟩, fun j ↦ ?_⟩
      obtain ⟨h1, _⟩ := hx j
      have hdiv_nonneg : 0 ≤ (x j - b j) / r := div_nonneg (sub_nonneg.mpr h1) hrpos.le
      have hfl_le : (Nat.floor ((x j - b j) / r) : ℝ) ≤ (x j - b j) / r :=
        Nat.floor_le hdiv_nonneg
      have hfl_lt : (x j - b j) / r < (Nat.floor ((x j - b j) / r) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hlo : (Nat.floor ((x j - b j) / r) : ℝ) * r ≤ x j - b j :=
        (le_div_iff₀ hrpos).mp hfl_le
      have hhi : x j - b j < ((Nat.floor ((x j - b j) / r) : ℝ) + 1) * r :=
        (div_lt_iff₀ hrpos).mp hfl_lt
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨k, hk⟩ j
    obtain ⟨h1, h2⟩ := hk j
    have hk_nonneg : (0 : ℝ) ≤ (k j : ℝ) := Nat.cast_nonneg _
    have hk_le : (k j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (k j).isLt
    exact ⟨by nlinarith, by nlinarith⟩

/-- Additivity of the point count `#(A ∩ Q(b, N * r))` over the `N ^ d` subcubes of side `r ≥ 0`
for any locally finite set `A`. -/
theorem ncard_inter_halfClosedCube_nat_mul {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : ProbabilityTheory.IsLocallyFiniteSet A)
    (b : EuclideanSpace ℝ (Fin d)) (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (A ∩ halfClosedCube b ((N : ℝ) * r)).ncard =
      ∑ k : Fin d → Fin N,
        (A ∩ halfClosedCube (b + WithLp.toLp 2 (fun j ↦ (k j : ℝ) * r)) r).ncard := by
  rw [halfClosedCube_nat_mul_eq_biUnion b N hr, Set.inter_iUnion]
  have hbiUnion : (⋃ k : Fin d → Fin N,
        A ∩ halfClosedCube (b + WithLp.toLp 2 (fun j ↦ (k j : ℝ) * r)) r) =
      ⋃ k ∈ (Finset.univ : Finset (Fin d → Fin N)),
        A ∩ halfClosedCube (b + WithLp.toLp 2 (fun j ↦ (k j : ℝ) * r)) r := by
    simp
  rw [hbiUnion]
  refine ncard_biUnion_finset_of_pairwiseDisjoint Finset.univ _ ?_
    (fun k ↦ inter_halfClosedCube_finite_of_isLocallyFiniteSet hA _ r)
  intro k₁ _ k₂ _ hne
  exact (pairwiseDisjoint_halfClosedCube_nat_mul b N hr hne).mono
    Set.inter_subset_right Set.inter_subset_right

/-- The shell `Q(x - L · 𝟏, N + 2 L) \ Q(x, N)` is the pairwise disjoint union of the
`(N + 2 L)^d - N^d` unit cubes `Q(x + z, 1)` indexed by integer vectors `z : Fin d → ℤ` in
`[-L, N + L)^d \ [0, N)^d`. -/
theorem halfClosedCube_expand_sdiff_eq_biUnion {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (L N : ℕ) :
    halfClosedCube (x - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ) \
        halfClosedCube x (N : ℝ) =
      ⋃ z ∈ (Fintype.piFinset (fun _ : Fin d ↦ Finset.Ico (-(L : ℤ)) ((N : ℤ) + (L : ℤ))) \
        Fintype.piFinset (fun _ : Fin d ↦ Finset.Ico (0 : ℤ) (N : ℤ))),
        halfClosedCube (x + intLatticeVec z) 1 := by
  let S_outer : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (-(L : ℤ)) ((N : ℤ) + (L : ℤ))
  let S_inner : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) (N : ℤ)
  have houter : halfClosedCube (x - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ) =
      ⋃ z ∈ S_outer, halfClosedCube (x + intLatticeVec z) 1 := by
    ext y
    simp only [mem_halfClosedCube_iff, Set.mem_iUnion, exists_prop, S_outer,
      Fintype.mem_piFinset, Finset.mem_Ico, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one, intLatticeVec_apply]
    constructor
    · intro hy
      refine ⟨fun j ↦ ⌊y j - x j⌋, fun j ↦ ?_, fun j ↦ ?_⟩
      · obtain ⟨h1, h2⟩ := hy j
        push_cast at h2
        refine ⟨Int.le_floor.mpr (by exact_mod_cast (by linarith : -(L : ℝ) ≤ y j - x j)), ?_⟩
        exact Int.floor_lt.mpr (by exact_mod_cast (by linarith : y j - x j < (N : ℝ) + (L : ℝ)))
      · have hfl_le : (⌊y j - x j⌋ : ℝ) ≤ y j - x j := Int.floor_le _
        have hfl_lt : y j - x j < (⌊y j - x j⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        exact ⟨by linarith, by linarith⟩
    · rintro ⟨z, hz, hy⟩ j
      obtain ⟨hz1, hz2⟩ := hz j
      obtain ⟨hy1, hy2⟩ := hy j
      have hz1' : -(L : ℝ) ≤ (z j : ℝ) := by exact_mod_cast hz1
      have hz2' : (z j : ℝ) + 1 ≤ (N : ℝ) + (L : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.mpr hz2
      push_cast
      exact ⟨by linarith, by linarith⟩
  have hinner : halfClosedCube x (N : ℝ) =
      ⋃ z ∈ S_inner, halfClosedCube (x + intLatticeVec z) 1 := by
    ext y
    simp only [mem_halfClosedCube_iff, Set.mem_iUnion, exists_prop, S_inner,
      Fintype.mem_piFinset, Finset.mem_Ico, PiLp.add_apply, intLatticeVec_apply]
    constructor
    · intro hy
      refine ⟨fun j ↦ ⌊y j - x j⌋, fun j ↦ ?_, fun j ↦ ?_⟩
      · obtain ⟨h1, h2⟩ := hy j
        refine ⟨Int.le_floor.mpr (by exact_mod_cast (by linarith : (0 : ℝ) ≤ y j - x j)), ?_⟩
        exact Int.floor_lt.mpr (by exact_mod_cast (by linarith : y j - x j < (N : ℝ)))
      · have hfl_le : (⌊y j - x j⌋ : ℝ) ≤ y j - x j := Int.floor_le _
        have hfl_lt : y j - x j < (⌊y j - x j⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        exact ⟨by linarith, by linarith⟩
    · rintro ⟨z, hz, hy⟩ j
      obtain ⟨hz1, hz2⟩ := hz j
      obtain ⟨hy1, hy2⟩ := hy j
      have hz1' : (0 : ℝ) ≤ (z j : ℝ) := by exact_mod_cast hz1
      have hz2' : (z j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hz2
      exact ⟨by linarith, by linarith⟩
  have hdisj : Pairwise (Function.onFun Disjoint
      fun z : Fin d → ℤ ↦ halfClosedCube (x + intLatticeVec z) 1) := by
    simpa only [one_smul] using pairwiseDisjoint_halfClosedCube_intLattice x zero_le_one
  rw [houter, hinner]
  ext y
  simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨z, hz, hy⟩, hnot⟩
    refine ⟨z, ⟨hz, fun hzin ↦ hnot ⟨z, hzin, hy⟩⟩, hy⟩
  · rintro ⟨z, ⟨hz, hznin⟩, hy⟩
    refine ⟨⟨z, hz, hy⟩, ?_⟩
    rintro ⟨w, hw, hyw⟩
    by_cases hzw : z = w
    · exact hznin (hzw ▸ hw)
    · exact Set.disjoint_left.mp (hdisj hzw) hy hyw

/-- Upper bound on the number of points of a locally finite set `A` in the expanded cube shell
`Q(x - L · 𝟏, N + 2 L) \ Q(x, N)`, given a uniform bound `K` on unit cubes. -/
theorem ncard_inter_halfClosedCube_expand_sdiff_le {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : ProbabilityTheory.IsLocallyFiniteSet A)
    (x : EuclideanSpace ℝ (Fin d)) (L N K : ℕ)
    (hK : ∀ y : EuclideanSpace ℝ (Fin d), (A ∩ halfClosedCube y 1).ncard ≤ K) :
    (A ∩ (halfClosedCube (x - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ) \
      halfClosedCube x (N : ℝ))).ncard ≤ ((N + 2 * L) ^ d - N ^ d) * K := by
  classical
  let S_outer : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (-(L : ℤ)) ((N : ℤ) + (L : ℤ))
  let S_inner : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) (N : ℤ)
  let S : Finset (Fin d → ℤ) := S_outer \ S_inner
  have hsub_in : S_inner ⊆ S_outer := by
    intro z hz
    simp only [S_inner, S_outer, Fintype.mem_piFinset, Finset.mem_Ico] at hz ⊢
    intro j
    obtain ⟨h1, h2⟩ := hz j
    exact ⟨by omega, by omega⟩
  have hcard_outer : S_outer.card = (N + 2 * L) ^ d := by
    simp only [S_outer, Fintype.card_piFinset, Int.card_Ico, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  have hcard_inner : S_inner.card = N ^ d := by
    simp only [S_inner, Fintype.card_piFinset, Int.card_Ico, sub_zero, Int.toNat_natCast,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard_S : S.card = (N + 2 * L) ^ d - N ^ d := by
    rw [Finset.card_sdiff_of_subset hsub_in, hcard_outer, hcard_inner]
  rw [halfClosedCube_expand_sdiff_eq_biUnion x L N, Set.inter_iUnion₂]
  have hdisj_cube : Pairwise (Function.onFun Disjoint
      fun z : Fin d → ℤ ↦ halfClosedCube (x + intLatticeVec z) 1) := by
    simpa only [one_smul] using pairwiseDisjoint_halfClosedCube_intLattice x zero_le_one
  have hncard_eq : (⋃ z ∈ S, A ∩ halfClosedCube (x + intLatticeVec z) 1).ncard =
      ∑ z ∈ S, (A ∩ halfClosedCube (x + intLatticeVec z) 1).ncard := by
    refine ncard_biUnion_finset_of_pairwiseDisjoint S _ ?_
      (fun z ↦ inter_halfClosedCube_finite_of_isLocallyFiniteSet hA _ 1)
    intro z₁ _ z₂ _ hne
    exact (hdisj_cube hne).mono Set.inter_subset_right Set.inter_subset_right
  rw [hncard_eq]
  calc ∑ z ∈ S, (A ∩ halfClosedCube (x + intLatticeVec z) 1).ncard
      ≤ ∑ _z ∈ S, K := Finset.sum_le_sum fun z _ ↦ hK (x + intLatticeVec z)
    _ = S.card * K := by simp
    _ = ((N + 2 * L) ^ d - N ^ d) * K := by rw [hcard_S]

/-- Key bijection-injection inequality: if `σ : A ≃ A` shifts every point of `A` by `v` up to an
`ℓ^∞` error strictly less than `L`, then `σ` injects `A ∩ Q(b, r)` into
`A ∩ Q(b + v - L · 𝟏, r + 2 L)`. -/
theorem ncard_inter_halfClosedCube_le_of_shift {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : ProbabilityTheory.IsLocallyFiniteSet A)
    (v b : EuclideanSpace ℝ (Fin d)) (r L : ℝ) (σ : A ≃ A)
    (hσ : ∀ a : A,
      ‖WithLp.ofLp ((a : EuclideanSpace ℝ (Fin d)) + v - (σ a : EuclideanSpace ℝ (Fin d)))‖ < L) :
    (A ∩ halfClosedCube b r).ncard ≤
      (A ∩ halfClosedCube (b + v - L • onesVec d) (r + 2 * L)).ncard := by
  classical
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun a ↦ if ha : a ∈ A then (σ ⟨a, ha⟩ : EuclideanSpace ℝ (Fin d)) else a
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_
    (inter_halfClosedCube_finite_of_isLocallyFiniteSet hA _ _)
  · intro a ⟨haA, haQ⟩
    simp only [f, dite_eq_left, haA]
    refine ⟨(σ ⟨a, haA⟩).property, fun j ↦ ?_⟩
    have hlt := hσ ⟨a, haA⟩
    have hLpos : 0 < L := lt_of_le_of_lt (norm_nonneg _) hlt
    have hj : ‖((a + v - (σ ⟨a, haA⟩ : EuclideanSpace ℝ (Fin d))) j)‖ < L :=
      (pi_norm_lt_iff hLpos).mp hlt j
    rw [PiLp.sub_apply, PiLp.add_apply, Real.norm_eq_abs, abs_lt] at hj
    obtain ⟨h1, h2⟩ := haQ j
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply,
      mul_one]
    exact ⟨by linarith, by linarith⟩
  · intro a₁ ⟨ha₁, _⟩ a₂ ⟨ha₂, _⟩ hEq
    simp only [f, dite_eq_left, ha₁, ha₂] at hEq
    have hsub : σ ⟨a₁, ha₁⟩ = σ ⟨a₂, ha₂⟩ := Subtype.ext hEq
    exact congrArg Subtype.val (σ.injective hsub)

/-- Every aligned cube `Q(N · i, N)` (`i ∈ ℤ^d`, `N ∈ ℕ`) contains exactly `N ^ d` points of the
unit integer lattice `ℤ^d`. -/
theorem ncard_scaledIntLattice_one_inter_halfClosedCube {d : ℕ}
    (i : Fin d → ℤ) (N : ℕ) :
    (scaledIntLattice 1 ∩ halfClosedCube ((N : ℝ) • intLatticeVec i) (N : ℝ)).ncard = N ^ d := by
  let S : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun j ↦ Finset.Ico ((N : ℤ) * i j) ((N : ℤ) * i j + (N : ℤ))
  have hEq : scaledIntLattice 1 ∩ halfClosedCube ((N : ℝ) • intLatticeVec i) (N : ℝ) =
      intLatticeVec '' (S : Set (Fin d → ℤ)) := by
    ext x
    simp only [Set.mem_inter_iff, mem_scaledIntLattice_iff, one_smul, mem_halfClosedCube_iff,
      Set.mem_image, Finset.mem_coe, S, Fintype.mem_piFinset, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨z, rfl⟩, hx⟩
      refine ⟨z, fun j ↦ ?_, rfl⟩
      obtain ⟨h1, h2⟩ := hx j
      simp only [PiLp.smul_apply, smul_eq_mul, intLatticeVec_apply] at h1 h2
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, rfl⟩, fun j ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hz j
      simp only [PiLp.smul_apply, smul_eq_mul, intLatticeVec_apply]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  rw [hEq, Set.ncard_image_of_injective _ intLatticeVec_injective, Set.ncard_coe_finset]
  simp only [S, Fintype.card_piFinset, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Uniformly spread sets -/

/-- A subset `A ⊆ ℝ^d` is uniformly spread of density `α > 0` (in the sense of Laczkovich) if `A`
is locally finite and admits a bounded-displacement bijection `σ : A ≃ α^(-1/d) · ℤ^d`. -/
def IsUniformlySpread {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) : Prop :=
  0 < α ∧ ProbabilityTheory.IsLocallyFiniteSet A ∧
    ∃ C : ℝ, ∃ σ : A ≃ scaledIntLattice (d := d) (α ^ (-(1 / (d : ℝ)))),
      ∀ a : A, ‖((σ a : EuclideanSpace ℝ (Fin d)) - (a : EuclideanSpace ℝ (Fin d)))‖ < C

/-- Definitional equality for `IsUniformlySpread`. -/
theorem isUniformlySpread_def {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    IsUniformlySpread A α =
      (0 < α ∧ ProbabilityTheory.IsLocallyFiniteSet A ∧
        ∃ C : ℝ, ∃ σ : A ≃ scaledIntLattice (d := d) (α ^ (-(1 / (d : ℝ)))),
          ∀ a : A, ‖((σ a : EuclideanSpace ℝ (Fin d)) - (a : EuclideanSpace ℝ (Fin d)))‖ < C) :=
  rfl

/-- Logical characterization of `IsUniformlySpread`. -/
@[grind =]
theorem isUniformlySpread_iff {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} :
    IsUniformlySpread A α ↔
      0 < α ∧ ProbabilityTheory.IsLocallyFiniteSet A ∧
        ∃ C : ℝ, ∃ σ : A ≃ scaledIntLattice (d := d) (α ^ (-(1 / (d : ℝ)))),
          ∀ a : A, ‖((σ a : EuclideanSpace ℝ (Fin d)) - (a : EuclideanSpace ℝ (Fin d)))‖ < C :=
  Iff.rfl

/-- Norm-independence of `IsUniformlySpread`: replacing the Euclidean `ℓ^2` norm by the `ℓ^∞`
norm yields an equivalent condition. -/
theorem isUniformlySpread_iff_supNorm {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} :
    IsUniformlySpread A α ↔
      0 < α ∧ ProbabilityTheory.IsLocallyFiniteSet A ∧
        ∃ C : ℝ, ∃ σ : A ≃ scaledIntLattice (d := d) (α ^ (-(1 / (d : ℝ)))),
          ∀ a : A,
            ‖WithLp.ofLp (((σ a : EuclideanSpace ℝ (Fin d)) -
              (a : EuclideanSpace ℝ (Fin d))))‖ < C := by
  constructor
  · rintro ⟨hα, hloc, C, σ, hσ⟩
    refine ⟨hα, hloc, C, σ, fun a ↦ lt_of_le_of_lt (norm_ofLp_le_norm _) (hσ a)⟩
  · rintro ⟨hα, hloc, C, σ, hσ⟩
    refine ⟨hα, hloc, Real.sqrt d * max C 0 + 1, σ, fun a ↦ ?_⟩
    have hinf : ‖WithLp.ofLp (((σ a : EuclideanSpace ℝ (Fin d)) -
        (a : EuclideanSpace ℝ (Fin d))))‖ ≤ max C 0 :=
      le_trans (le_of_lt (hσ a)) (le_max_left C 0)
    have hle := (norm_le_sqrt_mul_norm_ofLp _).trans
      (mul_le_mul_of_nonneg_left hinf (Real.sqrt_nonneg d))
    linarith

/-- For every `α > 0`, the lattice `α^(-1/d) · ℤ^d` is uniformly spread of density `α`. -/
theorem isUniformlySpread_scaledIntLattice {d : ℕ} {α : ℝ} (hα : 0 < α) :
    IsUniformlySpread (scaledIntLattice (d := d) (α ^ (-(1 / (d : ℝ))))) α := by
  refine ⟨hα, isLocallyFiniteSet_scaledIntLattice (Real.rpow_pos_of_pos hα _).ne',
    1, Equiv.refl _, fun a ↦ ?_⟩
  simp

/-- In positive dimension `d ≥ 1`, for every `c > 0`, the lattice `c · ℤ^d` is uniformly spread
of density `c^(-d)`. -/
theorem isUniformlySpread_scaledIntLattice_of_pos {d : ℕ} [NeZero d] {c : ℝ} (hc : 0 < c) :
    IsUniformlySpread (scaledIntLattice (d := d) c) (c ^ (-(d : ℝ))) := by
  have hα : 0 < c ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hc _
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hpow : (c ^ (-(d : ℝ))) ^ (-(1 / (d : ℝ))) = c := by
    rw [← Real.rpow_mul hc.le]
    have hexp : -(d : ℝ) * -(1 / (d : ℝ)) = 1 := by field_simp [hd]
    rw [hexp, Real.rpow_one]
  simpa only [hpow] using isUniformlySpread_scaledIntLattice (d := d) hα

/-- Every uniformly spread set is nonempty. -/
theorem IsUniformlySpread.nonempty {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hA : IsUniformlySpread A α) :
    A.Nonempty := by
  obtain ⟨_, _, _, σ, _⟩ := hA
  obtain ⟨y, hy⟩ := scaledIntLattice_nonempty (d := d) (α ^ (-(1 / (d : ℝ))))
  exact ⟨(σ.symm ⟨y, hy⟩ : EuclideanSpace ℝ (Fin d)), (σ.symm ⟨y, hy⟩).property⟩

/-- Scaling a uniformly spread set of density `α` in `ℝ^d` (`d ≥ 1`) by `c > 0` yields a
uniformly spread set of density `α / c ^ d`. -/
theorem IsUniformlySpread.image_smul {d : ℕ} [NeZero d]
    {A : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hA : IsUniformlySpread A α)
    {c : ℝ} (hc : 0 < c) :
    IsUniformlySpread ((c • ·) '' A) (α / c ^ d) := by
  obtain ⟨hα, hloc, C, σ, hσ⟩ := hA
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hscale : (α / c ^ d) ^ (-(1 / (d : ℝ))) = c * α ^ (-(1 / (d : ℝ))) := by
    rw [Real.div_rpow hα.le (pow_nonneg hc.le d), ← Real.rpow_natCast c d,
      ← Real.rpow_mul hc.le]
    have hexp : (d : ℝ) * -(1 / (d : ℝ)) = -1 := by field_simp [hd]
    rw [hexp, Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
  have hinj : Function.Injective (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) :=
    smul_right_injective _ hc.ne'
  let eA : A ≃ ((c • ·) '' A) := Equiv.Set.image (c • ·) A hinj
  have hEqLat : (c • ·) '' scaledIntLattice (d := d) (α ^ (-(1 / (d : ℝ)))) =
      scaledIntLattice (d := d) ((α / c ^ d) ^ (-(1 / (d : ℝ)))) := by
    rw [image_smul_scaledIntLattice, hscale]
  let eCast : ((c • ·) '' scaledIntLattice (d := d) (α ^ (-(1 / (d : ℝ))))) ≃
      scaledIntLattice (d := d) ((α / c ^ d) ^ (-(1 / (d : ℝ)))) :=
    { toFun := fun x ↦ ⟨x.1, hEqLat ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hEqLat.symm ▸ x.2⟩
      left_inv := fun x ↦ Subtype.ext rfl
      right_inv := fun x ↦ Subtype.ext rfl }
  let eL : scaledIntLattice (d := d) (α ^ (-(1 / (d : ℝ)))) ≃
      scaledIntLattice (d := d) ((α / c ^ d) ^ (-(1 / (d : ℝ)))) :=
    (Equiv.Set.image (c • ·) (scaledIntLattice (α ^ (-(1 / (d : ℝ))))) hinj).trans eCast
  let σ' : ((c • ·) '' A) ≃ scaledIntLattice (d := d) ((α / c ^ d) ^ (-(1 / (d : ℝ)))) :=
    eA.symm.trans (σ.trans eL)
  refine ⟨div_pos hα (pow_pos hc d), isLocallyFiniteSet_image_smul hloc hc.ne',
    c * C, σ', fun b ↦ ?_⟩
  let a : A := eA.symm b
  have hb_eq : (b : EuclideanSpace ℝ (Fin d)) = c • (a : EuclideanSpace ℝ (Fin d)) := by
    have := congrArg Subtype.val (eA.apply_symm_apply b)
    exact this.symm
  have hσ'_eq : (σ' b : EuclideanSpace ℝ (Fin d)) = c • (σ a : EuclideanSpace ℝ (Fin d)) := rfl
  rw [hσ'_eq, hb_eq, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  exact mul_lt_mul_of_pos_left (hσ a) hc

/-- Scaling invariance equivalence for `IsUniformlySpread`: for `d ≥ 1` and `c > 0`,
`(c • ·) '' A` is uniformly spread of density `α / c ^ d` if and only if `A` is uniformly spread
of density `α`. -/
theorem isUniformlySpread_image_smul_iff {d : ℕ} [NeZero d]
    {A : Set (EuclideanSpace ℝ (Fin d))} {α c : ℝ} (hc : 0 < c) :
    IsUniformlySpread ((c • ·) '' A) (α / c ^ d) ↔ IsUniformlySpread A α := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_smul hc⟩
  have hback := h.image_smul (inv_pos.mpr hc)
  have hset : (c⁻¹ • ·) '' ((c • ·) '' A) = A := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      rwa [inv_smul_smul₀ hc.ne']
    · intro hx
      exact ⟨c • x, ⟨x, hx, rfl⟩, inv_smul_smul₀ hc.ne' x⟩
  have hα : α / c ^ d / (c⁻¹) ^ d = α := by
    rw [inv_pow, div_inv_eq_mul, div_mul_cancel₀ _ (pow_ne_zero d hc.ne')]
  rwa [hset, hα] at hback

/-! ### Roughly shift-invariant sets -/

/-- A subset `A ⊆ ℝ^d` is roughly shift-invariant if it is locally finite and there exists a
uniform bound `L ∈ ℝ` such that for every shift `x ∈ ℝ^d` there is a bijection `σ : A ≃ A` with
`‖a + x - σ a‖ < L` for all `a ∈ A`. -/
def IsRoughlyShiftInvariant {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ProbabilityTheory.IsLocallyFiniteSet A ∧
    ∃ L : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ∃ σ : A ≃ A,
      ∀ a : A, ‖(a : EuclideanSpace ℝ (Fin d)) + x - (σ a : EuclideanSpace ℝ (Fin d))‖ < L

/-- Definitional equality for `IsRoughlyShiftInvariant`. -/
theorem isRoughlyShiftInvariant_def {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsRoughlyShiftInvariant A =
      (ProbabilityTheory.IsLocallyFiniteSet A ∧
        ∃ L : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ∃ σ : A ≃ A,
          ∀ a : A, ‖(a : EuclideanSpace ℝ (Fin d)) + x - (σ a : EuclideanSpace ℝ (Fin d))‖ < L) :=
  rfl

/-- Logical characterization of `IsRoughlyShiftInvariant`. -/
@[grind =]
theorem isRoughlyShiftInvariant_iff {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} :
    IsRoughlyShiftInvariant A ↔
      ProbabilityTheory.IsLocallyFiniteSet A ∧
        ∃ L : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ∃ σ : A ≃ A,
          ∀ a : A, ‖(a : EuclideanSpace ℝ (Fin d)) + x - (σ a : EuclideanSpace ℝ (Fin d))‖ < L :=
  Iff.rfl

/-- Every roughly shift-invariant set is locally finite. -/
theorem IsRoughlyShiftInvariant.isLocallyFiniteSet {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsRoughlyShiftInvariant A) :
    ProbabilityTheory.IsLocallyFiniteSet A :=
  hA.1

/-- Equivalence between `IsRoughlyShiftInvariant` and the integer-bound `ℓ^∞` condition used in
Section 3 of Dudko–Favorov. -/
theorem isRoughlyShiftInvariant_iff_supNorm_nat {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} :
    IsRoughlyShiftInvariant A ↔
      ProbabilityTheory.IsLocallyFiniteSet A ∧
        ∃ L : ℕ, ∀ x : EuclideanSpace ℝ (Fin d), ∃ σ : A ≃ A,
          ∀ a : A,
            ‖WithLp.ofLp ((a : EuclideanSpace ℝ (Fin d)) + x -
              (σ a : EuclideanSpace ℝ (Fin d)))‖ < (L : ℝ) := by
  constructor
  · rintro ⟨hloc, L, hL⟩
    refine ⟨hloc, Nat.ceil (max L 0), fun x ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := hL x
    refine ⟨σ, fun a ↦ ?_⟩
    exact lt_of_lt_of_le (lt_of_le_of_lt (norm_ofLp_le_norm _) (hσ a))
      ((le_max_left L 0).trans (Nat.le_ceil _))
  · rintro ⟨hloc, L, hL⟩
    refine ⟨hloc, Real.sqrt d * (L : ℝ) + 1, fun x ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := hL x
    refine ⟨σ, fun a ↦ ?_⟩
    have hle := (norm_le_sqrt_mul_norm_ofLp _).trans
      (mul_le_mul_of_nonneg_left (le_of_lt (hσ a)) (Real.sqrt_nonneg d))
    linarith

/-- To verify rough shift-invariance of a locally finite set `A`, it suffices to check the uniform
shift-bijection condition on any relatively dense set `E ⊆ ℝ^d`. -/
theorem isRoughlyShiftInvariant_iff_relativelyDense {d : ℕ}
    {A E : Set (EuclideanSpace ℝ (Fin d))} (hE : Fourier.IsRelativelyDense E) :
    IsRoughlyShiftInvariant A ↔
      ProbabilityTheory.IsLocallyFiniteSet A ∧
        ∃ L : ℝ, ∀ x ∈ E, ∃ σ : A ≃ A,
          ∀ a : A, ‖(a : EuclideanSpace ℝ (Fin d)) + x - (σ a : EuclideanSpace ℝ (Fin d))‖ < L := by
  constructor
  · rintro ⟨hloc, L, hL⟩
    exact ⟨hloc, L, fun x _ ↦ hL x⟩
  · rintro ⟨hloc, L, hL⟩
    obtain ⟨R, _, hR⟩ := hE.exists_pos
    refine ⟨hloc, L + R, fun x ↦ ?_⟩
    obtain ⟨y, hyE, hyB⟩ := hR x
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hyB
    obtain ⟨σ, hσ⟩ := hL y hyE
    refine ⟨σ, fun a ↦ ?_⟩
    have hsplit : (a : EuclideanSpace ℝ (Fin d)) + x - (σ a : EuclideanSpace ℝ (Fin d)) =
        ((a : EuclideanSpace ℝ (Fin d)) + y - (σ a : EuclideanSpace ℝ (Fin d))) + (x - y) := by
      abel
    rw [hsplit]
    exact lt_of_le_of_lt (norm_add_le _ _) (add_lt_add (hσ a) hyB)

/-- Every non-degenerate scaled integer lattice `c · ℤ^d` (`c ≠ 0`) is roughly shift-invariant. -/
theorem isRoughlyShiftInvariant_scaledIntLattice {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    IsRoughlyShiftInvariant (scaledIntLattice (d := d) c) := by
  refine ⟨isLocallyFiniteSet_scaledIntLattice hc, Real.sqrt d * |c| + 1, fun x ↦ ?_⟩
  let k : Fin d → ℤ := fun j ↦ ⌊x j / c⌋
  let shift : EuclideanSpace ℝ (Fin d) := c • intLatticeVec k
  have hmem_add : ∀ a : scaledIntLattice (d := d) c,
      (a : EuclideanSpace ℝ (Fin d)) + shift ∈ scaledIntLattice c := by
    intro a
    obtain ⟨z, hz⟩ := a.property
    refine ⟨z + k, ?_⟩
    simp only [shift, intLatticeVec_add, smul_add, hz]
  have hmem_sub : ∀ a : scaledIntLattice (d := d) c,
      (a : EuclideanSpace ℝ (Fin d)) - shift ∈ scaledIntLattice c := by
    intro a
    obtain ⟨z, hz⟩ := a.property
    refine ⟨z - k, ?_⟩
    simp only [shift, intLatticeVec_sub, smul_sub, hz]
  let σ : scaledIntLattice (d := d) c ≃ scaledIntLattice (d := d) c :=
    { toFun := fun a ↦ ⟨(a : EuclideanSpace ℝ (Fin d)) + shift, hmem_add a⟩
      invFun := fun a ↦ ⟨(a : EuclideanSpace ℝ (Fin d)) - shift, hmem_sub a⟩
      left_inv := fun a ↦ Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun a ↦ Subtype.ext (sub_add_cancel _ _) }
  refine ⟨σ, fun a ↦ ?_⟩
  have hdiff : (a : EuclideanSpace ℝ (Fin d)) + x - (σ a : EuclideanSpace ℝ (Fin d)) =
      x - shift := by
    change (a : EuclideanSpace ℝ (Fin d)) + x - ((a : EuclideanSpace ℝ (Fin d)) + shift) =
      x - shift
    abel
  rw [hdiff]
  have hinf : ‖WithLp.ofLp (x - shift)‖ ≤ |c| := by
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg c)).mpr fun j ↦ ?_
    simp only [PiLp.sub_apply, shift, PiLp.smul_apply, smul_eq_mul, intLatticeVec_apply, k,
      Real.norm_eq_abs]
    have hEq : x j - c * (⌊x j / c⌋ : ℝ) = c * (x j / c - (⌊x j / c⌋ : ℝ)) := by
      field_simp [hc]
    rw [hEq, abs_mul]
    have hfrac_nonneg : 0 ≤ x j / c - (⌊x j / c⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le _)
    have hfrac_lt : x j / c - (⌊x j / c⌋ : ℝ) < 1 := by
      linarith [Int.lt_floor_add_one (x j / c)]
    rw [abs_of_nonneg hfrac_nonneg]
    exact mul_le_of_le_one_right (abs_nonneg c) hfrac_lt.le
  have hle := (norm_le_sqrt_mul_norm_ofLp (x - shift)).trans
    (mul_le_mul_of_nonneg_left hinf (Real.sqrt_nonneg d))
  linarith

/-- Every uniformly spread set is roughly shift-invariant. -/
theorem IsUniformlySpread.isRoughlyShiftInvariant {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hA : IsUniformlySpread A α) :
    IsRoughlyShiftInvariant A := by
  obtain ⟨hα, hloc, C, τ, hτ⟩ := hA
  have hc : α ^ (-(1 / (d : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  obtain ⟨_, L₀, hL₀⟩ := isRoughlyShiftInvariant_scaledIntLattice (d := d) hc
  refine ⟨hloc, 2 * C + L₀, fun x ↦ ?_⟩
  obtain ⟨ρ, hρ⟩ := hL₀ x
  let σ : A ≃ A := τ.trans (ρ.trans τ.symm)
  refine ⟨σ, fun a ↦ ?_⟩
  have hτσ : τ (σ a) = ρ (τ a) := by
    simp [σ]
  have hsplit : (a : EuclideanSpace ℝ (Fin d)) + x - (σ a : EuclideanSpace ℝ (Fin d)) =
      ((a : EuclideanSpace ℝ (Fin d)) - (τ a : EuclideanSpace ℝ (Fin d))) +
      (((τ a : EuclideanSpace ℝ (Fin d)) + x - (ρ (τ a) : EuclideanSpace ℝ (Fin d))) +
      ((τ (σ a) : EuclideanSpace ℝ (Fin d)) - (σ a : EuclideanSpace ℝ (Fin d)))) := by
    rw [hτσ]
    abel
  rw [hsplit]
  have h1 : ‖(a : EuclideanSpace ℝ (Fin d)) - (τ a : EuclideanSpace ℝ (Fin d))‖ < C := by
    rw [norm_sub_rev]
    exact hτ a
  have h2 : ‖(τ a : EuclideanSpace ℝ (Fin d)) + x - (ρ (τ a) : EuclideanSpace ℝ (Fin d))‖ < L₀ :=
    hρ (τ a)
  have h3 : ‖(τ (σ a) : EuclideanSpace ℝ (Fin d)) - (σ a : EuclideanSpace ℝ (Fin d))‖ < C :=
    hτ (σ a)
  calc ‖((a : EuclideanSpace ℝ (Fin d)) - (τ a : EuclideanSpace ℝ (Fin d))) +
        (((τ a : EuclideanSpace ℝ (Fin d)) + x - (ρ (τ a) : EuclideanSpace ℝ (Fin d))) +
        ((τ (σ a) : EuclideanSpace ℝ (Fin d)) - (σ a : EuclideanSpace ℝ (Fin d))))‖
      ≤ ‖(a : EuclideanSpace ℝ (Fin d)) - (τ a : EuclideanSpace ℝ (Fin d))‖ +
        ‖((τ a : EuclideanSpace ℝ (Fin d)) + x - (ρ (τ a) : EuclideanSpace ℝ (Fin d))) +
        ((τ (σ a) : EuclideanSpace ℝ (Fin d)) - (σ a : EuclideanSpace ℝ (Fin d)))‖ :=
        norm_add_le _ _
    _ ≤ ‖(a : EuclideanSpace ℝ (Fin d)) - (τ a : EuclideanSpace ℝ (Fin d))‖ +
        (‖(τ a : EuclideanSpace ℝ (Fin d)) + x - (ρ (τ a) : EuclideanSpace ℝ (Fin d))‖ +
        ‖(τ (σ a) : EuclideanSpace ℝ (Fin d)) - (σ a : EuclideanSpace ℝ (Fin d))‖) :=
        add_le_add_right (norm_add_le _ _) _
    _ < C + (L₀ + C) := by linarith
    _ = 2 * C + L₀ := by ring

/-- Scaling a roughly shift-invariant set by any nonzero real scalar preserves rough
shift-invariance. -/
theorem IsRoughlyShiftInvariant.image_smul {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsRoughlyShiftInvariant A)
    {c : ℝ} (hc : c ≠ 0) :
    IsRoughlyShiftInvariant ((c • ·) '' A) := by
  obtain ⟨hloc, L, hL⟩ := hA
  have hinj : Function.Injective (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) :=
    smul_right_injective _ hc
  let eA : A ≃ ((c • ·) '' A) := Equiv.Set.image (c • ·) A hinj
  refine ⟨isLocallyFiniteSet_image_smul hloc hc, |c| * L, fun x ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hL (c⁻¹ • x)
  let σ' : ((c • ·) '' A) ≃ ((c • ·) '' A) := eA.symm.trans (σ.trans eA)
  refine ⟨σ', fun b ↦ ?_⟩
  let a : A := eA.symm b
  have hb_eq : (b : EuclideanSpace ℝ (Fin d)) = c • (a : EuclideanSpace ℝ (Fin d)) := by
    have := congrArg Subtype.val (eA.apply_symm_apply b)
    exact this.symm
  have hσ'_eq : (σ' b : EuclideanSpace ℝ (Fin d)) = c • (σ a : EuclideanSpace ℝ (Fin d)) := rfl
  rw [hb_eq, hσ'_eq]
  have hEq : c • (a : EuclideanSpace ℝ (Fin d)) + x - c • (σ a : EuclideanSpace ℝ (Fin d)) =
      c • ((a : EuclideanSpace ℝ (Fin d)) + c⁻¹ • x - (σ a : EuclideanSpace ℝ (Fin d))) := by
    rw [smul_sub, smul_add, smul_inv_smul₀ hc]
  rw [hEq, norm_smul, Real.norm_eq_abs]
  exact mul_lt_mul_of_pos_left (hσ a) (abs_pos.mpr hc)

end Papers.arxiv_2510_11061

end
