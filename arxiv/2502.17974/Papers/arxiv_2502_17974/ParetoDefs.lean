module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Van Nghi, Le Ngoc Kien, Nguyen Van
   Tuyen, "On the existence and the stability of solutions in nonconvex vector optimization",
   arXiv:2502.17974, https://arxiv.org/abs/2502.17974v2, DOI:
   https://doi.org/10.1007/s10957-025-02831-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.AsymptoticCone
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import TauCeti.Analysis.Convex.Recession.Basic
public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.Simplicial
public import PaperLib.Optimization.Multiobjective.LocalCriticality

/-!
# Preliminaries, Cones, Set-Valued Continuity, and Pareto Definitions (`arXiv:2502.17974v2`)

Foundational definitions, cone and continuity characterizations, scalarization inclusions, and
achievement-function bounds from `arXiv:2502.17974v2` under standard Lean axioms.

## Main declarations

- Asymptotic and recession cones: `mem_asymptoticCone_iff_seq`,
  `isBounded_iff_asymptoticCone_eq_singleton_zero`, `recessionConeSet`, `IsRegularSet`,
  `Convex.isRegularSet_of_isClosed`, `Convex.asymptoticCone_eq_ray_of_isClosed`,
  `mem_asymptoticCone_iff_of_convex_isClosed`.
- Painlevé–Kuratowski outer limits and set-valued continuity: `painleveOuterLimit`,
  `IsSetValuedUscAt`, `IsSetValuedLscAt`, `IsSetValuedContinuousAt`, `IsSetValuedClosedAt`,
  `IsSetValuedLocallyBoundedAt`, `IsSetValuedClosedAt.isSetValuedUscAt_of_locallyBounded`,
  `remark28Map`.
- Nonnegative orthant, linear perturbations, and vector generalized convexity: `nonnegOrthant`,
  `vectorSublevelSet`, `linearPerturbTerm`, `perturbedObj`, `IsOrthantConvex`,
  `IsOrthantQuasiconvex`, `IsOrthantRobustlyQuasiconvex`.
- Simplices, scalarization, Pareto sets, and achievement function: `unitSimplex`, `openUnitSimplex`,
  `scalarizedObj`, `scalarizedSolSet`, `weakParetoSolSet`, `paretoSolSet`,
  `perturbedWeakParetoSolSet`, `IsBoundedBelowOn`, `achievementFun`,
  `iUnion_scalarizedSolSet_subset_weakParetoSolSet`,
  `iUnion_openUnitSimplex_scalarizedSolSet_subset_paretoSolSet`,
  `achievementFun_le_infDist_image_weakParetoSolSet`,
  `exists_pos_half_infDist_weakParetoSolSet_le_norm`.

## Source correspondence

Anchored to `Arxiv_v2.tex` (`arXiv:2502.17974v2`):
- `\label{section2}` (`Arxiv_v2.tex:187-301`): vector quasiconvexity and $\alpha$-robust
  quasiconvexity (`IsOrthantQuasiconvex`, `IsOrthantRobustlyQuasiconvex`), asymptotic and recession
  cones (`recessionConeSet`, `IsRegularSet`, `mem_asymptoticCone_iff_of_convex_isClosed`),
  set-valued continuity and closedness (`painleveOuterLimit`, `IsSetValuedUscAt`,
  `IsSetValuedLscAt`, `IsSetValuedClosedAt`, `IsSetValuedLocallyBoundedAt`), and the reciprocal
  witness (`remark28Map`).
- `\label{section3}` (`Arxiv_v2.tex:305-520`): weak Pareto and Pareto sets (`weakParetoSolSet`,
  `paretoSolSet`), `\label{Proposition 3.1}` (`iUnion_scalarizedSolSet_subset_weakParetoSolSet`),
  open-simplex inclusion (`iUnion_openUnitSimplex_scalarizedSolSet_subset_paretoSolSet`), and
  Claims 2–3 (`achievementFun_le_infDist_image_weakParetoSolSet`,
  `exists_pos_half_infDist_weakParetoSolSet_le_norm`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_17974

open Filter Set Topology
open scoped Pointwise

/-! ### Asymptotic Cones, Recession Cones, and Regular Sets -/

section Cones
variable {n : ℕ}

/-- Sequential characterization of the asymptotic cone via diverging positive scales. -/
theorem mem_asymptoticCone_iff_seq {X : Set (EuclideanSpace ℝ (Fin n))}
    {d : EuclideanSpace ℝ (Fin n)} :
    d ∈ asymptoticCone ℝ X ↔ ∃ (t : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)),
      (∀ k, x k ∈ X) ∧ Tendsto t atTop atTop ∧ Tendsto (fun k ↦ (t k)⁻¹ • x k) atTop (𝓝 d) := by
  rw [mem_asymptoticCone_iff, AffineSpace.asymptoticNhds_eq_smul]; constructor
  · intro hfreq
    have hstep : ∀ k : ℕ, ∃ tk : ℝ, ∃ xk : EuclideanSpace ℝ (Fin n),
        (k : ℝ) + 1 ≤ tk ∧ xk ∈ X ∧ dist ((tk)⁻¹ • xk) d < 1 / ((k : ℝ) + 1) := fun k ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hmem : Set.Ici ((k : ℝ) + 1) • Metric.ball d (1 / ((k : ℝ) + 1)) ∈
          (atTop : Filter ℝ) • 𝓝 d :=
        Filter.smul_mem_smul (Ici_mem_atTop _) (Metric.ball_mem_nhds d (div_pos one_pos hk_pos))
      rcases hfreq.and_eventually (eventually_mem_set.mpr hmem) |>.exists with ⟨xk, hxkX, hxkS⟩
      rcases Set.mem_smul.mp hxkS with ⟨tk, htk, yk, hyk, rfl⟩
      have htk_pos : 0 < tk := lt_of_lt_of_le hk_pos htk
      exact ⟨tk, tk • yk, htk, hxkX, by
        simpa [inv_smul_smul₀ htk_pos.ne'] using Metric.mem_ball.mp hyk⟩
    choose t x ht hx hdist using hstep
    refine ⟨t, x, hx, tendsto_atTop_mono
      (fun k ↦ le_trans (le_add_of_nonneg_right zero_le_one) (ht k)) tendsto_natCast_atTop_atTop,
      Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk ↦ lt_trans (hdist k) ?_⟩
    have hkN : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
    exact (one_div_lt (by positivity) hε).mpr (by linarith)
  · rintro ⟨t, x, hx, ht, hlim⟩
    have hsmul : Tendsto (fun k ↦ t k • ((t k)⁻¹ • x k)) atTop ((atTop : Filter ℝ) • 𝓝 d) := by
      rw [← AffineSpace.asymptoticNhds_eq_smul]
      exact ht.atTop_smul_nhds_tendsto_asymptoticNhds hlim
    have hev : ∀ᶠ k in atTop, t k • ((t k)⁻¹ • x k) ∈ X := by
      filter_upwards [ht.eventually_gt_atTop 0] with k hk; rw [smul_inv_smul₀ hk.ne']; exact hx k
    rw [Filter.Frequently]; intro hnot
    rcases (hev.and (hsmul.eventually hnot)).exists with ⟨_, hmem, hnotmem⟩; exact hnotmem hmem

/-- A subset of Euclidean space is bounded iff its asymptotic cone is contained in `{0}`. -/
theorem isBounded_iff_asymptoticCone_subset_singleton_zero {X : Set (EuclideanSpace ℝ (Fin n))} :
    Bornology.IsBounded X ↔ asymptoticCone ℝ X ⊆ {0} := by
  constructor
  · intro hbdd d hd; rw [mem_singleton_iff]
    rcases (Metric.isBounded_iff_subset_closedBall 0).mp hbdd with ⟨M, hM⟩
    rcases mem_asymptoticCone_iff_seq.mp hd with ⟨t, x, hx, ht, hlim⟩
    have hzero : Tendsto (fun k ↦ ‖(t k)⁻¹ • x k‖) atTop (𝓝 0) := by
      have hM0 : Tendsto (fun k ↦ M * (t k)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := M)).mul ht.inv_tendsto_atTop
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hM0
      filter_upwards [ht.eventually_gt_atTop 0] with k hk
      have hxk : ‖x k‖ ≤ M := by simpa using hM (hx k)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le), mul_comm]
      exact mul_le_mul_of_nonneg_right hxk (inv_nonneg.mpr hk.le)
    exact norm_eq_zero.mp (tendsto_nhds_unique hlim.norm hzero)
  · intro hsub; by_contra hnot
    have hstep : ∀ k : ℕ, ∃ xk ∈ X, (k : ℝ) + 1 ≤ ‖xk‖ := fun k ↦ by
      by_contra! hle
      refine hnot (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨(k : ℝ) + 1, fun x hx ↦ ?_⟩)
      simpa using (hle x hx).le
    choose x hx hnorm using hstep
    have hpos : ∀ k, 0 < ‖x k‖ := fun k ↦ lt_of_lt_of_le (by positivity) (hnorm k)
    have hu_mem : ∀ k, ‖x k‖⁻¹ • x k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos k).le),
        inv_mul_cancel₀ (hpos k).ne']
    rcases (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).isSeqCompact hu_mem with
      ⟨d, hd_sphere, φ, hφ_mono, hφ_lim⟩
    have hd_cone : d ∈ asymptoticCone ℝ X := by
      refine mem_asymptoticCone_iff_seq.mpr ⟨fun k ↦ ‖x (φ k)‖, fun k ↦ x (φ k),
        fun k ↦ hx (φ k), tendsto_atTop_mono (fun k : ℕ ↦ ?_) tendsto_natCast_atTop_atTop, hφ_lim⟩
      have hk : (k : ℝ) ≤ (φ k : ℕ) := Nat.cast_le.mpr (hφ_mono.id_le k)
      linarith [hnorm (φ k)]
    have hd_zero : d = 0 := mem_singleton_iff.mp (hsub hd_cone)
    rw [hd_zero, mem_sphere_zero_iff_norm, norm_zero] at hd_sphere; exact zero_ne_one hd_sphere

/-- A nonempty subset of Euclidean space is bounded iff its asymptotic cone equals `{0}`. -/
theorem isBounded_iff_asymptoticCone_eq_singleton_zero {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : X.Nonempty) : Bornology.IsBounded X ↔ asymptoticCone ℝ X = {0} := by
  rw [isBounded_iff_asymptoticCone_subset_singleton_zero]
  exact ⟨fun h ↦ Subset.antisymm h (singleton_subset_iff.mpr (zero_mem_asymptoticCone.mpr hX)),
    fun h ↦ h.subset⟩

/-- The recession cone of a subset of Euclidean space, equal to `∅` on the empty set. -/
def recessionConeSet (X : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {d | X.Nonempty ∧ d ∈ Set.recessionCone ℝ X}
theorem recessionConeSet_def (X : Set (EuclideanSpace ℝ (Fin n))) :
    recessionConeSet X = {d | X.Nonempty ∧ d ∈ Set.recessionCone ℝ X} := by rfl
@[simp] theorem recessionConeSet_empty :
    recessionConeSet (∅ : Set (EuclideanSpace ℝ (Fin n))) = ∅ := by simp [recessionConeSet]
/-- On a nonempty set `X`, `recessionConeSet X` agrees with `Set.recessionCone ℝ X`. -/
theorem recessionConeSet_of_nonempty {X : Set (EuclideanSpace ℝ (Fin n))} (hX : X.Nonempty) :
    recessionConeSet X = (Set.recessionCone ℝ X : Set (EuclideanSpace ℝ (Fin n))) := by
  ext d; simp [recessionConeSet, hX]
@[simp, grind =] theorem mem_recessionConeSet_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {d : EuclideanSpace ℝ (Fin n)} :
    d ∈ recessionConeSet X ↔ X.Nonempty ∧ ∀ x ∈ X, ∀ t : ℝ, 0 ≤ t → x + t • d ∈ X := by
  simp [recessionConeSet, Set.mem_recessionCone]
/-- The recession cone `recessionConeSet X` is convex for every subset `X`. -/
theorem convex_recessionConeSet (X : Set (EuclideanSpace ℝ (Fin n))) :
    Convex ℝ (recessionConeSet X) := by
  by_cases hX : X.Nonempty
  · rw [recessionConeSet_of_nonempty hX]; exact (Set.recessionCone ℝ X).convex
  · rw [Set.not_nonempty_iff_eq_empty.mp hX, recessionConeSet_empty]; exact convex_empty

private theorem ray_mem_asymptoticCone {X : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ d : EuclideanSpace ℝ (Fin n)} (hray : ∀ t : ℝ, 0 ≤ t → x₀ + t • d ∈ X) :
    d ∈ asymptoticCone ℝ X := by
  refine mem_asymptoticCone_iff_seq.mpr ⟨fun k ↦ (k : ℝ) + 1,
    fun k ↦ x₀ + ((k : ℝ) + 1) • d, fun k ↦ hray ((k : ℝ) + 1) (by positivity),
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop, ?_⟩
  have heq : (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ • (x₀ + ((k : ℝ) + 1) • d))) =
      fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • x₀ + d := by
    ext k i; have hk : (k : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
    simp [smul_add, inv_smul_smul₀ hk]
  rw [heq]
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  simpa using (hinv.smul_const x₀).add_const d

/-- The recession cone `recessionConeSet X` is contained in `asymptoticCone ℝ X`. -/
theorem recessionConeSet_subset_asymptoticCone (X : Set (EuclideanSpace ℝ (Fin n))) :
    recessionConeSet X ⊆ asymptoticCone ℝ X := fun _ hd ↦ by
  rcases mem_recessionConeSet_iff.mp hd with ⟨⟨x₀, hx₀⟩, hray⟩
  exact ray_mem_asymptoticCone (hray x₀ hx₀)

/-- A subset of Euclidean space is regular when its asymptotic cone equals its recession cone. -/
def IsRegularSet (X : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  asymptoticCone ℝ X = recessionConeSet X
theorem isRegularSet_def (X : Set (EuclideanSpace ℝ (Fin n))) :
    IsRegularSet X = (asymptoticCone ℝ X = recessionConeSet X) := by rfl
@[simp, grind =] theorem isRegularSet_iff {X : Set (EuclideanSpace ℝ (Fin n))} :
    IsRegularSet X ↔ asymptoticCone ℝ X = recessionConeSet X := by rfl

/-- Every closed convex subset of Euclidean space is regular (`X^∞ = X_∞`). -/
theorem Convex.isRegularSet_of_isClosed {X : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ X) (hcl : IsClosed X) : IsRegularSet X := by
  rw [isRegularSet_iff]; by_cases hX : X.Nonempty
  · rw [recessionConeSet_of_nonempty hX]
    exact (hconv.recessionCone_eq_asymptoticCone hcl hX).symm
  · rw [Set.not_nonempty_iff_eq_empty.mp hX]; simp

/-- For a closed convex set `X` containing `x₀`, `asymptoticCone ℝ X` is the set of half-rays from
`x₀` contained in `X`. -/
theorem Convex.asymptoticCone_eq_ray_of_isClosed {X : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ X) (hcl : IsClosed X) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) :
    asymptoticCone ℝ X = {d | ∀ t : ℝ, 0 ≤ t → x₀ + t • d ∈ X} := by
  ext d; refine ⟨fun hd t ht ↦ ?_, ray_mem_asymptoticCone⟩
  simpa [vadd_eq_add, add_comm] using
    hconv.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone hcl ht hd hx₀

/-- Membership in the asymptotic cone of a closed convex set `X` with base point `x₀ ∈ X` reduces
to ray containment `∀ t ≥ 0, x₀ + t • d ∈ X`. -/
theorem mem_asymptoticCone_iff_of_convex_isClosed {X : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ X) (hcl : IsClosed X) {x₀ d : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) :
    d ∈ asymptoticCone ℝ X ↔ ∀ t : ℝ, 0 ≤ t → x₀ + t • d ∈ X := by
  rw [Convex.asymptoticCone_eq_ray_of_isClosed hconv hcl hx₀, mem_ofPred_eq]
end Cones

/-! ### Set-Valued Semicontinuity, Closedness, and Painlevé–Kuratowski Outer Limit -/

section SetValuedTopology
variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- Sequential Painlevé–Kuratowski outer limit of a set-valued mapping at `x₀`. -/
def painleveOuterLimit (Φ : E → Set F) (x₀ : E) : Set F :=
  {y : F | ∃ (xSeq : ℕ → E) (ySeq : ℕ → F),
    Tendsto xSeq atTop (𝓝 x₀) ∧ Tendsto ySeq atTop (𝓝 y) ∧ ∀ k, ySeq k ∈ Φ (xSeq k)}
theorem painleveOuterLimit_def (Φ : E → Set F) (x₀ : E) :
    painleveOuterLimit Φ x₀ = {y : F | ∃ (xSeq : ℕ → E) (ySeq : ℕ → F),
      Tendsto xSeq atTop (𝓝 x₀) ∧ Tendsto ySeq atTop (𝓝 y) ∧ ∀ k, ySeq k ∈ Φ (xSeq k)} := by rfl
@[simp, grind =] theorem mem_painleveOuterLimit_iff {Φ : E → Set F} {x₀ : E} {y : F} :
    y ∈ painleveOuterLimit Φ x₀ ↔ ∃ (xSeq : ℕ → E) (ySeq : ℕ → F),
      Tendsto xSeq atTop (𝓝 x₀) ∧ Tendsto ySeq atTop (𝓝 y) ∧ ∀ k, ySeq k ∈ Φ (xSeq k) := by rfl

/-- Upper semicontinuity of a set-valued mapping at a point. -/
def IsSetValuedUscAt (Φ : E → Set F) (x₀ : E) : Prop := UpperHemicontinuousAt Φ x₀
theorem isSetValuedUscAt_def (Φ : E → Set F) (x₀ : E) :
    IsSetValuedUscAt Φ x₀ = UpperHemicontinuousAt Φ x₀ := by rfl
@[simp, grind =] theorem isSetValuedUscAt_iff {Φ : E → Set F} {x₀ : E} :
    IsSetValuedUscAt Φ x₀ ↔ UpperHemicontinuousAt Φ x₀ := by rfl
/-- Neighborhood characterization of `IsSetValuedUscAt Φ x₀` via open supersets of `Φ x₀`. -/
theorem isSetValuedUscAt_iff_isOpen {Φ : E → Set F} {x₀ : E} :
    IsSetValuedUscAt Φ x₀ ↔ ∀ V : Set F, IsOpen V → Φ x₀ ⊆ V → ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, Φ x ⊆ V := by
  simp_rw [isSetValuedUscAt_iff, upperHemicontinuousAt_iff_forall_isOpen,
    eventually_iff_exists_mem]

/-- Lower semicontinuity of a set-valued mapping at a point, requiring nonemptiness of `Φ x₀`. -/
def IsSetValuedLscAt (Φ : E → Set F) (x₀ : E) : Prop :=
  (Φ x₀).Nonempty ∧ LowerHemicontinuousAt Φ x₀
theorem isSetValuedLscAt_def (Φ : E → Set F) (x₀ : E) :
    IsSetValuedLscAt Φ x₀ = ((Φ x₀).Nonempty ∧ LowerHemicontinuousAt Φ x₀) := by rfl
@[simp, grind =] theorem isSetValuedLscAt_iff {Φ : E → Set F} {x₀ : E} :
    IsSetValuedLscAt Φ x₀ ↔ (Φ x₀).Nonempty ∧ LowerHemicontinuousAt Φ x₀ := by rfl
/-- Lower semicontinuity of `Φ` at `x₀` implies that `Φ x₀` is nonempty. -/
theorem IsSetValuedLscAt.nonempty {Φ : E → Set F} {x₀ : E} (h : IsSetValuedLscAt Φ x₀) :
    (Φ x₀).Nonempty := by exact h.1
/-- Open-set intersection characterization of `IsSetValuedLscAt Φ x₀`. -/
theorem isSetValuedLscAt_iff_isOpen {Φ : E → Set F} {x₀ : E} :
    IsSetValuedLscAt Φ x₀ ↔ (Φ x₀).Nonempty ∧ ∀ V : Set F, IsOpen V →
      (Φ x₀ ∩ V).Nonempty → ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, (Φ x ∩ V).Nonempty := by
  simp_rw [isSetValuedLscAt_iff, lowerHemicontinuousAt_iff, eventually_iff_exists_mem]

/-- Continuity of a set-valued mapping at a point (both upper and lower semicontinuous). -/
def IsSetValuedContinuousAt (Φ : E → Set F) (x₀ : E) : Prop :=
  IsSetValuedUscAt Φ x₀ ∧ IsSetValuedLscAt Φ x₀
theorem isSetValuedContinuousAt_def (Φ : E → Set F) (x₀ : E) :
    IsSetValuedContinuousAt Φ x₀ = (IsSetValuedUscAt Φ x₀ ∧ IsSetValuedLscAt Φ x₀) := by rfl
@[simp, grind =] theorem isSetValuedContinuousAt_iff {Φ : E → Set F} {x₀ : E} :
    IsSetValuedContinuousAt Φ x₀ ↔ IsSetValuedUscAt Φ x₀ ∧ IsSetValuedLscAt Φ x₀ := by rfl

/-- Sequential closedness of a set-valued mapping at a point. -/
def IsSetValuedClosedAt (Φ : E → Set F) (x₀ : E) : Prop :=
  ∀ (xSeq : ℕ → E) (ySeq : ℕ → F) (y₀ : F),
    Tendsto xSeq atTop (𝓝 x₀) → Tendsto ySeq atTop (𝓝 y₀) → (∀ k, ySeq k ∈ Φ (xSeq k)) → y₀ ∈ Φ x₀
theorem isSetValuedClosedAt_def (Φ : E → Set F) (x₀ : E) :
    IsSetValuedClosedAt Φ x₀ = (∀ (xSeq : ℕ → E) (ySeq : ℕ → F) (y₀ : F),
      Tendsto xSeq atTop (𝓝 x₀) → Tendsto ySeq atTop (𝓝 y₀) →
        (∀ k, ySeq k ∈ Φ (xSeq k)) → y₀ ∈ Φ x₀) := by rfl
@[simp, grind =] theorem isSetValuedClosedAt_iff {Φ : E → Set F} {x₀ : E} :
    IsSetValuedClosedAt Φ x₀ ↔ ∀ (xSeq : ℕ → E) (ySeq : ℕ → F) (y₀ : F),
      Tendsto xSeq atTop (𝓝 x₀) → Tendsto ySeq atTop (𝓝 y₀) →
        (∀ k, ySeq k ∈ Φ (xSeq k)) → y₀ ∈ Φ x₀ := by rfl

/-- Sequential closedness of `Φ` at `x₀` is equivalent to `painleveOuterLimit Φ x₀ ⊆ Φ x₀`. -/
theorem isSetValuedClosedAt_iff_painleveOuterLimit_subset {Φ : E → Set F} {x₀ : E} :
    IsSetValuedClosedAt Φ x₀ ↔ painleveOuterLimit Φ x₀ ⊆ Φ x₀ :=
  ⟨fun hcl y ⟨xSeq, ySeq, hx, hySeq, hmem⟩ ↦ hcl xSeq ySeq y hx hySeq hmem,
    fun hsub xSeq ySeq _y₀ hx hySeq hmem ↦ hsub ⟨xSeq, ySeq, hx, hySeq, hmem⟩⟩

/-- In a regular target space, upper semicontinuity at `x₀` with `Φ x₀` closed implies sequential
closedness at `x₀`. -/
theorem IsSetValuedUscAt.isSetValuedClosedAt [RegularSpace F] {Φ : E → Set F} {x₀ : E}
    (husc : IsSetValuedUscAt Φ x₀) (hcl : IsClosed (Φ x₀)) : IsSetValuedClosedAt Φ x₀ :=
  fun _ _ _ hx hy hmem ↦
    UpperHemicontinuousAt.mem_of_tendsto husc hcl hx (Frequently.of_forall hmem) hy

end SetValuedTopology

/-- Local boundedness of a set-valued mapping at a point. -/
def IsSetValuedLocallyBoundedAt {E F : Type*} [TopologicalSpace E] [Bornology F]
    (Φ : E → Set F) (x₀ : E) : Prop := ∃ U ∈ 𝓝 x₀, Bornology.IsBounded (⋃ x ∈ U, Φ x)
theorem isSetValuedLocallyBoundedAt_def {E F : Type*} [TopologicalSpace E] [Bornology F]
    (Φ : E → Set F) (x₀ : E) :
    IsSetValuedLocallyBoundedAt Φ x₀ = (∃ U ∈ 𝓝 x₀, Bornology.IsBounded (⋃ x ∈ U, Φ x)) := by rfl
@[simp, grind =] theorem isSetValuedLocallyBoundedAt_iff {E F : Type*}
    [TopologicalSpace E] [Bornology F] {Φ : E → Set F} {x₀ : E} :
    IsSetValuedLocallyBoundedAt Φ x₀ ↔ ∃ U ∈ 𝓝 x₀, Bornology.IsBounded (⋃ x ∈ U, Φ x) := by rfl

/-- A closed locally bounded set-valued mapping into a proper normed group is usc at `x₀`. -/
theorem IsSetValuedClosedAt.isSetValuedUscAt_of_locallyBounded {E F : Type*}
    [MetricSpace E] [NormedAddCommGroup F] [ProperSpace F] {Φ : E → Set F} {x₀ : E}
    (hcl : IsSetValuedClosedAt Φ x₀) (hbdd : IsSetValuedLocallyBoundedAt Φ x₀) :
    IsSetValuedUscAt Φ x₀ := by
  rcases hbdd with ⟨U, hU, hUbdd⟩; rw [isSetValuedUscAt_iff]
  refine UpperHemicontinuousAt.of_sequences (K := closure (⋃ x ∈ U, Φ x))
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hUbdd.closure).isSeqCompact ?_
    fun xSeq hx ySeq hmem y₀ hy ↦ hcl xSeq ySeq y₀ hx hy hmem
  filter_upwards [hU] with x hx; exact (subset_biUnion_of_mem hx).trans subset_closure

/-- Reciprocal set-valued mapping on `ℝ` witnessing closedness at `0` without usc. -/
noncomputable def remark28Map (x : ℝ) : Set ℝ := if x = 0 then {0} else {x⁻¹}
theorem remark28Map_def : remark28Map = fun x : ℝ ↦ if x = 0 then {0} else {x⁻¹} := by rfl
@[simp, grind =] theorem remark28Map_apply (x : ℝ) :
    remark28Map x = if x = 0 then {0} else {x⁻¹} := by rfl

/-- The reciprocal mapping `remark28Map` is sequentially closed at `0`. -/
theorem isSetValuedClosedAt_remark28Map_zero : IsSetValuedClosedAt remark28Map 0 := by
  intro xSeq ySeq y₀ hx hy hmem
  by_cases hfreq : ∃ᶠ k in atTop, xSeq k = 0
  · have hy_zero : ∃ᶠ k in atTop, ySeq k = 0 :=
      hfreq.mono fun k hk ↦ by simpa [remark28Map, hk] using hmem k
    simp [tendsto_nhds_unique_of_frequently_eq hy tendsto_const_nhds hy_zero]
  · rw [not_frequently] at hfreq
    have hprod_one : ∀ᶠ k in atTop, xSeq k * ySeq k = 1 := by
      filter_upwards [hfreq] with k hk
      have hyk : ySeq k = (xSeq k)⁻¹ := by simpa [remark28Map, hk] using hmem k
      rw [hyk, mul_inv_cancel₀ hk]
    have hlim1 : Tendsto (fun k ↦ xSeq k * ySeq k) atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr' (hprod_one.mono fun _ h ↦ h.symm)
    have hlim0 : Tendsto (fun k ↦ xSeq k * ySeq k) atTop (𝓝 (0 : ℝ)) := by simpa using hx.mul hy
    exact False.elim (one_ne_zero (tendsto_nhds_unique hlim1 hlim0))

/-- The reciprocal mapping `remark28Map` is not locally bounded at `0`. -/
theorem not_isSetValuedLocallyBoundedAt_remark28Map_zero :
    ¬ IsSetValuedLocallyBoundedAt remark28Map 0 := by
  rintro ⟨U, hU, hbdd⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ, hball⟩
  rcases Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hbdd with ⟨M, hM⟩
  let B : ℝ := max M 0 + 2
  have hB_pos : 0 < B := by positivity
  let x : ℝ := min (δ / 2) B⁻¹
  have hx_pos : 0 < x := lt_min (half_pos hδ) (inv_pos.mpr hB_pos)
  have hxU : x ∈ U := hball <| by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hx_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hy_mem : x⁻¹ ∈ ⋃ z ∈ U, remark28Map z := mem_biUnion hxU (by simp [hx_pos.ne'])
  have hle : |x⁻¹| ≤ M := by simpa using hM hy_mem
  have hge : B ≤ x⁻¹ := by rw [← inv_inv B]; exact inv_anti₀ hx_pos (min_le_right _ _)
  rw [abs_of_pos (inv_pos.mpr hx_pos)] at hle; linarith [le_max_left M 0]

/-- The reciprocal mapping `remark28Map` is not upper semicontinuous at `0`. -/
theorem not_isSetValuedUscAt_remark28Map_zero : ¬ IsSetValuedUscAt remark28Map 0 := by
  rw [isSetValuedUscAt_iff_isOpen]; push Not
  refine ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo, by simp, fun U hU ↦ ?_⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ, hball⟩
  let x : ℝ := min (δ / 2) (1 / 2)
  have hx_pos : 0 < x := lt_min (half_pos hδ) (by norm_num)
  have hxU : x ∈ U := hball <| by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hx_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  refine ⟨x, hxU, fun hsub ↦ ?_⟩
  have hmem : x⁻¹ ∈ Set.Ioo (-1 : ℝ) 1 := hsub (by simp [hx_pos.ne'])
  have hge : (2 : ℝ) ≤ x⁻¹ := by
    have h := inv_anti₀ hx_pos (min_le_right _ _); norm_num at h; exact h
  linarith [hmem.2]

/-! ### Nonnegative Orthant, Linear Perturbations, and Vector Generalized Convexity -/

/-- The nonnegative orthant in `EuclideanSpace ℝ (Fin m)`. -/
def nonnegOrthant (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) := {y | ∀ i, 0 ≤ y i}
theorem nonnegOrthant_def (m : ℕ) :
    nonnegOrthant m = {y : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ y i} := by rfl
@[simp, grind =] theorem mem_nonnegOrthant_iff {m : ℕ} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ nonnegOrthant m ↔ ∀ i, 0 ≤ y i := by rfl

/-- The topological interior of the nonnegative orthant consists strictly of positive vectors. -/
theorem mem_interior_nonnegOrthant_iff {m : ℕ} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ interior (nonnegOrthant m) ↔ ∀ i, 0 < y i := by
  constructor
  · intro hy i
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy) with ⟨ε, hε, hball⟩
    let z : EuclideanSpace ℝ (Fin m) := y - (ε / 2) • PiLp.single 2 i (1 : ℝ)
    have hz_ball : z ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, dist_eq_norm,
        show z - y = -((ε / 2) • PiLp.single 2 i (1 : ℝ)) by simp [z], norm_neg, norm_smul,
        PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have hz_nonneg : 0 ≤ z i := (hball hz_ball) i
    simp only [z, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul,
      mul_one] at hz_nonneg
    linarith
  · intro hy
    let U : Set (EuclideanSpace ℝ (Fin m)) :=
      ⋂ i : Fin m, (fun z : EuclideanSpace ℝ (Fin m) ↦ z i) ⁻¹' Ioi 0
    have hU_open : IsOpen U :=
      isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ i)
    have hU_sub : U ⊆ nonnegOrthant m := fun _ hz i ↦ le_of_lt (mem_iInter.mp hz i)
    exact interior_maximal hU_sub hU_open (mem_iInter.mpr hy)

section VectorConvexity
variable {n m : ℕ}

/-- Vector sublevel set `{x | ∀ i, f x i ≤ y i}` of a vector-valued objective at level `y`. -/
def vectorSublevelSet (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, f x i ≤ y i}
theorem vectorSublevelSet_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) : vectorSublevelSet f y = {x | ∀ i, f x i ≤ y i} := by rfl
@[simp, grind =] theorem mem_vectorSublevelSet_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {y : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ vectorSublevelSet f y ↔ ∀ i, f x i ≤ y i := by rfl

/-- Coordinatewise inner-product linear perturbation term `i ↦ ⟪u i, x⟫`. -/
noncomputable def linearPerturbTerm (u : Fin m → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ inner ℝ (u i) x)
theorem linearPerturbTerm_def :
    linearPerturbTerm (n := n) (m := m) = fun u x ↦ WithLp.toLp 2 (fun i ↦ inner ℝ (u i) x) := by
  rfl
@[simp, grind =] theorem linearPerturbTerm_apply (u : Fin m → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : linearPerturbTerm u x i = inner ℝ (u i) x := by
  rfl

/-- Linearly perturbed vector objective `f(x) - ⟪u, x⟫`. -/
noncomputable def perturbedObj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (u : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) := f x - linearPerturbTerm u x
theorem perturbedObj_def :
    perturbedObj (n := n) (m := m) = fun f u x ↦ f x - linearPerturbTerm u x := by rfl
@[simp, grind =] theorem perturbedObj_apply
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (u : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    perturbedObj f u x i = f x i - inner ℝ (u i) x := by rfl
@[simp] theorem perturbedObj_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    perturbedObj f 0 = f := by ext x i; simp

/-- Componentwise convexity of a vector-valued mapping with respect to the nonnegative orthant. -/
def IsOrthantConvex (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin n), ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    a • f x + b • f y - f (a • x + b • y) ∈ nonnegOrthant m
theorem isOrthantConvex_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsOrthantConvex f = (∀ x y : EuclideanSpace ℝ (Fin n), ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • f x + b • f y - f (a • x + b • y) ∈ nonnegOrthant m) := by rfl
@[simp, grind =] theorem isOrthantConvex_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    IsOrthantConvex f ↔ ∀ x y : EuclideanSpace ℝ (Fin n), ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • f x + b • f y - f (a • x + b • y) ∈ nonnegOrthant m := by rfl

/-- Orthant quasiconvexity via convexity of all vector sublevel sets. -/
def IsOrthantQuasiconvex (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ y : EuclideanSpace ℝ (Fin m), Convex ℝ (vectorSublevelSet f y)
theorem isOrthantQuasiconvex_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsOrthantQuasiconvex f =
      ∀ y : EuclideanSpace ℝ (Fin m), Convex ℝ (vectorSublevelSet f y) := by rfl
@[simp, grind =] theorem isOrthantQuasiconvex_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    IsOrthantQuasiconvex f ↔
      ∀ y : EuclideanSpace ℝ (Fin m), Convex ℝ (vectorSublevelSet f y) := by rfl

/-- Robust orthant quasiconvexity of modulus `α` under linear perturbations of norm `< α`. -/
def IsOrthantRobustlyQuasiconvex (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ u : Fin m → EuclideanSpace ℝ (Fin n), ‖u‖ < α →
    IsOrthantQuasiconvex (fun x ↦ f x + linearPerturbTerm u x)
theorem isOrthantRobustlyQuasiconvex_def (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsOrthantRobustlyQuasiconvex α f = (∀ u : Fin m → EuclideanSpace ℝ (Fin n), ‖u‖ < α →
      IsOrthantQuasiconvex (fun x ↦ f x + linearPerturbTerm u x)) := by rfl
@[simp, grind =] theorem isOrthantRobustlyQuasiconvex_iff {α : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    IsOrthantRobustlyQuasiconvex α f ↔ ∀ u : Fin m → EuclideanSpace ℝ (Fin n), ‖u‖ < α →
      IsOrthantQuasiconvex (fun x ↦ f x + linearPerturbTerm u x) := by rfl

section VectorConvexityTheorems
variable {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- Orthant convexity of `f` is equivalent to componentwise convexity on `Set.univ`. -/
theorem isOrthantConvex_iff_forall_convexOn :
    IsOrthantConvex f ↔ ∀ i, ConvexOn ℝ Set.univ (fun x ↦ f x i) := by
  constructor
  · intro hf i; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := (hf x y a b ha hb hab) i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sub_nonneg] at h
    exact h
  · intro hf x y a b ha hb hab i
    have h := (hf i).2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sub_nonneg]; exact h

/-- Orthant quasiconvexity of `f` is equivalent to componentwise quasiconvexity on `Set.univ`. -/
theorem isOrthantQuasiconvex_iff_forall_quasiconvexOn :
    IsOrthantQuasiconvex f ↔ ∀ i, QuasiconvexOn ℝ Set.univ (fun x ↦ f x i) := by
  constructor
  · intro hf i r
    rw [show {x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) | f x i ≤ r} = {x | f x i ≤ r} by
      simp]
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    let y : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun j ↦ if j = i then r else max (f x₁ j) (f x₂ j))
    have hx₁y : x₁ ∈ vectorSublevelSet f y := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [y] using hx₁
      · simp [y, hj]
    have hx₂y : x₂ ∈ vectorSublevelSet f y := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [y] using hx₂
      · simp [y, hj]
    simpa [y] using hf y hx₁y hx₂y ha hb hab i
  · intro hf y
    have heq : vectorSublevelSet f y =
        ⋂ i : Fin m, {x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) | f x i ≤ y i} := by
      ext x; simp
    rw [heq]; exact convex_iInter fun i ↦ hf i (y i)

/-- Every orthant-convex vector mapping is orthant-quasiconvex. -/
theorem IsOrthantConvex.isOrthantQuasiconvex (hf : IsOrthantConvex f) : IsOrthantQuasiconvex f :=
  isOrthantQuasiconvex_iff_forall_quasiconvexOn.mpr fun i ↦
    (isOrthantConvex_iff_forall_convexOn.mp hf i).quasiconvexOn

/-- Robust orthant quasiconvexity of modulus `α` is equivalent to componentwise quasiconvexity of
all linear tilts of norm `< α`. -/
theorem isOrthantRobustlyQuasiconvex_iff_forall_quasiconvexOn {α : ℝ} :
    IsOrthantRobustlyQuasiconvex α f ↔ ∀ i : Fin m,
      ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) α,
        QuasiconvexOn ℝ Set.univ (fun x ↦ f x i + inner ℝ v x) := by
  constructor
  · intro hf i v hv
    have hv_norm : ‖v‖ < α := by simpa using hv
    let u : Fin m → EuclideanSpace ℝ (Fin n) := fun _ ↦ v
    have hu_norm : ‖u‖ < α :=
      (pi_norm_lt_iff (lt_of_le_of_lt (norm_nonneg v) hv_norm)).mpr fun _ ↦ hv_norm
    simpa [u] using isOrthantQuasiconvex_iff_forall_quasiconvexOn.mp (hf u hu_norm) i
  · intro hf u hu; refine isOrthantQuasiconvex_iff_forall_quasiconvexOn.mpr fun i ↦ ?_
    have hui : u i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) α := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt (norm_le_pi_norm u i) hu
    simpa using hf i (u i) hui

/-- Under `IsOrthantRobustlyQuasiconvex α f`, every linear perturbation `perturbedObj f u` with
`‖u‖ < α` is orthant-quasiconvex. -/
theorem IsOrthantRobustlyQuasiconvex.perturbedObj {α : ℝ} (hf : IsOrthantRobustlyQuasiconvex α f)
    {u : Fin m → EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ < α) :
    IsOrthantQuasiconvex (Papers.arxiv_2502_17974.perturbedObj f u) := by
  have h := hf (-u) (by simpa using hu)
  have heq : (fun x ↦ f x + linearPerturbTerm (-u) x) =
      Papers.arxiv_2502_17974.perturbedObj f u := by
    ext x i; simp [perturbedObj_apply, inner_neg_left, sub_eq_add_neg]
  rwa [heq] at h

/-- Robust orthant quasiconvexity of positive modulus `α > 0` implies orthant quasiconvexity. -/
theorem IsOrthantRobustlyQuasiconvex.isOrthantQuasiconvex {α : ℝ}
    (hf : IsOrthantRobustlyQuasiconvex α f) (hα : 0 < α) : IsOrthantQuasiconvex f := by
  simpa using hf.perturbedObj (u := 0) (by simpa using hα)

/-- Every orthant-convex vector mapping is `α`-robustly orthant-quasiconvex for every `α`. -/
theorem IsOrthantConvex.isOrthantRobustlyQuasiconvex (α : ℝ) (hf : IsOrthantConvex f) :
    IsOrthantRobustlyQuasiconvex α f :=
  isOrthantRobustlyQuasiconvex_iff_forall_quasiconvexOn.mpr fun i v _ ↦
    ((isOrthantConvex_iff_forall_convexOn.mp hf i).add
      ((innerSL ℝ v).toLinearMap.convexOn convex_univ)).quasiconvexOn
end VectorConvexityTheorems
end VectorConvexity

/-! ### Simplices, Scalarization, Pareto Solution Sets, and Achievement Function -/

/-- The unit simplex in `Fin m → ℝ`. -/
def unitSimplex (m : ℕ) : Set (Fin m → ℝ) := Multiobjective.stdSimplexSet m
theorem unitSimplex_def (m : ℕ) : unitSimplex m = Multiobjective.stdSimplexSet m := by rfl
@[simp, grind =] theorem mem_unitSimplex_iff {m : ℕ} {lam : Fin m → ℝ} :
    lam ∈ unitSimplex m ↔ (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 := by
  exact Multiobjective.mem_stdSimplexSet_iff
/-- For `m ≠ 0`, `unitSimplex m` is nonempty. -/
theorem unitSimplex_nonempty (m : ℕ) [NeZero m] : (unitSimplex m).Nonempty := by
  exact Multiobjective.stdSimplexSet_nonempty_iff.mpr (NeZero.pos m)
/-- Every weight vector `lam ∈ unitSimplex m` has at least one strictly positive coordinate. -/
theorem exists_pos_of_mem_unitSimplex {m : ℕ} {lam : Fin m → ℝ} (hlam : lam ∈ unitSimplex m) :
    ∃ i, 0 < lam i := by
  by_contra! hle
  linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hle i,
    (mem_unitSimplex_iff.mp hlam).2]

/-- The open (strictly positive) unit simplex in `Fin m → ℝ`. -/
def openUnitSimplex (m : ℕ) : Set (Fin m → ℝ) := {lam | (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1}
theorem openUnitSimplex_def (m : ℕ) :
    openUnitSimplex m = {lam | (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1} := by rfl
@[simp, grind =] theorem mem_openUnitSimplex_iff {m : ℕ} {lam : Fin m → ℝ} :
    lam ∈ openUnitSimplex m ↔ (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1 := by rfl
/-- For `m ≠ 0`, `openUnitSimplex m` is nonempty (witnessed by uniform weights `m⁻¹`). -/
theorem openUnitSimplex_nonempty (m : ℕ) [NeZero m] : (openUnitSimplex m).Nonempty := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  exact ⟨fun _ ↦ (m : ℝ)⁻¹, fun _ ↦ inv_pos.mpr hm, by simp [hm.ne']⟩

section ParetoAndAchievement
variable {n m : ℕ}

/-- Linearly scalarized objective `x ↦ ⟪λ, f(x)⟫ = ∑ i, λ_i * f_i(x)`. -/
def scalarizedObj (lam : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := Multiobjective.weightedObj lam (fun z i ↦ f z i) x
theorem scalarizedObj_def :
    scalarizedObj (n := n) (m := m) =
      fun lam f x ↦ Multiobjective.weightedObj lam (fun z i ↦ f z i) x := by rfl
@[simp, grind =] theorem scalarizedObj_apply (lam : Fin m → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    scalarizedObj lam f x = ∑ i, lam i * f x i := by
  exact Multiobjective.weightedObj_apply lam (fun z i ↦ f z i) x
/-- Euclidean inner-product representation of the scalarized objective `scalarizedObj lam f x`. -/
theorem scalarizedObj_eq_inner (lam : Fin m → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    scalarizedObj lam f x = inner ℝ (WithLp.toLp 2 lam) (f x) := by
  rw [scalarizedObj_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- Solution set `S(λ)` of the scalarized minimization problem on `X`. -/
def scalarizedSolSet (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x ∈ X | IsMinOn (scalarizedObj lam f) X x}
theorem scalarizedSolSet_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam : Fin m → ℝ) :
    scalarizedSolSet X f lam = {x ∈ X | IsMinOn (scalarizedObj lam f) X x} := by rfl

/-- Weak Pareto solution set of minimizing `f` over `X` relative to the nonnegative orthant. -/
def weakParetoSolSet (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) := Multiobjective.weakParetoSet X (fun x i ↦ f x i)
theorem weakParetoSolSet_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    weakParetoSolSet X f = Multiobjective.weakParetoSet X (fun x i ↦ f x i) := by rfl
/-- Every weak Pareto solution of minimizing `f` over `X` belongs to `X`. -/
theorem weakParetoSolSet_subset (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : weakParetoSolSet X f ⊆ X := by
  exact Multiobjective.weakParetoSet_subset X (fun x i ↦ f x i)

/-- Pareto solution set of minimizing `f` over `X` relative to the nonnegative orthant. -/
def paretoSolSet (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) := Multiobjective.paretoSet X (fun x i ↦ f x i)
theorem paretoSolSet_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    paretoSolSet X f = Multiobjective.paretoSet X (fun x i ↦ f x i) := by rfl

/-- Weak Pareto solution mapping `u ↦ Sol^w(u)` under linear perturbation `u`. -/
noncomputable def perturbedWeakParetoSolSet (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (u : Fin m → EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  weakParetoSolSet X (perturbedObj f u)
theorem perturbedWeakParetoSolSet_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (u : Fin m → EuclideanSpace ℝ (Fin n)) :
    perturbedWeakParetoSolSet X f u = weakParetoSolSet X (perturbedObj f u) := by rfl
@[simp] theorem perturbedWeakParetoSolSet_zero (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    perturbedWeakParetoSolSet X f 0 = weakParetoSolSet X f := by simp [perturbedWeakParetoSolSet]

/-- When `m ≠ 0`, every Pareto solution is also a weak Pareto solution. -/
theorem paretoSolSet_subset_weakParetoSolSet [NeZero m] (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    paretoSolSet X f ⊆ weakParetoSolSet X f := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  exact Multiobjective.paretoSet_subset_weakParetoSet X (fun x i ↦ f x i)
/-- Every minimizer of a simplex-weighted scalarization `scalarizedObj lam f`
(`lam ∈ unitSimplex m`) belongs to `weakParetoSolSet X f`. -/
theorem iUnion_scalarizedSolSet_subset_weakParetoSolSet (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    (⋃ lam ∈ unitSimplex m, scalarizedSolSet X f lam) ⊆ weakParetoSolSet X f := fun _ hx ↦ by
  rcases mem_iUnion₂.mp hx with ⟨lam, hlam, hxS⟩
  exact Multiobjective.mem_weakParetoSet_iff.mpr <|
    Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj hxS.1
      (mem_unitSimplex_iff.mp hlam).1 (exists_pos_of_mem_unitSimplex hlam) hxS.2
/-- Every minimizer of a strictly positive simplex scalarization `scalarizedObj lam f`
(`lam ∈ openUnitSimplex m`) belongs to `paretoSolSet X f`. -/
theorem iUnion_openUnitSimplex_scalarizedSolSet_subset_paretoSolSet
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    (⋃ lam ∈ openUnitSimplex m, scalarizedSolSet X f lam) ⊆ paretoSolSet X f := fun _ hx ↦ by
  rcases mem_iUnion₂.mp hx with ⟨lam, hlam, hxS⟩
  rw [paretoSolSet_def, Multiobjective.paretoSet_def]
  exact Multiobjective.isEfficient_of_isMinOn_weightedObj hxS.1 hlam.1 hxS.2

/-- Boundedness from below of a vector objective on `X` relative to the nonnegative orthant. -/
def IsBoundedBelowOn (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ a : EuclideanSpace ℝ (Fin m), f '' X ⊆ {a} + nonnegOrthant m
theorem isBoundedBelowOn_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsBoundedBelowOn X f = (∃ a : EuclideanSpace ℝ (Fin m), f '' X ⊆ {a} + nonnegOrthant m) := by
  rfl

/-- Achievement function `ψ(x) = sup_{y ∈ X} min_{i} (f_i(x) - f_i(y))` of a vector problem. -/
noncomputable def achievementFun [NeZero m] (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun y ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f x i - f y i)) '' X)
theorem achievementFun_def [NeZero m] :
    achievementFun (n := n) (m := m) = fun X f x ↦
      sSup ((fun y ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f x i - f y i)) '' X) := by
  rfl
@[simp, grind =] theorem achievementFun_apply [NeZero m] (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    achievementFun X f x =
      sSup ((fun y ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f x i - f y i)) '' X) := by
  rfl

section ParetoAndAchievementTheorems
variable {X : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

@[simp, grind =] theorem mem_scalarizedSolSet_iff {lam : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ scalarizedSolSet X f lam ↔ x ∈ X ∧ IsMinOn (scalarizedObj lam f) X x := by rfl
@[simp, grind =] theorem mem_weakParetoSolSet_iff {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ weakParetoSolSet X f ↔ Multiobjective.IsWeaklyEfficient X (fun x i ↦ f x i) x₀ := by
  exact Multiobjective.mem_weakParetoSet_iff
/-- Pointwise non-domination characterization of `x₀ ∈ weakParetoSolSet X f` via existence of a
coordinate `i` with `f x₀ i ≤ f x i`. -/
theorem mem_weakParetoSolSet_iff_exists_le {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ weakParetoSolSet X f ↔ x₀ ∈ X ∧ ∀ x ∈ X, ∃ i, f x₀ i ≤ f x i := by
  rw [mem_weakParetoSolSet_iff, Multiobjective.isWeaklyEfficient_iff_exists_le]
/-- Absence-of-strict-domination characterization of `x₀ ∈ weakParetoSolSet X f`. -/
theorem mem_weakParetoSolSet_iff_forall_not_lt {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ weakParetoSolSet X f ↔ x₀ ∈ X ∧ ∀ x ∈ X, ¬ ∀ i, f x i < f x₀ i := by
  rw [mem_weakParetoSolSet_iff, Multiobjective.isWeaklyEfficient_def]
  simp [Multiobjective.stronglyDominates_iff]
@[simp, grind =] theorem mem_paretoSolSet_iff {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ paretoSolSet X f ↔ Multiobjective.IsEfficient X (fun x i ↦ f x i) x₀ := by
  rw [paretoSolSet_def, Multiobjective.paretoSet_def]; rfl
@[simp, grind =] theorem mem_perturbedWeakParetoSolSet_iff
    {u : Fin m → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ perturbedWeakParetoSolSet X f u ↔ x ∈ weakParetoSolSet X (perturbedObj f u) := by rfl

/-- Open-orthant cone-disjointness characterization of `x₀ ∈ weakParetoSolSet X f`. -/
theorem mem_weakParetoSolSet_iff_cone {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ weakParetoSolSet X f ↔
      x₀ ∈ X ∧ (f '' X) ∩ ({f x₀} - interior (nonnegOrthant m)) = ∅ := by
  rw [mem_weakParetoSolSet_iff_forall_not_lt]
  refine and_congr_right fun _ ↦ ?_; rw [Set.eq_empty_iff_forall_notMem]; constructor
  · rintro h _ ⟨⟨x, hx, rfl⟩, hcone⟩
    rcases Set.mem_sub.mp hcone with ⟨w, hw, v, hv, hwv⟩
    rw [mem_singleton_iff.mp hw] at hwv
    exact h x hx fun i ↦ by
      have heqi : f x₀ i - v i = f x i := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z i) hwv
      linarith [mem_interior_nonnegOrthant_iff.mp hv i]
  · intro h x hx hlt
    refine h (f x) ⟨⟨x, hx, rfl⟩, Set.mem_sub.mpr ⟨f x₀, rfl, f x₀ - f x, ?_, sub_sub_cancel _ _⟩⟩
    refine mem_interior_nonnegOrthant_iff.mpr fun i ↦ ?_
    simp only [PiLp.sub_apply]; linarith [hlt i]

/-- Punctured-orthant cone-disjointness characterization of `x₀ ∈ paretoSolSet X f`. -/
theorem mem_paretoSolSet_iff_cone {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ paretoSolSet X f ↔
      x₀ ∈ X ∧ (f '' X) ∩ ({f x₀} - (nonnegOrthant m \ {0})) = ∅ := by
  rw [mem_paretoSolSet_iff, Multiobjective.isEfficient_iff_eq_of_le]
  refine and_congr_right fun _ ↦ ?_; rw [Set.eq_empty_iff_forall_notMem]; constructor
  · rintro h _ ⟨⟨x, hx, rfl⟩, hcone⟩
    rcases Set.mem_sub.mp hcone with ⟨w, hw, v, ⟨hv_nn, hv_ne⟩, hwv⟩
    rw [mem_singleton_iff.mp hw] at hwv
    have hle : (fun i ↦ f x i) ≤ (fun i ↦ f x₀ i) := fun i ↦ by
      have heqi : f x₀ i - v i = f x i := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z i) hwv
      linarith [hv_nn i]
    have heq_fn := h x hx hle
    apply hv_ne; rw [mem_singleton_iff]; ext i; simp only [PiLp.zero_apply]
    have heqi : f x₀ i - v i = f x i := by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z i) hwv
    linarith [congrFun heq_fn i]
  · intro h x hx hle; by_contra hne
    refine h (f x) ⟨⟨x, hx, rfl⟩, Set.mem_sub.mpr ⟨f x₀, rfl, f x₀ - f x, ⟨?_, ?_⟩,
      sub_sub_cancel _ _⟩⟩
    · intro i; simp only [PiLp.sub_apply, sub_nonneg]; exact hle i
    · rw [mem_singleton_iff, sub_eq_zero]; intro heq
      exact hne (funext fun i ↦ congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z i) heq.symm)

/-- Closedness of `weakParetoSolSet X f` when `X` is closed and `f` has lower semicontinuous
coordinates. -/
theorem isClosed_weakParetoSolSet (hX : IsClosed X)
    (hf : ∀ i, LowerSemicontinuous (fun x ↦ f x i)) : IsClosed (weakParetoSolSet X f) := by
  have heq : weakParetoSolSet X f = X ∩ ⋂ y ∈ X, ⋃ i : Fin m, {x | f x i ≤ f y i} := by
    ext x
    simp only [mem_weakParetoSolSet_iff_exists_le, mem_inter_iff, mem_iInter, mem_iUnion,
      mem_ofPred_eq]
  rw [heq]; exact hX.inter <| isClosed_biInter fun y _ ↦
    isClosed_iUnion_of_finite fun i ↦ (hf i).isClosed_preimage (f y i)

@[simp, grind =] theorem isBoundedBelowOn_iff_exists_forall_le :
    IsBoundedBelowOn X f ↔ ∃ a : EuclideanSpace ℝ (Fin m), ∀ x ∈ X, ∀ i, a i ≤ f x i := by
  rw [isBoundedBelowOn_def]; constructor
  · rintro ⟨a, ha⟩; refine ⟨a, fun x hx i ↦ ?_⟩
    rcases Set.mem_add.mp (ha ⟨x, hx, rfl⟩) with ⟨w, hw, v, hv, hwv⟩
    rw [mem_singleton_iff.mp hw] at hwv
    have heqi : a i + v i = f x i := by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z i) hwv
    linarith [hv i]
  · rintro ⟨a, ha⟩; refine ⟨a, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    refine Set.mem_add.mpr ⟨a, rfl, f x - a, fun i ↦ ?_, add_sub_cancel _ _⟩
    simp only [PiLp.sub_apply, sub_nonneg]; exact ha x hx i

/-- When `f` is bounded from below on `X`, the difference-infimum set defining `achievementFun` is
bounded above. -/
theorem bddAbove_achievementFun_image [NeZero m] (hB : IsBoundedBelowOn X f)
    (x : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun y ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f x i - f y i)) '' X) := by
  rcases isBoundedBelowOn_iff_exists_forall_le.mp hB with ⟨a, ha⟩
  refine ⟨f x (0 : Fin m) - a (0 : Fin m), ?_⟩; rintro _ ⟨y, hy, rfl⟩
  linarith [Finset.inf'_le (fun i ↦ f x i - f y i) (Finset.mem_univ (0 : Fin m)),
    ha y hy (0 : Fin m)]
/-- Nonnegativity of `achievementFun X f x` at every feasible point `x ∈ X` when `f` is bounded
from below on `X`. -/
theorem achievementFun_nonneg_of_mem [NeZero m] (hB : IsBoundedBelowOn X f)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) : 0 ≤ achievementFun X f x := by
  have h0 : (0 : ℝ) = Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ f x i - f x i) := by
    simp
  rw [h0, achievementFun_apply]
  exact le_csSup (bddAbove_achievementFun_image hB x) (mem_image_of_mem _ hx)

/-- Zero-set characterization `weakParetoSolSet X f = {x ∈ X | achievementFun X f x = 0}` under
boundedness from below. -/
theorem weakParetoSolSet_eq_setOf_achievementFun_eq_zero [NeZero m] (hB : IsBoundedBelowOn X f) :
    weakParetoSolSet X f = {x ∈ X | achievementFun X f x = 0} := by
  ext x; constructor
  · intro hxW; have hxX : x ∈ X := weakParetoSolSet_subset X f hxW
    refine ⟨hxX, le_antisymm ?_ (achievementFun_nonneg_of_mem hB hxX)⟩
    rw [achievementFun_apply]; refine csSup_le (Nonempty.image _ ⟨x, hxX⟩) ?_; rintro _ ⟨y, hy, rfl⟩
    rcases (mem_weakParetoSolSet_iff_exists_le.mp hxW).2 y hy with ⟨i, hi⟩
    exact le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (sub_nonpos.mpr hi)
  · rintro ⟨hxX, hzero⟩
    refine mem_weakParetoSolSet_iff_forall_not_lt.mpr ⟨hxX, fun y hy hlt ↦ ?_⟩
    have hpos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f x i - f y i) :=
      (Finset.lt_inf'_iff _).mpr fun i _ ↦ sub_pos.mpr (hlt i)
    have hle := le_csSup (bddAbove_achievementFun_image hB x) (mem_image_of_mem
      (fun y ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f x i - f y i)) hy)
    linarith [achievementFun_apply X f x]
/-- The achievement function vanishes at every weak Pareto solution when `f` is bounded below. -/
theorem achievementFun_eq_zero_of_mem_weakParetoSolSet [NeZero m] (hB : IsBoundedBelowOn X f)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ weakParetoSolSet X f) :
    achievementFun X f x = 0 := by
  rw [weakParetoSolSet_eq_setOf_achievementFun_eq_zero hB] at hx; exact hx.2

/-- Upper bound `achievementFun X f x ≤ infDist (f x) (f '' weakParetoSolSet X f)` when `f` is
bounded below and `weakParetoSolSet X f` is nonempty. -/
theorem achievementFun_le_infDist_image_weakParetoSolSet [NeZero m] (hB : IsBoundedBelowOn X f)
    (hSol : (weakParetoSolSet X f).Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    achievementFun X f x ≤ Metric.infDist (f x) (f '' weakParetoSolSet X f) := by
  rw [Metric.le_infDist (hSol.image f)]; rintro _ ⟨xBar, hxBar, rfl⟩
  have hXne : X.Nonempty := ⟨xBar, weakParetoSolSet_subset X f hxBar⟩
  have hxBar_zero := achievementFun_eq_zero_of_mem_weakParetoSolSet hB hxBar
  rw [achievementFun_apply]; refine csSup_le (hXne.image _) ?_; rintro _ ⟨y, hy, rfl⟩
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ f xBar i - f y i)
  have hstep1 := Finset.inf'_le (fun i ↦ f x i - f y i) (Finset.mem_univ i₀)
  have hcoord : f x i₀ - f xBar i₀ ≤ ‖f x - f xBar‖ :=
    (show f x i₀ - f xBar i₀ ≤ ‖(f x - f xBar) i₀‖ by
      simp only [PiLp.sub_apply, Real.norm_eq_abs]; exact le_abs_self _).trans
      (PiLp.norm_apply_le (f x - f xBar) i₀)
  have hbar_le : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f xBar i - f y i) ≤
      achievementFun X f xBar :=
    le_csSup (bddAbove_achievementFun_image hB xBar) (mem_image_of_mem _ hy)
  rw [hxBar_zero] at hbar_le; rw [dist_eq_norm]; linarith
/-- For a nonempty compact weak Pareto set, `(1 / 2) * infDist x (weakParetoSolSet X f) ≤ ‖x‖` for
all sufficiently large `‖x‖`. -/
theorem exists_pos_half_infDist_weakParetoSolSet_le_norm (hSol : (weakParetoSolSet X f).Nonempty)
    (hComp : IsCompact (weakParetoSolSet X f)) :
    ∃ R > 0, ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ →
      (1 / 2 : ℝ) * Metric.infDist x (weakParetoSolSet X f) ≤ ‖x‖ := by
  rcases Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n)) |>.mp
    hComp.isBounded with ⟨M, hM⟩
  rcases hSol with ⟨xBar, hxBar⟩
  let R : ℝ := max M 1
  have hxBar_le : ‖xBar‖ ≤ R := le_trans (by simpa using hM hxBar) (le_max_left M 1)
  refine ⟨R, lt_of_lt_of_le one_pos (le_max_right M 1), fun x hx ↦ ?_⟩
  have hdist : Metric.infDist x (weakParetoSolSet X f) ≤ dist x xBar :=
    Metric.infDist_le_dist_of_mem hxBar
  have htri : dist x xBar ≤ ‖x‖ + ‖xBar‖ := by rw [dist_eq_norm]; exact norm_sub_le x xBar
  linarith

end ParetoAndAchievementTheorems
end ParetoAndAchievement

end Papers.arxiv_2502_17974
