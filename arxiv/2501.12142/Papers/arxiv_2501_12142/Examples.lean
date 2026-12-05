module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxing Du, Xifeng Su, "Anti-integrable
   limits for generalized Frenkel-Kontorova models on almost-periodic media", arXiv:2501.12142v1,
   https://arxiv.org/abs/2501.12142. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_12142/README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2501_12142.AubryCriterion

import PaperLib.Analysis.BrouwerDegree.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Examples of the Aubry Criterion

Formalizes Section 4 ("Examples of Aubry criterion") of Jianxing Du and Xifeng Su,
*Anti-integrable limits for generalized Frenkel-Kontorova models on almost-periodic media*
(`arXiv:2501.12142v1`), under standard Lean axioms:

1. **Periodic potentials (Section 4.1)**: period sets `periodSet`, full-rank lattices `IsLattice`,
   non-degenerate critical points `IsNonDegenerateCriticalPoint`, and `periodic_aubry` showing
   that the gradient of a $C^2$ periodic function with a non-degenerate critical point satisfies
   the Aubry criterion.
2. **Pattern-equivariant potentials (Section 4.2)**: clusters `IsCluster`, cluster translation
   equivalence `AreClustersEquivalent`, finite local complexity `HasFiniteLocalComplexity`,
   cluster repetitivity `IsClusterRepetitive`, ball-patch repetitivity `IsBallPatchRepetitive`,
   pattern equivariance `IsPatternEquivariant`, the repaired theorem `patternEquivariant_aubry`,
   and the explicit one-dimensional counterexample `erratum_clusterRepetitive_counterexample` to
   the literal cluster-repetitive formulation.
3. **Almost-periodic potentials (Section 4.3)**: relative density `IsRelativelyDense`,
   $C^2$ uniform almost-periodicity `IsC2AlmostPeriodic`, and `almostPeriodic_aubry` proved via
   Brouwer degree persistence of non-degenerate zeros under small $C^2$ perturbations.

## Main declarations

* `Papers.arxiv_2501_12142.periodSet`, `Papers.arxiv_2501_12142.IsLattice`,
  `Papers.arxiv_2501_12142.IsNonDegenerateCriticalPoint`,
  `Papers.arxiv_2501_12142.periodic_aubry`
* `Papers.arxiv_2501_12142.IsCluster`, `Papers.arxiv_2501_12142.AreClustersEquivalent`,
  `Papers.arxiv_2501_12142.HasFiniteLocalComplexity`,
  `Papers.arxiv_2501_12142.IsClusterRepetitive`,
  `Papers.arxiv_2501_12142.IsBallPatchRepetitive`,
  `Papers.arxiv_2501_12142.IsPatternEquivariant`,
  `Papers.arxiv_2501_12142.patternEquivariant_aubry`
* `Papers.arxiv_2501_12142.puncturedHalfIntLattice`,
  `Papers.arxiv_2501_12142.bumpPotential`,
  `Papers.arxiv_2501_12142.erratum_clusterRepetitive_counterexample`
* `Papers.arxiv_2501_12142.IsRelativelyDense`,
  `Papers.arxiv_2501_12142.IsC2AlmostPeriodic`,
  `Papers.arxiv_2501_12142.almostPeriodic_aubry`

## Source correspondence

Read against Section 4 of
`anti_integrable_limit5Su.tex` (`arXiv:2501.12142v1`):
* Section 4.1: `periodSet`, `IsLattice`,
  `IsNonDegenerateCriticalPoint`, `periodic_aubry`.
* Section 4.2 (unlabelled pattern-equivariant theorem): `IsCluster`, `AreClustersEquivalent`,
  `HasFiniteLocalComplexity`, `IsClusterRepetitive`, `IsBallPatchRepetitive`,
  `IsPatternEquivariant`, `patternEquivariant_aubry`, `erratum_clusterRepetitive_counterexample`.
* Section 4.3: `IsRelativelyDense`, `IsC2AlmostPeriodic`,
  `almostPeriodic_aubry`.

## Formalization Notes

* In Section 4.2 (unlabelled pattern-equivariant theorem), repetitivity of
  $\Lambda \subset \mathbb{R}^d$ is stated via arbitrary compact clusters (`IsClusterRepetitive`),
  and the proof claims that every large ball contains a point $x$ whose $2R$-ball patch
  $(\Lambda - x) \cap B_{2R}(0)$ agrees with $(\Lambda - z) \cap B_{2R}(0)$. Because a translated
  cluster $P + v$ may sit inside a denser neighborhood of $\Lambda$ containing additional points
  of $\Lambda$, cluster repetitivity alone does not imply ball-patch repetitivity: for
  $\Lambda = \{k/2 \mid k \in \mathbb{Z} \setminus \{-1, 1\}\} \subset \mathbb{R}$ and the
  compactly supported $C^2$ bump $f(x) = \max(1 - 100 x^2, 0)^4$, $\Lambda$ has finite local
  complexity and is cluster-repetitive, $f$ is $\Lambda$-equivariant with non-degenerate critical
  point $0$, yet $\nabla f$ vanishes for $|x| \ge 1/10$ and fails the Aubry criterion
  (`erratum_clusterRepetitive_counterexample`). Replacing `IsClusterRepetitive` by pointwise
  ball-patch repetitivity (`IsBallPatchRepetitive`) yields the valid theorem
  `patternEquivariant_aubry` directly (without needing finite local complexity).
-/

@[expose] public section

namespace Papers.arxiv_2501_12142

open Filter Function Metric Set Topology
open scoped ContDiff

/-! ### Calculus and Coercivity Helpers -/

section Helpers

/-- Smoothness of `gradient f`, differentiability of `gradient f`, and continuity of
`fderiv ℝ (gradient f)` deduced from `ContDiff ℝ 2 f`. -/
private lemma c2_gradient_props {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) ∧
      Differentiable ℝ (gradient f) ∧
      Continuous (fderiv ℝ (gradient f)) := by
  have hf_fderiv : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right le_rfl
  have hgrad_eq : gradient f =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ f :=
    rfl
  have hgrad_c1 : ContDiff ℝ 1 (gradient f) := by
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp hf_fderiv
  have hsucc : ContDiff ℝ ((0 : ℕ∞ω) + 1) (gradient f) := hgrad_c1
  rw [contDiff_succ_iff_fderiv] at hsucc
  refine ⟨hgrad_c1, hsucc.1, ?_⟩
  simpa using hsucc.2.2.continuous

/-- Lower bound `c₀ * ‖v‖ ≤ ‖T v‖` for a continuous linear endomorphism with nonzero
determinant. -/
private lemma exists_coercive_const_of_det_ne_zero {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hdet : LinearMap.det T.toLinearMap ≠ 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ v, c₀ * ‖v‖ ≤ ‖T v‖ := by
  have hker : LinearMap.ker T.toLinearMap = ⊥ := by
    contrapose! hdet
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hdet
  obtain ⟨K, hK_pos, hK⟩ := T.toLinearMap.exists_antilipschitzWith hker
  have hK_real : (0 : ℝ) < K := hK_pos
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hK_real, fun v ↦ ?_⟩
  have hv : ‖v‖ ≤ (K : ℝ) * ‖T v‖ := ZeroHomClass.bound_of_antilipschitz T.toLinearMap hK v
  rw [inv_mul_le_iff₀ hK_real]
  exact hv

/-- Mean-value coercivity on a closed ball where `‖fderiv ℝ g w - T‖ ≤ θ * c₀`. -/
private lemma coercivity_on_closedBall_of_fderiv_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E} (hg : Differentiable ℝ g)
    (T : E →L[ℝ] E) {c₀ θ : ℝ} (hc₀ : ∀ v, c₀ * ‖v‖ ≤ ‖T v‖)
    {z : E} {r : ℝ} (hbound : ∀ w ∈ closedBall z r, ‖fderiv ℝ g w - T‖ ≤ θ * c₀)
    {u v : E} (hu : u ∈ closedBall z r) (hv : v ∈ closedBall z r) :
    (1 - θ) * c₀ * ‖u - v‖ ≤ ‖g u - g v‖ := by
  let h : E → E := fun w ↦ g w - T w
  have hh_deriv : ∀ w ∈ closedBall z r,
      HasFDerivWithinAt h (fderiv ℝ g w - T) (closedBall z r) w := fun w _ ↦
    ((hg w).hasFDerivAt.sub T.hasFDerivAt).hasFDerivWithinAt
  have hmvt : ‖h v - h u‖ ≤ (θ * c₀) * ‖v - u‖ :=
    (convex_closedBall z r).norm_image_sub_le_of_norm_hasFDerivWithin_le hh_deriv hbound hu hv
  have hdiff_eq : ‖h v - h u‖ = ‖T (u - v) - (g u - g v)‖ := by
    have heq : h v - h u = T (u - v) - (g u - g v) := by
      simp only [h, map_sub]
      abel
    rw [heq]
  have hrev : ‖T (u - v)‖ - ‖g u - g v‖ ≤ ‖T (u - v) - (g u - g v)‖ :=
    norm_sub_norm_le (T (u - v)) (g u - g v)
  have hc₀_uv : c₀ * ‖u - v‖ ≤ ‖T (u - v)‖ := hc₀ (u - v)
  rw [hdiff_eq, norm_sub_rev v u] at hmvt
  linarith

/-- Local coercivity and derivative-oscillation bound on a closed ball around a non-degenerate
critical point. -/
private lemma local_coercivity_near_critical_point {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) {z : EuclideanSpace ℝ (Fin d)}
    (hz_det : LinearMap.det (fderiv ℝ (gradient f) z).toLinearMap ≠ 0)
    {θ : ℝ} (hθ_pos : 0 < θ) :
    ∃ c₀ r₀ : ℝ, 0 < c₀ ∧ 0 < r₀ ∧
      (∀ v, c₀ * ‖v‖ ≤ ‖fderiv ℝ (gradient f) z v‖) ∧
      (∀ w ∈ closedBall z r₀,
        ‖fderiv ℝ (gradient f) w - fderiv ℝ (gradient f) z‖ ≤ θ * c₀) ∧
      (∀ u ∈ closedBall z r₀, ∀ v ∈ closedBall z r₀,
        (1 - θ) * c₀ * ‖u - v‖ ≤ ‖gradient f u - gradient f v‖) := by
  obtain ⟨_, hgrad_diff, hfderiv_cont⟩ := c2_gradient_props hf
  let T := fderiv ℝ (gradient f) z
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_coercive_const_of_det_ne_zero T hz_det
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hfderiv_cont.continuousAt (θ * c₀) (mul_pos hθ_pos hc₀_pos)
  refine ⟨c₀, δ / 2, hc₀_pos, half_pos hδ_pos, hc₀, fun w hw ↦ ?_, fun u hu v hv ↦ ?_⟩
  · have hwδ : dist w z < δ := (mem_closedBall.mp hw).trans_lt (half_lt_self hδ_pos)
    have hdist : dist (fderiv ℝ (gradient f) w) T < θ * c₀ := hδ hwδ
    rw [dist_eq_norm] at hdist
    exact hdist.le
  · exact coercivity_on_closedBall_of_fderiv_sub_le hgrad_diff T hc₀ (fun w hw ↦ by
      have hwδ : dist w z < δ := (mem_closedBall.mp hw).trans_lt (half_lt_self hδ_pos)
      have hdist : dist (fderiv ℝ (gradient f) w) T < θ * c₀ := hδ hwδ
      rw [dist_eq_norm] at hdist
      exact hdist.le) hu hv

/-- Translation invariance of `gradient`: if `f` is differentiable everywhere, then
`gradient (fun y ↦ f (y + t)) x = gradient f (x + t)`. -/
private lemma gradient_comp_add_right {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (x t : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y ↦ f (y + t)) x = gradient f (x + t) := by
  have hadd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y + t)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).add_const t
  have hcomp : HasFDerivAt (fun y ↦ f (y + t))
      ((fderiv ℝ f (x + t)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    (hf (x + t)).hasFDerivAt.comp x hadd
  rw [ContinuousLinearMap.comp_id] at hcomp
  simp only [gradient, hcomp.fderiv]

end Helpers

/-! ### Section 4.1: Periodic Functions -/

section Periodic

/-- The period set of a function $f : \mathbb{R}^d \to \mathbb{R}$, consisting of all vectors
$t \in \mathbb{R}^d$ satisfying $f(x + t) = f(x)$ for every $x \in \mathbb{R}^d$. -/
def periodSet {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {t | ∀ x, f (x + t) = f x}

/-- Definitional unfolding of `periodSet`. -/
lemma periodSet_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    periodSet f = {t | ∀ x, f (x + t) = f x} :=
  rfl

/-- Membership characterization for `periodSet`. -/
@[simp, grind =]
lemma mem_periodSet_iff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : EuclideanSpace ℝ (Fin d)) :
    t ∈ periodSet f ↔ ∀ x, f (x + t) = f x :=
  Iff.rfl

/-- A subset $\Gamma \subseteq \mathbb{R}^d$ is a full-rank lattice if there exist $d$ linearly
independent vectors $b_0, \dots, b_{d-1}$ spanning $\mathbb{R}^d$ over $\mathbb{R}$ such that
$\Gamma = \bigoplus_{i=0}^{d-1} \mathbb{Z} b_i$. -/
def IsLattice {d : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ b : Fin d → EuclideanSpace ℝ (Fin d),
    LinearIndependent ℝ b ∧
    Submodule.span ℝ (Set.range b) = ⊤ ∧
    Γ = Set.range (fun m : Fin d → ℤ ↦ ∑ i, (m i : ℝ) • b i)

/-- Definitional unfolding of `IsLattice`. -/
lemma isLattice_def {d : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    IsLattice Γ ↔
      ∃ b : Fin d → EuclideanSpace ℝ (Fin d),
        LinearIndependent ℝ b ∧
        Submodule.span ℝ (Set.range b) = ⊤ ∧
        Γ = Set.range (fun m : Fin d → ℤ ↦ ∑ i, (m i : ℝ) • b i) :=
  Iff.rfl

/-- Equivalence characterization for `IsLattice`. -/
@[simp, grind =]
lemma isLattice_iff {d : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    IsLattice Γ ↔
      ∃ b : Fin d → EuclideanSpace ℝ (Fin d),
        LinearIndependent ℝ b ∧
        Submodule.span ℝ (Set.range b) = ⊤ ∧
        Γ = Set.range (fun m : Fin d → ℤ ↦ ∑ i, (m i : ℝ) • b i) :=
  Iff.rfl

/-- A point $z \in \mathbb{R}^d$ is a non-degenerate critical point of $f : \mathbb{R}^d \to
\mathbb{R}$ if $\nabla f(z) = 0$ and the Hessian operator $D(\nabla f)(z)$ has nonzero
determinant. -/
def IsNonDegenerateCriticalPoint {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) : Prop :=
  gradient f z = 0 ∧ LinearMap.det (fderiv ℝ (gradient f) z).toLinearMap ≠ 0

/-- Definitional unfolding of `IsNonDegenerateCriticalPoint`. -/
lemma isNonDegenerateCriticalPoint_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    IsNonDegenerateCriticalPoint f z ↔
      gradient f z = 0 ∧ LinearMap.det (fderiv ℝ (gradient f) z).toLinearMap ≠ 0 :=
  Iff.rfl

/-- Equivalence characterization for `IsNonDegenerateCriticalPoint`. -/
@[simp, grind =]
lemma isNonDegenerateCriticalPoint_iff {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    IsNonDegenerateCriticalPoint f z ↔
      gradient f z = 0 ∧ LinearMap.det (fderiv ℝ (gradient f) z).toLinearMap ≠ 0 :=
  Iff.rfl

/-- If $f : \mathbb{R}^d \to \mathbb{R}$ is $C^2$, admits a non-degenerate critical point, and
its period set contains a full-rank lattice $\Gamma \subseteq \mathrm{per}(f)$, then $\nabla f$
satisfies the Aubry criterion. -/
theorem periodic_aubry {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hf : ContDiff ℝ 2 f)
    (hz : ∃ z, IsNonDegenerateCriticalPoint f z)
    (hΓ_lat : IsLattice Γ)
    (hΓ_per : Γ ⊆ periodSet f) :
    ∃ O R r m, SatisfiesAubryCriterion (gradient f) O R r m := by
  obtain ⟨z, hz_grad, hz_det⟩ := hz
  obtain ⟨_, hgrad_diff, _⟩ := c2_gradient_props hf
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  obtain ⟨c₀, r, hc₀_pos, hr_pos, _, _, hcoerc_raw⟩ :=
    local_coercivity_near_critical_point hf hz_det (by norm_num : (0 : ℝ) < 1 / 2)
  have hcoerc_z : ∀ u ∈ closedBall z r, ∀ v ∈ closedBall z r,
      (c₀ / 2) * ‖u - v‖ ≤ ‖gradient f u - gradient f v‖ := by
    intro u hu v hv
    have hle := hcoerc_raw u hu v hv
    have hhalf : (1 - (1 / 2 : ℝ)) * c₀ = c₀ / 2 := by ring
    rwa [hhalf] at hle
  have hgrad_per : ∀ γ ∈ Γ, ∀ w, gradient f (w + γ) = gradient f w := by
    intro γ hγ w
    have hfun : (fun y ↦ f (y + γ)) = f := funext fun y ↦ hΓ_per hγ y
    rw [← gradient_comp_add_right hf_diff w γ, hfun]
  obtain ⟨b, hb_ind, hb_span, hΓ_eq⟩ := hΓ_lat
  let B : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    Module.Basis.mk hb_ind (le_of_eq hb_span.symm)
  let R : ℝ := (∑ i : Fin d, ‖b i‖) + 1
  have hR_pos : 0 < R := by
    have hsum_nonneg : 0 ≤ ∑ i : Fin d, ‖b i‖ :=
      Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    linarith
  let O : Set (EuclideanSpace ℝ (Fin d)) := {y | ∃ γ ∈ Γ, y = z + γ}
  refine ⟨O, R, r, c₀ / 2, hgrad_diff.continuous, hR_pos, hr_pos, half_pos hc₀_pos,
    ?_, ?_, ?_⟩
  · intro x
    let α : Fin d → ℝ := fun i ↦ B.repr (x - z) i
    let m : Fin d → ℤ := fun i ↦ Int.floor (α i)
    let γ : EuclideanSpace ℝ (Fin d) := ∑ i, (m i : ℝ) • b i
    have hγ_mem : γ ∈ Γ := by
      rw [hΓ_eq]
      exact ⟨m, rfl⟩
    refine ⟨z + γ, ⟨γ, hγ_mem, rfl⟩, ?_⟩
    rw [mem_ball, dist_eq_norm]
    have hxz : x - z = ∑ i, α i • b i := by
      simpa [B, α] using (B.sum_repr (x - z)).symm
    have hsub : (z + γ) - x = ∑ i, ((m i : ℝ) - α i) • b i := by
      calc
        (z + γ) - x = γ - (x - z) := by abel
        _ = (∑ i, (m i : ℝ) • b i) - (∑ i, α i • b i) := by rw [hxz]
        _ = ∑ i, ((m i : ℝ) • b i - α i • b i) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ i, ((m i : ℝ) - α i) • b i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sub_smul]
    rw [hsub]
    have hnorm_le : ‖∑ i, ((m i : ℝ) - α i) • b i‖ ≤ ∑ i, ‖((m i : ℝ) - α i) • b i‖ :=
      norm_sum_le _ _
    have hterm_le : ∀ i : Fin d, ‖((m i : ℝ) - α i) • b i‖ ≤ ‖b i‖ := by
      intro i
      rw [norm_smul, Real.norm_eq_abs]
      have hfloor_le : (m i : ℝ) ≤ α i := Int.floor_le (α i)
      have hsub_lt : α i - (m i : ℝ) < 1 := by linarith [Int.lt_floor_add_one (α i)]
      have habs_le : |(m i : ℝ) - α i| ≤ 1 := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hfloor_le)]
        exact hsub_lt.le
      exact mul_le_of_le_one_left (norm_nonneg _) habs_le
    have hsum_le : ∑ i, ‖((m i : ℝ) - α i) • b i‖ ≤ ∑ i, ‖b i‖ :=
      Finset.sum_le_sum fun i _ ↦ hterm_le i
    linarith
  · rintro y ⟨γ, hγ, rfl⟩
    rw [hgrad_per γ hγ z, hz_grad]
  · rintro y ⟨γ, hγ, rfl⟩ u hu v hv
    have hu' : u - γ ∈ closedBall z r := by
      rw [mem_closedBall, dist_eq_norm] at hu ⊢
      have heq : (u - γ) - z = u - (z + γ) := by abel
      rwa [heq]
    have hv' : v - γ ∈ closedBall z r := by
      rw [mem_closedBall, dist_eq_norm] at hv ⊢
      have heq : (v - γ) - z = v - (z + γ) := by abel
      rwa [heq]
    have huv : (u - γ) - (v - γ) = u - v := by abel
    have hgu : gradient f u = gradient f (u - γ) := by
      have heq : (u - γ) + γ = u := sub_add_cancel u γ
      rw [← hgrad_per γ hγ (u - γ), heq]
    have hgv : gradient f v = gradient f (v - γ) := by
      have heq : (v - γ) + γ = v := sub_add_cancel v γ
      rw [← hgrad_per γ hγ (v - γ), heq]
    rw [hgu, hgv, ← huv]
    exact hcoerc_z (u - γ) hu' (v - γ) hv'

end Periodic

/-! ### Section 4.2: Pattern-Equivariant Functions and Erratum 3 Counterexample -/

section PatternEquivariant

/-- A cluster of a point set $\Lambda \subseteq \mathbb{R}^d$ is the intersection $K \cap \Lambda$
for some compact set $K \subseteq \mathbb{R}^d$. -/
def IsCluster {d : ℕ} (Λ P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ P = K ∩ Λ

/-- Definitional unfolding of `IsCluster`. -/
lemma isCluster_def {d : ℕ} (Λ P : Set (EuclideanSpace ℝ (Fin d))) :
    IsCluster Λ P ↔ ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ P = K ∩ Λ :=
  Iff.rfl

/-- Equivalence characterization for `IsCluster`. -/
@[simp, grind =]
lemma isCluster_iff {d : ℕ} (Λ P : Set (EuclideanSpace ℝ (Fin d))) :
    IsCluster Λ P ↔ ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ P = K ∩ Λ :=
  Iff.rfl

/-- Two clusters $P_1, P_2 \subseteq \mathbb{R}^d$ are equivalent if $P_2 = P_1 + v$ for some
translation vector $v \in \mathbb{R}^d$. -/
def AreClustersEquivalent {d : ℕ} (P₁ P₂ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ v : EuclideanSpace ℝ (Fin d), P₂ = (fun x ↦ x + v) '' P₁

/-- Definitional unfolding of `AreClustersEquivalent`. -/
lemma areClustersEquivalent_def {d : ℕ} (P₁ P₂ : Set (EuclideanSpace ℝ (Fin d))) :
    AreClustersEquivalent P₁ P₂ ↔
      ∃ v : EuclideanSpace ℝ (Fin d), P₂ = (fun x ↦ x + v) '' P₁ :=
  Iff.rfl

/-- Equivalence characterization for `AreClustersEquivalent`. -/
@[simp, grind =]
lemma areClustersEquivalent_iff {d : ℕ} (P₁ P₂ : Set (EuclideanSpace ℝ (Fin d))) :
    AreClustersEquivalent P₁ P₂ ↔
      ∃ v : EuclideanSpace ℝ (Fin d), P₂ = (fun x ↦ x + v) '' P₁ :=
  Iff.rfl

/-- A point set $\Lambda \subseteq \mathbb{R}^d$ has finite local complexity if for every $R > 0$,
there are only finitely many translation equivalence classes of clusters of $\Lambda$ of diameter
strictly less than $R$. -/
def HasFiniteLocalComplexity {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ R > 0, ∃ F : Finset (Set (EuclideanSpace ℝ (Fin d))),
    ∀ P, IsCluster Λ P → Metric.diam P < R → ∃ Q ∈ F, AreClustersEquivalent P Q

/-- Definitional unfolding of `HasFiniteLocalComplexity`. -/
lemma hasFiniteLocalComplexity_def {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    HasFiniteLocalComplexity Λ ↔
      ∀ R > 0, ∃ F : Finset (Set (EuclideanSpace ℝ (Fin d))),
        ∀ P, IsCluster Λ P → Metric.diam P < R → ∃ Q ∈ F, AreClustersEquivalent P Q :=
  Iff.rfl

/-- Equivalence characterization for `HasFiniteLocalComplexity`. -/
@[simp, grind =]
lemma hasFiniteLocalComplexity_iff {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    HasFiniteLocalComplexity Λ ↔
      ∀ R > 0, ∃ F : Finset (Set (EuclideanSpace ℝ (Fin d))),
        ∀ P, IsCluster Λ P → Metric.diam P < R → ∃ Q ∈ F, AreClustersEquivalent P Q :=
  Iff.rfl

/-- A point set $\Lambda \subseteq \mathbb{R}^d$ is cluster-repetitive if for every cluster $P$ of
$\Lambda$, there exists $R > 0$ such that every open ball $B_R(y)$ contains a cluster of $\Lambda$
translation-equivalent to $P$. -/
def IsClusterRepetitive {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ P, IsCluster Λ P → ∃ R > 0, ∀ y : EuclideanSpace ℝ (Fin d),
    ∃ Q, IsCluster Λ Q ∧ Q ⊆ ball y R ∧ AreClustersEquivalent P Q

/-- Definitional unfolding of `IsClusterRepetitive`. -/
lemma isClusterRepetitive_def {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsClusterRepetitive Λ ↔
      ∀ P, IsCluster Λ P → ∃ R > 0, ∀ y : EuclideanSpace ℝ (Fin d),
        ∃ Q, IsCluster Λ Q ∧ Q ⊆ ball y R ∧ AreClustersEquivalent P Q :=
  Iff.rfl

/-- Equivalence characterization for `IsClusterRepetitive`. -/
@[simp, grind =]
lemma isClusterRepetitive_iff {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsClusterRepetitive Λ ↔
      ∀ P, IsCluster Λ P → ∃ R > 0, ∀ y : EuclideanSpace ℝ (Fin d),
        ∃ Q, IsCluster Λ Q ∧ Q ⊆ ball y R ∧ AreClustersEquivalent P Q :=
  Iff.rfl

/-- A point set $\Lambda \subseteq \mathbb{R}^d$ is ball-patch repetitive if for every $r > 0$
and $z \in \mathbb{R}^d$, there exists $R > 0$ such that for all $y \in \mathbb{R}^d$, some
$x \in B_R(y)$ satisfies $(\Lambda - x) \cap B_r(0) = (\Lambda - z) \cap B_r(0)$. -/
def IsBallPatchRepetitive {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ r > 0, ∀ z : EuclideanSpace ℝ (Fin d), ∃ R > 0, ∀ y : EuclideanSpace ℝ (Fin d),
    ∃ x ∈ ball y R, (fun p ↦ p - x) '' (Λ ∩ ball x r) = (fun p ↦ p - z) '' (Λ ∩ ball z r)

/-- Definitional unfolding of `IsBallPatchRepetitive`. -/
lemma isBallPatchRepetitive_def {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsBallPatchRepetitive Λ ↔
      ∀ r > 0, ∀ z : EuclideanSpace ℝ (Fin d), ∃ R > 0, ∀ y : EuclideanSpace ℝ (Fin d),
        ∃ x ∈ ball y R, (fun p ↦ p - x) '' (Λ ∩ ball x r) = (fun p ↦ p - z) '' (Λ ∩ ball z r) :=
  Iff.rfl

/-- Equivalence characterization for `IsBallPatchRepetitive`. -/
@[simp, grind =]
lemma isBallPatchRepetitive_iff {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsBallPatchRepetitive Λ ↔
      ∀ r > 0, ∀ z : EuclideanSpace ℝ (Fin d), ∃ R > 0, ∀ y : EuclideanSpace ℝ (Fin d),
        ∃ x ∈ ball y R, (fun p ↦ p - x) '' (Λ ∩ ball x r) = (fun p ↦ p - z) '' (Λ ∩ ball z r) :=
  Iff.rfl

/-- A continuous function $f : \mathbb{R}^d \to \mathbb{R}$ is $\Lambda$-equivariant if there
exists $R > 0$ such that $(\Lambda - x) \cap B_R(0) = (\Lambda - y) \cap B_R(0)$ implies
$f(x) = f(y)$. -/
def IsPatternEquivariant {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Continuous f ∧ ∃ R > 0, ∀ x y : EuclideanSpace ℝ (Fin d),
    (fun p ↦ p - x) '' (Λ ∩ ball x R) = (fun p ↦ p - y) '' (Λ ∩ ball y R) → f x = f y

/-- Definitional unfolding of `IsPatternEquivariant`. -/
lemma isPatternEquivariant_def {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPatternEquivariant Λ f ↔
      Continuous f ∧ ∃ R > 0, ∀ x y : EuclideanSpace ℝ (Fin d),
        (fun p ↦ p - x) '' (Λ ∩ ball x R) = (fun p ↦ p - y) '' (Λ ∩ ball y R) → f x = f y :=
  Iff.rfl

/-- Equivalence characterization for `IsPatternEquivariant`. -/
@[simp, grind =]
lemma isPatternEquivariant_iff {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPatternEquivariant Λ f ↔
      Continuous f ∧ ∃ R > 0, ∀ x y : EuclideanSpace ℝ (Fin d),
        (fun p ↦ p - x) '' (Λ ∩ ball x R) = (fun p ↦ p - y) '' (Λ ∩ ball y R) → f x = f y :=
  Iff.rfl

/-- If two $2 R_0$-ball patches around $x$ and $z$ coincide, then for every shift $v$ with
$\|v\| < R_0$, the $R_0$-ball patches around $x + v$ and $z + v$ also coincide. -/
private lemma ball_patch_shift_eq {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    {x z v : EuclideanSpace ℝ (Fin d)} {R₀ : ℝ}
    (hpatch : (fun p ↦ p - x) '' (Λ ∩ ball x (2 * R₀)) =
      (fun p ↦ p - z) '' (Λ ∩ ball z (2 * R₀)))
    (hv : ‖v‖ < R₀) :
    (fun p ↦ p - (x + v)) '' (Λ ∩ ball (x + v) R₀) =
      (fun p ↦ p - (z + v)) '' (Λ ∩ ball (z + v) R₀) := by
  have hhalf : ∀ a b : EuclideanSpace ℝ (Fin d),
      (fun p ↦ p - a) '' (Λ ∩ ball a (2 * R₀)) = (fun p ↦ p - b) '' (Λ ∩ ball b (2 * R₀)) →
      (fun p ↦ p - (a + v)) '' (Λ ∩ ball (a + v) R₀) ⊆
        (fun p ↦ p - (b + v)) '' (Λ ∩ ball (b + v) R₀) := by
    intro a b hab q hq
    rcases hq with ⟨p, ⟨hpΛ, hpball⟩, rfl⟩
    rw [mem_ball, dist_eq_norm] at hpball
    have hp_norm_a : ‖p - a‖ < 2 * R₀ := by
      have heq : p - a = (p - (a + v)) + v := by abel
      rw [heq]
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hp_mem_a : p - a ∈ (fun u ↦ u - a) '' (Λ ∩ ball a (2 * R₀)) :=
      ⟨p, ⟨hpΛ, by rw [mem_ball, dist_eq_norm]; exact hp_norm_a⟩, rfl⟩
    rw [hab] at hp_mem_a
    rcases hp_mem_a with ⟨p', ⟨hp'Λ, _⟩, hp'eq⟩
    have hp'_sub : p' - (b + v) = p - (a + v) := by
      have hpb : p' - b = p - a := hp'eq
      calc
        p' - (b + v) = (p' - b) - v := by abel
        _ = (p - a) - v := by rw [hpb]
        _ = p - (a + v) := by abel
    refine ⟨p', ⟨hp'Λ, ?_⟩, hp'_sub⟩
    rw [mem_ball, dist_eq_norm, hp'_sub]
    exact hpball
  exact (hhalf x z hpatch).antisymm (hhalf z x hpatch.symm)

/-- If $f : \mathbb{R}^d \to \mathbb{R}$ is $C^2$, admits a non-degenerate critical point, and is
$\Lambda$-equivariant with respect to a ball-patch repetitive point set $\Lambda$, then $\nabla f$
satisfies the Aubry criterion. -/
theorem patternEquivariant_aubry {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hz : ∃ z, IsNonDegenerateCriticalPoint f z)
    (hrep : IsBallPatchRepetitive Λ)
    (hpe : IsPatternEquivariant Λ f) :
    ∃ O R r m, SatisfiesAubryCriterion (gradient f) O R r m := by
  obtain ⟨z, hz_grad, hz_det⟩ := hz
  obtain ⟨_, hgrad_diff, _⟩ := c2_gradient_props hf
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  obtain ⟨c₀, r₀, hc₀_pos, hr₀_pos, _, _, hcoerc_raw⟩ :=
    local_coercivity_near_critical_point hf hz_det (by norm_num : (0 : ℝ) < 1 / 2)
  have hcoerc_z : ∀ u ∈ closedBall z r₀, ∀ v ∈ closedBall z r₀,
      (c₀ / 2) * ‖u - v‖ ≤ ‖gradient f u - gradient f v‖ := by
    intro u hu v hv
    have hle := hcoerc_raw u hu v hv
    have hhalf : (1 - (1 / 2 : ℝ)) * c₀ = c₀ / 2 := by ring
    rwa [hhalf] at hle
  obtain ⟨_, R₀, hR₀_pos, hpe_eq⟩ := hpe
  let r : ℝ := min r₀ (R₀ / 2)
  have hr_pos : 0 < r := lt_min hr₀_pos (half_pos hR₀_pos)
  obtain ⟨R, hR_pos, hrep_ball⟩ := hrep (2 * R₀) (by positivity) z
  let O : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | (fun p ↦ p - x) '' (Λ ∩ ball x (2 * R₀)) =
      (fun p ↦ p - z) '' (Λ ∩ ball z (2 * R₀))}
  have hgrad_shift : ∀ x ∈ O, ∀ w ∈ ball x R₀,
      gradient f w = gradient f (w + (z - x)) := by
    intro x hx w hw
    have hev : f =ᶠ[𝓝 w] fun u ↦ f (u + (z - x)) := by
      refine eventually_of_mem (isOpen_ball.mem_nhds hw) fun u hu ↦ ?_
      rw [mem_ball, dist_eq_norm] at hu
      have hsub_patch := ball_patch_shift_eq hx hu
      have hfx : f (x + (u - x)) = f (z + (u - x)) := hpe_eq _ _ hsub_patch
      have hux : x + (u - x) = u := add_sub_cancel x u
      have huz : z + (u - x) = u + (z - x) := by abel
      rwa [hux, huz] at hfx
    rw [hev.gradient_eq, gradient_comp_add_right hf_diff w (z - x)]
  refine ⟨O, R, r, c₀ / 2, hgrad_diff.continuous, hR_pos, hr_pos, half_pos hc₀_pos,
    ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx_ball, hx_patch⟩ := hrep_ball y
    exact ⟨x, hx_patch, hx_ball⟩
  · intro x hx
    rw [hgrad_shift x hx x (mem_ball_self hR₀_pos)]
    have hxz : x + (z - x) = z := add_sub_cancel x z
    rw [hxz, hz_grad]
  · intro x hx u hu v hv
    have hr_lt_R₀ : r < R₀ := (min_le_right _ _).trans_lt (half_lt_self hR₀_pos)
    have hu_ball : u ∈ ball x R₀ := (mem_closedBall.mp hu).trans_lt hr_lt_R₀
    have hv_ball : v ∈ ball x R₀ := (mem_closedBall.mp hv).trans_lt hr_lt_R₀
    rw [hgrad_shift x hx u hu_ball, hgrad_shift x hx v hv_ball]
    have hu_z : u + (z - x) ∈ closedBall z r₀ := by
      rw [mem_closedBall, dist_eq_norm] at hu ⊢
      have heq : u + (z - x) - z = u - x := by abel
      rw [heq]
      exact hu.trans (min_le_left _ _)
    have hv_z : v + (z - x) ∈ closedBall z r₀ := by
      rw [mem_closedBall, dist_eq_norm] at hv ⊢
      have heq : v + (z - x) - z = v - x := by abel
      rw [heq]
      exact hv.trans (min_le_left _ _)
    have huv : (u + (z - x)) - (v + (z - x)) = u - v := by abel
    rw [← huv]
    exact hcoerc_z (u + (z - x)) hu_z (v + (z - x)) hv_z

/-- The punctured half-integer lattice $\{k/2 \mid k \in \mathbb{Z} \setminus \{-1, 1\}\}
\subseteq \mathbb{R}^1$ used in the counterexample to the literal cluster-repetitive claim for
pattern-equivariant potentials. -/
def puncturedHalfIntLattice : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | ∃ k : ℤ, k ≠ -1 ∧ k ≠ 1 ∧ x 0 = (k : ℝ) / 2}

/-- Definitional unfolding of `puncturedHalfIntLattice`. -/
lemma puncturedHalfIntLattice_def :
    puncturedHalfIntLattice = {x | ∃ k : ℤ, k ≠ -1 ∧ k ≠ 1 ∧ x 0 = (k : ℝ) / 2} :=
  rfl

/-- Membership characterization for `puncturedHalfIntLattice`. -/
@[simp, grind =]
lemma mem_puncturedHalfIntLattice_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ puncturedHalfIntLattice ↔ ∃ k : ℤ, k ≠ -1 ∧ k ≠ 1 ∧ x 0 = (k : ℝ) / 2 :=
  Iff.rfl

/-- Compactly supported $C^2$ bump potential $f(x) = \max(1 - 100 x_0^2, 0)^4$ on
$\mathbb{R}^1$. -/
noncomputable def bumpPotential (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if 0 ≤ 1 - 100 * (x 0) ^ 2 then (1 - 100 * (x 0) ^ 2) ^ 4 else 0

/-- Definitional unfolding of `bumpPotential`. -/
lemma bumpPotential_def (x : EuclideanSpace ℝ (Fin 1)) :
    bumpPotential x = if 0 ≤ 1 - 100 * (x 0) ^ 2 then (1 - 100 * (x 0) ^ 2) ^ 4 else 0 :=
  rfl

private lemma fin_one_norm_eq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma fin_one_dist_eq (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, fin_one_norm_eq]
  rfl

private def mkFinOne (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ t)

@[simp]
private lemma mkFinOne_apply (t : ℝ) (i : Fin 1) : mkFinOne t i = t :=
  rfl

private noncomputable def bumpScalar : ℝ → ℝ :=
  fun t ↦ if 0 ≤ 1 - 100 * t ^ 2 then (1 - 100 * t ^ 2) ^ 4 else 0

private noncomputable def bumpScalarDeriv : ℝ → ℝ :=
  fun t ↦ if 0 ≤ 1 - 100 * t ^ 2 then -800 * t * (1 - 100 * t ^ 2) ^ 3 else 0

private noncomputable def bumpScalarSecondDeriv : ℝ → ℝ :=
  fun t ↦ if 0 ≤ 1 - 100 * t ^ 2
    then -800 * (1 - 100 * t ^ 2) ^ 3 + 480000 * t ^ 2 * (1 - 100 * t ^ 2) ^ 2 else 0

private lemma continuous_bumpScalarSecondDeriv : Continuous bumpScalarSecondDeriv := by
  have heq : bumpScalarSecondDeriv = fun t : ℝ ↦
      (max (1 - 100 * t ^ 2) 0) ^ 2 * (-800 * (1 - 100 * t ^ 2) + 480000 * t ^ 2) := by
    ext t
    simp only [bumpScalarSecondDeriv]
    split_ifs with h
    · rw [max_eq_left h]
      ring
    · have hlt : 1 - 100 * t ^ 2 < 0 := lt_of_not_ge h
      rw [max_eq_right hlt.le]
      ring
  rw [heq]
  fun_prop

private lemma sq_sub_sq_bound_of_eq_zero {t s : ℝ} (ht : 1 - 100 * t ^ 2 = 0)
    (hs_nonneg : 0 ≤ 1 - 100 * s ^ 2) (hst : |s - t| ≤ 1) :
    1 - 100 * s ^ 2 ≤ 120 * |s - t| := by
  have ht_sq : t ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by linarith
  have ht_abs : |t| ≤ 1 / 10 := abs_le.mpr (abs_le_of_sq_le_sq' ht_sq (by norm_num))
  have hsum_abs : |s + t| ≤ 6 / 5 := by
    calc
      |s + t| = |(s - t) + 2 * t| := by ring_nf
      _ ≤ |s - t| + |2 * t| := abs_add_le _ _
      _ = |s - t| + 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 1 + 2 * (1 / 10) := by linarith
      _ = 6 / 5 := by norm_num
  have hfac : 1 - 100 * s ^ 2 = -100 * (s + t) * (s - t) := by linarith
  calc
    1 - 100 * s ^ 2 = |1 - 100 * s ^ 2| := (abs_of_nonneg hs_nonneg).symm
    _ = |-100 * (s + t) * (s - t)| := by rw [hfac]
    _ = 100 * |s + t| * |s - t| := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
    _ ≤ 100 * (6 / 5) * |s - t| := by gcongr
    _ = 120 * |s - t| := by norm_num

private lemma isLittleO_const_mul_norm_pow_succ_succ (C : ℝ) (k : ℕ) (t : ℝ) :
    (fun s : ℝ ↦ C * ‖s - t‖ ^ (k + 2)) =o[𝓝 t] fun s : ℝ ↦ s - t := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let δ : ℝ := min 1 (c / (|C| + 1))
  have hδ : 0 < δ := lt_min one_pos (div_pos hc (by positivity))
  refine eventually_of_mem (closedBall_mem_nhds t hδ) fun s hs ↦ ?_
  rw [mem_closedBall, dist_eq_norm] at hs
  have hs1 : ‖s - t‖ ≤ 1 := hs.trans (min_le_left _ _)
  have hsc : ‖s - t‖ ≤ c / (|C| + 1) := hs.trans (min_le_right _ _)
  have hpow : ‖s - t‖ ^ (k + 2) ≤ (c / (|C| + 1)) * ‖s - t‖ := by
    have h1k : ‖s - t‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hs1
    calc
      ‖s - t‖ ^ (k + 2) = ‖s - t‖ ^ k * ‖s - t‖ * ‖s - t‖ := by ring
      _ ≤ 1 * (c / (|C| + 1)) * ‖s - t‖ := by gcongr
      _ = (c / (|C| + 1)) * ‖s - t‖ := by ring
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_norm]
  have hC_lt : |C| / (|C| + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [abs_nonneg C]
  have hcn : 0 ≤ c * ‖s - t‖ := mul_nonneg hc.le (norm_nonneg _)
  calc
    |C| * ‖s - t‖ ^ (k + 2) ≤ |C| * ((c / (|C| + 1)) * ‖s - t‖) := by gcongr
    _ = (|C| / (|C| + 1)) * (c * ‖s - t‖) := by ring
    _ ≤ 1 * (c * ‖s - t‖) := by gcongr
    _ = c * ‖s - t‖ := one_mul _

private lemma hasDerivAt_bumpScalarDeriv (t : ℝ) :
    HasDerivAt bumpScalarDeriv (bumpScalarSecondDeriv t) t := by
  rcases lt_trichotomy (1 - 100 * t ^ 2) 0 with hlt | heq | hgt
  · have hopen : IsOpen {s : ℝ | 1 - 100 * s ^ 2 < 0} :=
      isOpen_Iio.preimage (continuous_const.sub (continuous_const.mul (continuous_pow 2)))
    have hev : bumpScalarDeriv =ᶠ[𝓝 t] fun _ ↦ 0 := by
      refine eventually_of_mem (hopen.mem_nhds hlt) fun s hs ↦ ?_
      change 1 - 100 * s ^ 2 < 0 at hs
      simp [bumpScalarDeriv, not_le.mpr hs]
    have h0 : bumpScalarSecondDeriv t = 0 := by simp [bumpScalarSecondDeriv, not_le.mpr hlt]
    rw [h0]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have h1 : bumpScalarDeriv t = 0 := by simp [bumpScalarDeriv, heq]
    have h2 : bumpScalarSecondDeriv t = 0 := by simp [bumpScalarSecondDeriv, heq]
    rw [h2, hasDerivAt_iff_isLittleO]
    have hbound : ∀ᶠ s in 𝓝 t,
        ‖bumpScalarDeriv s - bumpScalarDeriv t - (s - t) • (0 : ℝ)‖ ≤
          (1600 * 120 ^ 3 : ℝ) * ‖s - t‖ ^ 3 := by
      refine eventually_of_mem (closedBall_mem_nhds t zero_lt_one) fun s hs ↦ ?_
      rw [mem_closedBall, Real.dist_eq] at hs
      rw [h1, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [bumpScalarDeriv]
      split_ifs with hs_nonneg
      · have h100 : 1 - 100 * s ^ 2 ≤ 120 * |s - t| :=
          sq_sub_sq_bound_of_eq_zero heq hs_nonneg hs
        have ht_sq : t ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by linarith
        have ht_abs : |t| ≤ 1 / 10 := abs_le.mpr (abs_le_of_sq_le_sq' ht_sq (by norm_num))
        have hs_abs : |s| ≤ 2 := by
          calc
            |s| = |(s - t) + t| := by ring_nf
            _ ≤ |s - t| + |t| := abs_add_le _ _
            _ ≤ 1 + 1 / 10 := by linarith
            _ ≤ 2 := by norm_num
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 800), abs_pow,
          abs_of_nonneg hs_nonneg]
        calc
          800 * |s| * (1 - 100 * s ^ 2) ^ 3 ≤ 800 * 2 * (120 * |s - t|) ^ 3 := by gcongr
          _ = 1600 * 120 ^ 3 * |s - t| ^ 3 := by ring
      · rw [abs_zero]
        positivity
    exact Asymptotics.IsBigO.trans_isLittleO (Asymptotics.isBigO_iff.mpr ⟨1, by simpa using hbound⟩)
      (isLittleO_const_mul_norm_pow_succ_succ (1600 * 120 ^ 3) 1 t)
  · have hopen : IsOpen {s : ℝ | 0 < 1 - 100 * s ^ 2} :=
      isOpen_Ioi.preimage (continuous_const.sub (continuous_const.mul (continuous_pow 2)))
    have hev : bumpScalarDeriv =ᶠ[𝓝 t] fun s ↦ -800 * s * (1 - 100 * s ^ 2) ^ 3 := by
      refine eventually_of_mem (hopen.mem_nhds hgt) fun s hs ↦ ?_
      change 0 < 1 - 100 * s ^ 2 at hs
      simp [bumpScalarDeriv, hs.le]
    have hpoly : HasDerivAt (fun s : ℝ ↦ -800 * s * (1 - 100 * s ^ 2) ^ 3)
        (-800 * (1 - 100 * t ^ 2) ^ 3 + 480000 * t ^ 2 * (1 - 100 * t ^ 2) ^ 2) t := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ -800 * s) (-800) t := by
        simpa using (hasDerivAt_id t).const_mul (-800 : ℝ)
      have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - 100 * s ^ 2) ^ 3)
          (3 * (1 - 100 * t ^ 2) ^ 2 * (-200 * t)) t := by
        have hinner : HasDerivAt (fun s : ℝ ↦ 1 - 100 * s ^ 2) (-200 * t) t := by
          have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
            simpa using hasDerivAt_pow 2 t
          convert (hasDerivAt_const t (1 : ℝ)).sub (hsq.const_mul (100 : ℝ)) using 1
          ring
        have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 3)
            (3 * (1 - 100 * t ^ 2) ^ 2) (1 - 100 * t ^ 2) := by
          simpa using hasDerivAt_pow 3 (1 - 100 * t ^ 2)
        exact hpow.comp t hinner
      convert hd1.mul hd2 using 1
      ring
    have h2 : bumpScalarSecondDeriv t =
        -800 * (1 - 100 * t ^ 2) ^ 3 + 480000 * t ^ 2 * (1 - 100 * t ^ 2) ^ 2 := by
      simp [bumpScalarSecondDeriv, hgt.le]
    rw [h2]
    exact hpoly.congr_of_eventuallyEq hev

private lemma hasDerivAt_bumpScalar (t : ℝ) :
    HasDerivAt bumpScalar (bumpScalarDeriv t) t := by
  rcases lt_trichotomy (1 - 100 * t ^ 2) 0 with hlt | heq | hgt
  · have hopen : IsOpen {s : ℝ | 1 - 100 * s ^ 2 < 0} :=
      isOpen_Iio.preimage (continuous_const.sub (continuous_const.mul (continuous_pow 2)))
    have hev : bumpScalar =ᶠ[𝓝 t] fun _ ↦ 0 := by
      refine eventually_of_mem (hopen.mem_nhds hlt) fun s hs ↦ ?_
      change 1 - 100 * s ^ 2 < 0 at hs
      simp [bumpScalar, not_le.mpr hs]
    have h0 : bumpScalarDeriv t = 0 := by simp [bumpScalarDeriv, not_le.mpr hlt]
    rw [h0]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have h1 : bumpScalar t = 0 := by simp [bumpScalar, heq]
    have h2 : bumpScalarDeriv t = 0 := by simp [bumpScalarDeriv, heq]
    rw [h2, hasDerivAt_iff_isLittleO]
    have hbound : ∀ᶠ s in 𝓝 t,
        ‖bumpScalar s - bumpScalar t - (s - t) • (0 : ℝ)‖ ≤
          (120 ^ 4 : ℝ) * ‖s - t‖ ^ 4 := by
      refine eventually_of_mem (closedBall_mem_nhds t zero_lt_one) fun s hs ↦ ?_
      rw [mem_closedBall, Real.dist_eq] at hs
      rw [h1, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [bumpScalar]
      split_ifs with hs_nonneg
      · have h100 : 1 - 100 * s ^ 2 ≤ 120 * |s - t| :=
          sq_sub_sq_bound_of_eq_zero heq hs_nonneg hs
        rw [abs_pow, abs_of_nonneg hs_nonneg]
        calc
          (1 - 100 * s ^ 2) ^ 4 ≤ (120 * |s - t|) ^ 4 := by gcongr
          _ = 120 ^ 4 * |s - t| ^ 4 := by ring
      · rw [abs_zero]
        positivity
    exact Asymptotics.IsBigO.trans_isLittleO (Asymptotics.isBigO_iff.mpr ⟨1, by simpa using hbound⟩)
      (isLittleO_const_mul_norm_pow_succ_succ (120 ^ 4) 2 t)
  · have hopen : IsOpen {s : ℝ | 0 < 1 - 100 * s ^ 2} :=
      isOpen_Ioi.preimage (continuous_const.sub (continuous_const.mul (continuous_pow 2)))
    have hev : bumpScalar =ᶠ[𝓝 t] fun s ↦ (1 - 100 * s ^ 2) ^ 4 := by
      refine eventually_of_mem (hopen.mem_nhds hgt) fun s hs ↦ ?_
      change 0 < 1 - 100 * s ^ 2 at hs
      simp [bumpScalar, hs.le]
    have hpoly : HasDerivAt (fun s : ℝ ↦ (1 - 100 * s ^ 2) ^ 4)
        (-800 * t * (1 - 100 * t ^ 2) ^ 3) t := by
      have hinner : HasDerivAt (fun s : ℝ ↦ 1 - 100 * s ^ 2) (-200 * t) t := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        convert (hasDerivAt_const t (1 : ℝ)).sub (hsq.const_mul (100 : ℝ)) using 1
        ring
      have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 4)
          (4 * (1 - 100 * t ^ 2) ^ 3) (1 - 100 * t ^ 2) := by
        simpa using hasDerivAt_pow 4 (1 - 100 * t ^ 2)
      have hcomp := hpow.comp t hinner
      have hder : 4 * (1 - 100 * t ^ 2) ^ 3 * (-200 * t) =
          -800 * t * (1 - 100 * t ^ 2) ^ 3 := by ring
      rwa [hder] at hcomp
    have h2 : bumpScalarDeriv t = -800 * t * (1 - 100 * t ^ 2) ^ 3 := by
      simp [bumpScalarDeriv, hgt.le]
    rw [h2]
    exact hpoly.congr_of_eventuallyEq hev

private lemma contDiff_bumpPotential : ContDiff ℝ 2 bumpPotential := by
  have h1 : ContDiff ℝ 1 bumpScalarDeriv := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_bumpScalarDeriv t).differentiableAt, ?_⟩
    have hderiv_eq : deriv bumpScalarDeriv = bumpScalarSecondDeriv :=
      funext fun t ↦ (hasDerivAt_bumpScalarDeriv t).deriv
    rw [hderiv_eq]
    exact continuous_bumpScalarSecondDeriv
  have h2 : ContDiff ℝ 2 bumpScalar := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_bumpScalar t).differentiableAt, by simp, ?_⟩
    have hderiv_eq : deriv bumpScalar = bumpScalarDeriv :=
      funext fun t ↦ (hasDerivAt_bumpScalar t).deriv
    rwa [hderiv_eq]
  let coord0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap
  have hcomp : bumpPotential = bumpScalar ∘ coord0 := rfl
  rw [hcomp]
  exact h2.comp coord0.contDiff

private lemma isNonDegenerateCriticalPoint_bumpPotential_zero :
    IsNonDegenerateCriticalPoint bumpPotential 0 := by
  let coord0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap
  have hgrad_formula : ∀ x, gradient bumpPotential x = mkFinOne (bumpScalarDeriv (x 0)) := by
    intro x
    have hhas : HasFDerivAt bumpPotential
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (bumpScalarDeriv (x 0))).comp coord0) x := by
      change HasFDerivAt (bumpScalar ∘ coord0)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (bumpScalarDeriv (coord0 x))).comp coord0) x
      exact (hasDerivAt_bumpScalar (coord0 x)).hasFDerivAt.comp x coord0.hasFDerivAt
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
        (mkFinOne (bumpScalarDeriv (x 0))) =
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (bumpScalarDeriv (x 0))).comp coord0 := by
      ext v
      simp [coord0, PiLp.inner_apply, mkFinOne, mul_comm]
    rw [← hdual, ← hasGradientAt_iff_hasFDerivAt] at hhas
    exact hhas.gradient
  have hgrad0 : gradient bumpPotential 0 = 0 := by
    rw [hgrad_formula 0]
    ext i
    fin_cases i
    simp [bumpScalarDeriv]
  have hfderiv0 : fderiv ℝ (gradient bumpPotential) 0 =
      (-800 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    have hgrad_eq : gradient bumpPotential = fun x ↦ mkFinOne (bumpScalarDeriv (x 0)) :=
      funext hgrad_formula
    rw [hgrad_eq]
    let mkCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (fun _ : Fin 1 ↦ (1 : ℝ)))
    have hcomp_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ mkFinOne (bumpScalarDeriv (x 0))) =
        mkCLM ∘ bumpScalarDeriv ∘ coord0 := by
      ext x i
      fin_cases i
      simp [mkCLM, coord0, mkFinOne]
    rw [hcomp_eq]
    have hd_inner : HasFDerivAt (bumpScalarDeriv ∘ coord0)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-800 : ℝ)).comp coord0) 0 := by
      have h0 : bumpScalarSecondDeriv (coord0 0) = -800 := by
        simp [coord0, bumpScalarSecondDeriv]
      have hd := (hasDerivAt_bumpScalarDeriv (coord0 0)).hasFDerivAt
      rw [h0] at hd
      exact hd.comp 0 coord0.hasFDerivAt
    have hd_full := mkCLM.hasFDerivAt.comp 0 hd_inner
    rw [hd_full.fderiv]
    ext v i
    fin_cases i
    simp [mkCLM, coord0, mul_comm]
  refine ⟨hgrad0, ?_⟩
  rw [hfderiv0]
  have hlin : ((-800 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).toLinearMap =
      (-800 : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) :=
    rfl
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
  norm_num

private lemma abs_int_le_of_half_abs_le {k N : ℤ}
    (h : |(k : ℝ) / 2| ≤ (N : ℝ) / 2) :
    -N ≤ k ∧ k ≤ N := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)] at h
  have h1 : ((-N : ℤ) : ℝ) ≤ (k : ℝ) := by
    push_cast
    linarith [neg_abs_le (k : ℝ)]
  have h2 : (k : ℝ) ≤ (N : ℝ) := by linarith [le_abs_self (k : ℝ)]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma hasFiniteLocalComplexity_puncturedHalfIntLattice :
    HasFiniteLocalComplexity puncturedHalfIntLattice := by
  classical
  intro R hR_pos
  let N : ℤ := Int.ceil (2 * R)
  let S_R : Finset (EuclideanSpace ℝ (Fin 1)) :=
    (Finset.Icc (-N) N).image (fun m : ℤ ↦ mkFinOne ((m : ℝ) / 2))
  let F : Finset (Set (EuclideanSpace ℝ (Fin 1))) :=
    S_R.powerset.image (fun A : Finset (EuclideanSpace ℝ (Fin 1)) ↦ (A : Set _))
  refine ⟨F, fun P hP_cluster hP_diam ↦ ?_⟩
  rcases hP_cluster with ⟨K, hK_comp, rfl⟩
  by_cases hne : (K ∩ puncturedHalfIntLattice).Nonempty
  · obtain ⟨p₀, hp₀K, hp₀Λ⟩ := hne
    rcases hp₀Λ with ⟨k₀, _, _, hk₀_eq⟩
    let v : EuclideanSpace ℝ (Fin 1) := -p₀
    let Q : Set (EuclideanSpace ℝ (Fin 1)) := (fun x ↦ x + v) '' (K ∩ puncturedHalfIntLattice)
    have hQ_sub : Q ⊆ (S_R : Set (EuclideanSpace ℝ (Fin 1))) := by
      rintro q ⟨p, ⟨hpK, hpΛ⟩, rfl⟩
      rcases hpΛ with ⟨k, _, _, hk_eq⟩
      have hbdd : Bornology.IsBounded (K ∩ puncturedHalfIntLattice) :=
        hK_comp.isBounded.subset inter_subset_left
      have hdist_le : dist p p₀ ≤ Metric.diam (K ∩ puncturedHalfIntLattice) :=
        Metric.dist_le_diam_of_mem hbdd ⟨hpK, ⟨k, by assumption, by assumption, hk_eq⟩⟩
          ⟨hp₀K, ⟨k₀, by assumption, by assumption, hk₀_eq⟩⟩
      have hpv0 : (p + v) 0 = ((k - k₀ : ℤ) : ℝ) / 2 := by
        simp only [v, PiLp.add_apply, PiLp.neg_apply]
        rw [hk_eq, hk₀_eq]
        push_cast
        ring
      have hdist_lt : |((k - k₀ : ℤ) : ℝ) / 2| ≤ (N : ℝ) / 2 := by
        rw [← hpv0]
        have hdist_eq : |(p + v) 0| = dist p p₀ := by
          rw [fin_one_dist_eq]
          simp [v, sub_eq_add_neg]
        have hltR : dist p p₀ < R := hdist_le.trans_lt hP_diam
        have hceil : 2 * R ≤ (N : ℝ) := Int.le_ceil (2 * R)
        linarith
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨k - k₀, Finset.mem_Icc.mpr (abs_int_le_of_half_abs_le hdist_lt), ?_⟩
      ext i
      fin_cases i
      exact hpv0.symm
    let A : Finset (EuclideanSpace ℝ (Fin 1)) := S_R.filter (· ∈ Q)
    have hA_eq : (A : Set (EuclideanSpace ℝ (Fin 1))) = Q := by
      ext q
      simp only [A, Finset.coe_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      exact fun hq ↦ hQ_sub hq
    refine ⟨Q, Finset.mem_image.mpr ⟨A, Finset.mem_powerset.mpr (Finset.filter_subset _ _), hA_eq⟩,
      ⟨v, rfl⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    refine ⟨∅, Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩,
      ⟨0, by simp⟩⟩

private lemma isClusterRepetitive_puncturedHalfIntLattice :
    IsClusterRepetitive puncturedHalfIntLattice := by
  intro P ⟨K, hK_comp, hP_eq⟩
  obtain ⟨M₀, hM₀⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
  let M : ℕ := Nat.ceil (max M₀ 0)
  have hM_bound : ∀ p ∈ P, |p 0| ≤ (M : ℝ) := by
    intro p hp
    rw [hP_eq] at hp
    have hp_ball := hM₀ hp.1
    rw [mem_closedBall, dist_zero_right, fin_one_norm_eq] at hp_ball
    exact hp_ball.trans ((le_max_left M₀ 0).trans (Nat.le_ceil _))
  refine ⟨2 * (M : ℝ) + 4, by positivity, fun y ↦ ?_⟩
  let n : ℤ := Int.floor (2 * y 0)
  let m : ℤ := if 0 ≤ n then max n (2 * (M : ℤ) + 2) else min n (-(2 * (M : ℤ) + 2))
  let v : EuclideanSpace ℝ (Fin 1) := mkFinOne ((m : ℝ) / 2)
  let Q : Set (EuclideanSpace ℝ (Fin 1)) := (fun x ↦ x + v) '' P
  have hQ_sub_Λ : Q ⊆ puncturedHalfIntLattice := by
    rintro q ⟨p, hpP, rfl⟩
    have hpΛ : p ∈ puncturedHalfIntLattice := (hP_eq ▸ hpP).2
    rcases hpΛ with ⟨k, _, _, hk_eq⟩
    have hp_le : |(k : ℝ) / 2| ≤ ((2 * (M : ℤ) : ℤ) : ℝ) / 2 := by
      have h0 := hM_bound p hpP
      rw [hk_eq] at h0
      push_cast
      linarith
    obtain ⟨hk_lower, hk_upper⟩ := abs_int_le_of_half_abs_le hp_le
    have hkm_ne : k + m ≠ -1 ∧ k + m ≠ 1 := by
      dsimp only [m]
      split_ifs with hn
      · have hm_ge : 2 * (M : ℤ) + 2 ≤ max n (2 * (M : ℤ) + 2) := le_max_right _ _
        omega
      · have hm_le : min n (-(2 * (M : ℤ) + 2)) ≤ -(2 * (M : ℤ) + 2) := min_le_right _ _
        omega
    refine ⟨k + m, hkm_ne.1, hkm_ne.2, ?_⟩
    simp only [PiLp.add_apply, v, mkFinOne_apply]
    rw [hk_eq]
    push_cast
    ring
  have hQ_sub_ball : Q ⊆ ball y (2 * (M : ℝ) + 4) := by
    rintro q ⟨p, hpP, rfl⟩
    rw [mem_ball, fin_one_dist_eq]
    have hp_le : |p 0| ≤ (M : ℝ) := hM_bound p hpP
    have hn_le : (n : ℝ) ≤ 2 * y 0 := Int.floor_le (2 * y 0)
    have hn_lt : 2 * y 0 < (n : ℝ) + 1 := Int.lt_floor_add_one (2 * y 0)
    have hmy_le : |(m : ℝ) / 2 - y 0| ≤ (M : ℝ) + 3 / 2 := by
      have hm_bounds : (n : ℝ) - (2 * (M : ℝ) + 2) ≤ (m : ℝ) ∧
          (m : ℝ) ≤ (n : ℝ) + (2 * (M : ℝ) + 2) := by
        dsimp only [m]
        split_ifs with hn
        · have h1 : (n : ℝ) ≤ ((max n (2 * (M : ℤ) + 2) : ℤ) : ℝ) := by
            exact_mod_cast le_max_left n (2 * (M : ℤ) + 2)
          have h2 : ((max n (2 * (M : ℤ) + 2) : ℤ) : ℝ) ≤ (n : ℝ) + (2 * (M : ℝ) + 2) := by
            exact_mod_cast max_le (by omega) (by omega : 2 * (M : ℤ) + 2 ≤ n + (2 * (M : ℤ) + 2))
          have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
          exact ⟨by linarith, h2⟩
        · have h1 : ((min n (-(2 * (M : ℤ) + 2)) : ℤ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast min_le_left n (-(2 * (M : ℤ) + 2))
          have h2 : (n : ℝ) - (2 * (M : ℝ) + 2) ≤ ((min n (-(2 * (M : ℤ) + 2)) : ℤ) : ℝ) := by
            exact_mod_cast le_min (by omega)
              (by omega : n - (2 * (M : ℤ) + 2) ≤ -(2 * (M : ℤ) + 2))
          have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
          exact ⟨h2, by linarith⟩
      rw [abs_le]
      constructor <;> linarith
    calc
      |(p + v) 0 - y 0| = |p 0 + ((m : ℝ) / 2 - y 0)| := by
        simp only [PiLp.add_apply, v, mkFinOne_apply]
        ring_nf
      _ ≤ |p 0| + |(m : ℝ) / 2 - y 0| := abs_add_le _ _
      _ ≤ (M : ℝ) + ((M : ℝ) + 3 / 2) := add_le_add hp_le hmy_le
      _ < 2 * (M : ℝ) + 4 := by linarith
  have hP_finite : P.Finite := by
    let F_P : Finset (EuclideanSpace ℝ (Fin 1)) :=
      (Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ))).image (fun k : ℤ ↦ mkFinOne ((k : ℝ) / 2))
    refine F_P.finite_toSet.subset fun p hpP ↦ ?_
    have hpΛ : p ∈ puncturedHalfIntLattice := (hP_eq ▸ hpP).2
    rcases hpΛ with ⟨k, _, _, hk_eq⟩
    have hp_le : |(k : ℝ) / 2| ≤ ((2 * (M : ℤ) : ℤ) : ℝ) / 2 := by
      have h0 := hM_bound p hpP
      rw [hk_eq] at h0
      push_cast
      linarith
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨k, Finset.mem_Icc.mpr (abs_int_le_of_half_abs_le hp_le), ?_⟩
    ext i
    fin_cases i
    exact hk_eq.symm
  have hQ_cluster : IsCluster puncturedHalfIntLattice Q :=
    ⟨Q, (hP_finite.image _).isCompact, (Set.inter_eq_left.mpr hQ_sub_Λ).symm⟩
  exact ⟨Q, hQ_cluster, hQ_sub_ball, ⟨v, rfl⟩⟩

private lemma isPatternEquivariant_puncturedHalfIntLattice :
    IsPatternEquivariant puncturedHalfIntLattice bumpPotential := by
  refine ⟨contDiff_bumpPotential.continuous, 3 / 4, by norm_num, fun x y hpatch ↦ ?_⟩
  have hsmall : ∀ a b : EuclideanSpace ℝ (Fin 1),
      (fun p ↦ p - a) '' (puncturedHalfIntLattice ∩ ball a (3 / 4)) =
        (fun p ↦ p - b) '' (puncturedHalfIntLattice ∩ ball b (3 / 4)) →
      |a 0| < 1 / 4 → a = b := by
    intro a b hab ha_lt
    have h0_mem : -a ∈ (fun p ↦ p - a) '' (puncturedHalfIntLattice ∩ ball a (3 / 4)) := by
      refine ⟨0, ⟨⟨0, by decide, by decide, by simp⟩, ?_⟩, zero_sub a⟩
      rw [mem_ball, fin_one_dist_eq]
      simp only [PiLp.zero_apply, zero_sub, abs_neg]
      linarith
    rw [hab] at h0_mem
    rcases h0_mem with ⟨q, ⟨hqΛ, _⟩, hqa⟩
    dsimp only at hqa
    rcases hqΛ with ⟨k, hk_neg1, hk_pos1, hk_eq⟩
    have hba : b 0 = (k : ℝ) / 2 + a 0 := by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hqa
      simp only [PiLp.sub_apply, PiLp.neg_apply] at h0
      rw [hk_eq] at h0
      linarith
    rcases lt_trichotomy k 0 with hk_lt | rfl | hk_gt
    · have hk_le : k ≤ -2 := by omega
      let q' : EuclideanSpace ℝ (Fin 1) := mkFinOne (((k - 1 : ℤ) : ℝ) / 2)
      have hq'Λ : q' ∈ puncturedHalfIntLattice := ⟨k - 1, by omega, by omega, rfl⟩
      have hq'ball : q' ∈ ball b (3 / 4) := by
        rw [mem_ball, fin_one_dist_eq]
        have hdiff : q' 0 - b 0 = -1 / 2 - a 0 := by
          simp only [q', mkFinOne_apply, hba]
          push_cast
          ring
        rw [hdiff]
        have habs : |-1 / 2 - a 0| ≤ 1 / 2 + |a 0| := by
          calc
            |-1 / 2 - a 0| = |(-1 / 2 : ℝ) + (-a 0)| := by ring_nf
            _ ≤ |(-1 / 2 : ℝ)| + |-a 0| := abs_add_le _ _
            _ = 1 / 2 + |a 0| := by norm_num [abs_neg]
        linarith
      have hq'mem : q' - b ∈ (fun p ↦ p - a) '' (puncturedHalfIntLattice ∩ ball a (3 / 4)) := by
        rw [hab]
        exact ⟨q', ⟨hq'Λ, hq'ball⟩, rfl⟩
      rcases hq'mem with ⟨p, ⟨hpΛ, _⟩, hpa⟩
      dsimp only at hpa
      rcases hpΛ with ⟨m, hm_neg1, _, hm_eq⟩
      have hp0 : p 0 = -1 / 2 := by
        have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hpa
        simp only [PiLp.sub_apply, q', mkFinOne_apply] at h0
        rw [hba] at h0
        push_cast at h0
        linarith
      rw [hm_eq] at hp0
      have hm_val : m = -1 := by
        have h2 : (m : ℝ) = (-1 : ℤ) := by push_cast; linarith
        exact_mod_cast h2
      exact absurd hm_val hm_neg1
    · ext i
      fin_cases i
      simp [hba]
    · have hk_ge : 2 ≤ k := by omega
      let q' : EuclideanSpace ℝ (Fin 1) := mkFinOne (((k + 1 : ℤ) : ℝ) / 2)
      have hq'Λ : q' ∈ puncturedHalfIntLattice := ⟨k + 1, by omega, by omega, rfl⟩
      have hq'ball : q' ∈ ball b (3 / 4) := by
        rw [mem_ball, fin_one_dist_eq]
        have hdiff : q' 0 - b 0 = 1 / 2 - a 0 := by
          simp only [q', mkFinOne_apply, hba]
          push_cast
          ring
        rw [hdiff]
        have habs : |1 / 2 - a 0| ≤ 1 / 2 + |a 0| := by
          calc
            |1 / 2 - a 0| = |(1 / 2 : ℝ) + (-a 0)| := by ring_nf
            _ ≤ |(1 / 2 : ℝ)| + |-a 0| := abs_add_le _ _
            _ = 1 / 2 + |a 0| := by norm_num [abs_neg]
        linarith
      have hq'mem : q' - b ∈ (fun p ↦ p - a) '' (puncturedHalfIntLattice ∩ ball a (3 / 4)) := by
        rw [hab]
        exact ⟨q', ⟨hq'Λ, hq'ball⟩, rfl⟩
      rcases hq'mem with ⟨p, ⟨hpΛ, _⟩, hpa⟩
      dsimp only at hpa
      rcases hpΛ with ⟨m, _, hm_pos1, hm_eq⟩
      have hp0 : p 0 = 1 / 2 := by
        have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hpa
        simp only [PiLp.sub_apply, q', mkFinOne_apply] at h0
        rw [hba] at h0
        push_cast at h0
        linarith
      rw [hm_eq] at hp0
      have hm_val : m = 1 := by
        have h2 : (m : ℝ) = (1 : ℤ) := by push_cast; linarith
        exact_mod_cast h2
      exact absurd hm_val hm_pos1
  by_cases hx_lt : |x 0| < 1 / 4
  · rw [hsmall x y hpatch hx_lt]
  · by_cases hy_lt : |y 0| < 1 / 4
    · rw [hsmall y x hpatch.symm hy_lt]
    · have hx_ge : 1 / 4 ≤ |x 0| := not_lt.mp hx_lt
      have hy_ge : 1 / 4 ≤ |y 0| := not_lt.mp hy_lt
      have hx_sq : (1 / 16 : ℝ) ≤ (x 0) ^ 2 := by
        rw [← sq_abs]
        nlinarith
      have hy_sq : (1 / 16 : ℝ) ≤ (y 0) ^ 2 := by
        rw [← sq_abs]
        nlinarith
      have hx_neg : ¬ (0 ≤ 1 - 100 * (x 0) ^ 2) := by linarith
      have hy_neg : ¬ (0 ≤ 1 - 100 * (y 0) ^ 2) := by linarith
      simp [bumpPotential, hx_neg, hy_neg]

/-- Counterexample to the literal cluster-repetitive statement for pattern-equivariant potentials:
the punctured half-integer lattice `puncturedHalfIntLattice` and compactly supported bump
`bumpPotential` satisfy $C^2$ regularity, non-degeneracy at $0$, finite local complexity, cluster
repetitivity, and pattern equivariance, yet `gradient bumpPotential` fails the Aubry criterion. -/
theorem erratum_clusterRepetitive_counterexample :
    ∃ (Λ : Set (EuclideanSpace ℝ (Fin 1))) (f : EuclideanSpace ℝ (Fin 1) → ℝ),
      ContDiff ℝ 2 f ∧
      IsNonDegenerateCriticalPoint f 0 ∧
      HasFiniteLocalComplexity Λ ∧
      IsClusterRepetitive Λ ∧
      IsPatternEquivariant Λ f ∧
      ¬ ∃ O R r m, SatisfiesAubryCriterion (gradient f) O R r m := by
  refine ⟨puncturedHalfIntLattice, bumpPotential, contDiff_bumpPotential,
    isNonDegenerateCriticalPoint_bumpPotential_zero,
    hasFiniteLocalComplexity_puncturedHalfIntLattice,
    isClusterRepetitive_puncturedHalfIntLattice,
    isPatternEquivariant_puncturedHalfIntLattice, ?_⟩
  rintro ⟨O, R, r, m, h⟩
  have hgrad_zero_of_gt : ∀ w : EuclideanSpace ℝ (Fin 1), 1 / 4 < w 0 →
      gradient bumpPotential w = 0 := by
    intro w hw
    have hopen : IsOpen {u : EuclideanSpace ℝ (Fin 1) | 1 / 4 < u 0} :=
      isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
    have hev : bumpPotential =ᶠ[𝓝 w] fun _ ↦ 0 := by
      refine eventually_of_mem (hopen.mem_nhds hw) fun u hu ↦ ?_
      have hu0 : (1 / 4 : ℝ) < u 0 := hu
      have hu_sq : (1 / 16 : ℝ) < (u 0) ^ 2 := by nlinarith
      have hu_neg : ¬ (0 ≤ 1 - 100 * (u 0) ^ 2) := by linarith
      simp [bumpPotential, hu_neg]
    rw [hev.gradient_eq, gradient_fun_const]
  let x : EuclideanSpace ℝ (Fin 1) := mkFinOne (1 + R + r)
  obtain ⟨z, hzO, hz_ball⟩ := h.relatively_dense x
  rw [mem_ball, fin_one_dist_eq] at hz_ball
  have hz_gt : 1 + r < z 0 := by
    have hle : x 0 - z 0 ≤ |z 0 - x 0| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have hx0 : x 0 = 1 + R + r := rfl
    linarith
  let u : EuclideanSpace ℝ (Fin 1) := z
  let v : EuclideanSpace ℝ (Fin 1) := z + mkFinOne r
  have hu_ball : u ∈ closedBall z r := mem_closedBall_self h.r_pos.le
  have hv_ball : v ∈ closedBall z r := by
    rw [mem_closedBall, fin_one_dist_eq]
    have hdiff : v 0 - z 0 = r := by simp [v]
    rw [hdiff, abs_of_pos h.r_pos]
  have hu_gt : 1 / 4 < u 0 := by linarith [h.r_pos]
  have hv_gt : 1 / 4 < v 0 := by
    have hv0 : v 0 = z 0 + r := rfl
    linarith [h.r_pos]
  have hcoerc := h.coercive_on_balls z hzO u hu_ball v hv_ball
  rw [hgrad_zero_of_gt u hu_gt, hgrad_zero_of_gt v hv_gt, sub_self, norm_zero] at hcoerc
  have huv_norm : ‖u - v‖ = r := by
    rw [fin_one_norm_eq]
    have hdiff : (u - v) 0 = -r := by
      simp [u, v]
    rw [hdiff, abs_neg, abs_of_pos h.r_pos]
  rw [huv_norm] at hcoerc
  have hpos : 0 < m * r := mul_pos h.m_pos h.r_pos
  linarith

end PatternEquivariant

/-! ### Section 4.3: Almost-Periodic Functions -/

section AlmostPeriodic

/-- A subset $\Lambda \subseteq \mathbb{R}^d$ is relatively dense if there exists $R > 0$ such
that every open ball $B_R(x)$ intersects $\Lambda$. -/
def IsRelativelyDense {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ R > 0, ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ Λ, y ∈ ball x R

/-- Definitional unfolding of `IsRelativelyDense`. -/
lemma isRelativelyDense_def {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsRelativelyDense Λ ↔
      ∃ R > 0, ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ Λ, y ∈ ball x R :=
  Iff.rfl

/-- Equivalence characterization for `IsRelativelyDense`. -/
@[simp, grind =]
lemma isRelativelyDense_iff {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsRelativelyDense Λ ↔
      ∃ R > 0, ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ Λ, y ∈ ball x R :=
  Iff.rfl

/-- A $C^2$ function $f : \mathbb{R}^d \to \mathbb{R}$ is almost-periodic of class $C^2$ if for
every $\varepsilon > 0$, the set of $\varepsilon$-almost periods in the $C^2(\mathbb{R}^d)$ norm is
relatively dense. -/
def IsC2AlmostPeriodic {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧
  ∀ ε > 0, ∃ Λ : Set (EuclideanSpace ℝ (Fin d)),
    IsRelativelyDense Λ ∧
    ∀ x ∈ Λ, ∃ M0 M1 M2 : ℝ, M0 + M1 + M2 < ε ∧
      (∀ y, |f (y + x) - f y| ≤ M0) ∧
      (∀ y, ‖gradient f (y + x) - gradient f y‖ ≤ M1) ∧
      (∀ y, ‖fderiv ℝ (gradient f) (y + x) - fderiv ℝ (gradient f) y‖ ≤ M2)

/-- Definitional unfolding of `IsC2AlmostPeriodic`. -/
lemma isC2AlmostPeriodic_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsC2AlmostPeriodic f ↔
      ContDiff ℝ 2 f ∧
      ∀ ε > 0, ∃ Λ : Set (EuclideanSpace ℝ (Fin d)),
        IsRelativelyDense Λ ∧
        ∀ x ∈ Λ, ∃ M0 M1 M2 : ℝ, M0 + M1 + M2 < ε ∧
          (∀ y, |f (y + x) - f y| ≤ M0) ∧
          (∀ y, ‖gradient f (y + x) - gradient f y‖ ≤ M1) ∧
          (∀ y, ‖fderiv ℝ (gradient f) (y + x) - fderiv ℝ (gradient f) y‖ ≤ M2) :=
  Iff.rfl

/-- Equivalence characterization for `IsC2AlmostPeriodic`. -/
@[simp, grind =]
lemma isC2AlmostPeriodic_iff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsC2AlmostPeriodic f ↔
      ContDiff ℝ 2 f ∧
      ∀ ε > 0, ∃ Λ : Set (EuclideanSpace ℝ (Fin d)),
        IsRelativelyDense Λ ∧
        ∀ x ∈ Λ, ∃ M0 M1 M2 : ℝ, M0 + M1 + M2 < ε ∧
          (∀ y, |f (y + x) - f y| ≤ M0) ∧
          (∀ y, ‖gradient f (y + x) - gradient f y‖ ≤ M1) ∧
          (∀ y, ‖fderiv ℝ (gradient f) (y + x) - fderiv ℝ (gradient f) y‖ ≤ M2) :=
  Iff.rfl

/-- If $f : \mathbb{R}^d \to \mathbb{R}$ is $C^2$ almost-periodic and admits at least one
non-degenerate critical point, then $\nabla f$ satisfies the Aubry criterion. -/
theorem almostPeriodic_aubry {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hz : ∃ z, IsNonDegenerateCriticalPoint f z)
    (hap : IsC2AlmostPeriodic f) :
    ∃ O R r m, SatisfiesAubryCriterion (gradient f) O R r m := by
  obtain ⟨z, hz_grad, hz_det⟩ := hz
  obtain ⟨_, hgrad_diff, _⟩ := c2_gradient_props hf
  let T := fderiv ℝ (gradient f) z
  obtain ⟨c₀, r₀, hc₀_pos, hr₀_pos, hc₀, hbound_2r, hcoerc_raw⟩ :=
    local_coercivity_near_critical_point hf hz_det (by norm_num : (0 : ℝ) < 1 / 4)
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have h2r_eq : 2 * r = r₀ := by
    dsimp only [r]
    ring
  have hcoerc_2r : ∀ u ∈ closedBall z r₀, ∀ v ∈ closedBall z r₀,
      (3 / 4 : ℝ) * c₀ * ‖u - v‖ ≤ ‖gradient f u - gradient f v‖ := by
    intro u hu v hv
    have hle := hcoerc_raw u hu v hv
    have h34 : (1 - (1 / 4 : ℝ)) * c₀ = (3 / 4 : ℝ) * c₀ := by ring
    rwa [h34] at hle
  have hcl_sub : closure (ball z r) ⊆ closedBall z r₀ :=
    closure_ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have huniq : ∀ w ∈ closure (ball z r), gradient f w = 0 → w = z := by
    intro w hw hgw
    have hw_2r : w ∈ closedBall z r₀ := hcl_sub hw
    have hz_2r : z ∈ closedBall z r₀ := mem_closedBall_self hr₀_pos.le
    have hle := hcoerc_2r w hw_2r z hz_2r
    rw [hgw, hz_grad, sub_zero, norm_zero] at hle
    have hpos : 0 < (3 / 4 : ℝ) * c₀ := by positivity
    have hnorm0 : ‖w - z‖ ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)
  have hfrontier_lb : ∀ w ∈ frontier (ball z r),
      (3 / 4 : ℝ) * c₀ * r ≤ ‖gradient f w‖ := by
    intro w hw
    rw [isOpen_ball.frontier_eq] at hw
    have hw_2r : w ∈ closedBall z r₀ := hcl_sub hw.1
    have hz_2r : z ∈ closedBall z r₀ := mem_closedBall_self hr₀_pos.le
    have hle := hcoerc_2r w hw_2r z hz_2r
    rw [hz_grad, sub_zero] at hle
    have hr_le : r ≤ ‖w - z‖ := by
      have hnot := hw.2
      rw [mem_ball, dist_eq_norm, not_lt] at hnot
      exact hnot
    have hpos : 0 ≤ (3 / 4 : ℝ) * c₀ := by positivity
    calc
      (3 / 4 : ℝ) * c₀ * r ≤ (3 / 4 : ℝ) * c₀ * ‖w - z‖ := mul_le_mul_of_nonneg_left hr_le hpos
      _ ≤ ‖gradient f w‖ := hle
  have hdeg_ne : TauCeti.brouwerDegree (gradient f) (ball z r) 0 ≠ 0 := by
    have hdeg_eq := TauCeti.brouwerDegree_eq_sign_det_of_unique isOpen_ball isBounded_ball
      hgrad_diff.continuous.continuousOn (mem_ball_self hr_pos) hz_grad huniq
      (hgrad_diff z).hasFDerivAt hz_det
    rw [hdeg_eq]
    rcases lt_trichotomy T.det 0 with hlt | heq | hgt
    · simp [T, hlt]
    · exact absurd heq hz_det
    · simp [T, hgt]
  let ε : ℝ := min ((3 / 4 : ℝ) * c₀ * r) (c₀ / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨Λ, ⟨R₀, hR₀_pos, hR₀⟩, hΛ_ap⟩ := hap.2 ε hε_pos
  let O : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | gradient f y = 0 ∧
      ∀ u ∈ closedBall y r, ∀ v ∈ closedBall y r,
        (c₀ / 2) * ‖u - v‖ ≤ ‖gradient f u - gradient f v‖}
  refine ⟨O, R₀ + r, r, c₀ / 2, hgrad_diff.continuous, add_pos hR₀_pos hr_pos, hr_pos,
    half_pos hc₀_pos, ?_, fun _ hy ↦ hy.1, fun _ hy ↦ hy.2⟩
  intro w
  obtain ⟨x, hxΛ, hx_ball⟩ := hR₀ (w - z)
  obtain ⟨M0, M1, M2, hM_sum, hM0, hM1, hM2⟩ := hΛ_ap x hxΛ
  have hM0_nonneg : 0 ≤ M0 := (abs_nonneg _).trans (hM0 0)
  have hM1_nonneg : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0)
  have hM2_nonneg : 0 ≤ M2 := (norm_nonneg _).trans (hM2 0)
  have hM1_lt : M1 < (3 / 4 : ℝ) * c₀ * r := by
    have hle : M1 ≤ M0 + M1 + M2 := by linarith
    exact hle.trans_lt (hM_sum.trans_le (min_le_left _ _))
  have hM2_lt : M2 < c₀ / 4 := by
    have hle : M2 ≤ M0 + M1 + M2 := by linarith
    exact hle.trans_lt (hM_sum.trans_le (min_le_right _ _))
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun u ↦ gradient f (u + x)
  have hg_cont : ContinuousOn g (closure (ball z r)) :=
    (hgrad_diff.continuous.comp (continuous_id.add continuous_const)).continuousOn
  have hrouche : ∀ u ∈ frontier (ball z r), ‖g u - gradient f u‖ < ‖gradient f u - 0‖ := by
    intro u hu
    rw [sub_zero]
    exact lt_of_le_of_lt (hM1 u) (hM1_lt.trans_le (hfrontier_lb u hu))
  have hdeg_g : TauCeti.brouwerDegree g (ball z r) 0 ≠ 0 := by
    rw [← TauCeti.brouwerDegree_eq_of_norm_sub_lt isOpen_ball isBounded_ball
      hgrad_diff.continuous.continuousOn hg_cont hrouche]
    exact hdeg_ne
  obtain ⟨zg, hzg_ball, hzg_zero⟩ :=
    TauCeti.exists_mem_and_eq_of_brouwerDegree_ne_zero hdeg_g
  refine ⟨zg + x, ⟨hzg_zero, ?_⟩, ?_⟩
  · have hbound_y : ∀ u ∈ closedBall (zg + x) r,
        ‖fderiv ℝ (gradient f) u - T‖ ≤ (1 / 2 : ℝ) * c₀ := by
      intro u hu
      have hu_sub : u - x ∈ closedBall z r₀ := by
        rw [mem_closedBall, dist_eq_norm] at hu ⊢
        rw [mem_ball, dist_eq_norm] at hzg_ball
        have heq : (u - x) - z = (u - (zg + x)) + (zg - z) := by abel
        rw [heq]
        have htri := norm_add_le (u - (zg + x)) (zg - z)
        linarith
      have h1 : ‖fderiv ℝ (gradient f) u - fderiv ℝ (gradient f) (u - x)‖ ≤ M2 := by
        have heq : (u - x) + x = u := sub_add_cancel u x
        have h := hM2 (u - x)
        rwa [heq] at h
      have h2 := hbound_2r (u - x) hu_sub
      have htri : ‖fderiv ℝ (gradient f) u - T‖ ≤
          ‖fderiv ℝ (gradient f) u - fderiv ℝ (gradient f) (u - x)‖ +
            ‖fderiv ℝ (gradient f) (u - x) - T‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
    intro u hu v hv
    have hle := coercivity_on_closedBall_of_fderiv_sub_le hgrad_diff T hc₀ hbound_y hu hv
    have hhalf : (1 - (1 / 2 : ℝ)) * c₀ = c₀ / 2 := by ring
    rwa [hhalf] at hle
  · rw [mem_ball, dist_eq_norm] at hx_ball hzg_ball ⊢
    have heq : (zg + x) - w = (zg - z) + (x - (w - z)) := by abel
    rw [heq]
    have htri := norm_add_le (zg - z) (x - (w - z))
    linarith

end AlmostPeriodic

end Papers.arxiv_2501_12142
