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

public import Papers.arxiv_2502_17974.ParetoDefs
public import PaperLib.Optimization.VariationalAnalysis.AsymptoticFunction

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Solution Existence and Weak Sharp Minima at Infinity (`arXiv:2502.17974v2`)

Existence, compactness, scalarized coercivity, achievement-function linear lower growth, weak
sharp minima at infinity, Pareto nonemptiness and boundedness, and the planar nonclosed Pareto-set
counterexample for nonconvex vector optimization from `arXiv:2502.17974v2` under standard Lean
axioms.

## Main declarations

- Unboundedness filter non-vacuity: `exists_mem_diff_ball_of_not_isBounded`,
  `comap_norm_atTop_inf_principal_neBot_of_not_isBounded`.
- Attainment, coercivity, weak Pareto compactness, and weak sharp minima at infinity:
  `nonempty_and_isCompact_argmin_coord_of_horizonKernel_iUnion`,
  `isBoundedBelowOn_of_horizonKernel_iUnion`,
  `nonempty_and_isCompact_scalarizedSolSet_of_horizonKernel_iUnion`,
  `weakParetoSolSet_nonempty_of_horizonKernel_iUnion`,
  `tendsto_scalarizedObj_atTop_of_horizonKernel_iUnion`,
  `isBounded_weakParetoSolSet_of_horizonKernel_iUnion`,
  `isCompact_weakParetoSolSet_of_horizonKernel_iUnion`,
  `exists_pos_linear_lower_bound_achievementFun_of_horizonKernel_iUnion`,
  `exists_weak_sharp_min_at_infinity_of_horizonKernel_iUnion`,
  `coercivity_and_weak_sharp_minima_of_horizonKernel_iUnion`.
- Strict Pareto existence and boundedness:
  `paretoSolSet_nonempty_and_isBounded_of_horizonKernel_iUnion`.
- Planar nonclosed Pareto-set witness: `nonclosedParetoConstraintSet`, `nonclosedParetoObj`,
  `isClosed_nonclosedParetoConstraintSet`, `not_isBounded_nonclosedParetoConstraintSet`,
  `nonclosedParetoConstraintSet_nonempty`, `not_convex_nonclosedParetoConstraintSet`,
  `horizonKernel_nonclosedParetoObj_fst`, `horizonKernel_nonclosedParetoObj_snd`,
  `asymptoticCone_nonclosedParetoConstraintSet`,
  `asymptoticCone_inter_horizonKernel_nonclosedPareto`, `paretoSolSet_nonclosedPareto`,
  `not_isClosed_paretoSolSet_nonclosedPareto`.

## Source correspondence

Anchored to `Arxiv_v2.tex` (`arXiv:2502.17974v2`):
- `\label{weak-sharp-Thrm}` and `\label{equa-CQ}` (`Arxiv_v2.tex:356-531`):
  `nonempty_and_isCompact_argmin_coord_of_horizonKernel_iUnion`,
  `isBoundedBelowOn_of_horizonKernel_iUnion`,
  `nonempty_and_isCompact_scalarizedSolSet_of_horizonKernel_iUnion`,
  `weakParetoSolSet_nonempty_of_horizonKernel_iUnion`,
  `tendsto_scalarizedObj_atTop_of_horizonKernel_iUnion`,
  `isBounded_weakParetoSolSet_of_horizonKernel_iUnion`,
  `isCompact_weakParetoSolSet_of_horizonKernel_iUnion`,
  `exists_weak_sharp_min_at_infinity_of_horizonKernel_iUnion`,
  `coercivity_and_weak_sharp_minima_of_horizonKernel_iUnion`.
- `\label{equa-3-new}` (`Arxiv_v2.tex:429-469`):
  `exists_pos_linear_lower_bound_achievementFun_of_horizonKernel_iUnion`.
- Strict Pareto existence and boundedness (`Arxiv_v2.tex:534-543`):
  `paretoSolSet_nonempty_and_isBounded_of_horizonKernel_iUnion`.
- `\label{Example 3.1}` and `\label{Fig_1}` (`Arxiv_v2.tex:544-565`):
  `nonclosedParetoConstraintSet`, `nonclosedParetoObj`,
  `asymptoticCone_inter_horizonKernel_nonclosedPareto`, `paretoSolSet_nonclosedPareto`,
  `not_isClosed_paretoSolSet_nonclosedPareto`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_17974

open Filter Set Topology VariationalAnalysis

/-! ### Unbounded Constraint Sets and Norm-Divergence Filter Non-Vacuity -/

section UnboundedFilter
variable {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}

/-- An unbounded subset of Euclidean space meets the complement of every open ball around `0`. -/
theorem exists_mem_diff_ball_of_not_isBounded (hX : ¬ Bornology.IsBounded X) (R : ℝ) :
    (X \ Metric.ball 0 R).Nonempty := by
  by_contra hnot; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hnot
  exact hX (Metric.isBounded_ball.subset hnot)

/-- The norm-diverging filter restricted to an unbounded Euclidean set is nontrivial. -/
theorem comap_norm_atTop_inf_principal_neBot_of_not_isBounded (hX : ¬ Bornology.IsBounded X) :
    (Filter.comap norm Filter.atTop ⊓ Filter.principal X).NeBot := by
  rw [Filter.inf_principal_neBot_iff]; intro U hU
  rcases Filter.mem_comap.mp hU with ⟨V, hV, hpre⟩
  rcases Filter.mem_atTop_sets.mp hV with ⟨R, hR⟩
  rcases exists_mem_diff_ball_of_not_isBounded hX R with ⟨x, hxX, hxB⟩
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hxB
  exact ⟨x, hpre (hR ‖x‖ hxB), hxX⟩

end UnboundedFilter

/-! ### Coercivity, Solution Existence, and Weak Sharp Minima at Infinity -/

section ExistenceAndWeakSharp
variable {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

private lemma horizonKernel_coord_inter_subset_zero
    (hCQ : asymptoticCone ℝ X ∩ (⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0})
    (i : Fin m) :
    asymptoticCone ℝ X ∩ horizonKernel (fun x ↦ (f x i : EReal)) ⊆ {0} :=
  (inter_subset_inter_right _
    (subset_iUnion (fun j : Fin m ↦ horizonKernel (fun x ↦ (f x j : EReal))) i)).trans hCQ.subset

private lemma horizonKernel_scalarizedObj_inter_subset_zero
    (hCQ : asymptoticCone ℝ X ∩ (⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0})
    {lam : Fin m → ℝ} (hlam : lam ∈ unitSimplex m) :
    asymptoticCone ℝ X ∩ horizonKernel (fun x ↦ (scalarizedObj lam f x : EReal)) ⊆ {0} := by
  rintro d ⟨hdX, hdK⟩; rw [mem_singleton_iff]; by_contra hd0
  have hpos : ∀ i : Fin m, lam i ≠ 0 → 0 < asymptoticFunction (fun x ↦ (f x i : EReal)) d :=
    fun i _ ↦ by
      by_contra hle; rw [not_lt] at hle
      have hmem : d ∈ asymptoticCone ℝ X ∩
          (⋃ j : Fin m, horizonKernel (fun x ↦ (f x j : EReal))) :=
        ⟨hdX, mem_iUnion.mpr ⟨i, mem_horizonKernel_iff.mpr hle⟩⟩
      rw [hCQ, mem_singleton_iff] at hmem; exact hd0 hmem
  have hsum_pos := asymptoticFunction_sum_mul_pos (mem_unitSimplex_iff.mp hlam).1 hpos
    (exists_pos_of_mem_unitSimplex hlam)
  simp only [← scalarizedObj_apply] at hsum_pos
  exact not_le_of_gt hsum_pos (mem_horizonKernel_iff.mp hdK)

private lemma lowerSemicontinuous_scalarizedObj
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    {lam : Fin m → ℝ} (hlam : lam ∈ unitSimplex m) :
    LowerSemicontinuous (scalarizedObj lam f) := by
  rw [funext (scalarizedObj_apply lam f)]
  exact lowerSemicontinuous_sum fun i _ ↦
    (continuous_const.mul continuous_id).comp_lowerSemicontinuous (hf_lsc i)
      fun _ _ hab ↦ mul_le_mul_of_nonneg_left hab ((mem_unitSimplex_iff.mp hlam).1 i)

/-- Trivial intersection of the asymptotic cone of `X` with the union of coordinate horizon
kernels implies nonemptiness and compactness of each coordinate minimizer set on `X`. -/
theorem nonempty_and_isCompact_argmin_coord_of_horizonKernel_iUnion
    (hX_cl : IsClosed X) (hX_ne : X.Nonempty)
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    (hCQ : asymptoticCone ℝ X ∩ (⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0})
    (i : Fin m) :
    {x ∈ X | IsMinOn (fun z ↦ f z i) X x}.Nonempty ∧
      IsCompact {x ∈ X | IsMinOn (fun z ↦ f z i) X x} :=
  nonempty_and_isCompact_argmin_of_horizonKernel_inter hX_cl hX_ne (hf_lsc i)
    (horizonKernel_coord_inter_subset_zero hCQ i)

/-- Under the asymptotic horizon-kernel qualification condition on a nonempty closed set `X`, a
componentwise lower semicontinuous vector objective is bounded from below on `X` relative to the
nonnegative orthant. -/
theorem isBoundedBelowOn_of_horizonKernel_iUnion
    (hX_cl : IsClosed X) (hX_ne : X.Nonempty)
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    (hCQ : asymptoticCone ℝ X ∩ (⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0}) :
    IsBoundedBelowOn X f := by
  choose xMin _ hxMin using fun i : Fin m ↦
    (nonempty_and_isCompact_argmin_coord_of_horizonKernel_iUnion hX_cl hX_ne hf_lsc hCQ i).1
  exact isBoundedBelowOn_iff_exists_forall_le.mpr
    ⟨WithLp.toLp 2 (fun i ↦ f (xMin i) i), fun _ hx i ↦ hxMin i hx⟩

/-- For every weight vector `lam` in the unit simplex, the scalarized minimization problem over
`X` has a nonempty compact solution set under the horizon-kernel qualification condition. -/
theorem nonempty_and_isCompact_scalarizedSolSet_of_horizonKernel_iUnion
    (hX_cl : IsClosed X) (hX_ne : X.Nonempty)
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    (hCQ : asymptoticCone ℝ X ∩ (⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0})
    {lam : Fin m → ℝ} (hlam : lam ∈ unitSimplex m) :
    (scalarizedSolSet X f lam).Nonempty ∧ IsCompact (scalarizedSolSet X f lam) := by
  rw [scalarizedSolSet_def]
  exact nonempty_and_isCompact_argmin_of_horizonKernel_inter hX_cl hX_ne
    (lowerSemicontinuous_scalarizedObj hf_lsc hlam)
    (horizonKernel_scalarizedObj_inter_subset_zero hCQ hlam)

/-- Under the asymptotic horizon-kernel qualification condition, the weak Pareto solution set on a
nonempty closed constraint set `X` is nonempty. -/
theorem weakParetoSolSet_nonempty_of_horizonKernel_iUnion [NeZero m]
    (hX_cl : IsClosed X) (hX_ne : X.Nonempty)
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    (hCQ : asymptoticCone ℝ X ∩ (⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0}) :
    (weakParetoSolSet X f).Nonempty := by
  rcases unitSimplex_nonempty m with ⟨lam, hlam⟩
  rcases (nonempty_and_isCompact_scalarizedSolSet_of_horizonKernel_iUnion
    hX_cl hX_ne hf_lsc hCQ hlam).1 with ⟨x₀, hx₀⟩
  exact ⟨x₀, iUnion_scalarizedSolSet_subset_weakParetoSolSet X f
    (mem_iUnion₂.mpr ⟨lam, hlam, hx₀⟩)⟩

/-- Every simplex-weighted scalarization of `f` is norm-coercive along `X` under the asymptotic
horizon-kernel qualification condition. -/
theorem tendsto_scalarizedObj_atTop_of_horizonKernel_iUnion
    (hCQ : asymptoticCone ℝ X ∩ (⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0})
    {lam : Fin m → ℝ} (hlam : lam ∈ unitSimplex m) :
    Filter.Tendsto (scalarizedObj lam f)
      (Filter.comap norm Filter.atTop ⊓ Filter.principal X) Filter.atTop :=
  tendsto_atTop_on_of_horizonKernel_inter (horizonKernel_scalarizedObj_inter_subset_zero hCQ hlam)

/-- Under the asymptotic horizon-kernel qualification condition, the weak Pareto solution set of
`f` on `X` is bounded. -/
theorem isBounded_weakParetoSolSet_of_horizonKernel_iUnion
    (hCQ : asymptoticCone ℝ X ∩ (⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0}) :
    Bornology.IsBounded (weakParetoSolSet X f) := by
  by_contra hnot
  have hstep : ∀ k : ℕ, ∃ xk ∈ weakParetoSolSet X f, (k : ℝ) + 1 ≤ ‖xk‖ := fun k ↦ by
    rcases exists_mem_diff_ball_of_not_isBounded hnot ((k : ℝ) + 1) with ⟨xk, hxkW, hxkB⟩
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hxkB; exact ⟨xk, hxkW, hxkB⟩
  choose xSeq hxW hnorm using hstep
  have hx_pos : ∀ k : ℕ, 0 < ‖xSeq k‖ := fun k ↦ lt_of_lt_of_le (by positivity) (hnorm k)
  have hx₀ : xSeq 0 ∈ X := weakParetoSolSet_subset X f (hxW 0)
  choose iSeq hi_le using fun k : ℕ ↦
    (mem_weakParetoSolSet_iff_exists_le.mp (hxW k)).2 (xSeq 0) hx₀
  let uSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖xSeq k‖⁻¹ • xSeq k
  have hu_sph : ∀ k : ℕ, uSeq k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hx_pos k).le),
      inv_mul_cancel₀ (hx_pos k).ne']
  rcases (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).isSeqCompact hu_sph with
    ⟨d, hd_sph, φ, hφ_mono, hφ_lim⟩
  obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber (fun k : ℕ ↦ iSeq (φ k))
  have hfreq : ∃ᶠ k in atTop, iSeq (φ k) = i₀ :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hi₀_inf)
  rcases Filter.extraction_of_frequently_atTop hfreq with ⟨ψ, hψ_mono, hψ_eq⟩
  let sub : ℕ → ℕ := φ ∘ ψ
  have hsub_mono : StrictMono sub := hφ_mono.comp hψ_mono
  let tSeq : ℕ → ℝ := fun k ↦ ‖xSeq (sub k)‖
  have ht_tend : Tendsto tSeq atTop atTop := tendsto_atTop_mono (fun k ↦ hnorm (sub k))
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp hsub_mono.tendsto_atTop)
  have hd_tend : Tendsto (fun k ↦ uSeq (sub k)) atTop (𝓝 d) := hφ_lim.comp hψ_mono.tendsto_atTop
  have hd_cone : d ∈ asymptoticCone ℝ X := mem_asymptoticCone_iff_seq.mpr
    ⟨tSeq, fun k ↦ xSeq (sub k), fun k ↦ weakParetoSolSet_subset X f (hxW (sub k)), ht_tend,
      hd_tend⟩
  have hprod : ∀ k : ℕ, tSeq k • uSeq (sub k) = xSeq (sub k) := fun k ↦ by
    simp [tSeq, uSeq, smul_smul, mul_inv_cancel₀ (hx_pos (sub k)).ne']
  have hd_kern : d ∈ horizonKernel (fun x ↦ (f x i₀ : EReal)) := by
    refine mem_horizonKernel_iff.mpr ((asymptoticFunction_le_liminf _ ht_tend hd_tend).trans ?_)
    have hq : ∀ k : ℕ, ((f (tSeq k • uSeq (sub k)) i₀ : EReal) / (tSeq k : EReal)) ≤
        (((f (xSeq 0) i₀ * (tSeq k)⁻¹ : ℝ)) : EReal) := fun k ↦ by
      rw [hprod k, ← EReal.coe_div, EReal.coe_le_coe_iff, div_eq_mul_inv]
      have hle : f (xSeq (sub k)) i₀ ≤ f (xSeq 0) i₀ := by
        simpa [sub, hψ_eq k] using hi_le (sub k)
      exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (hx_pos (sub k)).le)
    have hz : Tendsto (fun k ↦ (((f (xSeq 0) i₀ * (tSeq k)⁻¹ : ℝ)) : EReal)) atTop
        (𝓝 (0 : EReal)) :=
      EReal.tendsto_coe.mpr <| by simpa using ht_tend.inv_tendsto_atTop.const_mul (f (xSeq 0) i₀)
    exact (liminf_le_liminf (Eventually.of_forall hq)).trans hz.liminf_eq.le
  have hd_zero : d = 0 :=
    mem_singleton_iff.mp (hCQ.subset ⟨hd_cone, mem_iUnion.mpr ⟨i₀, hd_kern⟩⟩)
  rw [hd_zero, mem_sphere_zero_iff_norm, norm_zero] at hd_sph
  exact zero_ne_one hd_sph

/-- Under closedness of `X`, componentwise lower semicontinuity of `f`, and the asymptotic
horizon-kernel qualification condition, the weak Pareto solution set is compact. -/
theorem isCompact_weakParetoSolSet_of_horizonKernel_iUnion
    (hX_cl : IsClosed X) (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    (hCQ : asymptoticCone ℝ X ∩ (⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0}) :
    IsCompact (weakParetoSolSet X f) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_weakParetoSolSet hX_cl hf_lsc)
    (isBounded_weakParetoSolSet_of_horizonKernel_iUnion hCQ)

/-- Under the asymptotic horizon-kernel qualification condition, the achievement function admits a
positive linear lower bound in `‖x‖` outside a ball around the origin. -/
theorem exists_pos_linear_lower_bound_achievementFun_of_horizonKernel_iUnion [NeZero m]
    (hX_cl : IsClosed X) (hX_ne : X.Nonempty)
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    (hCQ : asymptoticCone ℝ X ∩ (⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0}) :
    ∃ c₁ > 0, ∃ R > 0, ∀ x ∈ X \ Metric.ball 0 R, c₁ * ‖x‖ ≤ achievementFun X f x := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  choose γF hγF RF hRF hbound using fun i : Fin m ↦
    exists_pos_linear_lower_bound_of_horizonKernel_inter
      (horizonKernel_coord_inter_subset_zero hCQ i)
  let γ : ℝ := Finset.univ.inf' Finset.univ_nonempty γF
  have hγ : 0 < γ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hγF i
  let R₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty RF
  have hR₀ : 0 < R₀ :=
    lt_of_lt_of_le (hRF (0 : Fin m)) (Finset.le_sup' RF (Finset.mem_univ (0 : Fin m)))
  have hB := isBoundedBelowOn_of_horizonKernel_iUnion hX_cl hX_ne hf_lsc hCQ
  rcases hX_ne with ⟨y₀, hy₀⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f y₀ i)
  refine ⟨γ / 2, half_pos hγ, max R₀ (2 * |M| / γ), lt_of_lt_of_le hR₀ (le_max_left _ _),
    fun x ⟨hxX, hxB⟩ ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hxB
  have hxR₀ : R₀ ≤ ‖x‖ := (le_max_left _ _).trans hxB
  have hxM : 2 * M ≤ γ * ‖x‖ := by
    have h1 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hxB) hγ.le
    rw [mul_div_cancel₀ _ hγ.ne'] at h1; linarith [le_abs_self M]
  have hpsi_ge : γ * ‖x‖ - M ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f x i - f y₀ i) := by
    refine Finset.le_inf' Finset.univ_nonempty (fun i ↦ f x i - f y₀ i) fun i _ ↦ ?_
    have hxi : γ * ‖x‖ ≤ f x i :=
      (mul_le_mul_of_nonneg_right (Finset.inf'_le γF (Finset.mem_univ i)) (norm_nonneg x)).trans
        (hbound i x hxX ((Finset.le_sup' RF (Finset.mem_univ i)).trans hxR₀))
    linarith [Finset.le_sup' (fun j ↦ f y₀ j) (Finset.mem_univ i)]
  have hpsi_le : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f x i - f y₀ i) ≤
      achievementFun X f x := by
    rw [achievementFun_apply]
    exact le_csSup (bddAbove_achievementFun_image hB x) (mem_image_of_mem _ hy₀)
  linarith

/-- Under closedness of `X`, componentwise lower semicontinuity of `f`, and the asymptotic
horizon-kernel qualification condition, the vector optimization problem admits a weak sharp
minimum at infinity relative to its weak Pareto solution set. -/
theorem exists_weak_sharp_min_at_infinity_of_horizonKernel_iUnion [NeZero m]
    (hX_cl : IsClosed X) (hX_ne : X.Nonempty)
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    (hCQ : asymptoticCone ℝ X ∩ (⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0}) :
    ∃ c > 0, ∃ R > 0, ∀ x ∈ X \ Metric.ball 0 R,
      c * Metric.infDist x (weakParetoSolSet X f) ≤
        Metric.infDist (f x) (f '' weakParetoSolSet X f) := by
  have hB := isBoundedBelowOn_of_horizonKernel_iUnion hX_cl hX_ne hf_lsc hCQ
  have hSol := weakParetoSolSet_nonempty_of_horizonKernel_iUnion hX_cl hX_ne hf_lsc hCQ
  have hComp := isCompact_weakParetoSolSet_of_horizonKernel_iUnion hX_cl hf_lsc hCQ
  rcases exists_pos_linear_lower_bound_achievementFun_of_horizonKernel_iUnion
    hX_cl hX_ne hf_lsc hCQ with ⟨c₁, hc₁, R₁, hR₁, hClaim1⟩
  rcases exists_pos_half_infDist_weakParetoSolSet_le_norm hSol hComp with ⟨R₂, _, hClaim3⟩
  refine ⟨c₁ / 2, half_pos hc₁, max R₁ R₂, lt_of_lt_of_le hR₁ (le_max_left _ _),
    fun x ⟨hxX, hxB⟩ ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hxB
  have hxB₁ : x ∉ Metric.ball 0 R₁ := by
    rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (le_max_left _ _).trans hxB
  have hstep1 : (c₁ / 2) * Metric.infDist x (weakParetoSolSet X f) ≤ c₁ * ‖x‖ := by
    linarith [mul_le_mul_of_nonneg_left (hClaim3 x ((le_max_right _ _).trans hxB)) hc₁.le]
  exact hstep1.trans ((hClaim1 x ⟨hxX, hxB₁⟩).trans
    (achievementFun_le_infDist_image_weakParetoSolSet hB hSol x))

/-- Combined coercivity, attainment, weak Pareto compactness, and weak sharp minima at infinity
under the asymptotic horizon-kernel qualification condition. -/
theorem coercivity_and_weak_sharp_minima_of_horizonKernel_iUnion [NeZero m]
    (hX_cl : IsClosed X) (hX_ne : X.Nonempty)
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    (hCQ : asymptoticCone ℝ X ∩ (⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0}) :
    ((∀ i : Fin m, {x ∈ X | IsMinOn (fun z ↦ f z i) X x}.Nonempty ∧
        IsCompact {x ∈ X | IsMinOn (fun z ↦ f z i) X x}) ∧
      IsBoundedBelowOn X f) ∧
    ((∀ lam ∈ unitSimplex m, (scalarizedSolSet X f lam).Nonempty ∧
        IsCompact (scalarizedSolSet X f lam)) ∧
      (weakParetoSolSet X f).Nonempty) ∧
    (∀ lam ∈ unitSimplex m,
      Filter.Tendsto (scalarizedObj lam f)
        (Filter.comap norm Filter.atTop ⊓ Filter.principal X) Filter.atTop) ∧
    IsCompact (weakParetoSolSet X f) ∧
    (∃ c > 0, ∃ R > 0, ∀ x ∈ X \ Metric.ball 0 R,
      c * Metric.infDist x (weakParetoSolSet X f) ≤
        Metric.infDist (f x) (f '' weakParetoSolSet X f)) :=
  ⟨⟨nonempty_and_isCompact_argmin_coord_of_horizonKernel_iUnion hX_cl hX_ne hf_lsc hCQ,
      isBoundedBelowOn_of_horizonKernel_iUnion hX_cl hX_ne hf_lsc hCQ⟩,
    ⟨fun _ hlam ↦ nonempty_and_isCompact_scalarizedSolSet_of_horizonKernel_iUnion
        hX_cl hX_ne hf_lsc hCQ hlam,
      weakParetoSolSet_nonempty_of_horizonKernel_iUnion hX_cl hX_ne hf_lsc hCQ⟩,
    fun _ hlam ↦ tendsto_scalarizedObj_atTop_of_horizonKernel_iUnion hCQ hlam,
    isCompact_weakParetoSolSet_of_horizonKernel_iUnion hX_cl hf_lsc hCQ,
    exists_weak_sharp_min_at_infinity_of_horizonKernel_iUnion hX_cl hX_ne hf_lsc hCQ⟩

/-- Under closedness of `X`, componentwise lower semicontinuity of `f`, and the asymptotic
horizon-kernel qualification condition, the strict Pareto solution set is nonempty and bounded. -/
theorem paretoSolSet_nonempty_and_isBounded_of_horizonKernel_iUnion [NeZero m]
    (hX_cl : IsClosed X) (hX_ne : X.Nonempty)
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    (hCQ : asymptoticCone ℝ X ∩ (⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0}) :
    (paretoSolSet X f).Nonempty ∧ Bornology.IsBounded (paretoSolSet X f) := by
  rcases openUnitSimplex_nonempty m with ⟨lam, hlam⟩
  rcases mem_openUnitSimplex_iff.mp hlam with ⟨hlam_pos, hlam_sum⟩
  have hlam_unit : lam ∈ unitSimplex m :=
    mem_unitSimplex_iff.mpr ⟨fun i ↦ (hlam_pos i).le, hlam_sum⟩
  rcases (nonempty_and_isCompact_scalarizedSolSet_of_horizonKernel_iUnion
    hX_cl hX_ne hf_lsc hCQ hlam_unit).1 with ⟨x₀, hx₀⟩
  refine ⟨⟨x₀, iUnion_openUnitSimplex_scalarizedSolSet_subset_paretoSolSet X f
    (mem_iUnion₂.mpr ⟨lam, hlam, hx₀⟩)⟩,
    (isBounded_weakParetoSolSet_of_horizonKernel_iUnion hCQ).subset
      (paretoSolSet_subset_weakParetoSolSet X f)⟩

end ExistenceAndWeakSharp

/-! ### Planar Nonconvex Unbounded Counterexample with Nonclosed Pareto Solution Set -/

section NonclosedParetoExample

/-- Piecewise-linear closed unbounded nonconvex subset of `ℝ²` consisting of two segments and an
unbounded ray. -/
def nonclosedParetoConstraintSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | -1 ≤ x 0 ∧ x 0 ≤ 0 ∧ x 1 = 1} ∪
    {x | x 0 + x 1 = 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1} ∪
    {x | x 0 - x 1 = 1 ∧ 1 ≤ x 0}

theorem nonclosedParetoConstraintSet_def :
    nonclosedParetoConstraintSet =
      {x | -1 ≤ x 0 ∧ x 0 ≤ 0 ∧ x 1 = 1} ∪
        {x | x 0 + x 1 = 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1} ∪
        {x | x 0 - x 1 = 1 ∧ 1 ≤ x 0} := by rfl

@[simp, grind =] theorem mem_nonclosedParetoConstraintSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ nonclosedParetoConstraintSet ↔
      ((-1 ≤ x 0 ∧ x 0 ≤ 0 ∧ x 1 = 1) ∨ (x 0 + x 1 = 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1)) ∨
        (x 0 - x 1 = 1 ∧ 1 ≤ x 0) := by rfl

/-- Identity planar vector objective `x ↦ x` for the nonclosed Pareto-set witness. -/
def nonclosedParetoObj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
theorem nonclosedParetoObj_def : nonclosedParetoObj = id := by rfl
@[simp, grind =] theorem nonclosedParetoObj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    nonclosedParetoObj x = x := by rfl

private lemma nonclosedParetoConstraintSet_bounds {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ nonclosedParetoConstraintSet) :
    -1 ≤ x 0 ∧ -2 ≤ x 0 - x 1 ∧ x 0 - x 1 ≤ 1 := by
  rcases mem_nonclosedParetoConstraintSet_iff.mp hx with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2⟩
  · exact ⟨h1, by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith, by linarith⟩

/-- The piecewise-linear constraint set `nonclosedParetoConstraintSet` is closed in `ℝ²`. -/
theorem isClosed_nonclosedParetoConstraintSet : IsClosed nonclosedParetoConstraintSet := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
  rw [nonclosedParetoConstraintSet_def]
  exact (((isClosed_le continuous_const hc0).inter
      ((isClosed_le hc0 continuous_const).inter (isClosed_eq hc1 continuous_const))).union
    ((isClosed_eq (hc0.add hc1) continuous_const).inter
      ((isClosed_le continuous_const hc0).inter (isClosed_le hc0 continuous_const)))).union
    ((isClosed_eq (hc0.sub hc1) continuous_const).inter (isClosed_le continuous_const hc0))

/-- The constraint set `nonclosedParetoConstraintSet` is unbounded in `ℝ²`. -/
theorem not_isBounded_nonclosedParetoConstraintSet :
    ¬ Bornology.IsBounded nonclosedParetoConstraintSet := by
  intro hbdd
  rcases Metric.isBounded_iff_subset_closedBall 0 |>.mp hbdd with ⟨M, hM⟩
  let t : ℝ := max M 0 + 2
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, t - 1]
  have hx : x ∈ nonclosedParetoConstraintSet :=
    mem_nonclosedParetoConstraintSet_iff.mpr (Or.inr ⟨by simp [x], by
      simp only [x, Matrix.cons_val_zero]; linarith [le_max_right M 0]⟩)
  have hnorm : ‖x‖ ≤ M := by simpa using hM hx
  have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have ht_pos : 0 ≤ t := by linarith [le_max_right M 0]
  have ht_le : t ≤ ‖x‖ := by simpa [x, abs_of_nonneg ht_pos] using h0
  linarith [le_max_left M 0]

/-- The constraint set `nonclosedParetoConstraintSet` is nonempty. -/
theorem nonclosedParetoConstraintSet_nonempty : nonclosedParetoConstraintSet.Nonempty :=
  ⟨WithLp.toLp 2 ![-1, 1], by simp⟩

/-- The constraint set `nonclosedParetoConstraintSet` is not convex. -/
theorem not_convex_nonclosedParetoConstraintSet : ¬ Convex ℝ nonclosedParetoConstraintSet := by
  intro hconv
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hmid := hconv (by simp [x] : x ∈ nonclosedParetoConstraintSet)
    (by simp [y] : y ∈ nonclosedParetoConstraintSet)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rcases mem_nonclosedParetoConstraintSet_iff.mp hmid with
    (⟨_, _, h3⟩ | ⟨h1, _, _⟩) | ⟨_, h2⟩
  · simp [x, y] at h3
  · simp [x, y] at h1
  · simp [x, y] at h2; norm_num at h2

private lemma horizonKernel_coord_fin2 (i : Fin 2) :
    horizonKernel (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x i : EReal)) = {d | d i ≤ 0} := by
  have hconv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [smul_eq_mul]⟩
  have hlsc := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).lowerSemicontinuous
  ext d; rw [mem_horizonKernel_iff, asymptoticFunction_coe_eq_iSup_of_convexOn hconv hlsc 0 d]
  have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, one_pos⟩⟩
  have heq : (fun t : {t : ℝ // 0 < t} ↦
      ((((0 + t.1 • d) i - (0 : EuclideanSpace ℝ (Fin 2)) i) / t.1 : ℝ) : EReal)) =
      fun _ ↦ (d i : EReal) := funext fun t ↦ by simp [mul_div_cancel_left₀ (d i) t.2.ne']
  rw [heq, ciSup_const, mem_ofPred_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff]

/-- The horizon kernel of the first coordinate of `nonclosedParetoObj` is `{d | d 0 ≤ 0}`. -/
theorem horizonKernel_nonclosedParetoObj_fst :
    horizonKernel (fun x ↦ (nonclosedParetoObj x 0 : EReal)) = {d | d 0 ≤ 0} := by
  simpa using horizonKernel_coord_fin2 0

/-- The horizon kernel of the second coordinate of `nonclosedParetoObj` is `{d | d 1 ≤ 0}`. -/
theorem horizonKernel_nonclosedParetoObj_snd :
    horizonKernel (fun x ↦ (nonclosedParetoObj x 1 : EReal)) = {d | d 1 ≤ 0} := by
  simpa using horizonKernel_coord_fin2 1

/-- The asymptotic cone of `nonclosedParetoConstraintSet` is `{d | d 0 = d 1 ∧ 0 ≤ d 0}`. -/
theorem asymptoticCone_nonclosedParetoConstraintSet :
    asymptoticCone ℝ nonclosedParetoConstraintSet = {d | d 0 = d 1 ∧ 0 ≤ d 0} := by
  ext d; constructor
  · intro hd
    rcases mem_asymptoticCone_iff_seq.mp hd with ⟨t, x, hx, ht, hlim⟩
    have hc0 := ((PiLp.continuous_apply 2 _ 0).tendsto d).comp hlim
    have hc1 := ((PiLp.continuous_apply 2 _ 1).tendsto d).comp hlim
    have hdiff := hc0.sub hc1
    have hinv : Tendsto (fun k ↦ (t k)⁻¹) atTop (𝓝 (0 : ℝ)) := ht.inv_tendsto_atTop
    have hle1 : d 0 - d 1 ≤ 0 := le_of_tendsto_of_tendsto hdiff hinv <| by
      filter_upwards [ht.eventually_gt_atTop 0] with k htk
      simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul, ← mul_sub]
      simpa using mul_le_mul_of_nonneg_left (nonclosedParetoConstraintSet_bounds (hx k)).2.2
        (inv_nonneg.mpr htk.le)
    have hge1 : 0 ≤ d 0 - d 1 :=
      le_of_tendsto_of_tendsto (by simpa using hinv.const_mul (-2)) hdiff <| by
        filter_upwards [ht.eventually_gt_atTop 0] with k htk
        simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul, ← mul_sub]
        linarith [mul_le_mul_of_nonneg_left (nonclosedParetoConstraintSet_bounds (hx k)).2.1
          (inv_nonneg.mpr htk.le)]
    have hd0_nonneg : 0 ≤ d 0 := le_of_tendsto_of_tendsto (by simpa using hinv.neg) hc0 <| by
      filter_upwards [ht.eventually_gt_atTop 0] with k htk
      simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (nonclosedParetoConstraintSet_bounds (hx k)).1
        (inv_nonneg.mpr htk.le)]
    exact ⟨by linarith, hd0_nonneg⟩
  · rintro ⟨hd_eq, hd_nonneg⟩
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have ht : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    refine mem_asymptoticCone_iff_seq.mpr
      ⟨fun k ↦ (k : ℝ) + 1, fun k ↦ x₀ + ((k : ℝ) + 1) • d, fun k ↦ ?_, ht, ?_⟩
    · refine mem_nonclosedParetoConstraintSet_iff.mpr (Or.inr ⟨?_, ?_⟩)
      · simp only [x₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; rw [hd_eq]; ring
      · simp only [x₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        have hk : 0 ≤ (k : ℝ) + 1 := by positivity
        nlinarith
    · have heq : (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • (x₀ + ((k : ℝ) + 1) • d)) =
          fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • x₀ + d := funext fun k ↦ by
        have hk : (k : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
        ext i; simp [smul_add, inv_smul_smul₀ hk]
      rw [heq]; simpa using (ht.inv_tendsto_atTop.smul_const x₀).add_const d

/-- The asymptotic cone of `nonclosedParetoConstraintSet` meets the union of the coordinate
horizon kernels of `nonclosedParetoObj` only at the origin. -/
theorem asymptoticCone_inter_horizonKernel_nonclosedPareto :
    asymptoticCone ℝ nonclosedParetoConstraintSet ∩
      (⋃ i : Fin 2, horizonKernel (fun x ↦ (nonclosedParetoObj x i : EReal))) = {0} := by
  rw [asymptoticCone_nonclosedParetoConstraintSet]; ext d
  simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, Fin.exists_fin_two,
    horizonKernel_nonclosedParetoObj_fst, horizonKernel_nonclosedParetoObj_snd, mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨⟨by simp, by simp⟩, Or.inl (by simp)⟩⟩
  rintro ⟨⟨hd_eq, hd_nn⟩, hd0 | hd1⟩ <;> (ext i; fin_cases i <;> simp <;> linarith)

/-- Exact strict Pareto solution set of `nonclosedParetoObj` on `nonclosedParetoConstraintSet`,
consisting of `(-1, 1)` together with `{x | x 0 + x 1 = 1 ∧ 0 < x 0 ∧ x 0 ≤ 1}`. -/
theorem paretoSolSet_nonclosedPareto :
    paretoSolSet nonclosedParetoConstraintSet nonclosedParetoObj =
      {WithLp.toLp 2 ![(-1 : ℝ), 1]} ∪ {x | x 0 + x 1 = 1 ∧ 0 < x 0 ∧ x 0 ≤ 1} := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hp : p ∈ nonclosedParetoConstraintSet := by simp [p]
  have hq : q ∈ nonclosedParetoConstraintSet := by simp [q]
  ext x; rw [mem_paretoSolSet_iff, Multiobjective.isEfficient_iff_eq_of_le]
  simp only [nonclosedParetoObj_apply, mem_union, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hxX, heff⟩
    rcases mem_nonclosedParetoConstraintSet_iff.mp hxX with
      (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2⟩
    · refine Or.inl ?_
      have hple : (fun i : Fin 2 ↦ p i) ≤ (fun i : Fin 2 ↦ x i) := fun i ↦ by
        fin_cases i <;> simp [p, h1, h3]
      ext i; exact (congrFun (heff p hp hple) i).symm
    · by_cases hx0 : x 0 = 0
      · exfalso; have hx1 : x 1 = 1 := by linarith
        have hple : (fun i : Fin 2 ↦ p i) ≤ (fun i : Fin 2 ↦ x i) := fun i ↦ by
          fin_cases i <;> simp [p, hx0, hx1]
        have heq := congrFun (heff p hp hple) 0; simp [p, hx0] at heq
      · exact Or.inr ⟨h1, lt_of_le_of_ne h2 (Ne.symm hx0), h3⟩
    · refine Or.inr ?_
      have hqle : (fun i : Fin 2 ↦ q i) ≤ (fun i : Fin 2 ↦ x i) := fun i ↦ by
        fin_cases i <;> simp [q] <;> linarith
      have heq0 := congrFun (heff q hq hqle) 0; simp only [q, Matrix.cons_val_zero] at heq0
      have heq1 := congrFun (heff q hq hqle) 1
      simp only [q, Matrix.cons_val_one, Matrix.cons_val_fin_one] at heq1
      exact ⟨by linarith, by linarith, by linarith⟩
  · rintro (rfl | ⟨hsum, hpos, hle1⟩)
    · refine ⟨hp, fun y hy hyle ↦ ?_⟩
      have hy0_le : y 0 ≤ -1 := by simpa [p] using hyle 0
      have hy0 : y 0 = -1 := by linarith [(nonclosedParetoConstraintSet_bounds hy).1]
      rcases mem_nonclosedParetoConstraintSet_iff.mp hy with
        (⟨_, _, hy1⟩ | ⟨_, hy0_nn, _⟩) | ⟨_, hy0_ge1⟩
      · ext i; fin_cases i <;> simp [hy0, hy1]
      · linarith
      · linarith
    · refine ⟨mem_nonclosedParetoConstraintSet_iff.mpr (Or.inl (Or.inr ⟨hsum, hpos.le, hle1⟩)),
        fun y hy hyle ↦ ?_⟩
      have hy0_le : y 0 ≤ x 0 := hyle 0; have hy1_le : y 1 ≤ x 1 := hyle 1
      rcases mem_nonclosedParetoConstraintSet_iff.mp hy with
        (⟨_, _, hy1⟩ | ⟨hysum, _, _⟩) | ⟨hydiff, hy0_ge1⟩
      · linarith
      · ext i; fin_cases i <;> simp <;> linarith
      · ext i; fin_cases i <;> simp <;> linarith

/-- The strict Pareto solution set of `nonclosedParetoObj` on `nonclosedParetoConstraintSet` is
not closed in `ℝ²`, even though the asymptotic horizon-kernel qualification condition holds. -/
theorem not_isClosed_paretoSolSet_nonclosedPareto :
    ¬ IsClosed (paretoSolSet nonclosedParetoConstraintSet nonclosedParetoObj) := by
  intro hcl
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ z₀ + ((k : ℝ) + 1)⁻¹ • v
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hlim : Tendsto xSeq atTop (𝓝 z₀) := by
    simpa [xSeq] using tendsto_const_nhds.add (hinv.smul_const v)
  have hmem : ∀ k : ℕ,
      xSeq k ∈ paretoSolSet nonclosedParetoConstraintSet nonclosedParetoObj := fun k ↦ by
    rw [paretoSolSet_nonclosedPareto]; refine Or.inr ⟨?_, ?_, ?_⟩
    · simp only [xSeq, z₀, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    · simp only [xSeq, z₀, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, mul_one, zero_add]; positivity
    · simp only [xSeq, z₀, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, mul_one, zero_add]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hz₀ := hcl.mem_of_tendsto hlim (Eventually.of_forall hmem)
  rw [paretoSolSet_nonclosedPareto] at hz₀
  rcases hz₀ with h_eq | ⟨_, hpos, _⟩
  · have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h_eq; simp [z₀] at h0
  · simp [z₀] at hpos

end NonclosedParetoExample

end Papers.arxiv_2502_17974
