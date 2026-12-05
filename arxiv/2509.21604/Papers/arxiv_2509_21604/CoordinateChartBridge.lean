module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Papers.arxiv_2509_21604.ChartToManifold
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Local Chart Coordinate Bridge and Domain Construction (`Section 1.3`)

Section 1.3 (`\label{loc_coord}`–`\label{grad_upper}`, `integrals_en_7_.tex` lines 142–169) of
Alexey Elokhin, *Asymptotics for a class of singular integrals of quotients with highly degenerate
denominators* (`arXiv:2509.21604v1`):

* `Papers.arxiv_2509_21604.chartEuclEquiv`, `map_chartEuclEquiv_addHaar`, `chartCoordMap`,
  `chartCoordInv`, `chartCoordTarget`: centered Euclidean coordinate maps on preferred manifold
  charts preserving Lebesgue/Haar measure.
* `Papers.arxiv_2509_21604.exists_open_D_property`: construction of an open coordinate domain `D`
  satisfying `\eqref{D_property}` (`|x - \Sigma| < |x - \Sigma \cap \partial D|`).
* `Papers.arxiv_2509_21604.coord_grad_upper_bound` and
  `Papers.arxiv_2509_21604.coord_grad_bounds_of_degeneracy`: transfer of the Riemannian
  degeneracy condition `\eqref{grad_cond_manifold}` and `C^2` smoothness to the Euclidean gradient
  bounds `\eqref{grad_cond}` and `\eqref{grad_upper}`.
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Metric Module Riemannian.Tensor Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Topology

noncomputable section

namespace Papers.arxiv_2509_21604

section CenteredChartCoordinates

/-- Canonical continuous linear equivalence identifying the model space `E` with
`EuclideanSpace ℝ (Fin (finrank ℝ E))` by sending `Module.finBasis ℝ E` to the standard
orthonormal basis. -/
def chartEuclEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
  ((Module.finBasis ℝ E).equiv (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).toBasis
    (Equiv.refl (Fin (finrank ℝ E)))).toContinuousLinearEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem chartEuclEquiv_apply_finBasis (j : Fin (finrank ℝ E)) :
    chartEuclEquiv E (Module.finBasis ℝ E j) = EuclideanSpace.single j 1 := by
  unfold chartEuclEquiv
  change ((Module.finBasis ℝ E).equiv (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).toBasis
    (Equiv.refl (Fin (finrank ℝ E)))) (Module.finBasis ℝ E j) = _
  rw [Module.Basis.equiv_apply]
  exact EuclideanSpace.basisFun_apply (Fin (finrank ℝ E)) ℝ j

theorem chartEuclEquiv_symm_single (j : Fin (finrank ℝ E)) :
    (chartEuclEquiv E).symm (EuclideanSpace.single j 1) = Module.finBasis ℝ E j :=
  (chartEuclEquiv E).symm_apply_eq.mpr (chartEuclEquiv_apply_finBasis j).symm

/-- Pushing forward `(Module.finBasis ℝ E).addHaar` along `chartEuclEquiv E` yields standard
Lebesgue `volume` on `EuclideanSpace ℝ (Fin (finrank ℝ E))`. -/
theorem map_chartEuclEquiv_addHaar [MeasurableSpace E] [BorelSpace E] :
    Measure.map (chartEuclEquiv E) (Module.finBasis ℝ E).addHaar = volume := by
  have hb : (Module.finBasis ℝ E).map (chartEuclEquiv E).toLinearEquiv =
      (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).toBasis := by
    ext i j
    simp [chartEuclEquiv]
  rw [Module.Basis.map_addHaar, hb,
    (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).addHaar_eq_volume]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Centered Euclidean coordinate map `x ↦ Φ_E (extChartAt I x₀ x) - Φ_E (extChartAt I x₀ a)`
sending `a` to `0`. -/
def chartCoordMap (I : ModelWithCorners ℝ E H) (x₀ a : M) :
    M → EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
  fun x ↦ chartEuclEquiv E (extChartAt I x₀ x) - chartEuclEquiv E (extChartAt I x₀ a)

/-- Inverse of `chartCoordMap I x₀ a` on the shifted chart target. -/
def chartCoordInv (I : ModelWithCorners ℝ E H) (x₀ a : M) :
    EuclideanSpace ℝ (Fin (finrank ℝ E)) → M :=
  fun y ↦
    (extChartAt I x₀).symm ((chartEuclEquiv E).symm (y + chartEuclEquiv E (extChartAt I x₀ a)))

/-- Open coordinate image of `(extChartAt I x₀).source` under `chartCoordMap I x₀ a`. -/
def chartCoordTarget (I : ModelWithCorners ℝ E H) (x₀ a : M) :
    Set (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
  {y | (chartEuclEquiv E).symm (y + chartEuclEquiv E (extChartAt I x₀ a)) ∈
    (extChartAt I x₀).target}

theorem isOpen_chartCoordTarget [I.Boundaryless] (x₀ a : M) :
    IsOpen (chartCoordTarget I x₀ a) :=
  (isOpen_extChartAt_target x₀).preimage
    ((chartEuclEquiv E).symm.continuous.comp (continuous_add_const _))

theorem zero_mem_chartCoordTarget {x₀ a : M} (ha : a ∈ (extChartAt I x₀).source) :
    (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) ∈ chartCoordTarget I x₀ a := by
  simp only [chartCoordTarget, Set.mem_ofPred_eq, zero_add,
    ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt I x₀).map_source ha

@[simp]
theorem chartCoordMap_self (x₀ a : M) : chartCoordMap I x₀ a a = 0 :=
  sub_self _

theorem chartCoordInv_zero {x₀ a : M} (ha : a ∈ (extChartAt I x₀).source) :
    chartCoordInv I x₀ a 0 = a := by
  simp only [chartCoordInv, zero_add, ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt I x₀).left_inv ha

theorem chartCoordInv_leftInv {x₀ a x : M} (hx : x ∈ (extChartAt I x₀).source) :
    chartCoordInv I x₀ a (chartCoordMap I x₀ a x) = x := by
  simp only [chartCoordInv, chartCoordMap, sub_add_cancel,
    ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt I x₀).left_inv hx

theorem chartCoordMap_rightInv {x₀ a : M}
    {y : EuclideanSpace ℝ (Fin (finrank ℝ E))} (hy : y ∈ chartCoordTarget I x₀ a) :
    chartCoordMap I x₀ a (chartCoordInv I x₀ a y) = y := by
  simp only [chartCoordMap, chartCoordInv]
  rw [(extChartAt I x₀).right_inv hy, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel_right]

theorem chartCoordInv_mapsTo (x₀ a : M) :
    MapsTo (chartCoordInv I x₀ a) (chartCoordTarget I x₀ a) (extChartAt I x₀).source :=
  fun _ hy ↦ (extChartAt I x₀).symm.map_source hy

theorem continuousOn_chartCoordMap (x₀ a : M) :
    ContinuousOn (chartCoordMap I x₀ a) (extChartAt I x₀).source :=
  ((chartEuclEquiv E).continuous.comp_continuousOn (continuousOn_extChartAt x₀)).sub
    continuousOn_const

theorem continuousOn_chartCoordInv (x₀ a : M) :
    ContinuousOn (chartCoordInv I x₀ a) (chartCoordTarget I x₀ a) :=
  (continuousOn_extChartAt_symm x₀).comp
    ((chartEuclEquiv E).symm.continuous.comp (continuous_add_const _)).continuousOn
    fun _ hy ↦ hy

theorem contMDiffOn_chartCoordMap [IsManifold I 5 M] (x₀ a : M) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) 5
      (chartCoordMap I x₀ a) (extChartAt I x₀).source :=
  ((chartEuclEquiv E).contDiff.contMDiff.comp_contMDiffOn
    (by rw [extChartAt_source]; exact contMDiffOn_extChartAt (I := I) (x := x₀) (n := 5))).sub
    contMDiffOn_const

theorem contMDiffOn_chartCoordInv [IsManifold I 5 M] (x₀ a : M) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I 5
      (chartCoordInv I x₀ a) (chartCoordTarget I x₀ a) :=
  (contMDiffOn_extChartAt_symm (I := I) (x := x₀) (n := 5)).comp
    ((chartEuclEquiv E).symm.contDiff.contMDiff.comp
      (contDiff_id.add contDiff_const).contMDiff).contMDiffOn
    fun _ hy ↦ hy

end CenteredChartCoordinates

section DPropertyConstruction

variable {d : ℕ}

/-- **Construction of a coordinate domain `D` satisfying `\eqref{D_property}`**
(`integrals_en_7_.tex` lines 147–150): given `r > 0` and a continuous function `\Omega` with
`\Omega(0) = 0`, removing the closed subset of `Metric.ball 0 r` where
`|x - \Sigma \cap B_r| \geq |x - \Sigma \cap \partial B_r|` produces an open set `D` with
`Metric.ball 0 (r / 3) \subseteq D \subseteq Metric.ball 0 r` such that either
`\Sigma \cap \partial D = \emptyset` or
`Metric.infDist x (\Sigma \cap D) < Metric.infDist x (\Sigma \cap \partial D)` for all
`x \in D`. -/
theorem exists_open_D_property
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : Continuous Ω) (hΩ0 : Ω 0 = 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ D : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen D ∧
      Metric.ball 0 (r / 3) ⊆ D ∧
      D ⊆ Metric.ball 0 r ∧
      ∀ x ∈ D,
        zeroLevelSet Ω ∩ frontier D = ∅ ∨
        Metric.infDist x (zeroLevelSet Ω ∩ D) < Metric.infDist x (zeroLevelSet Ω ∩ frontier D) := by
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r
  let Z_B := zeroLevelSet Ω ∩ B
  let Z_bdry := zeroLevelSet Ω ∩ frontier B
  by_cases hfront_ne : Z_bdry.Nonempty
  · let D : Set (EuclideanSpace ℝ (Fin d)) :=
      {x ∈ B | Metric.infDist x Z_B < Metric.infDist x Z_bdry}
    have hZ_closed : IsClosed (zeroLevelSet Ω) := isClosed_singleton.preimage hΩ
    have hZ_bdry_closed : IsClosed Z_bdry := hZ_closed.inter isClosed_frontier
    have hZ_bdry_comp : IsCompact Z_bdry :=
      (isCompact_closedBall 0 r).of_isClosed_subset hZ_bdry_closed
        (inter_subset_right.trans
          (by rw [frontier_ball 0 hr.ne']; exact Metric.sphere_subset_closedBall))
    have hD_open : IsOpen D :=
      Metric.isOpen_ball.inter
        (isOpen_lt (Metric.continuous_infDist_pt Z_B) (Metric.continuous_infDist_pt Z_bdry))
    have hD_sub : D ⊆ B := fun _ hx ↦ hx.1
    have h0_mem_ZB : (0 : EuclideanSpace ℝ (Fin d)) ∈ Z_B :=
      ⟨hΩ0, Metric.mem_ball_self hr⟩
    have hball_third_sub : Metric.ball 0 (r / 3) ⊆ D := by
      intro x hx
      have hx_norm : ‖x‖ < r / 3 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      refine ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith), ?_⟩
      have h1 : Metric.infDist x Z_B < r / 3 :=
        lt_of_le_of_lt (Metric.infDist_le_dist_of_mem h0_mem_ZB)
          (by simpa [dist_zero_right] using hx_norm)
      obtain ⟨z, hz_mem, hz_eq⟩ := hZ_bdry_comp.exists_infDist_eq_dist hfront_ne x
      have hz_sphere : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r := by
        rw [← frontier_ball 0 hr.ne']
        exact hz_mem.2
      have hz_norm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz_sphere
      have h2 : 2 * r / 3 < Metric.infDist x Z_bdry := by
        rw [hz_eq, dist_eq_norm]
        have htri : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
          calc ‖z‖ = ‖x + (z - x)‖ := by abel_nf
            _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le _ _
            _ = ‖x‖ + ‖x - z‖ := by rw [norm_sub_rev]
        linarith
      linarith
    have hfront_D_sub : zeroLevelSet Ω ∩ frontier D ⊆ Z_bdry := by
      intro z ⟨hzΩ, hz_fr⟩
      have hz_cl : z ∈ closure B := closure_mono hD_sub hz_fr.1
      rw [closure_ball 0 hr.ne'] at hz_cl
      by_cases hzB : z ∈ B
      · exfalso
        have hz_not_D : z ∉ D := by
          rw [hD_open.frontier_eq] at hz_fr
          exact hz_fr.2
        have hz_mem_ZB : z ∈ Z_B := ⟨hzΩ, hzB⟩
        have hinf0 : Metric.infDist z Z_B = 0 := Metric.infDist_zero_of_mem hz_mem_ZB
        have hle : Metric.infDist z Z_bdry ≤ 0 := by
          by_contra hlt; push Not at hlt
          exact hz_not_D ⟨hzB, by linarith⟩
        have hinf_bd0 : Metric.infDist z Z_bdry = 0 :=
          le_antisymm hle Metric.infDist_nonneg
        have hz_mem_bd : z ∈ Z_bdry := by
          obtain ⟨z', hz'_mem, hz'_eq⟩ := hZ_bdry_comp.exists_infDist_eq_dist hfront_ne z
          have hzz' : z = z' := dist_eq_zero.mp (hinf_bd0 ▸ hz'_eq).symm
          exact hzz' ▸ hz'_mem
        have hz_not_B : z ∉ B := by
          have hz_frB : z ∈ frontier (Metric.ball 0 r) := hz_mem_bd.2
          rw [frontier_ball 0 hr.ne'] at hz_frB
          simp only [B, Metric.mem_ball, Metric.mem_sphere, dist_zero_right] at hz_frB ⊢
          linarith [hz_frB]
        exact hz_not_B hzB
      · refine ⟨hzΩ, ?_⟩
        change z ∈ frontier (Metric.ball 0 r)
        rw [frontier_ball 0 hr.ne']
        simp only [Metric.mem_closedBall, dist_zero_right] at hz_cl
        simp only [B, Metric.mem_ball, dist_zero_right, not_lt] at hzB
        simp only [Metric.mem_sphere, dist_zero_right]
        linarith
    refine ⟨D, hD_open, hball_third_sub, hD_sub, fun x hxD ↦ ?_⟩
    by_cases hfrD_ne : (zeroLevelSet Ω ∩ frontier D).Nonempty
    · right
      have hcl_ZB_comp : IsCompact (closure Z_B) :=
        (isCompact_closedBall 0 r).of_isClosed_subset isClosed_closure
          ((closure_mono (inter_subset_right.trans Metric.ball_subset_closedBall)).trans
            isClosed_closedBall.closure_subset)
      have hcl_ZB_ne : (closure Z_B).Nonempty := ⟨0, subset_closure h0_mem_ZB⟩
      obtain ⟨w, hw_cl, hw_eq⟩ := hcl_ZB_comp.exists_infDist_eq_dist hcl_ZB_ne x
      rw [Metric.infDist_closure] at hw_eq
      have hw_zero : w ∈ zeroLevelSet Ω :=
        hZ_closed.closure_subset (closure_mono inter_subset_left hw_cl)
      have hw_clB : w ∈ closure B := closure_mono inter_subset_right hw_cl
      have hw_B : w ∈ B := by
        rw [closure_eq_self_union_frontier] at hw_clB
        rcases hw_clB with hwB | hw_frB
        · exact hwB
        · exfalso
          have hle_bd : Metric.infDist x Z_bdry ≤ dist x w :=
            Metric.infDist_le_dist_of_mem ⟨hw_zero, hw_frB⟩
          linarith [hxD.2]
      have hw_ZB : w ∈ Z_B := ⟨hw_zero, hw_B⟩
      have hw_D : w ∈ D := by
        refine ⟨hw_B, ?_⟩
        rw [Metric.infDist_zero_of_mem hw_ZB]
        by_contra hle; push Not at hle
        have hinf0 : Metric.infDist w Z_bdry = 0 := le_antisymm hle Metric.infDist_nonneg
        have hw_bd : w ∈ Z_bdry := by
          obtain ⟨z', hz'_mem, hz'_eq⟩ := hZ_bdry_comp.exists_infDist_eq_dist hfront_ne w
          have hwz' : w = z' := dist_eq_zero.mp (hinf0 ▸ hz'_eq).symm
          exact hwz' ▸ hz'_mem
        have hw_frB : w ∈ frontier (Metric.ball 0 r) := hw_bd.2
        rw [frontier_ball 0 hr.ne'] at hw_frB
        simp only [B, Metric.mem_ball, Metric.mem_sphere, dist_zero_right] at hw_B hw_frB
        linarith [hw_B, hw_frB]
      calc Metric.infDist x (zeroLevelSet Ω ∩ D)
          ≤ dist x w := Metric.infDist_le_dist_of_mem ⟨hw_zero, hw_D⟩
        _ = Metric.infDist x Z_B := hw_eq.symm
        _ < Metric.infDist x Z_bdry := hxD.2
        _ ≤ Metric.infDist x (zeroLevelSet Ω ∩ frontier D) :=
            Metric.infDist_le_infDist_of_subset hfront_D_sub hfrD_ne
    · rw [Set.not_nonempty_iff_eq_empty] at hfrD_ne
      exact Or.inl hfrD_ne
  · rw [Set.not_nonempty_iff_eq_empty] at hfront_ne
    exact ⟨B, Metric.isOpen_ball, Metric.ball_subset_ball (by linarith), Subset.rfl,
      fun _ _ ↦ Or.inl hfront_ne⟩

end DPropertyConstruction

section GradientBoundsTransfer

variable {d : ℕ}

/-- **Upper gradient estimate (`\eqref{grad_upper}`)**: for a `C^5` function `\Omega_{\mathrm{loc}}`
on `\mathbb{R}^d` whose gradient vanishes at `0`,
`\|\nabla \Omega_{\mathrm{loc}}(y)\| \leq c_{\mathrm{up}} \|y\|` on any bounded ball
`Metric.ball 0 r`. -/
theorem coord_grad_upper_bound
    {Ω_loc : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ_loc : ContDiff ℝ 5 Ω_loc)
    (hgrad0 : gradient Ω_loc 0 = 0) {r : ℝ} (hr : 0 < r) :
    ∃ c_up > 0, ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      ‖gradient Ω_loc y‖ ≤ c_up * ‖y‖ := by
  have hgrad_c1 : ContDiff ℝ 1 (gradient Ω_loc) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      (hΩ_loc.fderiv_right (by norm_cast : (1 + 1 : ℕ∞ω) ≤ 5))
  obtain ⟨B_raw, hB_raw⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).exists_bound_of_continuousOn
      (hgrad_c1.continuous_fderiv one_ne_zero).continuousOn
  let c_up : ℝ := max B_raw 0 + 1
  refine ⟨c_up, by positivity, fun y hy ↦ ?_⟩
  have hy_cl : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r :=
    Metric.ball_subset_closedBall hy
  have h0_cl : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 r :=
    Metric.mem_closedBall_self hr.le
  have hlip :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hgrad_c1.differentiable one_ne_zero).differentiableAt)
      (fun z hz ↦ le_trans (hB_raw z hz) (le_max_left B_raw (0 : ℝ))) h0_cl hy_cl
  rw [hgrad0, sub_zero, sub_zero] at hlip
  calc ‖gradient Ω_loc y‖ ≤ max B_raw 0 * ‖y‖ := hlip
    _ ≤ c_up * ‖y‖ := by
        dsimp only [c_up]
        nlinarith [norm_nonneg y]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I 1 M]
  [IsManifold I 5 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Lower gradient estimate (`\eqref{grad_cond}`)**: transferring the Riemannian degeneracy
condition `C_{\mathrm{deg}} \mathrm{dist}(a, b)^q \leq \|d\Omega(b)\|_g` to the Euclidean chart
coordinate lower bound `c_{\mathrm{low}} \|y\|^q \leq \|\nabla \Omega_{\mathrm{loc}}(y)\|`. -/
theorem coord_grad_bounds_of_degeneracy
    (x₀ a : M) (ha_src : a ∈ (extChartAt I x₀).source)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀_target : Metric.closedBall
      (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) (2 * r₀) ⊆ chartCoordTarget I x₀ a)
    {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω)
    {Ω_loc : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ}
    (hΩ_agree : ∀ y ∈ Metric.ball 0 r₀, Ω_loc y = Ω (chartCoordInv I x₀ a y))
    {C_deg q : ℝ} (hC_deg : 0 < C_deg) (hq : 1 ≤ q)
    {U_deg : Set M} (hU_deg : ∀ y ∈ Metric.ball 0 r₀, chartCoordInv I x₀ a y ∈ U_deg)
    (hdeg_local : ∀ b ∈ U_deg, C_deg * (edist a b).toReal ^ q ≤ covectorNormGrad (I := I) Ω b) :
    ∃ c_low > 0, ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) r₀,
      c_low * ‖y‖ ^ q ≤ ‖gradient Ω_loc y‖ := by
  let _ : ∀ y : EuclideanSpace ℝ (Fin (finrank ℝ E)),
      NormedAddCommGroup (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) y) :=
    normedAddCommGroupTangentSpaceVectorSpace
  let _ : ∀ y : EuclideanSpace ℝ (Fin (finrank ℝ E)),
      NormedSpace ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) y) :=
    normedSpaceTangentSpaceVectorSpace
  let d := finrank ℝ E
  let ψ := chartCoordMap I x₀ a
  let ψ_inv := chartCoordInv I x₀ a
  let V₀ := chartCoordTarget I x₀ a
  let K₂ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * r₀)
  have hK₂_comp : IsCompact K₂ := isCompact_closedBall 0 (2 * r₀)
  have hK₂_M_comp : IsCompact (ψ_inv '' K₂) :=
    hK₂_comp.image_of_continuousOn ((continuousOn_chartCoordInv x₀ a).mono hr₀_target)
  have hK₂_M_sub : ψ_inv '' K₂ ⊆ (extChartAt I x₀).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact chartCoordInv_mapsTo x₀ a (hr₀_target hz)
  have h0_bundle : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have _ : IsManifold I (0 + 1) M := (inferInstance : IsManifold I 1 M)
  have hbase_eq : (trivializationAt E (TangentSpace I) x₀).baseSet = (extChartAt I x₀).source := by
    rw [TangentBundle.trivializationAt_baseSet, extChartAt_source]
  -- Bound entries of `chartGramMatrix` and `chartInvGramMatrix` on the compact set `ψ_inv '' K₂`
  obtain ⟨B_G, hB_G_ge1, hB_G⟩ : ∃ B ≥ 1, ∀ x ∈ ψ_inv '' K₂, ∀ i j : Fin d,
      |chartGramMatrix (I := I) x₀ x i j| ≤ B := by
    let S_idx : Finset (Fin d × Fin d) := Finset.univ
    have hentry : ∀ p : Fin d × Fin d, ∃ B_p > 0, ∀ x ∈ ψ_inv '' K₂,
        |chartGramMatrix (I := I) x₀ x p.1 p.2| ≤ B_p := by
      intro ⟨i, j⟩
      have hcont : ContinuousOn (fun x ↦ |chartGramMatrix (I := I) x₀ x i j|) (ψ_inv '' K₂) :=
        continuous_abs.comp_continuousOn
          ((contMDiffOn_chartGramMatrix_entry (I := I) (n := 0) x₀ i j).continuousOn.mono
            (hbase_eq ▸ hK₂_M_sub))
      obtain ⟨M_p, hM_p⟩ := hK₂_M_comp.exists_bound_of_continuousOn hcont
      refine ⟨max M_p 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx ↦ ?_⟩
      simpa [Real.norm_eq_abs] using le_trans (hM_p x hx) (le_max_left _ _)
    choose B_of hB_pos hB_le using hentry
    have hsum_nn : 0 ≤ ∑ p ∈ S_idx, B_of p := Finset.sum_nonneg fun p _ ↦ (hB_pos p).le
    refine ⟨∑ p ∈ S_idx, B_of p + 1, by linarith, fun x hx i j ↦ ?_⟩
    have hmem : (i, j) ∈ S_idx := Finset.mem_univ _
    have hle1 : B_of (i, j) ≤ ∑ p ∈ S_idx, B_of p :=
      Finset.single_le_sum (fun p _ ↦ (hB_pos p).le) hmem
    linarith [hB_le (i, j) x hx]
  have hB_G_pos : 0 < B_G := lt_of_lt_of_le zero_lt_one hB_G_ge1
  obtain ⟨B_inv, hB_inv_pos, hB_inv⟩ : ∃ B > 0, ∀ x ∈ ψ_inv '' K₂, ∀ i j : Fin d,
      |chartInvGramMatrix (I := I) x₀ x i j| ≤ B := by
    let S_idx : Finset (Fin d × Fin d) := Finset.univ
    have hentry : ∀ p : Fin d × Fin d, ∃ B_p > 0, ∀ x ∈ ψ_inv '' K₂,
        |chartInvGramMatrix (I := I) x₀ x p.1 p.2| ≤ B_p := by
      intro ⟨i, j⟩
      have hcont : ContinuousOn (fun x ↦ |chartInvGramMatrix (I := I) x₀ x i j|) (ψ_inv '' K₂) :=
        continuous_abs.comp_continuousOn
          ((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := 0) x₀ i j).continuousOn.mono
            (hbase_eq ▸ hK₂_M_sub))
      obtain ⟨M_p, hM_p⟩ := hK₂_M_comp.exists_bound_of_continuousOn hcont
      refine ⟨max M_p 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx ↦ ?_⟩
      simpa [Real.norm_eq_abs] using le_trans (hM_p x hx) (le_max_left _ _)
    choose B_of hB_pos hB_le using hentry
    have hsum_nn : 0 ≤ ∑ p ∈ S_idx, B_of p := Finset.sum_nonneg fun p _ ↦ (hB_pos p).le
    refine ⟨∑ p ∈ S_idx, B_of p + 1, by linarith, fun x hx i j ↦ ?_⟩
    have hmem : (i, j) ∈ S_idx := Finset.mem_univ _
    have hle1 : B_of (i, j) ≤ ∑ p ∈ S_idx, B_of p :=
      Finset.single_le_sum (fun p _ ↦ (hB_pos p).le) hmem
    linarith [hB_le (i, j) x hx]
  -- Pointwise norm comparison `‖mfderiv ψ x v‖ ≤ M_ψ * ‖v‖` on `ψ_inv '' K₂`
  let M_ψ : ℝ := (d : ℝ) ^ 2 * B_inv * B_G + 1
  have hM_ψ_ge1 : 1 ≤ M_ψ := by
    have hnn : 0 ≤ (d : ℝ) ^ 2 * B_inv * B_G := by positivity
    dsimp only [M_ψ]
    linarith
  have hM_ψ_pos : 0 < M_ψ := by linarith
  have hψ_deriv_bound : ∀ x ∈ ψ_inv '' K₂, ∀ v : TangentSpace I x,
      ‖(mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ψ x v : EuclideanSpace ℝ (Fin d))‖ ≤
        M_ψ * ‖v‖ := by
    intro x hx v
    have hx_src : x ∈ (extChartAt I x₀).source := hK₂_M_sub hx
    have hx_chart : x ∈ (chartAt H x₀).source := by rwa [← extChartAt_source (I := I)]
    have hx_triv : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
      rwa [hbase_eq]
    let w : EuclideanSpace ℝ (Fin d) := mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ψ x v
    let ev : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x v
    let aff_map : E → EuclideanSpace ℝ (Fin d) :=
      fun e ↦ chartEuclEquiv E e - chartEuclEquiv E (extChartAt I x₀ a)
    have hw_eq : w = chartEuclEquiv E ev := by
      have hmd : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x₀) x :=
        mdifferentiableAt_extChartAt hx_chart
      have hmd_aff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) aff_map
          (extChartAt I x₀ x) :=
        ((chartEuclEquiv E).differentiableAt.sub (differentiableAt_const _)).mdifferentiableAt
      have hcomp : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ψ x =
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) aff_map (extChartAt I x₀ x)).comp
            (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x) :=
        mfderiv_comp x hmd_aff hmd
      have hcomp_v := congrArg (fun L ↦ L v) hcomp
      dsimp only [w]
      rw [hcomp_v]
      change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) aff_map (extChartAt I x₀ x)) ev =
        chartEuclEquiv E ev
      rw [mfderiv_eq_fderiv, ((chartEuclEquiv E).hasFDerivAt.sub_const _).fderiv]
      rfl
    have hv_sum : v = ∑ i : Fin d, w.ofLp i • chartLocalFrame (I := I) x₀ i x := by
      have hw_ofLp : ∀ i : Fin d, w.ofLp i = (Module.finBasis ℝ E).repr ev i := by
        intro i
        have hev : ev = ∑ j : Fin d, (Module.finBasis ℝ E).repr ev j • Module.finBasis ℝ E j :=
          ((Module.finBasis ℝ E).sum_repr ev).symm
        rw [hw_eq]
        conv_lhs => rw [hev]
        rw [map_sum]
        simp only [map_smul, chartEuclEquiv_apply_finBasis, WithLp.ofLp_sum, WithLp.ofLp_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change ∑ j : Fin d, ((Module.finBasis ℝ E).repr ev) j *
            (Pi.single j (1 : ℝ) : Fin d → ℝ) i =
          ((Module.finBasis ℝ E).repr ev) i
        simp [Pi.single_apply]
      have hlin : (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x v = ev :=
        congrArg (fun f ↦ f v)
          (TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hx_chart)
      have hrecon := (Module.finBasis ℝ E).sum_repr ev
      have hsymm_v : (trivializationAt E (TangentSpace I) x₀).symmL ℝ x ev = v := by
        rw [← hlin]
        exact (trivializationAt E (TangentSpace I) x₀).symmL_continuousLinearMapAt hx_triv v
      rw [← hsymm_v, ← hrecon, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hw_ofLp i, chartLocalFrame_eq_symmL (I := I) x₀ x i]
    let G := chartGramMatrix (I := I) x₀ x
    let Ginv := chartInvGramMatrix (I := I) x₀ x
    have hGGinv : Ginv * G = 1 := chartInvGramMatrix_mul_chartGramMatrix (I := I) x₀ hx_chart
    have hG_symm : ∀ i j : Fin d, G i j = G j i := by
      intro i j
      simpa only [star_trivial] using
        (posDef_chartGramMatrix (I := I) x₀ hx_triv).isHermitian.apply j i
    let u : Fin d → ℝ := G *ᵥ w.ofLp
    let v' : TangentSpace I x := ∑ i : Fin d, u i • chartLocalFrame (I := I) x₀ i x
    have hinner_vv' : inner ℝ v v' = ∑ j : Fin d, u j ^ 2 := by
      rw [hv_sum]; dsimp only [v']
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right, sum_inner]
      have hsum_j : ∑ i : Fin d, inner ℝ (w.ofLp i • chartLocalFrame (I := I) x₀ i x)
          (chartLocalFrame (I := I) x₀ j x) = ∑ i : Fin d, G j i * w.ofLp i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_left, ← chartGramMatrix_apply]
        change w.ofLp i * G i j = G j i * w.ofLp i
        rw [hG_symm i j]; ring
      rw [hsum_j]
      simp only [u, Matrix.mulVec, dotProduct]; ring
    have hv'_norm_sq : ‖v'‖ ^ 2 ≤ (d : ℝ) * B_G * ∑ i : Fin d, u i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      have hexp : inner ℝ v' v' = ∑ i : Fin d, ∑ j : Fin d, u i * (u j * G j i) := by
        dsimp only [v']
        rw [inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_right, sum_inner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_left, ← chartGramMatrix_apply]
      rw [hexp]
      have hterm : ∀ i j : Fin d, u i * (u j * G j i) ≤ B_G * ((u i ^ 2 + u j ^ 2) / 2) := by
        intro i j
        have h1 : u i * (u j * G j i) ≤ |u i| * |u j| * |G j i| := by
          calc u i * (u j * G j i) ≤ |u i * (u j * G j i)| := le_abs_self _
            _ = |u i| * |u j| * |G j i| := by rw [abs_mul, abs_mul]; ring
        have h2 : |u i| * |u j| ≤ (u i ^ 2 + u j ^ 2) / 2 := by
          have := two_mul_le_add_sq |u i| |u j|
          simp only [sq_abs] at this
          linarith
        calc u i * (u j * G j i) ≤ |u i| * |u j| * |G j i| := h1
          _ ≤ ((u i ^ 2 + u j ^ 2) / 2) * B_G :=
              mul_le_mul h2 (hB_G x hx j i) (abs_nonneg _) (by positivity)
          _ = B_G * ((u i ^ 2 + u j ^ 2) / 2) := by ring
      calc ∑ i : Fin d, ∑ j : Fin d, u i * (u j * G j i)
          ≤ ∑ i : Fin d, ∑ j : Fin d, B_G * ((u i ^ 2 + u j ^ 2) / 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
        _ = (d : ℝ) * B_G * ∑ i : Fin d, u i ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
            ring
    have hu_sq_le : ∑ i : Fin d, u i ^ 2 ≤ (d : ℝ) * B_G * ‖v‖ ^ 2 := by
      rcases eq_or_lt_of_le (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (u i)) with
        h0 | hpos
      · rw [← h0]; positivity
      · have hcs : (∑ i : Fin d, u i ^ 2) ^ 2 ≤ ‖v‖ ^ 2 * ‖v'‖ ^ 2 := by
          rw [← hinner_vv']
          calc (inner ℝ v v') ^ 2 ≤ |inner ℝ v v'| ^ 2 := sq_le_sq.mpr (by simp)
            _ ≤ (‖v‖ * ‖v'‖) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v v') 2
            _ = ‖v‖ ^ 2 * ‖v'‖ ^ 2 := by ring
        have hmul : (∑ i : Fin d, u i ^ 2) ^ 2 ≤
            ((d : ℝ) * B_G * ‖v‖ ^ 2) * (∑ i : Fin d, u i ^ 2) := by
          calc (∑ i : Fin d, u i ^ 2) ^ 2 ≤ ‖v‖ ^ 2 * ‖v'‖ ^ 2 := hcs
            _ ≤ ‖v‖ ^ 2 * ((d : ℝ) * B_G * ∑ i : Fin d, u i ^ 2) :=
                mul_le_mul_of_nonneg_left hv'_norm_sq (sq_nonneg _)
            _ = ((d : ℝ) * B_G * ‖v‖ ^ 2) * (∑ i : Fin d, u i ^ 2) := by ring
        nlinarith only [hmul, hpos]
    have hw_eq_Ginv : w.ofLp = Ginv *ᵥ u := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, hGGinv, Matrix.one_mulVec]
    have hw_sq_le : ‖w‖ ^ 2 ≤ ((d : ℝ) ^ 2 * B_inv * B_G) ^ 2 * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      have hcomp_sq : ∀ i : Fin d, w.ofLp i ^ 2 ≤ (d : ℝ) * B_inv ^ 2 * ∑ j : Fin d, u j ^ 2 := by
        intro i
        rw [hw_eq_Ginv]
        simp only [Matrix.mulVec, dotProduct]
        have h1 : (∑ j : Fin d, Ginv i j * u j) ^ 2 ≤
            (∑ j : Fin d, Ginv i j ^ 2) * (∑ j : Fin d, u j ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Ginv i j) u
        have h2 : ∑ j : Fin d, Ginv i j ^ 2 ≤ (d : ℝ) * B_inv ^ 2 := by
          calc ∑ j : Fin d, Ginv i j ^ 2 ≤ ∑ _j : Fin d, B_inv ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ sq_le_sq.mpr
                  (by rw [abs_of_pos hB_inv_pos]; exact hB_inv x hx i j)
            _ = (d : ℝ) * B_inv ^ 2 := by simp
        calc (∑ j : Fin d, Ginv i j * u j) ^ 2
            ≤ (∑ j : Fin d, Ginv i j ^ 2) * (∑ j : Fin d, u j ^ 2) := h1
          _ ≤ ((d : ℝ) * B_inv ^ 2) * (∑ j : Fin d, u j ^ 2) :=
              mul_le_mul_of_nonneg_right h2
                (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg _)
      calc ∑ i : Fin d, w.ofLp i ^ 2
          ≤ ∑ _i : Fin d, ((d : ℝ) * B_inv ^ 2 * ∑ j : Fin d, u j ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hcomp_sq i
        _ = (d : ℝ) ^ 2 * B_inv ^ 2 * ∑ j : Fin d, u j ^ 2 := by simp; ring
        _ ≤ (d : ℝ) ^ 2 * B_inv ^ 2 * ((d : ℝ) * B_G * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hu_sq_le (by positivity)
        _ ≤ ((d : ℝ) ^ 2 * B_inv * B_G) ^ 2 * ‖v‖ ^ 2 := by
            rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
            · simp [hd0]
            · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
              have hd34 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := by
                have : (d : ℝ) ^ 3 * 1 ≤ (d : ℝ) ^ 3 * (d : ℝ) :=
                  mul_le_mul_of_nonneg_left hd1 (by positivity)
                linarith
              have hBG12 : B_G ≤ B_G ^ 2 := by nlinarith [hB_G_ge1]
              calc (d : ℝ) ^ 2 * B_inv ^ 2 * ((d : ℝ) * B_G * ‖v‖ ^ 2)
                  = (d : ℝ) ^ 3 * B_G * (B_inv ^ 2 * ‖v‖ ^ 2) := by ring
                _ ≤ (d : ℝ) ^ 4 * B_G ^ 2 * (B_inv ^ 2 * ‖v‖ ^ 2) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul hd34 hBG12 hB_G_pos.le (by positivity)) (by positivity)
                _ = ((d : ℝ) ^ 2 * B_inv * B_G) ^ 2 * ‖v‖ ^ 2 := by ring
    have hw_sq_M : ‖w‖ ^ 2 ≤ (M_ψ * ‖v‖) ^ 2 := by
      have hM_le : (d : ℝ) ^ 2 * B_inv * B_G ≤ M_ψ := by dsimp only [M_ψ]; linarith
      calc ‖w‖ ^ 2 ≤ ((d : ℝ) ^ 2 * B_inv * B_G) ^ 2 * ‖v‖ ^ 2 := hw_sq_le
        _ ≤ M_ψ ^ 2 * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
              rw [abs_of_nonneg (by positivity), abs_of_pos hM_ψ_pos]; exact hM_le)) (sq_nonneg _)
        _ = (M_ψ * ‖v‖) ^ 2 := by ring
    have habs := sq_le_sq.mp hw_sq_M
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
    exact habs
  -- Coordinate norm vs Riemannian distance: `‖y‖ ≤ M_ψ * (edist a (ψ_inv y)).toReal` on `ball 0 r₀`
  have hnorm_le_edist : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
      ‖y‖ ≤ M_ψ * (edist a (ψ_inv y)).toReal := by
    intro y hy
    rw [← dist_edist]
    have hdist_ge : ∀ r : ℝ, dist a (ψ_inv y) < r → ‖y‖ ≤ M_ψ * r := by
      intro r hr
      have hy_norm : ‖y‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have hr_pos : 0 < r := lt_of_le_of_lt dist_nonneg hr
      obtain ⟨γ, hγ0, hγ1, hγ_c1, hγ_len⟩ :=
        TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt (I := I) hr
      let B₂ := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * r₀)
      have hB₂_open_M : IsOpen (ψ_inv '' B₂) := by
        have heq : ψ_inv '' B₂ = (extChartAt I x₀).source ∩ ψ ⁻¹' B₂ := by
          ext x
          simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
          refine ⟨?_, fun ⟨hx_src, hxB⟩ ↦ ⟨ψ x, hxB, chartCoordInv_leftInv hx_src⟩⟩
          rintro ⟨z, hzB, rfl⟩
          have hz_targ : z ∈ V₀ := hr₀_target (Metric.ball_subset_closedBall hzB)
          refine ⟨chartCoordInv_mapsTo x₀ a hz_targ, ?_⟩
          dsimp only [ψ, ψ_inv]
          rwa [chartCoordMap_rightInv hz_targ]
        rw [heq]
        exact (continuousOn_chartCoordMap x₀ a).isOpen_inter_preimage
          (isOpen_extChartAt_source x₀) Metric.isOpen_ball
      let E_exit : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ ψ_inv '' B₂}
      have hlen_bound : ∀ b ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc (0 : ℝ) b, γ t ∈ ψ_inv '' K₂) →
          ‖ψ (γ b)‖ ≤ M_ψ * r := by
        intro b hb hγ_sub
        let C_nn : ℝ≥0 := ⟨M_ψ, hM_ψ_pos.le⟩
        have hen := TauCeti.Manifold.enorm_sub_le_mul_pathELength (I := I)
          (F := EuclideanSpace ℝ (Fin d)) (f := ψ) hb.1
          ((hγ_c1.mono (Icc_subset_Icc_right hb.2)).mdifferentiableOn one_ne_zero)
          (((contMDiffOn_chartCoordMap x₀ a).of_le (by norm_cast)).comp
            (hγ_c1.mono (Icc_subset_Icc_right hb.2)) fun t ht ↦ hK₂_M_sub (hγ_sub t ht))
          (fun t ht ↦ ((contMDiffOn_chartCoordMap x₀ a).contMDiffAt
            ((isOpen_extChartAt_source x₀).mem_nhds
              (hK₂_M_sub (hγ_sub t ht)))).mdifferentiableAt (by decide))
          (C := C_nn) fun t ht ↦ by
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_mul C_nn.coe_nonneg]
            exact ENNReal.ofReal_le_ofReal (hψ_deriv_bound (γ t) (hγ_sub t ht) _)
        have hψ0 : ψ (γ 0) = 0 := by simp [ψ, hγ0]
        rw [hψ0, sub_zero] at hen
        have hlint : ‖ψ (γ b)‖ₑ ≤ ENNReal.ofReal (M_ψ * r) := by
          calc ‖ψ (γ b)‖ₑ ≤ C_nn * pathELength I γ 0 b := hen
            _ ≤ C_nn * pathELength I γ 0 1 :=
                mul_le_mul_of_nonneg_left (pathELength_mono (le_refl 0) hb.2) bot_le
            _ ≤ C_nn * ENNReal.ofReal r :=
                mul_le_mul_of_nonneg_left hγ_len.le bot_le
            _ = ENNReal.ofReal (M_ψ * r) := by
                rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C_nn.coe_nonneg]
                rfl
        have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
        rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
          ENNReal.toReal_ofReal (mul_nonneg hM_ψ_pos.le hr_pos.le)] at htoReal
      by_cases hemp : E_exit = ∅
      · have hsub1 : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ψ_inv '' K₂ := by
          intro t ht
          have hmemB : γ t ∈ ψ_inv '' B₂ := by
            by_contra hnot
            have : t ∈ E_exit := ⟨ht, hnot⟩
            rw [hemp] at this
            exact this
          rcases hmemB with ⟨z, hzB, hzx⟩
          exact ⟨z, Metric.ball_subset_closedBall hzB, hzx⟩
        have h1 := hlen_bound 1 ⟨zero_le_one, le_refl 1⟩ hsub1
        rw [hγ1] at h1
        dsimp only [ψ, ψ_inv] at h1
        rwa [chartCoordMap_rightInv (hr₀_target (Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith) hy)))] at h1
      · push Not at hemp
        let t_star := sInf E_exit
        have hE_bdd : BddBelow E_exit := ⟨0, fun _ ht ↦ ht.1.1⟩
        have ht_ge0 : 0 ≤ t_star := le_csInf hemp fun _ ht ↦ ht.1.1
        have ht_le1 : t_star ≤ 1 := by
          obtain ⟨t₀, ht₀⟩ := hemp
          exact csInf_le hE_bdd ht₀ |>.trans ht₀.1.2
        have hγ_lt_sub : ∀ t ∈ Ico (0 : ℝ) t_star, γ t ∈ ψ_inv '' B₂ := by
          intro t ht
          by_contra hnot
          have : t ∈ E_exit := ⟨⟨ht.1, ht.2.le.trans ht_le1⟩, hnot⟩
          exact not_lt_of_ge (csInf_le hE_bdd this) ht.2
        have ht_pos : 0 < t_star := by
          have h0_mem : γ 0 ∈ ψ_inv '' B₂ := by
            refine ⟨0, Metric.mem_ball_self (by positivity), ?_⟩
            rw [hγ0]
            exact chartCoordInv_zero ha_src
          have hnhds : ψ_inv '' B₂ ∈ 𝓝 (γ 0) := hB₂_open_M.mem_nhds h0_mem
          have hev : {t : ℝ | γ t ∈ ψ_inv '' B₂} ∈ nhdsWithin 0 (Icc (0 : ℝ) 1) :=
            (hγ_c1.continuousOn 0 ⟨le_refl 0, zero_le_one⟩) hnhds
          obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev
          let t₁ := min (δ₀ / 2) (1 / 2)
          have ht₁_pos : 0 < t₁ := lt_min (by positivity) (by norm_num)
          refine lt_of_lt_of_le ht₁_pos (le_csInf hemp fun t ht ↦ ?_)
          by_contra hlt
          push Not at hlt
          have ht_mem : t ∈ Icc (0 : ℝ) 1 := ht.1
          have ht_ball : t ∈ Metric.ball (0 : ℝ) δ₀ := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht_mem.1]
            linarith [min_le_left (δ₀ / 2) (1 / 2)]
          exact ht.2 (hδ₀_prop ⟨ht_ball, ht_mem⟩)
        have hγ_le_sub : ∀ t ∈ Icc (0 : ℝ) t_star, γ t ∈ ψ_inv '' K₂ := by
          intro t ht
          rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · have hlim : Tendsto γ (nhdsWithin t_star (Ico 0 t_star)) (𝓝 (γ t_star)) :=
              (hγ_c1.continuousOn t_star ⟨ht_ge0, ht_le1⟩).mono
                (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht_le1))
            have _ : (nhdsWithin t_star (Ico 0 t_star)).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp
                (by rw [closure_Ico ht_pos.ne]; exact ⟨ht_pos.le, le_refl _⟩)
            have hev : ∀ᶠ s in nhdsWithin t_star (Ico 0 t_star), γ s ∈ ψ_inv '' K₂ := by
              rw [eventually_nhdsWithin_iff]
              refine Filter.Eventually.of_forall fun s hs ↦ ?_
              rcases hγ_lt_sub s hs with ⟨z, hzB, hzs⟩
              exact ⟨z, Metric.ball_subset_closedBall hzB, hzs⟩
            exact hK₂_M_comp.isClosed.mem_of_tendsto hlim hev
          · rcases hγ_lt_sub t ⟨ht.1, hlt⟩ with ⟨z, hzB, hzt⟩
            exact ⟨z, Metric.ball_subset_closedBall hzB, hzt⟩
        have ht_mem_E : t_star ∈ E_exit := by
          have hE_closed : IsClosed E_exit := by
            have hcl : IsClosed ((Icc (0 : ℝ) 1).domRestrict γ ⁻¹' (ψ_inv '' B₂)ᶜ) :=
              hB₂_open_M.isClosed_compl.preimage
                (continuousOn_iff_continuous_domRestrict.mp hγ_c1.continuousOn)
            have heq : E_exit =
                Subtype.val '' ((Icc (0 : ℝ) 1).domRestrict γ ⁻¹' (ψ_inv '' B₂)ᶜ) := by
              ext t
              constructor
              · rintro ⟨htI, hnot⟩
                exact ⟨⟨t, htI⟩, hnot, rfl⟩
              · rintro ⟨⟨s, hsI⟩, hnot, rfl⟩
                exact ⟨hsI, hnot⟩
            rw [heq]
            exact isClosed_Icc.isClosedEmbedding_subtypeVal.isClosedMap _ hcl
          exact hE_closed.csInf_mem hemp hE_bdd
        have hnorm_ge : 2 * r₀ ≤ ‖ψ (γ t_star)‖ := by
          by_contra hlt; push Not at hlt
          apply ht_mem_E.2
          refine ⟨ψ (γ t_star), Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hlt), ?_⟩
          exact chartCoordInv_leftInv (hK₂_M_sub (hγ_le_sub t_star ⟨ht_ge0, le_refl t_star⟩))
        have hlen_t := hlen_bound t_star ⟨ht_ge0, ht_le1⟩ hγ_le_sub
        linarith
    by_contra hlt; push Not at hlt
    let r_mid := (dist a (ψ_inv y) + ‖y‖ / M_ψ) / 2
    have hlt_div : dist a (ψ_inv y) < ‖y‖ / M_ψ := (lt_div_iff₀' hM_ψ_pos).mpr hlt
    have hr1 : dist a (ψ_inv y) < r_mid := by dsimp only [r_mid]; linarith
    have hr2 : M_ψ * r_mid < ‖y‖ := by
      have : M_ψ * r_mid = (M_ψ * dist a (ψ_inv y) + ‖y‖) / 2 := by
        dsimp only [r_mid]
        rw [mul_div_assoc', mul_add, mul_div_cancel₀ _ hM_ψ_pos.ne']
      linarith
    linarith [hdist_ge r_mid hr1]
  -- Compare `covectorNormGrad` with `‖gradient Ω_loc y‖`
  let C_cov : ℝ := Real.sqrt ((d : ℝ) * B_inv + 1)
  have hC_cov_pos : 0 < C_cov := Real.sqrt_pos.mpr (by positivity)
  have hcov_le : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
      covectorNormGrad (I := I) Ω (ψ_inv y) ≤ C_cov * ‖gradient Ω_loc y‖ := by
    intro y hy
    have hy_cl : y ∈ K₂ := Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith) hy)
    have hx_mem : ψ_inv y ∈ ψ_inv '' K₂ := ⟨y, hy_cl, rfl⟩
    have hx_src : ψ_inv y ∈ (extChartAt I x₀).source := hK₂_M_sub hx_mem
    have hx_chart : ψ_inv y ∈ (chartAt H x₀).source := by rwa [← extChartAt_source (I := I)]
    have hsq := norm_sq_eq_dotProduct_chartInvGramMatrix_mulVec (I := I) x₀ hx_chart
      (mvfderiv I Ω (ψ_inv y))
    let w_cov : Fin d → ℝ :=
      fun j ↦ mvfderiv I Ω (ψ_inv y) (chartLocalFrame (I := I) x₀ j (ψ_inv y))
    have hw_cov_eq : ∀ j : Fin d, w_cov j = (gradient Ω_loc y).ofLp j := by
      intro j
      dsimp only [w_cov]
      rw [mvfderiv_chartLocalFrame (I := I) x₀ hx_chart
        ((hΩ (ψ_inv y)).mdifferentiableAt (by decide)) j]
      let L_inv : EuclideanSpace ℝ (Fin d) ≃L[ℝ] E := (chartEuclEquiv E).symm
      let c₀ : EuclideanSpace ℝ (Fin d) := chartEuclEquiv E (extChartAt I x₀ a)
      let aff : EuclideanSpace ℝ (Fin d) → E := fun z ↦ L_inv (z + c₀)
      have he_targ : aff y ∈ (extChartAt I x₀).target := hr₀_target hy_cl
      have hright_inv : extChartAt I x₀ (ψ_inv y) = aff y :=
        (extChartAt I x₀).right_inv he_targ
      rw [hright_inv]
      have haff_fd : HasFDerivAt aff L_inv.toContinuousLinearMap y := by
        rw [← ContinuousLinearMap.comp_id L_inv.toContinuousLinearMap]
        exact L_inv.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const c₀)
      have hchart_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (Ω ∘ (extChartAt I x₀).symm) (aff y) :=
        ((hΩ ((extChartAt I x₀).symm (aff y))).mdifferentiableAt (by decide)).comp (aff y)
          (((contMDiffOn_extChartAt_symm (I := I) (x := x₀) (n := 1)).contMDiffAt
            ((isOpen_extChartAt_target x₀).mem_nhds he_targ)).mdifferentiableAt one_ne_zero)
      have hchart_diff : DifferentiableAt ℝ (Ω ∘ (extChartAt I x₀).symm) (aff y) :=
        mdifferentiableAt_iff_differentiableAt.mp hchart_mdiff
      have hcomp_fd : fderiv ℝ ((Ω ∘ (extChartAt I x₀).symm) ∘ aff) y =
          (fderiv ℝ (Ω ∘ (extChartAt I x₀).symm) (aff y)).comp
            L_inv.toContinuousLinearMap := by
        rw [fderiv_comp y hchart_diff haff_fd.differentiableAt, haff_fd.fderiv]
      have hev : ((Ω ∘ (extChartAt I x₀).symm) ∘ aff) =ᶠ[𝓝 y] Ω_loc := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        exact (hΩ_agree z hz).symm
      have hbasis_eq : L_inv (EuclideanSpace.single j 1) = (Module.finBasis ℝ E) j :=
        chartEuclEquiv_symm_single j
      have h1 := congrArg (fun L ↦ L (EuclideanSpace.single j 1))
        (hev.fderiv_eq.symm.trans hcomp_fd)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hbasis_eq] at h1
      rw [← h1]
      have hdual : (fderiv ℝ Ω_loc y) (EuclideanSpace.single j 1) =
          inner ℝ (gradient Ω_loc y) (EuclideanSpace.single j 1) := by
        unfold gradient
        exact (InnerProductSpace.toDual_symm_apply (x := EuclideanSpace.single j 1)
          (y := fderiv ℝ Ω_loc y)).symm
      rw [hdual, PiLp.inner_apply]
      change ∑ i : Fin d,
          (Pi.single j (1 : ℝ) : Fin d → ℝ) i * (gradient Ω_loc y).ofLp i =
        (gradient Ω_loc y).ofLp j
      simp [Pi.single_apply]
    have hdot_le : w_cov ⬝ᵥ (chartInvGramMatrix (I := I) x₀ (ψ_inv y) *ᵥ w_cov) ≤
        ((d : ℝ) * B_inv + 1) * ‖gradient Ω_loc y‖ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec]
      have hterm : ∀ i j : Fin d,
          w_cov i * (chartInvGramMatrix (I := I) x₀ (ψ_inv y) i j * w_cov j) ≤
            B_inv * ((w_cov i ^ 2 + w_cov j ^ 2) / 2) := by
        intro i j
        have h1 : w_cov i * (chartInvGramMatrix (I := I) x₀ (ψ_inv y) i j * w_cov j) ≤
            |w_cov i| * |w_cov j| * |chartInvGramMatrix (I := I) x₀ (ψ_inv y) i j| := by
          calc w_cov i * (chartInvGramMatrix (I := I) x₀ (ψ_inv y) i j * w_cov j)
              ≤ |w_cov i * (chartInvGramMatrix (I := I) x₀ (ψ_inv y) i j * w_cov j)| :=
                le_abs_self _
            _ = |w_cov i| * |w_cov j| * |chartInvGramMatrix (I := I) x₀ (ψ_inv y) i j| := by
                rw [abs_mul, abs_mul]; ring
        have h2 : |w_cov i| * |w_cov j| ≤ (w_cov i ^ 2 + w_cov j ^ 2) / 2 := by
          have := two_mul_le_add_sq |w_cov i| |w_cov j|
          simp only [sq_abs] at this
          linarith
        calc w_cov i * (chartInvGramMatrix (I := I) x₀ (ψ_inv y) i j * w_cov j)
            ≤ |w_cov i| * |w_cov j| * |chartInvGramMatrix (I := I) x₀ (ψ_inv y) i j| := h1
          _ ≤ ((w_cov i ^ 2 + w_cov j ^ 2) / 2) * B_inv :=
              mul_le_mul h2 (hB_inv (ψ_inv y) hx_mem i j) (abs_nonneg _) (by positivity)
          _ = B_inv * ((w_cov i ^ 2 + w_cov j ^ 2) / 2) := by ring
      calc ∑ i : Fin d,
              w_cov i * ∑ j : Fin d, chartInvGramMatrix (I := I) x₀ (ψ_inv y) i j * w_cov j
          = ∑ i : Fin d, ∑ j : Fin d,
              w_cov i * (chartInvGramMatrix (I := I) x₀ (ψ_inv y) i j * w_cov j) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin d, ∑ j : Fin d, B_inv * ((w_cov i ^ 2 + w_cov j ^ 2) / 2) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
        _ = (d : ℝ) * B_inv * ∑ i : Fin d, w_cov i ^ 2 := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
              ring
        _ = (d : ℝ) * B_inv * ‖gradient Ω_loc y‖ ^ 2 := by
              congr 1
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hw_cov_eq i, Real.norm_eq_abs, sq_abs]
        _ ≤ ((d : ℝ) * B_inv + 1) * ‖gradient Ω_loc y‖ ^ 2 := by
              nlinarith [sq_nonneg ‖gradient Ω_loc y‖]
    have hcov_sq :
        covectorNormGrad (I := I) Ω (ψ_inv y) ^ 2 ≤ (C_cov * ‖gradient Ω_loc y‖) ^ 2 := by
      dsimp only [C_cov]
      change ‖rieszDual (I := I) (ψ_inv y) (mvfderiv I Ω (ψ_inv y))‖ ^ 2 ≤ _
      rw [LinearIsometryEquiv.norm_map, hsq, mul_pow, Real.sq_sqrt (by positivity)]
      exact hdot_le
    have habs := sq_le_sq.mp hcov_sq
    rwa [abs_of_nonneg (covectorNormGrad_nonneg _ _), abs_of_nonneg (by positivity)] at habs
  let c_low : ℝ := (C_deg / M_ψ ^ q) / C_cov
  refine ⟨c_low, by positivity, fun y hy ↦ ?_⟩
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have h1 : ‖y‖ / M_ψ ≤ (edist a (ψ_inv y)).toReal := by
    rw [div_le_iff₀ hM_ψ_pos, mul_comm]
    exact hnorm_le_edist y hy
  have h2 : (‖y‖ / M_ψ) ^ q ≤ (edist a (ψ_inv y)).toReal ^ q :=
    Real.rpow_le_rpow (by positivity) h1 hq_pos.le
  rw [Real.div_rpow (norm_nonneg y) hM_ψ_pos.le] at h2
  have h3 := hdeg_local (ψ_inv y) (hU_deg y hy)
  have h4 := hcov_le y hy
  dsimp only [c_low]
  rw [div_mul_eq_mul_div, div_le_iff₀ hC_cov_pos]
  calc C_deg / M_ψ ^ q * ‖y‖ ^ q
      = C_deg * (‖y‖ ^ q / M_ψ ^ q) := by ring
    _ ≤ C_deg * (edist a (ψ_inv y)).toReal ^ q := mul_le_mul_of_nonneg_left h2 hC_deg.le
    _ ≤ covectorNormGrad (I := I) Ω (ψ_inv y) := h3
    _ ≤ C_cov * ‖gradient Ω_loc y‖ := h4
    _ = ‖gradient Ω_loc y‖ * C_cov := mul_comm _ _

end GradientBoundsTransfer

end Papers.arxiv_2509_21604
