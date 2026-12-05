module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Loutchko, Keisuke Sugie, Tetsuya J
   Kobayashi, "Information geometry of perturbed gradient flow systems on hypergraphs: A
   perspective towards nonequilibrium physics", arXiv:2510.27268 (v2),
   https://arxiv.org/abs/2510.27268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27268.InformationGeometry

/-!
# Dual Foliations and Canonical Cycle-Boundary Projections

This module formalizes the information-geometric dual foliations of force and flux fibers, the
generalized Pythagorean theorem, transverse leaf intersections, and the canonical cycle/boundary
foliation projections for `arXiv:2510.27268v2` under standard Lean axioms:

- **Generalized Pythagorean theorem and variational characterization**: `forceBregman_pythagorean`,
  `fluxBregman_pythagorean`, and variational minimality on `isoPerturbationForce` and
  `isoVelocityFlux`.
- **Unique transverse intersection and foliations**: unique intersection of dual leaves for
  arbitrary basepoints (`existsUnique_mem_isoPerturbationForce_inter_isoVelocityForce`,
  `existsUnique_mem_isoVelocityFlux_inter_isoPerturbationFlux`), foliation partition identities,
  and Legendre slice correspondence (`image_fluxMap_slices_eq_iff`,
  `isoPerturbationSliceHomeomorph`, `isoVelocitySliceHomeomorph`).
- **Canonical foliation projections**: `cycleForce`, `boundaryForce`, `boundaryFlux`, `cycleFlux`,
  Legendre dualities (`fluxMap_boundaryForce`, `fluxMap_cycleForce`), Bregman potential splittings
  (`dualPot_eq_forceBregman_add_cycleForce`, `legendreDual_eq_fluxBregman_add_boundaryFlux`), and
  joint parametric continuity (`continuous_cycleForce_uncurry`).

## Main declarations

- `Papers.«arxiv-2510.27268».forceBregman_pythagorean`,
  `Papers.«arxiv-2510.27268».fluxBregman_pythagorean`
- `Papers.«arxiv-2510.27268».existsUnique_mem_isoPerturbationForce_inter_isoVelocityForce`,
  `Papers.«arxiv-2510.27268».existsUnique_mem_isoVelocityFlux_inter_isoPerturbationFlux`
- `Papers.«arxiv-2510.27268».image_fluxMap_slices_eq_iff`,
  `Papers.«arxiv-2510.27268».isoPerturbationSliceHomeomorph`,
  `Papers.«arxiv-2510.27268».isoVelocitySliceHomeomorph`
- `Papers.«arxiv-2510.27268».cycleForce`, `Papers.«arxiv-2510.27268».boundaryForce`,
  `Papers.«arxiv-2510.27268».boundaryFlux`, `Papers.«arxiv-2510.27268».cycleFlux`,
  `Papers.«arxiv-2510.27268».dualPot_eq_forceBregman_add_cycleForce`,
  `Papers.«arxiv-2510.27268».legendreDual_eq_fluxBregman_add_boundaryFlux`,
  `Papers.«arxiv-2510.27268».continuous_cycleForce_uncurry`

## Source correspondence

- `article_0.99.tex` (`arXiv:2510.27268v2`): Section 3.3 (dual foliations, generalized
  Pythagorean relation, Figure 1) and Section 4.1 (potential decompositions, Eqs. (4.3)--(4.4),
  Figure 2).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27268

open Filter InnerProductSpace Set Topology
open scoped ContDiff RealInnerProductSpace

section DualFoliations

private lemma preimage_sub_mem_eq_iff {α β : Type*} [AddCommGroup β] (g : α → β)
    (S : AddSubgroup β) (x₁ x₂ : α) :
    {z | g x₁ - g z ∈ S} = {z | g x₂ - g z ∈ S} ↔ g x₁ - g x₂ ∈ S := by
  refine ⟨fun h ↦ ?_, fun hsub ↦ Set.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
  · have hm : x₂ ∈ {z | g x₁ - g z ∈ S} := h ▸ by simp
    exact hm
  · simpa [sub_sub_sub_cancel_left] using S.sub_mem hz hsub
  · simpa [sub_add_sub_cancel] using S.add_mem hsub hz

theorem self_mem_isoPerturbationForce {V E : Type*} [Fintype V] (H : OrientedHypergraph V E)
    (f : EuclideanSpace ℝ E) : f ∈ H.isoPerturbationForce f := by
  simp [OrientedHypergraph.mem_isoPerturbationForce_iff]

theorem self_mem_isoVelocityForce {V E : Type*} [Fintype E] (H : OrientedHypergraph V E)
    (φ : EuclideanSpace ℝ E → ℝ) (f : EuclideanSpace ℝ E) : f ∈ H.isoVelocityForce φ f := by
  simp [OrientedHypergraph.mem_isoVelocityForce_iff]

theorem self_mem_isoVelocityFlux {V E : Type*} [Fintype E] (H : OrientedHypergraph V E)
    (j : EuclideanSpace ℝ E) : j ∈ H.isoVelocityFlux j := by
  simp [OrientedHypergraph.mem_isoVelocityFlux_iff]

theorem self_mem_isoPerturbationFlux {V E : Type*} [Fintype V] [Fintype E]
    (H : OrientedHypergraph V E) (φ : EuclideanSpace ℝ E → ℝ) (j : EuclideanSpace ℝ E) :
    j ∈ H.isoPerturbationFlux φ j := by
  simp [OrientedHypergraph.mem_isoPerturbationFlux_iff]

/-- Equality characterization for isoperturbation slices on the force space. -/
theorem isoPerturbationForce_eq_iff {V E : Type*} [Fintype V] (H : OrientedHypergraph V E)
    (f₁ f₂ : EuclideanSpace ℝ E) :
    H.isoPerturbationForce f₁ = H.isoPerturbationForce f₂ ↔
      f₁ - f₂ ∈ LinearMap.range H.gradH := by
  simpa [Set.ext_iff] using preimage_sub_mem_eq_iff id (LinearMap.range H.gradH).toAddSubgroup f₁ f₂

/-- Equality characterization for isovelocity slices on the force space. -/
theorem isoVelocityForce_eq_iff {V E : Type*} [Fintype E] (H : OrientedHypergraph V E)
    (φ : EuclideanSpace ℝ E → ℝ) (f₁ f₂ : EuclideanSpace ℝ E) :
    H.isoVelocityForce φ f₁ = H.isoVelocityForce φ f₂ ↔
      fluxMap φ f₁ - fluxMap φ f₂ ∈ LinearMap.ker H.divH := by
  simpa [Set.ext_iff] using
    preimage_sub_mem_eq_iff (fluxMap φ) (LinearMap.ker H.divH).toAddSubgroup f₁ f₂

/-- Equality characterization for isovelocity slices on the flux space. -/
theorem isoVelocityFlux_eq_iff {V E : Type*} [Fintype E] (H : OrientedHypergraph V E)
    (j₁ j₂ : EuclideanSpace ℝ E) :
    H.isoVelocityFlux j₁ = H.isoVelocityFlux j₂ ↔ j₁ - j₂ ∈ LinearMap.ker H.divH := by
  simpa [Set.ext_iff] using preimage_sub_mem_eq_iff id (LinearMap.ker H.divH).toAddSubgroup j₁ j₂

/-- Equality characterization for isoperturbation slices on the flux space. -/
theorem isoPerturbationFlux_eq_iff {V E : Type*} [Fintype V] [Fintype E]
    (H : OrientedHypergraph V E) (φ : EuclideanSpace ℝ E → ℝ) (j₁ j₂ : EuclideanSpace ℝ E) :
    H.isoPerturbationFlux φ j₁ = H.isoPerturbationFlux φ j₂ ↔
      forceMap φ j₁ - forceMap φ j₂ ∈ LinearMap.range H.gradH := by
  simpa [Set.ext_iff] using
    preimage_sub_mem_eq_iff (forceMap φ) (LinearMap.range H.gradH).toAddSubgroup j₁ j₂

/-- Image of `H.isoVelocityForce φ f` under `fluxMap φ` is `H.isoVelocityFlux (fluxMap φ f)`. -/
@[simp]
theorem image_fluxMap_isoVelocityForce {V E : Type*} [Fintype E] (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) (f : EuclideanSpace ℝ E) :
    fluxMap φ '' H.isoVelocityForce φ f = H.isoVelocityFlux (fluxMap φ f) := by
  ext j'
  simp only [mem_image, OrientedHypergraph.mem_isoVelocityForce_iff,
    OrientedHypergraph.mem_isoVelocityFlux_iff]
  exact ⟨fun ⟨_, hf', h⟩ ↦ h ▸ hf',
    fun hj' ↦ ⟨forceMap φ j', by rwa [hφ.fluxMap_forceMap], hφ.fluxMap_forceMap j'⟩⟩

private lemma fluxMap_mem_isoVelocityFlux {V E : Type*} [Fintype E] (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} {f : EuclideanSpace ℝ E} (x : H.isoVelocityForce φ f) :
    fluxMap φ x.1 ∈ H.isoVelocityFlux (fluxMap φ f) :=
  (H.mem_isoVelocityFlux_iff _ _).mpr ((H.mem_isoVelocityForce_iff φ f x.1).mp x.2)

private lemma forceMap_mem_isoVelocityForce {V E : Type*} [Fintype E] (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) {f : EuclideanSpace ℝ E}
    (y : H.isoVelocityFlux (fluxMap φ f)) : forceMap φ y.1 ∈ H.isoVelocityForce φ f := by
  rw [OrientedHypergraph.mem_isoVelocityForce_iff, hφ.fluxMap_forceMap]
  exact (H.mem_isoVelocityFlux_iff _ _).mp y.2

/-- Restricted Legendre homeomorphism between `H.isoVelocityForce φ f` and
`H.isoVelocityFlux (fluxMap φ f)`. -/
def isoVelocitySliceHomeomorph {V E : Type*} [Fintype E] (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) (f : EuclideanSpace ℝ E) :
    H.isoVelocityForce φ f ≃ₜ H.isoVelocityFlux (fluxMap φ f) where
  toFun x := ⟨fluxMap φ x.1, fluxMap_mem_isoVelocityFlux H x⟩
  invFun y := ⟨forceMap φ y.1, forceMap_mem_isoVelocityForce H hφ y⟩
  left_inv x := Subtype.ext (hφ.forceMap_fluxMap x.1)
  right_inv y := Subtype.ext (hφ.fluxMap_forceMap y.1)
  continuous_toFun := (hφ.continuous_fluxMap.comp continuous_subtype_val).subtype_mk
    (fluxMap_mem_isoVelocityFlux H)
  continuous_invFun := (hφ.continuous_forceMap.comp continuous_subtype_val).subtype_mk
    (forceMap_mem_isoVelocityForce H hφ)

section BothFintype

variable {V E : Type*} [Fintype V] [Fintype E]

/-- **Generalized Pythagorean theorem on the force space**: for `f' ∈ H.isoPerturbationForce f`
and `f'' ∈ H.isoVelocityForce φ f`, the force Bregman divergence splits additively through `f`. -/
theorem forceBregman_pythagorean (H : OrientedHypergraph V E) (φ : EuclideanSpace ℝ E → ℝ)
    {f f' f'' : EuclideanSpace ℝ E} (hf' : f' ∈ H.isoPerturbationForce f)
    (hf'' : f'' ∈ H.isoVelocityForce φ f) :
    forceBregman φ f' f'' = forceBregman φ f' f + forceBregman φ f f'' := by
  rw [forceBregman_def, forceBregman_def, forceBregman_def, add_comm]
  refine TauCeti.Manifold.duallyFlatDivergence_pythagorean ?_
  rw [TauCeti.Manifold.hessianDualCoord_def, TauCeti.Manifold.hessianDualCoord_def,
    ← fluxMap_apply, ← fluxMap_apply, real_inner_comm]
  refine H.inner_eq_zero_of_mem_ker_divH_of_mem_range_gradH
    ((H.mem_isoVelocityForce_iff φ f f'').mp hf'') ?_
  rw [← neg_sub f f']
  exact Submodule.neg_mem _ ((H.mem_isoPerturbationForce_iff f f').mp hf')

/-- **Generalized Pythagorean theorem on the flux space**: for `j' ∈ H.isoVelocityFlux j` and
`j'' ∈ H.isoPerturbationFlux φ j`, the flux Bregman divergence splits additively through `j`. -/
theorem fluxBregman_pythagorean (H : OrientedHypergraph V E) (φ : EuclideanSpace ℝ E → ℝ)
    {j j' j'' : EuclideanSpace ℝ E} (hj' : j' ∈ H.isoVelocityFlux j)
    (hj'' : j'' ∈ H.isoPerturbationFlux φ j) :
    fluxBregman φ j' j'' = fluxBregman φ j' j + fluxBregman φ j j'' := by
  rw [fluxBregman_def, fluxBregman_def, fluxBregman_def, add_comm]
  refine TauCeti.Manifold.duallyFlatDivergence_pythagorean ?_
  rw [TauCeti.Manifold.hessianDualCoord_def, TauCeti.Manifold.hessianDualCoord_def,
    ← forceMap_apply, ← forceMap_apply]
  refine H.inner_eq_zero_of_mem_ker_divH_of_mem_range_gradH ?_
    ((H.mem_isoPerturbationFlux_iff φ j j'').mp hj'')
  rw [← neg_sub j j']
  exact Submodule.neg_mem _ ((H.mem_isoVelocityFlux_iff j j').mp hj')

/-- Variational characterization of `f` as a minimizer of `f' ↦ forceBregman φ f' f''` over
`H.isoPerturbationForce f` for any fixed `f'' ∈ H.isoVelocityForce φ f`. -/
theorem isMinOn_forceBregman_isoPerturbationForce (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) {f f'' : EuclideanSpace ℝ E}
    (hf'' : f'' ∈ H.isoVelocityForce φ f) :
    IsMinOn (fun f' ↦ forceBregman φ f' f'') (H.isoPerturbationForce f) f := fun f' hf' ↦ by
  change forceBregman φ f f'' ≤ forceBregman φ f' f''
  rw [forceBregman_pythagorean H φ hf' hf'']
  linarith [IsDissipationPotential.forceBregman_nonneg hφ f' f]

/-- Uniqueness of the variational minimizer on `H.isoPerturbationForce f`. -/
theorem eq_of_forceBregman_le_on_isoPerturbationForce (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) {f f' f'' : EuclideanSpace ℝ E}
    (hf'' : f'' ∈ H.isoVelocityForce φ f) (hf' : f' ∈ H.isoPerturbationForce f)
    (hle : forceBregman φ f' f'' ≤ forceBregman φ f f'') : f' = f := by
  rw [forceBregman_pythagorean H φ hf' hf''] at hle
  exact (IsDissipationPotential.forceBregman_eq_zero_iff hφ f' f).mp
    (le_antisymm (by linarith) (IsDissipationPotential.forceBregman_nonneg hφ f' f))

/-- Dual variational characterization of `j` as a minimizer of `j' ↦ fluxBregman φ j' j''` over
`H.isoVelocityFlux j` for any fixed `j'' ∈ H.isoPerturbationFlux φ j`. -/
theorem isMinOn_fluxBregman_isoVelocityFlux (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) {j j'' : EuclideanSpace ℝ E}
    (hj'' : j'' ∈ H.isoPerturbationFlux φ j) :
    IsMinOn (fun j' ↦ fluxBregman φ j' j'') (H.isoVelocityFlux j) j := fun j' hj' ↦ by
  change fluxBregman φ j j'' ≤ fluxBregman φ j' j''
  rw [fluxBregman_pythagorean H φ hj' hj'']
  linarith [IsDissipationPotential.fluxBregman_nonneg hφ j' j]

/-- Uniqueness of the dual variational minimizer on `H.isoVelocityFlux j`. -/
theorem eq_of_fluxBregman_le_on_isoVelocityFlux (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) {j j' j'' : EuclideanSpace ℝ E}
    (hj'' : j'' ∈ H.isoPerturbationFlux φ j) (hj' : j' ∈ H.isoVelocityFlux j)
    (hle : fluxBregman φ j' j'' ≤ fluxBregman φ j j'') : j' = j := by
  rw [fluxBregman_pythagorean H φ hj' hj''] at hle
  exact (IsDissipationPotential.fluxBregman_eq_zero_iff hφ j' j).mp
    (le_antisymm (by linarith) (IsDissipationPotential.fluxBregman_nonneg hφ j' j))

/-- `f` is the unique intersection point of `H.isoPerturbationForce f` and
`H.isoVelocityForce φ f`. -/
@[simp]
theorem isoPerturbationForce_inter_isoVelocityForce (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) (f : EuclideanSpace ℝ E) :
    H.isoPerturbationForce f ∩ H.isoVelocityForce φ f = {f} := by
  ext f'
  simp only [mem_inter_iff, mem_singleton_iff]
  refine ⟨fun ⟨hf'b, hf'c⟩ ↦ eq_of_forceBregman_le_on_isoPerturbationForce H hφ hf'c hf'b ?_, ?_⟩
  · rw [forceBregman_self]; exact IsDissipationPotential.forceBregman_nonneg hφ f f'
  · rintro rfl; exact ⟨self_mem_isoPerturbationForce H _, self_mem_isoVelocityForce H φ _⟩

/-- `j` is the unique intersection point of `H.isoVelocityFlux j` and
`H.isoPerturbationFlux φ j`. -/
@[simp]
theorem isoVelocityFlux_inter_isoPerturbationFlux (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) (j : EuclideanSpace ℝ E) :
    H.isoVelocityFlux j ∩ H.isoPerturbationFlux φ j = {j} := by
  ext j'
  simp only [mem_inter_iff, mem_singleton_iff]
  refine ⟨fun ⟨hj'c, hj'b⟩ ↦ eq_of_fluxBregman_le_on_isoVelocityFlux H hφ hj'b hj'c ?_, ?_⟩
  · rw [fluxBregman_self]; exact IsDissipationPotential.fluxBregman_nonneg hφ j j'
  · rintro rfl; exact ⟨self_mem_isoVelocityFlux H _, self_mem_isoPerturbationFlux H φ _⟩

omit [Fintype V] [Fintype E] in
private lemma exists_add_mem_orthogonal_fluxMap_sub {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {φ : F → ℝ} (hφ : IsDissipationPotential φ)
    (W : Submodule ℝ F) (f₁ j₂ : F) :
    ∃ w₀ : W, ∀ v ∈ W, ⟪v, j₂ - fluxMap φ (f₁ + w₀.1)⟫_ℝ = 0 := by
  let g : W → ℝ := fun w ↦ φ (f₁ + w.1) - ⟪j₂, f₁ + w.1⟫_ℝ
  have hg_cont : Continuous g := by
    have hadd : Continuous (fun w : W ↦ f₁ + w.1) := continuous_const.add continuous_subtype_val
    exact (hφ.continuous.comp hadd).sub (continuous_const.inner hadd)
  obtain ⟨R₀, hR₀⟩ := isOneCoercive_iff.mp hφ.oneCoercive (‖j₂‖ + 1)
  let R : ℝ := max (R₀ + ‖f₁‖) (max (‖f₁‖ + |g 0|) 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨w₀, _, hw₀_min⟩ := (isCompact_closedBall (0 : W) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hg_cont.continuousOn
  have hw₀_glob : ∀ w : W, g w₀ ≤ g w := fun w ↦ by
    by_cases hw : w ∈ Metric.closedBall (0 : W) R
    · exact hw₀_min hw
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw
      have hnorm_tri : ‖w‖ - ‖f₁‖ ≤ ‖f₁ + w.1‖ := by
        have h := norm_sub_le (f₁ + w.1) f₁
        rw [add_sub_cancel_left] at h; exact sub_le_iff_le_add.mpr h
      have hR1 : R₀ + ‖f₁‖ ≤ R := le_max_left _ _
      have hcoer := hR₀ (f₁ + w.1) (by linarith)
      have hcs := real_inner_le_norm j₂ (f₁ + w.1)
      have hg_ge : ‖f₁ + w.1‖ ≤ g w := by dsimp only [g]; linarith
      have h2 : ‖f₁‖ + |g 0| ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
      exact le_trans (hw₀_min (Metric.mem_closedBall_self hR_pos.le))
        (by linarith [le_abs_self (g 0)])
  refine ⟨w₀, fun v hv ↦ ?_⟩
  let f₀ : F := f₁ + w₀.1
  have h0 : (0 : ℝ) • v + f₀ = f₀ := by simp
  have hγ : HasDerivAt (fun t : ℝ ↦ t • v + f₀) v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).add_const f₀
    rwa [one_smul] at h
  have hd₁ : HasDerivAt (fun t : ℝ ↦ φ (t • v + f₀)) ⟪fluxMap φ f₀, v⟫_ℝ 0 := by
    have h := (hφ.differentiable ((0 : ℝ) • v + f₀)).hasFDerivAt.comp_hasDerivAt 0 hγ
    rwa [h0, ← inner_gradient_left, ← fluxMap_apply] at h
  have hd : HasDerivAt (fun t : ℝ ↦ φ (t • v + f₀) - ⟪j₂, t • v + f₀⟫_ℝ)
      (⟪fluxMap φ f₀, v⟫_ℝ - ⟪j₂, v⟫_ℝ) 0 :=
    hd₁.sub ((innerSL ℝ j₂).hasFDerivAt.comp_hasDerivAt 0 hγ)
  have hmin_t : IsLocalMin (fun t : ℝ ↦ φ (t • v + f₀) - ⟪j₂, t • v + f₀⟫_ℝ) 0 :=
    IsMinOn.isLocalMin (fun t _ ↦ by
      change φ ((0 : ℝ) • v + f₀) - ⟪j₂, (0 : ℝ) • v + f₀⟫_ℝ ≤
        φ (t • v + f₀) - ⟪j₂, t • v + f₀⟫_ℝ
      have hgt : t • v + f₀ = f₁ + (w₀.1 + t • v) := by
        dsimp only [f₀]; rw [add_comm (t • v), add_assoc]
      rw [h0, hgt]; exact hw₀_glob (w₀ + t • ⟨v, hv⟩)) Filter.univ_mem
  have hderiv0 : ⟪fluxMap φ f₀, v⟫_ℝ - ⟪j₂, v⟫_ℝ = 0 := hd.deriv ▸ hmin_t.deriv_eq_zero
  rw [real_inner_comm, inner_sub_left]; linarith

/-- **Existence and uniqueness of transverse intersection on the force space**: for any two
forces `f₁` and `f₂`, `H.isoPerturbationForce f₁` and `H.isoVelocityForce φ f₂` intersect at a
unique point `f₀`. -/
theorem existsUnique_mem_isoPerturbationForce_inter_isoVelocityForce
    (H : OrientedHypergraph V E) {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ)
    (f₁ f₂ : EuclideanSpace ℝ E) :
    ∃! f₀ : EuclideanSpace ℝ E,
      f₀ ∈ H.isoPerturbationForce f₁ ∧ f₀ ∈ H.isoVelocityForce φ f₂ := by
  obtain ⟨w₀, hw₀⟩ := exists_add_mem_orthogonal_fluxMap_sub hφ (LinearMap.range H.gradH)
    f₁ (fluxMap φ f₂)
  let f₀ : EuclideanSpace ℝ E := f₁ + w₀.1
  have hf₀_pert : f₀ ∈ H.isoPerturbationForce f₁ := by
    rw [OrientedHypergraph.mem_isoPerturbationForce_iff]; simp [f₀]
  have hf₀_vel : f₀ ∈ H.isoVelocityForce φ f₂ := by
    rw [OrientedHypergraph.mem_isoVelocityForce_iff, ← H.orthogonal_range_gradH,
      Submodule.mem_orthogonal]
    exact hw₀
  refine ⟨f₀, ⟨hf₀_pert, hf₀_vel⟩, fun f' ⟨hf'_pert, hf'_vel⟩ ↦ ?_⟩
  have heq_pert := (isoPerturbationForce_eq_iff H f₁ f₀).mpr
    ((H.mem_isoPerturbationForce_iff f₁ f₀).mp hf₀_pert)
  have heq_vel := (isoVelocityForce_eq_iff H φ f₂ f₀).mpr
    ((H.mem_isoVelocityForce_iff φ f₂ f₀).mp hf₀_vel)
  have hmem : f' ∈ H.isoPerturbationForce f₀ ∩ H.isoVelocityForce φ f₀ :=
    ⟨heq_pert ▸ hf'_pert, heq_vel ▸ hf'_vel⟩
  rwa [isoPerturbationForce_inter_isoVelocityForce H hφ f₀, mem_singleton_iff] at hmem

/-- **Existence and uniqueness of transverse intersection on the flux space**: for any two
fluxes `j₁` and `j₂`, `H.isoVelocityFlux j₁` and `H.isoPerturbationFlux φ j₂` intersect at a
unique point `j₀`. -/
theorem existsUnique_mem_isoVelocityFlux_inter_isoPerturbationFlux
    (H : OrientedHypergraph V E) {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ)
    (j₁ j₂ : EuclideanSpace ℝ E) :
    ∃! j₀ : EuclideanSpace ℝ E,
      j₀ ∈ H.isoVelocityFlux j₁ ∧ j₀ ∈ H.isoPerturbationFlux φ j₂ := by
  obtain ⟨f₀, ⟨hf₀_pert, hf₀_vel⟩, hf₀_uniq⟩ :=
    existsUnique_mem_isoPerturbationForce_inter_isoVelocityForce H hφ
      (forceMap φ j₂) (forceMap φ j₁)
  refine ⟨fluxMap φ f₀, ⟨?_, ?_⟩, fun j' ⟨hj'_vel, hj'_pert⟩ ↦ ?_⟩
  · rw [OrientedHypergraph.mem_isoVelocityFlux_iff]
    have hv := (H.mem_isoVelocityForce_iff φ (forceMap φ j₁) f₀).mp hf₀_vel
    rwa [hφ.fluxMap_forceMap] at hv
  · rw [OrientedHypergraph.mem_isoPerturbationFlux_iff, hφ.forceMap_fluxMap]
    exact (H.mem_isoPerturbationForce_iff (forceMap φ j₂) f₀).mp hf₀_pert
  · have hfj' : forceMap φ j' = f₀ := hf₀_uniq (forceMap φ j') ⟨by
      rw [OrientedHypergraph.mem_isoPerturbationForce_iff]
      exact (H.mem_isoPerturbationFlux_iff φ j₂ j').mp hj'_pert, by
      rw [OrientedHypergraph.mem_isoVelocityForce_iff, hφ.fluxMap_forceMap, hφ.fluxMap_forceMap]
      exact (H.mem_isoVelocityFlux_iff j₁ j').mp hj'_vel⟩
    rw [← hfj', hφ.fluxMap_forceMap]

/-- Foliation of the force space by isovelocity leaves indexed by an isoperturbation base. -/
theorem biUnion_isoVelocityForce_isoPerturbationForce (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) (f : EuclideanSpace ℝ E) :
    (⋃ f' ∈ H.isoPerturbationForce f, H.isoVelocityForce φ f') = Set.univ := by
  ext g; simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨f', ⟨hf'_pert, hf'_vel⟩, _⟩ :=
    existsUnique_mem_isoPerturbationForce_inter_isoVelocityForce H hφ f g
  exact ⟨f', hf'_pert, (isoVelocityForce_eq_iff H φ g f').mpr
    ((H.mem_isoVelocityForce_iff φ g f').mp hf'_vel) ▸ self_mem_isoVelocityForce H φ g⟩

/-- Distinct points on an isoperturbation base slice index disjoint isovelocity leaves. -/
theorem disjoint_isoVelocityForce_on_isoPerturbationForce (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) {f f₁ f₂ : EuclideanSpace ℝ E}
    (hf₁ : f₁ ∈ H.isoPerturbationForce f) (hf₂ : f₂ ∈ H.isoPerturbationForce f)
    (hne : f₁ ≠ f₂) : Disjoint (H.isoVelocityForce φ f₁) (H.isoVelocityForce φ f₂) := by
  rw [Set.disjoint_left]; intro g hg₁ hg₂; apply hne
  obtain ⟨f₀, _, huniq⟩ := existsUnique_mem_isoPerturbationForce_inter_isoVelocityForce H hφ f g
  have hmem : ∀ {z}, z ∈ H.isoPerturbationForce f → g ∈ H.isoVelocityForce φ z → z = f₀ :=
    fun {z} hz hg ↦ huniq z ⟨hz, by
      rw [OrientedHypergraph.mem_isoVelocityForce_iff, ← neg_sub (fluxMap φ z) (fluxMap φ g)]
      exact Submodule.neg_mem _ ((H.mem_isoVelocityForce_iff φ z g).mp hg)⟩
  exact (hmem hf₁ hg₁).trans (hmem hf₂ hg₂).symm

/-- Dual foliation of the force space by isoperturbation leaves indexed by an isovelocity base. -/
theorem biUnion_isoPerturbationForce_isoVelocityForce (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) (f : EuclideanSpace ℝ E) :
    (⋃ f' ∈ H.isoVelocityForce φ f, H.isoPerturbationForce f') = Set.univ := by
  ext g; simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨f', ⟨hf'_pert, hf'_vel⟩, _⟩ :=
    existsUnique_mem_isoPerturbationForce_inter_isoVelocityForce H hφ g f
  exact ⟨f', hf'_vel, (isoPerturbationForce_eq_iff H g f').mpr
    ((H.mem_isoPerturbationForce_iff g f').mp hf'_pert) ▸ self_mem_isoPerturbationForce H g⟩

/-- Distinct points on an isovelocity base slice index disjoint isoperturbation leaves. -/
theorem disjoint_isoPerturbationForce_on_isoVelocityForce (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) {f f₁ f₂ : EuclideanSpace ℝ E}
    (hf₁ : f₁ ∈ H.isoVelocityForce φ f) (hf₂ : f₂ ∈ H.isoVelocityForce φ f) (hne : f₁ ≠ f₂) :
    Disjoint (H.isoPerturbationForce f₁) (H.isoPerturbationForce f₂) := by
  rw [Set.disjoint_left]; intro g hg₁ hg₂; apply hne
  obtain ⟨f₀, _, huniq⟩ := existsUnique_mem_isoPerturbationForce_inter_isoVelocityForce H hφ g f
  have hmem : ∀ {z}, z ∈ H.isoVelocityForce φ f → g ∈ H.isoPerturbationForce z → z = f₀ :=
    fun {z} hz hg ↦ huniq z ⟨by
      rw [OrientedHypergraph.mem_isoPerturbationForce_iff, ← neg_sub z g]
      exact Submodule.neg_mem _ ((H.mem_isoPerturbationForce_iff z g).mp hg), hz⟩
  exact (hmem hf₁ hg₁).trans (hmem hf₂ hg₂).symm

/-- Foliation of the flux space by isovelocity leaves indexed by an isoperturbation base. -/
theorem biUnion_isoVelocityFlux_isoPerturbationFlux (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) (j : EuclideanSpace ℝ E) :
    (⋃ j' ∈ H.isoPerturbationFlux φ j, H.isoVelocityFlux j') = Set.univ := by
  ext g; simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨j', ⟨hj'_vel, hj'_pert⟩, _⟩ :=
    existsUnique_mem_isoVelocityFlux_inter_isoPerturbationFlux H hφ g j
  exact ⟨j', hj'_pert, (isoVelocityFlux_eq_iff H g j').mpr
    ((H.mem_isoVelocityFlux_iff g j').mp hj'_vel) ▸ self_mem_isoVelocityFlux H g⟩

/-- Dual foliation of the flux space by isoperturbation leaves indexed by an isovelocity base. -/
theorem biUnion_isoPerturbationFlux_isoVelocityFlux (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) (j : EuclideanSpace ℝ E) :
    (⋃ j' ∈ H.isoVelocityFlux j, H.isoPerturbationFlux φ j') = Set.univ := by
  ext g; simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨j', ⟨hj'_vel, hj'_pert⟩, _⟩ :=
    existsUnique_mem_isoVelocityFlux_inter_isoPerturbationFlux H hφ j g
  exact ⟨j', hj'_vel, (isoPerturbationFlux_eq_iff H φ g j').mpr
    ((H.mem_isoPerturbationFlux_iff φ g j').mp hj'_pert) ▸ self_mem_isoPerturbationFlux H φ g⟩

/-- Image of `H.isoPerturbationForce f` under `fluxMap φ` is
`H.isoPerturbationFlux φ (fluxMap φ f)`. -/
@[simp]
theorem image_fluxMap_isoPerturbationForce (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) (f : EuclideanSpace ℝ E) :
    fluxMap φ '' H.isoPerturbationForce f = H.isoPerturbationFlux φ (fluxMap φ f) := by
  ext j'
  simp only [mem_image, OrientedHypergraph.mem_isoPerturbationForce_iff,
    OrientedHypergraph.mem_isoPerturbationFlux_iff, hφ.forceMap_fluxMap]
  exact ⟨fun ⟨f', hf', h⟩ ↦ h ▸ by rwa [hφ.forceMap_fluxMap],
    fun hj' ↦ ⟨forceMap φ j', hj', hφ.fluxMap_forceMap j'⟩⟩

/-- **Legendre slice correspondence characterization (`fluxMap`)**: `fluxMap φ` maps both
`H.isoPerturbationForce f` onto `H.isoPerturbationFlux φ j` and `H.isoVelocityForce φ f` onto
`H.isoVelocityFlux j` if and only if `j = fluxMap φ f`. -/
theorem image_fluxMap_slices_eq_iff (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ)
    (f j : EuclideanSpace ℝ E) :
    (fluxMap φ '' H.isoPerturbationForce f = H.isoPerturbationFlux φ j ∧
      fluxMap φ '' H.isoVelocityForce φ f = H.isoVelocityFlux j) ↔ j = fluxMap φ f := by
  refine ⟨fun ⟨hpert, hvel⟩ ↦ ?_, fun hj ↦ hj ▸
    ⟨image_fluxMap_isoPerturbationForce H hφ f, image_fluxMap_isoVelocityForce H hφ f⟩⟩
  have hmem : fluxMap φ f ∈ H.isoVelocityFlux j ∩ H.isoPerturbationFlux φ j :=
    ⟨hvel ▸ mem_image_of_mem (fluxMap φ) (self_mem_isoVelocityForce H φ f),
      hpert ▸ mem_image_of_mem (fluxMap φ) (self_mem_isoPerturbationForce H f)⟩
  rw [isoVelocityFlux_inter_isoPerturbationFlux H hφ j, mem_singleton_iff] at hmem
  exact hmem.symm

/-- **Legendre slice correspondence characterization (`forceMap`)**: `forceMap φ` maps both
`H.isoPerturbationFlux φ j` onto `H.isoPerturbationForce f` and `H.isoVelocityFlux j` onto
`H.isoVelocityForce φ f` if and only if `f = forceMap φ j`. -/
theorem image_forceMap_slices_eq_iff (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ)
    (f j : EuclideanSpace ℝ E) :
    (forceMap φ '' H.isoPerturbationFlux φ j = H.isoPerturbationForce f ∧
      forceMap φ '' H.isoVelocityFlux j = H.isoVelocityForce φ f) ↔ f = forceMap φ j := by
  refine ⟨fun ⟨hpert, hvel⟩ ↦ ?_, fun hf ↦ ?_⟩
  · have hmem : forceMap φ j ∈ H.isoPerturbationForce f ∩ H.isoVelocityForce φ f :=
      ⟨hpert ▸ mem_image_of_mem (forceMap φ) (self_mem_isoPerturbationFlux H φ j),
        hvel ▸ mem_image_of_mem (forceMap φ) (self_mem_isoVelocityFlux H j)⟩
    rw [isoPerturbationForce_inter_isoVelocityForce H hφ f, mem_singleton_iff] at hmem
    exact hmem.symm
  · subst hf
    refine ⟨Set.ext fun f' ↦ ?_, Set.ext fun f' ↦ ?_⟩
    · simp only [mem_image, OrientedHypergraph.mem_isoPerturbationFlux_iff,
        OrientedHypergraph.mem_isoPerturbationForce_iff]
      exact ⟨fun ⟨_, hj', h⟩ ↦ h ▸ hj',
        fun hf' ↦ ⟨fluxMap φ f', by rwa [hφ.forceMap_fluxMap], hφ.forceMap_fluxMap f'⟩⟩
    · simp only [mem_image, OrientedHypergraph.mem_isoVelocityFlux_iff,
        OrientedHypergraph.mem_isoVelocityForce_iff, hφ.fluxMap_forceMap]
      exact ⟨fun ⟨_, hj', h⟩ ↦ h ▸ by rwa [hφ.fluxMap_forceMap],
        fun hf' ↦ ⟨fluxMap φ f', hf', hφ.forceMap_fluxMap f'⟩⟩

private lemma fluxMap_mem_isoPerturbationFlux (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) {f : EuclideanSpace ℝ E}
    (x : H.isoPerturbationForce f) :
    fluxMap φ x.1 ∈ H.isoPerturbationFlux φ (fluxMap φ f) := by
  rw [OrientedHypergraph.mem_isoPerturbationFlux_iff, hφ.forceMap_fluxMap, hφ.forceMap_fluxMap]
  exact (H.mem_isoPerturbationForce_iff f x.1).mp x.2

private lemma forceMap_mem_isoPerturbationForce (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) {f : EuclideanSpace ℝ E}
    (y : H.isoPerturbationFlux φ (fluxMap φ f)) :
    forceMap φ y.1 ∈ H.isoPerturbationForce f := by
  rw [OrientedHypergraph.mem_isoPerturbationForce_iff]
  have hy := (H.mem_isoPerturbationFlux_iff φ (fluxMap φ f) y.1).mp y.2
  rwa [hφ.forceMap_fluxMap] at hy

/-- Restricted Legendre homeomorphism between `H.isoPerturbationForce f` and
`H.isoPerturbationFlux φ (fluxMap φ f)`. -/
def isoPerturbationSliceHomeomorph (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) (f : EuclideanSpace ℝ E) :
    H.isoPerturbationForce f ≃ₜ H.isoPerturbationFlux φ (fluxMap φ f) where
  toFun x := ⟨fluxMap φ x.1, fluxMap_mem_isoPerturbationFlux H hφ x⟩
  invFun y := ⟨forceMap φ y.1, forceMap_mem_isoPerturbationForce H hφ y⟩
  left_inv x := Subtype.ext (hφ.forceMap_fluxMap x.1)
  right_inv y := Subtype.ext (hφ.fluxMap_forceMap y.1)
  continuous_toFun := (hφ.continuous_fluxMap.comp continuous_subtype_val).subtype_mk
    (fluxMap_mem_isoPerturbationFlux H hφ)
  continuous_invFun := (hφ.continuous_forceMap.comp continuous_subtype_val).subtype_mk
    (forceMap_mem_isoPerturbationForce H hφ)

end BothFintype

end DualFoliations

/-! ### 2. Canonical Cycle and Boundary Foliation Projections -/

section FoliationProjections

private def totalizedInter {α : Type*} [Zero α] (S T : Set α) : α := by
  classical
  exact if h : ∃ x, x ∈ S ∧ x ∈ T then Classical.choose h else 0

private lemma totalizedInter_mem {α : Type*} [Zero α] {S T : Set α}
    (hu : ∃! x, x ∈ S ∧ x ∈ T) : totalizedInter S T ∈ S ∧ totalizedInter S T ∈ T := by
  classical
  obtain ⟨x, hx, _⟩ := hu
  rw [totalizedInter]
  split_ifs with hex
  · exact Classical.choose_spec hex
  · exact (hex ⟨x, hx⟩).elim

private lemma totalizedInter_eq_iff {α : Type*} [Zero α] {S T : Set α}
    (hu : ∃! x, x ∈ S ∧ x ∈ T) (x₀ : α) :
    totalizedInter S T = x₀ ↔ x₀ ∈ S ∧ x₀ ∈ T := by
  have hm := totalizedInter_mem hu
  obtain ⟨_, _, huniq⟩ := hu
  exact ⟨fun h ↦ h ▸ hm, fun hx₀ ↦ (huniq _ hm).trans (huniq _ hx₀).symm⟩

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Cycle force `f^c`, the unique point in `H.isoPerturbationForce f ∩ H.isoVelocityForce φ 0`. -/
def cycleForce (H : OrientedHypergraph V E) (φ : EuclideanSpace ℝ E → ℝ)
    (f : EuclideanSpace ℝ E) : EuclideanSpace ℝ E :=
  totalizedInter (H.isoPerturbationForce f) (H.isoVelocityForce φ 0)

/-- Boundary force `f^b`, the unique point in
`H.isoPerturbationForce 0 ∩ H.isoVelocityForce φ f`. -/
def boundaryForce (H : OrientedHypergraph V E) (φ : EuclideanSpace ℝ E → ℝ)
    (f : EuclideanSpace ℝ E) : EuclideanSpace ℝ E :=
  totalizedInter (H.isoPerturbationForce 0) (H.isoVelocityForce φ f)

/-- Boundary flux `j^b`, the unique point in `H.isoVelocityFlux j ∩ H.isoPerturbationFlux φ 0`. -/
def boundaryFlux (H : OrientedHypergraph V E) (φ : EuclideanSpace ℝ E → ℝ)
    (j : EuclideanSpace ℝ E) : EuclideanSpace ℝ E :=
  totalizedInter (H.isoVelocityFlux j) (H.isoPerturbationFlux φ 0)

/-- Cycle flux `j^c`, the unique point in `H.isoPerturbationFlux φ j ∩ H.isoVelocityFlux 0`. -/
def cycleFlux (H : OrientedHypergraph V E) (φ : EuclideanSpace ℝ E → ℝ)
    (j : EuclideanSpace ℝ E) : EuclideanSpace ℝ E :=
  totalizedInter (H.isoPerturbationFlux φ j) (H.isoVelocityFlux 0)

theorem cycleForce_mem_spec (H : OrientedHypergraph V E) {φ : EuclideanSpace ℝ E → ℝ}
    (hφ : IsDissipationPotential φ) (f : EuclideanSpace ℝ E) :
    cycleForce H φ f ∈ H.isoPerturbationForce f ∧ cycleForce H φ f ∈ H.isoVelocityForce φ 0 :=
  totalizedInter_mem (existsUnique_mem_isoPerturbationForce_inter_isoVelocityForce H hφ f 0)

theorem cycleForce_eq_iff (H : OrientedHypergraph V E) {φ : EuclideanSpace ℝ E → ℝ}
    (hφ : IsDissipationPotential φ) (f f₀ : EuclideanSpace ℝ E) :
    cycleForce H φ f = f₀ ↔ f₀ ∈ H.isoPerturbationForce f ∧ f₀ ∈ H.isoVelocityForce φ 0 :=
  totalizedInter_eq_iff (existsUnique_mem_isoPerturbationForce_inter_isoVelocityForce H hφ f 0) f₀

theorem boundaryForce_mem_spec (H : OrientedHypergraph V E) {φ : EuclideanSpace ℝ E → ℝ}
    (hφ : IsDissipationPotential φ) (f : EuclideanSpace ℝ E) :
    boundaryForce H φ f ∈ H.isoPerturbationForce 0 ∧ boundaryForce H φ f ∈ H.isoVelocityForce φ f :=
  totalizedInter_mem (existsUnique_mem_isoPerturbationForce_inter_isoVelocityForce H hφ 0 f)

theorem boundaryForce_eq_iff (H : OrientedHypergraph V E) {φ : EuclideanSpace ℝ E → ℝ}
    (hφ : IsDissipationPotential φ) (f f₀ : EuclideanSpace ℝ E) :
    boundaryForce H φ f = f₀ ↔ f₀ ∈ H.isoPerturbationForce 0 ∧ f₀ ∈ H.isoVelocityForce φ f :=
  totalizedInter_eq_iff (existsUnique_mem_isoPerturbationForce_inter_isoVelocityForce H hφ 0 f) f₀

theorem boundaryFlux_mem_spec (H : OrientedHypergraph V E) {φ : EuclideanSpace ℝ E → ℝ}
    (hφ : IsDissipationPotential φ) (j : EuclideanSpace ℝ E) :
    boundaryFlux H φ j ∈ H.isoVelocityFlux j ∧ boundaryFlux H φ j ∈ H.isoPerturbationFlux φ 0 :=
  totalizedInter_mem (existsUnique_mem_isoVelocityFlux_inter_isoPerturbationFlux H hφ j 0)

theorem boundaryFlux_eq_iff (H : OrientedHypergraph V E) {φ : EuclideanSpace ℝ E → ℝ}
    (hφ : IsDissipationPotential φ) (j j₀ : EuclideanSpace ℝ E) :
    boundaryFlux H φ j = j₀ ↔ j₀ ∈ H.isoVelocityFlux j ∧ j₀ ∈ H.isoPerturbationFlux φ 0 :=
  totalizedInter_eq_iff (existsUnique_mem_isoVelocityFlux_inter_isoPerturbationFlux H hφ j 0) j₀

private lemma existsUnique_cycleFlux_inter (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) (j : EuclideanSpace ℝ E) :
    ∃! j₀, j₀ ∈ H.isoPerturbationFlux φ j ∧ j₀ ∈ H.isoVelocityFlux 0 :=
  let ⟨j₀, hj₀, hu⟩ := existsUnique_mem_isoVelocityFlux_inter_isoPerturbationFlux H hφ 0 j
  ⟨j₀, ⟨hj₀.2, hj₀.1⟩, fun g hg ↦ hu g ⟨hg.2, hg.1⟩⟩

theorem cycleFlux_mem_spec (H : OrientedHypergraph V E) {φ : EuclideanSpace ℝ E → ℝ}
    (hφ : IsDissipationPotential φ) (j : EuclideanSpace ℝ E) :
    cycleFlux H φ j ∈ H.isoPerturbationFlux φ j ∧ cycleFlux H φ j ∈ H.isoVelocityFlux 0 :=
  totalizedInter_mem (existsUnique_cycleFlux_inter H hφ j)

theorem cycleFlux_eq_iff (H : OrientedHypergraph V E) {φ : EuclideanSpace ℝ E → ℝ}
    (hφ : IsDissipationPotential φ) (j j₀ : EuclideanSpace ℝ E) :
    cycleFlux H φ j = j₀ ↔ j₀ ∈ H.isoPerturbationFlux φ j ∧ j₀ ∈ H.isoVelocityFlux 0 :=
  totalizedInter_eq_iff (existsUnique_cycleFlux_inter H hφ j) j₀

theorem fluxMap_cycleForce_mem_ker_divH (H : OrientedHypergraph V E) {φ : EuclideanSpace ℝ E → ℝ}
    (hφ : IsDissipationPotential φ) (f : EuclideanSpace ℝ E) :
    fluxMap φ (cycleForce H φ f) ∈ LinearMap.ker H.divH := by
  simpa [hφ.fluxMap_zero] using Submodule.neg_mem _
    ((H.mem_isoVelocityForce_iff φ 0 _).mp (cycleForce_mem_spec H hφ f).2)

theorem boundaryForce_mem_range_gradH (H : OrientedHypergraph V E) {φ : EuclideanSpace ℝ E → ℝ}
    (hφ : IsDissipationPotential φ) (f : EuclideanSpace ℝ E) :
    boundaryForce H φ f ∈ LinearMap.range H.gradH := by
  simpa using Submodule.neg_mem _
    ((H.mem_isoPerturbationForce_iff 0 _).mp (boundaryForce_mem_spec H hφ f).1)

theorem cycleFlux_mem_ker_divH (H : OrientedHypergraph V E) {φ : EuclideanSpace ℝ E → ℝ}
    (hφ : IsDissipationPotential φ) (j : EuclideanSpace ℝ E) :
    cycleFlux H φ j ∈ LinearMap.ker H.divH := by
  simpa using Submodule.neg_mem _
    ((H.mem_isoVelocityFlux_iff 0 _).mp (cycleFlux_mem_spec H hφ j).2)

theorem forceMap_boundaryFlux_mem_range_gradH (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) (j : EuclideanSpace ℝ E) :
    forceMap φ (boundaryFlux H φ j) ∈ LinearMap.range H.gradH := by
  simpa [hφ.forceMap_zero] using Submodule.neg_mem _
    ((H.mem_isoPerturbationFlux_iff φ 0 _).mp (boundaryFlux_mem_spec H hφ j).2)

/-- **Legendre duality between `boundaryForce` and `boundaryFlux`**:
`fluxMap φ (boundaryForce H φ f) = boundaryFlux H φ (fluxMap φ f)`. -/
theorem fluxMap_boundaryForce (H : OrientedHypergraph V E) {φ : EuclideanSpace ℝ E → ℝ}
    (hφ : IsDissipationPotential φ) (f : EuclideanSpace ℝ E) :
    fluxMap φ (boundaryForce H φ f) = boundaryFlux H φ (fluxMap φ f) := by
  symm; rw [boundaryFlux_eq_iff H hφ]
  obtain ⟨hb_pert, hb_vel⟩ := boundaryForce_mem_spec H hφ f
  refine ⟨(H.mem_isoVelocityFlux_iff _ _).mpr ((H.mem_isoVelocityForce_iff φ f _).mp hb_vel), ?_⟩
  rw [OrientedHypergraph.mem_isoPerturbationFlux_iff, hφ.forceMap_zero, hφ.forceMap_fluxMap]
  exact (H.mem_isoPerturbationForce_iff 0 _).mp hb_pert

/-- **Legendre duality between `cycleForce` and `cycleFlux`**:
`fluxMap φ (cycleForce H φ f) = cycleFlux H φ (fluxMap φ f)`. -/
theorem fluxMap_cycleForce (H : OrientedHypergraph V E) {φ : EuclideanSpace ℝ E → ℝ}
    (hφ : IsDissipationPotential φ) (f : EuclideanSpace ℝ E) :
    fluxMap φ (cycleForce H φ f) = cycleFlux H φ (fluxMap φ f) := by
  symm; rw [cycleFlux_eq_iff H hφ]
  obtain ⟨hc_pert, hc_vel⟩ := cycleForce_mem_spec H hφ f
  refine ⟨?_, ?_⟩
  · rw [OrientedHypergraph.mem_isoPerturbationFlux_iff, hφ.forceMap_fluxMap, hφ.forceMap_fluxMap]
    exact (H.mem_isoPerturbationForce_iff f _).mp hc_pert
  · rw [OrientedHypergraph.mem_isoVelocityFlux_iff, ← hφ.fluxMap_zero]
    exact (H.mem_isoVelocityForce_iff φ 0 _).mp hc_vel

/-- **Dual dissipation potential splitting**:
`φ f = forceBregman φ f (cycleForce H φ f) + φ (cycleForce H φ f)`. -/
theorem dualPot_eq_forceBregman_add_cycleForce (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) (f : EuclideanSpace ℝ E) :
    φ f = forceBregman φ f (cycleForce H φ f) + φ (cycleForce H φ f) := by
  obtain ⟨hc_pert, hc_vel⟩ := cycleForce_mem_spec H hφ f
  have hf_pert : f ∈ H.isoPerturbationForce (cycleForce H φ f) := by
    rw [OrientedHypergraph.mem_isoPerturbationForce_iff, ← neg_sub f]
    exact Submodule.neg_mem _ ((H.mem_isoPerturbationForce_iff f _).mp hc_pert)
  have h0_vel : (0 : EuclideanSpace ℝ E) ∈ H.isoVelocityForce φ (cycleForce H φ f) := by
    rw [OrientedHypergraph.mem_isoVelocityForce_iff, ← neg_sub (fluxMap φ 0)]
    exact Submodule.neg_mem _ ((H.mem_isoVelocityForce_iff φ 0 _).mp hc_vel)
  have hpyth := forceBregman_pythagorean H φ hf_pert h0_vel
  rwa [hφ.forceBregman_zero_right, hφ.forceBregman_zero_right] at hpyth

/-- **Primal dissipation potential splitting**:
`legendreDual φ j = fluxBregman φ j (boundaryFlux H φ j) + legendreDual φ (boundaryFlux H φ j)`. -/
theorem legendreDual_eq_fluxBregman_add_boundaryFlux (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hφ : IsDissipationPotential φ) (j : EuclideanSpace ℝ E) :
    legendreDual φ j =
      fluxBregman φ j (boundaryFlux H φ j) + legendreDual φ (boundaryFlux H φ j) := by
  obtain ⟨hb_vel, hb_pert⟩ := boundaryFlux_mem_spec H hφ j
  have hj_vel : j ∈ H.isoVelocityFlux (boundaryFlux H φ j) := by
    rw [OrientedHypergraph.mem_isoVelocityFlux_iff, ← neg_sub j]
    exact Submodule.neg_mem _ ((H.mem_isoVelocityFlux_iff j _).mp hb_vel)
  have h0_pert : (0 : EuclideanSpace ℝ E) ∈ H.isoPerturbationFlux φ (boundaryFlux H φ j) := by
    rw [OrientedHypergraph.mem_isoPerturbationFlux_iff, ← neg_sub (forceMap φ 0)]
    exact Submodule.neg_mem _ ((H.mem_isoPerturbationFlux_iff φ 0 _).mp hb_pert)
  have hpyth := fluxBregman_pythagorean H φ hj_vel h0_pert
  rwa [hφ.fluxBregman_zero_right, hφ.fluxBregman_zero_right] at hpyth

private lemma clusterPt_mem_closed {X W Z : Type*} [TopologicalSpace X] [TopologicalSpace W]
    [TopologicalSpace Z] {g : X → W} {F : X × W → Z} {C : Set Z} (hC : IsClosed C)
    (hF : Continuous F) {x₀ : X} {w₀ : W} (hall : ∀ x, F (x, g x) ∈ C)
    (hw : ClusterPt w₀ (Filter.map g (𝓝 x₀))) : F (x₀, w₀) ∈ C := by
  have hpair : ClusterPt (x₀, w₀) (Filter.map (fun x : X ↦ (x, g x)) (𝓝 x₀)) := by
    rw [clusterPt_iff_nonempty] at hw ⊢
    intro U hU V hV; rw [Filter.mem_map] at hV
    obtain ⟨U₁, hU₁, U₂, hU₂, hUprod⟩ := mem_nhds_prod_iff.mp hU
    obtain ⟨w, hwU₂, y, ⟨hyU₁, hyV⟩, rfl⟩ := hw hU₂ (Filter.image_mem_map (Filter.inter_mem hU₁ hV))
    exact ⟨(y, g y), hUprod ⟨hyU₁, hwU₂⟩, Set.mem_preimage.mp hyV⟩
  have hcl : ClusterPt (F (x₀, w₀)) (Filter.map (F ∘ fun x : X ↦ (x, g x)) (𝓝 x₀)) := by
    rw [← Filter.map_map]; exact hpair.map hF.continuousAt tendsto_id
  rw [← hC.closure_eq]
  exact mem_closure_iff_clusterPt.mpr
    (hcl.mono (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hall))))

/-- Parametric joint continuity of `(y, f) ↦ cycleForce H (Ψstar y) f`. -/
theorem continuous_cycleForce_uncurry {Y : Type*} [TopologicalSpace Y]
    (H : OrientedHypergraph V E) {Ψstar : Y → EuclideanSpace ℝ E → ℝ}
    (hY : ∀ y : Y, IsDissipationPotential (Ψstar y))
    (hcontΨ : Continuous (Function.uncurry Ψstar))
    (hcontFlux : Continuous (fun p : Y × EuclideanSpace ℝ E ↦ fluxMap (Ψstar p.1) p.2)) :
    Continuous (fun p : Y × EuclideanSpace ℝ E ↦ cycleForce H (Ψstar p.1) p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨y₀, f₀⟩
  obtain ⟨U, hU_nhds, R₀, _, hcoer⟩ :=
    IsDissipationPotential.exists_nhds_uniform_coercive hY hcontΨ y₀ 1
  set M := Ψstar y₀ f₀ + 1
  set R := max R₀ (max M 1)
  have hΨ_lt : ∀ᶠ p : Y × EuclideanSpace ℝ E in 𝓝 (y₀, f₀), Ψstar p.1 p.2 < M :=
    hcontΨ.continuousAt (isOpen_Iio.mem_nhds (by simp [M]))
  have hmem : ∀ᶠ p : Y × EuclideanSpace ℝ E in 𝓝 (y₀, f₀),
      cycleForce H (Ψstar p.1) p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ E) R := by
    filter_upwards [prod_mem_nhds hU_nhds univ_mem, hΨ_lt] with p ⟨hpU, _⟩ hpM
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have hcoer_fc := hcoer p.1 hpU _ (le_trans (le_max_left R₀ _) hnot.le)
    have hsplit := dualPot_eq_forceBregman_add_cycleForce H (hY p.1) p.2
    have hnn := (hY p.1).forceBregman_nonneg p.2 (cycleForce H (Ψstar p.1) p.2)
    linarith [le_trans (le_max_left M 1) (le_max_right R₀ (max M 1))]
  refine IsDissipationPotential.tendsto_of_compact_unique_cluster (isCompact_closedBall 0 R)
    hmem fun fStar _ hfStar ↦ ((cycleForce_eq_iff H (hY y₀) f₀ fStar).mpr ⟨?_, ?_⟩).symm
  · rw [OrientedHypergraph.mem_isoPerturbationForce_iff, ← SetLike.mem_coe]
    exact clusterPt_mem_closed (Submodule.isClosed_of_finiteDimensional _)
      ((continuous_snd.comp continuous_fst).sub continuous_snd)
      (fun p ↦ (H.mem_isoPerturbationForce_iff p.2 _).mp (cycleForce_mem_spec H (hY p.1) p.2).1)
      hfStar
  · rw [OrientedHypergraph.mem_isoVelocityForce_iff, (hY y₀).fluxMap_zero, zero_sub]
    refine Submodule.neg_mem _ ?_
    rw [← SetLike.mem_coe]
    exact clusterPt_mem_closed (Submodule.isClosed_of_finiteDimensional _)
      (hcontFlux.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (fun p ↦ fluxMap_cycleForce_mem_ker_divH H (hY p.1) p.2) hfStar

end FoliationProjections

end Papers.arxiv_2510_27268
