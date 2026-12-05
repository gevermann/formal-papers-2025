module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Sungkyu Jung, "General
   M-estimators of location on Riemannian manifolds: existence and uniqueness",
   arXiv:2508.16149v2, https://arxiv.org/abs/2508.16149v2, DOI:
   https://doi.org/10.1016/j.spl.2026.110670. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.Algebra.Module.Determinant

import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue

/-!
# Critical-Point Uniqueness on Balls via Homological Degree

Formalization in Lean with standard axioms of the topological degree / Poincaré–Hopf uniqueness
step on Euclidean balls from Jongmin Lee and Sungkyu Jung, *General M-estimators of location on
Riemannian manifolds: existence and uniqueness* (`arXiv:2508.16149v2`).

For a continuous vector field `g` on a closed ball in a finite-dimensional real inner product space
`V` pointing strictly outward on the boundary sphere (`⟪g x, x⟫ > 0` for `‖x‖ = r`) and admitting a
strictly positive-definite Fréchet derivative at every interior zero (`⟪g' v, v⟫ > 0` for `v ≠ 0`),
extending `g` radially outside the ball yields a proper continuous self-map properly homotopic to
the identity with Jacobian determinant strictly positive at every zero. Counting preimages of `0`
via the homological degree (`TauCeti.HomologicalOrientation.degree_eq_ncard_sub_ncard`) shows that
`g` has a unique zero in the open ball. Specializing `g` via the Fréchet–Riesz isomorphism to the
gradient of a scalar function `f : V → ℝ` yields uniqueness of interior critical points under an
outward boundary derivative condition and positive-definite Hessian at interior critical points.

## Main declarations

- `Papers.arxiv_2508_16149.det_pos_of_inner_pos`: a continuous linear endomorphism `A` on a
  finite-dimensional real inner product space satisfying `0 < ⟪A v, v⟫` for all `v ≠ 0` has
  strictly positive determinant `0 < A.det`.
- `Papers.arxiv_2508_16149.existsUnique_zero_ball_of_inner_pos`: uniqueness of an interior zero in
  `Metric.ball 0 r` for a vector field on `Metric.closedBall 0 r` pointing strictly outward on
  `Metric.sphere 0 r` whose Fréchet derivative at every interior zero is strictly coercive.
- `Papers.arxiv_2508_16149.existsUnique_criticalPoint_ball_of_fderiv_pos`: uniqueness of an
  interior critical point (`fderiv ℝ f x = 0`) in `Metric.ball 0 r` for `f : V → ℝ` with continuous
  derivative on `Metric.closedBall 0 r`, outward derivative on `Metric.sphere 0 r`, and strictly
  positive-definite second derivative at every interior critical point.
- `Papers.arxiv_2508_16149.existsUnique_criticalPoint_ball_of_contDiffOn`: `C^2` specialization
  of `existsUnique_criticalPoint_ball_of_fderiv_pos` for `ContDiffOn ℝ 2 f (Metric.ball 0 R)` with
  `0 < r < R`.

## Source correspondence

- Proof of Theorem 2(b), Case II (`Δ > 0`, `main.tex` Appendix C):
  `Papers.arxiv_2508_16149.existsUnique_criticalPoint_ball_of_fderiv_pos`,
  `Papers.arxiv_2508_16149.existsUnique_criticalPoint_ball_of_contDiffOn` (via
  `Papers.arxiv_2508_16149.existsUnique_zero_ball_of_inner_pos` and
  `Papers.arxiv_2508_16149.det_pos_of_inner_pos`).
-/

public section

namespace Papers.arxiv_2508_16149

/-- A continuous linear operator on a finite-dimensional real inner product space whose quadratic
form `v ↦ ⟪A v, v⟫` is strictly positive on nonzero vectors has strictly positive determinant. -/
theorem det_pos_of_inner_pos {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] {A : E₀ →L[ℝ] E₀}
    (hA : ∀ v : E₀, v ≠ 0 → 0 < inner ℝ (A v) v) : 0 < A.det := by
  let L : ℝ → E₀ →L[ℝ] E₀ := fun t ↦ (1 - t) • ContinuousLinearMap.id ℝ E₀ + t • A
  let φ : ℝ → ℝ := fun t ↦ (L t).det
  have hφ_cont : Continuous φ := ContinuousLinearMap.continuous_det.comp (by fun_prop)
  have hφ0 : φ 0 = 1 := by
    simp [φ, L, ContinuousLinearMap.det]
  have hφ1 : φ 1 = A.det := by
    simp [φ, L]
  have hφ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≠ 0 := by
    intro t ht
    have hinj : Function.Injective (L t : E₀ →ₗ[ℝ] E₀) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      by_contra hv0
      have hLv : L t v = 0 := hv
      have h_inner_zero : inner ℝ (L t v) v = 0 := by rw [hLv, inner_zero_left]
      have h_inner_eq :
          inner ℝ (L t v) v = (1 - t) * ‖v‖ ^ 2 + t * inner ℝ (A v) v := by
        simp only [L, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hv_norm : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv0) 2
      have hAv : 0 < inner ℝ (A v) v := hA v hv0
      have h_pos : 0 < (1 - t) * ‖v‖ ^ 2 + t * inner ℝ (A v) v := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simpa using hv_norm
        · exact add_pos_of_nonneg_of_pos
            (mul_nonneg (sub_nonneg.2 ht.2) (sq_nonneg ‖v‖)) (mul_pos ht0 hAv)
      linarith
    let e : E₀ ≃ₗ[ℝ] E₀ := LinearEquiv.ofInjectiveEndo (L t : E₀ →ₗ[ℝ] E₀) hinj
    have he : (e : E₀ →ₗ[ℝ] E₀) = (L t : E₀ →ₗ[ℝ] E₀) := rfl
    change LinearMap.det (L t : E₀ →ₗ[ℝ] E₀) ≠ 0
    rw [← he]
    exact e.isUnit_det'.ne_zero
  by_contra h_not_pos
  have h_le : A.det ≤ 0 := not_lt.1 h_not_pos
  have h_lt : φ 1 < 0 := lt_of_le_of_ne (hφ1 ▸ h_le) (hφ_ne 1 ⟨zero_le_one, le_rfl⟩)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (φ 1) (φ 0) := ⟨h_lt.le, hφ0 ▸ zero_le_one⟩
  obtain ⟨t, ht, hφt⟩ :=
    intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hφ_cont.continuousOn h0_mem
  exact hφ_ne t ht hφt

section RadialExtension

variable {E₀ : Type} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]

private noncomputable def radialExt (r : ℝ) (g₀ : E₀ → E₀) (y : E₀) : E₀ :=
  if ‖y‖ ≤ r then g₀ y else (r / ‖y‖) • g₀ ((r / ‖y‖) • y) + (‖y‖ - r) • y

private lemma continuous_radialExt {r : ℝ} (hr : 0 < r) {g₀ : E₀ → E₀}
    (hg₀_cont : ContinuousOn g₀ (Metric.closedBall 0 r)) :
    Continuous (radialExt r g₀) := by
  classical
  refine continuous_if_le continuous_norm continuous_const ?_ ?_ (fun y hy ↦ ?_)
  · simpa only [Metric.closedBall, dist_zero_right] using hg₀_cont
  · have h_scale_maps : Set.MapsTo (fun y : E₀ ↦ (r / ‖y‖) • y)
        {y : E₀ | r ≤ ‖y‖} (Metric.closedBall 0 r) := by
      intro y hy
      have hy_pos : 0 < ‖y‖ := hr.trans_le hy
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
        (div_nonneg hr.le hy_pos.le), div_mul_cancel₀ r hy_pos.ne']
    have h_div_cont : ContinuousOn (fun y : E₀ ↦ r / ‖y‖) {y : E₀ | r ≤ ‖y‖} :=
      continuousOn_const.div continuous_norm.continuousOn fun y hy ↦ (hr.trans_le hy).ne'
    have h_scale_cont : ContinuousOn (fun y : E₀ ↦ (r / ‖y‖) • y) {y : E₀ | r ≤ ‖y‖} :=
      h_div_cont.smul continuousOn_id
    exact (h_div_cont.smul (hg₀_cont.comp h_scale_cont h_scale_maps)).add
      ((continuous_norm.sub continuous_const).continuousOn.smul continuousOn_id)
  · rw [hy, div_self hr.ne', one_smul, one_smul, sub_self, zero_smul, add_zero]

private lemma inner_radialExt_gt_of_lt_norm {r : ℝ} (hr : 0 < r) {g₀ : E₀ → E₀}
    (hg₀_bdry : ∀ y ∈ Metric.sphere (0 : E₀) r, 0 < inner ℝ (g₀ y) y)
    {y : E₀} (hy : r < ‖y‖) :
    (‖y‖ - r) * ‖y‖ ^ 2 < inner ℝ (radialExt r g₀ y) y := by
  have hy_pos : 0 < ‖y‖ := hr.trans hy
  have hu_mem : (r / ‖y‖) • y ∈ Metric.sphere (0 : E₀) r := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr.le hy_pos.le), div_mul_cancel₀ r hy_pos.ne']
  have hu_pos : 0 < inner ℝ (g₀ ((r / ‖y‖) • y)) ((r / ‖y‖) • y) := hg₀_bdry _ hu_mem
  have h_ext : radialExt r g₀ y = (r / ‖y‖) • g₀ ((r / ‖y‖) • y) + (‖y‖ - r) • y :=
    ite_eq_right (not_le.2 hy)
  rw [h_ext, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [real_inner_smul_right] at hu_pos
  linarith

private lemma existsUnique_zero_ball_euclidean [FiniteDimensional ℝ E₀] {r : ℝ} (hr : 0 < r)
    {g₀ : E₀ → E₀} (hg₀_cont : ContinuousOn g₀ (Metric.closedBall 0 r))
    (hg₀_bdry : ∀ y ∈ Metric.sphere (0 : E₀) r, 0 < inner ℝ (g₀ y) y)
    (hg₀_zero : ∀ y ∈ Metric.ball (0 : E₀) r, g₀ y = 0 →
      ∃ g₀' : E₀ →L[ℝ] E₀, HasFDerivAt g₀ g₀' y ∧ ∀ v : E₀, v ≠ 0 → 0 < inner ℝ (g₀' v) v) :
    ∃! y : E₀, y ∈ Metric.ball (0 : E₀) r ∧ g₀ y = 0 := by
  let G : C(E₀, E₀) := ⟨radialExt r g₀, continuous_radialExt hr hg₀_cont⟩
  have hG_ball : ∀ y ∈ Metric.ball (0 : E₀) r, G y = g₀ y := fun y hy ↦ by
    have hle : ‖y‖ ≤ r := (by simpa [dist_zero_right] using hy.out : ‖y‖ < r).le
    exact ite_eq_left hle
  have hG_zero_iff : ∀ y : E₀, G y = 0 ↔ y ∈ Metric.ball (0 : E₀) r ∧ g₀ y = 0 := by
    intro y
    rcases lt_trichotomy ‖y‖ r with hlt | heq | hgt
    · have hy : y ∈ Metric.ball (0 : E₀) r := by simpa [dist_zero_right] using hlt
      simp [hG_ball y hy, hy]
    · have hy_sph : y ∈ Metric.sphere (0 : E₀) r := by simpa [dist_zero_right] using heq
      have hy_not_ball : y ∉ Metric.ball (0 : E₀) r := by simp [dist_zero_right, heq]
      have hGy : G y = g₀ y := ite_eq_left heq.le
      refine ⟨fun h0 ↦ ?_, fun ⟨hb, _⟩ ↦ (hy_not_ball hb).elim⟩
      have hpos := hg₀_bdry y hy_sph
      rw [← hGy, h0, inner_zero_left] at hpos
      exact (lt_irrefl 0 hpos).elim
    · have hy_not_ball : y ∉ Metric.ball (0 : E₀) r := by
        simp [dist_zero_right, not_lt.2 hgt.le]
      refine ⟨fun h0 ↦ ?_, fun ⟨hb, _⟩ ↦ (hy_not_ball hb).elim⟩
      have hpos := inner_radialExt_gt_of_lt_norm hr hg₀_bdry hgt
      have hnonneg : 0 ≤ (‖y‖ - r) * ‖y‖ ^ 2 :=
        mul_nonneg (sub_nonneg.2 hgt.le) (sq_nonneg ‖y‖)
      change G y = 0 at h0
      have hinner0 : inner ℝ (radialExt r g₀ y) y = 0 := by
        change inner ℝ (G y) y = 0
        rw [h0, inner_zero_left]
      linarith
  let H : (ContinuousMap.id E₀).Homotopy G :=
    { toFun p := (1 - (p.1 : ℝ)) • p.2 + (p.1 : ℝ) • G p.2
      continuous_toFun := by fun_prop
      map_zero_left y := by simp
      map_one_left y := by simp }
  have hH_norm : ∀ (t : unitInterval) (y : E₀), r + 1 ≤ ‖y‖ → ‖y‖ ≤ ‖H (t, y)‖ := by
    intro t y hy
    have hgt : r < ‖y‖ := by linarith
    have hy_pos : 0 < ‖y‖ := hr.trans hgt
    have hG_inner : ‖y‖ ^ 2 ≤ inner ℝ (G y) y := by
      have h1 : 1 * ‖y‖ ^ 2 ≤ (‖y‖ - r) * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖y‖)
      have h2 := inner_radialExt_gt_of_lt_norm hr hg₀_bdry hgt
      change (‖y‖ - r) * ‖y‖ ^ 2 < inner ℝ (G y) y at h2
      linarith
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    have hH_inner : ‖y‖ ^ 2 ≤ inner ℝ (H (t, y)) y := by
      have h_eq : inner ℝ (H (t, y)) y =
          (1 - (t : ℝ)) * ‖y‖ ^ 2 + (t : ℝ) * inner ℝ (G y) y := by
        change inner ℝ ((1 - (t : ℝ)) • y + (t : ℝ) • G y) y = _
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      nlinarith
    have hcs : inner ℝ (H (t, y)) y ≤ ‖H (t, y)‖ * ‖y‖ := real_inner_le_norm (H (t, y)) y
    have hmul : ‖y‖ * ‖y‖ ≤ ‖H (t, y)‖ * ‖y‖ := by nlinarith
    exact le_of_mul_le_mul_right hmul hy_pos
  have hH_proper : IsProperMap H := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨H.continuous, fun K hK ↦ ?_⟩
    obtain ⟨M, hKM⟩ := hK.isBounded.subset_closedBall (0 : E₀)
    refine (isCompact_univ.prod (isCompact_closedBall (0 : E₀) (max (r + 1) M))).of_isClosed_subset
      (hK.isClosed.preimage H.continuous) ?_
    rintro ⟨t, y⟩ hty
    refine ⟨trivial, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hy : r + 1 ≤ ‖y‖
    · have hHM : ‖H (t, y)‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hKM hty
      exact (hH_norm t y hy).trans (hHM.trans (le_max_right _ _))
    · exact (not_le.1 hy).le.trans (le_max_left _ _)
  have hG_proper : IsProperMap G := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨G.continuous, fun K hK ↦ ?_⟩
    have h_eq : G ⁻¹' K = Prod.snd '' (H ⁻¹' K ∩ ({(1 : unitInterval)} ×ˢ Set.univ)) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_univ, and_true, Prod.exists, exists_eq_right]
      rw [H.apply_one]
    rw [h_eq]
    exact ((hH_proper.isCompact_preimage hK).inter_right
      (isClosed_singleton.prod isClosed_univ)).image continuous_snd
  obtain ⟨o⟩ := TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := E₀) (E := E₀) (d := Module.finrank ℝ E₀) rfl
  have hdeg : o.degree o rfl G = 1 := by
    rw [← o.degree_eq_of_homotopy o rfl rfl H hH_proper, o.degree_id]
  have hderiv_det : ∀ y ∈ G ⁻¹' {0},
      HasFDerivAt G (fderiv ℝ G y) y ∧ 0 < (fderiv ℝ G y).det := by
    intro y hy
    obtain ⟨hy_ball, hg₀_y⟩ := (hG_zero_iff y).1 hy
    obtain ⟨L, hL_deriv, hL_pos⟩ := hg₀_zero y hy_ball hg₀_y
    have h_ev : (G : E₀ → E₀) =ᶠ[nhds y] g₀ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy_ball) hG_ball
    have hG_L : HasFDerivAt G L y := hL_deriv.congr_of_eventuallyEq h_ev
    have hL_eq : fderiv ℝ G y = L := hG_L.fderiv
    exact ⟨hL_eq ▸ hG_L, hL_eq ▸ det_pos_of_inner_pos hL_pos⟩
  have hncard_int := o.degree_eq_ncard_sub_ncard rfl hG_proper (f' := fderiv ℝ G) (y := 0)
    (fun y hy ↦ (hderiv_det y hy).1) (fun y hy ↦ (hderiv_det y hy).2.ne')
  have hpos_set : {y | 0 < (fderiv ℝ G y).det} ∩ G ⁻¹' {0} = G ⁻¹' {0} :=
    Set.inter_eq_right.2 fun y hy ↦ (hderiv_det y hy).2
  have hneg_set : {y | (fderiv ℝ G y).det < 0} ∩ G ⁻¹' {0} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun y ⟨hneg, hy⟩ ↦ lt_asymm hneg (hderiv_det y hy).2
  rw [hdeg, hpos_set, hneg_set, Set.ncard_empty] at hncard_int
  have hncard : (G ⁻¹' {0}).ncard = 1 := by omega
  obtain ⟨y₀, hy₀_eq⟩ := Set.ncard_eq_one.1 hncard
  have hy₀_mem : y₀ ∈ G ⁻¹' {0} := hy₀_eq ▸ Set.mem_singleton y₀
  refine ⟨y₀, (hG_zero_iff y₀).1 hy₀_mem, fun y hy ↦ ?_⟩
  have hy_mem : y ∈ G ⁻¹' {0} := (hG_zero_iff y).2 hy
  rwa [hy₀_eq, Set.mem_singleton_iff] at hy_mem

end RadialExtension

/-- A continuous vector field `g` on the closed ball `Metric.closedBall 0 r` (`0 < r`) in a
finite-dimensional real inner product space `V` that points strictly outward on the boundary sphere
(`0 < ⟪g x, x⟫` for `‖x‖ = r`) and has a strictly coercive Fréchet derivative at every interior
zero (`0 < ⟪g' v, v⟫` for `v ≠ 0`) admits a unique zero in the open ball `Metric.ball 0 r`. -/
theorem existsUnique_zero_ball_of_inner_pos {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {r : ℝ} (hr : 0 < r) {g : V → V}
    (hg_cont : ContinuousOn g (Metric.closedBall 0 r))
    (hg_bdry : ∀ x ∈ Metric.sphere (0 : V) r, 0 < inner ℝ (g x) x)
    (hg_zero : ∀ x ∈ Metric.ball (0 : V) r, g x = 0 →
      ∃ g' : V →L[ℝ] V, HasFDerivAt g g' x ∧ ∀ v : V, v ≠ 0 → 0 < inner ℝ (g' v) v) :
    ∃! x : V, x ∈ Metric.ball (0 : V) r ∧ g x = 0 := by
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := (stdOrthonormalBasis ℝ V).repr
  let g₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := fun y ↦ e (g (e.symm y))
  have hg₀_cont : ContinuousOn g₀ (Metric.closedBall 0 r) := by
    refine e.continuous.comp_continuousOn (hg_cont.comp e.symm.continuous.continuousOn ?_)
    intro y hy
    simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hg₀_bdry : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) r,
      0 < inner ℝ (g₀ y) y := by
    intro y hy
    have hx : e.symm y ∈ Metric.sphere (0 : V) r := by
      simpa [Metric.mem_sphere, dist_zero_right] using hy
    change 0 < inner ℝ (e (g (e.symm y))) y
    nth_rw 2 [← e.apply_symm_apply y]
    rw [e.inner_map_map]
    exact hg_bdry (e.symm y) hx
  have hg₀_zero : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) r,
      g₀ y = 0 → ∃ g₀' : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
        HasFDerivAt g₀ g₀' y ∧ ∀ v, v ≠ 0 → 0 < inner ℝ (g₀' v) v := by
    intro y hy hg₀y
    have hx : e.symm y ∈ Metric.ball (0 : V) r := by
      simpa [Metric.mem_ball, dist_zero_right] using hy
    have hgx : g (e.symm y) = 0 := e.injective (by simpa [g₀] using hg₀y)
    obtain ⟨g', hg'_deriv, hg'_pos⟩ := hg_zero (e.symm y) hx hgx
    refine ⟨e.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (g'.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap), ?_, ?_⟩
    · exact e.toContinuousLinearEquiv.hasFDerivAt.comp y
        (hg'_deriv.comp y e.symm.toContinuousLinearEquiv.hasFDerivAt)
    · intro v hv
      have hv' : e.symm v ≠ 0 := fun h ↦ hv (by simpa using congrArg e h)
      change 0 < inner ℝ (e (g' (e.symm v))) v
      nth_rw 2 [← e.apply_symm_apply v]
      rw [e.inner_map_map]
      exact hg'_pos (e.symm v) hv'
  obtain ⟨y₀, ⟨hy₀_ball, hy₀_zero⟩, hy₀_uniq⟩ :=
    existsUnique_zero_ball_euclidean hr hg₀_cont hg₀_bdry hg₀_zero
  refine ⟨e.symm y₀, ⟨by simpa [Metric.mem_ball, dist_zero_right] using hy₀_ball,
      e.injective (by simpa [g₀] using hy₀_zero)⟩, fun x ⟨hx_ball, hx_zero⟩ ↦ ?_⟩
  have hex : e x = y₀ := hy₀_uniq (e x)
    ⟨by simpa [Metric.mem_ball, dist_zero_right] using hx_ball, by simp [g₀, hx_zero]⟩
  simp [← hex]

/-- A scalar function `f : V → ℝ` on a finite-dimensional real inner product space whose Fréchet
derivative `fderiv ℝ f` is continuous on `Metric.closedBall 0 r` (`0 < r`), points strictly outward
on `Metric.sphere 0 r` (`0 < fderiv ℝ f x x`), and admits a strictly positive-definite second
Fréchet derivative at every interior critical point (`0 < H v v` for `v ≠ 0`) has a unique critical
point in `Metric.ball 0 r`. -/
theorem existsUnique_criticalPoint_ball_of_fderiv_pos {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {r : ℝ} (hr : 0 < r) {f : V → ℝ}
    (hf_cont : ContinuousOn (fderiv ℝ f) (Metric.closedBall 0 r))
    (hf_bdry : ∀ x ∈ Metric.sphere (0 : V) r, 0 < fderiv ℝ f x x)
    (hf_crit : ∀ x ∈ Metric.ball (0 : V) r, fderiv ℝ f x = 0 →
      ∃ H : V →L[ℝ] V →L[ℝ] ℝ, HasFDerivAt (fderiv ℝ f) H x ∧ ∀ v : V, v ≠ 0 → 0 < H v v) :
    ∃! x : V, x ∈ Metric.ball (0 : V) r ∧ fderiv ℝ f x = 0 := by
  let Φ : (V →L[ℝ] ℝ) ≃ₗᵢ[ℝ] V := (InnerProductSpace.toDual ℝ V).symm
  let g : V → V := fun x ↦ Φ (fderiv ℝ f x)
  have hg_zero_iff : ∀ x : V, g x = 0 ↔ fderiv ℝ f x = 0 :=
    fun x ↦ Φ.map_eq_zero_iff
  have hg_cont : ContinuousOn g (Metric.closedBall 0 r) :=
    Φ.continuous.comp_continuousOn hf_cont
  have hg_bdry : ∀ x ∈ Metric.sphere (0 : V) r, 0 < inner ℝ (g x) x := by
    intro x hx
    change 0 < inner ℝ ((InnerProductSpace.toDual ℝ V).symm (fderiv ℝ f x)) x
    rw [InnerProductSpace.toDual_symm_apply]
    exact hf_bdry x hx
  have hg_zero : ∀ x ∈ Metric.ball (0 : V) r, g x = 0 →
      ∃ g' : V →L[ℝ] V, HasFDerivAt g g' x ∧ ∀ v : V, v ≠ 0 → 0 < inner ℝ (g' v) v := by
    intro x hx hgx
    obtain ⟨H, hH_deriv, hH_pos⟩ := hf_crit x hx ((hg_zero_iff x).1 hgx)
    refine ⟨Φ.toContinuousLinearEquiv.toContinuousLinearMap.comp H,
      Φ.toContinuousLinearEquiv.hasFDerivAt.comp x hH_deriv, fun v hv ↦ ?_⟩
    change 0 < inner ℝ ((InnerProductSpace.toDual ℝ V).symm (H v)) v
    rw [InnerProductSpace.toDual_symm_apply]
    exact hH_pos v hv
  simpa only [hg_zero_iff] using existsUnique_zero_ball_of_inner_pos hr hg_cont hg_bdry hg_zero

/-- A `C^2` function `f : V → ℝ` on `Metric.ball 0 R` (`0 < r < R`) in a finite-dimensional real
inner product space whose derivative points strictly outward on `Metric.sphere 0 r`
(`0 < fderiv ℝ f x x`) and whose Hessian is strictly positive-definite at every critical point in
`Metric.ball 0 r` (`0 < fderiv ℝ (fderiv ℝ f) x v v` for `v ≠ 0`) has a unique critical point in
`Metric.ball 0 r`. -/
theorem existsUnique_criticalPoint_ball_of_contDiffOn {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {f : V → ℝ} (hf : ContDiffOn ℝ 2 f (Metric.ball 0 R))
    (hf_bdry : ∀ x ∈ Metric.sphere (0 : V) r, 0 < fderiv ℝ f x x)
    (hf_crit : ∀ x ∈ Metric.ball (0 : V) r, fderiv ℝ f x = 0 →
      ∀ v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) :
    ∃! x : V, x ∈ Metric.ball (0 : V) r ∧ fderiv ℝ f x = 0 := by
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) (Metric.ball 0 R) :=
    hf.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  refine existsUnique_criticalPoint_ball_of_fderiv_pos hr
    (hf1.continuousOn.mono (Metric.closedBall_subset_ball hrR)) hf_bdry fun x hx hfx ↦ ?_
  have hxR : x ∈ Metric.ball (0 : V) R := Metric.ball_subset_ball hrR.le hx
  refine ⟨fderiv ℝ (fderiv ℝ f) x,
    ((hf1.contDiffAt (Metric.isOpen_ball.mem_nhds hxR)).differentiableAt one_ne_zero).hasFDerivAt,
    hf_crit x hx hfx⟩

end Papers.arxiv_2508_16149
