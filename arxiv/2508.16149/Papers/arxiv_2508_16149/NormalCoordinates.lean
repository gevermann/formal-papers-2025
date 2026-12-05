module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Sungkyu Jung, "General
   M-estimators of location on Riemannian manifolds: existence and uniqueness",
   arXiv:2508.16149, https://arxiv.org/abs/2508.16149, DOI:
   https://doi.org/10.1016/j.spl.2026.110670. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2508_16149.RiemannianComparison

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Normal-Coordinate Regularity of Loss Integrals and Second-Order Chain Rule

Formalizes in Lean with standard axioms geodesic reversal, `C^2` joint smoothness of
`(v, x) ↦ ρ (dist x (riemannianExp I M p₀ v))` via orthonormal local frames and the inverse
function theorem, `C^2` differentiation under the integral sign for the normal-coordinate
objective on a finite-dimensional real inner product space, and the Euclidean second-order chain
rule, supporting Theorem 2(b) Case II from Jongmin Lee and Sungkyu
Jung, *General M-estimators of location on Riemannian manifolds: existence and uniqueness*
(`arXiv:2508.16149`).

## Main declarations

- `Papers.arxiv_2508_16149.isGeodesicCurve_reverse`,
  `Papers.arxiv_2508_16149.isGeodesicCurve_reverse_vel`: geodesic time reversal and velocity
  negation.
- `Papers.arxiv_2508_16149.contMDiffAt_loss_dist_riemannianExp_prod`: joint `C^2` regularity of
  `(v, x) ↦ ρ (dist x (riemannianExp I M p₀ v))` on normal balls under `(C1)` and `(C3)`.
- `Papers.arxiv_2508_16149.contDiffOn_integral_loss_dist_riemannianExp`: `C^2` regularity and
  exact first and second Fréchet derivative formulas under the integral sign in orthonormal
  normal coordinates.
- `Papers.arxiv_2508_16149.secondDeriv_comp_eq`: second-order chain rule `d^2/dt^2 (g ∘ η)`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3, proof of Theorem 2(b) Case II (`\label{thm:unique:pop}`(b), `Δ > 0`, lines 717–797):
  differentiating `F` in normal coordinates and under the integral sign.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16149

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set TauCeti
  TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace
  Topology

noncomputable section

section GeodesicReversal

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Time-reversing a global geodesic `γ` at time `t₀` yields a global geodesic `t ↦ γ (t₀ - t)`.
-/
theorem isGeodesicCurve_reverse {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (t₀ : ℝ) :
    IsGeodesicCurve I (fun t : ℝ ↦ γ (t₀ - t)) := by
  simpa only [Function.comp_def, neg_one_mul, neg_add_eq_sub] using hγ.comp_affine (-1) t₀

/-- The velocity of the reversed geodesic `t ↦ γ (t₀ - t)` at `t` is `-curveVelocity I γ (t₀ - t)`.
-/
theorem isGeodesicCurve_reverse_vel {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (t₀ t : ℝ) :
    curveVelocity I (fun s : ℝ ↦ γ (t₀ - s)) t = -curveVelocity I γ (t₀ - t) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hd : HasDerivAt (fun s : ℝ ↦ t₀ - s) (-1) t := by
    simpa only [zero_sub] using (hasDerivAt_id' t).const_sub t₀
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (t₀ - t) :=
    ((isGeodesicCurveOn_univ.mpr hγ).mdifferentiableOn (t₀ - t) (mem_univ _)).mdifferentiableAt
      Filter.univ_mem
  have hcomp := curveVelocity_comp (I := I) (γ := γ) hd hmd
  simpa only [Function.comp_def, neg_one_smul] using hcomp

end GeodesicReversal

section NormalChartRegularity

private lemma contMDiffAt_totalSpace_sum_localFrame
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
    {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
    {d : ℕ} {U : Set M} (hU_open : IsOpen U) {u : Fin d → (x : M) → TangentSpace I x}
    (hu_frame : IsLocalFrameOn I E ∞ u U)
    {b : X → M} {x₀ : X} (hb : ContMDiffAt IX I ∞ b x₀) (hb_U : b x₀ ∈ U)
    {ξ : X → EuclideanSpace ℝ (Fin d)}
    (hξ : ContMDiffAt IX 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ ξ x₀) :
    ContMDiffAt IX I.tangent ∞
      (fun x ↦ TotalSpace.mk' E (b x) (∑ i, ξ x i • u i (b x))) x₀ := by
  refine ContMDiffAt.sum_sectionAlong (F := E) (V := TangentSpace I)
    (Finset.univ : Finset (Fin d)) (fun i x ↦ ξ x i • u i (b x)) hb ?_
  intro i _
  have h_scal : ContMDiffAt IX 𝓘(ℝ) ∞ (fun x ↦ ξ x i) x₀ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i :
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.contDiffAt.contMDiffAt).comp x₀ hξ
  have h_ui : ContMDiffAt IX I.tangent ∞
      (fun x ↦ TotalSpace.mk' E (b x) (u i (b x))) x₀ :=
    (hu_frame.contMDiffAt hU_open hb_U i).comp x₀ hb
  exact h_scal.smul_totalSpace h_ui

private def blockTriangularCLE {F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (A : F₁ →L[ℝ] F₃) (B : F₂ ≃L[ℝ] F₃) :
    (F₁ × F₂) ≃L[ℝ] (F₁ × F₃) where
  toFun p := (p.1, A p.1 + B p.2)
  invFun q := (q.1, B.symm (q.2 - A q.1))
  map_add' p q := by ext <;> simp [map_add, add_add_add_comm]
  map_smul' c p := by ext <;> simp [map_smul, smul_add]
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma norm_sum_smul_orthonormal {ι : Type*} [Fintype ι] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {u : ι → W} (hu : Orthonormal ℝ u)
    (ξ : EuclideanSpace ℝ ι) :
    ‖∑ i, ξ i • u i‖ = ‖ξ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    EuclideanSpace.norm_sq_eq]
  simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hu.2 hj, mul_zero, mul_zero])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), real_inner_self_eq_norm_sq, hu.1 i, one_pow,
    mul_one, sq]

/-- Joint `C^2` smoothness of `(v, x) ↦ ρ (dist x (riemannianExp I M p₀ v))` near `(v₀, x₀)`
when `‖v₀‖ < R_star < r`, `dist p₀ x₀ ≤ r`, and `2 * r ≤ injectivityRadius I M`, under `(C1)` and
`(C3)`. -/
theorem contMDiffAt_loss_dist_riemannianExp_prod [CompleteSpace M]
    [IsRiemannianManifold I M] [I.Boundaryless] {r R_star : ℝ} (hr : 0 < r)
    (hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M)
    (hR_star_pos : 0 < R_star) (hR_star_lt : R_star < r)
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC3 : IsLossC3 ρ) {p₀ : M}
    {v₀ : TangentSpace I p₀} (hv₀ : v₀ ∈ Metric.ball (0 : TangentSpace I p₀) R_star)
    {x₀ : M} (hx₀ : x₀ ∈ Metric.closedBall p₀ r) :
    ContMDiffAt (𝓘(ℝ, TangentSpace I p₀).prod I) 𝓘(ℝ) 2
      (fun z : TangentSpace I p₀ × M ↦ ρ (dist z.2 (riemannianExp I M p₀ z.1))) (v₀, x₀) := by
  set R_inj : ℝ := (r + R_star + 2 * r) / 2
  have hR_inj_pos : 0 < R_inj := by dsimp [R_inj]; linarith
  have hR_inj_lt : R_inj < 2 * r := by dsimp [R_inj]; linarith
  have hR_inj_lt_inj : ENNReal.ofReal R_inj < injectivityRadius I M :=
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos zero_lt_two hr)).mpr hR_inj_lt).trans_le hr_inj
  have hUx₀ : IsNormalDomain I M x₀ (Metric.ball 0 R_inj) :=
    isNormalDomain_ball_of_lt_inj hR_inj_pos hR_inj_lt_inj x₀
  have hUp₀ : IsNormalDomain I M p₀ (Metric.ball 0 R_inj) :=
    isNormalDomain_ball_of_lt_inj hR_inj_pos hR_inj_lt_inj p₀
  set q₀ : M := riemannianExp I M p₀ v₀
  have hv₀_lt : ‖v₀‖ < R_star := by simpa only [dist_zero_right] using Metric.mem_ball.mp hv₀
  have hv₀_ball_inj : v₀ ∈ Metric.ball (0 : TangentSpace I p₀) R_inj := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [R_inj]; linarith
  have hq₀_ball : q₀ ∈ Metric.ball x₀ R_inj := by
    rw [Metric.mem_ball, dist_comm]
    have hx₀_le : dist p₀ x₀ ≤ r := by
      simpa only [dist_comm] using Metric.mem_closedBall.mp hx₀
    have hp₀q₀ : dist p₀ q₀ = ‖v₀‖ :=
      hUp₀.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv₀_ball_inj
    calc dist x₀ q₀ ≤ dist x₀ p₀ + dist p₀ q₀ := dist_triangle x₀ p₀ q₀
      _ < r + R_star := by rw [dist_comm x₀ p₀, hp₀q₀]; linarith
      _ < R_inj := by dsimp [R_inj]; linarith
  set u₀ : TangentSpace I x₀ := riemannianLog I M x₀ (Metric.ball 0 R_inj) q₀
  have hu₀_mem : u₀ ∈ Metric.ball (0 : TangentSpace I x₀) R_inj :=
    riemannianLog_mem (mem_image_riemannianExp_ball_of_mem_ball hUx₀ hq₀_ball)
  have hu₀_exp : riemannianExp I M x₀ u₀ = q₀ :=
    riemannianExp_riemannianLog (mem_image_riemannianExp_ball_of_mem_ball hUx₀ hq₀_ball)
  obtain ⟨U, hU_open, hx₀_U, u, hu_frame, hu_ortho⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x₀
  let d : ℕ := Module.finrank ℝ E
  let E₀ := EuclideanSpace ℝ (Fin d)
  let b₀ : OrthonormalBasis (Fin d) ℝ (TangentSpace I x₀) :=
    OrthonormalBasis.mk (hu_ortho x₀ hx₀_U) (hu_frame.generating hx₀_U)
  let ξ₀ : E₀ := b₀.repr u₀
  have hξ₀_sum : ∑ i : Fin d, ξ₀ i • u i x₀ = u₀ := by
    have hs := b₀.sum_repr u₀
    simpa only [b₀, OrthonormalBasis.coe_mk, ξ₀] using hs
  let chart₀ := extChartAt I x₀
  let chart₁ := extChartAt I q₀
  let y₀ : E := chart₀ x₀
  let Φ : E × E₀ → E × E := fun p ↦
    (p.1, chart₁ (riemannianExp I M (chart₀.symm p.1) (∑ i, p.2 i • u i (chart₀.symm p.1))))
  have hΦ_y₀ : chart₀.symm y₀ = x₀ := chart₀.left_inv (mem_extChartAt_source x₀)
  have hΦ_apply₀ : Φ (y₀, ξ₀) = (y₀, chart₁ q₀) := by
    dsimp only [Φ]
    rw [hΦ_y₀, hξ₀_sum, hu₀_exp]
  have hΦ_smooth : ContDiffAt ℝ ∞ Φ (y₀, ξ₀) := by
    have h_fst_md : ContMDiffAt 𝓘(ℝ, E × E₀) 𝓘(ℝ, E) ∞ (fun p : E × E₀ ↦ p.1) (y₀, ξ₀) :=
      (ContinuousLinearMap.fst ℝ E E₀).contDiff.contDiffAt.contMDiffAt
    have h_snd_md : ContMDiffAt 𝓘(ℝ, E × E₀) 𝓘(ℝ, E₀) ∞ (fun p : E × E₀ ↦ p.2) (y₀, ξ₀) :=
      (ContinuousLinearMap.snd ℝ E E₀).contDiff.contDiffAt.contMDiffAt
    have h_symm0 : ContMDiffAt 𝓘(ℝ, E × E₀) I ∞ (fun p : E × E₀ ↦ chart₀.symm p.1) (y₀, ξ₀) :=
      ((contMDiffOn_extChartAt_symm (I := I) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))).comp (y₀, ξ₀)
        h_fst_md
    have h_sec : ContMDiffAt 𝓘(ℝ, E × E₀) I.tangent ∞
        (fun p : E × E₀ ↦
          TotalSpace.mk' E (chart₀.symm p.1) (∑ i, p.2 i • u i (chart₀.symm p.1)))
        (y₀, ξ₀) :=
      contMDiffAt_totalSpace_sum_localFrame hU_open hu_frame h_symm0 (hΦ_y₀.symm ▸ hx₀_U) h_snd_md
    have h_exp_tb : ContMDiffAt I.tangent I ∞
        (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.2) ⟨x₀, u₀⟩ :=
      contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
        (isOpen_setOfPred_mem_expDomain.mem_nhds (hUx₀.subset_expDomain hu₀_mem))
    have h_comp1 : ContMDiffAt 𝓘(ℝ, E × E₀) I ∞
        (fun p : E × E₀ ↦
          riemannianExp I M (chart₀.symm p.1) (∑ i, p.2 i • u i (chart₀.symm p.1)))
        (y₀, ξ₀) := by
      have h_at : TotalSpace.mk' E (chart₀.symm y₀) (∑ i, ξ₀ i • u i (chart₀.symm y₀)) =
          ⟨x₀, u₀⟩ := by
        rw [hΦ_y₀, hξ₀_sum]
      exact h_exp_tb.comp_of_eq h_sec h_at
    have h_snd : ContDiffAt ℝ ∞ (fun p : E × E₀ ↦ (Φ p).2) (y₀, ξ₀) := by
      have h_q₀ :
          riemannianExp I M (chart₀.symm y₀) (∑ i, ξ₀ i • u i (chart₀.symm y₀)) = q₀ := by
        rw [hΦ_y₀, hξ₀_sum, hu₀_exp]
      change ContDiffAt ℝ ∞
        (fun p : E × E₀ ↦
          chart₁ (riemannianExp I M (chart₀.symm p.1) (∑ i, p.2 i • u i (chart₀.symm p.1))))
        (y₀, ξ₀)
      exact contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_extChartAt (I := I) (x := q₀) (n := ∞)).comp_of_eq h_comp1 h_q₀)
    exact contDiffAt_fst.prodMk h_snd
  let A : E →L[ℝ] E := fderiv ℝ (fun y : E ↦ (Φ (y, ξ₀)).2) y₀
  let B : E₀ →L[ℝ] E := fderiv ℝ (fun ξ : E₀ ↦ (Φ (y₀, ξ)).2) ξ₀
  have hB_inj : Function.Injective B := by
    let L_e : E₀ ≃L[ℝ] TangentSpace I x₀ := b₀.repr.symm.toContinuousLinearEquiv
    have h_chart₁_inj : Function.Injective (mfderiv I 𝓘(ℝ, E) chart₁ q₀) := by
      have h_md_c1 : MDifferentiableAt I 𝓘(ℝ, E) chart₁ q₀ :=
        (contMDiffAt_extChartAt (I := I) (x := q₀) (n := ∞)).mdifferentiableAt (by simp)
      have h_md_s1 : MDifferentiableAt 𝓘(ℝ, E) I chart₁.symm (chart₁ q₀) :=
        ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) q₀).contMDiffAt
          ((isOpen_extChartAt_target q₀).mem_nhds (mem_extChartAt_target q₀))).mdifferentiableAt
          (by simp)
      have h_ev_id : chart₁.symm ∘ chart₁ =ᶠ[𝓝 q₀] id := by
        filter_upwards [extChartAt_source_mem_nhds (I := I) q₀] with q hq
        exact chart₁.left_inv hq
      have h_comp_id :=
        (h_md_s1.hasMFDerivAt.comp q₀ h_md_c1.hasMFDerivAt).congr_of_eventuallyEq h_ev_id.symm
      have h_mf := h_comp_id.mfderiv.symm.trans (mfderiv_id (I := I))
      intro w₁ w₂ hw
      have h1 := congrArg (fun L ↦ L w₁) h_mf
      have h2 := congrArg (fun L ↦ L w₂) h_mf
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, hw, h2]
    let D₁ : TangentSpace I q₀ →L[ℝ] E := mfderiv I 𝓘(ℝ, E) chart₁ q₀
    let D₂ : TangentSpace I x₀ →L[ℝ] TangentSpace I q₀ :=
      mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) u₀
    have hB_clm : B = (D₁.comp D₂).comp (L_e : E₀ →L[ℝ] TangentSpace I x₀) := by
      have h_L_e_eq : ∀ ξ : E₀, L_e ξ = ∑ i, ξ i • u i x₀ := fun ξ ↦ by
        have hs := b₀.sum_repr (L_e ξ)
        have hrepr : b₀.repr (L_e ξ) = ξ := b₀.repr.apply_symm_apply ξ
        rw [hrepr] at hs
        simpa only [b₀, OrthonormalBasis.coe_mk] using hs.symm
      have h_slice : (fun ξ : E₀ ↦ (Φ (y₀, ξ)).2) =
          (chart₁ ∘ riemannianExp I M x₀) ∘ L_e := by
        ext ξ; dsimp only [Φ, Function.comp_def]; rw [hΦ_y₀, h_L_e_eq]
      have h_md1 : MDifferentiableAt 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) u₀ :=
        (contMDiffAt_riemannianExp (hUx₀.subset_expDomain hu₀_mem)).mdifferentiableAt (by simp)
      have h_md2 : MDifferentiableAt I 𝓘(ℝ, E) chart₁ q₀ :=
        (contMDiffAt_extChartAt (I := I) (x := q₀) (n := ∞)).mdifferentiableAt (by simp)
      have h_md_comp : HasMFDerivAt 𝓘(ℝ, TangentSpace I x₀) 𝓘(ℝ, E)
          (chart₁ ∘ riemannianExp I M x₀) u₀ (D₁.comp D₂) := by
        have h2 : MDifferentiableAt I 𝓘(ℝ, E) chart₁ (riemannianExp I M x₀ u₀) := by
          rw [hu₀_exp]; exact h_md2
        have hm := h2.hasMFDerivAt.comp u₀ h_md1.hasMFDerivAt
        rwa [hu₀_exp] at hm
      have h_comp := hasMFDerivAt_iff_hasFDerivAt.mp h_md_comp
      have h_lu : L_e ξ₀ = u₀ := b₀.repr.symm_apply_apply u₀
      have h_comp_at : HasFDerivAt (chart₁ ∘ riemannianExp I M x₀) (D₁.comp D₂) (L_e ξ₀) := by
        rw [h_lu]; exact h_comp
      have h_le : HasFDerivAt (fun ξ : E₀ ↦ (L_e ξ : TangentSpace I x₀))
          (L_e : E₀ →L[ℝ] TangentSpace I x₀) ξ₀ :=
        L_e.toContinuousLinearMap.hasFDerivAt
      have h_tot := h_comp_at.comp ξ₀ h_le
      rw [← h_slice] at h_tot
      dsimp only [B]
      exact h_tot.fderiv
    rw [hB_clm]
    exact h_chart₁_inj.comp ((hUx₀.injective_mfderiv_riemannianExp hu₀_mem).comp L_e.injective)
  have hfin_eq : Module.finrank ℝ E₀ = Module.finrank ℝ E := finrank_euclideanSpace_fin
  have hB_surj : Function.Surjective B := by
    change Function.Surjective B.toLinearMap
    rw [← LinearMap.range_eq_top]
    exact (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hfin_eq).mp
      (LinearMap.ker_eq_bot.mpr hB_inj)
  let B_equiv : E₀ ≃L[ℝ] E :=
    (LinearEquiv.ofBijective B.toLinearMap ⟨hB_inj, hB_surj⟩).toContinuousLinearEquiv
  let DΦ : (E × E₀) ≃L[ℝ] (E × E) := blockTriangularCLE A B_equiv
  have hΦ_fderiv : HasFDerivAt Φ (DΦ : (E × E₀) →L[ℝ] (E × E)) (y₀, ξ₀) := by
    have h1 : HasFDerivAt (fun p : E × E₀ ↦ p.1) (ContinuousLinearMap.fst ℝ E E₀) (y₀, ξ₀) :=
      hasFDerivAt_fst
    have h_split := (hΦ_smooth.snd.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun p : E × E₀ ↦ (Φ p).2)
        (A.comp (ContinuousLinearMap.fst ℝ E E₀) +
          (B_equiv : E₀ →L[ℝ] E).comp (ContinuousLinearMap.snd ℝ E E₀)) (y₀, ξ₀) := by
      refine h_split.congr_fderiv (ContinuousLinearMap.ext fun dp ↦ ?_)
      have h_decomp : dp = (dp.1, 0) + (0, dp.2) := by ext <;> simp
      rw [h_decomp, map_add]
      have h_left : fderiv ℝ (fun p : E × E₀ ↦ (Φ p).2) (y₀, ξ₀) (dp.1, 0) = A dp.1 := by
        have hc := h_split.comp y₀
          ((hasFDerivAt_id (𝕜 := ℝ) y₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) ξ₀ y₀))
        have h_eq := congrArg (fun L ↦ L dp.1) hc.fderiv.symm
        change fderiv ℝ (fun p : E × E₀ ↦ (Φ p).2) (y₀, ξ₀) (dp.1, 0) =
          fderiv ℝ ((fun p : E × E₀ ↦ (Φ p).2) ∘ fun y : E ↦ (y, ξ₀)) y₀ dp.1 at h_eq
        exact h_eq
      have h_right : fderiv ℝ (fun p : E × E₀ ↦ (Φ p).2) (y₀, ξ₀) (0, dp.2) = B_equiv dp.2 := by
        have hc := h_split.comp ξ₀
          ((hasFDerivAt_const (𝕜 := ℝ) y₀ ξ₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) ξ₀))
        have h_eq := congrArg (fun L ↦ L dp.2) hc.fderiv.symm
        change fderiv ℝ (fun p : E × E₀ ↦ (Φ p).2) (y₀, ξ₀) (0, dp.2) =
          fderiv ℝ ((fun p : E × E₀ ↦ (Φ p).2) ∘ fun ξ : E₀ ↦ (y₀, ξ)) ξ₀ dp.2 at h_eq
        exact h_eq
      simp [h_left, h_right]
    refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun dp ↦ ?_)
    ext <;> simp [DΦ, blockTriangularCLE]
  let Ψ : E × E → E × E₀ := hΦ_smooth.localInverse hΦ_fderiv (by simp)
  have hΨ_smooth : ContDiffAt ℝ ∞ Ψ (y₀, chart₁ q₀) := by
    rw [← hΦ_apply₀]
    exact hΦ_smooth.to_localInverse hΦ_fderiv (by simp)
  have hΨ_apply₀ : Ψ (y₀, chart₁ q₀) = (y₀, ξ₀) := by
    rw [← hΦ_apply₀]
    exact hΦ_smooth.localInverse_apply_image hΦ_fderiv (by simp)
  let homeo := hΦ_smooth.toOpenPartialHomeomorph Φ hΦ_fderiv (by simp)
  have h_chart₀_md : ContMDiffAt (𝓘(ℝ, TangentSpace I p₀).prod I) 𝓘(ℝ, E) ∞
      (fun z : TangentSpace I p₀ × M ↦ chart₀ z.2) (v₀, x₀) :=
    (contMDiffAt_extChartAt (I := I) (x := x₀) (n := ∞)).comp (v₀, x₀) contMDiffAt_snd
  have h_exp_v₀ : ContMDiffAt 𝓘(ℝ, TangentSpace I p₀) I ∞ (riemannianExp I M p₀) v₀ :=
    contMDiffAt_riemannianExp (hUp₀.subset_expDomain hv₀_ball_inj)
  have h_exp_prod_md : ContMDiffAt (𝓘(ℝ, TangentSpace I p₀).prod I) I ∞
      (fun z : TangentSpace I p₀ × M ↦ riemannianExp I M p₀ z.1) (v₀, x₀) :=
    h_exp_v₀.comp (v₀, x₀) (contMDiffAt_fst (I := 𝓘(ℝ, TangentSpace I p₀)) (J := I))
  have h_chart₁_exp_md : ContMDiffAt (𝓘(ℝ, TangentSpace I p₀).prod I) 𝓘(ℝ, E) ∞
      (fun z : TangentSpace I p₀ × M ↦ chart₁ (riemannianExp I M p₀ z.1)) (v₀, x₀) :=
    (contMDiffAt_extChartAt (I := I) (x := q₀) (n := ∞)).comp (v₀, x₀) h_exp_prod_md
  have h_pair_md : ContMDiffAt (𝓘(ℝ, TangentSpace I p₀).prod I) 𝓘(ℝ, E × E) ∞
      (fun z : TangentSpace I p₀ × M ↦ (chart₀ z.2, chart₁ (riemannianExp I M p₀ z.1))) (v₀, x₀) :=
    h_chart₀_md.prodMk_space h_chart₁_exp_md
  have h_Ψ_pair_md : ContMDiffAt (𝓘(ℝ, TangentSpace I p₀).prod I) 𝓘(ℝ, E × E₀) ∞
      (fun z : TangentSpace I p₀ × M ↦ Ψ (chart₀ z.2, chart₁ (riemannianExp I M p₀ z.1)))
      (v₀, x₀) :=
    hΨ_smooth.contMDiffAt.comp (v₀, x₀) h_pair_md
  have h_Ψ_snd_md : ContMDiffAt (𝓘(ℝ, TangentSpace I p₀).prod I) 𝓘(ℝ, E₀) ∞
      (fun z : TangentSpace I p₀ × M ↦
        (Ψ (chart₀ z.2, chart₁ (riemannianExp I M p₀ z.1))).2) (v₀, x₀) :=
    ((ContinuousLinearMap.snd ℝ E E₀).contDiff.contDiffAt.contMDiffAt).comp (v₀, x₀) h_Ψ_pair_md
  have h_ev_dist :
      (fun z : TangentSpace I p₀ × M ↦ dist z.2 (riemannianExp I M p₀ z.1)) =ᶠ[𝓝 (v₀, x₀)]
        fun z : TangentSpace I p₀ × M ↦
          ‖(Ψ (chart₀ z.2, chart₁ (riemannianExp I M p₀ z.1))).2‖ := by
    have hξ₀_norm : ‖ξ₀‖ < R_inj := by
      have h1 : ‖ξ₀‖ = ‖u₀‖ := b₀.repr.norm_map u₀
      rw [h1]
      simpa only [dist_zero_right] using Metric.mem_ball.mp hu₀_mem
    have h_tgt : (y₀, chart₁ q₀) ∈ homeo.target := by
      rw [← hΦ_apply₀]
      exact hΦ_smooth.image_mem_toOpenPartialHomeomorph_target hΦ_fderiv (by simp)
    have h_in_tgt : ∀ᶠ z : TangentSpace I p₀ × M in 𝓝 (v₀, x₀),
        (chart₀ z.2, chart₁ (riemannianExp I M p₀ z.1)) ∈ homeo.target :=
      h_pair_md.continuousAt.preimage_mem_nhds (homeo.open_target.mem_nhds h_tgt)
    have h_in_src0 : ∀ᶠ z : TangentSpace I p₀ × M in 𝓝 (v₀, x₀), z.2 ∈ chart₀.source :=
      continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds x₀)
    have h_in_U : ∀ᶠ z : TangentSpace I p₀ × M in 𝓝 (v₀, x₀), z.2 ∈ U :=
      continuousAt_snd.preimage_mem_nhds (hU_open.mem_nhds hx₀_U)
    have h_in_src1 : ∀ᶠ z : TangentSpace I p₀ × M in 𝓝 (v₀, x₀),
        riemannianExp I M p₀ z.1 ∈ chart₁.source :=
      (h_exp_v₀.continuousAt.comp continuousAt_fst).preimage_mem_nhds
        (extChartAt_source_mem_nhds q₀)
    have h_norm_lt : ∀ᶠ z : TangentSpace I p₀ × M in 𝓝 (v₀, x₀),
        ‖(Ψ (chart₀ z.2, chart₁ (riemannianExp I M p₀ z.1))).2‖ < R_inj := by
      have h_tot := continuous_norm.continuousAt.comp h_Ψ_snd_md.continuousAt
      refine h_tot.preimage_mem_nhds (isOpen_Iio.mem_nhds ?_)
      change ‖(Ψ (y₀, chart₁ q₀)).2‖ < R_inj
      rwa [hΨ_apply₀]
    have h_w_exp_cont : ContinuousAt
        (fun z : TangentSpace I p₀ × M ↦
          riemannianExp I M z.2
            (∑ i, (Ψ (chart₀ z.2, chart₁ (riemannianExp I M p₀ z.1))).2 i • u i z.2))
        (v₀, x₀) := by
      have h_sec_md : ContMDiffAt (𝓘(ℝ, TangentSpace I p₀).prod I) I.tangent ∞
          (fun z : TangentSpace I p₀ × M ↦
            TotalSpace.mk' E z.2
              (∑ i, (Ψ (chart₀ z.2, chart₁ (riemannianExp I M p₀ z.1))).2 i • u i z.2))
          (v₀, x₀) :=
        contMDiffAt_totalSpace_sum_localFrame hU_open hu_frame
          (contMDiffAt_snd (I := 𝓘(ℝ, TangentSpace I p₀)) (J := I)) hx₀_U h_Ψ_snd_md
      have h_exp_tb : ContMDiffAt I.tangent I ∞
          (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.2) ⟨x₀, u₀⟩ :=
        contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
          (isOpen_setOfPred_mem_expDomain.mem_nhds (hUx₀.subset_expDomain hu₀_mem))
      have h_at : TotalSpace.mk' E x₀
          (∑ i, (Ψ (chart₀ x₀, chart₁ (riemannianExp I M p₀ v₀))).2 i • u i x₀) = ⟨x₀, u₀⟩ := by
        change TotalSpace.mk' E x₀ (∑ i, (Ψ (y₀, chart₁ q₀)).2 i • u i x₀) = ⟨x₀, u₀⟩
        rw [hΨ_apply₀, hξ₀_sum]
      exact (h_exp_tb.comp_of_eq h_sec_md h_at).continuousAt
    have h_w_src1 : ∀ᶠ z : TangentSpace I p₀ × M in 𝓝 (v₀, x₀),
        riemannianExp I M z.2
          (∑ i, (Ψ (chart₀ z.2, chart₁ (riemannianExp I M p₀ z.1))).2 i • u i z.2) ∈
          chart₁.source := by
      refine h_w_exp_cont.preimage_mem_nhds ?_
      have h_val0 : riemannianExp I M x₀
          (∑ i, (Ψ (chart₀ x₀, chart₁ (riemannianExp I M p₀ v₀))).2 i • u i x₀) = q₀ := by
        change riemannianExp I M x₀ (∑ i, (Ψ (y₀, chart₁ q₀)).2 i • u i x₀) = q₀
        rw [hΨ_apply₀, hξ₀_sum, hu₀_exp]
      rw [h_val0]
      exact extChartAt_source_mem_nhds q₀
    filter_upwards [h_in_tgt, h_in_src0, h_in_U, h_in_src1, h_norm_lt, h_w_src1] with z
      hz_tgt hz_src0 hz_U hz_src1 hz_norm hz_w_src1
    have h_right_inv : Φ (Ψ (chart₀ z.2, chart₁ (riemannianExp I M p₀ z.1))) =
        (chart₀ z.2, chart₁ (riemannianExp I M p₀ z.1)) :=
      homeo.right_inv hz_tgt
    have h_fst : (Ψ (chart₀ z.2, chart₁ (riemannianExp I M p₀ z.1))).1 = chart₀ z.2 :=
      congrArg Prod.fst h_right_inv
    have h_snd : chart₁ (riemannianExp I M
        (chart₀.symm (Ψ (chart₀ z.2, chart₁ (riemannianExp I M p₀ z.1))).1)
        (∑ i, (Ψ (chart₀ z.2, chart₁ (riemannianExp I M p₀ z.1))).2 i •
          u i (chart₀.symm (Ψ (chart₀ z.2, chart₁ (riemannianExp I M p₀ z.1))).1))) =
        chart₁ (riemannianExp I M p₀ z.1) :=
      congrArg Prod.snd h_right_inv
    rw [h_fst, chart₀.left_inv hz_src0] at h_snd
    set ξ_z : E₀ := (Ψ (chart₀ z.2, chart₁ (riemannianExp I M p₀ z.1))).2
    set w : TangentSpace I z.2 := ∑ i, ξ_z i • u i z.2
    have hw_norm : ‖w‖ = ‖ξ_z‖ := norm_sum_smul_orthonormal (hu_ortho z.2 hz_U) ξ_z
    have hw_ball : w ∈ Metric.ball (0 : TangentSpace I z.2) R_inj := by
      rw [Metric.mem_ball, dist_zero_right, hw_norm]; exact hz_norm
    have hUz : IsNormalDomain I M z.2 (Metric.ball 0 R_inj) :=
      isNormalDomain_ball_of_lt_inj hR_inj_pos hR_inj_lt_inj z.2
    have h_exp_eq : riemannianExp I M z.2 w = riemannianExp I M p₀ z.1 :=
      chart₁.injOn hz_w_src1 hz_src1 h_snd
    rw [← h_exp_eq, hUz.dist_riemannianExp_eq_of_mem_ball Subset.rfl hw_ball, hw_norm]
  have h_comp_smooth : ContMDiffAt (𝓘(ℝ, TangentSpace I p₀).prod I) 𝓘(ℝ) 2
      (fun z : TangentSpace I p₀ × M ↦ ρ ‖(Ψ (chart₀ z.2, chart₁ (riemannianExp I M p₀ z.1))).2‖)
      (v₀, x₀) :=
    ((hC3.contDiff_comp_norm (V := E₀) hC1).contDiffAt.contMDiffAt).comp (v₀, x₀)
      (h_Ψ_snd_md.of_le (by simp))
  exact h_comp_smooth.congr_of_eventuallyEq (h_ev_dist.mono fun z hz ↦ congrArg ρ hz)

/-- `C^2` regularity and parametric first/second Fréchet derivatives under the integral sign for
`w ↦ ∫ x, ρ (dist x (riemannianExp I M p₀ (e₀.symm w))) ∂μ` in an orthonormal coordinate space `V`
(`e₀ : TangentSpace I p₀ ≃ₗᵢ[ℝ] V`). -/
theorem contDiffOn_integral_loss_dist_riemannianExp [CompleteSpace M]
    [IsRiemannianManifold I M] [I.Boundaryless] [MeasurableSpace M] [OpensMeasurableSpace M]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {r R_star : ℝ} (hr : 0 < r) (hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M)
    (hR_star_pos : 0 < R_star) (hR_star_lt : R_star < r)
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC3 : IsLossC3 ρ) {μ : Measure M} [IsProbabilityMeasure μ]
    {p₀ : M} (hsupp : μ.support ⊆ Metric.ball p₀ r) (e₀ : TangentSpace I p₀ ≃ₗᵢ[ℝ] V) :
    let F : V → M → ℝ := fun w x ↦ ρ (dist x (riemannianExp I M p₀ (e₀.symm w)))
    ContDiffOn ℝ 2 (fun w : V ↦ ∫ x, F w x ∂μ) (Metric.ball 0 R_star) ∧
    (∀ w ∈ Metric.ball (0 : V) R_star,
      fderiv ℝ (fun z : V ↦ ∫ x, F z x ∂μ) w = ∫ x, fderiv ℝ (fun z : V ↦ F z x) w ∂μ) ∧
    (∀ w ∈ Metric.ball (0 : V) R_star,
      fderiv ℝ (fderiv ℝ (fun z : V ↦ ∫ x, F z x ∂μ)) w =
        ∫ x, fderiv ℝ (fderiv ℝ (fun z : V ↦ F z x)) w ∂μ) ∧
    (∀ w ∈ Metric.ball (0 : V) R_star, Integrable (fun x ↦ fderiv ℝ (fun z : V ↦ F z x) w) μ) ∧
    (∀ w ∈ Metric.ball (0 : V) R_star,
      Integrable (fun x ↦ fderiv ℝ (fderiv ℝ (fun z : V ↦ F z x)) w) μ) ∧
    (∀ x ∈ Metric.closedBall p₀ r, ContDiffOn ℝ 2 (fun z : V ↦ F z x) (Metric.ball 0 R_star)) := by
  dsimp only
  let _ : ProperSpace M := properSpace_of_completeSpace (I := I)
  let K : Set M := Metric.closedBall p₀ r
  have hK_comp : IsCompact K := isCompact_closedBall p₀ r
  have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hK_ne_top : μ K ≠ ⊤ := measure_ne_top μ K
  have h_restrict_eq : μ.restrict K = μ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    exact measure_mono_null
      (compl_subset_compl.mpr (hsupp.trans Metric.ball_subset_closedBall))
      μ.measure_compl_support
  let F : V → M → ℝ := fun w x ↦ ρ (dist x (riemannianExp I M p₀ (e₀.symm w)))
  have hF_at : ∀ w ∈ Metric.ball (0 : V) R_star, ∀ x ∈ K,
      ContMDiffAt (𝓘(ℝ, V).prod I) 𝓘(ℝ) 2 (fun z : V × M ↦ F z.1 z.2) (w, x) := by
    intro w hw x hx
    have hw' : e₀.symm w ∈ Metric.ball (0 : TangentSpace I p₀) R_star := by
      simpa only [Metric.mem_ball, dist_zero_right, e₀.symm.norm_map] using hw
    have h_prod := contMDiffAt_loss_dist_riemannianExp_prod hr hr_inj hR_star_pos hR_star_lt
      hC1 hC3 hw' hx
    have h_e0 : ContMDiffAt (𝓘(ℝ, V).prod I) 𝓘(ℝ, TangentSpace I p₀) 2
        (fun z : V × M ↦ e₀.symm z.1) (w, x) :=
      (e₀.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.contMDiffAt).comp
        (w, x) (contMDiffAt_fst (I := 𝓘(ℝ, V)) (J := I))
    have h_map : ContMDiffAt (𝓘(ℝ, V).prod I) (𝓘(ℝ, TangentSpace I p₀).prod I) 2
        (fun z : V × M ↦ (e₀.symm z.1, z.2)) (w, x) :=
      h_e0.prodMk contMDiffAt_snd
    change ContMDiffAt (𝓘(ℝ, V).prod I) 𝓘(ℝ) 2
      ((fun z : TangentSpace I p₀ × M ↦ ρ (dist z.2 (riemannianExp I M p₀ z.1))) ∘
        fun z : V × M ↦ (e₀.symm z.1, z.2)) (w, x)
    exact h_prod.comp (w, x) h_map
  have hF_cont : ContinuousOn (Function.uncurry F) (Metric.ball (0 : V) R_star ×ˢ K) :=
    fun z hz ↦ (hF_at z.1 hz.1 z.2 hz.2).continuousAt.continuousWithinAt
  have hF_c2_x : ∀ x ∈ K, ContDiffOn ℝ 2 (fun w ↦ F w x) (Metric.ball (0 : V) R_star) :=
    fun x hx w hw ↦ (contMDiffAt_iff_contDiffAt.mp
      ((hF_at w hw x hx).comp w (contMDiffAt_id.prodMk contMDiffAt_const))).contDiffWithinAt
  have hF_chart_nhds : ∀ w₀ ∈ Metric.ball (0 : V) R_star, ∀ x₀ ∈ K,
      ∃ (U₁ : Set V) (U₂ : Set E),
        IsOpen U₁ ∧ w₀ ∈ U₁ ∧ IsOpen U₂ ∧ extChartAt I x₀ x₀ ∈ U₂ ∧
        ContDiffOn ℝ 2 (Function.uncurry fun (w : V) (y : E) ↦ F w ((extChartAt I x₀).symm y))
          (U₁ ×ˢ U₂) := by
    intro w₀ hw₀ x₀ hx₀
    have h_eq : (extChartAt I x₀).symm (extChartAt I x₀ x₀) = x₀ :=
      (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)
    have h_fst_sp : ContMDiffAt 𝓘(ℝ, V × E) 𝓘(ℝ, V) 2 (fun p : V × E ↦ p.1)
        (w₀, extChartAt I x₀ x₀) :=
      (ContinuousLinearMap.fst ℝ V E).contDiff.contDiffAt.contMDiffAt
    have h_snd_sp : ContMDiffAt 𝓘(ℝ, V × E) 𝓘(ℝ, E) 2 (fun p : V × E ↦ p.2)
        (w₀, extChartAt I x₀ x₀) :=
      (ContinuousLinearMap.snd ℝ V E).contDiff.contDiffAt.contMDiffAt
    have h_symm_md : ContMDiffAt 𝓘(ℝ, V × E) I 2
        (fun p : V × E ↦ (extChartAt I x₀).symm p.2) (w₀, extChartAt I x₀ x₀) :=
      ((contMDiffOn_extChartAt_symm (I := I) (n := 2) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))).comp
        (w₀, extChartAt I x₀ x₀) h_snd_sp
    have h_map_md : ContMDiffAt 𝓘(ℝ, V × E) (𝓘(ℝ, V).prod I) 2
        (fun p : V × E ↦ (p.1, (extChartAt I x₀).symm p.2)) (w₀, extChartAt I x₀ x₀) :=
      h_fst_sp.prodMk h_symm_md
    have h1 : ContMDiffAt 𝓘(ℝ, V × E) 𝓘(ℝ) 2
        (Function.uncurry fun (w : V) (y : E) ↦ F w ((extChartAt I x₀).symm y))
        (w₀, extChartAt I x₀ x₀) :=
      (hF_at w₀ hw₀ x₀ hx₀).comp_of_eq h_map_md (Prod.ext rfl h_eq)
    have h_c2 : ContDiffAt ℝ 2
        (Function.uncurry fun (w : V) (y : E) ↦ F w ((extChartAt I x₀).symm y))
        (w₀, extChartAt I x₀ x₀) :=
      contMDiffAt_iff_contDiffAt.mp h1
    obtain ⟨W, hW_nhds, hW_c2⟩ := h_c2.contDiffOn le_rfl (by simp)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_nhds
    obtain ⟨V₁, hV₁, V₂, hV₂, hV_sub⟩ := hW_nhds
    obtain ⟨U₁, hU₁V₁, hU₁_open, hw₀U₁⟩ := _root_.mem_nhds_iff.mp hV₁
    obtain ⟨U₂, hU₂V₂, hU₂_open, hy₀U₂⟩ := _root_.mem_nhds_iff.mp hV₂
    exact ⟨U₁, U₂, hU₁_open, hw₀U₁, hU₂_open, hy₀U₂,
      hW_c2.mono ((prod_mono hU₁V₁ hU₂V₂).trans hV_sub)⟩
  let G₁ : V → M → (V →L[ℝ] ℝ) := fun w x ↦ fderiv ℝ (fun z ↦ F z x) w
  let G₂ : V → M → (V →L[ℝ] V →L[ℝ] ℝ) := fun w x ↦ fderiv ℝ (fun z ↦ G₁ z x) w
  have hF'_cont : ContinuousOn (Function.uncurry G₁) (Metric.ball (0 : V) R_star ×ˢ K) := by
    intro z₀ hz₀
    obtain ⟨U₁, U₂, hU₁_open, hw₀U₁, hU₂_open, hy₀U₂, h_c2⟩ :=
      hF_chart_nhds z₀.1 hz₀.1 z₀.2 hz₀.2
    have h_left1 := (h_c2.fderiv_left hU₁_open (n := 1)).continuousOn
    have h_ev : Function.uncurry G₁ =ᶠ[𝓝 z₀]
        (fun p : V × E ↦ fderiv ℝ (fun w ↦ F w ((extChartAt I z₀.2).symm p.2)) p.1) ∘
          (fun z : V × M ↦ (z.1, extChartAt I z₀.2 z.2)) := by
      filter_upwards [continuousAt_snd.preimage_mem_nhds
          (extChartAt_source_mem_nhds (I := I) z₀.2)]
        with z hz
      dsimp only [Function.uncurry, Function.comp_apply, G₁]
      rw [(extChartAt I z₀.2).left_inv hz]
    have h_pair_cont : ContinuousAt (fun z : V × M ↦ (z.1, extChartAt I z₀.2 z.2)) z₀ :=
      continuousAt_fst.prodMk ((continuousAt_extChartAt z₀.2).comp continuousAt_snd)
    have h_at := (h_left1.continuousAt ((hU₁_open.prod hU₂_open).mem_nhds ⟨hw₀U₁, hy₀U₂⟩)).comp
      h_pair_cont
    exact (h_at.congr_of_eventuallyEq h_ev).continuousWithinAt
  have hF''_cont : ContinuousOn (Function.uncurry G₂) (Metric.ball (0 : V) R_star ×ˢ K) := by
    intro z₀ hz₀
    obtain ⟨U₁, U₂, hU₁_open, hw₀U₁, hU₂_open, hy₀U₂, h_c2⟩ :=
      hF_chart_nhds z₀.1 hz₀.1 z₀.2 hz₀.2
    have h_left1 : ContDiffOn ℝ 1
        (Function.uncurry fun (w : V) (y : E) ↦
          fderiv ℝ (fun z ↦ F z ((extChartAt I z₀.2).symm y)) w)
        (U₁ ×ˢ U₂) :=
      h_c2.fderiv_left hU₁_open (n := 1)
    have h_left2 := (h_left1.fderiv_left hU₁_open (n := 0)).continuousOn
    have h_ev : Function.uncurry G₂ =ᶠ[𝓝 z₀]
        (fun p : V × E ↦
          fderiv ℝ (fun w ↦ fderiv ℝ
            (fun y ↦ F y ((extChartAt I z₀.2).symm p.2)) w) p.1) ∘
          (fun z : V × M ↦ (z.1, extChartAt I z₀.2 z.2)) := by
      filter_upwards [continuousAt_snd.preimage_mem_nhds
          (extChartAt_source_mem_nhds (I := I) z₀.2)]
        with z hz
      dsimp only [Function.uncurry, Function.comp_apply, G₂, G₁]
      rw [(extChartAt I z₀.2).left_inv hz]
    have h_pair_cont : ContinuousAt (fun z : V × M ↦ (z.1, extChartAt I z₀.2 z.2)) z₀ :=
      continuousAt_fst.prodMk ((continuousAt_extChartAt z₀.2).comp continuousAt_snd)
    have h_at := (h_left2.continuousAt ((hU₁_open.prod hU₂_open).mem_nhds ⟨hw₀U₁, hy₀U₂⟩)).comp
      h_pair_cont
    exact (h_at.congr_of_eventuallyEq h_ev).continuousWithinAt
  have hd1 : ∀ w ∈ Metric.ball (0 : V) R_star,
      HasFDerivAt (fun z : V ↦ ∫ x, F z x ∂μ) (∫ x, G₁ w x ∂μ) w := by
    intro w hw
    have h_int := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ)
      (Metric.isOpen_ball.mem_nhds hw) hK_comp hK_meas hK_ne_top Subset.rfl
      hF_cont (fun x hx ↦ (hF_c2_x x hx).differentiableOn (by simp)) hF'_cont
    simpa only [h_restrict_eq] using h_int
  have hd2 : ∀ w ∈ Metric.ball (0 : V) R_star,
      HasFDerivAt (fderiv ℝ (fun z : V ↦ ∫ x, F z x ∂μ)) (∫ x, G₂ w x ∂μ) w := by
    intro w hw
    have h_int := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ)
      (Metric.isOpen_ball.mem_nhds hw) hK_comp hK_meas hK_ne_top Subset.rfl
      hF'_cont
      (fun x hx ↦
        ((hF_c2_x x hx).fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).differentiableOn
          one_ne_zero)
      hF''_cont
    rw [h_restrict_eq] at h_int
    have h_ev_fd : fderiv ℝ (fun z : V ↦ ∫ x, F z x ∂μ) =ᶠ[𝓝 w]
        fun z ↦ ∫ x, G₁ z x ∂μ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy
      exact (hd1 y hy).fderiv
    exact h_int.congr_of_eventuallyEq h_ev_fd
  have hF'_int : ∀ w ∈ Metric.ball (0 : V) R_star, Integrable (fun x ↦ G₁ w x) μ := fun w hw ↦ by
    rw [← h_restrict_eq]
    exact (hF'_cont.uncurry_left w hw).integrableOn_compact hK_comp
  have hF''_int : ∀ w ∈ Metric.ball (0 : V) R_star, Integrable (fun x ↦ G₂ w x) μ := fun w hw ↦ by
    rw [← h_restrict_eq]
    exact (hF''_cont.uncurry_left w hw).integrableOn_compact hK_comp
  refine ⟨?_, fun w hw ↦ (hd1 w hw).fderiv, fun w hw ↦ (hd2 w hw).fderiv,
    hF'_int, hF''_int, hF_c2_x⟩
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
  refine ⟨fun w hw ↦ (hd1 w hw).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
  refine ⟨fun w hw ↦ (hd2 w hw).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  intro w hw
  have h_ev_fd2 : fderiv ℝ (fderiv ℝ (fun z : V ↦ ∫ x, F z x ∂μ)) =ᶠ[𝓝 w]
      fun z ↦ ∫ x, G₂ z x ∂μ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy
    exact (hd2 y hy).fderiv
  have h_cont_int : ContinuousAt (fun z : V ↦ ∫ x in K, G₂ z x ∂μ) w := by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hw)
    set δ' := δ / 2
    have hδ'_pos : 0 < δ' := half_pos hδ_pos
    have h_cb_sub : Metric.closedBall w δ' ⊆ Metric.ball (0 : V) R_star :=
      (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
    obtain ⟨C, hC⟩ := ((isCompact_closedBall w δ').prod hK_comp).exists_bound_of_continuousOn
      ((continuous_norm.comp_continuousOn hF''_cont).mono (prod_mono h_cb_sub Subset.rfl))
    refine continuousAt_of_dominated (μ := μ.restrict K)
      (bound := fun _ ↦ max C 0) ?_ ?_ (integrableOn_const hK_ne_top) ?_
    · filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
      exact (hF''_cont.uncurry_left z hz).aestronglyMeasurable_of_subset_isCompact
        hK_comp hK_meas Subset.rfl
    · filter_upwards [Metric.closedBall_mem_nhds w hδ'_pos] with z hz
      filter_upwards [ae_restrict_mem hK_meas] with x hx
      have h_bd : ‖G₂ z x‖ ≤ C := by
        simpa only [Function.comp_apply, Function.uncurry_apply_pair, norm_norm] using
          hC (z, x) ⟨hz, hx⟩
      exact h_bd.trans (le_max_left C 0)
    · filter_upwards [ae_restrict_mem hK_meas] with x hx
      exact (hF''_cont.uncurry_right x hx).continuousAt (Metric.isOpen_ball.mem_nhds hw)
  simp only [h_restrict_eq] at h_cont_int
  dsimp only [F] at h_ev_fd2
  exact (h_cont_int.congr_of_eventuallyEq h_ev_fd2).continuousWithinAt

/-- Second-order chain rule: for `C^2` maps `g : V → ℝ` at `η t₀` and `η : ℝ → V` at `t₀`,
`deriv (deriv (g ∘ η)) t₀ = fderiv ℝ (fderiv ℝ g) (η t₀) (deriv η t₀) (deriv η t₀) +
fderiv ℝ g (η t₀) (deriv (deriv η) t₀)`. -/
theorem secondDeriv_comp_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V → ℝ} {η : ℝ → V} {t₀ : ℝ}
    (hg : ContDiffAt ℝ 2 g (η t₀)) (hη : ContDiffAt ℝ 2 η t₀) :
    deriv (deriv (g ∘ η)) t₀ =
      fderiv ℝ (fderiv ℝ g) (η t₀) (deriv η t₀) (deriv η t₀) +
        fderiv ℝ g (η t₀) (deriv (deriv η) t₀) := by
  obtain ⟨W_g, hW_g, hg_on⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨δ_g, hδ_g_pos, hδ_g_sub⟩ := Metric.mem_nhds_iff.mp hW_g
  have hg_ball : ContDiffOn ℝ 2 g (Metric.ball (η t₀) δ_g) := hg_on.mono hδ_g_sub
  have hg1 : ContDiffOn ℝ 1 (fderiv ℝ g) (Metric.ball (η t₀) δ_g) :=
    hg_ball.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  obtain ⟨W_η, hW_η, hη_on⟩ := hη.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨δ_η, hδ_η_pos, hδ_η_sub⟩ := Metric.mem_nhds_iff.mp hW_η
  have hη_ball : ContDiffOn ℝ 2 η (Metric.ball t₀ δ_η) := hη_on.mono hδ_η_sub
  have hη_fd : ContDiffOn ℝ 1 (fderiv ℝ η) (Metric.ball t₀ δ_η) :=
    hη_ball.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hη1 : ContDiffOn ℝ 1 (deriv η) (Metric.ball t₀ δ_η) := by
    have h1 := (ContinuousLinearMap.apply ℝ V (1 : ℝ)).contDiff.comp_contDiffOn
      (n := 1) hη_fd
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
      fderiv_apply_one_eq_deriv] using h1
  have h_in_ball : ∀ᶠ t in 𝓝 t₀, η t ∈ Metric.ball (η t₀) δ_g :=
    hη.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ_g_pos)
  have hev_deriv : deriv (g ∘ η) =ᶠ[𝓝 t₀] fun t ↦ fderiv ℝ g (η t) (deriv η t) := by
    filter_upwards [Metric.ball_mem_nhds t₀ hδ_η_pos, h_in_ball] with t ht_η ht_g
    have hgt : HasFDerivAt g (fderiv ℝ g (η t)) (η t) :=
      ((hg_ball.differentiableOn (by simp) (η t) ht_g).differentiableAt
        (Metric.isOpen_ball.mem_nhds ht_g)).hasFDerivAt
    have hηt : HasDerivAt η (deriv η t) t := by
      have hf := ((hη_ball.differentiableOn (by simp) t ht_η).differentiableAt
        (Metric.isOpen_ball.mem_nhds ht_η)).hasFDerivAt
      simpa only [fderiv_apply_one_eq_deriv] using hf.hasDerivAt
    exact (hgt.comp_hasDerivAt t hηt).deriv
  have hf'_at : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (η t₀)) (η t₀) :=
    ((hg1.differentiableOn one_ne_zero (η t₀) (Metric.mem_ball_self hδ_g_pos)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_g_pos))).hasFDerivAt
  have hη₀ : HasDerivAt η (deriv η t₀) t₀ := by
    have hf := ((hη_ball.differentiableOn (by simp) t₀
      (Metric.mem_ball_self hδ_η_pos)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_η_pos))).hasFDerivAt
    simpa only [fderiv_apply_one_eq_deriv] using hf.hasDerivAt
  have h_left : HasDerivAt (fun t ↦ fderiv ℝ g (η t))
      (fderiv ℝ (fderiv ℝ g) (η t₀) (deriv η t₀)) t₀ :=
    hf'_at.comp_hasDerivAt t₀ hη₀
  have h_right : HasDerivAt (deriv η) (deriv (deriv η) t₀) t₀ :=
    ((hη1.differentiableOn one_ne_zero t₀ (Metric.mem_ball_self hδ_η_pos)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_η_pos))).hasDerivAt
  have h_prod := (h_left.clm_apply h_right).congr_of_eventuallyEq hev_deriv
  exact h_prod.deriv

end NormalChartRegularity

end

end Papers.arxiv_2508_16149
