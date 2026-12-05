module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.TubularCurvature

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.SquaredDistance

/-!
# Tubular Projector Smoothness, Lemma 10, $\nabla^2\mathrm{d}$, and Lemma 11

Formalizes the $C^{r-1}$ smoothness of the closest-point projection $\pi$, Lemma 10
(`lem:invertibilityHessianSquareDistance`), the squared-distance Hessian identity
$\nabla^2\mathrm{d}(x) = I - P_0(x)$, and Lemma 11 (`lem:projectorDifferenceNorm`) from
Appendix B.1 (`sec:manifoldConcepts`) of `arXiv:2509.23357v2` under standard Lean axioms inside
`namespace Papers.«arxiv-2509.23357»`:

- `localMongeImplicit`, `contDiffAt_nearestPointProj`, `contDiffOn_nearestPointProj`,
  `contDiffOn_nearestPointProj_tubularNhbd`: implicit-function chart coordinates and $C^{r-1}$
  regularity of $\pi$.
- `projJacobian_eq_sqDistHessian_inv`, `projJacobian_of_mem`, `localHessianOp`,
  `projJacobian_eq_local_chart`, `norm_projJacobian_eq_norm_sqDistHessian_inv`,
  `norm_projJacobian_le_invCurvatureRadius`, `norm_projJacobian_le_maxCurvature_and_invReach`,
  `norm_projJacobian_eq`, `bddAbove_norm_projJacobian_tubularNhbd`: Lemma 10 operator and spectral
  norm bounds for $P_0(x)$.
- `hasFDerivAt_gradient_sqDist`, `fderiv_gradient_sqDist`, `fderiv_fderiv_sqDist_apply`:
  $\nabla^2\mathrm{d}(x) = I - P_0(x)$.
- `norm_projJacobian_nearestPointProj_sub_le`,
  `norm_projJacobian_nearestPointProj_sub_le_of_mem_tubularNhbd`: Lemma 11 bounds on
  $\|P_0(\pi(x)) - P_0(x)\|$.
-/

public section

namespace Papers.arxiv_2509_23357

open Filter Function Manifold MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient Manifold Matrix NNReal RealInnerProductSpace Topology

noncomputable section

variable {d k r : ℕ} {τ M_bound : ℝ} {M : Set (EuclideanSpace ℝ (Fin d))}

/-! ### 1. Implicit Monge Coordinates and $C^{r-1}$ Smoothness of $\pi$ -/

/-- Local implicit-function representation $\pi(y) = \psi_{\pi(x)}(z_{\mathrm{map}}(y))$ near
$x \in \mathcal{T}(\tau_{\mathcal{M}})$, with $z_{\mathrm{map}}'(x) =
H_x^{-1} \mathrm{P}_{\mathrm{T}_{\pi(x)}\mathcal{M}}$. -/
theorem localMongeImplicit (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    let p := Metric.nearestPointProj M x; let T := tangentSubspace M p
    ∃ z_map : EuclideanSpace ℝ (Fin d) → T, ContDiffAt ℝ (r - 1 : ℕ) z_map x ∧ z_map x = 0 ∧
      (∀ᶠ y in 𝓝 x, Metric.nearestPointProj M y = mongeChart M p (z_map y)) ∧
      (∀ᶠ y in 𝓝 x, ∀ v : T,
        ⟪mongeChart M p (z_map y) - y, fderiv ℝ (mongeChart M p) (z_map y) v⟫ = 0) ∧
      fderiv ℝ z_map x =
        ((sqDistHessianEquiv hM hr hx).symm : T →L[ℝ] T).comp T.orthogonalProjectionOnto := by
  intro p T; let E := EuclideanSpace ℝ (Fin d); let ψ := mongeChart M p
  have hpM := (nearestPointProj_mem_and_norm_eq_of_lt hM.1 hM.2.1.isClosed hx).1
  have hr1 : (1 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast (show 1 ≤ r by omega)
  have hrm1_ne0 : ((r - 1 : ℕ) : ℕ∞ω) ≠ 0 :=
    ENat.one_le_iff_ne_zero_withTop.mp (by exact_mod_cast (show 1 ≤ r - 1 by omega))
  have hψ_cd0 := mongeChart_cdAt0 hM le_rfl hpM; have hψ_cd2 := mongeChart_cdAt0 hM hr hpM
  let fst := ContinuousLinearMap.fst ℝ T E; let snd := ContinuousLinearMap.snd ℝ T E
  let adjMap : (T →L[ℝ] E) →L[ℝ] (E →L[ℝ] T) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := T) (F := E)).toContinuousLinearMap
  let leftFun : T × E → T := fun zy ↦ adjMap (fderiv ℝ ψ zy.1) (ψ zy.1 - zy.2)
  let leftDeriv : T × E →L[ℝ] T :=
    (sqDistHessian M x).comp fst - T.orthogonalProjectionOnto.comp snd
  have hadj0 : adjMap (fderiv ℝ ψ 0) = T.orthogonalProjectionOnto := by
    change (fderiv ℝ ψ 0).adjoint = _
    rw [fderiv_mongeChart_zero hM hr hpM]; exact Submodule.adjoint_subtypeL T
  have hleft_cd : ContDiffAt ℝ (r - 1 : ℕ) leftFun (0, x) := (adjMap.contDiff.contDiffAt.comp
    (0, x) ((hψ_cd0.fderiv_right (by exact_mod_cast (show (r - 1) + 1 ≤ r by omega))).comp (0, x)
      fst.contDiff.contDiffAt)).clm_apply
    (((hψ_cd0.of_le (by exact_mod_cast Nat.sub_le r 1)).comp (0, x)
      fst.contDiff.contDiffAt).sub snd.contDiff.contDiffAt)
  have hleft_fd : HasFDerivAt leftFun leftDeriv (0, x) := by
    refine ((adjMap.hasFDerivAt.comp (0, x) (((hψ_cd2.fderiv_right (by norm_num :
      (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero).hasFDerivAt.comp (0, x)
      fst.hasFDerivAt)).clm_apply (((hψ_cd2.differentiableAt (by simp)).hasFDerivAt.comp (0, x)
      fst.hasFDerivAt).sub snd.hasFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dz, dy⟩ ↦ ext_inner_right ℝ fun w ↦ ?_)
    have hψ0 : ψ 0 = p := mongeChart_apply_zero hM hr hpM
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    have hlhs : (adjMap (fderiv ℝ ψ 0)) ((fderiv ℝ ψ 0) dz - dy) +
        (adjMap (fderiv ℝ (fderiv ℝ ψ) 0 dz)) (ψ 0 - x) =
        (dz - T.orthogonalProjectionOnto dy) + (fderiv ℝ (fderiv ℝ ψ) 0 dz).adjoint (p - x) := by
      rw [hadj0, fderiv_mongeChart_zero hM hr hpM, Submodule.subtypeL_apply, map_sub,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, hψ0]; rfl
    have hw : ⟪(fderiv ℝ (fderiv ℝ ψ) 0 dz).adjoint (p - x), w⟫ =
        ⟪weingartenMap M p (p - x) dz, w⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_left, inner_weingartenMap_apply hM hr hpM (p - x) dz w]
    change ⟪(adjMap (fderiv ℝ ψ 0)) ((fderiv ℝ ψ 0) dz - dy) +
        (adjMap (fderiv ℝ (fderiv ℝ ψ) 0 dz)) (ψ 0 - x), w⟫ =
      ⟪sqDistHessian M x dz - T.orthogonalProjectionOnto dy, w⟫
    rw [hlhs, inner_add_left, inner_sub_left, hw, sqDistHessian_apply, inner_sub_left,
      inner_add_left]; ring
  have hleft0 : leftFun (0, x) = 0 := by
    change adjMap (fderiv ℝ ψ 0) (mongeChart M p 0 - x) = 0
    rw [hadj0, mongeChart_apply_zero hM hr hpM, Submodule.orthogonalProjectionOnto_eq_zero_iff,
      show p - x = -(x - p) by abel]
    exact (normalSubspace M p).neg_mem (mem_normal_sub_nearestPointProj hM (by omega) x)
  let eH := sqDistHessianEquiv hM hr hx
  let Rf : T × E →L[ℝ] T × E :=
    ((eH.symm : T →L[ℝ] T).comp (fst + T.orthogonalProjectionOnto.comp snd)).prod snd
  let eF : (T × E) ≃L[ℝ] (T × E) := ContinuousLinearEquiv.equivOfInverse (leftDeriv.prod snd) Rf
    (fun ⟨dz, dy⟩ ↦ Prod.ext (by
      change eH.symm ((sqDistHessian M x dz - T.orthogonalProjectionOnto dy) +
        T.orthogonalProjectionOnto dy) = dz
      rw [sub_add_cancel, ← sqDistHessianEquiv_apply hM hr hx dz]; exact eH.symm_apply_apply dz)
      rfl)
    (fun ⟨u, dy⟩ ↦ Prod.ext (by
      change sqDistHessian M x (eH.symm (u + T.orthogonalProjectionOnto dy)) -
        T.orthogonalProjectionOnto dy = u
      rw [← sqDistHessianEquiv_apply hM hr hx, eH.apply_symm_apply, add_sub_cancel_right]) rfl)
  let F : T × E → T × E := fun zy ↦ (leftFun zy, zy.2)
  have hF_cd : ContDiffAt ℝ (r - 1 : ℕ) F (0, x) := hleft_cd.prodMk snd.contDiff.contDiffAt
  have hF_fd : HasFDerivAt F (eF : T × E →L[ℝ] T × E) (0, x) := hleft_fd.prodMk snd.hasFDerivAt
  have hF0 : F (0, x) = (0, x) := Prod.ext hleft0 rfl
  let G := hF_cd.localInverse hF_fd hrm1_ne0; let z_map : E → T := fun y ↦ (G (0, y)).1
  have hG_cd : ContDiffAt ℝ (r - 1 : ℕ) G (0, x) := by
    have h := hF_cd.to_localInverse hF_fd hrm1_ne0; rwa [hF0] at h
  have hz_cd : ContDiffAt ℝ (r - 1 : ℕ) z_map x :=
    fst.contDiff.contDiffAt.comp x (hG_cd.comp x (contDiffAt_const.prodMk contDiffAt_id))
  have hz_x : z_map x = 0 := by
    have hG0 : G (0, x) = (0, x) := by
      have h := hF_cd.localInverse_apply_image hF_fd hrm1_ne0; rwa [hF0] at h
    exact congrArg Prod.fst hG0
  have hz_fderiv : fderiv ℝ z_map x = ((eH.symm : T →L[ℝ] T).comp T.orthogonalProjectionOnto) := by
    have hG_fd : HasStrictFDerivAt G (eF.symm : T × E →L[ℝ] T × E) (0, x) := by
      have h := (hF_cd.hasStrictFDerivAt hF_fd hrm1_ne0).to_localInverse; rwa [hF0] at h
    have hz_fd := fst.hasFDerivAt.comp x
      (hG_fd.hasFDerivAt.comp x ((hasFDerivAt_const (0 : T) x).prodMk (hasFDerivAt_id x)))
    rw [show z_map = fst ∘ G ∘ Prod.mk 0 from rfl, hz_fd.fderiv]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    change (eF.symm (0, w)).1 = eH.symm (T.orthogonalProjectionOnto w); simp [eF, Rf, fst, snd]
  obtain ⟨τ', hτ'_pos, hx_tub, hτ'_lt⟩ := exists_tubularNhbd_radius_of_ofReal_infDist_lt hM.1 hx
  have hxt := (mem_tubularNhbd_iff_infDist_lt hM.1).mp hx_tub
  set r' := (Metric.infDist x M + τ') / 2
  have hdist_lt_r' : Metric.infDist x M < r' := by dsimp [r']; linarith
  have hπ_cont : ContinuousAt (Metric.nearestPointProj M) x :=
    ((Metric.lipschitzOnWith_nearestPointProj_of_le_federerReachEdist hM.1 hM.2.1.isClosed hτ'_pos
      hτ'_lt.le (r := r') (by dsimp [r']; linarith)).continuousOn.continuousWithinAt
      hdist_lt_r'.le).continuousAt (Filter.mem_of_superset ((isOpen_tubularNhbd M r').mem_nhds
      ((mem_tubularNhbd_iff_infDist_lt hM.1).mpr hdist_lt_r')) fun z hz ↦
      ((mem_tubularNhbd_iff_infDist_lt hM.1).mp hz).le)
  have hpair_tend : Tendsto (fun y : E ↦ (mongeProj M p (Metric.nearestPointProj M y), y))
      (𝓝 x) (𝓝 (0, x)) := by
    have hmp : Continuous (mongeProj M p) := by
      rw [show mongeProj M p = fun q ↦ T.orthogonalProjectionOnto (q - p) from
        funext (mongeProj_def M p)]
      exact T.orthogonalProjectionOnto.continuous.comp (continuous_id.sub continuous_const)
    rw [← show (mongeProj M p (Metric.nearestPointProj M x), x) = (0, x) by
      ext <;> simp [mongeProj_def, p]]
    exact (hmp.continuousAt.comp hπ_cont).prodMk continuousAt_id
  have hπ_eq_ψ : ∀ᶠ y in 𝓝 x, Metric.nearestPointProj M y = ψ (z_map y) := by
    filter_upwards [(isOpen_tubularNhbd M τ').mem_nhds hx_tub,
      hπ_cont.tendsto.eventually (Metric.ball_mem_nhds p (mongeRadius_pos hM)),
      hpair_tend.eventually (hF_cd.hasStrictFDerivAt hF_fd hrm1_ne0).eventually_left_inverse] with
      y hy_tub hy_ball hinv
    have hπy_M := nearestPointProj_mem_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ'_lt.le hy_tub
    set zy := mongeProj M p (Metric.nearestPointProj M y)
    have hzy_ball : zy ∈ Metric.ball (0 : T) (mongeRadius M M_bound) := by
      rw [Metric.mem_ball, dist_zero_right]; exact (norm_mongeProj_le M p _).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball)
    have hψ_zy : ψ zy = Metric.nearestPointProj M y :=
      mongeChart_mongeProj hM hr hpM ⟨hπy_M, hy_ball⟩
    have hleft_zy : leftFun (zy, y) = 0 := by
      change (fderiv ℝ ψ zy).adjoint (ψ zy - y) = 0; refine ext_inner_right ℝ fun v ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, hψ_zy, real_inner_comm]
      have hv_T : fderiv ℝ ψ zy v ∈ tangentSubspace M (Metric.nearestPointProj M y) := by
        rw [← hψ_zy]; exact fderiv_mem_tangentSubspace_of_mapsTo hM.2.2.1 hr1
          (((hM.2.2.2.2.2.2 p hpM).1.contDiffAt (Metric.isOpen_ball.mem_nhds hzy_ball)
            ).differentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hr1))
          (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hzy_ball) fun w hw ↦
            mongeChart_mem hM hr hpM hw) (by dsimp [ψ] at hψ_zy; rw [hψ_zy]; exact hπy_M) v
      have hy_N : Metric.nearestPointProj M y - y ∈
          normalSubspace M (Metric.nearestPointProj M y) := by
        rw [show Metric.nearestPointProj M y - y = -(y - Metric.nearestPointProj M y) by abel]
        exact (normalSubspace M _).neg_mem (mem_normal_sub_nearestPointProj hM (by omega) y)
      exact (mem_normalSubspace_iff.mp hy_N) _ hv_T
    change G (F (zy, y)) = (zy, y) at hinv
    rw [show F (zy, y) = (0, y) from Prod.ext hleft_zy rfl] at hinv
    rw [show z_map y = zy from congrArg Prod.fst hinv, hψ_zy]
  have horth_ev : ∀ᶠ y in 𝓝 x, ∀ v : T, ⟪ψ (z_map y) - y, fderiv ℝ ψ (z_map y) v⟫ = 0 := by
    have hright_inv : ∀ᶠ uv in 𝓝 (0, x), F (G uv) = uv := by
      have h := (hF_cd.hasStrictFDerivAt hF_fd hrm1_ne0).eventually_right_inverse; rwa [hF0] at h
    filter_upwards [(continuousAt_const.prodMk continuousAt_id :
      ContinuousAt (fun y : E ↦ ((0 : T), y)) x).tendsto.eventually hright_inv] with y hy v
    have h1 : leftFun (z_map y, y) = 0 := by
      have hfst : leftFun (G (0, y)) = 0 := congrArg Prod.fst hy
      have hsnd : (G (0, y)).2 = y := congrArg Prod.snd hy
      have hGeq : G (0, y) = (z_map y, y) := Prod.ext rfl hsnd
      rwa [hGeq] at hfst
    have h2 : ⟪(fderiv ℝ ψ (z_map y)).adjoint (ψ (z_map y) - y), v⟫ = 0 := by
      change ⟪leftFun (z_map y, y), v⟫ = 0; rw [h1, inner_zero_left]
    rwa [ContinuousLinearMap.adjoint_inner_left] at h2
  exact ⟨z_map, hz_cd, hz_x, hπ_eq_ψ, horth_ev, hz_fderiv⟩

/-- Pointwise $C^{r-1}$ smoothness of $\pi$ on the open reach tube. -/
theorem contDiffAt_nearestPointProj (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    ContDiffAt ℝ (r - 1 : ℕ) (Metric.nearestPointProj M) x := by
  obtain ⟨z_map, hz_cd, hz_x, hπ_eq, -, -⟩ := localMongeImplicit hM hr hx
  have hψ_cd := mongeChart_cdAt0 hM (Nat.sub_le r 1)
    (nearestPointProj_mem_and_norm_eq_of_lt hM.1 hM.2.1.isClosed hx).1
  rw [← hz_x] at hψ_cd; exact (hψ_cd.comp x hz_cd).congr_of_eventuallyEq hπ_eq

/-- Open-domain $C^{r-1}$ smoothness of $\pi$ on the reach tube. -/
theorem contDiffOn_nearestPointProj (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r) :
    ContDiffOn ℝ (r - 1 : ℕ) (Metric.nearestPointProj M)
      {x | ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M} :=
  fun _ hx ↦ (contDiffAt_nearestPointProj hM hr hx).contDiffWithinAt

/-- $C^{r-1}$ smoothness of $\pi$ on $\mathcal{T}(\tau')$ for $\mathrm{ofReal}(\tau') \le
\mathrm{reach}_{\mathrm{e}}(\mathcal{M})$. -/
theorem contDiffOn_nearestPointProj_tubularNhbd (hM : InManifoldClass k r τ M_bound M)
    (hr : 2 ≤ r) {τ' : ℝ} (hτ'_le : ENNReal.ofReal τ' ≤ Metric.federerReachEdist M) :
    ContDiffOn ℝ (r - 1 : ℕ) (Metric.nearestPointProj M) (tubularNhbd M τ') :=
  fun _ hx ↦ (contDiffAt_nearestPointProj hM hr
    (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ'_le hx)).contDiffWithinAt

/-! ### 2. Lemma 10: Projection Jacobian Formula and Spectral Norm Bounds -/

/-- Lemma 10 formula: $P_0(x) = \iota_{\mathrm{T}_{\pi(x)}\mathcal{M}} \circ H_x^{-1} \circ
\mathrm{P}_{\mathrm{T}_{\pi(x)}\mathcal{M}}$. -/
theorem projJacobian_eq_sqDistHessian_inv (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    projJacobian M x = (tangentSubspace M (Metric.nearestPointProj M x)).subtypeL.comp
      (((sqDistHessianEquiv hM hr hx).symm : tangentSubspace M (Metric.nearestPointProj M x) →L[ℝ]
        tangentSubspace M (Metric.nearestPointProj M x)).comp
        (tangentSubspace M (Metric.nearestPointProj M x)).orthogonalProjectionOnto) := by
  obtain ⟨z_map, hz_cd, hz_x, hπ_eq, -, hz_fderiv⟩ := localMongeImplicit hM hr hx
  have hpM := (nearestPointProj_mem_and_norm_eq_of_lt hM.1 hM.2.1.isClosed hx).1
  have hψ_hd : HasFDerivAt (mongeChart M (Metric.nearestPointProj M x))
      (tangentSubspace M (Metric.nearestPointProj M x)).subtypeL (z_map x) := by
    rw [hz_x, ← fderiv_mongeChart_zero hM hr hpM]
    exact ((mongeChart_cdAt0 hM hr hpM).differentiableAt (by simp)).hasFDerivAt
  have hz_hd : HasFDerivAt z_map (((sqDistHessianEquiv hM hr hx).symm : _ →L[ℝ] _).comp
      (tangentSubspace M (Metric.nearestPointProj M x)).orthogonalProjectionOnto) x := by
    rw [← hz_fderiv]; exact (hz_cd.differentiableAt (ENat.one_le_iff_ne_zero_withTop.mp
      (by exact_mod_cast (show 1 ≤ r - 1 by omega)))).hasFDerivAt
  rw [projJacobian_def]; exact ((hψ_hd.comp x hz_hd).congr_of_eventuallyEq hπ_eq).fderiv

/-- At $p \in \mathcal{M}$, $P_0(p) = \mathrm{P}_{\mathrm{T}_p\mathcal{M}}$. -/
theorem projJacobian_of_mem (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) : projJacobian M p = tangentProj M p := by
  have hx : ENNReal.ofReal (Metric.infDist p M) < Metric.federerReachEdist M := by
    rw [Metric.infDist_zero_of_mem hp, ENNReal.ofReal_zero]
    exact (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal τ).trans_lt hM.2.2.2.2.1
  rw [projJacobian_eq_sqDistHessian_inv hM hr hx]; refine ContinuousLinearMap.ext fun v ↦ ?_
  have h1 := (sqDistHessianEquiv hM hr hx).apply_symm_apply
    ((tangentSubspace M (Metric.nearestPointProj M p)).orthogonalProjectionOnto v)
  rw [sqDistHessianEquiv_apply, sqDistHessian_of_mem hp, ContinuousLinearMap.id_apply] at h1
  change (((sqDistHessianEquiv hM hr hx).symm
    ((tangentSubspace M (Metric.nearestPointProj M p)).orthogonalProjectionOnto v) :
    tangentSubspace M (Metric.nearestPointProj M p)) : EuclideanSpace ℝ (Fin d)) =
    tangentProj M p v
  rw [h1, Metric.nearestPointProj_of_mem hp, tangentProj_def,
    Submodule.coe_orthogonalProjectionOnto_apply]

/-- Local coordinate Hessian operator
$G_\psi(\xi) := \psi'(0)^\top \psi'(0) + \sum_{i=1}^d \xi_i \nabla^2\psi_i(0)$. -/
def localHessianOp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (ψloc : V → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) : V →L[ℝ] V :=
  (fderiv ℝ ψloc 0).adjoint.comp (fderiv ℝ ψloc 0) + (ContinuousLinearMap.apply ℝ V ξ).comp
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V)
      (F := EuclideanSpace ℝ (Fin d))).toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ ψloc) 0))

/-- Definitional unfolding of `localHessianOp`. -/
theorem localHessianOp_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (ψloc : V → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    localHessianOp ψloc ξ = (fderiv ℝ ψloc 0).adjoint.comp (fderiv ℝ ψloc 0) +
      (ContinuousLinearMap.apply ℝ V ξ).comp ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V)
        (F := EuclideanSpace ℝ (Fin d))).toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ ψloc) 0)) := by rfl

/-- Bilinear evaluation of `localHessianOp`. -/
theorem inner_localHessianOp_apply {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ψloc : V → EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) (v w : V) :
    ⟪localHessianOp ψloc ξ v, w⟫ = ⟪fderiv ℝ ψloc 0 v, fderiv ℝ ψloc 0 w⟫ +
      ∑ i : Fin d, ξ i * fderiv ℝ (fderiv ℝ ψloc) 0 v w i := by
  rw [localHessianOp_def, add_apply, inner_add_left, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  congr 1; change ⟪(fderiv ℝ (fderiv ℝ ψloc) 0 v).adjoint ξ, w⟫ = _
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Lemma 10 local-chart formula: $P_0(x) = \psi'(0) G_\psi(\pi(x) - x)^{-1} \psi'(0)^\top$. -/
theorem projJacobian_eq_local_chart (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ψloc : V → EuclideanSpace ℝ (Fin d)} (hψ_cd : ContDiffAt ℝ 2 ψloc 0)
    (hψ0 : ψloc 0 = Metric.nearestPointProj M x) (hψ_mem : ∀ᶠ v in 𝓝 0, ψloc v ∈ M)
    (hψ_inj : Injective (fderiv ℝ ψloc 0)) (hdim : Module.finrank ℝ V = k) :
    (localHessianOp ψloc (Metric.nearestPointProj M x - x)).IsInvertible ∧
    projJacobian M x = (fderiv ℝ ψloc 0).comp
      ((localHessianOp ψloc (Metric.nearestPointProj M x - x)).inverse.comp
        (fderiv ℝ ψloc 0).adjoint) := by
  let p := Metric.nearestPointProj M x; let T := tangentSubspace M p
  let E := EuclideanSpace ℝ (Fin d)
  have hpM := (nearestPointProj_mem_and_norm_eq_of_lt hM.1 hM.2.1.isClosed hx).1
  have hr1 : (1 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast (show 1 ≤ r by omega)
  have hψ_diff : DifferentiableAt ℝ ψloc 0 := hψ_cd.differentiableAt (by simp)
  have hrange_le : ∀ v : V, fderiv ℝ ψloc 0 v ∈ T := fun v ↦ by
    have h1 := fderiv_mem_tangentSubspace_of_mapsTo hM.2.2.1 hr1 hψ_diff hψ_mem (hψ0.symm ▸ hpM) v
    rwa [hψ0] at h1
  let L₀ : V →L[ℝ] T := T.orthogonalProjectionOnto.comp (fderiv ℝ ψloc 0)
  have hL₀_coe : ∀ v : V, (L₀ v : E) = fderiv ℝ ψloc 0 v := fun v ↦ by
    change (T.orthogonalProjectionOnto (fderiv ℝ ψloc 0 v) : E) = _
    rw [Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_eq_self_iff.mpr (hrange_le v)]
  have hL₀_inj : Injective L₀ := fun v₁ v₂ h ↦ hψ_inj (by rw [← hL₀_coe v₁, ← hL₀_coe v₂, h])
  let eL : V ≃L[ℝ] T := (LinearEquiv.ofBijective L₀.toLinearMap ⟨hL₀_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdim.trans
      (finrank_tangentSubspace_eq hM (by omega) hpM).symm)).mp hL₀_inj⟩).toContinuousLinearEquiv
  have hf_eq : fderiv ℝ ψloc 0 = T.subtypeL.comp (eL : V →L[ℝ] T) :=
    ContinuousLinearMap.ext fun v ↦ (hL₀_coe v).symm
  have hadj_eq : (fderiv ℝ ψloc 0).adjoint =
      (eL : V →L[ℝ] T).adjoint.comp T.orthogonalProjectionOnto := by
    rw [hf_eq, ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL T]
  let φ_loc : V → T := fun v ↦ mongeProj M p (ψloc v)
  have hφ_cd : ContDiffAt ℝ 2 φ_loc 0 :=
    (T.orthogonalProjectionOnto.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt.comp 0
      hψ_cd
  have hφ_fd : fderiv ℝ φ_loc 0 = (eL : V →L[ℝ] T) :=
    (T.orthogonalProjectionOnto.hasFDerivAt.comp 0 (hψ_diff.hasFDerivAt.sub_const p)).fderiv
  have hφ0 : φ_loc 0 = 0 := by dsimp [φ_loc]; rw [mongeProj_def, hψ0, sub_self, map_zero]
  have hψ_comp_ev : ψloc =ᶠ[𝓝 0] mongeChart M p ∘ φ_loc := by
    filter_upwards [hψ_mem, hψ_cd.continuousAt.tendsto.eventually
      (by rw [hψ0]; exact Metric.ball_mem_nhds p (mongeRadius_pos hM))] with v hvM hv_ball
    exact (mongeChart_mongeProj hM hr hpM ⟨hvM, hv_ball⟩).symm
  have hpx_N : p - x ∈ normalSubspace M p := by
    rw [show p - x = -(x - p) by abel]
    exact (normalSubspace M p).neg_mem (mem_normal_sub_nearestPointProj hM (by omega) x)
  have hpx_orth_loc : p - x ∈ (fderiv ℝ ψloc 0).rangeᗮ := fun _ ⟨v, hv⟩ ↦
    hv ▸ (mem_normalSubspace_iff.mp hpx_N) _ (hrange_le v)
  have hpx_orth_mc : p - x ∈ (fderiv ℝ (mongeChart M p) 0).rangeᗮ := fun _ ⟨v, hv⟩ ↦ by
    rw [fderiv_mongeChart_zero hM hr hpM] at hv
    exact hv ▸ (mem_normalSubspace_iff.mp hpx_N) _ v.2
  have hG_eq : localHessianOp ψloc (p - x) = (eL : V →L[ℝ] T).adjoint.comp
      ((sqDistHessianEquiv hM hr hx : T →L[ℝ] T).comp (eL : V →L[ℝ] T)) := by
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
    change _ = ⟪(eL : V →L[ℝ] T).adjoint (sqDistHessianEquiv hM hr hx (eL v)), w⟫
    rw [ContinuousLinearMap.adjoint_inner_left, sqDistHessianEquiv_apply, sqDistHessian_apply,
      inner_add_left]
    change ⟪localHessianOp ψloc (p - x) v, w⟫ =
      ⟪eL v, eL w⟫ + ⟪weingartenMap M p (p - x) (eL v), eL w⟫
    rw [inner_weingartenMap_apply hM hr hpM (p - x) (eL v) (eL w),
      ← TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hpx_orth_mc (eL v) (eL w)]
    have hsff1 : TauCeti.secondFundamentalForm ℝ ψloc 0 =
        TauCeti.secondFundamentalForm ℝ (mongeChart M p ∘ φ_loc) 0 := by
      ext1 a; ext1 b; simp only [TauCeti.secondFundamentalForm_apply, hψ_comp_ev.fderiv_eq,
        hψ_comp_ev.fderiv.fderiv_eq]
    have hsff2 : TauCeti.secondFundamentalForm ℝ (mongeChart M p ∘ φ_loc) 0 v w =
        TauCeti.secondFundamentalForm ℝ (mongeChart M p) 0 (eL v) (eL w) := by
      have h := (hφ0.symm ▸ mongeChart_cdAt0 hM hr hpM).secondFundamentalForm_comp hφ_cd
        (by rw [hφ_fd]; exact eL.surjective) v w
      rwa [hφ_fd, hφ0] at h
    rw [← hsff2, ← hsff1,
      TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hpx_orth_loc v w,
      inner_localHessianOp_apply, hf_eq, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, PiLp.inner_apply]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  let eAdj : T ≃L[ℝ] V := ContinuousLinearEquiv.equivOfInverse
    (eL : V →L[ℝ] T).adjoint (eL.symm : T →L[ℝ] V).adjoint
    (fun _ ↦ by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
        show (eL : V →L[ℝ] T).comp (eL.symm : T →L[ℝ] V) = ContinuousLinearMap.id ℝ T from by
          ext1 z; simp, ContinuousLinearMap.adjoint_id]; rfl)
    (fun _ ↦ by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
        show (eL.symm : T →L[ℝ] V).comp (eL : V →L[ℝ] T) = ContinuousLinearMap.id ℝ V from by
          ext1 z; simp, ContinuousLinearMap.adjoint_id]; rfl)
  let eG : V ≃L[ℝ] V := eL.trans ((sqDistHessianEquiv hM hr hx).trans eAdj)
  have heG_coe : (eG : V →L[ℝ] V) = localHessianOp ψloc (p - x) := hG_eq.symm
  refine ⟨⟨eG, heG_coe⟩, ?_⟩
  rw [← heG_coe, ContinuousLinearMap.inverse_equiv, projJacobian_eq_sqDistHessian_inv hM hr hx,
    hadj_eq, hf_eq]; ext1 u
  change T.subtypeL ((sqDistHessianEquiv hM hr hx).symm (T.orthogonalProjectionOnto u)) =
    T.subtypeL (eL (eL.symm ((sqDistHessianEquiv hM hr hx).symm
      (eAdj.symm (eAdj (T.orthogonalProjectionOnto u))))))
  rw [eAdj.symm_apply_apply, eL.apply_symm_apply]

/-- Operator-norm identity $\|P_0(x)\| = \|H_x^{-1}\|$ on $\mathcal{T}(\tau_{\mathcal{M}})$. -/
theorem norm_projJacobian_eq_norm_sqDistHessian_inv (hM : InManifoldClass k r τ M_bound M)
    (hr : 2 ≤ r) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    ‖projJacobian M x‖ = ‖((sqDistHessianEquiv hM hr hx).symm :
      tangentSubspace M (Metric.nearestPointProj M x) →L[ℝ]
        tangentSubspace M (Metric.nearestPointProj M x))‖ := by
  let T := tangentSubspace M (Metric.nearestPointProj M x)
  let Hinv : T →L[ℝ] T := (sqDistHessianEquiv hM hr hx).symm
  rw [projJacobian_eq_sqDistHessian_inv hM hr hx]
  refine le_antisymm (opNorm_subtype_comp_proj_le T Hinv)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
  have happ : (T.subtypeL.comp (Hinv.comp T.orthogonalProjectionOnto)) (v : _) =
      ((Hinv v : T) : EuclideanSpace ℝ (Fin d)) := by
    simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact (show ‖Hinv v‖ = ‖(T.subtypeL.comp (Hinv.comp T.orthogonalProjectionOnto)) (v : _)‖ by
    rw [happ]; rfl).trans_le (ContinuousLinearMap.le_opNorm _ _)

/-- Curvature-radius bound $\|P_0(x)\| \le \left(1 - \frac{\|\pi(x) - x\|}{\rho(\pi(x),
x - \pi(x))}\right)^{-1}$. -/
theorem norm_projJacobian_le_invCurvatureRadius (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    ‖projJacobian M x‖ ≤ (1 - ‖Metric.nearestPointProj M x - x‖ *
      invCurvatureRadius M (Metric.nearestPointProj M x) (x - Metric.nearestPointProj M x))⁻¹ := by
  rw [norm_projJacobian_eq_norm_sqDistHessian_inv hM hr hx]
  exact norm_sqDistHessianEquiv_symm_le_invCurvatureRadius hM hr hx

/-- Maximal-curvature and reach bounds $\|P_0(x)\| \le (1 - \|x - \pi(x)\|\kappa_{\mathcal{M}})^{-1}
\le (1 - \|x - \pi(x)\|\mathrm{invReach}(\mathcal{M}))^{-1}$. -/
theorem norm_projJacobian_le_maxCurvature_and_invReach (hM : InManifoldClass k r τ M_bound M)
    (hr : 2 ≤ r) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    ‖projJacobian M x‖ ≤ (1 - ‖x - Metric.nearestPointProj M x‖ * maxCurvature M)⁻¹ ∧
    (1 - ‖x - Metric.nearestPointProj M x‖ * maxCurvature M)⁻¹ ≤
      (1 - ‖x - Metric.nearestPointProj M x‖ * invReach M)⁻¹ := by
  let p := Metric.nearestPointProj M x
  have hinfo := nearestPointProj_mem_and_norm_eq_of_lt hM.1 hM.2.1.isClosed hx
  have h1 : invCurvatureRadius M p (x - p) ≤ maxCurvature M :=
    (invCurvatureRadius_le_dirCurvature M p (x - p)).trans
      (dirCurvature_le_maxCurvature hM hr hinfo.1 (mem_normal_sub_nearestPointProj hM (by omega) x))
  have h2 := maxCurvature_le_invReach hM hr
  have hα_pos : 0 < 1 - ‖x - p‖ * invReach M := sub_pos.mpr hinfo.2.2
  have hβ_pos : 0 < 1 - ‖x - p‖ * maxCurvature M := lt_of_lt_of_le hα_pos (by gcongr)
  refine ⟨(norm_projJacobian_le_invCurvatureRadius hM hr hx).trans ?_, inv_anti₀ hα_pos (by gcongr)⟩
  rw [norm_sub_rev p x]; exact inv_anti₀ hβ_pos (by gcongr)

/-- Exact spectral norm formula for $1 \le k$ and $x \ne \pi(x)$. -/
theorem norm_projJacobian_eq_eigenvalues_zero (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M)
    (hx_ne : x ≠ Metric.nearestPointProj M x)
    (hn : Module.finrank ℝ (tangentSubspace M (Metric.nearestPointProj M x)) = k) :
    ‖projJacobian M x‖ =
      (1 - ‖Metric.nearestPointProj M x - x‖ *
        (isSymmetric_weingartenMap hM hr
          (nearestPointProj_mem_and_norm_eq_of_lt hM.1 hM.2.1.isClosed hx).1
          (‖x - Metric.nearestPointProj M x‖⁻¹ •
            (x - Metric.nearestPointProj M x))).eigenvalues hn ⟨0, hk⟩)⁻¹ := by
  let p := Metric.nearestPointProj M x; let T := tangentSubspace M p; let u := x - p
  have hinfo := nearestPointProj_mem_and_norm_eq_of_lt hM.1 hM.2.1.isClosed hx
  have hS := isSymmetric_weingartenMap hM hr hinfo.1 (‖u‖⁻¹ • u)
  let b := hS.eigenvectorBasis hn; let μ := hS.eigenvalues hn
  have hH_eig : ∀ i : Fin k, sqDistHessian M x (b i) = (1 - ‖u‖ * μ i) • b i := fun i ↦ by
    rw [sqDistHessian_apply, (weingartenMap_sub_rev_eq M p x hx_ne).2, smul_apply]
    have hbi : (weingartenMap M p (‖u‖⁻¹ • u)) (b i) = μ i • b i := hS.apply_eigenvectorBasis hn i
    change b i + (-‖u‖) • ((weingartenMap M p (‖u‖⁻¹ • u)) (b i)) = _; rw [hbi, smul_smul]; module
  have hu1 : ‖‖u‖⁻¹ • u‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hx_ne)
  have hμ_le : ∀ i : Fin k, μ i ≤ invReach M := fun i ↦ (le_abs_self (μ i)).trans
    ((abs_eigenvalue_le_opNorm (hS.hasEigenvalue_eigenvalues hn i)).trans
      ((norm_weingartenMap_le hM hr hinfo.1 (‖u‖⁻¹ • u)).trans (by rw [hu1, one_mul])))
  have hden_pos : ∀ i : Fin k, 0 < 1 - ‖u‖ * μ i := fun i ↦
    lt_of_lt_of_le (sub_pos.mpr hinfo.2.2) (by gcongr; exact hμ_le i)
  have hden0_pos := hden_pos ⟨0, hk⟩
  rw [norm_projJacobian_eq_norm_sqDistHessian_inv hM hr hx, norm_sub_rev p x]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hden0_pos.le) fun w ↦ ?_
    set v := (sqDistHessianEquiv hM hr hx).symm w
    have hhv := (sqDistHessianEquiv hM hr hx).apply_symm_apply w
    rw [sqDistHessianEquiv_apply] at hhv
    have hrepr : ∀ i : Fin k, b.repr v i = (1 - ‖u‖ * μ i)⁻¹ * b.repr w i := fun i ↦ by
      have hsym : ⟪sqDistHessian M x (b i), v⟫ = ⟪b i, sqDistHessian M x v⟫ :=
        isSymmetric_sqDistHessian hM hr hx (b i) v
      have h1 : ⟪b i, sqDistHessian M x v⟫ = ⟪b i, w⟫ := congrArg (inner ℝ (b i)) hhv
      rw [← hsym, hH_eig i, real_inner_smul_left] at h1
      have hw_i : b.repr w i = (1 - ‖u‖ * μ i) * b.repr v i := by
        simpa [b.repr_apply_apply] using h1.symm
      rw [hw_i, ← mul_assoc, inv_mul_cancel₀ (hden_pos i).ne', one_mul]
    have hsq_repr : ∀ u : T, ‖u‖ ^ 2 = ∑ i : Fin k, (b.repr u i) ^ 2 := fun u ↦ by
      rw [← b.repr.norm_map u, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by change ‖b.repr u i‖ ^ 2 = _; simp
    have hsq : ‖v‖ ^ 2 ≤ ((1 - ‖u‖ * μ ⟨0, hk⟩)⁻¹ * ‖w‖) ^ 2 := by
      rw [hsq_repr v, mul_pow, hsq_repr w, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_; rw [hrepr i, mul_pow]
      have hinv_le : (1 - ‖u‖ * μ i)⁻¹ ≤ (1 - ‖u‖ * μ ⟨0, hk⟩)⁻¹ := inv_anti₀ hden0_pos
        (sub_le_sub_left (mul_le_mul_of_nonneg_left (hS.eigenvalues_antitone hn (Nat.zero_le i))
          (norm_nonneg u)) 1)
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith [inv_pos.mpr (hden_pos i), inv_pos.mpr hden0_pos]) hinv_le)
        (sq_nonneg _)
    change ‖v‖ ≤ (1 - ‖u‖ * μ ⟨0, hk⟩)⁻¹ * ‖w‖
    nlinarith [norm_nonneg v, mul_nonneg (inv_nonneg.mpr hden0_pos.le) (norm_nonneg w)]
  · have hb_norm : ‖b ⟨0, hk⟩‖ = 1 := b.orthonormal.1 ⟨0, hk⟩
    have hHinv0 : (sqDistHessianEquiv hM hr hx).symm (b ⟨0, hk⟩) =
        (1 - ‖u‖ * μ ⟨0, hk⟩)⁻¹ • b ⟨0, hk⟩ := by
      apply (sqDistHessianEquiv hM hr hx).injective
      rw [(sqDistHessianEquiv hM hr hx).apply_symm_apply, map_smul, sqDistHessianEquiv_apply,
        hH_eig ⟨0, hk⟩, smul_smul, inv_mul_cancel₀ hden0_pos.ne', one_smul]
    have hle := ((sqDistHessianEquiv hM hr hx).symm : T →L[ℝ] T).le_opNorm (b ⟨0, hk⟩)
    change ‖(sqDistHessianEquiv hM hr hx).symm (b ⟨0, hk⟩)‖ ≤ _ at hle
    rwa [hb_norm, mul_one, hHinv0, norm_smul, hb_norm, mul_one,
      Real.norm_of_nonneg (inv_nonneg.mpr hden0_pos.le)] at hle

/-- Lemma 10 norm equality for $1 \le k$ when $x = \pi(x)$ or $S_{\pi(x)}^{x-\pi(x)}$ has a
nonnegative eigenvalue. -/
theorem norm_projJacobian_eq (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M)
    (hnonneg : x = Metric.nearestPointProj M x ∨
      ∃ ν ≥ 0, Module.End.HasEigenvalue (weingartenMap M (Metric.nearestPointProj M x)
        (‖x - Metric.nearestPointProj M x‖⁻¹ • (x - Metric.nearestPointProj M x)) :
          Module.End ℝ (tangentSubspace M (Metric.nearestPointProj M x))) ν) :
    ‖projJacobian M x‖ = (1 - ‖Metric.nearestPointProj M x - x‖ *
      invCurvatureRadius M (Metric.nearestPointProj M x) (x - Metric.nearestPointProj M x))⁻¹ := by
  let p := Metric.nearestPointProj M x
  have hpM := (nearestPointProj_mem_and_norm_eq_of_lt hM.1 hM.2.1.isClosed hx).1
  have hn := finrank_tangentSubspace_eq hM (by omega) hpM
  rcases eq_or_ne x p with hxp | hx_ne
  · have hT_ne : tangentSubspace M p ≠ ⊥ := fun hbot ↦ by
      have hn' : Module.finrank ℝ (tangentSubspace M p) = k := hn
      rw [hbot, finrank_bot] at hn'; omega
    rw [hxp, projJacobian_of_mem hM hr hpM, tangentProj_def, Metric.nearestPointProj_of_mem hpM,
      Submodule.norm_starProjection _ hT_ne, sub_self, norm_zero, zero_mul, sub_zero, inv_one]
  obtain hxp | ⟨ν, hν0, hν⟩ := hnonneg
  · exact (hx_ne hxp).elim
  have hS := isSymmetric_weingartenMap hM hr hpM (‖x - p‖⁻¹ • (x - p))
  rw [norm_projJacobian_eq_eigenvalues_zero hM hr hk hx hx_ne hn]
  obtain ⟨i, rfl⟩ := hS.exists_eigenvalues_eq hn hν
  have hμ0 := le_trans hν0 (hS.eigenvalues_antitone hn (show (⟨0, hk⟩ : Fin k) ≤ i from
    Nat.zero_le _))
  have hle_eig : ∀ μ ∈ insert (0 : ℝ) {μ : ℝ | Module.End.HasEigenvalue (weingartenMap M p
      (‖x - p‖⁻¹ • (x - p)) : Module.End ℝ (tangentSubspace M p)) μ},
      μ ≤ hS.eigenvalues hn ⟨0, hk⟩ := by
    rintro μ (rfl | hμ); · exact hμ0
    obtain ⟨j, rfl⟩ := hS.exists_eigenvalues_eq hn hμ
    exact hS.eigenvalues_antitone hn (show (⟨0, hk⟩ : Fin k) ≤ j from Nat.zero_le _)
  have hs : invCurvatureRadius M p (x - p) = hS.eigenvalues hn ⟨0, hk⟩ := by
    rw [invCurvatureRadius_def]
    exact le_antisymm (csSup_le (insert_nonempty 0 _) hle_eig) (le_csSup ⟨_, hle_eig⟩
      (mem_insert_of_mem 0 (hS.hasEigenvalue_eigenvalues hn ⟨0, hk⟩)))
  change (1 - ‖p - x‖ * hS.eigenvalues hn ⟨0, hk⟩)⁻¹ =
    (1 - ‖p - x‖ * invCurvatureRadius M p (x - p))⁻¹; rw [hs]

/-- Uniform bound $\|H_x^{-1}\| \le (1 - \tau' \cdot \mathrm{invReach}(\mathcal{M}))^{-1}$ on
$\mathcal{T}(\tau')$. -/
theorem norm_sqDistHessianEquiv_symm_le_of_mem_tubularNhbd (hM : InManifoldClass k r τ M_bound M)
    (hr : 2 ≤ r) {τ' : ℝ} (hτ'_lt : ENNReal.ofReal τ' < Metric.federerReachEdist M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tubularNhbd M τ') :
    ‖((sqDistHessianEquiv hM hr
      (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ'_lt.le hx)).symm :
        tangentSubspace M (Metric.nearestPointProj M x) →L[ℝ]
          tangentSubspace M (Metric.nearestPointProj M x))‖ ≤ (1 - τ' * invReach M)⁻¹ := by
  have hx_tube := ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ'_lt.le hx
  have hdist_lt : ‖x - Metric.nearestPointProj M x‖ < τ' := (dist_eq_norm x _).symm ▸
    dist_nearestPointProj_lt_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ'_lt.le hx
  have hα_pos := sub_pos.mpr (mul_invReach_lt_one (le_trans (norm_nonneg _) hdist_lt.le) hτ'_lt)
  exact (norm_sqDistHessianEquiv_symm_le_invReach hM hr hx_tube).trans (inv_anti₀ hα_pos
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hdist_lt.le (invReach_nonneg M)) 1))

/-- Boundedness of $\sup_{x \in \mathcal{T}(\tau')} \|P_0(x)\|$ on $\mathcal{T}(\tau')$. -/
theorem bddAbove_norm_projJacobian_tubularNhbd (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {τ' : ℝ} (hτ'0 : 0 ≤ τ') (hτ'_lt : ENNReal.ofReal τ' < Metric.federerReachEdist M) :
    BddAbove ((fun x ↦ ‖projJacobian M x‖) '' tubularNhbd M τ') ∧
      sSup ((fun x ↦ ‖projJacobian M x‖) '' tubularNhbd M τ') ≤ (1 - τ' * invReach M)⁻¹ := by
  have hpt : ∀ x ∈ tubularNhbd M τ', ‖projJacobian M x‖ ≤ (1 - τ' * invReach M)⁻¹ := fun x hx ↦ by
    rw [norm_projJacobian_eq_norm_sqDistHessian_inv hM hr
      (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ'_lt.le hx)]
    exact norm_sqDistHessianEquiv_symm_le_of_mem_tubularNhbd hM hr hτ'_lt hx
  exact ⟨⟨(1 - τ' * invReach M)⁻¹, by rintro _ ⟨x, hx, rfl⟩; exact hpt x hx⟩,
    Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hpt x hx)
      (inv_nonneg.mpr (sub_pos.mpr (mul_invReach_lt_one hτ'0 hτ'_lt)).le)⟩

/-! ### 3. Second Derivative of $\mathrm{d}(x)$ and Lemma 11 ($P_0(\pi(x)) - P_0(x)$) -/

/-- Second derivative $\nabla^2\mathrm{d}(x) = I - P_0(x)$ on the open reach tube. -/
theorem hasFDerivAt_gradient_sqDist (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    HasFDerivAt (∇ (sqDist M))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - projJacobian M x) x := by
  obtain ⟨τ', _, hx_tub, hτ'_lt⟩ := exists_tubularNhbd_radius_of_ofReal_infDist_lt hM.1 hx
  have hev : ∇ (sqDist M) =ᶠ[𝓝 x] fun y ↦ y - Metric.nearestPointProj M y :=
    Filter.Eventually.mono ((isOpen_tubularNhbd M τ').mem_nhds hx_tub) fun y hy ↦
      gradient_sqDist hM.1 hM.2.1.isClosed hτ'_lt.le hy
  have hπ_diff : DifferentiableAt ℝ (Metric.nearestPointProj M) x :=
    (contDiffAt_nearestPointProj hM hr hx).differentiableAt
      (ENat.one_le_iff_ne_zero_withTop.mp (by exact_mod_cast (show 1 ≤ r - 1 by omega)))
  exact (((hasFDerivAt_id x).sub hπ_diff.hasFDerivAt).congr_of_eventuallyEq hev).congr_fderiv
    (by rw [projJacobian_def])

/-- Pointwise evaluation `fderiv ℝ (∇ (sqDist M)) x = id - projJacobian M x`. -/
theorem fderiv_gradient_sqDist (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    fderiv ℝ (∇ (sqDist M)) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - projJacobian M x :=
  (hasFDerivAt_gradient_sqDist hM hr hx).fderiv

/-- Bilinear Hessian evaluation `fderiv ℝ (fderiv ℝ (sqDist M)) x v w = ⟪v - P_0(x) v, w⟫`. -/
theorem fderiv_fderiv_sqDist_apply (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M)
    (v w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (sqDist M)) x v w = ⟪v - projJacobian M x v, w⟫ := by
  obtain ⟨τ', _, hx_tub, hτ'_lt⟩ := exists_tubularNhbd_radius_of_ofReal_infDist_lt hM.1 hx
  have hev : fderiv ℝ (sqDist M) =ᶠ[𝓝 x] fun y ↦ innerSL ℝ (∇ (sqDist M) y) := by
    filter_upwards [(isOpen_tubularNhbd M τ').mem_nhds hx_tub] with y hy
    rw [gradient_sqDist hM.1 hM.2.1.isClosed hτ'_lt.le hy]
    exact (hasFDerivAt_sqDist_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ'_lt.le hy).fderiv
  have hd := (innerSL ℝ).hasFDerivAt.comp x (hasFDerivAt_gradient_sqDist hM hr hx)
  rw [(hd.congr_of_eventuallyEq hev).fderiv]; rfl

/-- Lemma 11 (`lem:projectorDifferenceNorm`): difference bound between $P_0(\pi(x))$ and $P_0(x)$
for $x \in \mathcal{T}(\tau_{\mathcal{M}})$. -/
theorem norm_projJacobian_nearestPointProj_sub_le (hM : InManifoldClass k r τ M_bound M)
    (hr : 2 ≤ r) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    let p := Metric.nearestPointProj M x
    ‖projJacobian M p - projJacobian M x‖ ≤
      dirCurvature M p (x - p) * (1 - ‖p - x‖ * invCurvatureRadius M p (x - p))⁻¹ * ‖x - p‖ ∧
    dirCurvature M p (x - p) * (1 - ‖p - x‖ * invCurvatureRadius M p (x - p))⁻¹ * ‖x - p‖ ≤
      (‖x - p‖ * maxCurvature M) / (1 - ‖x - p‖ * maxCurvature M) ∧
    (‖x - p‖ * maxCurvature M) / (1 - ‖x - p‖ * maxCurvature M) ≤
      (‖x - p‖ * invReach M) / (1 - ‖x - p‖ * invReach M) := by
  intro p; let T := tangentSubspace M p
  let Hinv : T →L[ℝ] T := (sqDistHessianEquiv hM hr hx).symm
  have hinfo := nearestPointProj_mem_and_norm_eq_of_lt hM.1 hM.2.1.isClosed hx
  have hpM : p ∈ M := hinfo.1
  have hP0p : projJacobian M p = T.subtypeL.comp T.orthogonalProjectionOnto := by
    rw [projJacobian_of_mem hM hr hpM]; ext1 v
    simp [tangentProj_def, Submodule.coe_orthogonalProjectionOnto_apply]; rfl
  have hP0x : projJacobian M x = T.subtypeL.comp (Hinv.comp T.orthogonalProjectionOnto) :=
    projJacobian_eq_sqDistHessian_inv hM hr hx
  have hdiff_op : projJacobian M p - projJacobian M x =
      T.subtypeL.comp ((ContinuousLinearMap.id ℝ T - Hinv).comp T.orthogonalProjectionOnto) := by
    ext1 v; simp [hP0p, hP0x]
  have hid_sub : ContinuousLinearMap.id ℝ T - Hinv = Hinv.comp (weingartenMap M p (p - x)) := by
    ext1 v; apply (sqDistHessianEquiv hM hr hx).injective
    rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_sub]
    dsimp only [Hinv]
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      sqDistHessianEquiv_apply, sqDistHessian_apply, add_sub_cancel_left]; rfl
  have hW_norm : ‖weingartenMap M p (p - x)‖ = dirCurvature M p (x - p) * ‖x - p‖ := by
    rcases eq_or_ne x p with hxp | hxp_ne
    · rw [hxp, sub_self, weingartenMap_zero, norm_zero, dirCurvature_zero, zero_mul]
    · rw [(weingartenMap_sub_rev_eq M p x hxp_ne).2, norm_smul, norm_neg,
        Real.norm_of_nonneg (norm_nonneg _), ← dirCurvature_def, mul_comm]
  have hineq1 : ‖projJacobian M p - projJacobian M x‖ ≤
      dirCurvature M p (x - p) * (1 - ‖p - x‖ * invCurvatureRadius M p (x - p))⁻¹ * ‖x - p‖ := by
    refine (hdiff_op ▸ opNorm_subtype_comp_proj_le T _).trans ?_
    rw [hid_sub]
    refine (ContinuousLinearMap.opNorm_comp_le Hinv (weingartenMap M p (p - x))).trans ?_
    rw [hW_norm]
    exact (mul_le_mul_of_nonneg_right (norm_sqDistHessianEquiv_symm_le_invCurvatureRadius hM hr hx)
      (mul_nonneg (dirCurvature_nonneg M p (x - p)) (norm_nonneg _))).trans_eq (by ring)
  have hxp_N : x - p ∈ normalSubspace M p := mem_normal_sub_nearestPointProj hM (by omega) x
  have hrho_le_dir := invCurvatureRadius_le_dirCurvature M p (x - p)
  have hdir_le_max := dirCurvature_le_maxCurvature hM hr hpM hxp_N
  have hmax_le_reach := maxCurvature_le_invReach hM hr
  have hden_reach : 0 < 1 - ‖x - p‖ * invReach M := sub_pos.mpr hinfo.2.2
  have hden_max : 0 < 1 - ‖x - p‖ * maxCurvature M := lt_of_lt_of_le hden_reach
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hmax_le_reach (norm_nonneg _)) 1)
  have hden_rho : 0 < 1 - ‖p - x‖ * invCurvatureRadius M p (x - p) := by
    rw [norm_sub_rev p x]
    exact lt_of_lt_of_le hden_max (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (hrho_le_dir.trans hdir_le_max) (norm_nonneg _)) 1)
  have hinv1 : (1 - ‖p - x‖ * invCurvatureRadius M p (x - p))⁻¹ ≤
      (1 - ‖x - p‖ * maxCurvature M)⁻¹ := by
    refine inv_anti₀ hden_max ?_; rw [norm_sub_rev p x]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hrho_le_dir.trans hdir_le_max)
      (norm_nonneg _)) 1
  have hineq2 : dirCurvature M p (x - p) * (1 - ‖p - x‖ * invCurvatureRadius M p (x - p))⁻¹ *
        ‖x - p‖ ≤ (‖x - p‖ * maxCurvature M) / (1 - ‖x - p‖ * maxCurvature M) := by
    rw [div_eq_mul_inv]
    calc dirCurvature M p (x - p) * (1 - ‖p - x‖ * invCurvatureRadius M p (x - p))⁻¹ * ‖x - p‖
        = (‖x - p‖ * dirCurvature M p (x - p)) *
            (1 - ‖p - x‖ * invCurvatureRadius M p (x - p))⁻¹ := by ring
      _ ≤ (‖x - p‖ * maxCurvature M) * (1 - ‖x - p‖ * maxCurvature M)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdir_le_max (norm_nonneg _)) hinv1
            (inv_nonneg.mpr hden_rho.le) (mul_nonneg (norm_nonneg _) (maxCurvature_nonneg M))
  have hineq3 : (‖x - p‖ * maxCurvature M) / (1 - ‖x - p‖ * maxCurvature M) ≤
      (‖x - p‖ * invReach M) / (1 - ‖x - p‖ * invReach M) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hmax_le_reach (norm_nonneg _))
      (inv_anti₀ hden_reach (sub_le_sub_left (mul_le_mul_of_nonneg_left hmax_le_reach
        (norm_nonneg _)) 1))
      (inv_nonneg.mpr hden_max.le) (mul_nonneg (norm_nonneg _) (invReach_nonneg M))
  exact ⟨hineq1, hineq2, hineq3⟩

/-- Uniform tubular Lemma 11 bound: for $x \in \mathcal{T}(\tau')$ with
$\mathrm{ofReal}(\tau') < \mathrm{reach}_{\mathrm{e}}(\mathcal{M})$,
$\|P_0(\pi(x)) - P_0(x)\| \le \frac{\tau' \cdot \mathrm{invReach}(\mathcal{M})}{1 - \tau' \cdot
\mathrm{invReach}(\mathcal{M})}$. -/
theorem norm_projJacobian_nearestPointProj_sub_le_of_mem_tubularNhbd
    (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r) {τ' : ℝ}
    (hτ'_lt : ENNReal.ofReal τ' < Metric.federerReachEdist M) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ tubularNhbd M τ') :
    ‖projJacobian M (Metric.nearestPointProj M x) - projJacobian M x‖ ≤
      (τ' * invReach M) / (1 - τ' * invReach M) := by
  have hx_tube := ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ'_lt.le hx
  obtain ⟨h1, h2, h3⟩ := norm_projJacobian_nearestPointProj_sub_le hM hr hx_tube
  have hxp_lt : ‖x - Metric.nearestPointProj M x‖ < τ' := (dist_eq_norm x _).symm ▸
    dist_nearestPointProj_lt_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ'_lt.le hx
  have hτ'_pos : 0 < τ' := (norm_nonneg _).trans_lt hxp_lt
  have hden_τ' : 0 < 1 - τ' * invReach M := sub_pos.mpr (mul_invReach_lt_one hτ'_pos.le hτ'_lt)
  have hden_x : 0 < 1 - ‖x - Metric.nearestPointProj M x‖ * invReach M := lt_of_lt_of_le hden_τ'
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hxp_lt.le (invReach_nonneg M)) 1)
  refine (h1.trans (h2.trans h3)).trans ?_; rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hxp_lt.le (invReach_nonneg M))
    (inv_anti₀ hden_τ' (sub_le_sub_left (mul_le_mul_of_nonneg_right hxp_lt.le (invReach_nonneg M))
      1)) (inv_nonneg.mpr hden_x.le) (mul_nonneg hτ'_pos.le (invReach_nonneg M))

end

end Papers.arxiv_2509_23357
