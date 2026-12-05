module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, Rolf Clackdoyle, Laurent
   Desbat, "Determination of Range Conditions for General Projection Pair Operators",
   arXiv:2510.07480 (v1), https://arxiv.org/abs/2510.07480, DOI:
   https://doi.org/10.1088/1361-6420/ae4c03. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07480.ClassicalParallel
public import Papers.arxiv_2510_07480.FanbeamHalfPlane

/-!
# Single Fanbeam and Exponential Fanbeam Projection Operators (`arxiv-2510.07480`)

Conventional planar fanbeam (`fanbeamSingleProj`) and exponential fanbeam (`expFanbeamSingleProj`)
integral transforms realized as `SingleProjectionOperator Ω` on open bounded connected domains
$\Omega \subset \mathbb{R}^2$ with $\overline{\Omega} \subseteq M_{\theta_0}(\lambda)$
(`\label{Assumption_Fanbeam_geometry}`, `\label{equ_fanbeam_determinante_general}`), together with
the right half-annulus benchmark `rightHalfAnnulusOpens` (`\label{def_projection_curves}`),
formalized under standard Lean axioms inside `namespace Papers.arxiv_2510_07480`.
-/

public section

namespace Papers.arxiv_2510_07480

open MeasureTheory InnerProductSpace TopologicalSpace Set
open scoped Topology Distributions

/-! ### 1. Single Fanbeam and Exponential Fanbeam Projection Operators -/

section FanbeamOperators
/-- Planar Jacobian determinant $\det(d\gamma_\lambda^{\mathrm{fan}} / d(r, t))(r, t) = -t$. -/
@[simp, grind =] theorem planarJacDet_fanbeamCurve (lam : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    planarJacDet (fanbeamCurve lam) p = -p.2 := by
  let L := (p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (perpUnit2 (unitCircleMap p.1).1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (unitCircleMap p.1).1
  have hL : HasFDerivAt (fanbeamCurve lam) L p := hasFDerivAt_fanbeamCurve lam p
  have h10 : L (1, 0) = p.2 • perpUnit2 (unitCircleMap p.1).1 := by simp [L]
  have h01 : L (0, 1) = (unitCircleMap p.1).1 := by simp [L]
  rw [planarJacDet_eq_of_hasFDerivAt hL, h10, h01]
  change (p.2 • perpUnit2 (unitCircleMap p.1).1).ofLp 0 * (unitCircleMap p.1).1.ofLp 1 -
      (unitCircleMap p.1).1.ofLp 0 * (p.2 • perpUnit2 (unitCircleMap p.1).1).ofLp 1 = -p.2
  simp only [PiLp.smul_apply, smul_eq_mul, perpUnit2_ofLp_zero, perpUnit2_ofLp_one,
    unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one]
  linear_combination -p.2 * Real.cos_sq_add_sin_sq p.1
/-- For $p_2 \ge 0$, $|\det(d\gamma_\lambda^{\mathrm{fan}} / d(r, t))(p)| = p_2$. -/
theorem abs_planarJacDet_fanbeamCurve_of_nonneg (lam : EuclideanSpace ℝ (Fin 2)) {p : ℝ × ℝ}
    (hp : 0 ≤ p.2) : |planarJacDet (fanbeamCurve lam) p| = p.2 := by
  rw [planarJacDet_fanbeamCurve, abs_neg, abs_of_nonneg hp]
/-- At `fanbeamInvCurve θ₀ lam x`, $|\det(d\gamma_\lambda^{\mathrm{fan}} / d(r, t))| = \|x -
\lambda\|$. -/
@[grind =] theorem abs_planarJacDet_fanbeamCurve_symm (θ₀ : ℝ)
    (lam x : EuclideanSpace ℝ (Fin 2)) :
    |planarJacDet (fanbeamCurve lam) (fanbeamInvCurve θ₀ lam x)| = ‖x - lam‖ := by simp
/-- Every $x \in M_{\theta_0}(\lambda)$ satisfies $\|x - \lambda\| > 0$. -/
theorem norm_sub_pos_of_mem_fanbeamSlitPlane {θ₀ : ℝ} {lam x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ fanbeamSlitPlane θ₀ lam) : 0 < ‖x - lam‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (mem_fanbeamSlitPlane_iff.mp hx).1)
/-- On `fanbeamSlitPlane θ₀ lam`, `planarInvJacDet (fanbeamPartialHomeomorph θ₀ lam).symm x =
-\|x - \lambda\|⁻¹`. -/
theorem planarInvJacDet_fanbeamPartialHomeomorph_symm {θ₀ : ℝ}
    {lam x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ fanbeamSlitPlane θ₀ lam) :
    planarInvJacDet (fanbeamPartialHomeomorph θ₀ lam).symm x = -(‖x - lam‖)⁻¹ := by
  have heq_to : (fanbeamPartialHomeomorph θ₀ lam : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
      fanbeamCurve lam := funext (fanbeamPartialHomeomorph_apply θ₀ lam)
  have heq_inv : ((fanbeamPartialHomeomorph θ₀ lam).symm : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) =
      fanbeamInvCurve θ₀ lam := funext (fanbeamPartialHomeomorph_symm_apply θ₀ lam)
  rw [planarInvJacDet_symm_eq_inv (fanbeamPartialHomeomorph θ₀ lam)
    (by rwa [fanbeamPartialHomeomorph_target])
    (by rw [heq_to]; exact (hasFDerivAt_fanbeamCurve lam _).differentiableAt)
    (by rw [heq_inv]; exact ((contDiffOn_fanbeamInvCurve θ₀ lam x hx).differentiableWithinAt
      (by simp)).differentiableAt ((isOpen_fanbeamSlitPlane θ₀ lam).mem_nhds hx)),
    heq_to, heq_inv, planarJacDet_fanbeamCurve, fanbeamInvCurve_apply, inv_neg]
/-- On `fanbeamSlitPlane θ₀ lam`, `|planarInvJacDet (fanbeamPartialHomeomorph θ₀ lam).symm x| =
\|x - \lambda\|⁻¹`. -/
theorem abs_planarInvJacDet_fanbeamPartialHomeomorph_symm {θ₀ : ℝ}
    {lam x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ fanbeamSlitPlane θ₀ lam) :
    |planarInvJacDet (fanbeamPartialHomeomorph θ₀ lam).symm x| = ‖x - lam‖⁻¹ := by
  rw [planarInvJacDet_fanbeamPartialHomeomorph_symm hx, abs_neg,
    abs_of_pos (inv_pos.mpr (norm_sub_pos_of_mem_fanbeamSlitPlane hx))]
/-- Positive uniform bounds $0 < c \le \|x - \lambda\| \le C$ on $\overline{\Omega} \subseteq
M_{\theta_0}(\lambda)$. -/
theorem exists_norm_sub_bounds_of_closure_subset_fanbeamSlitPlane
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {θ₀ : ℝ} {lam : EuclideanSpace ℝ (Fin 2)}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fanbeamSlitPlane θ₀ lam) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖x - lam‖ ∈ Set.Icc c C := by
  have hK_ne : (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    hconn.nonempty.mono subset_closure
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - lam‖)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (continuous_id.sub continuous_const).norm.continuousOn
  obtain ⟨x₁, hx₁K, hx₁_min⟩ := hbdd.isCompact_closure.exists_isMinOn hK_ne hcont
  obtain ⟨x₂, hx₂K, hx₂_max⟩ := hbdd.isCompact_closure.exists_isMaxOn hK_ne hcont
  exact ⟨‖x₁ - lam‖, ‖x₂ - lam‖, norm_sub_pos_of_mem_fanbeamSlitPlane (hsub hx₁K),
    hx₁_min hx₂K, fun x hxK ↦ ⟨hx₁_min hxK, hx₂_max hxK⟩⟩
/-- Restriction of `fanbeamPartialHomeomorph θ₀ lam` onto $\Omega$ when $\overline{\Omega}
\subseteq M_{\theta_0}(\lambda)$. -/
noncomputable def fanbeamDomainChart (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ₀ : ℝ)
    (lam : EuclideanSpace ℝ (Fin 2))
    (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fanbeamSlitPlane θ₀ lam) :
    OpenPartialHomeomorph (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2)) where
  toFun := fanbeamCurve lam
  invFun := fanbeamInvCurve θ₀ lam
  source := (Set.Ioo θ₀ (θ₀ + 2 * Real.pi) ×ˢ Set.Ioi (0 : ℝ)) ∩
    fanbeamCurve lam ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  target := (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  map_source' _ hp := hp.2
  map_target' x hx := by
    have hm := (fanbeamPartialHomeomorph θ₀ lam).map_target
      (by rw [fanbeamPartialHomeomorph_target]; exact hsub (subset_closure hx))
    rw [fanbeamPartialHomeomorph_symm_apply, fanbeamPartialHomeomorph_source] at hm
    exact ⟨hm, by rwa [mem_preimage, rightInvOn_fanbeamCurve θ₀ lam (hsub (subset_closure hx))]⟩
  left_inv' _ hp := leftInvOn_fanbeamCurve θ₀ lam hp.1
  right_inv' _ hx := rightInvOn_fanbeamCurve θ₀ lam (hsub (subset_closure hx))
  open_source := (isOpen_Ioo.prod isOpen_Ioi).inter
    (Ω.isOpen.preimage (contDiff_fanbeamCurve lam).continuous)
  open_target := Ω.isOpen
  continuousOn_toFun := (contDiff_fanbeamCurve lam).continuous.continuousOn
  continuousOn_invFun :=
    (contDiffOn_fanbeamInvCurve θ₀ lam).continuousOn.mono (subset_closure.trans hsub)
lemma fanbeamDomainChart_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ₀ : ℝ)
    (lam : EuclideanSpace ℝ (Fin 2))
    (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fanbeamSlitPlane θ₀ lam) :
    (fanbeamDomainChart Ω θ₀ lam hsub : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) = fanbeamCurve lam ∧
      ((fanbeamDomainChart Ω θ₀ lam hsub).symm : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) =
        fanbeamInvCurve θ₀ lam ∧
      (fanbeamDomainChart Ω θ₀ lam hsub).source =
        (Set.Ioo θ₀ (θ₀ + 2 * Real.pi) ×ˢ Set.Ioi (0 : ℝ)) ∩
          fanbeamCurve lam ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (fanbeamDomainChart Ω θ₀ lam hsub).target = (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  unfold fanbeamDomainChart; exact ⟨rfl, rfl, rfl, rfl⟩
section FanbeamDomainChartAPI
variable (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ₀ : ℝ) (lam : EuclideanSpace ℝ (Fin 2))
  (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fanbeamSlitPlane θ₀ lam)
@[simp, grind =] theorem fanbeamDomainChart_apply (p : ℝ × ℝ) :
    fanbeamDomainChart Ω θ₀ lam hsub p = fanbeamCurve lam p :=
  congrFun (fanbeamDomainChart_def Ω θ₀ lam hsub).1 p
@[simp, grind =] theorem fanbeamDomainChart_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (fanbeamDomainChart Ω θ₀ lam hsub).symm x = fanbeamInvCurve θ₀ lam x :=
  congrFun (fanbeamDomainChart_def Ω θ₀ lam hsub).2.1 x
@[simp, grind =] theorem fanbeamDomainChart_source : (fanbeamDomainChart Ω θ₀ lam hsub).source =
    (Set.Ioo θ₀ (θ₀ + 2 * Real.pi) ×ˢ Set.Ioi (0 : ℝ)) ∩
      fanbeamCurve lam ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
  (fanbeamDomainChart_def Ω θ₀ lam hsub).2.2.1
@[simp, grind =] theorem fanbeamDomainChart_target : (fanbeamDomainChart Ω θ₀ lam hsub).target =
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) := (fanbeamDomainChart_def Ω θ₀ lam hsub).2.2.2
/-- `(fanbeamDomainChart Ω θ₀ lam hsub).source` equals `fanbeamInvCurve θ₀ lam '' Ω`. -/
theorem fanbeamDomainChart_source_eq_image : (fanbeamDomainChart Ω θ₀ lam hsub).source =
    fanbeamInvCurve θ₀ lam '' (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [← (fanbeamDomainChart Ω θ₀ lam hsub).symm_image_target_eq_source, fanbeamDomainChart_target]
  ext p; simp [fanbeamDomainChart_symm_apply]
end FanbeamDomainChartAPI
private lemma mem_Icc_of_mem_fanbeamDomainChart_source
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {θ₀ : ℝ} {lam : EuclideanSpace ℝ (Fin 2)}
    {hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fanbeamSlitPlane θ₀ lam}
    {c C : ℝ} (hbds : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖x - lam‖ ∈ Set.Icc c C)
    {p : ℝ × ℝ} (hp : p ∈ (fanbeamDomainChart Ω θ₀ lam hsub).source) :
    p.2 ∈ Set.Icc c C := by
  rw [fanbeamDomainChart_source] at hp
  have hp_eq : p = fanbeamInvCurve θ₀ lam (fanbeamCurve lam p) :=
    (leftInvOn_fanbeamCurve θ₀ lam hp.1).symm
  rw [hp_eq, fanbeamInvCurve_apply]; exact hbds (fanbeamCurve lam p) (subset_closure hp.2)
/-- Exponential fanbeam single projection operator $\mathcal{E}_{\lambda, \omega}$ on $\Omega$ with
$\overline{\Omega} \subseteq M_{\theta_0}(\lambda)$, for any $\omega \in \mathbb{R}$. -/
noncomputable def expFanbeamSingleProj (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ₀ : ℝ)
    (lam : EuclideanSpace ℝ (Fin 2)) (ω : ℝ)
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fanbeamSlitPlane θ₀ lam) :
    SingleProjectionOperator Ω where
  curve := fanbeamDomainChart Ω θ₀ lam hsub
  weight p := Real.exp (ω * p.2)
  target_eq := fanbeamDomainChart_target Ω θ₀ lam hsub
  domain_isBounded := hbdd
  domain_isConnected := hconn
  source_isBounded := by
    rw [fanbeamDomainChart_source_eq_image]
    exact (hbdd.isCompact_closure.image_of_continuousOn
      ((contDiffOn_fanbeamInvCurve θ₀ lam).continuousOn.mono hsub)).isBounded.subset
      (image_mono subset_closure)
  contDiffOn_toFun := by
    rw [(fanbeamDomainChart_def Ω θ₀ lam hsub).1]
    exact ((contDiff_fanbeamCurve lam).of_le le_top).contDiffOn
  contDiffOn_invFun := by
    rw [(fanbeamDomainChart_def Ω θ₀ lam hsub).2.1]
    exact ((contDiffOn_fanbeamInvCurve θ₀ lam).of_le le_top).mono (subset_closure.trans hsub)
  jacDet_bdd := by
    obtain ⟨c, C, hc, hcC, hbds⟩ :=
      exists_norm_sub_bounds_of_closure_subset_fanbeamSlitPlane hbdd hconn hsub
    refine ⟨C, lt_of_lt_of_le hc hcC, fun p hp ↦ ?_⟩
    have hp2 := mem_Icc_of_mem_fanbeamDomainChart_source hbds hp
    rw [(fanbeamDomainChart_def Ω θ₀ lam hsub).1,
      abs_planarJacDet_fanbeamCurve_of_nonneg lam (lt_of_lt_of_le hc hp2.1).le]; exact hp2.2
  invJacDet_bdd := by
    obtain ⟨c, _, hc, _, hbds⟩ :=
      exists_norm_sub_bounds_of_closure_subset_fanbeamSlitPlane hbdd hconn hsub
    refine ⟨c⁻¹, inv_pos.mpr hc, fun x hx ↦ ?_⟩
    rw [show ((fanbeamDomainChart Ω θ₀ lam hsub).symm : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) =
      (fanbeamPartialHomeomorph θ₀ lam).symm from
        funext fun y ↦ by rw [fanbeamDomainChart_symm_apply, fanbeamPartialHomeomorph_symm_apply],
      abs_planarInvJacDet_fanbeamPartialHomeomorph_symm (hsub (subset_closure hx))]
    exact inv_anti₀ hc (hbds x (subset_closure hx)).1
  weight_measurable := ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).comp
    continuous_subtype_val).measurable
  weight_bounds := by
    obtain ⟨c, C, _, _, hbds⟩ :=
      exists_norm_sub_bounds_of_closure_subset_fanbeamSlitPlane hbdd hconn hsub
    let a := min (ω * c) (ω * C); let b := max (ω * c) (ω * C)
    refine ⟨Real.exp a / 2, Real.exp b + 1, half_pos (Real.exp_pos a),
      by linarith [Real.exp_le_exp.mpr (min_le_max : a ≤ b), half_lt_self (Real.exp_pos a)],
      fun p hp ↦ ?_⟩
    have hp2 := mem_Icc_of_mem_fanbeamDomainChart_source hbds hp
    have hω_bds : a ≤ ω * p.2 ∧ ω * p.2 ≤ b := by
      rcases le_total 0 ω with hω | hω
      · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hp2.1 hω),
          (mul_le_mul_of_nonneg_left hp2.2 hω).trans (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hp2.2 hω),
          (mul_le_mul_of_nonpos_left hp2.1 hω).trans (le_max_left _ _)⟩
    exact ⟨(half_lt_self (Real.exp_pos a)).le.trans (Real.exp_le_exp.mpr hω_bds.1),
      (Real.exp_le_exp.mpr hω_bds.2).trans (by linarith)⟩
section ExpFanbeamSingleProjAPI
variable (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ₀ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) (ω : ℝ)
  (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
  (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
  (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fanbeamSlitPlane θ₀ lam)
lemma expFanbeamSingleProj_def :
    (expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub).curve = fanbeamDomainChart Ω θ₀ lam hsub ∧
      (expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub).weight =
        fun p : ℝ × ℝ ↦ Real.exp (ω * p.2) := by
  unfold expFanbeamSingleProj; exact ⟨rfl, rfl⟩
@[simp, grind =] theorem expFanbeamSingleProj_curve :
    (expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub).curve =
      fanbeamDomainChart Ω θ₀ lam hsub := (expFanbeamSingleProj_def Ω θ₀ lam ω hbdd hconn hsub).1
@[simp, grind =] theorem expFanbeamSingleProj_weight (p : ℝ × ℝ) :
    (expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub).weight p = Real.exp (ω * p.2) :=
  congrFun (expFanbeamSingleProj_def Ω θ₀ lam ω hbdd hconn hsub).2 p
@[grind =] theorem expFanbeamSingleProj_spatialWeight (x : EuclideanSpace ℝ (Fin 2)) :
    (expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub).spatialWeight x =
      Real.exp (ω * ‖x - lam‖) := by simp
@[grind =] theorem expFanbeamSingleProj_rayInv (x : EuclideanSpace ℝ (Fin 2)) :
    (expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub).rayInv x = shiftedArg θ₀ (x - lam) := by simp
@[grind =] theorem expFanbeamSingleProj_paramInv (x : EuclideanSpace ℝ (Fin 2)) :
    (expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub).paramInv x = ‖x - lam‖ := by simp
@[simp, grind =] theorem expFanbeamSingleProj_rayDomain :
    (expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub).rayDomain =
      (fun x ↦ shiftedArg θ₀ (x - lam)) '' (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [← (expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub).image_rayInv_eq_rayDomain]; ext r; simp
@[grind =] theorem mem_expFanbeamSingleProj_raySlice_iff {r t : ℝ} :
    t ∈ (expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub).raySlice r ↔
      (r ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) ∧ 0 < t) ∧
        lam + t • (unitCircleMap r).1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by simp
/-- Closure inclusion $\overline{R} \subseteq (\theta_0, \theta_0 + 2\pi)$ for
`expFanbeamSingleProj`. -/
theorem closure_expFanbeamSingleProj_rayDomain_subset_Ioo :
    closure (expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub).rayDomain ⊆
      Set.Ioo θ₀ (θ₀ + 2 * Real.pi) := by
  have hK : IsCompact ((fun x ↦ shiftedArg θ₀ (x - lam)) ''
      closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    hbdd.isCompact_closure.image_of_continuousOn
      ((contDiffOn_shiftedArg_sub θ₀ lam).continuousOn.mono hsub)
  refine (expFanbeamSingleProj_rayDomain Ω θ₀ lam ω hbdd hconn hsub ▸
    closure_minimal (image_mono subset_closure) hK.isClosed).trans ?_
  rintro _ ⟨x, hx, rfl⟩; exact (mem_fanbeamSlitPlane_iff_mem_Ioo.mp (hsub hx)).2
/-- The ray domain of `expFanbeamSingleProj` is contained in $(\theta_0, \theta_0 + 2\pi)$. -/
theorem expFanbeamSingleProj_rayDomain_subset_Ioo :
    (expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub).rayDomain ⊆ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) :=
  subset_closure.trans (closure_expFanbeamSingleProj_rayDomain_subset_Ioo ..)
/-- On $\Omega$, `planarInvJacDet` of `expFanbeamSingleProj` is $-\|x - \lambda\|^{-1}$. -/
theorem planarInvJacDet_expFanbeamSingleProj_symm {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    planarInvJacDet (expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub).curve.symm x =
      -(‖x - lam‖)⁻¹ := by
  rw [show ((expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub).curve.symm :
      EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) = (fanbeamPartialHomeomorph θ₀ lam).symm from
    funext fun y ↦ by simp [fanbeamDomainChart_symm_apply, fanbeamPartialHomeomorph_symm_apply]]
  exact planarInvJacDet_fanbeamPartialHomeomorph_symm (hsub (subset_closure hx))
/-- On $\Omega$, `|planarInvJacDet|` of `expFanbeamSingleProj` is $\|x - \lambda\|^{-1}$. -/
theorem abs_planarInvJacDet_expFanbeamSingleProj_symm {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    |planarInvJacDet (expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub).curve.symm x| =
      ‖x - lam‖⁻¹ := by
  rw [planarInvJacDet_expFanbeamSingleProj_symm Ω θ₀ lam ω hbdd hconn hsub hx, abs_neg,
    abs_of_pos (inv_pos.mpr (norm_sub_pos_of_mem_fanbeamSlitPlane (hsub (subset_closure hx))))]
/-- Integral agreement of `expFanbeamSingleProj` with `expFanbeamTransform` on
$(\theta_0, \theta_0 + 2\pi)$. -/
theorem expFanbeamSingleProj_eval_eq_of_mem_Ioo (f : 𝓓(Ω, ℝ)) {r : ℝ}
    (hr : r ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi)) :
    (expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub).eval f r = expFanbeamTransform lam ω f r := by
  let P := expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub
  rw [SingleProjectionOperator.eval_apply, expFanbeamTransform_apply]
  simp only [expFanbeamSingleProj_curve, fanbeamDomainChart_apply, fanbeamCurve_apply,
    expFanbeamSingleProj_weight]
  rw [← integral_indicator (P.isOpen_raySlice r).measurableSet,
    ← integral_indicator measurableSet_Ioi]
  refine congrArg (fun fn : ℝ → ℝ ↦ ∫ t : ℝ, fn t) (funext fun t ↦ ?_)
  by_cases ht : t ∈ P.raySlice r
  · rw [indicator_of_mem ht, indicator_of_mem
      (((mem_expFanbeamSingleProj_raySlice_iff Ω θ₀ lam ω hbdd hconn hsub).mp ht).1.2)]
  · rw [indicator_of_notMem ht]; by_cases ht0 : t ∈ Set.Ioi (0 : ℝ)
    · rw [indicator_of_mem ht0]
      have hf0 : f (lam + t • (unitCircleMap r).1) = 0 := f.zero_on_compl fun hΩ ↦
        ht ((mem_expFanbeamSingleProj_raySlice_iff Ω θ₀ lam ω hbdd hconn hsub).mpr ⟨⟨hr, ht0⟩, hΩ⟩)
      rw [hf0, zero_mul]
    · rw [indicator_of_notMem ht0]
/-- On `rayDomain`, evaluating `expFanbeamSingleProj` agrees with `expFanbeamTransform`. -/
theorem expFanbeamSingleProj_eval_eq_of_mem_rayDomain (f : 𝓓(Ω, ℝ)) {r : ℝ}
    (hr : r ∈ (expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub).rayDomain) :
    (expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub).eval f r = expFanbeamTransform lam ω f r :=
  expFanbeamSingleProj_eval_eq_of_mem_Ioo Ω θ₀ lam ω hbdd hconn hsub f
    (expFanbeamSingleProj_rayDomain_subset_Ioo Ω θ₀ lam ω hbdd hconn hsub hr)
end ExpFanbeamSingleProjAPI
/-- Conventional fanbeam single projection operator $\mathcal{F}_\lambda$ on $\Omega$, defined as
`expFanbeamSingleProj` at $\omega = 0$ so `.curve` and `.rayDomain` coincide. -/
noncomputable def fanbeamSingleProj (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ₀ : ℝ)
    (lam : EuclideanSpace ℝ (Fin 2))
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fanbeamSlitPlane θ₀ lam) :
    SingleProjectionOperator Ω := expFanbeamSingleProj Ω θ₀ lam 0 hbdd hconn hsub
section FanbeamSingleProjAPI
variable (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ₀ : ℝ) (lam : EuclideanSpace ℝ (Fin 2))
  (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
  (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
  (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fanbeamSlitPlane θ₀ lam)
lemma fanbeamSingleProj_def : fanbeamSingleProj Ω θ₀ lam hbdd hconn hsub =
    expFanbeamSingleProj Ω θ₀ lam 0 hbdd hconn hsub := by unfold fanbeamSingleProj; rfl
@[simp, grind =] theorem fanbeamSingleProj_curve :
    (fanbeamSingleProj Ω θ₀ lam hbdd hconn hsub).curve = fanbeamDomainChart Ω θ₀ lam hsub :=
  fanbeamSingleProj_def Ω θ₀ lam hbdd hconn hsub ▸ expFanbeamSingleProj_curve ..
@[simp, grind =] theorem fanbeamSingleProj_weight (p : ℝ × ℝ) :
    (fanbeamSingleProj Ω θ₀ lam hbdd hconn hsub).weight p = 1 := by
  rw [fanbeamSingleProj_def, expFanbeamSingleProj_weight, zero_mul, Real.exp_zero]
/-- The spatial weight of `fanbeamSingleProj` is identically $1$. -/
@[grind =] theorem fanbeamSingleProj_spatialWeight (x : EuclideanSpace ℝ (Fin 2)) :
    (fanbeamSingleProj Ω θ₀ lam hbdd hconn hsub).spatialWeight x = 1 := by simp
@[grind =] theorem fanbeamSingleProj_rayInv (x : EuclideanSpace ℝ (Fin 2)) :
    (fanbeamSingleProj Ω θ₀ lam hbdd hconn hsub).rayInv x = shiftedArg θ₀ (x - lam) :=
  fanbeamSingleProj_def Ω θ₀ lam hbdd hconn hsub ▸ expFanbeamSingleProj_rayInv ..
@[grind =] theorem fanbeamSingleProj_paramInv (x : EuclideanSpace ℝ (Fin 2)) :
    (fanbeamSingleProj Ω θ₀ lam hbdd hconn hsub).paramInv x = ‖x - lam‖ :=
  fanbeamSingleProj_def Ω θ₀ lam hbdd hconn hsub ▸ expFanbeamSingleProj_paramInv ..
@[simp, grind =] theorem fanbeamSingleProj_rayDomain :
    (fanbeamSingleProj Ω θ₀ lam hbdd hconn hsub).rayDomain =
      (fun x ↦ shiftedArg θ₀ (x - lam)) '' (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
  fanbeamSingleProj_def Ω θ₀ lam hbdd hconn hsub ▸ expFanbeamSingleProj_rayDomain ..
@[grind =] theorem mem_fanbeamSingleProj_raySlice_iff {r t : ℝ} :
    t ∈ (fanbeamSingleProj Ω θ₀ lam hbdd hconn hsub).raySlice r ↔
      (r ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) ∧ 0 < t) ∧
        lam + t • (unitCircleMap r).1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by simp
/-- Closure inclusion $\overline{R} \subseteq (\theta_0, \theta_0 + 2\pi)$ for
`fanbeamSingleProj`. -/
theorem closure_fanbeamSingleProj_rayDomain_subset_Ioo :
    closure (fanbeamSingleProj Ω θ₀ lam hbdd hconn hsub).rayDomain ⊆
      Set.Ioo θ₀ (θ₀ + 2 * Real.pi) :=
  fanbeamSingleProj_def Ω θ₀ lam hbdd hconn hsub ▸
    closure_expFanbeamSingleProj_rayDomain_subset_Ioo ..
/-- The ray domain of `fanbeamSingleProj` is contained in $(\theta_0, \theta_0 + 2\pi)$. -/
theorem fanbeamSingleProj_rayDomain_subset_Ioo :
    (fanbeamSingleProj Ω θ₀ lam hbdd hconn hsub).rayDomain ⊆ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) :=
  fanbeamSingleProj_def Ω θ₀ lam hbdd hconn hsub ▸ expFanbeamSingleProj_rayDomain_subset_Ioo ..
/-- On $\Omega$, `planarInvJacDet` of `fanbeamSingleProj` is $-\|x - \lambda\|^{-1}$. -/
theorem planarInvJacDet_fanbeamSingleProj_symm {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    planarInvJacDet (fanbeamSingleProj Ω θ₀ lam hbdd hconn hsub).curve.symm x = -(‖x - lam‖)⁻¹ :=
  fanbeamSingleProj_def Ω θ₀ lam hbdd hconn hsub ▸
    planarInvJacDet_expFanbeamSingleProj_symm (hx := hx) ..
/-- On $\Omega$, `|planarInvJacDet|` of `fanbeamSingleProj` is $\|x - \lambda\|^{-1}$. -/
theorem abs_planarInvJacDet_fanbeamSingleProj_symm {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    |planarInvJacDet (fanbeamSingleProj Ω θ₀ lam hbdd hconn hsub).curve.symm x| = ‖x - lam‖⁻¹ :=
  fanbeamSingleProj_def Ω θ₀ lam hbdd hconn hsub ▸
    abs_planarInvJacDet_expFanbeamSingleProj_symm (hx := hx) ..
/-- Integral agreement of `fanbeamSingleProj` with `fanbeamTransform` on
$(\theta_0, \theta_0 + 2\pi)$. -/
theorem fanbeamSingleProj_eval_eq_of_mem_Ioo (f : 𝓓(Ω, ℝ)) {r : ℝ}
    (hr : r ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi)) :
    (fanbeamSingleProj Ω θ₀ lam hbdd hconn hsub).eval f r = fanbeamTransform lam f r := by
  simpa [fanbeamSingleProj_def] using
    expFanbeamSingleProj_eval_eq_of_mem_Ioo Ω θ₀ lam 0 hbdd hconn hsub f hr
/-- On `rayDomain`, evaluating `fanbeamSingleProj` agrees with `fanbeamTransform`. -/
theorem fanbeamSingleProj_eval_eq_of_mem_rayDomain (f : 𝓓(Ω, ℝ)) {r : ℝ}
    (hr : r ∈ (fanbeamSingleProj Ω θ₀ lam hbdd hconn hsub).rayDomain) :
    (fanbeamSingleProj Ω θ₀ lam hbdd hconn hsub).eval f r = fanbeamTransform lam f r :=
  fanbeamSingleProj_eval_eq_of_mem_Ioo Ω θ₀ lam hbdd hconn hsub f
    (fanbeamSingleProj_rayDomain_subset_Ioo Ω θ₀ lam hbdd hconn hsub hr)
end FanbeamSingleProjAPI
/-- `expFanbeamSingleProj` and `fanbeamSingleProj` share the exact same `.rayDomain`. -/
theorem expFanbeamSingleProj_rayDomain_eq_fanbeamSingleProj_rayDomain
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ₀ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) (ω : ℝ)
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fanbeamSlitPlane θ₀ lam) :
    (expFanbeamSingleProj Ω θ₀ lam ω hbdd hconn hsub).rayDomain =
      (fanbeamSingleProj Ω θ₀ lam hbdd hconn hsub).rayDomain := by simp
/-- Integrability of $t \mapsto f(\lambda + t\,\vartheta_r)\,e^{\omega t}$ over $(0, \infty)$ for
$f \in \mathcal{D}(\Omega, \mathbb{R})$. -/
theorem integrableOn_expFanbeamTransform_testFunction (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (lam : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) (f : 𝓓(Ω, ℝ)) (r : ℝ) :
    IntegrableOn (fun t : ℝ ↦ f (lam + t • (unitCircleMap r).1) * Real.exp (ω * t))
      (Set.Ioi (0 : ℝ)) volume := by
  let g : ℝ → ℝ := fun t ↦ f (lam + t • (unitCircleMap r).1) * Real.exp (ω * t)
  have hg_cont : Continuous g :=
    (f.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall lam
  let B : ℝ := max R 0 + 1
  have hind : (Set.Ioi (0 : ℝ)).indicator g = (Set.Ioo (0 : ℝ) B).indicator g := by
    ext t; by_cases htB : t ∈ Set.Ioo (0 : ℝ) B
    · rw [indicator_of_mem htB.1, indicator_of_mem htB]
    · rw [indicator_of_notMem htB]; by_cases ht0 : 0 < t
      · have hBt : B ≤ t := not_lt.mp ((mem_Ioo.not.mp htB |> not_and_or.mp).resolve_left
          (not_not.mpr ht0))
        have hnot_ts : lam + t • (unitCircleMap r).1 ∉ tsupport f := fun hmem ↦ by
          have hd : ‖(lam + t • (unitCircleMap r).1) - lam‖ ≤ R := by
            simpa [dist_eq_norm] using hR hmem
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le] at hd; simp at hd
          linarith [le_max_left R 0]
        rw [indicator_of_mem (mem_Ioi.mpr ht0)]; simp [g, image_eq_zero_of_notMem_tsupport hnot_ts]
      · exact indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht0) g
  rw [← integrable_indicator_iff measurableSet_Ioi, hind,
    integrable_indicator_iff measurableSet_Ioo]
  exact (hg_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
/-- Integrability of $t \mapsto f(\lambda + t\,\vartheta_r)$ over $(0, \infty)$ for
$f \in \mathcal{D}(\Omega, \mathbb{R})$. -/
theorem integrableOn_fanbeamTransform_testFunction (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (lam : EuclideanSpace ℝ (Fin 2)) (f : 𝓓(Ω, ℝ)) (r : ℝ) :
    IntegrableOn (fun t : ℝ ↦ f (lam + t • (unitCircleMap r).1)) (Set.Ioi (0 : ℝ)) volume := by
  simpa using integrableOn_expFanbeamTransform_testFunction Ω lam 0 f r
end FanbeamOperators

/-! ### 2. Right Half-Annulus Fanbeam Benchmark -/

section RightHalfAnnulusBenchmark
private lemma continuous_coord_zero : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
  continuous_fst.comp planarEuclideanEquiv.symm.continuous
/-- Open right half-annulus $\Omega = \{x \in \mathbb{R}^2 \mid x_0 > 0 \text{ and } 1/5 < \|x\| <
1\}$ bundled as `Opens (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def rightHalfAnnulusOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | 0 < x 0 ∧ (1 / 5 : ℝ) < ‖x‖ ∧ ‖x‖ < 1},
    (isOpen_lt continuous_const continuous_coord_zero).inter
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))⟩
lemma rightHalfAnnulusOpens_def : (rightHalfAnnulusOpens : Set (EuclideanSpace ℝ (Fin 2))) =
    {x | 0 < x 0 ∧ (1 / 5 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} := by unfold rightHalfAnnulusOpens; rfl
@[simp, grind =] theorem coe_rightHalfAnnulusOpens :
    (rightHalfAnnulusOpens : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | 0 < x 0 ∧ (1 / 5 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} := rightHalfAnnulusOpens_def
@[simp, grind =] theorem mem_rightHalfAnnulusOpens_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rightHalfAnnulusOpens ↔ 0 < x 0 ∧ (1 / 5 : ℝ) < ‖x‖ ∧ ‖x‖ < 1 := by
  rw [← SetLike.mem_coe, coe_rightHalfAnnulusOpens]; rfl
/-- `rightHalfAnnulusOpens` is bounded in $\mathbb{R}^2$. -/
theorem isBounded_rightHalfAnnulusOpens :
    Bornology.IsBounded (rightHalfAnnulusOpens : Set (EuclideanSpace ℝ (Fin 2))) :=
  coe_rightHalfAnnulusOpens ▸ Metric.isBounded_ball.subset fun _ hx ↦ mem_ball_zero_iff.mpr hx.2.2
private lemma mem_Ioo_neg_pi_div_two_of_cos_pos {r : ℝ}
    (hr : r ∈ Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi)) (hcos : 0 < Real.cos r) :
    r ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  refine ⟨by_contra fun hle ↦ ?_, by_contra fun hge ↦ ?_⟩
  · have hnp : Real.cos (-r) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hr.1, Real.pi_pos])
    rw [Real.cos_neg] at hnp; linarith
  · linarith [Real.cos_nonpos_of_pi_div_two_le_of_le (x := r) (by linarith)
      (by linarith [hr.2, Real.pi_pos])]
/-- `fanbeamCurve 0` maps $(-\pi/2, \pi/2) \times (1/5, 1)$ onto `rightHalfAnnulusOpens`. -/
theorem image_fanbeamCurve_eq_rightHalfAnnulusOpens :
    fanbeamCurve 0 '' (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioo (1 / 5 : ℝ) 1) =
      (rightHalfAnnulusOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext x; refine ⟨?_, fun ⟨hx0, hgt, hlt⟩ ↦ ?_⟩
  · rintro ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
    have ht_pos : 0 < t := lt_trans (by norm_num) ht.1
    have hn : ‖t • (unitCircleMap r).1‖ = t := by simp [norm_smul, Real.norm_of_nonneg ht_pos.le]
    rw [coe_rightHalfAnnulusOpens, fanbeamCurve_apply, zero_add]
    refine ⟨?_, hn.symm ▸ ht.1, hn.symm ▸ ht.2⟩
    change 0 < (t • (unitCircleMap r).1).ofLp 0
    rw [PiLp.smul_apply, smul_eq_mul, unitCircleMap_ofLp_zero]
    exact mul_pos ht_pos (Real.cos_pos_of_mem_Ioo hr)
  · have hx_ne : x ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hgt)
    let r := shiftedArg (-Real.pi) x
    have hrec : ‖x‖ • (unitCircleMap r).1 = x := norm_smul_unitCircleMap_shiftedArg (-Real.pi) x
    have hx0_eq : x 0 = ‖x‖ * Real.cos r := by conv_lhs => rw [← hrec]; simp
    refine ⟨(r, ‖x‖), ⟨mem_Ioo_neg_pi_div_two_of_cos_pos (shiftedArg_mem_Ico (-Real.pi) hx_ne)
      (by nlinarith), ⟨hgt, hlt⟩⟩, by rw [fanbeamCurve_apply, zero_add, hrec]⟩
/-- `rightHalfAnnulusOpens` is connected in $\mathbb{R}^2$. -/
theorem isConnected_rightHalfAnnulusOpens :
    IsConnected (rightHalfAnnulusOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [← image_fanbeamCurve_eq_rightHalfAnnulusOpens]
  have hrect : IsConnected (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioo (1 / 5 : ℝ) 1) :=
    ⟨⟨(0, 1 / 2), ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      ⟨by norm_num, by norm_num⟩⟩⟩, ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected⟩
  exact hrect.image (fanbeamCurve 0) (contDiff_fanbeamCurve 0).continuous.continuousOn
/-- Closure inclusion $\overline{\Omega} \subseteq M_{-\pi}(0)$ for `rightHalfAnnulusOpens`. -/
theorem closure_rightHalfAnnulusOpens_subset_fanbeamSlitPlane :
    closure (rightHalfAnnulusOpens : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      fanbeamSlitPlane (-Real.pi) 0 := by
  let F : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ (1 / 5 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hF_closed : IsClosed F :=
    (isClosed_le continuous_const continuous_coord_zero).inter
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  have hcl_F : closure (rightHalfAnnulusOpens : Set (EuclideanSpace ℝ (Fin 2))) ⊆ F := by
    rw [coe_rightHalfAnnulusOpens]
    exact closure_minimal (fun _ hy ↦ ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩) hF_closed
  intro x hx; obtain ⟨hx0, hnorm_ge, _⟩ := hcl_F hx
  rw [mem_fanbeamSlitPlane_iff, sub_zero]
  refine ⟨norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hnorm_ge), fun harg ↦ ?_⟩
  have hrec := norm_smul_unitCircleMap_shiftedArg (-Real.pi) x; rw [harg] at hrec
  have hx0_eq : x 0 = -‖x‖ := by conv_lhs => rw [← hrec]; simp
  linarith
private lemma rect_subset_slitSource {q : ℝ × ℝ}
    (hq : q ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioo (1 / 5 : ℝ) 1) :
    q ∈ Set.Ioo (-Real.pi) (-Real.pi + 2 * Real.pi) ×ˢ Set.Ioi (0 : ℝ) :=
  ⟨⟨by linarith [hq.1.1, Real.pi_pos], by linarith [hq.1.2, Real.pi_pos]⟩,
    lt_trans (by norm_num) hq.2.1⟩
/-- On `rightHalfAnnulusOpens`, `(fanbeamDomainChart ...).source` equals $(-\pi/2, \pi/2) \times
(1/5, 1)$. -/
theorem fanbeamDomainChart_rightHalfAnnulusOpens_source :
    (fanbeamDomainChart rightHalfAnnulusOpens (-Real.pi) 0
      closure_rightHalfAnnulusOpens_subset_fanbeamSlitPlane).source =
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioo (1 / 5 : ℝ) 1 := by
  ext ⟨r, t⟩; rw [fanbeamDomainChart_source, mem_inter_iff, mem_preimage,
    ← image_fanbeamCurve_eq_rightHalfAnnulusOpens]
  refine ⟨fun ⟨hp_slit, ⟨q, hq, hqp⟩⟩ ↦ ?_, fun hp ↦ ⟨rect_subset_slitSource hp, ⟨(r, t), hp, rfl⟩⟩⟩
  have heq : q = (r, t) := by
    calc q = fanbeamInvCurve (-Real.pi) 0 (fanbeamCurve 0 q) :=
            (leftInvOn_fanbeamCurve (-Real.pi) 0 (rect_subset_slitSource hq)).symm
      _ = (r, t) := by rw [hqp]; exact leftInvOn_fanbeamCurve (-Real.pi) 0 hp_slit
  rwa [← heq]
/-- On `rightHalfAnnulusOpens`, the fanbeam ray domain equals $(-\pi/2, \pi/2)$. -/
theorem fanbeamSingleProj_rightHalfAnnulusOpens_rayDomain :
    (fanbeamSingleProj rightHalfAnnulusOpens (-Real.pi) 0 isBounded_rightHalfAnnulusOpens
      isConnected_rightHalfAnnulusOpens
      closure_rightHalfAnnulusOpens_subset_fanbeamSlitPlane).rayDomain =
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  ext r; rw [SingleProjectionOperator.mem_rayDomain_iff, fanbeamSingleProj_curve,
    fanbeamDomainChart_rightHalfAnnulusOpens_source]
  exact ⟨fun ⟨_, hr, _⟩ ↦ hr, fun hr ↦ ⟨1 / 2, hr, by norm_num, by norm_num⟩⟩
/-- On `rightHalfAnnulusOpens`, for $r \in (-\pi/2, \pi/2)$ the fanbeam ray slice is $(1/5, 1)$. -/
theorem fanbeamSingleProj_rightHalfAnnulusOpens_raySlice {r : ℝ}
    (hr : r ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fanbeamSingleProj rightHalfAnnulusOpens (-Real.pi) 0 isBounded_rightHalfAnnulusOpens
      isConnected_rightHalfAnnulusOpens
      closure_rightHalfAnnulusOpens_subset_fanbeamSlitPlane).raySlice r =
      Set.Ioo (1 / 5 : ℝ) 1 := by
  ext t; rw [SingleProjectionOperator.mem_raySlice_iff, fanbeamSingleProj_curve,
    fanbeamDomainChart_rightHalfAnnulusOpens_source, mem_prod]
  exact ⟨fun ⟨_, ht⟩ ↦ ht, fun ht ↦ ⟨hr, ht⟩⟩
/-- On `rightHalfAnnulusOpens`, the exponential fanbeam ray domain is $(-\pi/2, \pi/2)$. -/
theorem expFanbeamSingleProj_rightHalfAnnulusOpens_rayDomain (ω : ℝ) :
    (expFanbeamSingleProj rightHalfAnnulusOpens (-Real.pi) 0 ω isBounded_rightHalfAnnulusOpens
      isConnected_rightHalfAnnulusOpens
      closure_rightHalfAnnulusOpens_subset_fanbeamSlitPlane).rayDomain =
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  (expFanbeamSingleProj_rayDomain_eq_fanbeamSingleProj_rayDomain _ _ _ ω _ _ _).trans
    fanbeamSingleProj_rightHalfAnnulusOpens_rayDomain
/-- On `rightHalfAnnulusOpens`, for $r \in (-\pi/2, \pi/2)$ the exponential fanbeam ray slice is
$(1/5, 1)$. -/
theorem expFanbeamSingleProj_rightHalfAnnulusOpens_raySlice (ω : ℝ) {r : ℝ}
    (hr : r ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (expFanbeamSingleProj rightHalfAnnulusOpens (-Real.pi) 0 ω isBounded_rightHalfAnnulusOpens
      isConnected_rightHalfAnnulusOpens
      closure_rightHalfAnnulusOpens_subset_fanbeamSlitPlane).raySlice r =
        Set.Ioo (1 / 5 : ℝ) 1 := by
  simpa [SingleProjectionOperator.raySlice_def] using
    fanbeamSingleProj_rightHalfAnnulusOpens_raySlice hr
end RightHalfAnnulusBenchmark

end Papers.arxiv_2510_07480
