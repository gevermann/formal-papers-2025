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

public import PaperLib.Analysis.RadonTransform.RealPlanar
public import Papers.arxiv_2510_07480.FanbeamGeometry
public import Papers.arxiv_2510_07480.PlanarJacobian

/-!
# Global Fanbeam Transforms and Single Parallel-Beam Projection Operator (`arxiv-2510.07480`)

Global planar fanbeam (`fanbeamTransform`) and exponential fanbeam (`expFanbeamTransform`) integral
transforms, together with the single planar parallel-beam projection operator
(`parallelSingleProj`) realized as `SingleProjectionOperator Ω` on open bounded connected domains
$\Omega \subset \mathbb{R}^2$, exact Jacobian determinant formulas, global agreement with
`MeasureTheory.realRadonTransform` on $\mathcal{D}(\Omega, \mathbb{R})$, and the open unit-disk
benchmark `unitBallOpens`, formalized under standard Lean axioms inside
`namespace Papers.arxiv_2510_07480`.

## Source correspondence
From `Determination_Range_conditions.tex`:
- `\label{def_projection_curves}`: `unitBallOpens`, `parallelSingleProj_unitBallOpens_rayDomain`,
  `parallelSingleProj_unitBallOpens_raySlice`, `parallelSingleProj_unitBallOpens_source`.
- `\label{section_known_conditions_summary}`: `fanbeamTransform`, `expFanbeamTransform`.
- `\label{equ_definition_curve_parallel}`,
  `\label{equ_definition_parametrization_inverse_parallel}`: `parallelCurve`, `parallelInvCurve`,
  `parallelCLE`, `planarJacDet_parallelCurve`, `planarInvJacDet_parallelInvCurve`,
  `parallelPartialHomeomorph`, `parallelSingleProj`,
  `parallelSingleProj_eval_eq_realRadonTransform`.

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2510_07480
open MeasureTheory InnerProductSpace TopologicalSpace Set
open scoped Topology Distributions
/-! ### 1. Global Fanbeam and Exponential Fanbeam Integral Transforms -/
section IntegralTransforms

/-- Conventional planar fanbeam projection
$[\mathcal{F}_\lambda f](r) = \int_0^\infty f(\lambda + t\,\vartheta_r)\,dt$. -/
noncomputable def fanbeamTransform (lam : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), f (lam + t • (unitCircleMap r).1)
lemma fanbeamTransform_def (lam : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    fanbeamTransform lam f =
      fun r : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), f (lam + t • (unitCircleMap r).1) := by
  unfold fanbeamTransform; rfl
@[simp, grind =] theorem fanbeamTransform_apply (lam : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℝ) :
    fanbeamTransform lam f r = ∫ t in Set.Ioi (0 : ℝ), f (lam + t • (unitCircleMap r).1) := by
  rw [fanbeamTransform_def]
/-- `fanbeamTransform lam` vanishes on the zero function. -/
theorem fanbeamTransform_zero (lam : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    fanbeamTransform lam 0 r = 0 := by simp [fanbeamTransform_apply]
/-- Additivity of `fanbeamTransform lam` along a ray where both summands are integrable. -/
theorem fanbeamTransform_add {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (lam : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (hf : IntegrableOn (fun t : ℝ ↦ f (lam + t • (unitCircleMap r).1)) (Set.Ioi (0 : ℝ)) volume)
    (hg : IntegrableOn (fun t : ℝ ↦ g (lam + t • (unitCircleMap r).1)) (Set.Ioi (0 : ℝ)) volume) :
    fanbeamTransform lam (f + g) r = fanbeamTransform lam f r + fanbeamTransform lam g r := by
  simp only [fanbeamTransform_apply, Pi.add_apply]; exact integral_add hf hg
/-- Real scalar homogeneity of `fanbeamTransform lam`. -/
theorem fanbeamTransform_smul (c : ℝ) (lam : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℝ) :
    fanbeamTransform lam (c • f) r = c * fanbeamTransform lam f r := by
  simp only [fanbeamTransform_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul]

/-- Exponential planar fanbeam projection $[\mathcal{E}_{\lambda, \omega} f](r) =
\int_0^\infty f(\lambda + t\,\vartheta_r)\,e^{\omega t}\,dt$ for $\omega \in \mathbb{R}$. -/
noncomputable def expFanbeamTransform (lam : EuclideanSpace ℝ (Fin 2)) (ω : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), f (lam + t • (unitCircleMap r).1) * Real.exp (ω * t)
lemma expFanbeamTransform_def (lam : EuclideanSpace ℝ (Fin 2)) (ω : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : expFanbeamTransform lam ω f = fun r : ℝ ↦
      ∫ t in Set.Ioi (0 : ℝ), f (lam + t • (unitCircleMap r).1) * Real.exp (ω * t) := by
  unfold expFanbeamTransform; rfl
@[simp, grind =] theorem expFanbeamTransform_apply (lam : EuclideanSpace ℝ (Fin 2)) (ω : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℝ) : expFanbeamTransform lam ω f r =
      ∫ t in Set.Ioi (0 : ℝ), f (lam + t • (unitCircleMap r).1) * Real.exp (ω * t) := by
  rw [expFanbeamTransform_def]
/-- At attenuation $\omega = 0$, `expFanbeamTransform` reduces to `fanbeamTransform`. -/
@[simp, grind =] theorem expFanbeamTransform_zero_right (lam : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    expFanbeamTransform lam 0 f = fanbeamTransform lam f := by
  ext r; simp [expFanbeamTransform_apply, fanbeamTransform_apply]
/-- `expFanbeamTransform lam ω` vanishes on the zero function. -/
theorem expFanbeamTransform_zero_fun (lam : EuclideanSpace ℝ (Fin 2)) (ω r : ℝ) :
    expFanbeamTransform lam ω 0 r = 0 := by simp [expFanbeamTransform_apply]
/-- Additivity of `expFanbeamTransform lam ω` where both weighted summands are integrable. -/
theorem expFanbeamTransform_add {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (lam : EuclideanSpace ℝ (Fin 2)) (ω r : ℝ)
    (hf : IntegrableOn (fun t : ℝ ↦ f (lam + t • (unitCircleMap r).1) * Real.exp (ω * t))
      (Set.Ioi (0 : ℝ)) volume)
    (hg : IntegrableOn (fun t : ℝ ↦ g (lam + t • (unitCircleMap r).1) * Real.exp (ω * t))
      (Set.Ioi (0 : ℝ)) volume) :
    expFanbeamTransform lam ω (f + g) r =
      expFanbeamTransform lam ω f r + expFanbeamTransform lam ω g r := by
  simp only [expFanbeamTransform_apply, Pi.add_apply, add_mul]; exact integral_add hf hg
/-- Real scalar homogeneity of `expFanbeamTransform lam ω`. -/
theorem expFanbeamTransform_smul (c : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) (ω : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℝ) :
    expFanbeamTransform lam ω (c • f) r = c * expFanbeamTransform lam ω f r := by
  simp only [expFanbeamTransform_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

end IntegralTransforms
/-! ### 2. Single Parallel Beam Projection Operator and Unit-Disk Benchmark -/
section ParallelBeam
/-- Parallel-beam curve $\gamma_\theta^{\mathrm{par}}(r, t) = r\,\vartheta_\theta +
t\,\vartheta_\theta^\perp$. -/
noncomputable def parallelCurve (θ : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  p.1 • (unitCircleMap θ).1 + p.2 • perpUnit2 (unitCircleMap θ).1
lemma parallelCurve_def (θ : ℝ) : parallelCurve θ =
    fun p : ℝ × ℝ ↦ p.1 • (unitCircleMap θ).1 + p.2 • perpUnit2 (unitCircleMap θ).1 := by
  unfold parallelCurve; rfl
@[simp, grind =] theorem parallelCurve_apply (θ : ℝ) (p : ℝ × ℝ) :
    parallelCurve θ p = p.1 • (unitCircleMap θ).1 + p.2 • perpUnit2 (unitCircleMap θ).1 := by
  rw [parallelCurve_def]
/-- Inverse parallel-beam coordinate map $x \mapsto (\langle x, \vartheta_\theta \rangle,
\langle x, \vartheta_\theta^\perp \rangle)$. -/
noncomputable def parallelInvCurve (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (⟪x, (unitCircleMap θ).1⟫_ℝ, ⟪x, perpUnit2 (unitCircleMap θ).1⟫_ℝ)
lemma parallelInvCurve_def (θ : ℝ) : parallelInvCurve θ = fun x : EuclideanSpace ℝ (Fin 2) ↦
    (⟪x, (unitCircleMap θ).1⟫_ℝ, ⟪x, perpUnit2 (unitCircleMap θ).1⟫_ℝ) := by
  unfold parallelInvCurve; rfl
@[simp, grind =] theorem parallelInvCurve_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    parallelInvCurve θ x =
      (⟪x, (unitCircleMap θ).1⟫_ℝ, ⟪x, perpUnit2 (unitCircleMap θ).1⟫_ℝ) := by
  rw [parallelInvCurve_def]
/-- `parallelInvCurve θ` is a global left inverse to `parallelCurve θ`. -/
@[grind =] theorem parallelInvCurve_parallelCurve (θ : ℝ) (p : ℝ × ℝ) :
    parallelInvCurve θ (parallelCurve θ p) = p := by
  ext <;> simp [inner_add_left, inner_smul_left, inner_perpUnit2_left, inner_perpUnit2_right]
/-- `parallelInvCurve θ` is a global right inverse to `parallelCurve θ`. -/
@[grind =] theorem parallelCurve_parallelInvCurve (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    parallelCurve θ (parallelInvCurve θ x) = x := by
  have hcs := Real.cos_sq_add_sin_sq θ
  apply PiLp.ext; intro i; rw [parallelCurve_apply, parallelInvCurve_apply]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_two, unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one,
      perpUnit2_ofLp_zero, perpUnit2_ofLp_one, RCLike.inner_apply, RCLike.conj_to_real]
  · linear_combination x.ofLp 0 * hcs
  · linear_combination x.ofLp 1 * hcs
/-- Squared Euclidean norm identity $\|\gamma_\theta^{\mathrm{par}}(r, t)\|^2 = r^2 + t^2$. -/
theorem norm_sq_parallelCurve (θ : ℝ) (p : ℝ × ℝ) :
    ‖parallelCurve θ p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  have hu : ‖(unitCircleMap θ).1‖ = 1 := by simp
  rw [parallelCurve_apply, norm_add_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_perpUnit2_right, norm_smul, norm_smul, norm_perpUnit2, hu, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]; ring
/-- Bundled continuous $\mathbb{R}$-linear equivalence $(\mathbb{R} \times \mathbb{R})
\simeq_L[\mathbb{R}] \mathbb{R}^2$ given by `parallelCurve θ` and `parallelInvCurve θ`. -/
noncomputable def parallelCLE (θ : ℝ) : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := parallelCurve θ
  map_add' p q := by simp only [parallelCurve_apply, Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' c p := by
    simp only [parallelCurve_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul,
      RingHom.id_apply, smul_add]
  invFun := parallelInvCurve θ
  left_inv := parallelInvCurve_parallelCurve θ
  right_inv := parallelCurve_parallelInvCurve θ
  continuous_toFun := (continuous_fst.smul continuous_const).add
    (continuous_snd.smul continuous_const)
  continuous_invFun := (continuous_id.inner continuous_const).prodMk
    (continuous_id.inner continuous_const)
lemma parallelCLE_def (θ : ℝ) :
    (parallelCLE θ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) = parallelCurve θ := by
  unfold parallelCLE; rfl
@[simp, grind =] theorem parallelCLE_apply (θ : ℝ) (p : ℝ × ℝ) :
    parallelCLE θ p = parallelCurve θ p := by rw [parallelCLE_def]
@[simp, grind =] theorem parallelCLE_symm_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (parallelCLE θ).symm x = parallelInvCurve θ x := by unfold parallelCLE; rfl
/-- `parallelCurve θ` is smooth (`ContDiff ℝ ⊤`) on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_parallelCurve (θ : ℝ) : ContDiff ℝ ⊤ (parallelCurve θ) := (parallelCLE θ).contDiff
/-- `parallelInvCurve θ` is smooth (`ContDiff ℝ ⊤`) on $\mathbb{R}^2$. -/
theorem contDiff_parallelInvCurve (θ : ℝ) : ContDiff ℝ ⊤ (parallelInvCurve θ) :=
  (parallelCLE θ).symm.contDiff
/-- The planar Jacobian determinant of `parallelCurve θ` is identically $1$. -/
@[simp, grind =] theorem planarJacDet_parallelCurve (θ : ℝ) (p : ℝ × ℝ) :
    planarJacDet (parallelCurve θ) p = 1 := by
  have hL : HasFDerivAt (parallelCurve θ) (parallelCLE θ).toContinuousLinearMap p := by
    rw [← parallelCLE_def]; exact (parallelCLE θ).hasFDerivAt
  rw [planarJacDet_eq_of_hasFDerivAt hL]
  change (parallelCurve θ (1, 0)).ofLp 0 * (parallelCurve θ (0, 1)).ofLp 1 -
      (parallelCurve θ (0, 1)).ofLp 0 * (parallelCurve θ (1, 0)).ofLp 1 = 1
  simp only [parallelCurve_apply, one_smul, zero_smul, add_zero, zero_add,
    unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one, perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
  linear_combination Real.cos_sq_add_sin_sq θ
/-- Restriction of `parallelCLE θ` to an `OpenPartialHomeomorph` onto $\Omega$. -/
noncomputable def parallelPartialHomeomorph (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ : ℝ) :
    OpenPartialHomeomorph (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2)) where
  toFun := parallelCurve θ
  invFun := parallelInvCurve θ
  source := parallelCurve θ ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  target := (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  map_source' _ hp := hp
  map_target' x hx := by simpa only [mem_preimage, parallelCurve_parallelInvCurve] using hx
  left_inv' p _ := parallelInvCurve_parallelCurve θ p
  right_inv' x _ := parallelCurve_parallelInvCurve θ x
  open_source := by rw [← parallelCLE_def]; exact Ω.isOpen.preimage (parallelCLE θ).continuous
  open_target := Ω.isOpen
  continuousOn_toFun := by rw [← parallelCLE_def]; exact (parallelCLE θ).continuous.continuousOn
  continuousOn_invFun := by
    rw [show parallelInvCurve θ = (parallelCLE θ).symm from
      (funext (parallelCLE_symm_apply θ)).symm]
    exact (parallelCLE θ).symm.continuous.continuousOn
lemma parallelPartialHomeomorph_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ : ℝ) :
    parallelPartialHomeomorph Ω θ =
      { toFun := parallelCurve θ
        invFun := parallelInvCurve θ
        source := parallelCurve θ ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        target := (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        map_source' := fun _ hp ↦ hp
        map_target' := fun x hx ↦ by
          simpa only [mem_preimage, parallelCurve_parallelInvCurve] using hx
        left_inv' := fun p _ ↦ parallelInvCurve_parallelCurve θ p
        right_inv' := fun x _ ↦ parallelCurve_parallelInvCurve θ x
        open_source := by rw [← parallelCLE_def]; exact Ω.isOpen.preimage (parallelCLE θ).continuous
        open_target := Ω.isOpen
        continuousOn_toFun := by
          rw [← parallelCLE_def]; exact (parallelCLE θ).continuous.continuousOn
        continuousOn_invFun := by
          rw [show parallelInvCurve θ = (parallelCLE θ).symm from
            (funext (parallelCLE_symm_apply θ)).symm]
          exact (parallelCLE θ).symm.continuous.continuousOn } := by
  unfold parallelPartialHomeomorph; rfl
/-- The inverse planar Jacobian determinant of `parallelInvCurve θ` is identically $1$. -/
@[simp, grind =] theorem planarInvJacDet_parallelInvCurve (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarInvJacDet (parallelInvCurve θ) x = 1 := by
  have hK : HasFDerivAt (parallelInvCurve θ) (parallelCLE θ).symm.toContinuousLinearMap x := by
    rw [show parallelInvCurve θ = (parallelCLE θ).symm from
      (funext (parallelCLE_symm_apply θ)).symm]
    exact (parallelCLE θ).symm.hasFDerivAt
  rw [planarInvJacDet_eq_of_hasFDerivAt hK]
  simp only [ContinuousLinearEquiv.coe_coe, parallelCLE_symm_apply, parallelInvCurve_apply,
    planarEuclideanEquiv_apply, Fin.isValue, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one,
    perpUnit2_ofLp_zero, perpUnit2_ofLp_one, RCLike.inner_apply, RCLike.conj_to_real]
  linear_combination Real.cos_sq_add_sin_sq θ
section ParallelPartialHomeomorphAPI
variable (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ : ℝ)
@[simp, grind =] theorem parallelPartialHomeomorph_apply (p : ℝ × ℝ) :
    parallelPartialHomeomorph Ω θ p = parallelCurve θ p := by
      rw [parallelPartialHomeomorph_def]; rfl
@[simp, grind =] theorem parallelPartialHomeomorph_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (parallelPartialHomeomorph Ω θ).symm x = parallelInvCurve θ x := by
  rw [parallelPartialHomeomorph_def]; rfl
@[simp, grind =] theorem parallelPartialHomeomorph_source :
    (parallelPartialHomeomorph Ω θ).source =
      parallelCurve θ ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [parallelPartialHomeomorph_def]
@[simp, grind =] theorem parallelPartialHomeomorph_target :
    (parallelPartialHomeomorph Ω θ).target = (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [parallelPartialHomeomorph_def]
/-- `(parallelPartialHomeomorph Ω θ).source` equals `parallelInvCurve θ '' Ω`. -/
theorem parallelPartialHomeomorph_source_eq_image :
    (parallelPartialHomeomorph Ω θ).source =
      parallelInvCurve θ '' (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [← (parallelPartialHomeomorph Ω θ).symm_image_target_eq_source,
    parallelPartialHomeomorph_target]
  ext p; simp [parallelPartialHomeomorph_symm_apply]
@[simp, grind =] theorem planarInvJacDet_parallelPartialHomeomorph_symm
    (x : EuclideanSpace ℝ (Fin 2)) : planarInvJacDet (parallelPartialHomeomorph Ω θ).symm x =
      1 := by
  have hsymm : (parallelPartialHomeomorph Ω θ).symm = parallelInvCurve θ :=
    funext (parallelPartialHomeomorph_symm_apply Ω θ)
  rw [hsymm, planarInvJacDet_parallelInvCurve]
end ParallelPartialHomeomorphAPI

/-- Single parallel-beam projection operator $\mathcal{R}_\theta$ on $\Omega$ with weight $1$. -/
noncomputable def parallelSingleProj (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ : ℝ)
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    SingleProjectionOperator Ω where
  curve := parallelPartialHomeomorph Ω θ
  weight := fun _ ↦ 1
  target_eq := parallelPartialHomeomorph_target Ω θ
  domain_isBounded := hbdd
  domain_isConnected := hconn
  source_isBounded := by
    rw [parallelPartialHomeomorph_source_eq_image]
    exact (hbdd.isCompact_closure.image
      (parallelCLE θ).symm.continuous).isBounded.subset (image_mono subset_closure)
  contDiffOn_toFun := ((contDiff_parallelCurve θ).of_le le_top).contDiffOn
  contDiffOn_invFun := ((contDiff_parallelInvCurve θ).of_le le_top).contDiffOn
  jacDet_bdd := ⟨1, one_pos, fun p _ ↦ by
    have hcurve : (parallelPartialHomeomorph Ω θ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
        parallelCurve θ := funext (parallelPartialHomeomorph_apply Ω θ)
    rw [hcurve, planarJacDet_parallelCurve, abs_one]⟩
  invJacDet_bdd := ⟨1, one_pos, fun x _ ↦ by
    rw [planarInvJacDet_parallelPartialHomeomorph_symm, abs_one]⟩
  weight_measurable := measurable_const
  weight_bounds := ⟨1 / 2, 2, by norm_num, by norm_num, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- Integrability of $f \in \mathcal{D}(\Omega, \mathbb{R})$ along $t \mapsto r\,\vartheta_\theta +
t\,\vartheta_\theta^\perp$. -/
theorem integrable_parallelCurve_testFunction (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ : ℝ)
    (f : 𝓓(Ω, ℝ)) (r : ℝ) :
    Integrable (fun t : ℝ ↦ f (r • (unitCircleMap θ).1 + t • perpUnit2 (unitCircleMap θ).1))
      volume := by
  let g : ℝ → ℝ := fun t ↦ f (parallelCurve θ (r, t))
  have hg_cont : Continuous g :=
    f.continuous.comp ((parallelCLE θ).continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine hg_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -|R|) (b := |R|))
      fun t ht ↦ ?_)
  have hmem : parallelCurve θ (r, t) ∈ tsupport f :=
    subset_tsupport f (Function.mem_support.mpr fun h0 ↦ ht (by simpa [g] using h0))
  have hnorm : ‖parallelCurve θ (r, t)‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hmem
  have htsq : t ^ 2 ≤ R ^ 2 :=
    (by rw [norm_sq_parallelCurve]; nlinarith [sq_nonneg r] : t ^ 2 ≤ ‖parallelCurve θ (r, t)‖ ^ 2)
      |>.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
  exact abs_le.mp (by rwa [← sq_le_sq])

section ParallelSingleProjAPI
variable (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ : ℝ)
  (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
  (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
lemma parallelSingleProj_def :
    (parallelSingleProj Ω θ hbdd hconn).curve = parallelPartialHomeomorph Ω θ ∧
      (parallelSingleProj Ω θ hbdd hconn).weight = fun _ ↦ 1 := by
  unfold parallelSingleProj; exact ⟨rfl, rfl⟩
@[simp, grind =] theorem parallelSingleProj_curve :
    (parallelSingleProj Ω θ hbdd hconn).curve = parallelPartialHomeomorph Ω θ :=
  (parallelSingleProj_def Ω θ hbdd hconn).1
@[simp, grind =] theorem parallelSingleProj_weight (p : ℝ × ℝ) :
    (parallelSingleProj Ω θ hbdd hconn).weight p = 1 :=
  congrFun (parallelSingleProj_def Ω θ hbdd hconn).2 p
@[grind =] theorem parallelSingleProj_spatialWeight (x : EuclideanSpace ℝ (Fin 2)) :
    (parallelSingleProj Ω θ hbdd hconn).spatialWeight x = 1 := by simp
@[grind =] theorem parallelSingleProj_rayInv (x : EuclideanSpace ℝ (Fin 2)) :
    (parallelSingleProj Ω θ hbdd hconn).rayInv x = ⟪x, (unitCircleMap θ).1⟫_ℝ := by simp
@[grind =] theorem parallelSingleProj_paramInv (x : EuclideanSpace ℝ (Fin 2)) :
    (parallelSingleProj Ω θ hbdd hconn).paramInv x = ⟪x, perpUnit2 (unitCircleMap θ).1⟫_ℝ := by simp
@[simp, grind =] theorem parallelSingleProj_rayDomain :
    (parallelSingleProj Ω θ hbdd hconn).rayDomain =
      (fun x ↦ ⟪x, (unitCircleMap θ).1⟫_ℝ) '' (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [← (parallelSingleProj Ω θ hbdd hconn).image_rayInv_eq_rayDomain]; ext r; simp
@[grind =] theorem mem_parallelSingleProj_raySlice_iff {r t : ℝ} :
    t ∈ (parallelSingleProj Ω θ hbdd hconn).raySlice r ↔
      r • (unitCircleMap θ).1 + t • perpUnit2 (unitCircleMap θ).1 ∈
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by simp
/-- Existential formula $T_\theta(r) = \{\langle x, \vartheta_\theta^\perp \rangle \mid
x \in \Omega,\, \langle x, \vartheta_\theta \rangle = r\}$. -/
theorem mem_parallelSingleProj_raySlice_iff_exists {r t : ℝ} :
    t ∈ (parallelSingleProj Ω θ hbdd hconn).raySlice r ↔ ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪x, (unitCircleMap θ).1⟫_ℝ = r ∧ ⟪x, perpUnit2 (unitCircleMap θ).1⟫_ℝ = t := by
  rw [mem_parallelSingleProj_raySlice_iff]
  refine ⟨fun h ↦ ⟨parallelCurve θ (r, t), h, ?_⟩, fun ⟨x, hx, hr, ht⟩ ↦ ?_⟩
  · simpa [Prod.ext_iff] using parallelInvCurve_parallelCurve θ (r, t)
  · rwa [show r • (unitCircleMap θ).1 + t • perpUnit2 (unitCircleMap θ).1 = x by
      rw [← hr, ← ht]; exact parallelCurve_parallelInvCurve θ x]
/-- Inverse Jacobian determinant of `(parallelSingleProj Ω θ hbdd hconn).curve.symm` equals $1$. -/
@[grind =] theorem planarInvJacDet_parallelSingleProj_symm (x : EuclideanSpace ℝ (Fin 2)) :
    planarInvJacDet (parallelSingleProj Ω θ hbdd hconn).curve.symm x = 1 := by simp
/-- Absolute inverse Jacobian determinant of `parallelSingleProj` equals $1$. -/
@[grind =] theorem abs_planarInvJacDet_parallelSingleProj_symm (x : EuclideanSpace ℝ (Fin 2)) :
    |planarInvJacDet (parallelSingleProj Ω θ hbdd hconn).curve.symm x| = 1 := by simp
/-- Global integral agreement of `parallelSingleProj` with `realRadonTransform`. -/
theorem parallelSingleProj_eval_eq_realRadonTransform (f : 𝓓(Ω, ℝ)) (r : ℝ) :
    (parallelSingleProj Ω θ hbdd hconn).eval f r = realRadonTransform f (unitCircleMap θ) r := by
  rw [SingleProjectionOperator.eval_apply, realRadonTransform_apply]
  simp only [parallelSingleProj_curve, parallelPartialHomeomorph_apply, parallelCurve_apply,
    parallelSingleProj_weight, mul_one]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ f.zero_on_compl ?_
  rwa [mem_parallelSingleProj_raySlice_iff] at ht
end ParallelSingleProjAPI

/-- Open unit disk $B(0, 1) \subset \mathbb{R}^2$ bundled as `Opens (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def unitBallOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
lemma unitBallOpens_def :
    unitBallOpens = ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ := by
  unfold unitBallOpens; rfl
@[simp, grind =] theorem coe_unitBallOpens :
    (unitBallOpens : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1 := by
      rw [unitBallOpens_def]; rfl
@[simp, grind =] theorem mem_unitBallOpens_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitBallOpens ↔ ‖x‖ < 1 := by rw [← SetLike.mem_coe, coe_unitBallOpens, mem_ball_zero_iff]
/-- The open unit disk `unitBallOpens` is bounded. -/
theorem isBounded_unitBallOpens :
    Bornology.IsBounded (unitBallOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_unitBallOpens]; exact Metric.isBounded_ball
/-- The open unit disk `unitBallOpens` is connected. -/
theorem isConnected_unitBallOpens :
    IsConnected (unitBallOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_unitBallOpens]
  exact ⟨Metric.nonempty_ball.mpr zero_lt_one, (convex_ball 0 1).isPreconnected⟩
private lemma parallelCurve_mem_unitBall_iff (θ : ℝ) (p : ℝ × ℝ) :
    parallelCurve θ p ∈ (unitBallOpens : Set (EuclideanSpace ℝ (Fin 2))) ↔
      p.1 ^ 2 + p.2 ^ 2 < 1 := by
  rw [coe_unitBallOpens, mem_ball_zero_iff, ← norm_sq_parallelCurve θ p]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg (parallelCurve θ p)],
    fun h ↦ by nlinarith [norm_nonneg (parallelCurve θ p)]⟩
/-- On `unitBallOpens`, the parallel-beam ray domain equals $(-1, 1)$ for every $\theta$. -/
theorem parallelSingleProj_unitBallOpens_rayDomain (θ : ℝ) :
    (parallelSingleProj unitBallOpens θ isBounded_unitBallOpens
      isConnected_unitBallOpens).rayDomain = Set.Ioo (-1 : ℝ) 1 := by
  ext r; rw [SingleProjectionOperator.mem_rayDomain_iff]
  simp only [parallelSingleProj_curve, parallelPartialHomeomorph_source, mem_preimage,
    parallelCurve_mem_unitBall_iff, mem_Ioo]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg t]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨0, by nlinarith⟩⟩
/-- On `unitBallOpens`, for $r \in (-1, 1)$ the parallel-beam ray slice is
$(-\sqrt{1 - r^2}, \sqrt{1 - r^2})$. -/
theorem parallelSingleProj_unitBallOpens_raySlice (θ : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    (parallelSingleProj unitBallOpens θ isBounded_unitBallOpens
      isConnected_unitBallOpens).raySlice r =
      Set.Ioo (-Real.sqrt (1 - r ^ 2)) (Real.sqrt (1 - r ^ 2)) := by
  have hpos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hsqrt_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr hpos
  ext t; rw [mem_parallelSingleProj_raySlice_iff, ← parallelCurve_apply θ (r, t),
    parallelCurve_mem_unitBall_iff, mem_Ioo, ← abs_lt]
  refine ⟨fun h ↦ lt_of_pow_lt_pow_left₀ 2 hsqrt_pos.le ?_, fun h ↦ ?_⟩
  · rw [sq_abs, Real.sq_sqrt hpos.le]; linarith
  · have hsq := pow_lt_pow_left₀ h (abs_nonneg t) two_ne_zero
    rw [sq_abs, Real.sq_sqrt hpos.le] at hsq; linarith
/-- On `unitBallOpens`, $\Gamma = \{(r, t) \in \mathbb{R}^2 \mid r \in (-1, 1),\,
|t| < \sqrt{1 - r^2}\}$. -/
theorem parallelSingleProj_unitBallOpens_source (θ : ℝ) :
    (parallelSingleProj unitBallOpens θ isBounded_unitBallOpens
      isConnected_unitBallOpens).curve.source =
      {p : ℝ × ℝ | p.1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ |p.2| < Real.sqrt (1 - p.1 ^ 2)} := by
  ext ⟨r, t⟩
  rw [(parallelSingleProj unitBallOpens θ isBounded_unitBallOpens
    isConnected_unitBallOpens).mem_source_iff, parallelSingleProj_unitBallOpens_rayDomain]
  exact ⟨fun ⟨hr, ht⟩ ↦ ⟨hr, by rwa [parallelSingleProj_unitBallOpens_raySlice θ hr, mem_Ioo,
      ← abs_lt] at ht⟩,
    fun ⟨hr, ht⟩ ↦ ⟨hr, by rwa [parallelSingleProj_unitBallOpens_raySlice θ hr, mem_Ioo,
      ← abs_lt]⟩⟩

end ParallelBeam

end Papers.arxiv_2510_07480
