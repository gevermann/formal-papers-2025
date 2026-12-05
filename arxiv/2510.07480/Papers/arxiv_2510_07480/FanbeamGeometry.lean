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
public import Papers.arxiv_2510_07480.Defs

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Planar Unit-Circle Calculus and Shifted Polar Slit-Plane Charts (`arxiv-2510.07480`)

Planar unit-circle and rotation calculus together with the shifted polar angle and fanbeam
slit-plane diffeomorphism on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), formalized under
standard Lean axioms inside `namespace Papers.arxiv_2510_07480`:
1. **Planar unit-circle and rotation identities**: continuous linear packaging `perpUnit2CLM`,
   inner-product trigonometric rules, involution and skew-symmetry of `perpUnit2`, and
   `ContDiff ℝ ⊤` / `AnalyticAt ℝ` smoothness.
2. **Shifted polar angle and fanbeam slit-plane chart**: `shiftedArg`, `fanbeamSlitPlane`,
   `fanbeamCurve`, `fanbeamInvCurve`, `fanbeamPartialHomeomorph`, and `hasFDerivAt_fanbeamCurve`.

## Main declarations
- `Papers.arxiv_2510_07480.perpUnit2CLM`, `Papers.arxiv_2510_07480.shiftedArg`,
  `Papers.arxiv_2510_07480.fanbeamSlitPlane`, `Papers.arxiv_2510_07480.fanbeamCurve`,
  `Papers.arxiv_2510_07480.fanbeamInvCurve`,
  `Papers.arxiv_2510_07480.fanbeamPartialHomeomorph`,
  `Papers.arxiv_2510_07480.hasFDerivAt_fanbeamCurve`.

## Source correspondence
From `Determination_Range_conditions.tex`:
- `\label{section_known_conditions_summary}`: `inner_unitCircleMap_eq_cos`,
  `inner_perpUnit2_unitCircleMap_eq_sin`, `perpUnit2_unitCircleMap_eq`, `perpUnit2_perpUnit2`,
  `inner_perpUnit2_swap`, `contDiff_unitCircleMap_val`, `contDiff_perpUnit2`.
- `\label{equ_definition_curve_fanbeam}`, `\label{equ_fanbeam_basic_geometry_parametrization}`,
  `\label{equ_fanbeam_determinante_general}`: `shiftedArg`, `fanbeamSlitPlane`, `fanbeamCurve`,
  `fanbeamInvCurve`, `fanbeamPartialHomeomorph`, `bijOn_fanbeamCurve`, `hasFDerivAt_fanbeamCurve`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2510_07480

open MeasureTheory InnerProductSpace TopologicalSpace Set
open scoped Topology ContDiff

/-! ### 1. Planar Unit-Circle and Rotation Identities -/

section PlanarUnitCircle

/-- Continuous $\mathbb{R}$-linear map packaging counterclockwise rotation `perpUnit2`. -/
noncomputable def perpUnit2CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := perpUnit2
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_neg] }
    1 (fun x ↦ by simp)

lemma perpUnit2CLM_def :
    (perpUnit2CLM : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = perpUnit2 := by
  unfold perpUnit2CLM; rfl

@[simp, grind =] theorem perpUnit2CLM_apply (z : EuclideanSpace ℝ (Fin 2)) :
    perpUnit2CLM z = perpUnit2 z := by
  rw [perpUnit2CLM_def]

/-- Cosine formula $\langle \vartheta_\alpha, \vartheta_\beta \rangle = \cos(\alpha - \beta)$. -/
theorem inner_unitCircleMap_eq_cos (α β : ℝ) :
    ⟪(unitCircleMap α).1, (unitCircleMap β).1⟫_ℝ = Real.cos (α - β) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  simp only [Fin.isValue, unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one, RCLike.inner_apply,
    RCLike.conj_to_real]; ring

/-- Sine rule $\langle \vartheta_\alpha^\perp, \vartheta_\beta \rangle = \sin(\beta - \alpha)$. -/
theorem inner_perpUnit2_unitCircleMap_eq_sin (α β : ℝ) :
    ⟪perpUnit2 (unitCircleMap α).1, (unitCircleMap β).1⟫_ℝ = Real.sin (β - α) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.sin_sub]
  simp only [Fin.isValue, perpUnit2_ofLp_zero, perpUnit2_ofLp_one, unitCircleMap_ofLp_zero,
    unitCircleMap_ofLp_one, RCLike.inner_apply, RCLike.conj_to_real]; ring

/-- Rotating $\vartheta_\theta$ counterclockwise by $\pi/2$ yields $\vartheta_{\theta + \pi/2}$. -/
theorem perpUnit2_unitCircleMap_eq (θ : ℝ) :
    perpUnit2 (unitCircleMap θ).1 = (unitCircleMap (θ + Real.pi / 2)).1 := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- Applying counterclockwise rotation by $\pi/2$ twice negates the vector. -/
@[simp, grind =] theorem perpUnit2_perpUnit2 (z : EuclideanSpace ℝ (Fin 2)) :
    perpUnit2 (perpUnit2 z) = -z := by ext i; fin_cases i <;> simp

/-- Skew-symmetry $\langle u^\perp, v \rangle = -\langle u, v^\perp \rangle$ on $\mathbb{R}^2$. -/
theorem inner_perpUnit2_swap (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪perpUnit2 u, v⟫_ℝ = -⟪u, perpUnit2 v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, perpUnit2_ofLp_zero, perpUnit2_ofLp_one, RCLike.inner_apply,
    RCLike.conj_to_real]; ring

/-- Inner-product invariance $\langle u^\perp, v^\perp \rangle = \langle u, v \rangle$. -/
@[simp, grind =] theorem inner_perpUnit2_perpUnit2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪perpUnit2 u, perpUnit2 v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [inner_perpUnit2_swap, perpUnit2_perpUnit2, inner_neg_right, neg_neg]

/-- The unit-circle map $\theta \mapsto \vartheta_\theta \in \mathbb{R}^2$ is real-analytic. -/
theorem contDiff_unitCircleMap_val : ContDiff ℝ ⊤ (fun θ : ℝ ↦ (unitCircleMap θ).1) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

/-- Pointwise real-analyticity of $r \mapsto \vartheta_r \in \mathbb{R}^2$ at $\theta$. -/
theorem analyticAt_unitCircleMap_val (θ : ℝ) :
    AnalyticAt ℝ (fun r : ℝ ↦ (unitCircleMap r).1) θ :=
  contDiff_unitCircleMap_val.contDiffAt.analyticAt

/-- Counterclockwise $\pi/2$-rotation `perpUnit2` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_perpUnit2 : ContDiff ℝ ⊤ perpUnit2 := by
  rw [← perpUnit2CLM_def]
  exact perpUnit2CLM.contDiff

end PlanarUnitCircle

/-! ### 2. Shifted Polar Angle and Fanbeam Slit-Plane Chart -/

section ShiftedPolar

/-- Shifted polar angle $\mathrm{arg}_{\theta_0}(z) \in [\theta_0, \theta_0 + 2\pi)$ with branch cut
along $\vartheta_{\theta_0}$. -/
noncomputable def shiftedArg (θ₀ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  θ₀ + Real.pi - Complex.arg
    (-starRingEnd ℂ (Complex.exp (-(θ₀ : ℂ) * Complex.I) * ⟨z.ofLp 0, z.ofLp 1⟩))

lemma shiftedArg_def (θ₀ : ℝ) :
    shiftedArg θ₀ = fun z : EuclideanSpace ℝ (Fin 2) ↦
      θ₀ + Real.pi - Complex.arg
        (-starRingEnd ℂ (Complex.exp (-(θ₀ : ℂ) * Complex.I) * ⟨z.ofLp 0, z.ofLp 1⟩)) := by
  unfold shiftedArg; rfl

@[simp, grind =] theorem shiftedArg_apply (θ₀ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    shiftedArg θ₀ z =
      θ₀ + Real.pi - Complex.arg
        (-starRingEnd ℂ (Complex.exp (-(θ₀ : ℂ) * Complex.I) * ⟨z.ofLp 0, z.ofLp 1⟩)) := by
  rw [shiftedArg_def]

private noncomputable def toComplexCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  ((PiLp.proj (p := 2) (fun _ : Fin 2 ↦ ℝ) 0).smulRight (1 : ℂ)) +
    ((PiLp.proj (p := 2) (fun _ : Fin 2 ↦ ℝ) 1).smulRight Complex.I)

private lemma toComplexCLM_apply (z : EuclideanSpace ℝ (Fin 2)) :
    toComplexCLM z = ⟨z.ofLp 0, z.ofLp 1⟩ := by apply Complex.ext <;> simp [toComplexCLM]

private lemma norm_toComplexCLM (z : EuclideanSpace ℝ (Fin 2)) : ‖toComplexCLM z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [toComplexCLM_apply, Complex.sq_norm, Complex.normSq_mk, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two]
  simp only [Fin.isValue, Real.norm_eq_abs, sq_abs]; ring

private noncomputable def shiftedArgAuxCLM (θ₀ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  -(Complex.conjCLE.toContinuousLinearMap.comp
    ((ContinuousLinearMap.mulLeftRight ℝ ℂ (Complex.exp (-(θ₀ : ℂ) * Complex.I)) 1).comp
      toComplexCLM))

private lemma shiftedArgAuxCLM_apply (θ₀ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    shiftedArgAuxCLM θ₀ z =
      -starRingEnd ℂ (Complex.exp (-(θ₀ : ℂ) * Complex.I) * ⟨z.ofLp 0, z.ofLp 1⟩) := by
  simp [shiftedArgAuxCLM, toComplexCLM_apply]

private lemma norm_shiftedArgAuxCLM (θ₀ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ‖shiftedArgAuxCLM θ₀ z‖ = ‖z‖ := by
  rw [shiftedArgAuxCLM_apply, norm_neg, RCLike.norm_conj, norm_mul,
    show -(θ₀ : ℂ) * Complex.I = ((-θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, ← toComplexCLM_apply, norm_toComplexCLM]

private lemma shiftedArgAuxCLM_smul_unitCircleMap (θ₀ r θ : ℝ) :
    shiftedArgAuxCLM θ₀ (r • (unitCircleMap θ).1) =
      (r : ℂ) * (Complex.cos ((θ₀ + Real.pi - θ : ℝ) : ℂ) +
        Complex.sin ((θ₀ + Real.pi - θ : ℝ) : ℂ) * Complex.I) := by
  rw [shiftedArgAuxCLM_apply, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring

/-- Polar reconstruction $\|z\|\,\vartheta_{\mathrm{arg}_{\theta_0}(z)} = z$ on $\mathbb{R}^2$. -/
@[grind =] theorem norm_smul_unitCircleMap_shiftedArg (θ₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ • (unitCircleMap (shiftedArg θ₀ z)).1 = z := by
  let w := shiftedArgAuxCLM θ₀ z
  have hsub : θ₀ + Real.pi - shiftedArg θ₀ z = Complex.arg w := by
    rw [shiftedArg_apply, ← shiftedArgAuxCLM_apply]; ring
  have h2 : shiftedArgAuxCLM θ₀ (‖z‖ • (unitCircleMap (shiftedArg θ₀ z)).1) = w := by
    rw [shiftedArgAuxCLM_smul_unitCircleMap, ← Complex.exp_mul_I, hsub,
      ← norm_shiftedArgAuxCLM θ₀ z]
    exact Complex.norm_mul_exp_arg_mul_I w
  have h0 : ‖‖z‖ • (unitCircleMap (shiftedArg θ₀ z)).1 - z‖ = 0 := by
    rw [← norm_shiftedArgAuxCLM θ₀, map_sub, h2, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- For $z \ne 0$, the unit direction at angle `shiftedArg θ₀ z` equals $\|z\|^{-1} z$. -/
theorem unitCircleMap_shiftedArg_eq_inv_norm_smul (θ₀ : ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ≠ 0) : (unitCircleMap (shiftedArg θ₀ z)).1 = ‖z‖⁻¹ • z := by
  calc (unitCircleMap (shiftedArg θ₀ z)).1
      = (‖z‖⁻¹ * ‖z‖) • (unitCircleMap (shiftedArg θ₀ z)).1 := by
        rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
    _ = ‖z‖⁻¹ • z := by rw [mul_smul, norm_smul_unitCircleMap_shiftedArg]

/-- Evaluating `shiftedArg θ₀` on $r\,\vartheta_\theta$ ($r > 0$, $\theta \in [\theta_0, \theta_0 +
2\pi)$) recovers $\theta$. -/
theorem shiftedArg_smul_unitCircleMap {θ₀ r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ico θ₀ (θ₀ + 2 * Real.pi)) :
    shiftedArg θ₀ (r • (unitCircleMap θ).1) = θ := by
  rw [shiftedArg_apply, ← shiftedArgAuxCLM_apply, shiftedArgAuxCLM_smul_unitCircleMap,
    Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩]; ring

/-- For $z \ne 0$, $\mathrm{arg}_{\theta_0}(z)$ lies in $[\theta_0, \theta_0 + 2\pi)$. -/
theorem shiftedArg_mem_Ico (θ₀ : ℝ) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    shiftedArg θ₀ z ∈ Set.Ico θ₀ (θ₀ + 2 * Real.pi) := by
  let θ := toIcoMod Real.two_pi_pos θ₀ (Complex.arg (toComplexCLM z))
  have hθ : θ ∈ Set.Ico θ₀ (θ₀ + 2 * Real.pi) := toIcoMod_mem_Ico Real.two_pi_pos θ₀ _
  have hk : θ = Complex.arg (toComplexCLM z) +
      ((-toIcoDiv Real.two_pi_pos θ₀ (Complex.arg (toComplexCLM z)) : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    linarith [toIcoMod_add_toIcoDiv_mul Real.two_pi_pos θ₀ (Complex.arg (toComplexCLM z))]
  have hz_eq : z = ‖z‖ • (unitCircleMap θ).1 := by
    have hnorm : ‖toComplexCLM z‖ = ‖z‖ := norm_toComplexCLM z
    apply PiLp.ext; intro i; fin_cases i
    · rw [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, unitCircleMap_ofLp_zero, hk,
        Real.cos_add_int_mul_two_pi, ← hnorm]; simp [toComplexCLM_apply]
    · rw [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, unitCircleMap_ofLp_one, hk,
        Real.sin_add_int_mul_two_pi, ← hnorm]; simp [toComplexCLM_apply]
  rw [hz_eq, shiftedArg_smul_unitCircleMap (norm_pos_iff.mpr hz) hθ]; exact hθ

/-- For $z \ne 0$ and $\theta \in [\theta_0, \theta_0 + 2\pi)$, $\mathrm{arg}_{\theta_0}(z) =
\theta$ holds if and only if $z = \|z\|\,\vartheta_\theta$. -/
theorem shiftedArg_eq_iff {θ₀ θ : ℝ} {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0)
    (hθ : θ ∈ Set.Ico θ₀ (θ₀ + 2 * Real.pi)) :
    shiftedArg θ₀ z = θ ↔ z = ‖z‖ • (unitCircleMap θ).1 := by
  refine ⟨fun h ↦ by rw [← h, norm_smul_unitCircleMap_shiftedArg], fun h ↦ ?_⟩
  conv_lhs => rw [h]
  exact shiftedArg_smul_unitCircleMap (norm_pos_iff.mpr hz) hθ

/-- Open fanbeam slit plane $M_{\theta_0}(\lambda) = \{x \in \mathbb{R}^2 \setminus \{\lambda\} \mid
\mathrm{arg}_{\theta_0}(x - \lambda) \ne \theta_0\}$. -/
def fanbeamSlitPlane (θ₀ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ≠ lam ∧ shiftedArg θ₀ (x - lam) ≠ θ₀}

lemma fanbeamSlitPlane_def (θ₀ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    fanbeamSlitPlane θ₀ lam = {x | x ≠ lam ∧ shiftedArg θ₀ (x - lam) ≠ θ₀} := by
  unfold fanbeamSlitPlane; rfl

@[simp, grind =] theorem mem_fanbeamSlitPlane_iff {θ₀ : ℝ} {lam x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ fanbeamSlitPlane θ₀ lam ↔ x ≠ lam ∧ shiftedArg θ₀ (x - lam) ≠ θ₀ := by
  rw [fanbeamSlitPlane_def]; rfl

/-- Membership in `fanbeamSlitPlane θ₀ lam` is equivalent to $x \ne \lambda$ and
$\mathrm{arg}_{\theta_0}(x - \lambda) \in (\theta_0, \theta_0 + 2\pi)$. -/
theorem mem_fanbeamSlitPlane_iff_mem_Ioo {θ₀ : ℝ} {lam x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ fanbeamSlitPlane θ₀ lam ↔
      x ≠ lam ∧ shiftedArg θ₀ (x - lam) ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) := by
  rw [mem_fanbeamSlitPlane_iff]
  refine ⟨fun ⟨hne, harg⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, hmem⟩ ↦ ⟨hne, hmem.1.ne'⟩⟩
  have hIco := shiftedArg_mem_Ico θ₀ (sub_ne_zero.mpr hne)
  exact ⟨lt_of_le_of_ne hIco.1 harg.symm, hIco.2⟩

private lemma mem_fanbeamSlitPlane_iff_shiftedArgAux_mem_slitPlane {θ₀ : ℝ}
    {lam x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ fanbeamSlitPlane θ₀ lam ↔ shiftedArgAuxCLM θ₀ (x - lam) ∈ Complex.slitPlane := by
  rw [mem_fanbeamSlitPlane_iff, Complex.mem_slitPlane_iff_arg, shiftedArg_apply,
    ← shiftedArgAuxCLM_apply]
  have h0 : shiftedArgAuxCLM θ₀ (x - lam) ≠ 0 ↔ x ≠ lam := by
    rw [← norm_ne_zero_iff, norm_shiftedArgAuxCLM, norm_ne_zero_iff, sub_ne_zero]
  rw [h0]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun hc ↦ h2 (by linarith), h1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h2, fun hc ↦ h1 (by linarith)⟩⟩

/-- The fanbeam slit plane $M_{\theta_0}(\lambda)$ is open in $\mathbb{R}^2$. -/
theorem isOpen_fanbeamSlitPlane (θ₀ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    IsOpen (fanbeamSlitPlane θ₀ lam) := by
  rw [show fanbeamSlitPlane θ₀ lam =
      (fun x ↦ shiftedArgAuxCLM θ₀ (x - lam)) ⁻¹' Complex.slitPlane from
    Set.ext fun _ ↦ mem_fanbeamSlitPlane_iff_shiftedArgAux_mem_slitPlane]
  exact Complex.isOpen_slitPlane.preimage
    ((shiftedArgAuxCLM θ₀).continuous.comp (continuous_id.sub continuous_const))

/-- The shifted polar angle $x \mapsto \mathrm{arg}_{\theta_0}(x - \lambda)$ is real-analytic on
`fanbeamSlitPlane θ₀ lam`. -/
theorem contDiffOn_shiftedArg_sub (θ₀ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ ⊤ (fun x ↦ shiftedArg θ₀ (x - lam)) (fanbeamSlitPlane θ₀ lam) := by
  intro x hx
  have hw := mem_fanbeamSlitPlane_iff_shiftedArgAux_mem_slitPlane.mp hx
  have harg_at : ContDiffAt ℝ ⊤ Complex.arg (shiftedArgAuxCLM θ₀ (x - lam)) := by
    rw [show Complex.arg = fun z : ℂ ↦ Complex.imCLM (Complex.log z) by
      ext z; exact (Complex.log_im z).symm]
    exact Complex.imCLM.contDiff.contDiffAt.comp _
      ((Complex.contDiffAt_log hw).restrict_scalars ℝ)
  have haff : ContDiffAt ℝ ⊤ (fun y ↦ shiftedArgAuxCLM θ₀ (y - lam)) x :=
    ((shiftedArgAuxCLM θ₀).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
  have hcomp := (contDiffAt_const (c := θ₀ + Real.pi)).sub (harg_at.comp x haff)
  rw [show (fun y ↦ shiftedArg θ₀ (y - lam)) =
      fun y ↦ (θ₀ + Real.pi) - (Complex.arg ∘ fun z ↦ shiftedArgAuxCLM θ₀ (z - lam)) y by
    ext y; simp [shiftedArg_apply, shiftedArgAuxCLM_apply]]
  exact hcomp.contDiffWithinAt

/-- $x \mapsto \|x - \lambda\|$ is real-analytic (`ContDiffOn ℝ ⊤`) away from $\lambda$. -/
theorem contDiffOn_norm_sub (lam : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ ⊤ (fun x ↦ ‖x - lam‖) {lam}ᶜ :=
  (contDiffOn_id.sub contDiffOn_const).norm ℝ fun _ hx ↦ sub_ne_zero.mpr hx

/-- Polar fanbeam parametrization $\gamma_\lambda^{\mathrm{fan}}(r, t) = \lambda + t\vartheta_r$. -/
noncomputable def fanbeamCurve (lam : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) := lam + p.2 • (unitCircleMap p.1).1

lemma fanbeamCurve_def (lam : EuclideanSpace ℝ (Fin 2)) :
    fanbeamCurve lam = fun p : ℝ × ℝ ↦ lam + p.2 • (unitCircleMap p.1).1 := by
  unfold fanbeamCurve; rfl

@[simp, grind =] theorem fanbeamCurve_apply (lam : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    fanbeamCurve lam p = lam + p.2 • (unitCircleMap p.1).1 := by
  rw [fanbeamCurve_def]

/-- Inverse polar chart $x \mapsto (\mathrm{arg}_{\theta_0}(x - \lambda), \|x - \lambda\|)$. -/
noncomputable def fanbeamInvCurve (θ₀ : ℝ) (lam x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (shiftedArg θ₀ (x - lam), ‖x - lam‖)

lemma fanbeamInvCurve_def (θ₀ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    fanbeamInvCurve θ₀ lam = fun x ↦ (shiftedArg θ₀ (x - lam), ‖x - lam‖) := by
  unfold fanbeamInvCurve; rfl

@[simp, grind =] theorem fanbeamInvCurve_apply (θ₀ : ℝ) (lam x : EuclideanSpace ℝ (Fin 2)) :
    fanbeamInvCurve θ₀ lam x = (shiftedArg θ₀ (x - lam), ‖x - lam‖) := by
  rw [fanbeamInvCurve_def]

/-- `fanbeamInvCurve θ₀ lam` is a left inverse to `fanbeamCurve lam` on
$(\theta_0, \theta_0 + 2\pi) \times (0, \infty)$. -/
theorem leftInvOn_fanbeamCurve (θ₀ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    Set.LeftInvOn (fanbeamInvCurve θ₀ lam) (fanbeamCurve lam)
      (Set.Ioo θ₀ (θ₀ + 2 * Real.pi) ×ˢ Set.Ioi (0 : ℝ)) := by
  rintro ⟨r, t⟩ ⟨hr, ht⟩
  have hnorm_unit : ‖(unitCircleMap r).1‖ = 1 := by simp
  ext
  · simp only [fanbeamInvCurve_apply, fanbeamCurve_apply, add_sub_cancel_left]
    exact shiftedArg_smul_unitCircleMap ht ⟨hr.1.le, hr.2⟩
  · simp only [fanbeamInvCurve_apply, fanbeamCurve_apply, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (le_of_lt ht), hnorm_unit, mul_one]

/-- `fanbeamInvCurve θ₀ lam` is a right inverse to `fanbeamCurve lam` on the slit plane. -/
theorem rightInvOn_fanbeamCurve (θ₀ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    Set.RightInvOn (fanbeamInvCurve θ₀ lam) (fanbeamCurve lam) (fanbeamSlitPlane θ₀ lam) := by
  intro x _
  simp only [fanbeamCurve_apply, fanbeamInvCurve_apply, norm_smul_unitCircleMap_shiftedArg,
    add_sub_cancel]

/-- `fanbeamCurve lam` maps $(\theta_0, \theta_0 + 2\pi) \times (0, \infty)$ bijectively onto
`fanbeamSlitPlane θ₀ lam`. -/
theorem bijOn_fanbeamCurve (θ₀ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    Set.BijOn (fanbeamCurve lam)
      (Set.Ioo θ₀ (θ₀ + 2 * Real.pi) ×ˢ Set.Ioi (0 : ℝ)) (fanbeamSlitPlane θ₀ lam) := by
  refine Set.InvOn.bijOn ⟨leftInvOn_fanbeamCurve θ₀ lam, rightInvOn_fanbeamCurve θ₀ lam⟩ ?_ ?_
  · rintro ⟨r, t⟩ ⟨hr, ht : 0 < t⟩
    rw [mem_fanbeamSlitPlane_iff_mem_Ioo]
    have hsub : fanbeamCurve lam (r, t) - lam = t • (unitCircleMap r).1 := by
      rw [fanbeamCurve_apply, add_sub_cancel_left]
    have hunit_ne : (unitCircleMap r).1 ≠ 0 := fun h ↦ by simpa [h] using (unitCircleMap r).2
    exact ⟨by rw [← sub_ne_zero, hsub]; exact smul_ne_zero (ne_of_gt ht) hunit_ne,
      by rwa [hsub, shiftedArg_smul_unitCircleMap ht ⟨hr.1.le, hr.2⟩]⟩
  · intro x hx
    obtain ⟨hne, hmem⟩ := mem_fanbeamSlitPlane_iff_mem_Ioo.mp hx
    exact ⟨hmem, norm_pos_iff.mpr (sub_ne_zero.mpr hne)⟩

/-- `fanbeamCurve lam` is real-analytic (`ContDiff ℝ ⊤`) on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_fanbeamCurve (lam : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ⊤ (fanbeamCurve lam) := by
  rw [fanbeamCurve_def]
  exact contDiff_const.add (contDiff_snd.smul (contDiff_unitCircleMap_val.comp contDiff_fst))

/-- `fanbeamInvCurve θ₀ lam` is real-analytic (`ContDiffOn ℝ ⊤`) on `fanbeamSlitPlane θ₀ lam`. -/
theorem contDiffOn_fanbeamInvCurve (θ₀ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ ⊤ (fanbeamInvCurve θ₀ lam) (fanbeamSlitPlane θ₀ lam) := by
  rw [fanbeamInvCurve_def]
  exact (contDiffOn_shiftedArg_sub θ₀ lam).prodMk
    ((contDiffOn_norm_sub lam).mono fun _ hx ↦ (mem_fanbeamSlitPlane_iff.mp hx).1)

/-- Bundled `OpenPartialHomeomorph` between $(\theta_0, \theta_0 + 2\pi) \times (0, \infty)$ and
`fanbeamSlitPlane θ₀ lam`. -/
noncomputable def fanbeamPartialHomeomorph (θ₀ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    OpenPartialHomeomorph (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2)) where
  toFun := fanbeamCurve lam
  invFun := fanbeamInvCurve θ₀ lam
  source := Set.Ioo θ₀ (θ₀ + 2 * Real.pi) ×ˢ Set.Ioi (0 : ℝ)
  target := fanbeamSlitPlane θ₀ lam
  map_source' := (bijOn_fanbeamCurve θ₀ lam).mapsTo
  map_target' _ hx := by
    obtain ⟨hne, hmem⟩ := mem_fanbeamSlitPlane_iff_mem_Ioo.mp hx
    exact ⟨hmem, norm_pos_iff.mpr (sub_ne_zero.mpr hne)⟩
  left_inv' := leftInvOn_fanbeamCurve θ₀ lam
  right_inv' := rightInvOn_fanbeamCurve θ₀ lam
  open_source := isOpen_Ioo.prod isOpen_Ioi
  open_target := isOpen_fanbeamSlitPlane θ₀ lam
  continuousOn_toFun := (contDiff_fanbeamCurve lam).continuous.continuousOn
  continuousOn_invFun := (contDiffOn_fanbeamInvCurve θ₀ lam).continuousOn

lemma fanbeamPartialHomeomorph_def (θ₀ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    fanbeamPartialHomeomorph θ₀ lam =
      { toFun := fanbeamCurve lam
        invFun := fanbeamInvCurve θ₀ lam
        source := Set.Ioo θ₀ (θ₀ + 2 * Real.pi) ×ˢ Set.Ioi (0 : ℝ)
        target := fanbeamSlitPlane θ₀ lam
        map_source' := (bijOn_fanbeamCurve θ₀ lam).mapsTo
        map_target' := fun _ hx ↦ by
          obtain ⟨hne, hmem⟩ := mem_fanbeamSlitPlane_iff_mem_Ioo.mp hx
          exact ⟨hmem, norm_pos_iff.mpr (sub_ne_zero.mpr hne)⟩
        left_inv' := leftInvOn_fanbeamCurve θ₀ lam
        right_inv' := rightInvOn_fanbeamCurve θ₀ lam
        open_source := isOpen_Ioo.prod isOpen_Ioi
        open_target := isOpen_fanbeamSlitPlane θ₀ lam
        continuousOn_toFun := (contDiff_fanbeamCurve lam).continuous.continuousOn
        continuousOn_invFun := (contDiffOn_fanbeamInvCurve θ₀ lam).continuousOn } := by
  unfold fanbeamPartialHomeomorph; rfl

@[simp, grind =] theorem fanbeamPartialHomeomorph_apply (θ₀ : ℝ)
    (lam : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    fanbeamPartialHomeomorph θ₀ lam p = fanbeamCurve lam p := by
  rw [fanbeamPartialHomeomorph_def]; rfl

@[simp, grind =] theorem fanbeamPartialHomeomorph_symm_apply (θ₀ : ℝ)
    (lam x : EuclideanSpace ℝ (Fin 2)) :
    (fanbeamPartialHomeomorph θ₀ lam).symm x = fanbeamInvCurve θ₀ lam x := by
  rw [fanbeamPartialHomeomorph_def]; rfl

@[simp, grind =] theorem fanbeamPartialHomeomorph_source (θ₀ : ℝ)
    (lam : EuclideanSpace ℝ (Fin 2)) : (fanbeamPartialHomeomorph θ₀ lam).source =
      Set.Ioo θ₀ (θ₀ + 2 * Real.pi) ×ˢ Set.Ioi (0 : ℝ) := by
  rw [fanbeamPartialHomeomorph_def]

@[simp, grind =] theorem fanbeamPartialHomeomorph_target (θ₀ : ℝ)
    (lam : EuclideanSpace ℝ (Fin 2)) :
    (fanbeamPartialHomeomorph θ₀ lam).target = fanbeamSlitPlane θ₀ lam := by
  rw [fanbeamPartialHomeomorph_def]

/-- Explicit Fréchet derivative of `fanbeamCurve lam` at $p = (r, t)$:
$(dr, dt) \mapsto (t \cdot dr)\,\vartheta_r^\perp + dt\,\vartheta_r$. -/
theorem hasFDerivAt_fanbeamCurve (lam : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    HasFDerivAt (fanbeamCurve lam)
      ((p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (perpUnit2 (unitCircleMap p.1).1) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (unitCircleMap p.1).1) p := by
  rw [fanbeamCurve_def]
  refine ((hasStrictFDerivAt_piLp 2).mpr fun i ↦ ?_).hasFDerivAt
  fin_cases i
  · refine ((hasStrictFDerivAt_const (lam.ofLp 0) p).add
      ((hasStrictFDerivAt_snd (𝕜 := ℝ)).mul ((Real.hasStrictDerivAt_cos p.1).comp_hasStrictFDerivAt
        p (hasStrictFDerivAt_fst (𝕜 := ℝ))))).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun ⟨dr, dt⟩ ↦ by simp [Fin.zero_eta]; ring
  · refine ((hasStrictFDerivAt_const (lam.ofLp 1) p).add
      ((hasStrictFDerivAt_snd (𝕜 := ℝ)).mul ((Real.hasStrictDerivAt_sin p.1).comp_hasStrictFDerivAt
        p (hasStrictFDerivAt_fst (𝕜 := ℝ))))).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun ⟨dr, dt⟩ ↦ by simp [Fin.mk_one]; ring

end ShiftedPolar

end Papers.arxiv_2510_07480
