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

public import Papers.arxiv_2510_07480.ClassicalGeometries
public import Papers.arxiv_2510_07480.FanbeamAnalytic
public import Papers.arxiv_2510_07480.KernelCondition

/-!
# Pairwise Range Conditions and Dense $L^2$ Range for the Exponential Fanbeam Transform

Two-source exponential (`expFanbeamPair`) and conventional (`fanbeamPair`) planar fanbeam projection
pair operators under `IsFanbeamGeometry`, curve independence and exact ray-intersection formulas,
nonexistence of projection kernels for $\mathcal{E}^{\lambda_1, \lambda_2}_\omega$ ($\omega \ne 0$),
and dense $L^2$ range and $\delta$-approximation in $L^2(R_1) \times L^2(R_2)$, formalized under
standard Lean axioms inside `namespace Papers.arxiv_2510_07480`:
1. **Exponential and conventional fanbeam pairs**: `expFanbeamPair` and `fanbeamPair` (sharing ray
   domains, `rayPairMap`, `rayPairDomain`, and `ProjPairLp2`), $\varepsilon > 0$ angular bounds,
   open characterization of `rayPairDomain`, `IsCurveIndependent`, `fanbeamIntersectionMap`
   agreement, and spatial/ray-pair kernel-ratio formulas.
2. **Kernel nonexistence and dense $L^2$ range**: `not_exists_projKernelPair_expFanbeamPair`,
   `not_exists_projKernelPair_expFanbeamPair_swap`, `denseRange_expFanbeamPair_toLp2`,
   `exists_norm_sub_expFanbeamPair_toLp2_le`, and `denseRange_expFanbeamPair_swap_toLp2`.

## Main declarations
- `Papers.arxiv_2510_07480.expFanbeamPair`, `Papers.arxiv_2510_07480.fanbeamPair`,
  `Papers.arxiv_2510_07480.expFanbeamPair_rayPairDomain_eq`,
  `Papers.arxiv_2510_07480.instIsCurveIndependentExpFanbeamPair`,
  `Papers.arxiv_2510_07480.instIsCurveIndependentFanbeamPair`,
  `Papers.arxiv_2510_07480.expFanbeamPair_intersectionMap_eq`,
  `Papers.arxiv_2510_07480.expFanbeamPair_spatialKernelRatio_eq`,
  `Papers.arxiv_2510_07480.expFanbeamPair_rayPairKernelRatio_eq`,
  `Papers.arxiv_2510_07480.quadRayPairDomain_expFanbeamPair_subset_fanbeamQuadDomain`.
- `Papers.arxiv_2510_07480.not_exists_projKernelPair_expFanbeamPair`,
  `Papers.arxiv_2510_07480.not_exists_projKernelPair_expFanbeamPair_swap`,
  `Papers.arxiv_2510_07480.denseRange_expFanbeamPair_toLp2`,
  `Papers.arxiv_2510_07480.exists_norm_sub_expFanbeamPair_toLp2_le`,
  `Papers.arxiv_2510_07480.denseRange_expFanbeamPair_swap_toLp2`.

## Source correspondence
From `Determination_Range_conditions.tex`
(`section_no_condition_for_exponential_fanbeam`):
- `Assumption_Fanbeam_geometry`: `expFanbeamPair`, `fanbeamPair`,
  `expFanbeamPair_first_eval_eq_of_mem_rayDomain`,
  `expFanbeamPair_second_eval_eq_of_mem_rayDomain`,
  `expFanbeamPair_first_rayDomain_subset_Ioo`,
  `expFanbeamPair_second_rayDomain_subset_Ioo`.
- `equ_fanbeam_angle_product_negative`, `equ_fanbeam_angle_product_negative_2`:
  `exists_pos_expFanbeamPair_angle_bounds`.
- `equ_Fanbeam_determining_t`, `equ_fanbeam_X`:
  `expFanbeamPair_first_paramInv_eq`, `expFanbeamPair_second_paramInv_eq`,
  `expFanbeamPair_rayPairDomain_eq`, `isCurveIndependent_expFanbeamPair`,
  `isCurveIndependent_fanbeamPair`, `expFanbeamPair_intersectionMap_eq`.
- `equ_expo_fanbeam_reduced`, `equ_proof_expo_fanbeam_reduced_plugged_in`,
  `equ_proof_non_separable4`:
  `expFanbeamPair_spatialKernelRatio_eq`, `expFanbeamPair_rayPairKernelRatio_eq`,
  `quadRayPairDomain_expFanbeamPair_subset_fanbeamQuadDomain`.
- `thm_no_LPPRC_for_expo_fanbeam`: `not_exists_projKernelPair_expFanbeamPair`.
- `thm_exp_fanbeam_dense_range`: `denseRange_expFanbeamPair_toLp2`,
  `exists_norm_sub_expFanbeamPair_toLp2_le`.

## Formalization Notes
None for the theorem statements in this module.
-/

public section

namespace Papers.arxiv_2510_07480

open MeasureTheory InnerProductSpace TopologicalSpace Set Filter
open scoped Topology Distributions ENNReal NNReal

/-! ### 1. Two-Source Exponential and Conventional Fanbeam Projection Pairs -/
section FanbeamPairs
private lemma inner_perpUnit2_plane (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪perpUnit2 u, v⟫_ℝ = -u 1 * v 0 + u 0 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, perpUnit2_ofLp_zero, perpUnit2_ofLp_one, RCLike.inner_apply,
    RCLike.conj_to_real]; ring

/-- Two-source exponential fanbeam projection pair operator
$\mathcal{E}^{\lambda_1, \lambda_2}_\omega = (\mathcal{E}_{\lambda_1, \omega},
\mathcal{E}_{\lambda_2, \omega})$ on $\Omega$. -/
noncomputable def expFanbeamPair (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) (ω : ℝ)
    (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) : ProjPairOperator Ω where
  first := expFanbeamSingleProj Ω (fanbeamBaseAngle lam₁ lam₂) lam₁ ω
    hΩ.isBounded hΩ.isConnected hΩ.closure_subset_fanbeamSlitPlane_left
  second := expFanbeamSingleProj Ω (fanbeamBaseAngle lam₁ lam₂) lam₂ ω
    hΩ.isBounded hΩ.isConnected hΩ.closure_subset_fanbeamSlitPlane_right

/-- Conventional two-source fanbeam projection pair operator
$\mathcal{F}^{\lambda_1, \lambda_2} = (\mathcal{F}_{\lambda_1}, \mathcal{F}_{\lambda_2})$ on
$\Omega$, defined as `expFanbeamPair` at $\omega = 0$. -/
noncomputable def fanbeamPair (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2))
    (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) : ProjPairOperator Ω :=
  expFanbeamPair Ω lam₁ lam₂ 0 hΩ

section ExpFanbeamPairAPI
variable (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) (ω : ℝ)
  (hΩ : IsFanbeamGeometry Ω lam₁ lam₂)

lemma expFanbeamPair_def :
    (expFanbeamPair Ω lam₁ lam₂ ω hΩ).first =
      expFanbeamSingleProj Ω (fanbeamBaseAngle lam₁ lam₂) lam₁ ω
        hΩ.isBounded hΩ.isConnected hΩ.closure_subset_fanbeamSlitPlane_left ∧
    (expFanbeamPair Ω lam₁ lam₂ ω hΩ).second =
      expFanbeamSingleProj Ω (fanbeamBaseAngle lam₁ lam₂) lam₂ ω
        hΩ.isBounded hΩ.isConnected hΩ.closure_subset_fanbeamSlitPlane_right := by
  unfold expFanbeamPair; exact ⟨rfl, rfl⟩

@[simp, grind =] theorem expFanbeamPair_first :
    (expFanbeamPair Ω lam₁ lam₂ ω hΩ).first =
      expFanbeamSingleProj Ω (fanbeamBaseAngle lam₁ lam₂) lam₁ ω
        hΩ.isBounded hΩ.isConnected hΩ.closure_subset_fanbeamSlitPlane_left := by
  unfold expFanbeamPair; rfl

@[simp, grind =] theorem expFanbeamPair_second :
    (expFanbeamPair Ω lam₁ lam₂ ω hΩ).second =
      expFanbeamSingleProj Ω (fanbeamBaseAngle lam₁ lam₂) lam₂ ω
        hΩ.isBounded hΩ.isConnected hΩ.closure_subset_fanbeamSlitPlane_right := by
  unfold expFanbeamPair; rfl

lemma fanbeamPair_def : fanbeamPair Ω lam₁ lam₂ hΩ = expFanbeamPair Ω lam₁ lam₂ 0 hΩ := by
  unfold fanbeamPair; rfl

@[simp, grind =] theorem fanbeamPair_first :
    (fanbeamPair Ω lam₁ lam₂ hΩ).first =
      fanbeamSingleProj Ω (fanbeamBaseAngle lam₁ lam₂) lam₁
        hΩ.isBounded hΩ.isConnected hΩ.closure_subset_fanbeamSlitPlane_left := by
  rw [fanbeamPair_def, expFanbeamPair_first, fanbeamSingleProj_def]

@[simp, grind =] theorem fanbeamPair_second :
    (fanbeamPair Ω lam₁ lam₂ hΩ).second =
      fanbeamSingleProj Ω (fanbeamBaseAngle lam₁ lam₂) lam₂
        hΩ.isBounded hΩ.isConnected hΩ.closure_subset_fanbeamSlitPlane_right := by
  rw [fanbeamPair_def, expFanbeamPair_second, fanbeamSingleProj_def]

/-- `expFanbeamPair` and `fanbeamPair` share the exact same first ray domain. -/
theorem expFanbeamPair_first_rayDomain_eq_fanbeamPair :
    (expFanbeamPair Ω lam₁ lam₂ ω hΩ).first.rayDomain =
      (fanbeamPair Ω lam₁ lam₂ hΩ).first.rayDomain := by
  simp

/-- `expFanbeamPair` and `fanbeamPair` share the exact same second ray domain. -/
theorem expFanbeamPair_second_rayDomain_eq_fanbeamPair :
    (expFanbeamPair Ω lam₁ lam₂ ω hΩ).second.rayDomain =
      (fanbeamPair Ω lam₁ lam₂ hΩ).second.rayDomain := by
  simp

/-- `expFanbeamPair` and `fanbeamPair` share the exact same `rayPairMap`. -/
theorem expFanbeamPair_rayPairMap_eq_fanbeamPair :
    (expFanbeamPair Ω lam₁ lam₂ ω hΩ).rayPairMap = (fanbeamPair Ω lam₁ lam₂ hΩ).rayPairMap := by
  ext x : 1; simp [ProjPairOperator.rayPairMap_apply]

/-- `expFanbeamPair` and `fanbeamPair` share the exact same `rayPairDomain`. -/
theorem expFanbeamPair_rayPairDomain_eq_fanbeamPair :
    (expFanbeamPair Ω lam₁ lam₂ ω hΩ).rayPairDomain =
      (fanbeamPair Ω lam₁ lam₂ hΩ).rayPairDomain := by
  rw [ProjPairOperator.rayPairDomain_def, ProjPairOperator.rayPairDomain_def,
    expFanbeamPair_rayPairMap_eq_fanbeamPair]

/-- `expFanbeamPair` and `fanbeamPair` share the exact same product $L^2$ codomain. -/
theorem projPairLp2_expFanbeamPair_eq_fanbeamPair :
    ProjPairLp2 (expFanbeamPair Ω lam₁ lam₂ ω hΩ) = ProjPairLp2 (fanbeamPair Ω lam₁ lam₂ hΩ) := by
  rw [ProjPairLp2_def, ProjPairLp2_def, expFanbeamPair_first_rayDomain_eq_fanbeamPair,
    expFanbeamPair_second_rayDomain_eq_fanbeamPair]

/-- Swapped `expFanbeamPair` and `fanbeamPair` share the exact same product $L^2$ codomain. -/
theorem projPairLp2_expFanbeamPair_swap_eq_fanbeamPair_swap :
    ProjPairLp2 (expFanbeamPair Ω lam₁ lam₂ ω hΩ).swap =
      ProjPairLp2 (fanbeamPair Ω lam₁ lam₂ hΩ).swap := by
  rw [ProjPairLp2_def, ProjPairLp2_def, ProjPairOperator.swap_first, ProjPairOperator.swap_second,
    ProjPairOperator.swap_first, ProjPairOperator.swap_second,
    expFanbeamPair_first_rayDomain_eq_fanbeamPair, expFanbeamPair_second_rayDomain_eq_fanbeamPair]
end ExpFanbeamPairAPI

section FanbeamPairGeometry
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)} {ω : ℝ}

/-- First component of `expFanbeamPair` on $R_1$ agrees with `expFanbeamTransform`. -/
theorem expFanbeamPair_first_eval_eq_of_mem_rayDomain (hΩ : IsFanbeamGeometry Ω lam₁ lam₂)
    (f : 𝓓(Ω, ℝ)) {r : ℝ} (hr : r ∈ (expFanbeamPair Ω lam₁ lam₂ ω hΩ).first.rayDomain) :
    (expFanbeamPair Ω lam₁ lam₂ ω hΩ).first.eval f r = expFanbeamTransform lam₁ ω f r := by
  rw [expFanbeamPair_first] at hr ⊢
  exact expFanbeamSingleProj_eval_eq_of_mem_rayDomain _ _ _ _ _ _ _ f hr

/-- Evaluating the second component of `expFanbeamPair` on $R_2$ agrees with
`expFanbeamTransform`. -/
theorem expFanbeamPair_second_eval_eq_of_mem_rayDomain (hΩ : IsFanbeamGeometry Ω lam₁ lam₂)
    (f : 𝓓(Ω, ℝ)) {r : ℝ} (hr : r ∈ (expFanbeamPair Ω lam₁ lam₂ ω hΩ).second.rayDomain) :
    (expFanbeamPair Ω lam₁ lam₂ ω hΩ).second.eval f r = expFanbeamTransform lam₂ ω f r := by
  rw [expFanbeamPair_second] at hr ⊢
  exact expFanbeamSingleProj_eval_eq_of_mem_rayDomain _ _ _ _ _ _ _ f hr

/-- Evaluating the first component of `fanbeamPair` on $R_1$ agrees with `fanbeamTransform`. -/
theorem fanbeamPair_first_eval_eq_of_mem_rayDomain (hΩ : IsFanbeamGeometry Ω lam₁ lam₂)
    (f : 𝓓(Ω, ℝ)) {r : ℝ} (hr : r ∈ (fanbeamPair Ω lam₁ lam₂ hΩ).first.rayDomain) :
    (fanbeamPair Ω lam₁ lam₂ hΩ).first.eval f r = fanbeamTransform lam₁ f r := by
  rw [fanbeamPair_first] at hr ⊢
  exact fanbeamSingleProj_eval_eq_of_mem_rayDomain _ _ _ _ _ _ f hr

/-- Evaluating the second component of `fanbeamPair` on $R_2$ agrees with `fanbeamTransform`. -/
theorem fanbeamPair_second_eval_eq_of_mem_rayDomain (hΩ : IsFanbeamGeometry Ω lam₁ lam₂)
    (f : 𝓓(Ω, ℝ)) {r : ℝ} (hr : r ∈ (fanbeamPair Ω lam₁ lam₂ hΩ).second.rayDomain) :
    (fanbeamPair Ω lam₁ lam₂ hΩ).second.eval f r = fanbeamTransform lam₂ f r := by
  rw [fanbeamPair_second] at hr ⊢
  exact fanbeamSingleProj_eval_eq_of_mem_rayDomain _ _ _ _ _ _ f hr

/-- First ray domain $R_1 \subseteq (\theta_0 + \pi/2, \theta_0 + 3\pi/2)$ for `expFanbeamPair`. -/
theorem expFanbeamPair_first_rayDomain_subset_Ioo (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    (expFanbeamPair Ω lam₁ lam₂ ω hΩ).first.rayDomain ⊆
      Set.Ioo (fanbeamBaseAngle lam₁ lam₂ + Real.pi / 2)
        (fanbeamBaseAngle lam₁ lam₂ + 3 * Real.pi / 2) := by
  rw [expFanbeamPair_first, expFanbeamSingleProj_rayDomain]; rintro _ ⟨x, hxΩ, rfl⟩
  exact shiftedArg_sub_left_mem_Ioo_of_mem_fanbeamHalfPlane (hΩ.subset_fanbeamHalfPlane hxΩ)

/-- Second ray domain $R_2 \subseteq (\theta_0 + \pi/2, \theta_0 + 3\pi/2)$ for `expFanbeamPair`. -/
theorem expFanbeamPair_second_rayDomain_subset_Ioo (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    (expFanbeamPair Ω lam₁ lam₂ ω hΩ).second.rayDomain ⊆
      Set.Ioo (fanbeamBaseAngle lam₁ lam₂ + Real.pi / 2)
        (fanbeamBaseAngle lam₁ lam₂ + 3 * Real.pi / 2) := by
  rw [expFanbeamPair_second, expFanbeamSingleProj_rayDomain]; rintro _ ⟨x, hxΩ, rfl⟩
  exact shiftedArg_sub_right_mem_Ioo_of_mem_fanbeamHalfPlane (hΩ.subset_fanbeamHalfPlane hxΩ)

/-- Uniform $\varepsilon > 0$ angular separation bounds on $\Omega$, $\Upsilon$, $R_1$, and $R_2$
for `expFanbeamPair`. -/
theorem exists_pos_expFanbeamPair_angle_bounds (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    ∃ ε > 0,
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪perpUnit2 (unitCircleMap ((expFanbeamPair Ω lam₁ lam₂ ω hΩ).first.rayInv x)).1,
          (unitCircleMap ((expFanbeamPair Ω lam₁ lam₂ ω hΩ).second.rayInv x)).1⟫_ℝ < -ε ∧
        ε < ⟪perpUnit2 (unitCircleMap ((expFanbeamPair Ω lam₁ lam₂ ω hΩ).first.rayInv x)).1,
          lam₂ - lam₁⟫_ℝ ∧
        ε < ⟪perpUnit2 (unitCircleMap ((expFanbeamPair Ω lam₁ lam₂ ω hΩ).second.rayInv x)).1,
          lam₂ - lam₁⟫_ℝ) ∧
      (∀ q ∈ (expFanbeamPair Ω lam₁ lam₂ ω hΩ).rayPairDomain,
        ⟪perpUnit2 (unitCircleMap q.1).1, (unitCircleMap q.2).1⟫_ℝ < -ε) ∧
      (∀ r₁ ∈ (expFanbeamPair Ω lam₁ lam₂ ω hΩ).first.rayDomain,
        ε < ⟪perpUnit2 (unitCircleMap r₁).1, lam₂ - lam₁⟫_ℝ) ∧
      (∀ r₂ ∈ (expFanbeamPair Ω lam₁ lam₂ ω hΩ).second.rayDomain,
        ε < ⟪perpUnit2 (unitCircleMap r₂).1, lam₂ - lam₁⟫_ℝ) := by
  let P := expFanbeamPair Ω lam₁ lam₂ ω hΩ
  obtain ⟨ε, hε, hbds⟩ := exists_pos_fanbeam_angle_bounds hΩ
  have hx_bds : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪perpUnit2 (unitCircleMap (P.first.rayInv x)).1,
        (unitCircleMap (P.second.rayInv x)).1⟫_ℝ < -ε ∧
      ε < ⟪perpUnit2 (unitCircleMap (P.first.rayInv x)).1, lam₂ - lam₁⟫_ℝ ∧
      ε < ⟪perpUnit2 (unitCircleMap (P.second.rayInv x)).1, lam₂ - lam₁⟫_ℝ := fun x hx ↦ by
    simpa [P] using hbds x (subset_closure hx)
  refine ⟨ε, hε, hx_bds, fun _ hq ↦ ?_, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (ProjPairOperator.mem_rayPairDomain_iff _).mp hq
    rw [ProjPairOperator.rayPairMap_apply]
    exact (hx_bds x hx).1
  · intro r₁ hr₁; rw [← P.first.image_rayInv_eq_rayDomain] at hr₁
    obtain ⟨x, hx, rfl⟩ := hr₁; exact (hx_bds x hx).2.1
  · intro r₂ hr₂; rw [← P.second.image_rayInv_eq_rayDomain] at hr₂
    obtain ⟨x, hx, rfl⟩ := hr₂; exact (hx_bds x hx).2.2

/-- First-source ray distance $\tau_1(x)$ in terms of $(\rho_1(x), \rho_2(x))$ on $\Omega$. -/
theorem expFanbeamPair_first_paramInv_eq (hΩ : IsFanbeamGeometry Ω lam₁ lam₂)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    (expFanbeamPair Ω lam₁ lam₂ ω hΩ).first.paramInv x =
      -⟪perpUnit2 (unitCircleMap ((expFanbeamPair Ω lam₁ lam₂ ω hΩ).second.rayInv x)).1,
        lam₂ - lam₁⟫_ℝ /
      ⟪perpUnit2 (unitCircleMap ((expFanbeamPair Ω lam₁ lam₂ ω hΩ).first.rayInv x)).1,
        (unitCircleMap ((expFanbeamPair Ω lam₁ lam₂ ω hΩ).second.rayInv x)).1⟫_ℝ := by
  simpa using norm_sub_left_eq_of_mem_fanbeamHalfPlane (hΩ.subset_fanbeamHalfPlane hx)

/-- Second-source ray distance $\tau_2(x)$ in terms of $(\rho_1(x), \rho_2(x))$ on $\Omega$. -/
theorem expFanbeamPair_second_paramInv_eq (hΩ : IsFanbeamGeometry Ω lam₁ lam₂)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    (expFanbeamPair Ω lam₁ lam₂ ω hΩ).second.paramInv x =
      -⟪perpUnit2 (unitCircleMap ((expFanbeamPair Ω lam₁ lam₂ ω hΩ).first.rayInv x)).1,
        lam₂ - lam₁⟫_ℝ /
      ⟪perpUnit2 (unitCircleMap ((expFanbeamPair Ω lam₁ lam₂ ω hΩ).first.rayInv x)).1,
        (unitCircleMap ((expFanbeamPair Ω lam₁ lam₂ ω hΩ).second.rayInv x)).1⟫_ℝ := by
  simpa using norm_sub_right_eq_of_mem_fanbeamHalfPlane (hΩ.subset_fanbeamHalfPlane hx)

private lemma inner_perpUnit2_lt_zero_of_Ioo_lt' {θ₀ r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2))
    (hr₂ : r₂ ∈ Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2)) (hlt : r₂ < r₁) :
    ⟪perpUnit2 (unitCircleMap r₁).1, (unitCircleMap r₂).1⟫_ℝ < 0 := by
  rw [inner_perpUnit2_unitCircleMap_eq_sin, show r₂ - r₁ = -(r₁ - r₂) by ring, Real.sin_neg,
    neg_lt_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hr₁.2, hr₂.1])

private lemma inner_perpUnit2_sub_pos_of_mem_Ioo {lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)}
    (hne : lam₁ ≠ lam₂) {r : ℝ}
    (hr : r ∈ Set.Ioo (fanbeamBaseAngle lam₁ lam₂ + Real.pi / 2)
      (fanbeamBaseAngle lam₁ lam₂ + 3 * Real.pi / 2)) :
    0 < ⟪perpUnit2 (unitCircleMap r).1, lam₂ - lam₁⟫_ℝ := by
  let θ₀ := fanbeamBaseAngle lam₁ lam₂
  rw [sub_eq_neg_norm_smul_perpUnit2_fanbeamBaseAngle hne, neg_smul, ← smul_neg, inner_smul_right,
    inner_neg_right, inner_perpUnit2_perpUnit2, inner_unitCircleMap_eq_cos,
    show r - θ₀ = (r - θ₀ - Real.pi) + Real.pi by ring, Real.cos_add_pi, neg_neg]
  exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.1], by linarith [hr.2]⟩)

private lemma eq_zero_of_inner_perpUnit2_eq_zero {u₁ u₂ v : EuclideanSpace ℝ (Fin 2)}
    (hden : ⟪perpUnit2 u₁, u₂⟫_ℝ ≠ 0) (h₁ : ⟪perpUnit2 u₁, v⟫_ℝ = 0)
    (h₂ : ⟪perpUnit2 u₂, v⟫_ℝ = 0) : v = 0 := by
  rw [inner_perpUnit2_plane] at hden h₁ h₂
  apply PiLp.ext; intro i; fin_cases i
  · exact (mul_eq_zero.mp (show (-u₁ 1 * u₂ 0 + u₁ 0 * u₂ 1) * v 0 = 0 by
      linear_combination u₂ 0 * h₁ - u₁ 0 * h₂)).resolve_left hden
  · exact (mul_eq_zero.mp (show (-u₁ 1 * u₂ 0 + u₁ 0 * u₂ 1) * v 1 = 0 by
      linear_combination u₂ 1 * h₁ - u₁ 1 * h₂)).resolve_left hden

/-- Exact open characterization of $\Upsilon = \mathrm{rayPairDomain}$ for `expFanbeamPair`. -/
theorem expFanbeamPair_rayPairDomain_eq (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    (expFanbeamPair Ω lam₁ lam₂ ω hΩ).rayPairDomain =
      {q : ℝ × ℝ | q.1 ∈ Set.Ioo (fanbeamBaseAngle lam₁ lam₂ + Real.pi / 2)
          (fanbeamBaseAngle lam₁ lam₂ + 3 * Real.pi / 2) ∧
        q.2 ∈ Set.Ioo (fanbeamBaseAngle lam₁ lam₂ + Real.pi / 2)
          (fanbeamBaseAngle lam₁ lam₂ + 3 * Real.pi / 2) ∧
        q.2 < q.1 ∧ fanbeamIntersectionMap lam₁ lam₂ q ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))} := by
  let θ₀ := fanbeamBaseAngle lam₁ lam₂; let P := expFanbeamPair Ω lam₁ lam₂ ω hΩ
  ext ⟨r₁, r₂⟩; simp only [ProjPairOperator.mem_rayPairDomain_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨hr₁, hr₂, hlt, hxΩ⟩ ↦ ?_⟩
  · rintro ⟨x, hxΩ, hmap⟩; have hxH := hΩ.subset_fanbeamHalfPlane hxΩ
    have hr₁_eq : shiftedArg θ₀ (x - lam₁) = r₁ := by simpa [P, θ₀] using congrArg Prod.fst hmap
    have hr₂_eq : shiftedArg θ₀ (x - lam₂) = r₂ := by simpa [P, θ₀] using congrArg Prod.snd hmap
    rw [← hr₁_eq, ← hr₂_eq]
    exact ⟨shiftedArg_sub_left_mem_Ioo_of_mem_fanbeamHalfPlane hxH,
      shiftedArg_sub_right_mem_Ioo_of_mem_fanbeamHalfPlane hxH,
      shiftedArg_sub_right_lt_left_of_mem_fanbeamHalfPlane hxH,
      by rwa [fanbeamIntersectionMap_shiftedArg_eq_self hxH]⟩
  · have hden := inner_perpUnit2_lt_zero_of_Ioo_lt' hr₁ hr₂ hlt
    have ha₁ := inner_perpUnit2_sub_pos_of_mem_Ioo hΩ.ne hr₁
    have ha₂ := inner_perpUnit2_sub_pos_of_mem_Ioo hΩ.ne hr₂
    let u₁ := (unitCircleMap r₁).1; let u₂ := (unitCircleMap r₂).1; let Δ := lam₂ - lam₁
    let t₁ := -⟪perpUnit2 u₂, Δ⟫_ℝ / ⟪perpUnit2 u₁, u₂⟫_ℝ
    let t₂ := -⟪perpUnit2 u₁, Δ⟫_ℝ / ⟪perpUnit2 u₁, u₂⟫_ℝ
    have ht₁_pos : 0 < t₁ := div_pos_of_neg_of_neg (neg_neg_of_pos ha₂) hden
    have ht₂_pos : 0 < t₂ := div_pos_of_neg_of_neg (neg_neg_of_pos ha₁) hden
    have hnt₁ : -t₁ = ⟪perpUnit2 u₂, Δ⟫_ℝ / ⟪perpUnit2 u₁, u₂⟫_ℝ := by
      simp only [t₁, neg_div, neg_neg]
    have hdiff : t₁ • u₁ - t₂ • u₂ = Δ := by
      refine sub_eq_zero.mp (eq_zero_of_inner_perpUnit2_eq_zero hden.ne ?_ ?_)
      · rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
          inner_perpUnit2_left, mul_zero, zero_sub, div_mul_cancel₀ _ hden.ne]; ring
      · rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
          inner_perpUnit2_left, mul_zero, sub_zero, inner_perpUnit2_swap, real_inner_comm,
          mul_neg, ← neg_mul, hnt₁, div_mul_cancel₀ _ hden.ne, sub_self]
    let x := fanbeamIntersectionMap lam₁ lam₂ (r₁, r₂)
    have hx_lam₁ : x - lam₁ = t₁ • u₁ := by
      change fanbeamIntersectionMap lam₁ lam₂ (r₁, r₂) - lam₁ = t₁ • u₁
      rw [fanbeamIntersectionMap_apply, sub_sub_cancel_left, ← neg_smul, ← neg_div]
    have hx_lam₂ : x - lam₂ = t₂ • u₂ := by
      calc x - lam₂ = (x - lam₁) - Δ := by simp [Δ]
        _ = t₁ • u₁ - (t₁ • u₁ - t₂ • u₂) := by rw [hx_lam₁, hdiff]
        _ = t₂ • u₂ := by abel
    refine ⟨x, hxΩ, Prod.ext ?_ ?_⟩
    · simp only [ProjPairOperator.rayPairMap_apply, expFanbeamPair_first,
        expFanbeamSingleProj_rayInv, hx_lam₁]
      exact shiftedArg_smul_unitCircleMap ht₁_pos
        ⟨by linarith [hr₁.1, Real.pi_pos], by linarith [hr₁.2, Real.pi_pos]⟩
    · simp only [ProjPairOperator.rayPairMap_apply, expFanbeamPair_second,
        expFanbeamSingleProj_rayInv, hx_lam₂]
      exact shiftedArg_smul_unitCircleMap ht₂_pos
        ⟨by linarith [hr₂.1, Real.pi_pos], by linarith [hr₂.2, Real.pi_pos]⟩

/-- Two-source exponential fanbeam projection pairs satisfy `IsCurveIndependent`. -/
theorem isCurveIndependent_expFanbeamPair (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    IsCurveIndependent (expFanbeamPair Ω lam₁ lam₂ ω hΩ) := by
  let θ₀ := fanbeamBaseAngle lam₁ lam₂; let P := expFanbeamPair Ω lam₁ lam₂ ω hΩ
  let U₀ : Set (ℝ × ℝ) := {q | q.1 ∈ Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2) ∧
    q.2 ∈ Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2) ∧ q.2 < q.1}
  have hU₀_open : IsOpen U₀ := (isOpen_Ioo.preimage continuous_fst).inter <|
    (isOpen_Ioo.preimage continuous_snd).inter (isOpen_lt continuous_snd continuous_fst)
  have hX_U₀ : ContDiffOn ℝ ⊤ (fanbeamIntersectionMap lam₁ lam₂) U₀ :=
    (contDiffOn_fanbeamIntersectionMap lam₁ lam₂).mono fun _ hq ↦
      (inner_perpUnit2_lt_zero_of_Ioo_lt' hq.1 hq.2.1 hq.2.2).ne
  have hΥ_eq : P.rayPairDomain =
      U₀ ∩ fanbeamIntersectionMap lam₁ lam₂ ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [expFanbeamPair_rayPairDomain_eq hΩ]; ext q; simp [U₀, θ₀, and_assoc]
  rw [P.isCurveIndependent_iff_exists_contDiffOn_leftInv]
  refine ⟨hΥ_eq ▸ hX_U₀.continuousOn.isOpen_inter_preimage hU₀_open Ω.isOpen,
    fanbeamIntersectionMap lam₁ lam₂, (hX_U₀.of_le le_top).mono (hΥ_eq ▸ inter_subset_left),
    fun x hx ↦ ?_⟩
  simpa [P] using fanbeamIntersectionMap_shiftedArg_eq_self (hΩ.subset_fanbeamHalfPlane hx)

/-- Typeclass instance registering `IsCurveIndependent` for `expFanbeamPair`. -/
instance instIsCurveIndependentExpFanbeamPair (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    IsCurveIndependent (expFanbeamPair Ω lam₁ lam₂ ω hΩ) := isCurveIndependent_expFanbeamPair hΩ

/-- Conventional two-source fanbeam projection pairs satisfy `IsCurveIndependent`. -/
theorem isCurveIndependent_fanbeamPair (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    IsCurveIndependent (fanbeamPair Ω lam₁ lam₂ hΩ) := by
  rw [fanbeamPair_def]; exact isCurveIndependent_expFanbeamPair (ω := 0) hΩ

/-- Typeclass instance registering `IsCurveIndependent` for `fanbeamPair`. -/
instance instIsCurveIndependentFanbeamPair (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    IsCurveIndependent (fanbeamPair Ω lam₁ lam₂ hΩ) := isCurveIndependent_fanbeamPair hΩ

/-- On $\Upsilon$, `(expFanbeamPair Ω lam₁ lam₂ ω hΩ).intersectionMap` agrees with
`fanbeamIntersectionMap lam₁ lam₂`. -/
theorem expFanbeamPair_intersectionMap_eq (hΩ : IsFanbeamGeometry Ω lam₁ lam₂)
    {q : ℝ × ℝ} (hq : q ∈ (expFanbeamPair Ω lam₁ lam₂ ω hΩ).rayPairDomain) :
    (expFanbeamPair Ω lam₁ lam₂ ω hΩ).intersectionMap q = fanbeamIntersectionMap lam₁ lam₂ q :=
  ((expFanbeamPair Ω lam₁ lam₂ ω hΩ).intersectionMap_eq_of_leftInvOn
    (fun x hx ↦ by
      simpa using fanbeamIntersectionMap_shiftedArg_eq_self (hΩ.subset_fanbeamHalfPlane hx))
    hq).symm

/-- On $\Upsilon$, `(fanbeamPair Ω lam₁ lam₂ hΩ).intersectionMap` agrees with
`fanbeamIntersectionMap lam₁ lam₂`. -/
theorem fanbeamPair_intersectionMap_eq (hΩ : IsFanbeamGeometry Ω lam₁ lam₂)
    {q : ℝ × ℝ} (hq : q ∈ (fanbeamPair Ω lam₁ lam₂ hΩ).rayPairDomain) :
    (fanbeamPair Ω lam₁ lam₂ hΩ).intersectionMap q = fanbeamIntersectionMap lam₁ lam₂ q :=
  ((fanbeamPair Ω lam₁ lam₂ hΩ).intersectionMap_eq_of_leftInvOn
    (fun x hx ↦ by
      simpa using fanbeamIntersectionMap_shiftedArg_eq_self (hΩ.subset_fanbeamHalfPlane hx))
    hq).symm

/-- Spatial kernel ratio formula on $\Omega$ for `expFanbeamPair`. -/
theorem expFanbeamPair_spatialKernelRatio_eq (hΩ : IsFanbeamGeometry Ω lam₁ lam₂)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    (expFanbeamPair Ω lam₁ lam₂ ω hΩ).spatialKernelRatio x =
      Real.exp (ω * (‖x - lam₁‖ - ‖x - lam₂‖)) * (‖x - lam₂‖ / ‖x - lam₁‖) := by
  have hxH := hΩ.subset_fanbeamHalfPlane hx
  have hn₁ := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne_left_of_mem_fanbeamHalfPlane hxH))
  have hn₂ := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne_right_of_mem_fanbeamHalfPlane hxH))
  rw [ProjPairOperator.spatialKernelRatio_apply, expFanbeamPair_first, expFanbeamPair_second,
    expFanbeamSingleProj_spatialWeight, expFanbeamSingleProj_spatialWeight,
    abs_planarInvJacDet_expFanbeamSingleProj_symm _ _ _ _ _ _ _ hx,
    abs_planarInvJacDet_expFanbeamSingleProj_symm _ _ _ _ _ _ _ hx, mul_sub, Real.exp_sub]
  field_simp [Real.exp_ne_zero]

/-- Spatial kernel ratio formula on $\Omega$ for `fanbeamPair`. -/
theorem fanbeamPair_spatialKernelRatio_eq (hΩ : IsFanbeamGeometry Ω lam₁ lam₂)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    (fanbeamPair Ω lam₁ lam₂ hΩ).spatialKernelRatio x = ‖x - lam₂‖ / ‖x - lam₁‖ := by
  rw [fanbeamPair_def]; simpa using expFanbeamPair_spatialKernelRatio_eq (ω := 0) hΩ hx

/-- Ray-pair kernel ratio formula on $\Upsilon$ for `expFanbeamPair`. -/
theorem expFanbeamPair_rayPairKernelRatio_eq (hΩ : IsFanbeamGeometry Ω lam₁ lam₂)
    {q : ℝ × ℝ} (hq : q ∈ (expFanbeamPair Ω lam₁ lam₂ ω hΩ).rayPairDomain) :
    (expFanbeamPair Ω lam₁ lam₂ ω hΩ).rayPairKernelRatio q =
      Real.exp ((ω / ⟪perpUnit2 (unitCircleMap q.1).1, (unitCircleMap q.2).1⟫_ℝ) *
        ⟪perpUnit2 (unitCircleMap q.1).1 - perpUnit2 (unitCircleMap q.2).1, lam₂ - lam₁⟫_ℝ) *
        (⟪perpUnit2 (unitCircleMap q.1).1, lam₂ - lam₁⟫_ℝ /
          ⟪perpUnit2 (unitCircleMap q.2).1, lam₂ - lam₁⟫_ℝ) := by
  let P := expFanbeamPair Ω lam₁ lam₂ ω hΩ
  have hxΩ := P.intersectionMap_mem_domain hq; have hxH := hΩ.subset_fanbeamHalfPlane hxΩ
  have hr₁ : shiftedArg (fanbeamBaseAngle lam₁ lam₂) (P.intersectionMap q - lam₁) = q.1 := by
    simpa [P] using P.first_rayInv_intersectionMap hq
  have hr₂ : shiftedArg (fanbeamBaseAngle lam₁ lam₂) (P.intersectionMap q - lam₂) = q.2 := by
    simpa [P] using P.second_rayInv_intersectionMap hq
  have ht₁ := norm_sub_left_eq_of_mem_fanbeamHalfPlane hxH
  have ht₂ := norm_sub_right_eq_of_mem_fanbeamHalfPlane hxH
  rw [hr₁, hr₂] at ht₁ ht₂
  have hden : ⟪perpUnit2 (unitCircleMap q.1).1, (unitCircleMap q.2).1⟫_ℝ ≠ 0 := by
    have hneg := inner_perpUnit2_shiftedArg_neg_of_mem_fanbeamHalfPlane hxH
    rw [hr₁, hr₂] at hneg; exact hneg.ne
  have ha₂ : ⟪perpUnit2 (unitCircleMap q.2).1, lam₂ - lam₁⟫_ℝ ≠ 0 := by
    have hpos := inner_perpUnit2_shiftedArg_right_pos_of_mem_fanbeamHalfPlane hxH
    rw [hr₂] at hpos; exact hpos.ne'
  rw [P.rayPairKernelRatio_apply, expFanbeamPair_spatialKernelRatio_eq hΩ hxΩ, ht₁, ht₂,
    inner_sub_left]
  congr 1
  · congr 1; field_simp; ring
  · field_simp

/-- Ray-pair kernel ratio formula on $\Upsilon$ for `fanbeamPair`. -/
theorem fanbeamPair_rayPairKernelRatio_eq (hΩ : IsFanbeamGeometry Ω lam₁ lam₂)
    {q : ℝ × ℝ} (hq : q ∈ (fanbeamPair Ω lam₁ lam₂ hΩ).rayPairDomain) :
    (fanbeamPair Ω lam₁ lam₂ hΩ).rayPairKernelRatio q =
      ⟪perpUnit2 (unitCircleMap q.1).1, lam₂ - lam₁⟫_ℝ /
        ⟪perpUnit2 (unitCircleMap q.2).1, lam₂ - lam₁⟫_ℝ := by
  have hq' : q ∈ (expFanbeamPair Ω lam₁ lam₂ 0 hΩ).rayPairDomain := by rwa [← fanbeamPair_def]
  rw [ProjPairOperator.rayPairKernelRatio_apply, fanbeamPair_intersectionMap_eq hΩ hq,
    ← expFanbeamPair_intersectionMap_eq hΩ hq', fanbeamPair_def,
    ← ProjPairOperator.rayPairKernelRatio_apply,
    expFanbeamPair_rayPairKernelRatio_eq (ω := 0) hΩ hq', zero_div, zero_mul, Real.exp_zero,
    one_mul]

/-- Inclusion $\widehat{\Upsilon} \subseteq \widetilde{\Upsilon}(\theta_0)$ of the quadruple
ray-pair domain of `expFanbeamPair` inside `fanbeamQuadDomain`. -/
theorem quadRayPairDomain_expFanbeamPair_subset_fanbeamQuadDomain
    (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    (expFanbeamPair Ω lam₁ lam₂ ω hΩ).quadRayPairDomain ⊆
      fanbeamQuadDomain (fanbeamBaseAngle lam₁ lam₂) := by
  intro u hu
  rw [ProjPairOperator.mem_quadRayPairDomain_iff, expFanbeamPair_rayPairDomain_eq hΩ] at hu
  obtain ⟨h11, h21, h12, h22⟩ := hu
  rw [mem_fanbeamQuadDomain_iff]
  exact ⟨h11.1, h21.1, h11.2.1, h12.2.1, h11.2.2.1, h12.2.2.1, h21.2.2.1, h22.2.2.1⟩
end FanbeamPairGeometry
end FanbeamPairs

/-! ### 2. Nonexistence of Projection Kernels and Dense $L^2$ Range -/
section NonexistenceAndDenseRange
private lemma quasiMeasurePreserving_fst_real :
    QuasiMeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) volume volume := by
  rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst

private lemma quasiMeasurePreserving_snd_real :
    QuasiMeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) volume volume := by
  rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd

private lemma quasiMeasurePreserving_prodMap_real {f g : ℝ × ℝ → ℝ}
    (hf : QuasiMeasurePreserving f volume volume) (hg : QuasiMeasurePreserving g volume volume) :
    QuasiMeasurePreserving (Prod.map f g) volume volume := by
  rw [Measure.volume_eq_prod (α := ℝ × ℝ), Measure.volume_eq_prod (α := ℝ)]; exact hf.prodMap hg

private lemma ae_quadRayPairDomain_of_ae_rayPairDomain
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {p : ℝ × ℝ → Prop} (hp : ∀ᵐ q ∂volume.restrict P.rayPairDomain, p q) :
    ∀ᵐ u ∂volume.restrict P.quadRayPairDomain,
      p (u.1.1, u.2.1) ∧ p (u.1.2, u.2.1) ∧ p (u.1.1, u.2.2) ∧ p (u.1.2, u.2.2) := by
  have hp' := (ae_restrict_iff' P.isOpen_rayPairDomain.measurableSet).mp hp
  have qf := quasiMeasurePreserving_fst_real; have qs := quasiMeasurePreserving_snd_real
  rw [ae_restrict_iff' P.isOpen_quadRayPairDomain.measurableSet]
  filter_upwards [(quasiMeasurePreserving_prodMap_real qf qf).ae hp',
    (quasiMeasurePreserving_prodMap_real qs qf).ae hp',
    (quasiMeasurePreserving_prodMap_real qf qs).ae hp',
    (quasiMeasurePreserving_prodMap_real qs qs).ae hp'] with u h11 h21 h12 h22 hQ
  have hQ' := P.mem_quadRayPairDomain_iff.mp hQ
  exact ⟨h11 hQ'.1, h21 hQ'.2.1, h12 hQ'.2.2.1, h22 hQ'.2.2.2⟩

private lemma ae_rayPairDomain_fst_snd_of_ae_rayDomains
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {p₁ p₂ : ℝ → Prop} (hp₁ : ∀ᵐ r₁ ∂volume.restrict P.first.rayDomain, p₁ r₁)
    (hp₂ : ∀ᵐ r₂ ∂volume.restrict P.second.rayDomain, p₂ r₂) :
    ∀ᵐ q ∂volume.restrict P.rayPairDomain, p₁ q.1 ∧ p₂ q.2 := by
  have hp₁' := (ae_restrict_iff' P.first.isOpen_rayDomain.measurableSet).mp hp₁
  have hp₂' := (ae_restrict_iff' P.second.isOpen_rayDomain.measurableSet).mp hp₂
  rw [ae_restrict_iff' P.isOpen_rayPairDomain.measurableSet]
  filter_upwards [quasiMeasurePreserving_fst_real.ae hp₁',
    quasiMeasurePreserving_snd_real.ae hp₂'] with q hq₁ hq₂ hq
  exact ⟨hq₁ (P.rayPairDomain_subset_prod hq).1, hq₂ (P.rayPairDomain_subset_prod hq).2⟩

section MainTheorems
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)} {ω : ℝ}

/-- **Nonexistence of Projection Kernels for the Exponential Fanbeam Transform**: under
`IsFanbeamGeometry Ω lam₁ lam₂` and $\omega \ne 0$, `(expFanbeamPair Ω lam₁ lam₂ ω hΩ)` admits no
projection kernel pair $(V_1, V_2)$. -/
theorem not_exists_projKernelPair_expFanbeamPair
    (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) (hω : ω ≠ 0) :
    ¬∃ V₁ V₂, (expFanbeamPair Ω lam₁ lam₂ ω hΩ).IsProjKernelPair V₁ V₂ := by
  let P := expFanbeamPair Ω lam₁ lam₂ ω hΩ; rintro ⟨V₁₀, V₂₀, hV₀⟩
  have ⟨V₁, V₂, hV, hV₁_pos, hV₂_pos⟩ : ∃ V₁ V₂, P.IsProjKernelPair V₁ V₂ ∧
      (∀ᵐ r₁ ∂volume.restrict P.first.rayDomain, 0 < V₁ r₁) ∧
      (∀ᵐ r₂ ∂volume.restrict P.second.rayDomain, 0 < V₂ r₂) := by
    rcases hV₀.ae_pos_or_ae_neg with ⟨hp₁, hp₂⟩ | ⟨hn₁, hn₂⟩
    · exact ⟨V₁₀, V₂₀, hV₀, hp₁, hp₂⟩
    · exact ⟨fun r₁ ↦ (-1 : ℝ) * V₁₀ r₁, fun r₂ ↦ (-1 : ℝ) * V₂₀ r₂,
        hV₀.const_smul (by norm_num),
        by filter_upwards [hn₁] with _ hr using by linarith,
        by filter_upwards [hn₂] with _ hr using by linarith⟩
  obtain ⟨_, _, hrat⟩ := (P.isProjKernelPair_iff_rayPairKernelRatio
    hV.locallyIntegrableOn_first hV.locallyIntegrableOn_second).mp hV
  obtain ⟨ε, hε, _, _, hb₁, hb₂⟩ := exists_pos_expFanbeamPair_angle_bounds (ω := ω) hΩ
  let Δ := lam₂ - lam₁
  let g₁ : ℝ → ℝ := fun r₁ ↦ Real.log (⟪perpUnit2 (unitCircleMap r₁).1, Δ⟫_ℝ * V₁ r₁)
  let g₂ : ℝ → ℝ := fun r₂ ↦ Real.log (⟪perpUnit2 (unitCircleMap r₂).1, Δ⟫_ℝ * V₂ r₂)
  let Φ : ℝ × ℝ → ℝ := fun q ↦ ω * ⟪(⟪perpUnit2 (unitCircleMap q.1).1, (unitCircleMap q.2).1⟫_ℝ)⁻¹ •
    (perpUnit2 (unitCircleMap q.1).1 - perpUnit2 (unitCircleMap q.2).1), Δ⟫_ℝ
  have hsep : ∀ᵐ q ∂volume.restrict P.rayPairDomain, Φ q = g₂ q.2 - g₁ q.1 := by
    filter_upwards [hrat, ae_rayPairDomain_fst_snd_of_ae_rayDomains P hV₁_pos hV₂_pos,
      ae_restrict_mem P.isOpen_rayPairDomain.measurableSet] with q hq_rat ⟨hV₁q, hV₂q⟩ hq
    have hprod := P.rayPairDomain_subset_prod hq
    have ha₁ : 0 < ⟪perpUnit2 (unitCircleMap q.1).1, Δ⟫_ℝ := lt_trans hε (hb₁ q.1 hprod.1)
    have ha₂ : 0 < ⟪perpUnit2 (unitCircleMap q.2).1, Δ⟫_ℝ := lt_trans hε (hb₂ q.2 hprod.2)
    have hΦ_eq : (ω / ⟪perpUnit2 (unitCircleMap q.1).1, (unitCircleMap q.2).1⟫_ℝ) *
        ⟪perpUnit2 (unitCircleMap q.1).1 - perpUnit2 (unitCircleMap q.2).1, Δ⟫_ℝ = Φ q := by
      simp only [Φ, inner_smul_left, RCLike.conj_to_real]; ring
    rw [expFanbeamPair_rayPairKernelRatio_eq hΩ hq, hΦ_eq] at hq_rat
    have hexp : Real.exp (Φ q) = (⟪perpUnit2 (unitCircleMap q.2).1, Δ⟫_ℝ * V₂ q.2) /
        (⟪perpUnit2 (unitCircleMap q.1).1, Δ⟫_ℝ * V₁ q.1) := by
      have ha₁' := ha₁.ne'; have ha₂' := ha₂.ne'; have hv₁' := hV₁q.ne'
      change Real.exp (Φ q) * (⟪perpUnit2 (unitCircleMap q.1).1, Δ⟫_ℝ /
        ⟪perpUnit2 (unitCircleMap q.2).1, Δ⟫_ℝ) = V₂ q.2 / V₁ q.1 at hq_rat
      rw [eq_div_iff (mul_ne_zero ha₁' hv₁')]; field_simp at hq_rat; linarith
    rw [← Real.log_exp (Φ q), hexp, Real.log_div (mul_pos ha₂ hV₂q).ne' (mul_pos ha₁ hV₁q).ne']
  have hquad : ∀ᵐ u ∂volume.restrict P.quadRayPairDomain, expFanbeamCrossDiff ω Δ u = 0 := by
    filter_upwards [ae_quadRayPairDomain_of_ae_rayPairDomain P hsep] with u ⟨h11, h21, h12, h22⟩
    have hG : expFanbeamCrossDiff ω Δ u =
        Φ (u.1.1, u.2.1) - Φ (u.1.2, u.2.1) - Φ (u.1.1, u.2.2) + Φ (u.1.2, u.2.2) := by
      simp only [expFanbeamCrossDiff_apply, Φ, inner_add_left, inner_sub_left]; ring
    rw [hG, h11, h21, h12, h22]; ring
  exact not_ae_eq_zero_expFanbeamCrossDiff hΩ.ne hω P.isOpen_quadRayPairDomain
    P.nonempty_quadRayPairDomain (quadRayPairDomain_expFanbeamPair_subset_fanbeamQuadDomain hΩ)
    hquad

/-- Swapped exponential fanbeam pairs admit no projection kernel pairs for $\omega \ne 0$. -/
theorem not_exists_projKernelPair_expFanbeamPair_swap
    (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) (hω : ω ≠ 0) :
    ¬∃ V₂ V₁, (expFanbeamPair Ω lam₁ lam₂ ω hΩ).swap.IsProjKernelPair V₂ V₁ := by
  rw [(expFanbeamPair Ω lam₁ lam₂ ω hΩ).exists_projKernelPair_swap_iff]
  exact not_exists_projKernelPair_expFanbeamPair hΩ hω

/-- **Dense $L^2$ Range of the Exponential Fanbeam Transform**: under `IsFanbeamGeometry Ω lam₁
lam₂` and $\omega \ne 0$, `(expFanbeamPair Ω lam₁ lam₂ ω hΩ).toLp2` has dense range. -/
theorem denseRange_expFanbeamPair_toLp2 (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) (hω : ω ≠ 0) :
    DenseRange (expFanbeamPair Ω lam₁ lam₂ ω hΩ).toLp2 :=
  ProjPairOperator.denseRange_toLp2_of_not_exists_projKernelPair
    (not_exists_projKernelPair_expFanbeamPair hΩ hω)

/-- **Approximate Consistency for the Exponential Fanbeam Transform**: under
`IsFanbeamGeometry Ω lam₁ lam₂` and $\omega \ne 0$, for every $g \in L^2(R_1) \times L^2(R_2)$ and
$\delta > 0$, there exists $f \in \mathcal{D}(\Omega, \mathbb{R})$ with
$\|g - \mathcal{E}^{\lambda_1, \lambda_2}_\omega f\|_{L^2(R_1) \times L^2(R_2)} \le \delta$. -/
theorem exists_norm_sub_expFanbeamPair_toLp2_le
    (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) (hω : ω ≠ 0)
    (g : ProjPairLp2 (expFanbeamPair Ω lam₁ lam₂ ω hΩ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : 𝓓(Ω, ℝ), ‖g - (expFanbeamPair Ω lam₁ lam₂ ω hΩ).toLp2 f‖ ≤ δ :=
  ProjPairOperator.exists_norm_sub_toLp2_le_of_not_exists_projKernelPair
    (not_exists_projKernelPair_expFanbeamPair hΩ hω) g hδ

/-- Swapped two-source exponential fanbeam pairs also have dense $L^2$ range for $\omega \ne 0$. -/
theorem denseRange_expFanbeamPair_swap_toLp2 (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) (hω : ω ≠ 0) :
    DenseRange (expFanbeamPair Ω lam₁ lam₂ ω hΩ).swap.toLp2 :=
  ((expFanbeamPair Ω lam₁ lam₂ ω hΩ).denseRange_swap_toLp2_iff).mpr
    (denseRange_expFanbeamPair_toLp2 hΩ hω)
end MainTheorems
end NonexistenceAndDenseRange

end Papers.arxiv_2510_07480
