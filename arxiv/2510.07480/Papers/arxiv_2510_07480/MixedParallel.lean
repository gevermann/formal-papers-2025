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
public import Papers.arxiv_2510_07480.KernelCondition

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Two-Parallel-Beam Benchmark and Mixed Parallel–Fanbeam Non-Coincidence

Zero-order projection pair range conditions (PPRCs) for two-angle parallel-beam projections and
the non-coincidence geometry of mixed parallel–fanbeam projection pairs $\mathcal{P}^{\theta,
\lambda} = (\mathcal{R}_\theta, \mathcal{F}_\lambda)$ on open bounded connected planar domains
$\Omega \subset \mathbb{R}^2$, formalized under standard Lean axioms inside
`namespace Papers.arxiv_2510_07480`:
1. **Two-parallel-beam Helgason–Ludwig benchmark (`parallelPair`)**: linear ray-intersection map
   `parallelIntersectionMap`, inverse Jacobian $\sin(\theta_2 - \theta_1)$, curve independence iff
   $\sin(\theta_2 - \theta_1) \ne 0$, unit spatial kernel ratio, constant kernel pair $(1, 1)$
   recovering zero-order mass consistency, and scalar uniqueness classification.
2. **Mixed parallel–fanbeam operator and four-way non-coincidence equivalence
   (`mixedParallelFanbeamPair`, `IsMixedNonCoincident`)**: equivalence of
   $(\theta - \overline{R_2}) \cap (\frac{\pi}{2} + \pi\mathbb{Z}) = \emptyset$ with uniform strict
   bounds $|\langle \vartheta_\theta, \vartheta_{r_2} \rangle| > \delta$ on $R_2$,
   $|\langle \vartheta_\theta, \vartheta_{\rho_2(x)} \rangle| > \delta$ on $\Omega$, and
   $|r_1 - \langle \lambda, \vartheta_\theta \rangle| > \delta$ on $R_1$, together with the
   ray-distance identity `norm_sub_eq_mixed_ratio` and closure nonvanishing bounds.

## Main declarations
- `Papers.arxiv_2510_07480.parallelPair`,
  `Papers.arxiv_2510_07480.parallelIntersectionMap`,
  `Papers.arxiv_2510_07480.isCurveIndependent_parallelPair`,
  `Papers.arxiv_2510_07480.isProjKernelPair_parallelPair_const_one`,
  `Papers.arxiv_2510_07480.isProjKernelPair_parallelPair_iff`.
- `Papers.arxiv_2510_07480.mixedParallelFanbeamPair`,
  `Papers.arxiv_2510_07480.IsMixedNonCoincident`,
  `Papers.arxiv_2510_07480.isMixedNonCoincident_iff_exists_pos_lt_abs_inner_rayDomain`,
  `Papers.arxiv_2510_07480.isMixedNonCoincident_iff_exists_pos_lt_abs_inner_domain`,
  `Papers.arxiv_2510_07480.isMixedNonCoincident_iff_exists_pos_lt_abs_sub_rayDomain`,
  `Papers.arxiv_2510_07480.norm_sub_eq_mixed_ratio`.

## Source correspondence
From `Determination_Range_conditions.tex`:
- `\label{remark_assumption_curves_independent}`,
  `\label{section_appendix_different_projection_geometries}`: `parallelPair`,
  `parallelIntersectionMap`, `planarInvJacDet_parallelPair_rayPairMap`,
  `isCurveIndependent_parallelPair`, `isCurveIndependent_parallelPair_iff`,
  `parallelPair_spatialKernelRatio`, `isProjKernelPair_parallelPair_const_one`,
  `isProjKernelPair_parallelPair_iff`, `integral_realRadonTransform_eq_of_sin_ne_zero`.
- `\label{equ_mixed_projectoin_Omega}`, `\label{equ_mixed_projectoin_Omega_2}`,
  `\label{fig_mixed_proj}`: `mixedParallelFanbeamPair`, `IsMixedNonCoincident`,
  `isMixedNonCoincident_iff_forall_closure_rayDomain`,
  `isMixedNonCoincident_iff_exists_pos_lt_abs_inner_rayDomain`,
  `isMixedNonCoincident_iff_exists_pos_lt_abs_inner_domain`,
  `isMixedNonCoincident_iff_exists_pos_lt_abs_inner_second_rayInv`,
  `isMixedNonCoincident_iff_exists_pos_lt_abs_sub_rayDomain`,
  `inner_unitCircleMap_ne_zero_of_mem_closure_rayDomain`,
  `sub_inner_ne_zero_of_mem_closure_rayDomain`, `norm_sub_eq_mixed_ratio`.
-/

public section

namespace Papers.arxiv_2510_07480

open MeasureTheory InnerProductSpace TopologicalSpace Set Filter
open scoped Topology ContDiff Distributions ENNReal NNReal

/-! ### 1. Two-Parallel-Beam Zero-Order Helgason–Ludwig Benchmark -/

section ParallelIntersection
/-- Explicit linear intersection map $X(r_1, r_2) = (\sin(\theta_2 - \theta_1))^{-1}
(r_2 \vartheta_{\theta_1}^\perp - r_1 \vartheta_{\theta_2}^\perp)$ for two non-parallel lines. -/
noncomputable def parallelIntersectionMap (θ₁ θ₂ : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sin (θ₂ - θ₁))⁻¹ •
    (q.2 • perpUnit2 (unitCircleMap θ₁).1 - q.1 • perpUnit2 (unitCircleMap θ₂).1)
lemma parallelIntersectionMap_def (θ₁ θ₂ : ℝ) : parallelIntersectionMap θ₁ θ₂ = fun q : ℝ × ℝ ↦
    (Real.sin (θ₂ - θ₁))⁻¹ •
      (q.2 • perpUnit2 (unitCircleMap θ₁).1 - q.1 • perpUnit2 (unitCircleMap θ₂).1) := by
  unfold parallelIntersectionMap; rfl
@[simp, grind =] theorem parallelIntersectionMap_apply (θ₁ θ₂ : ℝ) (q : ℝ × ℝ) :
    parallelIntersectionMap θ₁ θ₂ q = (Real.sin (θ₂ - θ₁))⁻¹ •
      (q.2 • perpUnit2 (unitCircleMap θ₁).1 - q.1 • perpUnit2 (unitCircleMap θ₂).1) := by
  rw [parallelIntersectionMap_def]
/-- Global left-inverse identity for `parallelIntersectionMap θ₁ θ₂` when
$\sin(\theta_2 - \theta_1) \ne 0$. -/
theorem parallelIntersectionMap_inner_pair {θ₁ θ₂ : ℝ} (hsin : Real.sin (θ₂ - θ₁) ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    parallelIntersectionMap θ₁ θ₂ (⟪x, (unitCircleMap θ₁).1⟫_ℝ, ⟪x, (unitCircleMap θ₂).1⟫_ℝ) =
      x := by
  have hsub := Real.sin_sub θ₂ θ₁
  apply PiLp.ext; intro i; rw [parallelIntersectionMap_apply]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two, unitCircleMap_ofLp_zero,
      unitCircleMap_ofLp_one, perpUnit2_ofLp_zero, perpUnit2_ofLp_one,
      RCLike.inner_apply, RCLike.conj_to_real] <;>
    (rw [inv_mul_eq_iff_eq_mul₀ hsin, hsub]; ring)
/-- Non-orthogonality $\langle \vartheta_{\theta_1}^\perp, \vartheta_{\theta_2} \rangle \ne 0$ is
equivalent to $\sin(\theta_2 - \theta_1) \ne 0$. -/
theorem inner_perpUnit2_unitCircleMap_ne_zero_iff (θ₁ θ₂ : ℝ) :
    ⟪perpUnit2 (unitCircleMap θ₁).1, (unitCircleMap θ₂).1⟫_ℝ ≠ 0 ↔ Real.sin (θ₂ - θ₁) ≠ 0 := by
  rw [inner_perpUnit2_unitCircleMap_eq_sin]
end ParallelIntersection

section ParallelPairDef
variable (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ₁ θ₂ : ℝ)
  (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
  (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
/-- Two-angle parallel-beam projection pair operator $\mathcal{P} = (\mathcal{R}_{\theta_1},
\mathcal{R}_{\theta_2})$ on an open bounded connected domain $\Omega \subset \mathbb{R}^2$. -/
noncomputable def parallelPair : ProjPairOperator Ω :=
  ⟨parallelSingleProj Ω θ₁ hbdd hconn, parallelSingleProj Ω θ₂ hbdd hconn⟩
lemma parallelPair_def : parallelPair Ω θ₁ θ₂ hbdd hconn =
    ⟨parallelSingleProj Ω θ₁ hbdd hconn, parallelSingleProj Ω θ₂ hbdd hconn⟩ := by
  unfold parallelPair; rfl
@[simp, grind =] theorem parallelPair_first :
    (parallelPair Ω θ₁ θ₂ hbdd hconn).first = parallelSingleProj Ω θ₁ hbdd hconn := by
  rw [parallelPair_def]
@[simp, grind =] theorem parallelPair_second :
    (parallelPair Ω θ₁ θ₂ hbdd hconn).second = parallelSingleProj Ω θ₂ hbdd hconn := by
  rw [parallelPair_def]
/-- Pointwise formula for the ray-pair map
$(\langle x, \vartheta_{\theta_1} \rangle, \langle x, \vartheta_{\theta_2} \rangle)$ of
`parallelPair`. -/
@[grind =] theorem parallelPair_rayPairMap (x : EuclideanSpace ℝ (Fin 2)) :
    (parallelPair Ω θ₁ θ₂ hbdd hconn).rayPairMap x =
      (⟪x, (unitCircleMap θ₁).1⟫_ℝ, ⟪x, (unitCircleMap θ₂).1⟫_ℝ) := by simp
/-- The spatial kernel ratio of two parallel-beam projections is identically $1$. -/
@[grind =] theorem parallelPair_spatialKernelRatio (x : EuclideanSpace ℝ (Fin 2)) :
    (parallelPair Ω θ₁ θ₂ hbdd hconn).spatialKernelRatio x = 1 := by
  rw [ProjPairOperator.spatialKernelRatio_apply, parallelPair_first, parallelPair_second,
    parallelSingleProj_spatialWeight, parallelSingleProj_spatialWeight,
    abs_planarInvJacDet_parallelSingleProj_symm, abs_planarInvJacDet_parallelSingleProj_symm]
  norm_num
/-- The planar inverse Jacobian determinant of `(parallelPair Ω θ₁ θ₂ hbdd hconn).rayPairMap` is
identically $\sin(\theta_2 - \theta_1)$. -/
@[simp, grind =] theorem planarInvJacDet_parallelPair_rayPairMap (x : EuclideanSpace ℝ (Fin 2)) :
    planarInvJacDet (parallelPair Ω θ₁ θ₂ hbdd hconn).rayPairMap x = Real.sin (θ₂ - θ₁) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (innerSL ℝ (unitCircleMap θ₁).1).prod (innerSL ℝ (unitCircleMap θ₂).1)
  have hfun : (parallelPair Ω θ₁ θ₂ hbdd hconn).rayPairMap = L := by
    ext y <;> simp [L, real_inner_comm]
  have hL : HasFDerivAt (parallelPair Ω θ₁ θ₂ hbdd hconn).rayPairMap L x := hfun ▸ L.hasFDerivAt
  rw [planarInvJacDet_eq_of_hasFDerivAt hL]
  simp only [L, ContinuousLinearMap.prod_apply, innerSL_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.isValue, unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one,
    planarEuclideanEquiv_ofLp_zero, planarEuclideanEquiv_ofLp_one, RCLike.inner_apply,
    RCLike.conj_to_real, Real.sin_sub]; ring
end ParallelPairDef

section ParallelPairTheorems
variable (Ω : Opens (EuclideanSpace ℝ (Fin 2))) {θ₁ θ₂ : ℝ}
  (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
  (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
/-- Two parallel-beam projections at angles $\theta_1, \theta_2$ satisfy `IsCurveIndependent`
whenever $\sin(\theta_2 - \theta_1) \ne 0$. -/
theorem isCurveIndependent_parallelPair (hsin : Real.sin (θ₂ - θ₁) ≠ 0) :
    IsCurveIndependent (parallelPair Ω θ₁ θ₂ hbdd hconn) := by
  refine IsCurveIndependent.of_planarInvJacDet_ne_zero (fun x₁ _ x₂ _ heq ↦ ?_) (fun x _ ↦ ?_)
  · rw [← parallelIntersectionMap_inner_pair hsin x₁, ← parallelIntersectionMap_inner_pair hsin x₂]
    simpa only [parallelPair_rayPairMap] using congrArg (parallelIntersectionMap θ₁ θ₂) heq
  · rw [planarInvJacDet_parallelPair_rayPairMap]; exact hsin
/-- **Helgason–Ludwig Zero-Order Kernel Pair**: when $\sin(\theta_2 - \theta_1) \ne 0$, the
constant pair $(1, 1)$ is a projection kernel pair for `parallelPair Ω θ₁ θ₂ hbdd hconn`. -/
theorem isProjKernelPair_parallelPair_const_one (hsin : Real.sin (θ₂ - θ₁) ≠ 0) :
    (parallelPair Ω θ₁ θ₂ hbdd hconn).IsProjKernelPair (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  let P := parallelPair Ω θ₁ θ₂ hbdd hconn
  have := isCurveIndependent_parallelPair Ω hbdd hconn hsin
  have hloc₁ :=
    (integrableOn_const (C := (1 : ℝ)) P.first.measure_rayDomain_lt_top.ne).locallyIntegrableOn
  have hloc₂ :=
    (integrableOn_const (C := (1 : ℝ)) P.second.measure_rayDomain_lt_top.ne).locallyIntegrableOn
  rw [P.isProjKernelPair_iff_spatialKernelRatio hloc₁ hloc₂]
  refine ⟨ae_of_all _ fun _ ↦ one_ne_zero, ae_of_all _ fun _ ↦ one_ne_zero, ae_of_all _ fun _ ↦ ?_⟩
  rw [parallelPair_spatialKernelRatio, div_self one_ne_zero]
/-- **Helgason–Ludwig Zero-Order Kernel Classification**: when $\sin(\theta_2 - \theta_1) \ne 0$,
$(V_1, V_2)$ is a projection kernel pair for `parallelPair` iff both agree a.e. on $R_1$ and $R_2$
with a single nonzero constant $c \in \mathbb{R} \setminus \{0\}$. -/
theorem isProjKernelPair_parallelPair_iff (hsin : Real.sin (θ₂ - θ₁) ≠ 0) {V₁ V₂ : ℝ → ℝ} :
    (parallelPair Ω θ₁ θ₂ hbdd hconn).IsProjKernelPair V₁ V₂ ↔
      ∃ c : ℝ, c ≠ 0 ∧
        (V₁ =ᵐ[volume.restrict (parallelPair Ω θ₁ θ₂ hbdd hconn).first.rayDomain] fun _ ↦ c) ∧
        (V₂ =ᵐ[volume.restrict (parallelPair Ω θ₁ θ₂ hbdd hconn).second.rayDomain] fun _ ↦ c) := by
  have := isCurveIndependent_parallelPair Ω hbdd hconn hsin
  have h1 := isProjKernelPair_parallelPair_const_one Ω hbdd hconn hsin
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, hV₁, hV₂⟩ ↦ (h1.const_smul hc).congr_ae
    (by filter_upwards [hV₁] with _ hr using by rw [hr, mul_one])
    (by filter_upwards [hV₂] with _ hr using by rw [hr, mul_one])⟩
  obtain ⟨c, hc, hV₁, hV₂⟩ := h1.exists_const_mul_ae_eq h
  exact ⟨c, hc, by simpa only [mul_one] using hV₁, by simpa only [mul_one] using hV₂⟩
/-- **Helgason–Ludwig Zero-Order Mass Consistency**: for $\sin(\theta_2 - \theta_1) \ne 0$ and
every $f \in \mathcal{D}(\Omega, \mathbb{R})$, $\int_{R_1} [\mathcal{R}_{\theta_1} f] =
\int_{R_2} [\mathcal{R}_{\theta_2} f]$. -/
theorem integral_realRadonTransform_eq_of_sin_ne_zero (hsin : Real.sin (θ₂ - θ₁) ≠ 0)
    (f : 𝓓(Ω, ℝ)) :
    ∫ r₁ in (parallelSingleProj Ω θ₁ hbdd hconn).rayDomain,
        realRadonTransform f (unitCircleMap θ₁) r₁ =
      ∫ r₂ in (parallelSingleProj Ω θ₂ hbdd hconn).rayDomain,
        realRadonTransform f (unitCircleMap θ₂) r₂ := by
  simpa only [parallelPair_first, parallelPair_second, mul_one,
    parallelSingleProj_eval_eq_realRadonTransform] using
    (isProjKernelPair_parallelPair_const_one Ω hbdd hconn hsin).integral_eval_eq f
end ParallelPairTheorems

section ParallelPairIff
variable (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ₁ θ₂ : ℝ)
  (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
  (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
/-- Exact characterization: `parallelPair Ω θ₁ θ₂ hbdd hconn` satisfies `IsCurveIndependent` if and
only if $\sin(\theta_2 - \theta_1) \ne 0$. -/
theorem isCurveIndependent_parallelPair_iff :
    IsCurveIndependent (parallelPair Ω θ₁ θ₂ hbdd hconn) ↔ Real.sin (θ₂ - θ₁) ≠ 0 := by
  refine ⟨fun h ↦ ?_, isCurveIndependent_parallelPair Ω hbdd hconn⟩
  have := h; obtain ⟨x₀, hx₀⟩ := hconn.1
  have hne := IsCurveIndependent.planarInvJacDet_rayPairMap_ne_zero
    (parallelPair Ω θ₁ θ₂ hbdd hconn) hx₀
  rwa [planarInvJacDet_parallelPair_rayPairMap] at hne
/-- Under `IsCurveIndependent`, the abstract intersection map of `parallelPair` agrees with
`parallelIntersectionMap θ₁ θ₂` on `rayPairDomain`. -/
theorem parallelPair_intersectionMap_eq
    [IsCurveIndependent (parallelPair Ω θ₁ θ₂ hbdd hconn)] {q : ℝ × ℝ}
    (hq : q ∈ (parallelPair Ω θ₁ θ₂ hbdd hconn).rayPairDomain) :
    (parallelPair Ω θ₁ θ₂ hbdd hconn).intersectionMap q = parallelIntersectionMap θ₁ θ₂ q := by
  have hsin := (isCurveIndependent_parallelPair_iff Ω θ₁ θ₂ hbdd hconn).mp inferInstance
  exact ((parallelPair Ω θ₁ θ₂ hbdd hconn).intersectionMap_eq_of_leftInvOn
    (fun x _ ↦ by simpa only [parallelPair_rayPairMap] using
      parallelIntersectionMap_inner_pair hsin x) hq).symm
end ParallelPairIff

/-! ### 2. Mixed Parallel–Fanbeam Operator and Four-Way Non-Coincidence Equivalence -/

section MixedNonCoincidenceBasic
/-- Angular non-coincidence condition $(\theta - \overline{R_2}) \cap (\frac{\pi}{2} +
\pi\mathbb{Z}) = \emptyset$ for the mixed parallel–fanbeam geometry. -/
def IsMixedNonCoincident (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ₀ θ : ℝ)
    (lam : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ r₂ ∈ closure ((fun x ↦ shiftedArg θ₀ (x - lam)) '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))),
    ∀ k : ℤ, θ - r₂ ≠ Real.pi / 2 + k * Real.pi
lemma isMixedNonCoincident_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ₀ θ : ℝ)
    (lam : EuclideanSpace ℝ (Fin 2)) : IsMixedNonCoincident Ω θ₀ θ lam =
      (∀ r₂ ∈ closure ((fun x ↦ shiftedArg θ₀ (x - lam)) '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))),
        ∀ k : ℤ, θ - r₂ ≠ Real.pi / 2 + k * Real.pi) := by
  unfold IsMixedNonCoincident; rfl
@[simp, grind =] theorem isMixedNonCoincident_iff (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (θ₀ θ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) : IsMixedNonCoincident Ω θ₀ θ lam ↔
      ∀ r₂ ∈ closure ((fun x ↦ shiftedArg θ₀ (x - lam)) '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))),
        ∀ k : ℤ, θ - r₂ ≠ Real.pi / 2 + k * Real.pi := by
  rw [isMixedNonCoincident_def]
private lemma inner_unitCircleMap_ne_zero_iff_forall_int (θ r₂ : ℝ) :
    ⟪(unitCircleMap θ).1, (unitCircleMap r₂).1⟫_ℝ ≠ 0 ↔
      ∀ k : ℤ, θ - r₂ ≠ Real.pi / 2 + k * Real.pi := by
  rw [inner_unitCircleMap_eq_cos, ne_eq, Real.cos_eq_zero_iff, not_exists]
  refine forall_congr' fun k ↦ not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linarith
/-- Polar factorization of $\langle x, \vartheta_\theta \rangle - \langle \lambda, \vartheta_\theta
\rangle = \|x - \lambda\|\,\langle \vartheta_\theta, \vartheta_{\mathrm{arg}_{\theta_0}(x -
\lambda)} \rangle$. -/
theorem inner_sub_eq_norm_sub_mul_inner (θ₀ θ : ℝ) (lam x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, (unitCircleMap θ).1⟫_ℝ - ⟪lam, (unitCircleMap θ).1⟫_ℝ =
      ‖x - lam‖ * ⟪(unitCircleMap θ).1, (unitCircleMap (shiftedArg θ₀ (x - lam))).1⟫_ℝ := by
  calc
    ⟪x, (unitCircleMap θ).1⟫_ℝ - ⟪lam, (unitCircleMap θ).1⟫_ℝ
        = ⟪x - lam, (unitCircleMap θ).1⟫_ℝ := (inner_sub_left x lam _).symm
    _ = ⟪‖x - lam‖ • (unitCircleMap (shiftedArg θ₀ (x - lam))).1, (unitCircleMap θ).1⟫_ℝ := by
          rw [norm_smul_unitCircleMap_shiftedArg]
    _ = ‖x - lam‖ * ⟪(unitCircleMap θ).1, (unitCircleMap (shiftedArg θ₀ (x - lam))).1⟫_ℝ := by
          rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
/-- Equivalence of `IsMixedNonCoincident` with a uniform strict positive lower bound
$|\langle \vartheta_\theta, \vartheta_{\mathrm{arg}_{\theta_0}(x - \lambda)} \rangle| > \delta$
across $x \in \Omega$. -/
theorem isMixedNonCoincident_iff_exists_pos_lt_abs_inner_domain
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ₀ θ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    IsMixedNonCoincident Ω θ₀ θ lam ↔
      ∃ δ > 0, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        δ < |⟪(unitCircleMap θ).1, (unitCircleMap (shiftedArg θ₀ (x - lam))).1⟫_ℝ| := by
  let S : Set ℝ := (fun x ↦ shiftedArg θ₀ (x - lam)) '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  let φ : ℝ → ℝ := fun r₂ ↦ |⟪(unitCircleMap θ).1, (unitCircleMap r₂).1⟫_ℝ|
  have hφ_cont : Continuous φ := (continuous_const.inner contDiff_unitCircleMap_val.continuous).abs
  rw [isMixedNonCoincident_iff]
  refine ⟨fun hne ↦ ?_, fun ⟨δ, hδ, hlt⟩ r₂ hr₂ ↦ ?_⟩
  · rcases S.eq_empty_or_nonempty with hS | hS
    · exact ⟨1, one_pos, fun x hx ↦ False.elim (eq_empty_iff_forall_notMem.mp hS _ ⟨x, hx, rfl⟩)⟩
    · have hK_amb : IsCompact (insert (shiftedArg θ₀ 0) (Set.Icc θ₀ (θ₀ + 2 * Real.pi))) :=
        isCompact_Icc.insert (shiftedArg θ₀ 0)
      have hS_sub : S ⊆ insert (shiftedArg θ₀ 0) (Set.Icc θ₀ (θ₀ + 2 * Real.pi)) := by
        rintro _ ⟨x, _, rfl⟩; dsimp only
        by_cases hz : x - lam = 0
        · rw [hz]; exact mem_insert _ _
        · exact mem_insert_of_mem _ (Ico_subset_Icc_self (shiftedArg_mem_Ico θ₀ hz))
      have hK := hK_amb.of_isClosed_subset isClosed_closure (closure_minimal hS_sub hK_amb.isClosed)
      obtain ⟨r₀, hr₀K, hr₀_min⟩ := hK.exists_isMinOn (hS.mono subset_closure) hφ_cont.continuousOn
      have hpos : 0 < φ r₀ :=
        abs_pos.mpr ((inner_unitCircleMap_ne_zero_iff_forall_int θ r₀).mpr (hne r₀ hr₀K))
      exact ⟨φ r₀ / 2, half_pos hpos, fun x hx ↦
        lt_of_lt_of_le (half_lt_self hpos) (hr₀_min (subset_closure ⟨x, hx, rfl⟩))⟩
  · have hcl : closure S ⊆ {r : ℝ | δ ≤ φ r} :=
      closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact (hlt x hx).le)
        (isClosed_le continuous_const hφ_cont)
    exact (inner_unitCircleMap_ne_zero_iff_forall_int θ r₂).mp
      (abs_pos.mp (lt_of_lt_of_le hδ (hcl hr₂)))
/-- Under `IsMixedNonCoincident`, $\langle \vartheta_\theta,
\vartheta_{\mathrm{arg}_{\theta_0}(x - \lambda)} \rangle \ne 0$ for every $x \in \Omega$. -/
theorem inner_unitCircleMap_shiftedArg_ne_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {θ₀ θ : ℝ} {lam x : EuclideanSpace ℝ (Fin 2)}
    (hnc : IsMixedNonCoincident Ω θ₀ θ lam) (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ⟪(unitCircleMap θ).1, (unitCircleMap (shiftedArg θ₀ (x - lam))).1⟫_ℝ ≠ 0 :=
  (inner_unitCircleMap_ne_zero_iff_forall_int θ _).mpr
    ((isMixedNonCoincident_iff Ω θ₀ θ lam).mp hnc _ (subset_closure ⟨x, hx, rfl⟩))
/-- **Mixed Parallel–Fanbeam Ray-Distance Formula**: under `IsMixedNonCoincident`, every
$x \in \Omega$ satisfies $\|x - \lambda\| = (\langle x, \vartheta_\theta \rangle - \langle \lambda,
\vartheta_\theta \rangle) / \langle \vartheta_\theta,
\vartheta_{\mathrm{arg}_{\theta_0}(x - \lambda)} \rangle$. -/
theorem norm_sub_eq_mixed_ratio
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {θ₀ θ : ℝ} {lam x : EuclideanSpace ℝ (Fin 2)}
    (hnc : IsMixedNonCoincident Ω θ₀ θ lam) (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ‖x - lam‖ = (⟪x, (unitCircleMap θ).1⟫_ℝ - ⟪lam, (unitCircleMap θ).1⟫_ℝ) /
        ⟪(unitCircleMap θ).1, (unitCircleMap (shiftedArg θ₀ (x - lam))).1⟫_ℝ := by
  rw [eq_div_iff (inner_unitCircleMap_shiftedArg_ne_zero hnc hx),
    inner_sub_eq_norm_sub_mul_inner θ₀ θ lam x]
end MixedNonCoincidenceBasic

section MixedPairEquivalences
variable (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ₀ θ : ℝ) (lam : EuclideanSpace ℝ (Fin 2))
  (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
  (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
  (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fanbeamSlitPlane θ₀ lam)
/-- Mixed parallel–fanbeam projection pair operator $\mathcal{P}^{\theta, \lambda} =
(\mathcal{R}_\theta, \mathcal{F}_\lambda)$ on $\Omega$ with $\overline{\Omega} \subseteq
M_{\theta_0}(\lambda)$. -/
noncomputable def mixedParallelFanbeamPair : ProjPairOperator Ω :=
  ⟨parallelSingleProj Ω θ hbdd hconn, fanbeamSingleProj Ω θ₀ lam hbdd hconn hsub⟩
lemma mixedParallelFanbeamPair_def : mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub =
    ⟨parallelSingleProj Ω θ hbdd hconn, fanbeamSingleProj Ω θ₀ lam hbdd hconn hsub⟩ := by
  unfold mixedParallelFanbeamPair; rfl
@[simp, grind =] theorem mixedParallelFanbeamPair_first :
    (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).first =
      parallelSingleProj Ω θ hbdd hconn := by
  rw [mixedParallelFanbeamPair_def]
@[simp, grind =] theorem mixedParallelFanbeamPair_second :
    (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second =
      fanbeamSingleProj Ω θ₀ lam hbdd hconn hsub := by
  rw [mixedParallelFanbeamPair_def]
/-- Pointwise formula for the ray-pair map
$(\langle x, \vartheta_\theta \rangle, \mathrm{shiftedArg}_{\theta_0}(x - \lambda))$ of
`mixedParallelFanbeamPair`. -/
@[grind =] theorem mixedParallelFanbeamPair_rayPairMap (x : EuclideanSpace ℝ (Fin 2)) :
    (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).rayPairMap x =
      (⟪x, (unitCircleMap θ).1⟫_ℝ, shiftedArg θ₀ (x - lam)) := by simp
/-- Dual parallel-beam and polar fanbeam decomposition $x = \rho_1(x)\,\vartheta_\theta +
\tau_1(x)\,\vartheta_\theta^\perp = \lambda + \tau_2(x)\,\vartheta_{\rho_2(x)}$. -/
theorem mixedParallelFanbeamPair_decomp (x : EuclideanSpace ℝ (Fin 2)) :
    (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).first.rayInv x • (unitCircleMap θ).1 +
        (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).first.paramInv x •
          perpUnit2 (unitCircleMap θ).1 = x ∧
      lam + (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.paramInv x •
        (unitCircleMap ((mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.rayInv x)).1 =
          x := by
  simp only [mixedParallelFanbeamPair_first, mixedParallelFanbeamPair_second,
    parallelSingleProj_rayInv, parallelSingleProj_paramInv, fanbeamSingleProj_rayInv,
    fanbeamSingleProj_paramInv, norm_smul_unitCircleMap_shiftedArg, add_sub_cancel]
  refine ⟨?_, trivial⟩
  simpa only [parallelCurve_apply, parallelInvCurve_apply] using
    parallelCurve_parallelInvCurve θ x
/-- Pointwise inner-product nonvanishing form of `IsMixedNonCoincident` on $\overline{R_2}$. -/
theorem isMixedNonCoincident_iff_forall_closure_rayDomain :
    IsMixedNonCoincident Ω θ₀ θ lam ↔
      ∀ r₂ ∈ closure (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.rayDomain,
        ⟪(unitCircleMap θ).1, (unitCircleMap r₂).1⟫_ℝ ≠ 0 := by
  rw [isMixedNonCoincident_iff, mixedParallelFanbeamPair_second, fanbeamSingleProj_rayDomain]
  exact forall₂_congr fun r₂ _ ↦ (inner_unitCircleMap_ne_zero_iff_forall_int θ r₂).symm
/-- Equivalence of `IsMixedNonCoincident` with a uniform strict positive lower bound
$|\langle \vartheta_\theta, \vartheta_{r_2} \rangle| > \delta$ across $R_2$. -/
theorem isMixedNonCoincident_iff_exists_pos_lt_abs_inner_rayDomain :
    IsMixedNonCoincident Ω θ₀ θ lam ↔
      ∃ δ > 0, ∀ r₂ ∈ (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.rayDomain,
        δ < |⟪(unitCircleMap θ).1, (unitCircleMap r₂).1⟫_ℝ| := by
  rw [isMixedNonCoincident_iff_exists_pos_lt_abs_inner_domain Ω θ₀ θ lam,
    mixedParallelFanbeamPair_second, fanbeamSingleProj_rayDomain]
  simp only [forall_mem_image]
/-- Operator-coordinate form of `isMixedNonCoincident_iff_exists_pos_lt_abs_inner_domain` via
`P.second.rayInv`. -/
theorem isMixedNonCoincident_iff_exists_pos_lt_abs_inner_second_rayInv :
    IsMixedNonCoincident Ω θ₀ θ lam ↔
      ∃ δ > 0, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        δ < |⟪(unitCircleMap θ).1,
          (unitCircleMap
            ((mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.rayInv x)).1⟫_ℝ| := by
  simp only [mixedParallelFanbeamPair_second, fanbeamSingleProj_rayInv,
    isMixedNonCoincident_iff_exists_pos_lt_abs_inner_domain Ω θ₀ θ lam]
/-- Equivalence of `IsMixedNonCoincident` with a uniform strict positive lower bound
$|r_1 - \langle \lambda, \vartheta_\theta \rangle| > \delta$ across $R_1$. -/
theorem isMixedNonCoincident_iff_exists_pos_lt_abs_sub_rayDomain :
    IsMixedNonCoincident Ω θ₀ θ lam ↔
      ∃ δ > 0, ∀ r₁ ∈ (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).first.rayDomain,
        δ < |r₁ - ⟪lam, (unitCircleMap θ).1⟫_ℝ| := by
  rw [isMixedNonCoincident_iff_exists_pos_lt_abs_inner_domain Ω θ₀ θ lam,
    mixedParallelFanbeamPair_first, parallelSingleProj_rayDomain]
  simp only [forall_mem_image]
  obtain ⟨c, C, hc, hcC, hbds⟩ :=
    exists_norm_sub_bounds_of_closure_subset_fanbeamSlitPlane hbdd hconn hsub
  have hC_pos : 0 < C := lt_of_lt_of_le hc hcC
  refine ⟨fun ⟨δ, hδ, hlt⟩ ↦ ⟨c * δ, mul_pos hc hδ, fun x hx ↦ ?_⟩,
    fun ⟨δ, hδ, hlt⟩ ↦ ⟨δ / C, div_pos hδ hC_pos, fun x hx ↦ ?_⟩⟩
  · rw [inner_sub_eq_norm_sub_mul_inner θ₀ θ lam x, abs_mul, abs_of_nonneg (norm_nonneg _)]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (hlt x hx) hc)
      (mul_le_mul_of_nonneg_right (hbds x (subset_closure hx)).1 (abs_nonneg _))
  · have hx_lt := @hlt x hx
    rw [inner_sub_eq_norm_sub_mul_inner θ₀ θ lam x, abs_mul, abs_of_nonneg (norm_nonneg _)] at hx_lt
    rw [div_lt_iff₀' hC_pos]
    exact lt_of_lt_of_le hx_lt
      (mul_le_mul_of_nonneg_right (hbds x (subset_closure hx)).2 (abs_nonneg _))
end MixedPairEquivalences

section MixedNonvanishingBounds
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {θ₀ θ : ℝ} {lam : EuclideanSpace ℝ (Fin 2)}
  {hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))}
  {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2)))}
  {hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fanbeamSlitPlane θ₀ lam}
private lemma closure_le_of_lt {R : Set ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) {δ : ℝ}
    (hlt : ∀ r ∈ R, δ < φ r) : ∀ r ∈ closure R, δ ≤ φ r :=
  fun _ hr ↦ closure_minimal (s := R) (t := {r : ℝ | δ ≤ φ r})
    (fun r hr ↦ (hlt r hr).le) (isClosed_le continuous_const hφ) hr
/-- Under `IsMixedNonCoincident`, $\langle \vartheta_\theta, \vartheta_{r_2} \rangle \ne 0$ on
$\overline{R_2}$. -/
theorem inner_unitCircleMap_ne_zero_of_mem_closure_rayDomain
    (hnc : IsMixedNonCoincident Ω θ₀ θ lam) {r₂ : ℝ}
    (hr₂ : r₂ ∈ closure (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.rayDomain) :
    ⟪(unitCircleMap θ).1, (unitCircleMap r₂).1⟫_ℝ ≠ 0 :=
  (isMixedNonCoincident_iff_forall_closure_rayDomain Ω θ₀ θ lam hbdd hconn hsub).mp hnc r₂ hr₂
/-- Under `IsMixedNonCoincident`, $\langle \vartheta_\theta, \vartheta_{r_2} \rangle \ne 0$ on
$R_2$. -/
theorem inner_unitCircleMap_ne_zero_of_mem_rayDomain (hnc : IsMixedNonCoincident Ω θ₀ θ lam)
    {r₂ : ℝ} (hr₂ : r₂ ∈ (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.rayDomain) :
    ⟪(unitCircleMap θ).1, (unitCircleMap r₂).1⟫_ℝ ≠ 0 :=
  inner_unitCircleMap_ne_zero_of_mem_closure_rayDomain hnc (subset_closure hr₂)
/-- Uniform positive lower bound $|\langle \vartheta_\theta, \vartheta_{r_2} \rangle| \ge \delta$
on $\overline{R_2}$ under `IsMixedNonCoincident`. -/
theorem exists_pos_le_abs_inner_closure_rayDomain (hnc : IsMixedNonCoincident Ω θ₀ θ lam) :
    ∃ δ > 0, ∀ r₂ ∈ closure (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.rayDomain,
      δ ≤ |⟪(unitCircleMap θ).1, (unitCircleMap r₂).1⟫_ℝ| := by
  obtain ⟨δ, hδ, hlt⟩ :=
    (isMixedNonCoincident_iff_exists_pos_lt_abs_inner_rayDomain Ω θ₀ θ lam hbdd hconn hsub).mp hnc
  exact ⟨δ, hδ, closure_le_of_lt
    (continuous_const.inner contDiff_unitCircleMap_val.continuous).abs hlt⟩
/-- Uniform positive lower bound $|r_1 - \langle \lambda, \vartheta_\theta \rangle| \ge \delta$ on
$\overline{R_1}$ under `IsMixedNonCoincident`. -/
theorem exists_pos_le_abs_sub_closure_rayDomain (hnc : IsMixedNonCoincident Ω θ₀ θ lam) :
    ∃ δ > 0, ∀ r₁ ∈ closure (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).first.rayDomain,
      δ ≤ |r₁ - ⟪lam, (unitCircleMap θ).1⟫_ℝ| := by
  obtain ⟨δ, hδ, hlt⟩ :=
    (isMixedNonCoincident_iff_exists_pos_lt_abs_sub_rayDomain Ω θ₀ θ lam hbdd hconn hsub).mp hnc
  exact ⟨δ, hδ, closure_le_of_lt (continuous_id.sub continuous_const).abs hlt⟩
/-- Under `IsMixedNonCoincident`, $r_1 - \langle \lambda, \vartheta_\theta \rangle \ne 0$ on
$\overline{R_1}$. -/
theorem sub_inner_ne_zero_of_mem_closure_rayDomain (hnc : IsMixedNonCoincident Ω θ₀ θ lam) {r₁ : ℝ}
    (hr₁ : r₁ ∈ closure (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).first.rayDomain) :
    r₁ - ⟪lam, (unitCircleMap θ).1⟫_ℝ ≠ 0 := by
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le_abs_sub_closure_rayDomain (hbdd := hbdd) (hconn := hconn)
    (hsub := hsub) hnc
  exact abs_pos.mp (lt_of_lt_of_le hδ (hle r₁ hr₁))
/-- Under `IsMixedNonCoincident`, $r_1 - \langle \lambda, \vartheta_\theta \rangle \ne 0$ on
$R_1$. -/
theorem sub_inner_ne_zero_of_mem_rayDomain (hnc : IsMixedNonCoincident Ω θ₀ θ lam) {r₁ : ℝ}
    (hr₁ : r₁ ∈ (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).first.rayDomain) :
    r₁ - ⟪lam, (unitCircleMap θ).1⟫_ℝ ≠ 0 :=
  sub_inner_ne_zero_of_mem_closure_rayDomain hnc (subset_closure hr₁)
end MixedNonvanishingBounds

end Papers.arxiv_2510_07480
