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

public import Papers.arxiv_2510_07480.MixedParallel

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Mixed Parallel–Fanbeam Intersection Diffeomorphism and Hilbert-Type Kernels

Intersection diffeomorphism, curve independence, Hilbert-type projection kernels, and concrete
unit-disk benchmarks for mixed parallel–fanbeam projection pairs $\mathcal{P}^{\theta, \lambda} =
(\mathcal{R}_\theta, \mathcal{F}_\lambda)$ on open bounded connected planar domains $\Omega
\subset \mathbb{R}^2$, formalized under standard Lean axioms inside
`namespace Papers.arxiv_2510_07480`:
1. **Intersection diffeomorphism and curve independence**: smooth ray-intersection map
   `mixedIntersectionMap`, open characterization of $\Upsilon = \mathrm{rayPairDomain}$,
   `IsCurveIndependent`, converse nonvanishing on $R_2$, and agreement with `intersectionMap`.
2. **Explicit Hilbert-type projection kernels and unit-disk witnesses**: $L^\infty \cap L^2$
   kernels $V_1(r_1) = (r_1 - \langle \lambda, \vartheta_\theta \rangle)^{-1}$ and
   $V_2(r_2) = \langle \vartheta_\theta, \vartheta_{r_2} \rangle^{-1}$, spatial kernel ratio
   $\|x - \lambda\|$, scalar uniqueness classification, Radon–fanbeam consistency on
   $\mathcal{D}(\Omega, \mathbb{R})$, and positive/negative `unitBallOpens` benchmarks.

## Main declarations
- `Papers.arxiv_2510_07480.mixedIntersectionMap`,
  `Papers.arxiv_2510_07480.mixedParallelFanbeamPair_rayPairDomain_eq`,
  `Papers.arxiv_2510_07480.isCurveIndependent_mixedParallelFanbeamPair`,
  `Papers.arxiv_2510_07480.mixedParallelFanbeamPair_intersectionMap_eq`.
- `Papers.arxiv_2510_07480.mixedParallelKernel`,
  `Papers.arxiv_2510_07480.mixedFanbeamKernel`,
  `Papers.arxiv_2510_07480.mixedParallelFanbeamPair_spatialKernelRatio`,
  `Papers.arxiv_2510_07480.isProjKernelPair_mixedParallelFanbeamPair`,
  `Papers.arxiv_2510_07480.isProjKernelPair_mixedParallelFanbeamPair_iff`,
  `Papers.arxiv_2510_07480.integral_realRadonTransform_div_eq_integral_fanbeamTransform_div`.
- `Papers.arxiv_2510_07480.isProjKernelPair_parallelPair_unitBallOpens`,
  `Papers.arxiv_2510_07480.closure_unitBallOpens_subset_fanbeamSlitPlane_neg_two`,
  `Papers.arxiv_2510_07480.isMixedNonCoincident_unitBallOpens`,
  `Papers.arxiv_2510_07480.isProjKernelPair_mixedParallelFanbeamPair_unitBallOpens`,
  and `not_isCurveIndependent_mixedParallelFanbeamPair_unitBallOpens_pi_div_two`.

## Source correspondence
From `Determination_Range_conditions.tex`:
- `\label{section_appendix_different_projection_geometries}`:
  `isProjKernelPair_parallelPair_unitBallOpens`.
- `\label{equ_mixed_projectoin_Omega}`, `\label{equ_mixed_projectoin_Omega_2}`,
  `\label{fig_mixed_proj}`: `inner_unitCircleMap_ne_zero_of_isCurveIndependent`,
  `not_isMixedNonCoincident_unitBallOpens_pi_div_two`,
  `not_isCurveIndependent_mixedParallelFanbeamPair_unitBallOpens_pi_div_two`.
- `\label{equ_connection_radon_fanbeam1}`, `\label{equ_connection_radon_fanbeam2}`:
  `mixedParallelFanbeamPair_second_paramInv_eq`, `mixedIntersectionMap`,
  `contDiffOn_mixedIntersectionMap`, `mixedParallelFanbeamPair_rayPairDomain_eq`,
  `isCurveIndependent_mixedParallelFanbeamPair`, `mixedParallelFanbeamPair_intersectionMap_eq`.
- `\label{equ_mixed_ansatz_dcc}`, `\label{mixed_kernel_result}`:
  `mixedParallelKernel`, `mixedFanbeamKernel`, `mixedParallelFanbeamPair_spatialKernelRatio`,
  `mixedParallelFanbeamPair_spatialKernelRatio_eq_paramInv`, `memLp_mixedParallelKernel_top`,
  `memLp_mixedParallelKernel_two`, `locallyIntegrableOn_mixedParallelKernel`,
  `memLp_mixedFanbeamKernel_top`, `memLp_mixedFanbeamKernel_two`,
  `locallyIntegrableOn_mixedFanbeamKernel`, `isProjKernelPair_mixedParallelFanbeamPair`,
  `isProjKernelPair_mixedParallelFanbeamPair_iff`,
  `integral_realRadonTransform_div_eq_integral_fanbeamTransform_div`,
  `closure_unitBallOpens_subset_fanbeamSlitPlane_neg_two`, `isMixedNonCoincident_unitBallOpens`,
  `isProjKernelPair_mixedParallelFanbeamPair_unitBallOpens`.
-/

public section

namespace Papers.arxiv_2510_07480

open MeasureTheory InnerProductSpace TopologicalSpace Set Filter
open scoped Topology ContDiff Distributions ENNReal NNReal

/-! ### 3. Intersection Diffeomorphism and Curve Independence -/

section MixedIntersectionMap
/-- Explicit ray-intersection map $X(r_1, r_2) = \lambda + \frac{r_1 - \langle \lambda,
\vartheta_\theta \rangle}{\langle \vartheta_\theta, \vartheta_{r_2} \rangle}\,\vartheta_{r_2}$ for
the mixed parallel–fanbeam geometry. -/
noncomputable def mixedIntersectionMap (θ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  lam + ((q.1 - ⟪lam, (unitCircleMap θ).1⟫_ℝ) /
    ⟪(unitCircleMap θ).1, (unitCircleMap q.2).1⟫_ℝ) • (unitCircleMap q.2).1
lemma mixedIntersectionMap_def (θ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    mixedIntersectionMap θ lam = fun q : ℝ × ℝ ↦ lam + ((q.1 - ⟪lam, (unitCircleMap θ).1⟫_ℝ) /
      ⟪(unitCircleMap θ).1, (unitCircleMap q.2).1⟫_ℝ) • (unitCircleMap q.2).1 := by
  unfold mixedIntersectionMap; rfl
@[simp, grind =] theorem mixedIntersectionMap_apply (θ : ℝ) (lam : EuclideanSpace ℝ (Fin 2))
    (q : ℝ × ℝ) : mixedIntersectionMap θ lam q = lam + ((q.1 - ⟪lam, (unitCircleMap θ).1⟫_ℝ) /
      ⟪(unitCircleMap θ).1, (unitCircleMap q.2).1⟫_ℝ) • (unitCircleMap q.2).1 := by
  rw [mixedIntersectionMap_def]
/-- `mixedIntersectionMap θ lam` is smooth (`ContDiffOn ℝ ⊤`) on the open non-orthogonal locus
$\{(r_1, r_2) \in \mathbb{R}^2 \mid \langle \vartheta_\theta, \vartheta_{r_2} \rangle \ne 0\}$. -/
theorem contDiffOn_mixedIntersectionMap (θ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ ⊤ (mixedIntersectionMap θ lam)
      {q : ℝ × ℝ | ⟪(unitCircleMap θ).1, (unitCircleMap q.2).1⟫_ℝ ≠ 0} := by
  have hu₂ := contDiff_unitCircleMap_val.comp (contDiff_snd (E := ℝ) (F := ℝ))
  have hnum : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ q.1 - ⟪lam, (unitCircleMap θ).1⟫_ℝ) :=
    contDiff_fst.sub contDiff_const
  have hden := (contDiff_const (c := (unitCircleMap θ).1)).inner ℝ hu₂
  exact contDiffOn_const.add
    ((hnum.contDiffOn.div hden.contDiffOn fun _ hq ↦ hq).smul hu₂.contDiffOn)
private lemma mixedIntersectionMap_eq_self_of_inner_ne_zero {θ₀ θ : ℝ}
    {lam x : EuclideanSpace ℝ (Fin 2)}
    (hne : ⟪(unitCircleMap θ).1, (unitCircleMap (shiftedArg θ₀ (x - lam))).1⟫_ℝ ≠ 0) :
    mixedIntersectionMap θ lam (⟪x, (unitCircleMap θ).1⟫_ℝ, shiftedArg θ₀ (x - lam)) = x := by
  have hrat := (div_eq_iff hne).mpr (inner_sub_eq_norm_sub_mul_inner θ₀ θ lam x)
  rw [mixedIntersectionMap_apply, hrat, norm_smul_unitCircleMap_shiftedArg, add_sub_cancel]
end MixedIntersectionMap

section MixedCurveIndependence
variable (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ₀ θ : ℝ) (lam : EuclideanSpace ℝ (Fin 2))
  (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
  (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
  (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fanbeamSlitPlane θ₀ lam)
/-- Operator-coordinate form $\tau_2(x) = (\rho_1(x) - \langle \lambda, \vartheta_\theta \rangle) /
\langle \vartheta_\theta, \vartheta_{\rho_2(x)} \rangle$ of the fanbeam ray-distance formula. -/
theorem mixedParallelFanbeamPair_second_paramInv_eq (hnc : IsMixedNonCoincident Ω θ₀ θ lam)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.paramInv x =
      ((mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).first.rayInv x -
          ⟪lam, (unitCircleMap θ).1⟫_ℝ) /
        ⟪(unitCircleMap θ).1,
          (unitCircleMap
            ((mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.rayInv x)).1⟫_ℝ := by
  simpa only [mixedParallelFanbeamPair_first, mixedParallelFanbeamPair_second,
    parallelSingleProj_rayInv, fanbeamSingleProj_rayInv, fanbeamSingleProj_paramInv] using
    norm_sub_eq_mixed_ratio hnc hx
/-- Under `IsMixedNonCoincident`, `mixedIntersectionMap θ lam` is a left inverse to `rayPairMap` on
$\Omega$. -/
theorem mixedIntersectionMap_rayPairMap (hnc : IsMixedNonCoincident Ω θ₀ θ lam)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    mixedIntersectionMap θ lam
      ((mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).rayPairMap x) = x := by
  rw [mixedParallelFanbeamPair_rayPairMap]
  exact mixedIntersectionMap_eq_self_of_inner_ne_zero
    (inner_unitCircleMap_shiftedArg_ne_zero hnc hx)
/-- Exact open-locus characterization of $\Upsilon = \mathrm{rayPairDomain}$ for
`mixedParallelFanbeamPair` under `IsMixedNonCoincident`. -/
theorem mixedParallelFanbeamPair_rayPairDomain_eq (hnc : IsMixedNonCoincident Ω θ₀ θ lam) :
    (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).rayPairDomain =
      {q : ℝ × ℝ | q.2 ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) ∧
        ⟪(unitCircleMap θ).1, (unitCircleMap q.2).1⟫_ℝ ≠ 0 ∧
        0 < (q.1 - ⟪lam, (unitCircleMap θ).1⟫_ℝ) /
          ⟪(unitCircleMap θ).1, (unitCircleMap q.2).1⟫_ℝ ∧
        mixedIntersectionMap θ lam q ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))} := by
  let P := mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub
  ext q; rw [P.mem_rayPairDomain_iff]
  refine ⟨?_, fun ⟨hq₂_Ioo, hden, ht_pos, hxΩ⟩ ↦ ?_⟩
  · rintro ⟨x, hxΩ, rfl⟩
    have hslit := hsub (subset_closure hxΩ)
    have hrat := (norm_sub_eq_mixed_ratio hnc hxΩ).symm
    have hleft := mixedIntersectionMap_rayPairMap Ω θ₀ θ lam hbdd hconn hsub hnc hxΩ
    rw [mixedParallelFanbeamPair_rayPairMap] at hleft ⊢
    exact ⟨(mem_fanbeamSlitPlane_iff_mem_Ioo.mp hslit).2,
      inner_unitCircleMap_shiftedArg_ne_zero hnc hxΩ,
      hrat ▸ norm_sub_pos_of_mem_fanbeamSlitPlane hslit, hleft.symm ▸ hxΩ⟩
  · refine ⟨mixedIntersectionMap θ lam q, hxΩ, ?_⟩
    rw [mixedParallelFanbeamPair_rayPairMap, mixedIntersectionMap_apply]; ext
    · rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_comm (unitCircleMap θ).1 (unitCircleMap q.2).1, div_mul_cancel₀ _ hden,
        add_sub_cancel]
    · rw [add_sub_cancel_left]
      exact shiftedArg_smul_unitCircleMap ht_pos ⟨hq₂_Ioo.1.le, hq₂_Ioo.2⟩
/-- Under `IsMixedNonCoincident`, $\Upsilon = \mathrm{rayPairDomain}$ of `mixedParallelFanbeamPair`
is open in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_mixedParallelFanbeamPair_rayPairDomain (hnc : IsMixedNonCoincident Ω θ₀ θ lam) :
    IsOpen (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).rayPairDomain := by
  rw [mixedParallelFanbeamPair_rayPairDomain_eq Ω θ₀ θ lam hbdd hconn hsub hnc]
  let U : Set (ℝ × ℝ) := {q | ⟪(unitCircleMap θ).1, (unitCircleMap q.2).1⟫_ℝ ≠ 0}
  have hden_cont : Continuous (fun q : ℝ × ℝ ↦ ⟪(unitCircleMap θ).1, (unitCircleMap q.2).1⟫_ℝ) :=
    continuous_const.inner (contDiff_unitCircleMap_val.continuous.comp continuous_snd)
  have hU_open : IsOpen U := isOpen_ne_fun hden_cont continuous_const
  let tfun : ℝ × ℝ → ℝ := fun q ↦
    (q.1 - ⟪lam, (unitCircleMap θ).1⟫_ℝ) / ⟪(unitCircleMap θ).1, (unitCircleMap q.2).1⟫_ℝ
  have htfun_cont : ContinuousOn tfun U :=
    (continuous_fst.sub continuous_const).continuousOn.div hden_cont.continuousOn fun _ hq ↦ hq
  have hU₀ : IsOpen (Prod.snd ⁻¹' Set.Ioo θ₀ (θ₀ + 2 * Real.pi) : Set (ℝ × ℝ)) :=
    isOpen_Ioo.preimage continuous_snd
  have hU₁ := htfun_cont.isOpen_inter_preimage hU_open (isOpen_Ioi (a := (0 : ℝ)))
  have hU₂ :=
    (contDiffOn_mixedIntersectionMap θ lam).continuousOn.isOpen_inter_preimage hU_open Ω.isOpen
  convert hU₀.inter (hU₁.inter hU₂) using 1
  ext q; simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, U, tfun]; tauto
/-- **Curve Independence of Mixed Parallel–Fanbeam Projections**: under `IsMixedNonCoincident`,
`mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub` satisfies `IsCurveIndependent`. -/
theorem isCurveIndependent_mixedParallelFanbeamPair (hnc : IsMixedNonCoincident Ω θ₀ θ lam) :
    IsCurveIndependent (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub) := by
  let P := mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub
  rw [P.isCurveIndependent_iff_exists_contDiffOn_leftInv]
  refine ⟨isOpen_mixedParallelFanbeamPair_rayPairDomain Ω θ₀ θ lam hbdd hconn hsub hnc,
    mixedIntersectionMap θ lam, ((contDiffOn_mixedIntersectionMap θ lam).of_le le_top).mono
      fun q hq ↦ ?_, fun _ hx ↦ mixedIntersectionMap_rayPairMap Ω θ₀ θ lam hbdd hconn hsub hnc hx⟩
  rw [mixedParallelFanbeamPair_rayPairDomain_eq Ω θ₀ θ lam hbdd hconn hsub hnc] at hq
  exact hq.2.1
/-- Conversely, `IsCurveIndependent` on `mixedParallelFanbeamPair` forces $\langle \vartheta_\theta,
\vartheta_{r_2} \rangle \ne 0$ for every fanbeam ray $r_2 \in R_2$ hitting $\Omega$. -/
theorem inner_unitCircleMap_ne_zero_of_isCurveIndependent
    [IsCurveIndependent (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub)] {r₂ : ℝ}
    (hr₂ : r₂ ∈ (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.rayDomain) :
    ⟪(unitCircleMap θ).1, (unitCircleMap r₂).1⟫_ℝ ≠ 0 := by
  let P := mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub
  rw [mixedParallelFanbeamPair_second, fanbeamSingleProj_rayDomain] at hr₂
  obtain ⟨x, hx, rfl⟩ := hr₂; intro hzero
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  let r₂ := shiftedArg θ₀ (x - lam); let s := ε / 2
  have hs : 0 < s := half_pos hε
  let y := x + s • (unitCircleMap r₂).1
  have hnorm_u : ‖(unitCircleMap r₂).1‖ = 1 := by simp
  have hyΩ : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs.le, hnorm_u, mul_one]; exact half_lt_self hε
  have hr₂_Ioo := (mem_fanbeamSlitPlane_iff_mem_Ioo.mp (hsub (subset_closure hx))).2
  have hy_sub : y - lam = (‖x - lam‖ + s) • (unitCircleMap r₂).1 := by
    calc
      y - lam = (x - lam) + s • (unitCircleMap r₂).1 := by simp only [y]; abel
      _ = ‖x - lam‖ • (unitCircleMap r₂).1 + s • (unitCircleMap r₂).1 := by
            rw [norm_smul_unitCircleMap_shiftedArg]
      _ = (‖x - lam‖ + s) • (unitCircleMap r₂).1 := (add_smul _ _ _).symm
  have hpair : P.rayPairMap y = P.rayPairMap x := by
    rw [mixedParallelFanbeamPair_rayPairMap, mixedParallelFanbeamPair_rayPairMap]; ext
    · have hr₂_zero : ⟪(unitCircleMap θ).1, (unitCircleMap r₂).1⟫_ℝ = 0 := hzero
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_comm (unitCircleMap θ).1 (unitCircleMap r₂).1, hr₂_zero, mul_zero, add_zero]
    · rw [hy_sub]
      exact shiftedArg_smul_unitCircleMap (add_pos_of_nonneg_of_pos (norm_nonneg _) hs)
        ⟨hr₂_Ioo.1.le, hr₂_Ioo.2⟩
  have hyx := IsCurveIndependent.injOn_rayPairMap (P := P) hyΩ hx hpair
  have h0 : ‖y - x‖ = 0 := by rw [hyx, sub_self, norm_zero]
  rw [show y - x = s • (unitCircleMap r₂).1 from add_sub_cancel_left _ _, norm_smul,
    Real.norm_of_nonneg hs.le, hnorm_u, mul_one] at h0
  exact hs.ne' h0
/-- Under `IsCurveIndependent`, the abstract intersection map of `mixedParallelFanbeamPair` agrees
with `mixedIntersectionMap θ lam` at every $q \in \Upsilon$. -/
theorem mixedParallelFanbeamPair_intersectionMap_eq
    [IsCurveIndependent (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub)] {q : ℝ × ℝ}
    (hq : q ∈ (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).rayPairDomain) :
    (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).intersectionMap q =
      mixedIntersectionMap θ lam q :=
  ((mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).intersectionMap_eq_of_leftInvOn
    (fun x hx ↦ by
      rw [mixedParallelFanbeamPair_rayPairMap]
      refine mixedIntersectionMap_eq_self_of_inner_ne_zero
        (inner_unitCircleMap_ne_zero_of_isCurveIndependent Ω θ₀ θ lam hbdd hconn hsub ?_)
      rw [mixedParallelFanbeamPair_second, fanbeamSingleProj_rayDomain]
      exact ⟨x, hx, rfl⟩) hq).symm
end MixedCurveIndependence

/-! ### 4. Explicit Hilbert-Type Projection Kernels and Scalar Uniqueness -/

section MixedKernelDefs
/-- Parallel-beam Hilbert-type projection kernel $V_1(r_1) = (r_1 - \langle \lambda,
\vartheta_\theta \rangle)^{-1}$. -/
noncomputable def mixedParallelKernel (θ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ) : ℝ :=
  (r₁ - ⟪lam, (unitCircleMap θ).1⟫_ℝ)⁻¹
lemma mixedParallelKernel_def (θ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    mixedParallelKernel θ lam = fun r₁ : ℝ ↦ (r₁ - ⟪lam, (unitCircleMap θ).1⟫_ℝ)⁻¹ := by
  unfold mixedParallelKernel; rfl
@[simp, grind =] theorem mixedParallelKernel_apply (θ : ℝ) (lam : EuclideanSpace ℝ (Fin 2))
    (r₁ : ℝ) : mixedParallelKernel θ lam r₁ = (r₁ - ⟪lam, (unitCircleMap θ).1⟫_ℝ)⁻¹ := by
  rw [mixedParallelKernel_def]
/-- Fanbeam Hilbert-type projection kernel $V_2(r_2) = \langle \vartheta_\theta, \vartheta_{r_2}
\rangle^{-1}$. -/
noncomputable def mixedFanbeamKernel (θ : ℝ) (r₂ : ℝ) : ℝ :=
  (⟪(unitCircleMap θ).1, (unitCircleMap r₂).1⟫_ℝ)⁻¹
lemma mixedFanbeamKernel_def (θ : ℝ) :
    mixedFanbeamKernel θ = fun r₂ : ℝ ↦ (⟪(unitCircleMap θ).1, (unitCircleMap r₂).1⟫_ℝ)⁻¹ := by
  unfold mixedFanbeamKernel; rfl
@[simp, grind =] theorem mixedFanbeamKernel_apply (θ : ℝ) (r₂ : ℝ) :
    mixedFanbeamKernel θ r₂ = (⟪(unitCircleMap θ).1, (unitCircleMap r₂).1⟫_ℝ)⁻¹ := by
  rw [mixedFanbeamKernel_def]
/-- Cosine form $V_2(r_2) = (\cos(\theta - r_2))^{-1}$ of `mixedFanbeamKernel`. -/
theorem mixedFanbeamKernel_eq_inv_cos (θ r₂ : ℝ) :
    mixedFanbeamKernel θ r₂ = (Real.cos (θ - r₂))⁻¹ := by
  rw [mixedFanbeamKernel_apply, inner_unitCircleMap_eq_cos]
end MixedKernelDefs

section MixedKernelTheorems
variable (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (θ₀ θ : ℝ) (lam : EuclideanSpace ℝ (Fin 2))
  (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
  (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
  (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fanbeamSlitPlane θ₀ lam)
/-- On $\Omega$, the spatial kernel ratio of `mixedParallelFanbeamPair` equals $\|x - \lambda\|$. -/
theorem mixedParallelFanbeamPair_spatialKernelRatio {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).spatialKernelRatio x = ‖x - lam‖ := by
  rw [ProjPairOperator.spatialKernelRatio_apply, mixedParallelFanbeamPair_first,
    mixedParallelFanbeamPair_second, parallelSingleProj_spatialWeight,
    abs_planarInvJacDet_parallelSingleProj_symm, fanbeamSingleProj_spatialWeight,
    abs_planarInvJacDet_fanbeamSingleProj_symm Ω θ₀ lam hbdd hconn hsub hx, mul_one, one_mul,
    one_div, inv_inv]
/-- On $\Omega$, the spatial kernel ratio of `mixedParallelFanbeamPair` equals $\tau_2(x)$. -/
theorem mixedParallelFanbeamPair_spatialKernelRatio_eq_paramInv {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).spatialKernelRatio x =
      (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.paramInv x := by
  rw [mixedParallelFanbeamPair_spatialKernelRatio Ω θ₀ θ lam hbdd hconn hsub hx,
    mixedParallelFanbeamPair_second, fanbeamSingleProj_paramInv]
/-- Under `IsMixedNonCoincident`, `mixedParallelKernel θ lam` belongs to $L^\infty(R_1)$. -/
theorem memLp_mixedParallelKernel_top (hnc : IsMixedNonCoincident Ω θ₀ θ lam) :
    MemLp (mixedParallelKernel θ lam) ⊤
      (volume.restrict (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).first.rayDomain) := by
  let P := mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub
  obtain ⟨δ, hδ, hlt⟩ :=
    (isMixedNonCoincident_iff_exists_pos_lt_abs_sub_rayDomain Ω θ₀ θ lam hbdd hconn hsub).mp hnc
  have hmeas : Measurable (mixedParallelKernel θ lam) :=
    mixedParallelKernel_def θ lam ▸ (measurable_id.sub measurable_const).inv
  refine memLp_top_of_bound hmeas.aestronglyMeasurable δ⁻¹ ?_
  filter_upwards [ae_restrict_mem P.first.isOpen_rayDomain.measurableSet] with r₁ hr₁
  rw [mixedParallelKernel_apply, Real.norm_eq_abs, abs_inv]; exact inv_anti₀ hδ (hlt r₁ hr₁).le
/-- Under `IsMixedNonCoincident`, `mixedParallelKernel θ lam` belongs to $L^2(R_1)$. -/
theorem memLp_mixedParallelKernel_two (hnc : IsMixedNonCoincident Ω θ₀ θ lam) :
    MemLp (mixedParallelKernel θ lam) 2
      (volume.restrict (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).first.rayDomain) :=
  (memLp_mixedParallelKernel_top Ω θ₀ θ lam hbdd hconn hsub hnc).mono_exponent le_top
/-- Under `IsMixedNonCoincident`, `mixedParallelKernel θ lam` is locally integrable on $R_1$. -/
theorem locallyIntegrableOn_mixedParallelKernel (hnc : IsMixedNonCoincident Ω θ₀ θ lam) :
    LocallyIntegrableOn (mixedParallelKernel θ lam)
      (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).first.rayDomain volume :=
  (show IntegrableOn _ _ volume from
    (memLp_mixedParallelKernel_two Ω θ₀ θ lam hbdd hconn hsub hnc).integrable
      one_le_two).locallyIntegrableOn
/-- Under `IsMixedNonCoincident`, `mixedFanbeamKernel θ` belongs to $L^\infty(R_2)$. -/
theorem memLp_mixedFanbeamKernel_top (hnc : IsMixedNonCoincident Ω θ₀ θ lam) :
    MemLp (mixedFanbeamKernel θ) ⊤
      (volume.restrict (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.rayDomain) := by
  let P := mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub
  obtain ⟨δ, hδ, hlt⟩ :=
    (isMixedNonCoincident_iff_exists_pos_lt_abs_inner_rayDomain Ω θ₀ θ lam hbdd hconn hsub).mp hnc
  have hmeas : Measurable (mixedFanbeamKernel θ) := mixedFanbeamKernel_def θ ▸
    (continuous_const.inner contDiff_unitCircleMap_val.continuous).measurable.inv
  refine memLp_top_of_bound hmeas.aestronglyMeasurable δ⁻¹ ?_
  filter_upwards [ae_restrict_mem P.second.isOpen_rayDomain.measurableSet] with r₂ hr₂
  rw [mixedFanbeamKernel_apply, Real.norm_eq_abs, abs_inv]; exact inv_anti₀ hδ (hlt r₂ hr₂).le
/-- Under `IsMixedNonCoincident`, `mixedFanbeamKernel θ` belongs to $L^2(R_2)$. -/
theorem memLp_mixedFanbeamKernel_two (hnc : IsMixedNonCoincident Ω θ₀ θ lam) :
    MemLp (mixedFanbeamKernel θ) 2
      (volume.restrict (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.rayDomain) :=
  (memLp_mixedFanbeamKernel_top Ω θ₀ θ lam hbdd hconn hsub hnc).mono_exponent le_top
/-- Under `IsMixedNonCoincident`, `mixedFanbeamKernel θ` is locally integrable on $R_2$. -/
theorem locallyIntegrableOn_mixedFanbeamKernel (hnc : IsMixedNonCoincident Ω θ₀ θ lam) :
    LocallyIntegrableOn (mixedFanbeamKernel θ)
      (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.rayDomain volume :=
  (show IntegrableOn _ _ volume from
    (memLp_mixedFanbeamKernel_two Ω θ₀ θ lam hbdd hconn hsub hnc).integrable
      one_le_two).locallyIntegrableOn
/-- **Mixed Parallel–Fanbeam Hilbert Kernel Theorem**: under `IsMixedNonCoincident`,
`(mixedParallelKernel θ lam, mixedFanbeamKernel θ)` is a projection kernel pair for
`mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub`. -/
theorem isProjKernelPair_mixedParallelFanbeamPair (hnc : IsMixedNonCoincident Ω θ₀ θ lam) :
    (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).IsProjKernelPair
      (mixedParallelKernel θ lam) (mixedFanbeamKernel θ) := by
  let P := mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub
  have := isCurveIndependent_mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub hnc
  rw [P.isProjKernelPair_iff_spatialKernelRatio
    (locallyIntegrableOn_mixedParallelKernel Ω θ₀ θ lam hbdd hconn hsub hnc)
    (locallyIntegrableOn_mixedFanbeamKernel Ω θ₀ θ lam hbdd hconn hsub hnc)]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem P.first.isOpen_rayDomain.measurableSet] with r₁ hr₁
    exact mixedParallelKernel_apply θ lam r₁ ▸
      inv_ne_zero (sub_inner_ne_zero_of_mem_rayDomain hnc hr₁)
  · filter_upwards [ae_restrict_mem P.second.isOpen_rayDomain.measurableSet] with r₂ hr₂
    exact mixedFanbeamKernel_apply θ r₂ ▸
      inv_ne_zero (inner_unitCircleMap_ne_zero_of_mem_rayDomain hnc hr₂)
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [mixedParallelFanbeamPair_spatialKernelRatio Ω θ₀ θ lam hbdd hconn hsub hx,
      mixedFanbeamKernel_apply, mixedParallelKernel_apply, inv_div_inv]
    simpa only [P, mixedParallelFanbeamPair_first, mixedParallelFanbeamPair_second,
      parallelSingleProj_rayInv, fanbeamSingleProj_rayInv] using norm_sub_eq_mixed_ratio hnc hx
/-- **Uniqueness Classification of Mixed Parallel–Fanbeam Projection Kernels**: under
`IsMixedNonCoincident`, $(V_1, V_2)$ is a projection kernel pair for `mixedParallelFanbeamPair` iff
it agrees a.e. on $R_1 \times R_2$ with a nonzero scalar multiple of
`(mixedParallelKernel θ lam, mixedFanbeamKernel θ)`. -/
theorem isProjKernelPair_mixedParallelFanbeamPair_iff (hnc : IsMixedNonCoincident Ω θ₀ θ lam)
    {V₁ V₂ : ℝ → ℝ} :
    (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).IsProjKernelPair V₁ V₂ ↔
      ∃ c : ℝ, c ≠ 0 ∧
        (V₁ =ᵐ[volume.restrict
          (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).first.rayDomain]
          fun r₁ ↦ c * mixedParallelKernel θ lam r₁) ∧
        (V₂ =ᵐ[volume.restrict
          (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.rayDomain]
          fun r₂ ↦ c * mixedFanbeamKernel θ r₂) := by
  have := isCurveIndependent_mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub hnc
  have h₀ := isProjKernelPair_mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub hnc
  refine ⟨fun h ↦ h₀.exists_const_mul_ae_eq h, fun ⟨c, hc, hV₁, hV₂⟩ ↦
    (h₀.const_smul hc).congr_ae (by filter_upwards [hV₁] with _ hr using hr.symm)
      (by filter_upwards [hV₂] with _ hr using hr.symm)⟩
private lemma first_eval_mul_kernel_eq (f : 𝓓(Ω, ℝ)) (r₁ : ℝ) :
    (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).first.eval f r₁ *
      mixedParallelKernel θ lam r₁ =
      realRadonTransform f (unitCircleMap θ) r₁ / (r₁ - ⟪lam, (unitCircleMap θ).1⟫_ℝ) := by
  rw [mixedParallelFanbeamPair_first, parallelSingleProj_eval_eq_realRadonTransform,
    mixedParallelKernel_apply, div_eq_mul_inv]
private lemma second_eval_mul_kernel_eq (f : 𝓓(Ω, ℝ)) {r₂ : ℝ}
    (hr₂ : r₂ ∈ (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.rayDomain) :
    (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.eval f r₂ *
      mixedFanbeamKernel θ r₂ =
      fanbeamTransform lam f r₂ / ⟪(unitCircleMap θ).1, (unitCircleMap r₂).1⟫_ℝ := by
  rw [mixedParallelFanbeamPair_second] at hr₂ ⊢
  rw [fanbeamSingleProj_eval_eq_of_mem_rayDomain Ω θ₀ lam hbdd hconn hsub f hr₂,
    mixedFanbeamKernel_apply, div_eq_mul_inv]
/-- Integrability of $r_1 \mapsto [\mathcal{R}_\theta f](r_1) / (r_1 - \langle \lambda,
\vartheta_\theta \rangle)$ on $R_1$ under `IsMixedNonCoincident`. -/
theorem integrableOn_realRadonTransform_div (hnc : IsMixedNonCoincident Ω θ₀ θ lam)
    (f : 𝓓(Ω, ℝ)) :
    IntegrableOn
      (fun r₁ ↦ realRadonTransform f (unitCircleMap θ) r₁ / (r₁ - ⟪lam, (unitCircleMap θ).1⟫_ℝ))
      (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).first.rayDomain volume := by
  let P := mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub
  exact (P.first.integrableOn_eval_mul
    (locallyIntegrableOn_mixedParallelKernel Ω θ₀ θ lam hbdd hconn hsub hnc) f).congr_fun
    (fun r₁ _ ↦ first_eval_mul_kernel_eq Ω θ₀ θ lam hbdd hconn hsub f r₁)
    P.first.isOpen_rayDomain.measurableSet
/-- Integrability of $r_2 \mapsto [\mathcal{F}_\lambda f](r_2) / \langle \vartheta_\theta,
\vartheta_{r_2} \rangle$ on $R_2$ under `IsMixedNonCoincident`. -/
theorem integrableOn_fanbeamTransform_div (hnc : IsMixedNonCoincident Ω θ₀ θ lam) (f : 𝓓(Ω, ℝ)) :
    IntegrableOn
      (fun r₂ ↦ fanbeamTransform lam f r₂ / ⟪(unitCircleMap θ).1, (unitCircleMap r₂).1⟫_ℝ)
      (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.rayDomain volume := by
  let P := mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub
  exact (P.second.integrableOn_eval_mul
    (locallyIntegrableOn_mixedFanbeamKernel Ω θ₀ θ lam hbdd hconn hsub hnc) f).congr_fun
    (fun _ hr₂ ↦ second_eval_mul_kernel_eq Ω θ₀ θ lam hbdd hconn hsub f hr₂)
    P.second.isOpen_rayDomain.measurableSet
/-- **Parallel–Fanbeam Hilbert Consistency Identity**: under `IsMixedNonCoincident`, every
$f \in \mathcal{D}(\Omega, \mathbb{R})$ satisfies
$\int_{R_1} [\mathcal{R}_\theta f](r_1) / (r_1 - \langle \lambda, \vartheta_\theta \rangle)\,dr_1 =
\int_{R_2} [\mathcal{F}_\lambda f](r_2) / \langle \vartheta_\theta, \vartheta_{r_2} \rangle\,dr_2$.
-/
theorem integral_realRadonTransform_div_eq_integral_fanbeamTransform_div
    (hnc : IsMixedNonCoincident Ω θ₀ θ lam) (f : 𝓓(Ω, ℝ)) :
    ∫ r₁ in (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).first.rayDomain,
        realRadonTransform f (unitCircleMap θ) r₁ / (r₁ - ⟪lam, (unitCircleMap θ).1⟫_ℝ) =
      ∫ r₂ in (mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub).second.rayDomain,
        fanbeamTransform lam f r₂ / ⟪(unitCircleMap θ).1, (unitCircleMap r₂).1⟫_ℝ := by
  let P := mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub
  have heq :=
    (isProjKernelPair_mixedParallelFanbeamPair Ω θ₀ θ lam hbdd hconn hsub hnc).integral_eval_eq f
  have h₁ := setIntegral_congr_fun (μ := volume) P.first.isOpen_rayDomain.measurableSet
    fun r₁ _ ↦ first_eval_mul_kernel_eq Ω θ₀ θ lam hbdd hconn hsub f r₁
  have h₂ := setIntegral_congr_fun (μ := volume) P.second.isOpen_rayDomain.measurableSet
    fun _ hr₂ ↦ second_eval_mul_kernel_eq Ω θ₀ θ lam hbdd hconn hsub f hr₂
  exact h₁.symm.trans (heq.trans h₂)
end MixedKernelTheorems

/-! ### 5. Concrete Unit-Disk Intended-Domain Witnesses -/

section UnitDiskWitness
/-- Concrete two-parallel-beam witness on `unitBallOpens` at angles $0$ and $\pi/4$: $(1, 1)$ is an
unconditionally certified projection kernel pair. -/
theorem isProjKernelPair_parallelPair_unitBallOpens :
    (parallelPair unitBallOpens 0 (Real.pi / 4) isBounded_unitBallOpens
      isConnected_unitBallOpens).IsProjKernelPair (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  refine isProjKernelPair_parallelPair_const_one unitBallOpens isBounded_unitBallOpens
    isConnected_unitBallOpens ?_
  rw [sub_zero, Real.sin_pi_div_four]; positivity
/-- The closed unit disk $\overline{B(0, 1)}$ lies inside $M_{-\pi}((-2, 0))$. -/
theorem closure_unitBallOpens_subset_fanbeamSlitPlane_neg_two :
    closure (unitBallOpens : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      fanbeamSlitPlane (-Real.pi) (planarEuclideanEquiv (-2, 0)) := by
  intro x hx
  have hcb : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Metric.closure_ball_subset_closedBall (coe_unitBallOpens ▸ hx)
  have hnorm : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hcb
  have hx0_abs : |x 0| ≤ 1 := (Real.norm_eq_abs (x 0) ▸ PiLp.norm_apply_le x 0).trans hnorm
  have hdiff0 : 1 ≤ (x - planarEuclideanEquiv (-2, 0)) 0 := by
    change 1 ≤ x 0 - (planarEuclideanEquiv (-2, 0)).ofLp 0
    linarith [(abs_le.mp hx0_abs).1, planarEuclideanEquiv_ofLp_zero (-2, (0 : ℝ))]
  rw [mem_fanbeamSlitPlane_iff]; refine ⟨fun heq ↦ ?_, fun harg ↦ ?_⟩
  · rw [heq, sub_self] at hdiff0; norm_num at hdiff0
  · have hrec := norm_smul_unitCircleMap_shiftedArg (-Real.pi) (x - planarEuclideanEquiv (-2, 0))
    rw [harg] at hrec
    have hc0 : (x - planarEuclideanEquiv (-2, 0)) 0 = -‖x - planarEuclideanEquiv (-2, 0)‖ := by
      conv_lhs => rw [← hrec]
      simp
    linarith [norm_nonneg (x - planarEuclideanEquiv (-2, 0))]
/-- Concrete non-coincidence witness: `unitBallOpens` with branch angle $-\pi$, parallel-beam angle
$0$, and fanbeam source $(-2, 0)$ satisfies `IsMixedNonCoincident`. -/
theorem isMixedNonCoincident_unitBallOpens :
    IsMixedNonCoincident unitBallOpens (-Real.pi) 0 (planarEuclideanEquiv (-2, 0)) := by
  rw [isMixedNonCoincident_iff_exists_pos_lt_abs_sub_rayDomain unitBallOpens (-Real.pi) 0
    (planarEuclideanEquiv (-2, 0)) isBounded_unitBallOpens isConnected_unitBallOpens
    closure_unitBallOpens_subset_fanbeamSlitPlane_neg_two,
    mixedParallelFanbeamPair_first, parallelSingleProj_unitBallOpens_rayDomain]
  have hinner : ⟪planarEuclideanEquiv (-2, 0), (unitCircleMap 0).1⟫_ℝ = -2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  refine ⟨1, one_pos, fun r₁ hr₁ ↦ ?_⟩
  rw [hinner]; exact (show 1 < r₁ - (-2) by linarith [hr₁.1]).trans_le (le_abs_self _)
/-- Unconditional curve-independence witness on `unitBallOpens` for $\mathcal{P}^{0, (-2, 0)}$. -/
theorem isCurveIndependent_mixedParallelFanbeamPair_unitBallOpens :
    IsCurveIndependent
      (mixedParallelFanbeamPair unitBallOpens (-Real.pi) 0 (planarEuclideanEquiv (-2, 0))
        isBounded_unitBallOpens isConnected_unitBallOpens
        closure_unitBallOpens_subset_fanbeamSlitPlane_neg_two) :=
  isCurveIndependent_mixedParallelFanbeamPair unitBallOpens (-Real.pi) 0
    (planarEuclideanEquiv (-2, 0)) isBounded_unitBallOpens isConnected_unitBallOpens
    closure_unitBallOpens_subset_fanbeamSlitPlane_neg_two isMixedNonCoincident_unitBallOpens
/-- Unconditional concrete intended-domain theorem certifying that
`(mixedParallelKernel 0 (planarEuclideanEquiv (-2, 0)), mixedFanbeamKernel 0)` is a projection
kernel pair for `mixedParallelFanbeamPair` on `unitBallOpens`. -/
theorem isProjKernelPair_mixedParallelFanbeamPair_unitBallOpens :
    (mixedParallelFanbeamPair unitBallOpens (-Real.pi) 0 (planarEuclideanEquiv (-2, 0))
      isBounded_unitBallOpens isConnected_unitBallOpens
      closure_unitBallOpens_subset_fanbeamSlitPlane_neg_two).IsProjKernelPair
      (mixedParallelKernel 0 (planarEuclideanEquiv (-2, 0))) (mixedFanbeamKernel 0) :=
  isProjKernelPair_mixedParallelFanbeamPair unitBallOpens (-Real.pi) 0
    (planarEuclideanEquiv (-2, 0)) isBounded_unitBallOpens isConnected_unitBallOpens
    closure_unitBallOpens_subset_fanbeamSlitPlane_neg_two isMixedNonCoincident_unitBallOpens
private lemma shiftedArg_zero_sub_neg_two :
    shiftedArg (-Real.pi) ((0 : EuclideanSpace ℝ (Fin 2)) - planarEuclideanEquiv (-2, 0)) = 0 := by
  have hsub0 : (0 : EuclideanSpace ℝ (Fin 2)) - planarEuclideanEquiv (-2, 0) =
      (2 : ℝ) • (unitCircleMap 0).1 := by apply PiLp.ext; intro i; fin_cases i <;> simp
  exact hsub0 ▸ shiftedArg_smul_unitCircleMap two_pos
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
/-- Negative benchmark on `unitBallOpens` at parallel-beam angle $\pi/2$: the horizontal fanbeam ray
from $(-2, 0)$ through $0 \in B(0, 1)$ coincides with the horizontal parallel-beam line. -/
theorem not_isMixedNonCoincident_unitBallOpens_pi_div_two :
    ¬IsMixedNonCoincident unitBallOpens (-Real.pi) (Real.pi / 2)
      (planarEuclideanEquiv (-2, 0)) := by
  rw [isMixedNonCoincident_iff]; push Not
  exact ⟨0, subset_closure ⟨0, by simp, shiftedArg_zero_sub_neg_two⟩, 0, by ring⟩
/-- Negative benchmark on `unitBallOpens` at parallel-beam angle $\pi/2$: the coinciding horizontal
ray through $0 \in B(0, 1)$ violates `IsCurveIndependent`. -/
theorem not_isCurveIndependent_mixedParallelFanbeamPair_unitBallOpens_pi_div_two :
    ¬IsCurveIndependent
      (mixedParallelFanbeamPair unitBallOpens (-Real.pi) (Real.pi / 2)
        (planarEuclideanEquiv (-2, 0)) isBounded_unitBallOpens isConnected_unitBallOpens
        closure_unitBallOpens_subset_fanbeamSlitPlane_neg_two) := by
  intro hci
  have h0_ray : (0 : ℝ) ∈ (mixedParallelFanbeamPair unitBallOpens (-Real.pi) (Real.pi / 2)
      (planarEuclideanEquiv (-2, 0)) isBounded_unitBallOpens isConnected_unitBallOpens
      closure_unitBallOpens_subset_fanbeamSlitPlane_neg_two).second.rayDomain := by
    rw [mixedParallelFanbeamPair_second, fanbeamSingleProj_rayDomain]
    exact ⟨0, by simp, shiftedArg_zero_sub_neg_two⟩
  have hne := inner_unitCircleMap_ne_zero_of_isCurveIndependent unitBallOpens (-Real.pi)
    (Real.pi / 2) (planarEuclideanEquiv (-2, 0)) isBounded_unitBallOpens isConnected_unitBallOpens
    closure_unitBallOpens_subset_fanbeamSlitPlane_neg_two h0_ray
  rw [inner_unitCircleMap_eq_cos, sub_zero, Real.cos_pi_div_two] at hne
  exact hne rfl
end UnitDiskWitness

end Papers.arxiv_2510_07480
