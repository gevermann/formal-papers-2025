module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. Sachkov, "Family of Riemannian problems
   on the Heisenberg group", arXiv:2511.20491, https://arxiv.org/abs/2511.20491. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20491.ExponentialMap

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Rigidity
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory

/-!
# Time-Optimal Control Problem `P_ε` on the Heisenberg Group

Formalization of the optimal control formulation `P_ε` from Section 2
(`\label{pr31}`–`\label{pr34}`) of Yu. Sachkov, *"Family of Riemannian problems on the Heisenberg
group"* (`arXiv:2511.20491v1`):

- Closed Euclidean control ball `controlSet` (`u₁² + u₂² + u₃² ≤ 1`), admissible controlled
  trajectories `IsAdmissibleTrajectory`, and time-optimal trajectories `IsTimeOptimalTrajectory`.
- Distance lower bound `dist_le_of_isAdmissibleTrajectory` (`d_ε(0, q₁) ≤ t₁`) from Riemannian
  path-length monotonicity.
- Global controllability `exists_isAdmissibleTrajectory`: every `q₁ ∈ ℝ³` is steered from `0` in
  time `d_ε(0, q₁)`.
- Characterization `isTimeOptimalTrajectory_iff_dist_eq` (`t₁ = d_ε(0, q₁)`) and geodesic
  representation `isTimeOptimalTrajectory_eq_expEps` showing every time-optimal trajectory to
  `q₁ ≠ 0` coincides on `[0, t₁]` with `t ↦ Exp_ε(θ, φ, t)` for some `θ ∈ [-π/2, π/2]` and
  `φ ∈ ℝ`.

## Main declarations

- `Papers.«arxiv-2511.20491».controlSet`,
  `Papers.«arxiv-2511.20491».IsAdmissibleTrajectory`,
  `Papers.«arxiv-2511.20491».IsTimeOptimalTrajectory`: optimal control problem `P_ε`.
- `Papers.«arxiv-2511.20491».dist_le_of_isAdmissibleTrajectory`,
  `Papers.«arxiv-2511.20491».exists_isAdmissibleTrajectory`,
  `Papers.«arxiv-2511.20491».isTimeOptimalTrajectory_iff_dist_eq`,
  `Papers.«arxiv-2511.20491».isTimeOptimalTrajectory_eq_expEps`: global controllability,
  existence of optimal controls, and identification with unit-speed minimizing geodesics.

## Source correspondence

- `riem_heis.tex`, Section 2 (eqs. (1)–(4)).
-/

public section

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2511_20491

/-! ### Optimal Control Problem `P_ε`, Global Controllability, and Optimality -/

section OptimalControl

/-- Control ball `U = {(u₁, u₂, u₃) ∈ ℝ³ | u₁² + u₂² + u₃² ≤ 1}` in problem `P_ε`. -/
@[expose] def controlSet : Set (ℝ × ℝ × ℝ) :=
  {u | u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 ≤ 1}

@[simp] theorem mem_controlSet_iff {u : ℝ × ℝ × ℝ} :
    u ∈ controlSet ↔ u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 ≤ 1 := Iff.rfl

/-- An admissible controlled trajectory `(q, u)` on `[0, t₁]` for problem `P_ε` starting at
`q(0) = 0` and steering to `q(t₁) = q₁`. -/
@[expose] def IsAdmissibleTrajectory (ε : ℝ) (q u : ℝ → ℝ × ℝ × ℝ) (q₁ : ℝ × ℝ × ℝ)
    (t₁ : ℝ) : Prop :=
  0 ≤ t₁ ∧ ContDiffOn ℝ 1 q (Icc 0 t₁) ∧ q 0 = 0 ∧ q t₁ = q₁ ∧
    (∀ t ∈ Icc 0 t₁, u t ∈ controlSet) ∧
    ∀ t ∈ Icc 0 t₁, derivWithin q (Icc 0 t₁) t =
      (u t).1 • frameX₁ (q t) + (u t).2.1 • frameX₂ (q t) + (ε * (u t).2.2) • frameX₃ (q t)

/-- Time-optimality of an admissible trajectory `(q, u)` on `[0, t₁]` steering `0` to `q₁`
in problem `P_ε`. -/
@[expose] def IsTimeOptimalTrajectory (ε : ℝ) (q u : ℝ → ℝ × ℝ × ℝ) (q₁ : ℝ × ℝ × ℝ)
    (t₁ : ℝ) : Prop :=
  IsAdmissibleTrajectory ε q u q₁ t₁ ∧
    ∀ q' u' t₁', IsAdmissibleTrajectory ε q' u' q₁ t₁' → t₁ ≤ t₁'

private lemma norm_mfderiv_admissible_le_one {ε : ℝ} (hε : 0 < ε)
    {q u : ℝ → ℝ × ℝ × ℝ} {t₁ s : ℝ}
    (hq_smooth : ContDiffOn ℝ 1 q (Icc 0 t₁))
    (hu_mem : ∀ t ∈ Icc 0 t₁, u t ∈ controlSet)
    (hode : ∀ t ∈ Icc 0 t₁, derivWithin q (Icc 0 t₁) t =
      (u t).1 • frameX₁ (q t) + (u t).2.1 • frameX₂ (q t) + (ε * (u t).2.2) • frameX₃ (q t))
    (hs : s ∈ Ioo 0 t₁) :
    ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun t ↦ toHeisenberg ε hε (q t)) s (1 : ℝ)‖ ≤ 1 := by
  let γ : ℝ → HeisenbergSpace ε hε := fun t ↦ toHeisenberg ε hε (q t)
  have hs_icc : s ∈ Icc 0 t₁ := Ioo_subset_Icc_self hs
  have hnhds : Icc 0 t₁ ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hq_diff : DifferentiableAt ℝ q s :=
    (hq_smooth.differentiableOn one_ne_zero s hs_icc).differentiableAt hnhds
  have hvel : tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ s)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ s (1 : ℝ)) = deriv q s := by
    have hmd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε) (q s)
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ s)).symm.toContinuousLinearMap) :=
      (hasFDerivAt_id (q s)).hasMFDerivAt
    have hcv := hmd.mdifferentiableAt.curveVelocity_comp_mfderiv hq_diff.hasDerivAt
    rw [hmd.mfderiv, TauCeti.Manifold.curveVelocity_apply] at hcv
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ s (1 : ℝ) =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ s)).symm (deriv q s) at hcv
    rw [hcv, ContinuousLinearEquiv.apply_symm_apply]
  have hnorm_sq : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ s (1 : ℝ)‖ ^ 2 ≤ 1 := by
    rw [heisenbergSpace_norm_sq_eq, hvel, ← derivWithin_of_mem_nhds hnhds, hode s hs_icc]
    simp only [γ, ofHeisenberg_toHeisenberg, frameX₁_apply, frameX₂_apply, frameX₃_apply,
      contactOneForm_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    have halg : ((u s).1 * 1 + (u s).2.1 * 0 + ε * (u s).2.2 * 0) ^ 2 +
        ((u s).1 * 0 + (u s).2.1 * 1 + ε * (u s).2.2 * 0) ^ 2 +
        (ε ^ 2)⁻¹ * (((u s).1 * (-(q s).2.1 / 2) + (u s).2.1 * ((q s).1 / 2) +
          ε * (u s).2.2 * 1) + (q s).2.1 / 2 * ((u s).1 * 1 + (u s).2.1 * 0 +
          ε * (u s).2.2 * 0) - (q s).1 / 2 * ((u s).1 * 0 + (u s).2.1 * 1 +
          ε * (u s).2.2 * 0)) ^ 2 = (u s).1 ^ 2 + (u s).2.1 ^ 2 + (u s).2.2 ^ 2 := by
      field_simp [hε.ne']
      ring
    rw [halg]
    exact mem_controlSet_iff.mp (hu_mem s hs_icc)
  exact le_of_sq_le_sq (by simpa using hnorm_sq) zero_le_one

/-- Every admissible trajectory of `P_ε` steering `0` to `q₁` in time `t₁` satisfies
`d_ε(0, q₁) ≤ t₁`. -/
theorem dist_le_of_isAdmissibleTrajectory {ε : ℝ} (hε : 0 < ε)
    {q u : ℝ → ℝ × ℝ × ℝ} {q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (hadm : IsAdmissibleTrajectory ε q u q₁ t₁) :
    dist (toHeisenberg ε hε 0) (toHeisenberg ε hε q₁) ≤ t₁ := by
  obtain ⟨ht₁, hq_smooth, hq0, hqt1, hu_mem, hode⟩ := hadm
  let γ : ℝ → HeisenbergSpace ε hε := fun t ↦ toHeisenberg ε hε (q t)
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 γ (Icc 0 t₁) :=
    ((toHeisenbergDiffeomorph ε hε).contMDiff.of_le (by simp)).comp_contMDiffOn
      hq_smooth.contMDiffOn
  have hlen : Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) γ 0 t₁ ≤ ENNReal.ofReal t₁ := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    calc
      ∫⁻ t in Ioo 0 t₁, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t (1 : ℝ)‖ₑ
        ≤ ∫⁻ _ in Ioo 0 t₁, (1 : ℝ≥0∞) := by
          refine MeasureTheory.setLIntegral_mono_ae aemeasurable_const
            (Filter.Eventually.of_forall fun t ht ↦ ?_)
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (norm_mfderiv_admissible_le_one hε hq_smooth hu_mem hode ht)
      _ = ENNReal.ofReal t₁ := by simp
  have hed : edist (toHeisenberg ε hε 0) (toHeisenberg ε hε q₁) ≤ ENNReal.ofReal t₁ := by
    have h0 : γ 0 = toHeisenberg ε hε 0 := by simp [γ, hq0]
    have h1 : γ t₁ = toHeisenberg ε hε q₁ := by simp [γ, hqt1]
    rw [← h0, ← h1]
    exact (TauCeti.IsRiemannianManifold.edist_le_pathELength hγ_smooth ht₁).trans hlen
  rw [dist_edist]
  exact ENNReal.toReal_le_of_le_ofReal ht₁ hed

/-- **Global controllability of `P_ε`** (Section 2): every `q₁ ∈ ℝ³` is steered from `0` by an
admissible trajectory of `P_ε` in time `d_ε(0, q₁)`. -/
theorem exists_isAdmissibleTrajectory {ε : ℝ} (hε : 0 < ε) (q₁ : ℝ × ℝ × ℝ) :
    ∃ q u, IsAdmissibleTrajectory ε q u q₁
      (dist (toHeisenberg ε hε 0) (toHeisenberg ε hε q₁)) := by
  set r := dist (toHeisenberg ε hε 0) (toHeisenberg ε hε q₁)
  have hr : 0 ≤ r := dist_nonneg
  obtain ⟨V, hVq, hVr⟩ := TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist
    (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := HeisenbergSpace ε hε)
    (expDomain_heisenbergSpace_eq_univ (toHeisenberg ε hε 0)) (toHeisenberg ε hε q₁)
  set v₀ := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0) V
  have hv_eq : V = (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm v₀ := by
    simp [v₀]
  have hcart : cartExpEps ε v₀ = q₁ := by
    have h1 := riemannianExp_heisenbergSpace_eq hε v₀
    rw [← hv_eq, hVq] at h1
    exact (toHeisenberg ε hε).injective h1.symm
  rcases hr.eq_or_lt with hr0 | hrpos
  · have hV0 : V = 0 := norm_eq_zero.mp (hVr.trans hr0.symm)
    have hv0_zero : v₀ = 0 := by simp [v₀, hV0]
    have hq1_zero : q₁ = 0 := by rw [← hcart, hv0_zero, cartExpEps_zero]
    rw [← hr0]
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, le_rfl, contDiffOn_const, rfl, hq1_zero.symm,
      fun _ _ ↦ by simp [controlSet], fun t ht ↦ ?_⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    simp
  · let w := r⁻¹ • v₀
    let q : ℝ → ℝ × ℝ × ℝ := fun t ↦ cartExpEps ε (t • w)
    let u : ℝ → ℝ × ℝ × ℝ := fun t ↦
      (deriv q t).1 • (1, 0, 0) + (deriv q t).2.1 • (0, 1, 0) +
        (contactOneForm (q t) (deriv q t) / ε) • (0, 0, 1)
    have hq_smooth : ContDiff ℝ ω q :=
      (contDiff_cartExpEps ε).comp (contDiff_id.smul contDiff_const)
    have hq_diff : Differentiable ℝ q := hq_smooth.differentiable (by simp)
    have hq_c1 : ContDiffOn ℝ 1 q (Icc 0 r) := (hq_smooth.of_le (by simp)).contDiffOn
    have hq0 : q 0 = 0 := by simp [q]
    have hqr : q r = q₁ := by
      dsimp [q, w]
      rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul, hcart]
    have hode : ∀ t ∈ Icc 0 r, derivWithin q (Icc 0 r) t =
        (u t).1 • frameX₁ (q t) + (u t).2.1 • frameX₂ (q t) +
          (ε * (u t).2.2) • frameX₃ (q t) := by
      intro t ht
      rw [(hq_diff t).derivWithin (uniqueDiffOn_Icc hrpos t ht)]
      have hu1 : (u t).1 = (deriv q t).1 := by simp [u]
      have hu2 : (u t).2.1 = (deriv q t).2.1 := by simp [u]
      have hu3 : (u t).2.2 = contactOneForm (q t) (deriv q t) / ε := by simp [u]
      rw [hu1, hu2, hu3, mul_div_cancel₀ _ hε.ne']
      exact eq_frame_expansion (q t) (deriv q t)
    have hu_mem : ∀ t ∈ Icc 0 r, u t ∈ controlSet := by
      intro t _
      rw [mem_controlSet_iff]
      have hspeed : heisenbergBilinearForm ε (q t) (deriv q t) (deriv q t) = 1 := by
        let γ : ℝ → HeisenbergSpace ε hε := fun s ↦ toHeisenberg ε hε (q s)
        have hgeo := isGeodesicCurve_cartExpEps hε w
        have hvel_eq : tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)
            (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t) = deriv q t := by
          have hmd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε) (q t)
              ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)).symm.toContinuousLinearMap) :=
            (hasFDerivAt_id (q t)).hasMFDerivAt
          have hcv := hmd.mdifferentiableAt.curveVelocity_comp_mfderiv (hq_diff t).hasDerivAt
          rw [hmd.mfderiv] at hcv
          change TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t =
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)).symm (deriv q t) at hcv
          rw [hcv, ContinuousLinearEquiv.apply_symm_apply]
        have hW : ‖(tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm w‖ = 1 := by
          have hmap : (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm w =
              r⁻¹ • V := by
            simp [w, hv_eq]
          rw [hmap, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hrpos.le), hVr,
            inv_mul_cancel₀ hrpos.ne']
        have hnorm_t : ‖TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t‖ = 1 := by
          have hconst := hgeo.isGeodesicCurveOn.norm_curveVelocityWithin_eq
            isPreconnected_univ (mem_univ t) (mem_univ (0 : ℝ))
          rw [TauCeti.Manifold.curveVelocityWithin_univ] at hconst
          have hb := hgeo.base_eq
          have hinit := hgeo.velocity_eq
          rw [TauCeti.Manifold.curveVelocityWithin_univ] at hinit
          change ‖TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t‖ = 1
          rw [hconst]
          have hnc : ∀ {p₁ p₂ : HeisenbergSpace ε hε} (hp : p₁ = p₂)
              (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p₁),
              ‖cast (congrArg (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)) hp) v‖ = ‖v‖ :=
            fun hp _ ↦ by subst hp; rfl
          rw [← hnc hb, hinit, hW]
        have hsq := heisenbergSpace_norm_sq_eq (γ t)
          (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t)
        rw [hnorm_t, one_pow, hvel_eq] at hsq
        simp only [γ, ofHeisenberg_toHeisenberg] at hsq
        rw [heisenbergBilinearForm_apply, ← sq, ← sq, mul_assoc, ← sq]
        exact hsq.symm
      rw [heisenbergBilinearForm_apply] at hspeed
      have hu1 : (u t).1 = (deriv q t).1 := by simp [u]
      have hu2 : (u t).2.1 = (deriv q t).2.1 := by simp [u]
      have hu3 : (u t).2.2 = contactOneForm (q t) (deriv q t) / ε := by simp [u]
      rw [hu1, hu2, hu3]
      have halg : (deriv q t).1 ^ 2 + (deriv q t).2.1 ^ 2 +
          (contactOneForm (q t) (deriv q t) / ε) ^ 2 =
          (deriv q t).1 * (deriv q t).1 + (deriv q t).2.1 * (deriv q t).2.1 +
            (ε ^ 2)⁻¹ * contactOneForm (q t) (deriv q t) * contactOneForm (q t) (deriv q t) := by
        field_simp [hε.ne']
      linarith
    exact ⟨q, u, hrpos.le, hq_c1, hq0, hqr, hu_mem, hode⟩

/-- **Existence and characterization of time-optimal trajectories in `P_ε`** (Section 2):
an admissible trajectory `(q, u)` steering `0` to `q₁` on `[0, t₁]` is time-optimal if and only if
`t₁ = d_ε(0, q₁)`. -/
theorem isTimeOptimalTrajectory_iff_dist_eq {ε : ℝ} (hε : 0 < ε)
    {q u : ℝ → ℝ × ℝ × ℝ} {q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ} :
    IsTimeOptimalTrajectory ε q u q₁ t₁ ↔
      IsAdmissibleTrajectory ε q u q₁ t₁ ∧
        t₁ = dist (toHeisenberg ε hε 0) (toHeisenberg ε hε q₁) := by
  constructor
  · rintro ⟨hadm, hopt⟩
    refine ⟨hadm, le_antisymm ?_ (dist_le_of_isAdmissibleTrajectory hε hadm)⟩
    obtain ⟨q', u', hadm'⟩ := exists_isAdmissibleTrajectory hε q₁
    exact hopt q' u' _ hadm'
  · rintro ⟨hadm, rfl⟩
    exact ⟨hadm, fun q' u' t₁' hadm' ↦ dist_le_of_isAdmissibleTrajectory hε hadm'⟩

/-- Every time-optimal trajectory steering `0` to `q₁ ≠ 0` has `t₁ > 0` and coincides on `[0, t₁]`
with a unit-speed geodesic `t ↦ Exp_ε(θ, φ, t)` for some `θ ∈ [-π/2, π/2]` and `φ ∈ ℝ`. -/
theorem isTimeOptimalTrajectory_eq_expEps {ε : ℝ} (hε : 0 < ε)
    {q u : ℝ → ℝ × ℝ × ℝ} {q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (hopt : IsTimeOptimalTrajectory ε q u q₁ t₁) (hq1 : q₁ ≠ 0) :
    0 < t₁ ∧ ∃ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∃ φ : ℝ,
      EqOn q (expEps ε θ φ) (Icc 0 t₁) ∧
        dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (expEps ε θ φ t₁)) = t₁ := by
  obtain ⟨hadm, ht1_eq⟩ := (isTimeOptimalTrajectory_iff_dist_eq hε).mp hopt
  obtain ⟨ht1_nn, hq_smooth, hq0, hqt1, hu_mem, hode⟩ := hadm
  have ht1_pos : 0 < t₁ := by
    refine lt_of_le_of_ne ht1_nn fun h0 ↦ hq1 ?_
    rw [← hqt1, ← h0, hq0]
  let γ : ℝ → HeisenbergSpace ε hε := fun t ↦ toHeisenberg ε hε (q (t₁ * t))
  have hγ_seg : TauCeti.IsGeodesicSegment γ (toHeisenberg ε hε 0) (toHeisenberg ε hε q₁) := by
    refine TauCeti.isGeodesicSegment_of_dist_le (by simp [γ, hq0]) (by simp [γ, hqt1])
      fun a ha b hb hab ↦ ?_
    let γ₀ : ℝ → HeisenbergSpace ε hε := fun s ↦ toHeisenberg ε hε (q s)
    have hγ₀_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 γ₀ (Icc 0 t₁) :=
      ((toHeisenbergDiffeomorph ε hε).contMDiff.of_le (by simp)).comp_contMDiffOn
        hq_smooth.contMDiffOn
    have ha0 : 0 ≤ t₁ * a := mul_nonneg ht1_pos.le ha.1
    have hba : t₁ * a ≤ t₁ * b := mul_le_mul_of_nonneg_left hab ht1_pos.le
    have hb1 : t₁ * b ≤ t₁ := mul_le_of_le_one_right ht1_pos.le hb.2
    have hed : edist (γ a) (γ b) ≤ ENNReal.ofReal ((b - a) * t₁) := by
      calc edist (γ a) (γ b)
          = edist (γ₀ (t₁ * a)) (γ₀ (t₁ * b)) := rfl
        _ ≤ Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) γ₀ (t₁ * a) (t₁ * b) :=
            TauCeti.IsRiemannianManifold.edist_le_pathELength
              (hγ₀_smooth.mono (Icc_subset_Icc ha0 hb1)) hba
        _ ≤ ENNReal.ofReal (t₁ * b - t₁ * a) := by
            rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
            calc ∫⁻ s in Ioo (t₁ * a) (t₁ * b), ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ₀ s (1 : ℝ)‖ₑ
                ≤ ∫⁻ _ in Ioo (t₁ * a) (t₁ * b), (1 : ℝ≥0∞) := by
                  refine MeasureTheory.setLIntegral_mono_ae aemeasurable_const
                    (Filter.Eventually.of_forall fun s hs ↦ ?_)
                  have hs' : s ∈ Ioo 0 t₁ := ⟨ha0.trans_lt hs.1, hs.2.trans_le hb1⟩
                  rw [← ofReal_norm, ← ENNReal.ofReal_one]
                  exact ENNReal.ofReal_le_ofReal
                    (norm_mfderiv_admissible_le_one hε hq_smooth hu_mem hode hs')
              _ = ENNReal.ofReal (t₁ * b - t₁ * a) := by simp
        _ = ENNReal.ofReal ((b - a) * t₁) := by ring_nf
    rw [dist_edist, ← ht1_eq]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sub_nonneg.2 hab) ht1_pos.le) hed
  let γ₀ : ℝ → HeisenbergSpace ε hε := fun t ↦ toHeisenberg ε hε (q t)
  have hγ₀_cont : ContinuousOn γ₀ (Icc 0 t₁) :=
    (toHeisenbergDiffeomorph ε hε).continuous.comp_continuousOn hq_smooth.continuousOn
  have hseg0 : ∀ a ∈ Icc 0 t₁, ∀ b ∈ Icc 0 t₁, dist (γ₀ a) (γ₀ b) = |b - a| := by
    intro a ha b hb
    have h := hγ_seg.dist_eq (a / t₁) ⟨div_nonneg ha.1 ht1_pos.le, (div_le_one ht1_pos).2 ha.2⟩
      (b / t₁) ⟨div_nonneg hb.1 ht1_pos.le, (div_le_one ht1_pos).2 hb.2⟩
    have ha' : t₁ * (a / t₁) = a := mul_div_cancel₀ a ht1_pos.ne'
    have hb' : t₁ * (b / t₁) = b := mul_div_cancel₀ b ht1_pos.ne'
    dsimp only [γ] at h
    rw [ha', hb'] at h
    rw [h, ← ht1_eq, ← sub_div, abs_div, abs_of_pos ht1_pos, abs_sub_comm,
      div_mul_cancel₀ _ ht1_pos.ne']
  have hγ₀_geo : TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, ℝ × ℝ × ℝ) γ₀ (Ioo 0 t₁) := by
    rw [TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo]
    have hloc : ∀ t₀ ∈ Ioo 0 t₁,
        ∃ r > 0,
          TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, ℝ × ℝ × ℝ) γ₀ (Ioo (t₀ - r) (t₀ + r)) := by
      intro t₀ ht₀
      set η := min (t₀ / 2) ((t₁ - t₀) / 2)
      have hη : 0 < η := lt_min (half_pos ht₀.1) (half_pos (sub_pos.2 ht₀.2))
      have hsub_η : ∀ s ∈ Icc (-η) η, t₀ + s ∈ Icc 0 t₁ := fun s hs ↦ by
        have h1 : η ≤ t₀ / 2 := min_le_left _ _
        have h2 : η ≤ (t₁ - t₀) / 2 := min_le_right _ _
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      let γ₁ : ℝ → HeisenbergSpace ε hε := fun s ↦ γ₀ (t₀ + s)
      have hdist_t₀ : ∀ s ∈ Icc (-η) η, ∀ r ∈ Icc (-η) η,
          dist (γ₁ s) (γ₁ r) = |s - r| := fun s hs r hr ↦ by
        simpa [γ₁, add_sub_add_left_eq_sub, abs_sub_comm] using
          hseg0 (t₀ + s) (hsub_η s hs) (t₀ + r) (hsub_η r hr)
      obtain ⟨W₀, _, hev⟩ := TauCeti.Manifold.exists_eventuallyEq_riemannianExp_smul_of_dist_eq_abs
        (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := HeisenbergSpace ε hε) hη hdist_t₀
      obtain ⟨ρ, hρ, hρ_eq⟩ := Metric.eventually_nhds_iff.mp hev
      have hEq : EqOn γ₀ (fun t ↦ TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ)
          (HeisenbergSpace ε hε) (γ₁ 0) W₀ (t - t₀)) (Ioo (t₀ - ρ) (t₀ + ρ)) := fun t ht ↦ by
        have htρ : |t - t₀| < ρ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have h := hρ_eq (y := t - t₀) (by simpa [Real.dist_eq] using htρ)
        simpa [γ₁, add_sub_cancel, TauCeti.Manifold.riemannianExp_smul] using h
      have hmax_geo : TauCeti.Manifold.IsGeodesicCurve 𝓘(ℝ, ℝ × ℝ × ℝ)
          (TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
            (γ₁ 0) W₀) := by
        rw [← TauCeti.Manifold.isGeodesicCurveOn_univ]
        have hfrom := TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic
          (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := HeisenbergSpace ε hε) (γ₁ 0) W₀
        have hdom : TauCeti.Manifold.geodesicInterval 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
            (γ₁ 0) W₀ = Set.univ := by
          rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain,
            expDomain_heisenbergSpace_eq_univ, preimage_univ]
        exact hdom ▸ hfrom.isGeodesicCurveOn
      have hshift : TauCeti.Manifold.IsGeodesicCurve 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun t : ℝ ↦ TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
            (γ₁ 0) W₀ (t - t₀)) := by
        simpa [Function.comp_def, sub_eq_add_neg, one_mul] using hmax_geo.comp_affine 1 (-t₀)
      exact ⟨ρ, hρ, ((TauCeti.Manifold.isGeodesicCurveOn_univ.mpr hshift).mono
        (uniqueDiffOn_Ioo _ _) (subset_univ _)).congr hEq⟩
    refine ⟨fun t₀ ht₀ ↦ ?_, fun t₀ ht₀ ↦ ?_⟩
    · obtain ⟨r, hr, hsub_geo⟩ := hloc t₀ ht₀
      exact (hsub_geo.contMDiffOn.contMDiffAt
        (Ioo_mem_nhds (sub_lt_self t₀ hr) (lt_add_of_pos_right t₀ hr))).contMDiffWithinAt
    · obtain ⟨r, hr, hsub_geo⟩ := hloc t₀ ht₀
      exact ((TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).mp hsub_geo).2
        t₀ ⟨sub_lt_self t₀ hr, lt_add_of_pos_right t₀ hr⟩
  let p₀ := toHeisenberg ε hε 0
  obtain ⟨R, hR, hU⟩ := TauCeti.Manifold.exists_isNormalDomain_ball
    (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := HeisenbergSpace ε hε) p₀
  set δ := min (t₁ / 2) (R / 2)
  have hδ : 0 < δ := lt_min (half_pos ht1_pos) (half_pos hR)
  have hδ_lt_t1 : δ < t₁ := (min_le_left _ _).trans_lt (half_lt_self ht1_pos)
  have hδ_lt_R : δ < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have h0_mem : (0 : ℝ) ∈ Icc 0 t₁ := left_mem_Icc.2 ht1_pos.le
  have hdist0 : ∀ t ∈ Icc 0 δ, dist p₀ (γ₀ t) = t := fun t ht ↦ by
    have h := hseg0 0 h0_mem t ⟨ht.1, ht.2.trans hδ_lt_t1.le⟩
    simpa [p₀, γ₀, hq0, abs_of_nonneg ht.1] using h
  have himage : ∀ t ∈ Icc 0 δ, γ₀ t ∈ TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ)
      (HeisenbergSpace ε hε) p₀ '' Metric.ball 0 R := by
    intro t ht
    rw [hU.image_riemannianExp_ball Subset.rfl, Metric.mem_eball', edist_dist, hdist0 t ht]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2 (ht.2.trans_lt hδ_lt_R)
  obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := himage δ (right_mem_Icc.2 hδ.le)
  have hv₀_norm : ‖v₀‖ = δ := by
    have h := hU.edist_riemannianExp_eq_of_mem_ball Subset.rfl hv₀_mem
    rw [hv₀_eq, edist_dist, hdist0 δ (right_mem_Icc.2 hδ.le), ← ofReal_norm] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) hδ.le).1 h.symm
  have hγ₀_c1_δ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 γ₀ (Icc 0 δ) :=
    ((toHeisenbergDiffeomorph ε hε).contMDiff.of_le (by simp)).comp_contMDiffOn
      ((hq_smooth.mono (Icc_subset_Icc_right hδ_lt_t1.le)).contMDiffOn)
  have hlen_le : Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) γ₀ 0 δ ≤
      Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ)
          (HeisenbergSpace ε hε) p₀ (t • v₀)) 0 1 := by
    rw [hU.pathELength_riemannianExp_smul_eq_edist_of_mem_ball Subset.rfl hv₀_mem,
      hU.edist_riemannianExp_eq_of_mem_ball Subset.rfl hv₀_mem, ← ofReal_norm, hv₀_norm,
      Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    calc ∫⁻ s in Ioo 0 δ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ₀ s (1 : ℝ)‖ₑ
        ≤ ∫⁻ _ in Ioo 0 δ, (1 : ℝ≥0∞) := by
          refine MeasureTheory.setLIntegral_mono_ae aemeasurable_const
            (Filter.Eventually.of_forall fun s hs ↦ ?_)
          have hs' : s ∈ Ioo 0 t₁ := ⟨hs.1, hs.2.trans hδ_lt_t1⟩
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (norm_mfderiv_admissible_le_one hε hq_smooth hu_mem hode hs')
      _ = ENNReal.ofReal δ := by simp
  obtain ⟨φ, hφ_mono, _, _, hφ0, hφδ, hφ_eq⟩ :=
    hU.exists_monotoneOn_eq_riemannianExp_smul_of_pathELength_le_of_piecewise
      hv₀_mem (TauCeti.Manifold.IsPiecewiseContMDiffOn.of_contMDiffOn hδ hγ₀_c1_δ)
      himage (by simp [γ₀, p₀, hq0]) hv₀_eq.symm hlen_le
  let u₀ : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p₀ := δ⁻¹ • v₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ.le), hv₀_norm, inv_mul_cancel₀ hδ.ne']
  have hγ₀_eq_δ : ∀ t ∈ Icc 0 δ, γ₀ t = TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ)
      (HeisenbergSpace ε hε) p₀ (t • u₀) := by
    intro t ht
    have hφ_mem : φ t ∈ Icc (0 : ℝ) 1 :=
      ⟨hφ0 ▸ hφ_mono (left_mem_Icc.2 hδ.le) ht ht.1,
        hφδ ▸ hφ_mono ht (right_mem_Icc.2 hδ.le) ht.2⟩
    have hsmul_mem : φ t • v₀ ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p₀) R := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hφ_mem.1, hv₀_norm]
      exact (mul_le_of_le_one_left hδ.le hφ_mem.2).trans_lt hδ_lt_R
    have hdist_φ : φ t * δ = t := by
      have h1 := hU.edist_riemannianExp_eq_of_mem_ball Subset.rfl hsmul_mem
      rw [← hφ_eq t ht, edist_dist, hdist0 t ht, ← ofReal_norm, norm_smul,
        Real.norm_of_nonneg hφ_mem.1, hv₀_norm] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hφ_mem.1 hδ.le) ht.1).1 h1.symm
    have hφ_t : φ t = t / δ := eq_div_of_mul_eq hδ.ne' hdist_φ
    rw [hφ_eq t ht, hφ_t, div_eq_mul_inv, mul_smul]
  have hu₀_geo : TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, ℝ × ℝ × ℝ)
      (TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) p₀ u₀)
      (Ioo 0 t₁) := by
    have hfrom := TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic
      (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := HeisenbergSpace ε hε) p₀ u₀
    have hdom : TauCeti.Manifold.geodesicInterval 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
        p₀ u₀ = Set.univ := by
      rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain,
        expDomain_heisenbergSpace_eq_univ, preimage_univ]
    exact hfrom.isGeodesicCurveOn.mono (uniqueDiffOn_Ioo _ _) (hdom ▸ subset_univ _)
  set τ := δ / 2
  have hτ_δ : τ ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  have hτ_t1 : τ ∈ Ioo 0 t₁ := ⟨hτ_δ.1, hτ_δ.2.trans hδ_lt_t1⟩
  have hshift1 := hγ₀_geo.isGeodesicCurveOnFrom_comp_add_const hτ_t1
  have hshift2 := hu₀_geo.isGeodesicCurveOnFrom_comp_add_const hτ_t1
  have hnhds_τ : Ioo 0 δ ∈ 𝓝 τ := Ioo_mem_nhds hτ_δ.1 hτ_δ.2
  have hEq_nhds : γ₀ =ᶠ[𝓝 τ]
      TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) p₀ u₀ := by
    refine Filter.eventually_of_mem hnhds_τ fun t ht ↦ ?_
    rw [hγ₀_eq_δ t (Ioo_subset_Icc_self ht), TauCeti.Manifold.riemannianExp_smul]
  have hbase_eq : γ₀ τ =
      TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) p₀ u₀ τ :=
    hEq_nhds.eq_of_nhds
  have hvel_eq : TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ₀ τ =
      TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ)
        (TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) p₀ u₀) τ :=
    hEq_nhds.curveVelocity_eq (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
  have hγ₀_eq_t1 : ∀ t ∈ Icc 0 t₁, γ₀ t = TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ)
      (HeisenbergSpace ε hε) p₀ (t • u₀) := by
    have hcont_exp : ContinuousOn (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ)
        (HeisenbergSpace ε hε) p₀ (t • u₀)) (Icc 0 t₁) :=
      (TauCeti.Manifold.continuousOn_riemannianExp p₀).comp
        (continuous_id.smul continuous_const).continuousOn
        (fun s _ ↦ expDomain_heisenbergSpace_eq_univ p₀ ▸ mem_univ _)
    have hEq_Ioo : EqOn γ₀ (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ)
        (HeisenbergSpace ε hε) p₀ (t • u₀)) (Ioo 0 t₁) := by
      intro t ht
      have hsub : t - τ ∈ Ioo (0 - τ) (t₁ - τ) :=
        ⟨sub_lt_sub_right ht.1 τ, sub_lt_sub_right ht.2 τ⟩
      have ha := hshift1.eqOn_maximalGeodesic hsub
      have hb := hshift2.eqOn_maximalGeodesic hsub
      have hmax_eq : TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
          (γ₀ τ) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ₀ τ) (t - τ) =
          TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
            (TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) p₀ u₀ τ)
            (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ)
              (TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) p₀ u₀) τ)
            (t - τ) := by
        rw [← hbase_eq, ← hvel_eq]
      have h1 : γ₀ t = TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
          p₀ u₀ t := by
        calc γ₀ t
            = γ₀ ((t - τ) + τ) := by ring_nf
          _ = TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
                (γ₀ τ) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ₀ τ) (t - τ) := ha.symm
          _ = TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
                (TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) p₀ u₀ τ)
                (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ)
                  (TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) p₀ u₀) τ)
                (t - τ) := hmax_eq
          _ = TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
                p₀ u₀ ((t - τ) + τ) := hb
          _ = TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
                p₀ u₀ t := by ring_nf
      simpa [TauCeti.Manifold.riemannianExp_smul] using h1
    intro t ht
    have hcl : t ∈ closure (Ioo 0 t₁) := by rw [closure_Ioo ht1_pos.ne]; exact ht
    have hne : NeBot (𝓝[Ioo 0 t₁] t) := mem_closure_iff_nhdsWithin_neBot.1 hcl
    exact tendsto_nhds_unique
      ((hγ₀_cont t ht).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self))
      (((hcont_exp t ht).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)).congr'
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hEq_Ioo hs).symm))
  set w₀ := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p₀ u₀
  have hw₀_norm : w₀.1 ^ 2 + w₀.2.1 ^ 2 + (w₀.2.2 / ε) ^ 2 = 1 := by
    have h := heisenbergSpace_norm_sq_eq p₀ u₀
    rw [hu₀_norm, one_pow] at h
    have halg : (ε ^ 2)⁻¹ * contactOneForm (ofHeisenberg ε hε p₀) w₀ ^ 2 = (w₀.2.2 / ε) ^ 2 := by
      simp only [p₀, ofHeisenberg_toHeisenberg, contactOneForm_apply, Prod.fst_zero, Prod.snd_zero,
        zero_div, zero_mul, add_zero, sub_zero]
      field_simp [hε.ne']
    linarith
  obtain ⟨θ, hθ_mem, φ, hunit_eq⟩ := exists_unitTangent_eq hε.ne' hw₀_norm
  have hu₀_eq : u₀ = (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p₀).symm (unitTangent ε θ φ) := by
    rw [hunit_eq]
    simp [w₀]
  have hEqOn : EqOn q (expEps ε θ φ) (Icc 0 t₁) := by
    intro t ht
    have h1 := hγ₀_eq_t1 t ht
    rw [hu₀_eq, ← map_smul, riemannianExp_heisenbergSpace_eq hε] at h1
    exact (toHeisenberg ε hε).injective h1
  refine ⟨ht1_pos, θ, hθ_mem, φ, hEqOn, ?_⟩
  rw [← hEqOn (right_mem_Icc.2 ht1_pos.le), hqt1, ht1_eq]

end OptimalControl

end Papers.arxiv_2511_20491
