module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Loutchko, Keisuke Sugie, Tetsuya J
   Kobayashi, "Information geometry of perturbed gradient flow systems on hypergraphs: A
   perspective towards nonequilibrium physics", arXiv:2510.27268 (v2),
   https://arxiv.org/abs/2510.27268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27268.ChemicalReactionNetworks

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Chemical Reaction Network Models, Joint Non-Vacuity, and Sharpness Counterexamples

This module constructs concrete reversible chemical reaction networks (`twoSpeciesCRN` and
`triangleCycleCRN`) and a quadratic-dissipation reaction model (`quadraticIsomerizationSystem`),
proving simultaneous intended-domain non-vacuity alongside genuine-carrier witnesses and
counterexamples for `arXiv:2510.27268v2` under standard Lean axioms:

- **Reversible isomerization (`twoSpeciesCRN`)**: continuity-equation converse counterexample
  (`twoSpeciesCRN_continuity_converse_counterexample`) and tightness witness showing
  `(1/2) σ(x, j) < relativePrecision (Ψ*_x) j` (`twoSpeciesCRN_lemma_tur_half_counterexample`).
- **Quadratic isomerization (`quadraticIsomerizationSystem`)**: speed-limit tightness witness
  attaining `T = A² / Σ = 1` (`quadraticCRN_speed_limit_two_counterexample`).
- **Reversible three-cycle (`triangleCycleCRN`)**: joint non-vacuity
  (`triangleCycleCRN_joint_nonvacuity`), negative fixed-projection cross-term
  (`triangleCycleCRN_fixedRg_cross_neg`), and ray-varying cycle split TUR counterexample
  (`triangleCycleCRN_rgHousekeeping_lt_cyclePrecision`).

## Source correspondence

- `article_0.99.tex` (`arXiv:2510.27268v2`): Section 2.3 (Eqs. (2.13), (2.16), Example 2.1),
  Section 3.3, Section 4.1, and Sections 4.2.1--4.2.3 (Eqs. (4.8), (4.12), (4.17), (4.21)--(4.23)).
- Provides the compiling witnesses and counterexamples documented in
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27268

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Reversible Isomerization Network ($X_1 \rightleftharpoons X_2$) -/

private theorem vec11_mem_posOrthant :
    (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ posOrthant (Fin 2) := by
  rw [mem_posOrthant_iff]; intro i; fin_cases i <;> norm_num

/-- Reversible unimolecular isomerization reaction network $X_1 \rightleftharpoons X_2$ on `Fin 2`
and `Fin 1`, with `k⁺ = 2`, `k⁻ = 1`, `x* = (1, 1)`, and `κ⁺ = κ⁻ = 1`. -/
def twoSpeciesCRN : ReversibleCRN (Fin 2) (Fin 1) :=
  ReversibleCRN.ofMulDetailedBalance
    { head := fun _ i ↦ if i = 1 then 1 else 0, tail := fun _ i ↦ if i = 0 then 1 else 0 }
    (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (WithLp.toLp 2 ![1, 1]) vec11_mem_posOrthant
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by simp)

@[simp, grind =] theorem twoSpeciesCRN_head (r : Fin 1) (i : Fin 2) :
    twoSpeciesCRN.hypergraph.head r i = if i = 1 then 1 else 0 := by
  rw [twoSpeciesCRN, ReversibleCRN.ofMulDetailedBalance_hypergraph]
@[simp, grind =] theorem twoSpeciesCRN_tail (r : Fin 1) (i : Fin 2) :
    twoSpeciesCRN.hypergraph.tail r i = if i = 0 then 1 else 0 := by
  rw [twoSpeciesCRN, ReversibleCRN.ofMulDetailedBalance_hypergraph]
@[simp, grind =] theorem twoSpeciesCRN_kPlus (r : Fin 1) : twoSpeciesCRN.kPlus r = 2 := by
  rw [twoSpeciesCRN, ReversibleCRN.ofMulDetailedBalance_kPlus]
@[simp, grind =] theorem twoSpeciesCRN_kMinus (r : Fin 1) : twoSpeciesCRN.kMinus r = 1 := by
  rw [twoSpeciesCRN, ReversibleCRN.ofMulDetailedBalance_kMinus]
@[simp, grind =] theorem twoSpeciesCRN_xStar_apply (i : Fin 2) : twoSpeciesCRN.xStar i = 1 := by
  rw [twoSpeciesCRN, ReversibleCRN.ofMulDetailedBalance_xStar]; fin_cases i <;> simp

/-- Genuine mass-action CRN counterexample showing that for a fixed KL free energy `E`, the scalar
energetic balance `⟪j, totalForce x⟫ = -⟪v, ∇E(x)⟫ + σ^{ext}(x, j)` at a non-critical positive
concentration `x = (2, 2)` (`∇E(x) ≠ 0`) does not imply the continuity equation `v = -div_H j`. -/
theorem twoSpeciesCRN_continuity_converse_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    let j : EuclideanSpace ℝ (Fin 1) := 0
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    x ∈ twoSpeciesCRN.toPerturbedSystem.stateSet ∧
      gradient twoSpeciesCRN.toPerturbedSystem.energy x ≠ 0 ∧
      ⟪j, twoSpeciesCRN.toPerturbedSystem.totalForce x⟫_ℝ =
        -⟪v, gradient twoSpeciesCRN.toPerturbedSystem.energy x⟫_ℝ +
          twoSpeciesCRN.toPerturbedSystem.extDissipationRate x j ∧
      v ≠ -twoSpeciesCRN.toPerturbedSystem.hypergraph.divH j := by
  dsimp only; set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  set j : EuclideanSpace ℝ (Fin 1) := 0; set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hx : x ∈ posOrthant (Fin 2) := by
    rw [mem_posOrthant_iff]; intro i; fin_cases i <;> norm_num [x]
  refine ⟨twoSpeciesCRN.toPerturbedSystem_stateSet.symm ▸ hx, ?_, ?_, ?_⟩
  · rw [twoSpeciesCRN.toPerturbedSystem_energy]; intro h0
    have h00 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
    rw [twoSpeciesCRN.gradient_crnEnergy_apply hx 0, PiLp.zero_apply,
      show x 0 / twoSpeciesCRN.xStar 0 = 2 by norm_num [x]] at h00
    exact (Real.log_pos one_lt_two).ne' h00
  · rw [twoSpeciesCRN.toPerturbedSystem.inner_totalForce_eq_iff,
      twoSpeciesCRN.toPerturbedSystem_energy]
    simp only [j, map_zero, add_zero, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      RCLike.conj_to_real, twoSpeciesCRN.gradient_crnEnergy_apply hx]
    rw [show x 0 / twoSpeciesCRN.xStar 0 = 2 by norm_num [x],
      show x 1 / twoSpeciesCRN.xStar 1 = 2 by norm_num [x]]; norm_num [v]
  · simp only [j, map_zero, neg_zero]; intro hv0
    have hv00 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hv0; norm_num [v] at hv00

/-- Genuine mass-action CRN witness showing that at `x = (1, 1)` and the constitutive
mass-action flux `j`, all smoothness and ray-monotonicity hypotheses hold, yet `(1 / 2) * σ(x, j)`
is strictly smaller than `relativePrecision (Ψ*_x) j` (`(1/2) log 2 < 2/3`), confirming that the
`1/2` factor in v2 Eq. (4.8) / Eq. (4.12) is essential when comparing `p_x(j)` to `(1/2) σ(x,
j)`. -/
theorem twoSpeciesCRN_lemma_tur_half_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let j : EuclideanSpace ℝ (Fin 1) := twoSpeciesCRN.toPerturbedSystem.constitutiveFlux x
    x ∈ twoSpeciesCRN.toPerturbedSystem.stateSet ∧
      ContDiff ℝ 2 (legendreDual (twoSpeciesCRN.toPerturbedSystem.dualPot x)) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1,
        fluxMetricNorm (twoSpeciesCRN.toPerturbedSystem.dualPot x) j j ≤
          fluxMetricNorm (twoSpeciesCRN.toPerturbedSystem.dualPot x) (τ • j) j) ∧
      (1 / 2 : ℝ) * twoSpeciesCRN.toPerturbedSystem.dissipationRate x j <
        relativePrecision (twoSpeciesCRN.toPerturbedSystem.dualPot x) j := by
  dsimp only; set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set j : EuclideanSpace ℝ (Fin 1) := twoSpeciesCRN.toPerturbedSystem.constitutiveFlux x
  have hx : x ∈ posOrthant (Fin 2) := vec11_mem_posOrthant
  have hx_state : x ∈ twoSpeciesCRN.toPerturbedSystem.stateSet :=
    twoSpeciesCRN.toPerturbedSystem_stateSet.symm ▸ hx
  refine ⟨hx_state, ?_, fun τ hτ ↦ ?_, ?_⟩
  · rw [twoSpeciesCRN.toPerturbedSystem_dualPot, twoSpeciesCRN.crnDualPot_eq_coshDualPot x]
    exact contDiff_legendreDual_coshDualPot (twoSpeciesCRN.freneticActivity_pos hx)
  · rw [twoSpeciesCRN.toPerturbedSystem_dualPot]
    exact twoSpeciesCRN.fluxMetricNorm_crnDualPot_ray_mono hx j j hτ
  · have hj0 : j 0 = 1 := by
      rw [show j = twoSpeciesCRN.massActionFlux x from
        twoSpeciesCRN.constitutiveFlux_toPerturbedSystem hx, twoSpeciesCRN.massActionFlux_apply]
      norm_num [Fin.prod_univ_two, x]
    have hω0_sq : twoSpeciesCRN.freneticActivity x 0 ^ 2 = 2 := by
      rw [twoSpeciesCRN.freneticActivity_apply]
      have harg : twoSpeciesCRN.kPlus 0 * twoSpeciesCRN.kMinus 0 *
          ∏ i : Fin 2, x i ^ (twoSpeciesCRN.hypergraph.tail 0 i +
            twoSpeciesCRN.hypergraph.head 0 i) = 2 := by norm_num [Fin.prod_univ_two, x]
      rw [harg, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hprec : relativePrecision (twoSpeciesCRN.toPerturbedSystem.dualPot x) j = 2 / 3 := by
      rw [twoSpeciesCRN.toPerturbedSystem_dualPot, twoSpeciesCRN.crnDualPot_eq_coshDualPot x,
        relativePrecision_coshDualPot (twoSpeciesCRN.freneticActivity_pos hx) j,
        Fin.sum_univ_one, hj0, hω0_sq, show (1 : ℝ) ^ 2 + 4 * 2 = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; norm_num
    have hdiss : twoSpeciesCRN.toPerturbedSystem.dissipationRate x j = Real.log 2 := by
      rw [(twoSpeciesCRN.toPerturbedSystem.dissipationRate_eq_inner_totalForce_iff
        hx_state j).mpr rfl, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
        RCLike.conj_to_real, twoSpeciesCRN.totalForce_toPerturbedSystem_apply hx 0, hj0]
      have hfb : twoSpeciesCRN.forwardFlux x 0 / twoSpeciesCRN.backwardFlux x 0 = 2 := by
        rw [twoSpeciesCRN.forwardFlux_apply, twoSpeciesCRN.backwardFlux_apply]
        norm_num [Fin.prod_univ_two, x]
      rw [hfb, mul_one]
    rw [hdiss, hprec]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-! ### 2. Quadratic-Dissipation Isomerization System and Speed-Limit Tightness -/

private abbrev idMob1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))

private theorem isDissipationPotential_onsager_id1 :
    IsDissipationPotential (onsagerPotential idMob1) :=
  isDissipationPotential_onsagerPotential (fun _ _ ↦ rfl) fun _ hμ ↦ real_inner_self_pos.mpr hμ

private theorem fluxMap_onsager_id1 (f : EuclideanSpace ℝ (Fin 1)) :
    fluxMap (onsagerPotential idMob1) f = f :=
  fluxMap_onsagerPotential (M := idMob1) (fun _ _ ↦ rfl) f

private theorem legendreDual_onsager_id1 :
    legendreDual (onsagerPotential idMob1) = onsagerPotential idMob1 := by
  ext j; have h := isDissipationPotential_onsager_id1.legendreDual_fluxMap j
  rw [fluxMap_onsager_id1] at h; rw [onsagerPotential_apply, ContinuousLinearMap.id_apply] at h ⊢
  linarith

private theorem fluxMetricNormSq_onsager_id1 (j u : EuclideanSpace ℝ (Fin 1)) :
    fluxMetricNormSq (onsagerPotential idMob1) j u = u 0 ^ 2 := by
  have hC2 : ContDiff ℝ 2 (legendreDual (onsagerPotential idMob1)) := by
    rw [legendreDual_onsager_id1, show onsagerPotential idMob1 = fun μ ↦ (1 / 2 : ℝ) * ⟪μ, μ⟫_ℝ
      from funext fun μ ↦ by simp [onsagerPotential_apply]]
    exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
  have hf : forceMap (onsagerPotential idMob1) = fun y ↦ y := funext fun y ↦ by
    have h := isDissipationPotential_onsager_id1.forceMap_fluxMap y; rwa [fluxMap_onsager_id1] at h
  have hop : fluxMetricOp (onsagerPotential idMob1) j = idMob1 := by
    rw [fluxMetricOp_def, hf, fderiv_fun_id]
  rw [fluxMetricNormSq_eq_inner_fluxMetricOp hC2, hop, ContinuousLinearMap.id_apply,
    PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, RCLike.conj_to_real, sq]

private theorem fluxMetricNorm_onsager_id1 (j u : EuclideanSpace ℝ (Fin 1)) :
    fluxMetricNorm (onsagerPotential idMob1) j u = |u 0| := by
  rw [fluxMetricNorm_def, fluxMetricNormSq_onsager_id1, Real.sqrt_sq_eq_abs]

/-- Quadratic-dissipation isomerization reaction system on `posOrthant (Fin 2)` equipped with the
strictly convex generalized KL free energy `twoSpeciesCRN.crnEnergy`, unit Onsager edge dissipation
potential `(1/2) ‖f‖²`, and external driving maintaining unit total affinity. -/
def quadraticIsomerizationSystem : PerturbedHypergraphSystem (Fin 2) (Fin 1) where
  stateSet := posOrthant (Fin 2)
  isOpen_stateSet := isOpen_posOrthant (Fin 2)
  hypergraph := twoSpeciesCRN.hypergraph
  dualPot _ := onsagerPotential idMob1
  isDissipation _ _ := isDissipationPotential_onsager_id1
  continuous_dualPot := isDissipationPotential_onsager_id1.continuous.comp continuous_snd
  continuous_fluxMap := continuous_snd.congr fun p ↦ (fluxMap_onsager_id1 p.2).symm
  energy := twoSpeciesCRN.crnEnergy
  extForce x :=
    -twoSpeciesCRN.hypergraph.gradH (-gradient twoSpeciesCRN.crnEnergy x) + WithLp.toLp 2 ![1]

@[simp, grind =] theorem quadraticIsomerizationSystem_stateSet :
    quadraticIsomerizationSystem.stateSet = posOrthant (Fin 2) := by
  rw [quadraticIsomerizationSystem]
@[simp, grind =] theorem quadraticIsomerizationSystem_hypergraph :
    quadraticIsomerizationSystem.hypergraph = twoSpeciesCRN.hypergraph := by
  rw [quadraticIsomerizationSystem]
@[simp, grind =] theorem quadraticIsomerizationSystem_dualPot (x : EuclideanSpace ℝ (Fin 2)) :
    quadraticIsomerizationSystem.dualPot x =
      onsagerPotential (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
  rw [quadraticIsomerizationSystem]
@[simp, grind =] theorem quadraticIsomerizationSystem_energy :
    quadraticIsomerizationSystem.energy = twoSpeciesCRN.crnEnergy := by
  rw [quadraticIsomerizationSystem]
@[simp, grind =] theorem quadraticIsomerizationSystem_extForce (x : EuclideanSpace ℝ (Fin 2)) :
    quadraticIsomerizationSystem.extForce x =
      -twoSpeciesCRN.hypergraph.gradH (-gradient twoSpeciesCRN.crnEnergy x) +
        WithLp.toLp 2 ![1] := by rw [quadraticIsomerizationSystem]

/-- Tightness witness for the speed limit `T ≥ A² / Σ` (v2 Eq. (4.17)) on
`quadraticIsomerizationSystem`: along the constitutive trajectory `x(t) = (2 - t, 1 + t)` over
`[0, 1]`, `thermodynamicArea = 1` and `totalDissipation = 1`, so `T = A² / Σ = 1` is tight (ruling
out any extra factor of `2`). -/
theorem quadraticCRN_speed_limit_two_counterexample :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let xT : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![2 - t, 1 + t]
    let j : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    IsAdmissibleCurve quadraticIsomerizationSystem 1 x₀ xT x j ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, j t = quadraticIsomerizationSystem.constitutiveFlux (x t)) ∧
      quadraticIsomerizationSystem.totalDissipation x j 1 = 1 ∧
      thermodynamicArea quadraticIsomerizationSystem 1 x₀ xT = 1 ∧
      (1 : ℝ) < 2 * thermodynamicArea quadraticIsomerizationSystem 1 x₀ xT ^ 2 /
        quadraticIsomerizationSystem.totalDissipation x j 1 := by
  dsimp only; set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  set xT : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  set x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![2 - t, 1 + t]
  set j : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
  set v_dir : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  have hx_aff : x = fun t : ℝ ↦ x₀ + t • v_dir := by
    ext t i; fin_cases i <;> simp [x, x₀, v_dir]; ring
  have htot : ∀ y, quadraticIsomerizationSystem.totalForce y = WithLp.toLp 2 ![1] := fun y ↦ by
    rw [quadraticIsomerizationSystem.totalForce_apply,
      quadraticIsomerizationSystem.drivingForce_apply, quadraticIsomerizationSystem_hypergraph,
      quadraticIsomerizationSystem_energy, quadraticIsomerizationSystem_extForce,
      add_neg_cancel_left]
  have hj_const : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      j t = quadraticIsomerizationSystem.constitutiveFlux (x t) := fun t _ ↦ by
    rw [quadraticIsomerizationSystem.constitutiveFlux_apply, quadraticIsomerizationSystem_dualPot,
      htot, fluxMap_onsager_id1]
  have hadm : IsAdmissibleCurve quadraticIsomerizationSystem 1 x₀ xT x j := by
    refine ⟨hx_aff ▸ contDiff_const.add (contDiff_id.smul contDiff_const),
      continuous_const, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht; rw [quadraticIsomerizationSystem_stateSet, mem_posOrthant_iff]
      intro i; fin_cases i <;> simp [x] <;> linarith [ht.1, ht.2]
    · ext i; fin_cases i <;> simp [x, x₀]
    · ext i; fin_cases i <;> norm_num [x, xT]
    · intro t _; have hd : HasDerivAt x ((1 : ℝ) • v_dir) t :=
        hx_aff ▸ ((hasDerivAt_id t).smul_const v_dir).const_add x₀
      rw [one_smul] at hd; rw [hd.deriv, quadraticIsomerizationSystem_hypergraph]
      ext i; fin_cases i <;> simp [v_dir, j, OrientedHypergraph.divH_apply]
    · have hconst : (fun p : ℝ × ℝ ↦
          fluxMetricNormSq (quadraticIsomerizationSystem.dualPot (x p.1))
            (p.2 • j p.1) (j p.1)) = fun _ ↦ (1 : ℝ) := by
        ext p; rw [quadraticIsomerizationSystem_dualPot, fluxMetricNormSq_onsager_id1]; norm_num [j]
      rw [hconst]; exact continuousOn_const
  have hact_xj : trajectoryAction quadraticIsomerizationSystem 1 x j = 1 := by
    rw [trajectoryAction_def]
    have hinner : ∀ t : ℝ, (∫ τ in (0 : ℝ)..1,
        fluxMetricNorm (quadraticIsomerizationSystem.dualPot (x t)) (τ • j t) (j t)) = 1 :=
      fun t ↦ by
        have hfn : (fun τ : ℝ ↦ fluxMetricNorm (quadraticIsomerizationSystem.dualPot (x t))
            (τ • j t) (j t)) = fun _ ↦ (1 : ℝ) := by
          ext τ; rw [quadraticIsomerizationSystem_dualPot, fluxMetricNorm_onsager_id1]; norm_num [j]
        rw [hfn, intervalIntegral.integral_const]; norm_num
    simp only [hinner, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hdiss : quadraticIsomerizationSystem.totalDissipation x j 1 = 1 := by
    rw [quadraticIsomerizationSystem.totalDissipation_def]
    have hrate : ∀ t : ℝ, quadraticIsomerizationSystem.dissipationRate (x t) (j t) = 1 :=
      fun t ↦ by
        rw [quadraticIsomerizationSystem.dissipationRate_apply,
          quadraticIsomerizationSystem.primalPot_apply, quadraticIsomerizationSystem_dualPot,
          legendreDual_onsager_id1, htot, onsagerPotential_apply]
        simp only [j, ContinuousLinearMap.id_apply, PiLp.inner_apply, Fin.sum_univ_one,
          RCLike.inner_apply, RCLike.conj_to_real]; norm_num
    simp only [hrate, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have harea : thermodynamicArea quadraticIsomerizationSystem 1 x₀ xT = 1 := by
    apply le_antisymm (le_trans (hadm.thermodynamicArea_le zero_le_one) hact_xj.le)
    rw [thermodynamicArea_def]; refine le_csInf ⟨1, x, j, hadm, hact_xj.symm⟩ ?_
    rintro _ ⟨y, j', hy_adm, rfl⟩
    let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let π_e : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hj'0_cont : Continuous (fun t ↦ j' t 0) := π_e.continuous.comp hy_adm.continuous_flux
    have hy0_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ y s 0) (-(j' t 0)) t := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hcomp := π₀.hasFDerivAt.comp_hasDerivAt t
        (hy_adm.contDiff_state.differentiable one_ne_zero t).hasDerivAt
      have hval : π₀ (deriv y t) = -(j' t 0) := by
        change deriv y t 0 = -(j' t 0)
        rw [hy_adm.continuity_eq t ht, quadraticIsomerizationSystem_hypergraph]
        simp [OrientedHypergraph.divH_apply]
      rwa [hval] at hcomp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hy0_deriv
      (hj'0_cont.neg.intervalIntegrable (μ := volume) 0 1)
    rw [intervalIntegral.integral_neg, hy_adm.term_eq, hy_adm.init_eq] at hftc
    have hx0T : xT 0 - x₀ 0 = -1 := by norm_num [xT, x₀]
    have hact_eq : trajectoryAction quadraticIsomerizationSystem 1 y j' =
        ∫ t in (0 : ℝ)..1, |j' t 0| := by
      rw [trajectoryAction_def]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hfn : (fun τ : ℝ ↦ fluxMetricNorm (quadraticIsomerizationSystem.dualPot (y t))
          (τ • j' t) (j' t)) = fun _ ↦ |j' t 0| := by
        ext τ; rw [quadraticIsomerizationSystem_dualPot, fluxMetricNorm_onsager_id1]
      rw [hfn, intervalIntegral.integral_const]; simp
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (hj'0_cont.intervalIntegrable (μ := volume) 0 1)
      (hj'0_cont.abs.intervalIntegrable (μ := volume) 0 1) fun t _ ↦ le_abs_self (j' t 0)
    linarith
  refine ⟨hadm, hj_const, hdiss, harea, ?_⟩; rw [harea, hdiss]; norm_num

/-! ### 3. Reversible Three-Species Cycle Network -/

/-- Membership `(1, 1, 1) ∈ posOrthant (Fin 3)` for the unit concentration state. -/
theorem vec111_mem_posOrthant :
    (WithLp.toLp 2 ![1, 1, 1] : EuclideanSpace ℝ (Fin 3)) ∈ posOrthant (Fin 3) := by
  rw [mem_posOrthant_iff]; intro i; fin_cases i <;> norm_num

private theorem one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
private theorem one_lt_sqrt_five : (1 : ℝ) < Real.sqrt 5 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Reversible three-species cycle reaction network
$X_1 \rightleftharpoons X_2 \rightleftharpoons X_3 \rightleftharpoons X_1$ on `Fin 3`, with rate
constants chosen so that at `x₁ = (1, 1, 1)` every reaction has unit frenetic activity `ω_r = 1`
and the constitutive mass-action flux is `j₁ = (2, -1, -1)`. -/
def triangleCycleCRN : ReversibleCRN (Fin 3) (Fin 3) :=
  ReversibleCRN.ofMulDetailedBalance
    { head := fun r i ↦ if r + 1 = i then 1 else 0, tail := fun r i ↦ if r = i then 1 else 0 }
    ![Real.sqrt 2 + 1, (Real.sqrt 5 - 1) / 2, (Real.sqrt 5 - 1) / 2]
    ![Real.sqrt 2 - 1, (Real.sqrt 5 + 1) / 2, (Real.sqrt 5 + 1) / 2]
    (fun r ↦ by fin_cases r <;> simp <;> linarith [one_lt_sqrt_two, one_lt_sqrt_five])
    (fun r ↦ by fin_cases r <;> simp <;> linarith [one_lt_sqrt_two, one_lt_sqrt_five])
    (WithLp.toLp 2 ![1, 1, 1]) vec111_mem_posOrthant
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun r ↦ by fin_cases r <;> simp)

@[simp, grind =] theorem triangleCycleCRN_head (r i : Fin 3) :
    triangleCycleCRN.hypergraph.head r i = if r + 1 = i then 1 else 0 := by
  rw [triangleCycleCRN, ReversibleCRN.ofMulDetailedBalance_hypergraph]
@[simp, grind =] theorem triangleCycleCRN_tail (r i : Fin 3) :
    triangleCycleCRN.hypergraph.tail r i = if r = i then 1 else 0 := by
  rw [triangleCycleCRN, ReversibleCRN.ofMulDetailedBalance_hypergraph]
theorem triangleCycleCRN_kPlus :
    triangleCycleCRN.kPlus = ![Real.sqrt 2 + 1, (Real.sqrt 5 - 1) / 2, (Real.sqrt 5 - 1) / 2] := by
  rw [triangleCycleCRN, ReversibleCRN.ofMulDetailedBalance_kPlus]
theorem triangleCycleCRN_kMinus :
    triangleCycleCRN.kMinus = ![Real.sqrt 2 - 1, (Real.sqrt 5 + 1) / 2, (Real.sqrt 5 + 1) / 2] := by
  rw [triangleCycleCRN, ReversibleCRN.ofMulDetailedBalance_kMinus]
theorem triangleCycleCRN_xStar : triangleCycleCRN.xStar = WithLp.toLp 2 ![1, 1, 1] := by
  rw [triangleCycleCRN, ReversibleCRN.ofMulDetailedBalance_xStar]
@[simp, grind =] theorem triangleCycleCRN_kappaPlus (r : Fin 3) :
    triangleCycleCRN.kappaPlus r = 1 := by
  rw [triangleCycleCRN, ReversibleCRN.ofMulDetailedBalance_kappaPlus]
@[simp, grind =] theorem triangleCycleCRN_kappaMinus (r : Fin 3) :
    triangleCycleCRN.kappaMinus r = 1 := by
  rw [triangleCycleCRN, ReversibleCRN.ofMulDetailedBalance_kappaMinus]

private theorem triangleCycleCRN_mem_ker_divH_iff (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ LinearMap.ker triangleCycleCRN.hypergraph.divH ↔ u 0 = u 1 ∧ u 1 = u 2 := by
  rw [LinearMap.mem_ker]; refine ⟨fun h ↦ ?_, fun ⟨h01, h12⟩ ↦ ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    simp only [OrientedHypergraph.divH_apply, Fin.sum_univ_three, triangleCycleCRN_tail,
      triangleCycleCRN_head, PiLp.zero_apply, Fin.isValue] at h0 h1
    norm_num at h0 h1; exact ⟨by linarith, by linarith⟩
  · ext v; fin_cases v <;> simp [OrientedHypergraph.divH_apply, Fin.sum_univ_three] <;> linarith

/-- The cycle flux space `ker div_H` of `triangleCycleCRN` is spanned by `(1, 1, 1)`. -/
theorem ker_divH_triangleCycleCRN :
    LinearMap.ker triangleCycleCRN.hypergraph.divH =
      Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 1, 1]} := by
  ext u; rw [triangleCycleCRN_mem_ker_divH_iff, Submodule.mem_span_singleton]
  refine ⟨fun ⟨h01, h12⟩ ↦ ⟨u 0, by ext r; fin_cases r <;> simp [h01, h12]⟩, ?_⟩
  rintro ⟨c, rfl⟩; simp

/-- Symmetric positive-definiteness (`IsMetricOperator`) of
`fluxMetricOp (C.toPerturbedSystem.dualPot x) j` on `posOrthant V`. -/
theorem ReversibleCRN.isMetricOperator_fluxMetricOp_toPerturbedSystem
    {V E : Type*} [Fintype V] [Fintype E] (C : ReversibleCRN V E)
    {x : EuclideanSpace ℝ V} (hx : x ∈ posOrthant V) (j : EuclideanSpace ℝ E) :
    IsMetricOperator (fluxMetricOp (C.toPerturbedSystem.dualPot x) j) := by
  rw [C.toPerturbedSystem_dualPot]; exact C.isMetricOperator_fluxMetricOp_crnDualPot hx j

private abbrev triX1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
private abbrev triJ1 : EuclideanSpace ℝ (Fin 3) :=
  triangleCycleCRN.toPerturbedSystem.constitutiveFlux triX1
private abbrev triG (τ : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  fluxMetricOp (triangleCycleCRN.toPerturbedSystem.dualPot triX1) (τ • triJ1)
private theorem triHG (τ : ℝ) : IsMetricOperator (triG τ) :=
  triangleCycleCRN.isMetricOperator_fluxMetricOp_toPerturbedSystem vec111_mem_posOrthant (τ • triJ1)

private theorem triRates_mul_eq_one (r : Fin 3) :
    triangleCycleCRN.kPlus r * triangleCycleCRN.kMinus r = 1 := by
  rw [triangleCycleCRN_kPlus, triangleCycleCRN_kMinus]; fin_cases r <;> simp <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private theorem triangleCycleCRN_freneticActivity_xStar :
    triangleCycleCRN.freneticActivity triX1 = fun _ ↦ 1 := by
  ext r; rw [triangleCycleCRN.freneticActivity_apply, triRates_mul_eq_one r]
  fin_cases r <;> simp [Fin.prod_univ_three]

private theorem triangleCycleCRN_constitutiveFlux_xStar :
    triJ1 = WithLp.toLp 2 ![2, -1, -1] := by
  rw [triJ1, triangleCycleCRN.constitutiveFlux_toPerturbedSystem vec111_mem_posOrthant]
  ext r; rw [triangleCycleCRN.massActionFlux_apply, triangleCycleCRN_kPlus, triangleCycleCRN_kMinus]
  fin_cases r <;> simp <;> ring

private theorem triangleCycleCRN_extForce_not_mem_range_gradH :
    triangleCycleCRN.crnExtForce triX1 ∉ LinearMap.range triangleCycleCRN.hypergraph.gradH := by
  intro hmem
  have horth := triangleCycleCRN.hypergraph.inner_eq_zero_of_mem_ker_divH_of_mem_range_gradH
    ((triangleCycleCRN_mem_ker_divH_iff triX1).mpr ⟨rfl, rfl⟩) hmem
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.conj_to_real,
    triX1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one] at horth
  have hk_pos := triangleCycleCRN.kPlus_pos; have hm_pos := triangleCycleCRN.kMinus_pos
  have hprod_rates : ∀ r : Fin 3,
      triangleCycleCRN.kPlus r / triangleCycleCRN.kMinus r = triangleCycleCRN.kPlus r ^ 2 :=
    fun r ↦ (div_eq_iff (hm_pos r).ne').mpr <|
      calc triangleCycleCRN.kPlus r
          = triangleCycleCRN.kPlus r * (triangleCycleCRN.kPlus r * triangleCycleCRN.kMinus r) := by
            rw [triRates_mul_eq_one, mul_one]
        _ = triangleCycleCRN.kPlus r ^ 2 * triangleCycleCRN.kMinus r := by ring
  have hsum_log : triangleCycleCRN.crnExtForce triX1 0 +
      triangleCycleCRN.crnExtForce triX1 1 + triangleCycleCRN.crnExtForce triX1 2 =
      Real.log ((triangleCycleCRN.kPlus 0 * triangleCycleCRN.kPlus 1 *
        triangleCycleCRN.kPlus 2) ^ 2) := by
    simp only [triangleCycleCRN.crnExtForce_apply, triangleCycleCRN_kappaPlus,
      triangleCycleCRN_kappaMinus, div_self one_ne_zero, Real.log_one, sub_zero, hprod_rates]
    rw [← Real.log_mul (pow_pos (hk_pos 0) 2).ne' (pow_pos (hk_pos 1) 2).ne',
      ← Real.log_mul (mul_pos (pow_pos (hk_pos 0) 2) (pow_pos (hk_pos 1) 2)).ne'
        (pow_pos (hk_pos 2) 2).ne']; congr 1; ring
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt5_gt : 11 / 5 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt5_lt : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hprod_pos : 0 < triangleCycleCRN.kPlus 0 * triangleCycleCRN.kPlus 1 *
      triangleCycleCRN.kPlus 2 := mul_pos (mul_pos (hk_pos 0) (hk_pos 1)) (hk_pos 2)
  have hprod_lt_one : triangleCycleCRN.kPlus 0 * triangleCycleCRN.kPlus 1 *
      triangleCycleCRN.kPlus 2 < 1 := by
    have h12 : triangleCycleCRN.kPlus 1 * triangleCycleCRN.kPlus 2 = (3 - Real.sqrt 5) / 2 := by
      rw [triangleCycleCRN_kPlus]; simp; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    rw [mul_assoc, h12, triangleCycleCRN_kPlus]; simp only [Matrix.cons_val_zero]; nlinarith
  have hlog_neg := Real.log_neg (pow_pos hprod_pos 2) (by nlinarith :
    (triangleCycleCRN.kPlus 0 * triangleCycleCRN.kPlus 1 * triangleCycleCRN.kPlus 2) ^ 2 < 1)
  linarith

private def triG0 (τ : ℝ) : ℝ := 1 / Real.sqrt (τ ^ 2 + 1)
private def triG1 (τ : ℝ) : ℝ := 2 / Real.sqrt (τ ^ 2 + 4)
private theorem triG0_pos (τ : ℝ) : 0 < triG0 τ :=
  div_pos one_pos (Real.sqrt_pos.mpr (by positivity))
private theorem triG1_pos (τ : ℝ) : 0 < triG1 τ :=
  div_pos two_pos (Real.sqrt_pos.mpr (by positivity))
private theorem sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem triMetric_apply (τ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    triG τ u = WithLp.toLp 2 ![triG0 τ * u 0, triG1 τ * u 1, triG1 τ * u 2] := by
  have hω_pos : ∀ _ : Fin 3, 0 < (1 : ℝ) := fun _ ↦ one_pos
  rw [triG, triangleCycleCRN.toPerturbedSystem_dualPot, triangleCycleCRN.crnDualPot_eq_coshDualPot,
    triangleCycleCRN_freneticActivity_xStar, triangleCycleCRN_constitutiveFlux_xStar]
  ext r; rw [fluxMetricOp_coshDualPot_apply hω_pos]; fin_cases r
  · simp only [Fin.isValue, Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, triG0]
    rw [show (τ * 2) ^ 2 + 4 * (1 : ℝ) ^ 2 = 4 * (τ ^ 2 + 1) by ring,
      Real.sqrt_mul (by norm_num), sqrt_four_eq_two]
    have hne : Real.sqrt (τ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hne]
  all_goals
    simp only [Fin.isValue, Fin.mk_one, Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val, triG1]
    rw [show (τ * -1) ^ 2 + 4 * (1 : ℝ) ^ 2 = τ ^ 2 + 4 by ring]

private def triCycleCoord (τ : ℝ) : ℝ := (2 * triG0 τ - 2 * triG1 τ) / (triG0 τ + 2 * triG1 τ)

private theorem triProj_eq (τ : ℝ) :
    let jc : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![triCycleCoord τ, triCycleCoord τ, triCycleCoord τ]
    projBoundary triangleCycleCRN.hypergraph (triG τ) (triHG τ) triJ1 = triJ1 - jc ∧
      projCycle triangleCycleCRN.hypergraph (triG τ) (triHG τ) triJ1 = jc := by
  dsimp only; set c := triCycleCoord τ
  set jc : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![c, c, c]
  have hb : triJ1 - jc ∈ isoPerturbationTangent triangleCycleCRN.hypergraph (triG τ) := by
    rw [mem_isoPerturbationTangent_iff, ← triangleCycleCRN.hypergraph.orthogonal_ker_divH,
      Submodule.mem_orthogonal]
    intro w hw; obtain ⟨hw01, hw12⟩ := (triangleCycleCRN_mem_ker_divH_iff w).mp hw
    have hG_eval : triG τ (triJ1 - jc) = WithLp.toLp 2
        ![triG0 τ * (2 - c), triG1 τ * (-1 - c), triG1 τ * (-1 - c)] := by
      rw [triMetric_apply τ (triJ1 - jc), triangleCycleCRN_constitutiveFlux_xStar]
      ext r; fin_cases r <;> simp [jc]
    rw [hG_eval, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← hw01, ← hw12, c, triCycleCoord]
    have hden : triG0 τ + 2 * triG1 τ ≠ 0 :=
      (add_pos (triG0_pos τ) (mul_pos two_pos (triG1_pos τ))).ne'
    field_simp [hden]; ring
  have hc : jc ∈ isoVelocityTangent triangleCycleCRN.hypergraph := by
    rw [isoVelocityTangent_def, triangleCycleCRN_mem_ker_divH_iff]; simp [jc]
  have h := eq_projBoundary_and_projCycle_of_mem triangleCycleCRN.hypergraph (triHG τ) hb hc
    (sub_add_cancel triJ1 jc)
  exact ⟨h.1.symm, h.2.symm⟩

private theorem triG0_one_lt_triG1_one : triG0 1 < triG1 1 := by
  rw [triG0, triG1, show (1 : ℝ) ^ 2 + 1 = 2 by norm_num, show (1 : ℝ) ^ 2 + 4 = 5 by norm_num,
    div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num)), one_mul,
    show (2 : ℝ) * Real.sqrt 2 = Real.sqrt 8 by
      rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num), sqrt_four_eq_two]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem triCycleCoord_one_neg : triCycleCoord 1 < 0 :=
  div_neg_of_neg_of_pos (by linarith [triG0_one_lt_triG1_one])
    (add_pos (triG0_pos 1) (mul_pos two_pos (triG1_pos 1)))

/-- **Joint Intended-Domain Non-Vacuity Theorem**: on `triangleCycleCRN` at `x₁ = (1, 1, 1)` and
its constitutive mass-action flux `j₁ = (2, -1, -1)`, all geometric, topological, moduli, and
thermodynamic layers are simultaneously nontrivial: `ker div_H` and `range grad_H` are nonzero,
`-div_H j₁ ≠ 0`, the external driving defines a nonzero moduli class, and `igHousekeepingRate`,
`igExcessRate`, `cyclePrecision`, and `velocityPrecision` are all strictly positive. -/
theorem triangleCycleCRN_joint_nonvacuity :
    let x₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    let j₁ : EuclideanSpace ℝ (Fin 3) := triangleCycleCRN.toPerturbedSystem.constitutiveFlux x₁
    let G₁ := fluxMetricOp (triangleCycleCRN.toPerturbedSystem.dualPot x₁) ((1 : ℝ) • j₁)
    let hG₁ : IsMetricOperator G₁ :=
      triangleCycleCRN.isMetricOperator_fluxMetricOp_toPerturbedSystem
        vec111_mem_posOrthant ((1 : ℝ) • j₁)
    x₁ ∈ triangleCycleCRN.toPerturbedSystem.stateSet ∧
      ((∃ c ∈ LinearMap.ker triangleCycleCRN.hypergraph.divH, c ≠ 0) ∧
        (∃ b ∈ LinearMap.range triangleCycleCRN.hypergraph.gradH, b ≠ 0)) ∧
      (-triangleCycleCRN.hypergraph.divH j₁ ≠ 0 ∧
        ¬ PerturbationEquiv triangleCycleCRN.toHypergraphSystem
          ⟨fun _ ↦ triangleCycleCRN.crnExtForce x₁, continuous_const⟩ 0) ∧
      (0 < igHousekeepingRate triangleCycleCRN.toPerturbedSystem x₁ j₁ ∧
        0 < igExcessRate triangleCycleCRN.toPerturbedSystem x₁ j₁) ∧
      (0 < cyclePrecision triangleCycleCRN.hypergraph G₁ hG₁ j₁ ∧
        0 < velocityPrecision triangleCycleCRN.hypergraph G₁ hG₁ j₁) := by
  dsimp only; set P := triangleCycleCRN.toPerturbedSystem
  have hx₁ : triX1 ∈ P.stateSet :=
    triangleCycleCRN.toPerturbedSystem_stateSet.symm ▸ vec111_mem_posOrthant
  have hdiv_ne : -triangleCycleCRN.hypergraph.divH triJ1 ≠ 0 := by
    intro h0; have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    rw [PiLp.neg_apply, PiLp.zero_apply, triangleCycleCRN_constitutiveFlux_xStar] at h00
    simp [OrientedHypergraph.divH_apply, Fin.sum_univ_three] at h00; norm_num at h00
  have hmod_ne : ¬ PerturbationEquiv triangleCycleCRN.toHypergraphSystem
      ⟨fun _ ↦ triangleCycleCRN.crnExtForce triX1, continuous_const⟩ 0 := by
    rw [perturbationEquiv_iff_sub_mem_range_gradH]; intro hall
    have hmem := hall ⟨triX1,
      triangleCycleCRN.toHypergraphSystem_stateSet.symm ▸ vec111_mem_posOrthant⟩
    rw [ContinuousMap.zero_apply, sub_zero, triangleCycleCRN.toHypergraphSystem_hypergraph] at hmem
    exact triangleCycleCRN_extForce_not_mem_range_gradH hmem
  refine ⟨hx₁, ⟨?_, ?_⟩, ⟨hdiv_ne, hmod_ne⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨triX1, (triangleCycleCRN_mem_ker_divH_iff triX1).mpr ⟨rfl, rfl⟩, fun h0 ↦ ?_⟩
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0; norm_num [triX1] at h00
  · refine ⟨triangleCycleCRN.hypergraph.gradH (WithLp.toLp 2 ![1, 0, 0]), ⟨_, rfl⟩, fun h0 ↦ ?_⟩
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp [OrientedHypergraph.gradH_apply, Fin.sum_univ_three] at h00
  · refine lt_of_le_of_ne (igHousekeepingRate_nonneg P hx₁ triJ1) fun hzero ↦ ?_
    have hφ := P.isDissipation triX1 hx₁; rw [igHousekeepingRate_def] at hzero
    have h1 := hφ.nonneg (cycleForce P.hypergraph (P.dualPot triX1) (P.totalForce triX1))
    have h2 := hφ.fluxBregman_nonneg triJ1 (boundaryFlux P.hypergraph (P.dualPot triX1) triJ1)
    have hcf0 : cycleForce P.hypergraph (P.dualPot triX1) (P.totalForce triX1) = 0 :=
      (hφ.eq_zero_iff _).mp (by linarith)
    have hpert := (cycleForce_mem_spec P.hypergraph hφ (P.totalForce triX1)).1
    rw [hcf0, P.hypergraph.mem_isoPerturbationForce_iff, sub_zero] at hpert
    have htot_eq : P.totalForce triX1 = triangleCycleCRN.crnExtForce triX1 := by
      rw [P.totalForce_apply, P.drivingForce_apply, triangleCycleCRN.toPerturbedSystem_hypergraph,
        triangleCycleCRN.toPerturbedSystem_energy, triangleCycleCRN.toPerturbedSystem_extForce,
        show triX1 = triangleCycleCRN.xStar from triangleCycleCRN_xStar.symm,
        triangleCycleCRN.drivingForce_crnEnergy_xStar, zero_add]
    rw [htot_eq, triangleCycleCRN.toPerturbedSystem_hypergraph] at hpert
    exact triangleCycleCRN_extForce_not_mem_range_gradH hpert
  · refine lt_of_le_of_ne (igExcessRate_nonneg P hx₁ triJ1) fun hzero ↦ ?_
    have hφ := P.isDissipation triX1 hx₁; rw [igExcessRate_def, P.primalPot_apply] at hzero
    have h1 := hφ.legendreDual_nonneg (boundaryFlux P.hypergraph (P.dualPot triX1) triJ1)
    have h2 := hφ.forceBregman_nonneg (P.totalForce triX1)
      (cycleForce P.hypergraph (P.dualPot triX1) (P.totalForce triX1))
    have hjb0 : boundaryFlux P.hypergraph (P.dualPot triX1) triJ1 = 0 :=
      (hφ.legendreDual_eq_zero_iff _).mp (by linarith)
    have hvel := (boundaryFlux_mem_spec P.hypergraph hφ triJ1).1
    rw [hjb0, P.hypergraph.mem_isoVelocityFlux_iff, sub_zero, LinearMap.mem_ker,
      triangleCycleCRN.toPerturbedSystem_hypergraph] at hvel
    exact hdiv_ne (neg_eq_zero.mpr hvel)
  · rw [cyclePrecision_apply]; refine (triHG 1).pos_def _ fun hjc0 ↦ ?_
    rw [(triProj_eq 1).2] at hjc0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hjc0
    simp only [Matrix.cons_val_zero, PiLp.zero_apply] at h00; exact triCycleCoord_one_neg.ne h00
  · rw [velocityPrecision_apply]; refine (triHG 1).pos_def _ fun hjb0 ↦ hdiv_ne ?_
    rw [← neg_divH_projBoundary triangleCycleCRN.hypergraph (triG 1) (triHG 1) triJ1, hjb0,
      map_zero, neg_zero]

/-! ### 4. Counterexamples for Fixed-Projection Cross-Term and Ray-Varying Cycle Split TUR -/

private theorem contDiff_triLegendreDual :
    ContDiff ℝ 2 (legendreDual (triangleCycleCRN.toPerturbedSystem.dualPot triX1)) := by
  rw [triangleCycleCRN.toPerturbedSystem_dualPot, triangleCycleCRN.crnDualPot_eq_coshDualPot]
  exact contDiff_legendreDual_coshDualPot
    (triangleCycleCRN.freneticActivity_pos vec111_mem_posOrthant)

private theorem continuous_triRayMetric : Continuous triG :=
  (continuous_fluxMetricOp contDiff_triLegendreDual).comp (continuous_id.smul continuous_const)

private theorem integral_pow_nat (n : ℕ) (a b : ℝ) :
    (∫ τ in a..b, τ ^ n) = (b ^ (n + 1) - a ^ (n + 1)) / ((n : ℝ) + 1) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ s ^ (n + 1) / ((n : ℝ) + 1)) (t ^ n) t := fun t _ ↦ by
    convert (hasDerivAt_pow (n + 1) t).div_const ((n : ℝ) + 1) using 1
    rw [Nat.add_sub_cancel]; push_cast; exact (mul_div_cancel_left₀ (t ^ n) hn).symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_pow n).intervalIntegrable (μ := volume) a b), sub_div]

/-- Genuine mass-action CRN counterexample showing that under fixed `τ = 1` tangent projections
`π^c_{x, j}` and `π^b_{x, j}`, the integrated ray cross-term
`∫_0^1 g^J_{x, τ j}(π^c_{x, j} j, π^b_{x, j} j) dτ` is strictly negative, so
`fixedRgHousekeepingRate + fixedRgExcessRate ≠ σ(x, j)`. -/
theorem triangleCycleCRN_fixedRg_cross_neg :
    let x₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    let j₁ : EuclideanSpace ℝ (Fin 3) := triangleCycleCRN.toPerturbedSystem.constitutiveFlux x₁
    let G := fun τ : ℝ ↦ fluxMetricOp (triangleCycleCRN.toPerturbedSystem.dualPot x₁) (τ • j₁)
    let hG : ∀ τ, IsMetricOperator (G τ) := fun τ ↦
      triangleCycleCRN.isMetricOperator_fluxMetricOp_toPerturbedSystem
        vec111_mem_posOrthant (τ • j₁)
    (∫ τ in (0 : ℝ)..1,
        ⟪G τ (projCycle triangleCycleCRN.hypergraph (G 1) (hG 1) j₁),
          projBoundary triangleCycleCRN.hypergraph (G 1) (hG 1) j₁⟫_ℝ) < 0 ∧
      fixedRgHousekeepingRate triangleCycleCRN.hypergraph G (hG 1) j₁ +
        fixedRgExcessRate triangleCycleCRN.hypergraph G (hG 1) j₁ ≠
        triangleCycleCRN.toPerturbedSystem.dissipationRate x₁ j₁ := by
  dsimp only; set P := triangleCycleCRN.toPerturbedSystem
  set jc₁ := projCycle triangleCycleCRN.hypergraph (triG 1) (triHG 1) triJ1
  set jb₁ := projBoundary triangleCycleCRN.hypergraph (triG 1) (triHG 1) triJ1
  set D₁ := triG0 1 + 2 * triG1 1
  have hD₁_pos : 0 < D₁ := add_pos (triG0_pos 1) (mul_pos two_pos (triG1_pos 1))
  have hcross_eq : ∀ τ : ℝ, ⟪triG τ jc₁, jb₁⟫_ℝ =
      (12 * (triG0 1 - triG1 1) / D₁ ^ 2) * (triG1 1 * triG0 τ - triG0 1 * triG1 τ) := fun τ ↦ by
    obtain ⟨hjb_eq, hjc_eq⟩ := triProj_eq 1
    change ⟪triG τ (projCycle triangleCycleCRN.hypergraph (triG 1) (triHG 1) triJ1),
      projBoundary triangleCycleCRN.hypergraph (triG 1) (triHG 1) triJ1⟫_ℝ = _
    rw [hjc_eq, hjb_eq, triMetric_apply τ, triangleCycleCRN_constitutiveFlux_xStar,
      PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hc1 : triCycleCoord 1 = (2 * triG0 1 - 2 * triG1 1) / D₁ := rfl
    rw [hc1]; field_simp [hD₁_pos.ne']; ring
  have hcoef_neg : 12 * (triG0 1 - triG1 1) / D₁ ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by linarith [triG0_one_lt_triG1_one]) (pow_pos hD₁_pos 2)
  have hquad_lb : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (3 / 50 : ℝ) * (1 - τ ^ 2) ≤ triG1 1 * triG0 τ - triG0 1 * triG1 τ := fun τ hτ ↦ by
    have hg0_le : ∀ s : ℝ, triG0 s ≤ 1 := fun s ↦ (div_le_one (Real.sqrt_pos.mpr
      (by positivity))).mpr ((Real.le_sqrt zero_le_one (by positivity)).mpr (by nlinarith))
    have hg1_le : ∀ s : ℝ, triG1 s ≤ 1 := fun s ↦ (div_le_one (Real.sqrt_pos.mpr
      (by positivity))).mpr ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith))
    have hsum_le : triG1 1 * triG0 τ + triG0 1 * triG1 τ ≤ 2 := by
      nlinarith [hg0_le τ, hg0_le 1, hg1_le τ, hg1_le 1, triG0_pos 1, triG1_pos 1]
    have hsq_diff : (triG1 1 * triG0 τ) ^ 2 - (triG0 1 * triG1 τ) ^ 2 =
        6 * (1 - τ ^ 2) / (5 * (τ ^ 2 + 1) * (τ ^ 2 + 4)) := by
      simp only [mul_pow, triG0, triG1, div_pow, one_pow]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hd1 : τ ^ 2 + 1 ≠ 0 := by positivity
      have hd4 : τ ^ 2 + 4 ≠ 0 := by positivity
      field_simp [hd1, hd4]; ring
    have h1_sub : 0 ≤ 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
    have hsq_ge : 6 * (1 - τ ^ 2) / 50 ≤ (triG1 1 * triG0 τ) ^ 2 - (triG0 1 * triG1 τ) ^ 2 := by
      rw [hsq_diff]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [hτ.1, hτ.2])
    have hle := le_of_pow_le_pow_left₀ two_ne_zero (mul_pos (triG1_pos 1) (triG0_pos τ)).le
      (by linarith : (triG0 1 * triG1 τ) ^ 2 ≤ (triG1 1 * triG0 τ) ^ 2)
    nlinarith
  have hcont_fn : Continuous (fun τ ↦ ⟪triG τ jc₁, jb₁⟫_ℝ) :=
    (continuous_triRayMetric.clm_apply continuous_const).inner continuous_const
  have hint_poly : (∫ τ in (0 : ℝ)..1, (1 - τ ^ 2)) = 2 / 3 := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable (μ := volume) 0 1)
      ((continuous_pow 2).intervalIntegrable (μ := volume) 0 1),
      intervalIntegral.integral_const, integral_pow_nat 2 0 1]; norm_num
  have hint_neg : (∫ τ in (0 : ℝ)..1, ⟪triG τ jc₁, jb₁⟫_ℝ) < 0 := by
    set C := 12 * (triG0 1 - triG1 1) / D₁ ^ 2
    let ub : ℝ → ℝ := fun τ ↦ C * (3 / 50) * (1 - τ ^ 2)
    have hub_cont : Continuous ub := continuous_const.mul (continuous_const.sub (continuous_pow 2))
    have hm := intervalIntegral.integral_mono_on zero_le_one
      (hcont_fn.intervalIntegrable (μ := volume) 0 1)
      (hub_cont.intervalIntegrable (μ := volume) 0 1) fun τ hτ ↦ by
        dsimp only [ub]; rw [hcross_eq τ, mul_assoc]
        exact mul_le_mul_of_nonpos_left (hquad_lb τ hτ) hcoef_neg.le
    have hub_int : (∫ τ in (0 : ℝ)..1, ub τ) = C * (3 / 50) * (2 / 3) := by
      dsimp only [ub]; rw [intervalIntegral.integral_const_mul, hint_poly]
    linarith [hm, hub_int, hcoef_neg]
  refine ⟨hint_neg, fun heq ↦ ?_⟩
  have hx₁ : triX1 ∈ P.stateSet :=
    triangleCycleCRN.toPerturbedSystem_stateSet.symm ▸ vec111_mem_posOrthant
  have hident := P.dissipationRate_eq_fixedRg_add_cross hx₁ contDiff_triLegendreDual
    (rfl : triJ1 = P.constitutiveFlux _) triHG continuous_triRayMetric.continuousOn
    fun τ _ ↦ fluxMetricForm_eq_inner_fluxMetricOp contDiff_triLegendreDual (τ • triJ1)
  rw [triangleCycleCRN.toPerturbedSystem_hypergraph] at hident
  change P.dissipationRate triX1 triJ1 =
    fixedRgHousekeepingRate triangleCycleCRN.hypergraph triG (triHG 1) triJ1 +
      fixedRgExcessRate triangleCycleCRN.hypergraph triG (triHG 1) triJ1 +
      2 * ∫ τ in (0 : ℝ)..1, ⟪triG τ jc₁, jb₁⟫_ℝ at hident
  linarith

private def triCyclePrecFormula (τ : ℝ) : ℝ :=
  4 * (triG1 τ - triG0 τ) ^ 2 / (triG0 τ + 2 * triG1 τ)

private theorem triG1_sub_triG0_nonneg (τ : ℝ) : 0 ≤ triG1 τ - triG0 τ := by
  rw [sub_nonneg, triG0, triG1, div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_pos.mpr (by positivity)), one_mul,
    show 2 * Real.sqrt (τ ^ 2 + 1) = Real.sqrt (4 * (τ ^ 2 + 1)) by
      rw [Real.sqrt_mul (by norm_num), sqrt_four_eq_two]]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg τ])

private theorem triG1_sub_triG0_mul_eq (τ : ℝ) :
    (triG1 τ - triG0 τ) * (Real.sqrt (τ ^ 2 + 4) * Real.sqrt (τ ^ 2 + 1) *
      (2 * Real.sqrt (τ ^ 2 + 1) + Real.sqrt (τ ^ 2 + 4))) = 3 * τ ^ 2 := by
  have hs1 : 0 < Real.sqrt (τ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hs4 : 0 < Real.sqrt (τ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  rw [triG0, triG1]
  have halg : (2 / Real.sqrt (τ ^ 2 + 4) - 1 / Real.sqrt (τ ^ 2 + 1)) *
      (Real.sqrt (τ ^ 2 + 4) * Real.sqrt (τ ^ 2 + 1) *
        (2 * Real.sqrt (τ ^ 2 + 1) + Real.sqrt (τ ^ 2 + 4))) =
      4 * Real.sqrt (τ ^ 2 + 1) ^ 2 - Real.sqrt (τ ^ 2 + 4) ^ 2 := by
    field_simp [hs1.ne', hs4.ne']; ring
  rw [halg, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring

private theorem triCyclePrecision_eq (τ : ℝ) :
    cyclePrecision triangleCycleCRN.hypergraph (triG τ) (triHG τ) triJ1 =
      triCyclePrecFormula τ := by
  rw [cyclePrecision_apply, (triProj_eq τ).2, triMetric_apply τ, PiLp.inner_apply,
    Fin.sum_univ_three]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, triCycleCoord, triCyclePrecFormula]
  have hden : triG0 τ + 2 * triG1 τ ≠ 0 :=
    (add_pos (triG0_pos τ) (mul_pos two_pos (triG1_pos τ))).ne'
  field_simp [hden]; ring

private theorem triCyclePrecFormula_le_of_fac {τ c : ℝ} (hc : 0 < c) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hfac : c ≤ Real.sqrt (τ ^ 2 + 4) * Real.sqrt (τ ^ 2 + 1) *
      (2 * Real.sqrt (τ ^ 2 + 1) + Real.sqrt (τ ^ 2 + 4))) :
    triCyclePrecFormula τ ≤ ((triG0 1 + 2 * triG1 1)⁻¹ * (36 / c ^ 2)) * τ ^ 4 := by
  have hτ2 : τ ^ 2 ≤ 1 := by nlinarith [hτ.1, hτ.2]
  have h0 : triG0 1 ≤ triG0 τ := div_le_div_of_nonneg_left zero_le_one
    (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by linarith))
  have h1 : triG1 1 ≤ triG1 τ := div_le_div_of_nonneg_left (by norm_num)
    (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by linarith))
  have hm := mul_le_mul_of_nonneg_left hfac (triG1_sub_triG0_nonneg τ)
  rw [triG1_sub_triG0_mul_eq] at hm
  have hle : triG1 τ - triG0 τ ≤ (3 / c) * τ ^ 2 := by
    rw [show (3 / c) * τ ^ 2 = (3 * τ ^ 2) / c by ring]; exact (le_div_iff₀ hc).mpr hm
  have hnum : 4 * (triG1 τ - triG0 τ) ^ 2 ≤ (36 / c ^ 2) * τ ^ 4 := by
    have hp := pow_le_pow_left₀ (triG1_sub_triG0_nonneg τ) hle 2
    calc 4 * (triG1 τ - triG0 τ) ^ 2 ≤ 4 * ((3 / c) * τ ^ 2) ^ 2 := by linarith
      _ = (36 / c ^ 2) * τ ^ 4 := by ring
  rw [triCyclePrecFormula,
    show ((triG0 1 + 2 * triG1 1)⁻¹ * (36 / c ^ 2)) * τ ^ 4 =
      ((36 / c ^ 2) * τ ^ 4) / (triG0 1 + 2 * triG1 1) by ring]
  exact div_le_div₀ (by positivity) hnum
    (add_pos (triG0_pos 1) (mul_pos two_pos (triG1_pos 1))) (by linarith)

/-- Genuine mass-action CRN counterexample showing that when `projCycle` varies along the ray
`τ • j₁`, `2 * rgHousekeepingRate < cyclePrecision` (and hence also
`rgHousekeepingRate < cyclePrecision`), refuting the ray-varying cycle split TUR without
ray-invariance of `projCycle`. -/
theorem triangleCycleCRN_rgHousekeeping_lt_cyclePrecision :
    let x₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    let j₁ : EuclideanSpace ℝ (Fin 3) := triangleCycleCRN.toPerturbedSystem.constitutiveFlux x₁
    let G := fun τ : ℝ ↦ fluxMetricOp (triangleCycleCRN.toPerturbedSystem.dualPot x₁) (τ • j₁)
    let hG : ∀ τ, IsMetricOperator (G τ) := fun τ ↦
      triangleCycleCRN.isMetricOperator_fluxMetricOp_toPerturbedSystem
        vec111_mem_posOrthant (τ • j₁)
    2 * rgHousekeepingRate triangleCycleCRN.hypergraph G hG j₁ <
        cyclePrecision triangleCycleCRN.hypergraph (G 1) (hG 1) j₁ ∧
      rgHousekeepingRate triangleCycleCRN.hypergraph G hG j₁ <
        cyclePrecision triangleCycleCRN.hypergraph (G 1) (hG 1) j₁ := by
  dsimp only; set D₁ := triG0 1 + 2 * triG1 1
  have hD₁_pos : 0 < D₁ := add_pos (triG0_pos 1) (mul_pos two_pos (triG1_pos 1))
  have hcont_f : Continuous triCyclePrecFormula := by
    have hc0 : Continuous triG0 :=
      continuous_const.div (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
        fun τ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    have hc1 : Continuous triG1 :=
      continuous_const.div (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
        fun τ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    exact (continuous_const.mul ((hc1.sub hc0).pow 2)).div (hc0.add (continuous_const.mul hc1))
      fun τ ↦ (add_pos (triG0_pos τ) (mul_pos two_pos (triG1_pos τ))).ne'
  have hbd_low : ∀ τ ∈ Set.Icc (0 : ℝ) (3 / 4),
      triCyclePrecFormula τ ≤ (D₁⁻¹ * (36 / 8 ^ 2)) * τ ^ 4 := fun τ hτ ↦ by
    have hs1 : (1 : ℝ) ≤ Real.sqrt (τ ^ 2 + 1) :=
      (Real.le_sqrt zero_le_one (by positivity)).mpr (by nlinarith)
    have hs4 : (2 : ℝ) ≤ Real.sqrt (τ ^ 2 + 4) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
    exact triCyclePrecFormula_le_of_fac (by norm_num) ⟨hτ.1, by linarith [hτ.2]⟩ <|
      calc (8 : ℝ) = 2 * 1 * 4 := by norm_num
        _ ≤ _ := mul_le_mul (mul_le_mul hs4 hs1 zero_le_one (by linarith))
            (by linarith) (by norm_num) (by positivity)
  have hbd_high : ∀ τ ∈ Set.Icc (3 / 4 : ℝ) 1,
      triCyclePrecFormula τ ≤ (D₁⁻¹ * (36 / 12 ^ 2)) * τ ^ 4 := fun τ hτ ↦ by
    have hs1 : (5 / 4 : ℝ) ≤ Real.sqrt (τ ^ 2 + 1) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [hτ.1])
    have hs4 : (17 / 8 : ℝ) ≤ Real.sqrt (τ ^ 2 + 4) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [hτ.1])
    exact triCyclePrecFormula_le_of_fac (by norm_num) ⟨by linarith [hτ.1], hτ.2⟩ <|
      calc (12 : ℝ) ≤ (17 / 8) * (5 / 4) * (37 / 8) := by norm_num
        _ ≤ _ := mul_le_mul (mul_le_mul hs4 hs1 (by norm_num) (by linarith))
            (by linarith) (by norm_num) (by positivity)
  have hrg_ub : 2 * rgHousekeepingRate triangleCycleCRN.hypergraph triG triHG triJ1 ≤
      D₁⁻¹ * (5311 / 40960 : ℝ) := by
    rw [rgHousekeepingRate_def,
      intervalIntegral.integral_congr (fun τ _ ↦ triCyclePrecision_eq τ),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont_f.intervalIntegrable (μ := volume) 0 (3 / 4))
        (hcont_f.intervalIntegrable (μ := volume) (3 / 4) 1)]
    have hi1 := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (hcont_f.intervalIntegrable (μ := volume) 0 (3 / 4))
      (((continuous_pow 4).const_mul
        (D₁⁻¹ * (36 / 8 ^ 2))).intervalIntegrable (μ := volume) 0 (3 / 4)) hbd_low
    have hi2 := intervalIntegral.integral_mono_on (by norm_num : (3 / 4 : ℝ) ≤ 1)
      (hcont_f.intervalIntegrable (μ := volume) (3 / 4) 1)
      (((continuous_pow 4).const_mul
        (D₁⁻¹ * (36 / 12 ^ 2))).intervalIntegrable (μ := volume) (3 / 4) 1) hbd_high
    rw [intervalIntegral.integral_const_mul, integral_pow_nat 4] at hi1 hi2
    norm_num at hi1 hi2; linarith
  have hrt2_gt : (140 : ℝ) / 99 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrt5_lt : Real.sqrt 5 < 161 / 72 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hprec1_gt : D₁⁻¹ * (5311 / 40960 : ℝ) <
      cyclePrecision triangleCycleCRN.hypergraph (triG 1) (triHG 1) triJ1 := by
    rw [triCyclePrecision_eq 1, triCyclePrecFormula,
      show D₁⁻¹ * (5311 / 40960 : ℝ) = (5311 / 40960 : ℝ) / D₁ by ring]
    have hg0_ub : triG0 1 < 99 / 140 := by
      rw [triG0, show (1 : ℝ) ^ 2 + 1 = 2 by norm_num,
        div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]; linarith
    have hg1_lb : 144 / 161 < triG1 1 := by
      rw [triG1, show (1 : ℝ) ^ 2 + 4 = 5 by norm_num,
        div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]; linarith
    have hnum : (5311 / 40960 : ℝ) < 4 * (triG1 1 - triG0 1) ^ 2 :=
      lt_trans (by norm_num) (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ (by linarith) (by norm_num : (0 : ℝ) ≤ 144 / 161 - 99 / 140) two_ne_zero)
        (by norm_num))
    exact div_lt_div_of_pos_right hnum hD₁_pos
  have hrg_nonneg : 0 ≤ rgHousekeepingRate triangleCycleCRN.hypergraph triG triHG triJ1 := by
    rw [rgHousekeepingRate_def]
    exact intervalIntegral.integral_nonneg zero_le_one fun τ _ ↦
      cyclePrecision_nonneg triangleCycleCRN.hypergraph (triG τ) (triHG τ) triJ1
  exact ⟨lt_of_le_of_lt hrg_ub hprec1_gt, by linarith⟩

end Papers.arxiv_2510_27268
