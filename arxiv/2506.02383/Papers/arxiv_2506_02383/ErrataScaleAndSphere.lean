module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Rego, C. Rojas, X. Wen, "Rescaled
   topological entropy", arXiv:2506.02383, https://arxiv.org/abs/2506.02383v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02383.Main

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Scaling

/-!
# Explicit Counterexamples for Source Discrepancies 4–6 (`arXiv:2506.02383v1`)

Constructs self-contained counterexamples on canonical manifolds (`ScaledCircle1`,
`RiemannianCircle1`, `ℝ`) refuting the literal formulations of source discrepancies 4–6 recorded in
`README.md#formalization-notes`:

4. Line 1081 (Item (5) proof): the global inequality `R^*(t, ε, X) ≤ R^*(t, δ, Y)` fails under
   constant metric rescaling (`g' = 100 g`) on `Circle` even when line 1077 holds at `(2, 2)`.
5. Lines 1130–1136 (Item (6) proof): truncating `∑_{n=1}^{⌊t/α⌋} v_{α/2}(nα)` misses periods near
   `t`, and `v(t) ≤ (t/α) S^*(t, α, M_δ)` fails for `t = 3/4 < 1 = α`.
6. Lines 1203 & 1207 (Example `eno`): for any $C^1$ `ρ` agreeing with `ρ_0` on `[0, ∞)` and having
   `ρ'(a) > 0` at `a < 0`, `ρ'(0) = 0` empties `[ρ'(a), ρ'(-δ)]` and violates `\eqref{weissman}`
   for all small `δ > 0`.

## Main declarations

- `Papers.arxiv_2506_02383.scaledCircleMetric`,
  `Papers.arxiv_2506_02383.ScaledCircle1`,
  `Papers.arxiv_2506_02383.scaledCircleRotVecField`,
  `Papers.arxiv_2506_02383.norm_scaledCircleRotVecField`,
  `Papers.arxiv_2506_02383.scaledCircle_line1081_counterexample`: Erratum 4.
- `Papers.arxiv_2506_02383.periodicOrbitCount_truncation_counterexample`,
  `Papers.arxiv_2506_02383.periodicOrbitCount_time_div_alpha_counterexample`: Erratum 5.
- `Papers.arxiv_2506_02383.hasDerivAt_sphereProfile0_zero`,
  `Papers.arxiv_2506_02383.not_deriv_mono_on_Icc_of_eqOn_sphereProfile0`,
  `Papers.arxiv_2506_02383.enoConcreteProfile`,
  `Papers.arxiv_2506_02383.example_eno_concrete_profile_erratum`: Erratum 6.
-/

public section

namespace Papers.arxiv_2506_02383

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

/-! ### 4. Erratum 4 (Line 1081): Metric Rescaling Refutes Global `R^*(t, ε, X) ≤ R^*(t, δ, Y)` -/

section Erratum4

attribute [local instance] circleFinrankFact

private local instance instCircleSubmonoidChartedSpaceE4 :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Submonoid.unitSphere ℂ) :=
  instChartedSpaceEuclideanSpaceRealFinOfNatNatCircle

private local instance instCircleSubmonoidIsManifoldE4 :
    IsManifold (𝓡 1) ω (Submonoid.unitSphere ℂ) :=
  inferInstanceAs (IsManifold (𝓡 1) ω Circle)

/-- Round metric on `Circle` rescaled by constant factor `100` (`10²`). -/
def scaledCircleMetric :
    ContMDiffRiemannianMetric (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
  circleRoundMetric.rescale (fun _ : Circle ↦ (100 : ℝ)) contMDiff_const fun _ ↦ by norm_num

/-- `Circle` carrying `scaledCircleMetric`. -/
abbrev ScaledCircle1 : Type := TauCeti.WithMetric scaledCircleMetric

/-- Regular Hausdorff separation of `ScaledCircle1`. -/
theorem t3Space_scaledCircle1 : T3Space ScaledCircle1 :=
  (TauCeti.WithMetric.homeomorph scaledCircleMetric).symm.t3Space

/-- Connectedness of `ScaledCircle1`. -/
theorem instConnectedSpaceScaledCircle1 : ConnectedSpace ScaledCircle1 :=
  (Homeomorph.connectedSpace_iff (TauCeti.WithMetric.homeomorph scaledCircleMetric)).mpr
    ((Homeomorph.connectedSpace_iff (TauCeti.WithMetric.homeomorph circleRoundMetric)).mp
      instConnectedSpaceRiemannianCircle1)

scoped[Papers.arxiv_2506_02383] attribute [instance] instConnectedSpaceScaledCircle1

attribute [local instance] t3Space_scaledCircle1 in
/-- Intrinsic Riemannian metric-space structure on `ScaledCircle1`. -/
@[instance_reducible, expose]
def instMetricSpaceScaledCircle1 : MetricSpace ScaledCircle1 :=
  TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) ScaledCircle1

scoped[Papers.arxiv_2506_02383] attribute [instance] instMetricSpaceScaledCircle1

attribute [local instance] t3Space_scaledCircle1 in
/-- `ScaledCircle1` satisfies `IsRiemannianManifold`. -/
theorem instIsRiemannianManifoldScaledCircle1 : IsRiemannianManifold (𝓡 1) ScaledCircle1 :=
  inferInstanceAs
    (let _ : MetricSpace ScaledCircle1 :=
      TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) ScaledCircle1
    IsRiemannianManifold (𝓡 1) ScaledCircle1)

scoped[Papers.arxiv_2506_02383] attribute [instance] instIsRiemannianManifoldScaledCircle1

/-- Smooth unit-coordinate rotational vector field on `ScaledCircle1` (Riemannian norm `10`). -/
def scaledCircleRotVecField (p : ScaledCircle1) : TangentSpace (𝓡 1) p :=
  circleRotVecField 1 (TauCeti.WithMetric.toWithMetric circleRoundMetric p.ofWithMetric)

/-- $C^1$ regularity of `scaledCircleRotVecField`. -/
lemma contMDiff_one_scaledCircleRotVecField :
    ContMDiff (𝓡 1) (𝓡 1).tangent 1
      (fun p : ScaledCircle1 ↦
        (⟨p, scaledCircleRotVecField p⟩ : TangentBundle (𝓡 1) ScaledCircle1)) := fun p₀ ↦ by
  let q₀ : RiemannianCircle1 := TauCeti.WithMetric.toWithMetric circleRoundMetric p₀.ofWithMetric
  have hq₀ : ContMDiffAt (𝓡 1) (𝓡 1).tangent 1
      (fun q : RiemannianCircle1 ↦
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) q (circleRotVecField 1 q)) q₀ :=
    contMDiff_one_circleRotVecField 1 q₀
  have hmap : ContMDiffAt (𝓡 1) (𝓡 1) 1
      (fun p : ScaledCircle1 ↦ TauCeti.WithMetric.toWithMetric circleRoundMetric p.ofWithMetric)
      p₀ :=
    (TauCeti.WithMetric.contMDiff_toWithMetric (g := circleRoundMetric) (k := 1)).comp
      (TauCeti.WithMetric.contMDiff_ofWithMetric (g := scaledCircleMetric) (k := 1)) p₀
  have htriv : ContMDiffAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 1
      (fun p : ScaledCircle1 ↦
        (trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) p₀
          ⟨p, scaledCircleRotVecField p⟩).2) p₀ := by
    refine (((contMDiffAt_section_iff q₀).mp hq₀).comp p₀ hmap).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_def]
    rw [TauCeti.WithMetric.trivializationAt_apply_snd p₀ p (scaledCircleRotVecField p),
      TauCeti.WithMetric.trivializationAt_apply_snd q₀
        (TauCeti.WithMetric.toWithMetric circleRoundMetric p.ofWithMetric)]
    rfl
  exact (contMDiffAt_section_iff p₀).mpr htriv

private lemma norm_scaledCircle1_eq_ten_mul (x : ScaledCircle1) (v₁ : TangentSpace (𝓡 1) x)
    (v₂ : TangentSpace (𝓡 1) (TauCeti.WithMetric.toWithMetric circleRoundMetric x.ofWithMetric))
    (hv : mfderiv (𝓡 1) (𝓡 1) TauCeti.WithMetric.ofWithMetric x v₁ =
      mfderiv (𝓡 1) (𝓡 1) TauCeti.WithMetric.ofWithMetric
        (TauCeti.WithMetric.toWithMetric circleRoundMetric x.ofWithMetric) v₂) :
    ‖v₁‖ = 10 * ‖v₂‖ := by
  let q := TauCeti.WithMetric.toWithMetric circleRoundMetric x.ofWithMetric
  let w := mfderiv (𝓡 1) (𝓡 1) TauCeti.WithMetric.ofWithMetric q v₂
  have hL : ‖v₁‖ = Real.sqrt (100 * circleRoundMetric.inner x.ofWithMetric w w) := by
    rw [norm_eq_sqrt_real_inner, TauCeti.WithMetric.inner_def, hv]
    change Real.sqrt (scaledCircleMetric.inner x.ofWithMetric w w) = _
    simp only [scaledCircleMetric, Bundle.ContMDiffRiemannianMetric.rescale_inner]
  have hR : ‖v₂‖ = Real.sqrt (circleRoundMetric.inner x.ofWithMetric w w) := by
    rw [norm_eq_sqrt_real_inner, TauCeti.WithMetric.inner_def]
  rw [hL, hR, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

/-- Pointwise Riemannian norm `‖scaledCircleRotVecField x‖ = 10`. -/
theorem norm_scaledCircleRotVecField (x : ScaledCircle1) :
    ‖scaledCircleRotVecField x‖ = 10 := by
  let q : RiemannianCircle1 := TauCeti.WithMetric.toWithMetric circleRoundMetric x.ofWithMetric
  have hv : mfderiv (𝓡 1) (𝓡 1) TauCeti.WithMetric.ofWithMetric x (scaledCircleRotVecField x) =
      mfderiv (𝓡 1) (𝓡 1) TauCeti.WithMetric.ofWithMetric q (circleRotVecField 1 q) := by
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    rfl
  rw [norm_scaledCircle1_eq_ten_mul x (scaledCircleRotVecField x) (circleRotVecField 1 q) hv,
    norm_circleRotVecField]
  norm_num

private lemma norm_diffeomorphWithMetric_ten_mul (p : RiemannianCircle1)
    (w : TangentSpace (𝓡 1) p) :
    let h := TauCeti.WithMetric.diffeomorphWithMetric circleRoundMetric scaledCircleMetric (∞ : ℕ∞ω)
    ‖mfderiv (𝓡 1) (𝓡 1) h p w‖ = 10 * ‖w‖ := by
  intro h
  have hof_comp : (TauCeti.WithMetric.ofWithMetric (g := scaledCircleMetric)) ∘ h =
      TauCeti.WithMetric.ofWithMetric (g := circleRoundMetric) := funext fun q ↦ by
    simp [h, TauCeti.WithMetric.diffeomorphWithMetric_apply]
  have hmf_comp : mfderiv (𝓡 1) (𝓡 1) TauCeti.WithMetric.ofWithMetric (h p)
      (mfderiv (𝓡 1) (𝓡 1) h p w) =
      mfderiv (𝓡 1) (𝓡 1) TauCeti.WithMetric.ofWithMetric p w := by
    have hmd_h : MDifferentiableAt (𝓡 1) (𝓡 1) h p :=
      (h.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mdifferentiable one_ne_zero p
    have hmd_of : MDifferentiableAt (𝓡 1) (𝓡 1) (TauCeti.WithMetric.ofWithMetric
        (g := scaledCircleMetric)) (h p) :=
      (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (h p)).mdifferentiableAt
    rw [← ContinuousLinearMap.comp_apply, ← mfderiv_comp p hmd_of hmd_h, hof_comp]
    congr 1
  have hL : ‖mfderiv (𝓡 1) (𝓡 1) h p w‖ =
      Real.sqrt (100 * circleRoundMetric.inner p.ofWithMetric
        (mfderiv (𝓡 1) (𝓡 1) TauCeti.WithMetric.ofWithMetric p w)
        (mfderiv (𝓡 1) (𝓡 1) TauCeti.WithMetric.ofWithMetric p w)) := by
    rw [norm_eq_sqrt_real_inner, TauCeti.WithMetric.inner_def, hmf_comp]
    have hof_p : (h p).ofWithMetric = p.ofWithMetric := by
      simp [h, TauCeti.WithMetric.diffeomorphWithMetric_apply]
    change Real.sqrt (scaledCircleMetric.inner (h p).ofWithMetric _ _) = _
    rw [hof_p]
    simp only [scaledCircleMetric, Bundle.ContMDiffRiemannianMetric.rescale_inner]
  have hR : ‖w‖ = Real.sqrt (circleRoundMetric.inner p.ofWithMetric
      (mfderiv (𝓡 1) (𝓡 1) TauCeti.WithMetric.ofWithMetric p w)
      (mfderiv (𝓡 1) (𝓡 1) TauCeti.WithMetric.ofWithMetric p w)) := by
    rw [norm_eq_sqrt_real_inner, TauCeti.WithMetric.inner_def]
  rw [hL, hR, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

private lemma flowOfVecField_scaledCircleRotVecField (t : ℝ) (y : RiemannianCircle1) :
    let h := TauCeti.WithMetric.diffeomorphWithMetric circleRoundMetric scaledCircleMetric (∞ : ℕ∞ω)
    flowOfVecField scaledCircleRotVecField contMDiff_one_scaledCircleRotVecField t (h y) =
      h (flowOfVecField (circleRotVecField 1) (contMDiff_one_circleRotVecField 1) t y) := by
  intro h
  let γ : ℝ → ScaledCircle1 := fun s ↦
    h (flowOfVecField (circleRotVecField 1) (contMDiff_one_circleRotVecField 1) s y)
  have hγ0 : γ 0 = h y := by simp [γ, Flow.map_zero_apply]
  suffices hcurve : IsMIntegralCurve γ scaledCircleRotVecField by
    rw [flowOfVecField_def]
    have hg := TauCeti.globalFlow_eq_of_isMIntegralCurve contMDiff_one_scaledCircleRotVecField
      (TauCeti.isCompleteVectorField_of_compactSpace contMDiff_one_scaledCircleRotVecField)
      hcurve t
    rwa [hγ0] at hg
  intro s
  have hflow := isMIntegralCurve_flowOfVecField (circleRotVecField 1)
    (contMDiff_one_circleRotVecField 1) y s
  have hh := ((h.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mdifferentiable one_ne_zero
    _).hasMFDerivAt.comp s hflow
  refine hh.congr_mfderiv (ContinuousLinearMap.ext fun (a : TangentSpace 𝓘(ℝ, ℝ) s) ↦ ?_)
  let q := flowOfVecField (circleRotVecField 1) (contMDiff_one_circleRotVecField 1) s y
  let r : ℝ := a
  have hvec :
      (circleRotVecField 1 q : EuclideanSpace ℝ (Fin 1)) = scaledCircleRotVecField (γ s) := by
    dsimp only [scaledCircleRotVecField, γ, q]
    have hto : TauCeti.WithMetric.toWithMetric circleRoundMetric (h q).ofWithMetric = q := by
      simp [h, TauCeti.WithMetric.diffeomorphWithMetric_apply]
    rw [hto]
  have hid : mfderiv (𝓡 1) (𝓡 1) h q
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (circleRotVecField 1 q)) a) =
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (circleRotVecField 1 q)) a :
        EuclideanSpace ℝ (Fin 1)) :=
    DFunLike.congr_fun
      (TauCeti.WithMetric.mfderiv_diffeomorphWithMetric scaledCircleMetric (∞ : ℕ∞ω) q)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (circleRotVecField 1 q)) a)
  change mfderiv (𝓡 1) (𝓡 1) h q
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (circleRotVecField 1 q)) a) =
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (scaledCircleRotVecField (γ s))) a
  rw [hid]
  change r • (circleRotVecField 1 q : EuclideanSpace ℝ (Fin 1)) =
    r • (scaledCircleRotVecField (γ s) : EuclideanSpace ℝ (Fin 1))
  rw [hvec]
  rfl

private lemma dist_diffeomorphWithMetric_eq_ten_mul (y₁ y₂ : RiemannianCircle1) :
    let h := TauCeti.WithMetric.diffeomorphWithMetric circleRoundMetric scaledCircleMetric (∞ : ℕ∞ω)
    dist (h y₁) (h y₂) = 10 * dist y₁ y₂ := by
  intro h
  have hpath_fwd : ∀ γ : ℝ → RiemannianCircle1,
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) 1 γ (Icc 0 1) →
      Manifold.pathELength (𝓡 1) (h ∘ γ) 0 1 =
        (10 : ℝ≥0∞) * Manifold.pathELength (𝓡 1) γ 0 1 := fun γ hγ ↦ by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
      Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
      ← MeasureTheory.lintegral_const_mul' (10 : ℝ≥0∞) _ (by simp)]
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) γ τ :=
      ((hγ τ (Ioo_subset_Icc_self hτ)).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
        (Icc_mem_nhds hτ.1 hτ.2)
    have hh_md : MDifferentiableAt (𝓡 1) (𝓡 1) h (γ τ) :=
      (h.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mdifferentiable one_ne_zero _
    rw [mfderiv_comp τ hh_md hγ_md, ContinuousLinearMap.comp_apply, ← ofReal_norm, ← ofReal_norm]
    change ENNReal.ofReal ‖mfderiv (𝓡 1) (𝓡 1) h (γ τ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ τ 1)‖ =
      10 * ENNReal.ofReal ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ τ 1‖
    rw [norm_diffeomorphWithMetric_ten_mul (γ τ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ τ 1),
      ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 10 = (10 : ℝ≥0∞) by norm_num]
  have hle1 : dist (h y₁) (h y₂) ≤ 10 * dist y₁ y₂ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt
      (𝓡 1) (lt_add_of_pos_right (dist y₁ y₂) (div_pos hε (by norm_num : (0 : ℝ) < 10)))
    have hγh : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) 1 (h ∘ γ) (Icc 0 1) := fun t ht ↦
      ((h.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) (γ t)).contMDiffWithinAt.comp t
        (hγ t ht) (mapsTo_univ _ _)
    have hfin : Manifold.pathELength (𝓡 1) (h ∘ γ) 0 1 ≠ ⊤ := by
      rw [hpath_fwd γ hγ]
      exact ENNReal.mul_ne_top (by simp) (hlen.trans_le le_top).ne
    have hdist_c := TauCeti.IsRiemannianManifold.dist_le_toReal_pathELength (𝓡 1) hγh
      (congrArg h hγ0) (congrArg h hγ1) zero_le_one hfin
    rw [hpath_fwd γ hγ, ENNReal.toReal_mul] at hdist_c
    have hlen_real : (Manifold.pathELength (𝓡 1) γ 0 1).toReal ≤ dist y₁ y₂ + ε / 10 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hlen.le
    calc dist (h y₁) (h y₂) ≤ 10 * (Manifold.pathELength (𝓡 1) γ 0 1).toReal := by
          simpa using hdist_c
      _ ≤ 10 * (dist y₁ y₂ + ε / 10) := by gcongr
      _ = 10 * dist y₁ y₂ + ε := by ring
  have hle2 : 10 * dist y₁ y₂ ≤ dist (h y₁) (h y₂) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨γ', hγ'0, hγ'1, hγ', hlen'⟩ :=
      TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt (𝓡 1)
        (lt_add_of_pos_right (dist (h y₁) (h y₂)) hε)
    let γ : ℝ → RiemannianCircle1 := h.symm ∘ γ'
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) 1 γ (Icc 0 1) := fun t ht ↦
      ((h.symm.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
        (γ' t)).contMDiffWithinAt.comp t (hγ' t ht) (mapsTo_univ _ _)
    have hhγ : h ∘ γ = γ' := funext fun t ↦ h.apply_symm_apply (γ' t)
    have hlen_eq := hpath_fwd γ hγ
    rw [hhγ] at hlen_eq
    have hγ_fin : Manifold.pathELength (𝓡 1) γ 0 1 ≠ ⊤ := fun htop ↦ by
      rw [htop, ENNReal.mul_top (by norm_num)] at hlen_eq
      exact (hlen'.trans_le le_top).ne hlen_eq
    have hdist_c := TauCeti.IsRiemannianManifold.dist_le_toReal_pathELength (𝓡 1) hγ
      (by simp [γ, hγ'0] : γ 0 = y₁) (by simp [γ, hγ'1] : γ 1 = y₂) zero_le_one hγ_fin
    have hlen'_real : (Manifold.pathELength (𝓡 1) γ' 0 1).toReal ≤ dist (h y₁) (h y₂) + ε :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hlen'.le
    have hlen_real : (10 : ℝ) * (Manifold.pathELength (𝓡 1) γ 0 1).toReal =
        (Manifold.pathELength (𝓡 1) γ' 0 1).toReal := by
      have := congrArg ENNReal.toReal hlen_eq
      simpa [ENNReal.toReal_mul] using this.symm
    nlinarith
  exact le_antisymm hle1 hle2

/-- Refutes the global inequality `R^*(t, ε, X) ≤ R^*(t, δ, Y)` at line 1081: `circleRotVecField 1`
and `scaledCircleRotVecField` are rescaled topologically conjugate via `h`, satisfy line 1077 at
`(ε = 2, δ = 2)`, yet `rescaledSpanMincard Y φ_Y 0 2 = 0 < 1 ≤ rescaledSpanMincard X φ_X 0 2`. -/
theorem scaledCircle_line1081_counterexample :
    let h := (TauCeti.WithMetric.diffeomorphWithMetric circleRoundMetric scaledCircleMetric
      (∞ : ℕ∞ω)).toEquiv
    let Y := circleRotVecField 1
    let hY := contMDiff_one_circleRotVecField 1
    let X := scaledCircleRotVecField
    let hX := contMDiff_one_scaledCircleRotVecField
    IsRescaledConj Y hY X hX h ∧
      (∀ y y' : RiemannianCircle1, dist y y' ≤ 2 * ‖Y y‖ → dist (h y) (h y') ≤ 2 * ‖X (h y)‖) ∧
      ¬ (rescaledSpanMincard X (flowOfVecField X hX) 0 2 ≤
        rescaledSpanMincard Y (flowOfVecField Y hY) 0 2) := by
  intro h Y hY X hX
  have hnormY : ∀ y : RiemannianCircle1, ‖Y y‖ = 1 := fun y ↦ by simp [Y, norm_circleRotVecField]
  have hnormX : ∀ x : ScaledCircle1, ‖X x‖ = 10 := norm_scaledCircleRotVecField
  have hdist_h : ∀ y₁ y₂ : RiemannianCircle1, dist (h y₁) (h y₂) = 10 * dist y₁ y₂ :=
    dist_diffeomorphWithMetric_eq_ten_mul
  have hconj : IsRescaledConj Y hY X hX h := by
    rw [isRescaledConj_iff, isRescaledHomeomorph_iff, isRescaledContinuous_iff,
      isRescaledContinuous_iff]
    refine ⟨⟨fun ε hε ↦ ⟨ε, hε, fun y y' hy ↦ ?_⟩, fun ε hε ↦ ⟨ε, hε, fun x x' hx ↦ ?_⟩⟩,
      flowOfVecField_scaledCircleRotVecField⟩
    · rw [hnormY] at hy
      rw [hdist_h, hnormX]
      nlinarith
    · have hx' := hx
      rw [← h.apply_symm_apply x, ← h.apply_symm_apply x', hdist_h, hnormX] at hx'
      rw [hnormY]
      nlinarith
  have h1077 : ∀ y y' : RiemannianCircle1,
      dist y y' ≤ 2 * ‖Y y‖ → dist (h y) (h y') ≤ 2 * ‖X (h y)‖ := fun y y' hy ↦ by
    rw [hnormY] at hy
    rw [hdist_h, hnormX]
    nlinarith
  have hY0 : rescaledSpanMincard Y (flowOfVecField Y hY) 0 2 = 0 := by
    refine le_antisymm (rescaledSpanMincard_le_card (F := ∅) ?_) bot_le
    rw [isRescaledSpanning_iff]
    refine ⟨by simp, fun y hy ↦ ?_⟩
    rw [mem_levelSet_iff, hnormY y] at hy; norm_num at hy
  have hX1 : 1 ≤ rescaledSpanMincard X (flowOfVecField X hX) 0 2 := by
    rw [rescaledSpanMincard_def]
    refine le_iInf₂ fun F hF ↦ ?_
    rw [isRescaledSpanning_iff] at hF
    let x₀ : ScaledCircle1 := TauCeti.WithMetric.toWithMetric scaledCircleMetric 1
    have hx₀_lvl : x₀ ∈ levelSet X 2 := by rw [mem_levelSet_iff, hnormX x₀]; norm_num
    obtain ⟨z, hzF, _⟩ := Set.mem_iUnion₂.mp (hF.2 hx₀_lvl)
    exact_mod_cast Finset.card_pos.mpr ⟨z, hzF⟩
  refine ⟨hconj, h1077, fun hle ↦ ?_⟩
  rw [hY0] at hle
  have h1 : (1 : ℕ∞) ≤ 0 := hX1.trans hle
  exact absurd (by exact_mod_cast h1 : 1 ≤ 0) (by norm_num)

end Erratum4

/-! ### 5. Erratum 5 (Lines 1130–1136): Truncation to `⌊t / α⌋` in Item (6) -/

section Erratum5

/-- Line-1130 counterexample: for `circleRotVecField (8 * π / 7)` (primitive period `7/4`),
`α = 1`, `t = 7/4`, `v(t) = 1 > 0 = ∑_{n=1}^{⌊t/α⌋} v_{α/2}(nα)`. -/
theorem periodicOrbitCount_truncation_counterexample :
    let vel : ℝ := 8 * Real.pi / 7
    let _hv : 0 < vel := by positivity
    let φ := flowOfVecField (circleRotVecField vel) (contMDiff_one_circleRotVecField vel)
    let t : ℝ := 7 / 4
    let α : ℝ := 1
    periodicOrbitCount φ t = 1 ∧
      (∑ n ∈ Finset.Icc 1 ⌊t / α⌋₊,
        periodicOrbitCountBetween φ ((n : ℝ) * α) (α / 2)) = 0 := by
  intro vel hv φ t α
  have hper : 2 * Real.pi / vel = 7 / 4 := by dsimp [vel]; field_simp [Real.pi_ne_zero]; ring
  have hfl : ⌊t / α⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by norm_num [t, α])]
    norm_num [t, α]
  refine ⟨?_, ?_⟩
  · rw [periodicOrbitCount_circleRotVecField hv, hper]; norm_num [t]
  · rw [hfl, Finset.Icc_self, Finset.sum_singleton, periodicOrbitCountBetween_circleRotVecField hv,
      hper]
    norm_num [α]

/-- Line-1136 counterexample: for `circleRotVecField (8 * π / 3)` (primitive period `3/4`),
`α = 1`, `t = 3/4`, `δ = 1`, `v(t) = 1` whereas `(t / α) * S^*(t, α, M_1) ≤ 3/4 < 1`. -/
theorem periodicOrbitCount_time_div_alpha_counterexample :
    let vel : ℝ := 8 * Real.pi / 3
    let _hv : 0 < vel := by positivity
    let X := circleRotVecField vel
    let hX := contMDiff_one_circleRotVecField vel
    let φ := flowOfVecField X hX
    let t : ℝ := 3 / 4
    let α : ℝ := 1
    periodicOrbitCount φ t = 1 ∧
      rescaledSepMaxcardOn X φ t α (levelSet X 1) ≤ 1 ∧
      (t / α) * ((rescaledSepMaxcardOn X φ t α (levelSet X 1)).toNat : ℝ) <
        ((periodicOrbitCount φ t).toNat : ℝ) := by
  intro vel hv X hX φ t α
  have hper : 2 * Real.pi / vel = 3 / 4 := by dsimp [vel]; field_simp [Real.pi_ne_zero]; ring
  have hv1 : periodicOrbitCount φ t = 1 := by
    rw [periodicOrbitCount_circleRotVecField hv, hper]; norm_num [t]
  have hS1 : rescaledSepMaxcardOn X φ t α (levelSet X 1) ≤ 1 := by
    rw [rescaledSepMaxcardOn_def]
    refine iSup₂_le fun E hE ↦ ?_
    rw [isRescaledSepOn_iff_pairwise (by norm_num [α])] at hE
    suffices hle : E.card ≤ 1 by exact_mod_cast hle
    refine Finset.card_le_one.mpr fun p hp q hq ↦ ?_
    by_contra hpq
    have hsep := hE.2 hp hq hpq
    have hreg : p ∈ regSet X := by
      rw [regSet_eq_compl_singSet, singSet_circleRotVecField hv.ne']; simp
    have hbd : rescaledBowenDist X φ t p q < α := by
      refine (rescaledBowenDist_lt_iff hX hreg).mpr fun s _ ↦ ?_
      rw [norm_circleRotVecField, abs_of_pos hv]
      calc dist (φ s p) (φ s q) ≤ Real.pi := dist_riemannianCircle1_le_pi _ _
        _ < α * vel := by
          dsimp [α, vel]; nlinarith [Real.pi_pos]
    exact not_lt_of_ge hsep hbd
  refine ⟨hv1, hS1, ?_⟩
  rw [hv1, ENat.toNat_one, Nat.cast_one]
  have hto : (rescaledSepMaxcardOn X φ t α (levelSet X 1)).toNat ≤ 1 := by
    cases h : rescaledSepMaxcardOn X φ t α (levelSet X 1) with
    | top => rw [h] at hS1; exact absurd hS1 (not_le_of_gt (by simp))
    | coe n => rw [h] at hS1; simpa using hS1
  have : ((rescaledSepMaxcardOn X φ t α (levelSet X 1)).toNat : ℝ) ≤ 1 := by exact_mod_cast hto
  nlinarith [show t / α = 3 / 4 by norm_num [t, α]]

end Erratum5

/-! ### 6. Erratum 6 (Lines 1203 & 1207): Derivative Monotonicity Gap in Example `eno` -/

section Erratum6

/-- `deriv sphereProfile0 0 = 0`, proved solely via `sphereProfile0_eq_piecewise`. -/
lemma hasDerivAt_sphereProfile0_zero : HasDerivAt sphereProfile0 0 0 := by
  have hev : sphereProfile0 =ᶠ[𝓝 (0 : ℝ)]
      fun z ↦ (1 - z ^ 2) * Real.exp (-1 / (1 - z ^ 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)] with z hz
    simp only [sphereProfile0_eq_piecewise, abs_lt.mpr hz, ↓reduceIte]
  have hg : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) 0 0 :=
    ((hasDerivAt_pow 2 (0 : ℝ)).const_sub (1 : ℝ)).congr_deriv (by norm_num)
  have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-1 / (1 - z ^ 2))) 0 0 := by
    have hdiv : HasDerivAt (fun z : ℝ ↦ -1 / (1 - z ^ 2)) 0 0 := by
      have hconst := (hasDerivAt_const (0 : ℝ) (-1 : ℝ)).div hg (by norm_num : (1 : ℝ) - 0 ^ 2 ≠ 0)
      exact hconst.congr_deriv (by norm_num)
    simpa using hdiv.exp
  have hprod : HasDerivAt (fun z : ℝ ↦ (1 - z ^ 2) * Real.exp (-1 / (1 - z ^ 2))) 0 0 :=
    (hg.mul hexp).congr_deriv (by simp)
  exact hprod.congr_of_eventuallyEq hev

/-- General refutation of lines 1203 and 1207 (`\eqref{weissman}`): for every $C^1$ perturbation
`ρ` agreeing with `sphereProfile0` on `[0, ∞)` and having a zero `a < 0` with `0 < deriv ρ a`,
continuity of `deriv ρ` at `0` (`deriv ρ 0 = 0`) makes `[deriv ρ a, deriv ρ (-δ)]` empty and
`deriv ρ a * (a ^ 2 - 1) < deriv ρ (-δ) * ((-δ) ^ 2 - 1)` for all small `δ > 0`. -/
theorem not_deriv_mono_on_Icc_of_eqOn_sphereProfile0 {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ)
    {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 0) (hda : 0 < deriv ρ a)
    (heq : Set.EqOn ρ sphereProfile0 (Set.Ici 0)) :
    deriv ρ 0 = 0 ∧ ∃ δ₀ ∈ Set.Ioo (0 : ℝ) (-a), ∀ δ ∈ Set.Ioo 0 δ₀,
      a < -δ ∧ Set.Icc (deriv ρ a) (deriv ρ (-δ)) = ∅ ∧
      deriv ρ a * (a ^ 2 - 1) < deriv ρ (-δ) * ((-δ) ^ 2 - 1) := by
  have hd0 : deriv ρ 0 = 0 := by
    have hdr := (hρ.differentiable one_ne_zero 0).hasDerivAt.hasDerivWithinAt (s := Set.Ici (0 : ℝ))
    have hdr0 := (hasDerivAt_sphereProfile0_zero.hasDerivWithinAt (s := Set.Ici (0 : ℝ))).congr
      (fun x hx ↦ heq hx) (heq le_rfl)
    have hu : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 :=
      uniqueDiffOn_Ici 0 0 le_rfl
    exact (hdr.derivWithin hu).symm.trans (hdr0.derivWithin hu)
  have hcont : ContinuousAt (deriv ρ) 0 := (hρ.continuous_deriv le_rfl).continuousAt
  have h1a2 : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  set η : ℝ := min (deriv ρ a / 2) (deriv ρ a * (1 - a ^ 2) / 2)
  have hη : 0 < η := lt_min (half_pos hda) (by positivity)
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont η hη
  have hneg_a : 0 < -a := neg_pos.mpr ha.2
  refine ⟨hd0, min r (-a / 2), ⟨lt_min hr_pos (half_pos hneg_a),
    (min_le_right _ _).trans_lt (half_lt_self hneg_a)⟩, fun δ hδ ↦ ?_⟩
  have hδr : δ < r := hδ.2.trans_le (min_le_left _ _)
  have hδa : a < -δ :=
    by linarith [hδ.2.trans_le ((min_le_right _ _).trans (half_le_self hneg_a.le))]
  have hball : |deriv ρ (-δ)| < η := by
    have hdist : dist (-δ) 0 < r := by
      simpa only [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ.1] using hδr
    simpa only [Real.dist_eq, sub_zero, hd0] using hr hdist
  have hdb : deriv ρ (-δ) < deriv ρ a := by
    linarith [(abs_lt.mp hball).2, min_le_left (deriv ρ a / 2) (deriv ρ a * (1 - a ^ 2) / 2)]
  have hweiss : deriv ρ a * (a ^ 2 - 1) < deriv ρ (-δ) * ((-δ) ^ 2 - 1) := by
    have habs_d : |deriv ρ (-δ)| < deriv ρ a * (1 - a ^ 2) / 2 :=
      hball.trans_le (min_le_right _ _)
    have hδ1 : (-δ) ^ 2 < 1 := by nlinarith [ha.1, hδa, hδ.1]
    have hneg_lt : deriv ρ (-δ) * ((-δ) ^ 2 - 1) > -(deriv ρ a * (1 - a ^ 2) / 2) := by
      have hsq : 0 ≤ (-δ) ^ 2 := sq_nonneg (-δ)
      have hpos1 : 0 < 1 - (-δ) ^ 2 := by linarith
      have h1 : |deriv ρ (-δ) * (1 - (-δ) ^ 2)| ≤ |deriv ρ (-δ)| := by
        rw [abs_mul, abs_of_pos hpos1]
        exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
      have h2 := (abs_lt.mp (h1.trans_lt habs_d)).2
      rw [show deriv ρ (-δ) * ((-δ) ^ 2 - 1) = -(deriv ρ (-δ) * (1 - (-δ) ^ 2)) by ring]
      linarith
    have hprod_pos : 0 < deriv ρ a * (1 - a ^ 2) := mul_pos hda h1a2
    rw [show deriv ρ a * (a ^ 2 - 1) = -(deriv ρ a * (1 - a ^ 2)) by ring]
    linarith
  refine ⟨hδa, Set.Icc_eq_empty_of_lt hdb, hweiss⟩

/-- Explicit $C^\infty$ profile inhabiting all conditions of Example `eno` (lines 1173–1200)
while witnessing the line 1203/1207 derivative-monotonicity erratum. -/
def enoConcreteProfile (z : ℝ) : ℝ :=
  let χ := Real.smoothTransition (-4 * z)
  (1 - χ) * sphereProfile0 z + χ * ((z + 1) * (z + 3 / 4) * (z + 1 / 2) * (1 - z))

/-- `enoConcreteProfile` is $C^\infty$, agrees with `sphereProfile0` on `[0, ∞)`, vanishes at
`{-1, -3/4, -1/2, 1}`, is positive on `(-1/2, 1)`, has positive derivative at `-1/2`, and
violates lines 1203 and 1207 for all sufficiently small `δ > 0`. -/
theorem example_eno_concrete_profile_erratum :
    ContDiff ℝ ∞ enoConcreteProfile ∧
      Set.EqOn enoConcreteProfile sphereProfile0 (Set.Ici 0) ∧
      (∀ z ∈ ({-1, -3 / 4, -1 / 2, 1} : Set ℝ), enoConcreteProfile z = 0) ∧
      (∀ z ∈ Set.Ioo (-1 / 2 : ℝ) 1, 0 < enoConcreteProfile z) ∧
      0 < deriv enoConcreteProfile (-1 / 2) ∧
      (deriv enoConcreteProfile 0 = 0 ∧ ∃ δ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ δ ∈ Set.Ioo 0 δ₀,
        (-1 / 2 : ℝ) < -δ ∧ Set.Icc (deriv enoConcreteProfile (-1 / 2))
          (deriv enoConcreteProfile (-δ)) = ∅ ∧
        deriv enoConcreteProfile (-1 / 2) * ((-1 / 2 : ℝ) ^ 2 - 1) <
          deriv enoConcreteProfile (-δ) * ((-δ) ^ 2 - 1)) := by
  have hs : ContDiff ℝ ∞ enoConcreteProfile :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_id))).mul contDiff_sphereProfile0).add
      ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
        ((((contDiff_id.add contDiff_const).mul (contDiff_id.add contDiff_const)).mul
          (contDiff_id.add contDiff_const)).mul (contDiff_const.sub contDiff_id)))
  have heq : Set.EqOn enoConcreteProfile sphereProfile0 (Set.Ici 0) := fun z hz ↦ by
    have h0 : Real.smoothTransition (-4 * z) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [Set.mem_Ici.mp hz])
    dsimp only [enoConcreteProfile]
    rw [h0]
    ring
  have hzeros : ∀ z ∈ ({-1, -3 / 4, -1 / 2, 1} : Set ℝ), enoConcreteProfile z = 0 := by
    rintro z (rfl | rfl | rfl | rfl)
    · have h1 : Real.smoothTransition (-4 * (-1 : ℝ)) = 1 :=
        Real.smoothTransition.one_of_one_le (by norm_num)
      dsimp only [enoConcreteProfile]; rw [h1]; norm_num
    · have h1 : Real.smoothTransition (-4 * (-3 / 4 : ℝ)) = 1 :=
        Real.smoothTransition.one_of_one_le (by norm_num)
      dsimp only [enoConcreteProfile]; rw [h1]; norm_num
    · have h1 : Real.smoothTransition (-4 * (-1 / 2 : ℝ)) = 1 :=
        Real.smoothTransition.one_of_one_le (by norm_num)
      dsimp only [enoConcreteProfile]; rw [h1]; norm_num
    · have h0 : Real.smoothTransition (-4 * (1 : ℝ)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by norm_num)
      dsimp only [enoConcreteProfile]
      rw [h0, sphereProfile0_eq_piecewise]
      norm_num
  have hpos : ∀ z ∈ Set.Ioo (-1 / 2 : ℝ) 1, 0 < enoConcreteProfile z := fun z hz ↦ by
    have hpoly : 0 < (z + 1) * (z + 3 / 4) * (z + 1 / 2) * (1 - z) := by
      have h1 : 0 < z + 1 := by linarith [hz.1]
      have h2 : 0 < z + 3 / 4 := by linarith [hz.1]
      have h3 : 0 < z + 1 / 2 := by linarith [hz.1]
      have h4 : 0 < 1 - z := by linarith [hz.2]
      positivity
    rcases le_or_gt 0 z with hz0 | hz0
    · rw [heq hz0, sphereProfile0_eq_piecewise]
      simp only [abs_lt.mpr ⟨by linarith, hz.2⟩, ↓reduceIte]
      exact mul_pos (by nlinarith [hz0, hz.2]) (Real.exp_pos _)
    · have hsp : 0 < sphereProfile0 z := by
        rw [sphereProfile0_eq_piecewise]
        simp only [abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩, ↓reduceIte]
        exact mul_pos (by nlinarith [hz.1, hz.2]) (Real.exp_pos _)
      have hχ0 := Real.smoothTransition.nonneg (-4 * z)
      have hχ1 := Real.smoothTransition.le_one (-4 * z)
      rcases eq_or_lt_of_le hχ1 with hχeq | hχlt
      · dsimp only [enoConcreteProfile]; rw [hχeq]; simpa using hpoly
      · have : 0 < (1 - Real.smoothTransition (-4 * z)) * sphereProfile0 z :=
          mul_pos (sub_pos.mpr hχlt) hsp
        have : 0 ≤ Real.smoothTransition (-4 * z) *
            ((z + 1) * (z + 3 / 4) * (z + 1 / 2) * (1 - z)) :=
          mul_nonneg hχ0 hpoly.le
        dsimp only [enoConcreteProfile]; linarith
  have hd_pos : 0 < deriv enoConcreteProfile (-1 / 2) := by
    have hev : enoConcreteProfile =ᶠ[𝓝 (-1 / 2 : ℝ)]
        fun z ↦ (z + 1) * (z + 3 / 4) * (z + 1 / 2) * (1 - z) := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (by norm_num : (-1 / 2 : ℝ) ∈ Set.Ioo (-1) (-1 / 4))] with z hz
      have h1 : Real.smoothTransition (-4 * z) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith [hz.2])
      dsimp only [enoConcreteProfile]; rw [h1]; ring
    have hd_poly : HasDerivAt (fun z : ℝ ↦ (z + 1) * (z + 3 / 4) * (z + 1 / 2) * (1 - z))
        (3 / 16) (-1 / 2) := by
      have h_eq : (fun z : ℝ ↦ (z + 1) * (z + 3 / 4) * (z + 1 / 2) * (1 - z)) =
          fun z ↦ ((z + 1) * (z + 3 / 4) * (1 - z)) * (z + 1 / 2) := funext fun z ↦ by ring
      rw [h_eq]
      have hd1 : DifferentiableAt ℝ (fun z : ℝ ↦ (z + 1) * (z + 3 / 4) * (1 - z)) (-1 / 2) :=
        (((differentiableAt_id.add_const _).mul (differentiableAt_id.add_const _)).mul
          ((differentiableAt_const _).sub differentiableAt_id))
      have hd2 : HasDerivAt (fun z : ℝ ↦ z + (1 / 2 : ℝ)) 1 (-1 / 2) :=
        (hasDerivAt_id _).add_const _
      refine (hd1.hasDerivAt.mul hd2).congr_deriv ?_
      norm_num
    rw [(hd_poly.congr_of_eventuallyEq hev).deriv]
    norm_num
  have hmain := not_deriv_mono_on_Icc_of_eqOn_sphereProfile0 (hs.of_le (by simp))
    (by norm_num : (-1 / 2 : ℝ) ∈ Set.Ioo (-1) 0) hd_pos heq
  rw [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num] at hmain
  exact ⟨hs, heq, hzeros, hpos, hd_pos, hmain⟩

end Erratum6

end

end Papers.arxiv_2506_02383
