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

public import Papers.arxiv_2506_02383.TopologicalEntropyProps
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Separation.Regular
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorField.Immersion
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Smooth Approximation on the Two-Sphere by Vector Fields with Positive Rescaled Entropy

Formalizes Example `\label{eno}` (Section 4, lines 1153–1274) of E. Rego, C. Rojas, and X. Wen,
*Rescaled topological entropy* (`arXiv:2506.02383v1`): the $C^\infty$ meridian vector field `X^0`
with profile `ρ_0(z) = (1 - z^2) e^{-1/(1 - z^2)}` on `RiemannianSphere2` lies in the closure in
`crSectionTopology ∞` of smooth vector fields with `0 < rescaledTopEntropy` (using continuity of
`ρ'` at `a` and Jordan's inequality at lines 1202–1217). -/

public section

namespace Papers.arxiv_2506_02383

open Bundle Filter Function Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology TauCeti.ManifoldWeakWhitney
noncomputable section

/-! ### 1. Round Riemannian Two-Sphere `RiemannianSphere2` -/

/-- Ambient Euclidean 3-space `ℝ³`. -/
abbrev Euclidean3 : Type := EuclideanSpace ℝ (Fin 3)
/-- Unit 2-sphere `S² ⊆ ℝ³`. -/
abbrev UnitSphere2 : Type := Metric.sphere (0 : Euclidean3) 1
/-- Dimension fact `finrank ℝ ℝ³ = 2 + 1` for the unit 2-sphere. -/
theorem euclidean3FinrankFact : Fact (Module.finrank ℝ Euclidean3 = 2 + 1) := ⟨by simp⟩
attribute [local instance] euclidean3FinrankFact
/-- Analytic round Riemannian metric on `UnitSphere2`. -/
def sphere2RoundMetric : ContMDiffRiemannianMetric (𝓡 2) ω (EuclideanSpace ℝ (Fin 2))
    (fun x : UnitSphere2 ↦ TangentSpace (𝓡 2) x) :=
  TauCeti.sphereRoundMetric (E := Euclidean3) (n := 2)
/-- The closed round Riemannian two-sphere `S²` (`TauCeti.WithMetric sphere2RoundMetric`). -/
abbrev RiemannianSphere2 : Type := TauCeti.WithMetric sphere2RoundMetric
/-- Space of smooth (`C^∞`) vector field sections on `RiemannianSphere2`. -/
abbrev Sphere2SmoothSection : Type :=
  Cₛ^∞⟮𝓡 2; EuclideanSpace ℝ (Fin 2), fun p : RiemannianSphere2 ↦ TangentSpace (𝓡 2) p⟯
private abbrev zCoord (p : RiemannianSphere2) : ℝ := (p.ofWithMetric : Euclidean3) 2
/-- Connectedness of `RiemannianSphere2`. -/
theorem instConnectedSpaceRiemannianSphere2 : ConnectedSpace RiemannianSphere2 := by
  have hrank : 1 < Module.rank ℝ Euclidean3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]; norm_num
  let _ : ConnectedSpace UnitSphere2 :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hrank (0 : Euclidean3) zero_le_one)
  exact (Homeomorph.connectedSpace_iff (TauCeti.WithMetric.homeomorph sphere2RoundMetric)).mpr ‹_›
scoped[Papers.arxiv_2506_02383] attribute [instance] instConnectedSpaceRiemannianSphere2
/-- Regular Hausdorff separation of `RiemannianSphere2` inherited from `UnitSphere2`. -/
theorem t3Space_riemannianSphere2 : T3Space RiemannianSphere2 :=
  (TauCeti.WithMetric.homeomorph sphere2RoundMetric).symm.t3Space
attribute [local instance] t3Space_riemannianSphere2 in
/-- Intrinsic Riemannian metric-space structure on `RiemannianSphere2`. -/
@[instance_reducible, expose]
def instMetricSpaceRiemannianSphere2 : MetricSpace RiemannianSphere2 :=
  TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) RiemannianSphere2
scoped[Papers.arxiv_2506_02383] attribute [instance] instMetricSpaceRiemannianSphere2
attribute [local instance] t3Space_riemannianSphere2 in
/-- `RiemannianSphere2` satisfies `IsRiemannianManifold` for its round Riemannian distance. -/
theorem instIsRiemannianManifoldRiemannianSphere2 : IsRiemannianManifold (𝓡 2) RiemannianSphere2 :=
  inferInstanceAs (let _ : MetricSpace RiemannianSphere2 :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) RiemannianSphere2
    IsRiemannianManifold (𝓡 2) RiemannianSphere2)
scoped[Papers.arxiv_2506_02383] attribute [instance] instIsRiemannianManifoldRiemannianSphere2
private lemma sphere2_coord_sq_sum (p : UnitSphere2) :
    (p : Euclidean3) 0 ^ 2 + (p : Euclidean3) 1 ^ 2 + (p : Euclidean3) 2 ^ 2 = 1 := by
  have h : ‖(p : Euclidean3)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere p, one_pow]
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h; exact h
private lemma sphere2_third_sq_le_one (p : UnitSphere2) : (p : Euclidean3) 2 ^ 2 ≤ 1 := by
  nlinarith [sphere2_coord_sq_sum p, sq_nonneg ((p : Euclidean3) 0), sq_nonneg ((p : Euclidean3) 1)]
private lemma norm_sub_le_dist_sphere2 (p q : RiemannianSphere2) :
    ‖(p.ofWithMetric : Euclidean3) - (q.ofWithMetric : Euclidean3)‖ ≤ dist p q := by
  let f := ((↑) : UnitSphere2 → Euclidean3) ∘
    TauCeti.WithMetric.ofWithMetric (g := sphere2RoundMetric)
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, Euclidean3) 1 f :=
    (contMDiff_coe_sphere (E := Euclidean3) (n := 2) (m := 1)).comp
      (TauCeti.WithMetric.contMDiff_ofWithMetric (g := sphere2RoundMetric))
  have hbound (x : RiemannianSphere2) (v : TangentSpace (𝓡 2) x) :
      ‖mvfderiv (𝓡 2) f x v‖ₑ ≤ (1 : ℝ≥0) * ‖v‖ₑ := by
    let w := mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric x v
    rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm,
      TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply, norm_eq_sqrt_real_inner (x := v),
      TauCeti.WithMetric.inner_def]
    change ENNReal.ofReal ‖mvfderiv (𝓡 2) ((↑) : UnitSphere2 → Euclidean3) x.ofWithMetric w‖ ≤
      ENNReal.ofReal (Real.sqrt ((TauCeti.sphereRoundMetric (n := 2)).inner x.ofWithMetric w w))
    rw [TauCeti.sphereRoundMetric_inner, ← norm_eq_sqrt_real_inner]
  have hed := TauCeti.Manifold.edist_le_mul_riemannianEDist hf one_ne_zero hbound p q
  rw [ENNReal.coe_one, one_mul, ← IsRiemannianManifold.out (I := 𝓡 2) p q, edist_dist, edist_dist,
    dist_eq_norm] at hed; exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hed

/-! ### 2. Meridian Direction and Smooth Profile Vector Fields on `S²` -/

/-- Ambient meridian direction `(x z, y z, -(x^2 + y^2))` in `ℝ³`. -/
def sphereMeridianDir (w : Euclidean3) : Euclidean3 :=
  (w 0 * w 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    (w 1 * w 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
    (-(w 0 ^ 2 + w 1 ^ 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
private lemma sphereMeridianDir_apply_zero (w : Euclidean3) :
    sphereMeridianDir w 0 = w 0 * w 2 := by simp [sphereMeridianDir]
private lemma sphereMeridianDir_apply_one (w : Euclidean3) :
    sphereMeridianDir w 1 = w 1 * w 2 := by simp [sphereMeridianDir]
private lemma sphereMeridianDir_apply_two (w : Euclidean3) :
    sphereMeridianDir w 2 = -(w 0 ^ 2 + w 1 ^ 2) := by simp [sphereMeridianDir]
private lemma contDiff_sphereMeridianDir : ContDiff ℝ ∞ sphereMeridianDir := by
  have c (i : Fin 3) := (EuclideanSpace.proj i : Euclidean3 →L[ℝ] ℝ).contDiff (n := ∞)
  exact ((((c 0).mul (c 2)).smul contDiff_const).add (((c 1).mul (c 2)).smul contDiff_const)).add
    ((((c 0).pow 2).add ((c 1).pow 2)).neg.smul contDiff_const)
private lemma sphereMeridianDir_mem_orthogonal (w : Euclidean3) :
    sphereMeridianDir w ∈ (ℝ ∙ w)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, sphereMeridianDir_apply_zero,
    sphereMeridianDir_apply_one, sphereMeridianDir_apply_two]; ring
private lemma norm_sphereMeridianDir_sphere (p : UnitSphere2) :
    ‖sphereMeridianDir (p : Euclidean3)‖ = Real.sqrt (1 - (p : Euclidean3) 2 ^ 2) := by
  have hsq : ‖sphereMeridianDir (p : Euclidean3)‖ ^ 2 = 1 - (p : Euclidean3) 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, sphereMeridianDir_apply_zero, sphereMeridianDir_apply_one,
      sphereMeridianDir_apply_two]; nlinarith [sphere2_coord_sq_sum p]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
private lemma hasLeftInverse_mfderiv_coe_sphere2 (p : UnitSphere2) :
    (mfderiv (𝓡 2) 𝓘(ℝ, Euclidean3) ((↑) : UnitSphere2 → Euclidean3) p).HasLeftInverse := by
  let e_symm := (TauCeti.sphereTangentEquiv (E := Euclidean3) (n := 2) p).symm.toLinearIsometry
  refine ⟨e_symm.toContinuousLinearMap ∘L ((ℝ ∙ (p : Euclidean3))ᗮ).orthogonalProjectionOnto,
    fun v ↦ ?_⟩
  have h1 : ((ℝ ∙ (p : Euclidean3))ᗮ).orthogonalProjectionOnto
      (mfderiv (𝓡 2) 𝓘(ℝ, Euclidean3) ((↑) : UnitSphere2 → Euclidean3) p v : Euclidean3) =
      TauCeti.sphereTangentEquiv (E := Euclidean3) (n := 2) p v := by
    rw [← TauCeti.coe_sphereTangentEquiv_apply (E := Euclidean3) (n := 2) p v,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact (congrArg (TauCeti.sphereTangentEquiv (E := Euclidean3) (n := 2) p).symm h1).trans
    (LinearIsometryEquiv.symm_apply_apply _ v)
private def sphereRawUnitMeridian (p : UnitSphere2) : TangentSpace (𝓡 2) p :=
  (TauCeti.sphereTangentEquiv (E := Euclidean3) (n := 2) p).symm
    ⟨sphereMeridianDir (p : Euclidean3), sphereMeridianDir_mem_orthogonal (p : Euclidean3)⟩
private lemma mfderiv_coe_sphereRawUnitMeridian (p : UnitSphere2) :
    mfderiv (𝓡 2) 𝓘(ℝ, Euclidean3) ((↑) : UnitSphere2 → Euclidean3) p (sphereRawUnitMeridian p) =
      sphereMeridianDir (p : Euclidean3) := by
  have h := TauCeti.coe_sphereTangentEquiv_apply (n := 2) p (sphereRawUnitMeridian p)
  dsimp only [sphereRawUnitMeridian] at h; rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm
private def sphereUnitMeridianSection : Sphere2SmoothSection where
  toFun p := sphereRawUnitMeridian p.ofWithMetric
  contMDiff_toFun p₀ := by
    have hlift := (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_sphereMeridianDir).comp
      (contMDiff_coe_sphere (E := Euclidean3) (n := 2) (m := (∞ : ℕ∞ω)))
    have hraw : ContMDiffAt (𝓡 2) (𝓡 2).tangent (∞ : ℕ∞ω) (fun q : UnitSphere2 ↦
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) q (sphereRawUnitMeridian q)) p₀.ofWithMetric :=
      (contMDiff_coe_sphere (E := Euclidean3) (n := 2) (m := ω)
        p₀.ofWithMetric).vectorField_of_mfderiv (by simp)
        (hasLeftInverse_mfderiv_coe_sphere2 p₀.ofWithMetric)
        ((hlift p₀.ofWithMetric).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
          dsimp only [Function.comp_def]; rw [mfderiv_coe_sphereRawUnitMeridian]))
    exact (contMDiffAt_section_iff p₀).mpr
      ((((contMDiffAt_section_iff p₀.ofWithMetric).mp hraw).comp p₀
        (TauCeti.WithMetric.contMDiff_ofWithMetric (g := sphere2RoundMetric)
          p₀)).congr_of_eventuallyEq (Eventually.of_forall fun p ↦
            TauCeti.WithMetric.trivializationAt_apply_snd p₀ p _))
/-- Smooth vector field section on `RiemannianSphere2` lifting `ρ(z) • (x z, y z, -(x^2 + y^2))`. -/
def sphereProfileSection (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) : Sphere2SmoothSection where
  toFun p := ρ (zCoord p) • sphereUnitMeridianSection p
  contMDiff_toFun := by
    have hz := (EuclideanSpace.proj (2 : Fin 3) : Euclidean3 →L[ℝ] ℝ).contDiff.contMDiff.comp
      ((contMDiff_coe_sphere (E := Euclidean3) (n := 2) (m := (∞ : ℕ∞ω))).comp
        (TauCeti.WithMetric.contMDiff_ofWithMetric (g := sphere2RoundMetric)))
    exact (hρ.contMDiff.comp hz).smul_section sphereUnitMeridianSection.contMDiff
private lemma mfderiv_coe_sphereProfileSection (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (p : RiemannianSphere2) :
    mvfderiv (𝓡 2) (((↑) : UnitSphere2 → Euclidean3) ∘ TauCeti.WithMetric.ofWithMetric) p
        (sphereProfileSection ρ hρ p) =
      ρ (zCoord p) • sphereMeridianDir (p.ofWithMetric : Euclidean3) := by
  rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  exact (map_smul _ (ρ (zCoord p)) (sphereRawUnitMeridian p.ofWithMetric)).trans
    (by rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_coe_sphereRawUnitMeridian])
private lemma norm_sphereProfileSection (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (p : RiemannianSphere2) :
    ‖sphereProfileSection ρ hρ p‖ = |ρ (zCoord p)| * Real.sqrt (1 - zCoord p ^ 2) := by
  let v := mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric p (sphereProfileSection ρ hρ p)
  have hv_eq : mvfderiv (𝓡 2) ((↑) : UnitSphere2 → Euclidean3) p.ofWithMetric v =
      ρ (zCoord p) • sphereMeridianDir (p.ofWithMetric : Euclidean3) := by
    rw [← TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]
    exact mfderiv_coe_sphereProfileSection ρ hρ p
  rw [norm_eq_sqrt_real_inner, TauCeti.WithMetric.inner_def]
  change Real.sqrt ((TauCeti.sphereRoundMetric (n := 2)).inner p.ofWithMetric v v) = _
  rw [TauCeti.sphereRoundMetric_inner, ← norm_eq_sqrt_real_inner, hv_eq, norm_smul,
    Real.norm_eq_abs, norm_sphereMeridianDir_sphere]

/-! ### 3. Base Profile `ρ_0` (`X^0`) and Perturbed Family `ρ_ε` (`X^ε`) -/

/-- Flat $C^\infty$ profile `ρ_0(z) = (1 - z^2) expNegInvGlue(1 - z^2)` of Example `eno`. -/
def sphereProfile0 (z : ℝ) : ℝ := (1 - z ^ 2) * expNegInvGlue (1 - z ^ 2)
/-- Piecewise characterization of `sphereProfile0` matching lines 1175–1180 of the source. -/
lemma sphereProfile0_eq_piecewise (z : ℝ) :
    sphereProfile0 z = if |z| < 1 then (1 - z ^ 2) * Real.exp (-1 / (1 - z ^ 2)) else 0 := by
  have hiff : 0 < 1 - z ^ 2 ↔ |z| < 1 := by rw [sub_pos, sq_lt_one_iff_abs_lt_one]
  by_cases hz : |z| < 1
  · simp [sphereProfile0, expNegInvGlue, not_le.mpr (hiff.mpr hz), hz, neg_div, one_div]
  · simp [sphereProfile0, expNegInvGlue.zero_of_nonpos (not_lt.mp (hz ∘ hiff.mp)), hz]
/-- $C^\infty$ smoothness of `sphereProfile0`. -/
lemma contDiff_sphereProfile0 : ContDiff ℝ ∞ sphereProfile0 :=
  (contDiff_const.sub (contDiff_id.pow 2)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))
/-- The base smooth vector field section `X^0` on `RiemannianSphere2` in Example `eno`. -/
def sphereBaseSection : Sphere2SmoothSection :=
  sphereProfileSection sphereProfile0 contDiff_sphereProfile0
/-- Underlying vector field function of `sphereBaseSection`. -/
def sphereBaseVecField (p : RiemannianSphere2) : TangentSpace (𝓡 2) p := sphereBaseSection p
/-- Definitional unfolding of `sphereBaseVecField`. -/
lemma sphereBaseVecField_def (p : RiemannianSphere2) :
    sphereBaseVecField p = sphereBaseSection p := by unfold sphereBaseVecField; rfl
private def sphereSouthCutoff (z : ℝ) : ℝ := Real.smoothTransition (-2 * z)
private def sphereHalfGlue (z : ℝ) : ℝ := expNegInvGlue (2 * (1 - z ^ 2))
private lemma contDiff_sphereSouthCutoff : ContDiff ℝ ∞ sphereSouthCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
private lemma contDiff_sphereHalfGlue : ContDiff ℝ ∞ sphereHalfGlue :=
  expNegInvGlue.contDiff.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))
private lemma expNegInvGlue_eq_sphereHalfGlue_sq (z : ℝ) :
    expNegInvGlue (1 - z ^ 2) = sphereHalfGlue z ^ 2 := by
  rcases le_or_gt (1 - z ^ 2) 0 with hle | hgt
  · simp [sphereHalfGlue, expNegInvGlue.zero_of_nonpos hle,
      expNegInvGlue.zero_of_nonpos (by linarith : 2 * (1 - z ^ 2) ≤ 0)]
  · simp only [expNegInvGlue, sphereHalfGlue, not_le.mpr hgt,
      not_le.mpr (mul_pos two_pos hgt), ↓reduceIte, ← Real.exp_nat_mul]; congr 1; field_simp; ring
/-- Smooth perturbation `ρ_ε` of `sphereProfile0` with two extra zeros in `(-1, -1/2)`. -/
def spherePerturbedProfile (ε z : ℝ) : ℝ :=
  sphereProfile0 z + sphereSouthCutoff z * (1 - z ^ 2) * (-3 * ε * sphereHalfGlue z + 2 * ε ^ 2)
private lemma contDiff_uncurry_spherePerturbedProfile :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ spherePerturbedProfile p.1 p.2) :=
  (contDiff_sphereProfile0.comp contDiff_snd).add <|
    ((contDiff_sphereSouthCutoff.comp contDiff_snd).mul
      (contDiff_const.sub (contDiff_snd.pow 2))).mul
      (((contDiff_const.mul contDiff_fst).mul (contDiff_sphereHalfGlue.comp contDiff_snd)).add
        (contDiff_const.mul (contDiff_fst.pow 2)))
/-- $C^\infty$ smoothness of `spherePerturbedProfile ε`. -/
lemma contDiff_spherePerturbedProfile (ε : ℝ) : ContDiff ℝ ∞ (spherePerturbedProfile ε) :=
  contDiff_uncurry_spherePerturbedProfile.comp (contDiff_const.prodMk contDiff_id)
/-- Bundled $C^\infty$ vector field `X^ε` on `RiemannianSphere2`. -/
def spherePerturbedSection (ε : ℝ) : Sphere2SmoothSection :=
  sphereProfileSection (spherePerturbedProfile ε) (contDiff_spherePerturbedProfile ε)
@[simp] lemma spherePerturbedSection_zero : spherePerturbedSection 0 = sphereBaseSection := by
  ext p; change spherePerturbedProfile 0 (zCoord p) • sphereUnitMeridianSection p =
    sphereProfile0 (zCoord p) • sphereUnitMeridianSection p; simp [spherePerturbedProfile]
/-- Continuity of `ε ↦ spherePerturbedSection ε` into `crSectionTopology ∞`. -/
theorem continuous_spherePerturbedSection : Continuous spherePerturbedSection := by
  rw [continuous_induced_rng]; refine ContMDiff.continuous_manifoldWeakWhitney (I' := 𝓘(ℝ, ℝ)) ?_
  have hz : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) (∞ : ℕ∞ω)
      (fun q : ℝ × RiemannianSphere2 ↦ zCoord q.2) :=
    ((EuclideanSpace.proj (2 : Fin 3) : Euclidean3 →L[ℝ] ℝ).contDiff.contMDiff.comp
      ((contMDiff_coe_sphere (E := Euclidean3) (n := 2) (m := (∞ : ℕ∞ω))).comp
        (TauCeti.WithMetric.contMDiff_ofWithMetric (g := sphere2RoundMetric)))).comp contMDiff_snd
  have hε : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) (∞ : ℕ∞ω)
      (fun q : ℝ × RiemannianSphere2 ↦ q.1) := contMDiff_fst
  exact (contDiff_uncurry_spherePerturbedProfile.contMDiff.comp
    (hε.prodMk_space hz)).smul_totalSpace (sphereUnitMeridianSection.contMDiff.comp contMDiff_snd)

/-! ### 4. Zeros, Sign Structure, and Derivative of `spherePerturbedProfile` -/

private def sphereZeroAt (c : ℝ) : ℝ := -Real.sqrt (1 - (-2 * Real.log c)⁻¹)
/-- Lower southern-hemisphere zero `b_ε = -√(1 - (-2 log ε)⁻¹)` of `spherePerturbedProfile ε`. -/
def sphereZeroB (ε : ℝ) : ℝ := sphereZeroAt ε
/-- Upper southern-hemisphere zero `a_ε = -√(1 - (-2 log (2 ε))⁻¹)` of `spherePerturbedProfile`. -/
def sphereZeroA (ε : ℝ) : ℝ := sphereZeroAt (2 * ε)
private lemma root_aux_props {c : ℝ} (hc0 : 0 < c) (hc_lt : c < Real.exp (-2)) :
    -1 < sphereZeroAt c ∧ sphereZeroAt c < -1 / 2 ∧
      1 - sphereZeroAt c ^ 2 = (-2 * Real.log c)⁻¹ ∧ sphereHalfGlue (sphereZeroAt c) = c := by
  have hlog : Real.log c < -2 := (Real.log_lt_iff_lt_exp hc0).mpr hc_lt
  have hinv_pos : 0 < (-2 * Real.log c)⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt : (-2 * Real.log c)⁻¹ < 1 / 4 := by
    rw [inv_lt_comm₀ (by linarith) (by positivity)]; linarith
  have hsqrt1 : Real.sqrt (1 - (-2 * Real.log c)⁻¹) < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  have hsqrt2 : 1 / 2 < Real.sqrt (1 - (-2 * Real.log c)⁻¹) := by
    rw [Real.lt_sqrt (by positivity)]; linarith
  have hz_sq : 1 - sphereZeroAt c ^ 2 = (-2 * Real.log c)⁻¹ := by
    dsimp only [sphereZeroAt]; rw [neg_sq, Real.sq_sqrt (by linarith)]; ring
  refine ⟨by dsimp [sphereZeroAt]; linarith, by dsimp [sphereZeroAt]; linarith, hz_sq, ?_⟩
  simp only [sphereHalfGlue, hz_sq, expNegInvGlue,
    not_le.mpr (mul_pos two_pos hinv_pos), ↓reduceIte]
  have hne : Real.log c ≠ 0 := by linarith
  rw [show -(2 * (-2 * Real.log c)⁻¹)⁻¹ = Real.log c by field_simp [hne], Real.exp_log hc0]
private lemma spherePerturbedProfile_eq_factored_of_le_neg_half (ε : ℝ) {z : ℝ} (hz : z ≤ -1 / 2) :
    spherePerturbedProfile ε z =
      (1 - z ^ 2) * (sphereHalfGlue z - ε) * (sphereHalfGlue z - 2 * ε) := by
  rw [spherePerturbedProfile, sphereProfile0, expNegInvGlue_eq_sphereHalfGlue_sq,
    show sphereSouthCutoff z = 1 from Real.smoothTransition.one_of_one_le (by linarith)]; ring
private lemma sphereZeroB_lt_sphereZeroA {ε : ℝ} (hε0 : 0 < ε) (hε : ε < Real.exp (-2) / 3) :
    -1 < sphereZeroB ε ∧ sphereZeroB ε < sphereZeroA ε ∧ sphereZeroA ε < -1 / 2 := by
  have hb := root_aux_props hε0 (by linarith [Real.exp_pos (-2)])
  have ha := root_aux_props (by positivity : 0 < 2 * ε) (by linarith [Real.exp_pos (-2)])
  have hlog2 : Real.log (2 * ε) < -2 :=
    (Real.log_lt_iff_lt_exp (by positivity)).mpr (by linarith [Real.exp_pos (-2)])
  have hinv_lt : (-2 * Real.log ε)⁻¹ < (-2 * Real.log (2 * ε))⁻¹ :=
    inv_strictAnti₀ (by linarith) (by linarith [Real.log_lt_log hε0 (show ε < 2 * ε by linarith)])
  have hlt1 : (-2 * Real.log (2 * ε))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hsqrt_gt := Real.sqrt_lt_sqrt (by linarith) (sub_lt_sub_left hinv_lt 1)
  refine ⟨hb.1, ?_, ha.2.1⟩; dsimp only [sphereZeroB, sphereZeroA, sphereZeroAt]; linarith
private lemma spherePerturbedProfile_pos_of_mem_Ioo_zeroA_one {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < Real.exp (-2) / 3) {z : ℝ} (hz : z ∈ Ioo (sphereZeroA ε) 1) :
    0 < spherePerturbedProfile ε z := by
  have ha_props := root_aux_props (by positivity : 0 < 2 * ε) (by linarith [Real.exp_pos (-2)])
  have ha_gt : -1 < sphereZeroA ε := ha_props.1; have ha_lt : sphereZeroA ε < -1 / 2 := ha_props.2.1
  have h1z2 : 0 < 1 - z ^ 2 := by nlinarith [lt_trans ha_gt hz.1, hz.2]
  rcases le_or_gt z (-1 / 2) with hz_le | hz_gt
  · rw [spherePerturbedProfile_eq_factored_of_le_neg_half ε hz_le]
    have h2_lt : 2 * (1 - sphereZeroA ε ^ 2) < 2 * (1 - z ^ 2) := by nlinarith [hz.1, hz_le]
    have ha_pos : 0 < 2 * (1 - sphereZeroA ε ^ 2) := by nlinarith
    have hw_gt : 2 * ε < sphereHalfGlue z := by
      rw [← ha_props.2.2.2]; change sphereHalfGlue (sphereZeroA ε) < sphereHalfGlue z
      simp only [sphereHalfGlue, expNegInvGlue, not_le.mpr ha_pos,
        not_le.mpr (ha_pos.trans h2_lt), ↓reduceIte, Real.exp_lt_exp, neg_lt_neg_iff]
      exact inv_strictAnti₀ ha_pos h2_lt
    exact mul_pos (mul_pos h1z2 (by linarith)) (by linarith)
  · rcases le_or_gt 0 z with hz0 | hz_neg
    · rw [spherePerturbedProfile,
        show sphereSouthCutoff z = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),
        zero_mul, zero_mul, add_zero, sphereProfile0]
      exact mul_pos h1z2 (expNegInvGlue.pos_of_pos h1z2)
    · have hw_gt : Real.exp (-2) < sphereHalfGlue z := by
        simp only [sphereHalfGlue, expNegInvGlue, not_le.mpr (mul_pos two_pos h1z2), ↓reduceIte,
          Real.exp_lt_exp]
        have hinv : (2 * (1 - z ^ 2))⁻¹ < 2 := by
          rw [inv_lt_comm₀ (by nlinarith) two_pos]; nlinarith
        linarith
      have hχ1 : sphereSouthCutoff z ≤ 1 := Real.smoothTransition.le_one _
      rw [spherePerturbedProfile, sphereProfile0, expNegInvGlue_eq_sphereHalfGlue_sq]
      set w := sphereHalfGlue z; set χ := sphereSouthCutoff z
      have h1 : 0 < (w - ε) * (w - 2 * ε) := by nlinarith
      have h2 : 0 ≤ (1 - χ) * (3 * ε * w - 2 * ε ^ 2) := mul_nonneg (by linarith) (by nlinarith)
      rw [show (1 - z ^ 2) * w ^ 2 + χ * (1 - z ^ 2) * (-3 * ε * w + 2 * ε ^ 2) =
        (1 - z ^ 2) * ((w - ε) * (w - 2 * ε) + (1 - χ) * (3 * ε * w - 2 * ε ^ 2)) by ring]
      exact mul_pos h1z2 (by linarith)
private lemma spherePerturbedProfile_eq_zero_iff_on_Icc {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < Real.exp (-2) / 3) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    spherePerturbedProfile ε z = 0 ↔ z = -1 ∨ z = sphereZeroB ε ∨ z = sphereZeroA ε ∨ z = 1 := by
  have hba := sphereZeroB_lt_sphereZeroA hε0 hε
  have hb_props := root_aux_props hε0 (by linarith [Real.exp_pos (-2)])
  have ha_props := root_aux_props (by positivity : 0 < 2 * ε) (by linarith [Real.exp_pos (-2)])
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le hz.1 with rfl | hz_gt; · exact Or.inl rfl
    rcases eq_or_lt_of_le hz.2 with rfl | hz_lt; · exact Or.inr (Or.inr (Or.inr rfl))
    rcases lt_or_ge (sphereZeroA ε) z with hza | hza
    · exact absurd h0 (spherePerturbedProfile_pos_of_mem_Ioo_zeroA_one hε0 hε ⟨hza, hz_lt⟩).ne'
    rw [spherePerturbedProfile_eq_factored_of_le_neg_half ε (hza.trans hba.2.2.le),
      mul_eq_zero, mul_eq_zero] at h0
    have hw_inj : ∀ {c z_c : ℝ}, -1 < z_c → z_c < 0 → sphereHalfGlue z_c = c →
        sphereHalfGlue z = c → z = z_c := fun {c z_c} hzc1 hzc0 hwc hwz ↦ by
      have hz_half : z ≤ -1 / 2 := hza.trans hba.2.2.le
      have heq_exp : Real.exp (-(2 * (1 - z ^ 2))⁻¹) = Real.exp (-(2 * (1 - z_c ^ 2))⁻¹) := by
        simpa only [sphereHalfGlue, expNegInvGlue, not_le.mpr (show 0 < 2 * (1 - z ^ 2)
          by nlinarith), not_le.mpr (show 0 < 2 * (1 - z_c ^ 2) by nlinarith), ↓reduceIte]
          using hwz.trans hwc.symm
      have heq_inv := inv_injective (neg_inj.mp (Real.exp_injective heq_exp))
      nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp (show z ^ 2 = z_c ^ 2 by linarith)]
    rcases h0 with (hbad | hw1) | hw2
    · exact absurd hbad (by nlinarith [hza.trans hba.2.2.le])
    · exact Or.inr (Or.inl (hw_inj hba.1 (by linarith) hb_props.2.2.2 (sub_eq_zero.mp hw1)))
    · exact Or.inr (Or.inr (Or.inl (hw_inj (by linarith) (by linarith) ha_props.2.2.2
        (sub_eq_zero.mp hw2))))
  · rintro (rfl | rfl | rfl | rfl)
    · simp [spherePerturbedProfile, sphereProfile0]
    · rw [spherePerturbedProfile_eq_factored_of_le_neg_half ε (hba.2.1.le.trans hba.2.2.le),
        sphereZeroB, hb_props.2.2.2, sub_self, mul_zero, zero_mul]
    · rw [spherePerturbedProfile_eq_factored_of_le_neg_half ε hba.2.2.le,
        sphereZeroA, ha_props.2.2.2, sub_self, mul_zero]
    · simp [spherePerturbedProfile, sphereProfile0]
/-- Explicit characterization of `singSet (spherePerturbedSection ε)` matching line 1194 of the
source: `{z = ±1} ∪ {z = sphereZeroB ε} ∪ {z = sphereZeroA ε}`. -/
theorem singSet_spherePerturbedSection {ε : ℝ} (hε0 : 0 < ε) (hε : ε < Real.exp (-2) / 3) :
    singSet (spherePerturbedSection ε) = {p : RiemannianSphere2 |
      (p.ofWithMetric : Euclidean3) 2 = -1 ∨ (p.ofWithMetric : Euclidean3) 2 = sphereZeroB ε ∨
      (p.ofWithMetric : Euclidean3) 2 = sphereZeroA ε ∨ (p.ofWithMetric : Euclidean3) 2 = 1} := by
  ext p; set z := zCoord p
  have hz_Icc : z ∈ Icc (-1 : ℝ) 1 := abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr
    (by nlinarith [sphere2_third_sq_le_one p.ofWithMetric]))
  rw [mem_singSet_iff, ← norm_eq_zero, spherePerturbedSection,
    norm_sphereProfileSection (spherePerturbedProfile ε) (contDiff_spherePerturbedProfile ε) p,
    mul_eq_zero, abs_eq_zero,
    Real.sqrt_eq_zero (by linarith [sphere2_third_sq_le_one p.ofWithMetric]), Set.mem_ofPred_eq]
  refine ⟨?_, fun hor ↦ Or.inl ((spherePerturbedProfile_eq_zero_iff_on_Icc hε0 hε hz_Icc).mpr hor)⟩
  rintro (hρ0 | h1z2); · exact (spherePerturbedProfile_eq_zero_iff_on_Icc hε0 hε hz_Icc).mp hρ0
  exact (sq_eq_one_iff.mp (by linarith : z ^ 2 = 1)).elim (Or.inr ∘ Or.inr ∘ Or.inr) Or.inl
private lemma deriv_spherePerturbedProfile_zeroA_pos {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < Real.exp (-2) / 3) :
    0 < deriv (spherePerturbedProfile ε) (sphereZeroA ε) := by
  set a := sphereZeroA ε
  have ha_props := root_aux_props (by positivity : 0 < 2 * ε) (by linarith [Real.exp_pos (-2)])
  have ha1 : -1 < a := ha_props.1; have ha2 : a < -1 / 2 := ha_props.2.1
  have h1a2 : 0 < 1 - a ^ 2 := by nlinarith
  have hwa : sphereHalfGlue a = 2 * ε := ha_props.2.2.2
  have hw_deriv : HasDerivAt sphereHalfGlue (2 * ε * (-a / (1 - a ^ 2) ^ 2)) a := by
    have hnhds : ∀ᶠ z in 𝓝 a, sphereHalfGlue z = Real.exp (-(2 * (1 - z ^ 2))⁻¹) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ha1, ha2⟩] with z hz
      simp [sphereHalfGlue, expNegInvGlue,
        not_le.mpr (show 0 < 2 * (1 - z ^ 2) by nlinarith [hz.1, hz.2])]
    have hg : HasDerivAt (fun z : ℝ ↦ 2 * (1 - z ^ 2)) (-4 * a) a :=
      (((hasDerivAt_pow 2 a).const_sub 1).const_mul 2).congr_deriv (by ring)
    have hinv : HasDerivAt (fun z : ℝ ↦ -(2 * (1 - z ^ 2))⁻¹) (-a / (1 - a ^ 2) ^ 2) a :=
      (hg.inv (by positivity)).neg.congr_deriv (by field_simp [h1a2.ne']; ring)
    have hexpa : Real.exp (-(2 * (1 - a ^ 2))⁻¹) = 2 * ε := by
      simpa [sphereHalfGlue, expNegInvGlue, not_le.mpr (mul_pos two_pos h1a2)] using hwa
    exact (hinv.exp.congr_of_eventuallyEq hnhds).congr_deriv (by rw [hexpa])
  have hev_prof : spherePerturbedProfile ε =ᶠ[𝓝 a]
      fun z ↦ ((1 - z ^ 2) * (sphereHalfGlue z - ε)) * (sphereHalfGlue z - 2 * ε) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ha1, ha2⟩] with z hz
      using spherePerturbedProfile_eq_factored_of_le_neg_half ε hz.2.le
  have hd_left : DifferentiableAt ℝ (fun z ↦ (1 - z ^ 2) * (sphereHalfGlue z - ε)) a :=
    ((differentiableAt_const _).sub (differentiableAt_id.pow 2)).mul
      (hw_deriv.differentiableAt.sub (differentiableAt_const _))
  have hd_prof : HasDerivAt (spherePerturbedProfile ε)
      (ε * (1 - a ^ 2) * (2 * ε * (-a / (1 - a ^ 2) ^ 2))) a :=
    ((hd_left.hasDerivAt.mul (hw_deriv.sub_const (2 * ε))).congr_of_eventuallyEq
      hev_prof).congr_deriv (by rw [hwa]; ring)
  rw [hd_prof.deriv]; have : 0 < -a := by linarith
  positivity

/-! ### 5. Horizontal Rotational Symmetry and Flow Monotonicity on `S²` -/

private def horizRot (θ : ℝ) : Euclidean3 →L[ℝ] Euclidean3 :=
  let p (i : Fin 3) : Euclidean3 →L[ℝ] ℝ := EuclideanSpace.proj i
  let e (i : Fin 3) : Euclidean3 := EuclideanSpace.single i 1
  (Real.cos θ • p 0 - Real.sin θ • p 1).smulRight (e 0) +
    (Real.sin θ • p 0 + Real.cos θ • p 1).smulRight (e 1) + (p 2).smulRight (e 2)
private lemma horizRot_apply_zero (θ : ℝ) (w : Euclidean3) :
    horizRot θ w 0 = Real.cos θ * w 0 - Real.sin θ * w 1 := by simp [horizRot]
private lemma horizRot_apply_one (θ : ℝ) (w : Euclidean3) :
    horizRot θ w 1 = Real.sin θ * w 0 + Real.cos θ * w 1 := by simp [horizRot]
private lemma horizRot_apply_two (θ : ℝ) (w : Euclidean3) :
    horizRot θ w 2 = w 2 := by simp [horizRot]
private lemma norm_horizRot (θ : ℝ) (w : Euclidean3) : ‖horizRot θ w‖ = ‖w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
    horizRot_apply_zero, horizRot_apply_one, horizRot_apply_two]
  rw [show (Real.cos θ * w 0 - Real.sin θ * w 1) ^ 2 + (Real.sin θ * w 0 + Real.cos θ * w 1) ^ 2 =
    (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (w 0 ^ 2 + w 1 ^ 2) by ring, Real.cos_sq_add_sin_sq,
    one_mul]
private lemma sphereMeridianDir_horizRot (θ : ℝ) (w : Euclidean3) :
    sphereMeridianDir (horizRot θ w) = horizRot θ (sphereMeridianDir w) := by
  ext i; fin_cases i
  · simp [horizRot_apply_zero, horizRot_apply_two,
      sphereMeridianDir_apply_zero, sphereMeridianDir_apply_one]; ring
  · simp [horizRot_apply_one, horizRot_apply_two,
      sphereMeridianDir_apply_zero, sphereMeridianDir_apply_one]; ring
  · simp only [Fin.reduceFinMk, horizRot_apply_zero, horizRot_apply_one, horizRot_apply_two,
      sphereMeridianDir_apply_two]
    rw [show (Real.cos θ * w 0 - Real.sin θ * w 1) ^ 2 +
        (Real.sin θ * w 0 + Real.cos θ * w 1) ^ 2 =
      (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (w 0 ^ 2 + w 1 ^ 2) by ring, Real.cos_sq_add_sin_sq,
      one_mul]
private def horizRotSphere2 (θ : ℝ) (p : RiemannianSphere2) : RiemannianSphere2 :=
  TauCeti.WithMetric.toWithMetric sphere2RoundMetric ⟨horizRot θ (p.ofWithMetric : Euclidean3),
    by rw [mem_sphere_zero_iff_norm, norm_horizRot, norm_eq_of_mem_sphere]⟩
private lemma contMDiff_horizRotSphere2 (θ : ℝ) :
    ContMDiff (𝓡 2) (𝓡 2) (∞ : ℕ∞ω) (horizRotSphere2 θ) := by
  refine (TauCeti.WithMetric.contMDiff_toWithMetric (g := sphere2RoundMetric)).comp
    ((((horizRot θ).contDiff.contMDiff.comp
      (contMDiff_coe_sphere (E := Euclidean3) (n := 2) (m := (∞ : ℕ∞ω)))).codRestrict_sphere
        (E := Euclidean3) (n := 2) fun x ↦ ?_).comp
          (TauCeti.WithMetric.contMDiff_ofWithMetric (g := sphere2RoundMetric)))
  simp [norm_horizRot, norm_eq_of_mem_sphere]
private lemma hasDerivAt_coe_flow_sphereProfileSection (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hv : ContMDiff (𝓡 2) (𝓡 2).tangent 1
      (fun x ↦ (⟨x, sphereProfileSection ρ hρ x⟩ : TangentBundle (𝓡 2) RiemannianSphere2)))
    (p : RiemannianSphere2) (t : ℝ) : let φ := flowOfVecField (sphereProfileSection ρ hρ) hv
    HasDerivAt (fun s : ℝ ↦ ((φ s p).ofWithMetric : Euclidean3))
      (ρ (zCoord (φ t p)) • sphereMeridianDir ((φ t p).ofWithMetric : Euclidean3)) t := by
  intro φ; have hf_cm := (contMDiff_coe_sphere (E := Euclidean3) (n := 2) (m := 1)).comp
    (TauCeti.WithMetric.contMDiff_ofWithMetric (g := sphere2RoundMetric))
  have hcomp := TauCeti.Manifold.hasDerivAt_comp_curve
    ((hf_cm (φ t p)).mdifferentiableAt one_ne_zero)
    (isMIntegralCurve_flowOfVecField (sphereProfileSection ρ hρ) hv p t)
  rwa [mfderiv_coe_sphereProfileSection ρ hρ (φ t p)] at hcomp
private lemma flowOfVecField_horizRotSphere2 (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hv : ContMDiff (𝓡 2) (𝓡 2).tangent 1
      (fun x ↦ (⟨x, sphereProfileSection ρ hρ x⟩ : TangentBundle (𝓡 2) RiemannianSphere2)))
    (θ : ℝ) (p : RiemannianSphere2) (t : ℝ) :
    flowOfVecField (sphereProfileSection ρ hρ) hv t (horizRotSphere2 θ p) =
      horizRotSphere2 θ (flowOfVecField (sphereProfileSection ρ hρ) hv t p) := by
  let φ := flowOfVecField (sphereProfileSection ρ hρ) hv
  let γ : ℝ → RiemannianSphere2 := horizRotSphere2 θ ∘ fun s ↦ φ s p
  have hγ0 : γ 0 = horizRotSphere2 θ p := by simp [γ, Flow.map_zero_apply]
  suffices hcurve : IsMIntegralCurve γ (sphereProfileSection ρ hρ) by
    conv_lhs => rw [flowOfVecField_def]
    rw [← hγ0]; exact TauCeti.globalFlow_eq_of_isMIntegralCurve hv
      (TauCeti.isCompleteVectorField_of_compactSpace hv) hcurve t
  intro s; have hvel := TauCeti.Manifold.hasMFDerivAt_curveVelocity
    ((((contMDiff_horizRotSphere2 θ).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      (φ s p)).mdifferentiableAt one_ne_zero).comp s
        (isMIntegralCurve_flowOfVecField (sphereProfileSection ρ hρ) hv p s).mdifferentiableAt)
  let f := ((↑) : UnitSphere2 → Euclidean3) ∘
    TauCeti.WithMetric.ofWithMetric (g := sphere2RoundMetric)
  have hf_cm := (contMDiff_coe_sphere (E := Euclidean3) (n := 2) (m := 1)).comp
    (TauCeti.WithMetric.contMDiff_ofWithMetric (g := sphere2RoundMetric))
  have hd_amb : HasDerivAt (f ∘ γ)
      (mvfderiv (𝓡 2) f (γ s) (sphereProfileSection ρ hρ (γ s))) s := by
    refine ((horizRot θ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_coe_flow_sphereProfileSection ρ hρ hv p s)).congr_deriv ?_
    rw [mfderiv_coe_sphereProfileSection, map_smul, ← sphereMeridianDir_horizRot]
    dsimp only [γ, φ, Function.comp_apply, horizRotSphere2, zCoord]
    rw [TauCeti.WithMetric.ofWithMetric_toWithMetric, horizRot_apply_two]
  have heq := (TauCeti.Manifold.hasDerivAt_comp_curve
    ((hf_cm (γ s)).mdifferentiableAt one_ne_zero) hvel).unique hd_amb
  simp only [f, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at heq
  rwa [injective_mvfderiv_subtypeVal_sphere (E := Euclidean3) (n := 2) (γ s).ofWithMetric heq]
    at hvel

/-! ### 6. Positive Rescaled Topological Entropy of `spherePerturbedSection` and Example `eno` -/

private def sphereParallelBasePt (z₀ : ℝ) (hz₀ : z₀ ^ 2 ≤ 1) : RiemannianSphere2 :=
  let v : Euclidean3 := WithLp.toLp 2 ![Real.sqrt (1 - z₀ ^ 2), 0, z₀]
  TauCeti.WithMetric.toWithMetric sphere2RoundMetric ⟨v, by
    rw [mem_sphere_zero_iff_norm]; have hsq : ‖v‖ ^ 2 = 1 := by
      suffices Real.sqrt (1 - z₀ ^ 2) ^ 2 + z₀ ^ 2 = 1 by
        simpa [v, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] using this
      rw [Real.sq_sqrt (by linarith)]; ring
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg v])⟩
private lemma dyadic_trig_chord_bound {n : ℕ} {i j : Fin (2 ^ n)} (hij : i ≠ j) :
    let θ₁ := 2 * Real.pi * (i.1 : ℝ) / (2 : ℝ) ^ n; let θ₂ := 2 * Real.pi * (j.1 : ℝ) / (2 : ℝ) ^ n
    ((4 : ℝ) / (2 : ℝ) ^ n) ^ 2 ≤
      (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 := by
  wlog hlt : i.1 < j.1 generalizing i j
  · have h := this hij.symm (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Fin.val_ne_of_ne hij.symm))
    dsimp only at h ⊢; linarith
  dsimp only; let k : ℕ := j.1 - i.1; let m : ℕ := min k (2 ^ n - k)
  have hk_lt : k < 2 ^ n := lt_of_le_of_lt (Nat.sub_le j.1 i.1) j.2
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast le_min (Nat.sub_pos_of_lt hlt) (Nat.le_sub_of_add_le (by omega))
  have hm_le : 2 * (m : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (show 2 * m ≤ 2 ^ n by omega)
  set θ₁ := 2 * Real.pi * (i.1 : ℝ) / (2 : ℝ) ^ n; set θ₂ := 2 * Real.pi * (j.1 : ℝ) / (2 : ℝ) ^ n
  have hdiff : θ₂ - θ₁ = 2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ n := by
    dsimp [θ₁, θ₂, k]; rw [← sub_div, ← mul_sub, Nat.cast_sub hlt.le]
  have hrot_id : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 =
      (2 * |Real.sin ((θ₂ - θ₁) / 2)|) ^ 2 := by
    have hc := Real.cos_two_mul' ((θ₂ - θ₁) / 2)
    rw [show 2 * ((θ₂ - θ₁) / 2) = θ₂ - θ₁ by ring] at hc; rw [mul_pow, sq_abs]
    linarith [Real.sin_sq_add_cos_sq ((θ₂ - θ₁) / 2), Real.cos_sub θ₂ θ₁,
      Real.cos_sq_add_sin_sq θ₁, Real.cos_sq_add_sin_sq θ₂, Real.cos_sq_add_sin_sq (θ₂ - θ₁)]
  rw [hrot_id]; set u : ℝ := Real.pi * (m : ℝ) / (2 : ℝ) ^ n; have hu0 : 0 ≤ u := by positivity
  have hupi : u ≤ Real.pi / 2 := by
    dsimp [u]; rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
  have hsin_nn := abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos]))
  have hsin_eq : |Real.sin ((θ₂ - θ₁) / 2)| = Real.sin u := by
    rw [show (θ₂ - θ₁) / 2 = Real.pi * (k : ℝ) / (2 : ℝ) ^ n by rw [hdiff]; ring]
    rcases le_total k (2 ^ n - k) with hkle | hkle
    · rwa [← show m = k from min_eq_left hkle]
    · rw [show Real.pi * (k : ℝ) / (2 : ℝ) ^ n = Real.pi - u by
        dsimp [u, m]; rw [min_eq_right hkle, Nat.cast_sub hk_lt.le, Nat.cast_pow, Nat.cast_ofNat]
        field_simp; ring, Real.sin_pi_sub]; exact hsin_nn
  rw [hsin_eq]; refine pow_le_pow_left₀ (by positivity) ?_ 2
  calc (4 : ℝ) / (2 : ℝ) ^ n ≤ 4 * (m : ℝ) / (2 : ℝ) ^ n := by gcongr; linarith
    _ = 2 * (2 / Real.pi * u) := by dsimp [u]; field_simp [Real.pi_ne_zero]; ring
    _ ≤ 2 * Real.sin u := by gcongr; exact Real.mul_le_sin hu0 hupi
private lemma spherePerturbed_traj_bounds {ε : ℝ} (hε0 : 0 < ε) (hε : ε < Real.exp (-2) / 3)
    (hv : ContMDiff (𝓡 2) (𝓡 2).tangent 1
      (fun x ↦ (⟨x, spherePerturbedSection ε x⟩ : TangentBundle (𝓡 2) RiemannianSphere2))) :
    let φ := flowOfVecField (spherePerturbedSection ε) hv
    ∃ (z_init : ℝ) (q₀ : RiemannianSphere2) (γ_rate κ : ℝ),
      zCoord q₀ = z_init ∧ z_init ^ 2 < 1 ∧ 0 < spherePerturbedProfile ε z_init ∧
      0 < γ_rate ∧ 0 < κ ∧ (∀ (t θ₁ θ₂ : ℝ), 0 ≤ t → (1 - sphereZeroA ε ^ 2) *
          ((Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2) ≤
        dist (φ t (horizRotSphere2 θ₁ q₀)) (φ t (horizRotSphere2 θ₂ q₀)) ^ 2) ∧
      ∀ (t θ : ℝ), 0 ≤ t → ‖spherePerturbedSection ε (φ t (horizRotSphere2 θ q₀))‖ ≤
        κ * Real.exp (-γ_rate * t) := by
  intro φ; set a := sphereZeroA ε; have hba := sphereZeroB_lt_sphereZeroA hε0 hε
  have ha_gt : -1 < a := lt_trans hba.1 hba.2.1; have h1a2 : 0 < 1 - a ^ 2 := by nlinarith [hba.2.2]
  have hd_pos := deriv_spherePerturbedProfile_zeroA_pos hε0 hε
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp
    (((contDiff_spherePerturbedProfile ε).continuous_deriv (by simp)).continuousAt (x := a))
    (deriv (spherePerturbedProfile ε) a / 2) (half_pos hd_pos)
  set z_init : ℝ := a + min (r / 2) (-a / 2)
  have hz_gt : a < z_init :=
    lt_add_of_pos_right a (lt_min (half_pos hr_pos) (by linarith [hba.2.2]))
  have hz_lt : z_init < 0 := by linarith [min_le_right (r / 2) (-a / 2)]
  let q₀ := sphereParallelBasePt z_init (by nlinarith)
  have hq₀_z : zCoord q₀ = z_init := by simp [zCoord, q₀, sphereParallelBasePt]
  have hρ_pos := spherePerturbedProfile_pos_of_mem_Ioo_zeroA_one hε0 hε ⟨hz_gt, by linarith⟩
  have hq₀_ne0 : spherePerturbedSection ε q₀ ≠ 0 := by
    rw [← norm_pos_iff, spherePerturbedSection, norm_sphereProfileSection, hq₀_z, abs_of_pos hρ_pos]
    exact mul_pos hρ_pos (Real.sqrt_pos.mpr (by nlinarith))
  let z_t (t : ℝ) : ℝ := zCoord (φ t q₀)
  have hz_0 : z_t 0 = z_init := by simp [z_t, Flow.map_zero_apply, hq₀_z]
  have hz_deriv (t : ℝ) :
      HasDerivAt z_t (-(1 - z_t t ^ 2) * spherePerturbedProfile ε (z_t t)) t := by
    refine ((EuclideanSpace.proj (2 : Fin 3) : Euclidean3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_coe_flow_sphereProfileSection (spherePerturbedProfile ε)
        (contDiff_spherePerturbedProfile ε) hv q₀ t)).congr_deriv ?_
    simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul, sphereMeridianDir_apply_two]
    have hsp := sphere2_coord_sq_sum (φ t q₀).ofWithMetric
    dsimp only [z_t, zCoord, φ, spherePerturbedSection] at hsp ⊢
    set w := ((flowOfVecField (sphereProfileSection (spherePerturbedProfile ε)
      (contDiff_spherePerturbedProfile ε)) hv t q₀).ofWithMetric : Euclidean3)
    rw [show -(w 0 ^ 2 + w 1 ^ 2) = -(1 - w 2 ^ 2) by linarith [hsp]]; ring
  have hcont_z : Continuous z_t :=
    continuous_iff_continuousAt.mpr fun t ↦ (hz_deriv t).continuousAt
  have hnot_sing (s : ℝ) : φ s q₀ ∉ singSet (spherePerturbedSection ε) := fun hs ↦
    hq₀_ne0 (mem_singSet_iff.mp ((flowOfVecField_mem_singSet_iff _ hv s q₀).mp hs))
  have hz_in (t : ℝ) : a < z_t t ∧ z_t t < 1 := by
    refine ⟨?_, lt_of_le_of_ne (by nlinarith [sphere2_third_sq_le_one (φ t q₀).ofWithMetric])
      fun heq1 ↦ hnot_sing t ((singSet_spherePerturbedSection hε0 hε).symm ▸
        Or.inr (Or.inr (Or.inr heq1)))⟩
    by_contra hle; rw [not_lt] at hle; obtain ⟨s, hs⟩ : ∃ s : ℝ, z_t s = a := by
      rcases le_total 0 t with ht0 | ht0
      · exact (intermediate_value_Icc' ht0 hcont_z.continuousOn ⟨hle, hz_0 ▸ hz_gt.le⟩).imp
          fun _ h ↦ h.2
      · exact (intermediate_value_Icc ht0 hcont_z.continuousOn ⟨hle, hz_0 ▸ hz_gt.le⟩).imp
          fun _ h ↦ h.2
    exact hnot_sing s ((singSet_spherePerturbedSection hε0 hε).symm ▸ Or.inr (Or.inr (Or.inl hs)))
  have hz_anti : Antitone z_t :=
    antitone_of_deriv_nonpos (fun t ↦ (hz_deriv t).differentiableAt) fun t ↦ by
      rw [(hz_deriv t).deriv]; exact mul_nonpos_of_nonpos_of_nonneg
        (by nlinarith [(hz_in t).1, (hz_in t).2, ha_gt])
        (spherePerturbedProfile_pos_of_mem_Ioo_zeroA_one hε0 hε (hz_in t)).le
  set γ_rate : ℝ := (deriv (spherePerturbedProfile ε) a / 2) * (1 - a ^ 2)
  refine ⟨z_init, q₀, γ_rate, spherePerturbedProfile ε z_init, hq₀_z, by nlinarith, hρ_pos,
    mul_pos (half_pos hd_pos) h1a2, hρ_pos, fun t θ₁ θ₂ ht ↦ ?_, fun t θ ht ↦ ?_⟩
  · refine le_trans ?_ ((sq_le_sq₀ (norm_nonneg _) dist_nonneg).mpr
      (norm_sub_le_dist_sphere2 (φ t (horizRotSphere2 θ₁ q₀)) (φ t (horizRotSphere2 θ₂ q₀))))
    rw [show φ t (horizRotSphere2 θ₁ q₀) = horizRotSphere2 θ₁ (φ t q₀) from
          flowOfVecField_horizRotSphere2 _ _ hv θ₁ q₀ t,
        show φ t (horizRotSphere2 θ₂ q₀) = horizRotSphere2 θ₂ (φ t q₀) from
          flowOfVecField_horizRotSphere2 _ _ hv θ₂ q₀ t]
    simp only [horizRotSphere2, TauCeti.WithMetric.ofWithMetric_toWithMetric, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, horizRot_apply_zero,
      horizRot_apply_one, horizRot_apply_two, sub_self, zero_pow two_ne_zero, add_zero]
    set w_t : Euclidean3 := ((φ t q₀).ofWithMetric : Euclidean3)
    have hxy : w_t 0 ^ 2 + w_t 1 ^ 2 = 1 - z_t t ^ 2 := by
      linarith [sphere2_coord_sq_sum (φ t q₀).ofWithMetric]
    rw [show (Real.cos θ₁ * w_t 0 - Real.sin θ₁ * w_t 1 -
            (Real.cos θ₂ * w_t 0 - Real.sin θ₂ * w_t 1)) ^ 2 +
          (Real.sin θ₁ * w_t 0 + Real.cos θ₁ * w_t 1 -
            (Real.sin θ₂ * w_t 0 + Real.cos θ₂ * w_t 1)) ^ 2 = (w_t 0 ^ 2 + w_t 1 ^ 2) *
          ((Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2) by ring, hxy]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [(hz_in t).1, (hz_anti ht).trans_eq hz_0, hz_lt]) (by positivity)
  · let F (s : ℝ) : ℝ := spherePerturbedProfile ε (z_t s) * Real.exp (γ_rate * s)
    have hF_deriv (s : ℝ) : HasDerivAt F
        (spherePerturbedProfile ε (z_t s) * Real.exp (γ_rate * s) *
          (γ_rate - deriv (spherePerturbedProfile ε) (z_t s) * (1 - z_t s ^ 2))) s := by
      have hp_s :=
        ((contDiff_spherePerturbedProfile ε).differentiable (by simp) (z_t s)).hasDerivAt
      have hexp_s : HasDerivAt (fun τ ↦ Real.exp (γ_rate * τ))
          (γ_rate * Real.exp (γ_rate * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul γ_rate).exp
      exact ((hp_s.comp s (hz_deriv s)).mul hexp_s).congr_deriv (by dsimp; ring)
    have hF_anti : AntitoneOn F (Ici (0 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ ↦ (hF_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hF_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [interior_Ici, mem_Ioi] at hs; rw [(hF_deriv s).deriv]
      have hzs_le : z_t s ≤ z_init := (hz_anti hs.le).trans_eq hz_0
      have hdist_a : dist (z_t s) a < r := by
        rw [Real.dist_eq, abs_of_pos (by linarith [(hz_in s).1])]
        linarith [min_le_left (r / 2) (-a / 2)]
      have hb := abs_lt.mp (Real.dist_eq (deriv (spherePerturbedProfile ε) (z_t s)) _ ▸
        hr_ball hdist_a)
      have hprod_ge : γ_rate ≤ deriv (spherePerturbedProfile ε) (z_t s) * (1 - z_t s ^ 2) :=
        mul_le_mul (by linarith [hb.1]) (by nlinarith [(hz_in s).1, hzs_le, hz_lt])
          h1a2.le (by linarith [hb.1, hd_pos])
      have hu_pos := spherePerturbedProfile_pos_of_mem_Ioo_zeroA_one hε0 hε (hz_in s)
      exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hu_pos (Real.exp_pos _)).le (by linarith)
    have hle0 := hF_anti (le_rfl : (0 : ℝ) ∈ Ici 0) (mem_Ici.mpr ht) ht
    dsimp only [F] at hle0; rw [hz_0, mul_zero, Real.exp_zero, mul_one] at hle0
    have hdec : spherePerturbedProfile ε (z_t t) ≤
        spherePerturbedProfile ε z_init * Real.exp (-γ_rate * t) := by
      have hid : spherePerturbedProfile ε (z_t t) = F t * Real.exp (-γ_rate * t) := by
        dsimp [F]; rw [mul_assoc, ← Real.exp_add, show γ_rate * t + -γ_rate * t = 0 by ring,
          Real.exp_zero, mul_one]
      exact hid.trans_le (mul_le_mul_of_nonneg_right hle0 (Real.exp_pos _).le)
    rw [show φ t (horizRotSphere2 θ q₀) = horizRotSphere2 θ (φ t q₀) from
          flowOfVecField_horizRotSphere2 _ _ hv θ q₀ t,
        spherePerturbedSection, norm_sphereProfileSection]
    simp only [zCoord, horizRotSphere2, TauCeti.WithMetric.ofWithMetric_toWithMetric,
      horizRot_apply_two]
    have hu_t := spherePerturbedProfile_pos_of_mem_Ioo_zeroA_one hε0 hε (hz_in t)
    rw [abs_of_pos hu_t]; exact (mul_le_of_le_one_right hu_t.le
      (Real.sqrt_le_one.mpr (by nlinarith [sphere2_third_sq_le_one (φ t q₀).ofWithMetric]))).trans
        hdec
/-- For every `0 < ε < e^{-2} / 3`, `spherePerturbedSection ε` has `0 < e^*(X^ε)`. -/
theorem rescaledTopEntropy_spherePerturbedSection_pos {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < Real.exp (-2) / 3) : 0 < rescaledTopEntropy (spherePerturbedSection ε)
      ((spherePerturbedSection ε).contMDiff.of_le (by simp)) := by
  let hv := (spherePerturbedSection ε).contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  obtain ⟨z_init, q₀, γ_rate, κ, hq₀_z, hz_sq_lt, hρ_pos, hγ_pos, hκ_pos, hrot_dist_sq,
    hnorm_bound⟩ := spherePerturbed_traj_bounds hε0 hε hv
  set a := sphereZeroA ε; have hba := sphereZeroB_lt_sphereZeroA hε0 hε
  have h1a2 : 0 < 1 - a ^ 2 := by nlinarith [hba.1, hba.2.1, hba.2.2]
  let φ := flowOfVecField (spherePerturbedSection ε) hv
  let K : Set RiemannianSphere2 := {p | zCoord p = z_init}
  have hK_comp : IsCompact K := (isClosed_eq
    ((EuclideanSpace.proj (2 : Fin 3) : Euclidean3 →L[ℝ] ℝ).continuous.comp
      (continuous_subtype_val.comp TauCeti.WithMetric.continuous_ofWithMetric))
    continuous_const).isCompact
  have hK_reg : K ⊆ regSet (spherePerturbedSection ε) := fun p hp ↦ by
    rw [mem_regSet_iff, ← norm_pos_iff, spherePerturbedSection, norm_sphereProfileSection, hp,
      abs_of_pos hρ_pos]; exact mul_pos hρ_pos (Real.sqrt_pos.mpr (by linarith))
  let angle (n : ℕ) (j : Fin (2 ^ n)) : ℝ := 2 * Real.pi * (j.1 : ℝ) / (2 : ℝ) ^ n
  let pt (n : ℕ) (j : Fin (2 ^ n)) : RiemannianSphere2 := horizRotSphere2 (angle n j) q₀
  have hpt_inj (n : ℕ) : Function.Injective (pt n) := fun i j hij ↦ by
    by_contra hne
    have hlow := le_trans (mul_le_mul_of_nonneg_left (dyadic_trig_chord_bound hne) h1a2.le)
      (hrot_dist_sq 0 (angle n i) (angle n j) le_rfl)
    rw [show dist (φ 0 (pt n i)) (φ 0 (pt n j)) = 0 by simp [hij], zero_pow two_ne_zero] at hlow
    linarith [show 0 < (1 - a ^ 2) * ((4 : ℝ) / (2 : ℝ) ^ n) ^ 2 by positivity]
  let E_seq (n : ℕ) : Finset RiemannianSphere2 :=
    (Finset.univ : Finset (Fin (2 ^ n))).map ⟨pt n, hpt_inj n⟩
  have hE_sub (n : ℕ) : (E_seq n : Set RiemannianSphere2) ⊆ K := by
    intro p hp; simp only [E_seq, Finset.coe_map, Finset.coe_univ, Set.image_univ] at hp
    obtain ⟨j, rfl⟩ := hp; simp [K, pt, zCoord, horizRotSphere2, horizRot_apply_two, hq₀_z]
  let t_seq (n : ℕ) : ℝ := γ_rate⁻¹ * (n : ℝ); rw [rescaledTopEntropy_pos_iff]
  refine ⟨K, hK_comp, hK_reg, t_seq, E_seq,
    Filter.Tendsto.const_mul_atTop (inv_pos.mpr hγ_pos) tendsto_natCast_atTop_atTop, hE_sub, ?_,
    4 * Real.sqrt (1 - a ^ 2) / κ, by positivity, ?_⟩
  · have hev : (fun n : ℕ ↦ enatLogRate (E_seq n).card (t_seq n)) =ᶠ[atTop]
        fun _ : ℕ ↦ ((γ_rate * Real.log 2 : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [show (E_seq n).card = 2 ^ n by simp [E_seq], enatLogRate_coe_of_pos (pow_pos two_pos n)]
      congr 1; dsimp [t_seq]; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; field_simp [hn0, hγ_pos.ne']
    rw [Filter.limsup_congr hev, Filter.limsup_const]
    exact_mod_cast mul_pos hγ_pos (Real.log_pos one_lt_two)
  · intro n p hp q hq hpq
    simp only [E_seq, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      at hp hq; obtain ⟨i, rfl⟩ := hp; obtain ⟨j, rfl⟩ := hq
    have hij : i ≠ j := fun h ↦ hpq (congrArg (pt n) h)
    have htn_nn : 0 ≤ t_seq n := by dsimp [t_seq]; positivity
    have hp_reg : pt n i ∈ regSet (spherePerturbedSection ε) :=
      hK_reg (hE_sub n (Finset.mem_map_of_mem _ (Finset.mem_univ i)))
    refine le_trans ?_ (div_norm_le_rescaledBowenDist hv hp_reg ⟨htn_nn, le_max_left _ _⟩ _)
    have h1 : (4 * Real.sqrt (1 - a ^ 2) / (2 : ℝ) ^ n) ^ 2 =
        (1 - a ^ 2) * ((4 : ℝ) / (2 : ℝ) ^ n) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt h1a2.le]; ring
    have hdist : 4 * Real.sqrt (1 - a ^ 2) / (2 : ℝ) ^ n ≤
        dist (φ (t_seq n) (pt n i)) (φ (t_seq n) (pt n j)) :=
      (sq_le_sq₀ (by positivity) dist_nonneg).mp (h1.trans_le (le_trans
        (mul_le_mul_of_nonneg_left (dyadic_trig_chord_bound hij) h1a2.le)
        (hrot_dist_sq (t_seq n) (angle n i) (angle n j) htn_nn)))
    have hnorm_le : ‖spherePerturbedSection ε (φ (t_seq n) (pt n i))‖ ≤ κ / (Real.exp 1) ^ n := by
      refine (hnorm_bound (t_seq n) (angle n i) htn_nn).trans_eq ?_
      dsimp [t_seq]; rw [div_eq_mul_inv, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
      congr 2; field_simp [hγ_pos.ne']
    have hpow_le : (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n
    have hexp_ne : (Real.exp 1) ^ n ≠ 0 := pow_ne_zero n (Real.exp_pos 1).ne'
    calc 4 * Real.sqrt (1 - a ^ 2) / κ
        = (4 * Real.sqrt (1 - a ^ 2) / (Real.exp 1) ^ n) / (κ / (Real.exp 1) ^ n) := by
            field_simp [hexp_ne, hκ_pos.ne']
      _ ≤ (4 * Real.sqrt (1 - a ^ 2) / (2 : ℝ) ^ n) / (κ / (Real.exp 1) ^ n) := by gcongr
      _ ≤ dist (φ (t_seq n) (pt n i)) (φ (t_seq n) (pt n j)) /
            ‖spherePerturbedSection ε (φ (t_seq n) (pt n i))‖ :=
          div_le_div₀ (by positivity) hdist (norm_flowOfVecField_pos _ hv hp_reg _) hnorm_le
/-- **Example `eno` (sequential form)**: explicit sequence of smooth vector fields converging to
`sphereBaseSection` (`X^0`) in `crSectionTopology ∞` with `0 < e^*(X_n)` for every `n`. -/
theorem exists_seq_tendsto_sphereBaseSection_rescaledTopEntropy_pos :
    ∃ seq : ℕ → Sphere2SmoothSection, Tendsto seq atTop (𝓝 sphereBaseSection) ∧
      ∀ n : ℕ, 0 < rescaledTopEntropy (seq n) ((seq n).contMDiff.of_le (by simp)) := by
  let ε_seq (n : ℕ) : ℝ := (Real.exp (-2) / 6) / ((n + 1 : ℕ) : ℝ)
  refine ⟨fun n ↦ spherePerturbedSection (ε_seq n), ?_, fun n ↦ ?_⟩
  · simpa only [Function.comp_def, spherePerturbedSection_zero] using
      (continuous_spherePerturbedSection.tendsto 0).comp
        ((tendsto_const_div_atTop_nhds_zero_nat (Real.exp (-2) / 6)).comp (tendsto_add_atTop_nat 1))
  · have hle : ε_seq n ≤ Real.exp (-2) / 6 :=
      div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos n)
    exact rescaledTopEntropy_spherePerturbedSection_pos (by dsimp [ε_seq]; positivity)
      (by linarith [Real.exp_pos (-2)])
/-- **Example `eno`**: `sphereBaseSection` (`X^0`) lies in the closure in `crSectionTopology ∞` of
smooth vector fields with strictly positive rescaled topological entropy. -/
theorem sphereBaseSection_mem_closure_pos_rescaledTopEntropy :
    sphereBaseSection ∈ closure {X : Sphere2SmoothSection |
      0 < rescaledTopEntropy X (X.contMDiff.of_le (by simp))} := by
  obtain ⟨seq, htendsto, hpos⟩ := exists_seq_tendsto_sphereBaseSection_rescaledTopEntropy_pos
  exact mem_closure_of_tendsto htendsto (Eventually.of_forall hpos)

end
end Papers.arxiv_2506_02383
