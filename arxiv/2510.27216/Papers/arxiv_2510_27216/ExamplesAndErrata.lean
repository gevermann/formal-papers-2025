module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Zhao, Xiao Wen, "Topological and
   Metric Pressure for Singular Flows", arXiv:2510.27216, https://arxiv.org/abs/2510.27216.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.GroupSystem
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.CountablePartition
public import PaperLib.Geometry.Riemannian.FlatTorus
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Papers.arxiv_2510_27216.RescaledDefs

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.CountableEquipartition
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Papers.arxiv_2510_27216.BoundedVariation
import Papers.arxiv_2510_27216.FixedPointFreeBV
import Papers.arxiv_2510_27216.FixedPointFreePressure
import Papers.arxiv_2510_27216.RescaledMetricPressure
import Papers.arxiv_2510_27216.RescaledTopPressure
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Concrete Riemannian Manifold Witnesses and Source Discrepancy Counterexamples

This module constructs concrete geometric and dynamical witnesses on the canonical compact
boundaryless smooth flat Riemannian 1-manifold `UnitAddTorus (Fin 1)` (the unit circle
`ℝ / ℤ` equipped with `UnitAddTorus.flatMetric 1`), establishes compiling counterexamples for the
two literal errata in `arXiv:2510.27216v1`, and instantiates the main theorems of Meijie Zhao and
Xiao Wen, *Topological and Metric Pressure for Singular Flows* (`arXiv:2510.27216v1`), on genuine
non-degenerate flows.

## Main declarations

- `Papers.arxiv_2510_27216.isRiemannianManifold_unitAddTorus_one`: `UnitAddTorus (Fin 1)` with
  the canonical flat metric satisfies `IsRiemannianManifold`.
- `Papers.arxiv_2510_27216.unitTorusVectorField`,
  `Papers.arxiv_2510_27216.contMDiff_unitTorusVectorField`,
  `Papers.arxiv_2510_27216.norm_unitTorusVectorField`,
  `Papers.arxiv_2510_27216.singSet_unitTorusVectorField`,
  `Papers.arxiv_2510_27216.integrable_log_norm_unitTorusVectorField`,
  `Papers.arxiv_2510_27216.unitTorusFlow`,
  `Papers.arxiv_2510_27216.vectorFieldFlow_unitTorusVectorField`,
  `Papers.arxiv_2510_27216.isFamilyMeasurePreserving_unitTorusFlow`,
  `Papers.arxiv_2510_27216.ergodic_unitTorusFlow_sqrt_two`,
  `Papers.arxiv_2510_27216.isFamilyErgodic_unitTorusFlow`: unit-speed translation vector field
  and its ergodic flow on `UnitAddTorus (Fin 1)`.
- `Papers.arxiv_2510_27216.sinTorusVectorField`,
  `Papers.arxiv_2510_27216.contMDiff_sinTorusVectorField`,
  `Papers.arxiv_2510_27216.singSet_sinTorusVectorField`,
  `Papers.arxiv_2510_27216.nonempty_singSet_sinTorusVectorField`,
  `Papers.arxiv_2510_27216.volume_singSet_sinTorusVectorField`: smooth singular vector field
  `sin(2πx)` with two isolated singularities `{0, 1/2}` of Haar measure zero.
- `Papers.arxiv_2510_27216.erratum_1_lemma_4_1_counterexample`: counterexample to the literal
  statement of Lemma 4.1 (`arXiv:2510.27216v1`, `main.tex` line 802), where `ρ` is assumed
  `μ`-integrable instead of `log ρ` being `μ`-integrable.
- `Papers.arxiv_2510_27216.erratum_2_lemma_4_6_counterexample`: counterexample to the literal
  statement of Lemma 4.6 (`arXiv:2510.27216v1`, `main.tex` line 1065), where the left-hand side
  omits the factor `1 / τ`.
- `Papers.arxiv_2510_27216.witness_singular_flow_boundedVariation_and_thm_1_1`,
  `Papers.arxiv_2510_27216.witness_ergodic_flow_katok_and_appendix_A`: joint intended-domain
  instantiations of Proposition 2.1, Theorems 1.1–1.4, Proposition A.1, and Theorem A.4.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.27216v1`), Lemma 4.1
(lines 802–809), Lemma 4.6 (lines 1062–1067), Proposition 2.1, Theorems 1.1–1.4, Proposition A.1,
and Theorem A.4.

## Formalization Notes

Two literal misstatements in `arXiv:2510.27216v1` are witnessed here on `UnitAddTorus (Fin 1)`
with normalized Haar measure `volume`:

1. **Lemma 4.1** (`main.tex` line 802): states "If $\rho$ is $\mu$-integrable" rather than
   $\log \rho \in L^1(\mu)$; disproved by `erratum_1_lemma_4_1_counterexample`.
2. **Lemma 4.6** (`main.tex` line 1065): writes $\frac{1}{n} \log N_1^\mu(\delta, n\tau, \gamma,
   f, X)$ instead of $\frac{1}{n\tau} \log N_1^\mu(\delta, n\tau, \gamma, f, X)$ on the left-hand
   side; disproved by `erratum_2_lemma_4_6_counterexample`.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal FlatTorus Manifold Real Topology

namespace Papers.arxiv_2510_27216

/-! ### Part 1: `UnitAddTorus (Fin 1)` as a Compact Riemannian Manifold -/

section FlatTorusOne

private lemma norm_flatTorus_one (z : UnitAddTorus (Fin 1))
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) z) :
    ‖v‖ = |(v : Fin 1 → ℝ) 0| := by
  have hsq : ‖v‖ ^ 2 = |(v : Fin 1 → ℝ) 0| ^ 2 := by
    rw [UnitAddTorus.norm_sq_flatTorus, Fin.sum_univ_one, sq_abs]
  nlinarith [norm_nonneg v, abs_nonneg ((v : Fin 1 → ℝ) 0)]

private lemma enorm_flatTorus_one (z : UnitAddTorus (Fin 1))
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) z) :
    ‖v‖ₑ = ‖(v : Fin 1 → ℝ) 0‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_flatTorus_one, Real.norm_eq_abs]

private lemma edist_unitAddTorus_one (x y : UnitAddTorus (Fin 1)) :
    edist x y = edist (x 0) (y 0) := by
  rw [edist_pi_def, Finset.univ_unique, Finset.sup_singleton]
  rfl

private lemma dist_unitAddTorus_one (x y : UnitAddTorus (Fin 1)) :
    dist x y = dist (x 0) (y 0) := by
  rw [← ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist,
    edist_unitAddTorus_one]

private lemma edist_coe_unitAddCircle_le (a b : ℝ) :
    edist (a : UnitAddCircle) (b : UnitAddCircle) ≤ ‖b - a‖ₑ := by
  rw [eDist_eq_eNorm_sub, ← ofReal_norm, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  rw [← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq, Real.norm_eq_abs, abs_sub_comm b a]
  simpa using round_le (a - b) 0

private lemma exists_lift_dist_eq (x y : UnitAddTorus (Fin 1)) :
    ∃ t : ℝ, (t : UnitAddCircle) = y 0 - x 0 ∧ |t| = dist x y := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (y 0 - x 0)
  refine ⟨r - round r, ?_, ?_⟩
  · rw [QuotientAddGroup.mk_sub, hr]
    have hz : ((round r : ℝ) : UnitAddCircle) = 0 := by
      rw [← zsmul_one (round r), AddCircle.coe_zsmul]
      simp [AddCircle.coe_period]
    rw [hz, sub_zero]
  · rw [dist_unitAddTorus_one, dist_comm, dist_eq_norm, ← hr, UnitAddCircle.norm_eq]

private lemma contMDiff_tangentSection_unitAddTorus_one {f : UnitAddTorus (Fin 1) → ℝ}
    (hf : ContMDiff (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) 𝓘(ℝ) 1 f) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)).tangent 1
      (fun y : UnitAddTorus (Fin 1) ↦
        (⟨y, fun _ : Fin 1 ↦ f y⟩ :
          TangentBundle (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) (UnitAddTorus (Fin 1)))) := by
  let I₁ := ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  intro x₀
  obtain ⟨u₀, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 1 x₀
  have hloc := UnitAddTorus.isLocalDiffeomorph_ofEuclidean (n := 1) ∞ u₀
  have hpair : ContMDiffAt I₁
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) 1
      (fun y ↦ (hloc.localInverse y, f y • e₀)) (UnitAddTorus.ofEuclidean 1 u₀) :=
    ((hloc.contMDiffAt_localInverse).of_le (by simp)).prodMk ((hf _).smul contMDiffAt_const)
  rw [chartedSpaceSelf_prod] at hpair
  have htb : ContMDiffAt I₁ 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)).tangent 1
      (fun y ↦ (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))).symm
        (hloc.localInverse y, f y • e₀)) (UnitAddTorus.ofEuclidean 1 u₀) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm.contMDiffAt.comp _ hpair
  have hofE : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) I₁ (1 + 1) (UnitAddTorus.ofEuclidean 1) :=
    UnitAddTorus.contMDiff_ofEuclidean (1 + 1)
  have htmap := (hofE.contMDiff_tangentMap le_rfl).contMDiffAt
    (x := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))).symm
      (hloc.localInverse (UnitAddTorus.ofEuclidean 1 u₀),
        f (UnitAddTorus.ofEuclidean 1 u₀) • e₀))
  refine (htmap.comp (UnitAddTorus.ofEuclidean 1 u₀) htb).congr_of_eventuallyEq ?_
  filter_upwards [hloc.localInverse_eventuallyEq_right] with y hy
  have hy_eq : UnitAddTorus.ofEuclidean 1 (hloc.localInverse y) = y := hy
  symm
  change (⟨UnitAddTorus.ofEuclidean 1 (hloc.localInverse y),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) I₁ (UnitAddTorus.ofEuclidean 1)
        (hloc.localInverse y) (f y • e₀)⟩ : TangentBundle I₁ (UnitAddTorus (Fin 1))) =
    ⟨y, fun _ : Fin 1 ↦ f y⟩
  rw [UnitAddTorus.mfderiv_ofEuclidean_apply]
  have hcoord : (f y • e₀).ofLp = fun _ : Fin 1 ↦ f y := by
    funext i; rw [Fin.eq_zero i]; simp [e₀, PiLp.smul_apply]
  rw [hcoord, hy_eq]

/-- **Flat 1-torus is a Riemannian manifold**: on `UnitAddTorus (Fin 1)` with the canonical flat
metric `UnitAddTorus.flatMetric 1`, the standard quotient metric agrees with the Riemannian
path-length distance. -/
theorem isRiemannianManifold_unitAddTorus_one :
    IsRiemannianManifold (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) (UnitAddTorus (Fin 1)) := by
  let I₁ := ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)
  refine ⟨fun x y ↦ le_antisymm ?_ ?_⟩
  · rw [Manifold.riemannianEDist_def]
    refine le_iInf₂ fun γ hγ ↦ ?_
    let γp : ℝ → UnitAddTorus (Fin 1) := γ ∘ Set.projIcc 0 1 zero_le_one
    have hγp : ContMDiffOn 𝓘(ℝ) I₁ 1 γp (Icc 0 1) := hγ.comp_contMDiffOn contMDiffOn_projIcc
    have hγp0 : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) 1 (fun t ↦ γp t 0) (Icc 0 1) :=
      (contMDiff_apply (i := (0 : Fin 1))).comp_contMDiffOn hγp
    obtain ⟨u₀, hu₀⟩ := QuotientAddGroup.mk_surjective (x 0)
    let γ₀ : C(unitInterval, UnitAddCircle) :=
      ⟨fun t ↦ γ t 0, (continuous_apply 0).comp γ.continuous⟩
    have hγ₀0 : γ₀ 0 = (u₀ : UnitAddCircle) := by
      change γ 0 0 = (u₀ : UnitAddCircle); rw [γ.source, hu₀]
    let Γ : C(unitInterval, ℝ) := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath γ₀ u₀ hγ₀0
    let e : ℝ → ℝ := Γ ∘ Set.projIcc 0 1 zero_le_one
    have he_lift : ∀ t : ℝ, (e t : UnitAddCircle) = γp t 0 := fun t ↦
      congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_lifts γ₀ u₀ hγ₀0)
        (Set.projIcc 0 1 zero_le_one t)
    have he_smooth : ContDiffOn ℝ 1 e (Icc 0 1) := by
      rw [← contMDiffOn_iff_contDiffOn]
      intro t ht
      have hloc := AddCircle.isLocalDiffeomorph_coe (1 : ℝ) 1 (e t)
      have hinv : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 1 hloc.localInverse (γp t 0) := by
        rw [← he_lift t]; exact hloc.contMDiffAt_localInverse
      refine (hinv.comp_contMDiffWithinAt t (hγp0 t ht)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds ((Γ.continuous.comp continuous_projIcc).continuousAt
            |>.eventually hloc.localInverse_eventuallyEq_left)] with s hs
        change e s = hloc.localInverse (γp s 0); rw [← he_lift s]; exact hs.symm
      · change e t = hloc.localInverse (γp t 0)
        rw [← he_lift t, hloc.localInverse_left_inv hloc.localInverse_mem_target]
    rw [Manifold.lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc,
      Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    have hed : edist x y ≤ ‖e 1 - e 0‖ₑ := by
      rw [edist_unitAddTorus_one]
      have hx0 : x 0 = (e 0 : UnitAddCircle) := by
        rw [he_lift 0]; simp [γp, Set.projIcc_left]
      have hy0 : y 0 = (e 1 : UnitAddCircle) := by
        rw [he_lift 1]; simp [γp, Set.projIcc_right]
      rw [hx0, hy0]; exact edist_coe_unitAddCircle_le (e 0) (e 1)
    have hftc := eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc he_smooth zero_le_one
    rw [← restrict_Ioo_eq_restrict_Icc] at hftc
    refine hed.trans (hftc.trans_eq (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_))
    have ht_nhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hde : DifferentiableAt ℝ e t :=
      (he_smooth.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt ht_nhds
    have hγp_diff : MDifferentiableAt 𝓘(ℝ) I₁ γp t :=
      ((hγp t (Ioo_subset_Icc_self ht)).contMDiffAt ht_nhds).mdifferentiableAt one_ne_zero
    have hcomp_lift : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s ↦ γp s 0) t
        ((ContinuousLinearMap.id ℝ ℝ).comp
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv e t))) := by
      rw [show (fun s ↦ γp s 0) = ((↑) : ℝ → UnitAddCircle) ∘ e from
        funext fun s ↦ (he_lift s).symm]
      exact (AddCircle.hasMFDerivAt_coe (1 : ℝ) (e t)).comp t
        hde.hasDerivAt.hasFDerivAt.hasMFDerivAt
    have hcomp_proj : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s ↦ γp s 0) t
        ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp (mfderiv 𝓘(ℝ) I₁ γp t)) :=
      (TauCeti.hasMFDerivAt_apply (0 : Fin 1) (γp t)).comp t hγp_diff.hasMFDerivAt
    have huniq := hcomp_lift.mfderiv.symm.trans hcomp_proj.mfderiv
    have hval : deriv e t = (mfderiv 𝓘(ℝ) I₁ γp t 1) 0 := by
      have h1 : (1 : ℝ) • deriv e t = (mfderiv 𝓘(ℝ) I₁ γp t 1) 0 :=
        congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) huniq
      simpa using h1
    rw [derivWithin_of_mem_nhds ht_nhds, hval, enorm_flatTorus_one]
  · obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (x 0)
    obtain ⟨t, ht_coe, ht_abs⟩ := exists_lift_dist_eq x y
    let uE : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ u)
    let tE : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ t)
    let L : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ uE + s • tE
    let γ : ℝ → UnitAddTorus (Fin 1) := UnitAddTorus.ofEuclidean 1 ∘ L
    have hL_diff : ∀ s : ℝ, HasFDerivAt L
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) tE) s := fun s ↦ by
      have hd : HasDerivAt L tE s := by
        simpa [L] using ((hasDerivAt_id s).smul_const tE).const_add uE
      exact hd.hasFDerivAt
    have hγ_smooth : ContMDiff 𝓘(ℝ) I₁ 1 γ :=
      (UnitAddTorus.contMDiff_ofEuclidean 1).comp
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
    have hγ0 : γ 0 = x := by
      ext i; rw [Fin.eq_zero i]; simp [γ, L, uE, hu]
    have hγ1 : γ 1 = y := by
      ext i; rw [Fin.eq_zero i]; simp [γ, L, uE, tE, QuotientAddGroup.mk_add, hu, ht_coe]
    refine (Manifold.riemannianEDist_le_pathELength (I := I₁) hγ_smooth.contMDiffOn
      hγ0 hγ1 zero_le_one).trans_eq ?_
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    have hconst : ∀ s : ℝ, ‖mfderiv 𝓘(ℝ) I₁ γ s 1‖ₑ = edist x y := fun s ↦ by
      have hmd := (UnitAddTorus.hasMFDerivAt_ofEuclidean (L s)).comp s (hL_diff s).hasMFDerivAt
      rw [hmd.mfderiv, enorm_flatTorus_one]
      have hv : ((EuclideanSpace.equiv (Fin 1) ℝ)
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) tE) 1)) 0 = t := by
        simp [tE]
      change ‖((EuclideanSpace.equiv (Fin 1) ℝ)
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) tE) 1)) 0‖ₑ = edist x y
      rw [hv, ← ofReal_norm, Real.norm_eq_abs, ht_abs, edist_dist]
    simp_rw [hconst]
    simp

end FlatTorusOne

/-! ### Part 2: Unit Translation Flow and Singular Sinusoidal Vector Field -/

section TorusVectorFields

/-- The unit-speed constant translation vector field `∂/∂θ` on `UnitAddTorus (Fin 1)`. -/
def unitTorusVectorField (x : UnitAddTorus (Fin 1)) :
    TangentSpace (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) x :=
  fun _ : Fin 1 ↦ (1 : ℝ)

/-- Definitional expansion of `unitTorusVectorField`. -/
lemma unitTorusVectorField_def (x : UnitAddTorus (Fin 1)) :
    unitTorusVectorField x = fun _ : Fin 1 ↦ (1 : ℝ) := by rfl

/-- `unitTorusVectorField` is `C¹` as a section of the tangent bundle of `UnitAddTorus (Fin 1)`. -/
theorem contMDiff_unitTorusVectorField :
    ContMDiff (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)).tangent 1
      (fun y : UnitAddTorus (Fin 1) ↦
        (⟨y, unitTorusVectorField y⟩ :
          TangentBundle (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) (UnitAddTorus (Fin 1)))) :=
  contMDiff_tangentSection_unitAddTorus_one contMDiff_const

/-- `unitTorusVectorField` has constant unit norm in `UnitAddTorus.flatMetric 1`. -/
theorem norm_unitTorusVectorField (x : UnitAddTorus (Fin 1)) :
    ‖unitTorusVectorField x‖ = 1 := by
  rw [norm_flatTorus_one, unitTorusVectorField_def]; simp

/-- `unitTorusVectorField` has empty singular set. -/
theorem singSet_unitTorusVectorField : singSet unitTorusVectorField = ∅ := by
  ext x
  simp only [mem_singSet_iff, mem_empty_iff_false, iff_false]
  intro h
  have h1 : (unitTorusVectorField x : Fin 1 → ℝ) 0 = 0 := congrFun h 0
  norm_num [unitTorusVectorField_def] at h1

/-- `log ‖unitTorusVectorField x‖ = 0` is integrable with respect to Haar `volume`. -/
theorem integrable_log_norm_unitTorusVectorField :
    Integrable (fun x : UnitAddTorus (Fin 1) ↦ Real.log ‖unitTorusVectorField x‖)
      (volume : Measure (UnitAddTorus (Fin 1))) := by
  simp_rw [norm_unitTorusVectorField, Real.log_one]
  exact integrable_zero _ _ _

/-- The global flow generated by `unitTorusVectorField` on `UnitAddTorus (Fin 1)`. -/
def unitTorusFlow : Flow ℝ (UnitAddTorus (Fin 1)) :=
  vectorFieldFlow (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
    unitTorusVectorField contMDiff_unitTorusVectorField

/-- Definitional expansion of `unitTorusFlow`. -/
lemma unitTorusFlow_def :
    unitTorusFlow = vectorFieldFlow (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
      unitTorusVectorField contMDiff_unitTorusVectorField := by rfl

/-- Explicit formula for the flow of `unitTorusVectorField`: translation by `t mod 1`. -/
theorem vectorFieldFlow_unitTorusVectorField (t : ℝ) (x : UnitAddTorus (Fin 1)) :
    vectorFieldFlow (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
      unitTorusVectorField contMDiff_unitTorusVectorField t x =
      x + fun _ : Fin 1 ↦ (t : UnitAddCircle) := by
  let I₁ := ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)
  obtain ⟨u, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 1 x
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let L : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ u + s • e₀
  let γ : ℝ → UnitAddTorus (Fin 1) := UnitAddTorus.ofEuclidean 1 ∘ L
  have hγ_eq : ∀ s : ℝ, γ s = UnitAddTorus.ofEuclidean 1 u + fun _ : Fin 1 ↦ (s : UnitAddCircle) :=
    fun s ↦ by
      ext i; rw [Fin.eq_zero i]
      simp [γ, L, e₀, UnitAddTorus.ofEuclidean_apply, QuotientAddGroup.mk_add]
  have hγ : IsMIntegralCurve γ unitTorusVectorField := by
    intro s
    have hL : HasFDerivAt L (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₀) s := by
      have hd : HasDerivAt L e₀ s := by
        simpa [L] using ((hasDerivAt_id s).smul_const e₀).const_add u
      exact hd.hasFDerivAt
    have hmd := (UnitAddTorus.hasMFDerivAt_ofEuclidean (L s)).comp s hL.hasMFDerivAt
    have hder : (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap.comp
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₀) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (unitTorusVectorField (γ s)) := by
      apply ContinuousLinearMap.ext_ring
      funext i; rw [Fin.eq_zero i]
      change ((EuclideanSpace.equiv (Fin 1) ℝ) ((1 : ℝ) • e₀)) 0 =
        (1 : ℝ) • (unitTorusVectorField (γ s)) 0
      simp [e₀, unitTorusVectorField_def]
    exact hmd.congr_mfderiv hder
  have h0 : γ 0 = UnitAddTorus.ofEuclidean 1 u := by
    ext i; simp [hγ_eq]
  have hflow := TauCeti.globalFlow_eq_of_isMIntegralCurve contMDiff_unitTorusVectorField
    (TauCeti.isCompleteVectorField_of_compactSpace contMDiff_unitTorusVectorField) hγ t
  rw [vectorFieldFlow_def]
  calc TauCeti.globalFlow unitTorusVectorField contMDiff_unitTorusVectorField
        (TauCeti.isCompleteVectorField_of_compactSpace contMDiff_unitTorusVectorField)
        t (UnitAddTorus.ofEuclidean 1 u)
      = TauCeti.globalFlow unitTorusVectorField contMDiff_unitTorusVectorField
        (TauCeti.isCompleteVectorField_of_compactSpace contMDiff_unitTorusVectorField) t (γ 0) := by
          rw [h0]
    _ = γ t := hflow
    _ = UnitAddTorus.ofEuclidean 1 u + fun _ : Fin 1 ↦ (t : UnitAddCircle) := hγ_eq t

/-- Every time-`t` map of `unitTorusFlow` preserves normalized Haar `volume`. -/
theorem isFamilyMeasurePreserving_unitTorusFlow :
    IsFamilyMeasurePreserving (fun t : ℝ ↦ unitTorusFlow t)
      (volume : Measure (UnitAddTorus (Fin 1))) := by
  intro t
  dsimp only
  have hfun : unitTorusFlow t = fun x : UnitAddTorus (Fin 1) ↦
      fun i : Fin 1 ↦ x i + (t : UnitAddCircle) := funext fun x ↦ by
    rw [unitTorusFlow_def, vectorFieldFlow_unitTorusVectorField]; rfl
  rw [hfun, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact MeasureTheory.measurePreserving_pi (fun _ : Fin 1 ↦ AddCircle.haarAddCircle)
    (fun _ : Fin 1 ↦ AddCircle.haarAddCircle) fun _ ↦
      measurePreserving_add_right AddCircle.haarAddCircle (t : UnitAddCircle)

/-- The time-`√2` map of `unitTorusFlow` is ergodic for normalized Haar `volume`. -/
theorem ergodic_unitTorusFlow_sqrt_two :
    Ergodic (unitTorusFlow (Real.sqrt 2)) (volume : Measure (UnitAddTorus (Fin 1))) := by
  have hord : addOrderOf ((Real.sqrt 2 : ℝ) : UnitAddCircle) = 0 := by
    rw [addOrderOf_eq_zero_iff']
    intro n hn hnsmul
    have hcoe : (((n : ℝ) * Real.sqrt 2 : ℝ) : UnitAddCircle) = 0 := by
      simpa [nsmul_eq_mul, QuotientAddGroup.mk_nsmul] using hnsmul
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 hcoe)
    have hq : ((k / n : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      rw [div_eq_iff (Nat.cast_ne_zero.2 hn.ne')]
      linarith [show (k : ℝ) = (n : ℝ) * Real.sqrt 2 by simpa [zsmul_eq_mul] using hk]
    exact irrational_sqrt_two ⟨k / n, hq⟩
  have herg1 : Ergodic (((Real.sqrt 2 : ℝ) : UnitAddCircle) + ·)
      (volume : Measure UnitAddCircle) := AddCircle.ergodic_add_left.2 hord
  let e : UnitAddTorus (Fin 1) ≃ᵐ UnitAddCircle := MeasurableEquiv.funUnique (Fin 1) UnitAddCircle
  have heinv : MeasurePreserving e.symm (volume : Measure UnitAddCircle)
      (volume : Measure (UnitAddTorus (Fin 1))) :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) UnitAddCircle).symm e
  have hcomm : Function.Semiconj e.symm (((Real.sqrt 2 : ℝ) : UnitAddCircle) + ·)
      (unitTorusFlow (Real.sqrt 2)) := fun u ↦ by
    rw [unitTorusFlow_def, vectorFieldFlow_unitTorusVectorField]
    ext i; rw [Fin.eq_zero i]
    change ((Real.sqrt 2 : ℝ) : UnitAddCircle) + u = u + ((Real.sqrt 2 : ℝ) : UnitAddCircle)
    exact add_comm _ _
  exact heinv.ergodic_of_ergodic_semiconj herg1
    (isFamilyMeasurePreserving_unitTorusFlow (Real.sqrt 2)).measurable hcomm

/-- `unitTorusFlow` is an ergodic flow on `UnitAddTorus (Fin 1)` with respect to Haar `volume`. -/
theorem isFamilyErgodic_unitTorusFlow :
    IsFamilyErgodic (fun t : ℝ ↦ unitTorusFlow t) (volume : Measure (UnitAddTorus (Fin 1))) := by
  rw [isFamilyErgodic_iff]
  refine ⟨isFamilyMeasurePreserving_unitTorusFlow, fun s hs hinv ↦ ?_⟩
  rcases ergodic_unitTorusFlow_sqrt_two.ae_empty_or_univ hs.nullMeasurableSet
      (hinv (Real.sqrt 2)) with h0 | h1
  · exact Or.inl ((measure_congr h0).trans measure_empty)
  · exact Or.inr (ae_eq_univ.1 h1)

/-- The smooth singular vector field `X(θ) = sin(2πθ) ∂/∂θ` on `UnitAddTorus (Fin 1)`, defined
intrinsically via the imaginary part of the fundamental Fourier mode `mFourier (Pi.single 0 1)`. -/
def sinTorusVectorField (x : UnitAddTorus (Fin 1)) :
    TangentSpace (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) x :=
  fun _ : Fin 1 ↦ (UnitAddTorus.mFourier (Pi.single (0 : Fin 1) (1 : ℤ)) x).im

/-- Definitional expansion of `sinTorusVectorField`. -/
lemma sinTorusVectorField_def (x : UnitAddTorus (Fin 1)) :
    sinTorusVectorField x =
      fun _ : Fin 1 ↦ (UnitAddTorus.mFourier (Pi.single (0 : Fin 1) (1 : ℤ)) x).im := by rfl

private lemma sinTorusScalar_ofEuclidean (u : EuclideanSpace ℝ (Fin 1)) :
    (UnitAddTorus.mFourier (Pi.single (0 : Fin 1) (1 : ℤ)) (UnitAddTorus.ofEuclidean 1 u)).im =
      Real.sin (2 * π * u.ofLp 0) := by
  rw [UnitAddTorus.mFourier_single, UnitAddTorus.ofEuclidean_apply, fourier_coe_apply,
    Int.cast_one]
  rw [show (2 * ↑π * Complex.I * 1 * ↑(u.ofLp 0) / ↑(1 : ℝ) : ℂ) =
      ↑(2 * π * u.ofLp 0) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- `sinTorusVectorField` is `C¹` on `UnitAddTorus (Fin 1)`. -/
theorem contMDiff_sinTorusVectorField :
    ContMDiff (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)).tangent 1
      (fun y : UnitAddTorus (Fin 1) ↦
        (⟨y, sinTorusVectorField y⟩ :
          TangentBundle (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) (UnitAddTorus (Fin 1)))) := by
  refine contMDiff_tangentSection_unitAddTorus_one ?_
  rw [UnitAddTorus.contMDiff_iff_contDiff_comp_ofEuclidean]
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
  have hfun : (fun z : UnitAddTorus (Fin 1) ↦
        (UnitAddTorus.mFourier (Pi.single (0 : Fin 1) (1 : ℤ)) z).im) ∘
        UnitAddTorus.ofEuclidean 1 =
      fun u : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (2 * π * L u) :=
    funext sinTorusScalar_ofEuclidean
  rw [hfun]
  exact Real.contDiff_sin.comp (contDiff_const.mul L.contDiff)

/-- The singular set of `sinTorusVectorField` consists precisely of the two points `0` and `1/2`
on `UnitAddTorus (Fin 1)`. -/
theorem singSet_sinTorusVectorField :
    singSet sinTorusVectorField = {0, fun _ : Fin 1 ↦ ((1 / 2 : ℝ) : UnitAddCircle)} := by
  ext x
  simp only [mem_singSet_iff, mem_insert_iff, mem_singleton_iff]
  let u₀ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (x 0) : ℝ)
  have hu₀_mem : u₀ ∈ Ico (0 : ℝ) 1 := by
    simpa [u₀] using (AddCircle.equivIco (1 : ℝ) 0 (x 0)).2
  let u : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ u₀)
  have hx_eq : x = UnitAddTorus.ofEuclidean 1 u := by
    ext i; rw [Fin.eq_zero i]; simp [u, u₀]
  have hsin : (sinTorusVectorField x : Fin 1 → ℝ) 0 = Real.sin (2 * π * u₀) := by
    rw [sinTorusVectorField_def, hx_eq, sinTorusScalar_ofEuclidean]; rfl
  constructor
  · intro hx0
    have h0 : Real.sin (2 * π * u₀) = 0 := by rw [← hsin]; exact congrFun hx0 0
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h0
    have hk2 : 2 * u₀ = k := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have hk0 : 0 ≤ k := by exact_mod_cast (by linarith [hu₀_mem.1] : (0 : ℝ) ≤ k)
    have hk2_lt : k < 2 := by exact_mod_cast (by linarith [hu₀_mem.2] : (k : ℝ) < 2)
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · left
      have hu0 : u₀ = 0 := by
        have h20 : (2 : ℝ) * u₀ = 0 := by simpa using hk2
        linarith
      rw [hx_eq]; ext i; rw [Fin.eq_zero i]; simp [u, hu0]
    · right
      have hu12 : u₀ = 1 / 2 := by
        have h21 : (2 : ℝ) * u₀ = 1 := by simpa using hk2
        linarith
      rw [hx_eq]; ext i; rw [Fin.eq_zero i]; simp [u, hu12]
  · rintro (rfl | rfl)
    · funext i
      rw [Fin.eq_zero i, sinTorusVectorField_def]
      have h0 := sinTorusScalar_ofEuclidean (0 : EuclideanSpace ℝ (Fin 1))
      rw [UnitAddTorus.ofEuclidean_zero] at h0
      change (UnitAddTorus.mFourier (Pi.single (0 : Fin 1) (1 : ℤ)) 0).im = 0
      simpa using h0
    · funext i
      rw [Fin.eq_zero i, sinTorusVectorField_def]
      let v : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1 / 2)
      have hv : UnitAddTorus.ofEuclidean 1 v = fun _ : Fin 1 ↦ ((1 / 2 : ℝ) : UnitAddCircle) := by
        ext j; rw [Fin.eq_zero j]; simp [v]
      have h12 := sinTorusScalar_ofEuclidean v
      rw [hv] at h12
      change (UnitAddTorus.mFourier (Pi.single (0 : Fin 1) (1 : ℤ))
        (fun _ : Fin 1 ↦ ((1 / 2 : ℝ) : UnitAddCircle))).im = 0
      rw [h12, show 2 * π * v.ofLp 0 = π by simp [v]; ring, Real.sin_pi]

/-- `sinTorusVectorField` has a nonempty singular set (containing `0`). -/
theorem nonempty_singSet_sinTorusVectorField : (singSet sinTorusVectorField).Nonempty := by
  rw [singSet_sinTorusVectorField]; exact ⟨0, mem_insert _ _⟩

private def torusCoord (x : UnitAddTorus (Fin 1)) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 (x 0) : ℝ)

private lemma measurable_torusCoord : Measurable torusCoord :=
  measurable_subtype_coe.comp ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp
    (measurable_pi_apply 0))

private lemma torusCoord_mem_Ico (x : UnitAddTorus (Fin 1)) : torusCoord x ∈ Ico (0 : ℝ) 1 := by
  simpa [torusCoord] using (AddCircle.equivIco (1 : ℝ) 0 (x 0)).2

private lemma map_torusCoord_volume :
    Measure.map torusCoord (volume : Measure (UnitAddTorus (Fin 1))) =
      (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1) := by
  let e : UnitAddTorus (Fin 1) ≃ᵐ UnitAddCircle := MeasurableEquiv.funUnique (Fin 1) UnitAddCircle
  have hemp : MeasurePreserving e (volume : Measure (UnitAddTorus (Fin 1)))
      (volume : Measure UnitAddCircle) :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) UnitAddCircle
  have hm1 : Measurable fun θ : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  have hcomp : torusCoord = (fun θ : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)) ∘ e :=
    rfl
  rw [hcomp, ← Measure.map_map hm1 hemp.measurable, hemp.map_eq]
  simpa using AddCircle.map_coe_equivIco_volume (T := (1 : ℝ)) 0

private lemma volume_singleton_unitAddTorus_one (z : UnitAddTorus (Fin 1)) :
    (volume : Measure (UnitAddTorus (Fin 1))) {z} = 0 := by
  have hpre : torusCoord ⁻¹' {torusCoord z} = {z} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro h
      have h0 : AddCircle.equivIco (1 : ℝ) 0 (y 0) = AddCircle.equivIco (1 : ℝ) 0 (z 0) :=
        Subtype.ext h
      ext i; rw [Fin.eq_zero i]; exact (AddCircle.equivIco (1 : ℝ) 0).injective h0
    · rintro rfl; rfl
  have hmap := congrArg (fun μ : Measure ℝ ↦ μ {torusCoord z}) map_torusCoord_volume
  rw [Measure.map_apply measurable_torusCoord (measurableSet_singleton _), hpre] at hmap
  rw [hmap, Measure.restrict_apply (measurableSet_singleton _)]
  exact measure_mono_null inter_subset_left Real.volume_singleton

/-- The singular set of `sinTorusVectorField` has Haar `volume` zero. -/
theorem volume_singSet_sinTorusVectorField :
    (volume : Measure (UnitAddTorus (Fin 1))) (singSet sinTorusVectorField) = 0 := by
  rw [singSet_sinTorusVectorField]
  exact measure_union_null (volume_singleton_unitAddTorus_one _)
    (volume_singleton_unitAddTorus_one _)

end TorusVectorFields

/-! ### Part 3: Counterexamples to Literal Lemma 4.1 and Literal Lemma 4.6 (`arXiv:2510.27216v1`) -/

section ErrataCounterexamples

private lemma volume_torusBall_one (x₀ : UnitAddTorus (Fin 1)) {r : ℝ} (hr : r < 1 / 2) :
    (volume : Measure (UnitAddTorus (Fin 1))) (UnitAddTorus.torusBall x₀ r) =
      ENNReal.ofReal (2 * r) := by
  rw [UnitAddTorus.volume_torusBall x₀ hr]
  have hmp : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) (volume : Measure ℝ) :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hpre : (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) ⁻¹' Ioo (-r) r =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r := by
    ext v
    simp only [mem_preimage, mem_Ioo, Metric.mem_ball, dist_zero_right]
    have hnorm : ‖v‖ = |v.ofLp 0| := by
      have hsq : ‖v‖ ^ 2 = |v.ofLp 0| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
      nlinarith [norm_nonneg v, abs_nonneg (v.ofLp 0)]
    rw [hnorm, abs_lt]
  rw [← hpre, hmp.measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]
  congr 1; ring

/-- **Erratum #1 Counterexample (Lemma 4.1, `arXiv:2510.27216v1`, `main.tex` line 802)**:
The literal statement of Lemma 4.1 assumes only that `ρ : M → (0, 1)` is `μ`-integrable (rather
than `log ρ` being `μ`-integrable). On the compact flat Riemannian manifold `UnitAddTorus (Fin 1)`
with Haar probability measure `volume`, there exists a measurable `ρ : UnitAddTorus (Fin 1) → ℝ`
with `0 < ρ x < 1` everywhere and `Integrable ρ volume` for which NO finite-entropy measurable
countable partition `ξ` satisfies `Metric.diam (ξ.cell x) ≤ ρ x` almost everywhere. -/
theorem erratum_1_lemma_4_1_counterexample :
    ∃ ρ : UnitAddTorus (Fin 1) → ℝ,
      Measurable ρ ∧
      (∀ x, 0 < ρ x ∧ ρ x < 1) ∧
      Integrable ρ (volume : Measure (UnitAddTorus (Fin 1))) ∧
      ¬ ∃ ξ : CountablePartition (UnitAddTorus (Fin 1)),
        ξ.IsMeasurable ∧
        countablePartitionEntropy (volume : Measure (UnitAddTorus (Fin 1))) ξ < ⊤ ∧
        ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 1))), Metric.diam (ξ.cell x) ≤ ρ x := by
  classical
  let a : ℕ → ℝ := fun k ↦ 1 - (2 : ℝ)⁻¹ ^ k
  let J : ℕ → Set ℝ := fun k ↦ Ico (a k) (a (k + 1))
  let I : ℕ → Set (UnitAddTorus (Fin 1)) := fun k ↦ torusCoord ⁻¹' J k
  have hI_meas : ∀ k, MeasurableSet (I k) := fun k ↦
    measurableSet_Ico.preimage measurable_torusCoord
  have hJ_disj : Pairwise fun k l ↦ Disjoint (J k) (J l) := by
    intro k l hne
    wlog hlt : k < l generalizing k l
    · exact (this hne.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)).symm
    refine Set.disjoint_left.2 fun t htk htl ↦ ?_
    have hpow : (2 : ℝ)⁻¹ ^ l ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
    have htk2 : t < 1 - (2 : ℝ)⁻¹ ^ (k + 1) := htk.2
    have htl1 : 1 - (2 : ℝ)⁻¹ ^ l ≤ t := htl.1
    linarith
  have hI_disj : Pairwise fun k l ↦ Disjoint (I k) (I l) := fun k l hne ↦
    (hJ_disj hne).preimage torusCoord
  have hI_cover : ∀ x : UnitAddTorus (Fin 1), ∃ k : ℕ, x ∈ I k := by
    intro x
    have hx := torusCoord_mem_Ico x
    have hex : ∃ k : ℕ, torusCoord x < a (k + 1) := by
      have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htend) (1 - torusCoord x) (sub_pos.2 hx.2)
      refine ⟨N, ?_⟩
      have h1 := hN (N + 1) (Nat.le_succ N)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      dsimp only [a]; linarith
    let k := Nat.find hex
    have hk_ge : a k ≤ torusCoord x := by
      cases hk : k with
      | zero => simpa [a] using hx.1
      | succ m =>
        have hnot : ¬ torusCoord x < a (m + 1) := Nat.find_min hex (show m < k by omega)
        linarith
    exact ⟨k, hk_ge, Nat.find_spec hex⟩
  let val : ℕ → ℝ := fun k ↦ Real.exp (-((2 : ℝ) ^ (k + 2)))
  let ρ : UnitAddTorus (Fin 1) → ℝ := fun x ↦ val (Nat.find (hI_cover x))
  have hρ_on : ∀ k, ∀ x ∈ I k, ρ x = val k := fun k x hx ↦ by
    have hfind : Nat.find (hI_cover x) = k := by
      by_contra hne
      exact Set.disjoint_left.1 (hI_disj hne) (Nat.find_spec (hI_cover x)) hx
    simp only [ρ, hfind]
  have hρ_meas : Measurable ρ := by
    intro s _
    have hpre : ρ ⁻¹' s = ⋃ k : ℕ, if val k ∈ s then I k else ∅ := by
      ext x; simp only [mem_preimage, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := hI_cover x
        rw [hρ_on k x hk] at hx
        exact ⟨k, by simpa [hx] using hk⟩
      · rintro ⟨k, hk⟩
        by_cases hvs : val k ∈ s
        · simp only [hvs, ↓reduceIte] at hk; rwa [hρ_on k x hk]
        · simp only [hvs, ↓reduceIte] at hk; exact hk.elim
    rw [hpre]
    refine MeasurableSet.iUnion fun k ↦ ?_
    split_ifs <;> [exact hI_meas k; exact MeasurableSet.empty]
  have hρ_bounds : ∀ x, 0 < ρ x ∧ ρ x < 1 := fun x ↦ by
    obtain ⟨k, hk⟩ := hI_cover x
    rw [hρ_on k x hk]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
  have hρ_lt_quarter : ∀ x, ρ x < 1 / 4 := fun x ↦ by
    obtain ⟨k, hk⟩ := hI_cover x
    rw [hρ_on k x hk]
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) :=
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hexp4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have hle1 : Real.exp (-((2 : ℝ) ^ (k + 2))) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
    have hlt2 : Real.exp (-4 : ℝ) < 1 / 4 := by
      rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 4)]; linarith
    exact hle1.trans_lt hlt2
  have hρ_int : Integrable ρ (volume : Measure (UnitAddTorus (Fin 1))) :=
    Integrable.of_bound hρ_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hρ_bounds x).1]; exact (hρ_bounds x).2.le)
  refine ⟨ρ, hρ_meas, hρ_bounds, hρ_int, ?_⟩
  rintro ⟨ξ, hξm, hfin, hdiam⟩
  have hcell_pos : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 1))),
      0 < (volume : Measure (UnitAddTorus (Fin 1))).real (ξ.cell x) := by
    let Z : Set (UnitAddTorus (Fin 1)) :=
      ⋃ (n : ℕ) (_ : (volume : Measure (UnitAddTorus (Fin 1))) (ξ.parts n) = 0), ξ.parts n
    have hZ : (volume : Measure (UnitAddTorus (Fin 1))) Z = 0 :=
      measure_iUnion_null fun n ↦ measure_iUnion_null fun hn ↦ hn
    filter_upwards [compl_mem_ae_iff.2 (by simpa using hZ)] with x hx
    have hne0 : (volume : Measure (UnitAddTorus (Fin 1))) (ξ.cell x) ≠ 0 := by
      intro h0
      apply hx
      have hmem : x ∈ ξ.parts (ξ.indexOf x) := by simp
      refine mem_iUnion.2 ⟨ξ.indexOf x, mem_iUnion.2 ⟨?_, hmem⟩⟩
      simpa [CountablePartition.cell_def] using h0
    exact ENNReal.toReal_pos hne0 (measure_ne_top _ _)
  have hinfo_ae : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 1))),
      -Real.log (4 * ρ x) ≤ countableInfoFun (volume : Measure (UnitAddTorus (Fin 1))) ξ x := by
    filter_upwards [hdiam, hcell_pos] with x hdx hpx
    have hsub : ξ.cell x ⊆ UnitAddTorus.torusBall x (2 * ρ x) := by
      intro y hy
      have hdist : dist x y ≤ ρ x := by
        rw [dist_comm]
        exact (Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hy
          (ξ.mem_cell_self x)).trans hdx
      obtain ⟨t, ht_coe, ht_abs⟩ := exists_lift_dist_eq x y
      let v : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ t)
      rw [UnitAddTorus.mem_torusBall_iff]
      refine ⟨v, ?_, ?_⟩
      · have hnv : ‖v‖ = |t| := by
          have hsq : ‖v‖ ^ 2 = |t| ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]; rfl
          nlinarith [norm_nonneg v, abs_nonneg t]
        rw [hnv, ht_abs]; linarith [(hρ_bounds x).1]
      · ext i; rw [Fin.eq_zero i]; simp [v, ht_coe]
    have hvol_le : (volume : Measure (UnitAddTorus (Fin 1))).real (ξ.cell x) ≤ 4 * ρ x := by
      have hm1 : (volume : Measure (UnitAddTorus (Fin 1))) (ξ.cell x) ≤
          ENNReal.ofReal (2 * (2 * ρ x)) :=
        (measure_mono hsub).trans_eq (volume_torusBall_one x (by linarith [hρ_lt_quarter x]))
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm1
      rw [ENNReal.toReal_ofReal (by linarith [(hρ_bounds x).1])] at hreal
      simpa [Measure.real] using hreal.trans_eq (by ring)
    rw [countableInfoFun_def]
    exact neg_le_neg (Real.log_le_log hpx hvol_le)
  have hI_vol : ∀ k : ℕ, (volume : Measure (UnitAddTorus (Fin 1))) (I k) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) := fun k ↦ by
    have hJ_sub : J k ⊆ Ico (0 : ℝ) 1 := fun t ht ↦ by
      have h1 : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
      have ht1 : 1 - (2 : ℝ)⁻¹ ^ k ≤ t := ht.1
      have ht2 : t < 1 - (2 : ℝ)⁻¹ ^ (k + 1) := ht.2
      exact ⟨by linarith, by linarith⟩
    have hmap := congrArg (fun μ : Measure ℝ ↦ μ (J k)) map_torusCoord_volume
    rw [Measure.map_apply measurable_torusCoord measurableSet_Ico,
      Measure.restrict_apply measurableSet_Ico, inter_eq_left.2 hJ_sub, Real.volume_Ico] at hmap
    rw [hmap]; congr 1; dsimp only [a]; ring
  have hterm : ∀ k : ℕ, 1 ≤ k →
      (1 : ℝ≥0∞) ≤ ∫⁻ x in I k,
        ENNReal.ofReal (countableInfoFun (volume : Measure (UnitAddTorus (Fin 1))) ξ x)
          ∂(volume : Measure (UnitAddTorus (Fin 1))) := fun k hk ↦ by
    have hbound_k : ∀ᵐ x ∂((volume : Measure (UnitAddTorus (Fin 1))).restrict (I k)),
        ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ≤
          ENNReal.ofReal (countableInfoFun (volume : Measure (UnitAddTorus (Fin 1))) ξ x) := by
      filter_upwards [ae_restrict_of_ae hinfo_ae, ae_restrict_mem (hI_meas k)] with x hix hxIk
      apply ENNReal.ofReal_le_ofReal
      rw [hρ_on k x hxIk] at hix
      have hlog : -Real.log (4 * val k) = (2 : ℝ) ^ (k + 2) - Real.log 4 := by
        dsimp only [val]; rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring
      have hlog4 : Real.log 4 ≤ (2 : ℝ) ^ (k + 1) :=
        calc Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
          _ = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow_split : (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; ring
      linarith
    calc (1 : ℝ≥0∞)
        = ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow,
              mul_inv_cancel₀ (by norm_num), one_pow, ENNReal.ofReal_one]
      _ = ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
            (volume : Measure (UnitAddTorus (Fin 1))) (I k) := by rw [hI_vol k]
      _ = ∫⁻ _ in I k, ENNReal.ofReal ((2 : ℝ) ^ (k + 1))
            ∂(volume : Measure (UnitAddTorus (Fin 1))) := (setLIntegral_const _ _).symm
      _ ≤ _ := lintegral_mono_ae hbound_k
  have huniv : (⋃ k : ℕ, I k) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]; exact hI_cover x
  have hent_eq : countablePartitionEntropy (volume : Measure (UnitAddTorus (Fin 1))) ξ =
      ∑' k : ℕ, ∫⁻ x in I k,
        ENNReal.ofReal (countableInfoFun (volume : Measure (UnitAddTorus (Fin 1))) ξ x)
          ∂(volume : Measure (UnitAddTorus (Fin 1))) := by
    rw [← lintegral_countableInfoFun volume hξm, ← setLIntegral_univ, ← huniv,
      lintegral_iUnion hI_meas hI_disj]
  have htop : ∀ N : ℕ, (N : ℝ≥0∞) ≤
      countablePartitionEntropy (volume : Measure (UnitAddTorus (Fin 1))) ξ := fun N ↦ by
    rw [hent_eq]
    calc (N : ℝ≥0∞) = ∑ _k ∈ Finset.Ico 1 (N + 1), (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ k ∈ Finset.Ico 1 (N + 1), ∫⁻ x in I k,
            ENNReal.ofReal (countableInfoFun (volume : Measure (UnitAddTorus (Fin 1))) ξ x)
              ∂(volume : Measure (UnitAddTorus (Fin 1))) :=
          Finset.sum_le_sum fun k hk ↦ hterm k (Finset.mem_Ico.1 hk).1
      _ ≤ _ := sum_le_tsum _
  have hent_top : countablePartitionEntropy (volume : Measure (UnitAddTorus (Fin 1))) ξ = ⊤ :=
    eq_top_iff.2 <| le_of_forall_lt fun c hc ↦ by
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hc.ne
      exact hN.trans_le (htop N)
  exact hfin.ne hent_top

private lemma torusArc_props {a b : ℝ} (hab : a < b) :
    let q : ℝ → UnitAddTorus (Fin 1) := fun u _ ↦ (u : UnitAddCircle)
    MeasurableSet (q '' Ico a b) ∧
      (volume : Measure (UnitAddTorus (Fin 1))) (frontier (q '' Ico a b)) = 0 := by
  intro q
  have hq_eq : q = UnitAddTorus.ofEuclidean 1 ∘
      fun u : ℝ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ u) := by
    funext u; ext i; rw [Fin.eq_zero i]; simp [q, UnitAddTorus.ofEuclidean_apply]
  have hq_cont : Continuous q := by
    rw [hq_eq]
    exact (UnitAddTorus.continuous_ofEuclidean 1).comp
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id))
  have hq_open_Ioo : IsOpen (q '' Ioo a b) := by
    have hset : q '' Ioo a b = UnitAddTorus.ofEuclidean 1 ''
        {v : EuclideanSpace ℝ (Fin 1) | v.ofLp 0 ∈ Ioo a b} := by
      ext x; simp only [mem_image, mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ u), hu, by
          ext i; rw [Fin.eq_zero i]; simp [q, UnitAddTorus.ofEuclidean_apply]⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v.ofLp 0, hv, by
          ext i; rw [Fin.eq_zero i]; simp [q, UnitAddTorus.ofEuclidean_apply]⟩
    rw [hset]
    exact (UnitAddTorus.isLocalDiffeomorph_ofEuclidean 1).isOpenMap _
      (isOpen_Ioo.preimage ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous))
  have hIco_union : q '' Ico a b = (q '' Ioo a b) ∪ {q a} := by
    have : Ico a b = Ioo a b ∪ {a} := by
      ext u; simp only [mem_Ico, mem_union, mem_Ioo, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (fun h ↦ Or.inr h.symm) fun h ↦ Or.inl ⟨h, h2⟩,
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩) fun h ↦ ⟨h.ge, h ▸ hab⟩⟩
    rw [this, image_union, image_singleton]
  have hclos : closure (q '' Ico a b) ⊆ q '' Icc a b :=
    closure_minimal (image_mono Ico_subset_Icc_self) (isCompact_Icc.image hq_cont).isClosed
  have hint : q '' Ioo a b ⊆ interior (q '' Ico a b) :=
    interior_maximal (image_mono Ioo_subset_Ico_self) hq_open_Ioo
  have hfront : frontier (q '' Ico a b) ⊆ {q a, q b} := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := hclos hx.1
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · exact mem_insert _ _
    · rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact mem_insert_of_mem _ (mem_singleton _)
      · exact (hx.2 (hint ⟨u, ⟨hgt, hlt⟩, rfl⟩)).elim
  exact ⟨hIco_union ▸ hq_open_Ioo.measurableSet.union (measurableSet_singleton _),
    measure_mono_null hfront (measure_union_null (volume_singleton_unitAddTorus_one _)
      (volume_singleton_unitAddTorus_one _))⟩

/-- **Erratum #2 Counterexample (Lemma 4.6, `arXiv:2510.27216v1`, `main.tex` line 1065)**:
The literal statement of Lemma 4.6 omits the factor `1 / τ` on the left-hand side, writing
`(1 / n) log N_1^μ(δ, nτ, γ, f, X)` instead of `(1 / (nτ)) log N_1^μ(δ, nτ, γ, f, X)`. On
`UnitAddTorus (Fin 1)` with `unitTorusVectorField`, `volume`, `τ = √2`, `δ = 1/2`, `f ≡ -1`, and
the 3-arc zero-boundary partition `[0, 1/3), [1/3, 2/3), [2/3, 1)`, the literal left-hand side is
bounded above by `-√2` while the right-hand side is at least `-1 > -√2`. -/
theorem erratum_2_lemma_4_6_counterexample :
    ∃ (τ : ℝ) (_ : 0 < τ)
      (ξ : Finpartition (Set.univ : Set (UnitAddTorus (Fin 1))))
      (δ : ℝ) (_ : δ ∈ Ioo (0 : ℝ) 1)
      (f : C(UnitAddTorus (Fin 1), ℝ)),
      IsFamilyMeasurePreserving (fun t : ℝ ↦ unitTorusFlow t)
        (volume : Measure (UnitAddTorus (Fin 1))) ∧
      Ergodic (unitTorusFlow τ) (volume : Measure (UnitAddTorus (Fin 1))) ∧
      (volume : Measure (UnitAddTorus (Fin 1))) (singSet unitTorusVectorField) = 0 ∧
      3 ≤ ξ.parts.card ∧
      (∀ C ∈ ξ.parts, MeasurableSet C) ∧
      (∀ C ∈ ξ.parts, (volume : Measure (UnitAddTorus (Fin 1))) (frontier C) = 0) ∧
      ¬ (((1 / τ * dynamicalPartitionEntropy (unitTorusFlow τ) volume ξ +
           ∫ x, f x ∂(volume : Measure (UnitAddTorus (Fin 1))) : ℝ) : EReal) ≤
         ⨆ (γ : ℝ) (_ : γ ∈ Ioi (0 : ℝ)),
           liminf (fun n : ℕ ↦
             (((1 / (n : ℝ)) * Real.log (rescaledMetricSumInf unitTorusVectorField unitTorusFlow
               (rescaledBall1 unitTorusVectorField unitTorusFlow) volume δ ((n : ℝ) * τ) γ f) :
               ℝ) : EReal)) atTop) := by
  classical
  let τ : ℝ := Real.sqrt 2
  have hτ : 0 < τ := Real.sqrt_pos.2 (by norm_num)
  let q : ℝ → UnitAddTorus (Fin 1) := fun u _ ↦ (u : UnitAddCircle)
  let A : Fin 3 → Set (UnitAddTorus (Fin 1)) := fun i ↦
    q '' Ico ((i.val : ℝ) / 3) (((i.val : ℝ) + 1) / 3)
  have hq_inj : InjOn q (Ico (0 : ℝ) (0 + 1)) := fun u hu v hv huv ↦
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hu hv).1 (congrFun huv 0)
  have hA_sub : ∀ (i : Fin 3),
      Ico ((i.val : ℝ) / 3) (((i.val : ℝ) + 1) / 3) ⊆ Ico (0 : ℝ) (0 + 1) :=
    fun i u hu ↦ by
      have hi : (i.val : ℝ) + 1 ≤ 3 := by exact_mod_cast i.isLt
      exact ⟨le_trans (by positivity) hu.1, lt_of_lt_of_le hu.2 (by linarith)⟩
  have hA_disj : Pairwise fun i j : Fin 3 ↦ Disjoint (A i) (A j) := by
    intro i j hij
    wlog hlt : i.val < j.val generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
        (fun h ↦ hij (Fin.ext h.symm)))).symm
    refine Set.disjoint_left.2 fun x hxi hxj ↦ ?_
    obtain ⟨u, hu, rfl⟩ := hxi
    obtain ⟨v, hv, hvu⟩ := hxj
    have heq : u = v := hq_inj (hA_sub i hu) (hA_sub j hv) hvu.symm
    have hstep : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
    linarith [hu.2, hv.1]
  have hA_ne : ∀ i : Fin 3, (A i).Nonempty := fun i ↦
    ⟨q ((i.val : ℝ) / 3), (i.val : ℝ) / 3, ⟨le_rfl, by linarith⟩, rfl⟩
  have hA_inj : Function.Injective A := fun i j hij ↦ by
    by_contra hne
    have hd : Disjoint (A i) (A j) := hA_disj hne
    rw [hij] at hd
    exact (hA_ne j).ne_empty (Set.bot_eq_empty ▸ disjoint_self.1 hd)
  let ξ : Finpartition (Set.univ : Set (UnitAddTorus (Fin 1))) :=
    Finpartition.ofErase (Finset.univ.image A)
      (Finset.supIndep_iff_pairwiseDisjoint.2 fun s hs t ht hst ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs)
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
        exact hA_disj fun h ↦ hst (by rw [h]))
      (by
        rw [Finset.sup_id_set_eq_sUnion]; ext x
        simp only [mem_sUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
          exists_exists_eq_and, mem_univ, iff_true]
        have hx := torusCoord_mem_Ico x
        have hqx : q (torusCoord x) = x := by
          ext i; rw [Fin.eq_zero i]; simp [q, torusCoord]
        by_cases h1 : torusCoord x < 1 / 3
        · exact ⟨0, torusCoord x, ⟨by simpa using hx.1, by simpa using h1⟩, hqx⟩
        · by_cases h2 : torusCoord x < 2 / 3
          · exact ⟨1, torusCoord x, ⟨by simp; linarith, by simp; linarith⟩, hqx⟩
          · exact ⟨2, torusCoord x, ⟨by simp; linarith, by simp; linarith [hx.2]⟩, hqx⟩)
  have hξ_card : 3 ≤ ξ.parts.card := by
    calc 3 = ((Finset.univ : Finset (Fin 3)).image A).card := by
          rw [Finset.card_image_of_injective _ hA_inj]; simp
      _ ≤ ξ.parts.card := Finset.card_le_card (Finset.image_subset_iff.2 fun i _ ↦ by
          rw [Finpartition.ofErase_parts, Finset.mem_erase, Finset.mem_image]
          exact ⟨(hA_ne i).ne_empty, i, Finset.mem_univ _, rfl⟩)
  have hξ_meas : ∀ C ∈ ξ.parts, MeasurableSet C := fun C hC ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hC).2
    exact (torusArc_props (by linarith : (i.val : ℝ) / 3 < ((i.val : ℝ) + 1) / 3)).1
  have hξ_front : ∀ C ∈ ξ.parts,
      (volume : Measure (UnitAddTorus (Fin 1))) (frontier C) = 0 := fun C hC ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hC).2
    exact (torusArc_props (by linarith : (i.val : ℝ) / 3 < ((i.val : ℝ) + 1) / 3)).2
  let δ : ℝ := 1 / 2
  have hδ : δ ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let f : C(UnitAddTorus (Fin 1), ℝ) := ContinuousMap.const (UnitAddTorus (Fin 1)) (-1 : ℝ)
  refine ⟨τ, hτ, ξ, δ, hδ, f, isFamilyMeasurePreserving_unitTorusFlow,
    ergodic_unitTorusFlow_sqrt_two, by rw [singSet_unitTorusVectorField, measure_empty],
    hξ_card, hξ_meas, hξ_front, ?_⟩
  intro hineq
  have hsup_le : (⨆ (γ : ℝ) (_ : γ ∈ Ioi (0 : ℝ)),
      liminf (fun n : ℕ ↦
        (((1 / (n : ℝ)) * Real.log (rescaledMetricSumInf unitTorusVectorField unitTorusFlow
          (rescaledBall1 unitTorusVectorField unitTorusFlow) volume δ ((n : ℝ) * τ) γ f) :
          ℝ) : EReal)) atTop) ≤ ((-τ : ℝ) : EReal) := by
    refine iSup₂_le fun γ hγ ↦ ?_
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x : UnitAddTorus (Fin 1) ↦
      Metric.ball x γ) (fun _ ↦ Metric.isOpen_ball)
      fun x _ ↦ mem_iUnion.2 ⟨x, Metric.mem_ball_self hγ⟩
    have hFne : F.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 := hF (mem_univ (0 : UnitAddTorus (Fin 1)))
      simp [hemp] at h0
    have hFcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.2 hFne.card_pos
    have hball_sub : ∀ x : UnitAddTorus (Fin 1), ∀ t : ℝ,
        Metric.ball x γ ⊆ rescaledBall1 unitTorusVectorField unitTorusFlow x t γ := by
      intro x t y hy
      rw [mem_rescaledBall1_iff]
      intro s _
      rw [unitTorusFlow_def, vectorFieldFlow_unitTorusVectorField,
        vectorFieldFlow_unitTorusVectorField, norm_unitTorusVectorField, mul_one,
        dist_unitAddTorus_one]
      change dist (x 0 + (s : UnitAddCircle)) (y 0 + (s : UnitAddCircle)) < γ
      rw [dist_add_right, ← dist_unitAddTorus_one, dist_comm]
      exact hy
    have hev : ∀ᶠ n : ℕ in atTop,
        (((1 / (n : ℝ)) * Real.log (rescaledMetricSumInf unitTorusVectorField unitTorusFlow
          (rescaledBall1 unitTorusVectorField unitTorusFlow) volume δ ((n : ℝ) * τ) γ f) :
          ℝ) : EReal) ≤
        ((Real.log (F.card : ℝ) / (n : ℝ) - τ : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
      have hFmem : F ∈ rescaledCoverFamily unitTorusVectorField
          (rescaledBall1 unitTorusVectorField unitTorusFlow) volume δ ((n : ℝ) * τ) γ := by
        rw [mem_rescaledCoverFamily_iff]
        refine ⟨by rw [singSet_unitTorusVectorField]; simp, ?_⟩
        rw [Set.eq_univ_of_univ_subset
            (hF.trans (iUnion₂_mono fun x _ ↦ hball_sub x ((n : ℝ) * τ))),
          measure_univ]
        exact ENNReal.ofReal_lt_one.2 (by norm_num [δ])
      have hpos : 0 < rescaledMetricSumInf unitTorusVectorField unitTorusFlow
          (rescaledBall1 unitTorusVectorField unitTorusFlow) volume δ ((n : ℝ) * τ) γ f :=
        (Real.exp_pos _).trans_le (exp_neg_norm_le_rescaledMetricSumInf
          (mul_nonneg hn_pos.le hτ.le) ⟨F, hFmem⟩ f)
      have hbdd : BddBelow ((fun G : Finset (UnitAddTorus (Fin 1)) ↦
          ∑ x ∈ G, Real.exp (∫ s in (0 : ℝ)..((n : ℝ) * τ), f (unitTorusFlow s x))) ''
          rescaledCoverFamily unitTorusVectorField
            (rescaledBall1 unitTorusVectorField unitTorusFlow) volume δ ((n : ℝ) * τ) γ) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨G, _, rfl⟩
        exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
      have hsum_le : rescaledMetricSumInf unitTorusVectorField unitTorusFlow
          (rescaledBall1 unitTorusVectorField unitTorusFlow) volume δ ((n : ℝ) * τ) γ f ≤
          (F.card : ℝ) * Real.exp (-((n : ℝ) * τ)) := by
        rw [rescaledMetricSumInf_def]
        refine (csInf_le hbdd ⟨F, hFmem, rfl⟩).trans_eq ?_
        simp [f, Finset.sum_const, nsmul_eq_mul]
      have hlog := Real.log_le_log hpos hsum_le
      rw [Real.log_mul hFcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (one_div_nonneg.2 hn_pos.le)
      have halg : (1 / (n : ℝ)) * (Real.log (F.card : ℝ) + -((n : ℝ) * τ)) =
          Real.log (F.card : ℝ) / (n : ℝ) - τ := by field_simp [hn_pos.ne']; ring
      rw [halg] at hmul
      exact EReal.coe_le_coe_iff.2 hmul
    have htend : Tendsto (fun n : ℕ ↦ ((Real.log (F.card : ℝ) / (n : ℝ) - τ : ℝ) : EReal))
        atTop (𝓝 ((-τ : ℝ) : EReal)) := by
      rw [EReal.tendsto_coe]
      simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).sub
        (tendsto_const_nhds (x := τ))
    exact (Filter.liminf_le_liminf hev).trans_eq htend.liminf_eq
  have hlhs_ge : ((-1 : ℝ) : EReal) ≤
      ((1 / τ * dynamicalPartitionEntropy (unitTorusFlow τ) volume ξ +
        ∫ x, f x ∂(volume : Measure (UnitAddTorus (Fin 1))) : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff]
    have hent_nn : 0 ≤ 1 / τ * dynamicalPartitionEntropy (unitTorusFlow τ) volume ξ :=
      mul_nonneg (one_div_nonneg.2 hτ.le) (dynamicalPartitionEntropy_nonneg _ _)
    have hint_f : ∫ x, f x ∂(volume : Measure (UnitAddTorus (Fin 1))) = -1 := by simp [f]
    linarith
  have hcontra : ((-1 : ℝ) : EReal) ≤ ((-τ : ℝ) : EReal) := hlhs_ge.trans (hineq.trans hsup_le)
  rw [EReal.coe_le_coe_iff] at hcontra
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

end ErrataCounterexamples

/-! ### Part 4: Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Joint intended-domain non-vacuity witness for singular flows**: on the compact flat
Riemannian manifold `UnitAddTorus (Fin 1)`, the smooth singular vector field `sinTorusVectorField`
has nonempty singular set `{0, 1/2}` of Haar measure zero and satisfies Proposition 2.1 (bounded
variation of `rescaledVar2` and `rescaledVar3`), Theorem 1.1 (coincidence of all three rescaled
metric pressures), Theorem 1.3 (coincidence of all six rescaled topological pressures), and
Theorem 1.4 (partial variational principle) for every continuous observable `f` and `δ ∈ (0, 1)`. -/
theorem witness_singular_flow_boundedVariation_and_thm_1_1 :
    (singSet sinTorusVectorField).Nonempty ∧
    (volume : Measure (UnitAddTorus (Fin 1))) (singSet sinTorusVectorField) = 0 ∧
    (∀ f : C(UnitAddTorus (Fin 1), ℝ),
      let ϕ := vectorFieldFlow (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
        sinTorusVectorField contMDiff_sinTorusVectorField
      Tendsto (fun ε : ℝ ↦ limsup (fun t : ℝ ↦
        ((rescaledVar2 sinTorusVectorField ϕ f t ε / t : ℝ) : EReal)) atTop) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε : ℝ ↦ limsup (fun t : ℝ ↦
        ((rescaledVar3 sinTorusVectorField ϕ f t ε / t : ℝ) : EReal)) atTop) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ (f : C(UnitAddTorus (Fin 1), ℝ)) {δ : ℝ}, δ ∈ Ioo (0 : ℝ) 1 →
      let ϕ := vectorFieldFlow (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
        sinTorusVectorField contMDiff_sinTorusVectorField
      upperPressureLim (fun t ε ↦ rescaledMetricSumInf sinTorusVectorField ϕ
          (rescaledBall1 sinTorusVectorField ϕ) volume δ t ε f) =
        upperPressureLim (fun t ε ↦ rescaledMetricSumInf sinTorusVectorField ϕ
          (rescaledBall2 sinTorusVectorField ϕ) volume δ t ε f) ∧
      upperPressureLim (fun t ε ↦ rescaledMetricSumInf sinTorusVectorField ϕ
          (rescaledBall2 sinTorusVectorField ϕ) volume δ t ε f) =
        upperPressureLim (fun t ε ↦ rescaledMetricSumInf sinTorusVectorField ϕ
          (rescaledBall3 sinTorusVectorField ϕ) volume δ t ε f) ∧
      lowerPressureLim (fun t ε ↦ rescaledMetricSumInf sinTorusVectorField ϕ
          (rescaledBall1 sinTorusVectorField ϕ) volume δ t ε f) =
        lowerPressureLim (fun t ε ↦ rescaledMetricSumInf sinTorusVectorField ϕ
          (rescaledBall2 sinTorusVectorField ϕ) volume δ t ε f) ∧
      lowerPressureLim (fun t ε ↦ rescaledMetricSumInf sinTorusVectorField ϕ
          (rescaledBall2 sinTorusVectorField ϕ) volume δ t ε f) =
        lowerPressureLim (fun t ε ↦ rescaledMetricSumInf sinTorusVectorField ϕ
          (rescaledBall3 sinTorusVectorField ϕ) volume δ t ε f)) ∧
    (∀ f : C(UnitAddTorus (Fin 1), ℝ),
      let ϕ := vectorFieldFlow (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
        sinTorusVectorField contMDiff_sinTorusVectorField
      rescaledSpanPressure sinTorusVectorField ϕ (rescaledBall1 sinTorusVectorField ϕ) f =
        rescaledSpanPressure sinTorusVectorField ϕ (rescaledBall2 sinTorusVectorField ϕ) f ∧
      rescaledSpanPressure sinTorusVectorField ϕ (rescaledBall2 sinTorusVectorField ϕ) f =
        rescaledSpanPressure sinTorusVectorField ϕ (rescaledBall3 sinTorusVectorField ϕ) f ∧
      rescaledSpanPressure sinTorusVectorField ϕ (rescaledBall3 sinTorusVectorField ϕ) f =
        rescaledSepPressure sinTorusVectorField ϕ (rescaledBall1 sinTorusVectorField ϕ) f ∧
      rescaledSepPressure sinTorusVectorField ϕ (rescaledBall1 sinTorusVectorField ϕ) f =
        rescaledSepPressure sinTorusVectorField ϕ (rescaledBall2 sinTorusVectorField ϕ) f ∧
      rescaledSepPressure sinTorusVectorField ϕ (rescaledBall2 sinTorusVectorField ϕ) f =
        rescaledSepPressure sinTorusVectorField ϕ (rescaledBall3 sinTorusVectorField ϕ) f) ∧
    (∀ f : C(UnitAddTorus (Fin 1), ℝ),
      let ϕ := vectorFieldFlow (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
        sinTorusVectorField contMDiff_sinTorusVectorField
      (⨆ (μ : Measure (UnitAddTorus (Fin 1))) (_ : IsProbabilityMeasure μ)
          (_ : μ (singSet sinTorusVectorField) = 0),
        rescaledMetricPressure sinTorusVectorField ϕ μ f) ≤
        rescaledTopPressure sinTorusVectorField ϕ f) := by
  have : IsRiemannianManifold (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) (UnitAddTorus (Fin 1)) :=
    isRiemannianManifold_unitAddTorus_one
  refine ⟨nonempty_singSet_sinTorusVectorField, volume_singSet_sinTorusVectorField,
    fun f ↦ prop_2_1_bounded_variation sinTorusVectorField contMDiff_sinTorusVectorField f,
    fun f {δ} hδ ↦ theorem_1_1_rescaled_metric_pressure_eq sinTorusVectorField
      contMDiff_sinTorusVectorField volume volume_singSet_sinTorusVectorField f hδ,
    fun f ↦ theorem_1_3_rescaled_top_pressure_eq sinTorusVectorField
      contMDiff_sinTorusVectorField f,
    fun f ↦ theorem_1_4_partial_variational_principle sinTorusVectorField
      contMDiff_sinTorusVectorField f⟩

/-- **Joint intended-domain non-vacuity witness for ergodic flows (Theorem 1.2 & Appendix A)**:
on `UnitAddTorus (Fin 1)` with `unitTorusVectorField`, `unitTorusFlow`, Haar probability measure
`volume`, and constant potential `f ≡ 1`, we have `unitTorusFlow 1 = id`, `h_volume(ϕ_1) = 0`, and
all of Theorem 1.2 (all six rescaled pressures and `rescaledMetricPressure`), Proposition A.1
(`HasBoundedVariation`), and Theorem A.4 (reparametrized Katok formula) hold with exact pressure
value `1`. -/
theorem witness_ergodic_flow_katok_and_appendix_A :
    let f : C(UnitAddTorus (Fin 1), ℝ) := ContinuousMap.const (UnitAddTorus (Fin 1)) (1 : ℝ)
    let δ : ℝ := 1 / 2
    (upperPressureLim (fun t ε ↦ rescaledMetricSumInf unitTorusVectorField unitTorusFlow
        (rescaledBall1 unitTorusVectorField unitTorusFlow) volume δ t ε f) = (1 : EReal) ∧
     lowerPressureLim (fun t ε ↦ rescaledMetricSumInf unitTorusVectorField unitTorusFlow
        (rescaledBall1 unitTorusVectorField unitTorusFlow) volume δ t ε f) = (1 : EReal)) ∧
    (upperPressureLim (fun t ε ↦ rescaledMetricSumInf unitTorusVectorField unitTorusFlow
        (rescaledBall2 unitTorusVectorField unitTorusFlow) volume δ t ε f) = (1 : EReal) ∧
     lowerPressureLim (fun t ε ↦ rescaledMetricSumInf unitTorusVectorField unitTorusFlow
        (rescaledBall2 unitTorusVectorField unitTorusFlow) volume δ t ε f) = (1 : EReal)) ∧
    (upperPressureLim (fun t ε ↦ rescaledMetricSumInf unitTorusVectorField unitTorusFlow
        (rescaledBall3 unitTorusVectorField unitTorusFlow) volume δ t ε f) = (1 : EReal) ∧
     lowerPressureLim (fun t ε ↦ rescaledMetricSumInf unitTorusVectorField unitTorusFlow
        (rescaledBall3 unitTorusVectorField unitTorusFlow) volume δ t ε f) = (1 : EReal)) ∧
    rescaledMetricPressure unitTorusVectorField unitTorusFlow volume f = (1 : EReal) ∧
    HasBoundedVariation unitTorusFlow f ∧
    (upperPressureLim (fun t ε ↦ reparamMetricSumInf unitTorusFlow volume δ t ε f) = (1 : EReal) ∧
     lowerPressureLim (fun t ε ↦ reparamMetricSumInf unitTorusFlow volume δ t ε f) =
       (1 : EReal)) := by
  have : IsRiemannianManifold (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) (UnitAddTorus (Fin 1)) :=
    isRiemannianManifold_unitAddTorus_one
  let f : C(UnitAddTorus (Fin 1), ℝ) := ContinuousMap.const (UnitAddTorus (Fin 1)) (1 : ℝ)
  have hδ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsing : (volume : Measure (UnitAddTorus (Fin 1))) (singSet unitTorusVectorField) = 0 := by
    rw [singSet_unitTorusVectorField, measure_empty]
  have hno : ∀ x : UnitAddTorus (Fin 1), ∃ t : ℝ, unitTorusFlow t x ≠ x := by
    intro x
    refine ⟨1 / 2, fun h ↦ ?_⟩
    rw [unitTorusFlow_def, vectorFieldFlow_unitTorusVectorField] at h
    have h0 : x 0 + ((1 / 2 : ℝ) : UnitAddCircle) = x 0 := congrFun h 0
    have hzero : ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by simpa using h0
    have hnorm : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
      simpa using AddCircle.norm_half_period_eq (p := (1 : ℝ))
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  have htime1 : unitTorusFlow 1 = id := by
    funext x
    rw [unitTorusFlow_def, vectorFieldFlow_unitTorusVectorField]
    ext i
    simp [AddCircle.coe_period]
  have hval : (kolmogorovSinaiEntropy (unitTorusFlow 1) volume).toEReal +
      ((∫ x, f x ∂(volume : Measure (UnitAddTorus (Fin 1))) : ℝ) : EReal) = (1 : EReal) := by
    rw [htime1, kolmogorovSinaiEntropy_id]
    simp [f]
  have h12 := theorem_1_2_katok_formula unitTorusVectorField contMDiff_unitTorusVectorField volume
    isFamilyErgodic_unitTorusFlow hsing integrable_log_norm_unitTorusVectorField f hδ
  have hmp := theorem_1_2_rescaledMetricPressure_eq unitTorusVectorField
    contMDiff_unitTorusVectorField volume isFamilyErgodic_unitTorusFlow hsing
    integrable_log_norm_unitTorusVectorField f
  have hbv := prop_A_1_hasBoundedVariation unitTorusFlow hno f
  have ha4 := theorem_A_4_reparam_katok_formula unitTorusFlow hno volume
    isFamilyErgodic_unitTorusFlow f hδ
  dsimp only at h12
  rw [← unitTorusFlow_def, hval] at h12 hmp
  rw [hval] at ha4
  exact ⟨h12.1, h12.2.1, h12.2.2, hmp, hbv, ha4⟩

end NonVacuityWitnesses

end Papers.arxiv_2510_27216
