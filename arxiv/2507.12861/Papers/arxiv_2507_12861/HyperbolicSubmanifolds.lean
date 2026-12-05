module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A note on helices in the
   Euclidean space and in the hyperbolic space", arXiv:2507.12861 (v1),
   https://arxiv.org/abs/2507.12861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12861.HyperbolicGeometry
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Riemannian Helices, Full 6-Dimensional Killing Algebra, Horospheres, and Vertical Planes in `ℍ³`

Intrinsic Riemannian characterization of hyperbolic general helices, the 6-dimensional Killing
Lie algebra basis of `ℍ³` (together with the refutation of the two truncated inversion fields in
line 195 of `helix-space-for-arxiv.tex`), total umbilicity and mean curvature `1` of horospheres
`ℋ_c = {z = c}`, and total geodesicity of vertical planes `{a x + b y = d}` in Section 3 of
Rafael López, "A note on helices in the Euclidean space and in the hyperbolic space"
(`arXiv:2507.12861v1`).
-/

public section

open Bundle CovariantDerivative Manifold Set VectorField
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2507_12861

private def proj0L : ModelH3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)

private def proj1L : ModelH3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (1 : Fin 2)).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)

private def proj2L : ModelH3 →L[ℝ] ℝ :=
  WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ

private theorem proj0L_apply (v : ModelH3) : proj0L v = v.fst 0 := by simp [proj0L]
private theorem proj1L_apply (v : ModelH3) : proj1L v = v.fst 1 := by simp [proj1L]
private theorem proj2L_apply (v : ModelH3) : proj2L v = v.snd := by simp [proj2L]

private theorem coordX_eq (p : H3) : coordX p = (p : ModelH3).fst 0 := by
  simpa only [fst_mkModel_zero] using congrArg (fun v : ModelH3 ↦ v.fst 0) (mkModel_coord p)

private theorem coordY_eq (p : H3) : coordY p = (p : ModelH3).fst 1 := by
  simpa only [fst_mkModel_one] using congrArg (fun v : ModelH3 ↦ v.fst 1) (mkModel_coord p)

private theorem coordZ_eq_height (p : H3) : coordZ p = TauCeti.UpperHalfSpace.height p :=
  (snd_coe_eq_coordZ p).symm.trans (TauCeti.UpperHalfSpace.snd_coe p)

private theorem deriv_coordZ_comp {γ : ℝ → H3} {t : ℝ}
    (hγ : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) t) :
    deriv (coordZ ∘ γ) t = (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t).snd := by
  have hz_eq : coordZ ∘ γ = proj2L ∘ (TauCeti.UpperHalfSpace.coe ∘ γ) := by
    ext r; simp [proj2L_apply, ← snd_coe_eq_coordZ]
  rw [hz_eq]; exact (proj2L.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv

/-! ### Intrinsic Riemannian characterization of hyperbolic general helices -/

/-- Reading `TauCeti.Manifold.curveVelocity` of a differentiable curve `γ : ℝ → H3` in the upper
half-space model yields the Euclidean derivative `deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s`. -/
theorem tangentSpaceCastModel_curveVelocity {γ : ℝ → H3} {s : ℝ}
    (hγ : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s) :
    tangentSpaceCastModel 𝓘(ℝ, ModelH3) (γ s)
        (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ModelH3) γ s) =
      deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s := by
  have hchart : extChartAt 𝓘(ℝ, ModelH3) (γ s) ∘ γ = TauCeti.UpperHalfSpace.coe ∘ γ := by
    ext r; exact TauCeti.UpperHalfSpace.chartAt_apply (γ s) (γ r)
  have hγ_cont : ContinuousAt γ s := by
    let φ := chartAt ModelH3 (γ s)
    have hφ_eq : (φ ∘ γ) = TauCeti.UpperHalfSpace.coe ∘ γ :=
      funext fun r ↦ TauCeti.UpperHalfSpace.chartAt_apply (γ s) (γ r)
    have hφγ : ContinuousAt (φ ∘ γ) s := by rw [hφ_eq]; exact hγ.continuousAt
    refine (ContinuousAt.comp (g := φ.symm) (f := φ ∘ γ)
      (φ.continuousAt_symm (φ.map_source (mem_chart_source ModelH3 (γ s)))) hφγ).congr ?_
    filter_upwards [hφγ.eventually
      (φ.open_target.mem_nhds (φ.map_source (mem_chart_source ModelH3 (γ s))))] with t ht
    exact TauCeti.UpperHalfSpace.coe_injective
      (by simpa [φ, TauCeti.UpperHalfSpace.chartAt_apply] using φ.right_inv ht)
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) γ s := by
    refine (mdifferentiableAt_iff γ s).2 ⟨hγ_cont, ?_⟩
    have hw : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) s γ = TauCeti.UpperHalfSpace.coe ∘ γ := by
      ext r; simp [writtenInExtChartAt, TauCeti.UpperHalfSpace.chartAt_apply]
    rw [hw]; simpa using hγ.differentiableWithinAt
  have hd := (TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd)).deriv
  rw [hchart] at hd; exact hd.symm

/-- For any curve `γ : ℝ → H3` and open set `I : Set ℝ`, `C^n` regularity in the upper half-space
coordinate embedding `TauCeti.UpperHalfSpace.coe ∘ γ` is equivalent to `C^n` manifold regularity
`ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) n γ I`. -/
theorem contDiffOn_coe_iff_contMDiffOn {n : ℕ∞ω} {γ : ℝ → H3} {I : Set ℝ} (hI : IsOpen I) :
    ContDiffOn ℝ n (TauCeti.UpperHalfSpace.coe ∘ γ) I ↔
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) n γ I := by
  constructor
  · intro hγ s hs
    rw [contMDiffWithinAt_iff]
    have hcont : ContinuousAt γ s := by
      let φ := chartAt ModelH3 (γ s)
      have hφ_eq : φ ∘ γ = TauCeti.UpperHalfSpace.coe ∘ γ :=
        funext fun r ↦ TauCeti.UpperHalfSpace.chartAt_apply (γ s) (γ r)
      have hφγ : ContinuousAt (φ ∘ γ) s := by
        rw [hφ_eq]
        exact hγ.continuousOn.continuousAt (hI.mem_nhds hs)
      refine (ContinuousAt.comp (g := φ.symm) (f := φ ∘ γ)
        (φ.continuousAt_symm (φ.map_source (mem_chart_source ModelH3 (γ s)))) hφγ).congr ?_
      filter_upwards [hφγ.eventually
        (φ.open_target.mem_nhds (φ.map_source (mem_chart_source ModelH3 (γ s))))] with t ht
      exact TauCeti.UpperHalfSpace.coe_injective
        (by simpa [φ, TauCeti.UpperHalfSpace.chartAt_apply] using φ.right_inv ht)
    refine ⟨hcont.continuousWithinAt, ?_⟩
    have hcomp : (↑(extChartAt 𝓘(ℝ, ModelH3) (γ s)) ∘ γ ∘ ↑(extChartAt 𝓘(ℝ, ℝ) s).symm) =
        TauCeti.UpperHalfSpace.coe ∘ γ := by
      ext r
      simp [TauCeti.UpperHalfSpace.chartAt_apply]
    rw [hcomp]
    simpa using hγ s hs
  · intro hγ
    have hcoe_md : ContMDiff 𝓘(ℝ, ModelH3) 𝓘(ℝ, ModelH3) n TauCeti.UpperHalfSpace.coe :=
      TauCeti.UpperHalfSpace.contMDiff_coe.of_le le_top
    exact contMDiffOn_iff_contDiffOn.1 (hcoe_md.comp_contMDiffOn hγ)

/-- A curve `γ : ℝ → H3` on an open set `I` is a general helix with axis field `X` and angle `θ`
(`IsHypGeneralHelixOn`) if and only if it is `C²`, has unit Riemannian speed, `X ∘ γ` has constant
Riemannian norm, and `⟪X(γ(s)), γ'(s)⟫ = ‖X(γ(s))‖ cos θ` for all `s ∈ I`. -/
theorem isHypGeneralHelixOn_iff_riemannian {γ : ℝ → H3}
    {X : Π p : H3, TangentSpace 𝓘(ℝ, ModelH3) p} {I : Set ℝ} (hI : IsOpen I) {θ : ℝ} :
    IsHypGeneralHelixOn γ (fun p ↦ tangentSpaceCastModel 𝓘(ℝ, ModelH3) p (X p)) I θ ↔
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) 2 γ I ∧
        (∀ s ∈ I, ‖TauCeti.Manifold.curveVelocity 𝓘(ℝ, ModelH3) γ s‖ = 1) ∧
        (∃ c : ℝ, 0 ≤ c ∧ ∀ s ∈ I, ‖X (γ s)‖ = c) ∧
        ∀ s ∈ I,
          inner ℝ (X (γ s)) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ModelH3) γ s) =
            ‖X (γ s)‖ * Real.cos θ := by
  rw [isHypGeneralHelixOn_iff, contDiffOn_coe_iff_contMDiffOn hI]
  refine and_congr_right fun hmd ↦ ?_
  have hcd : ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) I :=
    (contDiffOn_coe_iff_contMDiffOn hI).2 hmd
  have hγ : ∀ s ∈ I, DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s := fun s hs ↦
    (hcd.differentiableOn (by norm_num) s hs).differentiableAt (hI.mem_nhds hs)
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact forall₂_congr fun s hs ↦ by
      rw [← tangentSpaceCastModel_curveVelocity (hγ s hs), hypNorm_eq_norm]
  · exact exists_congr fun c ↦ and_congr_right fun _ ↦
      forall₂_congr fun s _ ↦ by rw [hypNorm_eq_norm]
  · exact forall₂_congr fun s hs ↦ by
      rw [← tangentSpaceCastModel_curveVelocity (hγ s hs), hypInner_eq_inner, hypNorm_eq_norm]

/-! ### Smooth model vector fields and the Killing equation on `H3` -/

private def fieldOfModel (F : ModelH3 → ModelH3) (p : H3) : TangentSpace 𝓘(ℝ, ModelH3) p :=
  (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).symm (F (p : ModelH3))

private theorem fieldOfModel_eq_sum (F : ModelH3 → ModelH3) :
    fieldOfModel F =
      ∑ i, (fun y : H3 ↦ (Module.finBasis ℝ ModelH3).coord i (F (y : ModelH3))) •
        TauCeti.UpperHalfSpace.constantField (Module.finBasis ℝ ModelH3 i) := by
  ext y; rw [fieldOfModel, Finset.sum_apply]
  simp only [Pi.smul_apply', TauCeti.UpperHalfSpace.constantField_apply, ← map_smul, ← map_sum,
    Module.Basis.coord_apply, (Module.finBasis ℝ ModelH3).sum_repr]

private theorem contMDiff_fieldCoeff {F : ModelH3 → ModelH3} (hF : ContDiff ℝ (∞ : ℕ∞ω) F)
    (i : Fin (Module.finrank ℝ ModelH3)) :
    ContMDiff 𝓘(ℝ, ModelH3) 𝓘(ℝ) (∞ : ℕ∞ω)
      (fun y : H3 ↦ (Module.finBasis ℝ ModelH3).coord i (F (y : ModelH3))) := by
  let ψ : ModelH3 → ℝ := fun p ↦ (Module.finBasis ℝ ModelH3).coord i (F p)
  have hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ :=
    (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ ModelH3).coord i)).contDiff.comp hF
  exact (contMDiff_iff_contDiff.2 hψ).comp
    (TauCeti.UpperHalfSpace.contMDiff_coe.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top))

private theorem contMDiff_sum_sections {ι : Type*} (s : Finset ι)
    (term : ι → Π y : H3, TangentSpace 𝓘(ℝ, ModelH3) y)
    (hterm : ∀ i ∈ s, ContMDiff 𝓘(ℝ, ModelH3) (𝓘(ℝ, ModelH3).prod 𝓘(ℝ, ModelH3)) ∞
      (fun y : H3 ↦ (⟨y, term i y⟩ : TangentBundle 𝓘(ℝ, ModelH3) H3))) :
    ContMDiff 𝓘(ℝ, ModelH3) (𝓘(ℝ, ModelH3).prod 𝓘(ℝ, ModelH3)) ∞
      (fun y : H3 ↦ (⟨y, (∑ i ∈ s, term i) y⟩ : TangentBundle 𝓘(ℝ, ModelH3) H3)) := by
  classical
  induction s using Finset.induction with
  | empty => exact (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ModelH3))).congr fun _ ↦ rfl
  | @insert a s ha ih =>
    have h1 :
        (fun y : H3 ↦ (⟨y, (∑ i ∈ insert a s, term i) y⟩ : TangentBundle 𝓘(ℝ, ModelH3) H3)) =
        (fun y : H3 ↦ (⟨y, (term a + ∑ i ∈ s, term i) y⟩ : TangentBundle 𝓘(ℝ, ModelH3) H3)) := by
      ext y <;> simp [Finset.sum_insert ha]
    rw [h1]
    exact (hterm a (Finset.mem_insert_self a s)).add_section
      (ih fun i hi ↦ hterm i (Finset.mem_insert_of_mem hi))

private theorem contMDiff_fieldOfModel {F : ModelH3 → ModelH3} (hF : ContDiff ℝ ∞ F) :
    ContMDiff 𝓘(ℝ, ModelH3) (𝓘(ℝ, ModelH3).prod 𝓘(ℝ, ModelH3)) ∞
      (fun y : H3 ↦ (⟨y, fieldOfModel F y⟩ : TangentBundle 𝓘(ℝ, ModelH3) H3)) := by
  rw [fieldOfModel_eq_sum]
  exact contMDiff_sum_sections Finset.univ
    (fun i ↦ (fun y : H3 ↦ (Module.finBasis ℝ ModelH3).coord i (F (y : ModelH3))) •
      TauCeti.UpperHalfSpace.constantField (Module.finBasis ℝ ModelH3 i))
    fun i _ ↦ (contMDiff_fieldCoeff hF i).smul_section
      (TauCeti.UpperHalfSpace.contMDiff_constantField _)

private theorem inner_leviCivitaConnection_fieldOfModel_self {F : ModelH3 → ModelH3}
    (hF : ContDiff ℝ ∞ F) (x : H3) (u : TangentSpace 𝓘(ℝ, ModelH3) x) :
    inner ℝ (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelH3) H3 (fieldOfModel F) x u) u =
      (coordZ x *
          ⟪fderiv ℝ F (x : ModelH3) (tangentSpaceCastModel 𝓘(ℝ, ModelH3) x u),
            tangentSpaceCastModel 𝓘(ℝ, ModelH3) x u⟫ -
        (F (x : ModelH3)).snd *
          ⟪tangentSpaceCastModel 𝓘(ℝ, ModelH3) x u,
            tangentSpaceCastModel 𝓘(ℝ, ModelH3) x u⟫) / coordZ x ^ 3 := by
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelH3) H3
  let b := Module.finBasis ℝ ModelH3
  let f : Fin (Module.finrank ℝ ModelH3) → H3 → ℝ := fun i y ↦ b.coord i (F (y : ModelH3))
  have hf_mdiff (i) : MDifferentiableAt 𝓘(ℝ, ModelH3) 𝓘(ℝ) (f i) x :=
    (contMDiff_fieldCoeff hF i x).mdifferentiableAt (by simp)
  have hc_mdiff (i) : MDifferentiableAt 𝓘(ℝ, ModelH3) ((𝓘(ℝ, ModelH3)).prod 𝓘(ℝ, ModelH3))
      (fun y : H3 ↦ (⟨y, TauCeti.UpperHalfSpace.constantField (b i) y⟩ :
        TangentBundle 𝓘(ℝ, ModelH3) H3)) x :=
    (TauCeti.UpperHalfSpace.contMDiff_constantField (b i) x).mdifferentiableAt (by simp)
  have hsum_cov : cov (fieldOfModel F) x u =
      ∑ i, (f i x • cov (TauCeti.UpperHalfSpace.constantField (b i)) x u +
        mvfderiv 𝓘(ℝ, ModelH3) (f i) x u • TauCeti.UpperHalfSpace.constantField (b i) x) := by
    let term : Fin (Module.finrank ℝ ModelH3) → Π y : H3, TangentSpace 𝓘(ℝ, ModelH3) y :=
      fun i ↦ f i • TauCeti.UpperHalfSpace.constantField (b i)
    have hsum : ∀ s : Finset (Fin (Module.finrank ℝ ModelH3)),
        cov (∑ i ∈ s, term i) x u =
          ∑ i ∈ s, (f i x • cov (TauCeti.UpperHalfSpace.constantField (b i)) x u +
            mvfderiv 𝓘(ℝ, ModelH3) (f i) x u •
              TauCeti.UpperHalfSpace.constantField (b i) x) := by
      intro s; induction s using Finset.induction with
      | empty => simp [cov.zero]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hs_mdiff : MDifferentiableAt 𝓘(ℝ, ModelH3) ((𝓘(ℝ, ModelH3)).prod 𝓘(ℝ, ModelH3))
            (fun y : H3 ↦ (⟨y, (∑ i ∈ s, term i) y⟩ : TangentBundle 𝓘(ℝ, ModelH3) H3)) x :=
          (contMDiff_sum_sections s term (fun i _ ↦
            (contMDiff_fieldCoeff hF i).smul_section
              (TauCeti.UpperHalfSpace.contMDiff_constantField (b i))) x).mdifferentiableAt (by simp)
        have hadd_u := congrArg (fun φ ↦ φ u) (cov.isCovariantDerivativeOnUniv.add
          ((hf_mdiff a).smul_section (hc_mdiff a)) hs_mdiff (mem_univ x))
        have hleib_u := congrArg (fun φ ↦ φ u) (cov.isCovariantDerivativeOnUniv.leibniz
          (hc_mdiff a) (hf_mdiff a) (mem_univ x))
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hleib_u
        dsimp only [term]; rw [hadd_u, add_apply, ih, hleib_u]
    rw [fieldOfModel_eq_sum]; exact hsum Finset.univ
  set u_m : ModelH3 := tangentSpaceCastModel 𝓘(ℝ, ModelH3) x u
  have hcoe_u : mfderiv 𝓘(ℝ, ModelH3) 𝓘(ℝ, ModelH3) TauCeti.UpperHalfSpace.coe x u = u_m := by
    have hchart : (TauCeti.UpperHalfSpace.coe : H3 → ModelH3) = extChartAt 𝓘(ℝ, ModelH3) x := by
      ext y; exact (TauCeti.UpperHalfSpace.chartAt_apply x y).symm
    rw [hchart, ← TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source ModelH3 x)]
    exact TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self x u
  have hF_diff := (hF.differentiable (by simp)) (x : ModelH3)
  have hmvf (i) : mvfderiv 𝓘(ℝ, ModelH3) (f i) x u = b.coord i (fderiv ℝ F (x : ModelH3) u_m) := by
    let ψ : ModelH3 → ℝ := fun p ↦ b.coord i (F p)
    let L := LinearMap.toContinuousLinearMap (b.coord i)
    have hψ : HasFDerivAt ψ (L ∘L fderiv ℝ F (x : ModelH3)) (x : ModelH3) :=
      L.hasFDerivAt.comp (x : ModelH3) hF_diff.hasFDerivAt
    have hfi : f i = ψ ∘ TauCeti.UpperHalfSpace.coe := rfl
    rw [hfi, mvfderiv_comp_apply x hψ.differentiableAt.mdifferentiableAt
      (TauCeti.UpperHalfSpace.contMDiff_coe.mdifferentiable (by simp) x),
      hcoe_u, mvfderiv_eq_fderiv]
    change fderiv ℝ ψ (x : ModelH3) u_m = b.coord i (fderiv ℝ F (x : ModelH3) u_m)
    rw [hψ.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  have hu_symm : u = (tangentSpaceCastModel 𝓘(ℝ, ModelH3) x).symm u_m :=
    ((tangentSpaceCastModel 𝓘(ℝ, ModelH3) x).symm_apply_apply u).symm
  have hF_repr : ∑ i, f i x • b i = F (x : ModelH3) := by
    simp only [f, Module.Basis.coord_apply, Module.Basis.sum_repr]
  have hinner_sum : ∑ i, f i x * ⟪u_m, b i⟫ = ⟪u_m, F (x : ModelH3)⟫ := by
    rw [← hF_repr, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right]
  have hsnd_sum : ∑ i, f i x * (b i).snd = (F (x : ModelH3)).snd := by
    simpa [map_sum, map_smul, smul_eq_mul] using
      congrArg (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) hF_repr
  have hcast_cov : tangentSpaceCastModel 𝓘(ℝ, ModelH3) x (cov (fieldOfModel F) x u) =
      fderiv ℝ F (x : ModelH3) u_m + (coordZ x)⁻¹ •
        (⟪u_m, F (x : ModelH3)⟫ • WithLp.toLp 2 (0, 1) -
          u_m.snd • F (x : ModelH3) - (F (x : ModelH3)).snd • u_m) := by
    rw [hsum_cov, map_sum]
    simp only [map_add, map_smul, hmvf, TauCeti.UpperHalfSpace.constantField_apply,
      (tangentSpaceCastModel 𝓘(ℝ, ModelH3) x).apply_symm_apply, Finset.sum_add_distrib]
    have hconst_cov (i) : tangentSpaceCastModel 𝓘(ℝ, ModelH3) x
          (cov (TauCeti.UpperHalfSpace.constantField (b i)) x u) =
          (coordZ x)⁻¹ • (⟪u_m, b i⟫ • WithLp.toLp 2 (0, 1) - u_m.snd • b i - (b i).snd • u_m) := by
      rw [hu_symm, coordZ_eq_height]
      exact TauCeti.UpperHalfSpace.leviCivitaConnection_const_apply x u_m (b i)
    have hpart1 : ∑ i, f i x • tangentSpaceCastModel 𝓘(ℝ, ModelH3) x
        (cov (TauCeti.UpperHalfSpace.constantField (b i)) x u) =
        (coordZ x)⁻¹ • (⟪u_m, F (x : ModelH3)⟫ • WithLp.toLp 2 (0, 1) -
          u_m.snd • F (x : ModelH3) - (F (x : ModelH3)).snd • u_m) := by
      simp only [hconst_cov, smul_sub, Finset.sum_sub_distrib, smul_smul]
      have hs1 : ∑ i, (f i x * ((coordZ x)⁻¹ * ⟪u_m, b i⟫)) •
          (WithLp.toLp 2 (0, 1) : ModelH3) =
          (coordZ x)⁻¹ • (⟪u_m, F (x : ModelH3)⟫ • WithLp.toLp 2 (0, 1)) := by
        rw [← Finset.sum_smul, smul_smul, ← hinner_sum, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hs2 : ∑ i, (f i x * ((coordZ x)⁻¹ * u_m.snd)) • b i =
          (coordZ x)⁻¹ • (u_m.snd • F (x : ModelH3)) := by
        rw [← hF_repr, smul_smul, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; ring_nf
      have hs3 : ∑ i, (f i x * ((coordZ x)⁻¹ * (b i).snd)) • u_m =
          (coordZ x)⁻¹ • ((F (x : ModelH3)).snd • u_m) := by
        rw [← Finset.sum_smul, smul_smul, ← hsnd_sum, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hs1, hs2, hs3]; simp only [smul_smul]
    rw [hpart1, add_comm]; congr 1; simp only [Module.Basis.coord_apply, Module.Basis.sum_repr]
  rw [← hypInner_eq_inner, hcast_cov]; dsimp only [u_m]
  have hz_ne := coordZ_ne_zero x
  simp only [hypInner_def, inner_add_left, inner_sub_left, real_inner_smul_left, ← e3Model_eq_toLp,
    inner_e3Model_left]
  rw [real_inner_comm (F (x : ModelH3)) _]; field_simp [hz_ne]; ring

private theorem isKillingField_fieldOfModel_iff {F : ModelH3 → ModelH3} (hF : ContDiff ℝ ∞ F) :
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, ModelH3) (fieldOfModel F) ↔
      ∀ (x : H3) (u : ModelH3),
        coordZ x * ⟪fderiv ℝ F (x : ModelH3) u, u⟫ - (F (x : ModelH3)).snd * ⟪u, u⟫ = 0 := by
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelH3) H3
  have hcov : CovariantDerivative.IsMetricCompatible
      (V := fun y : H3 ↦ TangentSpace 𝓘(ℝ, ModelH3) y) cov :=
    CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ModelH3) (M := H3)
  have ht : cov.torsion = 0 :=
    CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, ModelH3) (M := H3)
  rw [hcov.isKillingField_iff_inner_self ht]
  refine ⟨fun ⟨_, h⟩ x u ↦ ?_, fun h ↦ ⟨contMDiff_fieldOfModel hF, fun x u ↦ ?_⟩⟩
  · have h0 := h x ((tangentSpaceCastModel 𝓘(ℝ, ModelH3) x).symm u)
    rw [inner_leviCivitaConnection_fieldOfModel_self hF,
      ContinuousLinearEquiv.apply_symm_apply] at h0
    exact (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 3 (coordZ_ne_zero x))
  · rw [inner_leviCivitaConnection_fieldOfModel_self hF,
      h x (tangentSpaceCastModel 𝓘(ℝ, ModelH3) x u), zero_div]

/-! ### Inversion Killing vector fields and 6-dimensional Killing basis of `H3` -/

/-- Model-space expression `((x² - y² - z²)/2, x y, x z)` for the `x`-inversion Killing field. -/
def hypFieldInvXModel (p : H3) : ModelH3 :=
  mkModel ((coordX p ^ 2 - coordY p ^ 2 - coordZ p ^ 2) / 2)
    (coordX p * coordY p) (coordX p * coordZ p)

/-- Model-space expression `(x y, (y² - x² - z²)/2, y z)` for the `y`-inversion Killing field. -/
def hypFieldInvYModel (p : H3) : ModelH3 :=
  mkModel (coordX p * coordY p)
    ((coordY p ^ 2 - coordX p ^ 2 - coordZ p ^ 2) / 2) (coordY p * coordZ p)

/-- The `x`-inversion Killing vector field
`((x² - y² - z²)/2) ∂_x + x y ∂_y + x z ∂_z` on `H3`. -/
def hypFieldInvX (p : H3) : TangentSpace 𝓘(ℝ, ModelH3) p :=
  (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).symm (hypFieldInvXModel p)

/-- The `y`-inversion Killing vector field
`x y ∂_x + ((y² - x² - z²)/2) ∂_y + y z ∂_z` on `H3`. -/
def hypFieldInvY (p : H3) : TangentSpace 𝓘(ℝ, ModelH3) p :=
  (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).symm (hypFieldInvYModel p)

@[simp]
theorem tangentSpaceCastModel_hypFieldInvX (p : H3) :
    tangentSpaceCastModel 𝓘(ℝ, ModelH3) p (hypFieldInvX p) = hypFieldInvXModel p :=
  ContinuousLinearEquiv.apply_symm_apply _ _

@[simp]
theorem tangentSpaceCastModel_hypFieldInvY (p : H3) :
    tangentSpaceCastModel 𝓘(ℝ, ModelH3) p (hypFieldInvY p) = hypFieldInvYModel p :=
  ContinuousLinearEquiv.apply_symm_apply _ _

private def invXMap (p : ModelH3) : ModelH3 :=
  mkModel ((proj0L p ^ 2 - proj1L p ^ 2 - proj2L p ^ 2) * 2⁻¹)
    (proj0L p * proj1L p) (proj0L p * proj2L p)
private def invYMap (p : ModelH3) : ModelH3 :=
  mkModel (proj0L p * proj1L p)
    ((proj1L p ^ 2 - proj0L p ^ 2 - proj2L p ^ 2) * 2⁻¹) (proj1L p * proj2L p)
private def invXLiteralMap (p : ModelH3) : ModelH3 :=
  mkModel (proj0L p ^ 2 * 2⁻¹) (proj0L p * proj1L p) (proj0L p * proj2L p)
private def invYLiteralMap (p : ModelH3) : ModelH3 :=
  mkModel (proj0L p * proj1L p) (proj1L p ^ 2 * 2⁻¹) (proj1L p * proj2L p)

private theorem contDiff_mkModel {f₁ f₂ f₃ : ModelH3 → ℝ}
    (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) (h₃ : ContDiff ℝ ∞ f₃) :
    ContDiff ℝ ∞ (fun p : ModelH3 ↦ mkModel (f₁ p) (f₂ p) (f₃ p)) := by
  have heq : (fun p : ModelH3 ↦ mkModel (f₁ p) (f₂ p) (f₃ p)) =
      fun p ↦ f₁ p • e1Model + f₂ p • e2Model + f₃ p • e3Model := by
    ext p; refine ext_model ?_ ?_ ?_ <;> simp
  rw [heq]
  exact ((h₁.smul contDiff_const).add (h₂.smul contDiff_const)).add (h₃.smul contDiff_const)

private theorem fderiv_mkModel_apply {f₁ f₂ f₃ : ModelH3 → ℝ}
    {L₁ L₂ L₃ : ModelH3 →L[ℝ] ℝ} {p : ModelH3}
    (h₁ : HasFDerivAt f₁ L₁ p) (h₂ : HasFDerivAt f₂ L₂ p) (h₃ : HasFDerivAt f₃ L₃ p)
    (u : ModelH3) :
    fderiv ℝ (fun q : ModelH3 ↦ mkModel (f₁ q) (f₂ q) (f₃ q)) p u =
      mkModel (L₁ u) (L₂ u) (L₃ u) := by
  have heq : (fun q : ModelH3 ↦ mkModel (f₁ q) (f₂ q) (f₃ q)) =
      fun q ↦ f₁ q • e1Model + f₂ q • e2Model + f₃ q • e3Model := by
    ext q; refine ext_model ?_ ?_ ?_ <;> simp
  have hd : HasFDerivAt (fun q ↦ f₁ q • e1Model + f₂ q • e2Model + f₃ q • e3Model)
      ((L₁.smulRight e1Model + L₂.smulRight e2Model) + L₃.smulRight e3Model) p :=
    ((h₁.smul_const e1Model).add (h₂.smul_const e2Model)).add (h₃.smul_const e3Model)
  rw [heq, hd.fderiv]; refine ext_model ?_ ?_ ?_ <;> simp

private theorem contDiff_invXMap : ContDiff ℝ ∞ invXMap := by
  have h1 : ContDiff ℝ ∞ (fun p ↦ (proj0L p ^ 2 - proj1L p ^ 2 - proj2L p ^ 2) * 2⁻¹) :=
    (((proj0L.contDiff.pow 2).sub (proj1L.contDiff.pow 2)).sub
      (proj2L.contDiff.pow 2)).mul contDiff_const
  exact contDiff_mkModel h1 (proj0L.contDiff.mul proj1L.contDiff)
    (proj0L.contDiff.mul proj2L.contDiff)

private theorem contDiff_invYMap : ContDiff ℝ ∞ invYMap := by
  have h2 : ContDiff ℝ ∞ (fun p ↦ (proj1L p ^ 2 - proj0L p ^ 2 - proj2L p ^ 2) * 2⁻¹) :=
    (((proj1L.contDiff.pow 2).sub (proj0L.contDiff.pow 2)).sub
      (proj2L.contDiff.pow 2)).mul contDiff_const
  exact contDiff_mkModel (proj0L.contDiff.mul proj1L.contDiff) h2
    (proj1L.contDiff.mul proj2L.contDiff)

private theorem contDiff_invXLiteralMap : ContDiff ℝ ∞ invXLiteralMap :=
  contDiff_mkModel ((proj0L.contDiff.pow 2).mul contDiff_const)
    (proj0L.contDiff.mul proj1L.contDiff) (proj0L.contDiff.mul proj2L.contDiff)

private theorem contDiff_invYLiteralMap : ContDiff ℝ ∞ invYLiteralMap :=
  contDiff_mkModel (proj0L.contDiff.mul proj1L.contDiff)
    ((proj1L.contDiff.pow 2).mul contDiff_const) (proj1L.contDiff.mul proj2L.contDiff)

/-- The `x`-inversion field `((x² - y² - z²)/2) ∂_x + x y ∂_y + x z ∂_z` is a Killing vector
field on `H3`. -/
theorem isKillingField_hypFieldInvX :
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, ModelH3) hypFieldInvX := by
  have heq : hypFieldInvX = fieldOfModel invXMap := by
    ext p
    simp [hypFieldInvX, fieldOfModel, hypFieldInvXModel, invXMap, coordX_eq, coordY_eq,
      proj0L_apply, proj1L_apply, proj2L_apply, coordZ_eq_height, div_eq_mul_inv]
  rw [heq, isKillingField_fieldOfModel_iff contDiff_invXMap]
  intro x u
  have h1 := ((((proj0L.hasFDerivAt (x := (x : ModelH3))).pow 2).sub
    ((proj1L.hasFDerivAt (x := (x : ModelH3))).pow 2)).sub
    ((proj2L.hasFDerivAt (x := (x : ModelH3))).pow 2)).mul_const (2⁻¹ : ℝ)
  have hf := fderiv_mkModel_apply h1
    ((proj0L.hasFDerivAt (x := (x : ModelH3))).mul (proj1L.hasFDerivAt (x := (x : ModelH3))))
    ((proj0L.hasFDerivAt (x := (x : ModelH3))).mul (proj2L.hasFDerivAt (x := (x : ModelH3)))) u
  change coordZ x * ⟪fderiv ℝ invXMap (x : ModelH3) u, u⟫ - (invXMap (x : ModelH3)).snd * ⟪u, u⟫ = 0
  have hf' : fderiv ℝ invXMap (x : ModelH3) u = _ := hf
  rw [hf']
  simp only [invXMap, snd_mkModel, inner_model_eq, fst_mkModel_zero, fst_mkModel_one,
    snd_coe_eq_coordZ, sub_apply, add_apply, smul_apply, proj0L_apply, proj1L_apply,
    proj2L_apply, smul_eq_mul]
  ring

/-- The `y`-inversion field `x y ∂_x + ((y² - x² - z²)/2) ∂_y + y z ∂_z` is a Killing vector
field on `H3`. -/
theorem isKillingField_hypFieldInvY :
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, ModelH3) hypFieldInvY := by
  have heq : hypFieldInvY = fieldOfModel invYMap := by
    ext p
    simp [hypFieldInvY, fieldOfModel, hypFieldInvYModel, invYMap, coordX_eq, coordY_eq,
      proj0L_apply, proj1L_apply, proj2L_apply, coordZ_eq_height, div_eq_mul_inv]
  rw [heq, isKillingField_fieldOfModel_iff contDiff_invYMap]
  intro x u
  have h2 := ((((proj1L.hasFDerivAt (x := (x : ModelH3))).pow 2).sub
    ((proj0L.hasFDerivAt (x := (x : ModelH3))).pow 2)).sub
    ((proj2L.hasFDerivAt (x := (x : ModelH3))).pow 2)).mul_const (2⁻¹ : ℝ)
  have hf := fderiv_mkModel_apply
    ((proj0L.hasFDerivAt (x := (x : ModelH3))).mul (proj1L.hasFDerivAt (x := (x : ModelH3)))) h2
    ((proj1L.hasFDerivAt (x := (x : ModelH3))).mul (proj2L.hasFDerivAt (x := (x : ModelH3)))) u
  change coordZ x * ⟪fderiv ℝ invYMap (x : ModelH3) u, u⟫ - (invYMap (x : ModelH3)).snd * ⟪u, u⟫ = 0
  have hf' : fderiv ℝ invYMap (x : ModelH3) u = _ := hf
  rw [hf']
  simp only [invYMap, snd_mkModel, inner_model_eq, fst_mkModel_zero, fst_mkModel_one,
    snd_coe_eq_coordZ, sub_apply, add_apply, smul_apply, proj0L_apply, proj1L_apply,
    proj2L_apply, smul_eq_mul]
  ring

/-- The six Killing vector fields `V`, `W`, `P`, `Q`, `hypFieldInvX`, and `hypFieldInvY` are
linearly independent over `ℝ`, spanning the 6-dimensional Killing Lie algebra of `H3`. -/
theorem linearIndependent_hypKillingBasis :
    LinearIndependent ℝ ![hypFieldV, hypFieldW, hypFieldP, hypFieldQ, hypFieldInvX,
      hypFieldInvY] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have eval_pt (p : H3) :
      c 0 • hypFieldVModel p + c 1 • hypFieldWModel p + c 2 • hypFieldPModel p +
        c 3 • hypFieldQModel p + c 4 • hypFieldInvXModel p + c 5 • hypFieldInvYModel p = 0 := by
    have h0 := congrArg (fun f ↦ tangentSpaceCastModel 𝓘(ℝ, ModelH3) p (f p)) hc
    simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, map_add, map_smul, map_zero,
      tangentSpaceCastModel_hypFieldV, tangentSpaceCastModel_hypFieldW,
      tangentSpaceCastModel_hypFieldP, tangentSpaceCastModel_hypFieldQ,
      tangentSpaceCastModel_hypFieldInvX, tangentSpaceCastModel_hypFieldInvY] at h0
    simpa only [add_assoc] using h0
  let p₁ : H3 := mkH3 0 0 1 (by norm_num)
  let p₂ : H3 := mkH3 1 0 1 (by norm_num)
  let p₃ : H3 := mkH3 0 1 1 (by norm_num)
  have h1 := eval_pt p₁; have h2 := eval_pt p₂; have h3 := eval_pt p₃
  have h1_x := congrArg (fun v : ModelH3 ↦ v.fst 0) h1
  have h1_y := congrArg (fun v : ModelH3 ↦ v.fst 1) h1
  have h1_z := congrArg (fun v : ModelH3 ↦ v.snd) h1
  have h2_y := congrArg (fun v : ModelH3 ↦ v.fst 1) h2
  have h2_z := congrArg (fun v : ModelH3 ↦ v.snd) h2
  have h3_x := congrArg (fun v : ModelH3 ↦ v.fst 0) h3
  have h3_z := congrArg (fun v : ModelH3 ↦ v.snd) h3
  simp only [p₁, p₂, p₃, hypFieldVModel_def, hypFieldWModel_def, hypFieldPModel_def,
    hypFieldQModel_def, hypFieldInvXModel, hypFieldInvYModel, coe_mkH3, coordX_mkH3, coordY_mkH3,
    coordZ_mkH3, mkModel_smul, mkModel_add, WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd,
    WithLp.smul_snd, WithLp.zero_fst, PiLp.zero_apply, WithLp.zero_snd, PiLp.add_apply,
    PiLp.smul_apply, fst_mkModel_zero, fst_mkModel_one, snd_mkModel, fst_e1Model_zero,
    fst_e1Model_one, snd_e1Model, fst_e2Model_zero, fst_e2Model_one, snd_e2Model,
    smul_eq_mul] at h1_x h1_y h1_z h2_y h2_z h3_x h3_z
  have hc0 : c 0 = 0 := by linarith
  have hc4 : c 4 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  have hc5 : c 5 = 0 := by linarith
  have hc3 : c 3 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  intro i; fin_cases i <;> assumption

/-- Literal 5th vector field `(x²/2) ∂_x + x y ∂_y + x z ∂_z` printed in line 195 of
`helix-space-for-arxiv.tex` (omitting `-(y² + z²)/2` in the `∂_x` coefficient). -/
def hypFieldInvXLiteral (p : H3) : TangentSpace 𝓘(ℝ, ModelH3) p :=
  (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).symm
    (mkModel (coordX p ^ 2 / 2) (coordX p * coordY p) (coordX p * coordZ p))

/-- Literal 6th vector field `x y ∂_x + (y²/2) ∂_y + y z ∂_z` printed in line 195 of
`helix-space-for-arxiv.tex` (omitting `-(x² + z²)/2` in the `∂_y` coefficient). -/
def hypFieldInvYLiteral (p : H3) : TangentSpace 𝓘(ℝ, ModelH3) p :=
  (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).symm
    (mkModel (coordX p * coordY p) (coordY p ^ 2 / 2) (coordY p * coordZ p))

/-- Counterexample: the literal field `(x²/2) ∂_x + x y ∂_y + x z ∂_z` from line 195 of
`helix-space-for-arxiv.tex` is not a Killing vector field on `H3`. -/
theorem not_isKillingField_hypFieldInvXLiteral :
    ¬ TauCeti.Manifold.IsKillingField 𝓘(ℝ, ModelH3) hypFieldInvXLiteral := by
  have heq : hypFieldInvXLiteral = fieldOfModel invXLiteralMap := by
    ext p
    simp [hypFieldInvXLiteral, fieldOfModel, invXLiteralMap, coordX_eq, coordY_eq,
      proj0L_apply, proj1L_apply, proj2L_apply, coordZ_eq_height, div_eq_mul_inv]
  rw [heq, isKillingField_fieldOfModel_iff contDiff_invXLiteralMap]
  intro h
  let x₀ := mkH3 0 1 1 (by norm_num)
  have h0 := h x₀ (mkModel 1 1 0)
  have hf := fderiv_mkModel_apply
    (((proj0L.hasFDerivAt (x := (x₀ : ModelH3))).pow 2).mul_const (2⁻¹ : ℝ))
    ((proj0L.hasFDerivAt (x := (x₀ : ModelH3))).mul (proj1L.hasFDerivAt (x := (x₀ : ModelH3))))
    ((proj0L.hasFDerivAt (x := (x₀ : ModelH3))).mul (proj2L.hasFDerivAt (x := (x₀ : ModelH3))))
    (mkModel 1 1 0)
  have hf' : fderiv ℝ invXLiteralMap (x₀ : ModelH3) (mkModel 1 1 0) = _ := hf
  rw [hf'] at h0
  simp only [x₀, invXLiteralMap, coe_mkH3, coordZ_mkH3, fst_mkModel_zero, fst_mkModel_one,
    snd_mkModel, inner_mkModel, add_apply, smul_apply, proj0L_apply, proj1L_apply, proj2L_apply,
    smul_eq_mul] at h0
  norm_num at h0

/-- Counterexample: the literal field `x y ∂_x + (y²/2) ∂_y + y z ∂_z` from line 195 of
`helix-space-for-arxiv.tex` is not a Killing vector field on `H3`. -/
theorem not_isKillingField_hypFieldInvYLiteral :
    ¬ TauCeti.Manifold.IsKillingField 𝓘(ℝ, ModelH3) hypFieldInvYLiteral := by
  have heq : hypFieldInvYLiteral = fieldOfModel invYLiteralMap := by
    ext p
    simp [hypFieldInvYLiteral, fieldOfModel, invYLiteralMap, coordX_eq, coordY_eq,
      proj0L_apply, proj1L_apply, proj2L_apply, coordZ_eq_height, div_eq_mul_inv]
  rw [heq, isKillingField_fieldOfModel_iff contDiff_invYLiteralMap]
  intro h
  let x₀ := mkH3 1 0 1 (by norm_num)
  have h0 := h x₀ (mkModel 1 1 0)
  have hf := fderiv_mkModel_apply
    ((proj0L.hasFDerivAt (x := (x₀ : ModelH3))).mul (proj1L.hasFDerivAt (x := (x₀ : ModelH3))))
    (((proj1L.hasFDerivAt (x := (x₀ : ModelH3))).pow 2).mul_const (2⁻¹ : ℝ))
    ((proj1L.hasFDerivAt (x := (x₀ : ModelH3))).mul (proj2L.hasFDerivAt (x := (x₀ : ModelH3))))
    (mkModel 1 1 0)
  have hf' : fderiv ℝ invYLiteralMap (x₀ : ModelH3) (mkModel 1 1 0) = _ := hf
  rw [hf'] at h0
  simp only [x₀, invYLiteralMap, coe_mkH3, coordZ_mkH3, fst_mkModel_zero, fst_mkModel_one,
    snd_mkModel, inner_mkModel, add_apply, smul_apply, proj0L_apply, proj1L_apply, proj2L_apply,
    smul_eq_mul] at h0
  norm_num at h0

/-! ### One-parameter groups of hyperbolic isometries and Killing flows -/

private def rot2D (t : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2
    ![x 0 * Real.cos t - x 1 * Real.sin t, x 0 * Real.sin t + x 1 * Real.cos t]
  invFun x := WithLp.toLp 2
    ![x 0 * Real.cos t + x 1 * Real.sin t, -x 0 * Real.sin t + x 1 * Real.cos t]
  left_inv x := by
    ext i; fin_cases i <;> simp <;>
      [linear_combination x 0 * Real.cos_sq_add_sin_sq t;
       linear_combination x 1 * Real.cos_sq_add_sin_sq t]
  right_inv x := by
    ext i; fin_cases i <;> simp <;>
      [linear_combination x 0 * Real.cos_sq_add_sin_sq t;
       linear_combination x 1 * Real.cos_sq_add_sin_sq t]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  norm_map' x := by
    change ‖WithLp.toLp 2 ![x 0 * Real.cos t - x 1 * Real.sin t,
      x 0 * Real.sin t + x 1 * Real.cos t]‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq t

private theorem hasDerivAt_mkModel {f₁ f₂ f₃ : ℝ → ℝ} {a₁ a₂ a₃ t : ℝ}
    (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) (h₃ : HasDerivAt f₃ a₃ t) :
    HasDerivAt (fun s ↦ mkModel (f₁ s) (f₂ s) (f₃ s)) (mkModel a₁ a₂ a₃) t := by
  rw [show (fun s ↦ mkModel (f₁ s) (f₂ s) (f₃ s)) =
      fun s ↦ f₁ s • e1Model + f₂ s • e2Model + f₃ s • e3Model from
    funext fun s ↦ ext_model (by simp) (by simp) (by simp)]
  exact (((h₁.smul_const e1Model).add (h₂.smul_const e2Model)).add
    (h₃.smul_const e3Model)).congr_deriv (ext_model (by simp) (by simp) (by simp))

/-- The 1-parameter group of hyperbolic dilations `ℋ_t(x, y, z) = e^t (x, y, z)` on `H3`
generating the Killing vector field `V = x ∂_x + y ∂_y + z ∂_z`. -/
def hypDilationFlow (t : ℝ) : TauCeti.Isom 𝓘(ℝ, ModelH3) H3 :=
  TauCeti.UpperHalfSpace.similarity (Real.exp t) (Real.exp_pos t) (LinearIsometryEquiv.refl ℝ _) 0

@[simp]
theorem coe_hypDilationFlow_apply (t : ℝ) (p : H3) :
    (hypDilationFlow t p : ModelH3) =
      mkModel (Real.exp t * coordX p) (Real.exp t * coordY p) (Real.exp t * coordZ p) := by
  rw [hypDilationFlow, TauCeti.UpperHalfSpace.coe_similarity_apply]
  refine ext_model ?_ ?_ ?_ <;> simp [coordX_eq, coordY_eq, coordZ_eq_height]

theorem deriv_hypDilationFlow_zero (p : H3) :
    deriv (fun t : ℝ ↦ (hypDilationFlow t p : ModelH3)) 0 = hypFieldVModel p := by
  simp_rw [coe_hypDilationFlow_apply]
  have h (c : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.exp t * c) c 0 := by
    simpa using (Real.hasDerivAt_exp 0).mul_const c
  rw [(hasDerivAt_mkModel (h (coordX p)) (h (coordY p)) (h (coordZ p))).deriv,
    mkModel_coord, hypFieldVModel_def]

/-- The 1-parameter group of elliptic rotations
`ℰ_t(x, y, z) = (x cos t - y sin t, x sin t + y cos t, z)` about the `z`-axis on `H3`
generating `W = -y ∂_x + x ∂_y`. -/
def hypEllipticFlow (t : ℝ) : TauCeti.Isom 𝓘(ℝ, ModelH3) H3 :=
  TauCeti.UpperHalfSpace.similarity 1 zero_lt_one (rot2D t) 0

@[simp]
theorem coe_hypEllipticFlow_apply (t : ℝ) (p : H3) :
    (hypEllipticFlow t p : ModelH3) =
      mkModel (coordX p * Real.cos t - coordY p * Real.sin t)
        (coordX p * Real.sin t + coordY p * Real.cos t) (coordZ p) := by
  rw [hypEllipticFlow, TauCeti.UpperHalfSpace.coe_similarity_apply]
  refine ext_model ?_ ?_ ?_ <;> simp [rot2D, coordX_eq, coordY_eq, coordZ_eq_height]

theorem deriv_hypEllipticFlow_zero (p : H3) :
    deriv (fun t : ℝ ↦ (hypEllipticFlow t p : ModelH3)) 0 = hypFieldWModel p := by
  simp_rw [coe_hypEllipticFlow_apply]
  have hx : HasDerivAt (fun t : ℝ ↦ coordX p * Real.cos t - coordY p * Real.sin t)
      (-coordY p) 0 :=
    (((Real.hasDerivAt_cos 0).const_mul (coordX p)).sub
      ((Real.hasDerivAt_sin 0).const_mul (coordY p))).congr_deriv (by simp)
  have hy : HasDerivAt (fun t : ℝ ↦ coordX p * Real.sin t + coordY p * Real.cos t)
      (coordX p) 0 :=
    (((Real.hasDerivAt_sin 0).const_mul (coordX p)).add
      ((Real.hasDerivAt_cos 0).const_mul (coordY p))).congr_deriv (by simp)
  rw [(hasDerivAt_mkModel hx hy (hasDerivAt_const 0 (coordZ p))).deriv, hypFieldWModel_def]

/-- The 1-parameter group of horizontal parabolic translations `𝒫_t(x, y, z) = (x + t, y, z)`
along the `x`-axis on `H3` generating `P = ∂_x`. -/
def hypParabolicXFlow (t : ℝ) : TauCeti.Isom 𝓘(ℝ, ModelH3) H3 :=
  TauCeti.UpperHalfSpace.similarity 1 zero_lt_one (LinearIsometryEquiv.refl ℝ _)
    (WithLp.toLp 2 ![t, 0])

@[simp]
theorem coe_hypParabolicXFlow_apply (t : ℝ) (p : H3) :
    (hypParabolicXFlow t p : ModelH3) = mkModel (coordX p + t) (coordY p) (coordZ p) := by
  rw [hypParabolicXFlow, TauCeti.UpperHalfSpace.coe_similarity_apply]
  refine ext_model ?_ ?_ ?_ <;> simp [coordX_eq, coordY_eq, coordZ_eq_height]

theorem deriv_hypParabolicXFlow_zero (p : H3) :
    deriv (fun t : ℝ ↦ (hypParabolicXFlow t p : ModelH3)) 0 = hypFieldPModel p := by
  simp_rw [coe_hypParabolicXFlow_apply]
  rw [hypFieldPModel_def, ← show mkModel 1 0 0 =
    e1Model from ext_model (by simp) (by simp) (by simp)]
  exact (hasDerivAt_mkModel ((hasDerivAt_id 0).const_add (coordX p))
    (hasDerivAt_const 0 (coordY p)) (hasDerivAt_const 0 (coordZ p))).deriv

/-- The 1-parameter group of horizontal parabolic translations `(x, y, z) ↦ (x, y + t, z)`
along the `y`-axis on `H3` generating `Q = ∂_y`. -/
def hypParabolicYFlow (t : ℝ) : TauCeti.Isom 𝓘(ℝ, ModelH3) H3 :=
  TauCeti.UpperHalfSpace.similarity 1 zero_lt_one (LinearIsometryEquiv.refl ℝ _)
    (WithLp.toLp 2 ![0, t])

@[simp]
theorem coe_hypParabolicYFlow_apply (t : ℝ) (p : H3) :
    (hypParabolicYFlow t p : ModelH3) = mkModel (coordX p) (coordY p + t) (coordZ p) := by
  rw [hypParabolicYFlow, TauCeti.UpperHalfSpace.coe_similarity_apply]
  refine ext_model ?_ ?_ ?_ <;> simp [coordX_eq, coordY_eq, coordZ_eq_height]

theorem deriv_hypParabolicYFlow_zero (p : H3) :
    deriv (fun t : ℝ ↦ (hypParabolicYFlow t p : ModelH3)) 0 = hypFieldQModel p := by
  simp_rw [coe_hypParabolicYFlow_apply]
  rw [hypFieldQModel_def, ← show mkModel 0 1 0 =
    e2Model from ext_model (by simp) (by simp) (by simp)]
  exact (hasDerivAt_mkModel (hasDerivAt_const 0 (coordX p))
    ((hasDerivAt_id 0).const_add (coordY p)) (hasDerivAt_const 0 (coordZ p))).deriv

/-! ### Horospheres `ℋ_c = {z = c}`: totally umbilical surfaces with mean curvature `1` -/

/-- Upward unit normal vector field `N = c ∂_z` along the horosphere `ℋ_c = {z = c}` (`c > 0`). -/
def horosphereUnitNormal (c : ℝ) (p : H3) : TangentSpace 𝓘(ℝ, ModelH3) p :=
  (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).symm (c • e3Model)

/-- Second fundamental form `II(u, v) = ⟨-∇_u N, v⟩` of the horosphere `ℋ_c` with respect to
`horosphereUnitNormal c`. -/
def horosphereSecondFundamentalForm (c : ℝ) (p : H3) (u v : TangentSpace 𝓘(ℝ, ModelH3) p) : ℝ :=
  inner ℝ
    (-(CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelH3) H3 (horosphereUnitNormal c) p u)) v

/-- Along `ℋ_c = {z = c}` with `0 < c`, `horosphereUnitNormal c p` has unit Riemannian norm. -/
theorem horosphereUnitNormal_norm {c : ℝ} {p : H3} (hc : 0 < c) (hp : coordZ p = c) :
    ‖horosphereUnitNormal c p‖ = 1 := by
  rw [← hypNorm_eq_norm, horosphereUnitNormal, ContinuousLinearEquiv.apply_symm_apply,
    hypNorm_smul, abs_of_pos hc, hypNorm_def, hp, norm_eq_sqrt_real_inner, inner_e3Model_left,
    snd_e3Model, Real.sqrt_one]
  exact mul_one_div_cancel hc.ne'

/-- The shape operator `v ↦ -∇_v N` of the horosphere `ℋ_c` equals the identity on tangent
vectors `v` (`v_z = 0`). -/
theorem horosphere_shapeOperator_eq_id {c : ℝ} {p : H3} (hc : 0 < c) (hp : coordZ p = c)
    {v : TangentSpace 𝓘(ℝ, ModelH3) p}
    (hv : (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p v).snd = 0) :
    -(CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelH3) H3 (horosphereUnitNormal c) p v) =
      v := by
  set v_m : ModelH3 := tangentSpaceCastModel 𝓘(ℝ, ModelH3) p v
  have hv_symm : v = (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).symm v_m :=
    ((tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).symm_apply_apply v).symm
  have hconst : horosphereUnitNormal c = TauCeti.UpperHalfSpace.constantField (c • e3Model) := by
    ext y
    rw [TauCeti.UpperHalfSpace.constantField_apply]
    rfl
  have hcast := TauCeti.UpperHalfSpace.leviCivitaConnection_const_apply p v_m (c • e3Model)
  rw [← hv_symm, ← hconst] at hcast
  have hinner : ⟪v_m, c • e3Model⟫ = 0 := by
    rw [real_inner_smul_right, inner_e3Model_right, hv, mul_zero]
  have hsnd_n : (c • e3Model).snd = c := by simp
  have hheight : TauCeti.UpperHalfSpace.height p = c :=
    (TauCeti.UpperHalfSpace.snd_coe p).symm.trans ((snd_coe_eq_coordZ p).trans hp)
  rw [← e3Model_eq_toLp, hinner, hv, hsnd_n, hheight, zero_smul, zero_smul, sub_zero, zero_sub,
    smul_neg, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hcast
  apply (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).injective; rw [map_neg, hcast, neg_neg]

/-- Every horosphere `ℋ_c` (`c > 0`) is totally umbilical in `H3`: `II(u, v) = 1 · ⟨u, v⟩` for
any vector `u` tangent to `ℋ_c` (`u_z = 0`) and any `v` at `p ∈ ℋ_c`. -/
theorem horosphere_isTotallyUmbilical {c : ℝ} {p : H3} (hc : 0 < c) (hp : coordZ p = c)
    {u v : TangentSpace 𝓘(ℝ, ModelH3) p}
    (hu : (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p u).snd = 0) :
    horosphereSecondFundamentalForm c p u v = 1 * inner ℝ u v := by
  rw [horosphereSecondFundamentalForm, horosphere_shapeOperator_eq_id hc hp hu, one_mul]

/-- For an orthonormal frame `(e₁, e₂)` tangent to the horosphere `ℋ_c`, the mean curvature
`H = (II(e₁, e₁) + II(e₂, e₂)) / 2` equals `1` and the off-diagonal term `II(e₁, e₂)` vanishes. -/
theorem horosphere_meanCurvature_eq_one {c : ℝ} {p : H3} (hc : 0 < c) (hp : coordZ p = c)
    {e₁ e₂ : TangentSpace 𝓘(ℝ, ModelH3) p}
    (he₁_norm : ‖e₁‖ = 1) (he₂_norm : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (he₁_tan : (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p e₁).snd = 0)
    (he₂_tan : (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p e₂).snd = 0) :
    (horosphereSecondFundamentalForm c p e₁ e₁ + horosphereSecondFundamentalForm c p e₂ e₂) / 2 =
        1 ∧
      horosphereSecondFundamentalForm c p e₁ e₂ = 0 := by
  refine ⟨?_, ?_⟩
  · rw [horosphere_isTotallyUmbilical hc hp he₁_tan,
      horosphere_isTotallyUmbilical hc hp he₂_tan,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁_norm, he₂_norm]
    linarith
  · rw [horosphere_isTotallyUmbilical hc hp he₁_tan, he₁₂, mul_zero]

/-- For any `C²` curve `γ` on `Ioo t₁ t₂` lying in the horosphere `ℋ_c` (`0 < c`), the normal
component `⟨∇_{γ'} γ', c e₃⟩_H` of its covariant acceleration equals `‖γ'‖_H²`. -/
theorem horosphere_curve_normalAccel {γ : ℝ → H3} {t₁ t₂ c s : ℝ}
    (hc : 0 < c) (hγ : ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) (Ioo t₁ t₂))
    (hmem : ∀ t ∈ Ioo t₁ t₂, coordZ (γ t) = c) (hs : s ∈ Ioo t₁ t₂) :
    hypInner (γ s) (hypAccel γ s) (c • e3Model) =
      hypNorm (γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) ^ 2 := by
  have hz_deriv_on : ∀ t ∈ Ioo t₁ t₂, (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t).snd = 0 :=
    fun t ht ↦ by
    have hdt := (hγ.differentiableOn (by norm_num) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
    have hev : (coordZ ∘ γ) =ᶠ[𝓝 t] fun _ ↦ c :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hmem
    rw [← deriv_coordZ_comp hdt, hev.deriv_eq, deriv_const]
  have hT_cd : ContDiffOn ℝ 1 (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) (Ioo t₁ t₂) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).1
      (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) _ (Ioo t₁ t₂) from hγ)).2.2
  have hT_diff :=
    (hT_cd.differentiableOn (by norm_num) s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
  have hT2_snd : (deriv (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) s).snd = 0 := by
    have hd := (proj2L.hasFDerivAt.comp_hasDerivAt s hT_diff.hasDerivAt).deriv
    have hev : (proj2L ∘ deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) hz_deriv_on
    change proj2L (deriv (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) s) = 0
    rw [← hd, hev.deriv_eq, deriv_const]
  have hz_ev : (coordZ ∘ γ) =ᶠ[𝓝 s] fun _ ↦ c :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) hmem
  rw [← hypInner_self, hypInner_def, hypInner_def, hypAccel_def, hypCovDerivAlong_def,
    hmem s hs, hz_ev.deriv_eq, deriv_const, hz_deriv_on s hs, zero_div, zero_smul,
    sub_zero, sub_zero, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, inner_e3Model_right, inner_e3Model_right, hT2_snd]
  change (c * 0 +
      ⟪deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s, deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s⟫ / c *
        (c * e3Model.snd)) / c ^ 2 =
    ⟪deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s, deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s⟫ / c ^ 2
  rw [snd_e3Model]
  field_simp [hc.ne']
  ring

/-! ### Vertical planes `{a x + b y = d}`: totally geodesic surfaces in `H3` -/

/-- The vertical plane `{p : H3 | a x(p) + b y(p) = d}` in upper half-space coordinates. -/
def verticalPlane (a b d : ℝ) : Set H3 :=
  {p | a * coordX p + b * coordY p = d}

@[simp]
theorem mem_verticalPlane_iff (a b d : ℝ) (p : H3) :
    p ∈ verticalPlane a b d ↔ a * coordX p + b * coordY p = d :=
  Iff.rfl

private def planeLinear (a b : ℝ) : ModelH3 →L[ℝ] ℝ := a • proj0L + b • proj1L

private theorem planeLinear_apply (a b : ℝ) (v : ModelH3) :
    planeLinear a b v = a * v.fst 0 + b * v.fst 1 := by
  simp [planeLinear, proj0L_apply, proj1L_apply, smul_eq_mul]

private theorem planeLinear_comp_coe (a b : ℝ) (γ : ℝ → H3) :
    planeLinear a b ∘ (TauCeti.UpperHalfSpace.coe ∘ γ) =
      fun t ↦ a * coordX (γ t) + b * coordY (γ t) := by
  ext t; simp [planeLinear_apply, coordX_eq, coordY_eq]

private theorem hasDerivAt_planeLinear {a b : ℝ} {f : ℝ → ModelH3} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) :
    HasDerivAt (planeLinear a b ∘ f) (planeLinear a b (deriv f t)) t :=
  (planeLinear a b).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt

/-- Every `C²` curve `γ` lying in a vertical plane `{a x + b y = d}` has vanishing normal
covariant acceleration component (`II(γ', γ') = 0`). -/
theorem verticalPlane_secondFundamentalForm_eq_zero {γ : ℝ → H3} {t₁ t₂ a b d : ℝ}
    (hγ : ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) (Ioo t₁ t₂))
    (hmem : ∀ t ∈ Ioo t₁ t₂, γ t ∈ verticalPlane a b d) {s : ℝ} (hs : s ∈ Ioo t₁ t₂) :
    a * (hypAccel γ s).fst 0 + b * (hypAccel γ s).fst 1 = 0 ∧
      hypInner (γ s) (hypAccel γ s) (mkModel a b 0) = 0 := by
  have hφ_deriv_on : ∀ t ∈ Ioo t₁ t₂,
      planeLinear a b (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t) = 0 := fun t ht ↦ by
    have hdt := (hγ.differentiableOn (by norm_num) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
    have hφ_ev_t : (planeLinear a b ∘ (TauCeti.UpperHalfSpace.coe ∘ γ)) =ᶠ[𝓝 t] fun _ ↦ d := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      rw [planeLinear_comp_coe]
      exact (mem_verticalPlane_iff a b d (γ r)).1 (hmem r hr)
    rw [← (hasDerivAt_planeLinear hdt).deriv, hφ_ev_t.deriv_eq, deriv_const]
  have hT_cd : ContDiffOn ℝ 1 (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) (Ioo t₁ t₂) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).1
      (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) _ (Ioo t₁ t₂) from hγ)).2.2
  have hT_diff :=
    (hT_cd.differentiableOn (by norm_num) s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
  have hT2_L : planeLinear a b (deriv (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) s) = 0 := by
    have hev : (planeLinear a b ∘ deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) =ᶠ[𝓝 s]
        fun _ ↦ (0 : ℝ) := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) hφ_deriv_on
    rw [← (hasDerivAt_planeLinear hT_diff).deriv, hev.deriv_eq, deriv_const]
  have hT1_L := hφ_deriv_on s hs
  simp only [planeLinear_apply] at hT1_L hT2_L
  set T := deriv (TauCeti.UpperHalfSpace.coe ∘ γ)
  have hacc_L : a * (hypAccel γ s).fst 0 + b * (hypAccel γ s).fst 1 = 0 := by
    rw [hypAccel_def, hypCovDerivAlong_def]
    change a * ((deriv T s).fst 0 - (deriv (coordZ ∘ γ) s / coordZ (γ s)) * (T s).fst 0 -
        ((T s).snd / coordZ (γ s)) * (T s).fst 0 +
        (⟪T s, T s⟫ / coordZ (γ s)) * e3Model.fst 0) +
      b * ((deriv T s).fst 1 - (deriv (coordZ ∘ γ) s / coordZ (γ s)) * (T s).fst 1 -
        ((T s).snd / coordZ (γ s)) * (T s).fst 1 +
        (⟪T s, T s⟫ / coordZ (γ s)) * e3Model.fst 1) = 0
    rw [fst_e3Model_zero, fst_e3Model_one]
    linear_combination
      hT2_L - (deriv (coordZ ∘ γ) s / coordZ (γ s) + (T s).snd / coordZ (γ s)) * hT1_L
  refine ⟨hacc_L, ?_⟩
  rw [hypInner_def, inner_model_eq, fst_mkModel_zero, fst_mkModel_one, snd_mkModel]
  have hnum : (hypAccel γ s).fst 0 * a + (hypAccel γ s).fst 1 * b + (hypAccel γ s).snd * 0 = 0 := by
    linarith
  rw [hnum, zero_div]

/-- Every vertical plane `{a x + b y = d}` is totally geodesic in `H3`: any geodesic `γ` on
`Ioo t₁ t₂` starting at `γ s₀ ∈ verticalPlane a b d` with initial velocity tangent to the plane
(`a x'(s₀) + b y'(s₀) = 0`) remains in `verticalPlane a b d` for all `s ∈ Ioo t₁ t₂`. -/
theorem isGeodesicCurveOn_mem_verticalPlane {γ : ℝ → H3} {t₁ t₂ a b d s₀ : ℝ}
    (hgeo : TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, ModelH3) γ (Ioo t₁ t₂))
    (hs₀ : s₀ ∈ Ioo t₁ t₂) (hmem₀ : γ s₀ ∈ verticalPlane a b d)
    (hvel₀ :
      a * (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s₀).fst 0 +
        b * (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s₀).fst 1 = 0) :
    ∀ s ∈ Ioo t₁ t₂, γ s ∈ verticalPlane a b d := by
  rw [isGeodesicCurveOn_iff_hypAccel_eq_zero isOpen_Ioo] at hgeo
  rcases hgeo with ⟨hγ_md, hacc_zero⟩
  have hcoe_md : ContMDiff 𝓘(ℝ, ModelH3) 𝓘(ℝ, ModelH3) 2 TauCeti.UpperHalfSpace.coe :=
    TauCeti.UpperHalfSpace.contMDiff_coe.of_le (show (2 : ℕ∞ω) ≤ ω from le_top)
  have hγ : ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) (Ioo t₁ t₂) :=
    contMDiffOn_iff_contDiffOn.1 (hcoe_md.comp_contMDiffOn hγ_md)
  have hT_cd : ContDiffOn ℝ 1 (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) (Ioo t₁ t₂) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).1
      (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) _ (Ioo t₁ t₂) from hγ)).2.2
  let T : ℝ → ModelH3 := deriv (TauCeti.UpperHalfSpace.coe ∘ γ)
  let L := planeLinear a b
  let φ : ℝ → ℝ := L ∘ (TauCeti.UpperHalfSpace.coe ∘ γ)
  let ψ : ℝ → ℝ := L ∘ T
  let α : ℝ → ℝ := fun t ↦ (2 * (T t).snd) / coordZ (γ t)
  have hz_cont : ContinuousOn (fun t ↦ coordZ (γ t)) (Ioo t₁ t₂) :=
    (proj2L.continuous.comp_continuousOn hγ.continuousOn).congr fun t _ ↦
      (snd_coe_eq_coordZ (γ t)).symm
  have hα_cont : ContinuousOn α (Ioo t₁ t₂) :=
    (continuousOn_const.mul (proj2L.continuous.comp_continuousOn hT_cd.continuousOn)).div
      hz_cont fun t _ ↦ coordZ_ne_zero (γ t)
  have hφ_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt φ (ψ t) t := fun t ht ↦
    hasDerivAt_planeLinear
      ((hγ.differentiableOn (by norm_num) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht))
  have hψ_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt ψ (α t * ψ t) t := by
    intro t ht
    have hdiff_Tt :=
      (hT_cd.differentiableOn (by norm_num) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
    have hdiff_γt :=
      (hγ.differentiableOn (by norm_num) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
    have h0_L : L (hypAccel γ t) = 0 := by rw [hacc_zero t ht, map_zero]
    rw [hypAccel_def, hypCovDerivAlong_def, deriv_coordZ_comp hdiff_γt] at h0_L
    simp only [map_add, map_sub, map_smul, smul_eq_mul, L, planeLinear_apply, fst_e3Model_zero,
      fst_e3Model_one, mul_zero, add_zero] at h0_L
    have hderiv_eq : L (deriv T t) = α t * ψ t := by
      simp only [α, ψ, Function.comp_apply, L, planeLinear_apply]
      have hz_ne := coordZ_ne_zero (γ t); field_simp [hz_ne] at h0_L ⊢; linarith
    rw [← hderiv_eq]; exact hasDerivAt_planeLinear hdiff_Tt
  have hconst_of_deriv0 : ∀ {h : ℝ → ℝ}, (∀ t ∈ Ioo t₁ t₂, HasDerivAt h 0 t) →
      ∀ s ∈ Ioo t₁ t₂, h s = h s₀ := fun hh s hs ↦
    (convex_Ioo t₁ t₂).is_const_of_fderivWithin_eq_zero
      (fun x hx ↦ (hh x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [fderivWithin_of_isOpen isOpen_Ioo hx]; ext; simp [(hh x hx).deriv])
      hs hs₀
  let A : ℝ → ℝ := fun t ↦ ∫ r in s₀..t, α r
  have hA_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt A (α t) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hα_cont.mono (ordConnected_Ioo.uIcc_subset hs₀ ht)).intervalIntegrable)
      (hα_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hα_cont.continuousAt (isOpen_Ioo.mem_nhds ht))
  let g : ℝ → ℝ := fun t ↦ ψ t * Real.exp (-A t)
  have hψ_zero : ∀ t ∈ Ioo t₁ t₂, ψ t = 0 := fun t ht ↦ by
    have hg_deriv : ∀ r ∈ Ioo t₁ t₂, HasDerivAt g 0 r := fun r hr ↦ by
      have h1 := (hψ_deriv r hr).mul ((hA_deriv r hr).neg.exp)
      have hzero : α r * ψ r * Real.exp (-A r) + ψ r * (Real.exp (-A r) * -α r) = 0 := by ring
      exact h1.congr_deriv hzero
    have hg_const := hconst_of_deriv0 hg_deriv t ht
    have hg_s₀ : g s₀ = 0 := by simp [g, ψ, T, L, planeLinear_apply, hvel₀]
    rw [hg_s₀] at hg_const; exact (mul_eq_zero.mp hg_const).resolve_right (Real.exp_ne_zero _)
  intro s hs
  have hφ_const := hconst_of_deriv0 (fun t ht ↦ by simpa [hψ_zero t ht] using hφ_deriv t ht) s hs
  have hφ_s : φ s = a * coordX (γ s) + b * coordY (γ s) := by simp [φ, L, planeLinear_comp_coe]
  have hφ_s₀ : φ s₀ = d := by simpa [φ, L, planeLinear_comp_coe] using hmem₀
  change a * coordX (γ s) + b * coordY (γ s) = d; linarith

/-- Unit normal vector field `N = (z / √(a² + b²)) (a ∂_x + b ∂_y)` along any vertical plane
`{a x + b y = d}` (`a² + b² ≠ 0`). -/
def verticalPlaneUnitNormal (a b : ℝ) (p : H3) : TangentSpace 𝓘(ℝ, ModelH3) p :=
  (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).symm
    ((coordZ p / Real.sqrt (a ^ 2 + b ^ 2)) • mkModel a b 0)

/-- For `a² + b² ≠ 0`, `verticalPlaneUnitNormal a b p` has unit Riemannian norm at every
`p : H3`. -/
theorem verticalPlaneUnitNormal_norm {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) (p : H3) :
    ‖verticalPlaneUnitNormal a b p‖ = 1 := by
  have hsqrt_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2) :=
    Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) hab.symm)
  have hnorm_mk : ‖mkModel a b 0‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [norm_eq_sqrt_real_inner, inner_mkModel, mul_zero, add_zero, ← sq, ← sq]
  rw [← hypNorm_eq_norm, verticalPlaneUnitNormal, ContinuousLinearEquiv.apply_symm_apply,
    hypNorm_smul, abs_of_pos (div_pos (coordZ_pos p) hsqrt_pos), hypNorm_def, hnorm_mk]
  have hz_ne : coordZ p ≠ 0 := coordZ_ne_zero p
  have hs_ne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := hsqrt_pos.ne'
  field_simp [hz_ne, hs_ne]

/-- For `a² + b² ≠ 0`, the Levi-Civita covariant derivative of `verticalPlaneUnitNormal a b` along
any tangent vector `u` tangent to the vertical plane (`a u_x + b u_y = 0`) vanishes. -/
theorem verticalPlane_leviCivitaConnection_normal_eq_zero {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0)
    (p : H3) {u : TangentSpace 𝓘(ℝ, ModelH3) p}
    (hu : a * (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p u).fst 0 +
      b * (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p u).fst 1 = 0) :
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelH3) H3
      (verticalPlaneUnitNormal a b) p u = 0 := by
  have hsqrt_ne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (by positivity) hab.symm)
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelH3) H3
  let w₀ : ModelH3 := (Real.sqrt (a ^ 2 + b ^ 2))⁻¹ • mkModel a b 0
  have hN_eq : verticalPlaneUnitNormal a b = coordZ • TauCeti.UpperHalfSpace.constantField w₀ :=
    funext fun y ↦ by
      dsimp only [w₀]
      rw [Pi.smul_apply', TauCeti.UpperHalfSpace.constantField_apply, ← map_smul,
        verticalPlaneUnitNormal, smul_smul, div_eq_mul_inv]
  have hcoordZ_eq : coordZ = proj2L ∘ TauCeti.UpperHalfSpace.coe :=
    funext fun y ↦ by simp [proj2L_apply, ← snd_coe_eq_coordZ]
  have hz_mdiff : MDifferentiableAt 𝓘(ℝ, ModelH3) 𝓘(ℝ) coordZ p :=
    hcoordZ_eq ▸ proj2L.differentiableAt.mdifferentiableAt.comp p
      (TauCeti.UpperHalfSpace.contMDiff_coe.mdifferentiable (by simp) p)
  have hc_mdiff : MDifferentiableAt 𝓘(ℝ, ModelH3) ((𝓘(ℝ, ModelH3)).prod 𝓘(ℝ, ModelH3))
      (fun y : H3 ↦ (⟨y, TauCeti.UpperHalfSpace.constantField w₀ y⟩ :
        TangentBundle 𝓘(ℝ, ModelH3) H3)) p :=
    (TauCeti.UpperHalfSpace.contMDiff_constantField w₀ p).mdifferentiableAt (by simp)
  have hleib := congrArg (fun φ ↦ φ u)
    (cov.isCovariantDerivativeOnUniv.leibniz hc_mdiff hz_mdiff (mem_univ p))
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hleib
  apply (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).injective
  rw [map_zero, hN_eq, hleib, map_add, map_smul, map_smul]
  set u_m : ModelH3 := tangentSpaceCastModel 𝓘(ℝ, ModelH3) p u
  have hconst_cov : tangentSpaceCastModel 𝓘(ℝ, ModelH3) p
      (cov (TauCeti.UpperHalfSpace.constantField w₀) p u) = (coordZ p)⁻¹ • -(u_m.snd • w₀) := by
    rw [← (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).symm_apply_apply u,
      TauCeti.UpperHalfSpace.leviCivitaConnection_const_apply p u_m w₀, coordZ_eq_height]
    have hinner : inner ℝ u_m w₀ = 0 := by
      simp only [w₀, real_inner_smul_right, inner_model_eq, fst_mkModel_zero, fst_mkModel_one,
        snd_mkModel, mul_zero, add_zero]
      field_simp [hsqrt_ne]; linarith
    rw [hinner, show w₀.snd = 0 by simp [w₀], zero_smul, zero_sub, zero_smul, sub_zero]
  have hmvf : mvfderiv 𝓘(ℝ, ModelH3) coordZ p u = u_m.snd := by
    have hcoe_u : mfderiv 𝓘(ℝ, ModelH3) 𝓘(ℝ, ModelH3) TauCeti.UpperHalfSpace.coe p u = u_m := by
      rw [show (TauCeti.UpperHalfSpace.coe : H3 → ModelH3) = extChartAt 𝓘(ℝ, ModelH3) p from
        funext fun y ↦ (TauCeti.UpperHalfSpace.chartAt_apply p y).symm,
        ← TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source ModelH3 p)]
      exact TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self p u
    rw [hcoordZ_eq, mvfderiv_comp_apply p proj2L.differentiableAt.mdifferentiableAt
      (TauCeti.UpperHalfSpace.contMDiff_coe.mdifferentiable (by simp) p), hcoe_u,
      mvfderiv_eq_fderiv]
    change fderiv ℝ proj2L (p : ModelH3) u_m = u_m.snd
    rw [proj2L.fderiv]; exact proj2L_apply u_m
  rw [hconst_cov, TauCeti.UpperHalfSpace.constantField_apply,
    (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).apply_symm_apply, hmvf, ← neg_smul, smul_smul,
    mul_inv_cancel₀ (coordZ_ne_zero p), one_smul, neg_smul, neg_add_cancel]

/-- For `a² + b² ≠ 0`, the second fundamental form `II(u, v) = ⟨-∇_u N, v⟩` of the vertical plane
`{a x + b y = d}` vanishes whenever `u` is tangent to the plane (`a u_x + b u_y = 0`). -/
theorem verticalPlaneSecondFundamentalForm_eq_zero {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0)
    (p : H3) {u v : TangentSpace 𝓘(ℝ, ModelH3) p}
    (hu : a * (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p u).fst 0 +
      b * (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p u).fst 1 = 0) :
    inner ℝ
      (-(CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelH3) H3
        (verticalPlaneUnitNormal a b) p u)) v = 0 := by
  rw [verticalPlane_leviCivitaConnection_normal_eq_zero hab p hu, neg_zero, inner_zero_left]

/-! ### Unconditional non-degenerate witness -/

/-- Unconditional non-degenerate witness realizing:
1. a point `p` on the horosphere `ℋ_2 = {z = 2}` with orthonormal tangent vectors `e₁, e₂`
   having mean curvature `(II(e₁, e₁) + II(e₂, e₂)) / 2 = 1`;
2. all six basis Killing vector fields `V, W, P, Q, hypFieldInvX, hypFieldInvY`;
3. a non-constant vertical geodesic `γ` in the vertical plane `{x = 0}` on `(0, 1)`. -/
theorem exists_nondegenerate_hyp_submanifolds_and_killing :
    ∃ (p : H3) (e₁ e₂ : TangentSpace 𝓘(ℝ, ModelH3) p) (γ : ℝ → H3),
      coordZ p = 2 ∧
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 ∧
      (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p e₁).snd = 0 ∧
      (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p e₂).snd = 0 ∧
      (horosphereSecondFundamentalForm 2 p e₁ e₁ + horosphereSecondFundamentalForm 2 p e₂ e₂) / 2 =
        1 ∧
      (TauCeti.Manifold.IsKillingField 𝓘(ℝ, ModelH3) hypFieldV ∧
        TauCeti.Manifold.IsKillingField 𝓘(ℝ, ModelH3) hypFieldW ∧
        TauCeti.Manifold.IsKillingField 𝓘(ℝ, ModelH3) hypFieldP ∧
        TauCeti.Manifold.IsKillingField 𝓘(ℝ, ModelH3) hypFieldQ ∧
        TauCeti.Manifold.IsKillingField 𝓘(ℝ, ModelH3) hypFieldInvX ∧
        TauCeti.Manifold.IsKillingField 𝓘(ℝ, ModelH3) hypFieldInvY) ∧
      TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, ModelH3) γ (Ioo (0 : ℝ) 1) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ verticalPlane 1 0 0) := by
  let p : H3 := mkH3 0 0 2 (by norm_num)
  let e₁ := (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).symm ((2 : ℝ) • e1Model)
  let e₂ := (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).symm ((2 : ℝ) • e2Model)
  let γ : ℝ → H3 := fun s ↦ mkH3 0 0 (Real.exp s) (Real.exp_pos s)
  have hp : coordZ p = 2 := coordZ_mkH3 0 0 2 (by norm_num)
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [← hypNorm_eq_norm, ContinuousLinearEquiv.apply_symm_apply, hypNorm_def, hp, norm_smul,
      Real.norm_of_nonneg (by norm_num), norm_eq_sqrt_real_inner, inner_e1Model_left,
      fst_e1Model_zero, Real.sqrt_one]; norm_num
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [← hypNorm_eq_norm, ContinuousLinearEquiv.apply_symm_apply, hypNorm_def, hp, norm_smul,
      Real.norm_of_nonneg (by norm_num), norm_eq_sqrt_real_inner, inner_e2Model_left,
      fst_e2Model_one, Real.sqrt_one]; norm_num
  have he₁₂ : inner ℝ e₁ e₂ = 0 := by
    rw [← hypInner_eq_inner]
    simp only [e₁, e₂, ContinuousLinearEquiv.apply_symm_apply, hypInner_def,
      real_inner_smul_left, real_inner_smul_right, inner_e1Model_left, fst_e2Model_zero,
      mul_zero, zero_div]
  have he₁_tan : (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p e₁).snd = 0 := by simp [e₁]
  have he₂_tan : (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p e₂).snd = 0 := by simp [e₂]
  have hH :=
    (horosphere_meanCurvature_eq_one (by norm_num) hp he₁_norm he₂_norm he₁₂ he₁_tan he₂_tan).1
  have hγ_coe : (TauCeti.UpperHalfSpace.coe ∘ γ) = fun s ↦ Real.exp s • e3Model :=
    funext fun s ↦ ext_model (by simp [γ]) (by simp [γ]) (by simp [γ])
  have hγ_cd : ContDiff ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) :=
    hγ_coe ▸ (Real.contDiff_exp.of_le (show (2 : ℕ∞ω) ≤ ω from le_top)).smul contDiff_const
  have hT_eq : deriv (TauCeti.UpperHalfSpace.coe ∘ γ) = fun s ↦ Real.exp s • e3Model :=
    funext fun s ↦ by rw [hγ_coe, ((Real.hasDerivAt_exp s).smul_const e3Model).deriv]
  have hT2_eq : deriv (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) = fun s ↦ Real.exp s • e3Model :=
    funext fun s ↦ by rw [hT_eq, ((Real.hasDerivAt_exp s).smul_const e3Model).deriv]
  have hγ_geo : TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, ModelH3) γ (Ioo (0 : ℝ) 1) := by
    rw [isGeodesicCurveOn_iff_hypAccel_eq_zero isOpen_Ioo]
    refine ⟨(TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff.1
      (contMDiff_iff_contDiff.2 hγ_cd)).contMDiffOn, fun s _ ↦ ?_⟩
    have hzd : deriv (coordZ ∘ γ) s = Real.exp s :=
      (HasDerivAt.congr_of_eventuallyEq (Real.hasDerivAt_exp s)
        (Filter.Eventually.of_forall fun t ↦ coordZ_mkH3 0 0 _ (Real.exp_pos t))).deriv
    rw [hypAccel_def, hypCovDerivAlong_def, hT2_eq, hT_eq, coordZ_mkH3, hzd]
    simp only [WithLp.smul_snd, snd_e3Model, mul_one, real_inner_smul_left, real_inner_smul_right,
      inner_e3Model_left, smul_eq_mul]
    have hexp_ne := Real.exp_ne_zero s
    rw [div_self hexp_ne, one_smul,
      show Real.exp s * Real.exp s / Real.exp s = Real.exp s by field_simp [hexp_ne]]
    abel_nf
  refine ⟨p, e₁, e₂, γ, hp, he₁_norm, he₂_norm, he₁₂, he₁_tan, he₂_tan, hH, ?_, hγ_geo, ?_⟩
  · exact ⟨isKillingField_hypFieldV, isKillingField_hypFieldW, isKillingField_hypFieldP,
      isKillingField_hypFieldQ, isKillingField_hypFieldInvX, isKillingField_hypFieldInvY⟩
  · intro s _; rw [mem_verticalPlane_iff, coordX_mkH3, coordY_mkH3]; ring

/-- Unconditional non-degenerate witness realizing a point `p` on `{x = 0}` with unit normal
`verticalPlaneUnitNormal 1 0 p` and vanishing second fundamental form for tangent vectors. -/
theorem exists_nondegenerate_verticalPlane_normal_and_sff :
    ∃ (p : H3) (e₁ e₂ : TangentSpace 𝓘(ℝ, ModelH3) p),
      p ∈ verticalPlane 1 0 0 ∧ ‖verticalPlaneUnitNormal 1 0 p‖ = 1 ∧
      1 * (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p e₁).fst 0 +
        0 * (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p e₁).fst 1 = 0 ∧
      1 * (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p e₂).fst 0 +
        0 * (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p e₂).fst 1 = 0 ∧
      inner ℝ (-(CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelH3) H3
        (verticalPlaneUnitNormal 1 0) p e₁)) e₂ = 0 := by
  let p : H3 := mkH3 0 1 2 (by norm_num)
  let e₁ := (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).symm ((2 : ℝ) • e2Model)
  let e₂ := (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).symm ((2 : ℝ) • e3Model)
  have hab : (1 : ℝ) ^ 2 + 0 ^ 2 ≠ 0 := by norm_num
  have he₁ : 1 * (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p e₁).fst 0 +
      0 * (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p e₁).fst 1 = 0 := by simp [e₁]
  have he₂ : 1 * (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p e₂).fst 0 +
      0 * (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p e₂).fst 1 = 0 := by simp [e₂]
  exact ⟨p, e₁, e₂, by simp [p], verticalPlaneUnitNormal_norm hab p, he₁, he₂,
    verticalPlaneSecondFundamentalForm_eq_zero hab p he₁⟩

end Papers.arxiv_2507_12861
end
end
