module

public import Papers.arxiv_2508_16323.SurfaceIntersection
public import Papers.arxiv_2508_16323.SymplecticVectors

import PaperLib.AlgebraicTopology.Singular.SimplicialVolume
import PaperLib.Topology.Surface.EulerGenus
import PaperLib.Topology.SurfaceMappingClass.BlockSpanCurves
import PaperLib.Topology.SurfaceMappingClass.DeckMappingClass
import PaperLib.Topology.SurfaceMappingClass.DiskChordGeometry
import PaperLib.Topology.SurfaceMappingClass.DnbSurfaceClassification
import PaperLib.Topology.SurfaceMappingClass.HyperbolicCover
import PaperLib.Topology.SurfaceMappingClass.HyperbolicCuffs
import PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization
import PaperLib.Topology.SurfaceMappingClass.PolygonDisk
import PaperLib.Topology.SurfaceMappingClass.PolygonQuotientModel
import PaperLib.Topology.SurfaceMappingClass.RadoTriangulation
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Geometry.Manifold.Instances.Torus
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Circle.Loop

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferit Öztürk, "Curves on surfaces with
   prescribed pairwise intersection numbers", arXiv:2508.16323,
   https://arxiv.org/abs/2508.16323v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Surface Realization Sufficiency, Genus Zero, and Universal Genus Upper Bounds

Establishes:
1. Exact genus-`0` characterization (`RealizableOnGenus 0 m ↔ m = 0`).
2. Contractible and essential simple closed curves on `Circle × Circle` and `HyperbolicSurface hg2`,
   yielding general `g ≥ 1` vector realization sufficiency (`realizableOnGenus_of_vectors`).
3. Uniform constructive upper bound `RealizableOnGenus (N - 1) m` for all `N ≥ 2` (and hence
   finiteness / nonemptiness of `{g | RealizableOnGenus g m}` and `minGenus m = 0 ↔ m = 0`).
-/

public section

open AlgebraicTopology CategoryTheory Metric Matrix Set Topology UpperHalfPlane
open Homeomorph.MappingClassGroup TauCeti TauCeti.SurfaceGroup.Orientable TauCeti.UpperHalfPlane
open scoped MatrixGroups Real unitInterval

namespace Papers.arxiv_2508_16323

/-! ### 1. Genus `0` (`S²`) Characterization -/

theorem algebraicIntersection_eq_zero_of_surfaceGenus_zero
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (hg0 : TauCeti.surfaceGenus S = 0)
    (x y : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) :
    algebraicIntersection o hE x y = 0 := by
  obtain ⟨w, hw, ⟨ePoly⟩⟩ :=
    exists_surfaceWord_homeomorph_of_closed_surface (S := S) (E := E) hE
  rcases polygonQuotient_orientable_of_homologicalOrientation hE ⟨o⟩ hw ePoly with
    ⟨eSph⟩ | ⟨g, hg1, ⟨eG⟩⟩
  · obtain ⟨eSph'⟩ := eSph
    obtain ⟨eOne⟩ := polygonQuotient_sphereWord_homeomorph
    have heq : Module.finrank ℝ ℂ + 1 = Fintype.card (Fin 3) := by
      rw [Complex.finrank_real_complex]; rfl
    let e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      (eSph'.trans eOne).trans (onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) heq)
    have hsc : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
    obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
    have hSubF : Subsingleton (FundamentalGroup S x₀) :=
      ⟨fun a b ↦ (FundamentalGroup.homeomorphMulEquiv e x₀).injective (Subsingleton.elim _ _)⟩
    have hSubH1 : Subsingleton (((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) := by
      refine ⟨fun z₁ z₂ ↦
        (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀).symm.injective
          (Additive.toMul.injective ?_)⟩
      induction ((TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀).symm z₁).toMul
        using QuotientGroup.induction_on with | H g₁ =>
      induction ((TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀).symm z₂).toMul
        using QuotientGroup.induction_on with | H g₂ =>
      rw [Subsingleton.elim g₁ g₂]
    rw [Subsingleton.elim x 0, algebraicIntersection_zero_left]
  · exfalso
    by_cases hg_eq : g = 1
    · subst hg_eq
      obtain ⟨eT⟩ := polygonQuotient_orientableWord_one_homeomorph
      have h1 : TauCeti.surfaceGenus S = 1 := by
        rw [(eG.trans eT).surfaceGenus_eq, TauCeti.surfaceGenus_circle_prod_circle]
      omega
    · have hg2 : 2 ≤ g := by omega
      have : NeZero g := ⟨by omega⟩
      have hhyp :=
        (eG.trans (polygonQuotientOrientableHomeomorphHyperbolicSurface hg2)).surfaceGenus_eq
      rw [surfaceGenus_hyperbolicSurface hg2] at hhyp
      omega

private noncomputable def sphereEquatorCurve :
    C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun z := ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![(z : ℂ).re, (z : ℂ).im, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 3, ‖![(z : ℂ).re, (z : ℂ).im, (0 : ℝ)] i‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.norm_eq_abs, sq_abs]
      simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
    simpa [EuclideanSpace.equiv] using hsum⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact continuous_const

private lemma sphereEquatorCurve_injective : Function.Injective sphereEquatorCurve := by
  intro z₁ z₂ h
  have h0 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ p.1 0) h
  have h1 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ p.1 1) h
  change (z₁ : ℂ).re = (z₂ : ℂ).re at h0
  change (z₁ : ℂ).im = (z₂ : ℂ).im at h1
  exact Subtype.ext (Complex.ext h0 h1)

/-- Exact genus-`0` characterization: an `N`-scheme `m` is realizable on the `2`-sphere if and
only if `m = 0`. -/
theorem realizableOnGenus_zero_iff {N : ℕ} (m : NScheme N) : RealizableOnGenus 0 m ↔ m = 0 := by
  rw [realizableOnGenus_def]
  constructor
  · rintro ⟨S, E, _, _, _, _, _, _, _, _, o, hE, hg0, γ, hγ⟩
    ext i j hij
    rw [realizesOnSurface_def] at hγ
    rw [← hγ.2 i j hij, NScheme.zero_apply]
    exact algebraicIntersection_eq_zero_of_surfaceGenus_zero o hE hg0 _ _
  · rintro rfl
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)
    refine ⟨sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2),
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance,
      TauCeti.HomologicalOrientation.euclideanSphereHomologicalOrientation 1,
      finrank_euclideanSpace_fin, TauCeti.surfaceGenus_sphere_of_two_le (n := 2) le_rfl,
      fun _ ↦ sphereEquatorCurve, ?_⟩
    rw [realizesOnSurface_def]
    refine ⟨fun _ ↦ sphereEquatorCurve_injective, fun i j _ ↦ ?_⟩
    exact algebraicIntersection_eq_zero_of_surfaceGenus_zero
      (TauCeti.HomologicalOrientation.euclideanSphereHomologicalOrientation 1)
      finrank_euclideanSpace_fin (TauCeti.surfaceGenus_sphere_of_two_le (n := 2) le_rfl) _ _

/-! ### 2. Contractible and Essential Simple Closed Curves, and General `g ≥ 1` Realization -/

private noncomputable def torusSmallLoop : C(Circle, Circle × Circle) where
  toFun z := (Circle.exp ((z : ℂ).re / 4), Circle.exp ((z : ℂ).im / 4))
  continuous_toFun :=
    (Circle.exp.continuous.comp
      ((Complex.continuous_re.comp continuous_subtype_val).div_const 4)).prodMk
      (Circle.exp.continuous.comp
        ((Complex.continuous_im.comp continuous_subtype_val).div_const 4))

private lemma torusSmallLoop_injective : Function.Injective torusSmallLoop := by
  have hExp : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 →
      Circle.exp (a / 4) = Circle.exp (b / 4) → a = b := by
    intro a b ha hb heq
    rw [Circle.exp_eq_exp] at heq
    obtain ⟨m, hm⟩ := heq
    have hdiff : |(a - b) / 4| ≤ 1 / 2 := by
      have h1 : |a - b| ≤ 2 := (abs_sub a b).trans (by linarith)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have hm0 : m = 0 := by
      have hmpi : (m : ℝ) * (2 * Real.pi) = (a - b) / 4 := by linarith
      have habs : |(m : ℝ)| * (2 * Real.pi) ≤ 1 / 2 := by
        rw [← abs_of_pos (by positivity : 0 < 2 * Real.pi), ← abs_mul, hmpi]
        exact hdiff
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      by_contra hm_ne
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
      nlinarith
    subst hm0
    linarith
  intro z₁ z₂ hz
  have h1 := congrArg Prod.fst hz
  have h2 := congrArg Prod.snd hz
  have hz1_norm : ‖(z₁ : ℂ)‖ = 1 := Circle.norm_coe z₁
  have hz2_norm : ‖(z₂ : ℂ)‖ = 1 := Circle.norm_coe z₂
  have hre := hExp (hz1_norm ▸ Complex.abs_re_le_norm (z₁ : ℂ))
    (hz2_norm ▸ Complex.abs_re_le_norm (z₂ : ℂ)) h1
  have him := hExp (hz1_norm ▸ Complex.abs_im_le_norm (z₁ : ℂ))
    (hz2_norm ▸ Complex.abs_im_le_norm (z₂ : ℂ)) h2
  exact Subtype.ext (Complex.ext hre him)

private lemma curveHomologyClass_torusSmallLoop :
    curveHomologyClass torusSmallLoop = 0 := by
  have hhom :
      torusSmallLoop.Homotopic (ContinuousMap.const Circle ((1 : Circle), (1 : Circle))) := by
    refine ⟨⟨fun p ↦ (Circle.exp ((1 - (p.1 : ℝ)) * (p.2 : ℂ).re / 4),
        Circle.exp ((1 - (p.1 : ℝ)) * (p.2 : ℂ).im / 4)), ?_⟩, ?_, ?_⟩
    · refine (Circle.exp.continuous.comp ?_).prodMk (Circle.exp.continuous.comp ?_)
      · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd))).div_const 4
      · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd))).div_const 4
    · intro z
      change (Circle.exp ((1 - ((0 : I) : ℝ)) * (z : ℂ).re / 4),
        Circle.exp ((1 - ((0 : I) : ℝ)) * (z : ℂ).im / 4)) = torusSmallLoop z
      have h0 : ((0 : I) : ℝ) = 0 := rfl
      rw [h0]
      simp [torusSmallLoop]
      rfl
    · intro z; simp
  rw [curveHomologyClass_eq_of_homotopic hhom, curveHomologyClass_const]

private lemma polygonQuotientMk_eq_of_norm_lt_one_aux (w : List (ℕ × Bool))
    {x y : closedBall (0 : ℂ) 1} (hx : ‖(x : ℂ)‖ < 1)
    (heq : polygonQuotientMk w x = polygonQuotientMk w y) : x = y := by
  have hrel : ∀ {a b}, Relation.EqvGen (polygonRel w) a b →
      a = b ∨ (‖(a : ℂ)‖ = 1 ∧ ‖(b : ℂ)‖ = 1) := by
    intro a b h
    induction h with
    | rel _ _ hab =>
      right
      rw [polygonRel_def] at hab
      rcases hab with ⟨_, _, _, -, -, rfl, rfl⟩
      refine ⟨by rw [polygonArc_eq_circlePt, polygonCirclePt_val, Complex.norm_exp_ofReal_mul_I],
        by split_ifs <;>
          rw [polygonArc_eq_circlePt, polygonCirclePt_val, Complex.norm_exp_ofReal_mul_I]⟩
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih => rcases ih with rfl | ⟨h1, h2⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨h2, h1⟩]
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨h1, _⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨_, h2⟩ <;> exact Or.inr ⟨h1, by assumption⟩
  rcases hrel ((polygonQuotientMk_eq_iff w x y).mp heq) with rfl | ⟨h1, _⟩
  · rfl
  · linarith

private noncomputable def hypSmallLoop {g : ℕ} (hg2 : 2 ≤ g) :
    C(Circle, HyperbolicSurface hg2) :=
  let _ : NeZero g := ⟨by omega⟩
  let eH := polygonQuotientOrientableHomeomorphHyperbolicSurface hg2
  ⟨fun z ↦ eH (polygonQuotientMk (orientableWord g) ⟨(z : ℂ) / 2, by
    rw [mem_closedBall_zero_iff, norm_div, Circle.norm_coe]
    norm_num⟩), by
    refine eH.continuous.comp ((isQuotientMap_polygonQuotientMk _).continuous.comp ?_)
    exact (continuous_subtype_val.div_const 2).subtype_mk _⟩

private lemma hypSmallLoop_injective {g : ℕ} (hg2 : 2 ≤ g) :
    Function.Injective (hypSmallLoop hg2) := by
  have : NeZero g := ⟨by omega⟩
  intro z₁ z₂ hz
  let eH := polygonQuotientOrientableHomeomorphHyperbolicSurface hg2
  have hlt : ‖((z₁ : ℂ) / 2)‖ < 1 := by
    rw [norm_div, Circle.norm_coe]
    norm_num
  have h1 := polygonQuotientMk_eq_of_norm_lt_one_aux (orientableWord g) hlt (eH.injective hz)
  have h2 := congrArg (fun p : closedBall (0 : ℂ) 1 ↦ 2 * (p : ℂ)) h1
  dsimp only at h2
  have h3 : (z₁ : ℂ) = (z₂ : ℂ) := by linear_combination h2
  exact Subtype.ext h3

private lemma curveHomologyClass_hypSmallLoop {g : ℕ} (hg2 : 2 ≤ g) :
    curveHomologyClass (hypSmallLoop hg2) = 0 := by
  have : NeZero g := ⟨by omega⟩
  let eH := polygonQuotientOrientableHomeomorphHyperbolicSurface hg2
  let x₀ := eH (polygonQuotientMk (orientableWord g) ⟨0, mem_closedBall_self zero_le_one⟩)
  have hhom : (hypSmallLoop hg2).Homotopic (ContinuousMap.const Circle x₀) := by
    refine ⟨⟨fun p ↦ eH (polygonQuotientMk (orientableWord g) ⟨(1 - (p.1 : ℝ)) * (p.2 : ℂ) / 2, by
      have h1 : ‖((1 : ℂ) - ((p.1 : ℝ) : ℂ))‖ = 1 - (p.1 : ℝ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2)]
      have h2 : ‖(p.2 : ℂ)‖ = 1 := Circle.norm_coe p.2
      have h3 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [mem_closedBall_zero_iff, norm_div, norm_mul]
      change ‖((1 : ℂ) - ((p.1 : ℝ) : ℂ))‖ * ‖(p.2 : ℂ)‖ / ‖(2 : ℂ)‖ ≤ 1
      rw [h1, h2, h3, mul_one]
      have h0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
      linarith⟩), ?_⟩, ?_, ?_⟩
    · refine eH.continuous.comp ((isQuotientMap_polygonQuotientMk _).continuous.comp ?_)
      refine Continuous.subtype_mk ?_ _
      exact (((continuous_const.sub (Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_fst))).mul
        (continuous_subtype_val.comp continuous_snd)).div_const 2)
    · intro z
      have hz : (⟨(1 - ((0 : I) : ℝ)) * (z : ℂ) / 2, by
          have h0 : ((0 : I) : ℝ) = 0 := rfl
          have h2 : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
          rw [mem_closedBall_zero_iff, h0]
          norm_num [h2]⟩ :
          closedBall (0 : ℂ) 1) = ⟨(z : ℂ) / 2, by
          rw [mem_closedBall_zero_iff, norm_div, Circle.norm_coe]; norm_num⟩ := by
        ext; simp
      change eH (polygonQuotientMk (orientableWord g) _) =
        eH (polygonQuotientMk (orientableWord g) _)
      rw [hz]
    · intro z
      have hz : (⟨(1 - ((1 : I) : ℝ)) * (z : ℂ) / 2, by
          have h1 : ((1 : I) : ℝ) = 1 := rfl
          rw [h1]; simp⟩ : closedBall (0 : ℂ) 1) =
          ⟨0, mem_closedBall_self zero_le_one⟩ := by
        ext; simp
      change eH (polygonQuotientMk (orientableWord g) _) =
        eH (polygonQuotientMk (orientableWord g) _)
      rw [hz]
  rw [curveHomologyClass_eq_of_homotopic hhom, curveHomologyClass_const]

private noncomputable def myHandlePath {g : ℕ} (hg2 : 2 ≤ g) : Icc (0 : ℝ) 1 → ℍ :=
  fun u ↦ diskToH hg2 (diskChord (4 * g) (1 / 2) (5 / 2) u)

private lemma myHandlePath_end {g : ℕ} (hg2 : 2 ≤ g) :
    myHandlePath hg2 ⟨1, zero_le_one, le_rfl⟩ =
      (handleCuff hg2 ⟨0, by omega⟩ : PSL(2, ℝ)) •
        myHandlePath hg2 ⟨0, le_rfl, zero_le_one⟩ := by
  have : NeZero g := ⟨by omega⟩
  have hsmul := surfaceSideGen_smul_diskToH hg2 ⟨0, by omega⟩ ⟨1 / 2, by norm_num, by norm_num⟩
  have hcomm : ((commutatorPair g ⟨0, by omega⟩ : Fin (4 * g)) : ℝ) + (1 - 1 / 2) = 5 / 2 := by
    simp only [commutatorPair_def]
    norm_num
  have h0 : ((⟨0, by omega⟩ : Fin (4 * g)) : ℝ) + (1 / 2 : ℝ) = 1 / 2 := by norm_num
  simp only [myHandlePath, diskChord_one, diskChord_zero]
  rw [handleCuff_def]
  dsimp only at hsmul
  rw [h0, hcomm] at hsmul
  exact hsmul.symm

private noncomputable def myHandleCurve {g : ℕ} (hg2 : 2 ≤ g) : ℝ → ℍ :=
  extendEquivariantPath (handleCuff hg2 ⟨0, by omega⟩ : PSL(2, ℝ)) (myHandlePath hg2)

private lemma continuous_myHandleCurve {g : ℕ} (hg2 : 2 ≤ g) : Continuous (myHandleCurve hg2) :=
  continuous_extendEquivariantPath
    ((continuous_diskToH hg2).comp (continuous_diskChord (4 * g) (1 / 2) (5 / 2)))
    (myHandlePath_end hg2)

private lemma myHandleCurve_add_one {g : ℕ} (hg2 : 2 ≤ g) (t : ℝ) :
    myHandleCurve hg2 (t + 1) = (handleCuff hg2 ⟨0, by omega⟩ : PSL(2, ℝ)) • myHandleCurve hg2 t :=
  extendEquivariantPath_add_one _ _ t

private noncomputable def hypHandleCuffLoop {g : ℕ} (hg2 : 2 ≤ g) :
    C(Circle, HyperbolicSurface hg2) :=
  TopologicalSpace.descendPeriodicCircle
    (fun t ↦ TauCeti.UpperHalfPlane.hyperbolicSurfaceProj hg2 (myHandleCurve hg2 t))
    ((hyperbolicSurfaceProj_isQuotientCoveringMap hg2).isCoveringMap.continuous.comp
      (continuous_myHandleCurve hg2))
    fun t ↦ by
      rw [myHandleCurve_add_one]
      exact (TauCeti.UpperHalfPlane.hyperbolicSurfaceProj_isQuotientCoveringMap hg2).map_smul _

private lemma eq_exp_fract_of_circle (u : Circle) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ u = Circle.exp (2 * Real.pi * t) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  let s := θ / (2 * Real.pi)
  refine ⟨Int.fract s, Int.fract_nonneg s, Int.fract_lt_one s, ?_⟩
  rw [Circle.exp_eq_exp]
  refine ⟨⌊s⌋, ?_⟩
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  calc θ = 2 * Real.pi * s := by dsimp [s]; field_simp
    _ = 2 * Real.pi * (Int.fract s + (⌊s⌋ : ℝ)) :=
        congrArg (2 * Real.pi * ·) (Int.fract_add_floor s).symm
    _ = 2 * Real.pi * Int.fract s + (⌊s⌋ : ℝ) * (2 * Real.pi) := by ring

private lemma diskChord_injective_of_ne {N : ℕ} {a b : ℝ} (hN : 0 < N)
    (ha0 : 0 ≤ a) (hab : a < b) (hbN : b < N) :
    Function.Injective (diskChord N a b) := by
  intro u₁ u₂ hu
  have hne : diskBoundaryPt N a ≠ diskBoundaryPt N b := fun h ↦
    hab.ne (diskBoundaryPt_injective_on hN ha0 (lt_trans hab hbN) (le_trans ha0 hab.le) hbN h)
  have hval : (diskChord N a b u₁ : ℂ) = (diskChord N a b u₂ : ℂ) := congrArg Subtype.val hu
  rw [diskChord_val, diskChord_val] at hval
  set r₁ : ℂ := ((u₁ : ℝ) : ℂ)
  set r₂ : ℂ := ((u₂ : ℝ) : ℂ)
  set za : ℂ := (diskBoundaryPt N a : ℂ)
  set zb : ℂ := (diskBoundaryPt N b : ℂ)
  have hval' : (1 - r₁) * za + r₁ * zb = (1 - r₂) * za + r₂ * zb := by
    simpa [r₁, r₂, za, zb] using hval
  have hpt : za ≠ zb := fun h ↦ hne (Subtype.ext h)
  have hsub : (r₁ - r₂) * (zb - za) = 0 := by linear_combination hval'
  rcases mul_eq_zero.mp hsub with h | h
  · exact Subtype.ext (Complex.ofReal_inj.mp (sub_eq_zero.mp h))
  · exact absurd (sub_eq_zero.mp h).symm hpt

private lemma hypHandleCuffLoop_injective {g : ℕ} (hg2 : 2 ≤ g) :
    Function.Injective (hypHandleCuffLoop hg2) := by
  intro u₁ u₂ hu
  obtain ⟨t₁, ht1_0, ht1_1, rfl⟩ := eq_exp_fract_of_circle u₁
  obtain ⟨t₂, ht2_0, ht2_1, rfl⟩ := eq_exp_fract_of_circle u₂
  change hypHandleCuffLoop hg2 (Circle.exp (2 * Real.pi * t₁)) =
    hypHandleCuffLoop hg2 (Circle.exp (2 * Real.pi * t₂)) at hu
  simp only [hypHandleCuffLoop, TopologicalSpace.descendPeriodicCircle_apply_exp] at hu
  obtain ⟨γ, hγ⟩ := Quotient.exact hu
  let j0 : Fin g := ⟨0, by omega⟩
  let u₁I : Icc (0 : ℝ) 1 := ⟨t₁, ht1_0, ht1_1.le⟩
  let u₂I : Icc (0 : ℝ) 1 := ⟨t₂, ht2_0, ht2_1.le⟩
  have hc1 : myHandleCurve hg2 t₁ =
      diskToH hg2 (diskChord (4 * g) (1 / 2) (5 / 2) u₁I) :=
    extendEquivariantPath_of_mem_Ico (handleCuff hg2 j0 : PSL(2, ℝ))
      (myHandlePath hg2) (u := u₁I) ht1_1
  have hc2 : myHandleCurve hg2 t₂ =
      diskToH hg2 (diskChord (4 * g) (1 / 2) (5 / 2) u₂I) :=
    extendEquivariantPath_of_mem_Ico (handleCuff hg2 j0 : PSL(2, ℝ))
      (myHandlePath hg2) (u := u₂I) ht2_1
  have heq : ((γ : hyperbolicSurfaceGroup hg2) : PSL(2, ℝ)) •
      diskToH hg2 (diskChord (4 * g) (1 / 2) (5 / 2) u₂I) =
      ((1 : hyperbolicSurfaceGroup hg2) : PSL(2, ℝ)) •
      diskToH hg2 (diskChord (4 * g) (1 / 2) (5 / 2) u₁I) := by
    rw [OneMemClass.coe_one, one_smul, ← hc1, ← hc2]
    exact hγ
  have hx₂_mem : diskChord (4 * g) (1 / 2) (5 / 2) u₂I ∈ handleCuffFootprint g j0 := by
    rw [handleCuffFootprint_def]
    exact ⟨u₂I, by simp [j0]⟩
  have h4g : (5 / 2 : ℝ) < (4 * g : ℕ) := by
    have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
    push_cast; linarith
  rcases eq_or_eq_sideGen_of_smul_eq hg2 (handleCuffFootprint_nonVertex hg2 j0 _ hx₂_mem) heq with
    ⟨hxy, _⟩ | ⟨k, t, ht0, ht1, hx2_arc, hx1_pair, -⟩
  · have huI := diskChord_injective_of_ne (by omega : 0 < 4 * g)
      (by norm_num) (by norm_num) h4g hxy
    have ht_eq : t₂ = t₁ := (congrArg Subtype.val huI).symm
    rw [ht_eq]
  · have hx_end : ∀ (u : Icc (0 : ℝ) 1), (u : ℝ) < 1 →
        (∃ k' t', diskChord (4 * g) (1 / 2) (5 / 2) u = polygonArc (4 * g) k' t') →
        (u : ℝ) = 0 := by
      intro u hu1 ⟨k', t', hku⟩
      by_contra hu0
      have h12 : (1 / 2 : ℝ) < (4 * g : ℕ) := lt_trans (by norm_num) h4g
      have hball := diskChord_mem_ball
        (fun h ↦ (by norm_num : (1 / 2 : ℝ) < 5 / 2).ne
          (diskBoundaryPt_injective_on (by omega) (by norm_num) h12 (by norm_num) h4g h))
        (lt_of_le_of_ne u.2.1 (Ne.symm hu0)) hu1 (a := 1 / 2) (b := 5 / 2) (N := 4 * g)
      rw [hku, mem_ball_zero_iff, polygonArc_val] at hball
      rw [show (2 * (Real.pi : ℂ) * Complex.I * ((k' : ℝ) + (t' : ℝ)) / ((4 * g : ℕ) : ℝ)) =
          (((2 * Real.pi * ((k' : ℝ) + (t' : ℝ)) / (4 * g : ℕ)) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I] at hball
      linarith
    have hx1_arc : diskChord (4 * g) (1 / 2) (5 / 2) u₁I =
        polygonArc (4 * g) (commutatorPair g k) (flipUnit t) := by
      rw [hx1_pair, hx2_arc, diskBoundaryPair_polygonArc hg2 k ht0 ht1]
    have h2_0 := hx_end u₂I ht2_1 ⟨k, t, hx2_arc⟩
    have h1_0 := hx_end u₁I ht1_1 ⟨commutatorPair g k, flipUnit t, hx1_arc⟩
    rw [show (t₁ : ℝ) = 0 from h1_0, show (t₂ : ℝ) = 0 from h2_0]

private lemma curveHomologyClass_hypHandleCuffLoop_primitive {g : ℕ} (hg2 : 2 ≤ g) :
    let x₀ := hypHandleCuffLoop hg2 1
    IsPrimitiveVec (h1ChainsEquiv x₀ (hyperbolicSurfaceFundamentalGroupMulEquiv hg2 x₀)
      (curveHomologyClass (hypHandleCuffLoop hg2))) := by
  intro x₀
  let pFun : Icc (0 : ℝ) 1 → HyperbolicSurface hg2 := fun t ↦
    TauCeti.UpperHalfPlane.hyperbolicSurfaceProj hg2 (myHandleCurve hg2 t)
  have hp0 : pFun 0 = x₀ := by
    have h0 := (TopologicalSpace.descendPeriodicCircle_apply_exp
      (fun t ↦ TauCeti.UpperHalfPlane.hyperbolicSurfaceProj hg2 (myHandleCurve hg2 t))
      ((hyperbolicSurfaceProj_isQuotientCoveringMap hg2).isCoveringMap.continuous.comp
        (continuous_myHandleCurve hg2))
      (fun t ↦ by
        rw [myHandleCurve_add_one]
        exact (TauCeti.UpperHalfPlane.hyperbolicSurfaceProj_isQuotientCoveringMap hg2).map_smul _)
      0).symm
    change pFun 0 = hypHandleCuffLoop hg2 (Circle.exp (2 * Real.pi * 0)) at h0
    simpa [x₀] using h0
  have hp1 : pFun 1 = x₀ := by
    have h1 : myHandleCurve hg2 ((1 : Icc (0 : ℝ) 1) : ℝ) =
        (handleCuff hg2 ⟨0, by omega⟩ : PSL(2, ℝ)) • myHandleCurve hg2 0 := by
      change myHandleCurve hg2 (1 : ℝ) = _
      rw [← zero_add (1 : ℝ), myHandleCurve_add_one]
    have hq : hyperbolicSurfaceProj hg2
        ((handleCuff hg2 ⟨0, by omega⟩ : PSL(2, ℝ)) • myHandleCurve hg2 0) =
        hyperbolicSurfaceProj hg2 (myHandleCurve hg2 0) :=
      Quotient.sound ⟨handleCuff hg2 ⟨0, by omega⟩, rfl⟩
    change hyperbolicSurfaceProj hg2 (myHandleCurve hg2 ((1 : Icc (0 : ℝ) 1) : ℝ)) = x₀
    rw [h1, hq]
    exact hp0
  let η : Path x₀ x₀ :=
    { toFun := pFun
      continuous_toFun :=
        ((hyperbolicSurfaceProj_isQuotientCoveringMap hg2).isCoveringMap.continuous.comp
          (continuous_myHandleCurve hg2)).comp continuous_subtype_val
      source' := hp0
      target' := hp1 }
  have hloop : curveHomologyClass (hypHandleCuffLoop hg2) =
      TauCeti.HurewiczOne.H₁AddEquivHomology (TopCat.of (HyperbolicSurface hg2))
        (TauCeti.HurewiczOne.loopClass η) := by
    rw [curveHomologyClass_def, circleFundClass_eq_loopClass,
      ContinuousMap.singularHomologyMap_loopClass]
    congr 1
    exact TauCeti.HurewiczOne.loopClass_eq_of_apply_eq _ _ fun t ↦ by
      change (hypHandleCuffLoop hg2) (Circle.expLoop t) = pFun t
      rw [Circle.expLoop_apply]
      exact TopologicalSpace.descendPeriodicCircle_apply_exp _ _ _ (t : ℝ)
  have hqc := TauCeti.UpperHalfPlane.hyperbolicSurfaceProj_isQuotientCoveringMap hg2
  let y₀ : hyperbolicSurfaceProj hg2 ⁻¹' {x₀} := ⟨myHandleCurve hg2 0, hp0⟩
  let Γ : C(I, ℍ) := ⟨fun t : I ↦ myHandleCurve hg2 t,
    (continuous_myHandleCurve hg2).comp continuous_subtype_val⟩
  have hlift : hqc.fundamentalGroupToMulOpposite y₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η)) =
      MulOpposite.op (handleCuff hg2 ⟨0, by omega⟩) :=
    hqc.fundamentalGroupToMulOpposite_apply_mk_eq (p := hyperbolicSurfaceProj hg2) (Γ := Γ)
      (by ext t; rfl) (by simp [Γ, y₀])
      (by
        change myHandleCurve hg2 1 =
          (handleCuff hg2 ⟨0, by omega⟩ : PSL(2, ℝ)) • myHandleCurve hg2 0
        rw [← zero_add (1 : ℝ), myHandleCurve_add_one])
  let mulOppInv : (hyperbolicSurfaceGroup hg2)ᵐᵒᵖ →* hyperbolicSurfaceGroup hg2 :=
    { toFun := fun a ↦ a.unop⁻¹
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [_root_.mul_inv_rev] }
  let coordProj : Multiplicative (Fin (g + g) → ℤ) →* Multiplicative ℤ :=
    { toFun := fun v ↦
        Multiplicative.ofAdd (-v.toAdd (finSumFinEquiv (Sum.inr (Fin.rev ⟨0, by omega⟩))))
      map_one' := by simp
      map_mul' := fun v w ↦ by
        apply Multiplicative.toAdd.injective
        simp; ring }
  let fHom : FundamentalGroup (HyperbolicSurface hg2) x₀ →* Multiplicative ℤ :=
    ((coordProj.comp (abHom g)).comp (surfaceGroupToOrientable hg2)).comp
      (mulOppInv.comp (hqc.fundamentalGroupToMulOpposite y₀))
  let eHur := TauCeti.HurewiczOne.hurewiczHomologyAddEquiv
    (X := TopCat.of (HyperbolicSurface hg2)) x₀
  let ψ₀ : ((TauCeti.singularChains ℤ).obj (TopCat.of (HyperbolicSurface hg2))).homology 1 →+ ℤ :=
    { toFun := fun z ↦ ((Group.Abelianization.lift fHom) (eHur.symm z).toMul).toAdd
      map_zero' := by simp
      map_add' := fun z₁ z₂ ↦ by simp [map_mul] }
  have hψ₀ : ψ₀ (curveHomologyClass (hypHandleCuffLoop hg2)) = 1 := by
    let αη : FundamentalGroup (TopCat.of (HyperbolicSurface hg2)) x₀ :=
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η)
    have hη_hur : eHur (Additive.ofMul (Group.Abelianization.of αη)) =
        TauCeti.HurewiczOne.H₁AddEquivHomology (TopCat.of (HyperbolicSurface hg2))
          (TauCeti.HurewiczOne.loopClass η) :=
      TauCeti.HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk
        (X := TopCat.of (HyperbolicSurface hg2)) η
    have heq : eHur.symm (curveHomologyClass (hypHandleCuffLoop hg2)) =
        Additive.ofMul (Group.Abelianization.of αη) := by
      rw [hloop, ← hη_hur]
      exact eHur.symm_apply_apply (Additive.ofMul (Group.Abelianization.of αη))
    have hψ_val : ψ₀ (curveHomologyClass (hypHandleCuffLoop hg2)) =
        ((Group.Abelianization.lift fHom) (Group.Abelianization.of αη)).toAdd := by
      change ((Group.Abelianization.lift fHom)
        (eHur.symm (curveHomologyClass (hypHandleCuffLoop hg2))).toMul).toAdd = _
      rw [heq]
      rfl
    rw [hψ_val, Group.Abelianization.lift_apply_of]
    simp only [fHom, MonoidHom.comp_apply]
    change (coordProj (abHom g (surfaceGroupToOrientable hg2 (mulOppInv
      (hqc.fundamentalGroupToMulOpposite y₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η))))))).toAdd = 1
    rw [hlift]
    have h1 : mulOppInv (MulOpposite.op (handleCuff hg2 ⟨0, by omega⟩)) =
        (handleCuff hg2 ⟨0, by omega⟩)⁻¹ := rfl
    rw [h1, map_inv, surfaceGroupToOrientable_handleCuff, map_inv, abHom_b]
    let idx : Fin (g + g) :=
      finSumFinEquiv ((Sum.inr (Fin.rev ⟨0, Nat.zero_lt_of_lt hg2⟩) : Fin g ⊕ Fin g))
    change (-(-Pi.single (M := fun _ ↦ ℤ) idx (1 : ℤ) idx)) = 1
    simp [idx]
  let eπ := hyperbolicSurfaceFundamentalGroupMulEquiv hg2 x₀
  let ψ : (Fin (g + g) → ℤ) →+ ℤ := ψ₀.comp (h1ChainsEquiv x₀ eπ).symm.toAddMonoidHom
  let v := h1ChainsEquiv x₀ eπ (curveHomologyClass (hypHandleCuffLoop hg2))
  rw [isPrimitiveVec_def]
  refine ⟨fun i ↦ ψ (Pi.single i 1), ?_⟩
  have hv_exp : v = ∑ i, v i • Pi.single i (1 : ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hsum : v ⬝ᵥ (fun i ↦ ψ (Pi.single i 1)) = ψ v := by
    rw [dotProduct]
    conv_rhs => rw [hv_exp, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, smul_eq_mul]
  rw [hsum]
  change ψ₀ ((h1ChainsEquiv x₀ eπ).symm v) = 1
  dsimp only [v]
  rw [AddEquiv.symm_apply_apply]
  exact hψ₀

/-- Formula for `u ⬝ᵥ (JFin g ℤ *ᵥ w)` in terms of `Fin.castAdd g` and `Fin.natAdd g`. -/
theorem dotProduct_jFin_mulVec {g : ℕ} (u w : Fin (g + g) → ℤ) :
    u ⬝ᵥ (JFin g ℤ *ᵥ w) =
      ∑ k : Fin g, (u (Fin.natAdd g k) * w (Fin.castAdd g k) -
        u (Fin.castAdd g k) * w (Fin.natAdd g k)) := by
  have j_cc (k l : Fin g) :
      JFin g ℤ (finSumFinEquiv (Sum.inl k)) (finSumFinEquiv (Sum.inl l)) = 0 := by
    rw [JFin_eq_submatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp [Matrix.J]
  have j_cn (k l : Fin g) :
      JFin g ℤ (finSumFinEquiv (Sum.inl k)) (finSumFinEquiv (Sum.inr l)) =
        if k = l then -1 else 0 := by
    rw [JFin_eq_submatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    by_cases h : k = l <;> simp [Matrix.J, h]
  have j_cn_diag (k : Fin g) :
      JFin g ℤ (finSumFinEquiv (Sum.inl k)) (finSumFinEquiv (Sum.inr k)) = -1 := by
    rw [j_cn]; simp
  have j_cn_ne {k l : Fin g} (h : k ≠ l) :
      JFin g ℤ (finSumFinEquiv (Sum.inl k)) (finSumFinEquiv (Sum.inr l)) = 0 := by
    rw [j_cn]; simp [h]
  have j_nc (k l : Fin g) :
      JFin g ℤ (finSumFinEquiv (Sum.inr k)) (finSumFinEquiv (Sum.inl l)) =
        if k = l then 1 else 0 := by
    rw [JFin_eq_submatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    by_cases h : k = l <;> simp [Matrix.J, h]
  have j_nc_diag (k : Fin g) :
      JFin g ℤ (finSumFinEquiv (Sum.inr k)) (finSumFinEquiv (Sum.inl k)) = 1 := by
    rw [j_nc]; simp
  have j_nc_ne {k l : Fin g} (h : k ≠ l) :
      JFin g ℤ (finSumFinEquiv (Sum.inr k)) (finSumFinEquiv (Sum.inl l)) = 0 := by
    rw [j_nc]; simp [h]
  have j_nn (k l : Fin g) :
      JFin g ℤ (finSumFinEquiv (Sum.inr k)) (finSumFinEquiv (Sum.inr l)) = 0 := by
    rw [JFin_eq_submatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp [Matrix.J]
  have hinl (k : Fin g) : finSumFinEquiv (Sum.inl k) = Fin.castAdd g k := rfl
  have hinr (k : Fin g) : finSumFinEquiv (Sum.inr k) = Fin.natAdd g k := by
    ext; simp [add_comm]
  rw [dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have h1 : ∑ k : Fin g, u (finSumFinEquiv (Sum.inl k)) *
      (JFin g ℤ *ᵥ w) (finSumFinEquiv (Sum.inl k)) =
      ∑ k : Fin g, -(u (Fin.castAdd g k) * w (Fin.natAdd g k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mulVec, dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have hsum1 : ∑ l : Fin g,
        JFin g ℤ (finSumFinEquiv (Sum.inl k)) (finSumFinEquiv (Sum.inl l)) *
          w (finSumFinEquiv (Sum.inl l)) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [j_cc, zero_mul]
    have hsum2 : ∑ l : Fin g,
        JFin g ℤ (finSumFinEquiv (Sum.inl k)) (finSumFinEquiv (Sum.inr l)) *
          w (finSumFinEquiv (Sum.inr l)) = -w (Fin.natAdd g k) := by
      rw [Finset.sum_eq_single k]
      · rw [j_cn_diag, neg_one_mul, hinr]
      · intro l _ hl
        rw [j_cn_ne hl.symm, zero_mul]
      · simp
    rw [hsum1, hsum2, zero_add, hinl]
    ring
  have h2 : ∑ k : Fin g, u (finSumFinEquiv (Sum.inr k)) *
      (JFin g ℤ *ᵥ w) (finSumFinEquiv (Sum.inr k)) =
      ∑ k : Fin g, u (Fin.natAdd g k) * w (Fin.castAdd g k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mulVec, dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have hsum1 : ∑ l : Fin g,
        JFin g ℤ (finSumFinEquiv (Sum.inr k)) (finSumFinEquiv (Sum.inl l)) *
          w (finSumFinEquiv (Sum.inl l)) = w (Fin.castAdd g k) := by
      rw [Finset.sum_eq_single k]
      · rw [j_nc_diag, one_mul, hinl]
      · intro l _ hl
        rw [j_nc_ne hl.symm, zero_mul]
      · simp
    have hsum2 : ∑ l : Fin g,
        JFin g ℤ (finSumFinEquiv (Sum.inr k)) (finSumFinEquiv (Sum.inr l)) *
          w (finSumFinEquiv (Sum.inr l)) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [j_nn, zero_mul]
    rw [hsum1, hsum2, add_zero, hinr]
  rw [h1, h2, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Realizing a torus `N`-scheme from vectors `v : Fin N → (Fin 2 → ℤ)` whose elements are either
`0` or primitive. -/
theorem realizableOnTorus_of_vectors {N : ℕ} (m : NScheme N)
    (v : Fin N → (Fin 2 → ℤ)) (hv : ∀ i, v i = 0 ∨ IsPrimitiveVec (v i))
    (hm : ∀ i j, i < j → v i 0 * v j 1 - v i 1 * v j 0 = m i j) :
    RealizableOnTorus m := by
  let eU : (Circle × Circle) ≃ₜ (Fin 2 → AddCircle (1 : ℝ)) :=
    TauCeti.circleProdHomeomorphUnitAddTorus
  have : Fact ((1 : ℝ) ≠ 0) := ⟨one_ne_zero⟩
  obtain ⟨csU, ⟨oU⟩⟩ :=
    TauCeti.HomologicalOrientation.exists_chartedSpace_homologicalOrientation_pi_addCircle_of_pos
      1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  let _ : ChartedSpace (Fin 2 → ℝ) (Fin 2 → AddCircle (1 : ℝ)) := csU
  let _ : ChartedSpace (Fin 2 → ℝ) (Circle × Circle) := eU.symm.chartedSpace
  let oT : TauCeti.HomologicalOrientation (Circle × Circle) (Fin 2 → ℝ) 2 :=
    oU.comap eU.isOpenEmbedding
  have hE_T : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  let x₀ : Circle × Circle := (1, 1)
  obtain ⟨eπ⟩ := TauCeti.HomologicalOrientation.exists_fundamentalGroupMulEquiv_orientable
    hE_T ⟨oT⟩ TauCeti.surfaceGenus_circle_prod_circle le_rfl x₀
  obtain ⟨c, hc, hsymp⟩ := algebraicIntersection_eq_symplectic_of_marking oT hE_T
    TauCeti.surfaceGenus_circle_prod_circle le_rfl x₀ eπ
  let e₁ := (TauCeti.circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))).toAddEquiv
  let e₂ := h1ChainsEquiv x₀ eπ
  let ψ : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) := e₁.symm.trans e₂
  let ψLin : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) := AddEquiv.toIntLinearEquiv ψ
  let B : Matrix (Fin 2) (Fin 2) ℤ :=
    LinearMap.toMatrix' (ψLin : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ))
  let Binv : Matrix (Fin 2) (Fin 2) ℤ :=
    LinearMap.toMatrix' (ψLin.symm : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ))
  have hBBinv : B * Binv = 1 := by
    dsimp only [B, Binv]
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, ψLin.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  have hdet : B.det = 1 ∨ B.det = -1 := by
    have hmul : B.det * Binv.det = 1 := by rw [← Matrix.det_mul, hBBinv, Matrix.det_one]
    exact Int.isUnit_iff.mp ⟨⟨B.det, Binv.det, hmul, mul_comm B.det Binv.det ▸ hmul⟩, rfl⟩
  have hB_eq : ∀ z, e₂ z = B *ᵥ e₁ z := fun z ↦ by
    have hz : e₂ z = ψ (e₁ z) := by simp [ψ]
    rw [hz]
    exact (LinearMap.toMatrix'_mulVec ψLin.toLinearMap (e₁ z)).symm
  have hpair : ∀ p q r s : ℤ, algebraicIntersection oT hE_T (torusClass p q) (torusClass r s) =
      (c * B.det) * (q * r - p * s) := by
    intro p q r s
    rw [hsymp, hB_eq, hB_eq, show e₁ (torusClass p q) = ![p, q] from
        TauCeti.circleProdFirstHomologyEquiv_torusClass p q,
      show e₁ (torusClass r s) = ![r, s] from
        TauCeti.circleProdFirstHomologyEquiv_torusClass r s]
    have h0 : Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 2) := rfl
    have h1 : Fin.natAdd 1 (0 : Fin 1) = (1 : Fin 2) := rfl
    have hquad : (B *ᵥ ![p, q]) ⬝ᵥ (JFin 1 ℤ *ᵥ (B *ᵥ ![r, s])) =
        B.det * (q * r - p * s) := by
      rw [dotProduct_jFin_mulVec (g := 1) (B *ᵥ ![p, q]) (B *ᵥ ![r, s]), Fin.sum_univ_one]
      simp only [h0, h1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hquad, mul_assoc]
  let d : ℤ := c * B.det
  have hd : d = 1 ∨ d = -1 := by
    rcases hc with rfl | rfl <;> rcases hdet with hd' | hd' <;> simp [d, hd']
  let oFinal : TauCeti.HomologicalOrientation (Circle × Circle) (Fin 2 → ℝ) 2 :=
    if d = 1 then -oT else oT
  have hpair_final : ∀ p q r s : ℤ,
      algebraicIntersection oFinal hE_T (torusClass p q) (torusClass r s) = p * s - q * r := by
    intro p q r s
    by_cases hd1 : d = 1
    · simp only [oFinal, hd1, ↓reduceIte, algebraicIntersection_neg_orientation, hpair p q r s]
      change -(d * (q * r - p * s)) = _; rw [hd1]; ring
    · have hdm1 : d = -1 := Or.resolve_left hd hd1
      simp only [oFinal, hd1, ↓reduceIte, hpair p q r s]
      change d * (q * r - p * s) = _; rw [hdm1]; ring
  let mkCurve : Fin N → C(Circle, Circle × Circle) := fun i ↦
    if _ : v i = 0 then torusSmallLoop
    else ⟨fun a ↦ (a ^ (v i 0), a ^ (v i 1)),
      (continuous_zpow (v i 0)).prodMk (continuous_zpow (v i 1))⟩
  have hInj : ∀ i, Function.Injective (mkCurve i) := by
    intro i
    dsimp only [mkCurve]
    split_ifs with h0
    · exact torusSmallLoop_injective
    · have hprim := Or.resolve_left (hv i) h0
      rw [isPrimitiveVec_fin2_iff_gcd] at hprim
      let sa := Int.gcdA (v i 0) (v i 1)
      let sb := Int.gcdB (v i 0) (v i 1)
      have hbez : (v i 0) * sa + (v i 1) * sb = 1 := by
        have h := Int.gcd_eq_gcd_ab (v i 0) (v i 1)
        rw [hprim, Nat.cast_one] at h; exact h.symm
      intro a b hab
      have hfst : a ^ v i 0 = b ^ v i 0 := congrArg Prod.fst hab
      have hsnd : a ^ v i 1 = b ^ v i 1 := congrArg Prod.snd hab
      have ha : a = (a ^ v i 0) ^ sa * (a ^ v i 1) ^ sb := by
        rw [← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, hbez, zpow_one]
      have hb : b = (b ^ v i 0) ^ sa * (b ^ v i 1) ^ sb := by
        rw [← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, hbez, zpow_one]
      rw [ha, hb, hfst, hsnd]
  have hClass : ∀ i, curveHomologyClass (mkCurve i) = torusClass (v i 0) (v i 1) := by
    intro i
    dsimp only [mkCurve]
    split_ifs with h0
    · rw [h0]
      simp only [Pi.zero_apply, curveHomologyClass_torusSmallLoop]
      rw [TauCeti.torusClass_eq]
      simp
    · rw [curveHomologyClass_def, circleFundClass_eq_loopClass,
        ContinuousMap.singularHomologyMap_loopClass, TauCeti.torusClass_def]
      congr 1
      refine TauCeti.HurewiczOne.loopClass_eq_of_apply_eq _ _ fun t ↦ ?_
      change ((Circle.expLoop t) ^ v i 0, (Circle.expLoop t) ^ v i 1) = TauCeti.torusCurve _ _ t
      simp only [Circle.expLoop_apply, TauCeti.torusCurve_apply, Prod.mk.injEq]
      constructor <;>
      · apply Subtype.ext
        rw [Circle.coe_zpow, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_int_mul]
        congr 1; push_cast; ring
  rw [realizableOnTorus_def, realizableOnGenus_def]
  refine ⟨Circle × Circle, Fin 2 → ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, oFinal, hE_T,
    TauCeti.surfaceGenus_circle_prod_circle, mkCurve, ?_⟩
  rw [realizesOnSurface_def]
  refine ⟨hInj, fun i j hij ↦ ?_⟩
  rw [hClass i, hClass j, hpair_final]
  exact hm i j hij

/-- **General `g ≥ 1` vector realization sufficiency**: any `N`-scheme realized by dot-products
with `JFin g ℤ` of vectors in `Fin (g + g) → ℤ` that are each `0` or primitive is realizable on
a closed oriented surface of genus `g`. -/
theorem realizableOnGenus_of_vectors {g N : ℕ} (hg : 1 ≤ g) (m : NScheme N)
    (v : Fin N → (Fin (g + g) → ℤ)) (hv : ∀ i, v i = 0 ∨ IsPrimitiveVec (v i))
    (hm : ∀ i j, i < j → v i ⬝ᵥ (JFin g ℤ *ᵥ v j) = m i j) : RealizableOnGenus g m := by
  by_cases hg1 : g = 1
  · subst hg1
    rw [← realizableOnTorus_def]
    refine realizableOnTorus_of_vectors m (fun i ↦ ![v i (Fin.natAdd 1 0), v i (Fin.castAdd 1 0)])
      ?_ ?_
    · intro i
      rcases hv i with h0 | hprim
      · left; ext j; fin_cases j <;> simp [h0]
      · rw [isPrimitiveVec_def] at hprim
        rcases hprim with ⟨w, hw⟩
        right
        rw [isPrimitiveVec_def]
        refine ⟨![w (Fin.natAdd 1 0), w (Fin.castAdd 1 0)], ?_⟩
        rw [dotProduct, Fin.sum_univ_two]
        have hsum : v i (Fin.castAdd 1 0) * w (Fin.castAdd 1 0) +
            v i (Fin.natAdd 1 0) * w (Fin.natAdd 1 0) = 1 := by
          simpa [dotProduct, Fin.sum_univ_two, Fin.castAdd, Fin.natAdd] using hw
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
    · intro i j hij
      have hdot := dotProduct_jFin_mulVec (v i) (v j)
      simp only [Fin.sum_univ_one] at hdot
      rw [← hm i j hij, hdot]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  · have hg2 : 2 ≤ g := by omega
    obtain ⟨oH⟩ := TauCeti.UpperHalfPlane.nonempty_homologicalOrientation_hyperbolicSurface hg2
    let γ_ref := hypHandleCuffLoop hg2
    let x₀ := γ_ref 1
    let eπ := hyperbolicSurfaceFundamentalGroupMulEquiv hg2 x₀
    obtain ⟨o', ho'⟩ := exists_symplectic_marking_unit_one oH Complex.finrank_real_complex
      (surfaceGenus_hyperbolicSurface hg2) hg x₀ eπ
    let v_ref := h1ChainsEquiv x₀ eπ (curveHomologyClass γ_ref)
    have hv_ref_prim : IsPrimitiveVec v_ref := curveHomologyClass_hypHandleCuffLoop_primitive hg2
    let mkCurve : Fin N → C(Circle, HyperbolicSurface hg2) := fun i ↦
      if h0 : v i = 0 then hypSmallLoop hg2
      else
        let A :=
          (exists_glSymplecticFin_mulVec_eq hg hv_ref_prim (Or.resolve_left (hv i) h0)).choose
        let f := (exists_homeomorph_h1ChainsEquiv_map_eq o' Complex.finrank_real_complex
          (surfaceGenus_hyperbolicSurface hg2) hg x₀ eπ A).choose
        (f : C(HyperbolicSurface hg2, HyperbolicSurface hg2)).comp γ_ref
    rw [realizableOnGenus_def]
    refine ⟨HyperbolicSurface hg2, ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, o', Complex.finrank_real_complex,
      surfaceGenus_hyperbolicSurface hg2, mkCurve, ?_⟩
    rw [realizesOnSurface_def]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · dsimp only [mkCurve]
      split_ifs with h0
      · exact hypSmallLoop_injective hg2
      · let A :=
          (exists_glSymplecticFin_mulVec_eq hg hv_ref_prim (Or.resolve_left (hv i) h0)).choose
        let f := (exists_homeomorph_h1ChainsEquiv_map_eq o' Complex.finrank_real_complex
          (surfaceGenus_hyperbolicSurface hg2) hg x₀ eπ A).choose
        exact f.injective.comp (hypHandleCuffLoop_injective hg2)
    · have hcl : ∀ k : Fin N,
          h1ChainsEquiv x₀ eπ (curveHomologyClass (mkCurve k)) = v k := by
        intro k
        dsimp only [mkCurve]
        split_ifs with h0
        · rw [curveHomologyClass_hypSmallLoop, map_zero, h0]
        · let A :=
            (exists_glSymplecticFin_mulVec_eq hg hv_ref_prim (Or.resolve_left (hv k) h0)).choose
          have hA := (exists_glSymplecticFin_mulVec_eq hg hv_ref_prim
            (Or.resolve_left (hv k) h0)).choose_spec
          have hf := (exists_homeomorph_h1ChainsEquiv_map_eq o' Complex.finrank_real_complex
            (surfaceGenus_hyperbolicSurface hg2) hg x₀ eπ A).choose_spec
          rw [curveHomologyClass_comp, hf (curveHomologyClass γ_ref)]
          exact hA
      rw [ho', hcl i, hcl j, hm i j hij]

theorem realizableOnGenus_of_primitive_vectors {g N : ℕ} (hg : 1 ≤ g) (m : NScheme N)
    (v : Fin N → (Fin (g + g) → ℤ)) (hv : ∀ i, IsPrimitiveVec (v i))
    (hm : ∀ i j, i < j → v i ⬝ᵥ (JFin g ℤ *ᵥ v j) = m i j) : RealizableOnGenus g m :=
  realizableOnGenus_of_vectors hg m v (fun i ↦ Or.inr (hv i)) hm

/-! ### 3. Universal Genus Upper Bounds and `minGenus m = 0 ↔ m = 0` -/

/-- Every `N`-scheme with `2 ≤ N` is realizable on a closed oriented surface of genus `N - 1`. -/
theorem realizableOnGenus_sub_one {N : ℕ} (hN : 2 ≤ N) (m : NScheme N) :
    RealizableOnGenus (N - 1) m := by
  let g := N - 1
  have hg : 1 ≤ g := by omega
  let vL : Fin N → Fin g → ℤ := fun i k ↦
    if _ : i.val < g then
      if _ : k.val < i.val then m ⟨k.val, by omega⟩ i else 0
    else if k.val = 0 then m ⟨0, by omega⟩ i
      else m ⟨0, by omega⟩ ⟨k.val, by omega⟩ + m ⟨k.val, by omega⟩ i
  let vR : Fin N → Fin g → ℤ := fun i k ↦
    if _ : i.val < g then
      if k.val = i.val then 1 else 0
    else if k.val = 0 then 1 else 0
  let v : Fin N → Fin (g + g) → ℤ := fun i p ↦
    if h : p.val < g then vL i ⟨p.val, h⟩ else vR i ⟨p.val - g, by omega⟩
  have hvL : ∀ i k, v i (Fin.castAdd g k) = vL i k := fun i k ↦ by
    dsimp only [v]
    split_ifs with h
    · rfl
    · exact absurd k.isLt h
  have hvR : ∀ i k, v i (Fin.natAdd g k) = vR i k := fun i k ↦ by
    dsimp only [v]
    split_ifs with h
    · exact absurd h (by simp)
    · congr 1; ext; simp
  refine realizableOnGenus_of_primitive_vectors hg m v (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · by_cases hi : i.val < g
    · refine isPrimitiveVec_of_eq_one (Fin.natAdd g ⟨i.val, hi⟩) ?_
      rw [hvR]; dsimp only [vR]; split_ifs <;> first | rfl | contradiction
    · refine isPrimitiveVec_of_eq_one (Fin.natAdd g ⟨0, hg⟩) ?_
      rw [hvR]; dsimp only [vR]; split_ifs <;> first | rfl | contradiction
  · rw [dotProduct_jFin_mulVec]
    have hil : i.val < g := by omega
    let ki : Fin g := ⟨i.val, hil⟩
    have h1 : ∑ k : Fin g, v i (Fin.natAdd g k) * v j (Fin.castAdd g k) = vL j ki := by
      rw [Finset.sum_eq_single ki]
      · rw [hvR, hvL]; dsimp only [vR]; split_ifs <;> first | exact one_mul _ | contradiction
      · intro k _ hk
        have hne : k.val ≠ i.val := fun heq ↦ hk (Fin.ext heq)
        rw [hvR]; dsimp only [vR]; split_ifs; exact zero_mul _
      · simp
    by_cases hj : j.val < g
    · let kj : Fin g := ⟨j.val, hj⟩
      have hkji : ¬ kj.val < i.val := by dsimp only [kj]; exact not_lt_of_gt hij
      have h2 : ∑ k : Fin g, v i (Fin.castAdd g k) * v j (Fin.natAdd g k) = 0 := by
        rw [Finset.sum_eq_single kj]
        · rw [hvL, hvR]; dsimp only [vL]
          split_ifs; exact zero_mul _
        · intro k _ hk
          have hne : k.val ≠ j.val := fun heq ↦ hk (Fin.ext heq)
          rw [hvR]; dsimp only [vR]; split_ifs; exact mul_zero _
        · simp
      rw [Finset.sum_sub_distrib, h1, h2, sub_zero]
      have hki_lt : ki.val < j.val := hij
      dsimp only [vL]
      split_ifs; exact congrArg (fun x : Fin N ↦ m x j) (Fin.ext rfl)
    · have h2 : ∑ k : Fin g, v i (Fin.castAdd g k) * v j (Fin.natAdd g k) =
          vL i ⟨0, hg⟩ := by
        rw [Finset.sum_eq_single ⟨0, hg⟩]
        · rw [hvL, hvR]; dsimp only [vR]; split_ifs <;> first | exact mul_one _ | contradiction
        · intro k _ hk
          have hk0' : k.val ≠ 0 := fun heq ↦ hk (Fin.ext heq)
          rw [hvR]; dsimp only [vR]; split_ifs; exact mul_zero _
        · simp
      rw [Finset.sum_sub_distrib, h1, h2]
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        have hki0 : ki.val = 0 := hi0
        have hnot0 : ¬ (0 : ℕ) < i.val := by omega
        have hL_j : vL j ki = m i j := by
          dsimp only [vL]
          split_ifs; exact congrArg (fun x : Fin N ↦ m x j) hi_eq.symm
        have hL_i : vL i ⟨0, hg⟩ = 0 := by
          dsimp only [vL]
          split_ifs; rfl
        rw [hL_j, hL_i, sub_zero]
      · have hki_ne0 : ki.val ≠ 0 := hi0
        have h0_lt_i : (⟨0, hg⟩ : Fin g).val < i.val := by simp; omega
        have hL_j : vL j ki = m ⟨0, by omega⟩ ⟨i.val, by omega⟩ + m i j := by
          dsimp only [vL]
          split_ifs
          have hieq : (⟨ki.val, by omega⟩ : Fin N) = i := Fin.ext rfl
          rw [hieq]
        have hL_i : vL i ⟨0, hg⟩ = m ⟨0, by omega⟩ i := by
          dsimp only [vL]
          split_ifs; rfl
        have hieq : (⟨i.val, by omega⟩ : Fin N) = i := Fin.ext rfl
        rw [hL_j, hL_i, hieq]
        ring


theorem realizableOnGenus_nonempty {N : ℕ} (m : NScheme N) :
    {g : ℕ | RealizableOnGenus g m}.Nonempty := by
  by_cases hN : 2 ≤ N
  · exact ⟨N - 1, realizableOnGenus_sub_one hN m⟩
  · have hm0 : m = 0 := by ext i j hij; omega
    subst hm0
    exact ⟨0, (realizableOnGenus_zero_iff 0).mpr rfl⟩

theorem minGenus_le_of_realizableOnGenus {g N : ℕ} {m : NScheme N} (h : RealizableOnGenus g m) :
    minGenus m ≤ g := by
  rw [minGenus_def]
  exact Nat.sInf_le h

theorem minGenus_eq_zero_iff {N : ℕ} (m : NScheme N) : minGenus m = 0 ↔ m = 0 := by
  rw [← realizableOnGenus_zero_iff]
  constructor
  · intro h
    have hmem : sInf {g : ℕ | RealizableOnGenus g m} ∈ {g : ℕ | RealizableOnGenus g m} :=
      Nat.sInf_mem (realizableOnGenus_nonempty m)
    rwa [← minGenus_def, h] at hmem
  · intro h
    exact Nat.le_zero.mp (minGenus_le_of_realizableOnGenus h)

end Papers.arxiv_2508_16323
