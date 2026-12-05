module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom, Hessel B.
   Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills
   Theory", arXiv:2502.16151, https://arxiv.org/abs/2502.16151v4, DOI:
   https://doi.org/10.21468/SciPostPhys.20.6.185. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16151.Space3Orientation
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Manifold.Boundary.Restriction
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Stokes
public import TauCeti.Geometry.Manifold.Orientation.ClosedBall
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar
public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear
public import TauCeti.Geometry.Symplectic.Manifold.Sphere
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# Momentum Maps and Covariant Stokes Integration by Parts in Yang-Mills Theory

Formalization of the momentum-map definition, `Circle` witness, `Ad`-invariant pairings, and
covariant Stokes identity in Section 4.1 of Borsboom and Posthuma (`arXiv:2502.16151v4`,
`SciPostversion2__1_.tex:396-423`):

* `IsPaperMomentMap`, `isPaperMomentMap_iff_isEquivariantMomentMap`, `Circle` witness (`396-402`).
* `IsAdInvariantPairing`, `exists_adjointInvariantPairing`, `lieInvariant_of_isAdInvariantPairing`,
  `covDerivZero`, `covDerivTwo`, `bulkWedgePairing`, `boundaryWedgePairing`,
  `bulkWedgePairing_covDerivTwo_eq`: covariant Stokes identity (`416-423`).
-/

public section

noncomputable section

open Bundle Manifold Metric Module Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace Papers.arxiv_2502_16151

/-! ### Momentum Map Definition and Concrete `Circle`/`ℂ` Witness -/

section MomentMapDef
variable {E H M EH HH : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH] [CompleteSpace EH] [TopologicalSpace HH]
  (IH : ModelWithCorners ℝ EH HH) (G : Type*) [TopologicalSpace G] [ChartedSpace HH G]
  [Group G] [LieGroup IH (minSmoothness ℝ 3) G] [MulAction G M] [ContMDiffSMul IH I ∞ G M]

/-- Local `C^1` Lie group instance derived from `C^(minSmoothness ℝ 3)` for coadjoint action. -/
local instance instLieGroupOneMomentMap : LieGroup IH 1 G :=
  LieGroup.of_le (I := IH) (G := G) (m := 1) (n := minSmoothness ℝ 3)
    ((by norm_num : (1 : ℕ∞ω) ≤ 3).trans le_minSmoothness)

/-- Momentum map of a smooth Lie group action on `(M, σ)`: each component `x ↦ μ x ξ` is smooth,
`d⟨μ, ξ⟩ = ι_{X_ξ} σ` for every `ξ : 𝔤`, and `μ` is equivariant with respect to the `G`-action on
`M` and the coadjoint action on `𝔤*`. -/
def IsPaperMomentMap (σ : TauCeti.SmoothTwoForm I M)
    (μ : M → Module.Dual ℝ (GroupLieAlgebra IH G)) : Prop :=
  (∀ ξ, ContMDiff I 𝓘(ℝ) ∞ fun x ↦ μ x ξ) ∧
    (∀ ξ, TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I fun x ↦ μ x ξ) =
      TauCeti.RoughForm.interior (TauCeti.InfinitesimalAction.fundamental IH G I M ξ) σ.1) ∧
    (∀ (g : G) (x : M), μ (g • x) = TauCeti.Lie.coadjointRepresentation ℝ IH G g (μ x))

theorem isPaperMomentMap_iff (σ : TauCeti.SmoothTwoForm I M)
    (μ : M → Module.Dual ℝ (GroupLieAlgebra IH G)) :
    IsPaperMomentMap IH G σ μ ↔ (∀ ξ, ContMDiff I 𝓘(ℝ) ∞ fun x ↦ μ x ξ) ∧
      (∀ ξ, TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I fun x ↦ μ x ξ) =
        TauCeti.RoughForm.interior (TauCeti.InfinitesimalAction.fundamental IH G I M ξ) σ.1) ∧
      (∀ (g : G) (x : M), μ (g • x) = TauCeti.Lie.coadjointRepresentation ℝ IH G g (μ x)) := Iff.rfl

/-- `IsPaperMomentMap` agrees identically with `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`. -/
theorem isPaperMomentMap_iff_isEquivariantMomentMap (σ : TauCeti.SmoothTwoForm I M)
    (μ : M → Module.Dual ℝ (GroupLieAlgebra IH G)) :
    IsPaperMomentMap IH G σ μ ↔ σ.IsEquivariantMomentMap μ :=
  ⟨fun ⟨hc, hd, heq⟩ ↦ ⟨⟨hc, fun ξ ↦
    TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq.mpr (hd ξ).symm⟩, heq⟩,
   fun h ↦ ⟨h.contMDiff, fun ξ ↦
    (TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq.mp
      (h.isHamiltonianVectorField ξ)).symm, h.apply_smul⟩⟩
end MomentMapDef

section CircleWitness
/-- Local smooth action instance for `Circle` acting by multiplication on `ℂ`. -/
local instance instContMDiffSMulCircleComplex : ContMDiffSMul (𝓡 1) 𝓘(ℝ, ℂ) ∞ Circle ℂ where
  contMDiff_smul := by
    have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
    have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun u : Circle ↦ (u : ℂ)) := contMDiff_coe_sphere
    exact (((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp (hcoe.comp contMDiff_fst)).clm_apply
      contMDiff_snd).congr fun p ↦ (Circle.smul_def p.1 p.2).symm

/-- The standard constant symplectic form `dx ∧ dy` on `ℂ` is symplectic. -/
theorem isSymplectic_stdComplexSymplecticForm_constSmooth :
    TauCeti.stdComplexSymplecticForm.constSmooth.IsSymplectic :=
  TauCeti.SymplecticForm.isSymplectic_constSmooth _

/-- Rotation by any `g : Circle` preserves `TauCeti.stdComplexSymplecticForm`. -/
theorem circle_preserves_stdComplexSymplecticForm (g : Circle) (u w : ℂ) :
    TauCeti.stdComplexSymplecticForm (g • u) (g • w) = TauCeti.stdComplexSymplecticForm u w := by
  have hg : (g : ℂ).re ^ 2 + (g : ℂ).im ^ 2 = 1 := by
    have h2 : ‖(g : ℂ)‖ ^ 2 = 1 := by rw [Circle.norm_coe g, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2; linarith
  simp only [TauCeti.stdComplexSymplecticForm_apply, Circle.smul_def, smul_eq_mul,
    Complex.mul_re, Complex.mul_im]
  rw [show ((g : ℂ).re * u.re - (g : ℂ).im * u.im) * ((g : ℂ).re * w.im + (g : ℂ).im * w.re) -
      ((g : ℂ).re * u.im + (g : ℂ).im * u.re) * ((g : ℂ).re * w.re - (g : ℂ).im * w.im) =
      ((g : ℂ).re ^ 2 + (g : ℂ).im ^ 2) * (u.re * w.im - u.im * w.re) by ring, hg, one_mul]

/-- Rotation by `g : Circle` pulls `TauCeti.stdComplexSymplecticForm.constSmooth` back to itself. -/
theorem mpullback_circle_stdComplexSymplecticForm (g : Circle) :
    TauCeti.SmoothForm.mpullback (fun z : ℂ ↦ g • z)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g)
      TauCeti.stdComplexSymplecticForm.constSmooth =
        TauCeti.stdComplexSymplecticForm.constSmooth :=
  TauCeti.stdComplexSymplecticForm.mpullback_smul_constSmooth (I := 𝓡 1)
    (circle_preserves_stdComplexSymplecticForm g)

/-- The canonical quadratic momentum map of the `Circle` rotation action on `(ℂ, dx ∧ dy)`
satisfies `IsPaperMomentMap`. -/
theorem isPaperMomentMap_circle_complex :
    IsPaperMomentMap (𝓡 1) Circle TauCeti.stdComplexSymplecticForm.constSmooth
      (TauCeti.SymplecticForm.linearActionMomentMap (𝓡 1) Circle
        TauCeti.stdComplexSymplecticForm) :=
  (isPaperMomentMap_iff_isEquivariantMomentMap _ _ _ _).mpr <|
    TauCeti.SymplecticForm.isEquivariantMomentMap_linearActionMomentMap
      TauCeti.stdComplexSymplecticForm circle_preserves_stdComplexSymplecticForm

/-- The Lie algebra generator of `Circle.exp` viewed in `GroupLieAlgebra (𝓡 1) Circle`. -/
def circleUnitGenerator : GroupLieAlgebra (𝓡 1) Circle := mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)
theorem circleUnitGenerator_def :
    circleUnitGenerator = mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ) := (rfl)

/-- `Circle.exp : ℝ → Circle` is smooth. -/
theorem contMDiff_circleExp : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ Circle.exp := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  have hcoe : ContDiff ℝ ∞ (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) :=
    Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  refine (hcoe.contMDiff.codRestrict_sphere fun t ↦ ?_).congr fun t ↦ Subtype.ext (Circle.coe_exp t)
  rw [mem_sphere_zero_iff_norm, ← Circle.coe_exp t]; exact Circle.norm_coe (Circle.exp t)

/-- Along `t ↦ Circle.exp t • z`, the derivative at `t = 0` is `Complex.I * z`. -/
theorem hasDerivAt_circleExp_smul_zero (z : ℂ) :
    HasDerivAt (fun t : ℝ ↦ Circle.exp t • z) (Complex.I * z) 0 := by
  rw [show (fun t : ℝ ↦ Circle.exp t • z) = fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I) * z from
    funext fun t ↦ by rw [Circle.smul_def, smul_eq_mul, Circle.coe_exp]]
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
  simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using
    ((Complex.hasDerivAt_exp ((0 : ℝ) * Complex.I)).comp 0 h1).mul_const z

/-- Explicit formula `μ(z)(ξ₀) = -‖z‖² / 2` for the `Circle` momentum map on `ℂ`, establishing
that `linearActionMomentMap` is nonzero on `ℂ \ {0}`. -/
theorem linearActionMomentMap_circle_apply (z : ℂ) :
    TauCeti.SymplecticForm.linearActionMomentMap (𝓡 1) Circle
        TauCeti.stdComplexSymplecticForm z circleUnitGenerator = -(‖z‖ ^ 2 / 2) := by
  have : ContMDiffSMul (𝓡 1) 𝓘(ℝ, ℂ) 1 Circle ℂ := ContMDiffSMul.of_le (M := ℂ) ENat.LEInfty.out
  have horb : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun g : Circle ↦ g • z) (Circle.exp 0) := by
    rw [Circle.exp_zero]; exact (ContMDiffSMul.contMDiff_smul_const (I := 𝓡 1) (I' := 𝓘(ℝ, ℂ))
      (n := 1) z).mdifferentiableAt one_ne_zero
  have hcomp := mvfderiv_comp_apply 0 horb (contMDiff_circleExp.mdifferentiableAt (by simp)) (1 : ℝ)
  have hderiv : mvfderiv 𝓘(ℝ) (fun t : ℝ ↦ Circle.exp t • z) 0 (1 : ℝ) = Complex.I * z := by
    rw [mvfderiv_eq_fderiv, (hasDerivAt_circleExp_smul_zero z).hasFDerivAt.fderiv]
    change ContinuousLinearMap.toSpanSingleton ℝ (Complex.I * z) (1 : ℝ) = Complex.I * z; simp
  have hfun :
      TauCeti.fundamentalLinearMap (𝓡 1) Circle ℂ circleUnitGenerator z = Complex.I * z := by
    rw [TauCeti.fundamentalLinearMap_apply, circleUnitGenerator]
    change mvfderiv (𝓡 1) (fun g : Circle ↦ g • z) (1 : Circle)
      (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)) = _
    rw [← Circle.exp_zero, ← hcomp, Function.comp_def, hderiv]
  rw [TauCeti.SymplecticForm.linearActionMomentMap_apply, hfun,
    TauCeti.stdComplexSymplecticForm_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, ← show z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]; ring

theorem circleUnitGenerator_ne_zero : circleUnitGenerator ≠ 0 := fun h0 ↦ by
  have h := linearActionMomentMap_circle_apply (1 : ℂ); rw [h0, map_zero] at h; norm_num at h

theorem circle_complex_momentMap_nontrivial : ∃ (z : ℂ) (ξ : GroupLieAlgebra (𝓡 1) Circle),
    TauCeti.SymplecticForm.linearActionMomentMap (𝓡 1) Circle
      TauCeti.stdComplexSymplecticForm z ξ ≠ 0 :=
  ⟨1, circleUnitGenerator, by rw [linearActionMomentMap_circle_apply]; norm_num⟩
end CircleWitness

/-! ### `Ad`-Invariant Pairings and Covariant Stokes Identity -/

section AdInvariantPairing
variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG) (G : Type*) [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]

/-- A continuous bilinear pairing `κ` on `AdjointLieFiber IG G` is `Ad`-invariant when
`κ (g • x) (g • y) = κ x y` for all `g : G` and `x, y : 𝔤`. -/
def IsAdInvariantPairing (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ) : Prop :=
  ∀ (g : G) (x y : AdjointLieFiber IG G), κ (g • x) (g • y) = κ x y
theorem isAdInvariantPairing_def (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ) :
    IsAdInvariantPairing IG G κ ↔
      ∀ (g : G) (x y : AdjointLieFiber IG G), κ (g • x) (g • y) = κ x y := Iff.rfl

/-- Symmetry and positive definiteness of a continuous bilinear pairing on `AdjointLieFiber`. -/
def IsSymmPosDefPairing (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ) : Prop :=
  (∀ x y : AdjointLieFiber IG G, κ x y = κ y x) ∧ (∀ x : AdjointLieFiber IG G, x ≠ 0 → 0 < κ x x)
theorem isSymmPosDefPairing_def (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ) :
    IsSymmPosDefPairing IG G κ ↔ (∀ x y : AdjointLieFiber IG G, κ x y = κ y x) ∧
      (∀ x : AdjointLieFiber IG G, x ≠ 0 → 0 < κ x x) := Iff.rfl

/-- Any compact Lie group admits a symmetric, positive-definite, `Ad`-invariant continuous
bilinear pairing `κ` on `AdjointLieFiber IG G`. -/
theorem exists_adjointInvariantPairing [FiniteDimensional ℝ EG] [CompactSpace G] [T2Space G] :
    ∃ κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ,
      IsSymmPosDefPairing IG G κ ∧ IsAdInvariantPairing IG G κ := by
  let : IsNormableSpace ℝ (GroupLieAlgebra IG G) := inferInstanceAs (IsNormableSpace ℝ EG)
  obtain ⟨b, hsym, hpos, had⟩ :=
    TauCeti.Lie.exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant (I := IG) (G := G)
  let κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ :=
    ({ toFun := fun x ↦ ({ toFun := fun y ↦ b x.val y.val, map_add' := fun y z ↦ map_add (b x.val)
                             y.val z.val, map_smul' := fun r y ↦ map_smul (b x.val) r y.val } :
         AdjointLieFiber IG G →ₗ[ℝ] ℝ).toContinuousLinearMap
       map_add' := fun x y ↦ ContinuousLinearMap.ext fun z ↦ by
         change b (x.val + y.val) z.val = b x.val z.val + b y.val z.val; rw [map_add, add_apply]
       map_smul' := fun r x ↦ ContinuousLinearMap.ext fun z ↦ by
         change b (r • x.val) z.val = r • b x.val z.val; rw [map_smul, smul_apply] } :
      AdjointLieFiber IG G →ₗ[ℝ] (AdjointLieFiber IG G →L[ℝ] ℝ)).toContinuousLinearMap
  refine ⟨κ, ⟨fun x y ↦ hsym x.val y.val, fun x hx ↦ hpos x.val fun h0 ↦
    hx (AdjointLieFiber.ext h0)⟩, fun g x y ↦ ?_⟩
  change b (g • x).val (g • y).val = b x.val y.val
  rw [AdjointLieFiber.val_gsmul, AdjointLieFiber.val_gsmul]; exact had g x.val y.val

variable {IG G}
/-- Infinitesimal `ad`-invariance from `Ad`-invariance: `κ ⁅x, y⁆ z = κ x ⁅y, z⁆`. -/
theorem lieInvariant_of_isAdInvariantPairing [FiniteDimensional ℝ EG]
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ} (hκ : IsAdInvariantPairing IG G κ)
    (x y z : AdjointLieFiber IG G) : κ ⁅x, y⁆ z = κ x ⁅y, z⁆ := by
  let : NormedAddCommGroup (GroupLieAlgebra IG G) := inferInstanceAs (NormedAddCommGroup EG)
  let : NormedSpace ℝ (GroupLieAlgebra IG G) := inferInstanceAs (NormedSpace ℝ EG)
  let : FiniteDimensional ℝ (GroupLieAlgebra IG G) := inferInstanceAs (FiniteDimensional ℝ EG)
  let b : GroupLieAlgebra IG G →L[ℝ] GroupLieAlgebra IG G →L[ℝ] ℝ :=
    ({ toFun := fun u ↦ ({ toFun := fun v ↦ κ ⟨u⟩ ⟨v⟩, map_add' := fun v w ↦ map_add (κ ⟨u⟩) ⟨v⟩ ⟨w⟩
                           map_smul' := fun r v ↦ map_smul (κ ⟨u⟩) r ⟨v⟩ } :
         GroupLieAlgebra IG G →ₗ[ℝ] ℝ).toContinuousLinearMap
       map_add' := fun u v ↦ ContinuousLinearMap.ext fun w ↦ by
         change κ (⟨u⟩ + ⟨v⟩) ⟨w⟩ = κ ⟨u⟩ ⟨w⟩ + κ ⟨v⟩ ⟨w⟩; rw [map_add, add_apply]
       map_smul' := fun r u ↦ ContinuousLinearMap.ext fun w ↦ by
         change κ (r • ⟨u⟩) ⟨w⟩ = r • κ ⟨u⟩ ⟨w⟩; rw [map_smul, smul_apply] } :
      GroupLieAlgebra IG G →ₗ[ℝ] (GroupLieAlgebra IG G →L[ℝ] ℝ)).toContinuousLinearMap
  have hb (g : G) (Y Z : GroupLieAlgebra IG G) : b (TauCeti.Lie.adjointContinuousLinearMap g Y)
      (TauCeti.Lie.adjointContinuousLinearMap g Z) = b Y Z := hκ g ⟨Y⟩ ⟨Z⟩
  have : LieGroup IG 3 G := LieGroup.of_le (n := ∞) (by simp)
  have : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  have hstep := TauCeti.Lie.lieInvariant_of_adjoint_invariant hb y.val x.val z.val
  change κ ⁅y, x⁆ ⟨z.val⟩ = -κ ⟨x.val⟩ ⁅y, z⁆ at hstep
  rw [(lie_skew x y).symm, map_neg, neg_apply, hstep, neg_neg]
end AdInvariantPairing

section CovariantStokes

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG) (G : Type*) [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]

/-- Smooth `𝔤`-valued differential `k`-forms on `CompactSpace3` (`D³`). -/
abbrev Space3LieForm (k : ℕ) := TauCeti.SmoothForm (𝓡∂ 3) CompactSpace3 (AdjointLieFiber IG G) k

/-- View a smooth gauge parameter `ξ ∈ C^∞(D³, 𝔤)` as a smooth `𝔤`-valued `0`-form on `D³`. -/
def gaugeAlgToZeroForm : CompactLieGaugeAlg IG G →ₗ[ℝ] Space3LieForm IG G 0 where
  toFun ξ := TauCeti.SmoothForm.ofFunction ξ.toContMDiffMap
  map_add' _ _ := TauCeti.SmoothBundleForm.ext fun _ _ ↦ by
    simp [TauCeti.SmoothForm.coe_ofFunction, TauCeti.RoughForm.ofFunction_apply]
  map_smul' _ _ := TauCeti.SmoothBundleForm.ext fun _ _ ↦ by
    simp [TauCeti.SmoothForm.coe_ofFunction, TauCeti.RoughForm.ofFunction_apply]

theorem gaugeAlgToZeroForm_apply_zero (ξ : CompactLieGaugeAlg IG G) (x : CompactSpace3) :
    (gaugeAlgToZeroForm IG G ξ).1 x 0 = ξ x := by
  simp [gaugeAlgToZeroForm, TauCeti.SmoothForm.coe_ofFunction, TauCeti.RoughForm.ofFunction_apply]

variable {IG G}

/-- Covariant exterior derivative on `0`-forms: `D_A ξ = dξ + [A, ξ]`. -/
def covDerivZero [FiniteDimensional ℝ EG] (A : Space3LieForm IG G 1)
    (ξ : CompactLieGaugeAlg IG G) : Space3LieForm IG G 1 :=
  TauCeti.mextDerivₗ (𝓡∂ 3) 0 (gaugeAlgToZeroForm IG G ξ) +
    TauCeti.SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G) A (gaugeAlgToZeroForm IG G ξ)

theorem covDerivZero_def [FiniteDimensional ℝ EG] (A : Space3LieForm IG G 1)
    (ξ : CompactLieGaugeAlg IG G) : covDerivZero A ξ =
      TauCeti.mextDerivₗ (𝓡∂ 3) 0 (gaugeAlgToZeroForm IG G ξ) + TauCeti.SmoothForm.wedgeWith
        (AdjointLieFiber.lieBracketCLM IG G) A (gaugeAlgToZeroForm IG G ξ) := (rfl)

theorem covDerivZero_apply [FiniteDimensional ℝ EG] (A : Space3LieForm IG G 1)
    (ξ : CompactLieGaugeAlg IG G) (x : CompactSpace3) (v : TangentSpace (𝓡∂ 3) x) :
    (covDerivZero A ξ).1 x ![v] = mvfderiv (𝓡∂ 3) ξ x v + ⁅A.1 x ![v], ξ x⁆ := by
  rw [covDerivZero_def, TauCeti.SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, TauCeti.mextDerivₗ_zero_apply,
    TauCeti.SmoothForm.wedgeWith_apply_zero_right]
  simp only [gaugeAlgToZeroForm_apply_zero, AdjointLieFiber.lieBracketCLM_apply]

/-- Covariant exterior derivative on `2`-forms: `D_A E = dE + [A ∧ E]`. -/
def covDerivTwo [FiniteDimensional ℝ EG] (A : Space3LieForm IG G 1) (E : Space3LieForm IG G 2) :
    Space3LieForm IG G 3 :=
  TauCeti.mextDerivₗ (𝓡∂ 3) 2 E +
    TauCeti.SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G) A E

theorem covDerivTwo_def [FiniteDimensional ℝ EG] (A : Space3LieForm IG G 1)
    (E : Space3LieForm IG G 2) : covDerivTwo A E = TauCeti.mextDerivₗ (𝓡∂ 3) 2 E +
      TauCeti.SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G) A E := (rfl)

/-- Standard orientation on `CompactSpace3 = Metric.closedBall (0 : Space3) 1`. -/
def compactSpace3Orientation : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3) :=
  have : Fact (Module.finrank ℝ Space3 = 3) := ⟨finrank_euclideanSpace_fin⟩
  TauCeti.Manifold.Orientation.closedBall stdSpace3Orientation

theorem compactSpace3Orientation_def :
    compactSpace3Orientation =
      have : Fact (Module.finrank ℝ Space3 = 3) := ⟨finrank_euclideanSpace_fin⟩
      TauCeti.Manifold.Orientation.closedBall stdSpace3Orientation := (rfl)

/-- Bulk pairing `∫_{D³} κ(α ∧ β)` for forms of complementary degrees `k + l = 3`. -/
def bulkWedgePairing (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ) {k l : ℕ} (hkl : k + l = 3)
    (α : Space3LieForm IG G k) (β : Space3LieForm IG G l) : ℝ :=
  TauCeti.integralTopForm o ((LinearEquiv.cast (R := ℝ)
    (M := fun q : ℕ ↦ TauCeti.SmoothForm (𝓡∂ 3) CompactSpace3 ℝ q) hkl
    (TauCeti.SmoothForm.wedgeWith κ α β)).1)

theorem bulkWedgePairing_def (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ) {k l : ℕ} (hkl : k + l = 3)
    (α : Space3LieForm IG G k) (β : Space3LieForm IG G l) :
    bulkWedgePairing o κ hkl α β = TauCeti.integralTopForm o ((LinearEquiv.cast (R := ℝ)
      (M := fun q : ℕ ↦ TauCeti.SmoothForm (𝓡∂ 3) CompactSpace3 ℝ q) hkl
      (TauCeti.SmoothForm.wedgeWith κ α β)).1) := (rfl)

/-- Boundary pairing `∫_{∂D³} κ(E ∧ ξ)` for a `2`-form `E` and `0`-form parameter `ξ`. -/
def boundaryWedgePairing (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (E : Space3LieForm IG G 2) (ξ : CompactLieGaugeAlg IG G) : ℝ :=
  TauCeti.integralTopForm (TauCeti.boundaryOrientation o)
    (TauCeti.boundaryRestriction (TauCeti.SmoothForm.wedgeWith κ E (gaugeAlgToZeroForm IG G ξ)).1)

theorem boundaryWedgePairing_def (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (E : Space3LieForm IG G 2) (ξ : CompactLieGaugeAlg IG G) :
    boundaryWedgePairing o κ E ξ = TauCeti.integralTopForm (TauCeti.boundaryOrientation o)
      (TauCeti.boundaryRestriction (TauCeti.SmoothForm.wedgeWith κ E
        (gaugeAlgToZeroForm IG G ξ)).1) := (rfl)

theorem smoothForm_cast_refl {k : ℕ} (φ : TauCeti.SmoothForm (𝓡∂ 3) CompactSpace3 ℝ k) :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ TauCeti.SmoothForm (𝓡∂ 3) CompactSpace3 ℝ q)
      rfl φ = φ := (rfl)

@[simp] theorem bulkWedgePairing_add_left
    (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ) {k l : ℕ} (hkl : k + l = 3)
    (α₁ α₂ : Space3LieForm IG G k) (β : Space3LieForm IG G l) :
    bulkWedgePairing o κ hkl (α₁ + α₂) β =
      bulkWedgePairing o κ hkl α₁ β + bulkWedgePairing o κ hkl α₂ β := by
  simp only [bulkWedgePairing, map_add, LinearMap.add_apply]
  exact TauCeti.integralTopForm_add_of_compactSpace o ((TauCeti.SmoothForm.isSmoothForm _).of_le
    zero_le) ((TauCeti.SmoothForm.isSmoothForm _).of_le zero_le)

@[simp] theorem bulkWedgePairing_add_right
    (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ) {k l : ℕ} (hkl : k + l = 3)
    (α : Space3LieForm IG G k) (β₁ β₂ : Space3LieForm IG G l) :
    bulkWedgePairing o κ hkl α (β₁ + β₂) =
      bulkWedgePairing o κ hkl α β₁ + bulkWedgePairing o κ hkl α β₂ := by
  simp only [bulkWedgePairing, map_add]
  exact TauCeti.integralTopForm_add_of_compactSpace o ((TauCeti.SmoothForm.isSmoothForm _).of_le
    zero_le) ((TauCeti.SmoothForm.isSmoothForm _).of_le zero_le)

@[simp] theorem bulkWedgePairing_smul_left
    (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ) {k l : ℕ} (hkl : k + l = 3)
    (c : ℝ) (α : Space3LieForm IG G k) (β : Space3LieForm IG G l) :
    bulkWedgePairing o κ hkl (c • α) β = c * bulkWedgePairing o κ hkl α β := by
  simp only [bulkWedgePairing, map_smul, LinearMap.smul_apply]
  exact TauCeti.integralTopForm_smul o c _

@[simp] theorem bulkWedgePairing_smul_right
    (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ) {k l : ℕ} (hkl : k + l = 3)
    (c : ℝ) (α : Space3LieForm IG G k) (β : Space3LieForm IG G l) :
    bulkWedgePairing o κ hkl α (c • β) = c * bulkWedgePairing o κ hkl α β := by
  simp only [bulkWedgePairing, map_smul]; exact TauCeti.integralTopForm_smul o c _

theorem bulkWedgePairing_comm_one_two
    (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ} (hsym : ∀ x y, κ x y = κ y x)
    (α : Space3LieForm IG G 1) (β : Space3LieForm IG G 2) :
    bulkWedgePairing o κ rfl α β = bulkWedgePairing o κ rfl β α := by
  simp only [bulkWedgePairing, smoothForm_cast_refl]; congr 1; ext x v
  rw [TauCeti.SmoothForm.wedgeWith_comm κ hsym α β x v]; simp

private theorem wedgeWith_lieBracket_assoc_rhs [FiniteDimensional ℝ EG]
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ} (hκ : IsAdInvariantPairing IG G κ)
    {k l : ℕ} (α : Space3LieForm IG G k) (β : Space3LieForm IG G l) (ξ : CompactLieGaugeAlg IG G) :
    TauCeti.SmoothForm.wedgeWith κ
        (TauCeti.SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G) α β)
        (gaugeAlgToZeroForm IG G ξ) = TauCeti.SmoothForm.wedgeWith κ α
          (TauCeti.SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G) β
            (gaugeAlgToZeroForm IG G ξ)) := TauCeti.SmoothBundleForm.ext fun y w ↦
  TauCeti.SmoothForm.wedgeWith_assoc_apply (AdjointLieFiber.lieBracketCLM IG G) κ
    (AdjointLieFiber.lieBracketCLM IG G) κ (fun a b c ↦ by
      simpa only [AdjointLieFiber.lieBracketCLM_apply] using
        lieInvariant_of_isAdInvariantPairing hκ a b c) α β (gaugeAlgToZeroForm IG G ξ) y w

private theorem wedgeWith_lieBracket_assoc_apply [FiniteDimensional ℝ EG]
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ} (hκ : IsAdInvariantPairing IG G κ)
    (A : Space3LieForm IG G 1) (E : Space3LieForm IG G 2) (ξ : CompactLieGaugeAlg IG G) :
    TauCeti.SmoothForm.wedgeWith κ
        (TauCeti.SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G) A E)
        (gaugeAlgToZeroForm IG G ξ) = -TauCeti.SmoothForm.wedgeWith κ E
          (TauCeti.SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G) A
            (gaugeAlgToZeroForm IG G ξ)) := by
  have hflip : TauCeti.SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G) A E =
      -TauCeti.SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G) E A := by
    apply TauCeti.SmoothBundleForm.ext; intro y w
    rw [TauCeti.SmoothForm.wedgeWith_flip (AdjointLieFiber.lieBracketCLM IG G) A E y w,
      show (-1 : ℝ) ^ (1 * 2) = 1 by norm_num, one_smul, show w ∘ Fin.cast (Nat.add_comm 2 1) =
        w from funext fun i ↦ congrArg w (Fin.ext rfl), TauCeti.SmoothForm.neg_toRoughForm,
      Pi.neg_apply, ContinuousAlternatingMap.neg_apply, TauCeti.SmoothForm.wedgeWith_apply,
      TauCeti.SmoothForm.wedgeWith_apply, ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [← smul_neg]; congr 1
    simpa only [ContinuousLinearMap.flip_apply, AdjointLieFiber.lieBracketCLM_apply] using
      (lie_skew _ _).symm
  rw [hflip, map_neg, LinearMap.neg_apply, wedgeWith_lieBracket_assoc_rhs hκ E A ξ]

/-- **Covariant Stokes integration by parts**:
`∫_{D³} κ(D_A E ∧ ξ) = -∫_{D³} κ(E ∧ D_A ξ) + ∫_{∂D³} κ(E ∧ ξ)`. -/
theorem bulkWedgePairing_covDerivTwo_eq [FiniteDimensional ℝ EG]
    (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ} (hκ : IsAdInvariantPairing IG G κ)
    (A : Space3LieForm IG G 1) (E : Space3LieForm IG G 2) (ξ : CompactLieGaugeAlg IG G) :
    bulkWedgePairing o κ rfl (covDerivTwo A E) (gaugeAlgToZeroForm IG G ξ) =
      -bulkWedgePairing o κ rfl E (covDerivZero A ξ) + boundaryWedgePairing o κ E ξ := by
  let φ := TauCeti.SmoothForm.wedgeWith κ E (gaugeAlgToZeroForm IG G ξ)
  have hd : TauCeti.mextDeriv φ.1 =
      (TauCeti.SmoothForm.wedgeWith κ (TauCeti.mextDerivₗ (𝓡∂ 3) 2 E)
        (gaugeAlgToZeroForm IG G ξ)).1 + (TauCeti.SmoothForm.wedgeWith κ E
          (TauCeti.mextDerivₗ (𝓡∂ 3) 0 (gaugeAlgToZeroForm IG G ξ))).1 := by
    ext x v
    have hleb := TauCeti.SmoothForm.mextDeriv_wedgeWith_apply κ E (gaugeAlgToZeroForm IG G ξ) x v
    rw [show (-1 : ℝ) ^ 2 = 1 by norm_num, one_smul, show v ∘ Fin.cast (show 2 + 1 + 0 = 2 + 0 + 1
      by omega) = v from funext fun i ↦ congrArg v (Fin.ext rfl)] at hleb
    simp only [φ, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      TauCeti.SmoothForm.coe_wedgeWith, TauCeti.mextDerivₗ_apply]; exact hleb
  have hstokes := TauCeti.integralTopForm_mextDeriv o (φ := φ.1)
    ((TauCeti.SmoothForm.isSmoothForm φ).of_le (by simp))
    (isClosed_tsupport (α := EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ) φ.1).isCompact
  rw [hd, TauCeti.integralTopForm_add_of_compactSpace o
    ((TauCeti.SmoothForm.isSmoothForm _).of_le zero_le)
    ((TauCeti.SmoothForm.isSmoothForm _).of_le zero_le)] at hstokes
  have hbr : bulkWedgePairing o κ rfl
      (TauCeti.SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G) A E)
      (gaugeAlgToZeroForm IG G ξ) = -bulkWedgePairing o κ rfl E (TauCeti.SmoothForm.wedgeWith
        (AdjointLieFiber.lieBracketCLM IG G) A (gaugeAlgToZeroForm IG G ξ)) := by
    rw [bulkWedgePairing_def, smoothForm_cast_refl, wedgeWith_lieBracket_assoc_apply hκ A E ξ,
      TauCeti.SmoothForm.neg_toRoughForm, ← neg_one_smul ℝ, TauCeti.integralTopForm_smul,
      bulkWedgePairing_def, smoothForm_cast_refl]; ring
  simp only [φ] at hstokes
  rw [covDerivTwo_def, bulkWedgePairing_add_left, covDerivZero_def, bulkWedgePairing_add_right,
    hbr]
  simp only [bulkWedgePairing_def, smoothForm_cast_refl, boundaryWedgePairing_def]; linarith
end CovariantStokes

end Papers.arxiv_2502_16151
