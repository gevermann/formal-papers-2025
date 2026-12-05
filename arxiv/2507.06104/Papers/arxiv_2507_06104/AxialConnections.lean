module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bruno, Gabriele Peluso, "Moduli
   space of spin connections on three-dimensional homogeneous spaces", arXiv:2507.06104 (v1),
   https://arxiv.org/abs/2507.06104. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Papers.arxiv_2507_06104.AxialIsotropy
public import Papers.arxiv_2507_06104.HomogeneousPrincipal
public import Papers.arxiv_2507_06104.InvariantGauge
public import Papers.arxiv_2507_06104.SpinModuli
public import TauCeti.Geometry.Manifold.Boundary.Collar.Basic
public import TauCeti.Geometry.Manifold.PullbackGroupoid
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

/-!
# Axial Homogeneous Connections, Invariant Gauge Group, and Moduli Space

Formalizes Propositions 4.1 and 4.2 (`paper.tex`, lines 403–418) of Matteo Bruno and Gabriele
Peluso, *"Moduli space of spin connections on three-dimensional homogeneous spaces"*
(`arXiv:2507.06104v1`), under standard Lean axioms.

## Main declarations

* `AxialEuclideanGroup`, `axialReductive`, `axialFrameAction`, `axialFrameActionNeg`,
  `axialInvariantGaugeMulEquivCircle`, `axialInvariantGaugeMulEquivNeg`: concrete `3`-dimensional
  axial homogeneous space `U(1) ⋉ ℝ³` and Proposition 4.1 (`𝒢^{ax} ≃* SO(2)`).
* `wangSubmoduleEquivAxialWang`, `AxialModuliQuotient`, `axialInvariantConnectionsOrbitEquiv`,
  `axialModuliHomeomorph`, `axialModuliHomeomorphHalfSpace2`, `axialModuliChartedSpace`,
  `isManifold_axialModuli`, `axialModuliDiffeomorphHalfSpace2`,
  `axialModuliDiffeomorphRealProdNonneg`, `contractibleSpace_axialModuli`,
  `subsingleton_homotopyGroup_axialModuli`, `axialModuliSection`, `axialConnectionSection`:
  Proposition 4.2 identifying `𝒜^{ax} / 𝒢^{ax}` as a smooth `2`-manifold with boundary
  diffeomorphic to `ℝ × ℝ_{≥ 0}`, contractibility, trivial homotopy groups, and explicit global
  continuous gauge-fixing sections.

## Source correspondence

`arXiv:2507.06104v1`, Section 4 (`paper.tex`, lines 403–418):
Proposition 4.1 and Proposition 4.2 (`𝒜^{ax} / 𝒢^{ax} ≅ ℝ × ℝ_{≥ 0}`).

## Formalization Notes

None (see `AxialIsotropy.lean` and `AxialSpinModuli.lean` for the Section 4 errata).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_06104

open Bundle Complex Function Matrix MulOpposite Set Topology TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

private abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ
private abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

section AxialHomogeneousSpace

/-- Rotation of a Euclidean `3`-vector by `λ_+(z)`. -/
def axialMulVec (z : Circle) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((axialIsoPos z : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ WithLp.ofLp v)

@[simp] theorem axialMulVec_one (v : EuclideanSpace ℝ (Fin 3)) : axialMulVec 1 v = v := by
  simp [axialMulVec]
@[simp] theorem axialMulVec_mul (z₁ z₂ : Circle) (v : EuclideanSpace ℝ (Fin 3)) :
    axialMulVec (z₁ * z₂) v = axialMulVec z₁ (axialMulVec z₂ v) := by
  simp [axialMulVec, map_mul, Matrix.mulVec_mulVec]
@[simp] theorem axialMulVec_add (z : Circle) (u v : EuclideanSpace ℝ (Fin 3)) :
    axialMulVec z (u + v) = axialMulVec z u + axialMulVec z v := by
  simp [axialMulVec, Matrix.mulVec_add]
@[simp] theorem axialMulVec_neg (z : Circle) (v : EuclideanSpace ℝ (Fin 3)) :
    axialMulVec z (-v) = -axialMulVec z v := by
  simp [axialMulVec, Matrix.mulVec_neg]
@[simp] theorem axialMulVec_sub (z : Circle) (u v : EuclideanSpace ℝ (Fin 3)) :
    axialMulVec z (u - v) = axialMulVec z u - axialMulVec z v := by
  simp [axialMulVec, Matrix.mulVec_sub]
@[simp] theorem axialMulVec_zero (z : Circle) : axialMulVec z 0 = 0 := by
  simp [axialMulVec]
@[simp] theorem axialMulVec_smul (z : Circle) (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    axialMulVec z (c • v) = c • axialMulVec z v := by
  simp [axialMulVec, Matrix.mulVec_smul]

/-- Continuous linear map corresponding to `axialMulVec z`. -/
def axialMulVecCLM (z : Circle) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toFun := axialMulVec z
    map_add' := axialMulVec_add z
    map_smul' := axialMulVec_smul z
    cont := (PiLp.continuous_toLp 2 _).comp
      ((Matrix.mulVecLin (axialIsoPos z).1).continuous_of_finiteDimensional.comp
        (PiLp.continuous_ofLp 2 _)) }

@[simp]
theorem axialMulVecCLM_apply (z : Circle) (v : EuclideanSpace ℝ (Fin 3)) :
    axialMulVecCLM z v = axialMulVec z v := by
  rfl

theorem contMDiff_axialMulVec :
    ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 3) ω
      (fun p : Circle × EuclideanSpace ℝ (Fin 3) ↦ axialMulVec p.1 p.2) :=
  Matrix.specialOrthogonalGroup.contMDiff_mulVec_euclideanSpace.comp
    ((contMDiff_axialIsoPos.comp contMDiff_fst).prodMk contMDiff_snd)

/-- Concrete 3D axial Lie group `U(1) ⋉ ℝ³` acting transitively on `ℝ³` with axial stabilizer
`U(1)`. -/
@[ext]
structure AxialEuclideanGroup where
  /-- Axial rotation parameter in `U(1)`. -/
  rot : Circle
  /-- Translation vector in `ℝ³`. -/
  trans : EuclideanSpace ℝ (Fin 3)

namespace AxialEuclideanGroup

/-- Underlying pair `(g.rot, g.trans)`. -/
def toProd (g : AxialEuclideanGroup) : Circle × EuclideanSpace ℝ (Fin 3) :=
  (g.rot, g.trans)

instance instTopologicalSpace : TopologicalSpace AxialEuclideanGroup :=
  TopologicalSpace.induced toProd inferInstance

/-- Canonical homeomorphism `AxialEuclideanGroup ≃ₜ Circle × EuclideanSpace ℝ (Fin 3)`. -/
def homeomorphProd : AxialEuclideanGroup ≃ₜ Circle × EuclideanSpace ℝ (Fin 3) where
  toFun g := (g.rot, g.trans)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (continuous_fst.prodMk continuous_snd)

@[simp] theorem homeomorphProd_apply (g : AxialEuclideanGroup) :
    homeomorphProd g = (g.rot, g.trans) := by rfl
@[simp] theorem homeomorphProd_symm_apply (p : Circle × EuclideanSpace ℝ (Fin 3)) :
    homeomorphProd.symm p = ⟨p.1, p.2⟩ := by rfl

instance instChartedSpace :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)))
      AxialEuclideanGroup :=
  homeomorphProd.pullbackChartedSpace

instance instIsManifold : IsManifold ((𝓡 1).prod (𝓡 3)) ∞ AxialEuclideanGroup :=
  homeomorphProd.pullback_isManifold ((𝓡 1).prod (𝓡 3)) ∞

/-- Canonical `C^∞` diffeomorphism `AxialEuclideanGroup ≃ₘ^∞ Circle × EuclideanSpace ℝ (Fin 3)`. -/
def diffeomorphProd :
    AxialEuclideanGroup ≃ₘ^∞⟮(𝓡 1).prod (𝓡 3), (𝓡 1).prod (𝓡 3)⟯
      (Circle × EuclideanSpace ℝ (Fin 3)) :=
  homeomorphProd.pullbackDiffeomorph ((𝓡 1).prod (𝓡 3)) ∞

@[simp]
theorem diffeomorphProd_apply (g : AxialEuclideanGroup) :
    diffeomorphProd g = (g.rot, g.trans) := by
  rw [diffeomorphProd, Homeomorph.coe_pullbackDiffeomorph]; rfl

@[simp]
theorem diffeomorphProd_symm_apply (p : Circle × EuclideanSpace ℝ (Fin 3)) :
    diffeomorphProd.symm p = ⟨p.1, p.2⟩ := by
  rw [diffeomorphProd, Homeomorph.coe_pullbackDiffeomorph_symm]; rfl

instance instGroup : Group AxialEuclideanGroup where
  one := ⟨1, 0⟩
  mul g₁ g₂ := ⟨g₁.rot * g₂.rot, g₁.trans + axialMulVec g₁.rot g₂.trans⟩
  inv g := ⟨g.rot⁻¹, -axialMulVec g.rot⁻¹ g.trans⟩
  one_mul g := AxialEuclideanGroup.ext (one_mul g.rot) (by
    change 0 + axialMulVec 1 g.trans = g.trans; simp)
  mul_one g := AxialEuclideanGroup.ext (mul_one g.rot) (by
    change g.trans + axialMulVec g.rot 0 = g.trans; simp)
  mul_assoc g₁ g₂ g₃ := AxialEuclideanGroup.ext (mul_assoc _ _ _) (by
    change (g₁.trans + axialMulVec g₁.rot g₂.trans) + axialMulVec (g₁.rot * g₂.rot) g₃.trans =
      g₁.trans + axialMulVec g₁.rot (g₂.trans + axialMulVec g₂.rot g₃.trans)
    simp [add_assoc])
  inv_mul_cancel g := AxialEuclideanGroup.ext (inv_mul_cancel g.rot) (by
    change -axialMulVec g.rot⁻¹ g.trans + axialMulVec g.rot⁻¹ g.trans = 0; simp)

@[simp] theorem one_rot : (1 : AxialEuclideanGroup).rot = 1 := by rfl
@[simp] theorem one_trans : (1 : AxialEuclideanGroup).trans = 0 := by rfl
@[simp] theorem mul_rot (g₁ g₂ : AxialEuclideanGroup) :
    (g₁ * g₂).rot = g₁.rot * g₂.rot := by rfl
@[simp] theorem mul_trans (g₁ g₂ : AxialEuclideanGroup) :
    (g₁ * g₂).trans = g₁.trans + axialMulVec g₁.rot g₂.trans := by rfl
@[simp] theorem inv_rot (g : AxialEuclideanGroup) : g⁻¹.rot = g.rot⁻¹ := by rfl
@[simp] theorem inv_trans (g : AxialEuclideanGroup) :
    g⁻¹.trans = -axialMulVec g.rot⁻¹ g.trans := by rfl

private lemma contMDiff_rot :
    ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 1) ∞ (fun g : AxialEuclideanGroup ↦ g.rot) :=
  ((contMDiff_fst (I := 𝓡 1) (J := 𝓡 3) (n := ∞)).comp diffeomorphProd.contMDiff).congr
    fun g ↦ by dsimp only [Function.comp_apply]; rw [diffeomorphProd_apply]

private lemma contMDiff_trans :
    ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 3) ∞ (fun g : AxialEuclideanGroup ↦ g.trans) :=
  ((contMDiff_snd (I := 𝓡 1) (J := 𝓡 3) (n := ∞)).comp diffeomorphProd.contMDiff).congr
    fun g ↦ by dsimp only [Function.comp_apply]; rw [diffeomorphProd_apply]

private lemma contMDiff_mk :
    ContMDiff ((𝓡 1).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3)) ∞
      (fun p : Circle × EuclideanSpace ℝ (Fin 3) ↦ (⟨p.1, p.2⟩ : AxialEuclideanGroup)) :=
  diffeomorphProd.symm.contMDiff.congr fun p ↦ by rw [diffeomorphProd_symm_apply]

private lemma contMDiff_prodMul :
    ContMDiff (((𝓡 1).prod (𝓡 3)).prod ((𝓡 1).prod (𝓡 3))) ((𝓡 1).prod (𝓡 3)) ∞
      (fun p : (Circle × EuclideanSpace ℝ (Fin 3)) × (Circle × EuclideanSpace ℝ (Fin 3)) ↦
        (p.1.1 * p.2.1, p.1.2 + axialMulVec p.1.1 p.2.2)) := by
  have hr₁ : ContMDiff (((𝓡 1).prod (𝓡 3)).prod ((𝓡 1).prod (𝓡 3))) (𝓡 1) ∞
      fun p : (Circle × EuclideanSpace ℝ (Fin 3)) × (Circle × EuclideanSpace ℝ (Fin 3)) ↦
        p.1.1 :=
    (contMDiff_fst (I := 𝓡 1) (J := 𝓡 3) (n := ∞)).comp
      (contMDiff_fst (I := (𝓡 1).prod (𝓡 3)) (J := (𝓡 1).prod (𝓡 3)) (n := ∞))
  have hr₂ : ContMDiff (((𝓡 1).prod (𝓡 3)).prod ((𝓡 1).prod (𝓡 3))) (𝓡 1) ∞
      fun p : (Circle × EuclideanSpace ℝ (Fin 3)) × (Circle × EuclideanSpace ℝ (Fin 3)) ↦
        p.2.1 :=
    (contMDiff_fst (I := 𝓡 1) (J := 𝓡 3) (n := ∞)).comp
      (contMDiff_snd (I := (𝓡 1).prod (𝓡 3)) (J := (𝓡 1).prod (𝓡 3)) (n := ∞))
  have ht₁ : ContMDiff (((𝓡 1).prod (𝓡 3)).prod ((𝓡 1).prod (𝓡 3))) (𝓡 3) ∞
      fun p : (Circle × EuclideanSpace ℝ (Fin 3)) × (Circle × EuclideanSpace ℝ (Fin 3)) ↦
        p.1.2 :=
    (contMDiff_snd (I := 𝓡 1) (J := 𝓡 3) (n := ∞)).comp
      (contMDiff_fst (I := (𝓡 1).prod (𝓡 3)) (J := (𝓡 1).prod (𝓡 3)) (n := ∞))
  have ht₂ : ContMDiff (((𝓡 1).prod (𝓡 3)).prod ((𝓡 1).prod (𝓡 3))) (𝓡 3) ∞
      fun p : (Circle × EuclideanSpace ℝ (Fin 3)) × (Circle × EuclideanSpace ℝ (Fin 3)) ↦
        p.2.2 :=
    (contMDiff_snd (I := 𝓡 1) (J := 𝓡 3) (n := ∞)).comp
      (contMDiff_snd (I := (𝓡 1).prod (𝓡 3)) (J := (𝓡 1).prod (𝓡 3)) (n := ∞))
  have hrot : ContMDiff (((𝓡 1).prod (𝓡 3)).prod ((𝓡 1).prod (𝓡 3))) (𝓡 1) ∞
      fun p : (Circle × EuclideanSpace ℝ (Fin 3)) × (Circle × EuclideanSpace ℝ (Fin 3)) ↦
        p.1.1 * p.2.1 :=
    ((contMDiff_mul (I := 𝓡 1) (n := ω) (G := Circle)).of_le le_top).comp (hr₁.prodMk hr₂)
  have hvec : ContMDiff (((𝓡 1).prod (𝓡 3)).prod ((𝓡 1).prod (𝓡 3))) (𝓡 3) ∞
      fun p : (Circle × EuclideanSpace ℝ (Fin 3)) × (Circle × EuclideanSpace ℝ (Fin 3)) ↦
        axialMulVec p.1.1 p.2.2 :=
    (contMDiff_axialMulVec.of_le le_top).comp (hr₁.prodMk ht₂)
  have htrans : ContMDiff (((𝓡 1).prod (𝓡 3)).prod ((𝓡 1).prod (𝓡 3))) (𝓡 3) ∞
      fun p : (Circle × EuclideanSpace ℝ (Fin 3)) × (Circle × EuclideanSpace ℝ (Fin 3)) ↦
        p.1.2 + axialMulVec p.1.1 p.2.2 :=
    ht₁.add hvec
  exact hrot.prodMk htrans

private lemma contMDiff_prodInv :
    ContMDiff ((𝓡 1).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3)) ∞
      (fun p : Circle × EuclideanSpace ℝ (Fin 3) ↦ (p.1⁻¹, -axialMulVec p.1⁻¹ p.2)) := by
  have hrot : ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 1) ∞
      (fun p : Circle × EuclideanSpace ℝ (Fin 3) ↦ p.1⁻¹) :=
    ((contMDiff_inv (I := 𝓡 1) ω).of_le le_top).comp (contMDiff_fst (I := 𝓡 1) (J := 𝓡 3) (n := ∞))
  have hp : ContMDiff ((𝓡 1).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3)) ∞
      (fun p : Circle × EuclideanSpace ℝ (Fin 3) ↦ (p.1⁻¹, p.2)) :=
    hrot.prodMk (contMDiff_snd (I := 𝓡 1) (J := 𝓡 3) (n := ∞))
  have hneg : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun v : EuclideanSpace ℝ (Fin 3) ↦ -v) :=
    (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).contDiff.contMDiff
  exact hrot.prodMk (hneg.comp ((contMDiff_axialMulVec.of_le le_top).comp hp))

instance instLieGroup : LieGroup ((𝓡 1).prod (𝓡 3)) ∞ AxialEuclideanGroup where
  contMDiff_mul := by
    have hp := (diffeomorphProd.contMDiff.comp
      (contMDiff_fst (I := (𝓡 1).prod (𝓡 3)) (J := (𝓡 1).prod (𝓡 3)) (n := ∞))).prodMk
      (diffeomorphProd.contMDiff.comp
        (contMDiff_snd (I := (𝓡 1).prod (𝓡 3)) (J := (𝓡 1).prod (𝓡 3)) (n := ∞)))
    exact (diffeomorphProd.symm.contMDiff.comp (contMDiff_prodMul.comp hp)).congr fun p ↦ by
      rcases p with ⟨g₁, g₂⟩
      dsimp only [Function.comp_apply]
      rw [diffeomorphProd_apply, diffeomorphProd_apply, diffeomorphProd_symm_apply]; rfl
  contMDiff_inv :=
    (diffeomorphProd.symm.contMDiff.comp (contMDiff_prodInv.comp diffeomorphProd.contMDiff)).congr
      fun g ↦ by
        dsimp only [Function.comp_apply]
        rw [diffeomorphProd_apply, diffeomorphProd_symm_apply]; rfl

instance instMulActionEuclideanSpace :
    MulAction AxialEuclideanGroup (EuclideanSpace ℝ (Fin 3)) where
  smul g x := axialMulVec g.rot x + g.trans
  one_smul x := by change axialMulVec 1 x + 0 = x; simp
  mul_smul g₁ g₂ x := by
    change axialMulVec (g₁.rot * g₂.rot) x + (g₁.trans + axialMulVec g₁.rot g₂.trans) =
      axialMulVec g₁.rot (axialMulVec g₂.rot x + g₂.trans) + g₁.trans
    rw [axialMulVec_mul, axialMulVec_add]; abel

@[simp]
theorem smul_def (g : AxialEuclideanGroup) (x : EuclideanSpace ℝ (Fin 3)) :
    g • x = axialMulVec g.rot x + g.trans := by
  rfl

instance instIsPretransitive :
    MulAction.IsPretransitive AxialEuclideanGroup (EuclideanSpace ℝ (Fin 3)) where
  exists_smul_eq x y := ⟨⟨1, y - x⟩, by simp⟩

end AxialEuclideanGroup

theorem mem_stabilizer_axialEuclideanGroup_iff (g : AxialEuclideanGroup) :
    g ∈ MulAction.stabilizer AxialEuclideanGroup (0 : EuclideanSpace ℝ (Fin 3)) ↔
      g.trans = 0 := by
  simp [MulAction.mem_stabilizer_iff]

/-- Continuous group isomorphism from the axial stabilizer at `0` onto `Circle`. -/
def axialStabilizerMulEquivCircle :
    MulAction.stabilizer AxialEuclideanGroup (0 : EuclideanSpace ℝ (Fin 3)) ≃ₜ* Circle where
  toFun h := h.1.rot
  invFun z := ⟨⟨z, 0⟩, (mem_stabilizer_axialEuclideanGroup_iff ⟨z, 0⟩).mpr rfl⟩
  left_inv h := Subtype.ext (AxialEuclideanGroup.ext rfl
    ((mem_stabilizer_axialEuclideanGroup_iff h.1).mp h.2).symm)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_fst.comp AxialEuclideanGroup.homeomorphProd.continuous).comp
    continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk
    (AxialEuclideanGroup.homeomorphProd.symm.continuous.comp
      (continuous_id.prodMk continuous_const)) _

@[simp]
theorem axialStabilizerMulEquivCircle_apply
    (h : MulAction.stabilizer AxialEuclideanGroup (0 : EuclideanSpace ℝ (Fin 3))) :
    axialStabilizerMulEquivCircle h = h.1.rot := by
  rfl

@[simp]
theorem axialStabilizerMulEquivCircle_symm_apply (z : Circle) :
    (axialStabilizerMulEquivCircle.symm z : AxialEuclideanGroup) = ⟨z, 0⟩ := by
  rfl

private lemma mfderiv_diffeomorphProd_one :
    mfderiv ((𝓡 1).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3)) AxialEuclideanGroup.diffeomorphProd 1 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) := by
  let I := (𝓡 1).prod (𝓡 3)
  let e := AxialEuclideanGroup.homeomorphProd
  let d := AxialEuclideanGroup.diffeomorphProd
  have h1 : extChartAt I (1 : AxialEuclideanGroup) (1 : AxialEuclideanGroup) =
      extChartAt I (e (1 : AxialEuclideanGroup)) (e (1 : AxialEuclideanGroup)) := by
    rw [Homeomorph.pullbackChartedSpace_extChartAt]; rfl
  have hsrc : (extChartAt I (e (1 : AxialEuclideanGroup))).target ∈
      nhdsWithin (extChartAt I (e (1 : AxialEuclideanGroup)) (e (1 : AxialEuclideanGroup)))
        (Set.range I) :=
    nhdsWithin_le_nhds ((isOpen_extChartAt_target (I := I) (e (1 : AxialEuclideanGroup))).mem_nhds
      (mem_extChartAt_target (I := I) (e (1 : AxialEuclideanGroup))))
  have hev : writtenInExtChartAt I I (1 : AxialEuclideanGroup) d =ᶠ[
      nhdsWithin (extChartAt I (1 : AxialEuclideanGroup) (1 : AxialEuclideanGroup))
        (Set.range I)] id := by
    rw [h1]
    filter_upwards [hsrc] with y hy
    have hsymm : (extChartAt I (1 : AxialEuclideanGroup)).symm y =
        e.symm ((extChartAt I (e (1 : AxialEuclideanGroup))).symm y) := by
      rw [Homeomorph.pullbackChartedSpace_extChartAt]; rfl
    have he1 : (AxialEuclideanGroup.rot 1, AxialEuclideanGroup.trans 1) =
        e (1 : AxialEuclideanGroup) := rfl
    rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply,
      AxialEuclideanGroup.diffeomorphProd_apply, he1, hsymm,
      show d (e.symm ((extChartAt I (e (1 : AxialEuclideanGroup))).symm y)) =
        e (e.symm ((extChartAt I (e (1 : AxialEuclideanGroup))).symm y)) from by simp [d, e],
      e.apply_symm_apply, (extChartAt I (e (1 : AxialEuclideanGroup))).right_inv hy]; rfl
  have hfd : HasFDerivWithinAt (writtenInExtChartAt I I (1 : AxialEuclideanGroup) d)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)))
      (Set.range I) (extChartAt I (1 : AxialEuclideanGroup) (1 : AxialEuclideanGroup)) :=
    (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq hev (by
      rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply,
        (extChartAt I (1 : AxialEuclideanGroup)).left_inv
          (mem_extChartAt_source (I := I) (1 : AxialEuclideanGroup)),
        AxialEuclideanGroup.diffeomorphProd_apply, h1]; rfl)
  have hcast : ((tangentSpaceCastModel I (d 1)).toContinuousLinearMap ∘L
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) :
        TangentSpace I (1 : AxialEuclideanGroup) →L[ℝ] TangentSpace I (d 1)) ∘L
      (tangentSpaceCastModel I (1 : AxialEuclideanGroup)).symm.toContinuousLinearMap) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  exact HasMFDerivAt.mfderiv ⟨d.continuous.continuousAt, hcast.symm ▸ hfd⟩

private lemma mfderiv_axial_trans_one :
    mfderiv ((𝓡 1).prod (𝓡 3)) (𝓡 3) (fun g : AxialEuclideanGroup ↦ g.trans) 1 =
      ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)) := by
  let d := AxialEuclideanGroup.diffeomorphProd
  have hcomp : (fun g : AxialEuclideanGroup ↦ g.trans) = Prod.snd ∘ d :=
    funext fun g ↦ by simp [d]
  rw [hcomp, mfderiv_comp (1 : AxialEuclideanGroup)
    ((contMDiff_snd (I := 𝓡 1) (J := 𝓡 3) (n := ∞)).mdifferentiable (by simp) (d 1))
    (d.contMDiff.mdifferentiable (by simp) 1)]
  apply ContinuousLinearMap.ext; intro v
  have hd_v : mfderiv ((𝓡 1).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3)) d 1 v =
      (v : TangentSpace ((𝓡 1).prod (𝓡 3)) (d 1)) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) ↦ L v) mfderiv_diffeomorphProd_one
  change (mfderiv ((𝓡 1).prod (𝓡 3)) (𝓡 3) Prod.snd (d 1))
      (mfderiv ((𝓡 1).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3)) d 1 v) = v.2
  rw [hd_v, mfderiv_snd]; rfl

private lemma mfderiv_axial_inr_zero :
    mfderiv (𝓡 3) ((𝓡 1).prod (𝓡 3))
        (fun v : EuclideanSpace ℝ (Fin 3) ↦ (⟨1, v⟩ : AxialEuclideanGroup)) 0 =
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)) := by
  let I := (𝓡 1).prod (𝓡 3)
  let d := AxialEuclideanGroup.diffeomorphProd
  have hcomp : (fun v : EuclideanSpace ℝ (Fin 3) ↦ (⟨1, v⟩ : AxialEuclideanGroup)) =
      d.symm ∘ (fun v ↦ ((1 : Circle), v)) := funext fun v ↦ by simp [d]
  have hsymm_diff :
      MDifferentiableAt I I d.symm ((1 : Circle), (0 : EuclideanSpace ℝ (Fin 3))) :=
    d.symm.contMDiff.mdifferentiable (by simp) _
  have hinv_deriv : ∀ w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3),
      mfderiv I I d.symm ((1 : Circle), (0 : EuclideanSpace ℝ (Fin 3))) w = w := fun w ↦ by
    have hcomp1 := mfderiv_comp (1 : AxialEuclideanGroup)
      (by simpa [d] using hsymm_diff) (d.contMDiff.mdifferentiable (by simp) 1)
    have hid : mfderiv I I (d.symm ∘ d) (1 : AxialEuclideanGroup) =
        ContinuousLinearMap.id ℝ (TangentSpace I (1 : AxialEuclideanGroup)) := by
      rw [show (d.symm ∘ d) = id from funext fun g ↦ d.left_inv g, mfderiv_id]
    have h1 := congrArg (fun L : TangentSpace I (1 : AxialEuclideanGroup) →L[ℝ]
        TangentSpace I (1 : AxialEuclideanGroup) ↦ L w) (hid.symm.trans hcomp1)
    have hd_w : mfderiv I I d 1 w = (w : TangentSpace I (d 1)) :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) ↦ L w) mfderiv_diffeomorphProd_one
    change w = mfderiv I I d.symm (d 1) (mfderiv I I d 1 w) at h1
    rw [hd_w, show d 1 = ((1 : Circle), (0 : EuclideanSpace ℝ (Fin 3))) from by simp [d]] at h1
    exact h1.symm
  have hp_has : HasMFDerivAt (𝓡 3) I (fun v : EuclideanSpace ℝ (Fin 3) ↦ ((1 : Circle), v)) 0
      ((0 : TangentSpace (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3)) →L[ℝ]
          TangentSpace (𝓡 1) (1 : Circle)).prod
        (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3))))) :=
    (hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓡 1) (1 : Circle) (0 : EuclideanSpace ℝ (Fin 3))).prodMk
      (hasMFDerivAt_id (I := 𝓡 3) (0 : EuclideanSpace ℝ (Fin 3)))
  rw [hcomp, mfderiv_comp (0 : EuclideanSpace ℝ (Fin 3)) hsymm_diff hp_has.mdifferentiableAt]
  apply ContinuousLinearMap.ext; intro v
  rw [ContinuousLinearMap.comp_apply]
  have hm := hinv_deriv (mfderiv (𝓡 3) I (fun v ↦ ((1 : Circle), v)) 0 v)
  rw [hp_has.mfderiv] at hm ⊢
  exact hm

private abbrev axialLieFst :
    GroupLieAlgebra ((𝓡 1).prod (𝓡 3)) AxialEuclideanGroup →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))

private abbrev axialLieSnd :
    GroupLieAlgebra ((𝓡 1).prod (𝓡 3)) AxialEuclideanGroup →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))

/-- Concrete reductive decomposition `GroupLieAlgebra = h ⊕ m` for `AxialEuclideanGroup` acting on
`EuclideanSpace ℝ (Fin 3)` centered at `0`. -/
def axialReductive :
    ReductiveHomogeneousSpace ((𝓡 1).prod (𝓡 3)) (𝓡 3)
      AxialEuclideanGroup (EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3)) where
  trans := AxialEuclideanGroup.instIsPretransitive
  𝔥 := LinearMap.ker axialLieSnd
  𝔪 := LinearMap.ker axialLieFst
  isCompl := by
    rw [isCompl_iff]
    refine ⟨disjoint_iff_inf_le.mpr fun v ⟨hx₁, hx₂⟩ ↦ ?_,
        codisjoint_iff_le_sup.mpr fun v _ ↦ ?_⟩
    · rcases v with ⟨x₁, x₂⟩
      change x₂ = 0 at hx₁; change x₁ = 0 at hx₂
      subst hx₁; subst hx₂; rfl
    · rcases v with ⟨x₁, x₂⟩
      let u₁ : GroupLieAlgebra ((𝓡 1).prod (𝓡 3)) AxialEuclideanGroup := (x₁, 0)
      let u₂ : GroupLieAlgebra ((𝓡 1).prod (𝓡 3)) AxialEuclideanGroup := (0, x₂)
      exact Submodule.mem_sup.mpr ⟨u₁, rfl, u₂, rfl, Prod.ext (add_zero x₁) (zero_add x₂)⟩
  le_ker_orbit := by
    rintro v hv
    rcases v with ⟨x₁, x₂⟩
    change x₂ = 0 at hv; subst hv
    change mfderiv ((𝓡 1).prod (𝓡 3)) (𝓡 3)
      (fun g : AxialEuclideanGroup ↦ g • (0 : EuclideanSpace ℝ (Fin 3))) 1 (x₁, 0) = 0
    rw [show (fun g : AxialEuclideanGroup ↦ g • (0 : EuclideanSpace ℝ (Fin 3))) =
      fun g ↦ g.trans from funext fun g ↦ by simp, mfderiv_axial_trans_one]
    rfl
  orbitEquiv :=
    { toFun := fun v ↦ v.1.2
      invFun := fun w ↦
        ⟨((0 : EuclideanSpace ℝ (Fin 1)), (w : EuclideanSpace ℝ (Fin 3))), rfl⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with ⟨x₁, x₂⟩
        change x₁ = 0 at hv; subst hv; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  orbitEquiv_apply := fun v ↦ by
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show (fun g : AxialEuclideanGroup ↦ g • (0 : EuclideanSpace ℝ (Fin 3))) =
      fun g ↦ g.trans from funext fun g ↦ by simp, mfderiv_axial_trans_one]
    rfl
  ad_mem_m := fun h v hv ↦ by
    change v.1 = 0 at hv
    change (TauCeti.Lie.adjointContinuousLinearMap (I := (𝓡 1).prod (𝓡 3)) h.1 v).1 = 0
    let I := (𝓡 1).prod (𝓡 3)
    let fstMap : AxialEuclideanGroup → Circle := Prod.fst ∘ AxialEuclideanGroup.diffeomorphProd
    have hrot_conj : fstMap ∘ TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) h.1 = fstMap :=
      funext fun g ↦ by simp [fstMap, TauCeti.Lie.conjDiffeomorph_apply, mul_assoc]
    have hfst : ContMDiff I (𝓡 1) ∞ fstMap :=
      (contMDiff_fst (n := ∞)).comp AxialEuclideanGroup.diffeomorphProd.contMDiff
    have h1 := mfderiv_comp_apply_of_eq (1 : AxialEuclideanGroup)
      (hfst.mdifferentiable (by simp) 1)
      ((TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) h.1).contMDiff.mdifferentiable
        one_ne_zero 1)
      (by simp [TauCeti.Lie.conjDiffeomorph_apply]) v
    have hc := congrArg (fun f : AxialEuclideanGroup → Circle ↦
      (mfderiv I (𝓡 1) f 1 v : EuclideanSpace ℝ (Fin 1))) hrot_conj
    rw [h1, ← TauCeti.Lie.adjointContinuousLinearMap_apply] at hc
    have hderiv_fst (u : GroupLieAlgebra I AxialEuclideanGroup) :
        (mfderiv I (𝓡 1) fstMap 1 u : EuclideanSpace ℝ (Fin 1)) = u.1 := by
      have hd_u : mfderiv I I AxialEuclideanGroup.diffeomorphProd 1 u =
          (u : TangentSpace I (AxialEuclideanGroup.diffeomorphProd 1)) :=
        congrArg (fun L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) ↦ L u) mfderiv_diffeomorphProd_one
      dsimp only [fstMap]
      rw [mfderiv_comp 1 ((contMDiff_fst (n := ∞)).mdifferentiable (by simp) _)
          (AxialEuclideanGroup.diffeomorphProd.contMDiff.mdifferentiable (by simp) 1),
        ContinuousLinearMap.comp_apply, hd_u, mfderiv_fst]
      rfl
    exact (hderiv_fst _).symm.trans (hc.trans ((hderiv_fst v).trans hv))
  exists_local_section := fun x ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun y ↦ ⟨1, y⟩, by
    rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ (⟨1, y⟩ : AxialEuclideanGroup)) =
        AxialEuclideanGroup.diffeomorphProd.symm ∘ (fun y ↦ ((1 : Circle), y)) from
      funext fun y ↦ by simp]
    exact (AxialEuclideanGroup.diffeomorphProd.symm.contMDiff.comp
      ((contMDiff_const (c := (1 : Circle))).prodMk contMDiff_id)).contMDiffOn, fun y _ ↦ by simp⟩

/-- Identification `axialReductive.𝔪 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)`. -/
def axialComplementEquiv : axialReductive.𝔪 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  axialReductive.orbitEquiv

@[simp] theorem axialComplementEquiv_apply (v : axialReductive.𝔪) :
    axialComplementEquiv v = v.1.2 := by rfl
@[simp] theorem axialComplementEquiv_symm_apply (w : EuclideanSpace ℝ (Fin 3)) :
    (axialComplementEquiv.symm w).1 = (0, w) := by rfl

/-- On `axialReductive.m`, `Ad_h` acts on `ℝ³` as rotation `axialMulVec h.1.rot`. -/
theorem axialComplementEquiv_adjoint
    (h : MulAction.stabilizer AxialEuclideanGroup (0 : EuclideanSpace ℝ (Fin 3)))
    (v : axialReductive.𝔪) :
    axialComplementEquiv
        ⟨TauCeti.Lie.adjointContinuousLinearMap (I := (𝓡 1).prod (𝓡 3)) h.1 v.1,
          axialReductive.ad_mem_m h v.1 v.2⟩ =
      axialMulVec h.1.rot (axialComplementEquiv v) := by
  let I := (𝓡 1).prod (𝓡 3)
  let z₀ : EuclideanSpace ℝ (Fin 3) := 0
  let ι : EuclideanSpace ℝ (Fin 3) → AxialEuclideanGroup := fun u ↦ ⟨1, u⟩
  have htr : h.1.trans = 0 := (mem_stabilizer_axialEuclideanGroup_iff h.1).mp h.2
  have hconj_eq : TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) h.1 ∘ ι =
      ι ∘ axialMulVecCLM h.1.rot := funext fun u ↦ by
    ext <;> simp [ι, TauCeti.Lie.conjDiffeomorph_apply, htr]
  have hι : MDifferentiableAt (𝓡 3) I ι z₀ :=
    ((AxialEuclideanGroup.diffeomorphProd.symm.contMDiff.comp
      ((contMDiff_const (c := (1 : Circle))).prodMk contMDiff_id)).congr
      fun u ↦ by simp [ι]).mdifferentiable (by simp) z₀
  have hcd := (TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) h.1).contMDiff.mdifferentiable
    one_ne_zero 1
  have hclm : MDifferentiableAt (𝓡 3) (𝓡 3) (axialMulVecCLM h.1.rot) z₀ :=
    ((axialMulVecCLM h.1.rot).contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) z₀
  let w : EuclideanSpace ℝ (Fin 3) := axialComplementEquiv v
  let wT : TangentSpace (𝓡 3) z₀ := w
  have h1 := mfderiv_comp_apply_of_eq z₀ hcd hι rfl wT
  have h2 := mfderiv_comp_apply_of_eq z₀ hι hclm (map_zero _) wT
  have hc := congrArg (fun f : EuclideanSpace ℝ (Fin 3) → AxialEuclideanGroup ↦
    (mfderiv (𝓡 3) I f z₀ wT : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))) hconj_eq
  rw [h1, h2] at hc
  have hinr : ∀ u : EuclideanSpace ℝ (Fin 3),
      (mfderiv (𝓡 3) I ι 0 u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) = (0, u) :=
    fun u ↦ congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) ↦ L u) mfderiv_axial_inr_zero
  let u₀ : GroupLieAlgebra I AxialEuclideanGroup := (0, w)
  have hL : (mfderiv I I (TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) h.1) 1
      (mfderiv (𝓡 3) I ι z₀ wT) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) =
      TauCeti.Lie.adjointContinuousLinearMap (I := I) h.1 u₀ := by
    rw [← TauCeti.Lie.adjointContinuousLinearMap_apply]
    exact congrArg (TauCeti.Lie.adjointContinuousLinearMap (I := I) h.1) (hinr w)
  have hclm_deriv : (mfderiv (𝓡 3) (𝓡 3) (axialMulVecCLM h.1.rot) z₀ wT :
      EuclideanSpace ℝ (Fin 3)) = axialMulVec h.1.rot w := by
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]; rfl
  let wRot : EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡 3) (𝓡 3) (axialMulVecCLM h.1.rot) z₀ wT : EuclideanSpace ℝ (Fin 3))
  have hR_eq : (mfderiv (𝓡 3) I ι z₀ (mfderiv (𝓡 3) (𝓡 3) (axialMulVecCLM h.1.rot) z₀ wT) :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) I ι 0 wRot := rfl
  have hR : (mfderiv (𝓡 3) I ι z₀ (mfderiv (𝓡 3) (𝓡 3) (axialMulVecCLM h.1.rot) z₀ wT) :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) = (0, axialMulVec h.1.rot w) :=
    hR_eq.trans ((hinr wRot).trans (congrArg (Prod.mk 0) hclm_deriv))
  have hc' : (TauCeti.Lie.adjointContinuousLinearMap (I := I) h.1 u₀ :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) = (0, axialMulVec h.1.rot w) :=
    hL.symm.trans (hc.trans hR)
  have hv_eq : u₀ = v.1 := Prod.ext v.2.symm rfl
  rw [hv_eq] at hc'
  exact congrArg Prod.snd hc'

private def axialFrameProdDiffeo (φ : ContinuousMonoidHom Circle SO3) (g : AxialEuclideanGroup) :
    (EuclideanSpace ℝ (Fin 3) × SO3) ≃ₘ⟮(𝓡 3).prod (𝓡 3), (𝓡 3).prod (𝓡 3)⟯
      (EuclideanSpace ℝ (Fin 3) × SO3) where
  toFun p := (g • p.1, φ g.rot * p.2)
  invFun p := (g⁻¹ • p.1, φ g.rot⁻¹ * p.2)
  left_inv p := Prod.ext
    (by change g⁻¹ • (g • p.1) = p.1; rw [← mul_smul, inv_mul_cancel, one_smul])
    (by dsimp only; rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul])
  right_inv p := Prod.ext
    (by change g • (g⁻¹ • p.1) = p.1; rw [← mul_smul, mul_inv_cancel, one_smul])
    (by dsimp only; rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul])
  contMDiff_toFun := ((contMDiff_axialMulVec.of_le le_top).comp
    (contMDiff_const.prodMk contMDiff_fst) |>.add contMDiff_const).prodMk
    (contMDiff_const.mul contMDiff_snd)
  contMDiff_invFun := ((contMDiff_axialMulVec.of_le le_top).comp
    (contMDiff_const.prodMk contMDiff_fst) |>.add contMDiff_const).prodMk
    (contMDiff_const.mul contMDiff_snd)

private def axialFrameLtildeOf (φ : ContinuousMonoidHom Circle SO3) (g : AxialEuclideanGroup) :
    ManifoldTotalSpace SO3 (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) SO3) ≃ₘ⟮
      (𝓡 3).prod (𝓡 3), (𝓡 3).prod (𝓡 3)⟯
    ManifoldTotalSpace SO3 (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) SO3) :=
  let e := TauCeti.ManifoldTotalSpace.diffeomorphProd ∞ (EuclideanSpace ℝ (Fin 3)) SO3 (𝓡 3) (𝓡 3)
  (e.trans (axialFrameProdDiffeo φ g)).trans e.symm

private lemma axialFrameLtildeOf_apply (φ : ContinuousMonoidHom Circle SO3)
    (g : AxialEuclideanGroup)
    (p : TotalSpace SO3 (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) SO3)) :
    axialFrameLtildeOf φ g
        (ManifoldTotalSpace.homeomorph SO3 (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) SO3) p) =
      ManifoldTotalSpace.homeomorph SO3 (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) SO3)
        ⟨g • p.proj, φ g.rot * p.2⟩ := by
  dsimp only [axialFrameLtildeOf, Diffeomorph.coe_trans, Function.comp_apply]
  rw [ManifoldTotalSpace.diffeomorphProd_apply, Homeomorph.symm_apply_apply,
    ManifoldTotalSpace.diffeomorphProd_symm_apply]
  rfl

/-- Equivariant lifted `AxialEuclideanGroup`-action on the trivial `SO(3)` frame bundle over `ℝ³`
corresponding to an isotropy homomorphism `φ : Circle →ₜ* SO(3)`. -/
def axialFrameActionOf (φ : ContinuousMonoidHom Circle (Matrix.specialOrthogonalGroup (Fin 3) ℝ))
    (hφ : ContMDiff (𝓡 1) (𝓡 3) ω φ) :
    EquivariantPrincipalAction ((𝓡 1).prod (𝓡 3)) (𝓡 3) (𝓡 3) AxialEuclideanGroup
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) where
  Ltilde :=
    { toFun := axialFrameLtildeOf φ
      map_one' := by
        ext x
        obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph SO3
          (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) SO3)).surjective x
        change axialFrameLtildeOf φ 1 (ManifoldTotalSpace.homeomorph SO3 _ p) =
          ManifoldTotalSpace.homeomorph SO3 _ p
        rw [axialFrameLtildeOf_apply, one_smul, AxialEuclideanGroup.one_rot, map_one, one_mul]
      map_mul' := fun g₁ g₂ ↦ by
        ext x
        obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph SO3
          (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) SO3)).surjective x
        change axialFrameLtildeOf φ (g₁ * g₂) (ManifoldTotalSpace.homeomorph SO3 _ p) =
          axialFrameLtildeOf φ g₁ (axialFrameLtildeOf φ g₂ (ManifoldTotalSpace.homeomorph SO3 _ p))
        rw [axialFrameLtildeOf_apply, axialFrameLtildeOf_apply, axialFrameLtildeOf_apply,
          mul_smul, AxialEuclideanGroup.mul_rot, map_mul, mul_assoc] }
  contMDiff_Ltilde := by
    let e := TauCeti.ManifoldTotalSpace.diffeomorphProd ∞ (EuclideanSpace ℝ (Fin 3)) SO3 (𝓡 3) (𝓡 3)
    have hg : ContMDiff (((𝓡 1).prod (𝓡 3)).prod ((𝓡 3).prod (𝓡 3))) ((𝓡 1).prod (𝓡 3)) ∞
        (fun q : AxialEuclideanGroup ×
            ManifoldTotalSpace SO3 (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) SO3) ↦
          AxialEuclideanGroup.diffeomorphProd q.1) :=
      AxialEuclideanGroup.diffeomorphProd.contMDiff.comp contMDiff_fst
    have hx : ContMDiff (((𝓡 1).prod (𝓡 3)).prod ((𝓡 3).prod (𝓡 3))) ((𝓡 3).prod (𝓡 3)) ∞
        (fun q : AxialEuclideanGroup ×
            ManifoldTotalSpace SO3 (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) SO3) ↦ e q.2) :=
      e.contMDiff.comp contMDiff_snd
    have h1 := ((contMDiff_axialMulVec.of_le le_top).comp
      ((contMDiff_fst.comp hg).prodMk (contMDiff_fst.comp hx))).add (contMDiff_snd.comp hg)
    have h2 := ((hφ.of_le le_top).comp (contMDiff_fst.comp hg)).mul (contMDiff_snd.comp hx)
    refine (e.symm.contMDiff.comp (h1.prodMk h2)).congr fun q ↦ ?_
    dsimp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, axialFrameLtildeOf,
      axialFrameProdDiffeo, Diffeomorph.coe_trans]
    rw [AxialEuclideanGroup.diffeomorphProd_apply]
    rfl
  proj_Ltilde := fun g x ↦ by
    obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph SO3
      (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) SO3)).surjective x
    change ((ManifoldTotalSpace.homeomorph SO3
        (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) SO3)).symm
      (axialFrameLtildeOf φ g (ManifoldTotalSpace.homeomorph SO3
        (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) SO3) p))).proj = g • _
    rw [axialFrameLtildeOf_apply, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  Ltilde_op_smul := fun g k x ↦ by
    obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph SO3
      (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) SO3)).surjective x
    rw [ManifoldTotalSpace.smul_homeomorph (E := Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) SO3)
      (op k) p]
    change axialFrameLtildeOf φ g (ManifoldTotalSpace.homeomorph SO3 _ ⟨p.proj, op k • p.2⟩) =
      op k • axialFrameLtildeOf φ g (ManifoldTotalSpace.homeomorph SO3 _ p)
    rw [axialFrameLtildeOf_apply, axialFrameLtildeOf_apply,
      ManifoldTotalSpace.smul_homeomorph (E := Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) SO3)
        (op k) (⟨g • p.proj, φ g.rot * p.2⟩ :
          TotalSpace SO3 (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) SO3))]
    congr 1; dsimp only
    exact TotalSpace.ext rfl (heq_of_eq (by simp [mul_assoc]))

theorem axialFrameActionOf_isotropyHom
    (φ : ContinuousMonoidHom Circle (Matrix.specialOrthogonalGroup (Fin 3) ℝ))
    (hφ : ContMDiff (𝓡 1) (𝓡 3) ω φ)
    (h : MulAction.stabilizer AxialEuclideanGroup (0 : EuclideanSpace ℝ (Fin 3))) :
    (axialFrameActionOf φ hφ).isotropyHom (0 : EuclideanSpace ℝ (Fin 3))
        (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) h =
      φ (axialStabilizerMulEquivCircle h) := by
  rw [EquivariantPrincipalAction.isotropyHom_eq_iff]
  change axialFrameLtildeOf φ h.1 (ManifoldTotalSpace.homeomorph SO3 _ ⟨0, (1 : SO3)⟩) =
    ManifoldTotalSpace.homeomorph SO3 _
      ⟨0, op (φ (axialStabilizerMulEquivCircle h)) • (1 : SO3)⟩
  have htr : h.1.trans = 0 := (mem_stabilizer_axialEuclideanGroup_iff h.1).mp h.2
  rw [axialFrameLtildeOf_apply]
  congr 1; simp [htr]

/-- Positive axial equivariant action on the trivial `SO(3)` frame bundle over `ℝ³` (`λ_+`). -/
def axialFrameAction :
    EquivariantPrincipalAction ((𝓡 1).prod (𝓡 3)) (𝓡 3) (𝓡 3) AxialEuclideanGroup
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :=
  axialFrameActionOf axialIsoPos contMDiff_axialIsoPos

/-- Negative axial equivariant action on the trivial `SO(3)` frame bundle over `ℝ³` (`λ_-`). -/
def axialFrameActionNeg :
    EquivariantPrincipalAction ((𝓡 1).prod (𝓡 3)) (𝓡 3) (𝓡 3) AxialEuclideanGroup
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :=
  axialFrameActionOf axialIsoNeg contMDiff_axialIsoNeg

@[simp]
theorem axialFrameAction_isotropyHom
    (h : MulAction.stabilizer AxialEuclideanGroup (0 : EuclideanSpace ℝ (Fin 3))) :
    axialFrameAction.isotropyHom (0 : EuclideanSpace ℝ (Fin 3))
        (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) h =
      axialIsoPos (axialStabilizerMulEquivCircle h) :=
  axialFrameActionOf_isotropyHom axialIsoPos contMDiff_axialIsoPos h

@[simp]
theorem axialFrameActionNeg_isotropyHom
    (h : MulAction.stabilizer AxialEuclideanGroup (0 : EuclideanSpace ℝ (Fin 3))) :
    axialFrameActionNeg.isotropyHom (0 : EuclideanSpace ℝ (Fin 3))
        (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) h =
      axialIsoNeg (axialStabilizerMulEquivCircle h) :=
  axialFrameActionOf_isotropyHom axialIsoNeg contMDiff_axialIsoNeg h

theorem range_axialFrameAction_isotropyHom :
    Set.range (axialFrameAction.isotropyHom (0 : EuclideanSpace ℝ (Fin 3))
        (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)) =
      Set.range (axialIsoPos : Circle → Matrix.specialOrthogonalGroup (Fin 3) ℝ) := by
  ext O
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨axialStabilizerMulEquivCircle h, by
      rw [← hh, axialFrameAction_isotropyHom]⟩,
    fun ⟨z, hz⟩ ↦ ⟨axialStabilizerMulEquivCircle.symm z, by
      simpa [axialFrameAction_isotropyHom] using hz⟩⟩

theorem range_axialFrameActionNeg_isotropyHom :
    Set.range (axialFrameActionNeg.isotropyHom (0 : EuclideanSpace ℝ (Fin 3))
        (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)) =
      Set.range (axialIsoNeg : Circle → Matrix.specialOrthogonalGroup (Fin 3) ℝ) := by
  ext O
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨axialStabilizerMulEquivCircle h, by
      rw [← hh, axialFrameActionNeg_isotropyHom]⟩,
    fun ⟨z, hz⟩ ↦ ⟨axialStabilizerMulEquivCircle.symm z, by
      simpa [axialFrameActionNeg_isotropyHom] using hz⟩⟩

/-- **Proposition 4.1**: The invariant gauge group of `axialFrameAction` is
isomorphic to `axialSO2Subgroup` (`SO(2)`). -/
def axialInvariantGaugeMulEquivAxialSO2 :
    invariantGaugeGroup axialFrameAction ≃* axialSO2Subgroup :=
  (invariantGaugeGroupMulEquivCentralizer axialReductive axialFrameAction
    (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)).trans
    (MulEquiv.subgroupCongr
      (by rw [range_axialFrameAction_isotropyHom, centralizer_range_axialIsoPos_eq]))

/-- **Proposition 4.1**: The invariant gauge group `𝒢^{ax}` is isomorphic to
`Circle` (`U(1) ≅ SO(2)`). -/
def axialInvariantGaugeMulEquivCircle :
    invariantGaugeGroup axialFrameAction ≃* Circle :=
  axialInvariantGaugeMulEquivAxialSO2.trans axialSO2MulEquivCircle.toMulEquiv

/-- Invariant gauge group for the negative axial isotropy `λ_-` is also isomorphic to
`axialSO2Subgroup`. -/
def axialInvariantGaugeNegMulEquivAxialSO2 :
    invariantGaugeGroup axialFrameActionNeg ≃* axialSO2Subgroup :=
  (invariantGaugeGroupMulEquivCentralizer axialReductive axialFrameActionNeg
    (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)).trans
    (MulEquiv.subgroupCongr
      (by rw [range_axialFrameActionNeg_isotropyHom, centralizer_range_axialIsoNeg_eq]))

/-- Invariant gauge group for `λ_-` is isomorphic to `Circle`. -/
def axialInvariantGaugeNegMulEquivCircle :
    invariantGaugeGroup axialFrameActionNeg ≃* Circle :=
  axialInvariantGaugeNegMulEquivAxialSO2.trans axialSO2MulEquivCircle.toMulEquiv

/-- **Proposition 4.1**: `𝒢^{ax}` is independent of the choice of isotropy
homomorphism `λ_+` vs `λ_-`. -/
def axialInvariantGaugeMulEquivNeg :
    invariantGaugeGroup axialFrameAction ≃* invariantGaugeGroup axialFrameActionNeg :=
  axialInvariantGaugeMulEquivAxialSO2.trans axialInvariantGaugeNegMulEquivAxialSO2.symm

end AxialHomogeneousSpace

/-! ### 4. Axial Moduli Space as a Manifold with Boundary and Global Section (Prop 4.2) -/

section AxialModuliSpace


private def axialDomainEquivFin3 : axialReductive.𝔪 ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  axialComplementEquiv.trans (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv

private def axialLinearMapEquivMatrix :
    (axialReductive.𝔪 →ₗ[ℝ] GroupLieAlgebra (𝓡 3) SO3) ≃ₗ[ℝ] M3 where
  toFun Λ := LinearMap.toMatrix'
    (soThreeLieAlgebraEquiv.toLinearMap.comp (Λ.comp axialDomainEquivFin3.symm.toLinearMap))
  invFun M := soThreeLieAlgebraEquiv.symm.toLinearMap.comp
    ((Matrix.toLin' M).comp axialDomainEquivFin3.toLinearMap)
  left_inv Λ := LinearMap.ext fun v ↦ by
    change soThreeLieAlgebraEquiv.symm (Matrix.toLin' (LinearMap.toMatrix' _)
      (axialDomainEquivFin3 v)) = Λ v
    rw [Matrix.toLin'_toMatrix']; simp
  right_inv M := LinearMap.toMatrix'.symm.injective <| LinearMap.ext fun u ↦ by
    simp [LinearMap.toMatrix'_symm]
  map_add' Λ₁ Λ₂ := by rw [LinearMap.add_comp, LinearMap.comp_add, map_add]
  map_smul' c Λ := by rw [LinearMap.smul_comp, LinearMap.comp_smul, map_smul, RingHom.id_apply]

private lemma axialLinearMapEquivMatrix_mulVec
    (Λ : axialReductive.𝔪 →ₗ[ℝ] GroupLieAlgebra (𝓡 3) SO3) (v : axialReductive.𝔪) :
    axialLinearMapEquivMatrix Λ *ᵥ axialDomainEquivFin3 v = soThreeLieAlgebraEquiv (Λ v) := by
  dsimp only [axialLinearMapEquivMatrix]; simp

private lemma axialDomainEquivFin3_adjoint
    (h : MulAction.stabilizer AxialEuclideanGroup (0 : EuclideanSpace ℝ (Fin 3)))
    (v : axialReductive.𝔪) :
    axialDomainEquivFin3 ⟨TauCeti.Lie.adjointContinuousLinearMap (I := (𝓡 1).prod (𝓡 3)) h.1 v.1,
        axialReductive.ad_mem_m h v.1 v.2⟩ =
      (axialIsoPos (axialStabilizerMulEquivCircle h) : M3) *ᵥ axialDomainEquivFin3 v := by
  change WithLp.ofLp (axialComplementEquiv _) = _
  rw [axialComplementEquiv_adjoint]; rfl

/-- Identification `wangSubmodule axialReductive axialFrameAction 1 ≃ₗ[ℝ] axialWangSubmodule`. -/
def wangSubmoduleEquivAxialWang :
    wangSubmodule axialReductive axialFrameAction
      (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) ≃ₗ[ℝ] axialWangSubmodule :=
  let mem_iff (Λ : axialReductive.𝔪 →ₗ[ℝ] GroupLieAlgebra (𝓡 3) SO3) :
      Λ ∈ wangSubmodule axialReductive axialFrameAction (1 : SO3) ↔
        axialLinearMapEquivMatrix Λ ∈ axialWangSubmodule := by
    rw [mem_wangSubmodule_iff, isWangMap_iff, mem_axialWangSubmodule_commute]
    constructor
    · intro hΛ z
      apply Matrix.ext_iff_mulVec.mpr; intro u
      obtain ⟨v, rfl⟩ := axialDomainEquivFin3.surjective u
      let h := axialStabilizerMulEquivCircle.symm z
      have h1 := congrArg soThreeLieAlgebraEquiv (hΛ h v)
      rw [← axialLinearMapEquivMatrix_mulVec, axialDomainEquivFin3_adjoint,
        axialFrameAction_isotropyHom, soThreeLieAlgebraEquiv_adjoint,
        ← axialLinearMapEquivMatrix_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h1
      simpa [h] using h1
    · intro hM h v
      apply soThreeLieAlgebraEquiv.injective
      rw [← axialLinearMapEquivMatrix_mulVec, axialDomainEquivFin3_adjoint,
        axialFrameAction_isotropyHom, soThreeLieAlgebraEquiv_adjoint,
        ← axialLinearMapEquivMatrix_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact congrArg (· *ᵥ axialDomainEquivFin3 v) (hM (axialStabilizerMulEquivCircle h))
  { toFun := fun Λ ↦ ⟨axialLinearMapEquivMatrix Λ.1, (mem_iff Λ.1).mp Λ.2⟩
    invFun := fun M ↦ ⟨axialLinearMapEquivMatrix.symm M.1,
      (mem_iff _).mpr (by rw [axialLinearMapEquivMatrix.apply_symm_apply]; exact M.2)⟩
    left_inv := fun Λ ↦ Subtype.ext (axialLinearMapEquivMatrix.symm_apply_apply Λ.1)
    right_inv := fun M ↦ Subtype.ext (axialLinearMapEquivMatrix.apply_symm_apply M.1)
    map_add' := fun Λ₁ Λ₂ ↦ Subtype.ext (map_add axialLinearMapEquivMatrix Λ₁.1 Λ₂.1)
    map_smul' := fun c Λ ↦ Subtype.ext (map_smul axialLinearMapEquivMatrix c Λ.1) }

theorem wangSubmoduleEquivAxialWang_apply_mulVec
    (Λ : wangSubmodule axialReductive axialFrameAction
      (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ))
    (v : axialReductive.𝔪) :
    (wangSubmoduleEquivAxialWang Λ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        WithLp.ofLp (axialComplementEquiv v) =
      soThreeLieAlgebraEquiv (Λ.1 v) :=
  axialLinearMapEquivMatrix_mulVec Λ.1 v

/-- Centralizer of `axialFrameAction.isotropyHom 0 1` identified with `Circle`. -/
def axialCentralizerMulEquivCircle :
    Subgroup.centralizer (Set.range (axialFrameAction.isotropyHom
      (0 : EuclideanSpace ℝ (Fin 3))
      (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ))) ≃* Circle :=
  (MulEquiv.subgroupCongr
    (by rw [range_axialFrameAction_isotropyHom, centralizer_range_axialIsoPos_eq])).trans
    axialSO2MulEquivCircle.toMulEquiv

theorem axialCentralizerMulEquivCircle_spec
    (b : Subgroup.centralizer (Set.range (axialFrameAction.isotropyHom
      (0 : EuclideanSpace ℝ (Fin 3)) (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)))) :
    axialIsoPos (axialCentralizerMulEquivCircle b) = b.1 := by
  let b' : axialSO2Subgroup := ⟨b.1, by
    rw [← centralizer_range_axialIsoPos_eq, ← range_axialFrameAction_isotropyHom]; exact b.2⟩
  change axialIsoPos (axialSO2MulEquivCircle b') = b.1
  rw [← axialSO2MulEquivCircle_symm_coe]
  exact congrArg Subtype.val (axialSO2MulEquivCircle.symm_apply_apply b')

private lemma wangSubmoduleEquivAxialWang_mulVec_dom
    (Λ : wangSubmodule axialReductive axialFrameAction
      (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ))
    (v : axialReductive.𝔪) :
    (wangSubmoduleEquivAxialWang Λ : M3) *ᵥ axialDomainEquivFin3 v =
      soThreeLieAlgebraEquiv (Λ.1 v) :=
  axialLinearMapEquivMatrix_mulVec Λ.1 v

@[simp]
theorem wangSubmoduleEquivAxialWang_smul
    (b : Subgroup.centralizer (Set.range (axialFrameAction.isotropyHom
      (0 : EuclideanSpace ℝ (Fin 3)) (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ))))
    (Λ : wangSubmodule axialReductive axialFrameAction
      (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    wangSubmoduleEquivAxialWang
        ((centralizerWangMulAction axialReductive axialFrameAction
          (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)).smul b Λ) =
      axialCentralizerMulEquivCircle b • wangSubmoduleEquivAxialWang Λ := by
  apply Subtype.ext; apply Matrix.ext_iff_mulVec.mpr; intro u
  obtain ⟨v, rfl⟩ := axialDomainEquivFin3.surjective u
  let Λ' := (centralizerWangMulAction axialReductive axialFrameAction (1 : SO3)).smul b Λ
  have hL : (wangSubmoduleEquivAxialWang Λ' : M3) *ᵥ axialDomainEquivFin3 v =
      soThreeLieAlgebraEquiv (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓡 3) b.1 (Λ.1 v)) := by
    rw [wangSubmoduleEquivAxialWang_mulVec_dom Λ' v]
    exact congrArg soThreeLieAlgebraEquiv
      (centralizerWangMulAction_smul_apply axialReductive axialFrameAction (1 : SO3) b Λ v)
  have hR : ((axialCentralizerMulEquivCircle b • wangSubmoduleEquivAxialWang Λ :
      axialWangSubmodule) : M3) *ᵥ axialDomainEquivFin3 v =
      (b.1 : M3) *ᵥ soThreeLieAlgebraEquiv (Λ.1 v) := by
    rw [coe_circle_smul_axialWang, ← Matrix.mulVec_mulVec,
      congrArg Subtype.val (axialCentralizerMulEquivCircle_spec b),
      wangSubmoduleEquivAxialWang_mulVec_dom Λ v]
  exact hL.trans ((soThreeLieAlgebraEquiv_adjoint b.1 (Λ.1 v)).trans hR.symm)

/-- The moduli space `𝒜^{ax} / 𝒢^{ax}` modeled as `Circle`-orbits in `axialWangSubmodule`. -/
abbrev AxialModuliQuotient : Type :=
  @MulAction.orbitRel.Quotient Circle axialWangSubmodule inferInstance
    instMulActionCircleAxialWang

/-- Orbit-space bijection between `𝒢^{ax}`-orbits of invariant connections and
`AxialModuliQuotient`. -/
def axialInvariantConnectionsOrbitEquiv :
    @MulAction.orbitRel.Quotient (invariantGaugeGroup axialFrameAction)
      {θ : PrincipalConnection (𝓡 3) (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) //
        θ.IsInvariant axialFrameAction}
      inferInstance
      (invariantGaugeMulAction axialReductive axialFrameAction
        (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)) ≃
      AxialModuliQuotient :=
  let _ := invariantGaugeMulAction axialReductive axialFrameAction (1 : SO3)
  let _ := centralizerWangMulAction axialReductive axialFrameAction (1 : SO3)
  (wangOrbitQuotientCentralizerEquiv axialReductive axialFrameAction (1 : SO3)).trans
    (Quotient.congr wangSubmoduleEquivAxialWang.toEquiv fun Λ₁ Λ₂ ↦ by
      change (∃ b : Subgroup.centralizer (Set.range (axialFrameAction.isotropyHom
          (0 : EuclideanSpace ℝ (Fin 3)) (1 : SO3))),
            (centralizerWangMulAction axialReductive axialFrameAction (1 : SO3)).smul b Λ₂ = Λ₁) ↔
        ∃ z : Circle, z • wangSubmoduleEquivAxialWang Λ₂ = wangSubmoduleEquivAxialWang Λ₁
      constructor
      · rintro ⟨b, rfl⟩
        exact ⟨axialCentralizerMulEquivCircle b,
          (wangSubmoduleEquivAxialWang_smul b Λ₂).symm⟩
      · rintro ⟨z, hz⟩
        refine ⟨axialCentralizerMulEquivCircle.symm z,
          wangSubmoduleEquivAxialWang.injective ?_⟩
        rw [wangSubmoduleEquivAxialWang_smul, MulEquiv.apply_symm_apply, hz])

private lemma axialModuliFun_eq {M₁ M₂ : axialWangSubmodule}
    (h : MulAction.orbitRel Circle axialWangSubmodule M₁ M₂) :
    ((axialWangCLE M₁).1, (⟨‖(axialWangCLE M₁).2‖, norm_nonneg _⟩ : {r : ℝ // 0 ≤ r})) =
      ((axialWangCLE M₂).1, ⟨‖(axialWangCLE M₂).2‖, norm_nonneg _⟩) := by
  obtain ⟨z, hz⟩ := h
  have hz' : z • M₂ = M₁ := hz
  have hsmul : axialWangCLE M₁ = ((axialWangCLE M₂).1, (z : ℂ) * (axialWangCLE M₂).2) := by
    rw [← hz']; exact axialWangCLE_smul z M₂
  have h1 : (axialWangCLE M₁).1 = (axialWangCLE M₂).1 := by rw [hsmul]
  have h2 : (axialWangCLE M₁).2 = (z : ℂ) * (axialWangCLE M₂).2 := by rw [hsmul]
  refine Prod.ext h1 (Subtype.ext ?_)
  dsimp only
  rw [h2, norm_mul, Circle.norm_coe, one_mul]

/-- **Proposition 4.2 (topological)**: `𝒜^{ax} / 𝒢^{ax} ≃ₜ ℝ × ℝ_{≥ 0}` via `(a, w) ↦ (a, ‖w‖)`.
-/
def axialModuliHomeomorph : AxialModuliQuotient ≃ₜ ℝ × {r : ℝ // 0 ≤ r} where
  toFun := Quotient.lift
    (fun M : axialWangSubmodule ↦ ((axialWangCLE M).1, ⟨‖(axialWangCLE M).2‖, norm_nonneg _⟩))
    fun _ _ h ↦ axialModuliFun_eq h
  invFun p := Quotient.mk'' (axialWangCLE.symm (p.1, (p.2.1 : ℂ)))
  left_inv q := Quotient.inductionOn' q fun M ↦ by
    change Quotient.mk'' (axialWangCLE.symm
      ((axialWangCLE M).1, (‖(axialWangCLE M).2‖ : ℂ))) = Quotient.mk'' M
    apply Quotient.sound
    let w : ℂ := (axialWangCLE M).2
    by_cases hw : w = 0
    · refine ⟨1, ?_⟩
      dsimp only
      rw [one_smul]
      apply axialWangCLE.injective
      rw [axialWangCLE.apply_symm_apply]
      refine Prod.ext rfl ?_
      change w = (‖w‖ : ℂ)
      rw [hw, norm_zero, Complex.ofReal_zero]
    · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      let z : Circle := ⟨(‖w‖ : ℂ) / w, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self hwn])⟩
      refine ⟨z, axialWangCLE.injective ?_⟩
      rw [axialWangCLE_smul, axialWangCLE.apply_symm_apply]
      refine Prod.ext rfl ?_
      change ((‖w‖ : ℂ) / w) * w = (‖w‖ : ℂ)
      exact div_mul_cancel₀ _ hw
  right_inv p := by
    let M := axialWangCLE.symm (p.1, (p.2.1 : ℂ))
    change ((axialWangCLE M).1, (⟨‖(axialWangCLE M).2‖, norm_nonneg _⟩ : {r : ℝ // 0 ≤ r})) = p
    have h : axialWangCLE M = (p.1, (p.2.1 : ℂ)) := axialWangCLE.apply_symm_apply _
    have h1 : (axialWangCLE M).1 = p.1 := by rw [h]
    have h2 : (axialWangCLE M).2 = (p.2.1 : ℂ) := by rw [h]
    refine Prod.ext h1 (Subtype.ext ?_)
    dsimp only
    rw [h2, Complex.norm_real, Real.norm_of_nonneg p.2.2]
  continuous_toFun := Continuous.quotient_lift
    ((continuous_fst.comp axialWangCLE.continuous).prodMk
      ((continuous_norm.comp (continuous_snd.comp axialWangCLE.continuous)).subtype_mk
        fun M ↦ norm_nonneg (axialWangCLE M).2))
    (fun _ _ h ↦ axialModuliFun_eq h)
  continuous_invFun := continuous_quot_mk.comp (axialWangCLE.symm.continuous.comp
    (continuous_fst.prodMk (Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_snd))))

@[simp]
theorem axialModuliHomeomorph_mk (M : axialWangSubmodule) :
    axialModuliHomeomorph (Quotient.mk'' M) =
      ((axialWangCLE M).1, ⟨‖(axialWangCLE M).2‖, norm_nonneg _⟩) := by
  rfl

private def realEquivEuclideanSpaceOne : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 ↦ ℝ)).symm.trans
    (EuclideanSpace.equiv (Fin 1) ℝ).symm

private lemma realEquivEuclideanSpaceOne_apply_zero (x : ℝ) :
    realEquivEuclideanSpaceOne x 0 = x := by
  simp [realEquivEuclideanSpaceOne]

private def nonnegHomeomorphHalfSpace1 : {r : ℝ // 0 ≤ r} ≃ₜ EuclideanHalfSpace 1 where
  toFun r :=
    ⟨realEquivEuclideanSpaceOne r.1, by simpa [realEquivEuclideanSpaceOne_apply_zero] using r.2⟩
  invFun v := ⟨v.1 0, v.2⟩
  left_inv _ := Subtype.ext (realEquivEuclideanSpaceOne_apply_zero _)
  right_inv v := Subtype.ext (by
    ext i; fin_cases i; exact realEquivEuclideanSpaceOne_apply_zero _)
  continuous_toFun := Continuous.subtype_mk
    (realEquivEuclideanSpaceOne.continuous.comp continuous_subtype_val)
    fun r ↦ show 0 ≤ realEquivEuclideanSpaceOne r.1 0 by
      rw [realEquivEuclideanSpaceOne_apply_zero]; exact r.2
  continuous_invFun := Continuous.subtype_mk
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_subtype_val)
    fun v ↦ v.2

private def realProdNonnegHomeomorphCollar :
    (ℝ × {r : ℝ // 0 ≤ r}) ≃ₜ (EuclideanSpace ℝ (Fin 1) × EuclideanHalfSpace 1) :=
  realEquivEuclideanSpaceOne.toHomeomorph.prodCongr nonnegHomeomorphHalfSpace1

/-- Smooth collar diffeomorphism
`(EuclideanSpace ℝ (Fin 1) × EuclideanHalfSpace 1) ≃ₘ^∞ EuclideanHalfSpace 2`. -/
def axialCollarDiffeomorph :
    Diffeomorph ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2)
      (EuclideanSpace ℝ (Fin 1) × EuclideanHalfSpace 1) (EuclideanHalfSpace 2) ∞ :=
  TauCeti.EuclideanHalfSpace.collarDiffeomorph 1

/-- **Proposition 4.2 (half-space homeomorphism)**: `𝒜^{ax} / 𝒢^{ax} ≃ₜ EuclideanHalfSpace 2`. -/
def axialModuliHomeomorphHalfSpace2 : AxialModuliQuotient ≃ₜ EuclideanHalfSpace 2 :=
  axialModuliHomeomorph.trans
    (realProdNonnegHomeomorphCollar.trans axialCollarDiffeomorph.toHomeomorph)

/-- Smooth manifold-with-boundary charted-space structure on `AxialModuliQuotient` over
`EuclideanHalfSpace 2`. Not registered globally to avoid typeclass interference. -/
@[instance_reducible]
def axialModuliChartedSpace : ChartedSpace (EuclideanHalfSpace 2) AxialModuliQuotient :=
  axialModuliHomeomorphHalfSpace2.pullbackChartedSpace

/-- Smooth manifold-with-boundary charted-space structure on `ℝ × {r : ℝ // 0 ≤ r}` over
`EuclideanSpace ℝ (Fin 1) × EuclideanHalfSpace 1`. -/
@[instance_reducible]
def realProdNonnegChartedSpace :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1))
      (ℝ × {r : ℝ // 0 ≤ r}) :=
  realProdNonnegHomeomorphCollar.pullbackChartedSpace

/-- **Proposition 4.2**: `𝒜^{ax} / 𝒢^{ax}` is a smooth 2-manifold with boundary. -/
theorem isManifold_axialModuli :
    let _ := axialModuliChartedSpace
    IsManifold (𝓡∂ 2) ∞ AxialModuliQuotient :=
  axialModuliHomeomorphHalfSpace2.pullback_isManifold (𝓡∂ 2) ∞

/-- **Proposition 4.2 (half-space diffeomorphism)**: `𝒜^{ax} / 𝒢^{ax} ≃ₘ^∞ EuclideanHalfSpace 2`.
-/
def axialModuliDiffeomorphHalfSpace2 :
    let _ := axialModuliChartedSpace
    AxialModuliQuotient ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2 :=
  axialModuliHomeomorphHalfSpace2.pullbackDiffeomorph (𝓡∂ 2) ∞

/-- **Proposition 4.2 (manifold-with-boundary diffeomorphism)**: `𝒜^{ax} / 𝒢^{ax}` is smoothly
diffeomorphic (as a manifold with boundary) to `ℝ × ℝ_{≥ 0}`. -/
def axialModuliDiffeomorphRealProdNonneg :
    let _ := axialModuliChartedSpace
    let _ := realProdNonnegChartedSpace
    AxialModuliQuotient ≃ₘ^∞⟮𝓡∂ 2, (𝓡 1).prod (𝓡∂ 1)⟯ (ℝ × {r : ℝ // 0 ≤ r}) :=
  let _ := axialModuliChartedSpace
  let _ := realProdNonnegChartedSpace
  let dCollar : (ℝ × {r : ℝ // 0 ≤ r}) ≃ₘ^∞⟮(𝓡 1).prod (𝓡∂ 1), (𝓡 1).prod (𝓡∂ 1)⟯
      (EuclideanSpace ℝ (Fin 1) × EuclideanHalfSpace 1) :=
    realProdNonnegHomeomorphCollar.pullbackDiffeomorph ((𝓡 1).prod (𝓡∂ 1)) ∞
  axialModuliDiffeomorphHalfSpace2.trans (axialCollarDiffeomorph.symm.trans dCollar.symm)

/-- Contractibility of `𝒜^{ax} / 𝒢^{ax}`. -/
theorem contractibleSpace_axialModuli : ContractibleSpace AxialModuliQuotient := by
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} :=
    EuclideanHalfSpace.convex
  have hne : ({x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0}).Nonempty := ⟨0, by simp⟩
  let _ : ContractibleSpace (EuclideanHalfSpace 2) := hconv.contractibleSpace hne
  exact axialModuliHomeomorphHalfSpace2.contractibleSpace

/-- All homotopy groups of `𝒜^{ax} / 𝒢^{ax}` are trivial. -/
theorem subsingleton_homotopyGroup_axialModuli (n : ℕ) (q : AxialModuliQuotient) :
    Subsingleton (HomotopyGroup (Fin n) AxialModuliQuotient q) := by
  let _ : ContractibleSpace AxialModuliQuotient := contractibleSpace_axialModuli
  let f : C(AxialModuliQuotient, Unit) := ContinuousMap.const AxialModuliQuotient ()
  have hbij := (ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace f).bijective n q
  have hunit : Subsingleton (HomotopyGroup (Fin n) Unit (f q)) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦
      congrArg Quotient.mk'' (GenLoop.ext _ _ fun _ ↦ Subsingleton.elim _ _)⟩
  exact hbij.injective.subsingleton

/-- Explicit global gauge-fixing section `AxialModuliQuotient → axialWangSubmodule`, sending
`[(a, w)]` to `diag(a, ‖w‖, ‖w‖)`. -/
def axialModuliSection (q : AxialModuliQuotient) : axialWangSubmodule :=
  let p := axialModuliHomeomorph q
  axialWangCLE.symm (p.1, (p.2.1 : ℂ))

theorem coe_axialModuliSection_eq_diag (q : AxialModuliQuotient) :
    (axialModuliSection q : Matrix (Fin 3) (Fin 3) ℝ) =
      !![(axialModuliHomeomorph q).1, 0, 0;
         0, (axialModuliHomeomorph q).2.1, 0;
         0, 0, (axialModuliHomeomorph q).2.1] := by
  dsimp only [axialModuliSection]
  rw [coe_axialWangCLE_symm]; simp

/-- Continuity of the global gauge-fixing section `axialModuliSection`. -/
theorem continuous_axialModuliSection : Continuous axialModuliSection :=
  axialWangCLE.symm.continuous.comp
    ((continuous_fst.comp axialModuliHomeomorph.continuous).prodMk
      (Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp (continuous_snd.comp axialModuliHomeomorph.continuous))))

/-- `axialModuliSection` is a right inverse to the orbit quotient projection `⟦·⟧`. -/
@[simp]
theorem axialModuliSection_sec (q : AxialModuliQuotient) :
    Quotient.mk'' (axialModuliSection q) = q := by
  change axialModuliHomeomorph.symm (axialModuliHomeomorph q) = q
  exact axialModuliHomeomorph.symm_apply_apply q

/-- Pullback of an axial Wang matrix `M ∈ axialWangSubmodule` to an invariant principal
connection on `ℝ³ × SO(3)`. -/
def axialWangLift (M : axialWangSubmodule) :
    {θ : PrincipalConnection (𝓡 3) (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) //
      θ.IsInvariant axialFrameAction} :=
  (wangEquiv axialReductive axialFrameAction
    (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)).symm
    ⟨(wangSubmoduleEquivAxialWang.symm M).1,
      (mem_wangSubmodule_iff _ _ _ _).mp (wangSubmoduleEquivAxialWang.symm M).2⟩

/-- Explicit global gauge-fixing section into `AxialEuclideanGroup`-invariant principal
connections on `ℝ³ × SO(3)`. -/
def axialConnectionSection (q : AxialModuliQuotient) :
    {θ : PrincipalConnection (𝓡 3) (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) //
      θ.IsInvariant axialFrameAction} :=
  axialWangLift (axialModuliSection q)

@[simp]
theorem axialConnectionSection_orbit (q : AxialModuliQuotient) :
    axialInvariantConnectionsOrbitEquiv (Quotient.mk'' (axialConnectionSection q)) = q := by
  let _ := invariantGaugeMulAction axialReductive axialFrameAction (1 : SO3)
  let _ := centralizerWangMulAction axialReductive axialFrameAction (1 : SO3)
  rw [axialInvariantConnectionsOrbitEquiv, Equiv.trans_apply,
    wangOrbitQuotientCentralizerEquiv_mk, Quotient.congr_mk]
  let eW := wangEquiv axialReductive axialFrameAction (1 : SO3)
  have heq : eW (axialConnectionSection q) =
      ⟨(wangSubmoduleEquivAxialWang.symm (axialModuliSection q)).1,
        (mem_wangSubmodule_iff axialReductive axialFrameAction (1 : SO3) _).mp
          (wangSubmoduleEquivAxialWang.symm (axialModuliSection q)).2⟩ :=
    eW.apply_symm_apply _
  have hsub : (⟨(eW (axialConnectionSection q)).1,
      (mem_wangSubmodule_iff axialReductive axialFrameAction (1 : SO3) _).mpr
        (eW (axialConnectionSection q)).2⟩ :
      wangSubmodule axialReductive axialFrameAction (1 : SO3)) =
      wangSubmoduleEquivAxialWang.symm (axialModuliSection q) :=
    Subtype.ext (by rw [heq])
  dsimp only [LinearEquiv.coe_toEquiv]
  rw [hsub, wangSubmoduleEquivAxialWang.apply_symm_apply]
  exact axialModuliSection_sec q

/-- Canonical finite-dimensional topology on `AxialEuclideanGroup`-invariant connections induced
via `wangEquiv` and `wangSubmoduleEquivAxialWang` (kept non-instance). -/
@[instance_reducible]
def axialInvariantConnectionTopologicalSpace :
    TopologicalSpace
      {θ : PrincipalConnection (𝓡 3) (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) //
        θ.IsInvariant axialFrameAction} :=
  TopologicalSpace.induced (fun θ ↦ wangSubmoduleEquivAxialWang
    ⟨(wangEquiv axialReductive axialFrameAction
      (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) θ).1,
      (mem_wangSubmodule_iff _ _ _ _).mpr
        (wangEquiv axialReductive axialFrameAction
          (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) θ).2⟩) inferInstance

/-- Continuity of the global connection section `axialConnectionSection`. -/
theorem continuous_axialConnectionSection :
    let _ := axialInvariantConnectionTopologicalSpace
    Continuous axialConnectionSection := by
  let _ := axialInvariantConnectionTopologicalSpace
  refine continuous_induced_rng.mpr (continuous_axialModuliSection.congr fun q ↦ ?_)
  dsimp only [Function.comp_apply, axialConnectionSection, axialWangLift]
  let Λ₀ : {Λ : axialReductive.𝔪 →ₗ[ℝ] GroupLieAlgebra (𝓡 3) SO3 //
      IsWangMap axialReductive axialFrameAction (1 : SO3) Λ} :=
    ⟨(wangSubmoduleEquivAxialWang.symm (axialModuliSection q)).1,
      (mem_wangSubmodule_iff _ _ _ _).mp
        (wangSubmoduleEquivAxialWang.symm (axialModuliSection q)).2⟩
  have hval : (wangSubmoduleEquivAxialWang.symm (axialModuliSection q)).1 =
      ((wangEquiv axialReductive axialFrameAction (1 : SO3))
        ((wangEquiv axialReductive axialFrameAction (1 : SO3)).symm Λ₀)).1 :=
    (congrArg Subtype.val
      ((wangEquiv axialReductive axialFrameAction (1 : SO3)).apply_symm_apply Λ₀)).symm
  have hsub : wangSubmoduleEquivAxialWang.symm (axialModuliSection q) =
      ⟨((wangEquiv axialReductive axialFrameAction (1 : SO3))
        ((wangEquiv axialReductive axialFrameAction (1 : SO3)).symm Λ₀)).1,
        (mem_wangSubmodule_iff _ _ _ _).mpr
          ((wangEquiv axialReductive axialFrameAction (1 : SO3)) _).2⟩ :=
    SetLike.coe_eq_coe.mp hval
  exact (wangSubmoduleEquivAxialWang.apply_symm_apply _).symm.trans
    (congrArg wangSubmoduleEquivAxialWang hsub)

end AxialModuliSpace

end Papers.arxiv_2507_06104
