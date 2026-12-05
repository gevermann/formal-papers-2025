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
public import Papers.arxiv_2507_06104.HomogeneousPrincipal
public import Papers.arxiv_2507_06104.InvariantGauge
public import Papers.arxiv_2507_06104.IsotropicGroup
public import Papers.arxiv_2507_06104.SpinModuli
public import TauCeti.Geometry.Manifold.PullbackGroupoid
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Center
import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

/-!
# Isotropic Homogeneous Connections and Spin Moduli Spaces

Formalizes Section 5 (Lemma 5.1, Proposition 5.2, and Proposition 5.3) of Matteo Bruno and
Gabriele Peluso, *"Moduli space of spin connections on three-dimensional homogeneous spaces"*
(`arXiv:2507.06104v1`), under standard Lean axioms.

## Main declarations

* `IsotropicEuclideanGroup`, `isotropicReductive`, `isotropicFrameAction`,
  `isotropicInvariantGaugeMulEquivUnit`, `isotropicInvariantGauge_subsingleton`: concrete
  `3`-dimensional isotropic homogeneous space `SO(3) ⋉ ℝ³` and Lemma 5.1 (`𝒢^{iso} ≅ 1`).
* `isotropicWangSubmodule`, `isotropicWangCLE`, `wangSubmoduleEquivIsotropicWang`,
  `IsotropicModuliQuotient`, `isotropicInvariantConnectionsOrbitEquiv`,
  `isotropicModuliHomeomorphReal`, `isotropicModuliDiffeomorphReal`,
  `contractibleSpace_isotropicModuli`, `subsingleton_homotopyGroup_isotropicModuli`:
  Proposition 5.2 identifying `𝒜^{iso} / 𝒢^{iso}` as a smooth `1`-manifold diffeomorphic to `ℝ`.
* `uniqueContinuousHomogeneousSU2ModuliOfNeOne`, `uniqueContinuousHomogeneousSU2ModuliIsotropic`,
  `uniqueHomogeneousSU2ModuliIsotropic`, `subsingleton_continuousHomogeneousSU2Moduli_isotropic`,
  `subsingleton_homogeneousSU2Moduli_isotropic`, `continuousHomogeneousSU2ModuliHomeomorphUnit`:
  Proposition 5.3 showing that the moduli space `ℳ^{iso}` of homogeneous `SU(2)` connections is a
  singleton.

## Source correspondence

`arXiv:2507.06104v1`, Section 5 (`paper.tex`, lines 475–508):
Lemma 5.1, Proposition 5.2, and Proposition 5.3.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_06104

open Bundle Function Matrix MulOpposite Real Set Topology TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Concrete Isotropic Homogeneous Space `SO(3) ⋉ ℝ³` and Lemma 5.1 (`𝒢^{iso} ≅ 1`) -/

section IsotropicHomogeneousSpace

/-- Rotation of a Euclidean `3`-vector by `O ∈ SO(3)`. -/
def isotropicMulVec (O : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((O : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ WithLp.ofLp v)

@[simp] theorem isotropicMulVec_one (v : EuclideanSpace ℝ (Fin 3)) :
    isotropicMulVec 1 v = v := by simp [isotropicMulVec]
@[simp] theorem isotropicMulVec_mul (O₁ O₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    isotropicMulVec (O₁ * O₂) v = isotropicMulVec O₁ (isotropicMulVec O₂ v) := by
  simp [isotropicMulVec, Matrix.mulVec_mulVec]
@[simp] theorem isotropicMulVec_add (O : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    isotropicMulVec O (u + v) = isotropicMulVec O u + isotropicMulVec O v := by
  simp [isotropicMulVec, Matrix.mulVec_add]
@[simp] theorem isotropicMulVec_neg (O : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    isotropicMulVec O (-v) = -isotropicMulVec O v := by
  simp [isotropicMulVec, Matrix.mulVec_neg]
@[simp] theorem isotropicMulVec_sub (O : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    isotropicMulVec O (u - v) = isotropicMulVec O u - isotropicMulVec O v := by
  simp [isotropicMulVec, Matrix.mulVec_sub]
@[simp] theorem isotropicMulVec_zero (O : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    isotropicMulVec O 0 = 0 := by simp [isotropicMulVec]
@[simp] theorem isotropicMulVec_smul (O : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    isotropicMulVec O (c • v) = c • isotropicMulVec O v := by
  simp [isotropicMulVec, Matrix.mulVec_smul]

/-- Continuous linear map corresponding to `isotropicMulVec O`. -/
def isotropicMulVecCLM (O : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := isotropicMulVec O
  map_add' := isotropicMulVec_add O
  map_smul' := isotropicMulVec_smul O
  cont := (PiLp.continuous_toLp 2 _).comp
    ((Matrix.mulVecLin O.1).continuous_of_finiteDimensional.comp (PiLp.continuous_ofLp 2 _))

@[simp] theorem isotropicMulVecCLM_apply (O : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    isotropicMulVecCLM O v = isotropicMulVec O v := by rfl

/-- Smoothness of `(O, v) ↦ isotropicMulVec O v` on `SO(3) × ℝ³`. -/
theorem contMDiff_isotropicMulVec :
    ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓡 3) ω
      (fun p : Matrix.specialOrthogonalGroup (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) ↦
        isotropicMulVec p.1 p.2) :=
  Matrix.specialOrthogonalGroup.contMDiff_mulVec_euclideanSpace

/-- Concrete `3`-dimensional Euclidean group `SO(3) ⋉ ℝ³` acting transitively on `ℝ³` with
stabilizer `SO(3)`. -/
@[ext]
structure IsotropicEuclideanGroup where
  /-- Rotation parameter in `SO(3)`. -/
  rot : Matrix.specialOrthogonalGroup (Fin 3) ℝ
  /-- Translation vector in `ℝ³`. -/
  trans : EuclideanSpace ℝ (Fin 3)

namespace IsotropicEuclideanGroup

/-- Underlying pair `(g.rot, g.trans)`. -/
def toProd (g : IsotropicEuclideanGroup) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) :=
  (g.rot, g.trans)

instance instTopologicalSpace : TopologicalSpace IsotropicEuclideanGroup :=
  TopologicalSpace.induced toProd inferInstance

/-- Canonical homeomorphism `IsotropicEuclideanGroup ≃ₜ SO(3) × ℝ³`. -/
def homeomorphProd :
    IsotropicEuclideanGroup ≃ₜ
      Matrix.specialOrthogonalGroup (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) where
  toFun g := (g.rot, g.trans)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (continuous_fst.prodMk continuous_snd)

@[simp] theorem homeomorphProd_apply (g : IsotropicEuclideanGroup) :
    homeomorphProd g = (g.rot, g.trans) := by rfl
@[simp] theorem homeomorphProd_symm_apply
    (p : Matrix.specialOrthogonalGroup (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3)) :
    homeomorphProd.symm p = ⟨p.1, p.2⟩ := by rfl

instance instChartedSpace :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
      IsotropicEuclideanGroup :=
  homeomorphProd.pullbackChartedSpace

instance instIsManifold : IsManifold ((𝓡 3).prod (𝓡 3)) ∞ IsotropicEuclideanGroup :=
  homeomorphProd.pullback_isManifold ((𝓡 3).prod (𝓡 3)) ∞

/-- Canonical `C^∞` diffeomorphism `IsotropicEuclideanGroup ≃ₘ^∞ SO(3) × ℝ³`. -/
def diffeomorphProd :
    IsotropicEuclideanGroup ≃ₘ^∞⟮(𝓡 3).prod (𝓡 3), (𝓡 3).prod (𝓡 3)⟯
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3)) :=
  homeomorphProd.pullbackDiffeomorph ((𝓡 3).prod (𝓡 3)) ∞

@[simp] theorem diffeomorphProd_apply (g : IsotropicEuclideanGroup) :
    diffeomorphProd g = (g.rot, g.trans) := by
  rw [diffeomorphProd, Homeomorph.coe_pullbackDiffeomorph]; rfl
@[simp] theorem diffeomorphProd_symm_apply
    (p : Matrix.specialOrthogonalGroup (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3)) :
    diffeomorphProd.symm p = ⟨p.1, p.2⟩ := by
  rw [diffeomorphProd, Homeomorph.coe_pullbackDiffeomorph_symm]; rfl

instance instGroup : Group IsotropicEuclideanGroup where
  one := ⟨1, 0⟩
  mul g₁ g₂ := ⟨g₁.rot * g₂.rot, g₁.trans + isotropicMulVec g₁.rot g₂.trans⟩
  inv g := ⟨g.rot⁻¹, -isotropicMulVec g.rot⁻¹ g.trans⟩
  one_mul g := IsotropicEuclideanGroup.ext (one_mul g.rot) (by
    change 0 + isotropicMulVec 1 g.trans = g.trans; simp)
  mul_one g := IsotropicEuclideanGroup.ext (mul_one g.rot) (by
    change g.trans + isotropicMulVec g.rot 0 = g.trans; simp)
  mul_assoc g₁ g₂ g₃ := IsotropicEuclideanGroup.ext (mul_assoc _ _ _) (by
    change (g₁.trans + isotropicMulVec g₁.rot g₂.trans) +
        isotropicMulVec (g₁.rot * g₂.rot) g₃.trans =
      g₁.trans + isotropicMulVec g₁.rot (g₂.trans + isotropicMulVec g₂.rot g₃.trans)
    simp [add_assoc])
  inv_mul_cancel g := IsotropicEuclideanGroup.ext (inv_mul_cancel g.rot) (by
    change -isotropicMulVec g.rot⁻¹ g.trans + isotropicMulVec g.rot⁻¹ g.trans = 0; simp)

@[simp] theorem one_rot : (1 : IsotropicEuclideanGroup).rot = 1 := by rfl
@[simp] theorem one_trans : (1 : IsotropicEuclideanGroup).trans = 0 := by rfl
@[simp] theorem mul_rot (g₁ g₂ : IsotropicEuclideanGroup) :
    (g₁ * g₂).rot = g₁.rot * g₂.rot := by rfl
@[simp] theorem mul_trans (g₁ g₂ : IsotropicEuclideanGroup) :
    (g₁ * g₂).trans = g₁.trans + isotropicMulVec g₁.rot g₂.trans := by rfl
@[simp] theorem inv_rot (g : IsotropicEuclideanGroup) : g⁻¹.rot = g.rot⁻¹ := by rfl
@[simp] theorem inv_trans (g : IsotropicEuclideanGroup) :
    g⁻¹.trans = -isotropicMulVec g.rot⁻¹ g.trans := by rfl

private lemma contMDiff_prodMul :
    ContMDiff (((𝓡 3).prod (𝓡 3)).prod ((𝓡 3).prod (𝓡 3))) ((𝓡 3).prod (𝓡 3)) ∞
      (fun p : (SO3 × E3) × (SO3 × E3) ↦
        (p.1.1 * p.2.1, p.1.2 + isotropicMulVec p.1.1 p.2.2)) := by
  have hr₁ : ContMDiff (((𝓡 3).prod (𝓡 3)).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) ∞
      (fun p : (SO3 × E3) × (SO3 × E3) ↦ p.1.1) := contMDiff_fst.comp contMDiff_fst
  have hr₂ : ContMDiff (((𝓡 3).prod (𝓡 3)).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) ∞
      (fun p : (SO3 × E3) × (SO3 × E3) ↦ p.2.1) := contMDiff_fst.comp contMDiff_snd
  have ht₁ : ContMDiff (((𝓡 3).prod (𝓡 3)).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) ∞
      (fun p : (SO3 × E3) × (SO3 × E3) ↦ p.1.2) := contMDiff_snd.comp contMDiff_fst
  have ht₂ : ContMDiff (((𝓡 3).prod (𝓡 3)).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) ∞
      (fun p : (SO3 × E3) × (SO3 × E3) ↦ p.2.2) := contMDiff_snd.comp contMDiff_snd
  have hrot :=
    ((contMDiff_mul (I := 𝓡 3) (n := ω) (G := SO3)).of_le le_top).comp (hr₁.prodMk hr₂)
  have hvec := (contMDiff_isotropicMulVec.of_le le_top).comp (hr₁.prodMk ht₂)
  exact hrot.prodMk (ht₁.add hvec)

private lemma contMDiff_prodInv :
    ContMDiff ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      (fun p : SO3 × E3 ↦ (p.1⁻¹, -isotropicMulVec p.1⁻¹ p.2)) := by
  have hrot : ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ (fun p : SO3 × E3 ↦ p.1⁻¹) :=
    ((contMDiff_inv (I := 𝓡 3) ω (G := SO3)).of_le le_top).comp
      (contMDiff_fst (I := 𝓡 3) (J := 𝓡 3) (n := ∞))
  have hp : ContMDiff ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      (fun p : SO3 × E3 ↦ (p.1⁻¹, p.2)) :=
    hrot.prodMk (contMDiff_snd (I := 𝓡 3) (J := 𝓡 3) (n := ∞))
  have hneg : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun v : E3 ↦ -v) :=
    (-ContinuousLinearMap.id ℝ E3).contDiff.contMDiff
  exact hrot.prodMk (hneg.comp ((contMDiff_isotropicMulVec.of_le le_top).comp hp))

instance instLieGroup : LieGroup ((𝓡 3).prod (𝓡 3)) ∞ IsotropicEuclideanGroup where
  contMDiff_mul := by
    have hp := (diffeomorphProd.contMDiff.comp
      (contMDiff_fst (I := (𝓡 3).prod (𝓡 3)) (J := (𝓡 3).prod (𝓡 3)) (n := ∞))).prodMk
      (diffeomorphProd.contMDiff.comp
        (contMDiff_snd (I := (𝓡 3).prod (𝓡 3)) (J := (𝓡 3).prod (𝓡 3)) (n := ∞)))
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
    MulAction IsotropicEuclideanGroup (EuclideanSpace ℝ (Fin 3)) where
  smul g x := isotropicMulVec g.rot x + g.trans
  one_smul x := by change isotropicMulVec 1 x + 0 = x; simp
  mul_smul g₁ g₂ x := by
    change isotropicMulVec (g₁.rot * g₂.rot) x + (g₁.trans + isotropicMulVec g₁.rot g₂.trans) =
      isotropicMulVec g₁.rot (isotropicMulVec g₂.rot x + g₂.trans) + g₁.trans
    rw [isotropicMulVec_mul, isotropicMulVec_add]; abel

@[simp] theorem smul_def (g : IsotropicEuclideanGroup) (x : EuclideanSpace ℝ (Fin 3)) :
    g • x = isotropicMulVec g.rot x + g.trans := by rfl

instance instIsPretransitive :
    MulAction.IsPretransitive IsotropicEuclideanGroup (EuclideanSpace ℝ (Fin 3)) where
  exists_smul_eq x y := ⟨⟨1, y - x⟩, by simp⟩

end IsotropicEuclideanGroup

theorem mem_stabilizer_isotropicEuclideanGroup_iff (g : IsotropicEuclideanGroup) :
    g ∈ MulAction.stabilizer IsotropicEuclideanGroup (0 : EuclideanSpace ℝ (Fin 3)) ↔
      g.trans = 0 := by
  simp [MulAction.mem_stabilizer_iff]

/-- Continuous group isomorphism from the isotropic stabilizer at `0` onto `SO(3)`. -/
def isotropicStabilizerMulEquivSO3 :
    MulAction.stabilizer IsotropicEuclideanGroup (0 : EuclideanSpace ℝ (Fin 3)) ≃ₜ*
      Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun h := h.1.rot
  invFun O := ⟨⟨O, 0⟩, (mem_stabilizer_isotropicEuclideanGroup_iff ⟨O, 0⟩).mpr rfl⟩
  left_inv h := Subtype.ext (IsotropicEuclideanGroup.ext rfl
    ((mem_stabilizer_isotropicEuclideanGroup_iff h.1).mp h.2).symm)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_fst.comp IsotropicEuclideanGroup.homeomorphProd.continuous).comp
    continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk
    (IsotropicEuclideanGroup.homeomorphProd.symm.continuous.comp
      (continuous_id.prodMk continuous_const)) _

@[simp] theorem isotropicStabilizerMulEquivSO3_apply
    (h : MulAction.stabilizer IsotropicEuclideanGroup (0 : EuclideanSpace ℝ (Fin 3))) :
    isotropicStabilizerMulEquivSO3 h = h.1.rot := by rfl

@[simp] theorem isotropicStabilizerMulEquivSO3_symm_apply
    (O : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (isotropicStabilizerMulEquivSO3.symm O : IsotropicEuclideanGroup) = ⟨O, 0⟩ := by rfl

private lemma mfderiv_iso_diffeomorphProd_one :
    mfderiv ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3))
        IsotropicEuclideanGroup.diffeomorphProd 1 =
      ContinuousLinearMap.id ℝ (E3 × E3) := by
  let I := (𝓡 3).prod (𝓡 3)
  let e := IsotropicEuclideanGroup.homeomorphProd
  let d := IsotropicEuclideanGroup.diffeomorphProd
  have h1 : extChartAt I (1 : IsotropicEuclideanGroup) (1 : IsotropicEuclideanGroup) =
      extChartAt I (e (1 : IsotropicEuclideanGroup)) (e (1 : IsotropicEuclideanGroup)) := by
    rw [Homeomorph.pullbackChartedSpace_extChartAt]; rfl
  have hsrc : (extChartAt I (e (1 : IsotropicEuclideanGroup))).target ∈
      nhdsWithin (extChartAt I (e (1 : IsotropicEuclideanGroup))
        (e (1 : IsotropicEuclideanGroup))) (Set.range I) :=
    nhdsWithin_le_nhds ((isOpen_extChartAt_target (I := I) _).mem_nhds
      (mem_extChartAt_target (I := I) _))
  have hev : writtenInExtChartAt I I (1 : IsotropicEuclideanGroup) d =ᶠ[
      nhdsWithin (extChartAt I (1 : IsotropicEuclideanGroup) (1 : IsotropicEuclideanGroup))
        (Set.range I)] id := by
    rw [h1]; filter_upwards [hsrc] with y hy
    have hsymm : (extChartAt I (1 : IsotropicEuclideanGroup)).symm y =
        e.symm ((extChartAt I (e (1 : IsotropicEuclideanGroup))).symm y) := by
      rw [Homeomorph.pullbackChartedSpace_extChartAt]; rfl
    have he1 : (IsotropicEuclideanGroup.rot 1, IsotropicEuclideanGroup.trans 1) =
        e (1 : IsotropicEuclideanGroup) := rfl
    rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply,
      IsotropicEuclideanGroup.diffeomorphProd_apply, he1, hsymm,
      show d (e.symm ((extChartAt I (e (1 : IsotropicEuclideanGroup))).symm y)) =
        e (e.symm ((extChartAt I (e (1 : IsotropicEuclideanGroup))).symm y)) from by simp [d, e],
      e.apply_symm_apply, (extChartAt I (e (1 : IsotropicEuclideanGroup))).right_inv hy]; rfl
  have hfd : HasFDerivWithinAt (writtenInExtChartAt I I (1 : IsotropicEuclideanGroup) d)
      (ContinuousLinearMap.id ℝ (E3 × E3)) (Set.range I)
      (extChartAt I (1 : IsotropicEuclideanGroup) (1 : IsotropicEuclideanGroup)) :=
    (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq hev (by
      rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply,
        (extChartAt I (1 : IsotropicEuclideanGroup)).left_inv
          (mem_extChartAt_source (I := I) (1 : IsotropicEuclideanGroup)),
        IsotropicEuclideanGroup.diffeomorphProd_apply, h1]; rfl)
  have hcast : ((tangentSpaceCastModel I (d 1)).toContinuousLinearMap ∘L
      (ContinuousLinearMap.id ℝ (E3 × E3) :
        TangentSpace I (1 : IsotropicEuclideanGroup) →L[ℝ] TangentSpace I (d 1)) ∘L
      (tangentSpaceCastModel I (1 : IsotropicEuclideanGroup)).symm.toContinuousLinearMap) =
      ContinuousLinearMap.id ℝ (E3 × E3) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  exact HasMFDerivAt.mfderiv ⟨d.continuous.continuousAt, hcast.symm ▸ hfd⟩

private lemma mfderiv_iso_trans_one :
    mfderiv ((𝓡 3).prod (𝓡 3)) (𝓡 3) (fun g : IsotropicEuclideanGroup ↦ g.trans) 1 =
      ContinuousLinearMap.snd ℝ E3 E3 := by
  let d := IsotropicEuclideanGroup.diffeomorphProd
  have hcomp : (fun g : IsotropicEuclideanGroup ↦ g.trans) = Prod.snd ∘ d :=
    funext fun g ↦ by simp [d]
  rw [hcomp, mfderiv_comp (1 : IsotropicEuclideanGroup)
    ((contMDiff_snd (I := 𝓡 3) (J := 𝓡 3) (n := ∞)).mdifferentiable (by simp) (d 1))
    (d.contMDiff.mdifferentiable (by simp) 1)]
  apply ContinuousLinearMap.ext; intro v
  have hd_v : mfderiv ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) d 1 v =
      (v : TangentSpace ((𝓡 3).prod (𝓡 3)) (d 1)) :=
    congrArg (fun L : E3 × E3 →L[ℝ] E3 × E3 ↦ L v) mfderiv_iso_diffeomorphProd_one
  change (mfderiv ((𝓡 3).prod (𝓡 3)) (𝓡 3) Prod.snd (d 1))
      (mfderiv ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) d 1 v) = v.2
  rw [hd_v, mfderiv_snd]; rfl

private lemma mfderiv_iso_inr_zero :
    mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 3))
        (fun v : E3 ↦ (⟨1, v⟩ : IsotropicEuclideanGroup)) 0 =
      ContinuousLinearMap.inr ℝ E3 E3 := by
  let I := (𝓡 3).prod (𝓡 3)
  let d := IsotropicEuclideanGroup.diffeomorphProd
  have hcomp : (fun v : E3 ↦ (⟨1, v⟩ : IsotropicEuclideanGroup)) =
      d.symm ∘ (fun v ↦ ((1 : SO3), v)) := funext fun v ↦ by simp [d]
  have hsymm_diff : MDifferentiableAt I I d.symm ((1 : SO3), (0 : E3)) :=
    d.symm.contMDiff.mdifferentiable (by simp) _
  have hinv_deriv : ∀ w : E3 × E3, mfderiv I I d.symm ((1 : SO3), (0 : E3)) w = w := fun w ↦ by
    have hcomp1 := mfderiv_comp (1 : IsotropicEuclideanGroup)
      (by simpa [d] using hsymm_diff) (d.contMDiff.mdifferentiable (by simp) 1)
    have hid : mfderiv I I (d.symm ∘ d) (1 : IsotropicEuclideanGroup) =
        ContinuousLinearMap.id ℝ (TangentSpace I (1 : IsotropicEuclideanGroup)) := by
      rw [show (d.symm ∘ d) = id from funext fun g ↦ d.left_inv g, mfderiv_id]
    have h1 := congrArg (fun L : TangentSpace I (1 : IsotropicEuclideanGroup) →L[ℝ]
        TangentSpace I (1 : IsotropicEuclideanGroup) ↦ L w) (hid.symm.trans hcomp1)
    have hd_w : mfderiv I I d 1 w = (w : TangentSpace I (d 1)) :=
      congrArg (fun L : E3 × E3 →L[ℝ] E3 × E3 ↦ L w) mfderiv_iso_diffeomorphProd_one
    change w = mfderiv I I d.symm (d 1) (mfderiv I I d 1 w) at h1
    rw [hd_w, show d 1 = ((1 : SO3), (0 : E3)) from by simp [d]] at h1
    exact h1.symm
  have hp_has : HasMFDerivAt (𝓡 3) I (fun v : E3 ↦ ((1 : SO3), v)) 0
      ((0 : TangentSpace (𝓡 3) (0 : E3) →L[ℝ] TangentSpace (𝓡 3) (1 : SO3)).prod
        (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) (0 : E3)))) :=
    (hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓡 3) (1 : SO3) (0 : E3)).prodMk
      (hasMFDerivAt_id (I := 𝓡 3) (0 : E3))
  rw [hcomp, mfderiv_comp (0 : E3) hsymm_diff hp_has.mdifferentiableAt]
  apply ContinuousLinearMap.ext; intro v; rw [ContinuousLinearMap.comp_apply]
  have hm := hinv_deriv (mfderiv (𝓡 3) I (fun v ↦ ((1 : SO3), v)) 0 v)
  rw [hp_has.mfderiv] at hm ⊢
  exact hm

private abbrev isoLieFst : GroupLieAlgebra ((𝓡 3).prod (𝓡 3)) IsotropicEuclideanGroup →ₗ[ℝ] E3 :=
  LinearMap.fst ℝ E3 E3

private abbrev isoLieSnd : GroupLieAlgebra ((𝓡 3).prod (𝓡 3)) IsotropicEuclideanGroup →ₗ[ℝ] E3 :=
  LinearMap.snd ℝ E3 E3

/-- Concrete reductive decomposition `GroupLieAlgebra = h ⊕ m` for `IsotropicEuclideanGroup`
acting on `EuclideanSpace ℝ (Fin 3)` centered at `0`. -/
def isotropicReductive :
    ReductiveHomogeneousSpace ((𝓡 3).prod (𝓡 3)) (𝓡 3)
      IsotropicEuclideanGroup (EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3)) where
  trans := IsotropicEuclideanGroup.instIsPretransitive
  𝔥 := LinearMap.ker isoLieSnd
  𝔪 := LinearMap.ker isoLieFst
  isCompl := by
    rw [isCompl_iff]
    refine ⟨disjoint_iff_inf_le.mpr fun v ⟨hx₁, hx₂⟩ ↦ ?_,
        codisjoint_iff_le_sup.mpr fun v _ ↦ ?_⟩
    · rcases v with ⟨x₁, x₂⟩
      change x₂ = 0 at hx₁; change x₁ = 0 at hx₂; subst hx₁; subst hx₂; rfl
    · rcases v with ⟨x₁, x₂⟩
      let u₁ : GroupLieAlgebra ((𝓡 3).prod (𝓡 3)) IsotropicEuclideanGroup := (x₁, 0)
      let u₂ : GroupLieAlgebra ((𝓡 3).prod (𝓡 3)) IsotropicEuclideanGroup := (0, x₂)
      exact Submodule.mem_sup.mpr ⟨u₁, rfl, u₂, rfl, Prod.ext (add_zero x₁) (zero_add x₂)⟩
  le_ker_orbit := by
    rintro v hv
    rcases v with ⟨x₁, x₂⟩
    change x₂ = 0 at hv; subst hv
    change mfderiv ((𝓡 3).prod (𝓡 3)) (𝓡 3)
      (fun g : IsotropicEuclideanGroup ↦ g • (0 : E3)) 1 (x₁, 0) = 0
    rw [show (fun g : IsotropicEuclideanGroup ↦ g • (0 : E3)) = fun g ↦ g.trans from
      funext fun g ↦ by simp, mfderiv_iso_trans_one]; rfl
  orbitEquiv :=
    { toFun := fun v ↦ v.1.2
      invFun := fun w ↦ ⟨((0 : E3), (w : E3)), rfl⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with ⟨x₁, x₂⟩
        change x₁ = 0 at hv; subst hv; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  orbitEquiv_apply := fun v ↦ by
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show (fun g : IsotropicEuclideanGroup ↦ g • (0 : E3)) = fun g ↦ g.trans from
      funext fun g ↦ by simp, mfderiv_iso_trans_one]; rfl
  ad_mem_m := fun h v hv ↦ by
    change v.1 = 0 at hv
    change (TauCeti.Lie.adjointContinuousLinearMap (I := (𝓡 3).prod (𝓡 3)) h.1 v).1 = 0
    let I := (𝓡 3).prod (𝓡 3)
    let fstMap : IsotropicEuclideanGroup → SO3 := Prod.fst ∘ IsotropicEuclideanGroup.diffeomorphProd
    let φ : SO3 → SO3 := TauCeti.Lie.conjDiffeomorph (I := 𝓡 3) (n := 1) h.1.rot
    have hrot_conj : fstMap ∘ TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) h.1 = φ ∘ fstMap :=
      funext fun g ↦ by simp [fstMap, φ, TauCeti.Lie.conjDiffeomorph_apply, mul_assoc]
    have hfst : ContMDiff I (𝓡 3) ∞ fstMap :=
      (contMDiff_fst (n := ∞)).comp IsotropicEuclideanGroup.diffeomorphProd.contMDiff
    have h1 := mfderiv_comp_apply_of_eq (1 : IsotropicEuclideanGroup)
      (hfst.mdifferentiable (by simp) 1)
      ((TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) h.1).contMDiff.mdifferentiable
        one_ne_zero 1)
      (by simp [TauCeti.Lie.conjDiffeomorph_apply]) v
    have h2 := mfderiv_comp_apply_of_eq (1 : IsotropicEuclideanGroup)
      ((TauCeti.Lie.conjDiffeomorph (I := 𝓡 3) (n := 1) h.1.rot).contMDiff.mdifferentiable
        one_ne_zero 1)
      (hfst.mdifferentiable (by simp) 1) (by simp [fstMap]) v
    have hc := congrArg (fun f : IsotropicEuclideanGroup → SO3 ↦
      (mfderiv I (𝓡 3) f 1 v : E3)) hrot_conj
    rw [h1, h2, ← TauCeti.Lie.adjointContinuousLinearMap_apply] at hc
    have hderiv_fst (u : GroupLieAlgebra I IsotropicEuclideanGroup) :
        (mfderiv I (𝓡 3) fstMap 1 u : E3) = u.1 := by
      have hd_u : mfderiv I I IsotropicEuclideanGroup.diffeomorphProd 1 u =
          (u : TangentSpace I (IsotropicEuclideanGroup.diffeomorphProd 1)) :=
        congrArg (fun L : E3 × E3 →L[ℝ] E3 × E3 ↦ L u) mfderiv_iso_diffeomorphProd_one
      dsimp only [fstMap]
      rw [mfderiv_comp 1 ((contMDiff_fst (n := ∞)).mdifferentiable (by simp) _)
          (IsotropicEuclideanGroup.diffeomorphProd.contMDiff.mdifferentiable (by simp) 1),
        ContinuousLinearMap.comp_apply, hd_u, mfderiv_fst]
      rfl
    let u₁ : TangentSpace (𝓡 3) (1 : SO3) := (mfderiv I (𝓡 3) fstMap 1 v : E3)
    have hu₁ : u₁ = 0 := (hderiv_fst v).trans hv
    have hrhs : (mfderiv (𝓡 3) (𝓡 3) (TauCeti.Lie.conjDiffeomorph (I := 𝓡 3) (n := 1) h.1.rot) 1
        u₁ : E3) = 0 := by
      rw [hu₁, map_zero]
    exact (hderiv_fst _).symm.trans (hc.trans hrhs)
  exists_local_section := fun x ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun y ↦ ⟨1, y⟩, by
    rw [show (fun y : E3 ↦ (⟨1, y⟩ : IsotropicEuclideanGroup)) =
        IsotropicEuclideanGroup.diffeomorphProd.symm ∘ (fun y ↦ ((1 : SO3), y)) from
      funext fun y ↦ by simp]
    exact (IsotropicEuclideanGroup.diffeomorphProd.symm.contMDiff.comp
      ((contMDiff_const (c := (1 : SO3))).prodMk contMDiff_id)).contMDiffOn, fun y _ ↦ by simp⟩

/-- Identification `isotropicReductive.𝔪 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)`. -/
def isotropicComplementEquiv : isotropicReductive.𝔪 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  isotropicReductive.orbitEquiv

@[simp] theorem isotropicComplementEquiv_apply (v : isotropicReductive.𝔪) :
    isotropicComplementEquiv v = v.1.2 := by rfl
@[simp] theorem isotropicComplementEquiv_symm_apply (w : EuclideanSpace ℝ (Fin 3)) :
    (isotropicComplementEquiv.symm w).1 = (0, w) := by rfl

/-- On `isotropicReductive.𝔪`, `Ad_h` acts on `ℝ³` as rotation `isotropicMulVec h.1.rot`. -/
theorem isotropicComplementEquiv_adjoint
    (h : MulAction.stabilizer IsotropicEuclideanGroup (0 : EuclideanSpace ℝ (Fin 3)))
    (v : isotropicReductive.𝔪) :
    isotropicComplementEquiv
        ⟨TauCeti.Lie.adjointContinuousLinearMap (I := (𝓡 3).prod (𝓡 3)) h.1 v.1,
          isotropicReductive.ad_mem_m h v.1 v.2⟩ =
      isotropicMulVec h.1.rot (isotropicComplementEquiv v) := by
  let I := (𝓡 3).prod (𝓡 3)
  let z₀ : E3 := 0
  let ι : E3 → IsotropicEuclideanGroup := fun u ↦ ⟨1, u⟩
  have htr : h.1.trans = 0 := (mem_stabilizer_isotropicEuclideanGroup_iff h.1).mp h.2
  have hconj_eq : TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) h.1 ∘ ι =
      ι ∘ isotropicMulVecCLM h.1.rot := funext fun u ↦ by
    ext <;> simp [ι, TauCeti.Lie.conjDiffeomorph_apply, htr]
  have hι : MDifferentiableAt (𝓡 3) I ι z₀ :=
    ((IsotropicEuclideanGroup.diffeomorphProd.symm.contMDiff.comp
      ((contMDiff_const (c := (1 : SO3))).prodMk contMDiff_id)).congr
      fun u ↦ by simp [ι]).mdifferentiable (by simp) z₀
  have hcd := (TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) h.1).contMDiff.mdifferentiable
    one_ne_zero 1
  have hclm : MDifferentiableAt (𝓡 3) (𝓡 3) (isotropicMulVecCLM h.1.rot) z₀ :=
    ((isotropicMulVecCLM h.1.rot).contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) z₀
  let w : E3 := isotropicComplementEquiv v
  let wT : TangentSpace (𝓡 3) z₀ := w
  have h1 := mfderiv_comp_apply_of_eq z₀ hcd hι rfl wT
  have h2 := mfderiv_comp_apply_of_eq z₀ hι hclm (map_zero _) wT
  have hc := congrArg (fun f : E3 → IsotropicEuclideanGroup ↦
    (mfderiv (𝓡 3) I f z₀ wT : E3 × E3)) hconj_eq
  rw [h1, h2] at hc
  have hinr : ∀ u : E3, (mfderiv (𝓡 3) I ι 0 u : E3 × E3) = (0, u) := fun u ↦
    congrArg (fun L : E3 →L[ℝ] E3 × E3 ↦ L u) mfderiv_iso_inr_zero
  let u₀ : GroupLieAlgebra I IsotropicEuclideanGroup := (0, w)
  have hL : (mfderiv I I (TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) h.1) 1
      (mfderiv (𝓡 3) I ι z₀ wT) : E3 × E3) =
      TauCeti.Lie.adjointContinuousLinearMap (I := I) h.1 u₀ := by
    rw [← TauCeti.Lie.adjointContinuousLinearMap_apply]
    exact congrArg (TauCeti.Lie.adjointContinuousLinearMap (I := I) h.1) (hinr w)
  have hclm_deriv : (mfderiv (𝓡 3) (𝓡 3) (isotropicMulVecCLM h.1.rot) z₀ wT : E3) =
      isotropicMulVec h.1.rot w := by
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]; rfl
  let wRot : E3 := (mfderiv (𝓡 3) (𝓡 3) (isotropicMulVecCLM h.1.rot) z₀ wT : E3)
  have hR_eq : (mfderiv (𝓡 3) I ι z₀ (mfderiv (𝓡 3) (𝓡 3) (isotropicMulVecCLM h.1.rot) z₀ wT) :
      E3 × E3) = mfderiv (𝓡 3) I ι 0 wRot := rfl
  have hR : (mfderiv (𝓡 3) I ι z₀ (mfderiv (𝓡 3) (𝓡 3) (isotropicMulVecCLM h.1.rot) z₀ wT) :
      E3 × E3) = (0, isotropicMulVec h.1.rot w) :=
    hR_eq.trans ((hinr wRot).trans (congrArg (Prod.mk 0) hclm_deriv))
  have hc' : (TauCeti.Lie.adjointContinuousLinearMap (I := I) h.1 u₀ : E3 × E3) =
      (0, isotropicMulVec h.1.rot w) :=
    hL.symm.trans (hc.trans hR)
  have hv_eq : u₀ = v.1 := Prod.ext v.2.symm rfl
  rw [hv_eq] at hc'
  exact congrArg Prod.snd hc'

private def isotropicFrameProdDiffeo (φ : ContinuousMonoidHom SO3 SO3)
    (g : IsotropicEuclideanGroup) :
    (E3 × SO3) ≃ₘ⟮(𝓡 3).prod (𝓡 3), (𝓡 3).prod (𝓡 3)⟯ (E3 × SO3) where
  toFun p := (g • p.1, φ g.rot * p.2)
  invFun p := (g⁻¹ • p.1, φ g.rot⁻¹ * p.2)
  left_inv p := Prod.ext
    (by change g⁻¹ • (g • p.1) = p.1; rw [← mul_smul, inv_mul_cancel, one_smul])
    (by dsimp only; rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul])
  right_inv p := Prod.ext
    (by change g • (g⁻¹ • p.1) = p.1; rw [← mul_smul, mul_inv_cancel, one_smul])
    (by dsimp only; rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul])
  contMDiff_toFun := ((contMDiff_isotropicMulVec.of_le le_top).comp
    (contMDiff_const.prodMk contMDiff_fst) |>.add contMDiff_const).prodMk
    (contMDiff_const.mul contMDiff_snd)
  contMDiff_invFun := ((contMDiff_isotropicMulVec.of_le le_top).comp
    (contMDiff_const.prodMk contMDiff_fst) |>.add contMDiff_const).prodMk
    (contMDiff_const.mul contMDiff_snd)

private def isotropicFrameLtildeOf (φ : ContinuousMonoidHom SO3 SO3)
    (g : IsotropicEuclideanGroup) :
    ManifoldTotalSpace SO3 (Bundle.Trivial E3 SO3) ≃ₘ⟮(𝓡 3).prod (𝓡 3), (𝓡 3).prod (𝓡 3)⟯
      ManifoldTotalSpace SO3 (Bundle.Trivial E3 SO3) :=
  let e := TauCeti.ManifoldTotalSpace.diffeomorphProd ∞ E3 SO3 (𝓡 3) (𝓡 3)
  (e.trans (isotropicFrameProdDiffeo φ g)).trans e.symm

private lemma isotropicFrameLtildeOf_apply (φ : ContinuousMonoidHom SO3 SO3)
    (g : IsotropicEuclideanGroup) (p : TotalSpace SO3 (Bundle.Trivial E3 SO3)) :
    isotropicFrameLtildeOf φ g (ManifoldTotalSpace.homeomorph SO3 (Bundle.Trivial E3 SO3) p) =
      ManifoldTotalSpace.homeomorph SO3 (Bundle.Trivial E3 SO3)
        ⟨g • p.proj, φ g.rot * p.2⟩ := by
  dsimp only [isotropicFrameLtildeOf, Diffeomorph.coe_trans, Function.comp_apply]
  rw [ManifoldTotalSpace.diffeomorphProd_apply, Homeomorph.symm_apply_apply,
    ManifoldTotalSpace.diffeomorphProd_symm_apply]
  rfl

private def isotropicFrameLtildeHom (φ : ContinuousMonoidHom SO3 SO3) :
    IsotropicEuclideanGroup →*
      (ManifoldTotalSpace SO3 (Bundle.Trivial E3 SO3) ≃ₘ⟮(𝓡 3).prod (𝓡 3), (𝓡 3).prod (𝓡 3)⟯
        ManifoldTotalSpace SO3 (Bundle.Trivial E3 SO3)) where
  toFun := isotropicFrameLtildeOf φ
  map_one' := by
    ext x
    obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph SO3 (Bundle.Trivial E3 SO3)).surjective x
    change isotropicFrameLtildeOf φ 1 (ManifoldTotalSpace.homeomorph SO3 _ p) =
      ManifoldTotalSpace.homeomorph SO3 _ p
    rw [isotropicFrameLtildeOf_apply, one_smul, IsotropicEuclideanGroup.one_rot, map_one, one_mul]
  map_mul' g₁ g₂ := by
    ext x
    obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph SO3 (Bundle.Trivial E3 SO3)).surjective x
    change isotropicFrameLtildeOf φ (g₁ * g₂) (ManifoldTotalSpace.homeomorph SO3 _ p) =
      isotropicFrameLtildeOf φ g₁
        (isotropicFrameLtildeOf φ g₂ (ManifoldTotalSpace.homeomorph SO3 _ p))
    rw [isotropicFrameLtildeOf_apply, isotropicFrameLtildeOf_apply, isotropicFrameLtildeOf_apply,
      mul_smul, IsotropicEuclideanGroup.mul_rot, map_mul, mul_assoc]

private lemma isotropicFrameLtildeOf_contMDiff (φ : ContinuousMonoidHom SO3 SO3)
    (hφ : ContMDiff (𝓡 3) (𝓡 3) ω φ) :
    ContMDiff (((𝓡 3).prod (𝓡 3)).prod ((𝓡 3).prod (𝓡 3))) ((𝓡 3).prod (𝓡 3)) ∞
      (fun q : IsotropicEuclideanGroup × ManifoldTotalSpace SO3 (Bundle.Trivial E3 SO3) ↦
        isotropicFrameLtildeOf φ q.1 q.2) := by
  let e := TauCeti.ManifoldTotalSpace.diffeomorphProd ∞ E3 SO3 (𝓡 3) (𝓡 3)
  have hg : ContMDiff (((𝓡 3).prod (𝓡 3)).prod ((𝓡 3).prod (𝓡 3))) ((𝓡 3).prod (𝓡 3)) ∞
      (fun q : IsotropicEuclideanGroup × ManifoldTotalSpace SO3 (Bundle.Trivial E3 SO3) ↦
        IsotropicEuclideanGroup.diffeomorphProd q.1) :=
    IsotropicEuclideanGroup.diffeomorphProd.contMDiff.comp contMDiff_fst
  have hx : ContMDiff (((𝓡 3).prod (𝓡 3)).prod ((𝓡 3).prod (𝓡 3))) ((𝓡 3).prod (𝓡 3)) ∞
      (fun q : IsotropicEuclideanGroup × ManifoldTotalSpace SO3 (Bundle.Trivial E3 SO3) ↦
        e q.2) :=
    e.contMDiff.comp contMDiff_snd
  have h1 := ((contMDiff_isotropicMulVec.of_le le_top).comp
    ((contMDiff_fst.comp hg).prodMk (contMDiff_fst.comp hx))).add (contMDiff_snd.comp hg)
  have h2 := ((hφ.of_le le_top).comp (contMDiff_fst.comp hg)).mul (contMDiff_snd.comp hx)
  refine (e.symm.contMDiff.comp (h1.prodMk h2)).congr fun q ↦ ?_
  dsimp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, isotropicFrameLtildeOf,
    isotropicFrameProdDiffeo, Diffeomorph.coe_trans]
  rw [IsotropicEuclideanGroup.diffeomorphProd_apply]
  rfl

private lemma isotropicFrameLtildeOf_proj (φ : ContinuousMonoidHom SO3 SO3)
    (g : IsotropicEuclideanGroup) (x : ManifoldTotalSpace SO3 (Bundle.Trivial E3 SO3)) :
    ((ManifoldTotalSpace.homeomorph SO3 (Bundle.Trivial E3 SO3)).symm
      (isotropicFrameLtildeOf φ g x)).proj =
      g • ((ManifoldTotalSpace.homeomorph SO3 (Bundle.Trivial E3 SO3)).symm x).proj := by
  obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph SO3 (Bundle.Trivial E3 SO3)).surjective x
  rw [isotropicFrameLtildeOf_apply, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

private lemma isotropicFrameLtildeOf_op_smul (φ : ContinuousMonoidHom SO3 SO3)
    (g : IsotropicEuclideanGroup) (k : SO3)
    (x : ManifoldTotalSpace SO3 (Bundle.Trivial E3 SO3)) :
    isotropicFrameLtildeOf φ g (op k • x) = op k • isotropicFrameLtildeOf φ g x := by
  obtain ⟨⟨b, k'⟩, rfl⟩ :=
    (ManifoldTotalSpace.homeomorph SO3 (Bundle.Trivial E3 SO3)).surjective x
  rw [ManifoldTotalSpace.smul_homeomorph (F := SO3) (E := Bundle.Trivial E3 SO3) (op k)
    (⟨b, k'⟩ : TotalSpace SO3 (Bundle.Trivial E3 SO3))]
  change isotropicFrameLtildeOf φ g (ManifoldTotalSpace.homeomorph SO3 _ ⟨b, op k • k'⟩) =
    op k • isotropicFrameLtildeOf φ g (ManifoldTotalSpace.homeomorph SO3 _ ⟨b, k'⟩)
  rw [isotropicFrameLtildeOf_apply, isotropicFrameLtildeOf_apply,
    ManifoldTotalSpace.smul_homeomorph (F := SO3) (E := Bundle.Trivial E3 SO3) (op k)
      (⟨g • b, φ g.rot * k'⟩ : TotalSpace SO3 (Bundle.Trivial E3 SO3))]
  congr 1
  exact TotalSpace.ext rfl (heq_of_eq (by simp [mul_assoc]))

/-- Equivariant lifted `IsotropicEuclideanGroup`-action on the trivial `SO(3)` frame bundle over
`ℝ³` corresponding to an isotropy homomorphism `φ : SO(3) →ₜ* SO(3)`. -/
def isotropicFrameActionOf
    (φ : ContinuousMonoidHom (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ))
    (hφ : ContMDiff (𝓡 3) (𝓡 3) ω φ) :
    EquivariantPrincipalAction ((𝓡 3).prod (𝓡 3)) (𝓡 3) (𝓡 3) IsotropicEuclideanGroup
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) where
  Ltilde := isotropicFrameLtildeHom φ
  contMDiff_Ltilde := isotropicFrameLtildeOf_contMDiff φ hφ
  proj_Ltilde := isotropicFrameLtildeOf_proj φ
  Ltilde_op_smul := isotropicFrameLtildeOf_op_smul φ

theorem isotropicFrameActionOf_isotropyHom
    (φ : ContinuousMonoidHom (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ))
    (hφ : ContMDiff (𝓡 3) (𝓡 3) ω φ)
    (h : MulAction.stabilizer IsotropicEuclideanGroup (0 : EuclideanSpace ℝ (Fin 3))) :
    (isotropicFrameActionOf φ hφ).isotropyHom (0 : EuclideanSpace ℝ (Fin 3))
        (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) h =
      φ (isotropicStabilizerMulEquivSO3 h) := by
  rw [EquivariantPrincipalAction.isotropyHom_eq_iff]
  change isotropicFrameLtildeOf φ h.1 (ManifoldTotalSpace.homeomorph SO3 _ ⟨0, (1 : SO3)⟩) =
    ManifoldTotalSpace.homeomorph SO3 _
      ⟨0, op (φ (isotropicStabilizerMulEquivSO3 h)) • (1 : SO3)⟩
  have htr : h.1.trans = 0 := (mem_stabilizer_isotropicEuclideanGroup_iff h.1).mp h.2
  rw [isotropicFrameLtildeOf_apply]; congr 1; simp [htr]

/-- Canonical isotropic equivariant action on the trivial `SO(3)` frame bundle over `ℝ³`. -/
def isotropicFrameAction :
    EquivariantPrincipalAction ((𝓡 3).prod (𝓡 3)) (𝓡 3) (𝓡 3) IsotropicEuclideanGroup
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :=
  isotropicFrameActionOf (ContinuousMonoidHom.id SO3) contMDiff_id

@[simp] theorem isotropicFrameAction_isotropyHom
    (h : MulAction.stabilizer IsotropicEuclideanGroup (0 : EuclideanSpace ℝ (Fin 3))) :
    isotropicFrameAction.isotropyHom (0 : EuclideanSpace ℝ (Fin 3))
        (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) h =
      isotropicStabilizerMulEquivSO3 h :=
  isotropicFrameActionOf_isotropyHom (ContinuousMonoidHom.id SO3) contMDiff_id h

theorem range_isotropicFrameAction_isotropyHom :
    Set.range (isotropicFrameAction.isotropyHom (0 : EuclideanSpace ℝ (Fin 3))
        (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun O ↦ ⟨isotropicStabilizerMulEquivSO3.symm O, by simp⟩

/-- Every nontrivial continuous endomorphism of `SO(3)` is bijective. -/
theorem bijective_of_continuousMonoidHom_so3_ne_one
    (lam : ContinuousMonoidHom (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) (hlam : lam ≠ 1) :
    Function.Bijective lam := by
  refine ⟨(MonoidHom.ker_eq_bot_iff lam.toMonoidHom).mp ?_, fun O ↦ ?_⟩
  · exact (isSimpleGroup_so3.eq_bot_or_eq_top_of_normal lam.toMonoidHom.ker).resolve_right
      fun htop ↦ hlam (by
        ext1 g
        exact lam.toMonoidHom.mem_ker.mp (htop.symm ▸ Subgroup.mem_top g))
  · obtain ⟨U, hU⟩ := exists_conj_eq_id_of_continuousMonoidHom_so3_ne_one lam hlam
    refine ⟨U⁻¹ * O * U, ?_⟩; rw [hU]; group

/-- Changing the reference frame `p₀` brings any nontrivial continuous isotropy homomorphism
`SO(3) →ₜ* SO(3)` to the identity. -/
theorem exists_basepoint_isotropyHom_eq
    (lam : ContinuousMonoidHom (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ))
    (hlam : lam ≠ 1) (hlam_sm : ContMDiff (𝓡 3) (𝓡 3) ω lam) :
    ∃ p₀ : Bundle.Trivial (EuclideanSpace ℝ (Fin 3))
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ) 0,
      ∀ h : MulAction.stabilizer IsotropicEuclideanGroup (0 : EuclideanSpace ℝ (Fin 3)),
        (isotropicFrameActionOf lam hlam_sm).isotropyHom (0 : EuclideanSpace ℝ (Fin 3)) p₀ h =
          isotropicStabilizerMulEquivSO3 h := by
  obtain ⟨U, hU⟩ := exists_conj_eq_id_of_continuousMonoidHom_so3_ne_one lam hlam
  refine ⟨U, fun h ↦ ?_⟩
  rw [EquivariantPrincipalAction.isotropyHom_eq_iff]
  have htr : h.1.trans = 0 := (mem_stabilizer_isotropicEuclideanGroup_iff h.1).mp h.2
  change isotropicFrameLtildeOf lam h.1 (ManifoldTotalSpace.homeomorph SO3 _ ⟨0, U⟩) =
    ManifoldTotalSpace.homeomorph SO3 _
      ⟨0, op (isotropicStabilizerMulEquivSO3 h) • U⟩
  rw [isotropicFrameLtildeOf_apply]
  congr 1
  refine TotalSpace.ext (show isotropicMulVec h.1.rot 0 + h.1.trans = 0 by simp [htr])
    (heq_of_eq ?_)
  change lam h.1.rot * U = U * h.1.rot
  rw [hU]; group

theorem centralizer_range_isotropic_eq :
    Subgroup.centralizer (Set.range (isotropicFrameAction.isotropyHom
        (0 : EuclideanSpace ℝ (Fin 3)) (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ))) = ⊥ := by
  rw [range_isotropicFrameAction_isotropyHom, Subgroup.centralizer_univ, center_so3_eq_bot]

/-- **Lemma 5.1**: The isotropic invariant gauge group `𝒢^{iso}` is isomorphic to `Unit`. -/
def isotropicInvariantGaugeMulEquivUnit : invariantGaugeGroup isotropicFrameAction ≃* Unit :=
  ((invariantGaugeGroupMulEquivCentralizer isotropicReductive isotropicFrameAction
    (1 : SO3)).trans (MulEquiv.subgroupCongr centralizer_range_isotropic_eq)).trans
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ 1
      left_inv := fun b ↦ Subtype.ext (Subgroup.mem_bot.mp b.2).symm
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

/-- **Lemma 5.1**: The isotropic invariant gauge group `𝒢^{iso}` has a single element. -/
theorem isotropicInvariantGauge_subsingleton :
    Subsingleton (invariantGaugeGroup isotropicFrameAction) :=
  isotropicInvariantGaugeMulEquivUnit.injective.subsingleton

end IsotropicHomogeneousSpace

/-! ### 2. Isotropic Moduli Spaces (Propositions 5.2 and 5.3) -/

section IsotropicModuliSpace

/-- Isotropic Wang subspace `{M ∈ M₃(ℝ) | ∀ O ∈ SO(3), O M = M O}` of `SO(3)`-commuting matrices.
-/
def isotropicWangSubmodule : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {M | ∀ O : Matrix.specialOrthogonalGroup (Fin 3) ℝ, Commute O.1 M}
  zero_mem' _ := Commute.zero_right _
  add_mem' h₁ h₂ O := (h₁ O).add_right (h₂ O)
  smul_mem' c _ hM O := (hM O).smul_right c

theorem isotropicWangSubmodule_def :
    isotropicWangSubmodule = {M : Matrix (Fin 3) (Fin 3) ℝ |
      ∀ O : Matrix.specialOrthogonalGroup (Fin 3) ℝ, Commute O.1 M} := by rfl

@[simp, grind =] theorem mem_isotropicWangSubmodule_iff {M : Matrix (Fin 3) (Fin 3) ℝ} :
    M ∈ isotropicWangSubmodule ↔
      ∀ O : Matrix.specialOrthogonalGroup (Fin 3) ℝ, Commute O.1 M := by rfl

/-- Explicit continuous linear equivalence `isotropicWangSubmodule ≃L[ℝ] ℝ` via scalar matrices
`c • 1`. -/
def isotropicWangCLE : isotropicWangSubmodule ≃L[ℝ] ℝ where
  toFun M := M.1 0 0
  invFun c := ⟨c • 1, fun O ↦ by simp [Commute, SemiconjBy]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv M := Subtype.ext <| by
    obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_specialOrthogonalGroup
      (IsUnit.isRegular (by norm_num : IsUnit (2 : ℝ))) M.1 (by decide) M.2
    have h00 : c = M.1 0 0 := by rw [← hc, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    rw [← hc, h00]; ext i j; simp [Matrix.scalar_apply, Matrix.diagonal, Matrix.one_apply]
  right_inv c := by simp
  continuous_toFun := continuous_subtype_val.matrix_elem 0 0
  continuous_invFun := Continuous.subtype_mk (continuous_id.smul continuous_const) _

@[simp] theorem isotropicWangCLE_apply (M : isotropicWangSubmodule) :
    isotropicWangCLE M = M.1 0 0 := by rfl

@[simp] theorem isotropicWangCLE_symm_coe (c : ℝ) :
    (isotropicWangCLE.symm c : Matrix (Fin 3) (Fin 3) ℝ) = c • 1 := by rfl

private def isoDomainEquivFin3 : isotropicReductive.𝔪 ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  isotropicComplementEquiv.trans (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv

private def isoLinearMapEquivMatrix :
    (isotropicReductive.𝔪 →ₗ[ℝ] GroupLieAlgebra (𝓡 3) SO3) ≃ₗ[ℝ] M3 where
  toFun Λ := LinearMap.toMatrix'
    (soThreeLieAlgebraEquiv.toLinearMap.comp (Λ.comp isoDomainEquivFin3.symm.toLinearMap))
  invFun M := soThreeLieAlgebraEquiv.symm.toLinearMap.comp
    ((Matrix.toLin' M).comp isoDomainEquivFin3.toLinearMap)
  left_inv Λ := LinearMap.ext fun v ↦ by
    change soThreeLieAlgebraEquiv.symm (Matrix.toLin' (LinearMap.toMatrix' _)
      (isoDomainEquivFin3 v)) = Λ v
    rw [Matrix.toLin'_toMatrix']; simp
  right_inv M := LinearMap.toMatrix'.symm.injective <| LinearMap.ext fun u ↦ by
    simp [LinearMap.toMatrix'_symm]
  map_add' Λ₁ Λ₂ := by rw [LinearMap.add_comp, LinearMap.comp_add, map_add]
  map_smul' c Λ := by rw [LinearMap.smul_comp, LinearMap.comp_smul, map_smul, RingHom.id_apply]

private lemma isoLinearMapEquivMatrix_mulVec
    (Λ : isotropicReductive.𝔪 →ₗ[ℝ] GroupLieAlgebra (𝓡 3) SO3) (v : isotropicReductive.𝔪) :
    isoLinearMapEquivMatrix Λ *ᵥ isoDomainEquivFin3 v = soThreeLieAlgebraEquiv (Λ v) := by
  dsimp only [isoLinearMapEquivMatrix]; simp

private lemma isoDomainEquivFin3_adjoint
    (h : MulAction.stabilizer IsotropicEuclideanGroup (0 : E3)) (v : isotropicReductive.𝔪) :
    isoDomainEquivFin3 ⟨TauCeti.Lie.adjointContinuousLinearMap (I := (𝓡 3).prod (𝓡 3)) h.1 v.1,
        isotropicReductive.ad_mem_m h v.1 v.2⟩ =
      (isotropicStabilizerMulEquivSO3 h).1 *ᵥ isoDomainEquivFin3 v := by
  change WithLp.ofLp (isotropicComplementEquiv _) = _
  rw [isotropicComplementEquiv_adjoint]; rfl

/-- Identification `wangSubmodule isotropicReductive isotropicFrameAction 1 ≃ₗ[ℝ]
isotropicWangSubmodule`. -/
def wangSubmoduleEquivIsotropicWang :
    wangSubmodule isotropicReductive isotropicFrameAction
      (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) ≃ₗ[ℝ] isotropicWangSubmodule :=
  let mem_iff (Λ : isotropicReductive.𝔪 →ₗ[ℝ] GroupLieAlgebra (𝓡 3) SO3) :
      Λ ∈ wangSubmodule isotropicReductive isotropicFrameAction (1 : SO3) ↔
        isoLinearMapEquivMatrix Λ ∈ isotropicWangSubmodule := by
    rw [mem_wangSubmodule_iff, isWangMap_iff, mem_isotropicWangSubmodule_iff]
    constructor
    · intro hΛ O
      apply Matrix.ext_iff_mulVec.mpr; intro u
      obtain ⟨v, rfl⟩ := isoDomainEquivFin3.surjective u
      let h := isotropicStabilizerMulEquivSO3.symm O
      have h1 := congrArg soThreeLieAlgebraEquiv (hΛ h v)
      rw [← isoLinearMapEquivMatrix_mulVec, isoDomainEquivFin3_adjoint,
        isotropicFrameAction_isotropyHom, soThreeLieAlgebraEquiv_adjoint,
        ← isoLinearMapEquivMatrix_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h1
      simpa [h] using h1.symm
    · intro hM h v
      apply soThreeLieAlgebraEquiv.injective
      rw [← isoLinearMapEquivMatrix_mulVec, isoDomainEquivFin3_adjoint,
        isotropicFrameAction_isotropyHom, soThreeLieAlgebraEquiv_adjoint,
        ← isoLinearMapEquivMatrix_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact congrArg (· *ᵥ isoDomainEquivFin3 v) (hM (isotropicStabilizerMulEquivSO3 h)).symm
  { toFun := fun Λ ↦ ⟨isoLinearMapEquivMatrix Λ.1, (mem_iff Λ.1).mp Λ.2⟩
    invFun := fun M ↦ ⟨isoLinearMapEquivMatrix.symm M.1, (mem_iff _).mpr (by simp [M.2])⟩
    left_inv := fun Λ ↦ Subtype.ext (isoLinearMapEquivMatrix.symm_apply_apply Λ.1)
    right_inv := fun M ↦ Subtype.ext (isoLinearMapEquivMatrix.apply_symm_apply M.1)
    map_add' := fun Λ₁ Λ₂ ↦ Subtype.ext (map_add isoLinearMapEquivMatrix Λ₁.1 Λ₂.1)
    map_smul' := fun c Λ ↦ Subtype.ext (map_smul isoLinearMapEquivMatrix c Λ.1) }

theorem wangSubmoduleEquivIsotropicWang_apply_mulVec
    (Λ : wangSubmodule isotropicReductive isotropicFrameAction
      (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)) (v : isotropicReductive.𝔪) :
    (wangSubmoduleEquivIsotropicWang Λ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        WithLp.ofLp (isotropicComplementEquiv v) =
      soThreeLieAlgebraEquiv (Λ.1 v) :=
  isoLinearMapEquivMatrix_mulVec Λ.1 v

/-- Trivial action of `Unit` on `isotropicWangSubmodule`, matching `𝒢^{iso} ≅ 1`. -/
@[instance_reducible]
def instMulActionUnitIsotropicWang : MulAction Unit isotropicWangSubmodule where
  smul _ M := M
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The isotropic moduli space `𝒜^{iso} / 𝒢^{iso}` modeled as `Unit`-orbits in
`isotropicWangSubmodule`. -/
abbrev IsotropicModuliQuotient : Type :=
  @MulAction.orbitRel.Quotient Unit isotropicWangSubmodule inferInstance
    instMulActionUnitIsotropicWang

private lemma isotropicCentralizer_eq_one
    (b : Subgroup.centralizer (Set.range (isotropicFrameAction.isotropyHom (0 : E3) (1 : SO3)))) :
    b.1 = 1 :=
  Subgroup.mem_bot.mp (centralizer_range_isotropic_eq ▸ b.2)

/-- Orbit-space bijection between `𝒢^{iso}`-orbits of invariant connections and
`IsotropicModuliQuotient`. -/
def isotropicInvariantConnectionsOrbitEquiv :
    @MulAction.orbitRel.Quotient (invariantGaugeGroup isotropicFrameAction)
      {θ : PrincipalConnection (𝓡 3) (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) //
        θ.IsInvariant isotropicFrameAction}
      inferInstance
      (invariantGaugeMulAction isotropicReductive isotropicFrameAction
        (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)) ≃
      IsotropicModuliQuotient :=
  let _ := invariantGaugeMulAction isotropicReductive isotropicFrameAction (1 : SO3)
  let _ := centralizerWangMulAction isotropicReductive isotropicFrameAction (1 : SO3)
  (wangOrbitQuotientCentralizerEquiv isotropicReductive isotropicFrameAction (1 : SO3)).trans
    (Quotient.congr wangSubmoduleEquivIsotropicWang.toEquiv fun Λ₁ Λ₂ ↦
      ⟨fun ⟨b, hb⟩ ↦ ⟨(), by
          have hb1 : b = 1 := Subtype.ext (isotropicCentralizer_eq_one b)
          change b • Λ₂ = Λ₁ at hb
          rw [hb1, one_smul] at hb
          subst hb; rfl⟩,
       fun ⟨_, h⟩ ↦ ⟨1, by
          change (1 : Subgroup.centralizer _) • Λ₂ = Λ₁
          rw [one_smul]
          exact wangSubmoduleEquivIsotropicWang.injective h⟩⟩)

/-- **Proposition 5.2 (topological)**: `𝒜^{iso} / 𝒢^{iso} ≃ₜ ℝ`. -/
def isotropicModuliHomeomorphReal : IsotropicModuliQuotient ≃ₜ ℝ where
  toFun := Quotient.lift (fun M : isotropicWangSubmodule ↦ isotropicWangCLE M)
    fun _ _ ⟨_, h⟩ ↦ congrArg isotropicWangCLE h.symm
  invFun r := Quotient.mk'' (isotropicWangCLE.symm r)
  left_inv q := Quotient.inductionOn' q fun M ↦ by
    change Quotient.mk'' (isotropicWangCLE.symm (isotropicWangCLE M)) = Quotient.mk'' M
    rw [isotropicWangCLE.symm_apply_apply]
  right_inv r := by
    change isotropicWangCLE (isotropicWangCLE.symm r) = r
    exact isotropicWangCLE.apply_symm_apply r
  continuous_toFun :=
    let _ := instMulActionUnitIsotropicWang
    Continuous.quotient_lift isotropicWangCLE.continuous
      (fun _ _ hrel ↦ by obtain ⟨_, h⟩ := hrel; exact congrArg isotropicWangCLE h.symm)
  continuous_invFun := continuous_quot_mk.comp isotropicWangCLE.symm.continuous

@[simp] theorem isotropicModuliHomeomorphReal_mk (M : isotropicWangSubmodule) :
    isotropicModuliHomeomorphReal (Quotient.mk'' M) = isotropicWangCLE M := by
  rfl

/-- Orbit-space bijection from `𝒢^{iso}`-orbits of invariant principal connections onto `ℝ`. -/
def isotropicConnectionsModuliEquivReal :
    @MulAction.orbitRel.Quotient (invariantGaugeGroup isotropicFrameAction)
      {θ : PrincipalConnection (𝓡 3) (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) //
        θ.IsInvariant isotropicFrameAction}
      inferInstance
      (invariantGaugeMulAction isotropicReductive isotropicFrameAction
        (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)) ≃ ℝ :=
  isotropicInvariantConnectionsOrbitEquiv.trans isotropicModuliHomeomorphReal.toEquiv

/-- Smooth manifold charted-space structure on `IsotropicModuliQuotient` over `ℝ`. -/
@[instance_reducible]
def isotropicModuliChartedSpace : ChartedSpace ℝ IsotropicModuliQuotient :=
  isotropicModuliHomeomorphReal.pullbackChartedSpace

/-- **Proposition 5.2**: `𝒜^{iso} / 𝒢^{iso}` is a smooth `1`-manifold diffeomorphic to `ℝ`. -/
theorem isManifold_isotropicModuli :
    let _ := isotropicModuliChartedSpace
    IsManifold 𝓘(ℝ, ℝ) ∞ IsotropicModuliQuotient :=
  isotropicModuliHomeomorphReal.pullback_isManifold 𝓘(ℝ, ℝ) ∞

/-- **Proposition 5.2 (smooth)**: `𝒜^{iso} / 𝒢^{iso} ≃ₘ^∞ ℝ`. -/
def isotropicModuliDiffeomorphReal :
    let _ := isotropicModuliChartedSpace
    IsotropicModuliQuotient ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
  isotropicModuliHomeomorphReal.pullbackDiffeomorph 𝓘(ℝ, ℝ) ∞

/-- Contractibility of `𝒜^{iso} / 𝒢^{iso}`. -/
theorem contractibleSpace_isotropicModuli : ContractibleSpace IsotropicModuliQuotient :=
  isotropicModuliHomeomorphReal.contractibleSpace

/-- All homotopy groups of `𝒜^{iso} / 𝒢^{iso}` are trivial. -/
theorem subsingleton_homotopyGroup_isotropicModuli (n : ℕ) (q : IsotropicModuliQuotient) :
    Subsingleton (HomotopyGroup (Fin n) IsotropicModuliQuotient q) := by
  let _ : ContractibleSpace IsotropicModuliQuotient := contractibleSpace_isotropicModuli
  let f : C(IsotropicModuliQuotient, Unit) := ContinuousMap.const IsotropicModuliQuotient ()
  have hbij := (ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace f).bijective n q
  have hunit : Subsingleton (HomotopyGroup (Fin n) Unit (f q)) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦
      congrArg Quotient.mk'' (GenLoop.ext _ _ fun _ ↦ Subsingleton.elim _ _)⟩
  exact hbij.injective.subsingleton

/-- Any `3 × 3` matrix invariant under right multiplication by all of `SO(3)` vanishes. -/
theorem eq_zero_of_mulVec_invariant_so3 (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : ∀ O : Matrix.specialOrthogonalGroup (Fin 3) ℝ, M * (O : Matrix (Fin 3) (Fin 3) ℝ) = M) :
    M = 0 := by
  have hx : M * (so3HalfTurnX : M3) = M := hM so3HalfTurnX
  have hy : M * (so3HalfTurnY : M3) = M := hM so3HalfTurnY
  ext i j; fin_cases j
  · have h := congrFun (congrFun hy i) 0
    simp [coe_so3HalfTurnY, Matrix.mul_diagonal] at h
    change M i 0 = 0; linarith
  · have h := congrFun (congrFun hx i) 1
    simp [coe_so3HalfTurnX, Matrix.mul_diagonal] at h
    change M i 1 = 0; linarith
  · have h := congrFun (congrFun hx i) 2
    simp [coe_so3HalfTurnX, Matrix.mul_diagonal] at h
    change M i 2 = 0; linarith

/-- **Proposition 5.3**: For any nontrivial continuous isotropy homomorphism
`lam : SO(3) →ₜ* SO(3)`, the topological moduli space of homogeneous `SU(2)` connections has a
unique element. -/
@[instance_reducible]
def uniqueContinuousHomogeneousSU2ModuliOfNeOne
    (lam : ContinuousMonoidHom (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) (hlam : lam ≠ 1) :
    Unique (ContinuousHomogeneousSU2Moduli (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      lam.toMonoidHom) := by
  let p₀ : ContinuousHomogeneousSU2Pair SO3 lam.toMonoidHom :=
    ⟨1, 0, fun O _ ↦ by
      rw [LinearMap.zero_apply, LinearMap.zero_apply,
        show (1 : ContinuousMonoidHom SO3 TauCeti.SU2) O = 1 from rfl, su2Adjoint_one]⟩
  have hsub : Subsingleton (ContinuousHomogeneousSU2Pair SO3 lam.toMonoidHom) := ⟨fun p q ↦ by
    have hμ (r : ContinuousHomogeneousSU2Pair SO3 lam.toMonoidHom) : r.μ = 1 :=
      ContinuousMonoidHom.ext (MonoidHom.ext_iff.mp (isotropic_su2_hom_eq_one r.μ.toMonoidHom))
    have hΛ (r : ContinuousHomogeneousSU2Pair SO3 lam.toMonoidHom) : r.Λ = 0 := by
      apply su2VecToSo3MatCLE.injective
      rw [map_zero]; refine eq_zero_of_mulVec_invariant_so3 _ fun O ↦ ?_
      obtain ⟨O', hO'⟩ := (bijective_of_continuousMonoidHom_so3_ne_one lam hlam).2 O
      apply Matrix.ext_iff_mulVec.mpr; intro v
      rw [← Matrix.mulVec_mulVec, su2VecToSo3MatCLE_mulVec, su2VecToSo3MatCLE_mulVec]
      have heq := r.equivariant O' v
      rw [hμ r, show (1 : ContinuousMonoidHom SO3 TauCeti.SU2) O' = 1 from rfl,
        su2Adjoint_one] at heq
      have hpauli := congrArg TauCeti.SU2.pauliLieAlgebraEquiv.symm heq
      have hlamO' : (lam.toMonoidHom O' : M3) = (O : M3) := congrArg Subtype.val hO'
      rwa [hlamO'] at hpauli
    exact ContinuousHomogeneousSU2Pair.ext ((hμ p).trans (hμ q).symm) ((hΛ p).trans (hΛ q).symm)⟩
  exact ⟨⟨Quotient.mk'' p₀⟩, Quotient.ind fun p ↦ congrArg Quotient.mk'' (Subsingleton.elim p p₀)⟩

/-- **Proposition 5.3 (topological `Unique`)**: The moduli space of continuous homogeneous `SU(2)`
connections for the isotropic case has a unique element. -/
@[instance_reducible]
def uniqueContinuousHomogeneousSU2ModuliIsotropic :
    Unique (ContinuousHomogeneousSU2Moduli (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (ContinuousMonoidHom.id (Matrix.specialOrthogonalGroup (Fin 3) ℝ)).toMonoidHom) :=
  uniqueContinuousHomogeneousSU2ModuliOfNeOne (ContinuousMonoidHom.id SO3) fun h ↦
    so3HalfTurnZ_ne_one (congrArg (fun f : ContinuousMonoidHom SO3 SO3 ↦ f so3HalfTurnZ) h)

/-- **Proposition 5.3 (topological `Subsingleton`)**: Any two continuous homogeneous `SU(2)`
connections in the isotropic moduli space coincide. -/
theorem subsingleton_continuousHomogeneousSU2Moduli_isotropic :
    Subsingleton (ContinuousHomogeneousSU2Moduli (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (ContinuousMonoidHom.id (Matrix.specialOrthogonalGroup (Fin 3) ℝ)).toMonoidHom) :=
  @Unique.instSubsingleton _ uniqueContinuousHomogeneousSU2ModuliIsotropic

/-- **Proposition 5.3 (homeomorphism to singleton)**: The isotropic `SU(2)` moduli space is
homeomorphic to `Unit`. -/
def continuousHomogeneousSU2ModuliHomeomorphUnit :
    ContinuousHomogeneousSU2Moduli (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (ContinuousMonoidHom.id (Matrix.specialOrthogonalGroup (Fin 3) ℝ)).toMonoidHom ≃ₜ Unit :=
  let _ := uniqueContinuousHomogeneousSU2ModuliIsotropic
  { toFun := fun _ ↦ ()
    invFun := fun _ ↦ default
    left_inv := fun q ↦ Subsingleton.elim _ q
    right_inv := fun _ ↦ rfl
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }

/-- **Proposition 5.3 (set-theoretic `Unique`)**: The moduli space `ℳ^{iso}` of homogeneous `SU(2)`
connections for the isotropic case has a unique element. -/
@[instance_reducible]
def uniqueHomogeneousSU2ModuliIsotropic :
    Unique (HomogeneousSU2Moduli (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (ContinuousMonoidHom.id (Matrix.specialOrthogonalGroup (Fin 3) ℝ)).toMonoidHom) := by
  let p₀ : HomogeneousSU2Pair (ContinuousMonoidHom.id SO3).toMonoidHom :=
    ⟨1, 0, fun O _ ↦ by
      rw [LinearMap.zero_apply, LinearMap.zero_apply,
        show (1 : SO3 →* TauCeti.SU2) O = 1 from rfl, su2Adjoint_one]⟩
  have hsub : Subsingleton (HomogeneousSU2Pair (ContinuousMonoidHom.id SO3).toMonoidHom) :=
    ⟨fun p q ↦ by
      have hμ (r : HomogeneousSU2Pair (ContinuousMonoidHom.id SO3).toMonoidHom) : r.μ = 1 :=
        isotropic_su2_hom_eq_one r.μ
      have hΛ (r : HomogeneousSU2Pair (ContinuousMonoidHom.id SO3).toMonoidHom) : r.Λ = 0 := by
        apply su2VecToSo3MatCLE.injective
        rw [map_zero]; refine eq_zero_of_mulVec_invariant_so3 _ fun O ↦ ?_
        apply Matrix.ext_iff_mulVec.mpr; intro v
        rw [← Matrix.mulVec_mulVec, su2VecToSo3MatCLE_mulVec, su2VecToSo3MatCLE_mulVec]
        have heq := r.equivariant O v
        rw [hμ r, show (1 : SO3 →* TauCeti.SU2) O = 1 from rfl, su2Adjoint_one] at heq
        exact congrArg TauCeti.SU2.pauliLieAlgebraEquiv.symm heq
      exact HomogeneousSU2Pair.ext ((hμ p).trans (hμ q).symm) ((hΛ p).trans (hΛ q).symm)⟩
  exact ⟨⟨Quotient.mk'' p₀⟩, Quotient.ind fun p ↦ congrArg Quotient.mk'' (Subsingleton.elim p p₀)⟩

/-- **Proposition 5.3 (set-theoretic `Subsingleton`)**: Any two homogeneous `SU(2)` connections in
the isotropic moduli space coincide. -/
theorem subsingleton_homogeneousSU2Moduli_isotropic :
    Subsingleton (HomogeneousSU2Moduli (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (ContinuousMonoidHom.id (Matrix.specialOrthogonalGroup (Fin 3) ℝ)).toMonoidHom) :=
  @Unique.instSubsingleton _ uniqueHomogeneousSU2ModuliIsotropic

end IsotropicModuliSpace

end Papers.arxiv_2507_06104
