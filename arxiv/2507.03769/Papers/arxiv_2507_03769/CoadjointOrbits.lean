module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Alexandre Kirillov,
   "Representations of the group of two-diagonal triangular matrices", arXiv:2507.03769,
   https://arxiv.org/abs/2507.03769v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2507_03769.OrderedPartitions
public import Papers.arxiv_2507_03769.TwoDiagonalGroup

import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coadjoint Orbits of the Two-Diagonal Group

For a commutative ring `K` (and field `K` or finite field `Fq` for dimension, classification, and
counting), this module builds `CoadjointOrbit n K` for `TwoDiagonalGroup n K` on
`TwoDiagonalDual n K`, proves orbits are even-dimensional affine subspaces, classifies orbits via
`Composition n` and odd-block invariants, counts dimension-`2k` orbits over `Fq`, and proves the
Burnside–Plancherel sum-of-squares identity under standard Lean axioms.

## Main declarations (in namespace `Papers.arxiv_2507_03769`)

- `coadjointXShiftLinearMap`, `coadjointShiftLinearMap`, `coadjointOrbitSetoid`, `CoadjointOrbit`,
  `mkCoadjointOrbit`, `orbitCarrier`, `orbitYCoord`, `affineSpan_orbitCarrier`,
  `direction_affineSpan_orbitCarrier`, `coadjointOrbitDim`, `natCard_orbitCarrier`
- `IsBasicCoadjointOrbit`, `coadjointXShift_bijective_of_even`, `basicEvenOrbit`,
  `oddBasicInvariant`, `oddBasicInvariant_coadjointRep`, `orbitOddBasicInvariant`,
  `mkCoadjointOrbit_dualElem_eq_iff_of_odd`, `basicOddRepElem`, `basicOddOrbit`,
  `basicOddOrbitEquiv`, `yZeroComposition`, `orbitComposition`, `blockDualSlice`,
  `blockOddInvariant`, `mkCoadjointOrbit_eq_iff_blockOddInvariant`, `CoadjointOrbitParam`,
  `coadjointOrbitEquivParam`, `orbitOfCompositionEquivBasicProd`, `orbitCarrierBasicProdEquiv`,
  `coadjointOrbitDim_eq_sub_oddPartCount`, `even_coadjointOrbitDim`,
  `card_coadjointOrbits_orbitComposition_eq`, `coadjointOrbitsOfDim`,
  `card_coadjointOrbits_dim_two_mul`, `sum_pow_coadjointOrbitDim_eq_card_group`,
  `sum_card_coadjointOrbits_mul_pow_two_mul`, `burnsidePolyP`, `sum_burnside_poly_eq_pow`

## Source correspondence

- `twodiagonal5new.tex` (`arXiv:2507.03769v1`): Section 2.1
  (lines 76–182, eq. (2)), Section 2.2 Theorem 2.1 (lines 183–200), Section 2.4 (lines 361–443),
  Section 4.2.2 (lines 1005–1025, eq. (6)), and Section 4.3.2 (lines 1141–1143, eq. (8)).

## Formalization Notes

None in the material formalized in this module.
-/

public section

open Matrix
namespace Papers.arxiv_2507_03769

/-! ### 1. Coadjoint Orbits, Affine Subspace Structure, and Intrinsic Geometric Dimension -/

/-- Setoid on `TwoDiagonalDual n K` identifying elements in the same coadjoint orbit. -/
def coadjointOrbitSetoid (n : ℕ) (K : Type*) [CommRing K] : Setoid (TwoDiagonalDual n K) where
  r F₁ F₂ := ∃ g : TwoDiagonalGroup n K, coadjointRep n K g F₁ = F₂
  iseqv := { refl := fun F ↦ ⟨1, by simp⟩
             symm := fun {_ _} ⟨g, hg⟩ ↦ ⟨g⁻¹, by
               rw [← hg, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl⟩
             trans := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ ⟨g₂ * g₁, by
               rw [map_mul, mul_apply_eq_comp, hg₁, hg₂]⟩ }
/-- The set of coadjoint orbits of `TwoDiagonalGroup n K` in `TwoDiagonalDual n K`. -/
@[expose] def CoadjointOrbit (n : ℕ) (K : Type*) [CommRing K] : Type _ :=
  Quotient (coadjointOrbitSetoid n K)
/-- Canonical quotient map sending `F : TwoDiagonalDual n K` to its coadjoint orbit. -/
def mkCoadjointOrbit {n : ℕ} {K : Type*} [CommRing K] (F : TwoDiagonalDual n K) :
    CoadjointOrbit n K := Quotient.mk (coadjointOrbitSetoid n K) F
/-- Unfolding identity for `mkCoadjointOrbit`. -/
theorem mkCoadjointOrbit_def {n : ℕ} {K : Type*} [CommRing K] (F : TwoDiagonalDual n K) :
    mkCoadjointOrbit F = Quotient.mk (coadjointOrbitSetoid n K) F := by rfl
/-- The quotient projection `mkCoadjointOrbit` is surjective. -/
theorem mkCoadjointOrbit_surjective (n : ℕ) (K : Type*) [CommRing K] :
    Function.Surjective (mkCoadjointOrbit (n := n) (K := K)) := Quotient.mk_surjective
/-- Finite type structure on `CoadjointOrbit n K` when `K` is finite. -/
noncomputable instance instFintypeCoadjointOrbit (n : ℕ) (K : Type*) [CommRing K] [Fintype K] :
    Fintype (CoadjointOrbit n K) := by
  classical
  have _ : Fintype (TwoDiagonalDual n K) := Fintype.ofEquiv _ (dualElemEquiv n K).toEquiv
  exact Fintype.ofSurjective mkCoadjointOrbit (mkCoadjointOrbit_surjective n K)

section OrbitDefs
variable {n : ℕ} {K : Type*} [CommRing K]

/-- `K`-linear map `α ↦ coadjointXShift α y` governing the coadjoint action on `x`-coordinates. -/
def coadjointXShiftLinearMap (y : Fin (n - 1) → K) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun α := coadjointXShift α y
  map_add' α₁ α₂ := funext fun i ↦ by
    simp only [coadjointXShift_def, Pi.add_apply, add_mul]; split_ifs <;> ring
  map_smul' c α := funext fun i ↦ by
    simp only [coadjointXShift_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
/-- Evaluation of `coadjointXShiftLinearMap` at `α`. -/
@[simp, grind =] theorem coadjointXShiftLinearMap_apply (y : Fin (n - 1) → K) (α : Fin n → K) :
    coadjointXShiftLinearMap y α = coadjointXShift α y := by rfl
/-- The `K`-linear map `α ↦ dualElem (coadjointXShift α y) 0` spanning the orbit direction. -/
def coadjointShiftLinearMap (y : Fin (n - 1) → K) : (Fin n → K) →ₗ[K] TwoDiagonalDual n K :=
  ((dualElemEquiv n K).toLinearMap.comp (LinearMap.inl K (Fin n → K) (Fin (n - 1) → K))).comp
    (coadjointXShiftLinearMap y)
/-- Unfolding identity for `coadjointShiftLinearMap`. -/
theorem coadjointShiftLinearMap_def (y : Fin (n - 1) → K) : coadjointShiftLinearMap y =
    ((dualElemEquiv n K).toLinearMap.comp (LinearMap.inl K (Fin n → K) (Fin (n - 1) → K))).comp
      (coadjointXShiftLinearMap y) := by rfl
/-- Evaluation of `coadjointShiftLinearMap` at `α`. -/
@[simp, grind =] theorem coadjointShiftLinearMap_apply (y : Fin (n - 1) → K) (α : Fin n → K) :
    coadjointShiftLinearMap y α = dualElem (coadjointXShift α y) 0 := by
  simp [coadjointShiftLinearMap]
private theorem range_coadjointShiftLinearMap_equiv_xShift (y : Fin (n - 1) → K) :
    Nonempty (LinearMap.range (coadjointShiftLinearMap y) ≃ₗ[K]
      LinearMap.range (coadjointXShiftLinearMap y)) := ⟨{
    toFun := fun v ↦ ⟨xCoord v.1, by rcases v.2 with ⟨α, hα⟩; exact ⟨α, by rw [← hα]; simp⟩⟩
    invFun := fun u ↦ ⟨dualElem u.1 0, by rcases u.2 with ⟨α, hα⟩; exact
      ⟨α, by rw [coadjointShiftLinearMap_apply, ← coadjointXShiftLinearMap_apply, hα]⟩⟩
    map_add' := fun _ _ ↦ Subtype.ext (map_add xCoord _ _)
    map_smul' := fun c _ ↦ Subtype.ext (map_smul xCoord c _)
    left_inv := fun v ↦ Subtype.ext <| by dsimp only; rcases v.2 with ⟨α, hα⟩; rw [← hα]; simp
    right_inv := fun u ↦ Subtype.ext (by simp) }⟩
/-- Unfolding identity for the relation of `coadjointOrbitSetoid`. -/
theorem coadjointOrbitSetoid_def (F₁ F₂ : TwoDiagonalDual n K) :
    (coadjointOrbitSetoid n K).r F₁ F₂ =
      ∃ g : TwoDiagonalGroup n K, coadjointRep n K g F₁ = F₂ := by rfl
/-- Coordinate characterization of coadjoint orbit equivalence over any commutative ring `K`. -/
theorem coadjointOrbitSetoid_rel_iff (F₁ F₂ : TwoDiagonalDual n K) :
    (coadjointOrbitSetoid n K).r F₁ F₂ ↔ yCoord F₁ = yCoord F₂ ∧
      ∃ α : Fin n → K, xCoord F₂ = xCoord F₁ + coadjointXShift α (yCoord F₁) := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨hy, α, hx⟩ ↦ ⟨(elem α 0)⁻¹, ?_⟩⟩
  · subst hg; refine ⟨(yCoord_coadjointRep g F₁).symm, -alphaCoord g, ?_⟩
    conv_lhs => rw [← elem_alphaCoord_betaCoord g, ← dualElem_xCoord_yCoord F₁]
    rw [coadjointRep_elem_dualElem, xCoord_dualElem]
    ext i; simp only [Pi.add_apply, ← coadjointXShiftLinearMap_apply, map_neg, Pi.neg_apply]; ring
  · rw [← dualElem_xCoord_yCoord F₁, coadjointRep_inv_elem_dualElem]
    change dualElem (xCoord F₁ + coadjointXShift α (yCoord F₁)) (yCoord F₁) = F₂
    rw [← hx, hy, dualElem_xCoord_yCoord]
/-- Two functionals have the same `mkCoadjointOrbit` iff they are related by `coadjointRep`. -/
theorem mkCoadjointOrbit_eq_iff {F₁ F₂ : TwoDiagonalDual n K} :
    mkCoadjointOrbit F₁ = mkCoadjointOrbit F₂ ↔
      ∃ g : TwoDiagonalGroup n K, coadjointRep n K g F₁ = F₂ := Quotient.eq
/-- Coordinate characterization of `mkCoadjointOrbit F₁ = mkCoadjointOrbit F₂`. -/
theorem mkCoadjointOrbit_eq_iff_coords {F₁ F₂ : TwoDiagonalDual n K} :
    mkCoadjointOrbit F₁ = mkCoadjointOrbit F₂ ↔ yCoord F₁ = yCoord F₂ ∧
      ∃ α : Fin n → K, xCoord F₂ = xCoord F₁ + coadjointXShift α (yCoord F₁) :=
  mkCoadjointOrbit_eq_iff.trans (coadjointOrbitSetoid_rel_iff F₁ F₂)
/-- Acting by `coadjointRep` preserves `mkCoadjointOrbit`. -/
@[simp] theorem mkCoadjointOrbit_coadjointRep (g : TwoDiagonalGroup n K)
    (F : TwoDiagonalDual n K) : mkCoadjointOrbit (coadjointRep n K g F) = mkCoadjointOrbit F :=
  mkCoadjointOrbit_eq_iff.mpr ⟨g⁻¹, by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl⟩
/-- The underlying subset of `TwoDiagonalDual n K` corresponding to `Ω : CoadjointOrbit n K`. -/
def orbitCarrier (Ω : CoadjointOrbit n K) : Set (TwoDiagonalDual n K) :=
  {F | mkCoadjointOrbit F = Ω}
/-- Unfolding identity for `orbitCarrier`. -/
theorem orbitCarrier_def (Ω : CoadjointOrbit n K) :
    orbitCarrier Ω = {F | mkCoadjointOrbit F = Ω} := by rfl
/-- Membership in `orbitCarrier Ω` is equivalent to `mkCoadjointOrbit F = Ω`. -/
@[simp, grind =] theorem mem_orbitCarrier_iff {Ω : CoadjointOrbit n K} {F : TwoDiagonalDual n K} :
    F ∈ orbitCarrier Ω ↔ mkCoadjointOrbit F = Ω := Iff.rfl
/-- Every coadjoint orbit carrier is nonempty. -/
theorem orbitCarrier_nonempty (Ω : CoadjointOrbit n K) : (orbitCarrier Ω).Nonempty := by
  rcases mkCoadjointOrbit_surjective n K Ω with ⟨F, rfl⟩; exact ⟨F, rfl⟩
/-- Two coadjoint orbits coincide if and only if their carriers in `TwoDiagonalDual n K` agree. -/
theorem orbitCarrier_injective : Function.Injective (orbitCarrier (n := n) (K := K)) := by
  intro Ω₁ Ω₂ h; obtain ⟨F, hF⟩ := orbitCarrier_nonempty Ω₁
  have hF₂ : F ∈ orbitCarrier Ω₂ := h ▸ hF; exact hF.symm.trans hF₂
/-- The `y`-coordinate tuple `Fin (n - 1) → K` shared by all elements of a coadjoint orbit `Ω`. -/
def orbitYCoord (Ω : CoadjointOrbit n K) : Fin (n - 1) → K :=
  Quotient.lift yCoord (fun _ _ h ↦ by rcases h with ⟨g, hg⟩; rw [← hg, yCoord_coadjointRep]) Ω
/-- Evaluating `orbitYCoord` on `mkCoadjointOrbit F` recovers `yCoord F`. -/
@[simp, grind =] theorem orbitYCoord_mkCoadjointOrbit (F : TwoDiagonalDual n K) :
    orbitYCoord (mkCoadjointOrbit F) = yCoord F := by rfl
/-- Every element in `orbitCarrier Ω` has `yCoord` equal to `orbitYCoord Ω`. -/
theorem yCoord_eq_orbitYCoord {Ω : CoadjointOrbit n K} {F : TwoDiagonalDual n K}
    (hF : F ∈ orbitCarrier Ω) : yCoord F = orbitYCoord Ω := by
  rw [← mem_orbitCarrier_iff.mp hF, orbitYCoord_mkCoadjointOrbit]
private theorem orbitCarrier_eq_affineSubspaceMk (F₀ : TwoDiagonalDual n K) :
    orbitCarrier (mkCoadjointOrbit F₀) =
      (AffineSubspace.mk' F₀ (LinearMap.range (coadjointShiftLinearMap (yCoord F₀))) :
        Set (TwoDiagonalDual n K)) := by
  ext F; simp only [mem_orbitCarrier_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    LinearMap.mem_range, coadjointShiftLinearMap_apply]
  rw [eq_comm, mkCoadjointOrbit_eq_iff_coords]
  refine ⟨fun ⟨hy, α, hx⟩ ↦ ⟨α, TwoDiagonalDual.ext_coord (by simp [hx]) (by simp [hy])⟩,
    fun ⟨α, hsub⟩ ↦ ⟨(sub_eq_zero.mp (by simpa using (congrArg yCoord hsub).symm)).symm, α,
      eq_add_of_sub_eq' (by simpa using (congrArg xCoord hsub).symm)⟩⟩
/-- Every coadjoint orbit carrier is closed under taking its `K`-affine span. -/
@[simp] theorem affineSpan_orbitCarrier (Ω : CoadjointOrbit n K) :
    (affineSpan K (orbitCarrier Ω) : Set (TwoDiagonalDual n K)) = orbitCarrier Ω := by
  rcases mkCoadjointOrbit_surjective n K Ω with ⟨F₀, rfl⟩
  rw [orbitCarrier_eq_affineSubspaceMk F₀, AffineSubspace.affineSpan_coe]
/-- Direction submodule of `affineSpan K (orbitCarrier Ω)` is `range (coadjointShiftLinearMap _)`.
-/
@[simp] theorem direction_affineSpan_orbitCarrier (Ω : CoadjointOrbit n K) :
    (affineSpan K (orbitCarrier Ω)).direction =
      LinearMap.range (coadjointShiftLinearMap (orbitYCoord Ω)) := by
  rcases mkCoadjointOrbit_surjective n K Ω with ⟨F₀, rfl⟩
  rw [orbitCarrier_eq_affineSubspaceMk F₀, AffineSubspace.affineSpan_coe,
    AffineSubspace.direction_mk', orbitYCoord_mkCoadjointOrbit]
end OrbitDefs
section OrbitDimension
variable {n : ℕ} {K : Type*} [Field K]
/-- Intrinsic geometric dimension of a coadjoint orbit `Ω` over a field `K`. -/
noncomputable def coadjointOrbitDim (Ω : CoadjointOrbit n K) : ℕ :=
  Module.finrank K (affineSpan K (orbitCarrier Ω)).direction
/-- Unfolding identity for `coadjointOrbitDim`. -/
theorem coadjointOrbitDim_def (Ω : CoadjointOrbit n K) :
    coadjointOrbitDim Ω = Module.finrank K (affineSpan K (orbitCarrier Ω)).direction := by rfl
/-- `coadjointOrbitDim Ω` equals `finrank K` of the range of `coadjointXShiftLinearMap`. -/
theorem coadjointOrbitDim_eq_finrank_range (Ω : CoadjointOrbit n K) :
    coadjointOrbitDim Ω =
      Module.finrank K (LinearMap.range (coadjointXShiftLinearMap (orbitYCoord Ω))) := by
  rw [coadjointOrbitDim_def, direction_affineSpan_orbitCarrier]
  obtain ⟨e⟩ := range_coadjointShiftLinearMap_equiv_xShift (orbitYCoord Ω); exact e.finrank_eq
/-- Over a finite field `K`, the cardinality of `orbitCarrier Ω` is `|K| ^ coadjointOrbitDim Ω`. -/
theorem natCard_orbitCarrier [Fintype K] (Ω : CoadjointOrbit n K) :
    Nat.card (orbitCarrier Ω) = Fintype.card K ^ coadjointOrbitDim Ω := by
  rcases mkCoadjointOrbit_surjective n K Ω with ⟨F₀, rfl⟩
  let S := LinearMap.range (coadjointShiftLinearMap (yCoord F₀))
  have hmem : ∀ F : TwoDiagonalDual n K,
      F ∈ orbitCarrier (mkCoadjointOrbit F₀) ↔ F - F₀ ∈ S := fun F ↦ by
    rw [orbitCarrier_eq_affineSubspaceMk, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
  let e : S ≃ orbitCarrier (mkCoadjointOrbit F₀) :=
    { toFun := fun v ↦ ⟨v.1 + F₀, (hmem _).mpr (by simp)⟩
      invFun := fun w ↦ ⟨w.1 - F₀, (hmem w.1).mp w.2⟩
      left_inv := fun v ↦ Subtype.ext (add_sub_cancel_right v.1 F₀)
      right_inv := fun w ↦ Subtype.ext (sub_add_cancel w.1 F₀) }
  have _ : Module.Finite K (TwoDiagonalDual n K) := Module.Finite.equiv (dualElemEquiv n K)
  rw [← Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K) (V := S),
    Nat.card_eq_fintype_card, coadjointOrbitDim_def, direction_affineSpan_orbitCarrier,
    orbitYCoord_mkCoadjointOrbit]
end OrbitDimension

/-! ### 2. Basic Coadjoint Orbits: Even vs Odd `n` -/

/-- A coadjoint orbit `Ω` is basic if all its `y`-coordinates `orbitYCoord Ω j` are nonzero. -/
def IsBasicCoadjointOrbit {n : ℕ} {K : Type*} [CommRing K] (Ω : CoadjointOrbit n K) : Prop :=
  ∀ j : Fin (n - 1), orbitYCoord Ω j ≠ 0
/-- Unfolding identity for `IsBasicCoadjointOrbit`. -/
theorem isBasicCoadjointOrbit_def {n : ℕ} {K : Type*} [CommRing K] (Ω : CoadjointOrbit n K) :
    IsBasicCoadjointOrbit Ω = ∀ j : Fin (n - 1), orbitYCoord Ω j ≠ 0 := by rfl
/-- Characterization of `IsBasicCoadjointOrbit`. -/
@[simp, grind =] theorem isBasicCoadjointOrbit_iff {n : ℕ} {K : Type*} [CommRing K]
    (Ω : CoadjointOrbit n K) :
    IsBasicCoadjointOrbit Ω ↔ ∀ j : Fin (n - 1), orbitYCoord Ω j ≠ 0 := Iff.rfl

section BasicKernelHelpers
private theorem alpha_odd_eq_zero_of_coadjointXShift_eq_zero {n : ℕ} {K : Type*} [Field K]
    {y : Fin (n - 1) → K} (hy : ∀ j, y j ≠ 0) {α : Fin n → K} (hα : coadjointXShift α y = 0) :
    ∀ k : ℕ, (hk : 2 * k + 1 < n) → α ⟨2 * k + 1, hk⟩ = 0
  | 0, _ => by
    have h0 := congrFun hα ⟨0, by omega⟩
    simp only [coadjointXShift_def, Nat.lt_irrefl, show 0 + 1 < n by omega, ↓reduceDIte,
      zero_sub, neg_eq_zero, Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_right (hy ⟨0, by omega⟩)
  | k + 1, _ => by
    have ih := alpha_odd_eq_zero_of_coadjointXShift_eq_zero hy hα k (by omega)
    have h2k := congrFun hα ⟨2 * (k + 1), by omega⟩
    simp only [coadjointXShift_def, show 0 < 2 * (k + 1) by omega,
      show 2 * (k + 1) + 1 < n by omega, ↓reduceDIte, Pi.zero_apply] at h2k
    rw [show (⟨2 * (k + 1) - 1, by omega⟩ : Fin n) = ⟨2 * k + 1, by omega⟩
        from Fin.ext (by dsimp; omega), ih, zero_mul, zero_sub, neg_eq_zero] at h2k
    exact (mul_eq_zero.mp h2k).resolve_right (hy ⟨2 * (k + 1), by omega⟩)
private theorem alpha_even_eq_zero_of_even {n : ℕ} {K : Type*} [Field K]
    (hn : Even n) {y : Fin (n - 1) → K} (hy : ∀ j, y j ≠ 0) {α : Fin n → K}
    (hα : coadjointXShift α y = 0) : ∀ m : ℕ, (hm : 2 * m + 2 ≤ n) → α ⟨n - 2 * m - 2, by omega⟩ = 0
  | 0, _ => by
    have hlast := congrFun hα ⟨n - 1, by omega⟩
    simp only [coadjointXShift_def, show 0 < n - 1 by omega, show ¬ (n - 1 + 1 < n) by omega,
      ↓reduceDIte, sub_zero, Pi.zero_apply] at hlast
    rw [show (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2 * 0 - 2, by omega⟩
      from Fin.ext (by dsimp; omega)] at hlast
    exact (mul_eq_zero.mp hlast).resolve_right (hy ⟨n - 1 - 1, by omega⟩)
  | m + 1, _ => by
    have ih := alpha_even_eq_zero_of_even hn hy hα m (by omega)
    have hmid := congrFun hα ⟨n - 2 * (m + 1) - 1, by omega⟩
    simp only [coadjointXShift_def, show 0 < n - 2 * (m + 1) - 1 by omega,
      show n - 2 * (m + 1) - 1 + 1 < n by omega, ↓reduceDIte, Pi.zero_apply] at hmid
    rw [show (⟨n - 2 * (m + 1) - 1 + 1, by omega⟩ : Fin n) = ⟨n - 2 * m - 2, by omega⟩
        from Fin.ext (by dsimp; omega), ih, zero_mul, sub_zero,
      show (⟨n - 2 * (m + 1) - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2 * (m + 1) - 2, by omega⟩
        from Fin.ext (by dsimp; omega)] at hmid
    exact (mul_eq_zero.mp hmid).resolve_right (hy ⟨n - 2 * (m + 1) - 1 - 1, by omega⟩)
end BasicKernelHelpers
section BasicEven
variable {n : ℕ} {K : Type*} [Field K]
/-- When `n` is even and every `y j` is nonzero over a field `K`, `α ↦ coadjointXShift α y` is
bijective on `Fin n → K`. -/
theorem coadjointXShift_bijective_of_even (hn : Even n) {y : Fin (n - 1) → K}
    (hy : ∀ j : Fin (n - 1), y j ≠ 0) :
    Function.Bijective (fun α : Fin n → K ↦ coadjointXShift α y) := by
  change Function.Bijective (coadjointXShiftLinearMap y)
  have hinj : Function.Injective (coadjointXShiftLinearMap y) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro α hα
    rw [LinearMap.mem_ker, coadjointXShiftLinearMap_apply] at hα; ext i
    rcases Nat.even_or_odd i.1 with ⟨k, hk⟩ | ⟨k, hk⟩
    · rcases hn with ⟨d, rfl⟩; have hkd : k < d := by have := i.2; omega
      let m := d - 1 - k
      rw [show i = ⟨(d + d) - 2 * m - 2, by omega⟩ from Fin.ext (by dsimp [m]; omega)]
      exact alpha_even_eq_zero_of_even ⟨d, rfl⟩ hy hα m (by omega)
    · rw [show i = ⟨2 * k + 1, by omega⟩ from Fin.ext hk]
      exact alpha_odd_eq_zero_of_coadjointXShift_eq_zero hy hα k (by omega)
  refine ⟨hinj, LinearMap.range_eq_top.mp (Submodule.eq_of_le_of_finrank_eq le_top ?_)⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (coadjointXShiftLinearMap y)
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at hrn; rw [finrank_top]; exact hrn
/-- For even `n` and nonzero `y`, any `dualElem x y` and `dualElem x' y` lie in the same orbit. -/
theorem mkCoadjointOrbit_dualElem_eq_of_even (hn : Even n) {y : Fin (n - 1) → K}
    (hy : ∀ j : Fin (n - 1), y j ≠ 0) (x x' : Fin n → K) :
    mkCoadjointOrbit (dualElem x y) = mkCoadjointOrbit (dualElem x' y) := by
  obtain ⟨α, hα⟩ := (coadjointXShift_bijective_of_even hn hy).2 (x' - x)
  exact mkCoadjointOrbit_eq_iff_coords.mpr ⟨by simp, α, by simp [hα]⟩
/-- The unique basic coadjoint orbit for even `n` attached to `y`, represented by `dualElem 0 y`. -/
def basicEvenOrbit (y : Fin (n - 1) → K) : CoadjointOrbit n K := mkCoadjointOrbit (dualElem 0 y)
/-- Unfolding identity for `basicEvenOrbit`. -/
theorem basicEvenOrbit_def (y : Fin (n - 1) → K) :
    basicEvenOrbit y = mkCoadjointOrbit (dualElem 0 y) := by rfl
/-- `orbitYCoord` of `basicEvenOrbit y` is `y`. -/
@[simp, grind =] theorem orbitYCoord_basicEvenOrbit (y : Fin (n - 1) → K) :
    orbitYCoord (basicEvenOrbit y) = y := by simp [basicEvenOrbit]
/-- `basicEvenOrbit y` is basic whenever every entry of `y` is nonzero. -/
theorem isBasicCoadjointOrbit_basicEvenOrbit {y : Fin (n - 1) → K}
    (hy : ∀ j : Fin (n - 1), y j ≠ 0) : IsBasicCoadjointOrbit (basicEvenOrbit y) := by
  simpa [IsBasicCoadjointOrbit] using hy
/-- For even `n` and nonzero `y`, `orbitCarrier (basicEvenOrbit y)` is `{F | yCoord F = y}`. -/
theorem orbitCarrier_basicEvenOrbit (hn : Even n) {y : Fin (n - 1) → K}
    (hy : ∀ j : Fin (n - 1), y j ≠ 0) :
    orbitCarrier (basicEvenOrbit y) = {F : TwoDiagonalDual n K | yCoord F = y} := by
  ext F; simp only [mem_orbitCarrier_iff, Set.mem_ofPred_eq, basicEvenOrbit_def]
  refine ⟨fun h ↦ by simpa using yCoord_eq_orbitYCoord h, fun hF ↦ ?_⟩
  rw [← dualElem_xCoord_yCoord F, hF]; exact mkCoadjointOrbit_dualElem_eq_of_even hn hy (xCoord F) 0
/-- For even `n` and nonzero `y`, `orbitYCoord Ω = y` characterizes `basicEvenOrbit y`. -/
theorem eq_basicEvenOrbit_iff (hn : Even n) {y : Fin (n - 1) → K}
    (hy : ∀ j : Fin (n - 1), y j ≠ 0) (Ω : CoadjointOrbit n K) :
    Ω = basicEvenOrbit y ↔ orbitYCoord Ω = y := by
  rcases mkCoadjointOrbit_surjective n K Ω with ⟨F, rfl⟩
  rw [orbitYCoord_mkCoadjointOrbit, ← mem_orbitCarrier_iff, orbitCarrier_basicEvenOrbit hn hy,
    Set.mem_ofPred_eq]
/-- Every basic coadjoint orbit for even `n` has intrinsic geometric dimension `n`. -/
theorem coadjointOrbitDim_of_isBasic_of_even (hn : Even n) {Ω : CoadjointOrbit n K}
    (hΩ : IsBasicCoadjointOrbit Ω) : coadjointOrbitDim Ω = n := by
  rw [coadjointOrbitDim_eq_finrank_range,
    LinearMap.range_eq_top.mpr (coadjointXShift_bijective_of_even hn hΩ).2, finrank_top,
    Module.finrank_pi, Fintype.card_fin]
/-- Dimension of `basicEvenOrbit y` when `Even n` and `∀ j, y j ≠ 0`. -/
theorem coadjointOrbitDim_basicEvenOrbit (hn : Even n) {y : Fin (n - 1) → K}
    (hy : ∀ j : Fin (n - 1), y j ≠ 0) : coadjointOrbitDim (basicEvenOrbit y) = n :=
  coadjointOrbitDim_of_isBasic_of_even hn (isBasicCoadjointOrbit_basicEvenOrbit hy)
end BasicEven
section OddInvariantRing
variable {n : ℕ} {K : Type*} [CommRing K]

private def oddInvariantWeight (y : Fin (n - 1) → K) (i : Fin n) : K :=
  if Even i.1 then
    (∏ t ∈ Finset.univ.filter (fun t : Fin ((n - 1) / 2) ↦ t.1 < i.1 / 2), y ⟨2 * t.1, by omega⟩) *
      (∏ t ∈ Finset.univ.filter (fun t : Fin ((n - 1) / 2) ↦ i.1 / 2 ≤ t.1),
        y ⟨2 * t.1 + 1, by omega⟩)
  else 0
/-- Alternating polynomial invariant `I(x, y)` on `TwoDiagonalDual n K` for odd `n`:
`∑_{2s < n} (∏_{t < s} y_{2t}) * x_{2s} * (∏_{s ≤ t, 2t + 1 < n - 1} y_{2t + 1})`. -/
def oddBasicInvariant (x : Fin n → K) (y : Fin (n - 1) → K) : K :=
  ∑ s : Fin ((n + 1) / 2),
    (∏ t ∈ Finset.univ.filter (fun t : Fin ((n - 1) / 2) ↦ t.1 < s.1), y ⟨2 * t.1, by omega⟩) *
      x ⟨2 * s.1, by omega⟩ *
      (∏ t ∈ Finset.univ.filter (fun t : Fin ((n - 1) / 2) ↦ s.1 ≤ t.1),
        y ⟨2 * t.1 + 1, by omega⟩)
/-- Unfolding identity for `oddBasicInvariant`. -/
theorem oddBasicInvariant_def (x : Fin n → K) (y : Fin (n - 1) → K) :
    oddBasicInvariant x y = ∑ s : Fin ((n + 1) / 2),
      (∏ t ∈ Finset.univ.filter (fun t : Fin ((n - 1) / 2) ↦ t.1 < s.1), y ⟨2 * t.1, by omega⟩) *
        x ⟨2 * s.1, by omega⟩ *
        (∏ t ∈ Finset.univ.filter (fun t : Fin ((n - 1) / 2) ↦ s.1 ≤ t.1),
          y ⟨2 * t.1 + 1, by omega⟩) := by rfl
/-- Explicit benchmark formula for `oddBasicInvariant` at `n = 1`: `I(x, y) = x 0`. -/
@[simp] theorem oddBasicInvariant_one (x : Fin 1 → K) (y : Fin 0 → K) :
    oddBasicInvariant x y = x 0 := by simp [oddBasicInvariant]
/-- Explicit benchmark formula for `oddBasicInvariant` at `n = 3`: `I = x 0 * y 1 + y 0 * x 2`. -/
theorem oddBasicInvariant_three (x : Fin 3 → K) (y : Fin 2 → K) :
    oddBasicInvariant x y = x 0 * y 1 + y 0 * x 2 := by
  rw [oddBasicInvariant_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, mul_zero, mul_one,
    show Finset.univ.filter (fun t : Fin 1 ↦ t.1 < 0) = ∅ by decide,
    show Finset.univ.filter (fun t : Fin 1 ↦ 0 ≤ t.1) = {0} by decide,
    show Finset.univ.filter (fun t : Fin 1 ↦ t.1 < 1) = {0} by decide,
    show Finset.univ.filter (fun t : Fin 1 ↦ 1 ≤ t.1) = ∅ by decide,
    Finset.prod_empty, Finset.prod_singleton, one_mul]; rfl
private theorem oddBasicInvariant_eq_dotProduct (x : Fin n → K) (y : Fin (n - 1) → K) :
    oddBasicInvariant x y = x ⬝ᵥ oddInvariantWeight y := by
  have hinj : Function.Injective (fun s : Fin ((n + 1) / 2) ↦ (⟨2 * s.1, by omega⟩ : Fin n)) :=
    fun a b h ↦ Fin.ext (by have := Fin.mk.inj h; omega)
  let emb : Fin ((n + 1) / 2) ↪ Fin n := ⟨fun s ↦ ⟨2 * s.1, by omega⟩, hinj⟩
  rw [oddBasicInvariant_def, dotProduct,
    ← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _), Finset.sum_map]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    let idx : Fin n := ⟨2 * s.1, by omega⟩; change _ = x idx * oddInvariantWeight y idx
    have hev : Even idx.1 := ⟨s.1, by dsimp [idx]; omega⟩
    have hdiv : idx.1 / 2 = s.1 := by dsimp [idx]; omega
    unfold oddInvariantWeight; split_ifs; rw [hdiv]; dsimp [idx]; ring
  · intro i _ hi
    have hnot : ¬ Even i.1 := fun ⟨s, hs⟩ ↦ hi <| Finset.mem_map.mpr
      ⟨⟨s, by omega⟩, Finset.mem_univ _, Fin.ext (by change 2 * s = i.1; omega)⟩
    simp [oddInvariantWeight, hnot]
private theorem coadjointXShift_dotProduct_skew (y : Fin (n - 1) → K) (α β : Fin n → K) :
    coadjointXShift α y ⬝ᵥ β = -(α ⬝ᵥ coadjointXShift β y) := by
  have hvec : ∀ γ : Fin n → K, coadjointXShift γ y = γ ᵥ* coadjointMatrixT y := fun γ ↦ by
    simpa using xCoord_coadjointRep_inv_elem_eq_vecMul γ 0 (0 : Fin (n - 1) → K) y
  have hT : coadjointMatrixT y = -(coadjointMatrixT y)ᵀ :=
    neg_eq_iff_eq_neg.mp (transpose_coadjointMatrixT y).symm
  have hmul : coadjointMatrixT y *ᵥ β = -(β ᵥ* coadjointMatrixT y) := by
    conv_lhs => rw [hT, Matrix.neg_mulVec, Matrix.mulVec_transpose]
  rw [hvec α, hvec β, ← Matrix.dotProduct_mulVec, hmul, dotProduct_neg]
private theorem coadjointXShift_oddInvariantWeight_eq_zero (hn : Odd n) (y : Fin (n - 1) → K) :
    coadjointXShift (oddInvariantWeight y) y = 0 := by
  ext i; simp only [Pi.zero_apply, coadjointXShift_def]; rcases Nat.even_or_odd i.1 with hev | hodd
  · have h1 : (if h : 0 < i.1 then oddInvariantWeight y ⟨i.1 - 1, by omega⟩ *
        y ⟨i.1 - 1, by omega⟩ else 0) = 0 := by
      split_ifs with h
      · simp [oddInvariantWeight, show ¬ Even (i.1 - 1) by rw [Nat.even_iff] at hev ⊢; omega]
      · rfl
    have h2 : (if h : i.1 + 1 < n then oddInvariantWeight y ⟨i.1 + 1, by omega⟩ *
        y ⟨i.1, by omega⟩ else 0) = 0 := by
      split_ifs with h
      · simp [oddInvariantWeight, show ¬ Even (i.1 + 1) by rw [Nat.even_iff] at hev ⊢; omega]
      · rfl
    rw [h1, h2, sub_zero]
  · rcases hn with ⟨d, rfl⟩; rcases hodd with ⟨r, hr⟩
    have hrd : r < d := by have := i.2; omega
    simp only [show 0 < i.1 by omega, show i.1 + 1 < 2 * d + 1 by omega, ↓reduceDIte]
    have hevL : Even (i.1 - 1) := by rw [Nat.even_iff]; omega
    have hevR : Even (i.1 + 1) := by rw [Nat.even_iff]; omega
    simp only [oddInvariantWeight, hevL, hevR, ↓reduceIte,
      show (i.1 - 1) / 2 = r by omega, show (i.1 + 1) / 2 = r + 1 by omega]
    let rFin : Fin ((2 * d + 1 - 1) / 2) := ⟨r, by omega⟩
    have hsetL : Finset.univ.filter (fun t : Fin ((2 * d + 1 - 1) / 2) ↦ t.1 < r + 1) =
        insert rFin (Finset.univ.filter (fun t : Fin ((2 * d + 1 - 1) / 2) ↦ t.1 < r)) := by
      ext t; simp [Fin.ext_iff, rFin]; omega
    have hsetR : Finset.univ.filter (fun t : Fin ((2 * d + 1 - 1) / 2) ↦ r ≤ t.1) =
        insert rFin (Finset.univ.filter (fun t : Fin ((2 * d + 1 - 1) / 2) ↦ r + 1 ≤ t.1)) := by
      ext t; simp [Fin.ext_iff, rFin]; omega
    rw [hsetL, Finset.prod_insert (by simp [rFin]), hsetR, Finset.prod_insert (by simp [rFin]),
      show (⟨i.1 - 1, by omega⟩ : Fin (2 * d + 1 - 1)) = ⟨2 * rFin.1, by omega⟩
        from Fin.ext (by dsimp [rFin]; omega),
      show (⟨i.1, by omega⟩ : Fin (2 * d + 1 - 1)) = ⟨2 * rFin.1 + 1, by omega⟩
        from Fin.ext (by dsimp [rFin]; omega)]; ring
private def oddBasicInvariantLinearMap (y : Fin (n - 1) → K) : (Fin n → K) →ₗ[K] K where
  toFun x := oddBasicInvariant x y
  map_add' x₁ x₂ := by simp only [oddBasicInvariant_eq_dotProduct, add_dotProduct]
  map_smul' c x := by simp [oddBasicInvariant_eq_dotProduct]
@[simp] private theorem oddBasicInvariantLinearMap_apply (y : Fin (n - 1) → K) (x : Fin n → K) :
    oddBasicInvariantLinearMap y x = oddBasicInvariant x y := rfl
/-- When `Odd n`, `oddBasicInvariant` vanishes on `coadjointXShift α y` over any `CommRing K`. -/
theorem oddBasicInvariant_coadjointXShift (hn : Odd n) (α : Fin n → K) (y : Fin (n - 1) → K) :
    oddBasicInvariant (coadjointXShift α y) y = 0 := by
  rw [oddBasicInvariant_eq_dotProduct, coadjointXShift_dotProduct_skew,
    coadjointXShift_oddInvariantWeight_eq_zero hn, dotProduct_zero, neg_zero]
/-- When `Odd n`, `oddBasicInvariant` is invariant under `coadjointRep n K g` over `CommRing K`. -/
theorem oddBasicInvariant_coadjointRep (hn : Odd n) (g : TwoDiagonalGroup n K)
    (F : TwoDiagonalDual n K) :
    oddBasicInvariant (xCoord (coadjointRep n K g F)) (yCoord (coadjointRep n K g F)) =
      oddBasicInvariant (xCoord F) (yCoord F) := by
  rw [yCoord_coadjointRep]; have hx : xCoord (coadjointRep n K g F) =
      xCoord F - coadjointXShift (alphaCoord g) (yCoord F) := by
    conv_lhs => rw [← elem_alphaCoord_betaCoord g, ← dualElem_xCoord_yCoord F,
      coadjointRep_elem_dualElem, xCoord_dualElem]
    rfl
  rw [hx, ← oddBasicInvariantLinearMap_apply, map_sub, oddBasicInvariantLinearMap_apply,
    oddBasicInvariantLinearMap_apply, oddBasicInvariant_coadjointXShift hn, sub_zero]
/-- Well-defined value of `oddBasicInvariant` on a coadjoint orbit `Ω` when `Odd n`. -/
def orbitOddBasicInvariant (hn : Odd n) (Ω : CoadjointOrbit n K) : K :=
  Quotient.lift (fun F ↦ oddBasicInvariant (xCoord F) (yCoord F))
    (fun _ _ h ↦ by rcases h with ⟨g, hg⟩; rw [← hg, oddBasicInvariant_coadjointRep hn]) Ω
@[simp, grind =] theorem orbitOddBasicInvariant_mkCoadjointOrbit (hn : Odd n)
    (F : TwoDiagonalDual n K) :
    orbitOddBasicInvariant hn (mkCoadjointOrbit F) = oddBasicInvariant (xCoord F) (yCoord F) := by
  rfl
end OddInvariantRing
section BasicOddField
variable {n : ℕ} {K : Type*} [Field K]
private theorem alpha_even_eq_zero_of_zero_at_zero {y : Fin (n - 1) → K}
    (hy : ∀ j, y j ≠ 0) {α : Fin n → K} (hα : coadjointXShift α y = 0)
    (h0 : (hpos : 0 < n) → α ⟨0, hpos⟩ = 0) : ∀ s : ℕ, (hs : 2 * s < n) → α ⟨2 * s, hs⟩ = 0
  | 0, hs => h0 hs
  | s + 1, _ => by
    have ih := alpha_even_eq_zero_of_zero_at_zero hy hα h0 s (by omega)
    have hmid := congrFun hα ⟨2 * s + 1, by omega⟩
    simp only [coadjointXShift_def, show 0 < 2 * s + 1 by omega,
      show 2 * s + 1 + 1 < n by omega, ↓reduceDIte, Pi.zero_apply] at hmid
    have h1 : (⟨2 * s + 1 - 1, by omega⟩ : Fin n) = ⟨2 * s, by omega⟩ := rfl
    rw [h1, ih, zero_mul, zero_sub, neg_eq_zero] at hmid
    exact (mul_eq_zero.mp hmid).resolve_right (hy ⟨2 * s + 1, by omega⟩)
private theorem oddInvariantWeight_zero_eq (hn : Odd n) (y : Fin (n - 1) → K) :
    oddInvariantWeight y ⟨0, hn.pos⟩ =
      ∏ t : Fin ((n - 1) / 2), y ⟨2 * t.1 + 1, by omega⟩ := by simp [oddInvariantWeight]
private theorem oddInvariantWeight_zero_ne_zero (hn : Odd n) {y : Fin (n - 1) → K}
    (hy : ∀ j, y j ≠ 0) : oddInvariantWeight y ⟨0, hn.pos⟩ ≠ 0 := by
  rw [oddInvariantWeight_zero_eq hn]; exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hy _
private theorem ker_coadjointXShiftLinearMap_of_odd (hn : Odd n) {y : Fin (n - 1) → K}
    (hy : ∀ j, y j ≠ 0) :
    LinearMap.ker (coadjointXShiftLinearMap y) = K ∙ oddInvariantWeight y := by
  refine le_antisymm (fun α hα ↦ ?_) ?_
  · rw [LinearMap.mem_ker, coadjointXShiftLinearMap_apply] at hα
    let c := α ⟨0, hn.pos⟩ / oddInvariantWeight y ⟨0, hn.pos⟩
    have hw0 := oddInvariantWeight_zero_ne_zero hn hy
    have hsub : coadjointXShift (α - c • oddInvariantWeight y) y = 0 := by
      change coadjointXShiftLinearMap y (α - c • oddInvariantWeight y) = 0
      rw [map_sub, map_smul, coadjointXShiftLinearMap_apply, coadjointXShiftLinearMap_apply, hα,
        coadjointXShift_oddInvariantWeight_eq_zero hn, smul_zero, sub_zero]
    have hzero : α - c • oddInvariantWeight y = 0 := by
      ext i; rcases Nat.even_or_odd i.1 with ⟨s, hs⟩ | ⟨k, hk⟩
      · have hs' : 2 * s < n := by have := i.2; omega
        rw [show i = ⟨2 * s, hs'⟩ from Fin.ext (by dsimp; omega)]
        exact alpha_even_eq_zero_of_zero_at_zero hy hsub (fun _ ↦ by
          change α ⟨0, hn.pos⟩ - c * oddInvariantWeight y ⟨0, hn.pos⟩ = 0
          simp [c, div_mul_cancel₀ _ hw0]) s hs'
      · have hk' : 2 * k + 1 < n := by have := i.2; omega
        rw [show i = ⟨2 * k + 1, hk'⟩ from Fin.ext hk]
        exact alpha_odd_eq_zero_of_coadjointXShift_eq_zero hy hsub k hk'
    exact Submodule.mem_span_singleton.mpr ⟨c, (eq_of_sub_eq_zero hzero).symm⟩
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, coadjointXShiftLinearMap_apply]
    exact coadjointXShift_oddInvariantWeight_eq_zero hn y
private theorem finrank_range_coadjointXShiftLinearMap_of_odd (hn : Odd n) {y : Fin (n - 1) → K}
    (hy : ∀ j, y j ≠ 0) :
    Module.finrank K (LinearMap.range (coadjointXShiftLinearMap y)) = n - 1 := by
  have hker : Module.finrank K (LinearMap.ker (coadjointXShiftLinearMap y)) = 1 := by
    rw [ker_coadjointXShiftLinearMap_of_odd hn hy]
    exact finrank_span_singleton (fun h ↦ oddInvariantWeight_zero_ne_zero hn hy (congrFun h _))
  have hrn := LinearMap.finrank_range_add_finrank_ker (coadjointXShiftLinearMap y)
  rw [hker, Module.finrank_pi, Fintype.card_fin] at hrn; have := hn.pos; omega
private theorem range_coadjointXShiftLinearMap_of_odd (hn : Odd n) {y : Fin (n - 1) → K}
    (hy : ∀ j, y j ≠ 0) : LinearMap.range (coadjointXShiftLinearMap y) =
      LinearMap.ker (oddBasicInvariantLinearMap y) := by
  have hle : LinearMap.range (coadjointXShiftLinearMap y) ≤
      LinearMap.ker (oddBasicInvariantLinearMap y) := by
    rintro _ ⟨α, rfl⟩; simp [oddBasicInvariant_coadjointXShift hn]
  have hinv_surj : Function.Surjective (oddBasicInvariantLinearMap y) := fun v ↦ by
    let p := oddInvariantWeight y ⟨0, hn.pos⟩; refine ⟨Pi.single ⟨0, hn.pos⟩ (v / p), ?_⟩
    rw [oddBasicInvariantLinearMap_apply, oddBasicInvariant_eq_dotProduct, dotProduct,
      Finset.sum_eq_single ⟨0, hn.pos⟩]
    · simp [p, div_mul_cancel₀ _ (oddInvariantWeight_zero_ne_zero hn hy)]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  have hinv_ker_dim : Module.finrank K (LinearMap.ker (oddBasicInvariantLinearMap y)) = n - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (oddBasicInvariantLinearMap y)
    rw [LinearMap.range_eq_top.mpr hinv_surj, finrank_top, Module.finrank_self,
      Module.finrank_pi, Fintype.card_fin] at hrn; have := hn.pos; omega
  exact Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_range_coadjointXShiftLinearMap_of_odd hn hy).trans hinv_ker_dim.symm)
/-- When `Odd n` and every `y j` is nonzero over a field `K`, `dualElem x y` and `dualElem x' y`
lie in the same coadjoint orbit iff `oddBasicInvariant x y = oddBasicInvariant x' y`. -/
theorem mkCoadjointOrbit_dualElem_eq_iff_of_odd (hn : Odd n) {y : Fin (n - 1) → K}
    (hy : ∀ j : Fin (n - 1), y j ≠ 0) (x x' : Fin n → K) :
    mkCoadjointOrbit (dualElem x y) = mkCoadjointOrbit (dualElem x' y) ↔
      oddBasicInvariant x y = oddBasicInvariant x' y := by
  rw [mkCoadjointOrbit_eq_iff_coords]; simp only [yCoord_dualElem, xCoord_dualElem, true_and]
  have hmem : (∃ α : Fin n → K, x' = x + coadjointXShift α y) ↔
      x' - x ∈ LinearMap.range (coadjointXShiftLinearMap y) :=
    ⟨fun ⟨α, hα⟩ ↦ ⟨α, by simp [hα]⟩, fun ⟨α, hα⟩ ↦ ⟨α, eq_add_of_sub_eq' (by simpa using hα.symm)⟩⟩
  rw [hmem, range_coadjointXShiftLinearMap_of_odd hn hy, LinearMap.mem_ker, map_sub, sub_eq_zero,
    oddBasicInvariantLinearMap_apply, oddBasicInvariantLinearMap_apply, eq_comm]
/-- Canonical representative of a basic coadjoint orbit for odd `n` with `y`-coordinates `y` and
invariant value `v`, supported in `x`-coordinates solely at index `0`. -/
noncomputable def basicOddRepElem (y : Fin (n - 1) → K) (v : K) : TwoDiagonalDual n K :=
  dualElem (if h : 0 < n then
    Pi.single ⟨0, h⟩ (v / ∏ t : Fin ((n - 1) / 2), y ⟨2 * t.1 + 1, by omega⟩) else 0) y
/-- Unfolding identity for `basicOddRepElem`. -/
theorem basicOddRepElem_def (y : Fin (n - 1) → K) (v : K) :
    basicOddRepElem y v = dualElem (if h : 0 < n then
      Pi.single ⟨0, h⟩ (v / ∏ t : Fin ((n - 1) / 2), y ⟨2 * t.1 + 1, by omega⟩) else 0) y := by rfl
/-- `yCoord` of `basicOddRepElem y v` is `y`. -/
@[simp, grind =] theorem yCoord_basicOddRepElem (y : Fin (n - 1) → K) (v : K) :
    yCoord (basicOddRepElem y v) = y := by simp [basicOddRepElem]
/-- At index `0` (`0 < n`), `xCoord (basicOddRepElem y v)` equals `v / ∏_t y_{2t + 1}`. -/
theorem xCoord_basicOddRepElem_zero (h : 0 < n) (y : Fin (n - 1) → K) (v : K) :
    xCoord (basicOddRepElem y v) ⟨0, h⟩ =
      v / ∏ t : Fin ((n - 1) / 2), y ⟨2 * t.1 + 1, by omega⟩ := by simp [basicOddRepElem, h]
/-- At nonzero indices `i ≠ 0`, `xCoord (basicOddRepElem y v) i = 0`. -/
theorem xCoord_basicOddRepElem_ne_zero {i : Fin n} (hi : i.1 ≠ 0) (y : Fin (n - 1) → K) (v : K) :
    xCoord (basicOddRepElem y v) i = 0 := by
  have hpos : 0 < n := Nat.zero_lt_of_lt i.2
  have hne : i ≠ ⟨0, hpos⟩ := fun he ↦ hi (congrArg Fin.val he)
  simp [basicOddRepElem, hpos, Pi.single_eq_of_ne hne]
/-- For odd `n` and nonzero `y`, `oddBasicInvariant` on `basicOddRepElem y v` equals `v`. -/
@[simp] theorem oddBasicInvariant_basicOddRepElem (hn : Odd n) {y : Fin (n - 1) → K}
    (hy : ∀ j : Fin (n - 1), y j ≠ 0) (v : K) :
    oddBasicInvariant (xCoord (basicOddRepElem y v)) y = v := by
  rw [oddBasicInvariant_eq_dotProduct, dotProduct, Finset.sum_eq_single ⟨0, hn.pos⟩]
  · rw [xCoord_basicOddRepElem_zero hn.pos, oddInvariantWeight_zero_eq hn]
    exact div_mul_cancel₀ v (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hy _)
  · intro i _ hi; rw [xCoord_basicOddRepElem_ne_zero (fun he ↦ hi (Fin.ext he)), zero_mul]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
/-- The basic coadjoint orbit for odd `n` with `y`-coordinate `y` and invariant value `v`. -/
noncomputable def basicOddOrbit (y : Fin (n - 1) → K) (v : K) : CoadjointOrbit n K :=
  mkCoadjointOrbit (basicOddRepElem y v)
/-- Unfolding identity for `basicOddOrbit`. -/
theorem basicOddOrbit_def (y : Fin (n - 1) → K) (v : K) :
    basicOddOrbit y v = mkCoadjointOrbit (basicOddRepElem y v) := by rfl
@[simp, grind =] theorem orbitYCoord_basicOddOrbit (y : Fin (n - 1) → K) (v : K) :
    orbitYCoord (basicOddOrbit y v) = y := by simp [basicOddOrbit]
@[simp] theorem orbitOddBasicInvariant_basicOddOrbit (hn : Odd n) {y : Fin (n - 1) → K}
    (hy : ∀ j : Fin (n - 1), y j ≠ 0) (v : K) :
    orbitOddBasicInvariant hn (basicOddOrbit y v) = v := by
  simp [basicOddOrbit, oddBasicInvariant_basicOddRepElem hn hy]
/-- Bijection between invariant values `v : K` and coadjoint orbits with `orbitYCoord Ω = y` when
`Odd n` and `∀ j, y j ≠ 0`. -/
noncomputable def basicOddOrbitEquiv (hn : Odd n) {y : Fin (n - 1) → K}
    (hy : ∀ j : Fin (n - 1), y j ≠ 0) : K ≃ {Ω : CoadjointOrbit n K // orbitYCoord Ω = y} where
  toFun v := ⟨basicOddOrbit y v, orbitYCoord_basicOddOrbit y v⟩
  invFun Ω := orbitOddBasicInvariant hn Ω.1
  left_inv v := orbitOddBasicInvariant_basicOddOrbit hn hy v
  right_inv := fun ⟨Ω, hΩ⟩ ↦ Subtype.ext <| by
    dsimp only; rcases mkCoadjointOrbit_surjective n K Ω with ⟨F, rfl⟩
    rw [orbitYCoord_mkCoadjointOrbit] at hΩ
    rw [basicOddOrbit_def, orbitOddBasicInvariant_mkCoadjointOrbit,
      ← dualElem_xCoord_yCoord (basicOddRepElem y _), ← dualElem_xCoord_yCoord F,
      yCoord_basicOddRepElem, hΩ, mkCoadjointOrbit_dualElem_eq_iff_of_odd hn hy,
      oddBasicInvariant_basicOddRepElem hn hy, xCoord_dualElem, yCoord_dualElem]
/-- Every basic coadjoint orbit for odd `n` has intrinsic geometric dimension `n - 1`. -/
theorem coadjointOrbitDim_of_isBasic_of_odd (hn : Odd n) {Ω : CoadjointOrbit n K}
    (hΩ : IsBasicCoadjointOrbit Ω) : coadjointOrbitDim Ω = n - 1 := by
  rw [coadjointOrbitDim_eq_finrank_range, finrank_range_coadjointXShiftLinearMap_of_odd hn hΩ]
/-- Dimension of `basicOddOrbit y v` when `Odd n` and `∀ j, y j ≠ 0`. -/
theorem coadjointOrbitDim_basicOddOrbit (hn : Odd n) {y : Fin (n - 1) → K}
    (hy : ∀ j : Fin (n - 1), y j ≠ 0) (v : K) : coadjointOrbitDim (basicOddOrbit y v) = n - 1 :=
  coadjointOrbitDim_of_isBasic_of_odd hn (by simpa [IsBasicCoadjointOrbit] using hy)
end BasicOddField
/-! ### 3. General Orbit Classification & Product of Basic Orbits -/
section BlockSplitting
variable {n : ℕ} {K : Type*} [CommRing K]
private def isYZeroBoundary (y : Fin (n - 1) → K) (x : Fin (n + 1)) : Prop :=
  x = 0 ∨ x = Fin.last n ∨ ∃ j : Fin (n - 1), x.1 = j.1 + 1 ∧ y j = 0
/-- The ordered partition `P : Composition n` associated to `y : Fin (n - 1) → K` whose internal
dividers in `Fin (n + 1)` are `{⟨j + 1, _⟩ | y j = 0}`. -/
noncomputable def yZeroComposition (y : Fin (n - 1) → K) : Composition n :=
  have _ : DecidablePred (isYZeroBoundary y) := Classical.decPred _
  (compositionEquiv n).symm
    { boundaries := Finset.univ.filter (isYZeroBoundary y)
      zero_mem := by simp [isYZeroBoundary], getLast_mem := by simp [isYZeroBoundary] }
private theorem boundaries_yZeroComposition (y : Fin (n - 1) → K) :
    (compositionEquiv n (yZeroComposition y)).boundaries =
      @Finset.filter (Fin (n + 1)) (isYZeroBoundary y) (Classical.decPred _) Finset.univ := by
  change (compositionEquiv n ((compositionEquiv n).symm _)).boundaries = _
  rw [(compositionEquiv n).apply_symm_apply]
/-- An interior point `j + 1` belongs to the boundaries of `yZeroComposition y` iff `y j = 0`. -/
@[simp] theorem mem_boundaries_yZeroComposition_iff (y : Fin (n - 1) → K) (j : Fin (n - 1)) :
    (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈
      (compositionEquiv n (yZeroComposition y)).boundaries ↔ y j = 0 := by
  rw [boundaries_yZeroComposition]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change isYZeroBoundary y ⟨j.1 + 1, by omega⟩ ↔ y j = 0; unfold isYZeroBoundary
  refine ⟨?_, fun hy ↦ Or.inr (Or.inr ⟨j, rfl, hy⟩)⟩
  rintro (h0 | hlast | ⟨j', hj', hy⟩)
  · have := congrArg Fin.val h0; dsimp at this; omega
  · have := congrArg Fin.val hlast; dsimp at this; omega
  · dsimp at hj'; have hjeq : j = j' := Fin.ext (by omega); exact hjeq ▸ hy
private theorem mem_boundaries_iff_exists_sizeUpTo (P : Composition n) (x : Fin (n + 1)) :
    x ∈ (compositionEquiv n P).boundaries ↔ ∃ s : Fin (P.length + 1), P.sizeUpTo s.1 = x.1 := by
  simp [compositionEquiv, Composition.boundaries, Composition.boundary, Fin.ext_iff]
private theorem not_mem_boundaries_iff_exists_blockBetaIndex (P : Composition n)
    (j : Fin (n - 1)) :
    (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∉ (compositionEquiv n P).boundaries ↔
      ∃ (r : Fin P.length) (j' : Fin (P.blocksFun r - 1)), blockBetaIndex P r j' = j := by
  rw [mem_boundaries_iff_exists_sizeUpTo]; refine ⟨fun hnot ↦ ?_, ?_⟩
  · let k₀ : Fin n := ⟨j.1, by omega⟩; let r : Fin P.length := P.index k₀
    have hle : P.sizeUpTo r.1 ≤ j.1 := P.sizeUpTo_index_le k₀
    have hlt : j.1 < P.sizeUpTo (r.1 + 1) := by simpa using P.lt_sizeUpTo_index_succ k₀
    have hne : P.sizeUpTo (r.1 + 1) ≠ j.1 + 1 := fun he ↦ hnot ⟨⟨r.1 + 1, by omega⟩, he⟩
    have hsucc := P.sizeUpTo_succ' r
    exact ⟨r, ⟨j.1 - P.sizeUpTo r.1, by omega⟩, by ext; rw [coe_blockBetaIndex]; dsimp; omega⟩
  · rintro ⟨r, j', rfl⟩ ⟨s, hs⟩
    change P.sizeUpTo s.1 = (blockBetaIndex P r j').1 + 1 at hs; rw [coe_blockBetaIndex] at hs
    have hsucc := P.sizeUpTo_succ' r; have hj' := j'.2
    rcases le_or_gt s.1 r.1 with hsr | hrs
    · have := P.monotone_sizeUpTo hsr; omega
    · have := P.monotone_sizeUpTo (show r.1 + 1 ≤ s.1 by omega); omega
/-- Within every block `r` of `P = yZeroComposition y`, `y (blockBetaIndex P r j)` is nonzero. -/
theorem apply_blockBetaIndex_ne_zero (y : Fin (n - 1) → K)
    (r : Fin (yZeroComposition y).length) (j : Fin ((yZeroComposition y).blocksFun r - 1)) :
    y (blockBetaIndex (yZeroComposition y) r j) ≠ 0 := fun h0 ↦
  (not_mem_boundaries_iff_exists_blockBetaIndex (yZeroComposition y) _).mpr ⟨r, j, rfl⟩
    ((mem_boundaries_yZeroComposition_iff y _).mpr h0)
/-- Exact characterization of `yZeroComposition y = P` in terms of the zero locus of `y`. -/
theorem yZeroComposition_eq_iff (y : Fin (n - 1) → K) (P : Composition n) :
    yZeroComposition y = P ↔ ∀ j : Fin (n - 1),
      (y j = 0 ↔ (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ (compositionEquiv n P).boundaries) := by
  rw [← (compositionEquiv n).injective.eq_iff, CompositionAsSet.ext_iff, Finset.ext_iff]
  refine ⟨fun h j ↦ by rw [← mem_boundaries_yZeroComposition_iff, h], fun h x ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; simp [(compositionEquiv n P).zero_mem, (compositionEquiv n _).zero_mem]
  · by_cases hxl : x = Fin.last n
    · subst hxl; simp [(compositionEquiv n P).getLast_mem, (compositionEquiv n _).getLast_mem]
    · have hx1 : 0 < x.1 := Nat.pos_of_ne_zero fun he ↦ hx0 (Fin.ext he)
      have hxn : x.1 < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x.2) fun he ↦ hxl (Fin.ext he)
      let j : Fin (n - 1) := ⟨x.1 - 1, by omega⟩
      rw [show x = ⟨j.1 + 1, by omega⟩ from Fin.ext (by dsimp [j]; omega),
        mem_boundaries_yZeroComposition_iff, h j]
/-- Ordered partition `orbitComposition Ω : Composition n` attached to a coadjoint orbit `Ω`. -/
noncomputable def orbitComposition (Ω : CoadjointOrbit n K) : Composition n :=
  yZeroComposition (orbitYCoord Ω)
/-- Unfolding identity for `orbitComposition`. -/
theorem orbitComposition_def (Ω : CoadjointOrbit n K) :
    orbitComposition Ω = yZeroComposition (orbitYCoord Ω) := by rfl
/-- Evaluating `orbitComposition` on `mkCoadjointOrbit F` gives `yZeroComposition (yCoord F)`. -/
@[simp, grind =] theorem orbitComposition_mkCoadjointOrbit (F : TwoDiagonalDual n K) :
    orbitComposition (mkCoadjointOrbit F) = yZeroComposition (yCoord F) := by rfl
/-- Restriction of `F : TwoDiagonalDual n K` to the `r`-th block of `P : Composition n`. -/
def blockDualSlice (P : Composition n) (F : TwoDiagonalDual n K) (r : Fin P.length) :
    TwoDiagonalDual (P.blocksFun r) K :=
  dualElem (fun i ↦ xCoord F (P.embedding r i)) (fun j ↦ yCoord F (blockBetaIndex P r j))
/-- Unfolding identity for `blockDualSlice`. -/
theorem blockDualSlice_def (P : Composition n) (F : TwoDiagonalDual n K) (r : Fin P.length) :
    blockDualSlice P F r = dualElem (fun i ↦ xCoord F (P.embedding r i))
      (fun j ↦ yCoord F (blockBetaIndex P r j)) := by rfl
@[simp] theorem xCoord_blockDualSlice (P : Composition n) (F : TwoDiagonalDual n K)
    (r : Fin P.length) (i : Fin (P.blocksFun r)) :
    xCoord (blockDualSlice P F r) i = xCoord F (P.embedding r i) := by simp [blockDualSlice]
@[simp] theorem yCoord_blockDualSlice (P : Composition n) (F : TwoDiagonalDual n K)
    (r : Fin P.length) (j : Fin (P.blocksFun r - 1)) :
    yCoord (blockDualSlice P F r) j = yCoord F (blockBetaIndex P r j) := by simp [blockDualSlice]
/-- Alternating polynomial invariant `I_r` on the `r`-th block of `P : Composition n`. -/
def blockOddInvariant (P : Composition n) (F : TwoDiagonalDual n K) (r : Fin P.length) : K :=
  oddBasicInvariant (fun i ↦ xCoord F (P.embedding r i)) (fun j ↦ yCoord F (blockBetaIndex P r j))
/-- Unfolding identity for `blockOddInvariant`. -/
theorem blockOddInvariant_def (P : Composition n) (F : TwoDiagonalDual n K) (r : Fin P.length) :
    blockOddInvariant P F r = oddBasicInvariant (fun i ↦ xCoord F (P.embedding r i))
      (fun j ↦ yCoord F (blockBetaIndex P r j)) := by rfl
private def HasBoundaryZeros (P : Composition n) (y : Fin (n - 1) → K) : Prop :=
  ∀ j : Fin (n - 1),
    (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ (compositionEquiv n P).boundaries → y j = 0
private theorem hasBoundaryZeros_yZeroComposition (y : Fin (n - 1) → K) :
    HasBoundaryZeros (yZeroComposition y) y :=
  fun j hj ↦ (mem_boundaries_yZeroComposition_iff y j).mp hj
private theorem coadjointXShift_embedding_of_hasBoundaryZeros {P : Composition n}
    {y : Fin (n - 1) → K} (hbd : HasBoundaryZeros P y) (α : Fin n → K) (r : Fin P.length)
    (i : Fin (P.blocksFun r)) :
    coadjointXShift α y (P.embedding r i) =
      coadjointXShift (fun k ↦ α (P.embedding r k)) (fun j ↦ y (blockBetaIndex P r j)) i := by
  rw [coadjointXShift_def, coadjointXShift_def]
  have hbound : P.sizeUpTo (r.1 + 1) ≤ n :=
    (P.monotone_sizeUpTo (Nat.succ_le_of_lt r.2)).trans_eq P.sizeUpTo_length
  have hsucc := P.sizeUpTo_succ' r
  have hval : (P.embedding r i).1 = P.sizeUpTo r.1 + i.1 := by simp
  congr 1
  · by_cases hi0 : 0 < i.1
    · simp only [hi0, show 0 < (P.embedding r i).1 by omega, ↓reduceDIte]
      rw [show (⟨(P.embedding r i).1 - 1, by omega⟩ : Fin n) = P.embedding r ⟨i.1 - 1, by omega⟩
          from Fin.ext (by simp; omega),
        show (⟨(P.embedding r i).1 - 1, by omega⟩ : Fin (n - 1)) =
          blockBetaIndex P r ⟨i.1 - 1, by omega⟩ by ext; rw [coe_blockBetaIndex]; dsimp; omega]
    · simp only [hi0, ↓reduceDIte]; split_ifs with hm0
      · rw [hbd ⟨(P.embedding r i).1 - 1, by omega⟩
          ((mem_boundaries_iff_exists_sizeUpTo P _).mpr ⟨⟨r.1, by omega⟩, by dsimp; omega⟩),
          mul_zero]
      · rfl
  · by_cases hin : i.1 + 1 < P.blocksFun r
    · simp only [hin, show (P.embedding r i).1 + 1 < n by omega, ↓reduceDIte]
      rw [show (⟨(P.embedding r i).1 + 1, by omega⟩ : Fin n) = P.embedding r ⟨i.1 + 1, hin⟩
          from Fin.ext (by simp; omega),
        show (⟨(P.embedding r i).1, by omega⟩ : Fin (n - 1)) = blockBetaIndex P r ⟨i.1, by omega⟩
          by ext; rw [coe_blockBetaIndex]; exact hval]
    · simp only [hin, ↓reduceDIte]; split_ifs with hmn
      · rw [hbd ⟨(P.embedding r i).1, by omega⟩ ((mem_boundaries_iff_exists_sizeUpTo P _).mpr
          ⟨⟨r.1 + 1, by omega⟩, by dsimp; have := i.2; omega⟩), mul_zero]
      · rfl
/-- When `yCoord F` vanishes at the internal boundaries of `P`, `blockDualSlice P · r` intertwines
`coadjointRep n K` with `coadjointRep (P.blocksFun r) K` via `blockProjHom P`. -/
theorem blockDualSlice_coadjointRep {P : Composition n} {F : TwoDiagonalDual n K}
    (hbd : ∀ j : Fin (n - 1),
      (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ (compositionEquiv n P).boundaries → yCoord F j = 0)
    (g : TwoDiagonalGroup n K) (r : Fin P.length) :
    blockDualSlice P (coadjointRep n K g F) r =
      coadjointRep (P.blocksFun r) K (blockProjHom P g r) (blockDualSlice P F r) := by
  refine TwoDiagonalDual.ext_coord (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · rw [xCoord_blockDualSlice, blockProjHom_apply, blockDualSlice_def,
      coadjointRep_elem_dualElem, xCoord_dualElem]
    conv_lhs => rw [← elem_alphaCoord_betaCoord g, ← dualElem_xCoord_yCoord F,
      coadjointRep_elem_dualElem, xCoord_dualElem]
    rw [coadjointXShift_embedding_of_hasBoundaryZeros hbd]
  · rw [yCoord_blockDualSlice, yCoord_coadjointRep, yCoord_coadjointRep, yCoord_blockDualSlice]
/-- When `yCoord F` vanishes at the internal boundaries of `P` and `Odd (P.blocksFun r)`,
`blockOddInvariant P · r` is invariant under `coadjointRep n K`. -/
theorem blockOddInvariant_coadjointRep {P : Composition n} {F : TwoDiagonalDual n K}
    (hbd : ∀ j : Fin (n - 1),
      (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ (compositionEquiv n P).boundaries → yCoord F j = 0)
    {r : Fin P.length} (hr : Odd (P.blocksFun r)) (g : TwoDiagonalGroup n K) :
    blockOddInvariant P (coadjointRep n K g F) r = blockOddInvariant P F r := by
  have heq : ∀ G : TwoDiagonalDual n K, blockOddInvariant P G r =
      oddBasicInvariant (xCoord (blockDualSlice P G r)) (yCoord (blockDualSlice P G r)) :=
    fun _ ↦ by simp [blockOddInvariant, blockDualSlice]
  rw [heq, heq, blockDualSlice_coadjointRep hbd, oddBasicInvariant_coadjointRep hr]
private def blockXEquiv (P : Composition n) :
    (Fin n → K) ≃ₗ[K] (∀ r : Fin P.length, Fin (P.blocksFun r) → K) where
  toFun x r i := x (P.embedding r i)
  invFun xs k := xs (P.blocksFinEquiv.symm k).1 (P.blocksFinEquiv.symm k).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := funext fun k ↦ by
    change x (P.blocksFinEquiv (P.blocksFinEquiv.symm k)) = x k
    rw [P.blocksFinEquiv.apply_symm_apply]
  right_inv xs := funext fun r ↦ funext fun i ↦ by dsimp only; rw [show
    P.blocksFinEquiv.symm (P.embedding r i) = ⟨r, i⟩ from P.blocksFinEquiv.symm_apply_apply ⟨r, i⟩]
private theorem range_coadjointXShiftLinearMap_equiv_pi {P : Composition n}
    {y : Fin (n - 1) → K} (hbd : HasBoundaryZeros P y) :
    Nonempty (LinearMap.range (coadjointXShiftLinearMap y) ≃ₗ[K] ∀ r : Fin P.length,
      LinearMap.range (coadjointXShiftLinearMap (fun j ↦ y (blockBetaIndex P r j)))) := ⟨{
    toFun := fun z r ↦ ⟨blockXEquiv P z.1 r, by
      rcases z.2 with ⟨α, hα⟩; refine ⟨blockXEquiv P α r, funext fun i ↦ ?_⟩
      change coadjointXShift (fun k ↦ α (P.embedding r k)) _ i = z.1 (P.embedding r i)
      rw [← coadjointXShift_embedding_of_hasBoundaryZeros hbd, ← hα]; rfl⟩
    invFun := fun zs ↦ ⟨(blockXEquiv P).symm (fun r ↦ (zs r).1), by
      choose αs hαs using fun r ↦ (zs r).2
      refine ⟨(blockXEquiv P).symm αs, (blockXEquiv P).injective ?_⟩; ext r i
      change coadjointXShift ((blockXEquiv P).symm αs) y (P.embedding r i) =
        blockXEquiv P ((blockXEquiv P).symm (fun r ↦ (zs r).1)) r i
      rw [coadjointXShift_embedding_of_hasBoundaryZeros hbd, (blockXEquiv P).apply_symm_apply,
        show (fun k ↦ (blockXEquiv P).symm αs (P.embedding r k)) = αs r from
          congrFun ((blockXEquiv P).apply_symm_apply αs) r]; exact congrFun (hαs r) i⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := fun z ↦ Subtype.ext ((blockXEquiv P).symm_apply_apply z.1)
    right_inv := fun zs ↦ funext fun r ↦ Subtype.ext
      (congrFun ((blockXEquiv P).apply_symm_apply (fun s ↦ (zs s).1)) r) }⟩
private def glueYAux (P : Composition n) (w : ∀ r : Fin P.length, TwoDiagonalDual (P.blocksFun r) K)
    (p : Σ r : Fin P.length, Fin (P.blocksFun r)) : K :=
  if h : p.2.1 + 1 < P.blocksFun p.1 then yCoord (w p.1) ⟨p.2.1, by omega⟩ else 0
/-- Glues block functionals into `TwoDiagonalDual n K` with `y` vanishing at boundaries of `P`. -/
noncomputable def blockDualGlue (P : Composition n)
    (w : ∀ r : Fin P.length, TwoDiagonalDual (P.blocksFun r) K) : TwoDiagonalDual n K :=
  dualElem (fun k ↦ xCoord (w (P.blocksFinEquiv.symm k).1) (P.blocksFinEquiv.symm k).2)
    (fun j ↦ glueYAux P w (P.blocksFinEquiv.symm ⟨j.1, by omega⟩))
@[simp] theorem xCoord_blockDualGlue_embedding (P : Composition n)
    (w : ∀ r : Fin P.length, TwoDiagonalDual (P.blocksFun r) K) (r : Fin P.length)
    (i : Fin (P.blocksFun r)) : xCoord (blockDualGlue P w) (P.embedding r i) = xCoord (w r) i := by
  rw [blockDualGlue, xCoord_dualElem, show P.blocksFinEquiv.symm (P.embedding r i) = ⟨r, i⟩
    from P.blocksFinEquiv.symm_apply_apply ⟨r, i⟩]
@[simp] theorem yCoord_blockDualGlue_blockBetaIndex (P : Composition n)
    (w : ∀ r : Fin P.length, TwoDiagonalDual (P.blocksFun r) K) (r : Fin P.length)
    (j : Fin (P.blocksFun r - 1)) :
    yCoord (blockDualGlue P w) (blockBetaIndex P r j) = yCoord (w r) j := by
  rw [blockDualGlue, yCoord_dualElem,
    show P.blocksFinEquiv.symm ⟨(blockBetaIndex P r j).1, by omega⟩ = ⟨r, ⟨j.1, by omega⟩⟩ by
      rw [show (⟨(blockBetaIndex P r j).1, by omega⟩ : Fin n) =
          P.blocksFinEquiv ⟨r, ⟨j.1, by omega⟩⟩ from Fin.ext (by simp [Composition.blocksFinEquiv]),
        P.blocksFinEquiv.symm_apply_apply]]; simp [glueYAux, show j.1 + 1 < P.blocksFun r by omega]
theorem yCoord_blockDualGlue_eq_zero_of_mem_boundaries (P : Composition n)
    (w : ∀ r : Fin P.length, TwoDiagonalDual (P.blocksFun r) K) {j : Fin (n - 1)}
    (hj : (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ (compositionEquiv n P).boundaries) :
    yCoord (blockDualGlue P w) j = 0 := by
  rw [blockDualGlue, yCoord_dualElem]; let p := P.blocksFinEquiv.symm ⟨j.1, by omega⟩
  change glueYAux P w p = 0
  have hnot : ¬ (p.2.1 + 1 < P.blocksFun p.1) := fun hlt ↦ by
    have heq : P.blocksFinEquiv p = ⟨j.1, by omega⟩ := P.blocksFinEquiv.apply_symm_apply _
    have hval : P.sizeUpTo p.1.1 + p.2.1 = j.1 := by
      simpa [Composition.blocksFinEquiv] using congrArg Fin.val heq
    exact (not_mem_boundaries_iff_exists_blockBetaIndex P j).mpr
      ⟨p.1, ⟨p.2.1, by omega⟩, by ext; rw [coe_blockBetaIndex]; omega⟩ hj
  simp [glueYAux, hnot]
private theorem hasBoundaryZeros_blockDualGlue (P : Composition n)
    (w : ∀ r : Fin P.length, TwoDiagonalDual (P.blocksFun r) K) :
    HasBoundaryZeros P (yCoord (blockDualGlue P w)) :=
  fun _ hj ↦ yCoord_blockDualGlue_eq_zero_of_mem_boundaries P w hj
private theorem yCoord_blockDualGlue_eq_of_blocks (P : Composition n)
    (w₁ w₂ : ∀ r : Fin P.length, TwoDiagonalDual (P.blocksFun r) K)
    (h : ∀ r, yCoord (w₁ r) = yCoord (w₂ r)) :
    yCoord (blockDualGlue P w₁) = yCoord (blockDualGlue P w₂) := by
  ext j; by_cases hj : (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ (compositionEquiv n P).boundaries
  · rw [yCoord_blockDualGlue_eq_zero_of_mem_boundaries P _ hj,
      yCoord_blockDualGlue_eq_zero_of_mem_boundaries P _ hj]
  · obtain ⟨r, j', rfl⟩ := (not_mem_boundaries_iff_exists_blockBetaIndex P j).mp hj
    rw [yCoord_blockDualGlue_blockBetaIndex, yCoord_blockDualGlue_blockBetaIndex, h r]
@[simp] theorem blockDualSlice_blockDualGlue (P : Composition n)
    (w : ∀ r : Fin P.length, TwoDiagonalDual (P.blocksFun r) K) (r : Fin P.length) :
    blockDualSlice P (blockDualGlue P w) r = w r :=
  TwoDiagonalDual.ext_coord (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
private theorem blockDualGlue_blockDualSlice {P : Composition n} {F : TwoDiagonalDual n K}
    (hbd : HasBoundaryZeros P (yCoord F)) : blockDualGlue P (blockDualSlice P F) = F := by
  refine TwoDiagonalDual.ext_coord (funext fun k ↦ ?_) (funext fun j ↦ ?_)
  · obtain ⟨⟨r, i⟩, rfl⟩ := P.blocksFinEquiv.surjective k
    change xCoord (blockDualGlue P (blockDualSlice P F)) (P.embedding r i) =
      xCoord F (P.embedding r i); simp
  · by_cases hj : (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ (compositionEquiv n P).boundaries
    · rw [yCoord_blockDualGlue_eq_zero_of_mem_boundaries P _ hj, hbd j hj]
    · obtain ⟨r, j', rfl⟩ := (not_mem_boundaries_iff_exists_blockBetaIndex P j).mp hj; simp
/-- Equivariance of `blockDualGlue P` with respect to `blockProjHom P` and `coadjointRep`. -/
theorem blockDualGlue_coadjointRep (P : Composition n) (g : TwoDiagonalGroup n K)
    (w : ∀ r : Fin P.length, TwoDiagonalDual (P.blocksFun r) K) :
    blockDualGlue P (fun r ↦ coadjointRep (P.blocksFun r) K (blockProjHom P g r) (w r)) =
      coadjointRep n K g (blockDualGlue P w) := by
  have hbdG : HasBoundaryZeros P (yCoord (coadjointRep n K g (blockDualGlue P w))) := by
    rw [yCoord_coadjointRep]; exact hasBoundaryZeros_blockDualGlue P w
  conv_rhs => rw [← blockDualGlue_blockDualSlice hbdG]
  congr 1; ext r; rw [blockDualSlice_coadjointRep (hasBoundaryZeros_blockDualGlue P w),
    blockDualSlice_blockDualGlue]
private theorem mkCoadjointOrbit_eq_iff_blockDualSlice {P : Composition n}
    {F F' : TwoDiagonalDual n K} (hbd : HasBoundaryZeros P (yCoord F)) :
    mkCoadjointOrbit F = mkCoadjointOrbit F' ↔ yCoord F = yCoord F' ∧ ∀ r : Fin P.length,
      mkCoadjointOrbit (blockDualSlice P F r) = mkCoadjointOrbit (blockDualSlice P F' r) := by
  refine ⟨fun h ↦ ?_, fun ⟨hy, hslice⟩ ↦ ?_⟩
  · rcases mkCoadjointOrbit_eq_iff.mp h with ⟨g, rfl⟩
    exact ⟨(yCoord_coadjointRep g F).symm, fun r ↦ by
      rw [blockDualSlice_coadjointRep hbd, mkCoadjointOrbit_coadjointRep]⟩
  · choose gs hgs using fun r ↦ mkCoadjointOrbit_eq_iff.mp (hslice r)
    obtain ⟨g, hg⟩ := blockProjHom_surjective (K := K) P gs
    have hbd' : HasBoundaryZeros P (yCoord F') := hy ▸ hbd
    refine mkCoadjointOrbit_eq_iff.mpr ⟨g, ?_⟩
    rw [← blockDualGlue_blockDualSlice hbd, ← blockDualGlue_blockDualSlice hbd',
      ← blockDualGlue_coadjointRep]; congr 1; ext r; rw [congrFun hg r, hgs r]
end BlockSplitting
/-- Parameter structure classifying coadjoint orbits of `TwoDiagonalGroup n K` by an ordered
partition `P : Composition n`, nonzero block `y`-coordinates, and odd-block invariants. -/
@[ext] structure CoadjointOrbitParam (n : ℕ) (K : Type*) [CommRing K] where
  /-- Ordered partition determined by the zero locus of `y`. -/
  P : Composition n
  /-- Nonzero `y`-coordinates inside each block of `P`. -/
  yBlock : ∀ r : Fin P.length, Fin (P.blocksFun r - 1) → Kˣ
  /-- Alternating invariant values attached to the odd-sized blocks of `P`. -/
  oddInv : {r : Fin P.length // Odd (P.blocksFun r)} → K
section GeneralOrbitClassification
variable {n : ℕ} {K : Type*} [Field K]
/-- Two functionals `F, F' : TwoDiagonalDual n K` over a field `K` lie in the same coadjoint orbit
iff `yCoord F = yCoord F'` and on every odd block `r` of `P = yZeroComposition (yCoord F)` their
block invariants `blockOddInvariant P · r` agree. -/
theorem mkCoadjointOrbit_eq_iff_blockOddInvariant (F F' : TwoDiagonalDual n K) :
    mkCoadjointOrbit F = mkCoadjointOrbit F' ↔ yCoord F = yCoord F' ∧
      ∀ r : Fin (yZeroComposition (yCoord F)).length,
        Odd ((yZeroComposition (yCoord F)).blocksFun r) →
          blockOddInvariant (yZeroComposition (yCoord F)) F r =
            blockOddInvariant (yZeroComposition (yCoord F)) F' r := by
  let P := yZeroComposition (yCoord F)
  rw [mkCoadjointOrbit_eq_iff_blockDualSlice (hasBoundaryZeros_yZeroComposition (yCoord F))]
  refine and_congr_right fun hy ↦ ⟨fun hall r hr ↦ ?_, fun hodd r ↦ ?_⟩
  · rcases mkCoadjointOrbit_eq_iff.mp (hall r) with ⟨g_r, hg_r⟩
    have h1 := oddBasicInvariant_coadjointRep hr g_r (blockDualSlice P F r)
    rw [hg_r] at h1; simpa [blockOddInvariant, blockDualSlice] using h1.symm
  · have hy_nz := apply_blockBetaIndex_ne_zero (yCoord F) r
    rw [blockDualSlice_def, blockDualSlice_def, ← hy]
    rcases Nat.even_or_odd (P.blocksFun r) with hev | hr
    · exact mkCoadjointOrbit_dualElem_eq_of_even hev hy_nz _ _
    · rw [mkCoadjointOrbit_dualElem_eq_iff_of_odd hr hy_nz]
      simpa [blockOddInvariant, hy] using hodd r hr
private noncomputable def orbitRep {m : ℕ} (Ω : CoadjointOrbit m K) : TwoDiagonalDual m K :=
  (mkCoadjointOrbit_surjective m K Ω).choose
@[simp] private theorem mkCoadjointOrbit_orbitRep {m : ℕ} (Ω : CoadjointOrbit m K) :
    mkCoadjointOrbit (orbitRep Ω) = Ω := (mkCoadjointOrbit_surjective m K Ω).choose_spec
private noncomputable def orbitBlockProjAux (P : Composition n) (Ω : CoadjointOrbit n K)
    (r : Fin P.length) : CoadjointOrbit (P.blocksFun r) K :=
  mkCoadjointOrbit (blockDualSlice P (orbitRep Ω) r)
private theorem orbitBlockProjAux_mkCoadjointOrbit {P : Composition n} {F : TwoDiagonalDual n K}
    (hbd : HasBoundaryZeros P (yCoord F)) (r : Fin P.length) :
    orbitBlockProjAux P (mkCoadjointOrbit F) r = mkCoadjointOrbit (blockDualSlice P F r) :=
  (((mkCoadjointOrbit_eq_iff_blockDualSlice hbd).mp (mkCoadjointOrbit_orbitRep _).symm).2 r).symm
private noncomputable def orbitFromBlockProd (P : Composition n)
    (Ωs : ∀ r : Fin P.length, CoadjointOrbit (P.blocksFun r) K) : CoadjointOrbit n K :=
  mkCoadjointOrbit (blockDualGlue P (fun r ↦ orbitRep (Ωs r)))
private theorem orbitComposition_orbitFromBlockProd (P : Composition n) (Ωs : ∀ r : Fin P.length,
    {Ω_r : CoadjointOrbit (P.blocksFun r) K // IsBasicCoadjointOrbit Ω_r}) :
    orbitComposition (orbitFromBlockProd P (fun r ↦ (Ωs r).1)) = P := by
  rw [orbitFromBlockProd, orbitComposition_mkCoadjointOrbit, yZeroComposition_eq_iff]
  intro j; refine ⟨fun hj0 ↦ ?_, yCoord_blockDualGlue_eq_zero_of_mem_boundaries P _⟩
  by_contra hnot; obtain ⟨r, j', rfl⟩ := (not_mem_boundaries_iff_exists_blockBetaIndex P j).mp hnot
  rw [yCoord_blockDualGlue_blockBetaIndex] at hj0
  have hyr : yCoord (orbitRep (Ωs r).1) = orbitYCoord (Ωs r).1 := by
    rw [← orbitYCoord_mkCoadjointOrbit, mkCoadjointOrbit_orbitRep]
  exact (Ωs r).2 j' (hyr ▸ hj0)
/-- Bijection between coadjoint orbits `Ω` with `orbitComposition Ω = P` and tuples of basic
coadjoint orbits on the blocks `P.blocksFun r`. -/
noncomputable def orbitOfCompositionEquivBasicProd (P : Composition n) :
    {Ω : CoadjointOrbit n K // orbitComposition Ω = P} ≃ ∀ r : Fin P.length,
      {Ω_r : CoadjointOrbit (P.blocksFun r) K // IsBasicCoadjointOrbit Ω_r} where
  toFun := fun ⟨Ω, hΩ⟩ r ↦ ⟨orbitBlockProjAux P Ω r, by
    rcases mkCoadjointOrbit_surjective n K Ω with ⟨F, rfl⟩
    rw [orbitComposition_mkCoadjointOrbit] at hΩ; have hbd : HasBoundaryZeros P (yCoord F) :=
      fun j hj ↦ ((yZeroComposition_eq_iff (yCoord F) P).mp hΩ j).mpr hj
    rw [isBasicCoadjointOrbit_iff, orbitBlockProjAux_mkCoadjointOrbit hbd,
      orbitYCoord_mkCoadjointOrbit]; intro j'; rw [yCoord_blockDualSlice]
    exact fun h0 ↦ (not_mem_boundaries_iff_exists_blockBetaIndex P (blockBetaIndex P r j')).mpr
      ⟨r, j', rfl⟩ (((yZeroComposition_eq_iff (yCoord F) P).mp hΩ _).mp h0)⟩
  invFun Ωs := ⟨orbitFromBlockProd P (fun r ↦ (Ωs r).1), orbitComposition_orbitFromBlockProd P Ωs⟩
  left_inv := fun ⟨Ω, hΩ⟩ ↦ Subtype.ext <| by
    rcases mkCoadjointOrbit_surjective n K Ω with ⟨F, rfl⟩
    rw [orbitComposition_mkCoadjointOrbit] at hΩ; have hbd : HasBoundaryZeros P (yCoord F) :=
      fun j hj ↦ ((yZeroComposition_eq_iff (yCoord F) P).mp hΩ j).mpr hj
    dsimp only [orbitFromBlockProd]; rw [eq_comm, mkCoadjointOrbit_eq_iff_blockDualSlice hbd]
    refine ⟨?_, fun r ↦ by rw [blockDualSlice_blockDualGlue, mkCoadjointOrbit_orbitRep,
      orbitBlockProjAux_mkCoadjointOrbit hbd]⟩; conv_lhs => rw [← blockDualGlue_blockDualSlice hbd]
    exact yCoord_blockDualGlue_eq_of_blocks P _ _ fun r ↦ by
      rw [← orbitYCoord_mkCoadjointOrbit, ← orbitYCoord_mkCoadjointOrbit,
        mkCoadjointOrbit_orbitRep, orbitBlockProjAux_mkCoadjointOrbit hbd]
  right_inv Ωs := funext fun r ↦ Subtype.ext <| by
    change orbitBlockProjAux P (mkCoadjointOrbit (blockDualGlue P _)) r = (Ωs r).1
    rw [orbitBlockProjAux_mkCoadjointOrbit (hasBoundaryZeros_blockDualGlue P _),
      blockDualSlice_blockDualGlue, mkCoadjointOrbit_orbitRep]
/-- Point-level `blockProjHom P`-equivariant bijection between the product of carriers of basic
orbits `Ωs r` and the carrier of the corresponding orbit of `TwoDiagonalGroup n K`. -/
noncomputable def orbitCarrierBasicProdEquiv (P : Composition n) (Ωs : ∀ r : Fin P.length,
    {Ω_r : CoadjointOrbit (P.blocksFun r) K // IsBasicCoadjointOrbit Ω_r}) :
    (∀ r : Fin P.length, orbitCarrier (Ωs r).1) ≃
      orbitCarrier ((orbitOfCompositionEquivBasicProd P).symm Ωs).1 where
  toFun Fs := ⟨blockDualGlue P (fun r ↦ (Fs r).1), by
    rw [mem_orbitCarrier_iff]; change mkCoadjointOrbit (blockDualGlue P (fun r ↦ (Fs r).1)) =
      mkCoadjointOrbit (blockDualGlue P (fun r ↦ orbitRep (Ωs r).1))
    refine (mkCoadjointOrbit_eq_iff_blockDualSlice (hasBoundaryZeros_blockDualGlue P _)).mpr
      ⟨yCoord_blockDualGlue_eq_of_blocks P _ _ fun r ↦ ?_, fun r ↦ ?_⟩
    · rw [yCoord_eq_orbitYCoord (Fs r).2, ← orbitYCoord_mkCoadjointOrbit, mkCoadjointOrbit_orbitRep]
    · rw [blockDualSlice_blockDualGlue, blockDualSlice_blockDualGlue,
        mem_orbitCarrier_iff.mp (Fs r).2, mkCoadjointOrbit_orbitRep]⟩
  invFun F := fun r ↦ ⟨blockDualSlice P F.1 r, by
    have hF : mkCoadjointOrbit F.1 =
      mkCoadjointOrbit (blockDualGlue P (fun s ↦ orbitRep (Ωs s).1)) := F.2
    have hslice := ((mkCoadjointOrbit_eq_iff_blockDualSlice
      (hasBoundaryZeros_blockDualGlue P _)).mp hF.symm).2 r
    rw [blockDualSlice_blockDualGlue, mkCoadjointOrbit_orbitRep] at hslice
    exact mem_orbitCarrier_iff.mpr hslice.symm⟩
  left_inv Fs := funext fun r ↦ Subtype.ext <| by
    dsimp only; exact blockDualSlice_blockDualGlue P _ r
  right_inv F := Subtype.ext <| by
    have hF : mkCoadjointOrbit F.1 =
      mkCoadjointOrbit (blockDualGlue P (fun s ↦ orbitRep (Ωs s).1)) := F.2
    have hy := ((mkCoadjointOrbit_eq_iff_blockDualSlice
      (hasBoundaryZeros_blockDualGlue P _)).mp hF.symm).1
    exact blockDualGlue_blockDualSlice (hy ▸ hasBoundaryZeros_blockDualGlue P _)
private noncomputable def basicOrbitEquivUnitsEven {m : ℕ} (hm : Even m) :
    {Ω : CoadjointOrbit m K // IsBasicCoadjointOrbit Ω} ≃ (Fin (m - 1) → Kˣ) where
  toFun Ω j := Units.mk0 (orbitYCoord Ω.1 j) (Ω.2 j)
  invFun u := ⟨basicEvenOrbit (fun j ↦ (u j : K)),
    isBasicCoadjointOrbit_basicEvenOrbit fun j ↦ (u j).ne_zero⟩
  left_inv Ω := Subtype.ext (((eq_basicEvenOrbit_iff hm Ω.2 Ω.1).mpr (funext fun _ ↦ rfl)).symm)
  right_inv u := funext fun j ↦
    Units.ext (congrFun (orbitYCoord_basicEvenOrbit fun k ↦ (u k : K)) j)
private noncomputable def basicOrbitEquivUnitsOdd {m : ℕ} (hm : Odd m) :
    {Ω : CoadjointOrbit m K // IsBasicCoadjointOrbit Ω} ≃ ((Fin (m - 1) → Kˣ) × K) where
  toFun Ω := (fun j ↦ Units.mk0 (orbitYCoord Ω.1 j) (Ω.2 j), orbitOddBasicInvariant hm Ω.1)
  invFun p := ⟨basicOddOrbit (fun j ↦ (p.1 j : K)) p.2, by simp [IsBasicCoadjointOrbit]⟩
  left_inv Ω := Subtype.ext <| by
    have hu : (fun j ↦ ((Units.mk0 (orbitYCoord Ω.1 j) (Ω.2 j) : Kˣ) : K)) = orbitYCoord Ω.1 :=
      funext fun _ ↦ rfl; change basicOddOrbit _ (orbitOddBasicInvariant hm Ω.1) = Ω.1; rw [hu]
    exact congrArg Subtype.val ((basicOddOrbitEquiv hm Ω.2).right_inv ⟨Ω.1, rfl⟩)
  right_inv p := Prod.ext
    (funext fun j ↦ Units.ext (congrFun (orbitYCoord_basicOddOrbit (fun k ↦ (p.1 k : K)) p.2) j))
    (orbitOddBasicInvariant_basicOddOrbit hm (fun j ↦ (p.1 j).ne_zero) p.2)
private noncomputable def basicProdEquivFiberData (P : Composition n) :
    (∀ r : Fin P.length, {Ω_r : CoadjointOrbit (P.blocksFun r) K // IsBasicCoadjointOrbit Ω_r}) ≃
      ((∀ r : Fin P.length, Fin (P.blocksFun r - 1) → Kˣ) ×
        ({r : Fin P.length // Odd (P.blocksFun r)} → K)) where
  toFun Ωs := (fun r j ↦ Units.mk0 (orbitYCoord (Ωs r).1 j) ((Ωs r).2 j),
    fun r ↦ orbitOddBasicInvariant r.2 (Ωs r.1).1)
  invFun d r := if hr : Odd (P.blocksFun r) then
      (basicOrbitEquivUnitsOdd hr).symm (d.1 r, d.2 ⟨r, hr⟩)
    else (basicOrbitEquivUnitsEven (Nat.not_odd_iff_even.mp hr)).symm (d.1 r)
  left_inv Ωs := funext fun r ↦ by
    dsimp only; split_ifs with hr
    · exact (basicOrbitEquivUnitsOdd hr).symm_apply_apply (Ωs r)
    · exact (basicOrbitEquivUnitsEven (Nat.not_odd_iff_even.mp hr)).symm_apply_apply (Ωs r)
  right_inv d := Prod.ext
    (funext fun r ↦ by
      dsimp only; split_ifs with hr
      · exact congrArg Prod.fst ((basicOrbitEquivUnitsOdd hr).apply_symm_apply (d.1 r, d.2 ⟨r, hr⟩))
      · exact (basicOrbitEquivUnitsEven (Nat.not_odd_iff_even.mp hr)).apply_symm_apply (d.1 r))
    (funext fun ⟨r, hr⟩ ↦ by
      dsimp only; split_ifs
      exact congrArg Prod.snd ((basicOrbitEquivUnitsOdd hr).apply_symm_apply (d.1 r, d.2 ⟨r, hr⟩)))
/-- Classification equivalence between `CoadjointOrbit n K` and `CoadjointOrbitParam n K`. -/
noncomputable def coadjointOrbitEquivParam : CoadjointOrbit n K ≃ CoadjointOrbitParam n K :=
  ((Equiv.sigmaFiberEquiv orbitComposition).symm.trans (Equiv.sigmaCongrRight fun P ↦
    (orbitOfCompositionEquivBasicProd P).trans (basicProdEquivFiberData P))).trans
    { toFun := fun s ↦ ⟨s.1, s.2.1, s.2.2⟩, invFun := fun p ↦ ⟨p.P, p.yBlock, p.oddInv⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
private theorem card_oddSubtype_eq_oddPartCount (P : Composition n) :
    Fintype.card {r : Fin P.length // Odd (P.blocksFun r)} = oddPartCount P := by
  rw [oddPartCount_def, Fintype.card_subtype]; conv_rhs => rw [(P.ofFn_blocksFun).symm]
  rw [List.countP_ofFn]; simp only [decide_eq_true_eq]
private theorem sum_blocksFun_sub_odd (P : Composition n) :
    (∑ r : Fin P.length, (P.blocksFun r - if Odd (P.blocksFun r) then 1 else 0)) =
      n - oddPartCount P := by
  have hle : ∀ r : Fin P.length, (if Odd (P.blocksFun r) then 1 else 0) ≤ P.blocksFun r := by
    intro r; have := P.one_le_blocksFun r; split_ifs <;> omega
  have hsum_add : (∑ r : Fin P.length, (P.blocksFun r - if Odd (P.blocksFun r) then 1 else 0)) +
      ∑ r : Fin P.length, (if Odd (P.blocksFun r) then 1 else 0) =
      ∑ r : Fin P.length, P.blocksFun r := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ ↦ Nat.sub_add_cancel (hle r)
  have hodd_sum : (∑ r : Fin P.length, if Odd (P.blocksFun r) then 1 else 0) = oddPartCount P := by
    rw [← card_oddSubtype_eq_oddPartCount, Fintype.card_subtype, Finset.card_filter]
  rw [P.sum_blocksFun, hodd_sum] at hsum_add; omega
/-- For every coadjoint orbit `Ω : CoadjointOrbit n K` over a field `K`,
`coadjointOrbitDim Ω = n - oddPartCount (orbitComposition Ω)`. -/
theorem coadjointOrbitDim_eq_sub_oddPartCount (Ω : CoadjointOrbit n K) :
    coadjointOrbitDim Ω = n - oddPartCount (orbitComposition Ω) := by
  rw [orbitComposition_def]; let P := yZeroComposition (orbitYCoord Ω)
  obtain ⟨e⟩ := range_coadjointXShiftLinearMap_equiv_pi (P := P)
    (hasBoundaryZeros_yZeroComposition (orbitYCoord Ω))
  rw [coadjointOrbitDim_eq_finrank_range, e.finrank_eq, Module.finrank_pi_fintype]
  have hblock : ∀ r : Fin P.length, Module.finrank K (LinearMap.range
      (coadjointXShiftLinearMap (fun j ↦ orbitYCoord Ω (blockBetaIndex P r j)))) =
      P.blocksFun r - if Odd (P.blocksFun r) then 1 else 0 := fun r ↦ by
    let yr : Fin (P.blocksFun r - 1) → K := fun j ↦ orbitYCoord Ω (blockBetaIndex P r j)
    let Ωr : CoadjointOrbit (P.blocksFun r) K := mkCoadjointOrbit (dualElem 0 yr)
    have hbasic : IsBasicCoadjointOrbit Ωr := by
      simpa [IsBasicCoadjointOrbit, Ωr] using apply_blockBetaIndex_ne_zero (orbitYCoord Ω) r
    have hdim : Module.finrank K (LinearMap.range (coadjointXShiftLinearMap yr)) =
        coadjointOrbitDim Ωr := by
      rw [coadjointOrbitDim_eq_finrank_range]; dsimp only [Ωr]
      rw [orbitYCoord_mkCoadjointOrbit, yCoord_dualElem]
    rw [hdim]; rcases Nat.even_or_odd (P.blocksFun r) with hev | hr
    · rw [coadjointOrbitDim_of_isBasic_of_even hev hbasic]; split_ifs with ho
      · exact absurd ho (Nat.not_odd_iff_even.mpr hev)
      · exact (Nat.sub_zero _).symm
    · rw [coadjointOrbitDim_of_isBasic_of_odd hr hbasic]; split_ifs; rfl
  change (∑ r : Fin P.length, _) = n - oddPartCount P
  rw [Finset.sum_congr rfl fun r _ ↦ hblock r]; exact sum_blocksFun_sub_odd P
/-- For every coadjoint orbit `Ω`, `coadjointOrbitDim Ω = 2 * orbitHalfDim (orbitComposition Ω)`. -/
theorem coadjointOrbitDim_eq_two_mul_orbitHalfDim (Ω : CoadjointOrbit n K) :
    coadjointOrbitDim Ω = 2 * orbitHalfDim (orbitComposition Ω) := by
  rw [coadjointOrbitDim_eq_sub_oddPartCount, two_mul_orbitHalfDim]
/-- Every coadjoint orbit of `TwoDiagonalGroup n K` over a field `K` is even-dimensional. -/
theorem even_coadjointOrbitDim (Ω : CoadjointOrbit n K) : Even (coadjointOrbitDim Ω) := by
  rw [coadjointOrbitDim_eq_two_mul_orbitHalfDim]; exact even_two_mul _
end GeneralOrbitClassification
/-! ### 4. Orbit Enumeration Over Finite Fields & Burnside Sum Identity -/
/-- The finset of coadjoint orbits of `TwoDiagonalGroup n Fq` of geometric dimension `d`. -/
noncomputable def coadjointOrbitsOfDim (n : ℕ) (Fq : Type*) [Field Fq] [Fintype Fq] (d : ℕ) :
    Finset (CoadjointOrbit n Fq) := Finset.univ.filter (fun Ω ↦ coadjointOrbitDim Ω = d)
section FiniteFieldEnumeration
variable {n : ℕ} (Fq : Type*) [Field Fq] [Fintype Fq]
/-- Number of coadjoint orbits of `TwoDiagonalGroup n Fq` corresponding to `P : Composition n`
equals `(q - 1) ^ (n - P.length) * q ^ oddPartCount P`. -/
theorem card_coadjointOrbits_orbitComposition_eq (P : Composition n) :
    (Finset.univ.filter (fun Ω : CoadjointOrbit n Fq ↦ orbitComposition Ω = P)).card =
      (Fintype.card Fq - 1) ^ (n - P.length) * Fintype.card Fq ^ oddPartCount P := by
  classical
  rw [← Fintype.card_subtype]
  let e := (orbitOfCompositionEquivBasicProd (K := Fq) P).trans (basicProdEquivFiberData P)
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi]; congr 1
  · have hunit : ∀ r : Fin P.length, Fintype.card (Fin (P.blocksFun r - 1) → Fqˣ) =
        (Fintype.card Fq - 1) ^ (P.blocksFun r - 1) := fun r ↦ by
      rw [Fintype.card_fun, Fintype.card_units, Fintype.card_fin]
    simp_rw [hunit]; rw [Finset.prod_pow_eq_pow_sum]; congr 1
    have hadd : (∑ r : Fin P.length, (P.blocksFun r - 1)) + P.length =
        ∑ r : Fin P.length, P.blocksFun r := by
      have hlen : P.length = ∑ _ : Fin P.length, 1 := by simp
      conv_lhs => arg 2; rw [hlen]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ Nat.sub_add_cancel (P.one_le_blocksFun r)
    rw [P.sum_blocksFun] at hadd; omega
  · rw [Fintype.card_fun, card_oddSubtype_eq_oddPartCount]
/-- Unfolding identity for `coadjointOrbitsOfDim`. -/
theorem coadjointOrbitsOfDim_def (d : ℕ) :
    coadjointOrbitsOfDim n Fq d = Finset.univ.filter (fun Ω ↦ coadjointOrbitDim Ω = d) := by rfl
/-- Membership in `coadjointOrbitsOfDim n Fq d` iff `coadjointOrbitDim Ω = d`. -/
@[simp, grind =] theorem mem_coadjointOrbitsOfDim_iff {Ω : CoadjointOrbit n Fq} {d : ℕ} :
    Ω ∈ coadjointOrbitsOfDim n Fq d ↔ coadjointOrbitDim Ω = d := by simp [coadjointOrbitsOfDim]
/-- No coadjoint orbit has odd dimension `d`. -/
theorem card_coadjointOrbitsOfDim_of_odd {d : ℕ} (hd : Odd d) :
    (coadjointOrbitsOfDim n Fq d).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro Ω hΩ
  rw [mem_coadjointOrbitsOfDim_iff] at hΩ
  exact (Nat.not_odd_iff_even.mpr (even_coadjointOrbitDim Ω)) (hΩ ▸ hd)
/-- No coadjoint orbit in `TwoDiagonalDual n Fq` has dimension strictly exceeding `n`. -/
theorem card_coadjointOrbitsOfDim_of_gt {d : ℕ} (hd : n < d) :
    (coadjointOrbitsOfDim n Fq d).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro Ω hΩ; rw [mem_coadjointOrbitsOfDim_iff, coadjointOrbitDim_eq_sub_oddPartCount] at hΩ; omega
private theorem card_coadjointOrbits_orbitHalfDim_eq (k : ℕ) :
    (coadjointOrbitsOfDim n Fq (2 * k)).card =
      ∑ P ∈ Finset.univ.filter (fun P : Composition n ↦ orbitHalfDim P = k),
        (Fintype.card Fq - 1) ^ (n - P.length) * Fintype.card Fq ^ oddPartCount P := by
  classical
  have hpart : coadjointOrbitsOfDim n Fq (2 * k) =
      (Finset.univ.filter (fun P : Composition n ↦ orbitHalfDim P = k)).biUnion
        (fun P ↦ Finset.univ.filter (fun Ω : CoadjointOrbit n Fq ↦ orbitComposition Ω = P)) := by
    ext Ω; simp only [mem_coadjointOrbitsOfDim_iff, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, coadjointOrbitDim_eq_two_mul_orbitHalfDim]
    exact ⟨fun h ↦ ⟨orbitComposition Ω, by omega, rfl⟩, fun ⟨_, hk, hP⟩ ↦ by rw [hP, hk]⟩
  rw [hpart, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun P _ ↦ card_coadjointOrbits_orbitComposition_eq Fq P
  · intro P₁ _ P₂ _ hne; refine Finset.disjoint_left.mpr fun Ω h1 h2 ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hne (h1.symm.trans h2)
/-- The number of `0`-dimensional coadjoint orbits of `TwoDiagonalGroup n Fq` equals `|Fq| ^ n`. -/
@[simp] theorem card_coadjointOrbitsOfDim_zero :
    (coadjointOrbitsOfDim n Fq 0).card = Fintype.card Fq ^ n := by
  rw [show (0 : ℕ) = 2 * 0 by rfl, card_coadjointOrbits_orbitHalfDim_eq]
  have hones : Finset.univ.filter (fun P : Composition n ↦ orbitHalfDim P = 0) =
      {Composition.ones n} := by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      orbitHalfDim_eq_iff, Nat.mul_zero, Nat.zero_le, Nat.sub_zero, true_and]
    refine ⟨fun _ ↦ Composition.eq_ones_iff_le_length.mpr ?_, fun h ↦ by rw [h, oddPartCount_ones]⟩
    have := oddPartCount_le_length P; omega
  rw [hones, Finset.sum_singleton, Composition.ones_length, Nat.sub_self, pow_zero, one_mul,
    oddPartCount_ones]
private theorem sum_choose_pow_pred_eq_pow {q m : ℕ} (hq : 1 ≤ q) :
    (∑ j ∈ Finset.range (m + 1), m.choose j * (q - 1) ^ (m - j)) = q ^ m := by
  conv_rhs => rw [← show (q - 1) + 1 = q by omega, add_comm, add_pow]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
private theorem choose_absorption_identity {k ν μ : ℕ} (hk : 1 ≤ k) (hν : 1 ≤ ν) (hμ : μ ≤ k) :
    (μ + ν).choose μ * (k + ν - 1).choose (k - μ) = (k + ν - 1).choose k * k.choose μ +
      if μ = 0 then 0 else (k + ν - 1).choose (k - 1) * (k - 1).choose (μ - 1) := by
  let M := k + ν - 1; rcases eq_or_ne μ 0 with rfl | hμ0
  · simp
  · rcases Nat.exists_eq_succ_of_ne_zero hμ0 with ⟨μ', rfl⟩
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hsub : M - (k - (μ' + 1)) = μ' + ν := by dsimp [M]; omega
    rw [show μ' + 1 + ν = (μ' + ν) + 1 by omega, Nat.choose_succ_succ, add_comm, add_mul]; congr 1
    · have h1 := Nat.choose_mul (n := M) (k := k) (s := k - (μ' + 1)) (by omega)
      rw [hsub, show k - (k - (μ' + 1)) = μ' + 1 by omega] at h1
      rw [mul_comm, ← h1, Nat.choose_symm hμ]
    · have h2 := Nat.choose_mul (n := M) (k := k - 1) (s := k - (μ' + 1)) (by omega)
      rw [hsub, show k - 1 - (k - (μ' + 1)) = μ' by omega] at h2
      have hsymm : (k - 1).choose (k - (μ' + 1)) = (k - 1).choose μ' := by
        rw [← Nat.choose_symm (show μ' ≤ k - 1 by omega), show k - 1 - μ' = k - (μ' + 1) by omega]
      rw [mul_comm, ← h2, hsymm]; rfl
/-- Number of coadjoint orbits of `TwoDiagonalGroup n Fq` of dimension `2 * k` (`1 ≤ k`,
`2 * k ≤ n`):
`q ^ (n - k - 1) * (q - 1) ^ k * ((n - k - 1).choose k * q + (n - k - 1).choose (k - 1))`. -/
theorem card_coadjointOrbits_dim_two_mul {k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (coadjointOrbitsOfDim n Fq (2 * k)).card =
      Fintype.card Fq ^ (n - k - 1) * (Fintype.card Fq - 1) ^ k *
        ((n - k - 1).choose k * Fintype.card Fq + (n - k - 1).choose (k - 1)) := by
  let q := Fintype.card Fq; have hq : 1 ≤ q := Nat.le_of_lt Fintype.one_lt_card
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  let k := k' + 1; let ν := n - 2 * k; let S (μ : ℕ) := Finset.univ.filter
    (fun P : Composition n ↦ evenPartCount P = μ ∧ oddPartCount P = ν)
  change (coadjointOrbitsOfDim n Fq (2 * k)).card =
    q ^ (n - k - 1) * (q - 1) ^ k * ((n - k - 1).choose k * q + (n - k - 1).choose k')
  rw [card_coadjointOrbits_orbitHalfDim_eq]
  have hpart_mu : Finset.univ.filter (fun P : Composition n ↦ orbitHalfDim P = k) =
      (Finset.range (k + 1)).biUnion S := by
    ext P; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, orbitHalfDim_eq_iff, ν]
    refine ⟨fun ⟨_, hodd⟩ ↦ ⟨evenPartCount P, ?_, rfl, hodd⟩, fun ⟨_, _, _, hodd⟩ ↦ ⟨hkn, hodd⟩⟩
    have := evenPartCount_le_orbitHalfDim P
    have hh : orbitHalfDim P = k := (orbitHalfDim_eq_iff P).mpr ⟨hkn, hodd⟩; omega
  rw [hpart_mu, Finset.sum_biUnion]
  · have hinner : ∀ μ ∈ Finset.range (k + 1),
        (∑ P ∈ S μ, (q - 1) ^ (n - P.length) * q ^ oddPartCount P) =
          (S μ).card * ((q - 1) ^ (2 * k - μ) * q ^ ν) := by
      intro μ hμ; rw [Finset.mem_range] at hμ; have hterm : ∀ P ∈ S μ,
          (q - 1) ^ (n - P.length) * q ^ oddPartCount P = (q - 1) ^ (2 * k - μ) * q ^ ν := by
        intro P hP; rcases (Finset.mem_filter.mp hP).2 with ⟨hev, hod⟩
        rw [← evenPartCount_add_oddPartCount P, hev, hod, show n - (μ + ν) = 2 * k - μ by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner]; rcases eq_or_lt_of_le hkn with h2k_eq | h2k_lt
    · have hν0 : ν = 0 := by dsimp [ν, k] at *; omega
      have hnk1 : n - k - 1 = k' := by dsimp [k] at *; omega
      have hS0 : (S 0).card = 0 := by
        dsimp only [S]; rw [hν0]; exact card_composition_even_odd_zero_zero (by omega)
      rw [Finset.sum_range_succ' _ k, hS0, zero_mul, add_zero]
      have hpos_sum : ∀ j ∈ Finset.range (k' + 1),
          (S (j + 1)).card * ((q - 1) ^ (2 * k - (j + 1)) * q ^ ν) =
            (q - 1) ^ k * (k'.choose j * (q - 1) ^ (k' - j)) := by
        intro j hj; rw [Finset.mem_range] at hj; dsimp only [S]
        rw [hν0, card_composition_even_odd (by omega) (by dsimp [k] at *; omega)
          ⟨k, by dsimp [k] at *; omega⟩]
        simp only [Nat.add_zero, Nat.choose_self, one_mul, pow_zero, mul_one,
          show n / 2 - 1 = k' by dsimp [k] at *; omega, show j + 1 - 1 = j by omega]
        rw [show 2 * k - (j + 1) = k + (k' - j) by dsimp [k]; omega, pow_add]; ring
      change (∑ j ∈ Finset.range (k' + 1), _) = _
      rw [Finset.sum_congr rfl hpos_sum, ← Finset.mul_sum, sum_choose_pow_pred_eq_pow hq, hnk1,
        Nat.choose_eq_zero_of_lt (show k' < k by dsimp [k]; omega), Nat.choose_self, zero_mul,
        zero_add, mul_one, mul_comm]
    · have hν_pos : 1 ≤ ν := by dsimp [ν, k] at *; omega
      let M := n - k - 1; have hM_eq : k + ν - 1 = M := by dsimp [M, ν, k] at *; omega
      have hterm : ∀ μ ∈ Finset.range (k + 1), (S μ).card * ((q - 1) ^ (2 * k - μ) * q ^ ν) =
          M.choose k * q ^ ν * (q - 1) ^ k * (k.choose μ * (q - 1) ^ (k - μ)) +
            if μ = 0 then 0 else M.choose k' * q ^ ν * (q - 1) ^ k *
              (k'.choose (μ - 1) * (q - 1) ^ (k' - (μ - 1))) := by
        intro μ hμ; rw [Finset.mem_range] at hμ; dsimp only [S]
        rw [card_composition_even_odd (by omega) (by dsimp [ν, k] at *; omega)
            ⟨k + ν, by dsimp [ν, k] at *; omega⟩,
          show (n + ν) / 2 - 1 = k + ν - 1 by dsimp [ν, k] at *; omega,
          ← Nat.choose_symm (show μ + ν - 1 ≤ k + ν - 1 by omega),
          show k + ν - 1 - (μ + ν - 1) = k - μ by omega,
          choose_absorption_identity hk hν_pos (by omega), hM_eq,
          show 2 * k - μ = k + (k - μ) by omega, pow_add]
        have hk' : k - 1 = k' := rfl; rw [hk']; split_ifs with hμ0
        · simp only [add_zero]; ring
        · rw [show k - μ = k' - (μ - 1) by dsimp [k]; omega]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_choose_pow_pred_eq_pow hq, Finset.sum_range_succ' _ k]
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      change M.choose k * q ^ ν * (q - 1) ^ k * q ^ k + ∑ j ∈ Finset.range (k' + 1),
        M.choose k' * q ^ ν * (q - 1) ^ k * (k'.choose j * (q - 1) ^ (k' - j)) = _
      rw [← Finset.mul_sum, sum_choose_pow_pred_eq_pow hq]
      have hpow1 : q ^ ν * q ^ k = q ^ M * q := by
        rw [← pow_add, ← pow_succ, show ν + k = M + 1 by dsimp [M, ν, k] at *; omega]
      have hpow2 : q ^ ν * q ^ k' = q ^ M := by
        rw [← pow_add, show ν + k' = M by dsimp [M, ν, k] at *; omega]
      calc M.choose k * q ^ ν * (q - 1) ^ k * q ^ k + M.choose k' * q ^ ν * (q - 1) ^ k * q ^ k'
          = M.choose k * (q ^ ν * q ^ k) * (q - 1) ^ k +
              M.choose k' * (q ^ ν * q ^ k') * (q - 1) ^ k := by ring
        _ = q ^ M * (q - 1) ^ k * (M.choose k * q + M.choose k') := by rw [hpow1, hpow2]; ring
  · intro μ₁ _ μ₂ _ hne
    exact Finset.disjoint_left.mpr fun P h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
/-- Uniform formula for `(coadjointOrbitsOfDim n Fq (2 * k)).card` valid for all `k : ℕ` (`1 ≤ n`).
-/
theorem card_coadjointOrbits_dim_two_mul_all (hn : 1 ≤ n) (k : ℕ) :
    (coadjointOrbitsOfDim n Fq (2 * k)).card = if 2 * k ≤ n then
      Fintype.card Fq ^ (n - k - 1) * (Fintype.card Fq - 1) ^ k *
        ((n - k - 1).choose k * Fintype.card Fq + if k = 0 then 0 else (n - k - 1).choose (k - 1))
      else 0 := by
  split_ifs with hkn hk0
  · subst hk0; rw [Nat.mul_zero, card_coadjointOrbitsOfDim_zero]
    simp only [Nat.sub_zero, pow_zero, mul_one, Nat.choose_zero_right, one_mul, add_zero,
      ← pow_succ, show n - 1 + 1 = n by omega]
  · exact card_coadjointOrbits_dim_two_mul Fq (Nat.pos_of_ne_zero hk0) hkn
  · exact card_coadjointOrbitsOfDim_of_gt Fq (not_le.mp hkn)
/-- The sum of `|Fq| ^ coadjointOrbitDim Ω` over all coadjoint orbits `Ω` equals
`Fintype.card (TwoDiagonalGroup n Fq)` (`1 ≤ n`). -/
theorem sum_pow_coadjointOrbitDim_eq_card_group (hn : 1 ≤ n) :
    (∑ Ω : CoadjointOrbit n Fq, Fintype.card Fq ^ coadjointOrbitDim Ω) =
      Fintype.card (TwoDiagonalGroup n Fq) := by
  classical
  have _ : Fintype (TwoDiagonalDual n Fq) := Fintype.ofEquiv _ (dualElemEquiv n Fq).toEquiv
  have hcard_dual : Fintype.card (TwoDiagonalDual n Fq) = Fintype.card (TwoDiagonalGroup n Fq) := by
    rw [Fintype.card_congr (dualElemEquiv n Fq).toEquiv.symm, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_add,
      card_twoDiagonalGroup Fq hn, show n + (n - 1) = 2 * n - 1 by omega]
  rw [← hcard_dual, ← Finset.card_univ (α := TwoDiagonalDual n Fq),
    Finset.card_eq_sum_card_fiberwise
      (f := mkCoadjointOrbit) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun Ω _ ↦ ?_; have horb : Nat.card (orbitCarrier Ω) =
      (Finset.univ.filter (fun F : TwoDiagonalDual n Fq ↦ mkCoadjointOrbit F = Ω)).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_ofFinset _ fun _ ↦ by simp [mem_orbitCarrier_iff]
  rw [← horb, natCard_orbitCarrier]
private theorem sum_over_orbits_eq_sum_range_halfDim {β : Type*} [AddCommMonoid β] (f : ℕ → β) :
    (∑ Ω : CoadjointOrbit n Fq, f (coadjointOrbitDim Ω)) =
      ∑ k ∈ Finset.range (n / 2 + 1), (coadjointOrbitsOfDim n Fq (2 * k)).card • f (2 * k) := by
  classical
  have hpart : (Finset.univ : Finset (CoadjointOrbit n Fq)) =
      (Finset.range (n / 2 + 1)).biUnion (fun k ↦ coadjointOrbitsOfDim n Fq (2 * k)) := by
    ext Ω; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
      mem_coadjointOrbitsOfDim_iff, true_iff]; exact ⟨orbitHalfDim (orbitComposition Ω),
      by have := orbitHalfDim_le_div_two (orbitComposition Ω); omega,
      coadjointOrbitDim_eq_two_mul_orbitHalfDim Ω⟩
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.sum_congr rfl fun Ω hΩ ↦ by rw [(mem_coadjointOrbitsOfDim_iff Fq).mp hΩ],
        Finset.sum_const]
  · intro k₁ _ k₂ _ hne; refine Finset.disjoint_left.mpr fun Ω h1 h2 ↦ ?_
    rw [mem_coadjointOrbitsOfDim_iff] at h1 h2; omega
/-- Burnside / Plancherel sum-of-squares identity for coadjoint orbit dimensions (`1 ≤ n`):
`∑_{0 ≤ k ≤ n / 2} |Orbits(2k)| * q ^ (2k) = q ^ (2n - 1)`. -/
theorem sum_card_coadjointOrbits_mul_pow_two_mul (hn : 1 ≤ n) : (∑ k ∈ Finset.range (n / 2 + 1),
    (coadjointOrbitsOfDim n Fq (2 * k)).card * Fintype.card Fq ^ (2 * k)) =
      Fintype.card Fq ^ (2 * n - 1) := by
  have h := sum_over_orbits_eq_sum_range_halfDim (n := n) Fq (fun d ↦ Fintype.card Fq ^ d)
  simp only [smul_eq_mul] at h
  rw [← h, sum_pow_coadjointOrbitDim_eq_card_group Fq hn, card_twoDiagonalGroup Fq hn]
/-- Sum of `|Fq| ^ (coadjointOrbitDim Ω / 2)` grouped by half-dimension `k`. -/
theorem sum_pow_half_coadjointOrbitDim :
    (∑ Ω : CoadjointOrbit n Fq, Fintype.card Fq ^ (coadjointOrbitDim Ω / 2)) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (coadjointOrbitsOfDim n Fq (2 * k)).card * Fintype.card Fq ^ k := by
  have h := sum_over_orbits_eq_sum_range_halfDim (n := n) Fq (fun d ↦ Fintype.card Fq ^ (d / 2))
  simpa only [smul_eq_mul, Nat.mul_div_right _ (by decide : 0 < 2)] using h
end FiniteFieldEnumeration
section BurnsidePolynomialIdentity
/-- Auxiliary polynomial `P_i(q)` used in the recurrence proof of `sum_burnside_poly_eq_pow`. -/
def burnsidePolyP (i q : ℕ) : ℕ :=
  ∑ k ∈ Finset.range ((i + 1) / 2), q ^ (i + k) * (q - 1) ^ k * (i - k - 1).choose k
theorem burnsidePolyP_def (i q : ℕ) : burnsidePolyP i q =
    ∑ k ∈ Finset.range ((i + 1) / 2), q ^ (i + k) * (q - 1) ^ k * (i - k - 1).choose k := by rfl
@[simp] theorem burnsidePolyP_one (q : ℕ) : burnsidePolyP 1 q = q := by simp [burnsidePolyP]
@[simp] theorem burnsidePolyP_two (q : ℕ) : burnsidePolyP 2 q = q ^ 2 := by simp [burnsidePolyP]
private theorem burnsidePolyP_eq_sum_range {i M : ℕ} (hi : 1 ≤ i) (hM : (i + 1) / 2 ≤ M) (q : ℕ) :
    burnsidePolyP i q = ∑ k ∈ Finset.range M, q ^ (i + k) * (q - 1) ^ k * (i - k - 1).choose k := by
  rw [burnsidePolyP_def]; refine Finset.sum_subset (Finset.range_mono hM) fun k _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot; rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
/-- Two-term recurrence `P_{i + 2}(q) = q * P_{i + 1}(q) + q ^ 3 * (q - 1) * P_i(q)` for `1 ≤ i`. -/
theorem burnsidePolyP_add_two {i : ℕ} (hi : 1 ≤ i) (q : ℕ) : burnsidePolyP (i + 2) q =
    q * burnsidePolyP (i + 1) q + q ^ 3 * (q - 1) * burnsidePolyP i q := by
  let M := i + 2
  rw [burnsidePolyP_eq_sum_range (by omega) (show (i + 2 + 1) / 2 ≤ M + 1 by omega) q,
    burnsidePolyP_eq_sum_range (by omega) (show (i + 1 + 1) / 2 ≤ M + 1 by omega) q,
    burnsidePolyP_eq_sum_range hi (show (i + 1) / 2 ≤ M by omega) q,
    Finset.sum_range_succ' _ M, Finset.mul_sum, Finset.sum_range_succ' _ M, Finset.mul_sum]
  simp only [Nat.add_zero, pow_zero, mul_one, Nat.sub_zero, Nat.choose_zero_right]
  have hstep : ∀ k ∈ Finset.range M,
      q ^ (i + 2 + (k + 1)) * (q - 1) ^ (k + 1) * (i + 2 - (k + 1) - 1).choose (k + 1) =
        q * (q ^ (i + 1 + (k + 1)) * (q - 1) ^ (k + 1) * (i + 1 - (k + 1) - 1).choose (k + 1)) +
          q ^ 3 * (q - 1) * (q ^ (i + k) * (q - 1) ^ k * (i - k - 1).choose k) := fun k _ ↦ by
    by_cases hki : k ≤ i - 1
    · have hpasc : (i + 2 - (k + 1) - 1).choose (k + 1) =
          (i + 1 - (k + 1) - 1).choose (k + 1) + (i - k - 1).choose k := by
        rw [show i + 2 - (k + 1) - 1 = (i - k - 1) + 1 by omega,
          show i + 1 - (k + 1) - 1 = i - k - 1 by omega, Nat.choose_succ_succ, add_comm]
      rw [hpasc, mul_add]; congr 1
      · rw [show i + 2 + (k + 1) = 1 + (i + 1 + (k + 1)) by omega, pow_add, pow_one]; ring
      · rw [show i + 2 + (k + 1) = 3 + (i + k) by omega, pow_add, pow_succ (q - 1) k]; ring
    · rw [Nat.choose_eq_zero_of_lt (show i + 2 - (k + 1) - 1 < k + 1 by omega),
        Nat.choose_eq_zero_of_lt (show i + 1 - (k + 1) - 1 < k + 1 by omega),
        Nat.choose_eq_zero_of_lt (show i - k - 1 < k by omega)]; ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, pow_succ' q (i + 1)]; ring
private theorem burnsidePolyP_combo {m q : ℕ} (hq : 1 ≤ q) : ∀ d : ℕ, d = m →
    burnsidePolyP (d + 2) q + q * (q - 1) * burnsidePolyP (d + 1) q = q ^ (2 * (d + 2) - 1)
  | 0, _ => by
    rw [burnsidePolyP_two, burnsidePolyP_one]
    calc q ^ 2 + q * (q - 1) * q = q ^ 2 * (1 + (q - 1)) := by ring
      _ = q ^ 3 := by rw [show 1 + (q - 1) = q by omega]; ring
  | d + 1, _ => by
    have ih := burnsidePolyP_combo (m := d) hq d rfl
    rw [show d + 1 + 2 = (d + 1) + 2 by rfl, burnsidePolyP_add_two (by omega) q]
    calc q * burnsidePolyP (d + 2) q + q ^ 3 * (q - 1) * burnsidePolyP (d + 1) q +
            q * (q - 1) * burnsidePolyP (d + 2) q
        = q * (1 + (q - 1)) * burnsidePolyP (d + 2) q +
            q ^ 2 * (q * (q - 1) * burnsidePolyP (d + 1) q) := by ring
      _ = q ^ 2 * (burnsidePolyP (d + 2) q + q * (q - 1) * burnsidePolyP (d + 1) q) := by
          rw [show 1 + (q - 1) = q by omega]; ring
      _ = q ^ (2 * (d + 1 + 2) - 1) := by rw [ih, ← pow_add]; congr 1; omega
/-- Algebraic polynomial identity underlying completeness of orbit representations (`1 ≤ n`,
`1 ≤ q`). -/
theorem sum_burnside_poly_eq_pow {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    (∑ k ∈ Finset.range (n / 2 + 1), q ^ (n + k - 1) * (q - 1) ^ k *
      ((n - k - 1).choose k * q + if k = 0 then 0 else (n - k - 1).choose (k - 1))) =
      q ^ (2 * n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hsplit : ∀ k ∈ Finset.range (n / 2 + 1), q ^ (n + k - 1) * (q - 1) ^ k *
        ((n - k - 1).choose k * q + if k = 0 then 0 else (n - k - 1).choose (k - 1)) =
        q ^ (n + k) * (q - 1) ^ k * (n - k - 1).choose k +
          if k = 0 then 0 else q ^ (n + k - 1) * (q - 1) ^ k * (n - k - 1).choose (k - 1) := by
      intro k _; have hpow : q ^ (n + k - 1) * q = q ^ (n + k) := by
        rw [← pow_succ, show n + k - 1 + 1 = n + k by omega]
      split_ifs
      · simp only [add_zero, ← hpow]; ring
      · rw [← hpow]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
      (burnsidePolyP_eq_sum_range (by omega) (by omega) q).symm, Finset.sum_range_succ' _ (n / 2)]
    simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    have h2 : (∑ j ∈ Finset.range (n / 2),
        q ^ (n + (j + 1) - 1) * (q - 1) ^ (j + 1) * (n - (j + 1) - 1).choose j) =
        q * (q - 1) * burnsidePolyP (n - 1) q := by
      rw [burnsidePolyP_eq_sum_range (by omega) (show (n - 1 + 1) / 2 ≤ n / 2 by omega) q,
        Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show n + (j + 1) - 1 = 1 + (n - 1 + j) by omega, pow_add, pow_one,
        pow_succ (q - 1) j, show n - (j + 1) - 1 = n - 1 - j - 1 by omega]; ring
    rw [h2]; have hcombo := burnsidePolyP_combo (m := n - 2) hq (n - 2) rfl
    rwa [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at hcombo
end BurnsidePolynomialIdentity

end Papers.arxiv_2507_03769
