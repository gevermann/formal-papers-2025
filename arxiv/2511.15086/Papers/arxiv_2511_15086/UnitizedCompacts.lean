module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumitra Daptari, Koki Igarashi, Jumpei
   Nakamura, Ryotaro Tanaka, "On relationship among three types of Birkhoff-James
   orthogonality", arXiv:2511.15086, https://arxiv.org/abs/2511.15086. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import PaperLib.Analysis.CStarAlgebra.PureState
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import TauCeti.Analysis.CStarAlgebra.ApproximateUnit

import PaperLib.Analysis.CStarAlgebra.Excision
import PaperLib.Analysis.CStarAlgebra.FullHereditary
import PaperLib.Analysis.CStarAlgebra.IdealLattice
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Bases

/-!
# Equivalence of $\perp_{BJ}^q$ and $\perp_{BJ}$ on $\mathcal{K}(\mathcal{H})^\sim$ for
Nonseparable $\mathcal{H}$

Formalization of Theorem 4.2 of Daptari, Igarashi, Nakamura, and Tanaka
(`arXiv:2511.15086`): for every nonseparable infinite-dimensional complex Hilbert space
$\mathcal{H}$, quasi-strong and ordinary Birkhoff–James orthogonality coincide on the minimal
unitization $\mathcal{K}(\mathcal{H})^\sim$.
-/

open Filter Set Topology Unitization
open scoped ComplexOrder CStarAlgebra InnerProductSpace

public section

namespace Papers.arxiv_2511_15086

/-- Internal flat carrier for $\mathcal{K}(\mathcal{H})$ used in unitization proofs to avoid
`TwoSidedIdeal` unfolding during `Unitization` typeclass synthesis; canonically $*$-isomorphic
to `ContinuousLinearMap.compactTwoSidedIdeal ℂ H` via `compactIdealCarrierEquiv`. -/
@[ext]
structure CompactIdealCarrier (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The underlying bounded linear operator on $\mathcal{H}$. -/
  toCLM : H →L[ℂ] H
  /-- Membership in the closed two-sided ideal of compact operators. -/
  mem_ideal : toCLM ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ H

attribute [nolint defsWithUnderscore] CompactIdealCarrier.toCLM

section UnitizedCompacts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace CompactIdealCarrier

/-- Non-unital normed ring structure on `CompactIdealCarrier H` inherited from `H →L[ℂ] H`. -/
@[nolint defsWithUnderscore] noncomputable scoped instance instNonUnitalNormedRing :
    NonUnitalNormedRing (CompactIdealCarrier H) where
  zero := ⟨0, zero_mem _⟩
  add x y := ⟨x.toCLM + y.toCLM, add_mem x.mem_ideal y.mem_ideal⟩
  neg x := ⟨-x.toCLM, neg_mem x.mem_ideal⟩
  sub x y := ⟨x.toCLM - y.toCLM, sub_mem x.mem_ideal y.mem_ideal⟩
  mul x y := ⟨x.toCLM * y.toCLM,
    (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_left x.toCLM y.toCLM y.mem_ideal⟩
  nsmul n x := ⟨n • x.toCLM, nsmul_mem x.mem_ideal n⟩
  zsmul z x := ⟨z • x.toCLM, zsmul_mem x.mem_ideal z⟩
  norm x := ‖x.toCLM‖; dist x y := dist x.toCLM y.toCLM
  dist_self x := dist_self x.toCLM; dist_comm x y := dist_comm x.toCLM y.toCLM
  dist_triangle x y z := dist_triangle x.toCLM y.toCLM z.toCLM
  edist_dist x y := edist_dist x.toCLM y.toCLM
  eq_of_dist_eq_zero h := CompactIdealCarrier.ext (eq_of_dist_eq_zero h)
  dist_eq x y := dist_eq_norm_neg_add x.toCLM y.toCLM
  norm_mul_le x y := norm_mul_le x.toCLM y.toCLM
  add_assoc x y z := CompactIdealCarrier.ext (add_assoc _ _ _)
  zero_add x := CompactIdealCarrier.ext (zero_add _)
  add_zero x := CompactIdealCarrier.ext (add_zero _)
  nsmul_zero x := CompactIdealCarrier.ext (zero_nsmul _)
  nsmul_succ n x := CompactIdealCarrier.ext (succ_nsmul _ _)
  neg_add_cancel x := CompactIdealCarrier.ext (neg_add_cancel _)
  add_comm x y := CompactIdealCarrier.ext (add_comm _ _)
  sub_eq_add_neg x y := CompactIdealCarrier.ext (sub_eq_add_neg _ _)
  zsmul_zero' x := CompactIdealCarrier.ext (zero_zsmul _)
  zsmul_succ' n x := CompactIdealCarrier.ext (SubNegMonoid.zsmul_succ' n x.toCLM)
  zsmul_neg' n x := CompactIdealCarrier.ext (SubNegMonoid.zsmul_neg' n x.toCLM)
  left_distrib x y z := CompactIdealCarrier.ext (left_distrib _ _ _)
  right_distrib x y z := CompactIdealCarrier.ext (right_distrib _ _ _)
  zero_mul x := CompactIdealCarrier.ext (zero_mul _)
  mul_zero x := CompactIdealCarrier.ext (mul_zero _)
  mul_assoc x y z := CompactIdealCarrier.ext (mul_assoc _ _ _)

/-- Complex normed space structure on `CompactIdealCarrier H`. -/
@[nolint defsWithUnderscore]
scoped instance instNormedSpace : NormedSpace ℂ (CompactIdealCarrier H) where
  smul c x := ⟨c • x.toCLM,
    (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).smul_mem_of_isClosed c x.mem_ideal⟩
  one_smul x := CompactIdealCarrier.ext (one_smul ℂ x.toCLM)
  mul_smul c d x := CompactIdealCarrier.ext (mul_smul c d x.toCLM)
  smul_zero c := CompactIdealCarrier.ext (smul_zero c)
  smul_add c x y := CompactIdealCarrier.ext (smul_add c x.toCLM y.toCLM)
  add_smul c d x := CompactIdealCarrier.ext (add_smul c d x.toCLM)
  zero_smul x := CompactIdealCarrier.ext (zero_smul ℂ x.toCLM)
  norm_smul_le c x := norm_smul_le c x.toCLM

scoped instance instIsScalarTower :
    IsScalarTower ℂ (CompactIdealCarrier H) (CompactIdealCarrier H) :=
  ⟨fun c x y ↦ CompactIdealCarrier.ext (smul_mul_assoc c x.toCLM y.toCLM)⟩

scoped instance instSMulCommClass :
    SMulCommClass ℂ (CompactIdealCarrier H) (CompactIdealCarrier H) :=
  ⟨fun c x y ↦ CompactIdealCarrier.ext
    ((smul_mul_assoc c x.toCLM y.toCLM).trans (mul_smul_comm c x.toCLM y.toCLM).symm)⟩

scoped instance instIsScalarTowerRealComplex :
    IsScalarTower ℝ ℂ (CompactIdealCarrier H) :=
  ⟨fun r c x ↦ CompactIdealCarrier.ext (smul_assoc r c x.toCLM)⟩

scoped instance instSMulCommClassRealComplex :
    SMulCommClass ℝ ℂ (CompactIdealCarrier H) :=
  ⟨fun r c x ↦ CompactIdealCarrier.ext (smul_comm r c x.toCLM)⟩

scoped instance instIsScalarTowerReal :
    IsScalarTower ℝ (CompactIdealCarrier H) (CompactIdealCarrier H) :=
  ⟨fun r x y ↦ CompactIdealCarrier.ext (smul_mul_assoc r x.toCLM y.toCLM)⟩

scoped instance instSMulCommClassReal :
    SMulCommClass ℝ (CompactIdealCarrier H) (CompactIdealCarrier H) :=
  ⟨fun r x y ↦ CompactIdealCarrier.ext
    ((smul_mul_assoc r x.toCLM y.toCLM).trans (mul_smul_comm r x.toCLM y.toCLM).symm)⟩

scoped instance instIsScalarTowerRealUnitized :
    IsScalarTower ℝ (Unitization ℂ (CompactIdealCarrier H))
      (Unitization ℂ (CompactIdealCarrier H)) :=
  ⟨fun _ _ _ ↦ Unitization.ext (by simp [Unitization.fst_mul])
    (by simp [Unitization.snd_mul, smul_add])⟩

scoped instance instSMulCommClassRealUnitized :
    SMulCommClass ℝ (Unitization ℂ (CompactIdealCarrier H))
      (Unitization ℂ (CompactIdealCarrier H)) :=
  ⟨fun _ _ _ ↦ Unitization.ext (by simp [Unitization.fst_mul])
    (by simp [Unitization.snd_mul, smul_add])⟩

/-- Adjoint involution on `CompactIdealCarrier H`. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance instStarRing : StarRing (CompactIdealCarrier H) where
  star x := ⟨star x.toCLM, ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr (by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp x.mem_ideal).adjoint)⟩
  star_involutive x := CompactIdealCarrier.ext (star_involutive _)
  star_mul x y := CompactIdealCarrier.ext (star_mul _ _)
  star_add x y := CompactIdealCarrier.ext (star_add _ _)

scoped instance instStarModule : StarModule ℂ (CompactIdealCarrier H) where
  star_smul c x := CompactIdealCarrier.ext (star_smul c x.toCLM)

scoped instance instCStarRing : CStarRing (CompactIdealCarrier H) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.toCLM

scoped instance instCompleteSpace : CompleteSpace (CompactIdealCarrier H) := by
  have hcl : IsClosed (Set.range (CompactIdealCarrier.toCLM (H := H))) := by
    convert ContinuousLinearMap.instIsClosedCompactTwoSidedIdeal (𝕜 := ℂ) (E := H)
    ext T; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.mem_ideal, fun hT ↦ ⟨⟨T, hT⟩, rfl⟩⟩
  have hisom : Isometry (CompactIdealCarrier.toCLM (H := H)) := fun _ _ ↦ rfl
  exact (completeSpace_iff_isComplete_range hisom.isUniformInducing).mpr hcl.isComplete

/-- Non-unital $C^*$-algebra structure on `CompactIdealCarrier H`. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance instNonUnitalCStarAlgebra :
    NonUnitalCStarAlgebra (CompactIdealCarrier H) where

/-- Operator-order structure on `CompactIdealCarrier H` induced by `H →L[ℂ] H`. -/
@[nolint defsWithUnderscore]
scoped instance instPartialOrder : PartialOrder (CompactIdealCarrier H) where
  le x y := x.toCLM ≤ y.toCLM; le_refl x := le_refl x.toCLM
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 := CompactIdealCarrier.ext (le_antisymm h1 h2)

scoped instance instAddLeftMono : AddLeftMono (CompactIdealCarrier H) :=
  ⟨fun c a b (hab : a.toCLM ≤ b.toCLM) ↦ add_le_add_right hab c.toCLM⟩

scoped instance instStarOrderedRing : StarOrderedRing (CompactIdealCarrier H) :=
  StarOrderedRing.of_nonneg_iff
    (fun {a b} (hab : a.toCLM ≤ b.toCLM) {c} ↦ add_le_add_right hab c.toCLM)
    (fun x ↦ ⟨fun hx ↦ by
      let I := ContinuousLinearMap.compactTwoSidedIdeal ℂ H
      let s : CompactIdealCarrier H := ⟨CFC.sqrt x.toCLM,
        I.mem_toNonUnitalStarSubalgebra.mp
          (cfcₙ_nnreal_mem NNReal.sqrt (I.mem_toNonUnitalStarSubalgebra.mpr x.mem_ideal))⟩
      have hs_eq : star s * s = x := CompactIdealCarrier.ext (by
        change star (CFC.sqrt x.toCLM) * CFC.sqrt x.toCLM = x.toCLM
        rw [(CFC.sqrt_nonneg x.toCLM).isSelfAdjoint.star_eq,
          CFC.sqrt_mul_sqrt_self x.toCLM hx])
      exact AddSubmonoid.subset_closure ⟨s, hs_eq⟩,
    fun hx ↦ by
      induction hx using AddSubmonoid.closure_induction with
      | mem _ h => obtain ⟨s, rfl⟩ := h; exact star_mul_self_nonneg s.toCLM
      | zero => exact le_rfl
      | add _ _ _ _ hu hv => exact add_nonneg hu hv⟩)

end CompactIdealCarrier

open scoped CompactIdealCarrier

/-- Canonical isometric $*$-isomorphism between `CompactIdealCarrier H` and
`ContinuousLinearMap.compactTwoSidedIdeal ℂ H`. -/
@[expose, nolint defsWithUnderscore] noncomputable def compactIdealCarrierEquiv :
    CompactIdealCarrier H ≃⋆ₐ[ℂ] ContinuousLinearMap.compactTwoSidedIdeal ℂ H where
  toFun x := ⟨x.toCLM, x.mem_ideal⟩; invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl; map_star' _ := rfl

local notation "CompactIdeal" => CompactIdealCarrier
local notation "UnitizedCompact" => Unitization ℂ (CompactIdealCarrier H)

/-! ### Canonical Embedding of $\mathcal{K}(\mathcal{H})^\sim$ and Pure States -/

/-- The canonical unital $*$-homomorphism
$\mathcal{K}(\mathcal{H})^\sim \to \mathcal{B}(\mathcal{H})$
sending $(c, K) \mapsto c I + K$. -/
@[expose, nolint defsWithUnderscore] noncomputable def unitizationCompactHom :
    UnitizedCompact →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun x := x.fst • (1 : H →L[ℂ] H) + x.snd.toCLM
  map_one' := by simp; rfl
  map_mul' a b := by
    change (a.fst * b.fst) • (1 : H →L[ℂ] H) +
      (a.fst • b.snd.toCLM + b.fst • a.snd.toCLM + a.snd.toCLM * b.snd.toCLM) =
      (a.fst • (1 : H →L[ℂ] H) + a.snd.toCLM) * (b.fst • (1 : H →L[ℂ] H) + b.snd.toCLM)
    simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      one_mul, mul_one, mul_comm a.fst b.fst]
    abel
  map_zero' := by simp; rfl
  map_add' a b := by
    change (a.fst + b.fst) • (1 : H →L[ℂ] H) + (a.snd.toCLM + b.snd.toCLM) =
      (a.fst • (1 : H →L[ℂ] H) + a.snd.toCLM) + (b.fst • (1 : H →L[ℂ] H) + b.snd.toCLM)
    simp only [add_smul]; abel
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]; rfl
  map_star' a := by
    change (star a.fst) • (1 : H →L[ℂ] H) + star a.snd.toCLM =
      star (a.fst • (1 : H →L[ℂ] H) + a.snd.toCLM)
    simp only [star_add, star_smul, star_one]

@[simp]
theorem unitizationCompactHom_apply (x : UnitizedCompact) :
    unitizationCompactHom x = x.fst • (1 : H →L[ℂ] H) + x.snd.toCLM := rfl

theorem injective_unitizationCompactHom (hH : ¬ FiniteDimensional ℂ H) :
    Function.Injective (unitizationCompactHom (H := H)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [unitizationCompactHom_apply] at hx
  by_cases hc : x.fst = 0
  · rw [hc, zero_smul, zero_add] at hx
    exact Unitization.ext hc (by rw [Unitization.snd_zero]; exact CompactIdealCarrier.ext hx)
  · exfalso
    have hone : (1 : H →L[ℂ] H) = (-x.fst⁻¹) • x.snd.toCLM := by
      have h2 : x.fst • (1 : H →L[ℂ] H) = -x.snd.toCLM := eq_neg_of_add_eq_zero_left hx
      calc (1 : H →L[ℂ] H) = x.fst⁻¹ • (x.fst • (1 : H →L[ℂ] H)) := by
            rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        _ = x.fst⁻¹ • (-x.snd.toCLM) := by rw [h2]
        _ = (-x.fst⁻¹) • x.snd.toCLM := by rw [smul_neg, neg_smul]
    have hmem : (1 : H →L[ℂ] H) ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ H := by
      rw [hone]
      exact (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).smul_mem_of_isClosed (-x.fst⁻¹)
        x.snd.mem_ideal
    exact hH (ContinuousLinearMap.one_mem_compactTwoSidedIdeal_iff.mp hmem)

/-- The unique pure state $\rho_\infty(c, K) = c$ on $\mathcal{K}(\mathcal{H})^\sim$ vanishing
on $\mathcal{K}(\mathcal{H})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stateAtInfinity : WeakDual ℂ (UnitizedCompact) :=
  StrongDual.toWeakDual
    { toFun := fun x ↦ x.fst
      map_add' := fun _ _ ↦ Unitization.fst_add _ _
      map_smul' := fun _ _ ↦ rfl
      cont := Unitization.continuous_fst }

@[simp]
theorem stateAtInfinity_apply (x : UnitizedCompact) :
    stateAtInfinity x = x.fst := rfl

@[simp]
theorem stateAtInfinity_inr (K : CompactIdeal H) :
    stateAtInfinity (K : UnitizedCompact) = 0 := rfl

theorem stateAtInfinity_mem_extremePoints_stateSpace :
    (stateAtInfinity (H := H)) ∈ extremePoints ℝ (TauCeti.stateSpace (UnitizedCompact)) := by
  let πInf : UnitizedCompact →⋆ₐ[ℂ] ℂ :=
    { toFun := fun x ↦ x.fst
      map_one' := rfl
      map_mul' := fun _ _ ↦ by simp [Unitization.fst_mul]
      map_zero' := rfl
      map_add' := fun _ _ ↦ by simp
      commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one]
      map_star' := fun _ ↦ by simp [Unitization.fst_star] }
  have hstate : (stateAtInfinity (H := H)) ∈ TauCeti.stateSpace (UnitizedCompact) := by
    rw [TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one]
    refine ⟨le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_, rfl⟩
    · rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le πInf.toNonUnitalStarAlgHom x
    · simpa using (WeakDual.toStrongDual (stateAtInfinity (H := H))).le_opNorm 1
  refine ⟨hstate, fun φ₁ hφ₁ φ₂ hφ₂ ⟨u, v, hu, hv, huv, hcomb⟩ ↦ ?_⟩
  refine DFunLike.ext _ _ fun x ↦ ?_
  let y : UnitizedCompact := x - x.fst • (1 : UnitizedCompact)
  have hy_fst : y.fst = 0 := by simp [y]
  have hy_sq : stateAtInfinity (star y * y) = 0 := by
    simp [stateAtInfinity_apply, Unitization.fst_mul, hy_fst]
  have hnn₁ : 0 ≤ φ₁ (star y * y) :=
    TauCeti.map_nonneg_of_mem_stateSpace hφ₁ (star_mul_self_nonneg y)
  have hnn₂ : 0 ≤ φ₂ (star y * y) :=
    TauCeti.map_nonneg_of_mem_stateSpace hφ₂ (star_mul_self_nonneg y)
  have hsum : u • φ₁ (star y * y) + v • φ₂ (star y * y) = 0 := by
    have hc := DFunLike.congr_fun hcomb (star y * y)
    change u • φ₁ (star y * y) + v • φ₂ (star y * y) = stateAtInfinity (star y * y) at hc
    rwa [hy_sq] at hc
  have hre₁ : (φ₁ (star y * y)).re = 0 := by
    have h := congrArg Complex.re hsum
    simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.zero_re] at h
    nlinarith [(Complex.nonneg_iff.mp hnn₁).1, (Complex.nonneg_iff.mp hnn₂).1]
  have hφ₁_ysq : φ₁ (star y * y) = 0 :=
    Complex.ext hre₁ (Complex.nonneg_iff.mp hnn₁).2.symm
  have hφ₁_y : φ₁ y = 0 := by
    obtain ⟨ω, -, hω_eq⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hφ₁
    have hω_apply (z : UnitizedCompact) : ω z = φ₁ z := DFunLike.congr_fun hω_eq z
    have hcs := PositiveLinearMap.norm_map_star_mul_sq_le ω 1 y
    have hy0 : ω (star y * y) = 0 := by rw [hω_apply]; exact hφ₁_ysq
    rw [star_one, one_mul, one_mul, hy0, norm_zero, mul_zero] at hcs
    rw [← hω_apply]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
  have hx_eq : x = y + x.fst • (1 : UnitizedCompact) := by simp [y]
  conv_lhs => rw [hx_eq]
  change (WeakDual.toStrongDual φ₁) _ = x.fst
  rw [map_add, map_smul, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
    hφ₁_y, zero_add, smul_eq_mul, TauCeti.map_one_of_mem_stateSpace hφ₁, mul_one]

/-- Vector state $\omega_\zeta(x) = \langle \zeta, \pi(x)\zeta \rangle$ on
$\mathcal{K}(\mathcal{H})^\sim$ associated to a unit vector $\zeta \in \mathcal{H}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def unitizedVectorState (ζ : H) : WeakDual ℂ (UnitizedCompact) :=
  StrongDual.toWeakDual
    { toFun := fun x ↦ ⟪ζ, unitizationCompactHom x ζ⟫_ℂ
      map_add' := fun x y ↦ by
        rw [map_add, add_apply, inner_add_right]
      map_smul' := fun c x ↦ by
        rw [map_smul, smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul]
      cont := by
        have hcont : Continuous (unitizationCompactHom (H := H)) :=
          AddMonoidHomClass.continuous_of_bound
            (unitizationCompactHom (H := H)).toNonUnitalStarAlgHom 1 fun x ↦ by
            rw [one_mul]
            exact NonUnitalStarAlgHom.norm_apply_le
              (unitizationCompactHom (H := H)).toNonUnitalStarAlgHom x
        exact continuous_const.inner ((ContinuousLinearMap.apply ℂ H ζ).continuous.comp hcont) }

@[simp]
theorem unitizedVectorState_apply (ζ : H) (x : UnitizedCompact) :
    unitizedVectorState ζ x = ⟪ζ, unitizationCompactHom x ζ⟫_ℂ := rfl

private noncomputable def rankOneCompact (u v : H) : CompactIdeal H :=
  ⟨InnerProductSpace.rankOne ℂ u v, ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr (by
    have hfac : (InnerProductSpace.rankOne ℂ u v).toLinearMap =
        (LinearMap.toSpanSingleton ℂ H u) ∘ₗ (innerSL ℂ v).toLinearMap := by
      ext w; simp [InnerProductSpace.rankOne_apply]
    have hfin : (LinearMap.toSpanSingleton ℂ H u).HasFiniteRange :=
      LinearMap.HasFiniteRange.of_finite_dom
    have hfin_rank : ((InnerProductSpace.rankOne ℂ u v).toLinearMap).HasFiniteRange := by
      rw [hfac]
      exact hfin.comp_right (innerSL ℂ v).toLinearMap
    exact LinearMap.HasFiniteRange.isCompactOperator hfin_rank)⟩

private lemma rankOneCompact_self_nonneg (ζ : H) :
    (0 : CompactIdeal H) ≤ rankOneCompact ζ ζ := by
  change (0 : H →L[ℂ] H) ≤ (rankOneCompact ζ ζ).toCLM
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro v
  have hin : ⟪(InnerProductSpace.rankOne ℂ ζ ζ) v, v⟫_ℂ =
      ((‖⟪ζ, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [InnerProductSpace.rankOne_apply, inner_smul_left, Complex.conj_mul',
      Complex.ofReal_pow]
  change ↑(RCLike.re ⟪(InnerProductSpace.rankOne ℂ ζ ζ) v, v⟫_ℂ) =
      ⟪(InnerProductSpace.rankOne ℂ ζ ζ) v, v⟫_ℂ ∧
    0 ≤ RCLike.re ⟪(InnerProductSpace.rankOne ℂ ζ ζ) v, v⟫_ℂ
  rw [hin]
  exact ⟨rfl, sq_nonneg _⟩

private lemma rankOneCompact_self_le_one {ζ : H} (hζ : ‖ζ‖ = 1) :
    ((rankOneCompact ζ ζ : CompactIdeal H) : UnitizedCompact) ≤ 1 := by
  have hnn : (0 : UnitizedCompact) ≤ (rankOneCompact ζ ζ : CompactIdeal H) :=
    Unitization.inr_nonneg_iff.mpr (rankOneCompact_self_nonneg ζ)
  have hnorm : ‖((rankOneCompact ζ ζ : CompactIdeal H) : UnitizedCompact)‖ ≤ 1 := by
    rw [Unitization.norm_inr]
    change ‖(rankOneCompact ζ ζ).toCLM‖ ≤ 1
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    change ‖(InnerProductSpace.rankOne ℂ ζ ζ) v‖ ≤ 1 * ‖v‖
    rw [InnerProductSpace.rankOne_apply (𝕜 := ℂ), norm_smul, hζ, mul_one, one_mul]
    exact (norm_inner_le_norm (𝕜 := ℂ) ζ v).trans_eq (by rw [hζ, one_mul])
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ hnn).mp hnorm

private lemma state_mul_eq_zero_of_star_mul_self_eq_zero {C : Type*} [CStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] {φ : WeakDual ℂ C} (hφ : φ ∈ TauCeti.stateSpace C)
    {x : C} (hx : φ (star x * x) = 0) (y : C) : φ (star x * y) = 0 := by
  let ω := TauCeti.stateToPositiveLinearMap φ hφ
  have hcs := PositiveLinearMap.norm_map_star_mul_sq_le ω x y
  have h0 : ω (star x * x) = 0 := hx
  rw [h0, norm_zero, zero_mul] at hcs
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))

private lemma state_mul_star_eq_zero_of_mul_star_self_eq_zero {C : Type*} [CStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] {φ : WeakDual ℂ C} (hφ : φ ∈ TauCeti.stateSpace C)
    {y : C} (hy : φ (y * star y) = 0) (x : C) : φ (x * star y) = 0 := by
  have h := state_mul_eq_zero_of_star_mul_self_eq_zero hφ (x := star y)
    (by simpa [star_star] using hy) (star x)
  rw [star_star] at h
  obtain ⟨ω, -, hω_eq⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hφ
  have hω_apply (z : C) : ω z = φ z := DFunLike.congr_fun hω_eq z
  have hst := map_star ω (x * star y)
  have hyx : ω (y * star x) = 0 := by rw [hω_apply]; exact h
  simp only [star_mul, star_star, hyx] at hst
  have hst2 := congrArg star hst
  rw [star_zero, star_star, hω_apply] at hst2
  exact hst2.symm

theorem unitizedVectorState_mem_extremePoints_stateSpace (hH : ¬ FiniteDimensional ℂ H)
    {ζ : H} (hζ : ‖ζ‖ = 1) :
    unitizedVectorState ζ ∈ extremePoints ℝ (TauCeti.stateSpace (UnitizedCompact)) := by
  have hω_state : unitizedVectorState ζ ∈ TauCeti.stateSpace (UnitizedCompact) := by
    rw [TauCeti.mem_stateSpace_iff_map_one]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have hmap : 0 ≤ unitizationCompactHom x := by
        have h := OrderHomClass.mono unitizationCompactHom hx
        rwa [map_zero] at h
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hmap).inner_nonneg_right ζ
    · rw [unitizedVectorState_apply, map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hζ]
      norm_num
  refine ⟨hω_state, fun φ₁ hφ₁ φ₂ hφ₂ ⟨u, v, hu, hv, huv, hcomb⟩ ↦ ?_⟩
  let P : UnitizedCompact := (rankOneCompact ζ ζ : CompactIdeal H)
  have hP_sa : IsSelfAdjoint P := by
    apply (injective_unitizationCompactHom hH)
    ext w
    simp only [map_star, unitizationCompactHom_apply, P, rankOneCompact,
      Unitization.fst_inr, zero_smul, Unitization.snd_inr, zero_add,
      ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
  have hP_idem : P * P = P := by
    apply (injective_unitizationCompactHom hH)
    ext w
    simp only [map_mul, unitizationCompactHom_apply, P, rankOneCompact,
      Unitization.fst_inr, zero_smul, Unitization.snd_inr, zero_add,
      mul_apply_eq_comp, InnerProductSpace.rankOne_apply]
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hζ]
    norm_num
  have hωP : unitizedVectorState ζ P = 1 := by
    rw [unitizedVectorState_apply, unitizationCompactHom_apply]
    simp only [P, rankOneCompact, Unitization.fst_inr, zero_smul, Unitization.snd_inr,
      zero_add, InnerProductSpace.rankOne_apply]
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hζ]
    norm_num
  have hP_le : P ≤ 1 := rankOneCompact_self_le_one hζ
  have h1P_nn : 0 ≤ 1 - P := sub_nonneg.mpr hP_le
  have h1P_sa : IsSelfAdjoint (1 - P) := h1P_nn.isSelfAdjoint
  have h1P_idem : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hP_idem, sub_self, sub_zero]
  have hφ₁_1P : φ₁ (1 - P) = 0 := by
    have hnn₁ : 0 ≤ φ₁ (1 - P) := TauCeti.map_nonneg_of_mem_stateSpace hφ₁ h1P_nn
    have hnn₂ : 0 ≤ φ₂ (1 - P) := TauCeti.map_nonneg_of_mem_stateSpace hφ₂ h1P_nn
    have hsum : u • φ₁ (1 - P) + v • φ₂ (1 - P) = 0 := by
      have hc := DFunLike.congr_fun hcomb (1 - P)
      change u • φ₁ (1 - P) + v • φ₂ (1 - P) = unitizedVectorState ζ (1 - P) at hc
      have hω0 : unitizedVectorState ζ (1 - P) = 0 := by
        change (unitizedVectorState ζ).toLinearMap (1 - P) = 0
        rw [map_sub]
        change unitizedVectorState ζ 1 - unitizedVectorState ζ P = 0
        rw [TauCeti.map_one_of_mem_stateSpace hω_state, hωP, sub_self]
      rwa [hω0] at hc
    have hre_sum : u * (φ₁ (1 - P)).re + v * (φ₂ (1 - P)).re = 0 := by
      have h := congrArg Complex.re hsum
      simpa [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul] using h
    have hre₁ : (φ₁ (1 - P)).re = 0 := by
      nlinarith [(Complex.nonneg_iff.mp hnn₁).1, (Complex.nonneg_iff.mp hnn₂).1]
    exact Complex.ext hre₁ (Complex.nonneg_iff.mp hnn₁).2.symm
  have hφ₁_P : φ₁ P = 1 := by
    have hsub : φ₁ (1 - P) = 1 - φ₁ P := by
      change φ₁.toLinearMap (1 - P) = 1 - φ₁ P
      rw [map_sub]
      change φ₁ 1 - φ₁ P = 1 - φ₁ P
      rw [TauCeti.map_one_of_mem_stateSpace hφ₁]
    rw [hφ₁_1P] at hsub
    exact (sub_eq_zero.mp hsub.symm).symm
  have hφ₁_1P_sq : φ₁ (star (1 - P) * (1 - P)) = 0 := by
    rw [h1P_sa.star_eq, h1P_idem, hφ₁_1P]
  have hφ₁_1P_mul_star : φ₁ ((1 - P) * star (1 - P)) = 0 := by
    rw [h1P_sa.star_eq, h1P_idem, hφ₁_1P]
  refine DFunLike.ext _ _ fun x ↦ ?_
  have hcomp : P * x * P = (unitizedVectorState ζ x) • P := by
    apply (injective_unitizationCompactHom hH)
    ext w
    simp only [map_mul, map_smul, unitizationCompactHom_apply, unitizedVectorState_apply,
      P, rankOneCompact, Unitization.fst_inr, zero_smul, Unitization.snd_inr, zero_add,
      mul_apply_eq_comp, smul_apply, InnerProductSpace.rankOne_apply, smul_smul]
    congr 1
    ring
  have h1 : φ₁ ((1 - P) * x) = 0 := by
    have h := state_mul_eq_zero_of_star_mul_self_eq_zero hφ₁ hφ₁_1P_sq x
    rwa [h1P_sa.star_eq] at h
  have h2 : φ₁ (P * x * (1 - P)) = 0 := by
    have h := state_mul_star_eq_zero_of_mul_star_self_eq_zero hφ₁ hφ₁_1P_mul_star (P * x)
    rwa [h1P_sa.star_eq] at h
  have hsplit : x = (1 - P) * x + P * x * (1 - P) + P * x * P := by
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    abel
  calc φ₁ x = φ₁ ((1 - P) * x + P * x * (1 - P) + P * x * P) := by rw [← hsplit]
    _ = φ₁ ((1 - P) * x) + φ₁ (P * x * (1 - P)) + φ₁ (P * x * P) := by
          change φ₁.toLinearMap _ = _
          simp only [map_add]
          rfl
    _ = φ₁ ((unitizedVectorState ζ x) • P) := by rw [h1, h2, zero_add, zero_add, hcomp]
    _ = (unitizedVectorState ζ x) * φ₁ P := by
          change φ₁.toLinearMap _ = _
          rw [map_smul, smul_eq_mul]
          rfl
    _ = unitizedVectorState ζ x := by rw [hφ₁_P, mul_one]

/-! ### Canonical Decomposition of States on $\mathcal{K}(\mathcal{H})^\sim$ -/

/-- The total mass
$\sup \{ \mathrm{Re}\,\rho(e) : e \in \mathcal{K}(\mathcal{H})_+, \|e\| \le 1 \}$
of the compact restriction of a functional $\rho$ on $\mathcal{K}(\mathcal{H})^\sim$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def compactMass (ρ : WeakDual ℂ (UnitizedCompact)) : ℝ :=
  sSup {t : ℝ | ∃ e : CompactIdeal H, 0 ≤ e ∧ ‖e‖ ≤ 1 ∧ (ρ (e : UnitizedCompact)).re = t}

lemma compactMass_bddAbove {ρ : WeakDual ℂ (UnitizedCompact)}
    (hρ : ρ ∈ TauCeti.stateSpace (UnitizedCompact)) :
    BddAbove {t : ℝ | ∃ e : CompactIdeal H, 0 ≤ e ∧ ‖e‖ ≤ 1 ∧ (ρ (e : UnitizedCompact)).re = t} :=
  ⟨1, by
    rintro _ ⟨e, -, he1, rfl⟩
    exact (Complex.re_le_norm _).trans ((TauCeti.norm_apply_le_of_mem_stateSpace hρ _).trans
      (by simpa [Unitization.norm_inr] using he1))⟩

lemma compactMass_nonneg {ρ : WeakDual ℂ (UnitizedCompact)}
    (hρ : ρ ∈ TauCeti.stateSpace (UnitizedCompact)) : 0 ≤ compactMass ρ := by
  exact le_csSup (compactMass_bddAbove hρ) ⟨0, le_rfl, by simp, by simp⟩

lemma compactMass_le_one {ρ : WeakDual ℂ (UnitizedCompact)}
    (hρ : ρ ∈ TauCeti.stateSpace (UnitizedCompact)) : compactMass ρ ≤ 1 := by
  refine csSup_le ⟨0, ⟨0, le_rfl, by simp, by simp⟩⟩ ?_
  rintro _ ⟨e, -, he1, rfl⟩
  exact (Complex.re_le_norm _).trans ((TauCeti.norm_apply_le_of_mem_stateSpace hρ _).trans
    (by simpa [Unitization.norm_inr] using he1))

lemma tendsto_approximateUnit_compactMass {ρ : WeakDual ℂ (UnitizedCompact)}
    (hρ : ρ ∈ TauCeti.stateSpace (UnitizedCompact)) :
    Tendsto (fun e : CompactIdeal H ↦ ρ (e : UnitizedCompact))
      (CStarAlgebra.approximateUnit (CompactIdeal H)) (𝓝 ((compactMass ρ : ℝ) : ℂ)) := by
  let K := CompactIdeal H
  let l := CStarAlgebra.approximateUnit K
  have hl := CStarAlgebra.increasingApproximateUnit K
  have hne := hl.neBot
  let φK : WeakDual ℂ K := TauCeti.pullbackFunctional K (Unitization.inrNonUnitalStarAlgHom ℂ K) ρ
  have hφK_pos : ∀ a : K, 0 ≤ a → 0 ≤ φK a := fun a ha ↦ by
    rw [TauCeti.pullbackFunctional_apply]
    exact TauCeti.map_nonneg_of_mem_stateSpace hρ (Unitization.inr_nonneg_iff.mpr ha)
  have hlim := WeakDual.tendsto_approximateUnit_norm_of_map_nonneg hφK_pos
  have hnorm_eq : ‖WeakDual.toStrongDual φK‖ = compactMass ρ := by
    refine le_antisymm ?_ ?_
    · have hlim_re : Tendsto (fun e : K ↦ (φK e).re) l (𝓝 ‖WeakDual.toStrongDual φK‖) :=
        Complex.continuous_re.continuousAt.tendsto.comp hlim
      refine le_of_tendsto hlim_re ?_
      filter_upwards [hl.eventually_nonneg, hl.eventually_norm] with e he0 he1
      exact le_csSup (compactMass_bddAbove hρ)
        ⟨e, he0, by simpa [Unitization.norm_inr] using he1,
          by simp [φK, TauCeti.pullbackFunctional_apply]⟩
    · refine csSup_le ⟨0, ⟨0, le_rfl, by simp, by simp⟩⟩ ?_
      rintro _ ⟨e, -, he1, rfl⟩
      have hre : (ρ (e : UnitizedCompact)).re ≤ ‖φK e‖ := by
        simpa [φK, TauCeti.pullbackFunctional_apply] using
          Complex.re_le_norm (ρ (e : UnitizedCompact))
      exact hre.trans (((WeakDual.toStrongDual φK).le_opNorm e).trans
        (mul_le_of_le_one_right (norm_nonneg _) he1))
  simpa [φK, TauCeti.pullbackFunctional_apply, hnorm_eq] using hlim

/-- The canonical ultraweakly-continuous positive linear functional
$\rho_u(c, K) = r c + \rho(K)$ extracting the compactly supported component of a functional
$\rho$ on $\mathcal{K}(\mathcal{H})^\sim$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def compactPartState (ρ : WeakDual ℂ (UnitizedCompact)) :
    WeakDual ℂ (UnitizedCompact) :=
  StrongDual.toWeakDual
    { toFun := fun x ↦ ((compactMass ρ : ℝ) : ℂ) * x.fst + ρ (x.snd : UnitizedCompact)
      map_add' := fun x y ↦ by
        simp only [fst_add, snd_add, Unitization.inr_add]
        change ((compactMass ρ : ℝ) : ℂ) * (x.fst + y.fst) +
          (WeakDual.toStrongDual ρ)
            ((x.snd : UnitizedCompact) + (y.snd : UnitizedCompact)) = _
        rw [map_add, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply]
        ring
      map_smul' := fun c x ↦ by
        simp only [fst_smul, snd_smul, Unitization.inr_smul, smul_eq_mul, RingHom.id_apply]
        change ((compactMass ρ : ℝ) : ℂ) * (c * x.fst) +
          (WeakDual.toStrongDual ρ) (c • (x.snd : UnitizedCompact)) =
          c * (((compactMass ρ : ℝ) : ℂ) * x.fst +
            (WeakDual.toStrongDual ρ) (x.snd : UnitizedCompact))
        rw [map_smul, WeakDual.toStrongDual_apply, smul_eq_mul]
        ring
      cont := (continuous_const.mul Unitization.continuous_fst).add
        ((WeakDual.toStrongDual ρ).continuous.comp
          (Unitization.continuous_inr.comp Unitization.continuous_snd)) }

lemma compactPartState_apply (ρ : WeakDual ℂ (UnitizedCompact)) (x : UnitizedCompact) :
    compactPartState ρ x = ((compactMass ρ : ℝ) : ℂ) * x.fst + ρ (x.snd : UnitizedCompact) :=
  rfl

lemma compactPartState_one (ρ : WeakDual ℂ (UnitizedCompact)) :
    compactPartState ρ 1 = ((compactMass ρ : ℝ) : ℂ) := by
  simp [compactPartState_apply]

lemma compactPartState_inr (ρ : WeakDual ℂ (UnitizedCompact)) (K : CompactIdeal H) :
    compactPartState ρ (K : UnitizedCompact) = ρ (K : UnitizedCompact) := by
  simp [compactPartState_apply]

lemma state_eq_compactPartState_add_singularPart {ρ : WeakDual ℂ (UnitizedCompact)}
    (hρ : ρ ∈ TauCeti.stateSpace (UnitizedCompact)) (x : UnitizedCompact) :
    ρ x = compactPartState ρ x + ((1 - compactMass ρ : ℝ) : ℂ) * stateAtInfinity x := by
  have hx : x = x.fst • (1 : UnitizedCompact) + (x.snd : UnitizedCompact) :=
    Unitization.ext (by simp) (by simp)
  have hρx : ρ x = x.fst + ρ (x.snd : UnitizedCompact) := by
    conv_lhs => rw [hx]
    change (WeakDual.toStrongDual ρ) _ = _
    rw [map_add, map_smul, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
      TauCeti.map_one_of_mem_stateSpace hρ, smul_eq_mul, mul_one]
  rw [hρx, compactPartState_apply, stateAtInfinity_apply]
  push_cast
  ring

private lemma conjugate_le_conjugate_unitization {A : Type*} [NonUnitalCStarAlgebra A]
    {a b : A⁺¹} (hab : a ≤ b) (x : A⁺¹) :
    x * a * star x ≤ x * b * star x := by
  obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hab)
  rw [← sub_nonneg]
  have hrew : x * b * star x - x * a * star x = star (s * star x) * (s * star x) := by
    calc x * b * star x - x * a * star x
      _ = x * (b - a) * star x := by noncomm_ring
      _ = x * (star s * s) * star x := by rw [hs]
      _ = star (s * star x) * (s * star x) := by rw [star_mul, star_star]; noncomm_ring
  rw [hrew]
  exact star_mul_self_nonneg _

lemma compactPartState_nonneg {ρ : WeakDual ℂ (UnitizedCompact)}
    (hρ : ρ ∈ TauCeti.stateSpace (UnitizedCompact)) {x : UnitizedCompact} (hx : 0 ≤ x) :
    0 ≤ compactPartState ρ x := by
  let K := CompactIdeal H
  let l := CStarAlgebra.approximateUnit K
  have hl := CStarAlgebra.increasingApproximateUnit K
  have hne := hl.neBot
  have hlim_e : Tendsto (fun e : K ↦ ρ (e : UnitizedCompact)) l
      (𝓝 ((compactMass ρ : ℝ) : ℂ)) := tendsto_approximateUnit_compactMass hρ
  have hlim_ee : Tendsto (fun e : K ↦ ρ ((e * e : K) : UnitizedCompact)) l
      (𝓝 ((compactMass ρ : ℝ) : ℂ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hne_s : {t : ℝ | ∃ a : CompactIdeal H, 0 ≤ a ∧ ‖a‖ ≤ 1 ∧
        (ρ (a : UnitizedCompact)).re = t}.Nonempty :=
      ⟨0, 0, le_rfl, by simp, by simp⟩
    obtain ⟨t₀, ⟨a, ha0, ha1, rfl⟩, ht₀⟩ :=
      exists_lt_of_lt_csSup hne_s (sub_lt_self (compactMass ρ) (half_pos hε))
    have ha_le1 : (a : UnitizedCompact) ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg _ (Unitization.inr_nonneg_iff.mpr ha0)).mp
        (by simpa [Unitization.norm_inr] using ha1)
    have hmul_a : Tendsto (fun e : K ↦ e * a * e) l (𝓝 a) := by
      have h1 : Tendsto (fun e : K ↦ e * a) l (𝓝 a) := hl.tendsto_mul_right a
      have h1_sub : Tendsto (fun e : K ↦ e * a - a) l (𝓝 0) := by
        rw [← sub_self a]
        exact h1.sub_const a
      have hdiff : Tendsto (fun e : K ↦ (e * a) * e - a * e) l (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h1_zero := tendsto_zero_iff_norm_tendsto_zero.mp h1_sub
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h1_zero
        filter_upwards [hl.eventually_norm] with e he1
        rw [← sub_mul]
        exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) he1)
      have hsum := hdiff.add (hl.tendsto_mul_left a)
      rw [zero_add] at hsum
      exact hsum.congr fun e ↦ sub_add_cancel (e * a * e) (a * e)
    have hρ_a : Tendsto (fun e : K ↦ ρ ((e * a * e : K) : UnitizedCompact)) l
        (𝓝 (ρ (a : UnitizedCompact))) :=
      ((WeakDual.toStrongDual ρ).continuous.tendsto _).comp
        (Unitization.continuous_inr.continuousAt.tendsto.comp hmul_a)
    have h_ev_a := Metric.tendsto_nhds.mp hρ_a (ε / 2) (half_pos hε)
    filter_upwards [hl.eventually_nonneg, hl.eventually_norm, h_ev_a] with e he0 he1 ha_close
    have he_sa : IsSelfAdjoint (e : UnitizedCompact) :=
      (Unitization.inr_nonneg_iff.mpr he0).isSelfAdjoint
    have he_le1 : (e : UnitizedCompact) ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg _ (Unitization.inr_nonneg_iff.mpr he0)).mp
        (by simpa [Unitization.norm_inr] using he1)
    have hconj_a : ((e * a * e : K) : UnitizedCompact) ≤
        ((e * e : K) : UnitizedCompact) := by
      rw [Unitization.inr_mul, Unitization.inr_mul, Unitization.inr_mul]
      have h := conjugate_le_conjugate_unitization ha_le1 (e : UnitizedCompact)
      rwa [he_sa.star_eq, mul_one] at h
    have hconj_1 : ((e * e : K) : UnitizedCompact) ≤ (e : UnitizedCompact) := by
      rw [Unitization.inr_mul]
      have hsqrt_sa : IsSelfAdjoint (CFC.sqrt (e : UnitizedCompact)) :=
        (CFC.sqrt_nonneg _).isSelfAdjoint
      have hsqrt_mul : CFC.sqrt (e : UnitizedCompact) * CFC.sqrt (e : UnitizedCompact) =
          (e : UnitizedCompact) :=
        CFC.sqrt_mul_sqrt_self _ (Unitization.inr_nonneg_iff.mpr he0)
      have h := conjugate_le_conjugate_unitization he_le1 (CFC.sqrt (e : UnitizedCompact))
      rw [hsqrt_sa.star_eq, mul_one, hsqrt_mul] at h
      have hmul4 : CFC.sqrt (e : UnitizedCompact) * (e : UnitizedCompact) *
          CFC.sqrt (e : UnitizedCompact) =
          (e : UnitizedCompact) * (e : UnitizedCompact) := by
        calc CFC.sqrt (e : UnitizedCompact) * (e : UnitizedCompact) *
              CFC.sqrt (e : UnitizedCompact)
          _ = CFC.sqrt (e : UnitizedCompact) *
                (CFC.sqrt (e : UnitizedCompact) * CFC.sqrt (e : UnitizedCompact)) *
                CFC.sqrt (e : UnitizedCompact) := by nth_rw 2 [← hsqrt_mul]
          _ = (CFC.sqrt (e : UnitizedCompact) * CFC.sqrt (e : UnitizedCompact)) *
                (CFC.sqrt (e : UnitizedCompact) * CFC.sqrt (e : UnitizedCompact)) := by
                simp only [mul_assoc]
          _ = (e : UnitizedCompact) * (e : UnitizedCompact) := by rw [hsqrt_mul]
      rwa [hmul4] at h
    have hdiff_nn :
        0 ≤ ρ (e : UnitizedCompact) - ρ ((e * e : CompactIdeal H) : UnitizedCompact) := by
      have hnn := TauCeti.map_nonneg_of_mem_stateSpace hρ (sub_nonneg.mpr hconj_1)
      change 0 ≤ ρ.toLinearMap
        ((e : UnitizedCompact) - ((e * e : CompactIdeal H) : UnitizedCompact)) at hnn
      rw [map_sub] at hnn
      exact hnn
    have hre1 : (ρ ((e * a * e : CompactIdeal H) : UnitizedCompact)).re ≤
        (ρ ((e * e : CompactIdeal H) : UnitizedCompact)).re := by
      have hnn := TauCeti.map_nonneg_of_mem_stateSpace hρ (sub_nonneg.mpr hconj_a)
      have hre := (Complex.nonneg_iff.mp hnn).1
      change (ρ.toLinearMap
        (((e * e : CompactIdeal H) : UnitizedCompact) -
          ((e * a * e : CompactIdeal H) : UnitizedCompact))).re ≥ 0 at hre
      rw [map_sub, Complex.sub_re] at hre
      change (ρ ((e * e : CompactIdeal H) : UnitizedCompact)).re -
        (ρ ((e * a * e : CompactIdeal H) : UnitizedCompact)).re ≥ 0 at hre
      linarith
    have hre2 : (ρ ((e * e : CompactIdeal H) : UnitizedCompact)).re ≤ compactMass ρ := by
      have hre := (Complex.nonneg_iff.mp hdiff_nn).1
      rw [Complex.sub_re, sub_nonneg] at hre
      exact hre.trans (le_csSup (compactMass_bddAbove hρ) ⟨e, he0, he1, rfl⟩)
    have ha_re_diff : |(ρ ((e * a * e : CompactIdeal H) : UnitizedCompact)).re -
        (ρ (a : UnitizedCompact)).re| < ε / 2 := by
      have h1 : ‖(WeakDual.toStrongDual ρ) ((e * a * e : CompactIdeal H) : UnitizedCompact) -
          (WeakDual.toStrongDual ρ) (a : UnitizedCompact)‖ < ε / 2 := by
        simpa only [dist_eq_norm, WeakDual.toStrongDual_apply] using ha_close
      exact (Complex.abs_re_le_norm _).trans_lt h1
    have hnorm_eq :
        ‖ρ ((e * e : CompactIdeal H) : UnitizedCompact) - ((compactMass ρ : ℝ) : ℂ)‖ =
        |((ρ ((e * e : CompactIdeal H) : UnitizedCompact)).re - compactMass ρ)| := by
      have hsub_sa :
          (ρ ((e * e : CompactIdeal H) : UnitizedCompact) - ((compactMass ρ : ℝ) : ℂ)).im =
            0 := by
        have hee_nn : (0 : CompactIdeal H) ≤ e * e := by
          change (0 : H →L[ℂ] H) ≤ e.toCLM * e.toCLM
          have he_clm_sa : IsSelfAdjoint e.toCLM := by
            change (0 : H →L[ℂ] H) ≤ e.toCLM at he0
            exact he0.isSelfAdjoint
          conv_rhs => arg 1; rw [← he_clm_sa.star_eq]
          exact star_mul_self_nonneg e.toCLM
        have hnn_ee :=
          TauCeti.map_nonneg_of_mem_stateSpace hρ (Unitization.inr_nonneg_iff.mpr hee_nn)
        rw [Complex.sub_im, (Complex.nonneg_iff.mp hnn_ee).2, Complex.ofReal_im, sub_zero]
      rw [← Complex.re_add_im
          (ρ ((e * e : CompactIdeal H) : UnitizedCompact) - ((compactMass ρ : ℝ) : ℂ)),
        hsub_sa, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
        Complex.sub_re, Complex.ofReal_re]
    rw [dist_eq_norm, hnorm_eq, abs_lt]
    constructor <;> linarith [abs_lt.mp ha_re_diff]
  have hmul_snd : Tendsto (fun e : CompactIdeal H ↦ e * x.snd * e) l (𝓝 x.snd) := by
    have h1 : Tendsto (fun e : CompactIdeal H ↦ e * x.snd) l (𝓝 x.snd) := hl.tendsto_mul_right x.snd
    have h1_sub : Tendsto (fun e : CompactIdeal H ↦ e * x.snd - x.snd) l (𝓝 0) := by
      rw [← sub_self x.snd]
      exact h1.sub_const x.snd
    have hdiff : Tendsto (fun e : CompactIdeal H ↦ (e * x.snd) * e - x.snd * e) l (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1_zero := tendsto_zero_iff_norm_tendsto_zero.mp h1_sub
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h1_zero
      filter_upwards [hl.eventually_norm] with e he1
      change ‖(e * x.snd) * e - x.snd * e‖ ≤ ‖e * x.snd - x.snd‖
      rw [← sub_mul]
      exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) he1)
    have hsum := hdiff.add (hl.tendsto_mul_left x.snd)
    rw [zero_add] at hsum
    exact hsum.congr fun e ↦ sub_add_cancel (e * x.snd * e) (x.snd * e)
  have hρ_snd :
      Tendsto (fun e : CompactIdeal H ↦ ρ ((e * x.snd * e : CompactIdeal H) : UnitizedCompact)) l
      (𝓝 (ρ (x.snd : UnitizedCompact))) :=
    ((WeakDual.toStrongDual ρ).continuous.tendsto _).comp
      (Unitization.continuous_inr.continuousAt.tendsto.comp hmul_snd)
  have hlim_tot :
      Tendsto (fun e : CompactIdeal H ↦ ρ ((e : UnitizedCompact) * x * (e : UnitizedCompact))) l
      (𝓝 (compactPartState ρ x)) := by
    have hsum := (hlim_ee.mul_const x.fst).add hρ_snd
    refine hsum.congr' ?_
    filter_upwards with e
    have heq : (e : UnitizedCompact) * x * (e : UnitizedCompact) =
        x.fst • ((e * e : CompactIdeal H) : UnitizedCompact) +
          ((e * x.snd * e : CompactIdeal H) : UnitizedCompact) := by
      have hx_split : x = x.fst • (1 : UnitizedCompact) + (x.snd : UnitizedCompact) :=
        Unitization.ext (by simp) (by simp)
      conv_lhs => rw [hx_split]
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
        ← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_mul]
    change ρ.toLinearMap ((e * e : CompactIdeal H) : UnitizedCompact) * x.fst +
      ρ.toLinearMap ((e * x.snd * e : CompactIdeal H) : UnitizedCompact) =
      ρ.toLinearMap ((e : UnitizedCompact) * x * (e : UnitizedCompact))
    rw [heq, map_add, map_smul, smul_eq_mul, mul_comm x.fst]
  have hev_nn :
      ∀ᶠ e : CompactIdeal H in l, 0 ≤ ρ ((e : UnitizedCompact) * x * (e : UnitizedCompact)) := by
    filter_upwards [hl.eventually_nonneg] with e he0
    have he_sa : IsSelfAdjoint (e : UnitizedCompact) :=
      (Unitization.inr_nonneg_iff.mpr he0).isSelfAdjoint
    have hconj := conjugate_le_conjugate_unitization hx (e : UnitizedCompact)
    rw [mul_zero, zero_mul, he_sa.star_eq] at hconj
    exact TauCeti.map_nonneg_of_mem_stateSpace hρ hconj
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · have hre_lim : Tendsto (fun e : CompactIdeal H ↦
        (ρ ((e : UnitizedCompact) * x * (e : UnitizedCompact))).re) l
        (𝓝 (compactPartState ρ x).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp hlim_tot
    exact ge_of_tendsto hre_lim (hev_nn.mono fun e h ↦ (Complex.nonneg_iff.mp h).1)
  · have him_lim : Tendsto (fun e : CompactIdeal H ↦
        (ρ ((e : UnitizedCompact) * x * (e : UnitizedCompact))).im) l
        (𝓝 (compactPartState ρ x).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp hlim_tot
    exact (tendsto_nhds_unique him_lim
      (tendsto_const_nhds.congr' (hev_nn.mono fun e h ↦
        (Complex.nonneg_iff.mp h).2))).symm

lemma compactPartState_apply_eq_of_apply_eq_one
    {ρ : WeakDual ℂ (UnitizedCompact)} (hρ : ρ ∈ TauCeti.stateSpace (UnitizedCompact))
    {x : UnitizedCompact} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hρx : ρ x = 1) :
    compactPartState ρ x = ((compactMass ρ : ℝ) : ℂ) ∧
      ((1 - compactMass ρ : ℝ) : ℂ) * stateAtInfinity x = ((1 - compactMass ρ : ℝ) : ℂ) := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hu_nn : 0 ≤ compactPartState ρ (1 - x) := compactPartState_nonneg hρ h1x
  have hs_nn : 0 ≤ ((1 - compactMass ρ : ℝ) : ℂ) * stateAtInfinity (1 - x) := by
    have h1 := stateAtInfinity_mem_extremePoints_stateSpace (H := H)
    have hst := TauCeti.map_nonneg_of_mem_stateSpace h1.1 h1x
    have hr : (0 : ℂ) ≤ ((1 - compactMass ρ : ℝ) : ℂ) :=
      Complex.zero_le_real.mpr (sub_nonneg.mpr (compactMass_le_one hρ))
    exact mul_nonneg hr hst
  have hsum : compactPartState ρ (1 - x) +
      ((1 - compactMass ρ : ℝ) : ℂ) * stateAtInfinity (1 - x) = 0 := by
    rw [← state_eq_compactPartState_add_singularPart hρ (1 - x)]
    change ρ.toLinearMap (1 - x) = 0
    rw [map_sub]
    change ρ 1 - ρ x = 0
    rw [TauCeti.map_one_of_mem_stateSpace hρ, hρx, sub_self]
  have hu_zero : compactPartState ρ (1 - x) = 0 := by
    have hre : (compactPartState ρ (1 - x)).re = 0 := by
      have h1 := congrArg Complex.re hsum
      rw [Complex.add_re, Complex.zero_re] at h1
      linarith [(Complex.nonneg_iff.mp hu_nn).1, (Complex.nonneg_iff.mp hs_nn).1]
    exact Complex.ext hre (Complex.nonneg_iff.mp hu_nn).2.symm
  have hs_zero : ((1 - compactMass ρ : ℝ) : ℂ) * stateAtInfinity (1 - x) = 0 := by
    rw [hu_zero, zero_add] at hsum
    exact hsum
  have hu_eq : compactPartState ρ x = ((compactMass ρ : ℝ) : ℂ) := by
    have hsub : compactPartState ρ (1 - x) =
        compactPartState ρ 1 - compactPartState ρ x := by
      change (compactPartState ρ).toLinearMap (1 - x) = _
      rw [map_sub]
      rfl
    rw [hu_zero, compactPartState_one] at hsub
    exact (sub_eq_zero.mp hsub.symm).symm
  have hs_eq : ((1 - compactMass ρ : ℝ) : ℂ) * stateAtInfinity x =
      ((1 - compactMass ρ : ℝ) : ℂ) := by
    have hsub : stateAtInfinity (1 - x) = 1 - stateAtInfinity x := by
      change stateAtInfinity.toLinearMap (1 - x) = 1 - stateAtInfinity x
      rw [map_sub]
      change stateAtInfinity 1 - stateAtInfinity x = 1 - stateAtInfinity x
      rw [TauCeti.map_one_of_mem_stateSpace stateAtInfinity_mem_extremePoints_stateSpace.1]
    rw [hsub, mul_sub, mul_one, sub_eq_zero] at hs_zero
    exact hs_zero.symm
  exact ⟨hu_eq, hs_eq⟩

/-! ### Closedness of Compact Numerical Ranges Containing $0$ and Nonseparable Separation -/

lemma isClosed_numericalRange_of_isCompactOperator_of_zero_mem {M : Type*}
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
    {K : M →L[ℂ] M} (hK : IsCompactOperator K) (h0 : (0 : ℂ) ∈ K.numericalRange) :
    IsClosed K.numericalRange := by
  rw [← isSeqClosed_iff_isClosed]
  intro z w hz_mem hz_lim
  by_cases hw0 : w = 0
  · rw [hw0]; exact h0
  · let hex : ∀ n : ℕ, ∃ x : M, ‖x‖ = 1 ∧ ⟪x, K x⟫_ℂ = z n := fun n ↦
      ContinuousLinearMap.mem_numericalRange_iff.mp (hz_mem n)
    let x : ℕ → M := fun n ↦ (hex n).choose
    have hx_norm : ∀ n, ‖x n‖ = 1 := fun n ↦ (hex n).choose_spec.1
    have hx_eq : ∀ n, ⟪x n, K (x n)⟫_ℂ = z n := fun n ↦ (hex n).choose_spec.2
    let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
    have hlim_inner : ∀ y : M, ∃ c : ℂ, Tendsto (fun n ↦ ⟪y, x n⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 c) := by
      intro y
      let φ : ℕ → ℂ := fun n ↦ ⟪y, x n⟫_ℂ
      have hmem : Metric.closedBall (0 : ℂ) ‖y‖ ∈ 𝒰.map φ := by
        refine Ultrafilter.mem_map.mpr (Filter.univ_mem' fun n ↦ ?_)
        rw [Set.mem_preimage, mem_closedBall_zero_iff]
        exact (norm_inner_le_norm y (x n)).trans (by simp [hx_norm n])
      obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) ‖y‖).ultrafilter_le_nhds _
        (le_principal_iff.mpr hmem)
      exact ⟨c, by rwa [Ultrafilter.coe_map] at hc⟩
    choose g hg using hlim_inner
    have hg_add (y₁ y₂ : M) : g (y₁ + y₂) = g y₁ + g y₂ :=
      tendsto_nhds_unique (hg (y₁ + y₂))
        (by simpa [inner_add_left] using (hg y₁).add (hg y₂))
    have hg_smul (c : ℂ) (y : M) : g (c • y) = star c * g y :=
      tendsto_nhds_unique (hg (c • y))
        (by simpa [inner_smul_left, mul_comm] using (hg y).const_mul (star c))
    have hg_bound (y : M) : ‖g y‖ ≤ 1 * ‖y‖ := by
      refine le_of_tendsto (hg y).norm (Filter.univ_mem' fun n ↦ ?_)
      exact (norm_inner_le_norm y (x n)).trans (by simp [hx_norm n])
    let L : M →L[ℂ] ℂ := LinearMap.mkContinuous
      { toFun := fun y ↦ star (g y)
        map_add' := fun y₁ y₂ ↦ by simp [hg_add]
        map_smul' := fun c y ↦ by simp [hg_smul, mul_comm] }
      1 (fun y ↦ by simpa [norm_star] using hg_bound y)
    let x₀ : M := (InnerProductSpace.toDual ℂ M).symm L
    have hx₀_norm : ‖x₀‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hx₀_inner (y : M) : ⟪y, x₀⟫_ℂ = g y := by
      rw [← inner_conj_symm]
      have hL : ⟪x₀, y⟫_ℂ = L y := InnerProductSpace.toDual_symm_apply
      rw [hL]
      exact star_star (g y)
    let S_cpt : Set M := closure (K '' Metric.closedBall 0 1)
    have hS_cpt : IsCompact S_cpt :=
      (isCompactOperator_iff_isCompact_closure_image_closedBall (K : M →ₗ[ℂ] M) zero_lt_one).mp hK
    have hKx_mem : K '' Metric.closedBall 0 1 ∈ 𝒰.map (fun n ↦ K (x n)) := by
      refine Ultrafilter.mem_map.mpr (Filter.univ_mem' fun n ↦ ?_)
      exact ⟨x n, by simp [hx_norm n], rfl⟩
    obtain ⟨u₀, -, hu₀_lim⟩ := hS_cpt.ultrafilter_le_nhds _
      (le_principal_iff.mpr (Filter.mem_of_superset hKx_mem subset_closure))
    have hu₀_lim' : Tendsto (fun n ↦ K (x n)) (𝒰 : Filter ℕ) (𝓝 u₀) := by
      rwa [Ultrafilter.coe_map] at hu₀_lim
    have hu₀_eq : u₀ = K x₀ := by
      refine ext_inner_left ℂ fun y ↦ ?_
      have h1 : Tendsto (fun n ↦ ⟪y, K (x n)⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪y, u₀⟫_ℂ) :=
        (continuous_const.inner continuous_id).continuousAt.tendsto.comp hu₀_lim'
      have h2 : Tendsto (fun n ↦ ⟪y, K (x n)⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪y, K x₀⟫_ℂ) := by
        have hadj (n : ℕ) : ⟪y, K (x n)⟫_ℂ = ⟪(ContinuousLinearMap.adjoint K) y, x n⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_left K (x n) y).symm
        simp_rw [hadj]
        rw [← ContinuousLinearMap.adjoint_inner_left, hx₀_inner]
        exact hg ((ContinuousLinearMap.adjoint K) y)
      exact tendsto_nhds_unique h1 h2
    rw [hu₀_eq] at hu₀_lim'
    have hz_u : Tendsto z (𝒰 : Filter ℕ) (𝓝 ⟪x₀, K x₀⟫_ℂ) := by
      have hsub_lim : Tendsto (fun n ↦ ⟪x n, K (x n) - K x₀⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm_lim : Tendsto (fun n ↦ ‖K (x n) - K x₀‖) (𝒰 : Filter ℕ) (𝓝 0) := by
          simpa only [Function.comp_def, sub_self, norm_zero] using
            (continuous_norm.continuousAt.tendsto.comp (hu₀_lim'.sub_const (K x₀)))
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hnorm_lim
        calc ‖⟪x n, K (x n) - K x₀⟫_ℂ‖ ≤ ‖x n‖ * ‖K (x n) - K x₀‖ := norm_inner_le_norm _ _
          _ = ‖K (x n) - K x₀‖ := by rw [hx_norm n, one_mul]
      have hmain_lim : Tendsto (fun n ↦ ⟪x n, K x₀⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪x₀, K x₀⟫_ℂ) := by
        have hconj (n : ℕ) : ⟪x n, K x₀⟫_ℂ = star ⟪K x₀, x n⟫_ℂ := (inner_conj_symm _ _).symm
        simp_rw [hconj]
        rw [← inner_conj_symm, hx₀_inner]
        exact continuous_star.continuousAt.tendsto.comp (hg (K x₀))
      have hsum := hsub_lim.add hmain_lim
      rw [zero_add] at hsum
      refine hsum.congr fun n ↦ ?_
      rw [inner_sub_right, sub_add_cancel, hx_eq n]
    have hw_eq : w = ⟪x₀, K x₀⟫_ℂ :=
      tendsto_nhds_unique (hz_lim.mono_left (Ultrafilter.of_le atTop)) hz_u
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0_eq
      rw [hw_eq, h0_eq, inner_zero_left] at hw0
      exact hw0 rfl
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
    let u : M := ((‖x₀‖ : ℂ)⁻¹) • x₀
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx₀_pos.le,
        inv_mul_cancel₀ hx₀_pos.ne']
    have hu_mem : ⟪u, K u⟫_ℂ ∈ K.numericalRange := K.inner_apply_self_mem_numericalRange hu_norm
    have hu_val : (‖x₀‖ ^ 2 : ℝ) • ⟪u, K u⟫_ℂ + (1 - ‖x₀‖ ^ 2 : ℝ) • (0 : ℂ) = w := by
      simp only [u, map_smul, inner_smul_left, inner_smul_right,
        map_inv₀, Complex.conj_ofReal, smul_zero, add_zero, Complex.real_smul, ← hw_eq]
      have hne : ((‖x₀‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx₀_pos.ne'
      push_cast
      field_simp [hne]
    rw [← hu_val]
    refine (ContinuousLinearMap.convex_numericalRange K) hu_mem h0
      (sq_nonneg ‖x₀‖) (sub_nonneg.mpr ?_) (add_sub_cancel _ _)
    nlinarith [norm_nonneg x₀]

omit [CompleteSpace H] in
open Classical Pointwise in
private lemma isSeparable_range_of_isCompactOperator {T : H →L[ℂ] H}
    (hT : IsCompactOperator T) :
    TopologicalSpace.IsSeparable (LinearMap.range (T : H →ₗ[ℂ] H) : Set H) := by
  let B : Set H := closure (T '' Metric.closedBall 0 1)
  have hB_cpt : IsCompact B :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall (T : H →ₗ[ℂ] H) zero_lt_one).mp hT
  have himg_sep : TopologicalSpace.IsSeparable (T '' Metric.closedBall 0 1) :=
    hB_cpt.isSeparable.mono subset_closure
  obtain ⟨D₀, hD₀_ct, hD₀_dense⟩ := himg_sep
  let approx (d : H) (k : ℕ) : H :=
    if h : ∃ y ∈ Metric.closedBall (0 : H) 1, T y ∈ Metric.ball d ((k + 1 : ℝ)⁻¹)
    then T h.choose else 0
  let D₁ : Set H := ⋃ d ∈ D₀, Set.range (approx d)
  have hD₁_ct : D₁.Countable := hD₀_ct.biUnion fun _ _ ↦ Set.countable_range _
  have hD₁_sub : D₁ ⊆ (LinearMap.range (T : H →ₗ[ℂ] H) : Set H) := by
    rintro z hz
    simp only [D₁, Set.mem_iUnion, Set.mem_range] at hz
    obtain ⟨d, _, k, rfl⟩ := hz
    dsimp [approx]
    split_ifs with h
    · exact ⟨h.choose, rfl⟩
    · exact ⟨0, map_zero T⟩
  have hD₁_dense : T '' Metric.closedBall 0 1 ⊆ closure D₁ := by
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : 2 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
    have hinv_lt : ((k : ℝ) + 1)⁻¹ < ε / 2 := by
      rw [inv_lt_comm₀ hk_pos (half_pos hε)]
      have hinv2 : (ε / 2)⁻¹ = 2 / ε := inv_div ε 2
      linarith
    obtain ⟨d, hd_D₀, hd_ball⟩ := Metric.mem_closure_iff.mp (hD₀_dense ⟨y, hy, rfl⟩)
      ((k + 1 : ℝ)⁻¹) (inv_pos.mpr hk_pos)
    have hex : ∃ y' ∈ Metric.closedBall (0 : H) 1, T y' ∈ Metric.ball d ((k + 1 : ℝ)⁻¹) :=
      ⟨y, hy, hd_ball⟩
    have hmem_D₁ : approx d k ∈ D₁ := Set.mem_biUnion hd_D₀ ⟨k, rfl⟩
    refine ⟨approx d k, hmem_D₁, ?_⟩
    have hspec : T hex.choose ∈ Metric.ball d ((k + 1 : ℝ)⁻¹) := hex.choose_spec.2
    have happrox_eq : approx d k = T hex.choose := by
      dsimp [approx]
      split_ifs
      rfl
    rw [happrox_eq]
    calc dist (T y) (T hex.choose) ≤ dist (T y) d + dist d (T hex.choose) := dist_triangle _ _ _
      _ < ((k : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹ :=
          add_lt_add hd_ball (by simpa [Metric.mem_ball, dist_comm] using hspec)
      _ < ε / 2 + ε / 2 := add_lt_add hinv_lt hinv_lt
      _ = ε := add_halves ε
  let D : Set H := ⋃ n : ℕ, ((n + 1 : ℂ)) • D₁
  have hD_ct : D.Countable := Set.countable_iUnion fun n ↦ hD₁_ct.image _
  have hD_sub : D ⊆ (LinearMap.range (T : H →ₗ[ℂ] H) : Set H) := by
    rintro _ ⟨_, ⟨n, rfl⟩, d, hd, rfl⟩
    obtain ⟨y, hy⟩ := hD₁_sub hd
    exact ⟨(n + 1 : ℂ) • y, by rw [map_smul, hy]⟩
  refine ⟨D, hD_ct, fun z hz ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hz
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let y : H := (((n : ℕ) : ℂ) + 1)⁻¹ • x
  have hy_norm : ‖y‖ ≤ 1 := by
    dsimp [y]
    have hnorm_c : ‖(((n : ℕ) : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      exact_mod_cast Real.norm_of_nonneg hn1.le
    rw [norm_smul, norm_inv, hnorm_c, inv_mul_le_iff₀ hn1, mul_one]
    linarith
  have hTy_mem : T y ∈ T '' Metric.closedBall 0 1 := ⟨y, by simp [hy_norm], rfl⟩
  have hTy_cl : T y ∈ closure D₁ := hD₁_dense hTy_mem
  have hx_eq : T x = ((n + 1 : ℂ)) • T y := by
    dsimp [y]
    rw [map_smul, smul_smul]
    have hne : (((n : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast hn1.ne'
    rw [mul_inv_cancel₀ hne, one_smul]
  change T x ∈ closure D
  rw [hx_eq]
  refine mem_closure_iff.mpr fun U hU hmemU ↦ ?_
  have hpre : IsOpen (((fun v : H ↦ ((n + 1 : ℂ)) • v)) ⁻¹' U) :=
    hU.preimage (continuous_const_smul _)
  obtain ⟨d, hd_pre, hd_D₁⟩ := mem_closure_iff.mp hTy_cl _ hpre hmemU
  refine ⟨((n + 1 : ℂ)) • d, hd_pre, ?_⟩
  exact Set.mem_iUnion.mpr ⟨n, ⟨d, hd_D₁, rfl⟩⟩

lemma exists_unit_mem_ker_of_not_separable (hsep : ¬ TopologicalSpace.SeparableSpace H)
    {A B : H →L[ℂ] H} (hA : IsCompactOperator A) (hB : IsCompactOperator B) :
    ∃ ζ : H, ‖ζ‖ = 1 ∧ A ζ = 0 ∧ (star A) ζ = 0 ∧ B ζ = 0 ∧ (star B) ζ = 0 := by
  let As : H →L[ℂ] H := star A
  let Bs : H →L[ℂ] H := star B
  have hAs : IsCompactOperator As := by
    dsimp [As]; rw [ContinuousLinearMap.star_eq_adjoint]; exact hA.adjoint
  have hBs : IsCompactOperator Bs := by
    dsimp [Bs]; rw [ContinuousLinearMap.star_eq_adjoint]; exact hB.adjoint
  let R₀ : Submodule ℂ H :=
    (LinearMap.range (A : H →ₗ[ℂ] H) ⊔ LinearMap.range (As : H →ₗ[ℂ] H)) ⊔
    (LinearMap.range (B : H →ₗ[ℂ] H) ⊔ LinearMap.range (Bs : H →ₗ[ℂ] H))
  have hR₀_sep : TopologicalSpace.IsSeparable (R₀ : Set H) := by
    have h12 := ((isSeparable_range_of_isCompactOperator hA).union
        (isSeparable_range_of_isCompactOperator hAs)).union
      ((isSeparable_range_of_isCompactOperator hB).union
        (isSeparable_range_of_isCompactOperator hBs))
    obtain ⟨D, hD_ct, hD_dense⟩ := h12
    have hD_span : (R₀ : Set H) ⊆ closure (Submodule.span ℂ D : Set H) := by
      intro x hx
      have hx' : x ∈ Submodule.span ℂ ((LinearMap.range (A : H →ₗ[ℂ] H) : Set H) ∪
          (LinearMap.range (As : H →ₗ[ℂ] H) : Set H) ∪
          (LinearMap.range (B : H →ₗ[ℂ] H) : Set H) ∪
          (LinearMap.range (Bs : H →ₗ[ℂ] H) : Set H)) := by
        simpa [R₀, Submodule.span_union, sup_assoc] using hx
      have hsub : Submodule.span ℂ ((LinearMap.range (A : H →ₗ[ℂ] H) : Set H) ∪
          (LinearMap.range (As : H →ₗ[ℂ] H) : Set H) ∪
          (LinearMap.range (B : H →ₗ[ℂ] H) : Set H) ∪
          (LinearMap.range (Bs : H →ₗ[ℂ] H) : Set H)) ≤
          (Submodule.span ℂ D).topologicalClosure := by
        rw [Submodule.span_le]
        intro u hu
        have hu_cl : u ∈ closure D := by
          apply hD_dense
          simpa [Set.union_assoc] using hu
        exact closure_mono (Submodule.subset_span) hu_cl
      exact hsub hx'
    exact (hD_ct.isSeparable.span.closure).mono hD_span
  let V : Submodule ℂ H := R₀.topologicalClosure
  have hV_cl : IsClosed (V : Set H) := R₀.isClosed_topologicalClosure
  have hV_ne_top : V ≠ ⊤ := by
    intro htop
    apply hsep
    have h_univ : TopologicalSpace.IsSeparable (Set.univ : Set H) := by
      rw [← Submodule.top_coe (R := ℂ), ← htop]
      exact hR₀_sep.closure
    exact TopologicalSpace.isSeparable_univ_iff.mp h_univ
  have : CompleteSpace V := hV_cl.completeSpace_coe
  have hV_orth_ne_bot : Vᗮ ≠ ⊥ := by
    intro hbot
    apply hV_ne_top
    have hsup := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := V)
    rwa [hbot, sup_bot_eq] at hsup
  obtain ⟨ζ₀, hζ₀_mem, hζ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_orth_ne_bot
  have hζ₀_pos : 0 < ‖ζ₀‖ := norm_pos_iff.mpr hζ₀_ne
  let ζ : H := ((‖ζ₀‖ : ℂ)⁻¹) • ζ₀
  have hζ_mem : ζ ∈ Vᗮ := Vᗮ.smul_mem _ hζ₀_mem
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp [ζ]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hζ₀_pos.le,
      inv_mul_cancel₀ hζ₀_pos.ne']
  have horth_range (T : H →L[ℂ] H) (hT_le : LinearMap.range (T : H →ₗ[ℂ] H) ≤ V) :
      (star T) ζ = 0 := by
    refine ext_inner_left ℂ fun w ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_zero_right]
    exact (Submodule.mem_orthogonal V ζ).mp hζ_mem (T w) (hT_le ⟨w, rfl⟩)
  have hR₀_le : R₀ ≤ V := Submodule.le_topologicalClosure R₀
  refine ⟨ζ, hζ_norm, ?_, ?_, ?_, ?_⟩
  · simpa [star_star] using horth_range (star A)
      ((le_sup_right.trans le_sup_left).trans hR₀_le)
  · exact horth_range A ((le_sup_left.trans le_sup_left).trans hR₀_le)
  · simpa [star_star] using horth_range (star B)
      ((le_sup_right.trans le_sup_right).trans hR₀_le)
  · exact horth_range B ((le_sup_left.trans le_sup_right).trans hR₀_le)

/-! ### Support on $\ker(1 - T^* T)$ and Numerical Range Inclusion -/

private lemma compactPartState_rankOne_eq_zero_of_mem_orthogonal
    (hH : ¬ FiniteDimensional ℂ H)
    {ρ : WeakDual ℂ (UnitizedCompact)} (hρ : ρ ∈ TauCeti.stateSpace (UnitizedCompact))
    {x : UnitizedCompact} (hx_norm : ‖x‖ = 1)
    (hu_x : compactPartState ρ (star x * x) = ((compactMass ρ : ℝ) : ℂ))
    {ξ : H} (_hξ_norm : ‖ξ‖ = 1)
    (hξ_orth : ξ ∈ (LinearMap.ker (((1 : H →L[ℂ] H) -
      star (unitizationCompactHom x) * unitizationCompactHom x).toLinearMap))ᗮ) :
    compactPartState ρ (rankOneCompact ξ ξ : UnitizedCompact) = 0 := by
  let T : H →L[ℂ] H := unitizationCompactHom x
  let A_op : H →L[ℂ] H := (1 : H →L[ℂ] H) - star T * T
  let D : UnitizedCompact := 1 - star x * x
  have hD_nn : 0 ≤ D := by
    rw [sub_nonneg]
    have hnorm : ‖star x * x‖ ≤ 1 := by
      rw [CStarRing.norm_star_mul_self, hx_norm, mul_one]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg (star x * x) (star_mul_self_nonneg x)).mp hnorm
  have hD_sa : IsSelfAdjoint D := hD_nn.isSelfAdjoint
  have hA_sa : IsSelfAdjoint A_op := by
    have h := OrderHomClass.mono unitizationCompactHom hD_nn
    have hsub : unitizationCompactHom D = A_op := by
      change unitizationCompactHom (1 - star x * x) = 1 - star T * T
      rw [map_sub, map_one, map_mul, map_star]
    rw [map_zero, hsub] at h
    exact h.isSelfAdjoint
  have hu_D : compactPartState ρ D = 0 := by
    change (compactPartState ρ).toLinearMap (1 - star x * x) = 0
    rw [map_sub]
    change compactPartState ρ 1 - compactPartState ρ (star x * x) = 0
    rw [compactPartState_one, hu_x, sub_self]
  let ω_u : UnitizedCompact →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
    (compactPartState ρ).toLinearMap
    fun a ha ↦ compactPartState_nonneg hρ ha
  have hu_mul_D (X : UnitizedCompact) : compactPartState ρ (X * D) = 0 := by
    have hDD_le : star D * D ≤ ‖D‖ • D := by
      have hD_le : D ≤ ‖D‖ • (1 : UnitizedCompact) := by
        have h1 : D ≤ (‖D‖ : ℂ) • (1 : UnitizedCompact) := by
          by_cases hD0 : D = 0
          · simp [hD0]
          · have hDn : 0 < ‖D‖ := norm_pos_iff.mpr hD0
            have hnorm1 : ‖‖D‖⁻¹ • D‖ ≤ 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hDn.le),
                inv_mul_cancel₀ hDn.ne']
            have hle1 := (CStarAlgebra.norm_le_one_iff_of_nonneg (‖D‖⁻¹ • D)
              (smul_nonneg (inv_nonneg.mpr hDn.le) hD_nn)).mp hnorm1
            have hsmul := smul_le_smul_of_nonneg_left hle1 hDn.le
            rwa [smul_smul, mul_inv_cancel₀ hDn.ne', one_smul] at hsmul
        simpa [Complex.real_smul] using h1
      let S : UnitizedCompact := CFC.sqrt D
      have hS_sa : IsSelfAdjoint S := (CFC.sqrt_nonneg D).isSelfAdjoint
      have hS_sq : S * S = D := CFC.sqrt_mul_sqrt_self D hD_nn
      have h := conjugate_le_conjugate_unitization hD_le S
      rw [hS_sa.star_eq, mul_smul_comm, smul_mul_assoc, mul_one, hS_sq] at h
      have h4 : S * D * S = star D * D := by
        rw [hD_sa.star_eq]
        calc S * D * S = S * (S * S) * S := by rw [← hS_sq]
          _ = (S * S) * (S * S) := by simp only [mul_assoc]
          _ = D * D := by rw [hS_sq]
      rwa [h4] at h
    have hDD_zero : ω_u (star D * D) = 0 := by
      have h0 : (0 : ℂ) ≤ ω_u (star D * D) := compactPartState_nonneg hρ (star_mul_self_nonneg D)
      have hle : ω_u (star D * D) ≤ ω_u (‖D‖ • D) := by
        rw [← sub_nonneg, ← map_sub]
        exact compactPartState_nonneg hρ (sub_nonneg.mpr hDD_le)
      have hz : ω_u (‖D‖ • D) = 0 := by
        rw [← Complex.coe_smul, map_smul]
        change ((‖D‖ : ℝ) : ℂ) * compactPartState ρ D = 0
        rw [hu_D, mul_zero]
      exact le_antisymm (hle.trans_eq hz) h0
    have hcs := PositiveLinearMap.norm_map_star_mul_sq_le ω_u (star X) D
    rw [star_star, hDD_zero, norm_zero, mul_zero] at hcs
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
  have hvan_range (v : H) :
      compactPartState ρ (rankOneCompact ξ (A_op v) : UnitizedCompact) = 0 := by
    have hprod : (rankOneCompact ξ v : UnitizedCompact) * D =
        (rankOneCompact ξ (A_op v) : UnitizedCompact) := by
      apply (injective_unitizationCompactHom hH)
      rw [map_mul]
      have hsub : unitizationCompactHom D = A_op := by
        change unitizationCompactHom (1 - star x * x) = 1 - star T * T
        rw [map_sub, map_one, map_mul, map_star]
      ext w
      simp only [unitizationCompactHom_apply, Unitization.fst_inr, zero_smul,
        Unitization.snd_inr, zero_add, rankOneCompact, mul_apply_eq_comp,
        InnerProductSpace.rankOne_apply]
      change ⟪v, (unitizationCompactHom D) w⟫_ℂ • ξ = ⟪A_op v, w⟫_ℂ • ξ
      rw [hsub]
      congr 1
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hA_sa.star_eq]
    rw [← hprod]
    exact hu_mul_D (rankOneCompact ξ v)
  let R_cl : Submodule ℂ H := (LinearMap.range (A_op : H →ₗ[ℂ] H)).topologicalClosure
  have hR_cl_isClosed : IsClosed (R_cl : Set H) :=
    (LinearMap.range (A_op : H →ₗ[ℂ] H)).isClosed_topologicalClosure
  have : CompleteSpace R_cl := hR_cl_isClosed.completeSpace_coe
  have horth_le : (LinearMap.ker (A_op : H →ₗ[ℂ] H))ᗮ ≤ R_cl := by
    intro w hw
    have hw_orth : w - R_cl.starProjection w ∈ R_clᗮ :=
      Submodule.sub_starProjection_mem_orthogonal w
    have hw_ker : w - R_cl.starProjection w ∈ LinearMap.ker (A_op : H →ₗ[ℂ] H) := by
      rw [LinearMap.mem_ker]
      refine ext_inner_left ℂ fun u ↦ ?_
      rw [inner_zero_right]
      change ⟪u, A_op (w - R_cl.starProjection w)⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hA_sa.star_eq]
      exact (Submodule.mem_orthogonal R_cl _).mp hw_orth (A_op u)
        (Submodule.le_topologicalClosure _ ⟨u, rfl⟩)
    have hdiff0 : w - R_cl.starProjection w = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), inner_sub_right,
        Submodule.inner_right_of_mem_orthogonal hw_ker hw,
        Submodule.inner_left_of_mem_orthogonal (R_cl.starProjection_apply_mem w) hw_orth,
        sub_zero]
    have hproj_eq : R_cl.starProjection w = w := (sub_eq_zero.mp hdiff0).symm
    rw [← hproj_eq]
    exact R_cl.starProjection_apply_mem w
  have hξ_mem_cl : ξ ∈ closure (LinearMap.range (A_op : H →ₗ[ℂ] H) : Set H) :=
    horth_le hξ_orth
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
  rw [zero_add]
  have hδ : 0 < ε / (‖ξ‖ + 1) := by positivity
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hξ_mem_cl _ hδ
  obtain ⟨v, rfl⟩ := hy_mem
  have hsub : compactPartState ρ (rankOneCompact ξ ξ : UnitizedCompact) =
      compactPartState ρ (((rankOneCompact ξ ξ - rankOneCompact ξ (A_op v) : CompactIdeal H) :
        UnitizedCompact)) := by
    rw [Unitization.inr_sub]
    change (compactPartState ρ).toLinearMap _ =
      (compactPartState ρ).toLinearMap
        ((rankOneCompact ξ ξ : UnitizedCompact) - (rankOneCompact ξ (A_op v) : UnitizedCompact))
    rw [map_sub]
    change compactPartState ρ (rankOneCompact ξ ξ : UnitizedCompact) =
      compactPartState ρ (rankOneCompact ξ ξ : UnitizedCompact) -
        compactPartState ρ (rankOneCompact ξ (A_op v) : UnitizedCompact)
    rw [hvan_range v, sub_zero]
  rw [hsub]
  have hnorm_diff : ‖rankOneCompact ξ ξ - rankOneCompact ξ (A_op v)‖ ≤
      ‖ξ‖ * ‖ξ - A_op v‖ := by
    change ‖(rankOneCompact ξ ξ - rankOneCompact ξ (A_op v)).toCLM‖ ≤ ‖ξ‖ * ‖ξ - A_op v‖
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    change ‖(InnerProductSpace.rankOne ℂ ξ ξ - InnerProductSpace.rankOne ℂ ξ (A_op v)) u‖ ≤ _
    rw [sub_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, ← sub_smul, ← inner_sub_left, norm_smul]
    calc ‖⟪ξ - A_op v, u⟫_ℂ‖ * ‖ξ‖ ≤ (‖ξ - A_op v‖ * ‖u‖) * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖ξ‖ * ‖ξ - A_op v‖ * ‖u‖ := by ring
  calc ‖compactPartState ρ (((rankOneCompact ξ ξ - rankOneCompact ξ (A_op v) : CompactIdeal H) :
        UnitizedCompact))‖
    _ = ‖ρ (((rankOneCompact ξ ξ - rankOneCompact ξ (A_op v) : CompactIdeal H) :
          UnitizedCompact))‖ := by rw [compactPartState_inr]
    _ ≤ ‖(((rankOneCompact ξ ξ - rankOneCompact ξ (A_op v) : CompactIdeal H) :
          UnitizedCompact))‖ := TauCeti.norm_apply_le_of_mem_stateSpace hρ _
    _ = ‖rankOneCompact ξ ξ - rankOneCompact ξ (A_op v)‖ := Unitization.norm_inr _
    _ ≤ ‖ξ‖ * ‖ξ - A_op v‖ := hnorm_diff
    _ ≤ (‖ξ‖ + 1) * (ε / (‖ξ‖ + 1)) :=
        mul_le_mul (by linarith) (by simpa [dist_eq_norm] using hy_dist.le)
          (norm_nonneg _) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

lemma compactPartState_mul_proj_eq_zero_of_mem_orthogonal
    (hH : ¬ FiniteDimensional ℂ H)
    {ρ : WeakDual ℂ (UnitizedCompact)} (hρ : ρ ∈ TauCeti.stateSpace (UnitizedCompact))
    {x : UnitizedCompact} (hx_norm : ‖x‖ = 1)
    (hu_x : compactPartState ρ (star x * x) = ((compactMass ρ : ℝ) : ℂ))
    {E : Submodule ℂ H} [CompleteSpace E]
    (hE_orth_le : Eᗮ ≤ (LinearMap.ker (((1 : H →L[ℂ] H) -
      star (unitizationCompactHom x) * unitizationCompactHom x).toLinearMap))ᗮ)
    (K : CompactIdeal H) :
    let Q : H →L[ℂ] H := Eᗮ.starProjection
    let KQ : CompactIdeal H :=
      ⟨K.toCLM * Q, (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_right _ Q K.mem_ideal⟩
    let QK : CompactIdeal H :=
      ⟨Q * K.toCLM, (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_left Q _ K.mem_ideal⟩
    compactPartState ρ (KQ : UnitizedCompact) = 0 ∧
      compactPartState ρ (QK : UnitizedCompact) = 0 := by
  intro Q KQ QK
  have h_rankOne (u v : H) (hv : v ∈ Eᗮ) :
      compactPartState ρ (rankOneCompact u v : UnitizedCompact) = 0 := by
    by_cases hv0 : v = 0
    · have h0 : rankOneCompact u v = 0 :=
        CompactIdealCarrier.ext (by ext w; simp [rankOneCompact, hv0]; rfl)
      rw [h0, Unitization.inr_zero, map_zero]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let ξ : H := ((‖v‖ : ℂ)⁻¹) • v
      have hξ_norm : ‖ξ‖ = 1 := by
        dsimp [ξ]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
          inv_mul_cancel₀ hv_pos.ne']
      have hξ_orth : ξ ∈ (LinearMap.ker (((1 : H →L[ℂ] H) -
          star (unitizationCompactHom x) * unitizationCompactHom x).toLinearMap))ᗮ :=
        hE_orth_le (Eᗮ.smul_mem _ hv)
      have hPξ :=
        compactPartState_rankOne_eq_zero_of_mem_orthogonal hH hρ hx_norm hu_x hξ_norm hξ_orth
      have hstar_prod : star (rankOneCompact u v : UnitizedCompact) *
          (rankOneCompact u v : UnitizedCompact) =
          (((‖u‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ)) • (rankOneCompact ξ ξ : UnitizedCompact) := by
        apply (injective_unitizationCompactHom hH)
        rw [map_mul, map_star, map_smul]
        ext w
        simp only [unitizationCompactHom_apply, Unitization.fst_inr, zero_smul,
          Unitization.snd_inr, zero_add, rankOneCompact, mul_apply_eq_comp,
          smul_apply, ContinuousLinearMap.star_eq_adjoint,
          InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply, ξ,
          inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
          inner_self_eq_norm_sq_to_K, smul_smul]
        congr 1
        have hne : ((‖v‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
        push_cast
        field_simp [hne]
        rfl
      let ω_u : UnitizedCompact →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
        (compactPartState ρ).toLinearMap
        fun a ha ↦ compactPartState_nonneg hρ ha
      have hcs := PositiveLinearMap.norm_map_star_mul_sq_le ω_u (1 : UnitizedCompact)
        ((rankOneCompact u v : CompactIdeal H) : UnitizedCompact)
      rw [star_one, one_mul, one_mul] at hcs
      have hval0 : ω_u (star (rankOneCompact u v : UnitizedCompact) *
          (rankOneCompact u v : UnitizedCompact)) = 0 := by
        change (compactPartState ρ).toLinearMap _ = 0
        rw [hstar_prod, map_smul]
        change ((‖u‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) •
          compactPartState ρ (rankOneCompact ξ ξ : UnitizedCompact) = 0
        rw [hPξ, smul_zero]
      rw [hval0, norm_zero, mul_zero] at hcs
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
  have hQ_sa : star Q = Q :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (Submodule.starProjection_isSymmetric Eᗮ)
  have h_fin_range (R : H →L[ℂ] H) (hR : (R : H →ₗ[ℂ] H).HasFiniteRange) :
      let RQ : CompactIdeal H := ⟨R * Q, ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr
        (hR.comp_right _).isCompactOperator⟩
      compactPartState ρ (RQ : UnitizedCompact) = 0 := by
    intro RQ
    let W := LinearMap.range (R : H →ₗ[ℂ] H)
    have : FiniteDimensional ℂ W := (Submodule.fg_iff_finiteDimensional W).mp hR
    let b := stdOrthonormalBasis ℂ W
    have hRQ_hom : unitizationCompactHom (RQ : UnitizedCompact) = R * Q := by
      rw [unitizationCompactHom_apply]
      simp [RQ]
    have hRQ_eq : (RQ : UnitizedCompact) =
        ∑ i, (rankOneCompact (b i : H) (Q.adjoint ((star R) (b i : H))) : UnitizedCompact) := by
      apply (injective_unitizationCompactHom hH)
      rw [map_sum, hRQ_hom]
      ext w
      simp only [unitizationCompactHom_apply, Unitization.fst_inr, zero_smul,
        Unitization.snd_inr, zero_add, rankOneCompact, mul_apply_eq_comp,
        sum_apply, InnerProductSpace.rankOne_apply]
      have hRw : R (Q w) ∈ W := ⟨Q w, rfl⟩
      have hexp := b.sum_repr ⟨R (Q w), hRw⟩
      have hval := congrArg Subtype.val hexp
      simp only [Submodule.coe_sum, Submodule.coe_smul, OrthonormalBasis.repr_apply_apply,
        Submodule.coe_inner] at hval
      have hterm (i) : ⟪(b i : H), R (Q w)⟫_ℂ = ⟪Q.adjoint ((star R) (b i : H)), w⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint,
          ← ContinuousLinearMap.adjoint_inner_left R (Q w) (b i : H),
          ← ContinuousLinearMap.adjoint_inner_left Q w
            ((ContinuousLinearMap.adjoint R) (b i : H))]
      simp_rw [hterm] at hval
      simpa [mul_comm] using hval.symm
    rw [hRQ_eq]
    change (compactPartState ρ).toLinearMap _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    refine h_rankOne _ _ ?_
    rw [← Submodule.starProjection_eq_self_iff]
    have hQ_adj : Q.adjoint = Q := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact hQ_sa
    change Q (Q.adjoint ((star R) (b i : H))) = Q.adjoint ((star R) (b i : H))
    rw [hQ_adj, ← mul_apply_eq_comp, Eᗮ.isIdempotentElem_starProjection.eq]
  have hKQ_aux (K₀ : CompactIdeal H) :
      let K₀Q : CompactIdeal H := ⟨K₀.toCLM * Q,
        (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_right _ Q K₀.mem_ideal⟩
      compactPartState ρ (K₀Q : UnitizedCompact) = 0 := by
    intro K₀Q
    refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
    rw [zero_add]
    obtain ⟨R, hR, hKR⟩ := ContinuousLinearMap.exists_hasFiniteRange_norm_sub_le
      (ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp K₀.mem_ideal) hε
    let RQ : CompactIdeal H := ⟨R * Q, ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr
      (hR.comp_right _).isCompactOperator⟩
    have hRQ0 : compactPartState ρ (RQ : UnitizedCompact) = 0 := h_fin_range R hR
    have hsub : compactPartState ρ (K₀Q : UnitizedCompact) =
        compactPartState ρ (((K₀Q - RQ : CompactIdeal H) : UnitizedCompact)) := by
      rw [Unitization.inr_sub]
      change (compactPartState ρ).toLinearMap _ =
        (compactPartState ρ).toLinearMap ((K₀Q : UnitizedCompact) - (RQ : UnitizedCompact))
      rw [map_sub]
      change compactPartState ρ (K₀Q : UnitizedCompact) =
        compactPartState ρ (K₀Q : UnitizedCompact) - compactPartState ρ (RQ : UnitizedCompact)
      rw [hRQ0, sub_zero]
    have hQ_le : ‖Q‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul]
      exact Eᗮ.norm_starProjection_apply_le v
    rw [hsub, compactPartState_inr]
    calc ‖ρ (((K₀Q - RQ : CompactIdeal H) : UnitizedCompact))‖
      _ ≤ ‖(((K₀Q - RQ : CompactIdeal H) : UnitizedCompact))‖ :=
          TauCeti.norm_apply_le_of_mem_stateSpace hρ _
      _ = ‖K₀Q - RQ‖ := Unitization.norm_inr _
      _ = ‖(K₀.toCLM - R) * Q‖ := by
          change ‖K₀.toCLM * Q - R * Q‖ = _
          rw [← sub_mul]
      _ ≤ ‖K₀.toCLM - R‖ * ‖Q‖ := norm_mul_le _ _
      _ ≤ ε * 1 := mul_le_mul hKR hQ_le (norm_nonneg Q) hε.le
      _ = ε := mul_one ε
  refine ⟨hKQ_aux K, ?_⟩
  let KstarQ : CompactIdeal H := ⟨(star K.toCLM) * Q,
    (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_right _ Q (star K).mem_ideal⟩
  have hQK_eq : QK = star KstarQ := by
    ext w
    change (Q * K.toCLM) w = (star (star K.toCLM * Q)) w
    simp only [star_mul, star_star, hQ_sa]
  rw [hQK_eq, compactPartState_inr, Unitization.inr_star]
  obtain ⟨ω, -, hω_eq⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hρ
  have hω_apply (y : UnitizedCompact) : ω y = ρ y := DFunLike.congr_fun hω_eq y
  have hst := map_star ω (KstarQ : UnitizedCompact)
  have h0 : ω (KstarQ : UnitizedCompact) = 0 := by
    rw [hω_apply, ← compactPartState_inr]
    exact hKQ_aux (star K)
  rw [h0, star_zero, hω_apply] at hst
  exact hst

end UnitizedCompacts

end Papers.arxiv_2511_15086

end
