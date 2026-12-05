module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Gioia, Anton A. Burkov, Taylor L.
   Hughes, "No-go theorem for single time-reversal invariant symmetry-protected Dirac fermions
   in 3+1d", arXiv:2508.19329 (v1), https://arxiv.org/abs/2508.19329. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19329.IRDiracAlgebra
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.RepresentationTheory.SU2.Weyl.Basic

/-!
# IR Symmetry Quotients, Case 1 TR Rigidity, and Case 2 Pin⁻(2) Vortex Action

Formalizes Sections 3.3–3.5 of arXiv:2508.19329v1 under standard Lean axioms:
1. `U(2) ≃* (U(1)_A × SU(2)) ⧸ ℤ₂` (`eq:U(2)decomp`).
2. `G_IR_bar = (U(2) ⋊ ℤ₄^T) ⧸ ℤ₂` (`eq:GIRbar`), canonical embeddings, and TR parity sign.
3. Case 1 centralizer `C_{U(2)}(U(1)_V)`, `Θ`-extended symmetry group (`eq:prot`), TR crystalline
   rigidity (`eq:nom`, `eq:centerIRgroup`), and odd-order point-group obstruction.
4. Case 2 normalizer `Pin⁻(2)` inside `N_{U(2)}(U(1)_V)`, counterexample & repair for Eq. (805)
   in `G_IR_bar`, and vortex mass-plane rotations `M(α, β)` (`eq:massparameter`).
-/

@[expose] public section

namespace Papers.arxiv_2508_19329

open Complex Matrix

private theorem coe_u1AHom (z : Circle) :
    (u1AHom z : Matrix (Fin 2) (Fin 2) ℂ) = (z : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl

private theorem coe_su2ToUnitary (g : TauCeti.SU2) :
    (su2ToUnitary g : Matrix (Fin 2) (Fin 2) ℂ) = (g : Matrix (Fin 2) (Fin 2) ℂ) := rfl

private theorem coe_u1VHom (z : Circle) :
    (u1VHom z : Matrix (Fin 2) (Fin 2) ℂ) = TauCeti.SU2.torusMatrix z :=
  TauCeti.SU2.coe_torusHom z

private theorem coe_z2RMat : (z2RMat : Matrix (Fin 2) (Fin 2) ℂ) = pauliZ := rfl

private theorem unitaryMassAct_apply (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    unitaryMassAct U M =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * M * (U : Matrix (Fin 2) (Fin 2) ℂ)ᵀ := rfl

private theorem sym2Mass_apply (m : Fin 6 → ℝ) :
    sym2Mass m = !![(m 2 : ℂ) + (m 3 : ℂ) + ((m 4 : ℂ) + (m 5 : ℂ)) * I,
      (m 0 : ℂ) + (m 1 : ℂ) * I; (m 0 : ℂ) + (m 1 : ℂ) * I,
      (m 2 : ℂ) - (m 3 : ℂ) + ((m 4 : ℂ) - (m 5 : ℂ)) * I] := rfl

private theorem u1AHom_comm (z : Circle) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    u1AHom z * U = U * u1AHom z := by
  ext i j; simp [coe_u1AHom]

private theorem u1AHom_mul_conj (z : Circle) (U V : Matrix.unitaryGroup (Fin 2) ℂ) :
    (u1AHom z * U) * V * (u1AHom z * U)⁻¹ = U * V * U⁻¹ := by
  calc
    (u1AHom z * U) * V * (u1AHom z * U)⁻¹
        = u1AHom z * (U * V * U⁻¹) * (u1AHom z)⁻¹ := by rw [_root_.mul_inv_rev]; group
    _ = U * V * U⁻¹ := by rw [u1AHom_comm, mul_assoc, mul_inv_cancel, mul_one]

private theorem su2ToUnitary_injective : Function.Injective su2ToUnitary := fun _ _ h =>
  Subtype.ext (congrArg (fun U : Matrix.unitaryGroup (Fin 2) ℂ =>
    (U : Matrix (Fin 2) (Fin 2) ℂ)) h)

private theorem u1AHom_injective : Function.Injective u1AHom := fun z w h => Circle.ext <| by
  have h00 := congrArg (fun U : Matrix.unitaryGroup (Fin 2) ℂ =>
    (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  rw [coe_u1AHom, coe_u1AHom] at h00; simpa using h00

private theorem u1VHom_injective : Function.Injective u1VHom := fun z w h => Circle.ext <| by
  have h00 := congrArg (fun U : Matrix.unitaryGroup (Fin 2) ℂ =>
    (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  rw [coe_u1VHom, coe_u1VHom] at h00; simpa using h00

private theorem u1AHom_neg_one : u1AHom (-1) = -1 := by
  ext i j; simp [coe_u1AHom, Unitary.coe_neg]

private theorem u1VHom_neg_one : u1VHom (-1) = -1 := by
  ext i j; rw [coe_u1VHom, Unitary.coe_neg, Matrix.UnitaryGroup.one_val]
  fin_cases i <;> fin_cases j <;> simp

private theorem u1VHom_eq_comp (z : Circle) :
    u1VHom z = su2ToUnitary (TauCeti.SU2.torusHom z) := rfl

private theorem z2RMat_sq : z2RMat * z2RMat = 1 := by
  ext i j; simp [coe_z2RMat]; rfl

/-! ## 1. Decomposition `U(2) ≃* (U(1)_A × SU(2)) ⧸ ℤ₂` -/

/-- Product homomorphism `(z, g) ↦ u1AHom z * su2ToUnitary g` from `U(1)_A × SU(2)` to `U(2)`. -/
noncomputable def u1ASu2ToUnitary : Circle × TauCeti.SU2 →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun p := u1AHom p.1 * su2ToUnitary p.2
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_assoc]
    rw [← mul_assoc (u1AHom q.1), u1AHom_comm q.1 (su2ToUnitary p.2), mul_assoc]

@[simp] theorem u1ASu2ToUnitary_apply (p : Circle × TauCeti.SU2) :
    u1ASu2ToUnitary p = u1AHom p.1 * su2ToUnitary p.2 := rfl

/-- Surjectivity of `u1ASu2ToUnitary : U(1)_A × SU(2) →* U(2)` (`eq:U(2)decomp`). -/
theorem u1ASu2ToUnitary_surjective : Function.Surjective u1ASu2ToUnitary := by
  intro U
  have hnorm : ‖(U : Matrix (Fin 2) (Fin 2) ℂ).det‖ = 1 := by
    have hn := congrArg norm (Matrix.det_of_mem_unitary U.2).1
    rw [norm_mul, norm_star, norm_one] at hn
    nlinarith [norm_nonneg (U : Matrix (Fin 2) (Fin 2) ℂ).det]
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective
    (⟨(U : Matrix (Fin 2) (Fin 2) ℂ).det, mem_sphere_zero_iff_norm.mpr hnorm⟩ : Circle)
  let z : Circle := Circle.exp (θ / 2)
  have hz2 : (z : ℂ) ^ 2 = (U : Matrix (Fin 2) (Fin 2) ℂ).det := by
    have hzsq := congrArg (fun c : Circle => (c : ℂ)) <|
      (Circle.exp_add (θ / 2) (θ / 2)).symm.trans (by simpa [add_halves] using hθ)
    simpa [z, sq, Circle.coe_mul] using hzsq
  let V : Matrix.unitaryGroup (Fin 2) ℂ := u1AHom z⁻¹ * U
  have hdetV : (V : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    have hV : (V : Matrix (Fin 2) (Fin 2) ℂ) = ((z : ℂ)⁻¹) • (U : Matrix (Fin 2) (Fin 2) ℂ) := by
      dsimp [V]
      rw [coe_u1AHom, smul_mul_assoc, one_mul]
      congr 1
    rw [hV, Matrix.det_smul, Fintype.card_fin, inv_pow, hz2,
      inv_mul_cancel₀ (Matrix.UnitaryGroup.det_isUnit U).ne_zero]
  have hUV : u1AHom z * V = U := by
    dsimp [V]; rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  refine ⟨(z, ⟨(V : Matrix (Fin 2) (Fin 2) ℂ),
    Matrix.mem_specialUnitaryGroup_iff.mpr ⟨V.2, hdetV⟩⟩), Subtype.ext ?_⟩
  exact congrArg (fun A : Matrix.unitaryGroup (Fin 2) ℂ => (A : Matrix (Fin 2) (Fin 2) ℂ)) hUV

/-- Every `U ∈ U(2)` decomposes as `u1AHom z * su2ToUnitary g`. -/
theorem exists_u1AHom_mul_su2ToUnitary (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ (z : Circle) (g : TauCeti.SU2), U = u1AHom z * su2ToUnitary g := by
  obtain ⟨⟨z, g⟩, h⟩ := u1ASu2ToUnitary_surjective U
  exact ⟨z, g, h.symm⟩

/-- The kernel of `U(1)_A × SU(2) →* U(2)` is `ℤ₂ = ⟨(-1, -1)⟩` (`eq:U(2)decomp`). -/
theorem u1ASu2ToUnitary_ker :
    u1ASu2ToUnitary.ker = Subgroup.zpowers ((-1 : Circle), TauCeti.SU2.torusHom (-1)) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ?_)
  · rintro ⟨z, g⟩ hz
    rw [MonoidHom.mem_ker, u1ASu2ToUnitary_apply] at hz
    have hmat : (z : ℂ) • (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      simpa [Matrix.UnitaryGroup.mul_val, coe_u1AHom, coe_su2ToUnitary] using
        congrArg Subtype.val hz
    have hdet : (z : ℂ) ^ 2 = 1 := by
      have hd := congrArg Matrix.det hmat
      rw [Matrix.det_smul, Fintype.card_fin, (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2,
        mul_one, Matrix.det_one] at hd
      exact hd
    rcases sq_eq_one_iff.mp hdet with hz1 | hzm1
    · have hz' : z = 1 := Circle.ext (by simpa using hz1)
      subst hz'
      have hg : g = 1 := su2ToUnitary_injective (by simpa using hz)
      subst hg; exact Subgroup.one_mem _
    · have hz' : z = -1 := Circle.ext (by simpa using hzm1)
      subst hz'
      have hg : g = TauCeti.SU2.torusHom (-1) := su2ToUnitary_injective <| by
        ext i j
        have h1 : (g : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
          simpa [smul_smul] using congrArg (fun M => (-1 : ℂ) • M) hmat
        rw [coe_su2ToUnitary, coe_su2ToUnitary, TauCeti.SU2.coe_torusHom, h1]
        fin_cases i <;> fin_cases j <;> simp
      subst hg; exact Subgroup.mem_zpowers _
  · rw [MonoidHom.mem_ker, u1ASu2ToUnitary_apply, u1AHom_neg_one, ← u1VHom_eq_comp,
      u1VHom_neg_one]
    ext i j; simp

/-- Canonical isomorphism `(U(1)_A × SU(2)) ⧸ ℤ₂ ≃* U(2)` (`eq:U(2)decomp`). -/
noncomputable def u2MulEquivQuot :
    (Circle × TauCeti.SU2) ⧸ u1ASu2ToUnitary.ker ≃* Matrix.unitaryGroup (Fin 2) ℂ :=
  QuotientGroup.quotientKerEquivOfSurjective u1ASu2ToUnitary u1ASu2ToUnitary_surjective

@[simp] theorem u2MulEquivQuot_mk (z : Circle) (g : TauCeti.SU2) :
    u2MulEquivQuot (QuotientGroup.mk (z, g)) = u1AHom z * su2ToUnitary g := rfl

/-! ## 2. Infrared Group `G_IR_bar = (U(2) ⋊ ℤ₄^T) ⧸ ℤ₂` -/

/-- Entrywise complex conjugation automorphism of `U(2)` induced by time reversal `Θ`. -/
def u2StarAut : MulAut (Matrix.unitaryGroup (Fin 2) ℂ) where
  toFun := Matrix.UnitaryGroup.map_star
  invFun := Matrix.UnitaryGroup.map_star
  left_inv U := by ext i j; simp
  right_inv U := by ext i j; simp
  map_mul' U V := by ext i j; simp [Matrix.mul_apply]

theorem u2StarAut_apply (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    u2StarAut U = Matrix.UnitaryGroup.map_star U := rfl

theorem coe_u2StarAut (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (u2StarAut U : Matrix (Fin 2) (Fin 2) ℂ) = (U : Matrix (Fin 2) (Fin 2) ℂ).map star := rfl

@[simp] theorem u2StarAut_mul_self : u2StarAut * u2StarAut = 1 := by
  ext U i j; simp [u2StarAut_apply]

@[simp] theorem u2StarAut_sq : u2StarAut ^ 2 = 1 := by rw [sq, u2StarAut_mul_self]

@[simp] theorem u2StarAut_neg (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    u2StarAut (-U) = -u2StarAut U := by
  ext i j; simp [coe_u2StarAut, Unitary.coe_neg]

theorem u2StarAut_neg_one : u2StarAut (-1 : Matrix.unitaryGroup (Fin 2) ℂ) = -1 := by
  rw [u2StarAut_neg, map_one]

@[simp] theorem u2StarAut_u1AHom (z : Circle) : u2StarAut (u1AHom z) = u1AHom z⁻¹ := by
  ext i j
  have hz : star (z : ℂ) = ((z⁻¹ : Circle) : ℂ) := (Circle.coe_inv_eq_conj z).symm
  simp only [coe_u2StarAut, Matrix.map_apply, coe_u1AHom, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, star_mul, hz]
  split_ifs <;> simp

@[simp] theorem u2StarAut_u1VHom (z : Circle) : u2StarAut (u1VHom z) = u1VHom z⁻¹ := by
  ext i j
  have hz : star (z : ℂ) = ((z⁻¹ : Circle) : ℂ) := (Circle.coe_inv_eq_conj z).symm
  rw [coe_u2StarAut, Matrix.map_apply, coe_u1VHom, coe_u1VHom]
  fin_cases i <;> fin_cases j <;> simp [hz]

@[simp] theorem u2StarAut_z2RMat : u2StarAut z2RMat = z2RMat := by
  ext i j; rw [coe_u2StarAut, Matrix.map_apply, coe_z2RMat, pauliZ_eq_of]
  fin_cases i <;> fin_cases j <;> simp

@[simp] theorem u2StarAut_weylElement :
    u2StarAut (su2ToUnitary TauCeti.SU2.weylElement) = su2ToUnitary TauCeti.SU2.weylElement := by
  ext i j
  rw [coe_u2StarAut, Matrix.map_apply, coe_su2ToUnitary, TauCeti.SU2.coe_weylElement,
    TauCeti.SU2.weylMatrix_def]
  fin_cases i <;> fin_cases j <;> simp

/-- Action of `ℤ₄^T` on `U(2)` sending odd elements to complex conjugation `u2StarAut`. -/
def trZMod4Act : Multiplicative (ZMod 4) →* MulAut (Matrix.unitaryGroup (Fin 2) ℂ) where
  toFun k := if k.toAdd.val % 2 = 1 then u2StarAut else 1
  map_one' := by simp
  map_mul' a b := by
    have hval : (a.toAdd + b.toAdd).val % 2 = (a.toAdd.val + b.toAdd.val) % 2 := by
      rw [ZMod.val_add]; omega
    simp only [toAdd_mul, hval]
    have ha : a.toAdd.val % 2 = 0 ∨ a.toAdd.val % 2 = 1 := by omega
    have hb : b.toAdd.val % 2 = 0 ∨ b.toAdd.val % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, Nat.add_mod]

@[simp] theorem trZMod4Act_ofAdd_one :
    trZMod4Act (Multiplicative.ofAdd (1 : ZMod 4)) = u2StarAut := by
  change (if (Multiplicative.ofAdd (1 : ZMod 4)).toAdd.val % 2 = 1 then u2StarAut else 1) =
    u2StarAut
  exact ite_eq_left_iff.mpr fun h => absurd (by decide) h

@[simp] theorem trZMod4Act_ofAdd_two : trZMod4Act (Multiplicative.ofAdd (2 : ZMod 4)) = 1 := by
  change (if (Multiplicative.ofAdd (2 : ZMod 4)).toAdd.val % 2 = 1 then u2StarAut else 1) = 1
  exact ite_eq_right_iff.mpr fun h => absurd h (by decide)

/-- Semidirect product `U(2) ⋊ ℤ₄^T` prior to the fermion-parity `ℤ₂` quotient (`eq:GIRbar`). -/
abbrev GIRSemi : Type := Matrix.unitaryGroup (Fin 2) ℂ ⋊[trZMod4Act] Multiplicative (ZMod 4)

/-- Fermion-parity element `(-1, 2) ∈ U(2) ⋊ ℤ₄^T` identifying `(-1) ∈ U(2)` with `Θ²`. -/
def fermionParityZ2Elem : GIRSemi := ⟨-1, Multiplicative.ofAdd (2 : ZMod 4)⟩

@[simp] theorem fermionParityZ2Elem_sq : fermionParityZ2Elem ^ 2 = 1 := by
  rw [sq]; ext
  · simp [fermionParityZ2Elem]
  · decide

theorem fermionParityZ2Elem_mem_center : fermionParityZ2Elem ∈ Subgroup.center GIRSemi := by
  rw [Subgroup.mem_center_iff]; rintro ⟨U, k⟩
  have htr : trZMod4Act k (-1 : Matrix.unitaryGroup (Fin 2) ℂ) = -1 := by
    change (if k.toAdd.val % 2 = 1 then u2StarAut else 1) (-1) = -1
    split_ifs
    · exact u2StarAut_neg_one
    · simp
  have h2 : Multiplicative.ofAdd (2 : ZMod 4) * k = k * Multiplicative.ofAdd (2 : ZMod 4) :=
    mul_comm _ _
  ext
  · simp [fermionParityZ2Elem, htr, Unitary.coe_neg]
  · simp [fermionParityZ2Elem, h2]

/-- Normal `ℤ₂` subgroup generated by `(-1, Θ²) ∈ U(2) ⋊ ℤ₄^T` (`eq:GIRbar`). -/
def z2QuotSubgroup : Subgroup GIRSemi := Subgroup.zpowers fermionParityZ2Elem

instance instNormalZ2QuotSubgroup : z2QuotSubgroup.Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr fermionParityZ2Elem_mem_center)

theorem mem_z2QuotSubgroup_iff {x : GIRSemi} :
    x ∈ z2QuotSubgroup ↔ x = 1 ∨ x = fermionParityZ2Elem := by
  refine ⟨fun hx => ?_, by rintro (rfl | rfl) <;>
    [exact Subgroup.one_mem _; exact Subgroup.mem_zpowers _]⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hk : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
  rcases Int.emod_two_eq_zero_or_one k with h0 | h1
  · left; rw [hk, h0, add_zero, _root_.zpow_mul, zpow_ofNat, fermionParityZ2Elem_sq,
      _root_.one_zpow]
  · right; rw [hk, h1, _root_.zpow_add, _root_.zpow_mul, zpow_ofNat, fermionParityZ2Elem_sq,
      _root_.one_zpow, one_mul, zpow_one]

/-- Infrared symmetry quotient `G_IR_bar = (U(2) ⋊ ℤ₄^T) ⧸ ℤ₂` (`eq:GIRbar`). -/
abbrev GIRBar : Type := GIRSemi ⧸ z2QuotSubgroup

/-- Quotient projection `U(2) ⋊ ℤ₄^T →* G_IR_bar`. -/
noncomputable def girBarMk : GIRSemi →* GIRBar := QuotientGroup.mk' z2QuotSubgroup

/-- Canonical embedding `U(2) →* G_IR_bar`. -/
noncomputable def u2ToGIRBar : Matrix.unitaryGroup (Fin 2) ℂ →* GIRBar :=
  girBarMk.comp SemidirectProduct.inl

theorem u2ToGIRBar_injective : Function.Injective u2ToGIRBar := by
  rw [injective_iff_map_eq_one]; intro U hU
  rcases mem_z2QuotSubgroup_iff.mp ((QuotientGroup.eq_one_iff _).mp hU) with h1 | h2
  · exact SemidirectProduct.inl_injective h1
  · have h2' : (1 : Multiplicative (ZMod 4)) = Multiplicative.ofAdd (2 : ZMod 4) :=
      congrArg SemidirectProduct.right h2
    exact absurd h2' (by decide)

/-- Canonical embedding `U(1)_V →* G_IR_bar`. -/
noncomputable def u1VToGIRBar : Circle →* GIRBar := u2ToGIRBar.comp u1VHom

/-- Canonical embedding `U(1)_A →* G_IR_bar`. -/
noncomputable def u1AToGIRBar : Circle →* GIRBar := u2ToGIRBar.comp u1AHom

theorem u1VToGIRBar_injective : Function.Injective u1VToGIRBar :=
  u2ToGIRBar_injective.comp u1VHom_injective

theorem u1AToGIRBar_injective : Function.Injective u1AToGIRBar :=
  u2ToGIRBar_injective.comp u1AHom_injective

/-- Infrared time-reversal generator `Θ̄ ∈ G_IR_bar` (`eq:GIRbar`). -/
noncomputable def thetaBar : GIRBar :=
  girBarMk (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4)))

@[simp] theorem thetaBar_sq : thetaBar ^ 2 = u2ToGIRBar (-1) := by
  have hpow : (SemidirectProduct.inr (φ := trZMod4Act) (Multiplicative.ofAdd (1 : ZMod 4))) ^ 2 =
      SemidirectProduct.inr (Multiplicative.ofAdd (2 : ZMod 4)) := by rw [sq, ← map_mul]; rfl
  rw [thetaBar, ← map_pow, hpow]
  change girBarMk _ = girBarMk _
  symm; refine (QuotientGroup.eq).mpr ?_; rw [mem_z2QuotSubgroup_iff]; right
  ext
  · simp [fermionParityZ2Elem, Unitary.coe_neg]
  · decide

theorem thetaBar_sq_eq_u1V : thetaBar ^ 2 = u1VToGIRBar (-1) := by
  rw [thetaBar_sq, u1VToGIRBar, MonoidHom.comp_apply, u1VHom_neg_one]

@[simp] theorem thetaBar_pow_four : thetaBar ^ 4 = 1 := by
  have h : thetaBar ^ 4 = (thetaBar ^ 2) ^ 2 := pow_mul thetaBar 2 2
  rw [h, thetaBar_sq, ← map_pow]
  simp

@[simp] theorem thetaBar_conj_u2 (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    thetaBar * u2ToGIRBar U * thetaBar⁻¹ = u2ToGIRBar (u2StarAut U) := by
  have hin : (SemidirectProduct.inr (φ := trZMod4Act) (Multiplicative.ofAdd (1 : ZMod 4))) *
      SemidirectProduct.inl U *
      (SemidirectProduct.inr (φ := trZMod4Act) (Multiplicative.ofAdd (1 : ZMod 4)))⁻¹ =
      SemidirectProduct.inl (u2StarAut U) := by
    ext <;> simp [trZMod4Act_ofAdd_one]
  change girBarMk _ * girBarMk _ * (girBarMk _)⁻¹ = girBarMk _
  rw [← map_inv, ← map_mul, ← map_mul, hin]

@[simp] theorem thetaBar_conj_u1AToGIRBar (α : Circle) :
    thetaBar * u1AToGIRBar α * thetaBar⁻¹ = u1AToGIRBar α⁻¹ := by
  simp only [u1AToGIRBar, MonoidHom.comp_apply, thetaBar_conj_u2, u2StarAut_u1AHom]

@[simp] theorem thetaBar_conj_u1VToGIRBar (β : Circle) :
    thetaBar * u1VToGIRBar β * thetaBar⁻¹ = u1VToGIRBar β⁻¹ := by
  simp only [u1VToGIRBar, MonoidHom.comp_apply, thetaBar_conj_u2, u2StarAut_u1VHom]

theorem thetaBar_inv_conj_u1VToGIRBar (β : Circle) :
    thetaBar⁻¹ * u1VToGIRBar β * thetaBar = u1VToGIRBar β⁻¹ := by
  have h := thetaBar_conj_u1VToGIRBar β⁻¹; rw [inv_inv] at h
  calc
    thetaBar⁻¹ * u1VToGIRBar β * thetaBar
        = thetaBar⁻¹ * (thetaBar * u1VToGIRBar β⁻¹ * thetaBar⁻¹) * thetaBar := by rw [h]
    _ = u1VToGIRBar β⁻¹ := by group

/-- Anti-unitarity parity projection `G_IR_bar →* Multiplicative (ZMod 2)` (trivial on `U(2)`). -/
noncomputable def girBarTRSign : GIRBar →* Multiplicative (ZMod 2) :=
  QuotientGroup.lift z2QuotSubgroup
    ((AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))).comp
      SemidirectProduct.rightHom)
    (fun _ hx => by rcases mem_z2QuotSubgroup_iff.mp hx with rfl | rfl <;> [simp; decide])

@[simp] theorem girBarTRSign_u2ToGIRBar (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    girBarTRSign (u2ToGIRBar U) = 1 := by simp [girBarTRSign, u2ToGIRBar, girBarMk]

@[simp] theorem girBarTRSign_thetaBar :
    girBarTRSign thetaBar = Multiplicative.ofAdd (1 : ZMod 2) := by
  change girBarTRSign (QuotientGroup.mk _) = _; simp [girBarTRSign]

theorem girBarTRSign_thetaBar_ne_one : girBarTRSign thetaBar ≠ 1 := by
  rw [girBarTRSign_thetaBar]; decide

/-- Every element of `G_IR_bar` lies in the `U(2)` subgroup or the `Θ̄ · U(2)` coset. -/
theorem eq_u2ToGIRBar_or_thetaBar_mul_u2ToGIRBar (x : GIRBar) :
    (∃ U : Matrix.unitaryGroup (Fin 2) ℂ, x = u2ToGIRBar U) ∨
      (∃ U : Matrix.unitaryGroup (Fin 2) ℂ, x = thetaBar * u2ToGIRBar U) := by
  obtain ⟨⟨U, k⟩, rfl⟩ := QuotientGroup.mk_surjective x
  have hfp : girBarMk fermionParityZ2Elem = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
  have h1 : ∀ V : Matrix.unitaryGroup (Fin 2) ℂ,
      girBarMk ⟨V, Multiplicative.ofAdd (1 : ZMod 4)⟩ = thetaBar * u2ToGIRBar (u2StarAut V) := by
    intro V
    have hmul : (SemidirectProduct.inr (φ := trZMod4Act) (Multiplicative.ofAdd (1 : ZMod 4))) *
        SemidirectProduct.inl (u2StarAut V) = ⟨V, Multiplicative.ofAdd (1 : ZMod 4)⟩ := by
      ext <;> simp [coe_u2StarAut]
    change girBarMk _ = girBarMk _ * girBarMk _; rw [← map_mul, hmul]
  have hk : k = Multiplicative.ofAdd k.toAdd := rfl
  rw [hk]
  generalize k.toAdd = k0
  fin_cases k0
  · exact Or.inl ⟨U, rfl⟩
  · exact Or.inr ⟨u2StarAut U, h1 U⟩
  · refine Or.inl ⟨-U, ?_⟩
    have hmul : fermionParityZ2Elem * SemidirectProduct.inl (-U) =
        (⟨U, Multiplicative.ofAdd (2 : ZMod 4)⟩ : GIRSemi) := by
      ext <;> simp [fermionParityZ2Elem]
    change girBarMk ⟨U, Multiplicative.ofAdd (2 : ZMod 4)⟩ = girBarMk (SemidirectProduct.inl (-U))
    rw [← hmul, map_mul, hfp, one_mul]
  · refine Or.inr ⟨u2StarAut (-U), ?_⟩
    rw [← h1 (-U)]
    have hmul : fermionParityZ2Elem * (⟨-U, Multiplicative.ofAdd (1 : ZMod 4)⟩ : GIRSemi) =
        (⟨U, Multiplicative.ofAdd (3 : ZMod 4)⟩ : GIRSemi) := by
      ext
      · simp [fermionParityZ2Elem]
      · simp only [SemidirectProduct.mk_eq_inl_mul_inr, SemidirectProduct.mul_right,
          SemidirectProduct.right_inl, SemidirectProduct.right_inr, one_mul, toAdd_mul,
          toAdd_ofAdd]
        decide
    change girBarMk ⟨U, Multiplicative.ofAdd (3 : ZMod 4)⟩ =
      girBarMk ⟨-U, Multiplicative.ofAdd (1 : ZMod 4)⟩
    rw [← hmul, map_mul, hfp, one_mul]

theorem girBarTRSign_ker : girBarTRSign.ker = u2ToGIRBar.range := by
  refine le_antisymm ?_ (by rintro _ ⟨U, rfl⟩; simp)
  intro x hx
  rcases eq_u2ToGIRBar_or_thetaBar_mul_u2ToGIRBar x with ⟨U, rfl⟩ | ⟨U, rfl⟩
  · exact ⟨U, rfl⟩
  · rw [MonoidHom.mem_ker, map_mul, girBarTRSign_u2ToGIRBar, mul_one] at hx
    exact absurd hx girBarTRSign_thetaBar_ne_one

/-- Compatibility of `Θ` and `U(2)` actions on `Sym₂(ℂ)` masses. -/
theorem thetaMassAct_unitaryMassAct (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    thetaMassAct (unitaryMassAct U M) = unitaryMassAct (u2StarAut U) (thetaMassAct M) := by
  change (unitaryMassAct U M).map star = unitaryMassAct (u2StarAut U) (M.map star)
  rw [unitaryMassAct_apply, unitaryMassAct_apply, coe_u2StarAut]
  ext i j; simp [Matrix.mul_apply]

/-! ## 3. Case 1: Centralizer of `U(1)_V`, Eq. (542), TR Rigidity, and Odd-Order Obstruction -/

theorem mem_centralizer_u1V_iff_exists (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    U ∈ Subgroup.centralizer (Set.range u1VHom) ↔ ∃ α β : Circle, U = u1AHom α * u1VHom β := by
  refine ⟨fun hU => ?_, ?_⟩
  · obtain ⟨α, g, rfl⟩ := exists_u1AHom_mul_su2ToUnitary U
    have hg : g ∈ Subgroup.centralizer (TauCeti.SU2.torus : Set TauCeti.SU2) := by
      intro x hx
      obtain ⟨w, rfl⟩ := TauCeti.SU2.mem_torus_iff_exists_torusHom.mp hx
      have hc := Subgroup.mem_centralizer_iff.mp hU (u1VHom w) ⟨w, rfl⟩
      have hc' : u1AHom α * (su2ToUnitary (TauCeti.SU2.torusHom w) * su2ToUnitary g) =
          u1AHom α * (su2ToUnitary g * su2ToUnitary (TauCeti.SU2.torusHom w)) := by
        calc
          u1AHom α * (su2ToUnitary (TauCeti.SU2.torusHom w) * su2ToUnitary g)
              = (u1AHom α * su2ToUnitary (TauCeti.SU2.torusHom w)) * su2ToUnitary g := by
            rw [mul_assoc]
          _ = (su2ToUnitary (TauCeti.SU2.torusHom w) * u1AHom α) * su2ToUnitary g := by
            rw [u1AHom_comm]
          _ = u1VHom w * (u1AHom α * su2ToUnitary g) := by
            rw [← u1VHom_eq_comp, mul_assoc]
          _ = (u1AHom α * su2ToUnitary g) * u1VHom w := hc
          _ = u1AHom α * (su2ToUnitary g * su2ToUnitary (TauCeti.SU2.torusHom w)) := by
            rw [u1VHom_eq_comp, mul_assoc]
      exact su2ToUnitary_injective (by simpa [map_mul] using mul_left_cancel hc')
    obtain ⟨β, rfl⟩ := TauCeti.SU2.mem_torus_iff_exists_torusHom.mp
      (TauCeti.SU2.centralizer_torus ▸ hg)
    exact ⟨α, β, rfl⟩
  · rintro ⟨α, β, rfl⟩ _ ⟨w, rfl⟩
    rw [← mul_assoc, ← u1AHom_comm α (u1VHom w), mul_assoc, mul_assoc,
      ← map_mul u1VHom w β, mul_comm w β, map_mul, ← mul_assoc]

/-- An element of `U(2)` centralizes `U(1)_V` iff it is diagonal (`sec:case1symm`). -/
theorem mem_centralizer_u1V_iff_isDiag (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    U ∈ Subgroup.centralizer (Set.range u1VHom) ↔
      Matrix.IsDiag (U : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨fun hU => ?_, fun hdiag => ?_⟩
  · obtain ⟨α, β, rfl⟩ := (mem_centralizer_u1V_iff_exists U).mp hU
    intro i j hij
    rw [Matrix.UnitaryGroup.mul_val, coe_u1AHom, coe_u1VHom, smul_mul_assoc, one_mul]
    fin_cases i <;> fin_cases j <;> simp_all
  · obtain ⟨α, g, rfl⟩ := exists_u1AHom_mul_su2ToUnitary U
    have hg : Matrix.IsDiag (g : Matrix (Fin 2) (Fin 2) ℂ) := fun {i j} hij => by
      have hijU := hdiag hij
      rw [Matrix.UnitaryGroup.mul_val, coe_u1AHom, coe_su2ToUnitary, smul_mul_assoc, one_mul,
        Matrix.smul_apply, smul_eq_mul] at hijU
      exact (mul_eq_zero.mp hijU).resolve_left α.coe_ne_zero
    obtain ⟨β, rfl⟩ := TauCeti.SU2.mem_torus_iff_exists_torusHom.mp
      (TauCeti.SU2.mem_torus_iff.mpr hg)
    exact (mem_centralizer_u1V_iff_exists _).mpr ⟨α, β, rfl⟩

/-- `C_{U(2)}(U(1)_V) = (U(1)_A × U(1)_V) ⧸ ℤ₂` (`sec:case1symm`). -/
theorem centralizer_u1V_in_U2 :
    Subgroup.centralizer (Set.range u1VHom) = u1AHom.range ⊔ u1VHom.range := by
  refine le_antisymm (fun U hU => ?_) (sup_le ?_ ?_)
  · obtain ⟨α, β, rfl⟩ := (mem_centralizer_u1V_iff_exists U).mp hU
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨α, rfl⟩) (Subgroup.mem_sup_right ⟨β, rfl⟩)
  · rintro _ ⟨α, rfl⟩; exact (mem_centralizer_u1V_iff_exists _).mpr ⟨α, 1, by simp⟩
  · rintro _ ⟨β, rfl⟩; exact (mem_centralizer_u1V_iff_exists _).mpr ⟨1, β, by simp⟩

/-- Unitary part of `C_{G_IR_bar}(U(1)_V)` equals `u1AToGIRBar.range ⊔ u1VToGIRBar.range`. -/
theorem centralizer_u1V_in_GIRBar_inter_u2 :
    Subgroup.centralizer (Set.range u1VToGIRBar) ⊓ u2ToGIRBar.range =
      u1AToGIRBar.range ⊔ u1VToGIRBar.range := by
  refine le_antisymm ?_ (le_inf (sup_le ?_ ?_) (sup_le ?_ ?_))
  · rintro _ ⟨hx, U, rfl⟩
    have hU : U ∈ Subgroup.centralizer (Set.range u1VHom) := by
      rintro _ ⟨w, rfl⟩
      exact u2ToGIRBar_injective <| by
        simpa [u1VToGIRBar, map_mul] using Subgroup.mem_centralizer_iff.mp hx _ ⟨w, rfl⟩
    obtain ⟨α, β, rfl⟩ := (mem_centralizer_u1V_iff_exists U).mp hU
    rw [map_mul]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨α, rfl⟩) (Subgroup.mem_sup_right ⟨β, rfl⟩)
  · rintro _ ⟨α, rfl⟩ _ ⟨w, rfl⟩
    simp only [u1AToGIRBar, u1VToGIRBar, MonoidHom.comp_apply, ← map_mul, u1AHom_comm]
  · rintro _ ⟨β, rfl⟩ _ ⟨w, rfl⟩
    simp only [u1VToGIRBar, MonoidHom.comp_apply, ← map_mul, mul_comm w β]
  · rintro _ ⟨α, rfl⟩; exact ⟨u1AHom α, rfl⟩
  · rintro _ ⟨β, rfl⟩; exact ⟨u1VHom β, rfl⟩

/-- Full centralizer of `U(1)_V` inside `G_IR_bar` includes `Θ̄ * w` (which anti-commutes with
the Hermitian generator `τ^z` while commuting with `e^{iθ τ^z}`). -/
theorem centralizer_u1V_in_GIRBar :
    Subgroup.centralizer (Set.range u1VToGIRBar) =
      (u1AToGIRBar.range ⊔ u1VToGIRBar.range) ⊔
        Subgroup.zpowers (thetaBar * u2ToGIRBar (su2ToUnitary TauCeti.SU2.weylElement)) := by
  let wBar := thetaBar * u2ToGIRBar (su2ToUnitary TauCeti.SU2.weylElement)
  have hwBar : wBar ∈ Subgroup.centralizer (Set.range u1VToGIRBar) := by
    rintro _ ⟨z, rfl⟩
    have hconj : u2ToGIRBar (su2ToUnitary TauCeti.SU2.weylElement) * u1VToGIRBar z *
        (u2ToGIRBar (su2ToUnitary TauCeti.SU2.weylElement))⁻¹ = u1VToGIRBar z⁻¹ := by
      rw [u1VToGIRBar, MonoidHom.comp_apply, u1VHom_eq_comp, ← map_inv, ← map_mul, ← map_mul,
        ← map_inv, ← map_mul, ← map_mul, TauCeti.SU2.weylElement_conj_torusHom]; rfl
    have hw : wBar * u1VToGIRBar z * wBar⁻¹ = u1VToGIRBar z := by
      calc
        wBar * u1VToGIRBar z * wBar⁻¹
            = thetaBar * (u2ToGIRBar (su2ToUnitary TauCeti.SU2.weylElement) * u1VToGIRBar z *
                (u2ToGIRBar (su2ToUnitary TauCeti.SU2.weylElement))⁻¹) * thetaBar⁻¹ := by
          dsimp only [wBar]; rw [_root_.mul_inv_rev]; group
        _ = thetaBar * u1VToGIRBar z⁻¹ * thetaBar⁻¹ := by rw [hconj]
        _ = u1VToGIRBar z := by rw [thetaBar_conj_u1VToGIRBar, inv_inv]
    exact (mul_inv_eq_iff_eq_mul.mp hw).symm
  refine le_antisymm ?_ (sup_le (sup_le ?_ ?_) (Subgroup.zpowers_le.mpr hwBar))
  · intro x hx
    rcases eq_u2ToGIRBar_or_thetaBar_mul_u2ToGIRBar x with ⟨U, rfl⟩ | ⟨U, rfl⟩
    · exact Subgroup.mem_sup_left <| centralizer_u1V_in_GIRBar_inter_u2 ▸ ⟨hx, U, rfl⟩
    · let V := u2ToGIRBar ((su2ToUnitary TauCeti.SU2.weylElement)⁻¹ * U)
      have hVcent : V ∈ Subgroup.centralizer (Set.range u1VToGIRBar) ⊓ u2ToGIRBar.range := by
        refine ⟨?_, ⟨_, rfl⟩⟩
        have hVeq : V = wBar⁻¹ * (thetaBar * u2ToGIRBar U) := by
          dsimp only [V, wBar]; rw [map_mul, map_inv, _root_.mul_inv_rev, ← mul_assoc]; group
        rw [hVeq]
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hwBar) hx
      rw [centralizer_u1V_in_GIRBar_inter_u2] at hVcent
      have hxeq : thetaBar * u2ToGIRBar U = wBar * V := by
        dsimp only [V, wBar]; rw [map_mul, map_inv]; group
      rw [hxeq]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
        (Subgroup.mem_sup_left hVcent)
  · rintro _ ⟨α, rfl⟩ _ ⟨w, rfl⟩
    simp only [u1AToGIRBar, u1VToGIRBar, MonoidHom.comp_apply, ← map_mul, u1AHom_comm]
  · rintro _ ⟨β, rfl⟩ _ ⟨w, rfl⟩
    simp only [u1VToGIRBar, MonoidHom.comp_apply, ← map_mul, mul_comm w β]

/-- Subgroup of `G_IR_bar` generated by `C_{U(2)}(U(1)_V)` and `Θ̄` (`eq:prot`). -/
noncomputable def eqProtSubgroup : Subgroup GIRBar :=
  (u1AToGIRBar.range ⊔ u1VToGIRBar.range) ⊔ Subgroup.zpowers thetaBar

private noncomputable def signInvAut : Multiplicative (ZMod 2) →* MulAut Circle where
  toFun s := if s = 1 then 1 else MulEquiv.inv Circle
  map_one' := by simp
  map_mul' a b := by
    have h : ∀ s : Multiplicative (ZMod 2), s = 1 ∨ s = Multiplicative.ofAdd (1 : ZMod 2) := by
      intro s
      have hs : s = Multiplicative.ofAdd s.toAdd := rfl
      rw [hs]
      generalize s.toAdd = t
      fin_cases t
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      decide
    have h1eq : (if (1 : Multiplicative (ZMod 2)) = 1 then (1 : MulAut Circle) else
        MulEquiv.inv Circle) = 1 :=
      ite_eq_left_iff.mpr fun hc => absurd rfl hc
    rcases h a with rfl | rfl <;> rcases h b with rfl | rfl
    · change (if (1 : Multiplicative (ZMod 2)) * 1 = 1 then (1 : MulAut Circle) else
          MulEquiv.inv Circle) =
        (if (1 : Multiplicative (ZMod 2)) = 1 then (1 : MulAut Circle) else
          MulEquiv.inv Circle) *
        (if (1 : Multiplicative (ZMod 2)) = 1 then (1 : MulAut Circle) else
          MulEquiv.inv Circle)
      rw [mul_one, h1eq, one_mul]
    · change (if (1 : Multiplicative (ZMod 2)) * Multiplicative.ofAdd (1 : ZMod 2) = 1 then
          (1 : MulAut Circle) else MulEquiv.inv Circle) =
        (if (1 : Multiplicative (ZMod 2)) = 1 then (1 : MulAut Circle) else
          MulEquiv.inv Circle) *
        (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then (1 : MulAut Circle) else
          MulEquiv.inv Circle)
      rw [one_mul, h1eq, one_mul]
    · change (if Multiplicative.ofAdd (1 : ZMod 2) * 1 = 1 then (1 : MulAut Circle) else
          MulEquiv.inv Circle) =
        (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then (1 : MulAut Circle) else
          MulEquiv.inv Circle) *
        (if (1 : Multiplicative (ZMod 2)) = 1 then (1 : MulAut Circle) else
          MulEquiv.inv Circle)
      rw [mul_one, h1eq, mul_one]
    · change (if Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 then
          (1 : MulAut Circle) else MulEquiv.inv Circle) =
        (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then (1 : MulAut Circle) else
          MulEquiv.inv Circle) *
        (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then (1 : MulAut Circle) else
          MulEquiv.inv Circle)
      rw [ite_eq_left_iff.mpr (fun hd => absurd hsq hd),
        ite_eq_right_iff.mpr (fun hd => absurd hd hne)]
      ext z; change (z : ℂ) = ((z⁻¹)⁻¹ : Circle)
      simp

private theorem signInvAut_eq_one {s : Multiplicative (ZMod 2)} (hs : s = 1) :
    signInvAut s = 1 :=
  ite_eq_left_iff.mpr fun h => absurd hs h

private theorem signInvAut_eq_inv {s : Multiplicative (ZMod 2)} (hs : s ≠ 1) :
    signInvAut s = MulEquiv.inv Circle :=
  ite_eq_right_iff.mpr fun h => absurd h hs

/-- Characterization of `eqProtSubgroup`: elements acting unitarily commute with `U(1)_V`,
while anti-unitary elements invert `U(1)_V` (matching `Θ Q_V Θ⁻¹ = Q_V`, `eq:prot`). -/
theorem mem_eqProtSubgroup_iff (x : GIRBar) :
    x ∈ eqProtSubgroup ↔ ∀ z : Circle,
      (girBarTRSign x = 1 → x * u1VToGIRBar z * x⁻¹ = u1VToGIRBar z) ∧
        (girBarTRSign x ≠ 1 → x * u1VToGIRBar z * x⁻¹ = u1VToGIRBar z⁻¹) := by
  let S : Subgroup GIRBar :=
    { carrier := { y | ∀ z : Circle, y * u1VToGIRBar z * y⁻¹ =
        u1VToGIRBar (signInvAut (girBarTRSign y) z) }
      one_mem' := fun z => by simp
      mul_mem' := fun {a b} ha hb z => by
        calc
          (a * b) * u1VToGIRBar z * (a * b)⁻¹
              = a * (b * u1VToGIRBar z * b⁻¹) * a⁻¹ := by rw [_root_.mul_inv_rev]; group
          _ = a * u1VToGIRBar (signInvAut (girBarTRSign b) z) * a⁻¹ := by rw [hb z]
          _ = u1VToGIRBar (signInvAut (girBarTRSign (a * b)) z) := by
            rw [ha _, map_mul, map_mul, MulAut.mul_apply]
      inv_mem' := fun {a} ha z => by
        have h := ha ((signInvAut (girBarTRSign a))⁻¹ z)
        have hid : (signInvAut (girBarTRSign a)) ((signInvAut (girBarTRSign a))⁻¹ z) = z := by
          rw [← MulAut.mul_apply, mul_inv_cancel]; rfl
        rw [hid] at h
        calc
          a⁻¹ * u1VToGIRBar z * (a⁻¹)⁻¹
              = a⁻¹ * (a * u1VToGIRBar ((signInvAut (girBarTRSign a))⁻¹ z) * a⁻¹) * a := by
            rw [h, inv_inv]
          _ = u1VToGIRBar (signInvAut (girBarTRSign a⁻¹) z) := by
            rw [map_inv, map_inv]; group }
  have hiff : ∀ y : GIRBar, y ∈ S ↔ ∀ z : Circle,
      (girBarTRSign y = 1 → y * u1VToGIRBar z * y⁻¹ = u1VToGIRBar z) ∧
        (girBarTRSign y ≠ 1 → y * u1VToGIRBar z * y⁻¹ = u1VToGIRBar z⁻¹) := by
    intro y
    refine ⟨fun hy z => ?_, fun hy z => ?_⟩ <;> by_cases h1 : girBarTRSign y = 1
    · exact ⟨fun _ => by simpa [signInvAut_eq_one h1] using hy z, fun hn => absurd h1 hn⟩
    · exact ⟨fun hs => absurd hs h1, fun _ => by simpa [signInvAut_eq_inv h1] using hy z⟩
    · simpa [signInvAut_eq_one h1] using (hy z).1 h1
    · simpa [signInvAut_eq_inv h1] using (hy z).2 h1
  rw [← hiff]
  refine ⟨fun hx => (sup_le (sup_le ?_ ?_) (Subgroup.zpowers_le.mpr ?_)) hx, fun hx => ?_⟩
  · rintro _ ⟨α, rfl⟩ z
    have h1 : girBarTRSign (u2ToGIRBar (u1AHom α)) = 1 := girBarTRSign_u2ToGIRBar _
    change u2ToGIRBar (u1AHom α) * u1VToGIRBar z * (u2ToGIRBar (u1AHom α))⁻¹ =
      u1VToGIRBar (signInvAut (girBarTRSign (u2ToGIRBar (u1AHom α))) z)
    rw [signInvAut_eq_one h1]
    change u2ToGIRBar (u1AHom α) * u1VToGIRBar z * (u2ToGIRBar (u1AHom α))⁻¹ = u1VToGIRBar z
    rw [u1VToGIRBar, MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul, u1AHom_comm,
      mul_assoc, mul_inv_cancel, mul_one]
  · rintro _ ⟨β, rfl⟩ z
    have h1 : girBarTRSign (u2ToGIRBar (u1VHom β)) = 1 := girBarTRSign_u2ToGIRBar _
    change u2ToGIRBar (u1VHom β) * u1VToGIRBar z * (u2ToGIRBar (u1VHom β))⁻¹ =
      u1VToGIRBar (signInvAut (girBarTRSign (u2ToGIRBar (u1VHom β))) z)
    rw [signInvAut_eq_one h1]
    change u2ToGIRBar (u1VHom β) * u1VToGIRBar z * (u2ToGIRBar (u1VHom β))⁻¹ = u1VToGIRBar z
    rw [u1VToGIRBar, MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul, ← map_inv,
      ← map_mul, ← map_mul, mul_comm β z, mul_assoc, mul_inv_cancel, mul_one]
  · intro z
    rw [thetaBar_conj_u1VToGIRBar, signInvAut_eq_inv girBarTRSign_thetaBar_ne_one]
    rfl
  · rcases eq_u2ToGIRBar_or_thetaBar_mul_u2ToGIRBar x with ⟨U, rfl⟩ | ⟨U, rfl⟩
    · have hU : U ∈ Subgroup.centralizer (Set.range u1VHom) := by
        rintro _ ⟨z, rfl⟩
        have hc := ((hiff _).mp hx z).1 (girBarTRSign_u2ToGIRBar U)
        exact u2ToGIRBar_injective (by simpa [u1VToGIRBar, map_mul] using
          (mul_inv_eq_iff_eq_mul.mp hc).symm)
      obtain ⟨α, β, rfl⟩ := (mem_centralizer_u1V_iff_exists U).mp hU
      rw [map_mul]
      exact Subgroup.mem_sup_left (Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨α, rfl⟩)
        (Subgroup.mem_sup_right ⟨β, rfl⟩))
    · have hU : U ∈ Subgroup.centralizer (Set.range u1VHom) := by
        rintro _ ⟨z, rfl⟩
        have hsign : girBarTRSign (thetaBar * u2ToGIRBar U) ≠ 1 := by simp
        have hz := ((hiff _).mp hx z).2 hsign
        have hz' : u2ToGIRBar U * u1VToGIRBar z * (u2ToGIRBar U)⁻¹ = u1VToGIRBar z := by
          have h1 := congrArg (fun g => thetaBar⁻¹ * g * thetaBar) hz
          rw [thetaBar_inv_conj_u1VToGIRBar, inv_inv] at h1
          have h2 : u2ToGIRBar U * u1VToGIRBar z * (u2ToGIRBar U)⁻¹ =
              thetaBar⁻¹ * ((thetaBar * u2ToGIRBar U) * u1VToGIRBar z *
                (thetaBar * u2ToGIRBar U)⁻¹) * thetaBar := by group
          rw [h2, h1]
        exact u2ToGIRBar_injective (by simpa [u1VToGIRBar, map_mul] using
          (mul_inv_eq_iff_eq_mul.mp hz').symm)
      obtain ⟨α, β, rfl⟩ := (mem_centralizer_u1V_iff_exists U).mp hU
      rw [map_mul]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
        (Subgroup.mem_sup_left (Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨α, rfl⟩)
          (Subgroup.mem_sup_right ⟨β, rfl⟩)))

private theorem unitaryMassAct_diag_sym2Mass (α β : Circle) (m : Fin 6 → ℝ) :
    unitaryMassAct (u1AHom α * u1VHom β) (sym2Mass m) =
      !![(α : ℂ) ^ 2 * (β : ℂ) ^ 2 * sym2Mass m 0 0, (α : ℂ) ^ 2 * sym2Mass m 0 1;
         (α : ℂ) ^ 2 * sym2Mass m 1 0, (α : ℂ) ^ 2 * (β : ℂ)⁻¹ ^ 2 * sym2Mass m 1 1] := by
  rw [unitaryMassAct_apply, Matrix.UnitaryGroup.mul_val, coe_u1AHom, coe_u1VHom,
    smul_mul_assoc, one_mul, Matrix.transpose_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, TauCeti.SU2.torusMatrix_apply_zero_zero,
      TauCeti.SU2.torusMatrix_apply_zero_one, TauCeti.SU2.torusMatrix_apply_one_zero,
      TauCeti.SU2.torusMatrix_apply_one_one, zero_mul, mul_zero, add_zero, zero_add,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · ring
  · trans (α : ℂ) ^ 2 * sym2Mass m 0 1 * ((β : ℂ) * (β : ℂ)⁻¹)
    · ring
    · rw [mul_inv_cancel₀ β.coe_ne_zero, mul_one]
  · trans (α : ℂ) ^ 2 * sym2Mass m 1 0 * ((β : ℂ)⁻¹ * (β : ℂ))
    · ring
    · rw [inv_mul_cancel₀ β.coe_ne_zero, mul_one]
  · ring

/-- Diagonal unitary `e^{i(α + β τ^z)}` with `U(1)_V` forbids all 6 masses iff `α² ≠ 1`
(`eq:barcrystal`). -/
theorem unitaryMassAct_diag_forbids_iff (α β : Circle) :
    (∀ m : Fin 6 → ℝ, (unitaryMassAct (u1AHom α * u1VHom β) (sym2Mass m) = sym2Mass m ∧
      ∀ w : Circle, unitaryMassAct (u1VHom w) (sym2Mass m) = sym2Mass m) → m = 0) ↔
      (α : ℂ) ^ 2 ≠ 1 := by
  refine ⟨fun h hsq => ?_, fun hne m ⟨hU, hV⟩ => ?_⟩
  · have h1 : unitaryMassAct (u1AHom α * u1VHom β) (sym2Mass ![1, 0, 0, 0, 0, 0]) =
        sym2Mass ![1, 0, 0, 0, 0, 0] := by
      rw [unitaryMassAct_diag_sym2Mass, hsq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mass_apply]
    have hz := congrFun (h ![1, 0, 0, 0, 0, 0] ⟨h1,
      (table2_u1V ![1, 0, 0, 0, 0, 0]).mpr (by simp)⟩) 0
    simp at hz
  · obtain ⟨h2, h3, h4, h5⟩ := (table2_u1V m).mp hV
    have h01 := congrFun (congrFun hU 0) 1
    rw [unitaryMassAct_diag_sym2Mass] at h01
    have hc : ((α : ℂ) ^ 2 - 1) * sym2Mass m 0 1 = 0 := by
      linear_combination (by simpa using h01 : (α : ℂ) ^ 2 * sym2Mass m 0 1 = sym2Mass m 0 1)
    have hm01 : sym2Mass m 0 1 = 0 := (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hne)
    rw [sym2Mass_apply] at hm01
    have h01c := Complex.ext_iff.mp (by simpa using hm01 : (m 0 : ℂ) + (m 1 : ℂ) * I = 0)
    simp at h01c
    ext k; fin_cases k <;> tauto

/-- Angle-parameterized form of `unitaryMassAct_diag_forbids_iff` (`eq:barcrystal`). -/
theorem unitaryMassAct_diag_exp_forbids_iff (α β : ℝ) :
    (∀ m : Fin 6 → ℝ, (unitaryMassAct (u1AHom (Circle.exp α) * u1VHom (Circle.exp β))
      (sym2Mass m) = sym2Mass m ∧ ∀ w : Circle, unitaryMassAct (u1VHom w) (sym2Mass m) =
        sym2Mass m) → m = 0) ↔ ¬ ∃ k : ℤ, α = k * Real.pi := by
  rw [unitaryMassAct_diag_forbids_iff, not_iff_not]
  have hsq : (Circle.exp α : ℂ) ^ 2 = 1 ↔ Circle.exp (2 * α) = 1 := by
    have h2 : (Circle.exp α : ℂ) ^ 2 = (Circle.exp (2 * α) : ℂ) := by
      rw [sq, ← Circle.coe_mul, ← Circle.exp_add, ← two_mul]
    rw [h2, Circle.ext_iff, Circle.coe_one]
  rw [hsq, Circle.exp_eq_one]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, by linarith⟩, fun ⟨k, hk⟩ => ⟨k, by linarith⟩⟩

/-- Time-reversal rigidity on `C_{U(2)}(U(1)_V)` (`eq:nom`, `sec:UVtoIRsymm`): any TR-fixed
diagonal unitary lies in `{1, -1, z2RMat, -z2RMat}`. -/
theorem case1_crystal_tr_rigidity {α β : Circle}
    (hTR : u2StarAut (u1AHom α * u1VHom β) = u1AHom α * u1VHom β) :
    ((α * β : Circle) : ℂ) ^ 2 = 1 ∧ ((α * β⁻¹ : Circle) : ℂ) ^ 2 = 1 ∧
      (u1AHom α * u1VHom β = 1 ∨ u1AHom α * u1VHom β = -1 ∨
        u1AHom α * u1VHom β = z2RMat ∨ u1AHom α * u1VHom β = -z2RMat) := by
  have hmat := congrArg Subtype.val hTR
  have h00 := congrFun (congrFun hmat 0) 0
  have h11 := congrFun (congrFun hmat 1) 1
  rw [coe_u2StarAut, Matrix.map_apply, Matrix.UnitaryGroup.mul_val, coe_u1AHom, coe_u1VHom,
    smul_mul_assoc, one_mul] at h00 h11
  simp only [Matrix.smul_apply, smul_eq_mul, TauCeti.SU2.torusMatrix_apply_zero_zero,
    TauCeti.SU2.torusMatrix_apply_one_one, star_mul] at h00 h11
  have hstar : ∀ z : Circle, star (z : ℂ) = (z : ℂ)⁻¹ := fun z => by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  have h00' : (β : ℂ)⁻¹ * (α : ℂ)⁻¹ = (α : ℂ) * (β : ℂ) := by
    simpa [hstar] using h00
  have h11' : (β : ℂ) * (α : ℂ)⁻¹ = (α : ℂ) * (β : ℂ)⁻¹ := by
    simpa [hstar, inv_inv] using h11
  have hc1 : ((α * β : Circle) : ℂ) ^ 2 = 1 := by
    have hinv : ((α * β : Circle) : ℂ)⁻¹ = ((α * β : Circle) : ℂ) := by
      rw [Circle.coe_mul, _root_.mul_inv_rev]; exact h00'
    have hmul := congrArg (· * ((α * β : Circle) : ℂ)) hinv
    rw [inv_mul_cancel₀ (α * β).coe_ne_zero, ← sq] at hmul
    exact hmul.symm
  have hc2 : ((α * β⁻¹ : Circle) : ℂ) ^ 2 = 1 := by
    have hinv : ((α * β⁻¹ : Circle) : ℂ)⁻¹ = ((α * β⁻¹ : Circle) : ℂ) := by
      rw [Circle.coe_mul, Circle.coe_inv, _root_.mul_inv_rev, inv_inv]; exact h11'
    have hmul := congrArg (· * ((α * β⁻¹ : Circle) : ℂ)) hinv
    rw [inv_mul_cancel₀ (α * β⁻¹).coe_ne_zero, ← sq] at hmul
    exact hmul.symm
  refine ⟨hc1, hc2, ?_⟩
  have hUmat : ((u1AHom α * u1VHom β : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![((α * β : Circle) : ℂ), ((α * β⁻¹ : Circle) : ℂ)] := by
    ext i j
    rw [Matrix.UnitaryGroup.mul_val, coe_u1AHom, coe_u1VHom, smul_mul_assoc, one_mul]
    fin_cases i <;> fin_cases j <;> simp [Circle.coe_mul, Circle.coe_inv]
  rcases sq_eq_one_iff.mp hc1 with h1 | h1 <;> rcases sq_eq_one_iff.mp hc2 with h2 | h2
  · left; ext i j; rw [hUmat]; fin_cases i <;> fin_cases j <;> simp [h1, h2]
  · right; right; left; ext i j
    rw [hUmat, coe_z2RMat, pauliZ_eq_of]; fin_cases i <;> fin_cases j <;> simp [h1, h2]
  · right; right; right; ext i j
    rw [hUmat, Unitary.coe_neg, coe_z2RMat, pauliZ_eq_of]
    fin_cases i <;> fin_cases j <;> simp [h1, h2]
  · right; left; ext i j
    rw [hUmat, Unitary.coe_neg]; fin_cases i <;> fin_cases j <;> simp [h1, h2]

theorem mem_centralizer_tr_fixed_iff {U : Matrix.unitaryGroup (Fin 2) ℂ}
    (hcent : U ∈ Subgroup.centralizer (Set.range u1VHom)) :
    u2StarAut U = U ↔ U = 1 ∨ U = -1 ∨ U = z2RMat ∨ U = -z2RMat := by
  refine ⟨fun hTR => ?_, ?_⟩
  · obtain ⟨α, β, rfl⟩ := (mem_centralizer_u1V_iff_exists U).mp hcent
    exact (case1_crystal_tr_rigidity hTR).2.2
  · rintro (rfl | rfl | rfl | rfl)
    · exact map_one u2StarAut
    · exact u2StarAut_neg_one
    · exact u2StarAut_z2RMat
    · rw [u2StarAut_neg, u2StarAut_z2RMat]

theorem unitaryMassAct_neg_z2RMat (M : Matrix (Fin 2) (Fin 2) ℂ) :
    unitaryMassAct (-z2RMat) M = unitaryMassAct z2RMat M := by
  simp [unitaryMassAct_apply, Unitary.coe_neg]

/-- A TR-fixed element in `C_{U(2)}(U(1)_V)` forbids all 6 masses with `U(1)_V` iff it is
`z2RMat` or `-z2RMat` (`eq:nom`, `eq:centerIRgroup`). -/
theorem case1_crystal_tr_protect_iff {U : Matrix.unitaryGroup (Fin 2) ℂ}
    (hcent : U ∈ Subgroup.centralizer (Set.range u1VHom)) (hTR : u2StarAut U = U) :
    (∀ m : Fin 6 → ℝ, (unitaryMassAct U (sym2Mass m) = sym2Mass m ∧
      ∀ w : Circle, unitaryMassAct (u1VHom w) (sym2Mass m) = sym2Mass m) → m = 0) ↔
      U = z2RMat ∨ U = -z2RMat := by
  rcases (mem_centralizer_tr_fixed_iff hcent).mp hTR with rfl | rfl | rfl | rfl
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have hz := congrFun (h ![1, 0, 0, 0, 0, 0] ⟨by simp,
        (table2_u1V ![1, 0, 0, 0, 0, 0]).mpr (by simp)⟩) 0
      simp at hz
    · rcases h with h | h
      · exact absurd (congrArg (fun A : Matrix.unitaryGroup (Fin 2) ℂ =>
          (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1) h)
          (by simp [coe_z2RMat, pauliZ_eq_of]; norm_num)
      · exact absurd (congrArg (fun A : Matrix.unitaryGroup (Fin 2) ℂ =>
          (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h)
          (by simp [Unitary.coe_neg, coe_z2RMat, pauliZ_eq_of]; norm_num)
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have hm1 : unitaryMassAct (-1 : Matrix.unitaryGroup (Fin 2) ℂ)
          (sym2Mass ![1, 0, 0, 0, 0, 0]) = sym2Mass ![1, 0, 0, 0, 0, 0] := by
        simp [unitaryMassAct_apply, Unitary.coe_neg]
      have hz := congrFun (h ![1, 0, 0, 0, 0, 0] ⟨hm1,
        (table2_u1V ![1, 0, 0, 0, 0, 0]).mpr (by simp)⟩) 0
      simp at hz
    · rcases h with h | h
      · exact absurd (congrArg (fun A : Matrix.unitaryGroup (Fin 2) ℂ =>
          (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h)
          (by simp [Unitary.coe_neg, coe_z2RMat, pauliZ_eq_of]; norm_num)
      · exact absurd (congrArg (fun A : Matrix.unitaryGroup (Fin 2) ℂ =>
          (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1) h)
          (by simp [Unitary.coe_neg, coe_z2RMat, pauliZ_eq_of]; norm_num)
  · exact ⟨fun _ => Or.inl rfl, fun _ m hm => (table2_z2R_u1V m).mp hm⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ m hm =>
      (table2_z2R_u1V m).mp ⟨by simpa [unitaryMassAct_neg_z2RMat] using hm.1, hm.2⟩⟩

/-- Case 1 crystalline IR group `((ℤ₂^R × U(1)_V) ⋊ ℤ₄^T) ⧸ ℤ₂` (`eq:centerIRgroup`). -/
noncomputable def centerIRSubgroup : Subgroup GIRBar :=
  (Subgroup.zpowers (u2ToGIRBar z2RMat) ⊔ u1VToGIRBar.range) ⊔ Subgroup.zpowers thetaBar

theorem u2ToGIRBar_z2RMat_mem_centerIRSubgroup : u2ToGIRBar z2RMat ∈ centerIRSubgroup :=
  Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))

theorem u2ToGIRBar_neg_z2RMat_mem_centerIRSubgroup : u2ToGIRBar (-z2RMat) ∈ centerIRSubgroup := by
  have heq : (-z2RMat : Matrix.unitaryGroup (Fin 2) ℂ) = (-1) * z2RMat := by
    ext i j; simp [Unitary.coe_neg]
  rw [heq, map_mul, ← thetaBar_sq]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2))
    u2ToGIRBar_z2RMat_mem_centerIRSubgroup

/-- An odd-order point group in `C_{U(2)}(U(1)_V)` fixed by `Θ` is trivial
(footnote, `sec:nogo`). -/
theorem odd_order_point_group_cannot_protect {n : ℕ} (hn : Odd n)
    (φ : Multiplicative (ZMod n) →* Matrix.unitaryGroup (Fin 2) ℂ)
    (hcent : ∀ x, φ x ∈ Subgroup.centralizer (Set.range u1VHom))
    (hTR : ∀ x, u2StarAut (φ x) = φ x) : ∀ x, φ x = 1 := by
  intro x
  have hsq : φ x ^ 2 = 1 := by
    rcases (mem_centralizer_tr_fixed_iff (hcent x)).mp (hTR x) with h | h | h | h <;> rw [h]
    · simp
    · simp [sq]
    · rw [sq]; exact z2RMat_sq
    · rw [sq]; ext i j; simp [coe_z2RMat]; rfl
  have hxn : x ^ n = 1 := by
    change Multiplicative.ofAdd (n • x.toAdd) = 1
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl
  obtain ⟨k, rfl⟩ := hn
  calc
    φ x = (φ x ^ 2) ^ k * φ x := by rw [hsq, one_pow, one_mul]
    _ = φ (x ^ (2 * k + 1)) := by rw [← pow_mul, ← pow_succ, ← map_pow]
    _ = 1 := by rw [hxn, map_one]

/-- An odd-order TR-fixed point group in `C_{U(2)}(U(1)_V)` leaves nonzero Dirac masses
invariant. -/
theorem odd_order_point_group_cannot_forbid_masses {n : ℕ} (hn : Odd n)
    (φ : Multiplicative (ZMod n) →* Matrix.unitaryGroup (Fin 2) ℂ)
    (hcent : ∀ x, φ x ∈ Subgroup.centralizer (Set.range u1VHom))
    (hTR : ∀ x, u2StarAut (φ x) = φ x) :
    ∃ m : Fin 6 → ℝ, m ≠ 0 ∧ (∀ x, unitaryMassAct (φ x) (sym2Mass m) = sym2Mass m) ∧
      ∀ w : Circle, unitaryMassAct (u1VHom w) (sym2Mass m) = sym2Mass m := by
  refine ⟨![1, 0, 0, 0, 0, 0], ?_, fun x => ?_, (table2_u1V _).mpr (by simp)⟩
  · intro h; have h0 := congrFun h 0; simp at h0
  · rw [odd_order_point_group_cannot_protect hn φ hcent hTR x, unitaryMassAct_one]

/-- Specialization to `ℤ₃`: a TR-fixed `ℤ₃` subgroup of `C_{U(2)}(U(1)_V)` acts trivially. -/
theorem zmod3_point_group_cannot_protect
    (φ : Multiplicative (ZMod 3) →* Matrix.unitaryGroup (Fin 2) ℂ)
    (hcent : ∀ x, φ x ∈ Subgroup.centralizer (Set.range u1VHom))
    (hTR : ∀ x, u2StarAut (φ x) = φ x) : ∀ x, φ x = 1 :=
  odd_order_point_group_cannot_protect (by decide) φ hcent hTR

/-! ## 4. Case 2: Normalizer `Pin⁻(2)`, Eq. (805) Counterexample & Repair, Vortex Rotation -/

theorem mem_normalizer_u1V_in_U2_iff_su2 (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    U ∈ Subgroup.normalizer (Set.range u1VHom : Set (Matrix.unitaryGroup (Fin 2) ℂ)) ↔
      ∃ (z : Circle) (g : TauCeti.SU2),
        g ∈ Subgroup.normalizer (TauCeti.SU2.torus : Set TauCeti.SU2) ∧
          U = u1AHom z * su2ToUnitary g := by
  have hrange : ∀ x : TauCeti.SU2, su2ToUnitary x ∈ Set.range u1VHom ↔ x ∈ TauCeti.SU2.torus :=
    fun x => by
      rw [TauCeti.SU2.mem_torus_iff_exists_torusHom]
      exact ⟨fun ⟨w, hw⟩ => ⟨w, su2ToUnitary_injective hw⟩,
        fun ⟨w, hw⟩ => ⟨w, congrArg su2ToUnitary hw⟩⟩
  rw [Subgroup.mem_set_normalizer_iff]
  refine ⟨fun hU => ?_, ?_⟩
  · obtain ⟨z, g, rfl⟩ := exists_u1AHom_mul_su2ToUnitary U
    refine ⟨z, g, fun x => ?_, rfl⟩
    rw [SetLike.mem_coe, SetLike.mem_coe, ← hrange x, ← hrange (g * x * g⁻¹)]
    have hx := hU (su2ToUnitary x)
    rw [u1AHom_mul_conj] at hx
    simpa [map_mul, map_inv] using hx
  · rintro ⟨z, g, hg, rfl⟩ V
    rw [u1AHom_mul_conj]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨w', hw'⟩ := TauCeti.SU2.mem_torus_iff_exists_torusHom.mp
        ((Subgroup.mem_normalizer_iff.mp hg (TauCeti.SU2.torusHom w)).mp
          (TauCeti.SU2.torusHom_mem_torus w))
      exact ⟨w', by rw [u1VHom_eq_comp, u1VHom_eq_comp, ← map_inv, ← map_mul, ← map_mul, ← hw']⟩
    · rintro ⟨w, hw⟩
      have hV : V = su2ToUnitary (g⁻¹ * TauCeti.SU2.torusHom w * g) := by
        rw [map_mul, map_mul, map_inv, ← u1VHom_eq_comp, hw]; group
      have hmem : g⁻¹ * TauCeti.SU2.torusHom w * g ∈ TauCeti.SU2.torus :=
        (Subgroup.mem_normalizer_iff.mp hg _).mpr
          (by simpa [mul_assoc] using TauCeti.SU2.torusHom_mem_torus w)
      exact hV ▸ (hrange _).mpr hmem

theorem mem_normalizer_u1V_in_U2_iff (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    U ∈ Subgroup.normalizer (Set.range u1VHom : Set (Matrix.unitaryGroup (Fin 2) ℂ)) ↔
      ∃ z w : Circle, U = u1AHom z * u1VHom w ∨
        U = u1AHom z * su2ToUnitary TauCeti.SU2.weylElement * u1VHom w := by
  rw [mem_normalizer_u1V_in_U2_iff_su2]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, g, hg, rfl⟩
    rcases TauCeti.SU2.mem_normalizer_torus_iff.mp hg with ht | ht
    · obtain ⟨w, rfl⟩ := TauCeti.SU2.mem_torus_iff_exists_torusHom.mp ht
      exact ⟨z, w, Or.inl rfl⟩
    · obtain ⟨w, hw⟩ := TauCeti.SU2.mem_torus_iff_exists_torusHom.mp ht
      have hgw : g = TauCeti.SU2.weylElement * TauCeti.SU2.torusHom w := by
        rw [hw]; group
      exact ⟨z, w, Or.inr (by rw [hgw, map_mul, mul_assoc, ← u1VHom_eq_comp])⟩
  · rintro ⟨z, w, rfl | rfl⟩
    · exact ⟨z, TauCeti.SU2.torusHom w, Subgroup.le_normalizer (TauCeti.SU2.torusHom_mem_torus w),
        rfl⟩
    · exact ⟨z, TauCeti.SU2.weylElement * TauCeti.SU2.torusHom w,
        Subgroup.mul_mem _ TauCeti.SU2.weylElement_mem_normalizer
          (Subgroup.le_normalizer (TauCeti.SU2.torusHom_mem_torus w)),
        by simp [map_mul, u1VHom_eq_comp, mul_assoc]⟩

/-- `N_{U(2)}(U(1)_V)` is generated by `U(1)_A`, `U(1)_V`, and the Weyl element (`eq:normal`). -/
theorem normalizer_u1V_in_U2 :
    Subgroup.normalizer (Set.range u1VHom : Set (Matrix.unitaryGroup (Fin 2) ℂ)) =
      (u1AHom.range ⊔ u1VHom.range) ⊔ Subgroup.zpowers (su2ToUnitary TauCeti.SU2.weylElement) := by
  refine le_antisymm (fun U hU => ?_) (sup_le (sup_le ?_ ?_) (Subgroup.zpowers_le.mpr ?_))
  · rcases (mem_normalizer_u1V_in_U2_iff U).mp hU with ⟨z, w, rfl | rfl⟩
    · exact Subgroup.mem_sup_left (Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨z, rfl⟩)
        (Subgroup.mem_sup_right ⟨w, rfl⟩))
    · exact Subgroup.mul_mem _
        (Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mem_sup_left ⟨z, rfl⟩))
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)))
        (Subgroup.mem_sup_left (Subgroup.mem_sup_right ⟨w, rfl⟩))
  · rintro _ ⟨z, rfl⟩; exact (mem_normalizer_u1V_in_U2_iff _).mpr ⟨z, 1, Or.inl (by simp)⟩
  · rintro _ ⟨w, rfl⟩; exact (mem_normalizer_u1V_in_U2_iff _).mpr ⟨1, w, Or.inl (by simp)⟩
  · exact (mem_normalizer_u1V_in_U2_iff _).mpr ⟨1, 1, Or.inr (by simp)⟩

/-- Flavor-swap generator `i τˣ ∈ Pin⁻(2) ⊂ U(2)` (`eq:O2`, `sec:case2`). -/
noncomputable def pin2Weyl : Matrix.unitaryGroup (Fin 2) ℂ :=
  su2ToUnitary (TauCeti.SU2.torusHom (Circle.exp (-Real.pi / 2)) * TauCeti.SU2.weylElement)

theorem coe_pin2Weyl : (pin2Weyl : Matrix (Fin 2) (Fin 2) ℂ) = I • pauliX := by
  rw [pin2Weyl, map_mul, Matrix.UnitaryGroup.mul_val, ← u1VHom_eq_comp, coe_u1VHom,
    coe_su2ToUnitary, TauCeti.SU2.coe_weylElement, TauCeti.SU2.weylMatrix_def, pauliX_eq_of]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem pin2Weyl_sq : pin2Weyl ^ 2 = -1 := by
  ext i j
  rw [sq, Matrix.UnitaryGroup.mul_val, coe_pin2Weyl, Unitary.coe_neg, Matrix.UnitaryGroup.one_val,
    smul_mul_smul_comm, pauliX_sq, I_mul_I, neg_one_smul]; rfl

@[simp] theorem pin2Weyl_conj_u1VHom (z : Circle) :
    pin2Weyl * u1VHom z * pin2Weyl⁻¹ = u1VHom z⁻¹ := by
  rw [pin2Weyl, u1VHom_eq_comp, ← map_inv, ← map_mul, ← map_mul]
  refine congrArg su2ToUnitary ?_
  let c := Circle.exp (-Real.pi / 2)
  calc
    (TauCeti.SU2.torusHom c * TauCeti.SU2.weylElement) * TauCeti.SU2.torusHom z *
        (TauCeti.SU2.torusHom c * TauCeti.SU2.weylElement)⁻¹
        = TauCeti.SU2.torusHom c *
          (TauCeti.SU2.weylElement * TauCeti.SU2.torusHom z * TauCeti.SU2.weylElement⁻¹) *
          (TauCeti.SU2.torusHom c)⁻¹ := by simp only [_root_.mul_inv_rev, mul_assoc]
    _ = TauCeti.SU2.torusHom c * TauCeti.SU2.torusHom z⁻¹ * TauCeti.SU2.torusHom c⁻¹ := by
      rw [TauCeti.SU2.weylElement_conj_torusHom, ← map_inv]
    _ = TauCeti.SU2.torusHom z⁻¹ := by
      rw [← map_mul, ← map_mul, mul_comm c z⁻¹, mul_assoc, mul_inv_cancel, mul_one]

theorem pin2Weyl_mem_normalizer :
    pin2Weyl ∈ Subgroup.normalizer (Set.range u1VHom : Set (Matrix.unitaryGroup (Fin 2) ℂ)) :=
  (mem_normalizer_u1V_in_U2_iff_su2 pin2Weyl).mpr
    ⟨1, TauCeti.SU2.torusHom (Circle.exp (-Real.pi / 2)) * TauCeti.SU2.weylElement,
      Subgroup.mul_mem _ (Subgroup.le_normalizer (TauCeti.SU2.torusHom_mem_torus _))
        TauCeti.SU2.weylElement_mem_normalizer, by simp [pin2Weyl]⟩

theorem pin2Weyl_notMem_u1VHom_range : pin2Weyl ∉ u1VHom.range := by
  rintro ⟨z, hz⟩
  have h01 := congrArg (fun U : Matrix.unitaryGroup (Fin 2) ℂ =>
    (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hz
  rw [coe_u1VHom, coe_pin2Weyl, pauliX_eq_of] at h01
  simp only [TauCeti.SU2.torusMatrix_apply_zero_one, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h01
  exact Complex.I_ne_zero h01.symm

/-- The `Pin⁻(2)` double cover of `O(2)` inside `U(2)`, generated by `U(1)_V` and `i τˣ`. -/
noncomputable def pin2Subgroup : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) :=
  u1VHom.range ⊔ Subgroup.zpowers pin2Weyl

theorem pin2Subgroup_eq_map_su2Normalizer :
    pin2Subgroup =
      Subgroup.map su2ToUnitary (Subgroup.normalizer (TauCeti.SU2.torus : Set TauCeti.SU2)) := by
  rw [pin2Subgroup, TauCeti.SU2.normalizer_torus, Subgroup.map_sup]
  refine le_antisymm (sup_le ?_ (Subgroup.zpowers_le.mpr ?_))
      (sup_le ?_ (Subgroup.map_le_iff_le_comap.mpr (Subgroup.zpowers_le.mpr ?_)))
  · rintro _ ⟨w, rfl⟩
    exact Subgroup.mem_sup_left ⟨TauCeti.SU2.torusHom w, TauCeti.SU2.torusHom_mem_torus w, rfl⟩
  · rw [pin2Weyl, map_mul]
    exact Subgroup.mul_mem _
      (Subgroup.mem_sup_left ⟨TauCeti.SU2.torusHom _, TauCeti.SU2.torusHom_mem_torus _, rfl⟩)
      (Subgroup.mem_sup_right ⟨TauCeti.SU2.weylElement, Subgroup.mem_zpowers _, rfl⟩)
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨w, rfl⟩ := TauCeti.SU2.mem_torus_iff_exists_torusHom.mp hg
    exact Subgroup.mem_sup_left ⟨w, rfl⟩
  · have hw : su2ToUnitary TauCeti.SU2.weylElement =
        u1VHom ((Circle.exp (-Real.pi / 2))⁻¹) * pin2Weyl := by
      rw [pin2Weyl, u1VHom_eq_comp, ← map_mul, ← mul_assoc, ← map_mul, inv_mul_cancel,
        map_one, one_mul]
    change su2ToUnitary TauCeti.SU2.weylElement ∈ u1VHom.range ⊔ Subgroup.zpowers pin2Weyl
    rw [hw]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨(Circle.exp (-Real.pi / 2))⁻¹, rfl⟩)
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))

theorem normalizer_u1V_in_U2_eq_u1A_sup_pin2 :
    Subgroup.normalizer (Set.range u1VHom : Set (Matrix.unitaryGroup (Fin 2) ℂ)) =
      u1AHom.range ⊔ pin2Subgroup := by
  rw [pin2Subgroup_eq_map_su2Normalizer]
  refine le_antisymm (fun U hU => ?_)
      (sup_le ?_ (Subgroup.map_le_iff_le_comap.mpr fun g hg => ?_))
  · obtain ⟨z, g, hg, rfl⟩ := (mem_normalizer_u1V_in_U2_iff_su2 U).mp hU
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨z, rfl⟩) (Subgroup.mem_sup_right ⟨g, hg, rfl⟩)
  · rintro _ ⟨z, rfl⟩; exact (mem_normalizer_u1V_in_U2_iff _).mpr ⟨z, 1, Or.inl (by simp)⟩
  · exact (mem_normalizer_u1V_in_U2_iff_su2 _).mpr ⟨1, g, hg, by simp⟩

theorem u1AHom_neg_one_eq_pin2Weyl_sq : u1AHom (-1) = pin2Weyl ^ 2 := by
  rw [u1AHom_neg_one, pin2Weyl_sq]

/-- Eq. (805) counterexample part 1: `Θ̄` normalizes `U(1)_V` inside `G_IR_bar`. -/
theorem eq805_thetaBar_mem_normalizer :
    thetaBar ∈ Subgroup.normalizer (Set.range u1VToGIRBar : Set GIRBar) := by
  rw [Subgroup.mem_set_normalizer_iff]
  intro h
  refine ⟨fun ⟨z, hz⟩ => ⟨z⁻¹, by rw [← hz, thetaBar_conj_u1VToGIRBar]⟩, fun ⟨z, hz⟩ => ⟨z⁻¹, ?_⟩⟩
  calc
    u1VToGIRBar z⁻¹ = thetaBar⁻¹ * u1VToGIRBar z * thetaBar :=
      (thetaBar_inv_conj_u1VToGIRBar z).symm
    _ = thetaBar⁻¹ * (thetaBar * h * thetaBar⁻¹) * thetaBar := by rw [← hz]
    _ = h := by group

/-- Eq. (805) counterexample part 2: `Θ̄` does not lie in the unitary normalizer
`N_{U(2)}(U(1)_V)`. -/
theorem eq805_thetaBar_notMem_unitaryNormalizer :
    thetaBar ∉ Subgroup.map u2ToGIRBar (Subgroup.normalizer (Set.range u1VHom)) := by
  rintro ⟨U, _, hU⟩
  have hs := congrArg girBarTRSign hU
  rw [girBarTRSign_u2ToGIRBar] at hs
  exact girBarTRSign_thetaBar_ne_one hs.symm

/-- Repaired Eq. (805): `N_{G_IR_bar}(U(1)_V) = N_{U(2)}(U(1)_V) ⊔ ⟨Θ̄⟩`. -/
theorem normalizer_u1V_in_GIRBar :
    Subgroup.normalizer (Set.range u1VToGIRBar : Set GIRBar) =
      Subgroup.map u2ToGIRBar (Subgroup.normalizer (Set.range u1VHom)) ⊔
        Subgroup.zpowers thetaBar := by
  have hunit : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
      u2ToGIRBar U ∈ Subgroup.normalizer (Set.range u1VToGIRBar : Set GIRBar) ↔
        U ∈ Subgroup.normalizer (Set.range u1VHom) := by
    intro U
    rw [Subgroup.mem_set_normalizer_iff, Subgroup.mem_set_normalizer_iff]
    refine ⟨fun hU V => ?_, fun hU h => ?_⟩
    · have him : ∀ W : Matrix.unitaryGroup (Fin 2) ℂ,
          u2ToGIRBar W ∈ Set.range u1VToGIRBar ↔ W ∈ Set.range u1VHom := fun W =>
        ⟨fun ⟨z, hz⟩ => ⟨z, u2ToGIRBar_injective hz⟩, fun ⟨z, hz⟩ => ⟨z, congrArg u2ToGIRBar hz⟩⟩
      simpa [← map_inv, ← map_mul, him] using hU (u2ToGIRBar V)
    · refine ⟨fun ⟨z, hz⟩ => ?_, fun ⟨z, hz⟩ => ?_⟩
      · obtain ⟨w, hw⟩ := (hU (u1VHom z)).mp ⟨z, rfl⟩
        rw [u1VToGIRBar, MonoidHom.comp_apply] at hz
        exact ⟨w, by rw [← hz, u1VToGIRBar, MonoidHom.comp_apply, ← map_inv, ← map_mul,
          ← map_mul, hw]⟩
      · rcases eq_u2ToGIRBar_or_thetaBar_mul_u2ToGIRBar h with ⟨V, rfl⟩ | ⟨V, rfl⟩
        · have h' : u2ToGIRBar (u1VHom z) = u2ToGIRBar (U * V * U⁻¹) := by
            simpa [u1VToGIRBar, map_mul, map_inv] using hz
          obtain ⟨w, hw⟩ := (hU V).mpr ⟨z, u2ToGIRBar_injective h'⟩
          exact ⟨w, congrArg u2ToGIRBar hw⟩
        · have hs := congrArg girBarTRSign hz
          simp only [u1VToGIRBar, MonoidHom.comp_apply, girBarTRSign_u2ToGIRBar, map_mul, map_inv,
            girBarTRSign_thetaBar, mul_one, one_mul] at hs
          rw [← girBarTRSign_thetaBar] at hs
          exact absurd hs.symm girBarTRSign_thetaBar_ne_one
  refine le_antisymm (fun x hx => ?_)
      (sup_le (Subgroup.map_le_iff_le_comap.mpr fun U hU => (hunit U).mpr hU)
        (Subgroup.zpowers_le.mpr eq805_thetaBar_mem_normalizer))
  rcases eq_u2ToGIRBar_or_thetaBar_mul_u2ToGIRBar x with ⟨U, rfl⟩ | ⟨U, rfl⟩
  · exact Subgroup.mem_sup_left ⟨U, (hunit U).mp hx, rfl⟩
  · have hU : u2ToGIRBar U ∈ Subgroup.normalizer (Set.range u1VToGIRBar : Set GIRBar) := by
      have h1 : thetaBar⁻¹ * (thetaBar * u2ToGIRBar U) = u2ToGIRBar U := by group
      rw [← h1]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ eq805_thetaBar_mem_normalizer) hx
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
      (Subgroup.mem_sup_left ⟨U, (hunit U).mp hU, rfl⟩)

/-- Repaired Eq. (805) written explicitly in terms of `((U(1)_A × Pin⁻(2)) ⧸ ℤ₂) ⋊ ℤ₄^T / ℤ₂`. -/
theorem normalizer_u1V_in_GIRBar_pin2 :
    Subgroup.normalizer (Set.range u1VToGIRBar : Set GIRBar) =
      (u1AToGIRBar.range ⊔ Subgroup.map u2ToGIRBar pin2Subgroup) ⊔
        Subgroup.zpowers thetaBar := by
  rw [normalizer_u1V_in_GIRBar, normalizer_u1V_in_U2_eq_u1A_sup_pin2, Subgroup.map_sup,
    ← MonoidHom.range_comp]; rfl

/-- Parameter-dependent `U(1)_V`-invariant Dirac mass matrix `M(α, β)` (`eq:massparameter`). -/
noncomputable def diracVortexMass (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  sym2Mass ![α * Real.cos β, α * Real.sin β, 0, 0, 0, 0]

theorem coe_diracVortexMass (α β : ℝ) :
    diracVortexMass α β =
      !![(0 : ℂ), (α : ℂ) * (Circle.exp β : ℂ); (α : ℂ) * (Circle.exp β : ℂ), 0] := by
  rw [diracVortexMass, sym2Mass_apply, Circle.coe_exp, Complex.exp_mul_I]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem diracVortexMass_add_two_pi_mul_int (α β : ℝ) (k : ℤ) :
    diracVortexMass α (β + k * (2 * Real.pi)) = diracVortexMass α β := by
  rw [coe_diracVortexMass, coe_diracVortexMass, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

theorem diracVortexMass_eq_iff {α : ℝ} (hα : α ≠ 0) (β₁ β₂ : ℝ) :
    diracVortexMass α β₁ = diracVortexMass α β₂ ↔ ∃ k : ℤ, β₁ = β₂ + k * (2 * Real.pi) := by
  rw [coe_diracVortexMass, coe_diracVortexMass, ← Circle.exp_eq_exp]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h01 := congrFun (congrFun h 0) 1
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hα) h01)

theorem diracVortexMass_u1V_invariant (α β : ℝ) (w : Circle) :
    unitaryMassAct (u1VHom w) (diracVortexMass α β) = diracVortexMass α β := by
  rw [unitaryMassAct_apply, coe_u1VHom, coe_diracVortexMass]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one, TauCeti.SU2.torusMatrix_apply_zero_zero, TauCeti.SU2.torusMatrix_apply_zero_one,
      TauCeti.SU2.torusMatrix_apply_one_zero, TauCeti.SU2.torusMatrix_apply_one_one, zero_mul,
      mul_zero, add_zero, zero_add, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [mul_right_comm, mul_inv_cancel₀ w.coe_ne_zero, one_mul]
  · rw [mul_right_comm, inv_mul_cancel₀ w.coe_ne_zero, one_mul]

/-- The vortex family `M(α, β)` spans all `U(1)_V`-invariant Dirac masses (`sec:case2`). -/
theorem mem_u1V_invariant_masses_iff_exists_diracVortexMass (m : Fin 6 → ℝ) :
    (∀ w : Circle, unitaryMassAct (u1VHom w) (sym2Mass m) = sym2Mass m) ↔
      ∃ α β : ℝ, sym2Mass m = diracVortexMass α β := by
  refine ⟨fun hm => ?_, fun ⟨α, β, heq⟩ w => heq ▸ diracVortexMass_u1V_invariant α β w⟩
  obtain ⟨h2, h3, h4, h5⟩ := (table2_u1V m).mp hm
  let r : ℝ := Real.sqrt (m 0 ^ 2 + m 1 ^ 2)
  by_cases hr : r = 0
  · have hsq : m 0 ^ 2 + m 1 ^ 2 = 0 := by
      have := congrArg (· ^ 2) hr
      simpa [r, Real.sq_sqrt (by positivity : 0 ≤ m 0 ^ 2 + m 1 ^ 2)] using this
    have hm0 : m 0 = 0 := by nlinarith [sq_nonneg (m 0), sq_nonneg (m 1)]
    have hm1 : m 1 = 0 := by nlinarith [sq_nonneg (m 0), sq_nonneg (m 1)]
    exact ⟨0, 0, congrArg sym2Mass (by ext k; fin_cases k <;> simp [hm0, hm1, h2, h3, h4, h5])⟩
  · have hrpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    let z : ℂ := ((m 0 / r : ℝ) : ℂ) + ((m 1 / r : ℝ) : ℂ) * I
    have hnorm : ‖z‖ = 1 := by
      have hsq : Complex.normSq z = 1 := by
        have hrr : r ^ 2 = m 0 ^ 2 + m 1 ^ 2 := Real.sq_sqrt (by positivity)
        simp only [z, Complex.normSq_add_mul_I]; field_simp [hrpos.ne']; linarith
      rw [← Real.sqrt_one, ← hsq, Complex.norm_def]
    obtain ⟨β, hβ⟩ := Circle.exp_surjective (⟨z, mem_sphere_zero_iff_norm.mpr hnorm⟩ : Circle)
    have hβc : (Real.cos β : ℂ) + (Real.sin β : ℂ) * I = z := by
      have h1 := congrArg Subtype.val hβ
      rwa [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h1
    have hc := congrArg Complex.re hβc
    have hs := congrArg Complex.im hβc
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im] at hc hs
    have hcos : Real.cos β = m 0 / r := by linarith
    have hsin : Real.sin β = m 1 / r := by linarith
    refine ⟨r, β, congrArg sym2Mass ?_⟩
    ext k; fin_cases k
    · change m 0 = r * Real.cos β; rw [hcos]; field_simp [hrpos.ne']
    · change m 1 = r * Real.sin β; rw [hsin]; field_simp [hrpos.ne']
    all_goals simp [h2, h3, h4, h5]

@[simp] theorem unitaryMassAct_u1AHom_diracVortexMass (θ α β : ℝ) :
    unitaryMassAct (u1AHom (Circle.exp θ)) (diracVortexMass α β) =
      diracVortexMass α (β + 2 * θ) := by
  rw [unitaryMassAct_apply, coe_u1AHom, coe_diracVortexMass, coe_diracVortexMass,
    Matrix.transpose_smul, Matrix.transpose_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_smul]
  have hexp : (Circle.exp θ : ℂ) * (Circle.exp θ : ℂ) * ((α : ℂ) * (Circle.exp β : ℂ)) =
      (α : ℂ) * (Circle.exp (β + 2 * θ) : ℂ) := by
    have h1 := congrArg (fun c : Circle => (c : ℂ))
      (show Circle.exp θ * Circle.exp θ * Circle.exp β = Circle.exp (β + 2 * θ) by
        rw [← Circle.exp_add, ← Circle.exp_add]; congr 1; ring)
    rw [Circle.coe_mul, Circle.coe_mul] at h1
    rw [← h1]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, hexp]

@[simp] theorem unitaryMassAct_weylElement_diracVortexMass (α β : ℝ) :
    unitaryMassAct (su2ToUnitary TauCeti.SU2.weylElement) (diracVortexMass α β) =
      diracVortexMass α (β + Real.pi) := by
  rw [unitaryMassAct_apply, coe_su2ToUnitary, TauCeti.SU2.coe_weylElement,
    TauCeti.SU2.weylMatrix_def, coe_diracVortexMass, coe_diracVortexMass]
  have hexp : (Circle.exp (β + Real.pi) : ℂ) = -(Circle.exp β : ℂ) := by
    have hpi : (Circle.exp Real.pi : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    rw [Circle.exp_add, Circle.coe_mul, hpi, mul_neg_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hexp] <;> ring

@[simp] theorem unitaryMassAct_pin2Weyl_diracVortexMass (α β : ℝ) :
    unitaryMassAct pin2Weyl (diracVortexMass α β) = diracVortexMass α (β + Real.pi) := by
  have hp : pin2Weyl = u1VHom (Circle.exp (-Real.pi / 2)) *
      su2ToUnitary TauCeti.SU2.weylElement := by
    rw [pin2Weyl, u1VHom_eq_comp, map_mul]
  rw [hp, unitaryMassAct_mul, unitaryMassAct_weylElement_diracVortexMass,
    diracVortexMass_u1V_invariant]

@[simp] theorem thetaMassAct_diracVortexMass (α β : ℝ) :
    thetaMassAct (diracVortexMass α β) = diracVortexMass α (-β) := by
  rw [diracVortexMass, diracVortexMass, thetaMassAct_sym2Mass]
  congr 1; ext k; fin_cases k <;> simp

/-- Every `U ∈ N_{U(2)}(U(1)_V)` acts on `M(α, β)` by a pure phase shift `β ↦ β + ξ`
(`sec:case2`, lines 864–874). -/
theorem case2_normalizer_preserves_vortex_plane (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (hU : U ∈ Subgroup.normalizer (Set.range u1VHom : Set (Matrix.unitaryGroup (Fin 2) ℂ))) :
    ∃ ξ : ℝ, ∀ α β : ℝ, unitaryMassAct U (diracVortexMass α β) = diracVortexMass α (β + ξ) := by
  obtain ⟨z, w, h | h⟩ := (mem_normalizer_u1V_in_U2_iff U).mp hU
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    refine ⟨2 * θ, fun α β => ?_⟩
    rw [h, unitaryMassAct_mul, diracVortexMass_u1V_invariant,
      unitaryMassAct_u1AHom_diracVortexMass]
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    refine ⟨Real.pi + 2 * θ, fun α β => ?_⟩
    rw [h, unitaryMassAct_mul, unitaryMassAct_mul, diracVortexMass_u1V_invariant,
      unitaryMassAct_weylElement_diracVortexMass, unitaryMassAct_u1AHom_diracVortexMass]
    ring_nf

/-- Iterating a vortex phase-shift operator `k` times rotates `β` by `k * ξ`. -/
theorem case2_iter_vortex_rotation {U : Matrix.unitaryGroup (Fin 2) ℂ} {ξ : ℝ}
    (hrot : ∀ α β : ℝ, unitaryMassAct U (diracVortexMass α β) = diracVortexMass α (β + ξ))
    (k : ℕ) (α β : ℝ) :
    unitaryMassAct (U ^ k) (diracVortexMass α β) = diracVortexMass α (β + k * ξ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', unitaryMassAct_mul, ih, hrot]; push_cast; ring_nf

/-- Any finite-order `U ∈ N_{U(2)}(U(1)_V)` acting non-trivially on the vortex plane yields a
power `g_sym = U ^ r` stepping `β` by `2π / d` for some `d ≥ 2` dividing `N`
(`eq:massparameter`). -/
theorem case2_finite_order_vortex_step {U : Matrix.unitaryGroup (Fin 2) ℂ} {N : ℕ}
    (hN : 2 ≤ N) (hord : U ^ N = 1)
    (hU : U ∈ Subgroup.normalizer (Set.range u1VHom : Set (Matrix.unitaryGroup (Fin 2) ℂ)))
    (hnontriv : ∃ α β : ℝ, unitaryMassAct U (diracVortexMass α β) ≠ diracVortexMass α β) :
    ∃ (d r : ℕ), 2 ≤ d ∧ d ∣ N ∧
      ∀ α β : ℝ, unitaryMassAct (U ^ r) (diracVortexMass α β) =
        diracVortexMass α (β + 2 * Real.pi / d) := by
  obtain ⟨ξ, hξ⟩ := case2_normalizer_preserves_vortex_plane U hU
  have hNpos : 0 < N := by omega
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hN_act : diracVortexMass 1 (0 + (N : ℝ) * ξ) = diracVortexMass 1 0 := by
    rw [← case2_iter_vortex_rotation hξ N 1 0, hord, unitaryMassAct_one]
  obtain ⟨m, hm⟩ := (diracVortexMass_eq_iff one_ne_zero _ _).mp hN_act
  have hm' : (N : ℝ) * ξ = m * (2 * Real.pi) := by linarith
  have hnot_div : ¬ (N : ℤ) ∣ m := by
    rintro ⟨q, hq⟩
    have hξq : ξ = q * (2 * Real.pi) := by
      have h1 : (N : ℝ) * ξ = (N : ℝ) * ((q : ℝ) * (2 * Real.pi)) := by
        rw [hm', hq]; push_cast; ring
      exact mul_left_cancel₀ hNR h1
    obtain ⟨α₀, β₀, hne⟩ := hnontriv
    exact hne ((hξ α₀ β₀).trans (by rw [hξq, diracVortexMass_add_two_pi_mul_int]))
  let g : ℕ := Int.gcd m (N : ℤ)
  have hg_pos : 0 < g := by
    have h0 : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hNpos.ne'
    exact Int.gcd_pos_iff.mpr (Or.inr h0)
  have hg_dvd : g ∣ N := Int.ofNat_dvd.mp (Int.gcd_dvd_right m (N : ℤ))
  let d : ℕ := N / g
  have hd_dvd : d ∣ N := Nat.div_dvd_of_dvd hg_dvd
  have hgd : g * d = N := Nat.mul_div_cancel' hg_dvd
  have hd_ge2 : 2 ≤ d := by
    by_contra hdlt
    have hd1 : d = 1 := by
      have hd0 : 0 < d := Nat.div_pos (Nat.le_of_dvd hNpos hg_dvd) hg_pos
      omega
    have hgN : g = N := by rw [hd1, mul_one] at hgd; exact hgd
    exact hnot_div (hgN ▸ Int.gcd_dvd_left m (N : ℤ))
  let a : ℤ := Int.gcdA m (N : ℤ)
  let b : ℤ := Int.gcdB m (N : ℤ)
  have hbez : (g : ℤ) = m * a + (N : ℤ) * b := Int.gcd_eq_gcd_ab m (N : ℤ)
  let r : ℕ := Int.toNat (a % (N : ℤ))
  have hr_eq : (r : ℤ) = a % (N : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg a (Int.natCast_ne_zero.mpr hNpos.ne'))
  let q : ℤ := a / (N : ℤ)
  have ha_eq : a = (N : ℤ) * q + (r : ℤ) := by
    rw [hr_eq]; exact (Int.mul_ediv_add_emod a (N : ℤ)).symm
  refine ⟨d, r, hd_ge2, hd_dvd, fun α β => ?_⟩
  rw [case2_iter_vortex_rotation hξ r α β]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hgR : (g : ℝ) * (d : ℝ) = (N : ℝ) := by exact_mod_cast hgd
  have hangle : (r : ℝ) * ξ = 2 * Real.pi / d + (-(b + q * m) : ℤ) * (2 * Real.pi) := by
    have haR : (a : ℝ) = (N : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast ha_eq
    have hbezR : (g : ℝ) = (m : ℝ) * (a : ℝ) + (N : ℝ) * (b : ℝ) := by exact_mod_cast hbez
    have hmul : (N : ℝ) * ((r : ℝ) * ξ) =
        (N : ℝ) * (2 * Real.pi / d + ((-(b + q * m) : ℤ) : ℝ) * (2 * Real.pi)) := by
      calc
        (N : ℝ) * ((r : ℝ) * ξ) = (r : ℝ) * ((N : ℝ) * ξ) := by ring
        _ = ((a : ℝ) - (N : ℝ) * (q : ℝ)) * ((m : ℝ) * (2 * Real.pi)) := by rw [haR, hm']; ring
        _ = ((g : ℝ) - (N : ℝ) * (b : ℝ) - (N : ℝ) * (q : ℝ) * (m : ℝ)) * (2 * Real.pi) := by
          rw [hbezR]; ring
        _ = (g : ℝ) * (2 * Real.pi) - (N : ℝ) * ((b : ℝ) + (q : ℝ) * (m : ℝ)) * (2 * Real.pi) := by
          ring
        _ = (N : ℝ) * (2 * Real.pi / d) -
            (N : ℝ) * ((b : ℝ) + (q : ℝ) * (m : ℝ)) * (2 * Real.pi) := by
          congr 1; field_simp [hd_ne, hNR]; rw [← hgR]
        _ = (N : ℝ) * (2 * Real.pi / d + ((-(b + q * m) : ℤ) : ℝ) * (2 * Real.pi)) := by
          push_cast; ring
    exact mul_left_cancel₀ hNR hmul
  rw [hangle, ← add_assoc, diracVortexMass_add_two_pi_mul_int]

/-- Iterating an `N`-fold vortex step `β ↦ β + 2π / N` traces `N` equally spaced angles. -/
theorem case2_vortex_equally_spaced {U : Matrix.unitaryGroup (Fin 2) ℂ} {N : ℕ} (hN : 0 < N)
    (hstep : ∀ α β : ℝ, unitaryMassAct U (diracVortexMass α β) =
      diracVortexMass α (β + 2 * Real.pi / N)) (k : ℕ) (α β : ℝ) :
    unitaryMassAct (U ^ k) (diracVortexMass α β) = diracVortexMass α (β + k * (2 * Real.pi / N)) ∧
      unitaryMassAct (U ^ N) (diracVortexMass α β) = diracVortexMass α β := by
  refine ⟨case2_iter_vortex_rotation hstep k α β, ?_⟩
  rw [case2_iter_vortex_rotation hstep N α β]
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h2pi : (N : ℝ) * (2 * Real.pi / N) = (1 : ℤ) * (2 * Real.pi) := by
    field_simp [hNR]; simp
  rw [h2pi, diracVortexMass_add_two_pi_mul_int]

end Papers.arxiv_2508_19329
