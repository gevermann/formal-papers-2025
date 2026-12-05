module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan McDowell, "An explicit construction
   of the Weyl module as a quotient of symmetric tensors by dual Garnir relations",
   arXiv:2508.14788v1, https://arxiv.org/abs/2508.14788v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.LinearAlgebra.TensorPower.Symmetric
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Subrepresentation
public import Papers.arxiv_2508_14788.CosetReps
public import Papers.arxiv_2508_14788.Tableaux
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.PiTensorProduct.Sigma
public import TauCeti.LinearAlgebra.SymmetricPower.Basic
public import TauCeti.LinearAlgebra.SymmetricPower.Basis
public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.RepresentationTheory.SymmetricPower
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Multilinear Spaces, Tabular Bases, and Exterior Power Duality

Canonical multilinear spaces (`TensorSpace`, `SymPowerSpace`, `ExtPowerSpace`,
`LowerSymPowerSpace`), their `G`-representations, place permutation actions, regrouping
equivalences, natural/`G`-equivariant maps (`toSymPower`, `toExtPower`, `extToTensor`,
`polytabloidMap`, `wedgeMap`), tabular bases (`tableauTensorBasis`, `rowTabloidBasis`,
`rsymBasis`, `colTabloidBasis`), and the canonical `G`-equivariant exterior power duality
isomorphism `extPowerDualEquiv`, under standard Lean axioms.

## Main declarations

* `TensorSpace`, `SymPowerSpace`, `ExtPowerSpace`, `tensorSpaceRep`, `symPowerRep`, `extPowerRep`,
  `placePermAction`: multilinear spaces, `G`-representations, and place permutations.
* `tensorPowerStab`, `lowerSymPower`, `LowerSymPowerSpace`, `lowerSymPowerSubrep`,
  `lowerSymPower_eq_span_orbitSum`, `piTensorLowerSymToTensor`,
  `lowerSymPowerSpace_eq_range_piTensorProduct`, `lowerSymPowerSpaceEquivPiTensor`: lower
  symmetric powers, orbit-sum characterization, and tensor-product identification.
* `rowRegroupEquiv`, `colRegroupEquiv`, `toSymPower`, `toExtPower`, `extToTensor`,
  `polytabloidMap`, `wedgeMap` and their `IntertwiningMap` lifts.
* `tableauTensor`, `tableauTensorBasis`, `rowTabloid`, `rowTabloidBasis`, `rsymTensor`, `rsym`,
  `rsymBasis`, `colTabloid`, `colTabloidBasis`: tabular elements and induced `R`-bases.
* `extPowerDualPairing`, `extPowerDualPairing_tprod_tprod`,
  `extPowerDualPairing_colTabloid_colTabloid`, `extPowerDualPairing_bijective`,
  `extPowerDualPairingIntertwining`, `extPowerDualEquiv`, `extPowerDualEquiv_dualBasis_colTabloid`.

## Source correspondence

Formalizes Sections 2.3, 2.4, and 2.5 (including Definitions 2.1–2.3 and bases of `Sym^μ V`,
`Sym_μ V`, and `⋀^{μ'} V`) and the canonical duality isomorphism `ψ` of Theorem 6.1 in
`arXiv:2508.14788`.
-/

public section

namespace Papers.arxiv_2508_14788

open Finset Equiv YoungDiagram
open scoped TensorProduct

/-- Finiteness instance for `CPP μ`, transported from the product of column symmetric groups. -/
noncomputable instance instFintypeCPP (μ : YoungDiagram) : Fintype (CPP μ) :=
  Fintype.ofEquiv _ (cppEquivPiPerm μ).symm.toEquiv

private theorem basis_eq_sum_support {R : Type*} [CommRing R] {ι M : Type*}
    [AddCommGroup M] [Module R M] (B : Module.Basis ι R M) (x : M) :
    x = ∑ i ∈ (B.repr x).support, B.repr x i • B i := by
  have h := (B.linearCombination_repr x).symm
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h; exact h

private theorem finsupp_sum_apply {α β γ : Type*} [AddCommMonoid β]
    (s : Finset γ) (f : γ → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s

private theorem perm_inv_trans_inv {α : Type*} (σ τ : Perm α) :
    σ⁻¹.trans τ⁻¹ = (σ * τ)⁻¹ := Equiv.ext fun _ ↦ rfl

private theorem prod_sign_cpp {μ : YoungDiagram} (σ : CPP μ) :
    (∏ j : Fin (μ.rowLen 0), (Perm.sign (cppEquivPiPerm μ σ j) : ℤ)) =
      (Perm.sign (σ : Perm (Cell μ)) : ℤ) := by
  rw [sign_cppEquivPiPerm]
  exact (map_prod (Units.coeHom ℤ) (fun j ↦ Perm.sign (cppEquivPiPerm μ σ j)) univ).symm

private theorem isRightTransversalIn_image_mul_right {Γ : Type*} [Group Γ] [DecidableEq Γ]
    {I H : Subgroup Γ} {T : Finset Γ} (hT : IsRightTransversalIn I H (T : Set Γ))
    {σ : Γ} (hσ : σ ∈ H) : IsRightTransversalIn I H ((T.image (· * σ) : Finset Γ) : Set Γ) := by
  rw [isRightTransversalIn_def]
  refine ⟨fun x hx ↦ ?_, fun h hh ↦ ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨τ, hτ, rfl⟩ := hx; exact H.mul_mem (hT.subset (Finset.mem_coe.mpr hτ)) hσ
  · obtain ⟨τ, ⟨hτ, hmem⟩, huniq⟩ := hT.existsUnique (H.mul_mem hh (H.inv_mem hσ))
    refine ⟨τ * σ, ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hτ)),
      by simpa [mul_assoc] using hmem⟩, fun x ⟨hmem', hcos⟩ ↦ ?_⟩
    simp only [Finset.mem_coe, Finset.mem_image] at hmem'
    obtain ⟨τ', hτ', rfl⟩ := hmem'
    rw [huniq τ' ⟨Finset.mem_coe.mpr hτ', by simpa [mul_assoc] using hcos⟩]

/-! ### Canonical multilinear spaces, representations, and place permutations -/

section Spaces

variable (R : Type) [CommRing R] (μ : YoungDiagram) (V : Type*) [AddCommGroup V] [Module R V]

/-- The tensor space `⨂_{b ∈ μ} V` indexed by cells of a Young diagram `μ`. -/
abbrev TensorSpace : Type _ := ⨂[R] (_ : Cell μ), V

/-- The upper symmetric power space `Sym^μ V = ⨂_i Sym^{μ_i} V`. -/
abbrev SymPowerSpace : Type _ := ⨂[R] (i : Fin (μ.colLen 0)), Sym[R]^(μ.rowLen i) V

/-- The column exterior power space `⋀^{μ'} V = ⨂_j ⋀^{μ'_j} V`. -/
abbrev ExtPowerSpace : Type _ := ⨂[R] (j : Fin (μ.rowLen 0)), ⋀[R]^(μ.colLen j) V

/-- Right place permutation action of `σ : Perm (Cell μ)` on `TensorSpace R μ V`. -/
noncomputable def placePermAction (σ : Perm (Cell μ)) : TensorSpace R μ V ≃ₗ[R] TensorSpace R μ V :=
  PiTensorProduct.reindex R (fun _ : Cell μ ↦ V) σ⁻¹

/-- Definitional equation for `placePermAction`. -/
theorem placePermAction_def (σ : Perm (Cell μ)) :
    placePermAction R μ V σ = PiTensorProduct.reindex R (fun _ : Cell μ ↦ V) σ⁻¹ := by rfl

/-- Evaluation of `placePermAction` on a pure tensor. -/
@[simp] theorem placePermAction_tprod (σ : Perm (Cell μ)) (v : Cell μ → V) :
    placePermAction R μ V σ (⨂ₜ[R] b, v b) = ⨂ₜ[R] b, v (σ b) := by
  rw [placePermAction_def, PiTensorProduct.reindex_tprod]; rfl

/-- The identity permutation acts trivially under `placePermAction`. -/
@[simp] theorem placePermAction_one :
    placePermAction R μ V 1 = LinearEquiv.refl R (TensorSpace R μ V) := by
  rw [placePermAction_def, inv_one]; exact PiTensorProduct.reindex_refl

/-- Inverse of `placePermAction σ` is `placePermAction σ⁻¹`. -/
@[simp] theorem placePermAction_symm (σ : Perm (Cell μ)) :
    (placePermAction R μ V σ).symm = placePermAction R μ V σ⁻¹ := by
  rw [placePermAction_def, placePermAction_def, PiTensorProduct.reindex_symm]; rfl

/-- Right action composition law for `placePermAction`. -/
theorem placePermAction_mul (σ τ : Perm (Cell μ)) (x : TensorSpace R μ V) :
    placePermAction R μ V (σ * τ) x = placePermAction R μ V τ (placePermAction R μ V σ x) := by
  rw [placePermAction_def, placePermAction_def, placePermAction_def,
    PiTensorProduct.reindex_reindex (R := R) (s := fun _ : Cell μ ↦ V) σ⁻¹ τ⁻¹ x,
    perm_inv_trans_inv]

/-- `placePermAction` commutes with diagonal `PiTensorProduct.map`. -/
theorem placePermAction_comm_map {W : Type*} [AddCommGroup W] [Module R W]
    (f : V →ₗ[R] W) (σ : Perm (Cell μ)) (x : TensorSpace R μ V) :
    PiTensorProduct.map (fun _ : Cell μ ↦ f) (placePermAction R μ V σ x) =
      placePermAction R μ W σ (PiTensorProduct.map (fun _ : Cell μ ↦ f) x) :=
  PiTensorProduct.map_reindex (fun _ : Cell μ ↦ f) σ⁻¹ x

end Spaces

section Representations

variable {R : Type} [CommRing R] {G V : Type*} [Group G] [AddCommGroup V] [Module R V]
  (ρ : Representation R G V) (μ : YoungDiagram)

/-- The diagonal `G`-representation on `TensorSpace R μ V`. -/
noncomputable def tensorSpaceRep : Representation R G (TensorSpace R μ V) :=
  Representation.piTensorProduct (fun _ : Cell μ ↦ ρ)

/-- Definitional equation for `tensorSpaceRep`. -/
theorem tensorSpaceRep_def :
    tensorSpaceRep ρ μ = Representation.piTensorProduct (fun _ : Cell μ ↦ ρ) := by rfl

/-- Action of a group element under `tensorSpaceRep` as `PiTensorProduct.map`. -/
theorem tensorSpaceRep_apply (g : G) :
    tensorSpaceRep ρ μ g = PiTensorProduct.map (fun _ : Cell μ ↦ ρ g) :=
  Representation.piTensorProduct_apply _ g

/-- Action of `tensorSpaceRep` on a pure tensor. -/
@[simp] theorem tensorSpaceRep_apply_tprod (g : G) (v : Cell μ → V) :
    tensorSpaceRep ρ μ g (⨂ₜ[R] b, v b) = ⨂ₜ[R] b, ρ g (v b) :=
  Representation.piTensorProduct_apply_tprod _ g v

/-- `placePermAction` commutes with the diagonal `G`-representation `tensorSpaceRep`. -/
theorem placePermAction_comm_tensorSpaceRep (g : G) (σ : Perm (Cell μ)) (x : TensorSpace R μ V) :
    tensorSpaceRep ρ μ g (placePermAction R μ V σ x) =
      placePermAction R μ V σ (tensorSpaceRep ρ μ g x) := by
  rw [tensorSpaceRep_apply]; exact placePermAction_comm_map R μ V (ρ g) σ x

/-- The induced `G`-representation on `SymPowerSpace R μ V`. -/
noncomputable def symPowerRep : Representation R G (SymPowerSpace R μ V) :=
  Representation.piTensorProduct (fun i : Fin (μ.colLen 0) ↦ ρ.symmetricPower (μ.rowLen i))

/-- Definitional equation for `symPowerRep`. -/
theorem symPowerRep_def :
    symPowerRep ρ μ = Representation.piTensorProduct
      (fun i : Fin (μ.colLen 0) ↦ ρ.symmetricPower (μ.rowLen i)) := by rfl

/-- Action of a group element under `symPowerRep` as `PiTensorProduct.map`. -/
theorem symPowerRep_apply (g : G) :
    symPowerRep ρ μ g =
      PiTensorProduct.map (fun _ : Fin (μ.colLen 0) ↦ SymmetricPower.map (ρ g)) := by
  rw [symPowerRep_def, Representation.piTensorProduct_apply]
  congr 1; funext i; exact Representation.symmetricPower_apply ρ (μ.rowLen i) g

/-- Action of `symPowerRep` on a pure tensor of symmetric powers. -/
@[simp] theorem symPowerRep_apply_tprod (g : G)
    (x : (i : Fin (μ.colLen 0)) → SymmetricPower R (Fin (μ.rowLen i)) V) :
    symPowerRep ρ μ g (⨂ₜ[R] i, x i) =
      ⨂ₜ[R] i : Fin (μ.colLen 0), ρ.symmetricPower (μ.rowLen i) g (x i) :=
  Representation.piTensorProduct_apply_tprod _ g x

/-- Action of `symPowerRep` on a pure tensor of symmetric pure tensors. -/
theorem symPowerRep_apply_tprod_sym (g : G)
    (v : (i : Fin (μ.colLen 0)) → Fin (μ.rowLen i) → V) :
    symPowerRep ρ μ g (⨂ₜ[R] i : Fin (μ.colLen 0), ⨂ₛ[R] j, v i j) =
      ⨂ₜ[R] i : Fin (μ.colLen 0), ⨂ₛ[R] j, ρ g (v i j) := by
  simp only [symPowerRep_apply_tprod, Representation.symmetricPower_apply_tprod]

/-- The induced `G`-representation on `ExtPowerSpace R μ V`. -/
noncomputable def extPowerRep : Representation R G (ExtPowerSpace R μ V) :=
  Representation.piTensorProduct (fun j : Fin (μ.rowLen 0) ↦ ρ.exteriorPower (μ.colLen j))

/-- Definitional equation for `extPowerRep`. -/
theorem extPowerRep_def :
    extPowerRep ρ μ = Representation.piTensorProduct
      (fun j : Fin (μ.rowLen 0) ↦ ρ.exteriorPower (μ.colLen j)) := by rfl

/-- Action of a group element under `extPowerRep` as `PiTensorProduct.map`. -/
theorem extPowerRep_apply (g : G) :
    extPowerRep ρ μ g =
      PiTensorProduct.map (fun j : Fin (μ.rowLen 0) ↦ exteriorPower.map (μ.colLen j) (ρ g)) := by
  rw [extPowerRep_def, Representation.piTensorProduct_apply]
  congr 1; funext j; exact Representation.exteriorPower_apply ρ (μ.colLen j) g

/-- Action of `extPowerRep` on a pure tensor of exterior powers. -/
@[simp] theorem extPowerRep_apply_tprod (g : G)
    (x : (j : Fin (μ.rowLen 0)) → ⋀[R]^(μ.colLen j) V) :
    extPowerRep ρ μ g (⨂ₜ[R] j, x j) =
      ⨂ₜ[R] j : Fin (μ.rowLen 0), ρ.exteriorPower (μ.colLen j) g (x j) :=
  Representation.piTensorProduct_apply_tprod _ g x

/-- Action of `extPowerRep` on a pure tensor of elementary wedges. -/
theorem extPowerRep_apply_tprod_ιMulti (g : G)
    (v : (j : Fin (μ.rowLen 0)) → Fin (μ.colLen j) → V) :
    extPowerRep ρ μ g (⨂ₜ[R] j : Fin (μ.rowLen 0), exteriorPower.ιMulti R (μ.colLen j) (v j)) =
      ⨂ₜ[R] j : Fin (μ.rowLen 0), exteriorPower.ιMulti R (μ.colLen j) (ρ g ∘ v j) := by
  simp only [extPowerRep_apply_tprod, Representation.exteriorPower_apply_ιMulti]

end Representations

/-! ### Lower symmetric powers `Sym_r V` and `Sym_μ V` -/

section LowerSymDefs

/-- The stabilizer of a tensor in `⨂[R]^r V` under the right place permutation action. -/
def tensorPowerStab (R : Type) [CommRing R] (r : ℕ) (V : Type*)
    [AddCommGroup V] [Module R V] (x : ⨂[R]^r V) : Subgroup (Perm (Fin r)) where
  carrier := { σ | PiTensorProduct.reindex R (fun _ : Fin r ↦ V) σ⁻¹ x = x }
  mul_mem' {σ τ} hσ hτ := by
    change PiTensorProduct.reindex R (fun _ : Fin r ↦ V) (σ * τ)⁻¹ x = x
    rw [← perm_inv_trans_inv, ← PiTensorProduct.reindex_reindex (s := fun _ ↦ V) σ⁻¹ τ⁻¹ x, hσ, hτ]
  one_mem' := by
    change PiTensorProduct.reindex R (fun _ : Fin r ↦ V) (1 : Perm (Fin r))⁻¹ x = x
    rw [inv_one, show (1 : Perm (Fin r)) = Equiv.refl _ from rfl, PiTensorProduct.reindex_refl]; rfl
  inv_mem' {σ} hσ := by
    change PiTensorProduct.reindex R (fun _ : Fin r ↦ V) σ⁻¹⁻¹ x = x; rw [inv_inv]
    have h := congrArg (PiTensorProduct.reindex R (fun _ : Fin r ↦ V) σ) hσ
    rw [PiTensorProduct.reindex_reindex (s := fun _ : Fin r ↦ V) σ⁻¹ σ x,
      show σ⁻¹.trans σ = Equiv.refl _ from Equiv.ext fun _ ↦ by simp,
      PiTensorProduct.reindex_refl] at h; exact h.symm

/-- Membership criterion for `tensorPowerStab`. -/
@[simp] theorem mem_tensorPowerStab {R : Type} [CommRing R] {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module R V] {x : ⨂[R]^r V} {σ : Perm (Fin r)} :
    σ ∈ tensorPowerStab R r V x ↔
      PiTensorProduct.reindex R (fun _ : Fin r ↦ V) σ⁻¹ x = x := by rfl

/-- The lower symmetric power `Sym_r V ⊆ ⨂[R]^r V` of symmetric `r`-tensors. -/
def lowerSymPower (R : Type) [CommRing R] (r : ℕ) (V : Type*)
    [AddCommGroup V] [Module R V] : Submodule R (⨂[R]^r V) where
  carrier := { x | ∀ σ : Perm (Fin r), PiTensorProduct.reindex R (fun _ : Fin r ↦ V) σ⁻¹ x = x }
  add_mem' hx hy σ := by rw [map_add, hx σ, hy σ]
  zero_mem' _ := map_zero _
  smul_mem' c _ hx σ := by rw [map_smul, hx σ]

/-- Membership criterion for `lowerSymPower`. -/
@[simp] theorem mem_lowerSymPower {R : Type} [CommRing R] {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module R V] {x : ⨂[R]^r V} :
    x ∈ lowerSymPower R r V ↔
      ∀ σ : Perm (Fin r), PiTensorProduct.reindex R (fun _ : Fin r ↦ V) σ⁻¹ x = x := by rfl

/-- The lower symmetric power space `Sym_μ V ⊆ TensorSpace R μ V` of `RPP μ`-invariant tensors. -/
def LowerSymPowerSpace (R : Type) [CommRing R] (μ : YoungDiagram) (V : Type*)
    [AddCommGroup V] [Module R V] : Submodule R (TensorSpace R μ V) where
  carrier := { x | ∀ σ ∈ RPP μ, placePermAction R μ V σ x = x }
  add_mem' hx hy σ hσ := by rw [map_add, hx σ hσ, hy σ hσ]
  zero_mem' _ _ := map_zero _
  smul_mem' c _ hx σ hσ := by rw [map_smul, hx σ hσ]

/-- Membership criterion for `LowerSymPowerSpace`. -/
@[simp] theorem mem_lowerSymPowerSpace {R : Type} [CommRing R] {μ : YoungDiagram} {V : Type*}
    [AddCommGroup V] [Module R V] {x : TensorSpace R μ V} :
    x ∈ LowerSymPowerSpace R μ V ↔ ∀ σ ∈ RPP μ, placePermAction R μ V σ x = x := by rfl

/-- `LowerSymPowerSpace` as a `G`-subrepresentation of `tensorSpaceRep ρ μ`. -/
@[expose] def lowerSymPowerSubrep {R : Type} [CommRing R] {G V : Type*} [Group G]
    [AddCommGroup V] [Module R V] (ρ : Representation R G V) (μ : YoungDiagram) :
    Subrepresentation (tensorSpaceRep ρ μ) where
  toSubmodule := LowerSymPowerSpace R μ V
  apply_mem_toSubmodule g _ hx := mem_lowerSymPowerSpace.mpr fun σ hσ ↦ by
    rw [← placePermAction_comm_tensorSpaceRep, mem_lowerSymPowerSpace.mp hx σ hσ]

/-- Underlying submodule of `lowerSymPowerSubrep`. -/
@[simp] theorem toSubmodule_lowerSymPowerSubrep {R : Type} [CommRing R] {G V : Type*} [Group G]
    [AddCommGroup V] [Module R V] (ρ : Representation R G V) (μ : YoungDiagram) :
    (lowerSymPowerSubrep ρ μ).toSubmodule = LowerSymPowerSpace R μ V := by rfl

/-- Membership criterion for `lowerSymPowerSubrep`. -/
@[simp] theorem mem_lowerSymPowerSubrep {R : Type} [CommRing R] {G V : Type*} [Group G]
    [AddCommGroup V] [Module R V] (ρ : Representation R G V) (μ : YoungDiagram)
    {x : TensorSpace R μ V} : x ∈ lowerSymPowerSubrep ρ μ ↔ x ∈ LowerSymPowerSpace R μ V := by rfl

end LowerSymDefs

/-! ### Regrouping equivalences and canonical natural / `G`-equivariant maps -/

section CanonicalMaps

variable (R : Type) [CommRing R] (μ : YoungDiagram) (V : Type*) [AddCommGroup V] [Module R V]

/-- Row-wise tensor regrouping equivalence `(⨂_i ⨂^{μ_i} V) ≃ₗ[R] TensorSpace R μ V`. -/
noncomputable def rowRegroupEquiv :
    (⨂[R] (i : Fin (μ.colLen 0)), ⨂[R]^(μ.rowLen i) V) ≃ₗ[R] TensorSpace R μ V :=
  (PiTensorProduct.sigmaEquiv (R := R)
      (M := fun (i : Fin (μ.colLen 0)) (_ : Fin (μ.rowLen i)) ↦ V)).trans
    (PiTensorProduct.reindex R (fun _ ↦ V) (rowCellEquiv μ))

/-- Forward evaluation of `rowRegroupEquiv` on nested pure tensors. -/
@[simp] theorem rowRegroupEquiv_tprod (v : (i : Fin (μ.colLen 0)) → Fin (μ.rowLen i) → V) :
    rowRegroupEquiv R μ V (⨂ₜ[R] i, ⨂ₜ[R] j, v i j) =
      ⨂ₜ[R] b, v ((rowCellEquiv μ).symm b).1 ((rowCellEquiv μ).symm b).2 := by
  simp [rowRegroupEquiv]

/-- Inverse evaluation of `rowRegroupEquiv` on a pure tensor. -/
@[simp] theorem rowRegroupEquiv_symm_tprod (v : Cell μ → V) :
    (rowRegroupEquiv R μ V).symm (⨂ₜ[R] b, v b) =
      ⨂ₜ[R] i : Fin (μ.colLen 0), ⨂ₜ[R] j, v (rowCellEquiv μ ⟨i, j⟩) := by
  apply (rowRegroupEquiv R μ V).injective
  rw [LinearEquiv.apply_symm_apply, rowRegroupEquiv_tprod]
  congr 1; funext b; rw [Equiv.apply_symm_apply]

/-- Column-wise tensor regrouping equivalence `(⨂_j ⨂^{μ'_j} V) ≃ₗ[R] TensorSpace R μ V`. -/
noncomputable def colRegroupEquiv :
    (⨂[R] (j : Fin (μ.rowLen 0)), ⨂[R]^(μ.colLen j) V) ≃ₗ[R] TensorSpace R μ V :=
  (PiTensorProduct.sigmaEquiv (R := R)
      (M := fun (j : Fin (μ.rowLen 0)) (_ : Fin (μ.colLen j)) ↦ V)).trans
    (PiTensorProduct.reindex R (fun _ ↦ V) (colCellEquiv μ))

/-- Forward evaluation of `colRegroupEquiv` on nested pure tensors. -/
@[simp] theorem colRegroupEquiv_tprod (v : (j : Fin (μ.rowLen 0)) → Fin (μ.colLen j) → V) :
    colRegroupEquiv R μ V (⨂ₜ[R] j, ⨂ₜ[R] i, v j i) =
      ⨂ₜ[R] b, v ((colCellEquiv μ).symm b).1 ((colCellEquiv μ).symm b).2 := by
  simp [colRegroupEquiv]

/-- Inverse evaluation of `colRegroupEquiv` on a pure tensor. -/
@[simp] theorem colRegroupEquiv_symm_tprod (v : Cell μ → V) :
    (colRegroupEquiv R μ V).symm (⨂ₜ[R] b, v b) =
      ⨂ₜ[R] j : Fin (μ.rowLen 0), ⨂ₜ[R] i, v (colCellEquiv μ ⟨j, i⟩) := by
  apply (colRegroupEquiv R μ V).injective
  rw [LinearEquiv.apply_symm_apply, colRegroupEquiv_tprod]
  congr 1; funext b; rw [Equiv.apply_symm_apply]

/-- Canonical surjection from `TensorSpace R μ V` to `SymPowerSpace R μ V`. -/
noncomputable def toSymPower : TensorSpace R μ V →ₗ[R] SymPowerSpace R μ V :=
  (PiTensorProduct.map fun i : Fin (μ.colLen 0) ↦ SymmetricPower.mk R (Fin (μ.rowLen i)) V) ∘ₗ
    (rowRegroupEquiv R μ V).symm.toLinearMap

/-- Definitional equation for `toSymPower`. -/
theorem toSymPower_def : toSymPower R μ V =
    (PiTensorProduct.map fun i : Fin (μ.colLen 0) ↦ SymmetricPower.mk R (Fin (μ.rowLen i)) V) ∘ₗ
      (rowRegroupEquiv R μ V).symm.toLinearMap := by rfl

/-- Evaluation of `toSymPower` on a pure tensor. -/
@[simp] theorem toSymPower_tprod (v : Cell μ → V) :
    toSymPower R μ V (⨂ₜ[R] b, v b) =
      ⨂ₜ[R] i : Fin (μ.colLen 0), ⨂ₛ[R] j, v (rowCellEquiv μ ⟨i, j⟩) := by
  simp only [toSymPower_def, LinearMap.comp_apply, LinearEquiv.coe_coe, rowRegroupEquiv_symm_tprod,
    PiTensorProduct.map_tprod]; rfl

/-- `toSymPower` is invariant under row-preserving place permutations. -/
theorem toSymPower_placePermAction_of_mem_RPP {σ : Perm (Cell μ)} (hσ : σ ∈ RPP μ)
    (x : TensorSpace R μ V) :
    toSymPower R μ V (placePermAction R μ V σ x) = toSymPower R μ V x := by
  suffices (toSymPower R μ V).comp (placePermAction R μ V σ).toLinearMap = toSymPower R μ V from
    LinearMap.congr_fun this x
  refine PiTensorProduct.ext (MultilinearMap.ext fun v ↦ ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    placePermAction_tprod, toSymPower_tprod]
  congr 1; funext i
  rw [show (fun j : Fin (μ.rowLen i) ↦ v (σ (rowCellEquiv μ ⟨i, j⟩))) =
      fun j ↦ v (rowCellEquiv μ ⟨i, rppEquivPiPerm μ ⟨σ, hσ⟩ i j⟩) from
      funext fun j ↦ by rw [rowCellEquiv_rppEquivPiPerm]]
  exact SymmetricPower.tprod_equiv (rppEquivPiPerm μ ⟨σ, hσ⟩ i) (fun j ↦ v (rowCellEquiv μ ⟨i, j⟩))

private theorem piTensorProduct_map_surjective {κ : Type*} {M N : κ → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M i →ₗ[R] N i) (hf : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (PiTensorProduct.map f) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← PiTensorProduct.span_tprod_eq_top, Submodule.span_le]
  rintro _ ⟨y, rfl⟩; choose x hx using fun i ↦ hf i (y i); exact ⟨⨂ₜ[R] i, x i, by simp [hx]⟩

/-- `toSymPower` is surjective. -/
theorem toSymPower_surjective : Function.Surjective (toSymPower R μ V) := by
  rw [toSymPower_def]
  exact (piTensorProduct_map_surjective R
    (fun i : Fin (μ.colLen 0) ↦ SymmetricPower.mk R (Fin (μ.rowLen i)) V)
    fun i ↦ LinearMap.range_eq_top.mp (SymmetricPower.range_mk R (Fin (μ.rowLen i)) V)).comp
    (rowRegroupEquiv R μ V).symm.surjective

/-- Naturality of `toSymPower` with respect to linear maps `f : V →ₗ[R] W`. -/
theorem toSymPower_natural {W : Type*} [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) :
    (toSymPower R μ W).comp (PiTensorProduct.map fun _ : Cell μ ↦ f) =
      (PiTensorProduct.map fun i : Fin (μ.colLen 0) ↦
        SymmetricPower.map (ι := Fin (μ.rowLen i)) f).comp (toSymPower R μ V) :=
  PiTensorProduct.ext (MultilinearMap.ext fun _ ↦ by simp [SymmetricPower.map_tprod])

/-- Canonical surjection from `TensorSpace R μ V` to `ExtPowerSpace R μ V`. -/
noncomputable def toExtPower : TensorSpace R μ V →ₗ[R] ExtPowerSpace R μ V :=
  (PiTensorProduct.map fun j : Fin (μ.rowLen 0) ↦
      exteriorPower.fromTensorPower R V (μ.colLen j)) ∘ₗ
    (colRegroupEquiv R μ V).symm.toLinearMap

/-- Definitional equation for `toExtPower`. -/
theorem toExtPower_def : toExtPower R μ V =
    (PiTensorProduct.map fun j : Fin (μ.rowLen 0) ↦
        exteriorPower.fromTensorPower R V (μ.colLen j)) ∘ₗ
      (colRegroupEquiv R μ V).symm.toLinearMap := by rfl

/-- Evaluation of `toExtPower` on a pure tensor. -/
@[simp] theorem toExtPower_tprod (v : Cell μ → V) :
    toExtPower R μ V (⨂ₜ[R] b, v b) =
      ⨂ₜ[R] j : Fin (μ.rowLen 0),
        exteriorPower.ιMulti R (μ.colLen j) (fun i ↦ v (colCellEquiv μ ⟨j, i⟩)) := by
  simp [toExtPower_def, exteriorPower.fromTensorPower_tprod]

/-- `toExtPower` transforms by `Perm.sign σ` under column-preserving place permutations. -/
theorem toExtPower_placePermAction_of_mem_CPP {σ : Perm (Cell μ)} (hσ : σ ∈ CPP μ)
    (x : TensorSpace R μ V) :
    toExtPower R μ V (placePermAction R μ V σ x) = (Perm.sign σ : ℤ) • toExtPower R μ V x := by
  rw [← Int.cast_smul_eq_zsmul R]
  suffices h : (toExtPower R μ V).comp (placePermAction R μ V σ).toLinearMap =
      ((Perm.sign σ : ℤ) : R) • toExtPower R μ V by simpa using LinearMap.congr_fun h x
  refine PiTensorProduct.ext (MultilinearMap.ext fun v ↦ ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.smul_apply, placePermAction_tprod, toExtPower_tprod]
  have hcol : ∀ j : Fin (μ.rowLen 0),
      exteriorPower.ιMulti R (μ.colLen j) (fun i ↦ v (σ (colCellEquiv μ ⟨j, i⟩))) =
        ((Perm.sign (cppEquivPiPerm μ ⟨σ, hσ⟩ j) : ℤ) : R) •
          exteriorPower.ιMulti R (μ.colLen j) (fun i ↦ v (colCellEquiv μ ⟨j, i⟩)) := fun j ↦ by
    rw [show (fun i : Fin (μ.colLen j) ↦ v (σ (colCellEquiv μ ⟨j, i⟩))) =
        (fun i ↦ v (colCellEquiv μ ⟨j, i⟩)) ∘ cppEquivPiPerm μ ⟨σ, hσ⟩ j from
        funext fun i ↦ congrArg v (colCellEquiv_cppEquivPiPerm μ ⟨σ, hσ⟩ j i).symm,
      AlternatingMap.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul R]
  simp_rw [hcol]
  rw [MultilinearMap.map_smul_univ]
  simp only [RingHom.id_apply]
  rw [← Int.cast_prod, prod_sign_cpp ⟨σ, hσ⟩]

/-- A pure tensor with two equal entries in the same column maps to `0` under `toExtPower`. -/
theorem toExtPower_tprod_eq_zero_of_col_eq (v : Cell μ → V) {b₁ b₂ : Cell μ}
    (hne : b₁ ≠ b₂) (hcol : b₁.1.2 = b₂.1.2) (hv : v b₁ = v b₂) :
    toExtPower R μ V (⨂ₜ[R] b, v b) = 0 := by
  rw [toExtPower_tprod]
  obtain ⟨⟨j₁, i₁⟩, rfl⟩ := (colCellEquiv μ).surjective b₁
  obtain ⟨⟨j₂, i₂⟩, rfl⟩ := (colCellEquiv μ).surjective b₂
  rw [colCellEquiv_apply_val, colCellEquiv_apply_val] at hcol
  obtain rfl : j₁ = j₂ := Fin.ext hcol
  exact (PiTensorProduct.tprod R).map_coord_zero j₁
    (AlternatingMap.map_eq_zero_of_eq _ _ hv fun h ↦ hne (by subst h; rfl))

/-- `toExtPower` is surjective. -/
theorem toExtPower_surjective : Function.Surjective (toExtPower R μ V) := by
  rw [toExtPower_def]
  exact (piTensorProduct_map_surjective R
    (fun j : Fin (μ.rowLen 0) ↦ exteriorPower.fromTensorPower R V (μ.colLen j))
    fun j ↦ exteriorPower.fromTensorPower_surjective (R := R) (M := V) (μ.colLen j)).comp
    (colRegroupEquiv R μ V).symm.surjective

/-- Naturality of `toExtPower` with respect to linear maps `f : V →ₗ[R] W`. -/
theorem toExtPower_natural {W : Type*} [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) :
    (toExtPower R μ W).comp (PiTensorProduct.map fun _ : Cell μ ↦ f) =
      (PiTensorProduct.map fun j : Fin (μ.rowLen 0) ↦
        exteriorPower.map (μ.colLen j) f).comp (toExtPower R μ V) :=
  PiTensorProduct.ext (MultilinearMap.ext fun _ ↦ by
    simp [exteriorPower.map_apply_ιMulti, Function.comp_def])

/-- Canonical antisymmetrization map `ExtPowerSpace R μ V →ₗ[R] TensorSpace R μ V`. -/
noncomputable def extToTensor : ExtPowerSpace R μ V →ₗ[R] TensorSpace R μ V :=
  (colRegroupEquiv R μ V).toLinearMap ∘ₗ
    (PiTensorProduct.map fun j : Fin (μ.rowLen 0) ↦ exteriorPower.toTensorPower R V (μ.colLen j))

/-- Definitional equation for `extToTensor`. -/
theorem extToTensor_def : extToTensor R μ V = (colRegroupEquiv R μ V).toLinearMap ∘ₗ
    (PiTensorProduct.map fun j : Fin (μ.rowLen 0) ↦
      exteriorPower.toTensorPower R V (μ.colLen j)) := by rfl

/-- Antisymmetrization of an elementary wedge tensor expands as the signed sum over `CPP μ`. -/
theorem extToTensor_toExtPower_tprod (v : Cell μ → V) :
    extToTensor R μ V (toExtPower R μ V (⨂ₜ[R] b, v b)) =
      ∑ σ : CPP μ, (Perm.sign (σ : Perm (Cell μ)) : ℤ) • (⨂ₜ[R] b, v (σ.1 b)) := by
  simp only [extToTensor_def, toExtPower_tprod, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, exteriorPower.toTensorPower_apply_ιMulti]
  rw [MultilinearMap.map_sum_finset (f := PiTensorProduct.tprod R), map_sum, Fintype.piFinset_univ]
  symm; refine Fintype.sum_equiv (cppEquivPiPerm μ).toEquiv _ _ fun σ ↦ ?_
  rw [show (cppEquivPiPerm μ).toEquiv σ = cppEquivPiPerm μ σ from rfl]
  have hsmul : (⨂ₜ[R] j : Fin (μ.rowLen 0), Perm.sign (cppEquivPiPerm μ σ j) •
      (⨂ₜ[R] i : Fin (μ.colLen j), v (colCellEquiv μ ⟨j, cppEquivPiPerm μ σ j i⟩))) =
      ((Perm.sign (σ : Perm (Cell μ)) : ℤ) : R) • (⨂ₜ[R] j : Fin (μ.rowLen 0),
        ⨂ₜ[R] i : Fin (μ.colLen j), v (colCellEquiv μ ⟨j, cppEquivPiPerm μ σ j i⟩)) := by
    simp_rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R]
    rw [MultilinearMap.map_smul_univ]
    simp only [RingHom.id_apply]
    rw [← Int.cast_prod, prod_sign_cpp σ]
  rw [hsmul, map_smul, colRegroupEquiv_tprod, Int.cast_smul_eq_zsmul R]
  congr 1; congr 1; funext b
  obtain ⟨⟨j, i⟩, rfl⟩ := (colCellEquiv μ).surjective b
  rw [Equiv.symm_apply_apply, colCellEquiv_cppEquivPiPerm]

/-- Naturality of `extToTensor` with respect to linear maps `f : V →ₗ[R] W`. -/
theorem extToTensor_natural {W : Type*} [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) :
    (extToTensor R μ W).comp
        (PiTensorProduct.map fun j : Fin (μ.rowLen 0) ↦ exteriorPower.map (μ.colLen j) f) =
      (PiTensorProduct.map fun _ : Cell μ ↦ f).comp (extToTensor R μ V) := by
  refine (LinearMap.cancel_right (toExtPower_surjective R μ V)).mp ?_
  rw [LinearMap.comp_assoc, ← toExtPower_natural, ← LinearMap.comp_assoc,
    LinearMap.comp_assoc (PiTensorProduct.map _)]
  refine PiTensorProduct.ext (MultilinearMap.ext fun v ↦ ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod,
    extToTensor_toExtPower_tprod, map_sum, map_zsmul]

/-- The polytabloid map `e : ExtPowerSpace R μ V →ₗ[R] SymPowerSpace R μ V`. -/
noncomputable def polytabloidMap : ExtPowerSpace R μ V →ₗ[R] SymPowerSpace R μ V :=
  (toSymPower R μ V).comp (extToTensor R μ V)

/-- Definitional equation for `polytabloidMap`. -/
theorem polytabloidMap_def :
    polytabloidMap R μ V = (toSymPower R μ V).comp (extToTensor R μ V) := by rfl

/-- Formula for `polytabloidMap` on the image of a pure tensor under `toExtPower`. -/
theorem polytabloidMap_toExtPower_tprod (v : Cell μ → V) :
    polytabloidMap R μ V (toExtPower R μ V (⨂ₜ[R] b, v b)) =
      ∑ σ : CPP μ,
        (Perm.sign (σ : Perm (Cell μ)) : ℤ) • toSymPower R μ V (⨂ₜ[R] b, v (σ.1 b)) := by
  rw [polytabloidMap_def, LinearMap.comp_apply, extToTensor_toExtPower_tprod, map_sum]
  simp_rw [map_zsmul]

/-- Naturality of `polytabloidMap` with respect to linear maps `f : V →ₗ[R] W`. -/
theorem polytabloidMap_natural {W : Type*} [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) :
    (polytabloidMap R μ W).comp
        (PiTensorProduct.map fun j : Fin (μ.rowLen 0) ↦ exteriorPower.map (μ.colLen j) f) =
      (PiTensorProduct.map fun i : Fin (μ.colLen 0) ↦
        SymmetricPower.map (ι := Fin (μ.rowLen i)) f).comp (polytabloidMap R μ V) := by
  rw [polytabloidMap_def, polytabloidMap_def, LinearMap.comp_assoc, extToTensor_natural,
    ← LinearMap.comp_assoc, toSymPower_natural, LinearMap.comp_assoc]

/-- The restriction `wedgeMap : LowerSymPowerSpace R μ V →ₗ[R] ExtPowerSpace R μ V`. -/
noncomputable def wedgeMap : LowerSymPowerSpace R μ V →ₗ[R] ExtPowerSpace R μ V :=
  (toExtPower R μ V).domRestrict (LowerSymPowerSpace R μ V)

/-- Definitional equation for `wedgeMap`. -/
theorem wedgeMap_def :
    wedgeMap R μ V = (toExtPower R μ V).domRestrict (LowerSymPowerSpace R μ V) := by rfl

/-- Evaluation of `wedgeMap`. -/
@[simp] theorem wedgeMap_apply (x : LowerSymPowerSpace R μ V) :
    wedgeMap R μ V x = toExtPower R μ V x.1 := by rfl

end CanonicalMaps

section IntertwiningMaps

variable {R : Type} [CommRing R] {G V : Type*} [Group G] [AddCommGroup V] [Module R V]
  (ρ : Representation R G V) (μ : YoungDiagram)

/-- `toSymPower` as a `G`-representation intertwining map. -/
noncomputable def toSymPowerIntertwining :
    (tensorSpaceRep ρ μ).IntertwiningMap (symPowerRep ρ μ) where
  toLinearMap := toSymPower R μ V
  isIntertwining' g := by rw [tensorSpaceRep_apply, symPowerRep_apply]; exact toSymPower_natural ..

/-- Underlying linear map of `toSymPowerIntertwining`. -/
@[simp] theorem toSymPowerIntertwining_toLinearMap :
    (toSymPowerIntertwining ρ μ).toLinearMap = toSymPower R μ V := by rfl

/-- Evaluation of `toSymPowerIntertwining`. -/
@[simp] theorem toSymPowerIntertwining_apply (x : TensorSpace R μ V) :
    toSymPowerIntertwining ρ μ x = toSymPower R μ V x := by rfl

/-- `toExtPower` as a `G`-representation intertwining map. -/
noncomputable def toExtPowerIntertwining :
    (tensorSpaceRep ρ μ).IntertwiningMap (extPowerRep ρ μ) where
  toLinearMap := toExtPower R μ V
  isIntertwining' g := by rw [tensorSpaceRep_apply, extPowerRep_apply]; exact toExtPower_natural ..

/-- Underlying linear map of `toExtPowerIntertwining`. -/
@[simp] theorem toExtPowerIntertwining_toLinearMap :
    (toExtPowerIntertwining ρ μ).toLinearMap = toExtPower R μ V := by rfl

/-- Evaluation of `toExtPowerIntertwining`. -/
@[simp] theorem toExtPowerIntertwining_apply (x : TensorSpace R μ V) :
    toExtPowerIntertwining ρ μ x = toExtPower R μ V x := by rfl

/-- `extToTensor` as a `G`-representation intertwining map. -/
noncomputable def extToTensorIntertwining :
    (extPowerRep ρ μ).IntertwiningMap (tensorSpaceRep ρ μ) where
  toLinearMap := extToTensor R μ V
  isIntertwining' g := by rw [extPowerRep_apply, tensorSpaceRep_apply]; exact extToTensor_natural ..

/-- Underlying linear map of `extToTensorIntertwining`. -/
@[simp] theorem extToTensorIntertwining_toLinearMap :
    (extToTensorIntertwining ρ μ).toLinearMap = extToTensor R μ V := by rfl

/-- Evaluation of `extToTensorIntertwining`. -/
@[simp] theorem extToTensorIntertwining_apply (x : ExtPowerSpace R μ V) :
    extToTensorIntertwining ρ μ x = extToTensor R μ V x := by rfl

/-- `polytabloidMap` as a `G`-representation intertwining map. -/
noncomputable def polytabloidMapIntertwining :
    (extPowerRep ρ μ).IntertwiningMap (symPowerRep ρ μ) where
  toLinearMap := polytabloidMap R μ V
  isIntertwining' g := by rw [extPowerRep_apply, symPowerRep_apply]; exact polytabloidMap_natural ..

/-- Underlying linear map of `polytabloidMapIntertwining`. -/
@[simp] theorem polytabloidMapIntertwining_toLinearMap :
    (polytabloidMapIntertwining ρ μ).toLinearMap = polytabloidMap R μ V := by rfl

/-- Evaluation of `polytabloidMapIntertwining`. -/
@[simp] theorem polytabloidMapIntertwining_apply (x : ExtPowerSpace R μ V) :
    polytabloidMapIntertwining ρ μ x = polytabloidMap R μ V x := by rfl

/-- `wedgeMap` as a `G`-representation intertwining map. -/
noncomputable def wedgeMapIntertwining :
    (lowerSymPowerSubrep ρ μ).toRepresentation.IntertwiningMap (extPowerRep ρ μ) where
  toLinearMap := wedgeMap R μ V
  isIntertwining' g := LinearMap.ext fun x ↦ by
    change toExtPower R μ V (tensorSpaceRep ρ μ g x.1) = extPowerRep ρ μ g (toExtPower R μ V x.1)
    exact LinearMap.congr_fun ((toExtPowerIntertwining ρ μ).isIntertwining' g) x.1

/-- Underlying linear map of `wedgeMapIntertwining`. -/
@[simp] theorem wedgeMapIntertwining_toLinearMap :
    (wedgeMapIntertwining ρ μ).toLinearMap = wedgeMap R μ V := by rfl

/-- Evaluation of `wedgeMapIntertwining`. -/
@[simp] theorem wedgeMapIntertwining_apply (x : LowerSymPowerSpace R μ V) :
    wedgeMapIntertwining ρ μ x = toExtPower R μ V x.1 := by rfl

end IntertwiningMaps

/-! ### Generic orbit-sum basis machinery -/

section OrbitSumHelpers

variable {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V] [Module R V]

private def tupleStab {α : Type} (f : α → ι) : Subgroup (Perm α) where
  carrier := { σ | f ∘ σ = f }
  mul_mem' {σ τ} hσ hτ := funext fun k ↦ (congrFun hσ (τ k)).trans (congrFun hτ k)
  one_mem' := rfl
  inv_mem' {σ} hσ := funext fun k ↦ by simpa [Function.comp_apply] using (congrFun hσ (σ⁻¹ k)).symm

private theorem piTensor_repr_reindex {α : Type} [Finite α] (b : Module.Basis ι R V)
    (σ : Perm α) (x : ⨂[R] (_ : α), V) (q : α → ι) :
    (Basis.piTensorProduct (fun _ : α ↦ b)).repr
        (PiTensorProduct.reindex R (fun _ : α ↦ V) σ⁻¹ x) (q ∘ σ) =
      (Basis.piTensorProduct (fun _ : α ↦ b)).repr x q := by
  classical
  set B := Basis.piTensorProduct (fun _ : α ↦ b)
  conv_lhs => rw [basis_eq_sum_support B x]
  rw [map_sum, map_sum, finsupp_sum_apply]
  have hterm : ∀ w ∈ (B.repr x).support,
      B.repr (PiTensorProduct.reindex R (fun _ : α ↦ V) σ⁻¹ (B.repr x w • B w)) (q ∘ σ) =
        if w = q then B.repr x w else 0 := fun w _ ↦ by
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.piTensorProduct_apply,
      PiTensorProduct.reindex_tprod]
    change B.repr x w * B.repr (⨂ₜ[R] a, b (w (σ a))) (q ∘ σ) = _
    rw [show (⨂ₜ[R] a, b (w (σ a))) = B (w ∘ σ) from (Basis.piTensorProduct_apply _ (w ∘ σ)).symm,
      Module.Basis.repr_self, Finsupp.single_apply]
    have hinj : w ∘ σ = q ∘ σ ↔ w = q :=
      ⟨fun h ↦ funext fun k ↦ by simpa using congrFun h (σ⁻¹ k), fun h ↦ h ▸ rfl⟩
    simp only [hinj, mul_boole]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ q]
  by_cases hq : q ∈ (B.repr x).support
  · simp only [hq, ↓reduceIte]
  · simp only [hq, ↓reduceIte, Finsupp.notMem_support_iff.mp hq]

private theorem orbitSum_repr_of_orbit {α : Type} [Finite α] (b : Module.Basis ι R V)
    {H : Subgroup (Perm α)} {f q : α → ι} {T : Finset (Perm α)}
    (hT : IsRightTransversalIn (tupleStab f ⊓ H) H (T : Set _)) (horb : ∃ σ ∈ H, f ∘ σ = q) :
    (Basis.piTensorProduct (fun _ : α ↦ b)).repr (∑ τ ∈ T, ⨂ₜ[R] a, b (f (τ a))) q = 1 := by
  classical
  rw [map_sum, finsupp_sum_apply]
  have hterm : ∀ τ ∈ T, (Basis.piTensorProduct (fun _ : α ↦ b)).repr
      (⨂ₜ[R] a, b (f (τ a))) q = if f ∘ τ = q then 1 else 0 := fun τ _ ↦ by
    rw [show (⨂ₜ[R] a, b (f (τ a))) = Basis.piTensorProduct (fun _ : α ↦ b) (f ∘ τ) from
      (Basis.piTensorProduct_apply _ (f ∘ τ)).symm, Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm]
  obtain ⟨σ, hσ, rfl⟩ := horb; obtain ⟨τ₀, ⟨hτ₀, hmem⟩, huniq⟩ := hT.existsUnique hσ
  have hact : f ∘ τ₀ = f ∘ σ := funext fun k ↦ by
    simpa [Perm.mul_apply] using (congrFun hmem.1 (τ₀ k)).symm
  rw [Finset.sum_eq_single τ₀]
  · simp [hact]
  · intro τ hτ hne
    refine ite_eq_right_iff.mpr fun heq ↦ absurd (huniq τ ⟨Finset.mem_coe.mpr hτ, ?_⟩) hne
    exact ⟨funext fun k ↦ by simpa [Perm.mul_apply] using (congrFun heq (τ⁻¹ k)).symm,
      H.mul_mem hσ (H.inv_mem (hT.subset (Finset.mem_coe.mpr hτ)))⟩
  · exact fun hnot ↦ absurd (Finset.mem_coe.mp hτ₀) hnot

private theorem orbitSum_repr_of_not_orbit {α : Type} [Finite α] (b : Module.Basis ι R V)
    {H : Subgroup (Perm α)} {f q : α → ι} {T : Finset (Perm α)}
    (hT : IsRightTransversalIn (tupleStab f ⊓ H) H (T : Set _)) (horb : ¬ ∃ σ ∈ H, f ∘ σ = q) :
    (Basis.piTensorProduct (fun _ : α ↦ b)).repr (∑ τ ∈ T, ⨂ₜ[R] a, b (f (τ a))) q = 0 := by
  classical
  rw [map_sum, finsupp_sum_apply]
  refine Finset.sum_eq_zero fun τ hτ ↦ ?_
  rw [show (⨂ₜ[R] a, b (f (τ a))) = Basis.piTensorProduct (fun _ : α ↦ b) (f ∘ τ) from
    (Basis.piTensorProduct_apply _ (f ∘ τ)).symm, Module.Basis.repr_self, Finsupp.single_apply]
  exact ite_eq_right_iff.mpr fun heq ↦ absurd ⟨τ, hT.subset (Finset.mem_coe.mpr hτ), heq⟩ horb

private theorem orbitSum_reindex_inv {α : Type} (b : Module.Basis ι R V)
    {H : Subgroup (Perm α)} {f : α → ι} {T : Finset (Perm α)}
    (hT : IsRightTransversalIn (tupleStab f ⊓ H) H (T : Set _)) {σ : Perm α} (hσ : σ ∈ H) :
    PiTensorProduct.reindex R (fun _ : α ↦ V) σ⁻¹ (∑ τ ∈ T, ⨂ₜ[R] a, b (f (τ a))) =
      ∑ τ ∈ T, ⨂ₜ[R] a, b (f (τ a)) := by
  classical
  rw [map_sum]
  have hterm : ∀ τ ∈ T, PiTensorProduct.reindex R (fun _ : α ↦ V) σ⁻¹ (⨂ₜ[R] a, b (f (τ a))) =
      ⨂ₜ[R] a, b (f ((τ * σ) a)) := fun _ _ ↦ by rw [PiTensorProduct.reindex_tprod]; rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_image (f := fun τ ↦ ⨂ₜ[R] a, b (f (τ a)))
    (g := (· * σ)) (fun _ _ _ _ h ↦ mul_right_cancel h)]
  exact sum_rightTransversal_eq_of_left_inv (isRightTransversalIn_image_mul_right hT hσ) hT
    fun _ hmem x _ ↦ by congr 1; funext a; exact congrArg b (congrFun hmem.1 (x a))

private theorem invSubmodule_basis_data {α : Type} [Finite α] (b : Module.Basis ι R V)
    {H : Subgroup (Perm α)} {K : Type*} (M : Submodule R (⨂[R] (_ : α), V))
    (hM : ∀ x, x ∈ M ↔ ∀ σ ∈ H, PiTensorProduct.reindex R (fun _ : α ↦ V) σ⁻¹ x = x)
    (proj : (α → ι) → K) (rep : K → (α → ι)) (v : K → M)
    (hpr : ∀ k, proj (rep k) = k) (horb : ∀ f g, proj f = proj g ↔ ∃ σ ∈ H, f ∘ σ = g)
    (hrepr_eq : ∀ k q, proj q = k →
      (Basis.piTensorProduct (fun _ : α ↦ b)).repr (v k : ⨂[R] (_ : α), V) q = 1)
    (hrepr_ne : ∀ k q, proj q ≠ k →
      (Basis.piTensorProduct (fun _ : α ↦ b)).repr (v k : ⨂[R] (_ : α), V) q = 0) :
    LinearIndependent R v ∧ ⊤ ≤ Submodule.span R (Set.range v) := by
  classical
  set B := Basis.piTensorProduct (fun _ : α ↦ b)
  refine ⟨?_, ?_⟩
  · rw [linearIndependent_iff']; intro S c hc k₀ hk₀
    have h0 : B.repr ((∑ k ∈ S, c k • v k : M) : ⨂[R] (_ : α), V) (rep k₀) = 0 := by
      rw [hc, Submodule.coe_zero, map_zero, Finsupp.zero_apply]
    rw [Submodule.coe_sum, map_sum, finsupp_sum_apply] at h0
    have hterm : ∀ k ∈ S, B.repr ((c k • v k : M) : ⨂[R] (_ : α), V) (rep k₀) =
        if k = k₀ then c k else 0 := fun k _ ↦ by
      rw [Submodule.coe_smul_of_tower, map_smul, Finsupp.smul_apply, smul_eq_mul]
      by_cases hk : k = k₀
      · subst hk; simp only [↓reduceIte, hrepr_eq k (rep k) (hpr k), mul_one]
      · simp only [hk, ↓reduceIte, hrepr_ne k (rep k₀) (by rw [hpr]; exact Ne.symm hk), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S k₀] at h0
    simpa only [hk₀, ↓reduceIte] using h0
  · intro x _; set c := B.repr x.1
    have hinv : ∀ {p q : α → ι}, proj p = proj q → c p = c q := fun {p q} hpq ↦ by
      obtain ⟨σ, hσ, rfl⟩ := (horb p q).mp hpq
      have h := piTensor_repr_reindex b σ x.1 p; rw [(hM x.1).mp x.2 σ hσ] at h; exact h.symm
    let S : Finset K := c.support.image proj
    suffices hsum : x = ∑ k ∈ S, c (rep k) • v k by
      rw [hsum]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    apply Subtype.ext; apply B.repr.injective; ext q
    rw [Submodule.coe_sum, map_sum, finsupp_sum_apply]
    have hterm : ∀ k ∈ S, B.repr ((c (rep k) • v k : M) : ⨂[R] (_ : α), V) q =
        if k = proj q then c (rep k) else 0 := fun k _ ↦ by
      rw [Submodule.coe_smul_of_tower, map_smul, Finsupp.smul_apply, smul_eq_mul]
      by_cases hk : k = proj q
      · subst hk; simp only [↓reduceIte, hrepr_eq (proj q) q rfl, mul_one]
      · simp only [hk, ↓reduceIte, hrepr_ne k q (Ne.symm hk), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S (proj q)]
    by_cases hmem : proj q ∈ S
    · simp only [hmem, ↓reduceIte]; exact hinv (hpr (proj q)).symm
    · simp only [hmem, ↓reduceIte]
      exact Finsupp.notMem_support_iff.mp fun hq ↦ hmem (Finset.mem_image_of_mem proj hq)

end OrbitSumHelpers

/-! ### Tabular elements and induced bases -/

section TabularBases

variable {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V] [Module R V]
  (b : Module.Basis ι R V)

/-- The pure basis tensor `⨂ₜ c, b (t c)` associated with a tableau `t`. -/
noncomputable def tableauTensor {μ : YoungDiagram} (t : Tableau μ ι) : TensorSpace R μ V :=
  ⨂ₜ[R] c, b (t c)

/-- Definitional equation for `tableauTensor`. -/
theorem tableauTensor_def {μ : YoungDiagram} (t : Tableau μ ι) :
    tableauTensor b t = ⨂ₜ[R] c, b (t c) := by rfl

/-- Right place permutation action on a tableau tensor. -/
@[simp] theorem placePermAction_tableauTensor {μ : YoungDiagram} (σ : Perm (Cell μ))
    (t : Tableau μ ι) :
    placePermAction R μ V σ (tableauTensor b t) = tableauTensor b (placeAct t σ) := by
  rw [tableauTensor_def, tableauTensor_def, placePermAction_tprod]
  congr 1; funext c; rw [placeAct_apply]

/-- The induced `R`-basis of `TensorSpace R μ V` indexed by tableaux `Tableau μ ι`. -/
noncomputable def tableauTensorBasis (μ : YoungDiagram) :
    Module.Basis (Tableau μ ι) R (TensorSpace R μ V) :=
  Basis.piTensorProduct (fun _ : Cell μ ↦ b)

/-- Evaluation of `tableauTensorBasis` on a tableau. -/
@[simp] theorem tableauTensorBasis_apply (μ : YoungDiagram) (t : Tableau μ ι) :
    tableauTensorBasis b μ t = tableauTensor b t := Basis.piTensorProduct_apply _ t

/-- The row tabloid `{t}` in `SymPowerSpace R μ V` associated with a tableau `t`. -/
noncomputable def rowTabloid {μ : YoungDiagram} (t : Tableau μ ι) : SymPowerSpace R μ V :=
  toSymPower R μ V (tableauTensor b t)

/-- Definitional equation for `rowTabloid`. -/
theorem rowTabloid_def {μ : YoungDiagram} (t : Tableau μ ι) :
    rowTabloid b t = toSymPower R μ V (tableauTensor b t) := by rfl

/-- Row tabloids are invariant under row-preserving place permutations. -/
theorem rowTabloid_placeAct_of_mem_RPP {μ : YoungDiagram} (t : Tableau μ ι)
    {σ : Perm (Cell μ)} (hσ : σ ∈ RPP μ) : rowTabloid b (placeAct t σ) = rowTabloid b t := by
  rw [rowTabloid_def, ← placePermAction_tableauTensor,
    toSymPower_placePermAction_of_mem_RPP R μ V hσ, ← rowTabloid_def]

/-- Row-equivalent tableaux yield the same row tabloid. -/
theorem rowTabloid_eq_of_rowEquiv {μ : YoungDiagram} {t u : Tableau μ ι} (h : RowEquiv t u) :
    rowTabloid b t = rowTabloid b u := by
  obtain ⟨σ, hσ, rfl⟩ := rowEquiv_iff_exists_RPP.mp h
  exact (rowTabloid_placeAct_of_mem_RPP b t hσ).symm

/-- The induced `R`-basis of `SymPowerSpace R μ V` indexed by `RSSYT μ ι`. -/
noncomputable def rowTabloidBasis [LinearOrder ι] (μ : YoungDiagram) :
    Module.Basis (RSSYT μ ι) R (SymPowerSpace R μ V) :=
  (Basis.piTensorProduct (fun i : Fin (μ.colLen 0) ↦ b.symmetricPower (μ.rowLen i))).reindex
    rssytEquivPiSym.symm

/-- Evaluation of `rowTabloidBasis` on a row semistandard tableau. -/
@[simp] theorem rowTabloidBasis_apply [LinearOrder ι] (μ : YoungDiagram) (t : RSSYT μ ι) :
    rowTabloidBasis b μ t = rowTabloid b t.1 := by
  simp only [rowTabloidBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    Basis.piTensorProduct_apply, Module.Basis.symmetricPower_apply, rssytEquivPiSym_apply,
    SymmetricPower.tprodOfSym_ofFn, rowTabloid_def, tableauTensor_def, toSymPower_tprod]

/-- Every row tabloid equals the basis element indexed by its row-sorted representative. -/
theorem rowTabloid_eq_rowTabloidBasis_rowSort [LinearOrder ι] {μ : YoungDiagram} (t : Tableau μ ι) :
    rowTabloid b t = rowTabloidBasis b μ (rowSort t) := by
  rw [rowTabloidBasis_apply]; exact rowTabloid_eq_of_rowEquiv b (rowEquiv_rowSort t)

/-- The row symmetrisation tensor `rsym(t)` in `TensorSpace R μ V`. -/
noncomputable def rsymTensor {μ : YoungDiagram} (t : Tableau μ ι) : TensorSpace R μ V :=
  ∑ τ ∈ (isRightTransversalIn_finset (rstab t) (RPP μ)).choose, tableauTensor b (placeAct t τ)

/-- `rsymTensor b t` equals the orbit sum over any finite right transversal of `rstab t` in
`RPP μ`. -/
theorem rsymTensor_eq_sum_rightTransversal {μ : YoungDiagram} (t : Tableau μ ι)
    {T : Finset (Perm (Cell μ))} (hT : IsRightTransversalIn (rstab t) (RPP μ) (T : Set _)) :
    rsymTensor b t = ∑ τ ∈ T, tableauTensor b (placeAct t τ) :=
  sum_rightTransversal_eq_of_left_inv (isRightTransversalIn_finset (rstab t) (RPP μ)).choose_spec
    hT fun _ hσ _ _ ↦ by rw [← placeAct_mul, (mem_rstab.mp hσ).1]

private theorem rstab_eq_tupleStab_inf {μ : YoungDiagram} (t : Tableau μ ι) :
    rstab t = tupleStab t ⊓ RPP μ :=
  Subgroup.ext fun _ ↦ by rw [mem_rstab_iff, Subgroup.mem_inf, mem_stabTableau, placeAct_def]; rfl

/-- `rsymTensor b t` lies in `LowerSymPowerSpace R μ V`. -/
theorem rsymTensor_mem_lowerSymPowerSpace {μ : YoungDiagram} (t : Tableau μ ι) :
    rsymTensor b t ∈ LowerSymPowerSpace R μ V := fun σ hσ ↦ by
  obtain ⟨T, hT⟩ := isRightTransversalIn_finset (rstab t) (RPP μ)
  rw [rsymTensor_eq_sum_rightTransversal b t hT, placePermAction_def]
  simp_rw [tableauTensor_def, placeAct_apply]
  exact orbitSum_reindex_inv b (rstab_eq_tupleStab_inf t ▸ hT) hσ

/-- On a tableau row-equivalent to `t`, the coordinate of `rsymTensor b t` in
`tableauTensorBasis b μ` is `1`. -/
theorem tableauTensorBasis_repr_rsymTensor_of_rowEquiv {μ : YoungDiagram} {t u : Tableau μ ι}
    (hrow : RowEquiv t u) : (tableauTensorBasis b μ).repr (rsymTensor b t) u = 1 := by
  obtain ⟨T, hT⟩ := isRightTransversalIn_finset (rstab t) (RPP μ)
  rw [rsymTensor_eq_sum_rightTransversal b t hT]; simp_rw [tableauTensor_def, placeAct_apply]
  obtain ⟨σ, hσ, hact⟩ := rowEquiv_iff_exists_RPP.mp hrow
  exact orbitSum_repr_of_orbit b (rstab_eq_tupleStab_inf t ▸ hT)
    ⟨σ, hσ, funext fun c ↦ by simpa [placeAct_apply] using congrFun hact c⟩

/-- On a tableau not row-equivalent to `t`, the coordinate of `rsymTensor b t` in
`tableauTensorBasis b μ` is `0`. -/
theorem tableauTensorBasis_repr_rsymTensor_of_not_rowEquiv {μ : YoungDiagram} {t u : Tableau μ ι}
    (hrow : ¬ RowEquiv t u) : (tableauTensorBasis b μ).repr (rsymTensor b t) u = 0 := by
  obtain ⟨T, hT⟩ := isRightTransversalIn_finset (rstab t) (RPP μ)
  rw [rsymTensor_eq_sum_rightTransversal b t hT]; simp_rw [tableauTensor_def, placeAct_apply]
  exact orbitSum_repr_of_not_orbit b (rstab_eq_tupleStab_inf t ▸ hT) fun ⟨σ, hσ, hact⟩ ↦
    hrow (rowEquiv_iff_exists_RPP.mpr ⟨σ, hσ, by rw [placeAct_def]; exact hact⟩)

/-- Row-equivalent tableaux yield the same row symmetrisation tensor. -/
theorem rsymTensor_eq_of_rowEquiv {μ : YoungDiagram} {t u : Tableau μ ι} (h : RowEquiv t u) :
    rsymTensor b t = rsymTensor b u := by
  apply (tableauTensorBasis b μ).repr.injective; ext w
  by_cases hw : RowEquiv t w
  · rw [tableauTensorBasis_repr_rsymTensor_of_rowEquiv b hw,
      tableauTensorBasis_repr_rsymTensor_of_rowEquiv b (rowEquiv_trans (rowEquiv_symm h) hw)]
  · rw [tableauTensorBasis_repr_rsymTensor_of_not_rowEquiv b hw,
      tableauTensorBasis_repr_rsymTensor_of_not_rowEquiv b fun huw ↦ hw (rowEquiv_trans h huw)]

/-- `rsymTensor` is invariant under row-preserving place permutations. -/
theorem rsymTensor_placeAct_of_mem_RPP {μ : YoungDiagram} (t : Tableau μ ι)
    {σ : Perm (Cell μ)} (hσ : σ ∈ RPP μ) : rsymTensor b (placeAct t σ) = rsymTensor b t :=
  rsymTensor_eq_of_rowEquiv b (rowEquiv_symm (rowEquiv_iff_exists_RPP.mpr ⟨σ, hσ, rfl⟩))

/-- The row symmetrisation `rsym(t)` as an element of `LowerSymPowerSpace R μ V`. -/
noncomputable def rsym {μ : YoungDiagram} (t : Tableau μ ι) : LowerSymPowerSpace R μ V :=
  ⟨rsymTensor b t, rsymTensor_mem_lowerSymPowerSpace b t⟩

/-- Coercion of `rsym b t` to `TensorSpace R μ V`. -/
@[simp] theorem coe_rsym {μ : YoungDiagram} (t : Tableau μ ι) :
    (rsym b t : TensorSpace R μ V) = rsymTensor b t := by rfl

/-- `rsym` is invariant under row-preserving place permutations. -/
theorem rsym_placeAct_of_mem_RPP {μ : YoungDiagram} (t : Tableau μ ι)
    {σ : Perm (Cell μ)} (hσ : σ ∈ RPP μ) : rsym b (placeAct t σ) = rsym b t :=
  Subtype.ext (rsymTensor_placeAct_of_mem_RPP b t hσ)

/-- Row-equivalent tableaux yield the same element `rsym`. -/
theorem rsym_eq_of_rowEquiv {μ : YoungDiagram} {t u : Tableau μ ι} (h : RowEquiv t u) :
    rsym b t = rsym b u := Subtype.ext (rsymTensor_eq_of_rowEquiv b h)

private theorem rsym_basis_data [LinearOrder ι] (μ : YoungDiagram) :
    LinearIndependent R (fun t : RSSYT μ ι ↦ rsym b t.1) ∧
      ⊤ ≤ Submodule.span R (Set.range fun t : RSSYT μ ι ↦ rsym b t.1) :=
  invSubmodule_basis_data b (LowerSymPowerSpace R μ V) (fun _ ↦ mem_lowerSymPowerSpace)
    rowSort Subtype.val (fun t ↦ rsym b t.1)
    (fun t ↦ Subtype.ext (rowSort_eq_of_isRowSemistandard t.2))
    (fun t u ↦ ⟨fun h ↦ by
        obtain ⟨σ, hσ, hact⟩ := rowEquiv_iff_exists_RPP.mp
          (rowEquiv_trans (rowEquiv_rowSort t) (h ▸ rowEquiv_symm (rowEquiv_rowSort u)))
        exact ⟨σ, hσ, funext fun c ↦ by simpa [placeAct_apply] using congrFun hact c⟩,
      fun ⟨σ, hσ, h⟩ ↦ by
        have h' : placeAct t σ = u := by rw [placeAct_def]; exact h
        exact h' ▸ (rowSort_placeAct_of_mem_RPP t hσ).symm⟩)
    (fun t u h ↦ tableauTensorBasis_repr_rsymTensor_of_rowEquiv b
      (h ▸ rowEquiv_symm (rowEquiv_rowSort u)))
    (fun t u h ↦ tableauTensorBasis_repr_rsymTensor_of_not_rowEquiv b fun hrow ↦
      h (Subtype.ext (eq_of_rowEquiv_of_isRowSemistandard (rowSort u).2 t.2
        (rowEquiv_trans (rowEquiv_symm (rowEquiv_rowSort u)) (rowEquiv_symm hrow)))))

/-- The induced `R`-basis of `LowerSymPowerSpace R μ V` indexed by `RSSYT μ ι`. -/
noncomputable def rsymBasis [LinearOrder ι] (μ : YoungDiagram) :
    Module.Basis (RSSYT μ ι) R (LowerSymPowerSpace R μ V) :=
  Module.Basis.mk (rsym_basis_data b μ).1 (rsym_basis_data b μ).2

/-- Evaluation of `rsymBasis` on a row semistandard tableau. -/
@[simp] theorem rsymBasis_apply [LinearOrder ι] (μ : YoungDiagram) (t : RSSYT μ ι) :
    rsymBasis b μ t = rsym b t.1 :=
  Module.Basis.mk_apply (rsym_basis_data b μ).1 (rsym_basis_data b μ).2 t

/-- Every row symmetrisation equals the basis element indexed by its row-sorted representative. -/
theorem rsym_eq_rsymBasis_rowSort [LinearOrder ι] {μ : YoungDiagram} (t : Tableau μ ι) :
    rsym b t = rsymBasis b μ (rowSort t) := by
  rw [rsymBasis_apply]; exact rsym_eq_of_rowEquiv b (rowEquiv_rowSort t)

/-- The alternating column tabloid `[t]` in `ExtPowerSpace R μ V`. -/
noncomputable def colTabloid {μ : YoungDiagram} (t : Tableau μ ι) : ExtPowerSpace R μ V :=
  toExtPower R μ V (tableauTensor b t)

/-- Definitional equation for `colTabloid`. -/
theorem colTabloid_def {μ : YoungDiagram} (t : Tableau μ ι) :
    colTabloid b t = toExtPower R μ V (tableauTensor b t) := by rfl

/-- Column tabloids transform by `Perm.sign σ` under column-preserving place permutations. -/
theorem colTabloid_placeAct_of_mem_CPP {μ : YoungDiagram} (t : Tableau μ ι)
    {σ : Perm (Cell μ)} (hσ : σ ∈ CPP μ) :
    colTabloid b (placeAct t σ) = (Perm.sign σ : ℤ) • colTabloid b t := by
  rw [colTabloid_def, ← placePermAction_tableauTensor,
    toExtPower_placePermAction_of_mem_CPP R μ V hσ, ← colTabloid_def]

/-- A tableau with repeated entries in a column has zero column tabloid. -/
theorem colTabloid_eq_zero_of_col_eq {μ : YoungDiagram} (t : Tableau μ ι)
    {c₁ c₂ : Cell μ} (hne : c₁ ≠ c₂) (hcol : c₁.1.2 = c₂.1.2) (ht : t c₁ = t c₂) :
    colTabloid b t = 0 :=
  toExtPower_tprod_eq_zero_of_col_eq R μ V (fun c ↦ b (t c)) hne hcol (congrArg b ht)

/-- A tableau without distinct column entries has zero column tabloid. -/
theorem colTabloid_eq_zero_of_not_hasDistinctCols {μ : YoungDiagram} (t : Tableau μ ι)
    (h : ¬ HasDistinctCols t) : colTabloid b t = 0 := by
  rw [hasDistinctCols_iff] at h; push Not at h
  obtain ⟨c₁, c₂, hcol, ht, hne⟩ := h
  exact colTabloid_eq_zero_of_col_eq b t hne hcol ht

/-- A column tabloid with distinct columns equals `sign (colSortPerm t h)` times the column
tabloid of its column-sorted representative. -/
theorem colTabloid_eq_sign_smul_colSort [LinearOrder ι] {μ : YoungDiagram} (t : Tableau μ ι)
    (h : HasDistinctCols t) :
    colTabloid b t = (Perm.sign (colSortPerm t h).1 : ℤ) • colTabloid b (colSort t h).1 := by
  rw [colSort_eq_placeAct_colSortPerm t h, colTabloid_placeAct_of_mem_CPP b t (colSortPerm t h).2,
    ← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R, smul_smul]
  rcases Int.units_eq_one_or (Perm.sign (colSortPerm t h).1) with h1 | h1 <;> simp [h1]

/-- The induced `R`-basis of `ExtPowerSpace R μ V` indexed by `CSYT μ ι`. -/
noncomputable def colTabloidBasis [LinearOrder ι] (μ : YoungDiagram) :
    Module.Basis (CSYT μ ι) R (ExtPowerSpace R μ V) :=
  (Basis.piTensorProduct (fun j : Fin (μ.rowLen 0) ↦ b.exteriorPower (μ.colLen j))).reindex
    csytEquivPiPowersetCard.symm

/-- Evaluation of `colTabloidBasis` on a column standard tableau. -/
@[simp] theorem colTabloidBasis_apply [LinearOrder ι] (μ : YoungDiagram) (t : CSYT μ ι) :
    colTabloidBasis b μ t = colTabloid b t.1 := by
  simp only [colTabloidBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    Basis.piTensorProduct_apply, exteriorPower.basis_apply, colTabloid_def, tableauTensor_def,
    toExtPower_tprod]
  congr 1; funext j
  change exteriorPower.ιMulti R (μ.colLen j)
      (b ∘ Set.powersetCard.ofFinEmbEquiv.symm (csytEquivPiPowersetCard t j)) = _
  congr 1; funext i
  rw [Function.comp_apply, ← csytEquivPiPowersetCard_symm_apply, Equiv.symm_apply_apply]

end TabularBases

/-! ### Orbit-sum and tensor-product characterizations of lower symmetric powers -/

section LowerSymCorrespondence

private noncomputable def finOrbitTensor {R : Type} [CommRing R] {V ι : Type*}
    [AddCommGroup V] [Module R V] (b : Module.Basis ι R V) {r : ℕ} (f : Fin r → ι) : ⨂[R]^r V :=
  ∑ σ ∈ (isRightTransversalIn_finset (tupleStab f) ⊤).choose, ⨂ₜ[R] k, b (f (σ k))

private theorem finOrbitTensor_eq_sum {R : Type} [CommRing R] {V ι : Type*}
    [AddCommGroup V] [Module R V] (b : Module.Basis ι R V) {r : ℕ} (f : Fin r → ι)
    {T : Finset (Perm (Fin r))} (hT : IsRightTransversalIn (tupleStab f) ⊤ (T : Set _)) :
    finOrbitTensor b f = ∑ σ ∈ T, ⨂ₜ[R] k, b (f (σ k)) :=
  sum_rightTransversal_eq_of_left_inv (isRightTransversalIn_finset (tupleStab f) ⊤).choose_spec hT
    fun _ hσ x _ ↦ by congr 1; funext k; exact congrArg b (congrFun hσ (x k))

private theorem finOrbitTensor_mem_lowerSymPower {R : Type} [CommRing R] {V ι : Type*}
    [AddCommGroup V] [Module R V] (b : Module.Basis ι R V) {r : ℕ} (f : Fin r → ι) :
    finOrbitTensor b f ∈ lowerSymPower R r V := fun τ ↦ by
  obtain ⟨T, hT⟩ := isRightTransversalIn_finset (tupleStab f) ⊤
  rw [finOrbitTensor_eq_sum b f hT]
  exact orbitSum_reindex_inv b (H := ⊤) (by simpa only [inf_top_eq] using hT) (Subgroup.mem_top τ)

private noncomputable def lowerSymPowerBasis {R : Type} [CommRing R] {V ι : Type*}
    [AddCommGroup V] [Module R V] (b : Module.Basis ι R V) (r : ℕ) :
    Module.Basis (Sym ι r) R (lowerSymPower R r V) :=
  let rep : Sym ι r → (Fin r → ι) := fun s ↦ (Sym.ofFn_surjective s).choose
  let v : Sym ι r → lowerSymPower R r V := fun s ↦
    ⟨finOrbitTensor b (rep s), finOrbitTensor_mem_lowerSymPower b (rep s)⟩
  have hdata := invSubmodule_basis_data b (H := ⊤) (lowerSymPower R r V)
    (fun _ ↦ ⟨fun hx σ _ ↦ mem_lowerSymPower.mp hx σ,
      fun hx ↦ mem_lowerSymPower.mpr fun σ ↦ hx σ (Subgroup.mem_top σ)⟩)
    Sym.ofFn rep v (fun s ↦ (Sym.ofFn_surjective s).choose_spec)
    (fun _ _ ↦ by simp [Sym.ofFn_eq_ofFn_iff])
    (fun s q hq ↦ by
      obtain ⟨T, hT⟩ := isRightTransversalIn_finset (tupleStab (rep s)) ⊤
      change (Basis.piTensorProduct (fun _ : Fin r ↦ b)).repr (finOrbitTensor b (rep s)) q = 1
      rw [finOrbitTensor_eq_sum b (rep s) hT]
      obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp ((Sym.ofFn_surjective s).choose_spec.trans hq.symm)
      exact orbitSum_repr_of_orbit b (H := ⊤) (by simpa only [inf_top_eq] using hT)
        ⟨σ, Subgroup.mem_top σ, hσ⟩)
    (fun s q hq ↦ by
      obtain ⟨T, hT⟩ := isRightTransversalIn_finset (tupleStab (rep s)) ⊤
      change (Basis.piTensorProduct (fun _ : Fin r ↦ b)).repr (finOrbitTensor b (rep s)) q = 0
      rw [finOrbitTensor_eq_sum b (rep s) hT]
      exact orbitSum_repr_of_not_orbit b (H := ⊤) (by simpa only [inf_top_eq] using hT)
        fun ⟨σ, _, hσ⟩ ↦ hq (by rw [← hσ, Sym.ofFn_comp_perm, (Sym.ofFn_surjective s).choose_spec]))
  Module.Basis.mk hdata.1 hdata.2

private theorem lowerSymPowerBasis_repr_apply {R : Type} [CommRing R] {V ι : Type*}
    [AddCommGroup V] [Module R V] (b : Module.Basis ι R V) (r : ℕ) (s : Sym ι r)
    (q : Fin r → ι) [Decidable (s = Sym.ofFn q)] :
    (Basis.piTensorProduct (fun _ : Fin r ↦ b)).repr
        ((lowerSymPowerBasis b r s : lowerSymPower R r V) : ⨂[R]^r V) q =
      if s = Sym.ofFn q then 1 else 0 := by
  have hval : ((lowerSymPowerBasis b r s : lowerSymPower R r V) : ⨂[R]^r V) =
      finOrbitTensor b (Sym.ofFn_surjective s).choose := by simp [lowerSymPowerBasis]
  obtain ⟨T, hT⟩ := isRightTransversalIn_finset (tupleStab (Sym.ofFn_surjective s).choose) ⊤
  rw [hval, finOrbitTensor_eq_sum b _ hT]
  by_cases hsq : s = Sym.ofFn q
  · simp only [hsq, ↓reduceIte]
    obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp ((Sym.ofFn_surjective s).choose_spec.trans hsq)
    exact orbitSum_repr_of_orbit b (H := ⊤) (by simpa only [inf_top_eq] using hT)
      ⟨σ, Subgroup.mem_top σ, hσ⟩
  · simp only [hsq, ↓reduceIte]
    exact orbitSum_repr_of_not_orbit b (H := ⊤) (by simpa only [inf_top_eq] using hT)
      fun ⟨σ, _, hσ⟩ ↦ hsq (by rw [← hσ, Sym.ofFn_comp_perm, (Sym.ofFn_surjective s).choose_spec])

/-- Characterization of `lowerSymPower R r V` as the `R`-span of orbit sums of pure tensors
over right transversals of their place-permutation stabilizers. -/
theorem lowerSymPower_eq_span_orbitSum (R : Type) [CommRing R] (r : ℕ) (V : Type*)
    [AddCommGroup V] [Module R V] [Module.Free R V] :
    lowerSymPower R r V =
      Submodule.span R { y | ∃ (v : Fin r → V) (T : Finset (Perm (Fin r))),
        IsRightTransversalIn (tensorPowerStab R r V (⨂ₜ[R] k, v k)) ⊤ (T : Set _) ∧
        y = ∑ σ ∈ T, PiTensorProduct.reindex R (fun _ : Fin r ↦ V) σ⁻¹ (⨂ₜ[R] k, v k) } := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton (⨂[R]^r V) := Module.subsingleton R _; exact Subsingleton.elim _ _
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · obtain ⟨ι, b⟩ := Module.Free.exists_basis R V; intro x hx
    let B := lowerSymPowerBasis b r
    have hcoe := congrArg Subtype.val (basis_eq_sum_support B (⟨x, hx⟩ : lowerSymPower R r V))
    dsimp only at hcoe; rw [Submodule.coe_sum] at hcoe; rw [hcoe]
    refine Submodule.sum_mem _ fun s _ ↦ ?_
    rw [Submodule.coe_smul_of_tower]; refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    let f := (Sym.ofFn_surjective s).choose
    have hstab : tensorPowerStab R r V (⨂ₜ[R] k, b (f k)) = tupleStab f := Subgroup.ext fun σ ↦ by
      rw [mem_tensorPowerStab, PiTensorProduct.reindex_tprod]
      change (⨂ₜ[R] k, b (f (σ k))) = (⨂ₜ[R] k, b (f k)) ↔ f ∘ σ = f
      rw [show (⨂ₜ[R] k, b (f (σ k))) = Basis.piTensorProduct (fun _ : Fin r ↦ b) (f ∘ σ) from
            (Basis.piTensorProduct_apply _ (f ∘ σ)).symm,
          show (⨂ₜ[R] k, b (f k)) = Basis.piTensorProduct (fun _ : Fin r ↦ b) f from
            (Basis.piTensorProduct_apply _ f).symm]
      exact (Basis.piTensorProduct (fun _ : Fin r ↦ b)).injective.eq_iff
    obtain ⟨T, hT⟩ := isRightTransversalIn_finset (tupleStab f) ⊤
    refine ⟨fun k ↦ b (f k), T, hstab.symm ▸ hT, ?_⟩
    rw [show ((B s : lowerSymPower R r V) : ⨂[R]^r V) = finOrbitTensor b f by
      simp [B, lowerSymPowerBasis, f], finOrbitTensor_eq_sum b f hT]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [PiTensorProduct.reindex_tprod]; rfl
  · rintro _ ⟨v, T, hT, rfl⟩ τ; rw [map_sum]
    have hinv : ∀ σ ∈ tensorPowerStab R r V (⨂ₜ[R] k, v k), ∀ g ∈ (⊤ : Subgroup _),
        PiTensorProduct.reindex R (fun _ : Fin r ↦ V) (σ * g)⁻¹ (⨂ₜ[R] k, v k) =
          PiTensorProduct.reindex R (fun _ : Fin r ↦ V) g⁻¹ (⨂ₜ[R] k, v k) := fun σ hσ g _ ↦ by
      rw [← perm_inv_trans_inv, ← PiTensorProduct.reindex_reindex (s := fun _ ↦ V) σ⁻¹ g⁻¹,
        mem_tensorPowerStab.mp hσ]
    rw [show (∑ σ ∈ T, PiTensorProduct.reindex R (fun _ : Fin r ↦ V) τ⁻¹
        (PiTensorProduct.reindex R (fun _ : Fin r ↦ V) σ⁻¹ (⨂ₜ[R] k, v k))) =
        ∑ σ' ∈ T.image (· * τ),
          PiTensorProduct.reindex R (fun _ : Fin r ↦ V) σ'⁻¹ (⨂ₜ[R] k, v k) by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ mul_right_cancel h)]
      exact Finset.sum_congr rfl fun σ _ ↦ by
        rw [PiTensorProduct.reindex_reindex (R := R) (s := fun _ : Fin r ↦ V) σ⁻¹ τ⁻¹,
          perm_inv_trans_inv]]
    exact sum_rightTransversal_eq_of_left_inv
      (isRightTransversalIn_image_mul_right hT (Subgroup.mem_top τ)) hT hinv

private theorem tableauTensorBasis_repr_rowRegroupEquiv {R : Type} [CommRing R] {V ι : Type*}
    [AddCommGroup V] [Module R V] (b : Module.Basis ι R V) (μ : YoungDiagram)
    (y : (i : Fin (μ.colLen 0)) → ⨂[R]^(μ.rowLen i) V) (u : Tableau μ ι) :
    (tableauTensorBasis b μ).repr (rowRegroupEquiv R μ V (⨂ₜ[R] i, y i)) u =
      ∏ i : Fin (μ.colLen 0),
        (Basis.piTensorProduct (fun _ : Fin (μ.rowLen i) ↦ b)).repr (y i)
          (fun j ↦ u (rowCellEquiv μ ⟨i, j⟩)) := by
  classical
  let B_nest := Basis.piTensorProduct fun i : Fin (μ.colLen 0) ↦
    Basis.piTensorProduct (fun _ : Fin (μ.rowLen i) ↦ b)
  let e : ((i : Fin (μ.colLen 0)) → Fin (μ.rowLen i) → ι) ≃ Tableau μ ι :=
    { toFun := fun g c ↦ g ((rowCellEquiv μ).symm c).1 ((rowCellEquiv μ).symm c).2
      invFun := fun t i j ↦ t (rowCellEquiv μ ⟨i, j⟩)
      left_inv := fun g ↦ funext fun i ↦ funext fun j ↦ by dsimp only; rw [Equiv.symm_apply_apply]
      right_inv := fun t ↦ funext fun c ↦ by simp }
  have hmap : ((tableauTensorBasis b μ).coord u).comp (rowRegroupEquiv R μ V).toLinearMap =
      B_nest.coord (e.symm u) := B_nest.ext fun g ↦ by
    change (tableauTensorBasis b μ).repr (rowRegroupEquiv R μ V (B_nest g)) u =
      B_nest.repr (B_nest g) (e.symm u)
    rw [show rowRegroupEquiv R μ V (B_nest g) = tableauTensorBasis b μ (e g) by
      simp [B_nest, Basis.piTensorProduct_apply, tableauTensor_def, e],
      Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    simp only [Equiv.eq_symm_apply]
  have hz := LinearMap.congr_fun hmap (⨂ₜ[R] i, y i)
  change (tableauTensorBasis b μ).repr (rowRegroupEquiv R μ V (⨂ₜ[R] i, y i)) u =
    B_nest.repr (⨂ₜ[R] i, y i) (e.symm u) at hz
  rw [hz, Basis.piTensorProduct_repr_tprod_apply]; rfl

variable (R : Type) [CommRing R] (μ : YoungDiagram) (V : Type*) [AddCommGroup V] [Module R V]

/-- The canonical map from `⨂_i lowerSymPower R (μ.rowLen i) V` into `TensorSpace R μ V`. -/
noncomputable def piTensorLowerSymToTensor :
    (⨂[R] (i : Fin (μ.colLen 0)), lowerSymPower R (μ.rowLen i) V) →ₗ[R] TensorSpace R μ V :=
  (rowRegroupEquiv R μ V).toLinearMap.comp
    (PiTensorProduct.map fun i : Fin (μ.colLen 0) ↦ (lowerSymPower R (μ.rowLen i) V).subtype)

/-- Definitional equation for `piTensorLowerSymToTensor`. -/
theorem piTensorLowerSymToTensor_def : piTensorLowerSymToTensor R μ V =
    (rowRegroupEquiv R μ V).toLinearMap.comp
      (PiTensorProduct.map fun i : Fin (μ.colLen 0) ↦
        (lowerSymPower R (μ.rowLen i) V).subtype) := by rfl

/-- Evaluation of `piTensorLowerSymToTensor` on a pure tensor. -/
@[simp] theorem piTensorLowerSymToTensor_tprod
    (x : (i : Fin (μ.colLen 0)) → lowerSymPower R (μ.rowLen i) V) :
    piTensorLowerSymToTensor R μ V (⨂ₜ[R] i, x i) =
      rowRegroupEquiv R μ V (⨂ₜ[R] i : Fin (μ.colLen 0), (x i : ⨂[R]^(μ.rowLen i) V)) := by
  simp [piTensorLowerSymToTensor_def]

private theorem piTensorLowerSymToTensor_eq_subtype_comp_equiv [Module.Free R V] :
    ∃ e : (⨂[R] (i : Fin (μ.colLen 0)), lowerSymPower R (μ.rowLen i) V) ≃ₗ[R]
        LowerSymPowerSpace R μ V,
      piTensorLowerSymToTensor R μ V = (LowerSymPowerSpace R μ V).subtype.comp e.toLinearMap := by
  classical
  obtain ⟨ι, b⟩ := Module.Free.exists_basis R V
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let B_row : Module.Basis (RSSYT μ ι) R
      (⨂[R] (i : Fin (μ.colLen 0)), lowerSymPower R (μ.rowLen i) V) :=
    (Basis.piTensorProduct fun i : Fin (μ.colLen 0) ↦ lowerSymPowerBasis b (μ.rowLen i)).reindex
      rssytEquivPiSym.symm
  refine ⟨B_row.equiv (rsymBasis b μ) (Equiv.refl _), B_row.ext fun t ↦ ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply,
    Submodule.subtype_apply, rsymBasis_apply, coe_rsym]
  apply (tableauTensorBasis b μ).repr.injective; ext u
  rw [show B_row t = ⨂ₜ[R] i : Fin (μ.colLen 0),
      lowerSymPowerBasis b (μ.rowLen i) (rssytEquivPiSym t i) by
    simp [B_row, Basis.piTensorProduct_apply], piTensorLowerSymToTensor_tprod,
    tableauTensorBasis_repr_rowRegroupEquiv]
  simp_rw [lowerSymPowerBasis_repr_apply, rssytEquivPiSym_apply]
  by_cases hrow : RowEquiv t.1 u
  · rw [tableauTensorBasis_repr_rsymTensor_of_rowEquiv b hrow]
    obtain ⟨σ, hσ, rfl⟩ := rowEquiv_iff_exists_RPP.mp hrow
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [show (fun j : Fin (μ.rowLen i) ↦ placeAct t.1 σ (rowCellEquiv μ ⟨i, j⟩)) =
      (fun j ↦ t.1 (rowCellEquiv μ ⟨i, j⟩)) ∘ rppEquivPiPerm μ ⟨σ, hσ⟩ i from
      funext fun j ↦ by simp, Sym.ofFn_comp_perm]; simp
  · rw [tableauTensorBasis_repr_rsymTensor_of_not_rowEquiv b hrow]
    have hne : ∃ i : Fin (μ.colLen 0),
        (Sym.ofFn fun j : Fin (μ.rowLen i) ↦ t.1 (rowCellEquiv μ ⟨i, j⟩)) ≠
          Sym.ofFn fun j : Fin (μ.rowLen i) ↦ u (rowCellEquiv μ ⟨i, j⟩) := by
      by_contra hall; push Not at hall
      choose g hg using fun i ↦ Sym.ofFn_eq_ofFn_iff.mp (hall i)
      exact hrow (rowEquiv_iff_exists_RPP.mpr
        ⟨((rppEquivPiPerm μ).symm g).1, ((rppEquivPiPerm μ).symm g).2, funext fun c ↦ by
          obtain ⟨⟨i, j⟩, rfl⟩ := (rowCellEquiv μ).surjective c
          simpa [placeAct_apply] using congrFun (hg i) j⟩)
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- For a free `R`-module `V`, `piTensorLowerSymToTensor R μ V` is injective. -/
theorem piTensorLowerSymToTensor_injective [Module.Free R V] :
    Function.Injective (piTensorLowerSymToTensor R μ V) := by
  obtain ⟨e, he⟩ := piTensorLowerSymToTensor_eq_subtype_comp_equiv R μ V
  rw [he]; exact Subtype.val_injective.comp e.injective

/-- For a free `R`-module `V`, `LowerSymPowerSpace R μ V` is the range of
`piTensorLowerSymToTensor R μ V`. -/
theorem lowerSymPowerSpace_eq_range_piTensorProduct [Module.Free R V] :
    LowerSymPowerSpace R μ V = LinearMap.range (piTensorLowerSymToTensor R μ V) := by
  obtain ⟨e, he⟩ := piTensorLowerSymToTensor_eq_subtype_comp_equiv R μ V
  rw [he, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e), Submodule.range_subtype]

/-- Canonical `R`-linear equivalence
`LowerSymPowerSpace R μ V ≃ₗ[R] ⨂_i lowerSymPower R (μ.rowLen i) V` for a free `R`-module `V`. -/
noncomputable def lowerSymPowerSpaceEquivPiTensor [Module.Free R V] :
    LowerSymPowerSpace R μ V ≃ₗ[R]
      ⨂[R] (i : Fin (μ.colLen 0)), lowerSymPower R (μ.rowLen i) V :=
  ((LinearEquiv.ofInjective (piTensorLowerSymToTensor R μ V)
      (piTensorLowerSymToTensor_injective R μ V)).trans
    (LinearEquiv.ofEq _ _ (lowerSymPowerSpace_eq_range_piTensorProduct R μ V).symm)).symm

/-- Coercion of `(lowerSymPowerSpaceEquivPiTensor R μ V).symm z` to `TensorSpace R μ V`. -/
@[simp] theorem lowerSymPowerSpaceEquivPiTensor_symm_coe [Module.Free R V]
    (z : ⨂[R] (i : Fin (μ.colLen 0)), lowerSymPower R (μ.rowLen i) V) :
    ((lowerSymPowerSpaceEquivPiTensor R μ V).symm z : TensorSpace R μ V) =
      piTensorLowerSymToTensor R μ V z := by rfl

/-- Characterization of `lowerSymPowerSpaceEquivPiTensor R μ V x = z`. -/
theorem lowerSymPowerSpaceEquivPiTensor_apply_eq_iff [Module.Free R V]
    (x : LowerSymPowerSpace R μ V)
    (z : ⨂[R] (i : Fin (μ.colLen 0)), lowerSymPower R (μ.rowLen i) V) :
    lowerSymPowerSpaceEquivPiTensor R μ V x = z ↔ piTensorLowerSymToTensor R μ V z = x.1 := by
  constructor
  · intro h; rw [← lowerSymPowerSpaceEquivPiTensor_symm_coe, ← h]
    exact congrArg Subtype.val ((lowerSymPowerSpaceEquivPiTensor R μ V).symm_apply_apply x)
  · intro h; rw [← show (lowerSymPowerSpaceEquivPiTensor R μ V).symm z = x from Subtype.ext h,
      LinearEquiv.apply_symm_apply]

end LowerSymCorrespondence

/-! ### Canonical `G`-equivariant exterior power duality isomorphism `ψ` -/

section ExteriorDuality

variable (R : Type) [CommRing R] (μ : YoungDiagram) (V : Type*) [AddCommGroup V] [Module R V]

/-- Canonical pairing map `ExtPowerSpace R μ V →ₗ[R] Dual R (ExtPowerSpace R μ (Dual R V))`. -/
noncomputable def extPowerDualPairing :
    ExtPowerSpace R μ V →ₗ[R] Module.Dual R (ExtPowerSpace R μ (Module.Dual R V)) :=
  PiTensorProduct.dualDistrib.comp
    (PiTensorProduct.map fun j : Fin (μ.rowLen 0) ↦
      (exteriorPower.pairingDual R (Module.Dual R V) (μ.colLen j)).comp
        (exteriorPower.map (μ.colLen j) (Module.Dual.eval R V)))

/-- Definitional equation for `extPowerDualPairing`. -/
theorem extPowerDualPairing_def : extPowerDualPairing R μ V =
    PiTensorProduct.dualDistrib.comp
      (PiTensorProduct.map fun j : Fin (μ.rowLen 0) ↦
        (exteriorPower.pairingDual R (Module.Dual R V) (μ.colLen j)).comp
          (exteriorPower.map (μ.colLen j) (Module.Dual.eval R V))) := by rfl

/-- Evaluation of `extPowerDualPairing` on pure tensors of elementary wedges as a product of
column determinants. -/
theorem extPowerDualPairing_tprod_tprod
    (v : (j : Fin (μ.rowLen 0)) → Fin (μ.colLen j) → V)
    (f : (j : Fin (μ.rowLen 0)) → Fin (μ.colLen j) → Module.Dual R V) :
    extPowerDualPairing R μ V
      (⨂ₜ[R] j : Fin (μ.rowLen 0), exteriorPower.ιMulti R (μ.colLen j) (v j))
      (⨂ₜ[R] j : Fin (μ.rowLen 0), exteriorPower.ιMulti R (μ.colLen j) (f j)) =
      ∏ j : Fin (μ.rowLen 0),
        Matrix.det (Matrix.of fun (a b : Fin (μ.colLen j)) ↦ f j a (v j b)) := by
  simp only [extPowerDualPairing_def, LinearMap.comp_apply, PiTensorProduct.map_tprod,
    PiTensorProduct.dualDistrib_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.pairingDual_ιMulti_ιMulti, Function.comp_apply, Module.Dual.eval_apply]

/-- On column standard tabloids for a finite basis `b` and its dual basis `b.dualBasis`,
`extPowerDualPairing` gives the Kronecker delta. -/
theorem extPowerDualPairing_colTabloid_colTabloid {ι : Type*} [Finite ι] [LinearOrder ι]
    (b : Module.Basis ι R V) (s u : CSYT μ ι) :
    extPowerDualPairing R μ V (colTabloid b s.1) (colTabloid b.dualBasis u.1) =
      if s = u then 1 else 0 := by
  simp only [colTabloid_def, tableauTensor_def, toExtPower_tprod, extPowerDualPairing_tprod_tprod]
  have hcolSM : ∀ (w : CSYT μ ι) (j : Fin (μ.rowLen 0)),
      StrictMono fun i : Fin (μ.colLen j) ↦ w.1 (colCellEquiv μ ⟨j, i⟩) := fun w j i₁ i₂ hlt ↦
    isColStandard_iff.mp w.2 (colCellEquiv μ ⟨j, i₁⟩) (colCellEquiv μ ⟨j, i₂⟩)
      (by simp) (by simpa using hlt)
  by_cases hsu : s = u
  · subst hsu; simp only [↓reduceIte]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [show Matrix.of (fun (a k : Fin (μ.colLen j)) ↦
        b.dualBasis (s.1 (colCellEquiv μ ⟨j, a⟩)) (b (s.1 (colCellEquiv μ ⟨j, k⟩)))) = 1 by
      ext a k; simp only [Matrix.of_apply, Module.Basis.dualBasis_apply_self, Matrix.one_apply,
        (hcolSM s j).injective.eq_iff, eq_comm], Matrix.det_one]
  · simp only [hsu, ↓reduceIte]
    have hne : ∃ j : Fin (μ.rowLen 0),
        (fun i : Fin (μ.colLen j) ↦ s.1 (colCellEquiv μ ⟨j, i⟩)) ≠
          fun i ↦ u.1 (colCellEquiv μ ⟨j, i⟩) := by
      by_contra hall; push Not at hall
      exact hsu (Subtype.ext (funext fun c ↦ by
        obtain ⟨⟨j, i⟩, rfl⟩ := (colCellEquiv μ).surjective c; exact congrFun (hall j) i))
    obtain ⟨j₀, hj₀⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [Matrix.det_apply]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
    suffices hprod : (∏ i : Fin (μ.colLen j₀),
        Matrix.of (fun (a k : Fin (μ.colLen j₀)) ↦
          b.dualBasis (u.1 (colCellEquiv μ ⟨j₀, a⟩))
            (b (s.1 (colCellEquiv μ ⟨j₀, k⟩)))) (σ i) i) = 0 by rw [hprod, smul_zero]
    by_contra hnz
    have hall : ∀ i : Fin (μ.colLen j₀),
        s.1 (colCellEquiv μ ⟨j₀, i⟩) = u.1 (colCellEquiv μ ⟨j₀, σ i⟩) := fun i ↦ by
      by_contra hne_i
      exact hnz (Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [Matrix.of_apply, Module.Basis.dualBasis_apply_self]; simp [hne_i]))
    have hσ_sm : StrictMono σ := fun i₁ i₂ hlt ↦
      (hcolSM u j₀).lt_iff_lt.mp (by rw [← hall i₁, ← hall i₂]; exact hcolSM s j₀ hlt)
    have hσ_symm : Monotone σ.symm := fun i₁ i₂ hle ↦ by
      by_contra hlt; push Not at hlt
      exact absurd (hσ_sm hlt) (not_lt_of_ge (by simpa using hle))
    have hσ_eq : σ = 1 := Equiv.ext fun i ↦
      congrArg (fun e : Fin (μ.colLen j₀) ≃o Fin (μ.colLen j₀) ↦ e i)
        (Subsingleton.elim (σ.toOrderIso hσ_sm.monotone hσ_symm) (OrderIso.refl _))
    exact hj₀ (funext fun i ↦ by simpa [hσ_eq] using hall i)

/-- For a finite free `R`-module `V`, `extPowerDualPairing R μ V` is bijective. -/
theorem extPowerDualPairing_bijective [Module.Free R V] [Module.Finite R V] :
    Function.Bijective (extPowerDualPairing R μ V) := by
  have : Module.IsReflexive R V := Module.IsReflexive.of_finite_of_free R V
  have hcol : ∀ j : Fin (μ.rowLen 0),
      Function.Bijective ((exteriorPower.pairingDual R (Module.Dual R V) (μ.colLen j)).comp
        (exteriorPower.map (μ.colLen j) (Module.Dual.eval R V))) := fun j ↦ by
    change Function.Bijective (⇑(exteriorPower.pairingDual R (Module.Dual R V) (μ.colLen j)) ∘
      ⇑(exteriorPower.map (μ.colLen j) (Module.Dual.eval R V)))
    exact (exteriorPower.bijective_pairingDual (n := μ.colLen j) R (Module.Dual R V)).comp
      (exteriorPower.map_bijective (Module.bijective_dual_eval R V))
  let e := PiTensorProduct.congr (fun j : Fin (μ.rowLen 0) ↦ LinearEquiv.ofBijective _ (hcol j))
  rw [extPowerDualPairing_def, show (PiTensorProduct.map fun j : Fin (μ.rowLen 0) ↦
      (exteriorPower.pairingDual R (Module.Dual R V) (μ.colLen j)).comp
        (exteriorPower.map (μ.colLen j) (Module.Dual.eval R V))) = e.toLinearMap from
      PiTensorProduct.ext (MultilinearMap.ext fun _ ↦ by simp [e, PiTensorProduct.congr_tprod])]
  exact (PiTensorProduct.dualDistribEquiv (R := R)
    (M := fun j : Fin (μ.rowLen 0) ↦ ⋀[R]^(μ.colLen j) (Module.Dual R V))).bijective.comp
    e.bijective

end ExteriorDuality

section ExteriorDualityRep

variable {R : Type} [CommRing R] {G V : Type*} [Group G] [AddCommGroup V] [Module R V]
  (ρ : Representation R G V) (μ : YoungDiagram)

/-- `extPowerDualPairing` as a `G`-representation intertwining map. -/
noncomputable def extPowerDualPairingIntertwining :
    (extPowerRep ρ μ).IntertwiningMap (extPowerRep ρ.dual μ).dual where
  toLinearMap := extPowerDualPairing R μ V
  isIntertwining' g := by
    refine (LinearMap.cancel_right (toExtPower_surjective R μ V)).mp ?_
    refine PiTensorProduct.ext (MultilinearMap.ext fun v ↦ LinearMap.ext fun y ↦ ?_)
    obtain ⟨z, rfl⟩ := toExtPower_surjective R μ (Module.Dual R V) y
    have hcomp :
        (extPowerDualPairing R μ V (extPowerRep ρ μ g (toExtPower R μ V (⨂ₜ[R] b, v b)))).comp
          (toExtPower R μ (Module.Dual R V)) =
        ((extPowerRep ρ.dual μ).dual g
          (extPowerDualPairing R μ V (toExtPower R μ V (⨂ₜ[R] b, v b)))).comp
          (toExtPower R μ (Module.Dual R V)) :=
      PiTensorProduct.ext (MultilinearMap.ext fun f ↦ by
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, toExtPower_tprod,
          extPowerRep_apply_tprod_ιMulti, Representation.dual_apply, Module.Dual.transpose_apply,
          extPowerDualPairing_tprod_tprod]
        congr 1; funext j; congr 1; ext a b; simp [Module.Dual.transpose_apply])
    exact LinearMap.congr_fun hcomp z

/-- Underlying linear map of `extPowerDualPairingIntertwining`. -/
@[simp] theorem extPowerDualPairingIntertwining_toLinearMap :
    (extPowerDualPairingIntertwining ρ μ).toLinearMap = extPowerDualPairing R μ V := by rfl

/-- Evaluation of `extPowerDualPairingIntertwining`. -/
@[simp] theorem extPowerDualPairingIntertwining_apply (x : ExtPowerSpace R μ V) :
    extPowerDualPairingIntertwining ρ μ x = extPowerDualPairing R μ V x := by rfl

/-- The canonical `G`-equivariant exterior power duality isomorphism
`ψ : (⋀^{μ'} V*)^* ≃ ⋀^{μ'} V` for a finite free `R`-module `V`. -/
noncomputable def extPowerDualEquiv [Module.Free R V] [Module.Finite R V] :
    (extPowerRep ρ.dual μ).dual.Equiv (extPowerRep ρ μ) :=
  ((extPowerDualPairingIntertwining ρ μ).ofBijective (extPowerDualPairing_bijective R μ V)).symm

/-- Inverse evaluation of `extPowerDualEquiv` recovers `extPowerDualPairing`. -/
@[simp] theorem extPowerDualEquiv_symm_apply [Module.Free R V] [Module.Finite R V]
    (x : ExtPowerSpace R μ V) : (extPowerDualEquiv ρ μ).symm x = extPowerDualPairing R μ V x := by
  rfl

/-- Characterization of `extPowerDualEquiv ρ μ θ = x`. -/
theorem extPowerDualEquiv_apply_eq_iff [Module.Free R V] [Module.Finite R V]
    (θ : Module.Dual R (ExtPowerSpace R μ (Module.Dual R V))) (x : ExtPowerSpace R μ V) :
    extPowerDualEquiv ρ μ θ = x ↔ extPowerDualPairing R μ V x = θ := by
  constructor
  · intro h; rw [← extPowerDualEquiv_symm_apply ρ μ x, ← h]
    exact (extPowerDualEquiv ρ μ).symm_apply_apply θ
  · intro h; rw [← extPowerDualEquiv_symm_apply ρ μ x] at h; rw [← h]
    exact (extPowerDualEquiv ρ μ).apply_symm_apply x

/-- `extPowerDualEquiv` sends the dual basis element of `colTabloid b.dualBasis s.1` to
`colTabloid b s.1`. -/
theorem extPowerDualEquiv_dualBasis_colTabloid {ι : Type*} [Module.Free R V] [Module.Finite R V]
    [Finite ι] [LinearOrder ι] (b : Module.Basis ι R V) (s : CSYT μ ι) :
    extPowerDualEquiv ρ μ ((colTabloidBasis b.dualBasis μ).dualBasis s) = colTabloid b s.1 := by
  rw [extPowerDualEquiv_apply_eq_iff]
  refine (colTabloidBasis b.dualBasis μ).ext fun u ↦ ?_
  rw [Module.Basis.dualBasis_apply_self, colTabloidBasis_apply,
    extPowerDualPairing_colTabloid_colTabloid]
  simp [eq_comm]

end ExteriorDualityRep

end Papers.arxiv_2508_14788
