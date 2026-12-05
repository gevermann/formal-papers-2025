module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Cunguang Cheng, Shiyuan Liu,
   Rencai Lü, Kaiming Zhao, Yueqiang Zhao, "Simple smooth modules over the Lie algebras of
   polynomial vector fields", arXiv:2506.18262, https://arxiv.org/abs/2506.18262, DOI:
   https://doi.org/10.1112/jlms.70543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18262.Defs

import Mathlib.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Submodule.Atom

/-!
# Equivalence Between Smooth Polynomial Witt Modules and Continuous Formal Witt Modules

This module formalizes Section 2 of `arXiv:2506.18262`
(`smooth-module-over-Witt-algebra-1-23.tex`, L220–259) under
standard Lean axioms, establishing the equivalence between smooth modules over the polynomial
Witt Lie algebra `W_σ(R)` and continuous modules over the formal Witt Lie algebra `𝒲_σ(R)` for
finite variable sets `σ`, together with intended-domain non-vacuity and sharpness witnesses on
`Fin 2` over `ℚ`:

* Restriction `FormalWittToPoly R σ V` along `MvPolynomial.derivationToMvPowerSeries R σ` sends
  every continuous `𝒲_σ(R)`-module to a smooth `W_σ(R)`-module, induces an order isomorphism on
  `LieSubmodule` lattices (`lieSubmoduleOrderIso_formalWittToPoly`), and preserves irreducibility
  (`isIrreducible_formalWittToPoly`).
* Completion extension `PolyWittToFormal R σ V` via finite truncation of homogeneous components
  `MvPowerSeries.derivationHomogPart R σ k` equips every smooth `W_σ(R)`-module with a continuous
  `𝒲_σ(R)`-action extending the polynomial action
  (`PolyWittToFormal.lie_derivationToMvPowerSeries`), induces an order isomorphism on
  `LieSubmodule` lattices (`lieSubmoduleOrderIso_polyWittToFormal`), and preserves irreducibility
  (`isIrreducible_polyWittToFormal`).
* Mutual inverse Lie module equivalences (`formalWittToPolyPolyWittToFormalEquiv` and
  `polyWittToFormalFormalWittToPolyEquiv`) and uniqueness of the continuous `𝒲_σ(R)`-extension
  (`continuousFormalWittAction_eq_of_eq_on_poly`,
  `existsUnique_continuousFormalWittModule_extending`).
* Positive and negative witnesses on nontrivial carriers (`smoothWitt_nontrivial_witnesses`).

## Main declarations

* `Papers.arxiv_2506_18262.FormalWittToPoly`,
  `Papers.arxiv_2506_18262.isSmoothWittModule_formalWittToPoly`,
  `Papers.arxiv_2506_18262.lieSubmoduleOrderIso_formalWittToPoly`,
  `Papers.arxiv_2506_18262.isIrreducible_formalWittToPoly`
* `Papers.arxiv_2506_18262.PolyWittToFormal`,
  `Papers.arxiv_2506_18262.isContinuousFormalWittModule_polyWittToFormal`,
  `Papers.arxiv_2506_18262.lieSubmoduleOrderIso_polyWittToFormal`,
  `Papers.arxiv_2506_18262.isIrreducible_polyWittToFormal`
* `Papers.arxiv_2506_18262.formalWittToPolyPolyWittToFormalEquiv`,
  `Papers.arxiv_2506_18262.polyWittToFormalFormalWittToPolyEquiv`,
  `Papers.arxiv_2506_18262.continuousFormalWittAction_eq_of_eq_on_poly`,
  `Papers.arxiv_2506_18262.existsUnique_continuousFormalWittModule_extending`
* `Papers.arxiv_2506_18262.smoothWitt_nontrivial_witnesses`

## Source correspondence

In `smooth-module-over-Witt-algebra-1-23.tex` (`arXiv:2506.18262`):
* Section 2, Theorem (`\label{g_0-induce-module-height-geq2}`, L220–259), part (a):
  `FormalWittToPoly`, `isSmoothWittModule_formalWittToPoly`,
  `lieSubmoduleOrderIso_formalWittToPoly`, `isIrreducible_formalWittToPoly`.
* Section 2, Theorem (`\label{g_0-induce-module-height-geq2}`, L220–259), part (b) and
  `\eqref{2.2}`: `PolyWittToFormal`, `PolyWittToFormal.lie_eq_sum`,
  `PolyWittToFormal.lie_derivationToMvPowerSeries`,
  `isContinuousFormalWittModule_polyWittToFormal`,
  `lieSubmoduleOrderIso_polyWittToFormal`, `isIrreducible_polyWittToFormal`,
  `formalWittToPolyPolyWittToFormalEquiv`, `polyWittToFormalFormalWittToPolyEquiv`,
  `continuousFormalWittAction_eq_of_eq_on_poly`,
  `existsUnique_continuousFormalWittModule_extending`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_18262

open MvPolynomial

/-! ## Restriction from formal `𝒲_σ(R)`-modules to polynomial `W_σ(R)`-modules -/

section FormalWittToPoly

/-- Nominal wrapper equipping a module `V` over the formal Witt Lie algebra `𝒲_σ(R)` with the
restricted action of the polynomial Witt Lie algebra `W_σ(R)` along
`MvPolynomial.derivationToMvPowerSeries R σ`. -/
structure FormalWittToPoly (R : Type*) (σ : Type*) (V : Type*) where
  /-- View a vector `v : V` as an element of `FormalWittToPoly R σ V`. -/
  toPoly ::
  /-- Extract the underlying vector of `FormalWittToPoly R σ V`. -/
  ofPoly : V

namespace FormalWittToPoly

variable (R : Type*) (σ : Type*) (V : Type*)

/-- The underlying type equivalence `FormalWittToPoly R σ V ≃ V`. -/
protected def equiv : FormalWittToPoly R σ V ≃ V where
  toFun := ofPoly
  invFun := toPoly
  left_inv _ := rfl
  right_inv _ := rfl

/-- `FormalWittToPoly R σ V` is nontrivial whenever `V` is nontrivial. -/
instance instNontrivial [Nontrivial V] : Nontrivial (FormalWittToPoly R σ V) :=
  (FormalWittToPoly.equiv R σ V).nontrivial

/-- The additive commutative group structure on `FormalWittToPoly R σ V` transported from `V`. -/
instance instAddCommGroup [AddCommGroup V] : AddCommGroup (FormalWittToPoly R σ V) :=
  (FormalWittToPoly.equiv R σ V).addCommGroup

/-- The additive equivalence `FormalWittToPoly R σ V ≃+ V`. -/
protected def addEquiv [AddCommGroup V] : FormalWittToPoly R σ V ≃+ V where
  __ := FormalWittToPoly.equiv R σ V
  map_add' _ _ := rfl

/-- The `R`-module structure on `FormalWittToPoly R σ V` transported from `V`. -/
instance instModule [CommRing R] [AddCommGroup V] [Module R V] :
    Module R (FormalWittToPoly R σ V) :=
  (FormalWittToPoly.addEquiv R σ V).module R

/-- The underlying `R`-linear equivalence `FormalWittToPoly R σ V ≃ₗ[R] V`. -/
protected def linearEquiv [CommRing R] [AddCommGroup V] [Module R V] :
    FormalWittToPoly R σ V ≃ₗ[R] V where
  __ := FormalWittToPoly.addEquiv R σ V
  map_smul' _ _ := rfl

variable {R σ V}

/-- `FormalWittToPoly.ofPoly` is injective. -/
theorem ofPoly_injective : Function.Injective (ofPoly : FormalWittToPoly R σ V → V) :=
  (FormalWittToPoly.equiv R σ V).injective

@[simp]
theorem ofPoly_toPoly (v : V) : ofPoly (toPoly v : FormalWittToPoly R σ V) = v := by rfl

@[simp]
theorem toPoly_ofPoly (x : FormalWittToPoly R σ V) : toPoly (ofPoly x) = x := by rfl

section AddGroup

variable [AddCommGroup V]

@[simp]
theorem ofPoly_zero : ofPoly (0 : FormalWittToPoly R σ V) = 0 := by rfl

@[simp]
theorem ofPoly_add (x y : FormalWittToPoly R σ V) :
    ofPoly (x + y) = ofPoly x + ofPoly y := by rfl

@[simp]
theorem ofPoly_neg (x : FormalWittToPoly R σ V) : ofPoly (-x) = -ofPoly x := by rfl

@[simp]
theorem ofPoly_sub (x y : FormalWittToPoly R σ V) :
    ofPoly (x - y) = ofPoly x - ofPoly y := by rfl

end AddGroup

section Mod

variable [CommRing R] [AddCommGroup V] [Module R V]

@[simp]
theorem coe_linearEquiv : ⇑(FormalWittToPoly.linearEquiv R σ V) = ofPoly := by rfl

@[simp]
theorem coe_linearEquiv_symm : ⇑(FormalWittToPoly.linearEquiv R σ V).symm = toPoly := by rfl

@[simp]
theorem ofPoly_smul (r : R) (x : FormalWittToPoly R σ V) :
    ofPoly (r • x) = r • ofPoly x := by rfl

end Mod

section LieAction

variable [CommRing R] [Fintype σ] [AddCommGroup V]
  [LieRingModule (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) V]

/-- The restricted `W_σ(R)`-Lie-ring-module structure on `FormalWittToPoly R σ V` pulled back
along `MvPolynomial.derivationToMvPowerSeries R σ`. -/
instance instLieRingModule : LieRingModule (Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
    (FormalWittToPoly R σ V) where
  bracket D x := toPoly ⁅derivationToMvPowerSeries R σ D, ofPoly x⁆
  add_lie D₁ D₂ x := ofPoly_injective <| by simp [map_add, add_lie]
  lie_add D x y := ofPoly_injective <| by simp [lie_add]
  leibniz_lie D₁ D₂ x := ofPoly_injective <| by
    change ⁅derivationToMvPowerSeries R σ D₁, ⁅derivationToMvPowerSeries R σ D₂, ofPoly x⁆⁆ =
      ⁅derivationToMvPowerSeries R σ ⁅D₁, D₂⁆, ofPoly x⁆ +
        ⁅derivationToMvPowerSeries R σ D₂, ⁅derivationToMvPowerSeries R σ D₁, ofPoly x⁆⁆
    rw [LieHom.map_lie, leibniz_lie]

@[simp]
theorem ofPoly_lie (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
    (x : FormalWittToPoly R σ V) :
    ofPoly ⁅D, x⁆ = ⁅derivationToMvPowerSeries R σ D, ofPoly x⁆ := by rfl

@[simp]
theorem lie_toPoly (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (v : V) :
    ⁅D, (toPoly v : FormalWittToPoly R σ V)⁆ = toPoly ⁅derivationToMvPowerSeries R σ D, v⁆ := by
  rfl

/-- The restricted `W_σ(R)`-Lie-module structure on `FormalWittToPoly R σ V`. -/
instance instLieModule [Module R V]
    [LieModule R (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) V] :
    LieModule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (FormalWittToPoly R σ V) where
  smul_lie r D x := ofPoly_injective <| by
    rw [ofPoly_lie, map_smul, ofPoly_smul]
    exact smul_lie r (derivationToMvPowerSeries R σ D) x.ofPoly
  lie_smul r D x := ofPoly_injective <| by simp only [ofPoly_lie, ofPoly_smul, lie_smul]

end LieAction

end FormalWittToPoly

variable (R : Type*) (σ : Type*) (V : Type*) [CommRing R] [Fintype σ] [AddCommGroup V]
  [LieRingModule (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) V]

/-- Restricting a continuous `𝒲_σ(R)`-module to `W_σ(R)` produces a smooth `W_σ(R)`-module. -/
@[instance]
theorem isSmoothWittModule_formalWittToPoly [IsContinuousFormalWittModule R σ V] :
    IsSmoothWittModule R σ (FormalWittToPoly R σ V) where
  exists_wittPiece_lie_eq_zero x := by
    obtain ⟨k, _, hk⟩ :=
      IsContinuousFormalWittModule.exists_formalWittFiltration_lie_eq_zero
        (R := R) (σ := σ) x.ofPoly
    refine ⟨k, fun i hi D hD ↦ FormalWittToPoly.ofPoly_injective ?_⟩
    rw [FormalWittToPoly.ofPoly_lie, FormalWittToPoly.ofPoly_zero]
    exact hk _ ((MvPowerSeries.derivationToMvPowerSeries_mem_formalWittFiltration_iff R σ).mpr
      (wittPiece_le_wittGe R σ hi hD))

private theorem formal_lie_eq_sum_homogPart
    (D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) {v : V} {k : ℕ}
    (hk : ∀ E ∈ MvPowerSeries.formalWittFiltration R σ (k : ℤ), ⁅E, v⁆ = 0) :
    ⁅D, v⁆ = ⁅derivationToMvPowerSeries R σ
      (∑ i ∈ Finset.Icc (-1 : ℤ) ((k : ℤ) - 1), MvPowerSeries.derivationHomogPart R σ i D), v⁆ := by
  let P : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
    ∑ i ∈ Finset.Icc (-1 : ℤ) ((k : ℤ) - 1), MvPowerSeries.derivationHomogPart R σ i D
  have hdiff : D - derivationToMvPowerSeries R σ P ∈
      MvPowerSeries.formalWittFiltration R σ (k : ℤ) := by
    have hsub := MvPowerSeries.sub_sum_derivationHomogPart_mem_formalWittFiltration R σ
      ((k : ℤ) - 1) D
    simpa only [P, map_sum, sub_add_cancel] using hsub
  have hzero : ⁅D - derivationToMvPowerSeries R σ P, v⁆ = 0 := hk _ hdiff
  rw [sub_lie, sub_eq_zero] at hzero
  exact hzero

/-- For a continuous `𝒲_σ(R)`-module `V`, `𝒲_σ(R)`-submodules of `V` correspond order-isomorphically
to `W_σ(R)`-submodules of `FormalWittToPoly R σ V`. -/
def lieSubmoduleOrderIso_formalWittToPoly [Module R V] [IsContinuousFormalWittModule R σ V] :
    LieSubmodule R (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) V ≃o
      LieSubmodule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
        (FormalWittToPoly R σ V) where
  toFun N :=
    { carrier := { x | x.ofPoly ∈ N }
      add_mem' := fun hx hy ↦ N.add_mem hx hy
      zero_mem' := N.zero_mem
      smul_mem' := fun r _ hx ↦ N.smul_mem r hx
      lie_mem := fun {D x} hx ↦ N.lie_mem (x := derivationToMvPowerSeries R σ D) hx }
  invFun M :=
    { carrier := { v | FormalWittToPoly.toPoly v ∈ M }
      add_mem' := fun hx hy ↦ M.add_mem hx hy
      zero_mem' := M.zero_mem
      smul_mem' := fun r _ hx ↦ M.smul_mem r hx
      lie_mem := fun {D v} hv ↦ by
        obtain ⟨k, _, hk⟩ :=
          IsContinuousFormalWittModule.exists_formalWittFiltration_lie_eq_zero (R := R) (σ := σ) v
        change FormalWittToPoly.toPoly ⁅D, v⁆ ∈ M
        rw [formal_lie_eq_sum_homogPart R σ V D hk]
        exact M.lie_mem hv }
  left_inv N := by ext v; rfl
  right_inv M := by ext x; rfl
  map_rel_iff' := ⟨fun h v hv ↦ h (show FormalWittToPoly.toPoly v ∈ _ from hv),
    fun h x hx ↦ h hx⟩

/-- Restricting an irreducible continuous `𝒲_σ(R)`-module to `W_σ(R)` preserves irreducibility. -/
theorem isIrreducible_formalWittToPoly [Module R V] [IsContinuousFormalWittModule R σ V]
    [LieModule.IsIrreducible R (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) V] :
    LieModule.IsIrreducible R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
      (FormalWittToPoly R σ V) := by
  let e := lieSubmoduleOrderIso_formalWittToPoly R σ V
  have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible R
    (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) V
  have _ : Nontrivial (FormalWittToPoly R σ V) := inferInstance
  refine LieModule.IsIrreducible.mk fun M hM ↦ ?_
  have hne : e.symm M ≠ ⊥ := fun hbot ↦ hM (by simpa using congrArg e hbot)
  have htop : e.symm M = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top (e.symm M)).resolve_left hne
  simpa using congrArg e htop

end FormalWittToPoly

/-! ## Completion extension from smooth `W_σ(R)`-modules to continuous `𝒲_σ(R)`-modules -/

section PolyWittToFormal

/-- Nominal wrapper equipping a smooth `W_σ(R)`-module `V` with the extended continuous action
of the formal Witt Lie algebra `𝒲_σ(R)` obtained by truncating formal derivations at the
annihilation threshold of each vector. -/
structure PolyWittToFormal (R : Type*) (σ : Type*) (V : Type*) where
  /-- View a vector `v : V` as an element of `PolyWittToFormal R σ V`. -/
  toFormal ::
  /-- Extract the underlying vector of `PolyWittToFormal R σ V`. -/
  ofFormal : V

namespace PolyWittToFormal

variable (R : Type*) (σ : Type*) (V : Type*)

/-- The underlying type equivalence `PolyWittToFormal R σ V ≃ V`. -/
protected def equiv : PolyWittToFormal R σ V ≃ V where
  toFun := ofFormal
  invFun := toFormal
  left_inv _ := rfl
  right_inv _ := rfl

/-- `PolyWittToFormal R σ V` is nontrivial whenever `V` is nontrivial. -/
instance instNontrivial [Nontrivial V] : Nontrivial (PolyWittToFormal R σ V) :=
  (PolyWittToFormal.equiv R σ V).nontrivial

/-- The additive commutative group structure on `PolyWittToFormal R σ V` transported from `V`. -/
instance instAddCommGroup [AddCommGroup V] : AddCommGroup (PolyWittToFormal R σ V) :=
  (PolyWittToFormal.equiv R σ V).addCommGroup

/-- The additive equivalence `PolyWittToFormal R σ V ≃+ V`. -/
protected def addEquiv [AddCommGroup V] : PolyWittToFormal R σ V ≃+ V where
  __ := PolyWittToFormal.equiv R σ V
  map_add' _ _ := rfl

/-- The `R`-module structure on `PolyWittToFormal R σ V` transported from `V`. -/
instance instModule [CommRing R] [AddCommGroup V] [Module R V] :
    Module R (PolyWittToFormal R σ V) :=
  (PolyWittToFormal.addEquiv R σ V).module R

/-- The underlying `R`-linear equivalence `PolyWittToFormal R σ V ≃ₗ[R] V`. -/
protected def linearEquiv [CommRing R] [AddCommGroup V] [Module R V] :
    PolyWittToFormal R σ V ≃ₗ[R] V where
  __ := PolyWittToFormal.addEquiv R σ V
  map_smul' _ _ := rfl

variable {R σ V}

/-- `PolyWittToFormal.ofFormal` is injective. -/
theorem ofFormal_injective : Function.Injective (ofFormal : PolyWittToFormal R σ V → V) :=
  (PolyWittToFormal.equiv R σ V).injective

@[simp]
theorem ofFormal_toFormal (v : V) : ofFormal (toFormal v : PolyWittToFormal R σ V) = v := by rfl

@[simp]
theorem toFormal_ofFormal (x : PolyWittToFormal R σ V) : toFormal (ofFormal x) = x := by rfl

section AddGroup

variable [AddCommGroup V]

@[simp]
theorem ofFormal_zero : ofFormal (0 : PolyWittToFormal R σ V) = 0 := by rfl

@[simp]
theorem ofFormal_add (x y : PolyWittToFormal R σ V) :
    ofFormal (x + y) = ofFormal x + ofFormal y := by rfl

@[simp]
theorem ofFormal_neg (x : PolyWittToFormal R σ V) : ofFormal (-x) = -ofFormal x := by rfl

@[simp]
theorem ofFormal_sub (x y : PolyWittToFormal R σ V) :
    ofFormal (x - y) = ofFormal x - ofFormal y := by rfl

end AddGroup

section Mod

variable [CommRing R] [AddCommGroup V] [Module R V]

@[simp]
theorem coe_linearEquiv : ⇑(PolyWittToFormal.linearEquiv R σ V) = ofFormal := by rfl

@[simp]
theorem coe_linearEquiv_symm : ⇑(PolyWittToFormal.linearEquiv R σ V).symm = toFormal := by rfl

@[simp]
theorem ofFormal_smul (r : R) (x : PolyWittToFormal R σ V) :
    ofFormal (r • x) = r • ofFormal x := by rfl

end Mod

section FormalActionFinite

variable [CommRing R] [AddCommGroup V]
  [LieRingModule (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]

private def smoothCutoff [IsSmoothWittModule R σ V] (v : V) : ℕ :=
  Classical.choose (IsSmoothWittModule.exists_wittPiece_lie_eq_zero (R := R) (σ := σ) v)

private theorem smoothCutoff_spec [IsSmoothWittModule R σ V] (v : V) :
    ∀ (i : ℤ), (smoothCutoff (R := R) (σ := σ) v : ℤ) ≤ i →
      ∀ x ∈ wittPiece R σ i, ⁅x, v⁆ = 0 :=
  Classical.choose_spec (IsSmoothWittModule.exists_wittPiece_lie_eq_zero (R := R) (σ := σ) v)

variable [Finite σ]

private theorem sum_homogPart_eq_of_ann (D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R))
    (v : V) {M₁ M₂ : ℤ}
    (h₁ : ∀ i : ℤ, M₁ < i → ∀ x ∈ wittPiece R σ i, ⁅x, v⁆ = 0)
    (h₂ : ∀ i : ℤ, M₂ < i → ∀ x ∈ wittPiece R σ i, ⁅x, v⁆ = 0) :
    ∑ k ∈ Finset.Icc (-1 : ℤ) M₁, ⁅MvPowerSeries.derivationHomogPart R σ k D, v⁆ =
      ∑ k ∈ Finset.Icc (-1 : ℤ) M₂, ⁅MvPowerSeries.derivationHomogPart R σ k D, v⁆ := by
  let K : ℤ := max M₁ M₂
  have hs : ∀ {M : ℤ}, M ≤ K → (∀ i : ℤ, M < i → ∀ x ∈ wittPiece R σ i, ⁅x, v⁆ = 0) →
      ∑ k ∈ Finset.Icc (-1 : ℤ) M, ⁅MvPowerSeries.derivationHomogPart R σ k D, v⁆ =
        ∑ k ∈ Finset.Icc (-1 : ℤ) K, ⁅MvPowerSeries.derivationHomogPart R σ k D, v⁆ := by
    intro M hMK hM
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hMK) fun k hk hnot ↦ ?_
    rw [Finset.mem_Icc] at hk hnot
    exact hM k (by omega) _ (MvPowerSeries.derivationHomogPart_mem_wittPiece R σ k D)
  exact (hs (le_max_left M₁ M₂) h₁).trans (hs (le_max_right M₁ M₂) h₂).symm

variable [IsSmoothWittModule R σ V]

private def formalAct (D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) (v : V) : V :=
  ∑ k ∈ Finset.Icc (-1 : ℤ) (smoothCutoff (R := R) (σ := σ) v : ℤ),
    ⁅MvPowerSeries.derivationHomogPart R σ k D, v⁆

private theorem formalAct_eq_sum (D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R))
    (v : V) {M : ℤ} (hM : ∀ i : ℤ, M < i → ∀ x ∈ wittPiece R σ i, ⁅x, v⁆ = 0) :
    formalAct (R := R) (σ := σ) D v =
      ∑ k ∈ Finset.Icc (-1 : ℤ) M, ⁅MvPowerSeries.derivationHomogPart R σ k D, v⁆ :=
  sum_homogPart_eq_of_ann D v
    (fun i hi x hx ↦ smoothCutoff_spec (R := R) (σ := σ) v i (le_of_lt hi) x hx) hM

private theorem formalAct_zero_right (D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) :
    formalAct (R := R) (σ := σ) D (0 : V) = 0 := by simp [formalAct]

private theorem formalAct_add_right (D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R))
    (v₁ v₂ : V) :
    formalAct (R := R) (σ := σ) D (v₁ + v₂) =
      formalAct (R := R) (σ := σ) D v₁ + formalAct (R := R) (σ := σ) D v₂ := by
  let M : ℤ := max (smoothCutoff (R := R) (σ := σ) v₁ : ℤ)
    (smoothCutoff (R := R) (σ := σ) v₂ : ℤ)
  have h1 : ∀ i : ℤ, M < i → ∀ x ∈ wittPiece R σ i, ⁅x, v₁⁆ = 0 := fun i hi x hx ↦
    smoothCutoff_spec (R := R) (σ := σ) v₁ i (le_trans (le_max_left _ _) (le_of_lt hi)) x hx
  have h2 : ∀ i : ℤ, M < i → ∀ x ∈ wittPiece R σ i, ⁅x, v₂⁆ = 0 := fun i hi x hx ↦
    smoothCutoff_spec (R := R) (σ := σ) v₂ i (le_trans (le_max_right _ _) (le_of_lt hi)) x hx
  have h12 : ∀ i : ℤ, M < i → ∀ x ∈ wittPiece R σ i, ⁅x, v₁ + v₂⁆ = 0 := fun i hi x hx ↦ by
    rw [lie_add, h1 i hi x hx, h2 i hi x hx, add_zero]
  rw [formalAct_eq_sum D (v₁ + v₂) h12, formalAct_eq_sum D v₁ h1, formalAct_eq_sum D v₂ h2,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ lie_add _ v₁ v₂

private theorem formalAct_sum_right {ι : Type*} (s : Finset ι)
    (D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) (f : ι → V) :
    formalAct (R := R) (σ := σ) D (∑ i ∈ s, f i) =
      ∑ i ∈ s, formalAct (R := R) (σ := σ) D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [formalAct_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, formalAct_add_right, ih]

private theorem formalAct_comp_eq_double_sum
    (D₁ D₂ : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) (v : V) {N M : ℕ}
    (hN : ∀ i : ℤ, (N : ℤ) ≤ i → ∀ x ∈ wittPiece R σ i, ⁅x, v⁆ = 0)
    (hNM : (N : ℤ) ≤ (M : ℤ))
    (hM : ∀ k ∈ Finset.Icc (-1 : ℤ) (N : ℤ),
      (smoothCutoff (R := R) (σ := σ) ⁅MvPowerSeries.derivationHomogPart R σ k D₂, v⁆ : ℤ) ≤ M) :
    formalAct (R := R) (σ := σ) D₁ (formalAct (R := R) (σ := σ) D₂ v) =
      ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ), ∑ i ∈ Finset.Icc (-1 : ℤ) (M : ℤ),
        ⁅MvPowerSeries.derivationHomogPart R σ i D₁,
          ⁅MvPowerSeries.derivationHomogPart R σ j D₂, v⁆⁆ := by
  rw [formalAct_eq_sum D₂ v (M := (M : ℤ)) (fun i hi x hx ↦ hN i (by omega) x hx),
    formalAct_sum_right]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  by_cases hjN : j ≤ (N : ℤ)
  · have hjmem : j ∈ Finset.Icc (-1 : ℤ) (N : ℤ) := by
      rw [Finset.mem_Icc] at hj ⊢; exact ⟨hj.1, hjN⟩
    exact formalAct_eq_sum D₁ _ (M := (M : ℤ)) fun i hi x hx ↦
      smoothCutoff_spec (R := R) (σ := σ) _ i (le_trans (hM j hjmem) (le_of_lt hi)) x hx
  · have hzero : ⁅MvPowerSeries.derivationHomogPart R σ j D₂, v⁆ = 0 :=
      hN j (by omega) _ (MvPowerSeries.derivationHomogPart_mem_wittPiece R σ j D₂)
    simp [hzero, formalAct_zero_right]

private theorem formalAct_leibniz
    (D₁ D₂ : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) (v : V) :
    formalAct (R := R) (σ := σ) D₁ (formalAct (R := R) (σ := σ) D₂ v) =
      formalAct (R := R) (σ := σ) ⁅D₁, D₂⁆ v +
        formalAct (R := R) (σ := σ) D₂ (formalAct (R := R) (σ := σ) D₁ v) := by
  classical
  let N : ℕ := smoothCutoff (R := R) (σ := σ) v
  have hN : ∀ i : ℤ, (N : ℤ) ≤ i → ∀ x ∈ wittPiece R σ i, ⁅x, v⁆ = 0 :=
    smoothCutoff_spec (R := R) (σ := σ) v
  let cutMax : ℤ → ℕ := fun k ↦
    max (smoothCutoff (R := R) (σ := σ) ⁅MvPowerSeries.derivationHomogPart R σ k D₁, v⁆)
      (smoothCutoff (R := R) (σ := σ) ⁅MvPowerSeries.derivationHomogPart R σ k D₂, v⁆)
  obtain ⟨M, hNM, hM_sup⟩ : ∃ M : ℕ, (N : ℤ) + 1 ≤ (M : ℤ) ∧
      ∀ k ∈ Finset.Icc (-1 : ℤ) (N : ℤ),
        (smoothCutoff (R := R) (σ := σ)
          ⁅MvPowerSeries.derivationHomogPart R σ k D₁, v⁆ : ℤ) ≤ M ∧
        (smoothCutoff (R := R) (σ := σ)
          ⁅MvPowerSeries.derivationHomogPart R σ k D₂, v⁆ : ℤ) ≤ M := by
    refine ⟨max (N + 1) ((Finset.Icc (-1 : ℤ) (N : ℤ)).sup cutMax),
      by exact_mod_cast le_max_left (N + 1) _, fun k hk ↦ ?_⟩
    have hleM := le_trans (Finset.le_sup (f := cutMax) hk) (le_max_right (N + 1) _)
    exact ⟨by exact_mod_cast le_trans (le_max_left _ _) hleM,
      by exact_mod_cast le_trans (le_max_right _ _) hleM⟩
  have hact12 := formalAct_comp_eq_double_sum D₁ D₂ v hN (le_trans (by omega) hNM)
    (fun k hk ↦ (hM_sup k hk).2)
  have hact21 := formalAct_comp_eq_double_sum D₂ D₁ v hN (le_trans (by omega) hNM)
    (fun k hk ↦ (hM_sup k hk).1)
  have hbr : formalAct (R := R) (σ := σ) ⁅D₁, D₂⁆ v =
      ∑ i ∈ Finset.Icc (-1 : ℤ) (M : ℤ), ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ),
        ⁅⁅MvPowerSeries.derivationHomogPart R σ i D₁,
          MvPowerSeries.derivationHomogPart R σ j D₂⁆, v⁆ := by
    rw [formalAct_eq_sum ⁅D₁, D₂⁆ v (M := (N : ℤ)) (fun i hi x hx ↦ hN i (le_of_lt hi) x hx)]
    have hlhs : ∑ k ∈ Finset.Icc (-1 : ℤ) (N : ℤ),
        ⁅MvPowerSeries.derivationHomogPart R σ k ⁅D₁, D₂⁆, v⁆ =
        ∑ x ∈ (Finset.Icc (-1 : ℤ) (N : ℤ)).sigma (fun k ↦ Finset.Icc (-1 : ℤ) (k + 1)),
          ⁅⁅MvPowerSeries.derivationHomogPart R σ x.2 D₁,
            MvPowerSeries.derivationHomogPart R σ (x.1 - x.2) D₂⁆, v⁆ := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [MvPowerSeries.derivationHomogPart_lie R σ (Finset.mem_Icc.mp hk).1 D₁ D₂, sum_lie]
    rw [hlhs, ← Finset.sum_product']
    let S := (Finset.Icc (-1 : ℤ) (M : ℤ) ×ˢ Finset.Icc (-1 : ℤ) (M : ℤ)).filter
      fun p : ℤ × ℤ ↦ -1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ (N : ℤ)
    have hfilter :
        ∑ p ∈ S, ⁅⁅MvPowerSeries.derivationHomogPart R σ p.1 D₁,
          MvPowerSeries.derivationHomogPart R σ p.2 D₂⁆, v⁆ =
        ∑ p ∈ Finset.Icc (-1 : ℤ) (M : ℤ) ×ˢ Finset.Icc (-1 : ℤ) (M : ℤ),
          ⁅⁅MvPowerSeries.derivationHomogPart R σ p.1 D₁,
            MvPowerSeries.derivationHomogPart R σ p.2 D₂⁆, v⁆ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      have hpiece := lie_mem_wittPiece R σ
        (MvPowerSeries.derivationHomogPart_mem_wittPiece R σ p.1 D₁)
        (MvPowerSeries.derivationHomogPart_mem_wittPiece R σ p.2 D₂)
      simp only [S, Finset.mem_filter, hp, true_and, not_and_or, not_le] at hnot
      rcases hnot with hlt | hgt
      · rw [wittPiece_eq_bot_of_lt_neg_one R σ hlt, Submodule.mem_bot] at hpiece
        rw [hpiece, zero_lie]
      · exact hN (p.1 + p.2) (le_of_lt hgt) _ hpiece
    rw [← hfilter]
    refine Finset.sum_nbij' (fun x ↦ (x.2, x.1 - x.2)) (fun p ↦ ⟨p.1 + p.2, p.1⟩)
      (fun x hx ↦ ?_) (fun p hp ↦ ?_) (fun x _ ↦ ?_) (fun p _ ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_Icc] at hx
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega
    · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      omega
    · rcases x with ⟨k, i⟩; exact Sigma.ext (by dsimp; omega) HEq.rfl
    · rcases p with ⟨i, j⟩; exact Prod.ext rfl (by dsimp; omega)
  rw [hact12, hbr, hact21, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ leibniz_lie _ _ v

/-- The extended `𝒲_σ(R)`-Lie-ring-module structure on `PolyWittToFormal R σ V` for any smooth
`W_σ(R)`-module `V` with finite `σ`. -/
@[no_expose]
instance instLieRingModule :
    LieRingModule (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R))
      (PolyWittToFormal R σ V) where
  bracket D x := toFormal (formalAct (R := R) (σ := σ) D x.ofFormal)
  add_lie D₁ D₂ x := ofFormal_injective <| by
    change formalAct (R := R) (σ := σ) (D₁ + D₂) x.ofFormal =
      formalAct (R := R) (σ := σ) D₁ x.ofFormal + formalAct (R := R) (σ := σ) D₂ x.ofFormal
    simp only [formalAct, map_add, add_lie, Finset.sum_add_distrib]
  lie_add D x y := ofFormal_injective (formalAct_add_right D x.ofFormal y.ofFormal)
  leibniz_lie D₁ D₂ x := ofFormal_injective (formalAct_leibniz D₁ D₂ x.ofFormal)

/-- The extended `𝒲_σ(R)`-Lie-module structure on `PolyWittToFormal R σ V`. -/
instance instLieModule [Module R V]
    [LieModule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V] :
    LieModule R (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R))
      (PolyWittToFormal R σ V) where
  smul_lie r D x := ofFormal_injective <| by
    change formalAct (R := R) (σ := σ) (r • D) x.ofFormal =
      r • formalAct (R := R) (σ := σ) D x.ofFormal
    simp only [formalAct, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ smul_lie r _ _
  lie_smul r D x := ofFormal_injective <| by
    let N := smoothCutoff (R := R) (σ := σ) x.ofFormal
    have hN : ∀ i : ℤ, (N : ℤ) < i → ∀ P ∈ wittPiece R σ i, ⁅P, x.ofFormal⁆ = 0 :=
      fun i hi P hP ↦ smoothCutoff_spec (R := R) (σ := σ) x.ofFormal i (le_of_lt hi) P hP
    have hrN : ∀ i : ℤ, (N : ℤ) < i → ∀ P ∈ wittPiece R σ i, ⁅P, r • x.ofFormal⁆ = 0 :=
      fun i hi P hP ↦ by rw [lie_smul, hN i hi P hP, smul_zero]
    change formalAct (R := R) (σ := σ) D (r • x.ofFormal) =
      r • formalAct (R := R) (σ := σ) D x.ofFormal
    rw [formalAct_eq_sum D (r • x.ofFormal) hrN, formalAct_eq_sum D x.ofFormal hN, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ lie_smul r _ _

/-- Evaluation formula for the formal Witt action on `PolyWittToFormal R σ V`: for any cutoff
`M : ℤ` above which every `wittPiece R σ i` annihilates `v`, `⁅D, toFormal v⁆` equals the finite
sum over `-1 ≤ k ≤ M` of `⁅derivationHomogPart R σ k D, v⁆`. -/
theorem lie_eq_sum (D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) (v : V) {M : ℤ}
    (hM : ∀ i : ℤ, M < i → ∀ x ∈ wittPiece R σ i, ⁅x, v⁆ = 0) :
    ⁅D, (toFormal v : PolyWittToFormal R σ V)⁆ =
      toFormal (∑ k ∈ Finset.Icc (-1 : ℤ) M, ⁅MvPowerSeries.derivationHomogPart R σ k D, v⁆) :=
  ofFormal_injective (formalAct_eq_sum D v hM)

end FormalActionFinite

section FormalActionFintype

variable [CommRing R] [Fintype σ] [AddCommGroup V]
  [LieRingModule (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]
  [IsSmoothWittModule R σ V]

/-- On embedded polynomial derivations `derivationToMvPowerSeries R σ P`, the extended `𝒲_σ(R)`
action on `PolyWittToFormal R σ V` agrees with the original `W_σ(R)` action on `V`. -/
@[simp]
theorem lie_derivationToMvPowerSeries
    (P : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (v : V) :
    ⁅derivationToMvPowerSeries R σ P, (toFormal v : PolyWittToFormal R σ V)⁆ =
      toFormal ⁅P, v⁆ := by
  obtain ⟨N, hN⟩ := exists_wittGe_lie_eq_zero R σ V v
  rw [lie_eq_sum (derivationToMvPowerSeries R σ P) v (M := (N : ℤ))
    (fun i hi x hx ↦ hN x (wittPiece_le_wittGe R σ (le_of_lt hi) hx))]
  congr 1
  let Q : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
    ∑ k ∈ Finset.Icc (-1 : ℤ) (N : ℤ),
      MvPowerSeries.derivationHomogPart R σ k (derivationToMvPowerSeries R σ P)
  have hdiff : P - Q ∈ wittGe R σ ((N : ℤ) + 1) := by
    rw [← MvPowerSeries.derivationToMvPowerSeries_mem_formalWittFiltration_iff]
    simpa only [Q, map_sub, map_sum] using
      MvPowerSeries.sub_sum_derivationHomogPart_mem_formalWittFiltration R σ (N : ℤ)
        (derivationToMvPowerSeries R σ P)
  have hzero : ⁅P - Q, v⁆ = 0 :=
    hN _ (wittGe_antitone R σ (by omega : (N : ℤ) ≤ (N : ℤ) + 1) hdiff)
  rw [sub_lie, sub_eq_zero] at hzero
  rw [hzero, sum_lie]

end FormalActionFintype

end PolyWittToFormal

section PolyToFormalProperties

variable (R : Type*) (σ : Type*) (V : Type*) [CommRing R] [Finite σ] [AddCommGroup V]
  [LieRingModule (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]
  [IsSmoothWittModule R σ V]

/-- The extended `𝒲_σ(R)`-module `PolyWittToFormal R σ V` of any smooth `W_σ(R)`-module is
continuous. -/
@[instance]
theorem isContinuousFormalWittModule_polyWittToFormal :
    IsContinuousFormalWittModule R σ (PolyWittToFormal R σ V) where
  exists_formalWittFiltration_lie_eq_zero x := by
    obtain ⟨N, hN⟩ :=
      IsSmoothWittModule.exists_wittPiece_lie_eq_zero (R := R) (σ := σ) x.ofFormal
    refine ⟨N + 1, Nat.succ_pos N, fun D hD ↦ ?_⟩
    rw [← PolyWittToFormal.toFormal_ofFormal x,
      PolyWittToFormal.lie_eq_sum D x.ofFormal (M := (N : ℤ))
        (fun i hi P hP ↦ hN i (le_of_lt hi) P hP)]
    apply PolyWittToFormal.ofFormal_injective
    rw [PolyWittToFormal.ofFormal_toFormal, PolyWittToFormal.ofFormal_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [MvPowerSeries.derivationHomogPart_eq_zero_of_mem_formalWittFiltration R σ hD (by omega),
      zero_lie]

/-- For a smooth `W_σ(R)`-module `V`, `W_σ(R)`-submodules of `V` correspond order-isomorphically
to `𝒲_σ(R)`-submodules of `PolyWittToFormal R σ V`. -/
def lieSubmoduleOrderIso_polyWittToFormal [Module R V] :
    LieSubmodule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V ≃o
      LieSubmodule R (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R))
        (PolyWittToFormal R σ V) where
  toFun M :=
    { carrier := { x | x.ofFormal ∈ M }
      add_mem' := fun hx hy ↦ M.add_mem hx hy
      zero_mem' := M.zero_mem
      smul_mem' := fun r _ hx ↦ M.smul_mem r hx
      lie_mem := fun {D x} hx ↦ by
        obtain ⟨N, hN⟩ :=
          IsSmoothWittModule.exists_wittPiece_lie_eq_zero (R := R) (σ := σ) x.ofFormal
        have heq := PolyWittToFormal.lie_eq_sum D x.ofFormal (M := (N : ℤ))
          (fun i hi P hP ↦ hN i (le_of_lt hi) P hP)
        rw [PolyWittToFormal.toFormal_ofFormal] at heq
        change (⁅D, x⁆).ofFormal ∈ M
        rw [heq, PolyWittToFormal.ofFormal_toFormal]
        exact Submodule.sum_mem _ fun k _ ↦ M.lie_mem hx }
  invFun N :=
    { carrier := { v | PolyWittToFormal.toFormal v ∈ N }
      add_mem' := fun hx hy ↦ N.add_mem hx hy
      zero_mem' := N.zero_mem
      smul_mem' := fun r _ hx ↦ N.smul_mem r hx
      lie_mem := fun {P v} hv ↦ by
        let _ := Fintype.ofFinite σ
        change PolyWittToFormal.toFormal ⁅P, v⁆ ∈ N
        rw [← PolyWittToFormal.lie_derivationToMvPowerSeries P v]
        exact N.lie_mem hv }
  left_inv M := by ext v; rfl
  right_inv N := by ext x; rfl
  map_rel_iff' := ⟨fun h v hv ↦ h (show PolyWittToFormal.toFormal v ∈ _ from hv),
    fun h x hx ↦ h hx⟩

/-- Extending an irreducible smooth `W_σ(R)`-module to `𝒲_σ(R)` preserves irreducibility. -/
theorem isIrreducible_polyWittToFormal [Module R V]
    [LieModule.IsIrreducible R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V] :
    LieModule.IsIrreducible R (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R))
      (PolyWittToFormal R σ V) := by
  let e := lieSubmoduleOrderIso_polyWittToFormal R σ V
  have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible R
    (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V
  have _ : Nontrivial (PolyWittToFormal R σ V) := inferInstance
  refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
  have hne : e.symm N ≠ ⊥ := fun hbot ↦ hN (by simpa using congrArg e hbot)
  have htop : e.symm N = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top (e.symm N)).resolve_left hne
  simpa using congrArg e htop

end PolyToFormalProperties

end PolyWittToFormal

/-! ## Mutual inverse equivalences and uniqueness of continuous extension -/

section RoundTripAndUniqueness

variable (R : Type*) (σ : Type*) (V : Type*) [CommRing R] [Fintype σ] [AddCommGroup V]

section PolyRoundTrip

variable [Module R V] [LieRingModule (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]
  [IsSmoothWittModule R σ V]

/-- Round-trip `W_σ(R)`-module equivalence identifying
`FormalWittToPoly R σ (PolyWittToFormal R σ V)` with `V` for any smooth `W_σ(R)`-module `V`. -/
def formalWittToPolyPolyWittToFormalEquiv :
    FormalWittToPoly R σ (PolyWittToFormal R σ V) ≃ₗ⁅R,Derivation R (MvPolynomial σ R)
      (MvPolynomial σ R)⁆ V where
  toFun x := x.ofPoly.ofFormal
  invFun v := FormalWittToPoly.toPoly (PolyWittToFormal.toFormal v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  map_lie' {P x} := by
    change (⁅derivationToMvPowerSeries R σ P, x.ofPoly⁆).ofFormal = ⁅P, x.ofPoly.ofFormal⁆
    rw [← PolyWittToFormal.toFormal_ofFormal x.ofPoly,
      PolyWittToFormal.lie_derivationToMvPowerSeries, PolyWittToFormal.ofFormal_toFormal]

@[simp]
theorem formalWittToPolyPolyWittToFormalEquiv_apply
    (x : FormalWittToPoly R σ (PolyWittToFormal R σ V)) :
    formalWittToPolyPolyWittToFormalEquiv R σ V x = x.ofPoly.ofFormal := by rfl

@[simp]
theorem formalWittToPolyPolyWittToFormalEquiv_symm_apply (v : V) :
    (formalWittToPolyPolyWittToFormalEquiv R σ V).symm v =
      FormalWittToPoly.toPoly (PolyWittToFormal.toFormal v) := by rfl

end PolyRoundTrip

section ContinuousRoundTrip

variable [Module R V] [LieRingModule (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) V]
  [IsContinuousFormalWittModule R σ V]

/-- Round-trip `𝒲_σ(R)`-module equivalence identifying
`PolyWittToFormal R σ (FormalWittToPoly R σ V)` with `V` for any continuous `𝒲_σ(R)`-module `V`. -/
def polyWittToFormalFormalWittToPolyEquiv :
    PolyWittToFormal R σ (FormalWittToPoly R σ V) ≃ₗ⁅R,Derivation R (MvPowerSeries σ R)
      (MvPowerSeries σ R)⁆ V where
  toFun x := x.ofFormal.ofPoly
  invFun v := PolyWittToFormal.toFormal (FormalWittToPoly.toPoly v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  map_lie' {D x} := by
    obtain ⟨k, _, hk⟩ :=
      IsContinuousFormalWittModule.exists_formalWittFiltration_lie_eq_zero
        (R := R) (σ := σ) x.ofFormal.ofPoly
    have hM : ∀ i : ℤ, (k : ℤ) - 1 < i → ∀ P ∈ wittPiece R σ i, ⁅P, x.ofFormal⁆ = 0 := by
      intro i hi P hP
      apply FormalWittToPoly.ofPoly_injective
      rw [FormalWittToPoly.ofPoly_lie, FormalWittToPoly.ofPoly_zero]
      exact hk _ ((MvPowerSeries.derivationToMvPowerSeries_mem_formalWittFiltration_iff R σ).mpr
        (wittPiece_le_wittGe R σ (by omega) hP))
    have hact := PolyWittToFormal.lie_eq_sum D x.ofFormal hM
    rw [PolyWittToFormal.toFormal_ofFormal] at hact
    change (⁅D, x⁆).ofFormal.ofPoly = ⁅D, x.ofFormal.ofPoly⁆
    rw [hact, PolyWittToFormal.ofFormal_toFormal, formal_lie_eq_sum_homogPart R σ V D hk,
      map_sum, sum_lie]
    change (FormalWittToPoly.linearEquiv R σ V) (∑ i ∈ Finset.Icc (-1 : ℤ) ((k : ℤ) - 1),
      ⁅MvPowerSeries.derivationHomogPart R σ i D, x.ofFormal⁆) = _
    rw [map_sum]
    rfl

@[simp]
theorem polyWittToFormalFormalWittToPolyEquiv_apply
    (x : PolyWittToFormal R σ (FormalWittToPoly R σ V)) :
    polyWittToFormalFormalWittToPolyEquiv R σ V x = x.ofFormal.ofPoly := by rfl

@[simp]
theorem polyWittToFormalFormalWittToPolyEquiv_symm_apply (v : V) :
    (polyWittToFormalFormalWittToPolyEquiv R σ V).symm v =
      PolyWittToFormal.toFormal (FormalWittToPoly.toPoly v) := by rfl

end ContinuousRoundTrip

section Uniqueness

/-- Any two continuous `𝒲_σ(R)`-module actions on `V` that agree on embedded polynomial derivations
`derivationToMvPowerSeries R σ P` agree identically on all formal derivations. -/
theorem continuousFormalWittAction_eq_of_eq_on_poly
    (inst₁ inst₂ : LieRingModule (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) V)
    (hcont₁ : @IsContinuousFormalWittModule R σ V _ _ _ inst₁)
    (hcont₂ : @IsContinuousFormalWittModule R σ V _ _ _ inst₂)
    (hpoly : ∀ (P : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (v : V),
      @Bracket.bracket _ _ inst₁.toBracket (derivationToMvPowerSeries R σ P) v =
        @Bracket.bracket _ _ inst₂.toBracket (derivationToMvPowerSeries R σ P) v) :
    inst₁ = inst₂ := by
  have hbr : ∀ (D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) (v : V),
      @Bracket.bracket _ _ inst₁.toBracket D v = @Bracket.bracket _ _ inst₂.toBracket D v := by
    intro D v
    obtain ⟨k₁, _, hk₁⟩ := @IsContinuousFormalWittModule.exists_formalWittFiltration_lie_eq_zero
      R σ V _ _ _ inst₁ hcont₁ v
    obtain ⟨k₂, _, hk₂⟩ := @IsContinuousFormalWittModule.exists_formalWittFiltration_lie_eq_zero
      R σ V _ _ _ inst₂ hcont₂ v
    let k : ℕ := max k₁ k₂
    have hk₁' : ∀ E ∈ MvPowerSeries.formalWittFiltration R σ (k : ℤ),
        @Bracket.bracket _ _ inst₁.toBracket E v = 0 := fun E hE ↦
      hk₁ E (MvPowerSeries.formalWittFiltration_antitone R σ
        (Int.ofNat_le.mpr (le_max_left k₁ k₂)) hE)
    have hk₂' : ∀ E ∈ MvPowerSeries.formalWittFiltration R σ (k : ℤ),
        @Bracket.bracket _ _ inst₂.toBracket E v = 0 := fun E hE ↦
      hk₂ E (MvPowerSeries.formalWittFiltration_antitone R σ
        (Int.ofNat_le.mpr (le_max_right k₁ k₂)) hE)
    rw [@formal_lie_eq_sum_homogPart R σ V _ _ _ inst₁ D v k hk₁',
      @formal_lie_eq_sum_homogPart R σ V _ _ _ inst₂ D v k hk₂', hpoly]
  cases inst₁ with | @mk b₁ _ _ _ =>
  cases inst₂ with | @mk b₂ _ _ _ =>
  cases b₁
  cases b₂
  congr
  funext D v
  exact hbr D v

/-- Every smooth `W_σ(R)`-module structure on `V` extends uniquely to a continuous `𝒲_σ(R)`-module
structure along `derivationToMvPowerSeries R σ`. -/
theorem existsUnique_continuousFormalWittModule_extending
    [LieRingModule (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]
    [IsSmoothWittModule R σ V] :
    ∃! inst : LieRingModule (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) V,
      @IsContinuousFormalWittModule R σ V _ _ _ inst ∧
        ∀ (P : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (v : V),
          @Bracket.bracket _ _ inst.toBracket (derivationToMvPowerSeries R σ P) v = ⁅P, v⁆ := by
  let Lf := Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)
  let inst₀ : LieRingModule Lf V :=
    { bracket := fun D v ↦ (⁅D, (PolyWittToFormal.toFormal v : PolyWittToFormal R σ V)⁆).ofFormal
      add_lie := fun D₁ D₂ v ↦ congrArg PolyWittToFormal.ofFormal
        (add_lie D₁ D₂ (PolyWittToFormal.toFormal v : PolyWittToFormal R σ V))
      lie_add := fun D v₁ v₂ ↦ congrArg PolyWittToFormal.ofFormal
        (lie_add D (PolyWittToFormal.toFormal v₁ : PolyWittToFormal R σ V)
          (PolyWittToFormal.toFormal v₂ : PolyWittToFormal R σ V))
      leibniz_lie := fun D₁ D₂ v ↦ congrArg PolyWittToFormal.ofFormal
        (leibniz_lie D₁ D₂ (PolyWittToFormal.toFormal v : PolyWittToFormal R σ V)) }
  have hcont₀ : @IsContinuousFormalWittModule R σ V _ _ _ inst₀ :=
    { exists_formalWittFiltration_lie_eq_zero := fun v ↦ by
        obtain ⟨k, hkpos, hk⟩ :=
          IsContinuousFormalWittModule.exists_formalWittFiltration_lie_eq_zero
            (R := R) (σ := σ) (PolyWittToFormal.toFormal v : PolyWittToFormal R σ V)
        exact ⟨k, hkpos, fun D hD ↦ congrArg PolyWittToFormal.ofFormal (hk D hD)⟩ }
  have hpoly₀ : ∀ (P : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (v : V),
      @Bracket.bracket _ _ inst₀.toBracket (derivationToMvPowerSeries R σ P) v = ⁅P, v⁆ :=
    fun P v ↦ congrArg PolyWittToFormal.ofFormal
      (PolyWittToFormal.lie_derivationToMvPowerSeries P v)
  refine ⟨inst₀, ⟨hcont₀, hpoly₀⟩, ?_⟩
  rintro inst₁ ⟨hcont₁, hpoly₁⟩
  exact continuousFormalWittAction_eq_of_eq_on_poly R σ V inst₁ inst₀ hcont₁ hcont₀
    fun P v ↦ (hpoly₁ P v).trans (hpoly₀ P v).symm

end Uniqueness

end RoundTripAndUniqueness

/-! ## Non-vacuity and sharpness witnesses on nontrivial carriers -/

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

private def formalSeriesPolyActionHom :
    Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) →ₗ⁅ℚ⁆
      Module.End ℚ (MvPowerSeries (Fin 2) ℚ) where
  toFun P := (derivationToMvPowerSeries ℚ (Fin 2) P).toLinearMap
  map_add' _ _ := LinearMap.ext fun _ ↦ by rw [map_add]; rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ by rw [map_smul]; rfl
  map_lie' {P₁ P₂} := LinearMap.ext fun f ↦ by
    change derivationToMvPowerSeries ℚ (Fin 2) ⁅P₁, P₂⁆ f =
      derivationToMvPowerSeries ℚ (Fin 2) P₁ (derivationToMvPowerSeries ℚ (Fin 2) P₂ f) -
        derivationToMvPowerSeries ℚ (Fin 2) P₂ (derivationToMvPowerSeries ℚ (Fin 2) P₁ f)
    rw [LieHom.map_lie]; rfl

section NonWeightSeries

private local instance instFormalSeriesPolyLieRingModule :
    LieRingModule (Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))
      (MvPowerSeries (Fin 2) ℚ) :=
  LieRingModule.compLieHom _ formalSeriesPolyActionHom

private local instance instFormalSeriesPolyLieModule :
    LieModule ℚ (Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))
      (MvPowerSeries (Fin 2) ℚ) :=
  LieModule.compLieHom _ formalSeriesPolyActionHom

private theorem not_isWittWeightModule_mvPowerSeries :
    ¬ IsWittWeightModule ℚ (Fin 2) (MvPowerSeries (Fin 2) ℚ) := by
  intro hwt
  rw [isWittWeightModule_iff] at hwt
  let s : MvPowerSeries (Fin 2) ℚ := fun _ ↦ 1
  let eigFam : (Fin 2 → ℚ) → Submodule ℚ (MvPowerSeries (Fin 2) ℚ) := fun μ ↦ ⨅ i : Fin 2,
    (LieModule.toEnd ℚ (Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))
      (MvPowerSeries (Fin 2) ℚ) (derivationMonomial ℚ (Finsupp.single i 1) i)).eigenspace (μ i)
  have hs_mem : s ∈ ⨆ μ : Fin 2 → ℚ, eigFam μ := by
    change s ∈ ⨆ μ : Fin 2 → ℚ, ⨅ i : Fin 2, _
    rw [hwt]; trivial
  have hfin : ∃ S : Finset ℚ, ∀ α : Fin 2 →₀ ℕ, MvPowerSeries.coeff α s ≠ 0 → (α 0 : ℚ) ∈ S := by
    refine Submodule.iSup_induction (p := eigFam)
      (motive := fun f : MvPowerSeries (Fin 2) ℚ ↦
        ∃ S : Finset ℚ, ∀ α : Fin 2 →₀ ℕ, MvPowerSeries.coeff α f ≠ 0 → (α 0 : ℚ) ∈ S)
      hs_mem (fun μ f hf ↦ ?_) ⟨∅, fun α h ↦ absurd (by simp) h⟩ ?_
    · refine ⟨{μ 0}, fun α hα ↦ Finset.mem_singleton.mpr ?_⟩
      have hf0 : ⁅derivationMonomial ℚ (Finsupp.single (0 : Fin 2) 1) 0, f⁆ = μ 0 • f :=
        Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hf 0)
      have hact : MvPowerSeries.coeff α
          ⁅derivationMonomial ℚ (Finsupp.single (0 : Fin 2) 1) 0, f⁆ =
            (α 0 : ℚ) * MvPowerSeries.coeff α f := by
        change MvPowerSeries.coeff α
          (derivationToMvPowerSeries ℚ (Fin 2)
            (derivationMonomial ℚ (Finsupp.single (0 : Fin 2) 1) 0) f) = _
        rw [derivationToMvPowerSeries_derivationMonomial, smul_apply, smul_eq_mul,
          MvPowerSeries.coeff_monomial_mul, one_mul]
        split_ifs with hle
        · rw [MvPowerSeries.coeff_pderiv]
          have hsub : α - Finsupp.single (0 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 1 = α :=
            tsub_add_cancel_of_le hle
          have hval :
              (((α - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 : ℕ) : ℚ) + 1 = (α 0 : ℚ) := by
            have h := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 0) hsub
            simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h
            exact_mod_cast h
          rw [hsub, hval, mul_comm]
        · have h0 : α 0 = 0 := by
            by_contra hne
            apply hle; intro j
            by_cases hj : j = 0
            · subst hj; simpa using Nat.one_le_iff_ne_zero.mpr hne
            · simp [Finsupp.single_eq_of_ne hj]
          rw [h0, Nat.cast_zero, zero_mul]
      have heq := congrArg (MvPowerSeries.coeff α) hf0
      rw [hact, map_smul, smul_eq_mul] at heq
      exact mul_right_cancel₀ hα heq
    · rintro f g ⟨S₁, h₁⟩ ⟨S₂, h₂⟩
      refine ⟨S₁ ∪ S₂, fun α hα ↦ ?_⟩
      rw [map_add] at hα
      by_cases hf0 : MvPowerSeries.coeff α f = 0
      · exact Finset.mem_union_right _ (h₂ α (by simpa [hf0] using hα))
      · exact Finset.mem_union_left _ (h₁ α hf0)
  obtain ⟨S, hS⟩ := hfin
  let T : Finset ℚ := (Finset.range (S.card + 1)).image (Nat.cast : ℕ → ℚ)
  have hsub : T ⊆ S := by
    intro q hq
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hq
    have hs1 : MvPowerSeries.coeff (Finsupp.single 0 n) s ≠ 0 := one_ne_zero
    simpa using hS (Finsupp.single 0 n) hs1
  have hcard : S.card + 1 ≤ S.card := by
    calc S.card + 1 = (Finset.range (S.card + 1)).card := (Finset.card_range _).symm
      _ = T.card := (Finset.card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ S.card := Finset.card_le_card hsub
  omega

private theorem exists_nonWeight_witness :
    let L := Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : LieRingModule L V)
      (_ : LieModule ℚ L V) (_ : Nontrivial V),
      ¬ IsWittWeightModule ℚ (Fin 2) V ∧ ¬ IsWittHighestWeightModule ℚ (Fin 2) V :=
  ⟨MvPowerSeries (Fin 2) ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, not_isWittWeightModule_mvPowerSeries,
    fun h ↦ not_isWittWeightModule_mvPowerSeries ((isWittHighestWeightModule_iff _ _ _).mp h).1⟩

end NonWeightSeries

section NonHomogProd

private def traceWittChar : LieAlgebra.LieCharacter ℚ (wittGe ℚ (Fin 2) 0) where
  toFun D := (wittGeZeroToMatrix ℚ (Fin 2) D).trace
  map_add' _ _ := by rw [map_add, Matrix.trace_add]
  map_smul' _ _ := by rw [map_smul, Matrix.trace_smul]; rfl
  map_lie' {D₁ D₂} := by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, Matrix.trace_sub,
      Matrix.trace_mul_comm, sub_self, LieRing.of_associative_ring_bracket, mul_comm, sub_self]

private local instance instProdLieRingModule {L M₁ M₂ : Type*} [LieRing L] [AddCommGroup M₁]
    [AddCommGroup M₂] [LieRingModule L M₁] [LieRingModule L M₂] : LieRingModule L (M₁ × M₂) where
  bracket x v := (⁅x, v.1⁆, ⁅x, v.2⁆)
  add_lie _ _ _ := Prod.ext (add_lie _ _ _) (add_lie _ _ _)
  lie_add _ _ _ := Prod.ext (lie_add _ _ _) (lie_add _ _ _)
  leibniz_lie _ _ _ := Prod.ext (leibniz_lie _ _ _) (leibniz_lie _ _ _)

private local instance instProdLieModule {R L M₁ M₂ : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
    [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] [LieModule R L M₂] :
    LieModule R L (M₁ × M₂) where
  smul_lie _ _ _ := Prod.ext (smul_lie _ _ _) (smul_lie _ _ _)
  lie_smul _ _ _ := Prod.ext (lie_smul _ _ _) (lie_smul _ _ _)

local instance instCharZeroTrivial {L : Type*} [LieRing L] [LieAlgebra ℚ L] :
    LieModule.IsTrivial L (LieModule.CharModule ℚ L 0) where
  trivial x v := LieModule.CharModule.ofChar_injective <| by
    rw [LieModule.CharModule.ofChar_lie, LieModule.CharModule.ofChar_zero]
    change (0 : ℚ) * v.ofChar = 0
    rw [zero_mul]

private local instance instCharZeroIrreducible {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] : LieModule.IsIrreducible K L (LieModule.CharModule K L 0) :=
  LieModule.CharModule.isIrreducible_of_field 0

local instance instCharZeroSmoothWittGeZero :
    IsSmoothWittGeZeroModule ℚ (Fin 2) (LieModule.CharModule ℚ (wittGe ℚ (Fin 2) 0) 0) where
  exists_wittGeIdeal_lie_eq_zero v := ⟨0, fun x _ ↦ trivial_lie_zero _ _ x v⟩

private local instance instProdTraceSmoothWittGeZero :
    IsSmoothWittGeZeroModule ℚ (Fin 2)
      (LieModule.CharModule ℚ (wittGe ℚ (Fin 2) 0) 0 ×
        LieModule.CharModule ℚ (wittGe ℚ (Fin 2) 0) traceWittChar) where
  exists_wittGeIdeal_lie_eq_zero v := ⟨1, fun x hx ↦
    Prod.ext (trivial_lie_zero _ _ x v.1) <|
      LieModule.CharModule.ofChar_injective <| by
        simp only [Prod.snd_zero, LieModule.CharModule.ofChar_zero]
        change traceWittChar x * LieModule.CharModule.ofChar v.2 = 0
        rw [lieCharacter_wittGe_zero_eq_zero_of_mem_wittGeIdeal_one ℚ (Fin 2) traceWittChar hx,
          zero_mul]⟩

private theorem exists_nonHomogeneous_witness :
    let B := wittGe ℚ (Fin 2) 0
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ E) (_ : LieRingModule B E)
      (_ : LieModule ℚ B E) (_ : IsSmoothWittGeZeroModule ℚ (Fin 2) E) (_ : Nontrivial E),
      ¬ IsHomogeneousSmoothModule ℚ (Fin 2) E := by
  let B := wittGe ℚ (Fin 2) 0
  let E := LieModule.CharModule ℚ B 0 × LieModule.CharModule ℚ B traceWittChar
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_⟩
  have hht0 : wittGeZeroHeight ℚ (Fin 2) E = 0 := by
    rw [wittGeZeroHeight_eq_iff]
    refine ⟨fun hbot ↦ ?_, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
    have hmem : ((LieModule.CharModule.gen 0, 0) : E) ∈ wittGeZeroAnnSubmodule ℚ (Fin 2) E 0 := by
      rw [mem_wittGeZeroAnnSubmodule_iff]
      intro x _
      exact Prod.ext (trivial_lie_zero _ _ x _) (lie_zero x)
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact LieModule.CharModule.gen_ne_zero 0 (congrArg Prod.fst hmem)
  intro hhom
  rw [isHomogeneousSmoothModule_iff, hht0] at hhom
  have hmem : ((0, LieModule.CharModule.gen traceWittChar) : E) ∈
      wittGeZeroAnnSubmodule ℚ (Fin 2) E 0 := by
    rw [hhom]; trivial
  let eB : B := ⟨wittEuler ℚ (Fin 2), wittEuler_mem_wittGe_zero ℚ (Fin 2)⟩
  have hmem' := (mem_wittGeZeroAnnSubmodule_iff ℚ (Fin 2) E).mp hmem eB eB.2
  have h0 : traceWittChar eB * 1 = 0 := by
    have hsnd : ⁅eB, LieModule.CharModule.gen traceWittChar⁆ = 0 := congrArg Prod.snd hmem'
    simpa using congrArg LieModule.CharModule.ofChar hsnd
  simp only [traceWittChar, eB, LieHom.coe_mk, wittGeZeroToMatrix_wittEuler, Matrix.trace_one,
    Fintype.card_fin, mul_one] at h0
  norm_num at h0

private theorem coeff_smul_derivationMonomial_X_zero (c : ℚ) (α : Fin 2 →₀ ℕ) :
    ((c • derivationMonomial ℚ α (0 : Fin 2)) (X 0)).coeff α = c := by
  rw [smul_apply, coeff_smul, derivationMonomial_apply, pderiv_X_self, mul_one,
    coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one]

/-- Positive and negative non-vacuity witnesses on the nontrivial carrier `Fin 2` over `ℚ` for
`IsSmoothWittModule`, `IsSmoothWittGeZeroModule`, `IsContinuousFormalWittModule`,
`IsWittWeightModule`, `IsWittHighestWeightModule`, and `IsHomogeneousSmoothModule`. -/
theorem smoothWitt_nontrivial_witnesses :
    let L := Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)
    let Lf := Derivation ℚ (MvPowerSeries (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ)
    let B := wittGe ℚ (Fin 2) 0
    let Vtriv := LieModule.CharModule ℚ L 0
    let Ltriv := LieModule.CharModule ℚ Lf 0
    let Etriv := LieModule.CharModule ℚ B 0
    IsSmoothWittModule ℚ (Fin 2) Vtriv ∧
      ¬ IsSmoothWittModule ℚ (Fin 2) L ∧
      IsSmoothWittGeZeroModule ℚ (Fin 2) Etriv ∧
      ¬ IsSmoothWittGeZeroModule ℚ (Fin 2) B ∧
      IsContinuousFormalWittModule ℚ (Fin 2) Ltriv ∧
      ¬ IsContinuousFormalWittModule ℚ (Fin 2) Lf ∧
      IsWittWeightModule ℚ (Fin 2) Vtriv ∧
      IsWittHighestWeightModule ℚ (Fin 2) Vtriv ∧
      IsHomogeneousSmoothModule ℚ (Fin 2) Etriv ∧
      (∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ E) (_ : LieRingModule B E)
        (_ : LieModule ℚ B E) (_ : IsSmoothWittGeZeroModule ℚ (Fin 2) E) (_ : Nontrivial E),
        ¬ IsHomogeneousSmoothModule ℚ (Fin 2) E) ∧
      (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : LieRingModule L V)
        (_ : LieModule ℚ L V) (_ : Nontrivial V),
        ¬ IsWittWeightModule ℚ (Fin 2) V ∧ ¬ IsWittHighestWeightModule ℚ (Fin 2) V) := by
  dsimp only
  set L := Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)
  set Lf := Derivation ℚ (MvPowerSeries (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ)
  set B := wittGe ℚ (Fin 2) 0
  set Vtriv := LieModule.CharModule ℚ L 0
  set Ltriv := LieModule.CharModule ℚ Lf 0
  set Etriv := LieModule.CharModule ℚ B 0
  have hnot_L : ¬ IsSmoothWittModule ℚ (Fin 2) L := by
    intro hsm
    obtain ⟨N, hN⟩ := hsm.exists_wittPiece_lie_eq_zero (pderiv (0 : Fin 2) : L)
    have h0 := hN (N : ℤ) le_rfl (derivationMonomial ℚ (Finsupp.single 0 (N + 1)) 0)
      (derivationMonomial_mem_wittPiece ℚ (Fin 2) (by simp) 0)
    rw [← derivationMonomial_zero_eq_pderiv ℚ 0, derivationMonomial_lie] at h0
    simp only [Finsupp.zero_apply, Nat.cast_zero, zero_smul, zero_sub, neg_eq_zero,
      Finsupp.single_eq_same, zero_add, Nat.cast_add, Nat.cast_one] at h0
    have hc := congrArg (fun D : L ↦
      (D (X 0)).coeff (Finsupp.single 0 (N + 1) - Finsupp.single 0 1)) h0
    rw [coeff_smul_derivationMonomial_X_zero] at hc
    simp only [zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
    exact (by positivity : (N : ℚ) + 1 ≠ 0) hc
  have hnot_B : ¬ IsSmoothWittGeZeroModule ℚ (Fin 2) B := by
    intro hsm
    let eB : B := ⟨wittEuler ℚ (Fin 2), wittEuler_mem_wittGe_zero ℚ (Fin 2)⟩
    obtain ⟨N, hN⟩ := hsm.exists_wittGeIdeal_lie_eq_zero eB
    have hmemG :
        derivationMonomial ℚ (Finsupp.single (0 : Fin 2) (N + 2)) 0 ∈ wittGe ℚ (Fin 2) 0 :=
      derivationMonomial_mem_wittGe ℚ (Fin 2) (by simp; omega) 0
    let D : B := ⟨derivationMonomial ℚ (Finsupp.single 0 (N + 2)) 0, hmemG⟩
    have hDmem : D ∈ wittGeIdeal ℚ (Fin 2) N :=
      derivationMonomial_mem_wittGe ℚ (Fin 2) (by simp) 0
    have h0 := congrArg Subtype.val (hN D hDmem)
    change ⁅derivationMonomial ℚ (Finsupp.single 0 (N + 2)) 0, wittEuler ℚ (Fin 2)⁆ = 0 at h0
    rw [← lie_skew, lie_wittEuler_of_mem_wittPiece ℚ (Fin 2) (k := (N : ℤ) + 1)
      (derivationMonomial_mem_wittPiece ℚ (Fin 2) (by simp; omega) 0), neg_eq_zero] at h0
    have hc := congrArg (fun P : L ↦ (P (X 0)).coeff (Finsupp.single 0 (N + 2))) h0
    rw [coeff_smul_derivationMonomial_X_zero] at hc
    simp only [zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
      Int.cast_add, Int.cast_natCast, Int.cast_one] at hc
    exact (by positivity : (N : ℚ) + 1 ≠ 0) hc
  have hnot_Lf : ¬ IsContinuousFormalWittModule ℚ (Fin 2) Lf := by
    intro hcont
    obtain ⟨k, _, hk⟩ := hcont.exists_formalWittFiltration_lie_eq_zero
      (MvPowerSeries.pderiv (0 : Fin 2) : Lf)
    let P : L := derivationMonomial ℚ (Finsupp.single 0 (k + 1)) 0
    have hPmem : derivationToMvPowerSeries ℚ (Fin 2) P ∈
        MvPowerSeries.formalWittFiltration ℚ (Fin 2) (k : ℤ) :=
      (MvPowerSeries.derivationToMvPowerSeries_mem_formalWittFiltration_iff ℚ (Fin 2)).mpr
        (derivationMonomial_mem_wittGe ℚ (Fin 2) (by simp) 0)
    have h0 := hk _ hPmem
    have hp0 : (MvPowerSeries.pderiv (0 : Fin 2) : Lf) =
        derivationToMvPowerSeries ℚ (Fin 2) (pderiv (0 : Fin 2)) := by
      apply MvPowerSeries.derivation_ext_of_X ℚ (Fin 2)
      intro j
      rw [derivationToMvPowerSeries_apply_X, MvPowerSeries.pderiv_X, MvPolynomial.pderiv_X]
      by_cases hj : j = 0 <;> simp [hj]
    rw [hp0, ← LieHom.map_lie] at h0
    have hpoly : ⁅P, (pderiv (0 : Fin 2) : L)⁆ = 0 :=
      derivationToMvPowerSeries_injective ℚ (Fin 2) (h0.trans (map_zero _).symm)
    rw [← derivationMonomial_zero_eq_pderiv ℚ 0, derivationMonomial_lie] at hpoly
    simp only [Finsupp.zero_apply, Nat.cast_zero, zero_smul, zero_sub, neg_eq_zero,
      Finsupp.single_eq_same, zero_add, Nat.cast_add, Nat.cast_one] at hpoly
    have hc := congrArg (fun D : L ↦
      (D (X 0)).coeff (Finsupp.single 0 (k + 1) - Finsupp.single 0 1)) hpoly
    rw [coeff_smul_derivationMonomial_X_zero] at hc
    simp only [zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
    exact (by positivity : (k : ℚ) + 1 ≠ 0) hc
  have hwt_triv : IsWittWeightModule ℚ (Fin 2) Vtriv := by
    rw [isWittWeightModule_iff, eq_top_iff]
    intro v _
    refine Submodule.mem_iSup_of_mem (0 : Fin 2 → ℚ) ?_
    rw [Submodule.mem_iInf]
    intro i
    rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply, trivial_lie_zero,
      Pi.zero_apply, zero_smul]
  have hhw_triv : IsWittHighestWeightModule ℚ (Fin 2) Vtriv := by
    rw [isWittHighestWeightModule_iff]
    refine ⟨hwt_triv, 0, LieModule.CharModule.gen 0, ?_⟩
    rw [isWittHighestWeightVector_iff]
    refine ⟨LieModule.CharModule.gen_ne_zero 0,
      fun i ↦ by rw [trivial_lie_zero, Pi.zero_apply, zero_smul],
      fun x _ ↦ trivial_lie_zero L Vtriv x _,
      TauCeti.lieSpan_singleton_eq_top_of_ne_zero (LieModule.CharModule.gen_ne_zero 0)⟩
  have hhom_triv : IsHomogeneousSmoothModule ℚ (Fin 2) Etriv :=
    isHomogeneousSmoothModule_of_isIrreducible ℚ (Fin 2) Etriv
  exact ⟨inferInstance, hnot_L, inferInstance, hnot_B, inferInstance, hnot_Lf, hwt_triv, hhw_triv,
    hhom_triv, exists_nonHomogeneous_witness, exists_nonWeight_witness⟩

end NonHomogProd

end Witnesses

end Papers.arxiv_2506_18262
