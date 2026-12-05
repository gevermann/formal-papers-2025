
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viviana del Barco, Gustavo Infanti,
   Exequiel Rivas, Paul Schwahn, "Formalizing a classification theorem for low-dimensional
   solvable Lie algebras in Lean", arXiv:2505.19975, https://arxiv.org/abs/2505.19975. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.IdealOperations
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.Algebra.Lie.Basic
public import TauCeti.Algebra.Lie.Solvable.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# General Linear Algebra and Lie Algebra Results (`arXiv:2505.19975v1`, Section 5.1--5.2)

This module formalizes the general linear algebra and Lie algebra results from Sections 4 and
5.1--5.2 of del Barco, Infanti, Rivas, and Schwahn (`arXiv:2505.19975v1`):

* Submodule linear independence and basis extension lemmas (`LinearIndependent.iff_in_submodule`,
  `Submodule.linearIndependent_from_ambient`, `LinearIndependent.extend_fin_succ_fun`,
  `mkFinCons_from_linIndep`).
* Surjective pushforwards of Lie ideals and ideal equivalences (`LieIdeal.map_eq_image_of_surj`,
  `LieIdeal.map_eq_image_of_surj'`, `LieIdeal.map_eq_image_of_surj''`, `LieEquiv.ofIdeals`).
* Derivations of abelian Lie algebras (`Abelian.DerivationOfLinearMap`).
* The commutator ideal `LieAlgebra.commutator`, its linear span characterization
  `LieAlgebra.commutator_eq_span`, and isomorphism invariance of commutator and center ideals
  (`LieEquiv.commutator_map`, `LieEquiv.commutator_equiv`, `LieEquiv.center_map`,
  `LieAlgebra.dim_commutator_eq_of_lieEquiv`, `LieAlgebra.abelian_iff_dim_comm_zero`).
* Linear independence of two elements with non-vanishing Lie bracket
  (`LieAlgebra.linearIndependent_of_bracket_ne_zero`).
* Solvability of extensions and commutator-solvable Lie algebras
  (`LieAlgebra.solvable_of_ideal_and_quot_solvable`, `LieAlgebra.solvable_of_commutator_solvable`).
* Restriction of the adjoint action to the commutator ideal (`LieAlgebra.adCommutator`).
-/

@[expose] public section

namespace Papers.arxiv_2505_19975

/-! ### Section 5.1: Linear Algebra Lemmas -/

/-- Codomain restriction of a map `f : S → L` whose range is contained in `N : Set L`. -/
def Set.map_into_subtype {S L : Type*} (N : Set L) (f : S → L) (hr : Set.range f ⊆ N) : S → N :=
  fun s ↦ ⟨f s, hr (Set.mem_range_self s)⟩

@[simp]
theorem Set.coe_map_into_subtype {S L : Type*} (N : Set L) (f : S → L)
    (hr : Set.range f ⊆ N) (s : S) :
    ((Set.map_into_subtype N f hr s : N) : L) = f s := rfl

@[simp]
theorem Set.comp_coe_map_into_subtype {S L : Type*} (N : Set L) (f : S → L)
    (hr : Set.range f ⊆ N) :
    (Subtype.val ∘ Set.map_into_subtype N f hr : S → L) = f := rfl

/-- **Linear independence in a submodule versus the ambient module** (`arXiv:2505.19975v1`,
Section 5.1). A family `f : S → N` in a submodule `N ≤ L` is linearly independent if and only if
its composition with the subtype inclusion `Subtype.val ∘ f : S → L` is linearly independent. -/
theorem LinearIndependent.iff_in_submodule {K L S : Type*} [DivisionRing K] [AddCommGroup L]
    [Module K L] (N : Submodule K L) {f : S → N} :
    LinearIndependent K f ↔ LinearIndependent K (Subtype.val ∘ f : S → L) :=
  (LinearMap.linearIndependent_iff N.subtype (Submodule.ker_subtype N)).symm

/-- **Linear independence restricted from the ambient space into a submodule**
(`arXiv:2505.19975v1`, Section 5.1). -/
theorem Submodule.linearIndependent_from_ambient {K L S : Type*} [DivisionRing K] [AddCommGroup L]
    [Module K L] (N : Submodule K L) (f : S → L) (hs : LinearIndependent K f)
    (hr : Set.range f ⊆ (N : Set L)) :
    LinearIndependent K (Set.map_into_subtype (N : Set L) f hr) := by
  rw [LinearIndependent.iff_in_submodule N]
  exact hs

/-- **Extending a linearly independent `Fin n`-tuple by one vector in dimension `n + 1`**
(`arXiv:2505.19975v1`, Section 5.1 & Section 6). If `l : Fin n → L` is linearly independent and
`Module.finrank K L = n + 1`, there exists `x : L` such that `Fin.cons x l` is linearly
independent. -/
theorem LinearIndependent.extend_fin_succ_fun {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] {n : ℕ} {l : Fin n → L} (hs : LinearIndependent K l)
    (ht : Module.finrank K L = n + 1) :
    ∃ x : L, LinearIndependent K (Fin.cons x l) := by
  have hfin : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  have hlt : Module.finrank K (Submodule.span K (Set.range l)) < Module.finrank K L := by
    rw [finrank_span_eq_card hs, Fintype.card_fin, ht]
    omega
  have hne : Submodule.span K (Set.range l) ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨x, hx⟩ : ∃ x : L, x ∉ Submodule.span K (Set.range l) := by
    by_contra! hall
    apply hne
    rw [eq_top_iff]
    intro y _
    exact hall y
  refine ⟨x, LinearIndependent.finCons' x l hs fun c y hy hcy ↦ ?_⟩
  by_contra hc
  apply hx
  have hcx : c • x = -y := eq_neg_of_add_eq_zero_left hcy
  have hx_eq : x = c⁻¹ • (-y) := by
    rw [← hcx, inv_smul_smul₀ hc]
  rw [hx_eq]
  exact Submodule.smul_mem _ _ (Submodule.neg_mem _ hy)

/-- **Constructing a basis on `Fin (n + 1)` by extending a linearly independent `Fin n`-tuple**
(`arXiv:2505.19975v1`, Section 5.1). -/
noncomputable def mkFinCons_from_linIndep {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    {n : ℕ} {l : Fin n → L} (hs : LinearIndependent K l) (ht : Module.finrank K L = n + 1) :
    Module.Basis (Fin (n + 1)) K L :=
  have _ : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  _root_.basisOfLinearIndependentOfCardEqFinrank
    (LinearIndependent.extend_fin_succ_fun hs ht).choose_spec
    (by rw [Fintype.card_fin, ht])

@[simp]
theorem mkFinCons_from_linIndep_zero {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    {n : ℕ} {l : Fin n → L} (hs : LinearIndependent K l) (ht : Module.finrank K L = n + 1) :
    mkFinCons_from_linIndep hs ht 0 = (LinearIndependent.extend_fin_succ_fun hs ht).choose := by
  simp [mkFinCons_from_linIndep]

@[simp]
theorem mkFinCons_from_linIndep_succ {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    {n : ℕ} {l : Fin n → L} (hs : LinearIndependent K l) (ht : Module.finrank K L = n + 1)
    (i : Fin n) :
    mkFinCons_from_linIndep hs ht i.succ = l i := by
  simp [mkFinCons_from_linIndep]

/-- The element prepended by `mkFinCons_from_linIndep` does not lie in the span of `l`. -/
theorem mkFinCons_from_linIndep_zero_not_mem_span {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] {n : ℕ} {l : Fin n → L} (hs : LinearIndependent K l)
    (ht : Module.finrank K L = n + 1) :
    mkFinCons_from_linIndep hs ht 0 ∉ Submodule.span K (Set.range l) := by
  intro hmem
  let B := mkFinCons_from_linIndep hs ht
  have h0 : (B.repr (B 0)) 0 = 0 := by
    refine Submodule.span_induction (p := fun y _ ↦ (B.repr y) 0 = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨i, rfl⟩
      have hi : l i = B i.succ := (mkFinCons_from_linIndep_succ hs ht i).symm
      rw [hi, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i).symm]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro c x _ hx; simp [hx]
  have h1 : (B.repr (B 0)) 0 = 1 := by
    rw [Module.Basis.repr_self, Finsupp.single_eq_same]
  exact one_ne_zero (h1.symm.trans h0)

/-! ### Section 5.2: Lemmas about Lie Algebras -/

namespace LieIdeal

variable {K L L' : Type*} [CommRing K] [LieRing L] [LieRing L'] [LieAlgebra K L] [LieAlgebra K L']

/-- **Pushforward of a Lie ideal under a surjective Lie homomorphism as a submodule**
(`arXiv:2505.19975v1`, Section 5.2). -/
theorem map_eq_image_of_surj {f : L →ₗ⁅K⁆ L'} (h : Function.Surjective f) (I : LieIdeal K L) :
    (LieIdeal.map f I).toSubmodule = Submodule.map f.toLinearMap I.toSubmodule :=
  LieIdeal.coe_map_of_surjective h

/-- **Pushforward of a Lie ideal under a surjective Lie homomorphism as a Lie subalgebra**
(`arXiv:2505.19975v1`, Section 5.2). -/
theorem map_eq_image_of_surj' {f : L →ₗ⁅K⁆ L'} (h : Function.Surjective f) (I : LieIdeal K L) :
    (LieIdeal.map f I).toLieSubalgebra = LieSubalgebra.map f I.toLieSubalgebra := by
  ext x
  rw [LieIdeal.mem_toLieSubalgebra, ← LieSubmodule.mem_toSubmodule,
    LieIdeal.coe_map_of_surjective h, Submodule.mem_map, LieSubalgebra.mem_map]
  rfl

/-- **Pushforward of a Lie ideal under a surjective Lie homomorphism as a set**
(`arXiv:2505.19975v1`, Section 5.2). -/
theorem map_eq_image_of_surj'' {f : L →ₗ⁅K⁆ L'} (h : Function.Surjective f) (I : LieIdeal K L) :
    ((LieIdeal.map f I : LieIdeal K L') : Set L') = f '' (I : Set L) := by
  ext x
  change x ∈ (LieIdeal.map f I).toSubmodule ↔ x ∈ f '' (I : Set L)
  rw [LieIdeal.coe_map_of_surjective h, Submodule.mem_map]
  rfl

end LieIdeal

namespace LieEquiv

variable {K L L' : Type*} [CommRing K] [LieRing L] [LieRing L'] [LieAlgebra K L] [LieAlgebra K L']

/-- **Isomorphism between Lie ideals induced by an ambient Lie algebra isomorphism**
(`arXiv:2505.19975v1`, Section 5.2). -/
def ofIdeals (e : L ≃ₗ⁅K⁆ L') (I : LieIdeal K L) (I' : LieIdeal K L')
    (h : LieIdeal.map e.toLieHom I = I') :
    I ≃ₗ⁅K⁆ I' where
  toFun x := ⟨e x.1, h ▸ LieIdeal.mem_map x.2⟩
  invFun y :=
    ⟨e.symm y.1, by
      have hy : y.1 ∈ (LieIdeal.map e.toLieHom I).toSubmodule := by
        rw [h]
        exact y.2
      rw [LieIdeal.coe_map_of_surjective e.surjective, Submodule.mem_map] at hy
      obtain ⟨x, hx, hxe⟩ := hy
      have hx' : e.symm y.1 = x := by
        rw [← hxe]
        exact e.symm_apply_apply x
      rwa [hx']⟩
  left_inv x := by ext; exact e.symm_apply_apply x.1
  right_inv y := by ext; exact e.apply_symm_apply y.1
  map_add' x y := by ext; exact e.map_add x.1 y.1
  map_smul' c x := by ext; exact e.map_smul c x.1
  map_lie' {x y} := by ext; exact e.map_lie x.1 y.1

@[simp]
theorem coe_ofIdeals_apply (e : L ≃ₗ⁅K⁆ L') (I : LieIdeal K L) (I' : LieIdeal K L')
    (h : LieIdeal.map e.toLieHom I = I') (x : I) :
    (ofIdeals e I I' h x : L') = e x.1 := rfl

@[simp]
theorem coe_ofIdeals_symm_apply (e : L ≃ₗ⁅K⁆ L') (I : LieIdeal K L) (I' : LieIdeal K L')
    (h : LieIdeal.map e.toLieHom I = I') (y : I') :
    ((ofIdeals e I I' h).symm y : L) = e.symm y.1 := rfl

end LieEquiv

namespace Abelian

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- **For an abelian Lie algebra `L`, every linear endomorphism is a Lie derivation**
(`arXiv:2505.19975v1`, Section 5.2). This produces a canonical Lie algebra isomorphism
`Module.End K L ≃ₗ⁅K⁆ LieDerivation K L L`. -/
def DerivationOfLinearMap (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L]
    [IsLieAbelian L] :
    Module.End K L ≃ₗ⁅K⁆ LieDerivation K L L where
  toFun f :=
    { toLinearMap := f
      leibniz' := fun x y ↦ by simp [trivial_lie_zero] }
  invFun D := D.toLinearMap
  left_inv _ := rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  map_lie' {_ _} := by ext; rfl

@[simp]
theorem DerivationOfLinearMap_apply_coe (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L]
    [IsLieAbelian L] (f : Module.End K L) :
    (DerivationOfLinearMap K L f : L →ₗ[K] L) = f := rfl

@[simp]
theorem DerivationOfLinearMap_apply (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L]
    [IsLieAbelian L] (f : Module.End K L) (x : L) :
    DerivationOfLinearMap K L f x = f x := rfl

@[simp]
theorem DerivationOfLinearMap_symm_apply (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L]
    [IsLieAbelian L] (D : LieDerivation K L L) :
    (DerivationOfLinearMap K L).symm D = D.toLinearMap := rfl

end Abelian

namespace LieAlgebra

/-- **The commutator ideal `[L, L]`** (`arXiv:2505.19975v1`, Section 5.2), defined as the first
term `derivedSeries K L 1` of the derived series. -/
abbrev commutator (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L] : LieIdeal K L :=
  _root_.LieAlgebra.derivedSeries K L 1

section CommutatorBasic

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- **The commutator ideal is the linear span of all Lie brackets** (`arXiv:2505.19975v1`,
Section 5.2). -/
theorem commutator_eq_span :
    (commutator K L).toSubmodule = Submodule.span K {x : L | ∃ (y : L) (z : L), ⁅y, z⁆ = x} := by
  rw [commutator, _root_.LieAlgebra.derivedSeries_def,
    _root_.LieAlgebra.derivedSeriesOfIdeal_succ, _root_.LieAlgebra.derivedSeriesOfIdeal_zero,
    LieSubmodule.lieIdeal_oper_eq_linear_span']
  congr 1
  ext x
  simp

/-- Every Lie bracket `⁅y, z⁆` belongs to `commutator K L`. -/
theorem lie_mem_commutator (y z : L) : ⁅y, z⁆ ∈ commutator K L := by
  rw [← LieSubmodule.mem_toSubmodule, commutator_eq_span]
  exact Submodule.subset_span ⟨y, z, rfl⟩

/-- **A Lie algebra is abelian if and only if its commutator ideal is trivial.** -/
theorem abelian_iff_commutator_eq_bot :
    IsLieAbelian L ↔ commutator K L = ⊥ := by
  rw [commutator, _root_.LieAlgebra.derivedSeries_def,
    _root_.LieAlgebra.derivedSeriesOfIdeal_succ, _root_.LieAlgebra.derivedSeriesOfIdeal_zero,
    LieSubmodule.lie_eq_bot_iff]
  constructor
  · intro _ x _ y _
    exact trivial_lie_zero L L x y
  · intro h
    exact ⟨fun x y ↦ h x trivial y trivial⟩

end CommutatorBasic

/-- **A finite-dimensional Lie algebra over a field is abelian if and only if its commutator ideal
has dimension zero** (`arXiv:2505.19975v1`, Section 4.2). -/
theorem abelian_iff_dim_comm_zero {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] :
    IsLieAbelian L ↔ Module.finrank K (commutator K L) = 0 := by
  rw [abelian_iff_commutator_eq_bot (K := K), ← LieSubmodule.toSubmodule_eq_bot,
    ← Submodule.finrank_eq_zero (S := (commutator K L).toSubmodule)]
  rfl

/-- **Two elements with nonzero Lie bracket are linearly independent over a field**
(`arXiv:2505.19975v1`, Section 5.2). -/
lemma linearIndependent_of_bracket_ne_zero {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (X Y : L) (hXY : ⁅X, Y⁆ ≠ 0) :
    LinearIndependent K ![X, Y] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hg' : g 0 • X + g 1 • Y = 0 := by
    simpa [Fin.sum_univ_two] using hg
  fin_cases i
  · by_contra h0
    have hbr : ⁅g 0 • X + g 1 • Y, Y⁆ = 0 := by rw [hg', zero_lie]
    rw [add_lie, smul_lie, smul_lie, lie_self, smul_zero, add_zero, smul_eq_zero] at hbr
    exact hXY (hbr.resolve_left h0)
  · by_contra h1
    have hbr : ⁅X, g 0 • X + g 1 • Y⁆ = 0 := by rw [hg', lie_zero]
    rw [lie_add, lie_smul, lie_smul, lie_self, smul_zero, zero_add, smul_eq_zero] at hbr
    exact hXY (hbr.resolve_left h1)

/-- **A Lie algebra is solvable if an ideal and the corresponding quotient are both solvable**
(`arXiv:2505.19975v1`, Section 5.2). -/
theorem solvable_of_ideal_and_quot_solvable {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {I : LieIdeal R L}
    (quotsol : _root_.LieAlgebra.IsSolvable (L ⧸ I))
    (Isol : _root_.LieAlgebra.IsSolvable I) :
    _root_.LieAlgebra.IsSolvable L :=
  (_root_.LieAlgebra.isSolvable_iff_ideal_quotient I).mpr ⟨Isol, quotsol⟩

/-- **A Lie algebra with a solvable commutator ideal is solvable** (`arXiv:2505.19975v1`,
Section 4.1). -/
theorem solvable_of_commutator_solvable {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (h : _root_.LieAlgebra.IsSolvable (commutator R L)) :
    _root_.LieAlgebra.IsSolvable L := by
  obtain ⟨k, hk⟩ := (_root_.LieAlgebra.isSolvable_iff R (commutator R L)).mp h
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  rw [_root_.LieAlgebra.isSolvable_iff R L]
  refine ⟨k + 1, ?_⟩
  rw [_root_.LieAlgebra.derivedSeries_def, _root_.LieAlgebra.derivedSeriesOfIdeal_add]
  exact hk

section AdCommutator

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- **The restriction of the adjoint action `ad(x)` to the commutator ideal** (`arXiv:2505.19975v1`,
Section 4.2). -/
def adCommutator (x : L) : Module.End K (commutator K L) :=
  LieModule.toEnd K L (commutator K L) x

@[simp]
theorem coe_adCommutator_apply (x : L) (y : commutator K L) :
    (adCommutator x y : L) = ⁅x, (y : L)⁆ := rfl

end AdCommutator

end LieAlgebra

namespace LieEquiv

variable {K L L' : Type*} [CommRing K] [LieRing L] [LieRing L'] [LieAlgebra K L] [LieAlgebra K L']

/-- **A Lie algebra isomorphism maps the commutator ideal onto the commutator ideal**
(`arXiv:2505.19975v1`, Section 4.2 & 5.2). -/
theorem commutator_map (e : L ≃ₗ⁅K⁆ L') :
    LieIdeal.map e.toLieHom (LieAlgebra.commutator K L) = LieAlgebra.commutator K L' :=
  LieIdeal.derivedSeries_map_eq 1 e.surjective

/-- **A Lie algebra isomorphism restricts to an isomorphism between commutator ideals**
(`arXiv:2505.19975v1`, Section 5.2). -/
def commutator_equiv (e : L ≃ₗ⁅K⁆ L') :
    LieAlgebra.commutator K L ≃ₗ⁅K⁆ LieAlgebra.commutator K L' :=
  ofIdeals e (LieAlgebra.commutator K L) (LieAlgebra.commutator K L') (commutator_map e)

@[simp]
theorem coe_commutator_equiv_apply (e : L ≃ₗ⁅K⁆ L') (x : LieAlgebra.commutator K L) :
    (commutator_equiv e x : L') = e x.1 := rfl

@[simp]
theorem coe_commutator_equiv_symm_apply (e : L ≃ₗ⁅K⁆ L') (y : LieAlgebra.commutator K L') :
    ((commutator_equiv e).symm y : L) = e.symm y.1 := rfl

/-- **A Lie algebra isomorphism maps the center onto the center** (`arXiv:2505.19975v1`,
Section 5.2). -/
theorem center_map (e : L ≃ₗ⁅K⁆ L') :
    LieIdeal.map e.toLieHom (_root_.LieAlgebra.center K L) = _root_.LieAlgebra.center K L' := by
  ext y
  rw [← LieSubmodule.mem_toSubmodule, LieIdeal.coe_map_of_surjective e.surjective,
    Submodule.mem_map]
  simp only [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
  constructor
  · rintro ⟨x, hx, rfl⟩ z
    obtain ⟨w, rfl⟩ := e.surjective z
    change ⁅e w, e x⁆ = 0
    rw [← e.map_lie, hx w, map_zero]
  · intro hy
    refine ⟨e.symm y, fun x ↦ ?_, e.apply_symm_apply y⟩
    have h0 : e ⁅x, e.symm y⁆ = 0 := by
      rw [e.map_lie, e.apply_symm_apply, hy (e x)]
    exact e.injective (h0.trans (map_zero e).symm)

/-- **A Lie algebra isomorphism restricts to an isomorphism between centers.** -/
def center_equiv (e : L ≃ₗ⁅K⁆ L') :
    _root_.LieAlgebra.center K L ≃ₗ⁅K⁆ _root_.LieAlgebra.center K L' :=
  ofIdeals e (_root_.LieAlgebra.center K L) (_root_.LieAlgebra.center K L') (center_map e)

/-- **A Lie algebra isomorphism preserves the 2-step nilpotency inclusion
`center K L ≤ commutator K L`** (`arXiv:2505.19975v1`, Section 4.2). -/
theorem center_le_commutator_iff (e : L ≃ₗ⁅K⁆ L') :
    _root_.LieAlgebra.center K L ≤ LieAlgebra.commutator K L ↔
      _root_.LieAlgebra.center K L' ≤ LieAlgebra.commutator K L' := by
  constructor
  · intro h y hy
    have hmap : _root_.LieAlgebra.center K L' ≤ LieAlgebra.commutator K L' := by
      rw [← center_map e, ← commutator_map e]
      exact LieIdeal.map_mono h
    exact hmap hy
  · intro h x hx
    have hmap : _root_.LieAlgebra.center K L ≤ LieAlgebra.commutator K L := by
      rw [← center_map e.symm, ← commutator_map e.symm]
      exact LieIdeal.map_mono h
    exact hmap hx

/-- **Compatibility of `adCommutator` with a Lie algebra isomorphism** (`arXiv:2505.19975v1`,
Section 4.2). -/
theorem adCommutator_conj (e : L ≃ₗ⁅K⁆ L') (x : L) :
    LieAlgebra.adCommutator (e x) =
      (commutator_equiv e).toLinearEquiv.toLinearMap ∘ₗ
        LieAlgebra.adCommutator x ∘ₗ
        (commutator_equiv e).symm.toLinearEquiv.toLinearMap := by
  ext y
  change ⁅e x, y.1⁆ = e ⁅x, e.symm y.1⁆
  rw [e.map_lie, e.apply_symm_apply]

end LieEquiv

namespace LieAlgebra

variable {K L L' : Type*} [CommRing K] [LieRing L] [LieRing L'] [LieAlgebra K L] [LieAlgebra K L']

/-- **Isomorphic Lie algebras have commutator ideals of the same dimension**
(`arXiv:2505.19975v1`, Section 4.2). -/
theorem dim_commutator_eq_of_lieEquiv (e : L ≃ₗ⁅K⁆ L') :
    Module.finrank K (commutator K L) = Module.finrank K (commutator K L') :=
  (LieEquiv.commutator_equiv e).toLinearEquiv.finrank_eq

/-- **Isomorphic Lie algebras have centers of the same dimension.** -/
theorem dim_center_eq_of_lieEquiv (e : L ≃ₗ⁅K⁆ L') :
    Module.finrank K (_root_.LieAlgebra.center K L) =
      Module.finrank K (_root_.LieAlgebra.center K L') :=
  (LieEquiv.center_equiv e).toLinearEquiv.finrank_eq

end LieAlgebra

end Papers.arxiv_2505_19975
