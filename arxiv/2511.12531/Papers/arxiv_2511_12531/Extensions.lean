module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu A. Le, Hoa Q. Duong, Tuan A. Nguyen,
   "Complete and cocomplete Lie algebras with injective and projective properties",
   arXiv:2511.12531, https://arxiv.org/abs/2511.12531v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.OuterDerivation.Characteristic
public import Mathlib.Algebra.Lie.Extension
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.Algebra.Lie.Semisimple.Basic

import PaperLib.Algebra.Lie.OuterDerivation.Complete
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Solvable
import TauCeti.Algebra.Lie.Extension.Basic
import TauCeti.Algebra.Lie.LeviDecomposition.Solvable

/-!
# Extensions of Lie Algebras, Splitting Criteria, and Levi Sections

This module formalizes Section 2 of `arXiv:2511.12531`:

1. **Extensions and equivalence** (`trivialExtension`, `ExtensionEquiv`, `AreEquivalentExtensions`,
   `IsTrivialExtension`): the trivial extension `0 → A → A × C → C → 0` and equivalence of short
   exact sequences of Lie algebras.
2. **Lie module actions and splitting criteria** (`semiDirectSumExtension`, `inducedAction`,
   `semiDirectSumEquivOfSection`, `SplitsSemiTrivially`, `SplitsTrivially`,
   `splitsTrivially_iff_exists_retraction`, `splitsTrivially_iff_exists_section_trivial`):
   characterizations of trivial and semi-trivial splitting (Remark 2.4, Proposition 2.5,
   Definition 2.6, Remark 2.7), including specialization to central extensions.
3. **Levi sections and complete-kernel splitting** (`exists_section_of_isSemisimple`,
   `splitsTrivially_of_isComplete`): Proposition 2.8 (Levi's theorem for surjections onto a
   semisimple Lie algebra) and the theorem that every extension by a complete Lie algebra splits
   trivially.

## Main declarations

* `Papers.arxiv_2511_12531.trivialExtension`, `Papers.arxiv_2511_12531.ExtensionEquiv`,
  `Papers.arxiv_2511_12531.IsTrivialExtension`
* `Papers.arxiv_2511_12531.semiDirectSumExtension`, `Papers.arxiv_2511_12531.inducedAction`,
  `Papers.arxiv_2511_12531.SplitsSemiTrivially`, `Papers.arxiv_2511_12531.SplitsTrivially`
* `Papers.arxiv_2511_12531.splitsTrivially_iff_exists_retraction`,
  `Papers.arxiv_2511_12531.splitsTrivially_iff_exists_section_trivial`
* `Papers.arxiv_2511_12531.exists_section_of_isSemisimple`,
  `Papers.arxiv_2511_12531.splitsTrivially_of_isComplete`

## Source correspondence

* `ArXiv_Version.tex`: Definitions `TE1`, `DEE`, `D113`, `DSE`; Remarks `R114`, `R123`;
  Propositions `P121` (`P25-1`, `P25-2`, `P25-3`), `P124` (Levi).

## Formalization Notes

* `splitsTrivially_of_isComplete` shows that every extension by a complete Lie algebra splits
  trivially, refuting the unrestricted statement of Theorem 1(2) (`ArXiv_Version.tex:114-115`).
-/

public section

namespace Papers.arxiv_2511_12531

open LieAlgebra

section ExtensionDefs

variable (R : Type*) [CommRing R]
variable (A : Type*) [LieRing A] [LieAlgebra R A]
variable (C : Type*) [LieRing C] [LieAlgebra R C]

/-- The trivial Lie algebra extension `0 → A → A × C → C → 0` given by the canonical embedding
`LieHom.inl` and projection `LieHom.snd` (Definition 2.1(2)). -/
@[expose] def trivialExtension : LieAlgebra.Extension R A C where
  L := A × C
  instLieRing := inferInstance
  instLieAlgebra := inferInstance
  incl := LieHom.inl R A C
  proj := LieHom.snd R A C
  IsExtension :=
    { ker_eq_bot := (LieHom.ker_eq_bot (LieHom.inl R A C)).mpr LieHom.inl_injective
      range_eq_top := (LieHom.range_eq_top (LieHom.snd R A C)).mpr LieHom.snd_surjective
      exact := (LieHom.range_inl R A C).symm ▸ rfl }

@[simp]
theorem trivialExtension_L : (trivialExtension R A C).L = (A × C) := rfl

@[simp]
theorem trivialExtension_incl : (trivialExtension R A C).incl = LieHom.inl R A C := rfl

@[simp]
theorem trivialExtension_proj : (trivialExtension R A C).proj = LieHom.snd R A C := rfl

variable {R A C}

/-- An equivalence between two Lie algebra extensions `E₁` and `E₂` of `C` by `A` is a Lie
algebra isomorphism `E₁.L ≃ₗ⁅R⁆ E₂.L` commuting with inclusions and projections (Definition 2.2). -/
@[ext]
structure ExtensionEquiv (E₁ E₂ : LieAlgebra.Extension R A C) where
  /-- The underlying Lie algebra isomorphism `E₁.L ≃ₗ⁅R⁆ E₂.L`. -/
  equiv : E₁.L ≃ₗ⁅R⁆ E₂.L
  /-- Compatibility with the inclusions `A → E₁.L` and `A → E₂.L`. -/
  comp_incl : equiv.toLieHom.comp E₁.incl = E₂.incl
  /-- Compatibility with the projections `E₁.L → C` and `E₂.L → C`. -/
  proj_comp : E₂.proj.comp equiv.toLieHom = E₁.proj

/-- Identity extension equivalence. -/
def ExtensionEquiv.refl (E : LieAlgebra.Extension R A C) : ExtensionEquiv E E where
  equiv := LieEquiv.refl
  comp_incl := rfl
  proj_comp := rfl

/-- Inverse of an extension equivalence. -/
def ExtensionEquiv.symm {E₁ E₂ : LieAlgebra.Extension R A C}
    (e : ExtensionEquiv E₁ E₂) : ExtensionEquiv E₂ E₁ where
  equiv := e.equiv.symm
  comp_incl := by
    ext a
    apply e.equiv.injective
    have h := DFunLike.congr_fun e.comp_incl a
    change e.equiv (e.equiv.symm (E₂.incl a)) = e.equiv (E₁.incl a)
    rw [LieEquiv.apply_symm_apply]
    exact h.symm
  proj_comp := by
    ext x
    have h := DFunLike.congr_fun e.proj_comp (e.equiv.symm x)
    change E₁.proj (e.equiv.symm x) = E₂.proj x
    rw [← h]
    simp

/-- Composition of extension equivalences. -/
def ExtensionEquiv.trans {E₁ E₂ E₃ : LieAlgebra.Extension R A C}
    (e₁ : ExtensionEquiv E₁ E₂) (e₂ : ExtensionEquiv E₂ E₃) : ExtensionEquiv E₁ E₃ where
  equiv := e₁.equiv.trans e₂.equiv
  comp_incl := by
    ext a
    change e₂.equiv ((e₁.equiv.toLieHom.comp E₁.incl) a) = E₃.incl a
    rw [e₁.comp_incl]
    exact DFunLike.congr_fun e₂.comp_incl a
  proj_comp := by
    ext x
    change (E₃.proj.comp e₂.equiv.toLieHom) (e₁.equiv x) = E₁.proj x
    rw [e₂.proj_comp]
    exact DFunLike.congr_fun e₁.proj_comp x

/-- Two extensions of `C` by `A` are equivalent if there exists an `ExtensionEquiv` between
them (Definition 2.2). -/
def AreEquivalentExtensions (E₁ E₂ : LieAlgebra.Extension R A C) : Prop :=
  Nonempty (ExtensionEquiv E₁ E₂)

theorem areEquivalentExtensions_def (E₁ E₂ : LieAlgebra.Extension R A C) :
    AreEquivalentExtensions E₁ E₂ = Nonempty (ExtensionEquiv E₁ E₂) := by rfl

theorem areEquivalentExtensions_refl (E : LieAlgebra.Extension R A C) :
    AreEquivalentExtensions E E := ⟨ExtensionEquiv.refl E⟩

theorem areEquivalentExtensions_symm {E₁ E₂ : LieAlgebra.Extension R A C}
    (h : AreEquivalentExtensions E₁ E₂) : AreEquivalentExtensions E₂ E₁ :=
  ⟨h.some.symm⟩

theorem areEquivalentExtensions_trans {E₁ E₂ E₃ : LieAlgebra.Extension R A C}
    (h₁ : AreEquivalentExtensions E₁ E₂) (h₂ : AreEquivalentExtensions E₂ E₃) :
    AreEquivalentExtensions E₁ E₃ :=
  ⟨h₁.some.trans h₂.some⟩

/-- An extension is a trivial extension if it is equivalent to `trivialExtension R A C`
(Definition 2.2). -/
def IsTrivialExtension (E : LieAlgebra.Extension R A C) : Prop :=
  AreEquivalentExtensions E (trivialExtension R A C)

theorem isTrivialExtension_def (E : LieAlgebra.Extension R A C) :
    IsTrivialExtension E = AreEquivalentExtensions E (trivialExtension R A C) := by rfl

/-- The semidirect-sum extension `0 → A → A ⋊⁅ψ⁆ C → C → 0` induced by `ψ : C →ₗ⁅R⁆ Der(A)`
(Definition 2.3 and Remark 2.4). -/
@[expose] def semiDirectSumExtension (ψ : C →ₗ⁅R⁆ LieDerivation R A A) :
    LieAlgebra.Extension R A C where
  L := A ⋊⁅ψ⁆ C
  instLieRing := inferInstance
  instLieAlgebra := inferInstance
  incl := SemiDirectSum.inl ψ
  proj := SemiDirectSum.projr ψ
  IsExtension :=
    { ker_eq_bot := (LieHom.ker_eq_bot (SemiDirectSum.inl ψ)).mpr (SemiDirectSum.inl_injective ψ)
      range_eq_top := (LieHom.range_eq_top (SemiDirectSum.projr ψ)).mpr
        (SemiDirectSum.projr_surjective ψ)
      exact := by
        ext ⟨a, c⟩
        simp only [LieHom.mem_range]
        constructor
        · rintro ⟨a', ha'⟩
          rw [← ha']
          rfl
        · intro hc
          refine ⟨a, ?_⟩
          have hc0 : c = 0 := hc
          ext
          · rfl
          · exact hc0.symm }

@[simp]
theorem semiDirectSumExtension_L (ψ : C →ₗ⁅R⁆ LieDerivation R A A) :
    (semiDirectSumExtension ψ).L = (A ⋊⁅ψ⁆ C) := rfl

@[simp]
theorem semiDirectSumExtension_incl (ψ : C →ₗ⁅R⁆ LieDerivation R A A) :
    (semiDirectSumExtension ψ).incl = SemiDirectSum.inl ψ := rfl

@[simp]
theorem semiDirectSumExtension_proj (ψ : C →ₗ⁅R⁆ LieDerivation R A A) :
    (semiDirectSumExtension ψ).proj = SemiDirectSum.projr ψ := rfl

/-- A semidirect-sum extension with zero action `ψ = 0` is trivial. -/
theorem isTrivialExtension_semiDirectSum_zero :
    IsTrivialExtension (semiDirectSumExtension (0 : C →ₗ⁅R⁆ LieDerivation R A A)) := by
  let e : (A ⋊⁅(0 : C →ₗ⁅R⁆ LieDerivation R A A)⁆ C) ≃ₗ⁅R⁆ A × C :=
    { toFun := fun p ↦ (p.left, p.right)
      invFun := fun q ↦ ⟨q.1, q.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {p₁ p₂} ↦ by
        simp only [SemiDirectSum.lie_eq_mk, zero_apply, LieDerivation.zero_apply, add_zero,
          sub_zero, LieAlgebra.Prod.bracket_apply]
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨⟨e, ?_, ?_⟩⟩
  · exact LieHom.ext fun a ↦ Prod.ext rfl rfl
  · exact LieHom.ext fun _ ↦ rfl

end ExtensionDefs

section SplittingCriteria

variable {R : Type*} [CommRing R]
variable {A : Type*} [LieRing A] [LieAlgebra R A]
variable {C : Type*} [LieRing C] [LieAlgebra R C]

/-- Given a Lie section `q : C →ₗ⁅R⁆ E.L` of `E.proj`, the induced action
`ρ_q : C →ₗ⁅R⁆ LieDerivation R A A` satisfies `E.incl (ρ_q c a) = ⁅q c, E.incl a⁆`
(Remark 2.4(3)). -/
noncomputable def inducedAction (E : LieAlgebra.Extension R A C) (q : C →ₗ⁅R⁆ E.L) :
    C →ₗ⁅R⁆ LieDerivation R A A where
  toFun c :=
    { toFun := fun a ↦ E.toKer.symm ⟨⁅q c, E.incl a⁆, E.lie_incl_mem_ker (q c) a⟩
      map_add' := fun a₁ a₂ ↦ by
        apply E.incl_injective
        simp [lie_add]
      map_smul' := fun r a ↦ by
        apply E.incl_injective
        simp [lie_smul]
      leibniz' := fun a₁ a₂ ↦ by
        apply E.incl_injective
        have h (x : A) :
            E.incl (E.toKer.symm ⟨⁅q c, E.incl x⁆, E.lie_incl_mem_ker (q c) x⟩) =
              ⁅q c, E.incl x⁆ := E.incl_toKer_symm _
        calc
          E.incl (E.toKer.symm ⟨⁅q c, E.incl ⁅a₁, a₂⁆⁆, E.lie_incl_mem_ker (q c) ⁅a₁, a₂⁆⟩)
            = ⁅q c, E.incl ⁅a₁, a₂⁆⁆ := h ⁅a₁, a₂⁆
          _ = ⁅q c, ⁅E.incl a₁, E.incl a₂⁆⁆ := by rw [LieHom.map_lie]
          _ = ⁅⁅q c, E.incl a₁⁆, E.incl a₂⁆ + ⁅E.incl a₁, ⁅q c, E.incl a₂⁆⁆ :=
              leibniz_lie _ _ _
          _ = ⁅E.incl a₁, ⁅q c, E.incl a₂⁆⁆ - ⁅E.incl a₂, ⁅q c, E.incl a₁⁆⁆ := by
              rw [← lie_skew (E.incl a₂) ⁅q c, E.incl a₁⁆]; abel
          _ = ⁅E.incl a₁, E.incl (E.toKer.symm ⟨⁅q c, E.incl a₂⁆, _⟩)⁆ -
              ⁅E.incl a₂, E.incl (E.toKer.symm ⟨⁅q c, E.incl a₁⁆, _⟩)⁆ := by
              rw [h a₂, h a₁]
          _ = E.incl (⁅a₁, E.toKer.symm ⟨⁅q c, E.incl a₂⁆, _⟩⁆ -
              ⁅a₂, E.toKer.symm ⟨⁅q c, E.incl a₁⁆, _⟩⁆) := by
              rw [map_sub, LieHom.map_lie, LieHom.map_lie] }
  map_add' c₁ c₂ := by
    ext a
    apply E.incl_injective
    simp [add_lie]
  map_smul' r c := by
    ext a
    apply E.incl_injective
    simp [smul_lie]
  map_lie' {c₁ c₂} := by
    ext a
    apply E.incl_injective
    simp only [LieDerivation.commutator_apply, LieDerivation.mk_coe, LinearMap.coe_mk,
      AddHom.coe_mk, LieAlgebra.Extension.incl_toKer_symm, LieHom.map_lie, map_sub]
    rw [lie_lie]

@[simp]
theorem incl_inducedAction (E : LieAlgebra.Extension R A C) (q : C →ₗ⁅R⁆ E.L) (c : C) (a : A) :
    E.incl (inducedAction E q c a) = ⁅q c, E.incl a⁆ :=
  E.incl_toKer_symm ⟨⁅q c, E.incl a⁆, E.lie_incl_mem_ker (q c) a⟩

/-- When an extension `E` admits a Lie section `q : C →ₗ⁅R⁆ E.L`, `E` is equivalent to the
semidirect-sum extension `semiDirectSumExtension (inducedAction E q)` (Remark 2.4(3),
Definition 2.6(1)). -/
noncomputable def semiDirectSumEquivOfSection (E : LieAlgebra.Extension R A C)
    (q : C →ₗ⁅R⁆ E.L) (hq : E.proj.comp q = LieHom.id) :
    ExtensionEquiv (semiDirectSumExtension (inducedAction E q)) E := by
  let g : (A ⋊⁅inducedAction E q⁆ C) →ₗ⁅R⁆ E.L :=
    { toFun := fun p ↦ E.incl p.left + q p.right
      map_add' := fun p₁ p₂ ↦ by
        simp only [SemiDirectSum.add_eq_mk, map_add]
        abel
      map_smul' := fun r p ↦ by
        simp only [SemiDirectSum.smul_eq_mk, RingHom.id_apply, map_smul, smul_add]
      map_lie' := fun {p₁ p₂} ↦ by
        simp only [SemiDirectSum.lie_eq_mk, map_add, LieHom.map_lie, map_sub, incl_inducedAction,
          add_lie, lie_add]
        have hskew : ⁅E.incl p₁.left, q p₂.right⁆ = -⁅q p₂.right, E.incl p₁.left⁆ :=
          (lie_skew _ _).symm
        rw [hskew]
        abel }
  have hginj : Function.Injective g := by
    intro p₁ p₂ hp
    have hproj : E.proj (g p₁) = E.proj (g p₂) := congrArg E.proj hp
    have hq1 := DFunLike.congr_fun hq p₁.right
    have hq2 := DFunLike.congr_fun hq p₂.right
    have hp_right : p₁.right = p₂.right := by
      have h1 : E.proj (E.incl p₁.left + q p₁.right) = p₁.right := by
        rw [map_add, E.proj_incl, zero_add]
        exact hq1
      have h2 : E.proj (E.incl p₂.left + q p₂.right) = p₂.right := by
        rw [map_add, E.proj_incl, zero_add]
        exact hq2
      exact h1.symm.trans (hproj.trans h2)
    have hincl : E.incl p₁.left = E.incl p₂.left := by
      have h1 : E.incl p₁.left + q p₁.right = E.incl p₂.left + q p₂.right := hp
      rw [hp_right] at h1
      exact add_right_cancel h1
    ext
    · exact E.incl_injective hincl
    · exact hp_right
  have hgsurj : Function.Surjective g := by
    intro x
    have hker : x - q (E.proj x) ∈ E.proj.ker := by
      rw [LieHom.mem_ker, map_sub]
      change E.proj x - (E.proj.comp q) (E.proj x) = 0
      rw [hq, LieHom.id_apply, sub_self]
    have hrange : x - q (E.proj x) ∈ E.incl.range := E.IsExtension.exact ▸ hker
    obtain ⟨a, ha⟩ := hrange
    have ha' : E.incl a = x - q (E.proj x) := ha
    exact ⟨⟨a, E.proj x⟩, by change E.incl a + q (E.proj x) = x; rw [ha', sub_add_cancel]⟩
  refine ⟨LieEquiv.ofBijective g ⟨hginj, hgsurj⟩, ?_, ?_⟩
  · ext a
    change E.incl a + q 0 = E.incl a
    rw [map_zero, add_zero]
  · ext p
    change E.proj (E.incl p.left + q p.right) = p.right
    rw [map_add, E.proj_incl, zero_add]
    exact DFunLike.congr_fun hq p.right

/-- An extension `0 → A → E.L → C → 0` splits semi-trivially (or splits) if `E.proj` admits a
Lie algebra right inverse `q : C →ₗ⁅R⁆ E.L` (Definition 2.6(1)). -/
def SplitsSemiTrivially (E : LieAlgebra.Extension R A C) : Prop :=
  ∃ q : C →ₗ⁅R⁆ E.L, E.proj.comp q = LieHom.id

/-- An extension `0 → A → E.L → C → 0` splits trivially if it is a trivial extension
(Definition 2.6(2)). -/
def SplitsTrivially (E : LieAlgebra.Extension R A C) : Prop :=
  IsTrivialExtension E

theorem splitsTrivially_def (E : LieAlgebra.Extension R A C) :
    SplitsTrivially E = IsTrivialExtension E := by rfl

/-- If `E.L` is not isomorphic as an `R`-Lie algebra to `A × C`, then `E` does not split
trivially. -/
theorem not_splitsTrivially_of_isEmpty_lieEquiv (E : LieAlgebra.Extension R A C)
    (h : IsEmpty (E.L ≃ₗ⁅R⁆ A × C)) : ¬ SplitsTrivially E :=
  fun ⟨e⟩ ↦ h.false e.equiv

/-- If `E` splits semi-trivially, then `E` is equivalent to a semidirect-sum extension
(Definition 2.6(1)). -/
theorem areEquivalent_semiDirectSum_of_splitsSemiTrivially
    {E : LieAlgebra.Extension R A C} (h : SplitsSemiTrivially E) :
    ∃ ψ : C →ₗ⁅R⁆ LieDerivation R A A, AreEquivalentExtensions E (semiDirectSumExtension ψ) :=
  let ⟨q, hq⟩ := h
  ⟨inducedAction E q, ⟨(semiDirectSumEquivOfSection E q hq).symm⟩⟩

/-- **Proposition 2.5 (1 ↔ 2)**: an extension splits trivially if and only if `E.incl` has a Lie
algebra left inverse `r : E.L →ₗ⁅R⁆ A` (Remark 2.4(2), Proposition 2.5). -/
theorem splitsTrivially_iff_exists_retraction (E : LieAlgebra.Extension R A C) :
    SplitsTrivially E ↔ ∃ r : E.L →ₗ⁅R⁆ A, r.comp E.incl = LieHom.id := by
  constructor
  · rintro ⟨e⟩
    refine ⟨(LieHom.fst R A C).comp e.equiv.toLieHom, ?_⟩
    ext a
    change (e.equiv.toLieHom (E.incl a)).1 = a
    have h := DFunLike.congr_fun e.comp_incl a
    change e.equiv.toLieHom (E.incl a) = (a, 0) at h
    rw [h]
  · rintro ⟨r, hr⟩
    let f : E.L →ₗ⁅R⁆ A × C := r.prod E.proj
    have hfinj : Function.Injective f := by
      intro x y hxy
      rw [← sub_eq_zero]
      have hx : E.proj (x - y) = 0 := by
        have h := congrArg Prod.snd hxy
        simp only [f, LieHom.coe_prod, Function.prod_apply] at h
        rw [map_sub, h, sub_self]
      have hrange : x - y ∈ E.incl.range := E.IsExtension.exact ▸ LieHom.mem_ker.mpr hx
      obtain ⟨a, ha⟩ := hrange
      have ha' : E.incl a = x - y := ha
      have ha0 : a = 0 := by
        have h1 : r (E.incl a) = 0 := by
          rw [ha', map_sub]
          have h := congrArg Prod.fst hxy
          simp only [f, LieHom.coe_prod, Function.prod_apply] at h
          rw [h, sub_self]
        have h2 : (r.comp E.incl) a = a := DFunLike.congr_fun hr a
        exact h2.symm.trans h1
      rw [← ha', ha0, map_zero]
    have hfsurj : Function.Surjective f := by
      rintro ⟨a, c⟩
      obtain ⟨y, hy⟩ := E.proj_surjective c
      have hr_apply (z : A) : r (E.incl z) = z := DFunLike.congr_fun hr z
      refine ⟨y + E.incl (a - r y), Prod.ext ?_ ?_⟩
      · change r (y + E.incl (a - r y)) = a
        rw [map_add, hr_apply, add_sub_cancel]
      · simp [f, map_add, hy]
    let eL : E.L ≃ₗ⁅R⁆ (trivialExtension R A C).L := LieEquiv.ofBijective f ⟨hfinj, hfsurj⟩
    refine ⟨⟨eL, ?_, ?_⟩⟩
    · refine LieHom.ext fun a ↦ Prod.ext ?_ ?_
      · exact DFunLike.congr_fun hr a
      · exact E.proj_incl a
    · exact LieHom.ext fun _ ↦ rfl

/-- **Proposition 2.5 (1 ↔ 3)**: an extension splits trivially if and only if `E.proj` has a Lie
algebra right inverse `q : C →ₗ⁅R⁆ E.L` whose induced action `inducedAction E q` is trivial. -/
theorem splitsTrivially_iff_exists_section_trivial (E : LieAlgebra.Extension R A C) :
    SplitsTrivially E ↔
      ∃ q : C →ₗ⁅R⁆ E.L, E.proj.comp q = LieHom.id ∧ inducedAction E q = 0 := by
  constructor
  · rintro ⟨e⟩
    let g : E.L ≃ₗ⁅R⁆ A × C := e.equiv
    have hg_incl (a : A) : g (E.incl a) = (a, 0) := DFunLike.congr_fun e.comp_incl a
    have hg_proj (x : E.L) : (g x).2 = E.proj x := DFunLike.congr_fun e.proj_comp x
    let q : C →ₗ⁅R⁆ E.L := g.symm.toLieHom.comp (LieHom.inr R A C)
    refine ⟨q, ?_, ?_⟩
    · ext c
      have h := hg_proj (g.symm (0, c))
      rw [g.apply_symm_apply] at h
      exact h.symm
    · ext c a
      apply E.incl_injective
      rw [incl_inducedAction, zero_apply, LieDerivation.zero_apply, map_zero]
      apply g.injective
      rw [LieHom.map_lie, map_zero]
      change ⁅g (g.symm (0, c)), g (E.incl a)⁆ = 0
      rw [g.apply_symm_apply, hg_incl a]
      ext <;> simp
  · rintro ⟨q, hq, htriv⟩
    have e := semiDirectSumEquivOfSection E q hq
    have h0 : AreEquivalentExtensions (semiDirectSumExtension (inducedAction E q))
        (trivialExtension R A C) := by
      rw [htriv]
      exact isTrivialExtension_semiDirectSum_zero
    exact areEquivalentExtensions_trans ⟨e.symm⟩ h0

/-- Equivalent formulation of `splitsTrivially_iff_exists_section_trivial` in terms of
commutativity `⁅q c, E.incl a⁆ = 0` (Proposition 2.5(3)). -/
theorem splitsTrivially_iff_exists_section_bracket_zero (E : LieAlgebra.Extension R A C) :
    SplitsTrivially E ↔
      ∃ q : C →ₗ⁅R⁆ E.L, E.proj.comp q = LieHom.id ∧ ∀ c a, ⁅q c, E.incl a⁆ = 0 := by
  rw [splitsTrivially_iff_exists_section_trivial]
  refine exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h c a
    rw [← incl_inducedAction E q c a, h, zero_apply, LieDerivation.zero_apply, map_zero]
  · intro h
    ext c a
    apply E.incl_injective
    rw [incl_inducedAction, h c a, zero_apply, LieDerivation.zero_apply, map_zero]

/-- If `E` is a central extension (`E.incl.range ≤ center R E.L`) that splits semi-trivially,
then `E` splits trivially (Remark 2.4(3)). -/
theorem splitsTrivially_of_splitsSemiTrivially_of_central
    {E : LieAlgebra.Extension R A C} (hcent : E.incl.range ≤ LieAlgebra.center R E.L)
    (hsplit : SplitsSemiTrivially E) : SplitsTrivially E := by
  obtain ⟨q, hq⟩ := hsplit
  rw [splitsTrivially_iff_exists_section_bracket_zero]
  refine ⟨q, hq, fun c a ↦ ?_⟩
  have ha : E.incl a ∈ LieAlgebra.center R E.L := hcent ⟨a, rfl⟩
  exact (LieModule.mem_maxTrivSubmodule R E.L E.L _).mp ha (q c)

end SplittingCriteria

section LeviAndComplete

/-- **Proposition 2.8 (Levi's theorem for surjective Lie homomorphisms)**: over a field `K` of
characteristic zero, every surjective homomorphism `π : B →ₗ⁅K⁆ C` of finite-dimensional Lie
algebras onto a semisimple Lie algebra `C` admits a Lie algebra right inverse `q : C →ₗ⁅K⁆ B`. -/
theorem exists_section_of_isSemisimple
    {K : Type*} [Field K] [CharZero K]
    {B : Type*} [LieRing B] [LieAlgebra K B] [FiniteDimensional K B]
    {C : Type*} [LieRing C] [LieAlgebra K C] [FiniteDimensional K C] [IsSemisimple K C]
    (π : B →ₗ⁅K⁆ C) (hπ : Function.Surjective π) :
    ∃ q : C →ₗ⁅K⁆ B, π.comp q = LieHom.id := by
  classical
  have hrad : radical K B ≤ π.ker := by
    have : IsSolvable ((radical K B).map π) := LieIdeal.isSolvable_map π (radical K B) hπ
    have him : (radical K B).map π ≤ radical K C :=
      (LieAlgebra.LieIdeal.solvable_iff_le_radical K C ((radical K B).map π)).mp this
    rw [LieAlgebra.radical_eq_bot (R := K) (L := C), le_bot_iff] at him
    intro x hx
    rw [LieHom.mem_ker]
    have hx' : π x ∈ (radical K B).map π := LieIdeal.mem_map hx
    rwa [him, LieSubmodule.mem_bot] at hx'
  obtain ⟨S, hS⟩ := TauCeti.exists_leviComplement K B
  have hS_killing : IsKilling K S :=
    isKilling_of_equiv ((radical K B).quotientEquivOfIsCompl S hS)
  let πS : S →ₗ⁅K⁆ C := π.comp S.incl
  have hπS_surj : Function.Surjective πS := by
    intro c
    obtain ⟨b, rfl⟩ := hπ c
    have hmem : b ∈ (radical K B).toSubmodule ⊔ S.toSubmodule := by
      rw [hS.codisjoint.eq_top]
      exact Submodule.mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := Submodule.mem_sup.mp hmem
    refine ⟨⟨s, hs⟩, ?_⟩
    change π s = π (r + s)
    rw [map_add, LieHom.mem_ker.mp (hrad hr), zero_add]
  let K0 : LieIdeal K S := πS.ker
  let S' : LieIdeal K S := K0.killingCompl
  have hcompl : IsCompl K0 S' := K0.isCompl_killingCompl
  let projS' : S' →ₗ⁅K⁆ C := πS.comp S'.incl
  have hbij : Function.Bijective projS' := by
    refine ⟨?_, ?_⟩
    · rw [← LieHom.ker_eq_bot, eq_bot_iff]
      intro x hx
      rw [LieHom.mem_ker] at hx
      have hxK0 : (x : S) ∈ K0 := hx
      have hx_inf : (x : S) ∈ K0 ⊓ S' := ⟨hxK0, x.2⟩
      rw [hcompl.disjoint.eq_bot, LieSubmodule.mem_bot] at hx_inf
      exact Subtype.ext hx_inf
    · intro c
      obtain ⟨s, rfl⟩ := hπS_surj c
      have hs : s ∈ K0 ⊔ S' := by
        rw [hcompl.codisjoint.eq_top]
        exact LieSubmodule.mem_top s
      rw [LieSubmodule.mem_sup] at hs
      obtain ⟨k, hk, s', hs', rfl⟩ := hs
      refine ⟨⟨s', hs'⟩, ?_⟩
      change πS s' = πS (k + s')
      rw [map_add, LieHom.mem_ker.mp hk, zero_add]
  let e : C ≃ₗ⁅K⁆ S' := (LieEquiv.ofBijective projS' hbij).symm
  refine ⟨(S.incl.comp S'.incl).comp e.toLieHom, ?_⟩
  ext c
  change πS (S'.incl (e c)) = c
  exact (LieEquiv.ofBijective projS' hbij).apply_symm_apply c

/-- **Every extension by a complete Lie algebra splits trivially**: if `A` is a complete
`R`-Lie algebra, then every extension `0 → A → E.L → C → 0` splits trivially. In particular,
this shows that Theorem 1(2) of `arXiv:2511.12531` fails whenever `A` is complete. -/
theorem splitsTrivially_of_isComplete
    {R : Type*} [CommRing R]
    {A : Type*} [LieRing A] [LieAlgebra R A] [LieAlgebra.IsComplete R A]
    {C : Type*} [LieRing C] [LieAlgebra R C]
    (E : LieAlgebra.Extension R A C) : SplitsTrivially E := by
  classical
  let I : LieIdeal R E.L := E.proj.ker
  let eA : A ≃ₗ⁅R⁆ I := E.toKer
  have : LieAlgebra.IsComplete R I := (isComplete_congr R A eA).mp inferInstance
  let qC : I.centralizer →ₗ⁅R⁆ C := E.proj.comp I.centralizer.incl
  have hqC_bij : Function.Bijective qC := by
    refine ⟨?_, ?_⟩
    · rw [← LieHom.ker_eq_bot, eq_bot_iff]
      intro y hy
      rw [LieHom.mem_ker] at hy
      have hyI : (y : E.L) ∈ I := LieHom.mem_ker.mpr hy
      have hy_inf : (y : E.L) ∈ I ⊓ I.centralizer := ⟨hyI, y.2⟩
      rw [(I.isCompl_centralizer).disjoint.eq_bot, LieSubmodule.mem_bot] at hy_inf
      exact Subtype.ext hy_inf
    · intro c
      obtain ⟨x, rfl⟩ := E.proj_surjective c
      refine ⟨I.centralizerProj x, ?_⟩
      change E.proj (I.centralizerProj x : E.L) = E.proj x
      rw [I.coe_centralizerProj_apply, map_sub]
      have hzero : E.proj (I.completeProj x : E.L) = 0 := LieHom.mem_ker.mp (I.completeProj x).2
      rw [hzero, sub_zero]
  let eC : I.centralizer ≃ₗ⁅R⁆ C := LieEquiv.ofBijective qC hqC_bij
  let eProd : (↥I × ↥I.centralizer) ≃ₗ⁅R⁆ (A × C) :=
    { toLieHom := eA.symm.toLieHom.prodMap eC.toLieHom
      invFun := fun p ↦ (eA p.1, eC.symm p.2)
      left_inv := fun p ↦ Prod.ext (eA.apply_symm_apply p.1) (eC.symm_apply_apply p.2)
      right_inv := fun p ↦ Prod.ext (eA.symm_apply_apply p.1) (eC.apply_symm_apply p.2) }
  let f : E.L ≃ₗ⁅R⁆ (trivialExtension R A C).L :=
    I.completeProdCentralizerEquiv.symm.trans eProd
  refine ⟨⟨f, ?_, ?_⟩⟩
  · have hcomp (a : A) : I.completeProdCentralizerEquiv.symm (E.incl a) = (eA a, 0) := by
      apply I.completeProdCentralizerEquiv.injective
      change I.completeProdCentralizerEquiv (I.completeProdCentralizerEquiv.symm (E.incl a)) =
        I.completeProdCentralizerEquiv (eA a, 0)
      rw [LieEquiv.apply_symm_apply, LieIdeal.completeProdCentralizerEquiv_apply,
        LieSubmodule.coe_zero, add_zero]
      exact (E.coe_toKer a).symm
    refine LieHom.ext fun a ↦ Prod.ext ?_ ?_
    · change (eProd (I.completeProdCentralizerEquiv.symm (E.incl a))).1 = a
      rw [hcomp a]
      exact eA.symm_apply_apply a
    · change (eProd (I.completeProdCentralizerEquiv.symm (E.incl a))).2 = 0
      rw [hcomp a]
      exact map_zero eC
  · ext x
    change (eProd (I.completeProdCentralizerEquiv.symm x)).2 = E.proj x
    rw [I.completeProdCentralizerEquiv_symm_apply]
    change E.proj (I.centralizerProj x : E.L) = E.proj x
    rw [I.coe_centralizerProj_apply, map_sub, LieHom.mem_ker.mp (I.completeProj x).2, sub_zero]

end LeviAndComplete

end Papers.arxiv_2511_12531
