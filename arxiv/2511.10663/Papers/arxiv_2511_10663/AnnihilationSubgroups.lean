module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Puzio, Sam McCrosson, "Convolutions
   and Gaussians in Renormalization", arXiv:2511.10663 (v1), https://arxiv.org/abs/2511.10663.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2511_10663.SymmetricTensors
public import Papers.arxiv_2511_10663.OscillatorGroup
public import Papers.arxiv_2511_10663.OscillatorSubgroups

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Annihilation Subgroups and Sections of the Heisenberg Projection

This file formalizes Section 2.2 of Puzio and McCrosson, *Convolutions and Gaussians in
Renormalization* (`arXiv:2511.10663v1`): annihilation homomorphisms `An(C)` into `Heis V` and
`Osc V`, the characterization of sections `V* →* Heis V` of `heisProj`, the additive group
`ProjSection V` (`Γ(proj)`), the embedding `anSection : Sym2Tensor V →+ ProjSection V`, the
`GL(V)` action `actSec` by conjugation in `Osc V`, and the induced injective morphism of
semidirect products `glSymToGLSec : GL(V) ⋉ Sym₂(V) →* GL(V) ⋉ Γ(proj)`.

## Main declarations

* `anHeis`, `anOsc`, `anHeis_comm`, `anHeis_range_commutative`, `anOsc_range_commutative`
* `isSectionHom_iff_conds`, `mkSectionHom`, `ProjSection`, `anSection`, `anSectionEquivRange`
* `ofGL_mul_heis_mul_ofGL_inv`, `actSec`, `actSecAut`, `actSecHom`
* `anSection_actSym`, `anOsc_actSym_eq_conj`, `anOsc_range_conj`, `glSymToGLSec`

## Source correspondence

* Section 2.2 (`arXiv:2511.10663v1`, lines 366–570): `eq:aconds`, `eq:bconds`,
  `sumofsectionsdfn`, `lem:HomImg`, `sumofsectionsequality`, `def:ActSymSec`,
  `lem:ActSecAutomorphism`, `eq:ActSect`, `lem:conjugation`, `eq:naturality`.

## Formalization notes

* The prose remark after `lem:conjugation` (`main.tex` line 549) states unconditionally for all
  `C, C' ∈ Sym₂(V)` that `An(C)` and `An(C')` are conjugate in `Osc(V)`, whereas conjugation by
  `ofGL M` relates `An(C)` to `An(actSym M C)` (`anOsc_range_conj`).
-/

public section

namespace Papers.arxiv_2511_10663

section AnnihilationHomomorphisms

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Annihilation group homomorphism `An(C) : V* →* Heis V` associated to `C : Sym2Tensor V`,
sending `k` to `(k, C k, (1 / 2) * k C k)`. -/
noncomputable def anHeis (C : Sym2Tensor V) : Multiplicative (Module.Dual ℝ V) →* Heis V where
  toFun k := ⟨k.toAdd, C.toLin k.toAdd, (1 / 2 : ℝ) * C.toBilin k.toAdd k.toAdd⟩
  map_one' := by ext <;> simp
  map_mul' k₁ k₂ := by
    have hsymm : k₂.toAdd (C.toLin k₁.toAdd) = k₁.toAdd (C.toLin k₂.toAdd) := by
      rw [← C.toBilin_apply, C.toBilin_apply_symm]
    ext <;> [simp [toAdd_mul]; simp [toAdd_mul];
      (simp only [toAdd_mul, map_add, LinearMap.add_apply, Heis.mul_scalar,
        Sym2Tensor.toBilin_apply, hsymm]; ring)]

theorem anHeis_def (C : Sym2Tensor V) :
    ⇑(anHeis C) = fun k : Multiplicative (Module.Dual ℝ V) ↦
      (⟨k.toAdd, C.toLin k.toAdd, (1 / 2 : ℝ) * C.toBilin k.toAdd k.toAdd⟩ : Heis V) := by rfl
@[simp] theorem anHeis_apply (C : Sym2Tensor V) (k : Multiplicative (Module.Dual ℝ V)) :
    anHeis C k = ⟨k.toAdd, C.toLin k.toAdd, (1 / 2 : ℝ) * C.toBilin k.toAdd k.toAdd⟩ := by rfl
/-- `anHeis C` is a section of `heisProj : Heis V →* V*`. -/
theorem anHeis_isSection (C : Sym2Tensor V) (k : Multiplicative (Module.Dual ℝ V)) :
    heisProj (anHeis C k) = k := by simp
/-- `anHeis C` is injective for every `C : Sym2Tensor V`. -/
theorem anHeis_injective (C : Sym2Tensor V) : Function.Injective (anHeis C) :=
  fun _ _ h ↦ Multiplicative.ext (by simpa using congrArg Heis.dual h)

/-- Annihilation group homomorphism `V* →* Osc V` obtained as `ofHeis.comp (anHeis C)`. -/
noncomputable def anOsc (C : Sym2Tensor V) : Multiplicative (Module.Dual ℝ V) →* Osc V :=
  ofHeis.comp (anHeis C)

theorem anOsc_def (C : Sym2Tensor V) : anOsc C = ofHeis.comp (anHeis C) := by rfl
@[simp] theorem anOsc_apply (C : Sym2Tensor V) (k : Multiplicative (Module.Dual ℝ V)) :
    anOsc C k = ⟨1, k.toAdd, C.toLin k.toAdd, (1 / 2 : ℝ) * C.toBilin k.toAdd k.toAdd⟩ := by
  simp [anOsc]
/-- `anOsc C` is injective for every `C : Sym2Tensor V`. -/
theorem anOsc_injective (C : Sym2Tensor V) : Function.Injective (anOsc C) :=
  ofHeis_injective.comp (anHeis_injective C)

/-- Elements in the image of `anHeis C` commute pairwise. -/
theorem anHeis_comm (C : Sym2Tensor V) (k₁ k₂ : Multiplicative (Module.Dual ℝ V)) :
    anHeis C k₁ * anHeis C k₂ = anHeis C k₂ * anHeis C k₁ := by
  rw [← map_mul, mul_comm k₁ k₂, map_mul]
/-- The range of `anHeis C` is a commutative subgroup of `Heis V`. -/
theorem anHeis_range_commutative (C : Sym2Tensor V) : IsMulCommutative (anHeis C).range :=
  Subgroup.range_isMulCommutative (anHeis C)
/-- The range of `anOsc C` is a commutative subgroup of `Osc V`. -/
theorem anOsc_range_commutative (C : Sym2Tensor V) : IsMulCommutative (anOsc C).range :=
  Subgroup.range_isMulCommutative (anOsc C)

end AnnihilationHomomorphisms

section SectionCharacterization

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Characterization of sections `k ↦ (k, a k, b k)` into `Heis V` as group homomorphisms
(`eq:aconds` and `eq:bconds`). -/
theorem isSectionHom_iff_conds (a : Module.Dual ℝ V → V) (b : Module.Dual ℝ V → ℝ) :
    ((⟨0, a 0, b 0⟩ : Heis V) = 1 ∧
      ∀ k₁ k₂ : Module.Dual ℝ V,
        (⟨k₁ + k₂, a (k₁ + k₂), b (k₁ + k₂)⟩ : Heis V) =
          ⟨k₁, a k₁, b k₁⟩ * ⟨k₂, a k₂, b k₂⟩) ↔
      a 0 = 0 ∧ (∀ k₁ k₂, a (k₁ + k₂) = a k₁ + a k₂) ∧
        b 0 = 0 ∧ (∀ k₁ k₂, b (k₁ + k₂) = b k₁ + b k₂ + k₁ (a k₂)) := by
  constructor
  · rintro ⟨h0, hadd⟩
    exact ⟨congrArg Heis.vec h0, fun k₁ k₂ ↦ by simpa using congrArg Heis.vec (hadd k₁ k₂),
      congrArg Heis.scalar h0, fun k₁ k₂ ↦ by simpa using congrArg Heis.scalar (hadd k₁ k₂)⟩
  · rintro ⟨ha0, ha_add, hb0, hb_add⟩
    exact ⟨by ext <;> simp [ha0, hb0], fun k₁ k₂ ↦ by ext <;> simp [ha_add, hb_add]⟩

/-- Construct a section homomorphism `V* →* Heis V` of `heisProj` from an additive vector part
`a : V* →+ V` and a scalar part `b : V* → ℝ` satisfying `eq:bconds`. -/
def mkSectionHom (a : Module.Dual ℝ V →+ V) (b : Module.Dual ℝ V → ℝ)
    (hb0 : b 0 = 0) (hb_add : ∀ k₁ k₂, b (k₁ + k₂) = b k₁ + b k₂ + k₁ (a k₂)) :
    Multiplicative (Module.Dual ℝ V) →* Heis V where
  toFun k := ⟨k.toAdd, a k.toAdd, b k.toAdd⟩
  map_one' := by ext <;> simp [hb0]
  map_mul' k₁ k₂ := by ext <;> simp [toAdd_mul, hb_add]

theorem mkSectionHom_def (a : Module.Dual ℝ V →+ V) (b : Module.Dual ℝ V → ℝ)
    (hb0 : b 0 = 0) (hb_add : ∀ k₁ k₂, b (k₁ + k₂) = b k₁ + b k₂ + k₁ (a k₂)) :
    ⇑(mkSectionHom a b hb0 hb_add) =
      fun k ↦ (⟨k.toAdd, a k.toAdd, b k.toAdd⟩ : Heis V) := by rfl
@[simp] theorem mkSectionHom_apply (a : Module.Dual ℝ V →+ V) (b : Module.Dual ℝ V → ℝ)
    (hb0 : b 0 = 0) (hb_add : ∀ k₁ k₂, b (k₁ + k₂) = b k₁ + b k₂ + k₁ (a k₂))
    (k : Multiplicative (Module.Dual ℝ V)) :
    mkSectionHom a b hb0 hb_add k = ⟨k.toAdd, a k.toAdd, b k.toAdd⟩ := by rfl
/-- Every homomorphism built via `mkSectionHom` is a section of `heisProj`. -/
theorem mkSectionHom_isSection (a : Module.Dual ℝ V →+ V) (b : Module.Dual ℝ V → ℝ)
    (hb0 : b 0 = 0) (hb_add : ∀ k₁ k₂, b (k₁ + k₂) = b k₁ + b k₂ + k₁ (a k₂))
    (k : Multiplicative (Module.Dual ℝ V)) :
    heisProj (mkSectionHom a b hb0 hb_add k) = k := by simp

end SectionCharacterization

section SectionGroup

/-- The group `Γ(proj)` of group-homomorphism sections `V* →* Heis V` of `heisProj`. -/
@[ext]
structure ProjSection (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- Underlying group homomorphism `V* →* Heis V`. -/
  toFun : Multiplicative (Module.Dual ℝ V) →* Heis V
  /-- Section condition `heisProj (toFun k) = k`. -/
  proj_comp : ∀ k, heisProj (toFun k) = k

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

instance : CoeFun (ProjSection V) (fun _ ↦ Multiplicative (Module.Dual ℝ V) → Heis V) where
  coe s := s.toFun

@[simp] theorem ProjSection.toFun_dual (s : ProjSection V)
    (k : Multiplicative (Module.Dual ℝ V)) : (s.toFun k).dual = k.toAdd := by
  simpa [heisProj_apply] using congrArg Multiplicative.toAdd (s.proj_comp k)

/-- View a section `s : ProjSection V` as a group homomorphism `V* →* Osc V`. -/
def ProjSection.toOsc (s : ProjSection V) : Multiplicative (Module.Dual ℝ V) →* Osc V :=
  ofHeis.comp s.toFun

theorem ProjSection.toOsc_def (s : ProjSection V) : s.toOsc = ofHeis.comp s.toFun := by rfl
@[simp] theorem ProjSection.toOsc_apply (s : ProjSection V)
    (k : Multiplicative (Module.Dual ℝ V)) :
    s.toOsc k = ⟨1, k.toAdd, (s.toFun k).vec, (s.toFun k).scalar⟩ := by simp [ProjSection.toOsc]

/-- The additive vector part `a : V* →+ V` of a section `s : ProjSection V`. -/
def ProjSection.vecPart (s : ProjSection V) : Module.Dual ℝ V →+ V where
  toFun k := (s.toFun (Multiplicative.ofAdd k)).vec
  map_zero' := by simp
  map_add' k₁ k₂ := by simp

theorem ProjSection.vecPart_def (s : ProjSection V) :
    ⇑s.vecPart = fun k ↦ (s.toFun (Multiplicative.ofAdd k)).vec := by rfl
theorem ProjSection.vecPart_apply (s : ProjSection V) (k : Module.Dual ℝ V) :
    s.vecPart k = (s.toFun (Multiplicative.ofAdd k)).vec := by rfl

/-- The scalar part `b : V* → ℝ` of a section `s : ProjSection V`. -/
def ProjSection.scalarPart (s : ProjSection V) (k : Module.Dual ℝ V) : ℝ :=
  (s.toFun (Multiplicative.ofAdd k)).scalar

theorem ProjSection.scalarPart_def (s : ProjSection V) :
    s.scalarPart = fun k ↦ (s.toFun (Multiplicative.ofAdd k)).scalar := by rfl
theorem ProjSection.scalarPart_apply (s : ProjSection V) (k : Module.Dual ℝ V) :
    s.scalarPart k = (s.toFun (Multiplicative.ofAdd k)).scalar := by rfl
@[simp] theorem ProjSection.scalarPart_zero (s : ProjSection V) : s.scalarPart 0 = 0 := by
  simp [ProjSection.scalarPart]

/-- Cocycle additivity `eq:bconds` for `ProjSection.scalarPart`. -/
theorem ProjSection.scalarPart_add (s : ProjSection V) (k₁ k₂ : Module.Dual ℝ V) :
    s.scalarPart (k₁ + k₂) = s.scalarPart k₁ + s.scalarPart k₂ + k₁ (s.vecPart k₂) := by
  have h : (s.toFun (Multiplicative.ofAdd (k₁ + k₂))).scalar =
      (s.toFun (Multiplicative.ofAdd k₁) * s.toFun (Multiplicative.ofAdd k₂)).scalar := by
    rw [ofAdd_add, map_mul]
  simp [ProjSection.scalarPart, ProjSection.vecPart] at h ⊢

/-- Explicit tuple decomposition of `s.toFun (Multiplicative.ofAdd k)`. -/
theorem ProjSection.toFun_ofAdd (s : ProjSection V) (k : Module.Dual ℝ V) :
    s.toFun (Multiplicative.ofAdd k) = ⟨k, s.vecPart k, s.scalarPart k⟩ := by
  ext <;> [simp; rfl; rfl]

/-- Extensionality for `ProjSection V` in terms of `vecPart` and `scalarPart`. -/
theorem ProjSection.ext_parts {s₁ s₂ : ProjSection V}
    (hv : s₁.vecPart = s₂.vecPart) (hs : s₁.scalarPart = s₂.scalarPart) : s₁ = s₂ := by
  apply ProjSection.ext; apply MonoidHom.ext; intro k
  rw [← ofAdd_toAdd k, s₁.toFun_ofAdd, s₂.toFun_ofAdd,
    DFunLike.congr_fun hv k.toAdd, congrFun hs k.toAdd]

instance : Zero (ProjSection V) :=
  ⟨{ toFun := mkSectionHom (0 : Module.Dual ℝ V →+ V) (fun _ ↦ 0) rfl (fun _ _ ↦ by simp)
     proj_comp := fun k ↦ by simp }⟩

instance : Add (ProjSection V) :=
  ⟨fun s₁ s₂ ↦
    { toFun := mkSectionHom (s₁.vecPart + s₂.vecPart)
        (fun k ↦ s₁.scalarPart k + s₂.scalarPart k) (by simp) (fun k₁ k₂ ↦ by
          simp only [ProjSection.scalarPart_add, AddMonoidHom.add_apply, map_add]; ring)
      proj_comp := fun k ↦ by simp }⟩

instance : Neg (ProjSection V) :=
  ⟨fun s ↦
    { toFun := mkSectionHom (-s.vecPart) (fun k ↦ -s.scalarPart k) (by simp) (fun k₁ k₂ ↦ by
          simp only [ProjSection.scalarPart_add, AddMonoidHom.neg_apply, map_neg]; ring)
      proj_comp := fun k ↦ by simp }⟩

@[simp] theorem ProjSection.zero_vecPart : (0 : ProjSection V).vecPart = 0 := by ext k; rfl
@[simp] theorem ProjSection.zero_scalarPart : (0 : ProjSection V).scalarPart = 0 := by ext k; rfl
@[simp] theorem ProjSection.add_vecPart (s₁ s₂ : ProjSection V) :
    (s₁ + s₂).vecPart = s₁.vecPart + s₂.vecPart := by ext k; rfl
@[simp] theorem ProjSection.add_scalarPart (s₁ s₂ : ProjSection V) :
    (s₁ + s₂).scalarPart = s₁.scalarPart + s₂.scalarPart := by ext k; rfl
@[simp] theorem ProjSection.neg_vecPart (s : ProjSection V) : (-s).vecPart = -s.vecPart := by
  ext k; rfl
@[simp] theorem ProjSection.neg_scalarPart (s : ProjSection V) :
    (-s).scalarPart = -s.scalarPart := by ext k; rfl
@[simp] theorem ProjSection.zero_ofAdd (k : Module.Dual ℝ V) :
    (0 : ProjSection V).toFun (Multiplicative.ofAdd k) = ⟨k, 0, 0⟩ := by
  rw [ProjSection.toFun_ofAdd]; simp
@[simp] theorem ProjSection.add_ofAdd (s₁ s₂ : ProjSection V) (k : Module.Dual ℝ V) :
    (s₁ + s₂).toFun (Multiplicative.ofAdd k) =
      ⟨k, s₁.vecPart k + s₂.vecPart k, s₁.scalarPart k + s₂.scalarPart k⟩ := by
  rw [ProjSection.toFun_ofAdd]; simp
@[simp] theorem ProjSection.neg_ofAdd (s : ProjSection V) (k : Module.Dual ℝ V) :
    (-s).toFun (Multiplicative.ofAdd k) = ⟨k, -s.vecPart k, -s.scalarPart k⟩ := by
  rw [ProjSection.toFun_ofAdd]; simp

/-- `ProjSection V` forms an additive abelian group under pointwise addition of vector and
scalar parts (`sumofsectionsdfn`). -/
instance : AddCommGroup (ProjSection V) where
  add_assoc _ _ _ := by apply ProjSection.ext_parts <;> ext k <;> simp [add_assoc]
  zero_add _ := by apply ProjSection.ext_parts <;> ext k <;> simp
  add_zero _ := by apply ProjSection.ext_parts <;> ext k <;> simp
  neg_add_cancel _ := by apply ProjSection.ext_parts <;> ext k <;> simp
  add_comm _ _ := by apply ProjSection.ext_parts <;> ext k <;> simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem ProjSection.sub_vecPart (s₁ s₂ : ProjSection V) :
    (s₁ - s₂).vecPart = s₁.vecPart - s₂.vecPart := by
  rw [sub_eq_add_neg, ProjSection.add_vecPart, ProjSection.neg_vecPart, ← sub_eq_add_neg]
@[simp] theorem ProjSection.sub_scalarPart (s₁ s₂ : ProjSection V) :
    (s₁ - s₂).scalarPart = s₁.scalarPart - s₂.scalarPart := by
  rw [sub_eq_add_neg, ProjSection.add_scalarPart, ProjSection.neg_scalarPart, ← sub_eq_add_neg]

end

end SectionGroup

section AnSectionHom

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Additive group homomorphism `An : Sym2Tensor V →+ ProjSection V` (`lem:HomImg`). -/
noncomputable def anSection : Sym2Tensor V →+ ProjSection V where
  toFun C := ⟨anHeis C, anHeis_isSection C⟩
  map_zero' := by
    apply ProjSection.ext_parts <;> ext k
    · change (0 : Sym2Tensor V).toLin k = 0; simp
    · change (1 / 2 : ℝ) * (0 : Sym2Tensor V).toBilin k k = 0; simp
  map_add' C₁ C₂ := by
    apply ProjSection.ext_parts <;> ext k
    · change (C₁ + C₂).toLin k = C₁.toLin k + C₂.toLin k; simp
    · change (1 / 2 : ℝ) * (C₁ + C₂).toBilin k k =
        (1 / 2 : ℝ) * C₁.toBilin k k + (1 / 2 : ℝ) * C₂.toBilin k k; simp [mul_add]

theorem anSection_def :
    (anSection (V := V) : Sym2Tensor V → _) = fun C ↦ ⟨anHeis C, anHeis_isSection C⟩ := by rfl
@[simp] theorem anSection_toFun (C : Sym2Tensor V) : (anSection C).toFun = anHeis C := by rfl
@[simp] theorem anSection_vecPart (C : Sym2Tensor V) (k : Module.Dual ℝ V) :
    (anSection C).vecPart k = C.toLin k := by rfl
@[simp] theorem anSection_scalarPart (C : Sym2Tensor V) (k : Module.Dual ℝ V) :
    (anSection C).scalarPart k = (1 / 2 : ℝ) * C.toBilin k k := by rfl
theorem anSection_toOsc (C : Sym2Tensor V) : (anSection C).toOsc = anOsc C := by rfl

/-- Pointwise additivity `sumofsectionsequality`: `An(C₁ + C₂)(k) = [An(C₁) + An(C₂)](k)`. -/
theorem anSection_add_ofAdd (C₁ C₂ : Sym2Tensor V) (k : Module.Dual ℝ V) :
    (anSection (C₁ + C₂)).toFun (Multiplicative.ofAdd k) =
      (anSection C₁ + anSection C₂).toFun (Multiplicative.ofAdd k) := by rw [map_add]

/-- Injectivity of `anSection : Sym2Tensor V →+ ProjSection V` in finite dimensions
(`lem:HomImg`). -/
theorem anSection_injective [FiniteDimensional ℝ V] :
    Function.Injective (anSection (V := V)) := by
  intro C₁ C₂ h; apply Sym2Tensor.toLin_injective; ext k
  simpa only [anSection_vecPart] using DFunLike.congr_fun (congrArg ProjSection.vecPart h) k

/-- Group isomorphism between `Sym2Tensor V` and the range of `anSection` inside `ProjSection V`
(`lem:HomImg`). -/
noncomputable def anSectionEquivRange [FiniteDimensional ℝ V] :
    Sym2Tensor V ≃+ (anSection (V := V)).range :=
  AddMonoidHom.ofInjective (anSection_injective (V := V))

theorem anSectionEquivRange_def [FiniteDimensional ℝ V] :
    (anSectionEquivRange (V := V)) =
      AddMonoidHom.ofInjective (anSection_injective (V := V)) := by rfl
@[simp] theorem coe_anSectionEquivRange_apply [FiniteDimensional ℝ V] (C : Sym2Tensor V) :
    (anSectionEquivRange C : ProjSection V) = anSection C := by rfl

end AnSectionHom

section GLActionOnSections

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Conjugation of `h : Heis V` by `ofGL M` in `Osc V` agrees with `oscHeisAut V M`. -/
theorem ofGL_mul_ofHeis_mul_ofGL_inv (M : LinearMap.GeneralLinearGroup ℝ V) (h : Heis V) :
    ofGL M * ofHeis h * ofGL M⁻¹ = ofHeis (oscHeisAut V M h) := by ext <;> simp

/-- Explicit conjugation identity in `Osc V` (`lem:ActSecAutomorphism`):
`(M, 0, 0, 0) * (1, kM, a, b) * (M⁻¹, 0, 0, 0) = (1, k, Ma, b)`. -/
theorem ofGL_mul_heis_mul_ofGL_inv (M : LinearMap.GeneralLinearGroup ℝ V)
    (k : Module.Dual ℝ V) (a : V) (b : ℝ) :
    ofGL M * ofHeis ⟨dualRightAction k M, a, b⟩ * ofGL M⁻¹ = ofHeis ⟨k, M.val a, b⟩ := by
  ext <;> [simp; simp [← dualRightAction_mul]; simp; simp]

/-- Action `ActSec (M, s)` of `GL(V)` on `ProjSection V` (`def:ActSymSec`, `eq:ActSect`). -/
def actSec (M : LinearMap.GeneralLinearGroup ℝ V) (s : ProjSection V) : ProjSection V where
  toFun := (oscHeisAut V M).toMonoidHom.comp (s.toFun.comp (iglAut V M⁻¹).toMonoidHom)
  proj_comp k := by apply Multiplicative.ext; simp [← dualRightAction_mul]

theorem actSec_def (M : LinearMap.GeneralLinearGroup ℝ V) (s : ProjSection V) :
    actSec M s =
      { toFun := (oscHeisAut V M).toMonoidHom.comp (s.toFun.comp (iglAut V M⁻¹).toMonoidHom)
        proj_comp := fun k ↦ by apply Multiplicative.ext; simp [← dualRightAction_mul] } := by rfl

/-- Conjugation characterization `ActSec(M, s)(k) = ofGL M * s(kM) * ofGL M⁻¹` inside `Osc V`. -/
theorem ofHeis_actSec_ofAdd (M : LinearMap.GeneralLinearGroup ℝ V) (s : ProjSection V)
    (k : Module.Dual ℝ V) :
    ofHeis (actSec M s (Multiplicative.ofAdd k)) =
      ofGL M * s.toOsc (Multiplicative.ofAdd (dualRightAction k M)) * ofGL M⁻¹ := by
  change ofHeis ((actSec M s).toFun (Multiplicative.ofAdd k)) =
    ofGL M * ofHeis (s.toFun (Multiplicative.ofAdd (dualRightAction k M))) * ofGL M⁻¹
  rw [ofGL_mul_ofHeis_mul_ofGL_inv]; simp [actSec]

@[simp] theorem actSec_toFun (M : LinearMap.GeneralLinearGroup ℝ V) (s : ProjSection V)
    (k : Module.Dual ℝ V) :
    (actSec M s).toFun (Multiplicative.ofAdd k) =
      ⟨k, M.val (s.vecPart (dualRightAction k M)), s.scalarPart (dualRightAction k M)⟩ := by
  ext <;> [simp [actSec, ← dualRightAction_mul]; simp [actSec, ProjSection.vecPart];
    simp [actSec, ProjSection.scalarPart]]
@[simp] theorem actSec_vecPart (M : LinearMap.GeneralLinearGroup ℝ V) (s : ProjSection V)
    (k : Module.Dual ℝ V) :
    (actSec M s).vecPart k = M.val (s.vecPart (dualRightAction k M)) := by
  rw [ProjSection.vecPart_apply, actSec_toFun]
@[simp] theorem actSec_scalarPart (M : LinearMap.GeneralLinearGroup ℝ V) (s : ProjSection V)
    (k : Module.Dual ℝ V) :
    (actSec M s).scalarPart k = s.scalarPart (dualRightAction k M) := by
  rw [ProjSection.scalarPart_apply, actSec_toFun]
@[simp] theorem actSec_one (s : ProjSection V) : actSec 1 s = s := by
  apply ProjSection.ext_parts <;> ext k <;> simp
@[simp] theorem actSec_mul (M₁ M₂ : LinearMap.GeneralLinearGroup ℝ V) (s : ProjSection V) :
    actSec (M₁ * M₂) s = actSec M₁ (actSec M₂ s) := by
  apply ProjSection.ext_parts <;> ext k <;> simp [dualRightAction_mul, Units.val_mul]
@[simp] theorem actSec_inv_actSec (M : LinearMap.GeneralLinearGroup ℝ V) (s : ProjSection V) :
    actSec M⁻¹ (actSec M s) = s := by rw [← actSec_mul, inv_mul_cancel, actSec_one]
@[simp] theorem actSec_actSec_inv (M : LinearMap.GeneralLinearGroup ℝ V) (s : ProjSection V) :
    actSec M (actSec M⁻¹ s) = s := by rw [← actSec_mul, mul_inv_cancel, actSec_one]
@[simp] theorem actSec_zero (M : LinearMap.GeneralLinearGroup ℝ V) :
    actSec M (0 : ProjSection V) = 0 := by apply ProjSection.ext_parts <;> ext k <;> simp
@[simp] theorem actSec_add (M : LinearMap.GeneralLinearGroup ℝ V) (s₁ s₂ : ProjSection V) :
    actSec M (s₁ + s₂) = actSec M s₁ + actSec M s₂ := by
  apply ProjSection.ext_parts <;> ext k <;> simp
@[simp] theorem actSec_neg (M : LinearMap.GeneralLinearGroup ℝ V) (s : ProjSection V) :
    actSec M (-s) = -actSec M s := by apply ProjSection.ext_parts <;> ext k <;> simp

/-- For each `M ∈ GL(V)`, `actSec M` is an additive automorphism of `ProjSection V`
(`lem:ActSecAutomorphism`). -/
def actSecAut (M : LinearMap.GeneralLinearGroup ℝ V) : AddAut (ProjSection V) where
  toFun := actSec M
  invFun := actSec M⁻¹
  left_inv := actSec_inv_actSec M
  right_inv := actSec_actSec_inv M
  map_add' := actSec_add M

theorem actSecAut_def (M : LinearMap.GeneralLinearGroup ℝ V) :
    ⇑(actSecAut M) = actSec M := by rfl
@[simp] theorem actSecAut_apply (M : LinearMap.GeneralLinearGroup ℝ V) (s : ProjSection V) :
    actSecAut M s = actSec M s := by rfl
@[simp] theorem actSecAut_symm (M : LinearMap.GeneralLinearGroup ℝ V) :
    (actSecAut M).symm = actSecAut M⁻¹ := by rfl

/-- Group homomorphism `GL(V) →* Multiplicative (AddAut (ProjSection V))` induced by `actSec`
(`lem:ActSecAutomorphism`). -/
def actSecHom : LinearMap.GeneralLinearGroup ℝ V →* Multiplicative (AddAut (ProjSection V)) where
  toFun M := Multiplicative.ofAdd (actSecAut M)
  map_one' := by apply Multiplicative.ext; apply AddEquiv.ext; intro s; simp
  map_mul' M₁ M₂ := by apply Multiplicative.ext; apply AddEquiv.ext; intro s; simp

theorem actSecHom_def :
    (actSecHom (V := V) : _ → _) = fun M ↦ Multiplicative.ofAdd (actSecAut M) := by rfl
@[simp] theorem actSecHom_apply (M : LinearMap.GeneralLinearGroup ℝ V) :
    actSecHom M = Multiplicative.ofAdd (actSecAut M) := by rfl

end GLActionOnSections

section ConjugationAndNaturality

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Equivariance `An (ActSym M C) = ActSec M (An C)` (`lem:conjugation`). -/
theorem anSection_actSym (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2Tensor V) :
    anSection (actSym M C) = actSec M (anSection C) := by
  apply ProjSection.ext_parts <;> ext k <;> simp [dualRightAction_def]

/-- Conjugation formula in `Osc V`:
`anOsc (actSym M C) (ofAdd k) = ofGL M * anOsc C (ofAdd (dualRightAction k M)) * ofGL M⁻¹`. -/
theorem anOsc_actSym_eq_conj (M : LinearMap.GeneralLinearGroup ℝ V)
    (C : Sym2Tensor V) (k : Module.Dual ℝ V) :
    anOsc (actSym M C) (Multiplicative.ofAdd k) =
      ofGL M * anOsc C (Multiplicative.ofAdd (dualRightAction k M)) * ofGL M⁻¹ := by
  change ofHeis ((anSection (actSym M C)).toFun (Multiplicative.ofAdd k)) =
    ofGL M * (anSection C).toOsc (Multiplicative.ofAdd (dualRightAction k M)) * ofGL M⁻¹
  rw [anSection_actSym]; exact ofHeis_actSec_ofAdd M (anSection C) k

/-- Conjugation by `ofGL M` maps the annihilation subgroup `(anOsc C).range` onto
`(anOsc (actSym M C)).range`. -/
theorem anOsc_range_conj (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2Tensor V) :
    Subgroup.map (MulAut.conj (ofGL M)).toMonoidHom (anOsc C).range =
      (anOsc (actSym M C)).range := by
  ext g
  simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨Multiplicative.ofAdd (dualRightAction k.toAdd M⁻¹), ?_⟩
    rw [anOsc_actSym_eq_conj, ← dualRightAction_mul, inv_mul_cancel, dualRightAction_one,
      ofAdd_toAdd, map_inv]
  · rintro ⟨k, rfl⟩
    refine ⟨_, ⟨Multiplicative.ofAdd (dualRightAction k.toAdd M), rfl⟩, ?_⟩
    rw [← map_inv, ← anOsc_actSym_eq_conj, ofAdd_toAdd]

end

/-- Action of `GL(V)` on `Multiplicative (Sym2Tensor V)` by automorphisms via `actSym`. -/
noncomputable def glSymMulAut (V : Type*) [AddCommGroup V] [Module ℝ V] :
    LinearMap.GeneralLinearGroup ℝ V →* MulAut (Multiplicative (Sym2Tensor V)) where
  toFun M :=
    { toFun := fun C ↦ Multiplicative.ofAdd (actSym M C.toAdd)
      invFun := fun C ↦ Multiplicative.ofAdd (actSym M⁻¹ C.toAdd)
      left_inv := fun C ↦ by apply Multiplicative.ext; simp
      right_inv := fun C ↦ by apply Multiplicative.ext; simp
      map_mul' := fun C₁ C₂ ↦ by apply Multiplicative.ext; simp [toAdd_mul] }
  map_one' := by apply MulEquiv.ext; intro C; simp
  map_mul' M₁ M₂ := by apply MulEquiv.ext; intro C; simp

/-- Action of `GL(V)` on `Multiplicative (ProjSection V)` by automorphisms via `actSec`. -/
def glSecMulAut (V : Type*) [AddCommGroup V] [Module ℝ V] :
    LinearMap.GeneralLinearGroup ℝ V →* MulAut (Multiplicative (ProjSection V)) where
  toFun M :=
    { toFun := fun s ↦ Multiplicative.ofAdd (actSec M s.toAdd)
      invFun := fun s ↦ Multiplicative.ofAdd (actSec M⁻¹ s.toAdd)
      left_inv := fun s ↦ by apply Multiplicative.ext; simp
      right_inv := fun s ↦ by apply Multiplicative.ext; simp
      map_mul' := fun s₁ s₂ ↦ by apply Multiplicative.ext; simp [toAdd_mul] }
  map_one' := by apply MulEquiv.ext; intro s; simp
  map_mul' M₁ M₂ := by apply MulEquiv.ext; intro s; simp

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem glSymMulAut_def (M : LinearMap.GeneralLinearGroup ℝ V) :
    ⇑(glSymMulAut V M) = fun C ↦ Multiplicative.ofAdd (actSym M C.toAdd) := by rfl
@[simp] theorem glSymMulAut_apply (M : LinearMap.GeneralLinearGroup ℝ V)
    (C : Multiplicative (Sym2Tensor V)) :
    glSymMulAut V M C = Multiplicative.ofAdd (actSym M C.toAdd) := by rfl
@[simp] theorem glSymMulAut_symm_apply (M : LinearMap.GeneralLinearGroup ℝ V)
    (C : Multiplicative (Sym2Tensor V)) :
    (glSymMulAut V M).symm C = Multiplicative.ofAdd (actSym M⁻¹ C.toAdd) := by rfl

theorem glSecMulAut_def (M : LinearMap.GeneralLinearGroup ℝ V) :
    ⇑(glSecMulAut V M) = fun s ↦ Multiplicative.ofAdd (actSec M s.toAdd) := by rfl
@[simp] theorem glSecMulAut_apply (M : LinearMap.GeneralLinearGroup ℝ V)
    (s : Multiplicative (ProjSection V)) :
    glSecMulAut V M s = Multiplicative.ofAdd (actSec M s.toAdd) := by rfl
@[simp] theorem glSecMulAut_symm_apply (M : LinearMap.GeneralLinearGroup ℝ V)
    (s : Multiplicative (ProjSection V)) :
    (glSecMulAut V M).symm s = Multiplicative.ofAdd (actSec M⁻¹ s.toAdd) := by rfl

/-- Group homomorphism `id × An : GL(V) ⋉ Sym₂(V) →* GL(V) ⋉ Γ(proj)` induced by the
equivariance of `anSection` (`eq:naturality`). -/
noncomputable def glSymToGLSec :
    Multiplicative (Sym2Tensor V) ⋊[glSymMulAut V] LinearMap.GeneralLinearGroup ℝ V →*
      Multiplicative (ProjSection V) ⋊[glSecMulAut V] LinearMap.GeneralLinearGroup ℝ V :=
  SemidirectProduct.map (AddMonoidHom.toMultiplicative (anSection (V := V)))
    (MonoidHom.id _) fun M ↦ by apply MonoidHom.ext; intro C; simp [anSection_actSym]

theorem glSymToGLSec_def :
    (glSymToGLSec (V := V)) =
      SemidirectProduct.map (AddMonoidHom.toMultiplicative (anSection (V := V)))
        (MonoidHom.id _)
        (fun M ↦ by apply MonoidHom.ext; intro C; simp [anSection_actSym]) := by rfl
theorem glSymToGLSec_apply
    (x : Multiplicative (Sym2Tensor V) ⋊[glSymMulAut V] LinearMap.GeneralLinearGroup ℝ V) :
    glSymToGLSec x = ⟨Multiplicative.ofAdd (anSection x.left.toAdd), x.right⟩ := by rfl
@[simp] theorem glSymToGLSec_left
    (x : Multiplicative (Sym2Tensor V) ⋊[glSymMulAut V] LinearMap.GeneralLinearGroup ℝ V) :
    (glSymToGLSec x).left = Multiplicative.ofAdd (anSection x.left.toAdd) := by rfl
@[simp] theorem glSymToGLSec_right
    (x : Multiplicative (Sym2Tensor V) ⋊[glSymMulAut V] LinearMap.GeneralLinearGroup ℝ V) :
    (glSymToGLSec x).right = x.right := by rfl

/-- In finite dimensions, `glSymToGLSec` is injective (`lem:HomImg`, `eq:naturality`). -/
theorem glSymToGLSec_injective [FiniteDimensional ℝ V] :
    Function.Injective (glSymToGLSec (V := V)) := by
  intro x y hxy; apply SemidirectProduct.ext
  · apply Multiplicative.ext
    have hl := congrArg (fun z ↦ (SemidirectProduct.left z).toAdd) hxy
    simp only [glSymToGLSec_left, toAdd_ofAdd] at hl; exact anSection_injective hl
  · simpa using congrArg SemidirectProduct.right hxy

end

end ConjugationAndNaturality

end Papers.arxiv_2511_10663
