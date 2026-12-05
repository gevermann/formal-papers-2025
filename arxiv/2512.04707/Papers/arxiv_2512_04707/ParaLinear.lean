module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghai Huo, Guangbin Ren, Irene Sabadini,
   "Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition",
   arXiv:2512.04707 (v1), https://arxiv.org/abs/2512.04707. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04707.RealPart
import TauCeti.Algebra.CayleyDickson.Artin

/-!
# Para-Linear Maps and Octonionic Bimodule Structure

This module formalizes Section 2.3 and the algebraic associator/Moufang identities (5.2)–(5.7) of
Section 5.1 of Qinghai Huo, Guangbin Ren, and Irene Sabadini, *Octonionic Para-linear Self-Adjoint
Operators and Spectral Decomposition* (`arXiv:2512.04707v1`).

## Main declarations

- `Papers.«arxiv-2512.04707».secondRightAssoc`, `secondLeftAssoc`: the second right associator
  `B_p(f, x) := f(x) ◃ p - f(x ◃ p)` and second left associator
  `A_p(x, f) := f(p ▹ x) - p ▹ f(x)`.
- `Papers.«arxiv-2512.04707».IsRightParaLinear`, `IsLeftParaLinear`, `IsRightOctLinear`,
  `IsLeftOctLinear`: right/left para-linearity and right/left `𝕆`-linearity predicates.
- `Papers.«arxiv-2512.04707».RightParaLinearMap`: the bundled space `Hom_{RO}(M, M')` of right
  para-linear maps, equipped with `AddCommGroup`, `Module ℝ`, and `OctBimodule` structures.
- `Papers.«arxiv-2512.04707».isRightParaLinear_tfae`: Theorem 2.5 characterization of right
  para-linearity via imaginary component maps and the associator expansion.
- `Papers.«arxiv-2512.04707».RightParaLinearMap.paraCompRe_eq_zero_iff`,
  `RightParaLinearMap.restrict_reSubmodule_eq_zero_iff`: Lemma 2.6 uniqueness criteria.
- `Papers.«arxiv-2512.04707».instOctBimoduleRightParaLinearMap`: Theorem 2.7 `𝕆`-bimodule
  structure on `RightParaLinearMap M M'` via `(p ⊙ f)(x) = p ▹ f(x) + B_p(f, x)` and
  `(f ⊙ p)(x) = f(p ▹ x) - B_p(f, x)`.
- `Papers.«arxiv-2512.04707».mem_reSubmodule_rightParaLinearMap_iff`: Eq. (5.2) identifying
  `Re Hom_{RO}(M, M')` with the right `𝕆`-linear maps.
- `Papers.«arxiv-2512.04707».secondRightAssoc_star`, `secondRightAssoc_octSMulRight_self`,
  `secondRightAssoc_octSMulLeft_self`, `RightParaLinearMap.octSMulLeft_apply_inv`,
  `RightParaLinearMap.octSMulRight_apply_inv`: identities (5.3)–(5.7) and Lemma 5.1.
-/

public section

namespace Papers.arxiv_2512_04707

open TauCeti
open scoped TensorProduct

/-! ### Section 2.3: Second Associators, Para-Linearity, and Bundled Carrier -/

section SecondAssocDefs

variable {M M' : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup M'] [Module ℝ M']

section RightAssocMap
variable [RightOctModule M] [RightOctModule M']

/-- The second right associator `B_p(f, x) := f(x) ◃ p - f(x ◃ p)` (`251103Oselfadjoint.tex:361`,
`\label{def:para_linear}`). -/
@[expose]
def secondRightAssoc (p : DivisionOctonionReal) (f : M →ₗ[ℝ] M') (x : M) : M' :=
  f x ◃ p - f (x ◃ p)

theorem secondRightAssoc_def (p : DivisionOctonionReal) (f : M →ₗ[ℝ] M') (x : M) :
    secondRightAssoc p f x = f x ◃ p - f (x ◃ p) := by rfl

@[simp]
theorem secondRightAssoc_one (f : M →ₗ[ℝ] M') (x : M) :
    secondRightAssoc 1 f x = 0 := by
  simp [secondRightAssoc]

@[simp]
theorem secondRightAssoc_zero_left (f : M →ₗ[ℝ] M') (x : M) :
    secondRightAssoc 0 f x = 0 := by
  simp [secondRightAssoc]

@[simp]
theorem secondRightAssoc_zero_map (p : DivisionOctonionReal) (x : M) :
    secondRightAssoc p (0 : M →ₗ[ℝ] M') x = 0 := by
  simp [secondRightAssoc]

@[simp]
theorem secondRightAssoc_zero_arg (p : DivisionOctonionReal) (f : M →ₗ[ℝ] M') :
    secondRightAssoc p f 0 = 0 := by
  simp [secondRightAssoc]

theorem secondRightAssoc_add_left (p q : DivisionOctonionReal) (f : M →ₗ[ℝ] M') (x : M) :
    secondRightAssoc (p + q) f x = secondRightAssoc p f x + secondRightAssoc q f x := by
  simp only [secondRightAssoc, map_add]
  abel

theorem secondRightAssoc_sub_left (p q : DivisionOctonionReal) (f : M →ₗ[ℝ] M') (x : M) :
    secondRightAssoc (p - q) f x = secondRightAssoc p f x - secondRightAssoc q f x := by
  simp only [secondRightAssoc, map_sub]
  abel

theorem secondRightAssoc_add_map (p : DivisionOctonionReal) (f g : M →ₗ[ℝ] M') (x : M) :
    secondRightAssoc p (f + g) x = secondRightAssoc p f x + secondRightAssoc p g x := by
  simp only [secondRightAssoc, LinearMap.add_apply, octSMulRight_add_left]
  abel

theorem secondRightAssoc_sub_map (p : DivisionOctonionReal) (f g : M →ₗ[ℝ] M') (x : M) :
    secondRightAssoc p (f - g) x = secondRightAssoc p f x - secondRightAssoc p g x := by
  simp only [secondRightAssoc, LinearMap.sub_apply, octSMulRight_sub_left]
  abel

theorem secondRightAssoc_add_arg (p : DivisionOctonionReal) (f : M →ₗ[ℝ] M') (x y : M) :
    secondRightAssoc p f (x + y) = secondRightAssoc p f x + secondRightAssoc p f y := by
  rw [secondRightAssoc, secondRightAssoc, secondRightAssoc, f.map_add, octSMulRight_add_left,
    octSMulRight_add_left, f.map_add]
  abel

theorem secondRightAssoc_neg_left (p : DivisionOctonionReal) (f : M →ₗ[ℝ] M') (x : M) :
    secondRightAssoc (-p) f x = -secondRightAssoc p f x := by
  simp only [secondRightAssoc, map_neg]
  abel

theorem secondRightAssoc_neg_map (p : DivisionOctonionReal) (f : M →ₗ[ℝ] M') (x : M) :
    secondRightAssoc p (-f) x = -secondRightAssoc p f x := by
  simp only [secondRightAssoc, LinearMap.neg_apply, octSMulRight_neg_left]
  abel

theorem secondRightAssoc_neg_arg (p : DivisionOctonionReal) (f : M →ₗ[ℝ] M') (x : M) :
    secondRightAssoc p f (-x) = -secondRightAssoc p f x := by
  rw [secondRightAssoc, secondRightAssoc, f.map_neg, octSMulRight_neg_left, octSMulRight_neg_left,
    f.map_neg]
  abel

theorem secondRightAssoc_smul_left (r : ℝ) (p : DivisionOctonionReal) (f : M →ₗ[ℝ] M') (x : M) :
    secondRightAssoc (r • p) f x = r • secondRightAssoc p f x := by
  simp only [secondRightAssoc, map_smul, smul_sub]

theorem secondRightAssoc_smul_map (r : ℝ) (p : DivisionOctonionReal) (f : M →ₗ[ℝ] M') (x : M) :
    secondRightAssoc p (r • f) x = r • secondRightAssoc p f x := by
  simp only [secondRightAssoc, LinearMap.smul_apply, octSMulRight_smul_left, smul_sub]

theorem secondRightAssoc_smul_arg (r : ℝ) (p : DivisionOctonionReal) (f : M →ₗ[ℝ] M') (x : M) :
    secondRightAssoc p f (r • x) = r • secondRightAssoc p f x := by
  rw [secondRightAssoc, secondRightAssoc, f.map_smul, octSMulRight_smul_left,
    octSMulRight_smul_left, f.map_smul, smul_sub]

/-- Identity (5.3) (`251103Oselfadjoint.tex:821`, `\label{eq:Br=-Brbar}`):
`B_r(f, x) = -B_{\overline{r}}(f, x)` (equivalently `B_{\overline{r}}(f, x) = -B_r(f, x)`). -/
theorem secondRightAssoc_star (r : DivisionOctonionReal) (f : M →ₗ[ℝ] M') (x : M) :
    secondRightAssoc r f x = -secondRightAssoc (star r) f x := by
  rw [star_eq_two_octRe_sub r, sub_eq_add_neg, secondRightAssoc_add_left,
    secondRightAssoc_smul_left, secondRightAssoc_one, smul_zero, zero_add,
    secondRightAssoc_neg_left, neg_neg]

@[simp]
theorem secondRightAssoc_star_eq_neg (r : DivisionOctonionReal) (f : M →ₗ[ℝ] M') (x : M) :
    secondRightAssoc (star r) f x = -secondRightAssoc r f x := by
  rw [secondRightAssoc_star r f x, neg_neg]

/-- Right `𝕆`-linearity of an `ℝ`-linear map: `f(x ◃ p) = f(x) ◃ p` for all `p ∈ 𝕆, x ∈ M`. -/
def IsRightOctLinear (f : M →ₗ[ℝ] M') : Prop :=
  ∀ (p : DivisionOctonionReal) (x : M), f (x ◃ p) = f x ◃ p

theorem isRightOctLinear_iff {f : M →ₗ[ℝ] M'} :
    IsRightOctLinear f ↔ ∀ (p : DivisionOctonionReal) (x : M), f (x ◃ p) = f x ◃ p :=
  Iff.rfl

theorem isRightOctLinear_iff_secondRightAssoc_eq_zero {f : M →ₗ[ℝ] M'} :
    IsRightOctLinear f ↔ ∀ (p : DivisionOctonionReal) (x : M), secondRightAssoc p f x = 0 := by
  simp only [IsRightOctLinear, secondRightAssoc, sub_eq_zero]
  exact forall₂_congr fun _ _ ↦ eq_comm

end RightAssocMap

section LeftAssocMap
variable [LeftOctModule M] [LeftOctModule M']

/-- The second left associator `A_p(x, f) := f(p ▹ x) - p ▹ f(x)` (`251103Oselfadjoint.tex:819`). -/
def secondLeftAssoc (p : DivisionOctonionReal) (x : M) (f : M →ₗ[ℝ] M') : M' :=
  f (p ▹ x) - p ▹ f x

theorem secondLeftAssoc_def (p : DivisionOctonionReal) (x : M) (f : M →ₗ[ℝ] M') :
    secondLeftAssoc p x f = f (p ▹ x) - p ▹ f x := by rfl

@[simp]
theorem secondLeftAssoc_one (x : M) (f : M →ₗ[ℝ] M') :
    secondLeftAssoc 1 x f = 0 := by
  simp [secondLeftAssoc]

@[simp]
theorem secondLeftAssoc_zero_left (x : M) (f : M →ₗ[ℝ] M') :
    secondLeftAssoc 0 x f = 0 := by
  simp [secondLeftAssoc]

/-- Left `𝕆`-linearity of an `ℝ`-linear map: `f(p ▹ x) = p ▹ f(x)` for all `p ∈ 𝕆, x ∈ M`. -/
def IsLeftOctLinear (f : M →ₗ[ℝ] M') : Prop :=
  ∀ (p : DivisionOctonionReal) (x : M), f (p ▹ x) = p ▹ f x

theorem isLeftOctLinear_iff {f : M →ₗ[ℝ] M'} :
    IsLeftOctLinear f ↔ ∀ (p : DivisionOctonionReal) (x : M), f (p ▹ x) = p ▹ f x :=
  Iff.rfl

end LeftAssocMap

/-- Definition 2.4 (`251103Oselfadjoint.tex:353-364`, `\label{def:para_linear}`):
an `ℝ`-linear map `f : M →ₗ[ℝ] M'` from a right `𝕆`-module `M` to an `𝕆`-bimodule `M'` is
*right para-linear* if `Re B_p(f, x) = 0` for all `p ∈ 𝕆` and `x ∈ M`. -/
def IsRightParaLinear [RightOctModule M] [OctBimodule M'] (f : M →ₗ[ℝ] M') : Prop :=
  ∀ (p : DivisionOctonionReal) (x : M), reProj (secondRightAssoc p f x) = 0

theorem isRightParaLinear_iff [RightOctModule M] [OctBimodule M'] {f : M →ₗ[ℝ] M'} :
    IsRightParaLinear f ↔
      ∀ (p : DivisionOctonionReal) (x : M), reProj (secondRightAssoc p f x) = 0 :=
  Iff.rfl

/-- Left para-linearity (`251103Oselfadjoint.tex:363`):
`Re A_p(x, f) = 0` for all `p ∈ 𝕆, x ∈ M`. -/
def IsLeftParaLinear [LeftOctModule M] [OctBimodule M'] (f : M →ₗ[ℝ] M') : Prop :=
  ∀ (p : DivisionOctonionReal) (x : M), reProj (secondLeftAssoc p x f) = 0

theorem isLeftParaLinear_iff [LeftOctModule M] [OctBimodule M'] {f : M →ₗ[ℝ] M'} :
    IsLeftParaLinear f ↔
      ∀ (p : DivisionOctonionReal) (x : M), reProj (secondLeftAssoc p x f) = 0 :=
  Iff.rfl

end SecondAssocDefs

/-- Bundled right para-linear map `f ∈ Hom_{RO}(M, M')` (`251103Oselfadjoint.tex:363`,
`\label{def:para_linear}`). -/
structure RightParaLinearMap (M M' : Type*) [AddCommGroup M] [Module ℝ M] [RightOctModule M]
    [AddCommGroup M'] [Module ℝ M'] [OctBimodule M'] extends M →ₗ[ℝ] M' where
  /-- Vanishing of the real part of the second right associator. -/
  paraLinear' : IsRightParaLinear toLinearMap

namespace RightParaLinearMap

section BasicAPI

variable {M M' : Type*} [AddCommGroup M] [Module ℝ M] [RightOctModule M]
  [AddCommGroup M'] [Module ℝ M'] [OctBimodule M']

instance instFunLike : FunLike (RightParaLinearMap M M') M M' where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

instance instLinearMapClass : LinearMapClass (RightParaLinearMap M M') ℝ M M' where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

@[simp]
theorem toLinearMap_eq_coe (f : RightParaLinearMap M M') :
    (f.toLinearMap : M → M') = f := by rfl

@[simp]
theorem coe_mk (f : M →ₗ[ℝ] M') (hf : IsRightParaLinear f) :
    ((⟨f, hf⟩ : RightParaLinearMap M M') : M → M') = f := by rfl

@[ext]
theorem ext {f g : RightParaLinearMap M M'} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

theorem toLinearMap_injective :
    Function.Injective (toLinearMap : RightParaLinearMap M M' → (M →ₗ[ℝ] M')) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

theorem paraLinear (f : RightParaLinearMap M M') : IsRightParaLinear f.toLinearMap :=
  f.paraLinear'

@[simp]
theorem reProj_secondRightAssoc (f : RightParaLinearMap M M')
    (p : DivisionOctonionReal) (x : M) :
    reProj (secondRightAssoc p f.toLinearMap x) = 0 :=
  f.paraLinear p x

theorem reProj_apply_octSMulRight (f : RightParaLinearMap M M')
    (p : DivisionOctonionReal) (x : M) :
    reProj (f (x ◃ p)) = reProj (f x ◃ p) := by
  have h := f.reProj_secondRightAssoc p x
  rw [secondRightAssoc, map_sub, sub_eq_zero] at h
  exact h.symm

instance instZero : Zero (RightParaLinearMap M M') where
  zero := ⟨0, by
    intro p x
    simp⟩

instance instAdd : Add (RightParaLinearMap M M') where
  add f g := ⟨f.toLinearMap + g.toLinearMap, by
    intro p x
    rw [secondRightAssoc_add_map, map_add, f.reProj_secondRightAssoc,
      g.reProj_secondRightAssoc, add_zero]⟩

instance instNeg : Neg (RightParaLinearMap M M') where
  neg f := ⟨-f.toLinearMap, by
    intro p x
    rw [secondRightAssoc_neg_map, map_neg, f.reProj_secondRightAssoc, neg_zero]⟩

instance instSub : Sub (RightParaLinearMap M M') where
  sub f g := ⟨f.toLinearMap - g.toLinearMap, by
    intro p x
    rw [secondRightAssoc_sub_map, map_sub, f.reProj_secondRightAssoc,
      g.reProj_secondRightAssoc, sub_zero]⟩

instance instSMulReal : SMul ℝ (RightParaLinearMap M M') where
  smul r f := ⟨r • f.toLinearMap, by
    intro p x
    rw [secondRightAssoc_smul_map, map_smul, f.reProj_secondRightAssoc, smul_zero]⟩

instance instSMulNat : SMul ℕ (RightParaLinearMap M M') where
  smul n f := ⟨n • f.toLinearMap, by
    intro p x
    rw [← Nat.cast_smul_eq_nsmul ℝ, secondRightAssoc_smul_map, map_smul,
      f.reProj_secondRightAssoc, smul_zero]⟩

instance instSMulInt : SMul ℤ (RightParaLinearMap M M') where
  smul n f := ⟨n • f.toLinearMap, by
    intro p x
    rw [← Int.cast_smul_eq_zsmul ℝ, secondRightAssoc_smul_map, map_smul,
      f.reProj_secondRightAssoc, smul_zero]⟩

@[simp] theorem coe_toLinearMap_apply (f : RightParaLinearMap M M') (x : M) :
    f.toLinearMap x = f x := by rfl
@[simp] theorem zero_apply (x : M) : (0 : RightParaLinearMap M M') x = 0 := by rfl
@[simp] theorem add_apply (f g : RightParaLinearMap M M') (x : M) :
    (f + g) x = f x + g x := by rfl
@[simp] theorem neg_apply (f : RightParaLinearMap M M') (x : M) : (-f) x = -f x := by rfl
@[simp] theorem sub_apply (f g : RightParaLinearMap M M') (x : M) :
    (f - g) x = f x - g x := by rfl
@[simp] theorem smul_apply (r : ℝ) (f : RightParaLinearMap M M') (x : M) :
    (r • f) x = r • f x := by rfl

@[simp] theorem toLinearMap_zero : (0 : RightParaLinearMap M M').toLinearMap = 0 := by rfl
@[simp] theorem toLinearMap_add (f g : RightParaLinearMap M M') :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := by rfl
@[simp] theorem toLinearMap_neg (f : RightParaLinearMap M M') :
    (-f).toLinearMap = -f.toLinearMap := by rfl
@[simp] theorem toLinearMap_sub (f g : RightParaLinearMap M M') :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := by rfl
@[simp] theorem toLinearMap_smul (r : ℝ) (f : RightParaLinearMap M M') :
    (r • f).toLinearMap = r • f.toLinearMap := by rfl

instance instAddCommGroup : AddCommGroup (RightParaLinearMap M M') :=
  toLinearMap_injective.addCommGroup _
    (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl) (fun _ _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

instance instModuleReal : Module ℝ (RightParaLinearMap M M') :=
  Function.Injective.module ℝ
    { toFun := toLinearMap, map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
    toLinearMap_injective (fun _ _ ↦ by rfl)

end BasicAPI

section Identity

variable (M : Type*) [AddCommGroup M] [Module ℝ M] [OctBimodule M]

/-- Identity map as a right para-linear operator on an `𝕆`-bimodule. -/
def id : RightParaLinearMap M M where
  toLinearMap := LinearMap.id
  paraLinear' p x := by simp [secondRightAssoc]

@[simp]
theorem toLinearMap_id : (RightParaLinearMap.id M).toLinearMap = LinearMap.id := by rfl

variable {M}

@[simp]
theorem id_apply (x : M) : RightParaLinearMap.id M x = x := by rfl

end Identity

end RightParaLinearMap

/-! ### Theorem 2.5 & Lemma 2.6: Characterization and Uniqueness of Para-Linearity -/

section Characterization

variable {M M' : Type*} [AddCommGroup M] [Module ℝ M]
  [AddCommGroup M'] [Module ℝ M'] [OctBimodule M']

/-- Real-part component `f_ℝ(x) := Re(f(x)) ∈ Re M'` of `f : M →ₗ[ℝ] M'`
(`251103Oselfadjoint.tex:376`). -/
noncomputable def paraCompRe (f : M →ₗ[ℝ] M') : M →ₗ[ℝ] M' :=
  (reProj (M := M')).comp f

/-- Imaginary basis component `f_i(x) := Re(f(x) ◃ \overline{e_i}) ∈ Re M'` (`i = 1, ..., 7`)
in the decomposition `f(x) = f_ℝ(x) + ∑_{i=1}^7 f_i(x) ◃ e_i` (`251103Oselfadjoint.tex:376`). -/
noncomputable def paraCompIm (f : M →ₗ[ℝ] M') (i : Fin 7) : M →ₗ[ℝ] M' :=
  (reProj (M := M')).comp (((RightOctModule.octSMulRight (M := M')).flip
    (star (octBasis i.succ))).comp f)

@[simp]
theorem paraCompRe_apply (f : M →ₗ[ℝ] M') (x : M) :
    paraCompRe f x = reProj (f x) := by rfl

@[simp]
theorem paraCompIm_apply (f : M →ₗ[ℝ] M') (i : Fin 7) (x : M) :
    paraCompIm f i x = reProj (f x ◃ star (octBasis i.succ)) := by rfl

theorem paraCompRe_mem (f : M →ₗ[ℝ] M') (x : M) :
    paraCompRe f x ∈ reSubmodule M' :=
  reProj_mem (f x)

theorem paraCompIm_mem (f : M →ₗ[ℝ] M') (i : Fin 7) (x : M) :
    paraCompIm f i x ∈ reSubmodule M' :=
  reProj_mem (f x ◃ star (octBasis i.succ))

/-- Standard basis decomposition `f(x) = f_ℝ(x) + ∑_{i=1}^7 f_i(x) ◃ e_i`
(`251103Oselfadjoint.tex:376`). -/
theorem paraComp_sum_eq (f : M →ₗ[ℝ] M') (x : M) :
    f x = paraCompRe f x + ∑ i : Fin 7, paraCompIm f i x ◃ octBasis i.succ := by
  conv_lhs => rw [eq_sum_reProj_octBasis (f x)]
  rw [Fin.sum_univ_succ, octBasis_zero, star_one, octSMulRight_one, octSMulRight_one]
  rfl

/-- Uniqueness of the decomposition `f(x) = g_0(x) + ∑_{i=1}^7 g_i(x) ◃ e_i` with values in
`Re M'` (`251103Oselfadjoint.tex:374-378`). -/
theorem eq_paraComp_of_decomp (f g₀ : M →ₗ[ℝ] M') (g : Fin 7 → M →ₗ[ℝ] M')
    (hg₀ : ∀ x, g₀ x ∈ reSubmodule M') (hg : ∀ i x, g i x ∈ reSubmodule M')
    (hsum : ∀ x, f x = g₀ x + ∑ i : Fin 7, g i x ◃ octBasis i.succ) :
    g₀ = paraCompRe f ∧ ∀ i, g i = paraCompIm f i := by
  refine ⟨LinearMap.ext fun x ↦ ?_, fun i ↦ LinearMap.ext fun x ↦ ?_⟩
  · rw [paraCompRe_apply, hsum x, map_add, map_sum, reProj_eq_self_of_mem (hg₀ x)]
    have hz : ∑ j : Fin 7, reProj (g j x ◃ octBasis j.succ) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [reProj_octSMulRight_of_mem (hg j x), octRe_octBasis_succ, zero_smul]
    rw [hz, add_zero]
  · rw [paraCompIm_apply, hsum x, octSMulRight_add_left, map_add,
      reProj_octSMulRight_of_mem (hg₀ x), octRe_star, octRe_octBasis_succ, zero_smul, zero_add]
    have hsum_smul : (∑ j : Fin 7, g j x ◃ octBasis j.succ) ◃ star (octBasis i.succ) =
        ∑ j : Fin 7, (g j x ◃ octBasis j.succ) ◃ star (octBasis i.succ) :=
      map_sum ((RightOctModule.octSMulRight (M := M')).flip (star (octBasis i.succ))) _ _
    rw [hsum_smul, map_sum]
    have hterm : ∀ j : Fin 7,
        reProj ((g j x ◃ octBasis j.succ) ◃ star (octBasis i.succ)) =
          if j = i then g j x else 0 := by
      intro j
      rw [sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule (hg j x)
          (octBasis j.succ) (star (octBasis i.succ))),
        reProj_octSMulRight_of_mem (hg j x), octRe_mul_star_octBasis]
      by_cases hji : j = i <;> simp [hji]
    simp_rw [hterm]
    simp

variable [RightOctModule M]

/-- Theorem 2.5 `(1) ↔ (2)` (`251103Oselfadjoint.tex:380-384`, `\label{thm:para_linear_char}`):
`f` is right para-linear iff `f_i(x) = -f_ℝ(x ◃ e_i)` for every `i = 1, ..., 7` and `x ∈ M`. -/
theorem isRightParaLinear_iff_paraCompIm {f : M →ₗ[ℝ] M'} :
    IsRightParaLinear f ↔
      ∀ (i : Fin 7) (x : M), paraCompIm f i x = -paraCompRe f (x ◃ octBasis i.succ) := by
  constructor
  · intro hf i x
    have hi := hf (octBasis i.succ) x
    rw [secondRightAssoc, map_sub, sub_eq_zero] at hi
    rw [paraCompIm_apply, star_octBasis_succ, octSMulRight_neg_right, map_neg, hi,
      paraCompRe_apply]
  · intro h p x
    have he : ∀ j : Fin 8, reProj (secondRightAssoc (octBasis j) f x) = 0 := by
      refine Fin.cases ?_ (fun i ↦ ?_)
      · rw [octBasis_zero, secondRightAssoc_one, map_zero]
      · have hi := h i x
        rw [paraCompIm_apply, star_octBasis_succ, octSMulRight_neg_right, map_neg,
          paraCompRe_apply, neg_inj] at hi
        rw [secondRightAssoc, map_sub, hi, sub_self]
    conv_lhs => rw [oct_eq_sum_octBasis p]
    have hlin : secondRightAssoc (∑ i : Fin 8, octRe (p * star (octBasis i)) • octBasis i) f x =
        ∑ i : Fin 8, octRe (p * star (octBasis i)) • secondRightAssoc (octBasis i) f x := by
      let L : DivisionOctonionReal →ₗ[ℝ] M' :=
        { toFun q := secondRightAssoc q f x
          map_add' q₁ q₂ := secondRightAssoc_add_left q₁ q₂ f x
          map_smul' r q := secondRightAssoc_smul_left r q f x }
      exact (map_sum L (fun i : Fin 8 ↦ octRe (p * star (octBasis i)) • octBasis i)
        Finset.univ).trans (Finset.sum_congr rfl fun i _ ↦ L.map_smul _ _)
    rw [hlin, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, he j, smul_zero]

/-- Theorem 2.5 `(1) ↔ (3)` (`251103Oselfadjoint.tex:380,385-388`, `\label{thm:para_linear_char}`):
`f` is right para-linear iff `B_p(f, x) = ∑_{i=1}^7 f_ℝ([x, p, e_i]) ◃ e_i` for all `p, x`. -/
theorem isRightParaLinear_iff_secondRightAssoc_eq_sum {f : M →ₗ[ℝ] M'} :
    IsRightParaLinear f ↔
      ∀ (p : DivisionOctonionReal) (x : M),
        secondRightAssoc p f x =
          ∑ i : Fin 7, paraCompRe f (rightAssoc x p (octBasis i.succ)) ◃ octBasis i.succ := by
  constructor
  · intro hf p x
    have hre_eq : ∀ (q : DivisionOctonionReal) (y : M), reProj (f y ◃ q) = reProj (f (y ◃ q)) := by
      intro q y
      have h := hf q y
      rwa [secondRightAssoc, map_sub, sub_eq_zero] at h
    conv_lhs => rw [eq_sum_reProj_octBasis (secondRightAssoc p f x)]
    rw [Fin.sum_univ_succ, octBasis_zero, star_one, octSMulRight_one, octSMulRight_one,
        hf p x, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [star_octBasis_succ, octSMulRight_neg_right, secondRightAssoc, octSMulRight_sub_left,
      neg_sub, map_sub, hre_eq (octBasis i.succ) (x ◃ p)]
    have hassoc : reProj ((f x ◃ p) ◃ octBasis i.succ) =
        reProj (f x ◃ (p * octBasis i.succ)) := by
      have hr := reProj_rightAssoc (f x) p (octBasis i.succ)
      rwa [rightAssoc_def, map_sub, sub_eq_zero] at hr
    rw [hassoc, hre_eq (p * octBasis i.succ) x, ← map_sub, ← map_sub, ← rightAssoc_def,
      paraCompRe_apply]
  · intro h p x
    rw [h p x, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [reProj_octSMulRight_of_mem (paraCompRe_mem f _), octRe_octBasis_succ, zero_smul]

/-- Theorem 2.5 (`251103Oselfadjoint.tex:372-390`, `\label{thm:para_linear_char}`):
full three-way equivalence characterizing right para-linearity. -/
theorem isRightParaLinear_tfae (f : M →ₗ[ℝ] M') :
    List.TFAE
      [IsRightParaLinear f,
       ∀ (i : Fin 7) (x : M), paraCompIm f i x = -paraCompRe f (x ◃ octBasis i.succ),
       ∀ (p : DivisionOctonionReal) (x : M),
         secondRightAssoc p f x =
           ∑ i : Fin 7, paraCompRe f (rightAssoc x p (octBasis i.succ)) ◃ octBasis i.succ] := by
  tfae_have 1 ↔ 2 := isRightParaLinear_iff_paraCompIm
  tfae_have 1 ↔ 3 := isRightParaLinear_iff_secondRightAssoc_eq_sum
  tfae_finish

/-- Every right `𝕆`-linear map is right para-linear. -/
theorem IsRightOctLinear.isRightParaLinear {f : M →ₗ[ℝ] M'} (hf : IsRightOctLinear f) :
    IsRightParaLinear f := by
  intro p x
  rw [isRightOctLinear_iff_secondRightAssoc_eq_zero.mp hf p x, map_zero]

/-- Explicit reconstruction formula `f(x) = ∑_{j=0}^7 Re(f(x ◃ \overline{e_j})) ◃ e_j`
for any right para-linear map (`Theorem 2.5(2)`). -/
theorem RightParaLinearMap.eq_sum_reProj (f : RightParaLinearMap M M') (x : M) :
    f x = ∑ j : Fin 8, reProj (f (x ◃ star (octBasis j))) ◃ octBasis j := by
  conv_lhs => rw [eq_sum_reProj_octBasis (f x)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [f.reProj_apply_octSMulRight]

/-- Left-basis reconstruction formula `f(x) = ∑_{j=0}^7 e_j ▹ Re(f(x ◃ \overline{e_j}))`
(`251103Oselfadjoint.tex:580`). -/
theorem RightParaLinearMap.eq_sum_octBasis_reProj (f : RightParaLinearMap M M') (x : M) :
    f x = ∑ j : Fin 8, octBasis j ▹ reProj (f (x ◃ star (octBasis j))) := by
  rw [f.eq_sum_reProj x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (mem_reSubmodule_iff_comm.mp (reProj_mem _) (octBasis j)).symm

/-- Explicit associator expansion `B_p(f, x) = ∑_{i=1}^7 Re(f([x, p, e_i])) ◃ e_i` for bundled
`RightParaLinearMap` (`Theorem 2.5(3)`). -/
theorem RightParaLinearMap.secondRightAssoc_eq_sum (f : RightParaLinearMap M M')
    (p : DivisionOctonionReal) (x : M) :
    secondRightAssoc p f.toLinearMap x =
      ∑ i : Fin 7, reProj (f (rightAssoc x p (octBasis i.succ))) ◃ octBasis i.succ :=
  isRightParaLinear_iff_secondRightAssoc_eq_sum.mp f.paraLinear p x

/-- Lemma 2.6(1) (`251103Oselfadjoint.tex:398`, `\label{cor: A_p(x,f)=0 and f(px)=pf(x)}`):
for `f ∈ Hom_{RO}(M, M')`, `f_ℝ = 0` iff `f = 0`. -/
theorem RightParaLinearMap.paraCompRe_eq_zero_iff (f : RightParaLinearMap M M') :
    paraCompRe f.toLinearMap = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext x
    rw [f.eq_sum_reProj x]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : reProj (f (x ◃ star (octBasis j))) = 0 :=
      DFunLike.congr_fun h (x ◃ star (octBasis j))
    rw [hj, octSMulRight_zero_left]
  · rintro rfl
    ext x
    simp

/-- Two right para-linear maps with equal real parts `Re(f x) = Re(g x)` on all `x ∈ M` are equal
(`Lemma 2.6(1)`). -/
theorem RightParaLinearMap.ext_reProj {f g : RightParaLinearMap M M'}
    (h : ∀ x : M, reProj (f x) = reProj (g x)) : f = g := by
  rw [← sub_eq_zero, ← RightParaLinearMap.paraCompRe_eq_zero_iff]
  ext x
  simp [h x]

private theorem octSMulLeft_eq_neg_octSMulRight_of_reProj_zero {m' : M'} {q : DivisionOctonionReal}
    (hq : star q = -q) (hm0 : reProj m' = 0) (hmq : reProj (m' ◃ q) = 0) :
    q ▹ m' = -(m' ◃ q) := by
  have hdecomp : m' = ∑ i : Fin 7, reProj (m' ◃ star (octBasis i.succ)) ◃ octBasis i.succ := by
    have h := eq_sum_reProj_octBasis m'
    rw [Fin.sum_univ_succ, octBasis_zero, star_one, octSMulRight_one, octSMulRight_one,
      hm0, zero_add] at h
    exact h
  have hsum : q ▹ m' + m' ◃ q = (2 : ℝ) • reProj (m' ◃ q) := by
    conv_lhs => rw [hdecomp]
    have hl : q ▹ ∑ i : Fin 7, reProj (m' ◃ star (octBasis i.succ)) ◃ octBasis i.succ =
        ∑ i : Fin 7, q ▹ (reProj (m' ◃ star (octBasis i.succ)) ◃ octBasis i.succ) :=
      map_sum (LeftOctModule.octSMulLeft q) _ _
    have hr : (∑ i : Fin 7, reProj (m' ◃ star (octBasis i.succ)) ◃ octBasis i.succ) ◃ q =
        ∑ i : Fin 7, (reProj (m' ◃ star (octBasis i.succ)) ◃ octBasis i.succ) ◃ q :=
      map_sum ((RightOctModule.octSMulRight (M := M')).flip q) _ _
    conv_rhs => rw [hdecomp]
    rw [hl, hr, ← Finset.sum_add_distrib, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set u := reProj (m' ◃ star (octBasis i.succ))
    have hu : u ∈ reSubmodule M' := reProj_mem _
    have hleft : q ▹ (u ◃ octBasis i.succ) = u ◃ (q * octBasis i.succ) := by
      rw [← sub_eq_zero.mp (midAssoc_eq_zero_of_mem_reSubmodule hu q (octBasis i.succ)),
        mem_reSubmodule_iff_comm.mp hu q,
        sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu q (octBasis i.succ))]
    have hright : (u ◃ octBasis i.succ) ◃ q = u ◃ (octBasis i.succ * q) :=
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu (octBasis i.succ) q)
    have hstar_prod : star (octBasis i.succ * q) = q * octBasis i.succ := by
      rw [star_mul, hq, star_octBasis_succ, neg_mul_neg]
    have hanticomm : q * octBasis i.succ + octBasis i.succ * q =
        (2 * octRe (octBasis i.succ * q)) • (1 : DivisionOctonionReal) := by
      rw [add_comm, ← hstar_prod]
      exact add_star_eq_two_octRe (octBasis i.succ * q)
    rw [hleft, hright, ← octSMulRight_add_right, hanticomm, octSMulRight_smul_one,
      reProj_octSMulRight_of_mem hu, smul_smul]
  rw [hmq, smul_zero] at hsum
  exact add_eq_zero_iff_eq_neg.mp hsum

/-- Identity (5.4) (`251103Oselfadjoint.tex:822`, `\label{eq:B1}`):
for any right para-linear map `f`, `B_r(f, x ◃ r) = B_r(f, x) ◃ \overline{r}` and
`B_r(f, x) ◃ \overline{r} = r ▹ B_r(f, x)`. -/
theorem secondRightAssoc_octSMulRight_self (f : RightParaLinearMap M M')
    (r : DivisionOctonionReal) (x : M) :
    secondRightAssoc r f.toLinearMap (x ◃ r) = secondRightAssoc r f.toLinearMap x ◃ star r ∧
    secondRightAssoc r f.toLinearMap x ◃ star r = r ▹ secondRightAssoc r f.toLinearMap x := by
  set q : DivisionOctonionReal := r - octRe r • 1
  have hr_eq : r = octRe r • (1 : DivisionOctonionReal) + q := by simp [q]
  have hq_re : octRe q = 0 := by simp [q]
  have hq_mem : q ∈ CayleyDickson.imaginary ℝ := by
    rwa [CayleyDickson.mem_imaginary_iff_re, ← octRe_eq_fst_re]
  have hq_star : star q = -q := (CayleyDickson.mem_imaginary_iff_star_eq_neg).mp hq_mem
  have hq_sq : q * q = (-‖q‖ ^ 2) • (1 : DivisionOctonionReal) := by
    have hs := CayleyDickson.star_mul_self q
    rw [hq_star, neg_mul, ← CayleyDickson.norm_sq_eq_normSq] at hs
    rw [neg_smul]
    exact neg_eq_iff_eq_neg.mp hs
  have hB_eq : ∀ y : M, secondRightAssoc r f.toLinearMap y =
      secondRightAssoc q f.toLinearMap y := by
    intro y
    rw [hr_eq, secondRightAssoc_add_left, secondRightAssoc_smul_left, secondRightAssoc_one,
      smul_zero, zero_add]
  have hstar_r : star r = octRe r • (1 : DivisionOctonionReal) - q := by
    conv_lhs => rw [hr_eq]
    rw [star_add, CayleyDickson.star_smul, star_one, hq_star, sub_eq_add_neg]
  have hq_first : secondRightAssoc q f.toLinearMap (x ◃ q) =
      -(secondRightAssoc q f.toLinearMap x ◃ q) := by
    have hsum : secondRightAssoc q f.toLinearMap (x ◃ q) +
        secondRightAssoc q f.toLinearMap x ◃ q = 0 := by
      calc secondRightAssoc q f.toLinearMap (x ◃ q) + secondRightAssoc q f.toLinearMap x ◃ q
          = (f (x ◃ q) ◃ q - f ((x ◃ q) ◃ q)) + ((f x ◃ q) ◃ q - f (x ◃ q) ◃ q) := by
              simp only [secondRightAssoc, octSMulRight_sub_left]; rfl
        _ = (f x ◃ q) ◃ q - f ((x ◃ q) ◃ q) := by abel
        _ = secondRightAssoc (q * q) f.toLinearMap x := by
              rw [octSMulRight_self, octSMulRight_self]; rfl
        _ = 0 := by rw [hq_sq, secondRightAssoc_smul_left, secondRightAssoc_one, smul_zero]
    exact add_eq_zero_iff_eq_neg.mp hsum
  have hq_second : q ▹ secondRightAssoc q f.toLinearMap x =
      -(secondRightAssoc q f.toLinearMap x ◃ q) := by
    refine octSMulLeft_eq_neg_octSMulRight_of_reProj_zero hq_star (f.reProj_secondRightAssoc q x) ?_
    have h1 := congr_arg reProj hq_first
    rw [f.reProj_secondRightAssoc q (x ◃ q), map_neg, eq_comm, neg_eq_zero] at h1
    exact h1
  constructor
  · rw [hB_eq (x ◃ r), hB_eq x, hstar_r]
    conv_lhs => rw [hr_eq]
    rw [octSMulRight_add_right, octSMulRight_smul_one, secondRightAssoc_add_arg,
      secondRightAssoc_smul_arg, hq_first]
    simp only [octSMulRight_sub_right, octSMulRight_smul_one]
    abel
  · rw [hB_eq x, hstar_r]
    conv_rhs => rw [hr_eq]
    rw [octSMulLeft_add_left, octSMulLeft_smul_one, hq_second]
    simp only [octSMulRight_sub_right, octSMulRight_smul_one]
    abel

end Characterization

/-! ### Left Para-Linear Characterization -/

section LeftParaLinearChar

variable {M M' : Type*} [AddCommGroup M] [Module ℝ M] [LeftOctModule M]
  [AddCommGroup M'] [Module ℝ M'] [OctBimodule M']

/-- Left para-linear analogue of Theorem 2.5(3):
`IsLeftParaLinear f ↔ ∀ p x, A_p(x, f) = ∑_{i=1}^7 e_i ▹ Re(f([e_i, p, x]))`. -/
theorem isLeftParaLinear_iff_secondLeftAssoc_eq_sum {f : M →ₗ[ℝ] M'} :
    IsLeftParaLinear f ↔
      ∀ (p : DivisionOctonionReal) (x : M),
        secondLeftAssoc p x f =
          ∑ i : Fin 7, octBasis i.succ ▹ reProj (f (leftAssoc (octBasis i.succ) p x)) := by
  constructor
  · intro hf p x
    have hre_eq : ∀ (q : DivisionOctonionReal) (y : M), reProj (f (q ▹ y)) = reProj (q ▹ f y) := by
      intro q y
      have h := hf q y
      rwa [secondLeftAssoc, map_sub, sub_eq_zero] at h
    conv_lhs => rw [eq_sum_octBasis_reProj (secondLeftAssoc p x f)]
    rw [Fin.sum_univ_succ, octBasis_zero, star_one, octSMulLeft_one, octSMulLeft_one,
      hf p x, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [star_octBasis_succ, octSMulLeft_neg_left, secondLeftAssoc, octSMulLeft_sub_right,
      neg_sub, map_sub, ← hre_eq (octBasis i.succ) (p ▹ x)]
    have hassoc : reProj (octBasis i.succ ▹ (p ▹ f x)) =
        reProj ((octBasis i.succ * p) ▹ f x) := by
      have hl := reProj_leftAssoc (octBasis i.succ) p (f x)
      rwa [leftAssoc_def, map_sub, sub_eq_zero, eq_comm] at hl
    rw [hassoc, ← hre_eq (octBasis i.succ * p) x, ← map_sub, ← map_sub, ← leftAssoc_def]
  · intro h p x
    rw [h p x, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [reProj_octSMulLeft_of_mem (reProj_mem _), octRe_octBasis_succ, zero_smul]

end LeftParaLinearChar

/-! ### Lemma 2.6(2), Theorem 2.7, Eq. (5.2), and Lemma 5.1 -/

section BimoduleDomain

variable {M M' : Type*} [AddCommGroup M] [Module ℝ M] [OctBimodule M]
  [AddCommGroup M'] [Module ℝ M'] [OctBimodule M']

/-- On elements `u ∈ Re M`, the second right associator `B_p(f, u)` vanishes for any right
para-linear map `f` (`Theorem 2.5(3)`). -/
theorem RightParaLinearMap.secondRightAssoc_eq_zero_of_mem_reSubmodule
    (f : RightParaLinearMap M M') {u : M} (hu : u ∈ reSubmodule M)
    (p : DivisionOctonionReal) :
    secondRightAssoc p f.toLinearMap u = 0 := by
  rw [f.secondRightAssoc_eq_sum p u]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [rightAssoc_eq_zero_of_mem_reSubmodule hu, map_zero, map_zero, octSMulRight_zero_left]

/-- Every right para-linear map is right `𝕆`-linear on `Re M`:
`f(u ◃ p) = f(u) ◃ p` for `u ∈ Re M` and `p ∈ 𝕆`. -/
theorem RightParaLinearMap.map_octSMulRight_of_mem_reSubmodule
    (f : RightParaLinearMap M M') {u : M} (hu : u ∈ reSubmodule M)
    (p : DivisionOctonionReal) :
    f (u ◃ p) = f u ◃ p :=
  (sub_eq_zero.mp (f.secondRightAssoc_eq_zero_of_mem_reSubmodule hu p)).symm

/-- For `u ∈ Re M` and `p ∈ 𝕆`, `f(p ▹ u) = f(u) ◃ p`. -/
theorem RightParaLinearMap.map_octSMulLeft_of_mem_reSubmodule
    (f : RightParaLinearMap M M') {u : M} (hu : u ∈ reSubmodule M)
    (p : DivisionOctonionReal) :
    f (p ▹ u) = f u ◃ p := by
  rw [mem_reSubmodule_iff_comm.mp hu p, f.map_octSMulRight_of_mem_reSubmodule hu p]

/-- Expansion `f(x) = ∑_{j=0}^7 f(Re(x ◃ \overline{e_j})) ◃ e_j` of a right para-linear map in
terms of its values on `Re M`. -/
theorem RightParaLinearMap.eq_sum_apply_reProj (f : RightParaLinearMap M M') (x : M) :
    f x = ∑ j : Fin 8, f (reProj (x ◃ star (octBasis j))) ◃ octBasis j := by
  conv_lhs => rw [eq_sum_reProj_octBasis x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact f.map_octSMulRight_of_mem_reSubmodule (reProj_mem _) (octBasis j)

/-- Lemma 2.6(2) (`251103Oselfadjoint.tex:399`, `\label{cor: A_p(x,f)=0 and f(px)=pf(x)}`):
for `𝕆`-bimodules `M, M'` and `f ∈ Hom_{RO}(M, M')`, `f|_{Re M} = 0` iff `f = 0`. -/
theorem RightParaLinearMap.restrict_reSubmodule_eq_zero_iff (f : RightParaLinearMap M M') :
    f.toLinearMap.comp (reSubmodule M).subtype = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext x
    rw [f.eq_sum_apply_reProj x]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : f (reProj (x ◃ star (octBasis j))) = 0 :=
      DFunLike.congr_fun h ⟨reProj (x ◃ star (octBasis j)), reProj_mem _⟩
    rw [hj, octSMulRight_zero_left]
  · rintro rfl
    ext u
    simp

/-- Two right para-linear maps on an `𝕆`-bimodule `M` agreeing on `Re M` are equal
(`Lemma 2.6(2)`). -/
theorem RightParaLinearMap.ext_reSubmodule {f g : RightParaLinearMap M M'}
    (h : ∀ u ∈ reSubmodule M, f u = g u) : f = g := by
  rw [← sub_eq_zero, ← RightParaLinearMap.restrict_reSubmodule_eq_zero_iff]
  ext ⟨u, hu⟩
  simp [h u hu]

/-- Underlying `ℝ`-linear map extending `g : reSubmodule M →ₗ[ℝ] M'` to `M` via
`x ↦ ∑_{j=0}^7 g(Re(x ◃ \overline{e_j})) ◃ e_j`. -/
noncomputable def RightParaLinearMap.extLinear (g : reSubmodule M →ₗ[ℝ] M') : M →ₗ[ℝ] M' :=
  ∑ j : Fin 8,
    ((RightOctModule.octSMulRight (M := M')).flip (octBasis j)).comp
      (g.comp ((reProjSub (M := M)).comp
        ((RightOctModule.octSMulRight (M := M)).flip (star (octBasis j)))))

theorem RightParaLinearMap.extLinear_apply (g : reSubmodule M →ₗ[ℝ] M') (x : M) :
    RightParaLinearMap.extLinear g x =
      ∑ j : Fin 8, g (reProjSub (x ◃ star (octBasis j))) ◃ octBasis j := by
  simp [RightParaLinearMap.extLinear]

theorem RightParaLinearMap.extLinear_octSMulRight_of_mem (g : reSubmodule M →ₗ[ℝ] M')
    {u : M} (hu : u ∈ reSubmodule M) (q : DivisionOctonionReal) :
    RightParaLinearMap.extLinear g (u ◃ q) = g ⟨u, hu⟩ ◃ q := by
  rw [RightParaLinearMap.extLinear_apply]
  have hterm : ∀ j : Fin 8,
      g (reProjSub ((u ◃ q) ◃ star (octBasis j))) ◃ octBasis j =
        RightOctModule.octSMulRight (g ⟨u, hu⟩) (octRe (q * star (octBasis j)) • octBasis j) := by
    intro j
    have hproj : reProjSub ((u ◃ q) ◃ star (octBasis j)) =
        octRe (q * star (octBasis j)) • (⟨u, hu⟩ : reSubmodule M) := by
      ext
      rw [coe_reProjSub, SetLike.val_smul,
        sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu q (star (octBasis j))),
        reProj_octSMulRight_of_mem hu]
    rw [hproj, map_smul, octSMulRight_smul_left]
    exact (octSMulRight_smul_right _ _ _).symm
  simp only [hterm, ← map_sum]
  change g ⟨u, hu⟩ ◃ (∑ j : Fin 8, octRe (q * star (octBasis j)) • octBasis j) = g ⟨u, hu⟩ ◃ q
  rw [← oct_eq_sum_octBasis q]

theorem RightParaLinearMap.isRightParaLinear_extLinear (g : reSubmodule M →ₗ[ℝ] M') :
    IsRightParaLinear (RightParaLinearMap.extLinear g) := by
  intro p x
  have hx : x = ∑ j : Fin 8, reProj (x ◃ star (octBasis j)) ◃ octBasis j :=
    eq_sum_reProj_octBasis x
  have hxp : x ◃ p = ∑ j : Fin 8, reProj (x ◃ star (octBasis j)) ◃ (octBasis j * p) := by
    conv_lhs => rw [hx]
    rw [show (∑ j : Fin 8, reProj (x ◃ star (octBasis j)) ◃ octBasis j) ◃ p =
        ∑ j : Fin 8, (reProj (x ◃ star (octBasis j)) ◃ octBasis j) ◃ p from
      map_sum ((RightOctModule.octSMulRight (M := M)).flip p) _ _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule (reProj_mem _) (octBasis j) p)
  have h1 : RightParaLinearMap.extLinear g x ◃ p =
      ∑ j : Fin 8, (g ⟨reProj (x ◃ star (octBasis j)), reProj_mem _⟩ ◃ octBasis j) ◃ p := by
    conv_lhs => rw [hx]
    rw [map_sum, show (∑ j : Fin 8, RightParaLinearMap.extLinear g
        (reProj (x ◃ star (octBasis j)) ◃ octBasis j)) ◃ p =
      ∑ j : Fin 8, RightParaLinearMap.extLinear g
        (reProj (x ◃ star (octBasis j)) ◃ octBasis j) ◃ p from
      map_sum ((RightOctModule.octSMulRight (M := M')).flip p) _ _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RightParaLinearMap.extLinear_octSMulRight_of_mem g (reProj_mem _) (octBasis j)]
  have h2 : RightParaLinearMap.extLinear g (x ◃ p) =
      ∑ j : Fin 8, g ⟨reProj (x ◃ star (octBasis j)), reProj_mem _⟩ ◃ (octBasis j * p) := by
    rw [hxp, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact RightParaLinearMap.extLinear_octSMulRight_of_mem g (reProj_mem _) (octBasis j * p)
  rw [secondRightAssoc, h1, h2, ← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  exact reProj_rightAssoc _ _ _

/-- Bundled right para-linear extension of `g : reSubmodule M →ₗ[ℝ] M'`. -/
noncomputable def RightParaLinearMap.ofHomRe (g : reSubmodule M →ₗ[ℝ] M') :
    RightParaLinearMap M M' :=
  ⟨RightParaLinearMap.extLinear g, RightParaLinearMap.isRightParaLinear_extLinear g⟩

@[simp]
theorem RightParaLinearMap.ofHomRe_octSMulRight_of_mem (g : reSubmodule M →ₗ[ℝ] M')
    {u : M} (hu : u ∈ reSubmodule M) (q : DivisionOctonionReal) :
    RightParaLinearMap.ofHomRe g (u ◃ q) = g ⟨u, hu⟩ ◃ q :=
  RightParaLinearMap.extLinear_octSMulRight_of_mem g hu q

@[simp]
theorem RightParaLinearMap.ofHomRe_apply_mem (g : reSubmodule M →ₗ[ℝ] M')
    {u : M} (hu : u ∈ reSubmodule M) :
    RightParaLinearMap.ofHomRe g u = g ⟨u, hu⟩ := by
  simpa using RightParaLinearMap.ofHomRe_octSMulRight_of_mem g hu 1

/-- Canonical `ℝ`-linear isomorphism `Hom_{RO}(M, M') ≃ₗ[ℝ] Hom_ℝ(Re M, M')` via restriction to
`Re M` (`Lemma 2.6(2)` and `Theorem 2.7`). -/
noncomputable def paraLinearEquivHomRe :
    RightParaLinearMap M M' ≃ₗ[ℝ] (reSubmodule M →ₗ[ℝ] M') :=
  LinearEquiv.ofLinearMap
    { toFun f := f.toLinearMap.comp (reSubmodule M).subtype
      map_add' _ _ := by rfl
      map_smul' _ _ := by rfl }
    { toFun := RightParaLinearMap.ofHomRe
      map_add' g₁ g₂ := RightParaLinearMap.ext_reSubmodule fun u hu ↦ by simp [hu]
      map_smul' r g := RightParaLinearMap.ext_reSubmodule fun u hu ↦ by simp [hu] }
    (LinearMap.ext fun g ↦ LinearMap.ext fun ⟨u, hu⟩ ↦ by simp [hu])
    (LinearMap.ext fun f ↦ RightParaLinearMap.ext_reSubmodule fun u hu ↦ by simp [hu])

@[simp]
theorem paraLinearEquivHomRe_apply (f : RightParaLinearMap M M') (u : reSubmodule M) :
    paraLinearEquivHomRe f u = f u := by rfl

@[simp]
theorem paraLinearEquivHomRe_symm_apply (g : reSubmodule M →ₗ[ℝ] M') :
    paraLinearEquivHomRe.symm g = RightParaLinearMap.ofHomRe g := by rfl

/-- Raw left scalar multiplication `(p ⊙ f)(x) := p ▹ f(x) + B_p(f, x)` on `M →ₗ[ℝ] M'`
(`251103Oselfadjoint.tex:406`, `\label{thm:para_bimodule}`). -/
def paraLeftSMulRaw (p : DivisionOctonionReal) (f : M →ₗ[ℝ] M') : M →ₗ[ℝ] M' where
  toFun x := p ▹ f x + secondRightAssoc p f x
  map_add' x y := by
    simp only [map_add, secondRightAssoc_add_arg]
    abel
  map_smul' r x := by
    simp only [map_smul, secondRightAssoc_smul_arg, RingHom.id_apply, smul_add]

/-- Raw right scalar multiplication `(f ⊙ p)(x) := f(p ▹ x) - B_p(f, x)` on `M →ₗ[ℝ] M'`
(`251103Oselfadjoint.tex:407`, `\label{thm:para_bimodule}`). -/
def paraRightSMulRaw (f : M →ₗ[ℝ] M') (p : DivisionOctonionReal) : M →ₗ[ℝ] M' where
  toFun x := f (p ▹ x) - secondRightAssoc p f x
  map_add' x y := by
    simp only [map_add, secondRightAssoc_add_arg]
    abel
  map_smul' r x := by
    simp only [map_smul, secondRightAssoc_smul_arg, RingHom.id_apply, smul_sub]

theorem paraLeftSMulRaw_eq_extLinear (p : DivisionOctonionReal) (f : RightParaLinearMap M M') :
    paraLeftSMulRaw p f.toLinearMap =
      RightParaLinearMap.extLinear
        ((LeftOctModule.octSMulLeft (M := M') p).comp (paraLinearEquivHomRe f)) := by
  ext x
  have h_on_tmul : ∀ {u : M} (hu : u ∈ reSubmodule M) (q : DivisionOctonionReal),
      paraLeftSMulRaw p f.toLinearMap (u ◃ q) =
        RightParaLinearMap.extLinear
          ((LeftOctModule.octSMulLeft (M := M') p).comp (paraLinearEquivHomRe f)) (u ◃ q) := by
    intro u hu q
    rw [RightParaLinearMap.extLinear_octSMulRight_of_mem _ hu q]
    simp only [paraLeftSMulRaw, secondRightAssoc_def, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, paraLinearEquivHomRe_apply, RightParaLinearMap.coe_toLinearMap_apply]
    rw [sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu q p),
      f.map_octSMulRight_of_mem_reSubmodule hu q,
      f.map_octSMulRight_of_mem_reSubmodule hu (q * p), ← rightAssoc_def]
    have hmid : midAssoc p (f u) q = rightAssoc (f u) q p := by
      rw [midAssoc_eq_neg_leftAssoc, leftAssoc_eq_rightAssoc, rightAssoc_swap, neg_neg]
    rw [← hmid, midAssoc_def]
    abel
  conv_lhs => rw [eq_sum_reProj_octBasis x]
  conv_rhs => rw [eq_sum_reProj_octBasis x]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ h_on_tmul (reProj_mem _) (octBasis j)

theorem paraRightSMulRaw_eq_extLinear (f : RightParaLinearMap M M') (p : DivisionOctonionReal) :
    paraRightSMulRaw f.toLinearMap p =
      RightParaLinearMap.extLinear
        (((RightOctModule.octSMulRight (M := M')).flip p).comp (paraLinearEquivHomRe f)) := by
  ext x
  have h_on_tmul : ∀ {u : M} (hu : u ∈ reSubmodule M) (q : DivisionOctonionReal),
      paraRightSMulRaw f.toLinearMap p (u ◃ q) =
        RightParaLinearMap.extLinear
          (((RightOctModule.octSMulRight (M := M')).flip p).comp (paraLinearEquivHomRe f))
          (u ◃ q) := by
    intro u hu q
    rw [RightParaLinearMap.extLinear_octSMulRight_of_mem _ hu q]
    simp only [paraRightSMulRaw, secondRightAssoc_def, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, LinearMap.flip_apply, paraLinearEquivHomRe_apply,
      RightParaLinearMap.coe_toLinearMap_apply]
    have hpuq : p ▹ (u ◃ q) = u ◃ (p * q) := by
      rw [← sub_eq_zero.mp (midAssoc_eq_zero_of_mem_reSubmodule hu p q),
        mem_reSubmodule_iff_comm.mp hu p,
        sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu p q)]
    rw [hpuq, sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu q p),
      f.map_octSMulRight_of_mem_reSubmodule hu (p * q),
      f.map_octSMulRight_of_mem_reSubmodule hu q,
      f.map_octSMulRight_of_mem_reSubmodule hu (q * p), ← rightAssoc_def,
      rightAssoc_swap (f u) q p, sub_neg_eq_add, rightAssoc_def]
    abel
  conv_lhs => rw [eq_sum_reProj_octBasis x]
  conv_rhs => rw [eq_sum_reProj_octBasis x]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ h_on_tmul (reProj_mem _) (octBasis j)

theorem isRightParaLinear_paraLeftSMulRaw (p : DivisionOctonionReal)
    (f : RightParaLinearMap M M') :
    IsRightParaLinear (paraLeftSMulRaw p f.toLinearMap) := by
  rw [paraLeftSMulRaw_eq_extLinear]
  exact RightParaLinearMap.isRightParaLinear_extLinear _

theorem isRightParaLinear_paraRightSMulRaw (f : RightParaLinearMap M M')
    (p : DivisionOctonionReal) :
    IsRightParaLinear (paraRightSMulRaw f.toLinearMap p) := by
  rw [paraRightSMulRaw_eq_extLinear]
  exact RightParaLinearMap.isRightParaLinear_extLinear _

/-- Left `𝕆`-action `p ⊙ f` on `RightParaLinearMap M M'` (`Theorem 2.7`). -/
def paraOctSMulLeft :
    DivisionOctonionReal →ₗ[ℝ] RightParaLinearMap M M' →ₗ[ℝ] RightParaLinearMap M M' where
  toFun p :=
    { toFun f := ⟨paraLeftSMulRaw p f.toLinearMap, isRightParaLinear_paraLeftSMulRaw p f⟩
      map_add' f g := by
        ext x
        simp only [RightParaLinearMap.add_apply, RightParaLinearMap.coe_mk,
          RightParaLinearMap.toLinearMap_add, paraLeftSMulRaw, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply, RightParaLinearMap.coe_toLinearMap_apply]
        rw [map_add, secondRightAssoc_add_map]
        abel
      map_smul' r f := by
        ext x
        simp only [RightParaLinearMap.smul_apply, RightParaLinearMap.coe_mk,
          RightParaLinearMap.toLinearMap_smul, RingHom.id_apply, paraLeftSMulRaw, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.smul_apply, RightParaLinearMap.coe_toLinearMap_apply]
        rw [octSMulLeft_smul_right, secondRightAssoc_smul_map, smul_add] }
  map_add' p q := by
    ext f x
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, RightParaLinearMap.add_apply,
      RightParaLinearMap.coe_mk, paraLeftSMulRaw, RightParaLinearMap.coe_toLinearMap_apply]
    rw [octSMulLeft_add_left, secondRightAssoc_add_left]
    abel
  map_smul' r p := by
    ext f x
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RightParaLinearMap.smul_apply,
      RightParaLinearMap.coe_mk, RingHom.id_apply, paraLeftSMulRaw,
      RightParaLinearMap.coe_toLinearMap_apply]
    rw [octSMulLeft_smul_left, secondRightAssoc_smul_left, smul_add]

/-- Right `𝕆`-action `f ⊙ p` on `RightParaLinearMap M M'` (`Theorem 2.7`). -/
def paraOctSMulRight :
    RightParaLinearMap M M' →ₗ[ℝ] DivisionOctonionReal →ₗ[ℝ] RightParaLinearMap M M' where
  toFun f :=
    { toFun p := ⟨paraRightSMulRaw f.toLinearMap p, isRightParaLinear_paraRightSMulRaw f p⟩
      map_add' p q := by
        ext x
        simp only [RightParaLinearMap.add_apply, RightParaLinearMap.coe_mk, paraRightSMulRaw,
          LinearMap.coe_mk, AddHom.coe_mk, RightParaLinearMap.coe_toLinearMap_apply]
        rw [octSMulLeft_add_left, map_add, secondRightAssoc_add_left]
        abel
      map_smul' r p := by
        ext x
        simp only [RightParaLinearMap.smul_apply, RightParaLinearMap.coe_mk, RingHom.id_apply,
          paraRightSMulRaw, LinearMap.coe_mk, AddHom.coe_mk,
          RightParaLinearMap.coe_toLinearMap_apply]
        rw [octSMulLeft_smul_left, map_smul, secondRightAssoc_smul_left, smul_sub] }
  map_add' f g := by
    ext p x
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, RightParaLinearMap.add_apply,
      RightParaLinearMap.coe_mk, RightParaLinearMap.toLinearMap_add, paraRightSMulRaw,
      RightParaLinearMap.coe_toLinearMap_apply]
    rw [secondRightAssoc_add_map]
    abel
  map_smul' r f := by
    ext p x
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RightParaLinearMap.smul_apply,
      RightParaLinearMap.coe_mk, RingHom.id_apply, RightParaLinearMap.toLinearMap_smul,
      paraRightSMulRaw, RightParaLinearMap.coe_toLinearMap_apply]
    rw [secondRightAssoc_smul_map, smul_sub]

private theorem paraOctSMulLeft_apply_mem (p : DivisionOctonionReal)
    (f : RightParaLinearMap M M') {u : M} (hu : u ∈ reSubmodule M) :
    paraOctSMulLeft p f u = p ▹ f u := by
  change paraLeftSMulRaw p f.toLinearMap u = p ▹ f u
  rw [paraLeftSMulRaw_eq_extLinear]
  simpa using RightParaLinearMap.extLinear_octSMulRight_of_mem
    ((LeftOctModule.octSMulLeft (M := M') p).comp (paraLinearEquivHomRe f)) hu 1

private theorem paraOctSMulRight_apply_mem (f : RightParaLinearMap M M')
    (p : DivisionOctonionReal) {u : M} (hu : u ∈ reSubmodule M) :
    paraOctSMulRight f p u = f u ◃ p := by
  change paraRightSMulRaw f.toLinearMap p u = f u ◃ p
  rw [paraRightSMulRaw_eq_extLinear]
  simpa using RightParaLinearMap.extLinear_octSMulRight_of_mem
    (((RightOctModule.octSMulRight (M := M')).flip p).comp (paraLinearEquivHomRe f)) hu 1

/-- Theorem 2.7 (`251103Oselfadjoint.tex:402-409`, `\label{thm:para_bimodule}`):
for any two `𝕆`-bimodules `M, M'`, `RightParaLinearMap M M'` (`Hom_{RO}(M, M')`) is an
`𝕆`-bimodule under `(p ⊙ f)(x) = p ▹ f(x) + B_p(f, x)` and
`(f ⊙ p)(x) = f(p ▹ x) - B_p(f, x)`. -/
instance instOctBimoduleRightParaLinearMap : OctBimodule (RightParaLinearMap M M') where
  octSMulRight := paraOctSMulRight
  octSMulRight_one f := RightParaLinearMap.ext_reSubmodule fun u hu ↦ by
    rw [paraOctSMulRight_apply_mem f 1 hu, octSMulRight_one]
  rightAssoc_swap f p q := RightParaLinearMap.ext_reSubmodule fun u hu ↦ by
    simp only [RightParaLinearMap.sub_apply, RightParaLinearMap.neg_apply,
      paraOctSMulRight_apply_mem _ _ hu]
    exact rightAssoc_swap (f u) p q
  octSMulLeft := paraOctSMulLeft
  octSMulLeft_one f := RightParaLinearMap.ext_reSubmodule fun u hu ↦ by
    rw [paraOctSMulLeft_apply_mem 1 f hu, octSMulLeft_one]
  leftAssoc_swap p q f := RightParaLinearMap.ext_reSubmodule fun u hu ↦ by
    simp only [RightParaLinearMap.sub_apply, RightParaLinearMap.neg_apply,
      paraOctSMulLeft_apply_mem _ _ hu]
    exact leftAssoc_swap p q (f u)
  leftAssoc_eq_midAssoc p q f := RightParaLinearMap.ext_reSubmodule fun u hu ↦ by
    change paraOctSMulLeft (p * q) f u - paraOctSMulLeft p (paraOctSMulLeft q f) u =
      paraOctSMulRight (paraOctSMulLeft q f) p u - paraOctSMulLeft q (paraOctSMulRight f p) u
    simp only [paraOctSMulLeft_apply_mem _ _ hu, paraOctSMulRight_apply_mem _ _ hu]
    exact OctBimodule.leftAssoc_eq_midAssoc p q (f u)
  midAssoc_eq_rightAssoc q f p := RightParaLinearMap.ext_reSubmodule fun u hu ↦ by
    change paraOctSMulRight (paraOctSMulLeft q f) p u - paraOctSMulLeft q (paraOctSMulRight f p) u =
      paraOctSMulRight (paraOctSMulRight f p) q u - paraOctSMulRight f (p * q) u
    simp only [paraOctSMulLeft_apply_mem _ _ hu, paraOctSMulRight_apply_mem _ _ hu]
    exact OctBimodule.midAssoc_eq_rightAssoc q (f u) p

/-- Explicit formula `(p ⊙ f)(x) = p ▹ f(x) + B_p(f, x)` (`251103Oselfadjoint.tex:406,809`). -/
theorem RightParaLinearMap.octSMulLeft_apply (p : DivisionOctonionReal)
    (f : RightParaLinearMap M M') (x : M) :
    (p ▹ f) x = p ▹ f x + secondRightAssoc p f.toLinearMap x := by rfl

/-- Explicit formula `(f ⊙ p)(x) = f(p ▹ x) - B_p(f, x)` (`251103Oselfadjoint.tex:407,808`). -/
theorem RightParaLinearMap.octSMulRight_apply (f : RightParaLinearMap M M')
    (p : DivisionOctonionReal) (x : M) :
    (f ◃ p) x = f (p ▹ x) - secondRightAssoc p f.toLinearMap x := by rfl

@[simp]
theorem RightParaLinearMap.octSMulLeft_apply_of_mem_reSubmodule (p : DivisionOctonionReal)
    (f : RightParaLinearMap M M') {u : M} (hu : u ∈ reSubmodule M) :
    (p ▹ f) u = p ▹ f u :=
  paraOctSMulLeft_apply_mem p f hu

@[simp]
theorem RightParaLinearMap.octSMulRight_apply_of_mem_reSubmodule (f : RightParaLinearMap M M')
    (p : DivisionOctonionReal) {u : M} (hu : u ∈ reSubmodule M) :
    (f ◃ p) u = f u ◃ p :=
  paraOctSMulRight_apply_mem f p hu

/-- Every right `𝕆`-linear map between `𝕆`-bimodules maps `Re M` into `Re M'`. -/
theorem IsRightOctLinear.map_mem_reSubmodule {f : M →ₗ[ℝ] M'} (hf : IsRightOctLinear f)
    {u : M} (hu : u ∈ reSubmodule M) :
    f u ∈ reSubmodule M' := by
  rw [mem_reSubmodule_iff]
  intro p q
  rw [leftAssoc_eq_rightAssoc, rightAssoc_def, ← hf p u, ← hf q (u ◃ p), ← hf (p * q) u,
    ← map_sub, ← rightAssoc_def, rightAssoc_eq_zero_of_mem_reSubmodule hu p q, map_zero]

/-- Every right `𝕆`-linear map between `𝕆`-bimodules is automatically left `𝕆`-linear
(`251103Oselfadjoint.tex:652`, citing Remark 3.2 of `[26]`). -/
theorem IsRightOctLinear.isLeftOctLinear {f : M →ₗ[ℝ] M'} (hf : IsRightOctLinear f) :
    IsLeftOctLinear f := by
  intro p x
  conv_lhs => rw [eq_sum_reProj_octBasis x]
  conv_rhs => rw [eq_sum_reProj_octBasis x]
  rw [map_sum (LeftOctModule.octSMulLeft p), map_sum, map_sum,
    map_sum (LeftOctModule.octSMulLeft p)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set u := reProj (x ◃ star (octBasis j))
  have hu : u ∈ reSubmodule M := reProj_mem _
  have hfu : f u ∈ reSubmodule M' := hf.map_mem_reSubmodule hu
  have hpu : p ▹ (u ◃ octBasis j) = u ◃ (p * octBasis j) := by
    rw [← sub_eq_zero.mp (midAssoc_eq_zero_of_mem_reSubmodule hu p (octBasis j)),
      mem_reSubmodule_iff_comm.mp hu p,
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu p (octBasis j))]
  have hpfu : p ▹ (f u ◃ octBasis j) = f u ◃ (p * octBasis j) := by
    rw [← sub_eq_zero.mp (midAssoc_eq_zero_of_mem_reSubmodule hfu p (octBasis j)),
      mem_reSubmodule_iff_comm.mp hfu p,
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hfu p (octBasis j))]
  rw [hpu, hf (p * octBasis j) u, hf (octBasis j) u, hpfu]

/-- Every right `𝕆`-linear map between `𝕆`-bimodules commutes with `reProj`
(`251103Oselfadjoint.tex:653`). -/
theorem IsRightOctLinear.map_reProj {f : M →ₗ[ℝ] M'} (hf : IsRightOctLinear f) (x : M) :
    f (reProj x) = reProj (f x) := by
  have hfl := hf.isLeftOctLinear
  simp only [reProj_eq_formula, map_sub, map_smul, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hf (octBasis i.succ) _, hfl (octBasis i.succ) x]

/-- Equation (5.2) (`251103Oselfadjoint.tex:814`, `\label{eq:re LO=O}`):
`f ∈ Re Hom_{RO}(M, M')` iff `f` is right `𝕆`-linear. -/
theorem mem_reSubmodule_rightParaLinearMap_iff {f : RightParaLinearMap M M'} :
    f ∈ reSubmodule (RightParaLinearMap M M') ↔ IsRightOctLinear f.toLinearMap := by
  rw [mem_reSubmodule_iff_comm]
  constructor
  · intro h p x
    have hfu_mem : ∀ {u : M}, u ∈ reSubmodule M → f u ∈ reSubmodule M' := by
      intro u hu
      rw [mem_reSubmodule_iff_comm]
      intro q
      have hq := DFunLike.congr_fun (h q) u
      rwa [f.octSMulLeft_apply_of_mem_reSubmodule q hu,
        f.octSMulRight_apply_of_mem_reSubmodule q hu] at hq
    conv_lhs => rw [eq_sum_reProj_octBasis x]
    conv_rhs => rw [eq_sum_reProj_octBasis x]
    rw [show (∑ j : Fin 8, reProj (x ◃ star (octBasis j)) ◃ octBasis j) ◃ p =
        ∑ j : Fin 8, (reProj (x ◃ star (octBasis j)) ◃ octBasis j) ◃ p from
      map_sum ((RightOctModule.octSMulRight (M := M)).flip p) _ _,
      map_sum, map_sum,
      show (∑ j : Fin 8, f.toLinearMap (reProj (x ◃ star (octBasis j)) ◃ octBasis j)) ◃ p =
        ∑ j : Fin 8, f.toLinearMap (reProj (x ◃ star (octBasis j)) ◃ octBasis j) ◃ p from
      map_sum ((RightOctModule.octSMulRight (M := M')).flip p) _ _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hu : reProj (x ◃ star (octBasis j)) ∈ reSubmodule M := reProj_mem _
    simp only [RightParaLinearMap.coe_toLinearMap_apply]
    rw [sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu (octBasis j) p),
      f.map_octSMulRight_of_mem_reSubmodule hu (octBasis j * p),
      f.map_octSMulRight_of_mem_reSubmodule hu (octBasis j),
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule (hfu_mem hu) (octBasis j) p)]
  · intro hf p
    refine RightParaLinearMap.ext_reSubmodule fun u hu ↦ ?_
    rw [f.octSMulLeft_apply_of_mem_reSubmodule p hu,
      f.octSMulRight_apply_of_mem_reSubmodule p hu]
    exact mem_reSubmodule_iff_comm.mp (hf.map_mem_reSubmodule hu) p

private theorem octSMulRight_sum_left {N : Type*} [AddCommGroup N] [Module ℝ N] [RightOctModule N]
    {ι : Type*} (s : Finset ι) (g : ι → N) (p : DivisionOctonionReal) :
    (∑ i ∈ s, g i) ◃ p = ∑ i ∈ s, g i ◃ p :=
  map_sum ((RightOctModule.octSMulRight (M := N)).flip p) g s

private theorem oct_associator_mul_self_right (x r s : DivisionOctonionReal) :
    associator x (r * s) r = associator x s r * r := by
  rw [← associator_cycle_left x (r * s) r, associator_swap_right (r * s) x r,
    associator_mul_left_self r s x, ← neg_mul, associator_swap_outer r s x]

private theorem rightAssoc_mul_self_right (m' : M') (r s : DivisionOctonionReal) :
    rightAssoc m' (r * s) r = rightAssoc m' s r ◃ r := by
  let L : (reSubmodule M' ⊗[ℝ] DivisionOctonionReal) →ₗ[ℝ] M' :=
    (((RightOctModule.octSMulRight (M := M')).flip r).comp
      ((RightOctModule.octSMulRight (M := M')).flip (r * s)) -
      (RightOctModule.octSMulRight (M := M')).flip ((r * s) * r)).comp
      octBimoduleTensorEquiv.toLinearMap
  let R : (reSubmodule M' ⊗[ℝ] DivisionOctonionReal) →ₗ[ℝ] M' :=
    ((RightOctModule.octSMulRight (M := M')).flip r).comp
      ((((RightOctModule.octSMulRight (M := M')).flip r).comp
        ((RightOctModule.octSMulRight (M := M')).flip s) -
        (RightOctModule.octSMulRight (M := M')).flip (s * r)).comp
        octBimoduleTensorEquiv.toLinearMap)
  have hLR : L = R := TensorProduct.ext' fun u x ↦ by
    simp only [L, R, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.flip_apply,
      LinearEquiv.coe_coe, octBimoduleTensorEquiv_tmul]
    rw [sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule u.2 x (r * s)),
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule u.2 (x * (r * s)) r),
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule u.2 x ((r * s) * r)),
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule u.2 x s),
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule u.2 (x * s) r),
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule u.2 x (s * r)),
      ← octSMulRight_sub_right, ← octSMulRight_sub_right,
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule u.2 (x * s * r - x * (s * r)) r),
      ← associator_apply, ← associator_apply, oct_associator_mul_self_right]
  simpa [L, R, rightAssoc_def] using DFunLike.congr_fun hLR (octBimoduleTensorEquiv.symm m')

/-- Identity (5.5) (`251103Oselfadjoint.tex:823`, `\label{eq:Brtxr}`):
`B_r(f, r ▹ x) = B_r(f, x) ◃ r` for any `f ∈ Hom_{RO}(M, M')`, `r ∈ 𝕆`, and `x ∈ M`. -/
theorem secondRightAssoc_octSMulLeft_self (f : RightParaLinearMap M M')
    (r : DivisionOctonionReal) (x : M) :
    secondRightAssoc r f.toLinearMap (r ▹ x) = secondRightAssoc r f.toLinearMap x ◃ r := by
  have h_on_tmul : ∀ {u : M} (hu : u ∈ reSubmodule M) (s : DivisionOctonionReal),
      secondRightAssoc r f.toLinearMap (r ▹ (u ◃ s)) =
        secondRightAssoc r f.toLinearMap (u ◃ s) ◃ r := by
    intro u hu s
    have hrus : r ▹ (u ◃ s) = u ◃ (r * s) := by
      rw [← sub_eq_zero.mp (midAssoc_eq_zero_of_mem_reSubmodule hu r s),
        mem_reSubmodule_iff_comm.mp hu r,
        sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu r s)]
    rw [hrus, secondRightAssoc, secondRightAssoc]
    simp only [RightParaLinearMap.coe_toLinearMap_apply]
    rw [sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu (r * s) r),
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu s r),
      f.map_octSMulRight_of_mem_reSubmodule hu (r * s),
      f.map_octSMulRight_of_mem_reSubmodule hu ((r * s) * r),
      f.map_octSMulRight_of_mem_reSubmodule hu s,
      f.map_octSMulRight_of_mem_reSubmodule hu (s * r),
      ← rightAssoc_def, ← rightAssoc_def]
    exact rightAssoc_mul_self_right (f u) r s
  conv_lhs => rw [eq_sum_reProj_octBasis x]
  conv_rhs => rw [eq_sum_reProj_octBasis x]
  let BL : M →ₗ[ℝ] M' :=
    { toFun y := secondRightAssoc r f.toLinearMap y
      map_add' y₁ y₂ := secondRightAssoc_add_arg r f.toLinearMap y₁ y₂
      map_smul' c y := secondRightAssoc_smul_arg c r f.toLinearMap y }
  rw [map_sum (LeftOctModule.octSMulLeft r),
    show secondRightAssoc r f.toLinearMap
        (∑ j : Fin 8, r ▹ (reProj (x ◃ star (octBasis j)) ◃ octBasis j)) =
      ∑ j : Fin 8, secondRightAssoc r f.toLinearMap
        (r ▹ (reProj (x ◃ star (octBasis j)) ◃ octBasis j)) from
      map_sum BL _ _,
    show secondRightAssoc r f.toLinearMap
        (∑ j : Fin 8, reProj (x ◃ star (octBasis j)) ◃ octBasis j) =
      ∑ j : Fin 8, secondRightAssoc r f.toLinearMap
        (reProj (x ◃ star (octBasis j)) ◃ octBasis j) from
      map_sum BL _ _,
    octSMulRight_sum_left]
  exact Finset.sum_congr rfl fun j _ ↦ h_on_tmul (reProj_mem _) (octBasis j)

private theorem octBimodule_moufang_middle_inv (m' : M') {r : DivisionOctonionReal} (hr : r ≠ 0)
    (s : DivisionOctonionReal) :
    (r ▹ m') ◃ s = (r ▹ (m' ◃ (s * r⁻¹))) ◃ r := by
  let L : (reSubmodule M' ⊗[ℝ] DivisionOctonionReal) →ₗ[ℝ] M' :=
    ((RightOctModule.octSMulRight (M := M')).flip s).comp
      ((LeftOctModule.octSMulLeft (M := M') r).comp octBimoduleTensorEquiv.toLinearMap)
  let R : (reSubmodule M' ⊗[ℝ] DivisionOctonionReal) →ₗ[ℝ] M' :=
    ((RightOctModule.octSMulRight (M := M')).flip r).comp
      ((LeftOctModule.octSMulLeft (M := M') r).comp
        (((RightOctModule.octSMulRight (M := M')).flip (s * r⁻¹)).comp
          octBimoduleTensorEquiv.toLinearMap))
  have hLR : L = R := TensorProduct.ext' fun u z ↦ by
    simp only [L, R, LinearMap.comp_apply, LinearMap.flip_apply, LinearEquiv.coe_coe,
      octBimoduleTensorEquiv_tmul]
    have hpu : ∀ a b : DivisionOctonionReal, (r ▹ (u.1 ◃ a)) ◃ b = u.1 ◃ ((r * a) * b) := by
      intro a b
      rw [← sub_eq_zero.mp (midAssoc_eq_zero_of_mem_reSubmodule u.2 r a),
        mem_reSubmodule_iff_comm.mp u.2 r,
        sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule u.2 r a),
        sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule u.2 (r * a) b)]
    rw [hpu z s, sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule u.2 z (s * r⁻¹)),
      hpu (z * (s * r⁻¹)) r, ← moufang_middle r z (s * r⁻¹)]
    have hrinv : s * r⁻¹ * r = s := octSMulRight_inv_cancel' s hr
    rw [hrinv]
  simpa [L, R] using DFunLike.congr_fun hLR (octBimoduleTensorEquiv.symm m')

private theorem octBimodule_moufang_right_inv (m' : M') {r : DivisionOctonionReal} (hr : r ≠ 0)
    (s : DivisionOctonionReal) :
    (m' ◃ r) ◃ s = (m' ◃ ((r * s) * r)) ◃ r⁻¹ := by
  let L : (reSubmodule M' ⊗[ℝ] DivisionOctonionReal) →ₗ[ℝ] M' :=
    ((RightOctModule.octSMulRight (M := M')).flip s).comp
      (((RightOctModule.octSMulRight (M := M')).flip r).comp octBimoduleTensorEquiv.toLinearMap)
  let R : (reSubmodule M' ⊗[ℝ] DivisionOctonionReal) →ₗ[ℝ] M' :=
    ((RightOctModule.octSMulRight (M := M')).flip r⁻¹).comp
      (((RightOctModule.octSMulRight (M := M')).flip ((r * s) * r)).comp
        octBimoduleTensorEquiv.toLinearMap)
  have hLR : L = R := TensorProduct.ext' fun u z ↦ by
    simp only [L, R, LinearMap.comp_apply, LinearMap.flip_apply, LinearEquiv.coe_coe,
      octBimoduleTensorEquiv_tmul]
    rw [sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule u.2 z r),
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule u.2 (z * r) s),
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule u.2 z ((r * s) * r)),
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule u.2 (z * ((r * s) * r)) r⁻¹),
      CayleyDickson.moufang_right (x := z) (y := s) (z := r)]
    have hrinv : ((z * r) * s) * r * r⁻¹ = (z * r) * s :=
      octSMulRight_inv_cancel ((z * r) * s) hr
    rw [hrinv]
  simpa [L, R] using DFunLike.congr_fun hLR (octBimoduleTensorEquiv.symm m')

/-- Lemma 5.1, Eq. (5.6) (`251103Oselfadjoint.tex:832`, `\label{eq:T p}`):
for any `f ∈ Hom_{RO}(M, M')` and `r ≠ 0`, `(r ⊙ f)(x) = (r ▹ f(x ◃ r⁻¹)) ◃ r`. -/
theorem RightParaLinearMap.octSMulLeft_apply_inv (f : RightParaLinearMap M M')
    {r : DivisionOctonionReal} (hr : r ≠ 0) (x : M) :
    (r ▹ f) x = (r ▹ f (x ◃ r⁻¹)) ◃ r := by
  have h_on_tmul : ∀ {u : M} (hu : u ∈ reSubmodule M) (s : DivisionOctonionReal),
      (r ▹ f) (u ◃ s) = (r ▹ f ((u ◃ s) ◃ r⁻¹)) ◃ r := by
    intro u hu s
    have h1 : (r ▹ f) (u ◃ s) = (r ▹ f u) ◃ s := by
      rw [(r ▹ f).map_octSMulRight_of_mem_reSubmodule hu s,
        f.octSMulLeft_apply_of_mem_reSubmodule r hu]
    rw [h1, sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu s r⁻¹),
      f.map_octSMulRight_of_mem_reSubmodule hu (s * r⁻¹)]
    exact octBimodule_moufang_middle_inv (f u) hr s
  conv_lhs => rw [eq_sum_reProj_octBasis x]
  conv_rhs => rw [eq_sum_reProj_octBasis x]
  rw [map_sum, octSMulRight_sum_left, map_sum,
    map_sum (LeftOctModule.octSMulLeft r), octSMulRight_sum_left]
  exact Finset.sum_congr rfl fun j _ ↦ h_on_tmul (reProj_mem _) (octBasis j)

/-- Lemma 5.1, Eq. (5.7) (`251103Oselfadjoint.tex:833`, `\label{eq:p T}`):
for any `f ∈ Hom_{RO}(M, M')` and `r ≠ 0`, `(f ⊙ r)(x) = f((r ▹ x) ◃ r) ◃ r⁻¹`. -/
theorem RightParaLinearMap.octSMulRight_apply_inv (f : RightParaLinearMap M M')
    {r : DivisionOctonionReal} (hr : r ≠ 0) (x : M) :
    (f ◃ r) x = f ((r ▹ x) ◃ r) ◃ r⁻¹ := by
  have h_on_tmul : ∀ {u : M} (hu : u ∈ reSubmodule M) (s : DivisionOctonionReal),
      (f ◃ r) (u ◃ s) = f ((r ▹ (u ◃ s)) ◃ r) ◃ r⁻¹ := by
    intro u hu s
    have h1 : (f ◃ r) (u ◃ s) = (f u ◃ r) ◃ s := by
      rw [(f ◃ r).map_octSMulRight_of_mem_reSubmodule hu s,
        f.octSMulRight_apply_of_mem_reSubmodule r hu]
    have hrus : (r ▹ (u ◃ s)) ◃ r = u ◃ ((r * s) * r) := by
      rw [← sub_eq_zero.mp (midAssoc_eq_zero_of_mem_reSubmodule hu r s),
        mem_reSubmodule_iff_comm.mp hu r,
        sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu r s),
        sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu (r * s) r)]
    rw [h1, hrus, f.map_octSMulRight_of_mem_reSubmodule hu ((r * s) * r)]
    exact octBimodule_moufang_right_inv (f u) hr s
  conv_lhs => rw [eq_sum_reProj_octBasis x]
  conv_rhs => rw [eq_sum_reProj_octBasis x]
  rw [map_sum, map_sum (LeftOctModule.octSMulLeft r), octSMulRight_sum_left, map_sum,
    octSMulRight_sum_left]
  exact Finset.sum_congr rfl fun j _ ↦ h_on_tmul (reProj_mem _) (octBasis j)

end BimoduleDomain

end Papers.arxiv_2512_04707
