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

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Symmetric

import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Symmetric 2-Tensors, Contractions, and `GL(V)` Action

This module formalizes the symmetric 2-tensor calculus from Section 1.2 (notation and tensor
contractions) and Definition `def:ActSymSec` (`ActSym`) of Puzio–McCrosson,
*Convolutions and Gaussians in Renormalization* (`arXiv:2511.10663v1`), on canonical `Mathlib`
and `TauCeti` carriers (`TauCeti.symmetricTensors ℝ V` and `LinearMap.symmetricTensorsRestrict`).

## Main declarations

* `Sym2Tensor`: symmetric 2-tensors `↥(TauCeti.symmetricTensors ℝ V)`, with symmetrization
  `symmetrizeTensor` and rank-one elements `rankOneSym`.
* `contractTensor`, `contractRight`, `contractLeft`, `comp_eq_contractTensor`,
  `Sym2Tensor.toLin`, `tensorToBilinDual`, `Sym2Tensor.toBilin`: tensor contractions and induced
  linear maps `V* →ₗ[ℝ] V` and symmetric bilinear forms on `V*`.
* `tensorToBilinDualEquiv`, `symmBilinDualSubmodule`, `Sym2Tensor.ofBilin`,
  `sym2ToSymmBilinEquiv`, `sym2ToSymmBilinSubtypeEquiv`, `Sym2Tensor.toLin_injective`:
  finite-dimensional identifications and nondegeneracy.
* `actSymHom`, `actSym`, `actSymEquiv`, `actSym_toLin`, `actSym_toBilin`, `actSym_rankOneSym`:
  the `GL(V)` action `(M ⊗ M)` on symmetric 2-tensors via `LinearMap.symmetricTensorsRestrict`.
-/

public section

namespace Papers.arxiv_2511_10663

open TensorProduct

section Sym2Tensors

/-- Symmetric 2-tensors on a real vector space `V`, realized as `TauCeti.symmetricTensors ℝ V`. -/
abbrev Sym2Tensor (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  ↥(TauCeti.symmetricTensors ℝ V)

/-- Symmetrization `V ⊗[ℝ] V →ₗ[ℝ] Sym2Tensor V` sending `u ⊗ₜ v` to `u ⊗ₜ v + v ⊗ₜ u`. -/
def symmetrizeTensor (V : Type*) [AddCommGroup V] [Module ℝ V] :
    V ⊗[ℝ] V →ₗ[ℝ] Sym2Tensor V :=
  LinearMap.codRestrict (TauCeti.symmetricTensors ℝ V)
    (LinearMap.id + (TensorProduct.comm ℝ V V).toLinearMap)
    fun t ↦ TauCeti.add_comm_mem_symmetricTensors t

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Extensionality for `Sym2Tensor V` via underlying elements of `V ⊗[ℝ] V`. -/
theorem Sym2Tensor.ext {C₁ C₂ : Sym2Tensor V} (h : (C₁ : V ⊗[ℝ] V) = C₂) : C₁ = C₂ :=
  Subtype.ext h

/-- Swapping factors leaves the underlying tensor of a `Sym2Tensor V` invariant. -/
theorem Sym2Tensor.comm_coe (C : Sym2Tensor V) :
    TensorProduct.comm ℝ V V (C : V ⊗[ℝ] V) = C :=
  (TauCeti.mem_symmetricTensors (x := (C : V ⊗[ℝ] V))).mp C.2

/-- Underlying tensor of `symmetrizeTensor V t`. -/
@[simp]
theorem coe_symmetrizeTensor_apply (t : V ⊗[ℝ] V) :
    (symmetrizeTensor V t : V ⊗[ℝ] V) = t + TensorProduct.comm ℝ V V t := by
  rfl

/-- Underlying tensor of `symmetrizeTensor V (u ⊗ₜ v)`. -/
theorem coe_symmetrizeTensor_tmul (u v : V) :
    (symmetrizeTensor V (u ⊗ₜ[ℝ] v) : V ⊗[ℝ] V) = u ⊗ₜ[ℝ] v + v ⊗ₜ[ℝ] u := by
  simp

/-- Rank-one symmetric 2-tensor `u ⊗ₜ u` associated to `u : V`. -/
def rankOneSym (u : V) : Sym2Tensor V :=
  ⟨u ⊗ₜ[ℝ] u, TauCeti.mem_symmetricTensors.mpr (TensorProduct.comm_tmul ℝ V V u u)⟩

/-- Underlying tensor of `rankOneSym u`. -/
@[simp]
theorem coe_rankOneSym (u : V) : (rankOneSym u : V ⊗[ℝ] V) = u ⊗ₜ[ℝ] u := by
  rfl

/-- Negating the vector preserves `rankOneSym`. -/
@[simp]
theorem rankOneSym_neg (u : V) : rankOneSym (-u) = rankOneSym u := by
  ext
  simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]

/-- Scaling a vector scales `rankOneSym` quadratically. -/
@[simp]
theorem rankOneSym_smul (r : ℝ) (u : V) :
    rankOneSym (r • u) = (r * r) • rankOneSym u := by
  ext
  simp [TensorProduct.smul_tmul, TensorProduct.tmul_smul, mul_smul]

end Sym2Tensors

section Contractions

/-- General tensor contraction `(A ⊗[ℝ] Dual ℝ B) →ₗ[ℝ] (B ⊗[ℝ] C) →ₗ[ℝ] (A ⊗[ℝ] C)`,
sending `(a ⊗ₜ b') ⊗ (b ⊗ₜ c)` to `(b' b) • (a ⊗ₜ c)`. -/
def contractTensor {A B C : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C] :
    (A ⊗[ℝ] Module.Dual ℝ B) →ₗ[ℝ] (B ⊗[ℝ] C) →ₗ[ℝ] (A ⊗[ℝ] C) :=
  TensorProduct.lift <| LinearMap.mk₂ ℝ
    (fun a b' ↦ TensorProduct.lift <| LinearMap.mk₂ ℝ
      (fun b c ↦ b' b • (a ⊗ₜ[ℝ] c))
      (fun b₁ b₂ c ↦ by simp [add_smul])
      (fun r b c ↦ by simp [mul_smul])
      (fun b c₁ c₂ ↦ by simp [tmul_add, smul_add])
      (fun r b c ↦ by simp only [tmul_smul]; rw [smul_comm]))
    (fun a₁ a₂ b' ↦ by
      apply TensorProduct.ext'
      intro b c
      simp [add_tmul, smul_add])
    (fun r a b' ↦ by
      apply TensorProduct.ext'
      intro b c
      simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.smul_apply, smul_tmul']
      rw [smul_comm])
    (fun a b'₁ b'₂ ↦ by
      apply TensorProduct.ext'
      intro b c
      simp [add_smul])
    (fun r a b' ↦ by
      apply TensorProduct.ext'
      intro b c
      simp [mul_smul])

/-- Evaluation of `contractTensor` on pure tensors. -/
@[simp]
theorem contractTensor_tmul {A B C : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    (a : A) (b' : Module.Dual ℝ B) (b : B) (c : C) :
    contractTensor (a ⊗ₜ[ℝ] b') (b ⊗ₜ[ℝ] c) = b' b • (a ⊗ₜ[ℝ] c) := by
  simp only [contractTensor, TensorProduct.lift.tmul, LinearMap.mk₂_apply]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Right contraction `(V ⊗[ℝ] V) →ₗ[ℝ] Module.Dual ℝ V →ₗ[ℝ] V`, mapping `u ⊗ₜ v` and `k`
to `k v • u` (written `Ck` in the paper). -/
def contractRight : (V ⊗[ℝ] V) →ₗ[ℝ] Module.Dual ℝ V →ₗ[ℝ] V :=
  TensorProduct.lift <| LinearMap.mk₂ ℝ
    (fun u v ↦ (LinearMap.toSpanSingleton ℝ V u).comp (Module.Dual.eval ℝ V v))
    (fun u₁ u₂ v ↦ by
      ext k
      simp [smul_add])
    (fun r u v ↦ by
      ext k
      simp only [LinearMap.comp_apply, Module.Dual.eval_apply, LinearMap.toSpanSingleton_apply,
        LinearMap.smul_apply]
      rw [smul_comm])
    (fun u v₁ v₂ ↦ by
      ext k
      simp [add_smul])
    (fun r u v ↦ by
      ext k
      simp [mul_smul])

/-- Evaluation of `contractRight` on a pure tensor. -/
@[simp]
theorem contractRight_tmul (u v : V) (k : Module.Dual ℝ V) :
    contractRight (u ⊗ₜ[ℝ] v) k = k v • u := by
  simp only [contractRight, TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.comp_apply,
    Module.Dual.eval_apply, LinearMap.toSpanSingleton_apply]

/-- Left contraction `Module.Dual ℝ V →ₗ[ℝ] (V ⊗[ℝ] V) →ₗ[ℝ] V`, mapping `k` and `u ⊗ₜ v`
to `k u • v` (written `kC` in the paper). -/
def contractLeft : Module.Dual ℝ V →ₗ[ℝ] (V ⊗[ℝ] V) →ₗ[ℝ] V where
  toFun k := TensorProduct.lift <| LinearMap.mk₂ ℝ
    (fun u v ↦ k u • v)
    (fun u₁ u₂ v ↦ by simp [add_smul])
    (fun r u v ↦ by simp [mul_smul])
    (fun u v₁ v₂ ↦ by simp [smul_add])
    (fun r u v ↦ by rw [smul_comm])
  map_add' k₁ k₂ := by
    apply TensorProduct.ext'
    intro u v
    simp [add_smul]
  map_smul' r k := by
    apply TensorProduct.ext'
    intro u v
    simp [mul_smul]

/-- Evaluation of `contractLeft` on a pure tensor. -/
@[simp]
theorem contractLeft_tmul (k : Module.Dual ℝ V) (u v : V) :
    contractLeft k (u ⊗ₜ[ℝ] v) = k u • v := by
  simp only [contractLeft, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply]

/-- Left contraction after swapping factors equals right contraction. -/
@[simp]
theorem contractLeft_comm (k : Module.Dual ℝ V) (t : V ⊗[ℝ] V) :
    contractLeft k (TensorProduct.comm ℝ V V t) = contractRight t k := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => simp
  | add x y hx hy => simp [hx, hy]

/-- Left and right contractions agree on symmetric 2-tensors: `kC = Ck`. -/
theorem contractLeft_eq_contractRight (k : Module.Dual ℝ V) (C : Sym2Tensor V) :
    contractLeft k (C : V ⊗[ℝ] V) = contractRight (C : V ⊗[ℝ] V) k := by
  calc
    contractLeft k (C : V ⊗[ℝ] V)
        = contractLeft k (TensorProduct.comm ℝ V V (C : V ⊗[ℝ] V)) := by
      simp [Sym2Tensor.comm_coe]
    _ = contractRight (C : V ⊗[ℝ] V) k := contractLeft_comm k (C : V ⊗[ℝ] V)

/-- The linear map `Sym2Tensor V →ₗ[ℝ] Module.Dual ℝ V →ₗ[ℝ] V` sending `C` to `k ↦ Ck`. -/
def Sym2Tensor.toLinHom : Sym2Tensor V →ₗ[ℝ] Module.Dual ℝ V →ₗ[ℝ] V :=
  contractRight.comp (TauCeti.symmetricTensors ℝ V).subtype

/-- Unfolding lemma for `Sym2Tensor.toLinHom`. -/
theorem Sym2Tensor.toLinHom_def :
    (Sym2Tensor.toLinHom (V := V)) =
      contractRight.comp (TauCeti.symmetricTensors ℝ V).subtype := by
  rfl

/-- The linear map `Module.Dual ℝ V →ₗ[ℝ] V` induced by a symmetric 2-tensor `C` via
contraction (`k ↦ Ck`). -/
def Sym2Tensor.toLin (C : Sym2Tensor V) : Module.Dual ℝ V →ₗ[ℝ] V :=
  Sym2Tensor.toLinHom C

/-- Unfolding lemma for `Sym2Tensor.toLin`. -/
theorem Sym2Tensor.toLin_def (C : Sym2Tensor V) :
    C.toLin = contractRight (C : V ⊗[ℝ] V) := by
  rfl

/-- `C.toLin k` also equals the left contraction `contractLeft k C`. -/
theorem Sym2Tensor.toLin_eq_contractLeft (C : Sym2Tensor V) (k : Module.Dual ℝ V) :
    C.toLin k = contractLeft k (C : V ⊗[ℝ] V) :=
  (contractLeft_eq_contractRight k C).symm

@[simp]
theorem Sym2Tensor.toLin_add (C₁ C₂ : Sym2Tensor V) :
    (C₁ + C₂).toLin = C₁.toLin + C₂.toLin :=
  map_add Sym2Tensor.toLinHom C₁ C₂

@[simp]
theorem Sym2Tensor.toLin_sub (C₁ C₂ : Sym2Tensor V) :
    (C₁ - C₂).toLin = C₁.toLin - C₂.toLin :=
  map_sub Sym2Tensor.toLinHom C₁ C₂

@[simp]
theorem Sym2Tensor.toLin_neg (C : Sym2Tensor V) : (-C).toLin = -C.toLin :=
  map_neg Sym2Tensor.toLinHom C

@[simp]
theorem Sym2Tensor.toLin_smul (r : ℝ) (C : Sym2Tensor V) :
    (r • C).toLin = r • C.toLin :=
  map_smul Sym2Tensor.toLinHom r C

@[simp]
theorem Sym2Tensor.toLin_zero : (0 : Sym2Tensor V).toLin = 0 :=
  map_zero Sym2Tensor.toLinHom

@[simp]
theorem Sym2Tensor.toLin_sum {ι : Type*} (s : Finset ι) (f : ι → Sym2Tensor V) :
    (∑ i ∈ s, f i).toLin = ∑ i ∈ s, (f i).toLin :=
  map_sum Sym2Tensor.toLinHom f s

@[simp]
theorem Sym2Tensor.toLin_rankOneSym (u : V) (k : Module.Dual ℝ V) :
    (rankOneSym u).toLin k = k u • u := by
  simp [Sym2Tensor.toLin_def]

/-- Linear map sending a tensor `t ∈ V ⊗[ℝ] V` to the bilinear form `(j, k) ↦ j t k` on
`Module.Dual ℝ V`, mapping `u ⊗ₜ v` to `linMulLin (Dual.eval ℝ V u) (Dual.eval ℝ V v)`. -/
def tensorToBilinDual :
    (V ⊗[ℝ] V) →ₗ[ℝ] LinearMap.BilinForm ℝ (Module.Dual ℝ V) :=
  TensorProduct.lift <| LinearMap.mk₂ ℝ
    (fun u v ↦ LinearMap.BilinForm.linMulLin (Module.Dual.eval ℝ V u) (Module.Dual.eval ℝ V v))
    (fun u₁ u₂ v ↦ by
      ext j k
      simp [LinearMap.BilinForm.linMulLin_apply, add_mul])
    (fun r u v ↦ by
      ext j k
      simp [LinearMap.BilinForm.linMulLin_apply, mul_assoc])
    (fun u v₁ v₂ ↦ by
      ext j k
      simp [LinearMap.BilinForm.linMulLin_apply, mul_add])
    (fun r u v ↦ by
      ext j k
      simp [LinearMap.BilinForm.linMulLin_apply, mul_left_comm])

/-- Evaluation of `tensorToBilinDual` on a pure tensor. -/
@[simp]
theorem tensorToBilinDual_tmul (u v : V) :
    tensorToBilinDual (u ⊗ₜ[ℝ] v) =
      LinearMap.BilinForm.linMulLin (Module.Dual.eval ℝ V u) (Module.Dual.eval ℝ V v) := by
  simp only [tensorToBilinDual, TensorProduct.lift.tmul, LinearMap.mk₂_apply]

/-- Swapping tensor factors transposes the bilinear form `tensorToBilinDual t`. -/
@[simp]
theorem tensorToBilinDual_comm (t : V ⊗[ℝ] V) (j k : Module.Dual ℝ V) :
    tensorToBilinDual (TensorProduct.comm ℝ V V t) j k = tensorToBilinDual t k j := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => simp [LinearMap.BilinForm.linMulLin_apply, mul_comm]
  | add x y hx hy => simp [hx, hy]

/-- Evaluation of `tensorToBilinDual t` agrees with pairing `j` with `contractRight t k`. -/
theorem tensorToBilinDual_apply_contractRight (t : V ⊗[ℝ] V) (j k : Module.Dual ℝ V) :
    tensorToBilinDual t j k = j (contractRight t k) := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => simp [LinearMap.BilinForm.linMulLin_apply, mul_comm]
  | add x y hx hy => simp [hx, hy]

/-- Evaluation of `tensorToBilinDual t` agrees with pairing `k` with `contractLeft j t`. -/
theorem tensorToBilinDual_apply_contractLeft (t : V ⊗[ℝ] V) (j k : Module.Dual ℝ V) :
    tensorToBilinDual t j k = k (contractLeft j t) := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => simp [LinearMap.BilinForm.linMulLin_apply]
  | add x y hx hy => simp [hx, hy]

/-- The linear map from `Sym2Tensor V` to `LinearMap.BilinForm ℝ (Module.Dual ℝ V)`. -/
def Sym2Tensor.toBilinHom :
    Sym2Tensor V →ₗ[ℝ] LinearMap.BilinForm ℝ (Module.Dual ℝ V) :=
  tensorToBilinDual.comp (TauCeti.symmetricTensors ℝ V).subtype

/-- Unfolding lemma for `Sym2Tensor.toBilinHom`. -/
theorem Sym2Tensor.toBilinHom_def :
    (Sym2Tensor.toBilinHom (V := V)) =
      tensorToBilinDual.comp (TauCeti.symmetricTensors ℝ V).subtype := by
  rfl

/-- The symmetric bilinear form on `Module.Dual ℝ V` induced by `C : Sym2Tensor V`. -/
def Sym2Tensor.toBilin (C : Sym2Tensor V) : LinearMap.BilinForm ℝ (Module.Dual ℝ V) :=
  Sym2Tensor.toBilinHom C

/-- Unfolding lemma for `Sym2Tensor.toBilin`. -/
theorem Sym2Tensor.toBilin_def (C : Sym2Tensor V) :
    C.toBilin = tensorToBilinDual (C : V ⊗[ℝ] V) := by
  rfl

@[simp]
theorem Sym2Tensor.toBilinHom_apply (C : Sym2Tensor V) :
    Sym2Tensor.toBilinHom C = C.toBilin := by
  rfl

/-- Evaluation of `C.toBilin` in terms of `C.toLin`: `j C k = j (Ck)`. -/
@[simp]
theorem Sym2Tensor.toBilin_apply (C : Sym2Tensor V) (j k : Module.Dual ℝ V) :
    C.toBilin j k = j (C.toLin k) :=
  tensorToBilinDual_apply_contractRight (C : V ⊗[ℝ] V) j k

/-- The bilinear form `C.toBilin` is symmetric (`BilinForm.IsSymm`). -/
theorem Sym2Tensor.toBilin_isSymm (C : Sym2Tensor V) : C.toBilin.IsSymm where
  eq j k := by
    rw [Sym2Tensor.toBilin_def]
    calc
      tensorToBilinDual (C : V ⊗[ℝ] V) j k
          = tensorToBilinDual (TensorProduct.comm ℝ V V (C : V ⊗[ℝ] V)) j k := by
        simp [Sym2Tensor.comm_coe]
      _ = tensorToBilinDual (C : V ⊗[ℝ] V) k j := tensorToBilinDual_comm _ j k

/-- The bilinear form `C.toBilin` is symmetric as a `LinearMap.IsSymm`. -/
theorem Sym2Tensor.toBilin_linearMap_isSymm (C : Sym2Tensor V) :
    LinearMap.IsSymm C.toBilin :=
  LinearMap.BilinForm.isSymm_iff.mp C.toBilin_isSymm

/-- Symmetric evaluation of `C.toBilin`: `j C k = k (Cj)`. -/
theorem Sym2Tensor.toBilin_apply_symm (C : Sym2Tensor V) (j k : Module.Dual ℝ V) :
    C.toBilin j k = k (C.toLin j) := by
  rw [C.toBilin_isSymm.eq, Sym2Tensor.toBilin_apply]

@[simp]
theorem Sym2Tensor.toBilin_add (C₁ C₂ : Sym2Tensor V) :
    (C₁ + C₂).toBilin = C₁.toBilin + C₂.toBilin :=
  map_add Sym2Tensor.toBilinHom C₁ C₂

@[simp]
theorem Sym2Tensor.toBilin_sub (C₁ C₂ : Sym2Tensor V) :
    (C₁ - C₂).toBilin = C₁.toBilin - C₂.toBilin :=
  map_sub Sym2Tensor.toBilinHom C₁ C₂

@[simp]
theorem Sym2Tensor.toBilin_neg (C : Sym2Tensor V) : (-C).toBilin = -C.toBilin :=
  map_neg Sym2Tensor.toBilinHom C

@[simp]
theorem Sym2Tensor.toBilin_smul (r : ℝ) (C : Sym2Tensor V) :
    (r • C).toBilin = r • C.toBilin :=
  map_smul Sym2Tensor.toBilinHom r C

@[simp]
theorem Sym2Tensor.toBilin_zero : (0 : Sym2Tensor V).toBilin = 0 :=
  map_zero Sym2Tensor.toBilinHom

@[simp]
theorem Sym2Tensor.toBilin_sum {ι : Type*} (s : Finset ι) (f : ι → Sym2Tensor V) :
    (∑ i ∈ s, f i).toBilin = ∑ i ∈ s, (f i).toBilin :=
  map_sum Sym2Tensor.toBilinHom f s

theorem Sym2Tensor.toBilin_rankOneSym (u : V) (j k : Module.Dual ℝ V) :
    (rankOneSym u).toBilin j k = j u * k u := by
  simp [mul_comm]

/-- Compatibility of dual right-composition `k ∘ₗ f` with tensor contraction (`sec:notation` and
the remark on `GL(V) ⊂ V ⊗ V*` in Section 2.1.1): for `t : V ⊗[ℝ] Module.Dual ℝ V` representing
the endomorphism `f = dualTensorHom ℝ V V (TensorProduct.comm ℝ V (Module.Dual ℝ V) t)`,
contracting `(1 : ℝ) ⊗ₜ[ℝ] k` with `t` yields `(1 : ℝ) ⊗ₜ[ℝ] (k ∘ₗ f)`. -/
theorem comp_eq_contractTensor
    (k : Module.Dual ℝ V) (t : V ⊗[ℝ] Module.Dual ℝ V) :
    contractTensor ((1 : ℝ) ⊗ₜ[ℝ] k) t =
      (1 : ℝ) ⊗ₜ[ℝ]
        (k ∘ₗ dualTensorHom ℝ V V (TensorProduct.comm ℝ V (Module.Dual ℝ V) t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul u l =>
    have hcomp :
        k ∘ₗ dualTensorHom ℝ V V (TensorProduct.comm ℝ V (Module.Dual ℝ V) (u ⊗ₜ[ℝ] l)) =
          k u • l := by
      ext v
      simp [mul_comm]
    rw [hcomp, contractTensor_tmul, TensorProduct.tmul_smul]
  | add x y hx hy =>
    simp only [map_add, LinearMap.comp_add, TensorProduct.tmul_add, hx, hy]

end Contractions

section FiniteDimensionalEquiv

/-- Submodule of symmetric bilinear forms on `Module.Dual ℝ V`. -/
def symmBilinDualSubmodule (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Submodule ℝ (LinearMap.BilinForm ℝ (Module.Dual ℝ V)) :=
  LinearMap.ker (LinearMap.BilinForm.flipHom.toLinearMap - LinearMap.id)

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Unfolding lemma for `symmBilinDualSubmodule`. -/
theorem symmBilinDualSubmodule_def :
    symmBilinDualSubmodule V =
      LinearMap.ker (LinearMap.BilinForm.flipHom.toLinearMap - LinearMap.id) := by
  rfl

/-- Membership in `symmBilinDualSubmodule V` holds iff the bilinear form is symmetric. -/
@[simp]
theorem mem_symmBilinDualSubmodule_iff (B : LinearMap.BilinForm ℝ (Module.Dual ℝ V)) :
    B ∈ symmBilinDualSubmodule V ↔ B.IsSymm := by
  rw [symmBilinDualSubmodule_def, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.id_apply, sub_eq_zero,
    LinearMap.BilinForm.isSymm_iff_flip]

variable [FiniteDimensional ℝ V]

private theorem tensorToBilinDual_bijective :
    Function.Bijective (tensorToBilinDual (V := V)) := by
  let e₁ : V ⊗[ℝ] V ≃ₗ[ℝ]
      Module.Dual ℝ (Module.Dual ℝ V) ⊗[ℝ] Module.Dual ℝ (Module.Dual ℝ V) :=
    TensorProduct.congr (Module.evalEquiv ℝ V) (Module.evalEquiv ℝ V)
  let e₂ : Module.Dual ℝ (Module.Dual ℝ V) ⊗[ℝ] Module.Dual ℝ (Module.Dual ℝ V) ≃ₗ[ℝ]
      LinearMap.BilinForm ℝ (Module.Dual ℝ V) :=
    dualTensorHomEquiv ℝ (Module.Dual ℝ V) (Module.Dual ℝ (Module.Dual ℝ V))
  have hcomp : (e₁.trans e₂).toLinearMap = tensorToBilinDual (V := V) := by
    apply TensorProduct.ext'
    intro u v
    ext j k
    simp [e₁, e₂, LinearMap.BilinForm.linMulLin_apply]
  rw [← hcomp]
  exact (e₁.trans e₂).bijective

/-- In finite dimensions, `tensorToBilinDual` upgrades to a linear equivalence
`(V ⊗[ℝ] V) ≃ₗ[ℝ] LinearMap.BilinForm ℝ (Module.Dual ℝ V)`. -/
noncomputable def tensorToBilinDualEquiv :
    (V ⊗[ℝ] V) ≃ₗ[ℝ] LinearMap.BilinForm ℝ (Module.Dual ℝ V) :=
  LinearEquiv.ofBijective tensorToBilinDual tensorToBilinDual_bijective

@[simp]
theorem tensorToBilinDualEquiv_apply (t : V ⊗[ℝ] V) :
    tensorToBilinDualEquiv t = tensorToBilinDual t := by
  rfl

theorem toLinearMap_tensorToBilinDualEquiv :
    (tensorToBilinDualEquiv (V := V)).toLinearMap = tensorToBilinDual := by
  rfl

/-- A 2-tensor `t ∈ V ⊗[ℝ] V` is symmetric iff `tensorToBilinDual t` is symmetric. -/
theorem mem_symmetricTensors_iff_isSymm (t : V ⊗[ℝ] V) :
    t ∈ TauCeti.symmetricTensors ℝ V ↔ (tensorToBilinDual t).IsSymm := by
  refine ⟨fun ht ↦ (Sym2Tensor.toBilin_isSymm ⟨t, ht⟩), fun hsymm ↦ ?_⟩
  rw [TauCeti.mem_symmetricTensors]
  apply tensorToBilinDualEquiv.injective
  ext j k
  simp [hsymm.eq k j]

private theorem mem_symmetricTensors_symm_ofBilin
    (B : LinearMap.BilinForm ℝ (Module.Dual ℝ V)) (hB : B.IsSymm) :
    tensorToBilinDualEquiv.symm B ∈ TauCeti.symmetricTensors ℝ V := by
  rw [mem_symmetricTensors_iff_isSymm, ← tensorToBilinDualEquiv_apply,
    LinearEquiv.apply_symm_apply]
  exact hB

/-- Construct a `Sym2Tensor V` from a symmetric bilinear form on `Module.Dual ℝ V`. -/
noncomputable def Sym2Tensor.ofBilin
    (B : LinearMap.BilinForm ℝ (Module.Dual ℝ V)) (hB : B.IsSymm) : Sym2Tensor V :=
  ⟨tensorToBilinDualEquiv.symm B, mem_symmetricTensors_symm_ofBilin B hB⟩

/-- Underlying tensor of `Sym2Tensor.ofBilin B hB`. -/
@[simp]
theorem Sym2Tensor.coe_ofBilin
    (B : LinearMap.BilinForm ℝ (Module.Dual ℝ V)) (hB : B.IsSymm) :
    (Sym2Tensor.ofBilin B hB : V ⊗[ℝ] V) = tensorToBilinDualEquiv.symm B := by
  rfl

@[simp]
theorem Sym2Tensor.toBilin_ofBilin
    (B : LinearMap.BilinForm ℝ (Module.Dual ℝ V)) (hB : B.IsSymm) :
    (Sym2Tensor.ofBilin B hB).toBilin = B := by
  rw [Sym2Tensor.toBilin_def, Sym2Tensor.coe_ofBilin, ← tensorToBilinDualEquiv_apply]
  exact tensorToBilinDualEquiv.apply_symm_apply B

@[simp]
theorem Sym2Tensor.ofBilin_toBilin (C : Sym2Tensor V) :
    Sym2Tensor.ofBilin C.toBilin C.toBilin_isSymm = C := by
  ext
  rw [Sym2Tensor.coe_ofBilin, Sym2Tensor.toBilin_def, ← tensorToBilinDualEquiv_apply]
  exact tensorToBilinDualEquiv.symm_apply_apply (C : V ⊗[ℝ] V)

/-- Linear equivalence between `Sym2Tensor V` and the submodule of symmetric bilinear forms on
`Module.Dual ℝ V`. -/
noncomputable def sym2ToSymmBilinEquiv :
    Sym2Tensor V ≃ₗ[ℝ] ↥(symmBilinDualSubmodule V) where
  toFun C := ⟨C.toBilin, (mem_symmBilinDualSubmodule_iff _).mpr C.toBilin_isSymm⟩
  invFun B := Sym2Tensor.ofBilin B.1 ((mem_symmBilinDualSubmodule_iff B.1).mp B.2)
  left_inv C := Sym2Tensor.ofBilin_toBilin C
  right_inv B := Subtype.ext (Sym2Tensor.toBilin_ofBilin B.1 _)
  map_add' C₁ C₂ := Subtype.ext (Sym2Tensor.toBilin_add C₁ C₂)
  map_smul' r C := Subtype.ext (Sym2Tensor.toBilin_smul r C)

@[simp]
theorem coe_sym2ToSymmBilinEquiv_apply (C : Sym2Tensor V) :
    (sym2ToSymmBilinEquiv C : LinearMap.BilinForm ℝ (Module.Dual ℝ V)) = C.toBilin := by
  rfl

@[simp]
theorem sym2ToSymmBilinEquiv_symm_apply (B : ↥(symmBilinDualSubmodule V)) :
    sym2ToSymmBilinEquiv.symm B =
      Sym2Tensor.ofBilin B.1 ((mem_symmBilinDualSubmodule_iff B.1).mp B.2) := by
  rfl

/-- Equivalence between `Sym2Tensor V` and the subtype of symmetric bilinear forms on
`Module.Dual ℝ V`. -/
noncomputable def sym2ToSymmBilinSubtypeEquiv :
    Sym2Tensor V ≃ { B : LinearMap.BilinForm ℝ (Module.Dual ℝ V) // B.IsSymm } where
  toFun C := ⟨C.toBilin, C.toBilin_isSymm⟩
  invFun B := Sym2Tensor.ofBilin B.1 B.2
  left_inv C := Sym2Tensor.ofBilin_toBilin C
  right_inv B := Subtype.ext (Sym2Tensor.toBilin_ofBilin B.1 B.2)

@[simp]
theorem coe_sym2ToSymmBilinSubtypeEquiv_apply (C : Sym2Tensor V) :
    (sym2ToSymmBilinSubtypeEquiv C : LinearMap.BilinForm ℝ (Module.Dual ℝ V)) = C.toBilin := by
  rfl

@[simp]
theorem sym2ToSymmBilinSubtypeEquiv_symm_apply
    (B : { B : LinearMap.BilinForm ℝ (Module.Dual ℝ V) // B.IsSymm }) :
    sym2ToSymmBilinSubtypeEquiv.symm B = Sym2Tensor.ofBilin B.1 B.2 := by
  rfl

/-- `Sym2Tensor.toBilin` is injective in finite dimensions. -/
theorem Sym2Tensor.toBilin_injective :
    Function.Injective (Sym2Tensor.toBilin :
      Sym2Tensor V → LinearMap.BilinForm ℝ (Module.Dual ℝ V)) := by
  intro C₁ C₂ h
  ext
  rw [Sym2Tensor.toBilin_def, Sym2Tensor.toBilin_def] at h
  exact tensorToBilinDualEquiv.injective h

/-- Two symmetric 2-tensors are equal iff their induced bilinear forms on `V*` are equal. -/
theorem Sym2Tensor.ext_iff_toBilin {C₁ C₂ : Sym2Tensor V} :
    C₁ = C₂ ↔ C₁.toBilin = C₂.toBilin :=
  ⟨fun h ↦ by rw [h], fun h ↦ Sym2Tensor.toBilin_injective h⟩

/-- `Sym2Tensor.toLin` is injective in finite dimensions. -/
theorem Sym2Tensor.toLin_injective :
    Function.Injective (Sym2Tensor.toLin : Sym2Tensor V → Module.Dual ℝ V →ₗ[ℝ] V) := by
  intro C₁ C₂ h
  apply Sym2Tensor.toBilin_injective
  ext j k
  simp [h]

/-- Two symmetric 2-tensors are equal iff they induce the same linear map `V* →ₗ[ℝ] V`. -/
theorem Sym2Tensor.ext_iff_toLin {C₁ C₂ : Sym2Tensor V} :
    C₁ = C₂ ↔ ∀ k : Module.Dual ℝ V, C₁.toLin k = C₂.toLin k := by
  refine ⟨fun h k ↦ by rw [h], fun h ↦ Sym2Tensor.toLin_injective (LinearMap.ext h)⟩

end

end FiniteDimensionalEquiv

section ActSym

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Linear action of `M ∈ GL(V)` on `Sym2Tensor V` via `LinearMap.symmetricTensorsRestrict`
(`def:ActSymSec`). -/
noncomputable def actSymHom (M : LinearMap.GeneralLinearGroup ℝ V) :
    Sym2Tensor V →ₗ[ℝ] Sym2Tensor V :=
  (M : V →ₗ[ℝ] V).symmetricTensorsRestrict

/-- Action `ActSym (M, C) = (M ⊗ M) C` of `GL(V)` on `Sym2Tensor V`. -/
noncomputable def actSym (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2Tensor V) :
    Sym2Tensor V :=
  actSymHom M C

theorem actSym_def (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2Tensor V) :
    actSym M C = actSymHom M C := by
  rfl

@[simp]
theorem coe_actSymHom (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2Tensor V) :
    (actSymHom M C : V ⊗[ℝ] V) =
      TensorProduct.map (M : V →ₗ[ℝ] V) (M : V →ₗ[ℝ] V) (C : V ⊗[ℝ] V) :=
  LinearMap.coe_symmetricTensorsRestrict_apply (M : V →ₗ[ℝ] V) C

@[simp]
theorem coe_actSym (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2Tensor V) :
    (actSym M C : V ⊗[ℝ] V) =
      TensorProduct.map (M : V →ₗ[ℝ] V) (M : V →ₗ[ℝ] V) (C : V ⊗[ℝ] V) :=
  coe_actSymHom M C

@[simp]
theorem actSym_one (C : Sym2Tensor V) : actSym 1 C = C := by
  ext
  simp

@[simp]
theorem actSym_mul (M₁ M₂ : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2Tensor V) :
    actSym (M₁ * M₂) C = actSym M₁ (actSym M₂ C) := by
  ext
  simp only [coe_actSym, Units.val_mul, Module.End.mul_eq_comp]
  rw [TensorProduct.map_comp]
  rfl

@[simp]
theorem actSym_add (M : LinearMap.GeneralLinearGroup ℝ V) (C₁ C₂ : Sym2Tensor V) :
    actSym M (C₁ + C₂) = actSym M C₁ + actSym M C₂ :=
  map_add (actSymHom M) C₁ C₂

@[simp]
theorem actSym_sub (M : LinearMap.GeneralLinearGroup ℝ V) (C₁ C₂ : Sym2Tensor V) :
    actSym M (C₁ - C₂) = actSym M C₁ - actSym M C₂ :=
  map_sub (actSymHom M) C₁ C₂

@[simp]
theorem actSym_neg (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2Tensor V) :
    actSym M (-C) = -actSym M C :=
  map_neg (actSymHom M) C

@[simp]
theorem actSym_smul (M : LinearMap.GeneralLinearGroup ℝ V) (r : ℝ) (C : Sym2Tensor V) :
    actSym M (r • C) = r • actSym M C :=
  map_smul (actSymHom M) r C

@[simp]
theorem actSym_zero (M : LinearMap.GeneralLinearGroup ℝ V) :
    actSym M (0 : Sym2Tensor V) = 0 :=
  map_zero (actSymHom M)

@[simp]
theorem actSym_inv_actSym (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2Tensor V) :
    actSym M⁻¹ (actSym M C) = C := by
  rw [← actSym_mul, inv_mul_cancel, actSym_one]

@[simp]
theorem actSym_actSym_inv (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2Tensor V) :
    actSym M (actSym M⁻¹ C) = C := by
  rw [← actSym_mul, mul_inv_cancel, actSym_one]

/-- Linear equivalence of `Sym2Tensor V` induced by `M ∈ GL(V)`, bundled as a group
homomorphism into `Sym2Tensor V ≃ₗ[ℝ] Sym2Tensor V`. -/
noncomputable def actSymEquiv :
    LinearMap.GeneralLinearGroup ℝ V →* (Sym2Tensor V ≃ₗ[ℝ] Sym2Tensor V) where
  toFun M :=
    { toFun := actSym M
      invFun := actSym M⁻¹
      left_inv := actSym_inv_actSym M
      right_inv := actSym_actSym_inv M
      map_add' := actSym_add M
      map_smul' := actSym_smul M }
  map_one' := by
    ext C
    simp
  map_mul' M₁ M₂ := by
    ext C
    simp

@[simp]
theorem actSymEquiv_apply (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2Tensor V) :
    actSymEquiv M C = actSym M C := by
  rfl

@[simp]
theorem actSymEquiv_symm (M : LinearMap.GeneralLinearGroup ℝ V) :
    (actSymEquiv M).symm = actSymEquiv M⁻¹ := by
  rfl

/-- Contraction compatibility `(ActSym M C) k = M (C (k ∘ M))`. -/
@[simp]
theorem actSym_toLin (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2Tensor V)
    (k : Module.Dual ℝ V) :
    (actSym M C).toLin k = (M : V →ₗ[ℝ] V) (C.toLin (k ∘ₗ (M : V →ₗ[ℝ] V))) := by
  rw [Sym2Tensor.toLin_def, Sym2Tensor.toLin_def, coe_actSym]
  have h : ∀ t : V ⊗[ℝ] V,
      contractRight (TensorProduct.map (M : V →ₗ[ℝ] V) (M : V →ₗ[ℝ] V) t) k =
      (M : V →ₗ[ℝ] V) (contractRight t (k ∘ₗ (M : V →ₗ[ℝ] V))) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul u v => simp
    | add x y hx hy => simp [hx, hy]
  exact h (C : V ⊗[ℝ] V)

/-- Bilinear form compatibility `(ActSym M C).toBilin j k = C.toBilin (j ∘ M) (k ∘ M)`. -/
theorem actSym_toBilin (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2Tensor V)
    (j k : Module.Dual ℝ V) :
    (actSym M C).toBilin j k =
      C.toBilin (j ∘ₗ (M : V →ₗ[ℝ] V)) (k ∘ₗ (M : V →ₗ[ℝ] V)) := by
  simp

@[simp]
theorem actSym_rankOneSym (M : LinearMap.GeneralLinearGroup ℝ V) (u : V) :
    actSym M (rankOneSym u) = rankOneSym ((M : V →ₗ[ℝ] V) u) := by
  ext
  simp

end ActSym

end Papers.arxiv_2511_10663
