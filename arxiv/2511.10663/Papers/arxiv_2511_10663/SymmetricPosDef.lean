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

public import PaperLib.LinearAlgebra.SesquilinearForm.PosDef
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2511_10663.SymmetricTensors

import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Positive-Definite Symmetric 2-Tensors, Inverse Forms, and Matrix Bridges

This module formalizes positive-definite symmetric 2-tensors `Sym2PosDef V` (`\Symp(V)`), their
inverse bilinear forms and tensors (`C⁻¹`, equation `eq:inverseForms` in Section 1.2), square-
completion identities, the `GL(V)` action on `Sym2PosDef V`, and basis matrix representations
from Puzio–McCrosson, *Convolutions and Gaussians in Renormalization* (`arXiv:2511.10663v1`).

## Main declarations

* `Sym2Tensor.IsPosDef`, `Sym2PosDef`, `ofBasisDiag`, `stdSym2PosDef`: positive-definite symmetric
  2-tensors (`LinearMap.IsPosDef C.toBilin`) and explicit finite-basis constructions.
* `Sym2Tensor.toLinEquiv`, `Sym2Tensor.invLin`, `Sym2Tensor.invBilin`, `Sym2Tensor.invTensor`,
  `Sym2Tensor.contractTensor_invTensor`, `Sym2Tensor.invBilin_add_toLin`,
  `Sym2Tensor.invBilin_sub_toLin`: inverse maps, bilinear forms, contraction identity `C C⁻¹ = id`,
  and completing-the-square identities.
* `Sym2Tensor.IsPosDef.actSym`, `actSymPosDef`, `Sym2Tensor.invLin_actSym`,
  `Sym2Tensor.invBilin_actSym`, `Sym2Tensor.invBilin_actSym_inv`: invariance of positive
  definiteness under `GL(V)` and transformation of inverse forms.
* `Sym2Tensor.toMatrix`, `Sym2Tensor.invMatrix`, `Sym2Tensor.toMatrix_isPosDef_iff`,
  `Sym2Tensor.toMatrix_actSym`, `Sym2Tensor.invMatrix_eq_inv`,
  `Sym2Tensor.invBilin_eq_dotProduct_mulVec`: finite-basis matrix representations.
-/

public section

namespace Papers.arxiv_2511_10663

open TensorProduct

section PosDefAndInverse

section GeneralPosDef

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A symmetric 2-tensor `C : Sym2Tensor V` is positive definite if its induced bilinear form
`C.toBilin` on `Module.Dual ℝ V` is positive definite (`LinearMap.IsPosDef`). -/
def Sym2Tensor.IsPosDef (C : Sym2Tensor V) : Prop :=
  LinearMap.IsPosDef C.toBilin

/-- Unfolding lemma for `Sym2Tensor.IsPosDef`. -/
theorem Sym2Tensor.isPosDef_def (C : Sym2Tensor V) :
    C.IsPosDef = LinearMap.IsPosDef C.toBilin := by
  rfl

/-- Characterization of `C.IsPosDef` via strict positivity on nonzero dual vectors. -/
theorem Sym2Tensor.isPosDef_iff {C : Sym2Tensor V} :
    C.IsPosDef ↔ ∀ k : Module.Dual ℝ V, k ≠ 0 → 0 < C.toBilin k k := by
  rw [Sym2Tensor.isPosDef_def, LinearMap.isPosDef_iff]
  exact and_iff_right C.toBilin_linearMap_isSymm

/-- Characterization of `C.IsPosDef` in terms of `C.toLin`. -/
@[simp]
theorem Sym2Tensor.isPosDef_iff_toLin {C : Sym2Tensor V} :
    C.IsPosDef ↔ ∀ k : Module.Dual ℝ V, k ≠ 0 → 0 < k (C.toLin k) := by
  simpa using (Sym2Tensor.isPosDef_iff (C := C))

/-- Positive definiteness of `C` as `LinearMap.IsPosDef C.toBilin`. -/
theorem Sym2Tensor.IsPosDef.to_linearMap {C : Sym2Tensor V} (hC : C.IsPosDef) :
    LinearMap.IsPosDef C.toBilin := by
  rwa [← Sym2Tensor.isPosDef_def]

/-- Strict positivity of `C.toBilin k k` for `k ≠ 0`. -/
theorem Sym2Tensor.IsPosDef.pos {C : Sym2Tensor V} (hC : C.IsPosDef)
    {k : Module.Dual ℝ V} (hk : k ≠ 0) : 0 < C.toBilin k k :=
  hC.to_linearMap.pos_of_ne_zero hk

/-- Nonnegativity of `C.toBilin k k` for all `k`. -/
theorem Sym2Tensor.IsPosDef.nonneg {C : Sym2Tensor V} (hC : C.IsPosDef)
    (k : Module.Dual ℝ V) : 0 ≤ C.toBilin k k :=
  hC.to_linearMap.isNonneg.nonneg k

/-- Positive definiteness is preserved by addition of symmetric 2-tensors. -/
theorem Sym2Tensor.IsPosDef.add {C₁ C₂ : Sym2Tensor V}
    (hC₁ : C₁.IsPosDef) (hC₂ : C₂.IsPosDef) : (C₁ + C₂).IsPosDef := by
  rw [Sym2Tensor.isPosDef_def, Sym2Tensor.toBilin_add]
  exact hC₁.to_linearMap.add hC₂.to_linearMap

/-- Positive definiteness is preserved by positive scalar multiplication. -/
theorem Sym2Tensor.IsPosDef.smul {C : Sym2Tensor V} (hC : C.IsPosDef)
    {r : ℝ} (hr : 0 < r) : (r • C).IsPosDef := by
  rw [Sym2Tensor.isPosDef_def, Sym2Tensor.toBilin_smul]
  exact hC.to_linearMap.smul_of_pos hr rfl

/-- Adding a positive semidefinite bilinear form preserves positive definiteness. -/
theorem Sym2Tensor.IsPosDef.add_isPosSemidef {C₁ C₂ : Sym2Tensor V}
    (hC₁ : C₁.IsPosDef) (hC₂ : LinearMap.IsPosSemidef C₂.toBilin) : (C₁ + C₂).IsPosDef := by
  rw [Sym2Tensor.isPosDef_def, Sym2Tensor.toBilin_add]
  exact hC₁.to_linearMap.add_isPosSemidef hC₂

/-- Every rank-one symmetric 2-tensor induces a positive semidefinite form on `V*`. -/
theorem rankOneSym_isPosSemidef (u : V) : LinearMap.IsPosSemidef (rankOneSym u).toBilin where
  isSymm := (rankOneSym u).toBilin_linearMap_isSymm
  isNonneg := ⟨fun k ↦ by simpa using mul_self_nonneg (k u)⟩

end GeneralPosDef

/-- Positive-definite symmetric 2-tensors `Sym2PosDef V`. -/
@[ext]
structure Sym2PosDef (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- Underlying symmetric 2-tensor. -/
  val : Sym2Tensor V
  /-- Positive definiteness proof. -/
  posDef : val.IsPosDef

section Sym2PosDefAPI

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

instance : CoeOut (Sym2PosDef V) (Sym2Tensor V) :=
  ⟨Sym2PosDef.val⟩

@[simp]
theorem Sym2PosDef.val_mk (C : Sym2Tensor V) (hC : C.IsPosDef) :
    (Sym2PosDef.mk C hC).val = C := by
  rfl

instance : AddCommSemigroup (Sym2PosDef V) where
  add C₁ C₂ := ⟨C₁.val + C₂.val, C₁.posDef.add C₂.posDef⟩
  add_assoc C₁ C₂ C₃ := by
    ext1
    exact add_assoc C₁.val C₂.val C₃.val
  add_comm C₁ C₂ := by
    ext1
    exact add_comm C₁.val C₂.val

@[simp]
theorem Sym2PosDef.val_add (C₁ C₂ : Sym2PosDef V) :
    (C₁ + C₂).val = C₁.val + C₂.val := by
  rfl

/-- Scale a positive-definite symmetric 2-tensor by a strictly positive scalar. -/
def Sym2PosDef.smulPos (r : ℝ) (hr : 0 < r) (C : Sym2PosDef V) : Sym2PosDef V :=
  ⟨r • C.val, C.posDef.smul hr⟩

@[simp]
theorem Sym2PosDef.val_smulPos (r : ℝ) (hr : 0 < r) (C : Sym2PosDef V) :
    (C.smulPos r hr).val = r • C.val := by
  rfl

instance : SMul { r : ℝ // 0 < r } (Sym2PosDef V) where
  smul r C := C.smulPos r.1 r.2

@[simp]
theorem Sym2PosDef.val_smul (r : { r : ℝ // 0 < r }) (C : Sym2PosDef V) :
    (r • C).val = r.1 • C.val := by
  rfl

/-- Add a rank-one symmetric 2-tensor to a positive-definite symmetric 2-tensor. -/
def Sym2PosDef.addRankOneSym (C : Sym2PosDef V) (u : V) : Sym2PosDef V :=
  ⟨C.val + rankOneSym u, C.posDef.add_isPosSemidef (rankOneSym_isPosSemidef u)⟩

@[simp]
theorem Sym2PosDef.val_addRankOneSym (C : Sym2PosDef V) (u : V) :
    (C.addRankOneSym u).val = C.val + rankOneSym u := by
  rfl

/-- Construct a positive-definite symmetric 2-tensor from a finite basis and strictly positive
diagonal weights: `∑ i, d i • rankOneSym (b i)`. -/
noncomputable def ofBasisDiag {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V)
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) : Sym2PosDef V where
  val := ∑ i, d i • rankOneSym (b i)
  posDef := by
    rw [Sym2Tensor.isPosDef_iff_toLin]
    intro k hk
    have hne : ∃ i, k (b i) ≠ 0 := by
      by_contra h
      push Not at h
      exact hk (b.ext h)
    obtain ⟨i₀, hi₀⟩ := hne
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ d i * (k (b i) * k (b i)) := fun i _ ↦
      mul_nonneg (hd i).le (mul_self_nonneg (k (b i)))
    have hpos : 0 < d i₀ * (k (b i₀) * k (b i₀)) :=
      mul_pos (hd i₀) (mul_self_pos.mpr hi₀)
    have hsum :
        k ((∑ i, d i • rankOneSym (b i)).toLin k) = ∑ i, d i * (k (b i) * k (b i)) := by
      simp [map_sum]
    rw [hsum]
    exact Finset.sum_pos' hnonneg ⟨i₀, Finset.mem_univ i₀, hpos⟩

@[simp]
theorem ofBasisDiag_val {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V)
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    (ofBasisDiag b d hd).val = ∑ i, d i • rankOneSym (b i) := by
  rfl

theorem ofBasisDiag_toBilin {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V)
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) (j k : Module.Dual ℝ V) :
    (ofBasisDiag b d hd).val.toBilin j k = ∑ i, d i * (j (b i) * k (b i)) := by
  simp only [ofBasisDiag_val, Sym2Tensor.toBilin_sum, LinearMap.sum_apply,
    Sym2Tensor.toBilin_smul, LinearMap.smul_apply, smul_eq_mul, Sym2Tensor.toBilin_rankOneSym]

/-- Standard positive-definite symmetric 2-tensor `∑ i, rankOneSym (b i)` attached to a finite
basis `b`. -/
noncomputable def stdSym2PosDef {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V) :
    Sym2PosDef V :=
  ofBasisDiag b (fun _ ↦ 1) (fun _ ↦ one_pos)

@[simp]
theorem stdSym2PosDef_val {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V) :
    (stdSym2PosDef b).val = ∑ i, rankOneSym (b i) := by
  simp [stdSym2PosDef]

theorem stdSym2PosDef_toBilin {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V)
    (j k : Module.Dual ℝ V) :
    (stdSym2PosDef b).val.toBilin j k = ∑ i, j (b i) * k (b i) := by
  rw [stdSym2PosDef, ofBasisDiag_toBilin]
  simp

/-- For a positive-definite `C`, the induced linear map `C.toLin : Module.Dual ℝ V →ₗ[ℝ] V` is
injective. -/
theorem Sym2Tensor.IsPosDef.toLin_injective {C : Sym2Tensor V} (hC : C.IsPosDef) :
    Function.Injective C.toLin := by
  rw [injective_iff_map_eq_zero]
  intro k hk
  by_contra hne
  have hpos := hC.pos hne
  rw [Sym2Tensor.toBilin_apply, hk, map_zero] at hpos
  exact lt_irrefl 0 hpos

end Sym2PosDefAPI

section FiniteDimensionalInverse

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Every finite-dimensional real vector space admits a positive-definite symmetric 2-tensor. -/
theorem nonempty_sym2PosDef : Nonempty (Sym2PosDef V) :=
  ⟨stdSym2PosDef (Module.finBasis ℝ V)⟩

/-- In finite dimensions, `C.toLin` is bijective whenever `C` is positive definite. -/
theorem Sym2Tensor.IsPosDef.toLin_bijective {C : Sym2Tensor V} (hC : C.IsPosDef) :
    Function.Bijective C.toLin := by
  refine ⟨hC.toLin_injective, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := V))).mp hC.toLin_injective

/-- In finite dimensions, `C.toLin` is surjective whenever `C` is positive definite. -/
theorem Sym2Tensor.IsPosDef.toLin_surjective {C : Sym2Tensor V} (hC : C.IsPosDef) :
    Function.Surjective C.toLin :=
  (hC.toLin_bijective).2

/-- Linear equivalence `Module.Dual ℝ V ≃ₗ[ℝ] V` induced by a positive-definite `C`. -/
noncomputable def Sym2Tensor.toLinEquiv (C : Sym2Tensor V) (hC : C.IsPosDef) :
    Module.Dual ℝ V ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective C.toLin hC.toLin_bijective

@[simp]
theorem Sym2Tensor.toLinEquiv_apply (C : Sym2Tensor V) (hC : C.IsPosDef)
    (k : Module.Dual ℝ V) : C.toLinEquiv hC k = C.toLin k := by
  rfl

theorem Sym2Tensor.toLinearMap_toLinEquiv (C : Sym2Tensor V) (hC : C.IsPosDef) :
    (C.toLinEquiv hC).toLinearMap = C.toLin := by
  rfl

/-- Inverse linear map `V →ₗ[ℝ] Module.Dual ℝ V` of a positive-definite symmetric 2-tensor `C`. -/
noncomputable def Sym2Tensor.invLin (C : Sym2Tensor V) (hC : C.IsPosDef) :
    V →ₗ[ℝ] Module.Dual ℝ V :=
  (C.toLinEquiv hC).symm.toLinearMap

theorem Sym2Tensor.invLin_def (C : Sym2Tensor V) (hC : C.IsPosDef) :
    C.invLin hC = (C.toLinEquiv hC).symm.toLinearMap := by
  rfl

@[simp]
theorem Sym2Tensor.invLin_toLin (C : Sym2Tensor V) (hC : C.IsPosDef)
    (k : Module.Dual ℝ V) : C.invLin hC (C.toLin k) = k := by
  rw [Sym2Tensor.invLin_def]
  exact (C.toLinEquiv hC).symm_apply_apply k

@[simp]
theorem Sym2Tensor.toLin_invLin (C : Sym2Tensor V) (hC : C.IsPosDef) (v : V) :
    C.toLin (C.invLin hC v) = v := by
  rw [Sym2Tensor.invLin_def]
  exact (C.toLinEquiv hC).apply_symm_apply v

theorem Sym2Tensor.invLin_bijective (C : Sym2Tensor V) (hC : C.IsPosDef) :
    Function.Bijective (C.invLin hC) := by
  rw [Sym2Tensor.invLin_def]
  exact (C.toLinEquiv hC).symm.bijective

/-- Inverse bilinear form `C⁻¹ : LinearMap.BilinForm ℝ V` associated to a positive-definite
symmetric 2-tensor `C`. -/
noncomputable def Sym2Tensor.invBilin (C : Sym2Tensor V) (hC : C.IsPosDef) :
    LinearMap.BilinForm ℝ V :=
  (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] V →ₗ[ℝ] ℝ).comp (C.invLin hC)

theorem Sym2Tensor.invBilin_def (C : Sym2Tensor V) (hC : C.IsPosDef) :
    C.invBilin hC = (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] V →ₗ[ℝ] ℝ).comp (C.invLin hC) := by
  rfl

@[simp]
theorem Sym2Tensor.invBilin_apply (C : Sym2Tensor V) (hC : C.IsPosDef) (v₁ v₂ : V) :
    C.invBilin hC v₁ v₂ = (C.invLin hC v₁) v₂ := by
  rfl

theorem Sym2Tensor.invBilin_toLin_left (C : Sym2Tensor V) (hC : C.IsPosDef)
    (k : Module.Dual ℝ V) (v : V) :
    C.invBilin hC (C.toLin k) v = k v := by
  simp

/-- Symmetry of the inverse bilinear form `C.invBilin hC`. -/
theorem Sym2Tensor.invBilin_isSymm (C : Sym2Tensor V) (hC : C.IsPosDef) :
    (C.invBilin hC).IsSymm where
  eq v₁ v₂ := by
    have hv₁ : v₁ = C.toLin (C.invLin hC v₁) := (C.toLin_invLin hC v₁).symm
    have hv₂ : v₂ = C.toLin (C.invLin hC v₂) := (C.toLin_invLin hC v₂).symm
    conv_lhs => rw [hv₁, hv₂]
    conv_rhs => rw [hv₁, hv₂]
    simp only [Sym2Tensor.invBilin_toLin_left]
    rw [← C.toBilin_apply, C.toBilin_isSymm.eq, C.toBilin_apply]

theorem Sym2Tensor.invBilin_toLin_right (C : Sym2Tensor V) (hC : C.IsPosDef)
    (v : V) (k : Module.Dual ℝ V) :
    C.invBilin hC v (C.toLin k) = k v := by
  rw [(C.invBilin_isSymm hC).eq, C.invBilin_toLin_left]

/-- Pairing `C⁻¹` with `Ck` on both arguments recovers `kCk`. -/
theorem Sym2Tensor.invBilin_toLin_toLin (C : Sym2Tensor V) (hC : C.IsPosDef)
    (k : Module.Dual ℝ V) :
    C.invBilin hC (C.toLin k) (C.toLin k) = C.toBilin k k := by
  simp

/-- The inverse bilinear form `C.invBilin hC` is positive definite (`LinearMap.IsPosDef`). -/
theorem Sym2Tensor.invBilin_isPosDef (C : Sym2Tensor V) (hC : C.IsPosDef) :
    LinearMap.IsPosDef (C.invBilin hC) := by
  rw [LinearMap.isPosDef_iff]
  refine ⟨LinearMap.BilinForm.isSymm_iff.mp (C.invBilin_isSymm hC), fun v hv ↦ ?_⟩
  have hk : C.invLin hC v ≠ 0 := by
    intro hzero
    apply hv
    rw [← C.toLin_invLin hC v, hzero, map_zero]
  have hv_eq : v = C.toLin (C.invLin hC v) := (C.toLin_invLin hC v).symm
  conv_rhs => rw [hv_eq]
  rw [C.invBilin_toLin_toLin hC]
  exact hC.pos hk

/-- Completing the square for `C⁻¹` with `+ Ck`:
`(v + Ck) C⁻¹ (v + Ck) = v C⁻¹ v + 2 k(v) + k C k`. -/
theorem Sym2Tensor.invBilin_add_toLin (C : Sym2Tensor V) (hC : C.IsPosDef)
    (v : V) (k : Module.Dual ℝ V) :
    C.invBilin hC (v + C.toLin k) (v + C.toLin k) =
      C.invBilin hC v v + 2 * k v + C.toBilin k k := by
  simp only [map_add, LinearMap.add_apply, Sym2Tensor.invBilin_toLin_left,
    Sym2Tensor.invBilin_toLin_right, Sym2Tensor.toBilin_apply]
  ring

/-- Completing the square for `C⁻¹` with `- Ck`:
`(v - Ck) C⁻¹ (v - Ck) = v C⁻¹ v - 2 k(v) + k C k`. -/
theorem Sym2Tensor.invBilin_sub_toLin (C : Sym2Tensor V) (hC : C.IsPosDef)
    (v : V) (k : Module.Dual ℝ V) :
    C.invBilin hC (v - C.toLin k) (v - C.toLin k) =
      C.invBilin hC v v - 2 * k v + C.toBilin k k := by
  simp only [map_sub, LinearMap.sub_apply, Sym2Tensor.invBilin_toLin_left,
    Sym2Tensor.invBilin_toLin_right, Sym2Tensor.toBilin_apply]
  ring

/-- Uniqueness of the inverse bilinear form `C.invBilin hC`. -/
theorem Sym2Tensor.invBilin_unique (C : Sym2Tensor V) (hC : C.IsPosDef)
    {B : LinearMap.BilinForm ℝ V} (hB : ∀ k v, B (C.toLin k) v = k v) :
    B = C.invBilin hC := by
  ext u v
  obtain ⟨k, rfl⟩ := hC.toLin_surjective u
  rw [hB k v, C.invBilin_toLin_left]

/-- Inverse tensor `C⁻¹ ∈ Module.Dual ℝ V ⊗[ℝ] Module.Dual ℝ V` corresponding to `C.invBilin hC`
under `dualTensorHomEquiv ℝ V (Module.Dual ℝ V)`. -/
noncomputable def Sym2Tensor.invTensor (C : Sym2Tensor V) (hC : C.IsPosDef) :
    Module.Dual ℝ V ⊗[ℝ] Module.Dual ℝ V :=
  (dualTensorHomEquiv ℝ V (Module.Dual ℝ V)).symm (C.invBilin hC)

theorem Sym2Tensor.invTensor_def (C : Sym2Tensor V) (hC : C.IsPosDef) :
    C.invTensor hC = (dualTensorHomEquiv ℝ V (Module.Dual ℝ V)).symm (C.invBilin hC) := by
  rfl

@[simp]
theorem Sym2Tensor.dualTensorHom_invTensor (C : Sym2Tensor V) (hC : C.IsPosDef) :
    dualTensorHom ℝ V (Module.Dual ℝ V) (C.invTensor hC) = C.invBilin hC := by
  rw [Sym2Tensor.invTensor_def]
  exact dualTensorHom_dualTensorHomEquiv_symm (C.invBilin hC)

/-- Symmetry of the inverse tensor `C.invTensor hC` in `V* ⊗[ℝ] V*`. -/
theorem Sym2Tensor.invTensor_comm (C : Sym2Tensor V) (hC : C.IsPosDef) :
    TensorProduct.comm ℝ (Module.Dual ℝ V) (Module.Dual ℝ V) (C.invTensor hC) =
      C.invTensor hC := by
  apply (dualTensorHomEquiv ℝ V (Module.Dual ℝ V)).injective
  ext u v
  rw [← LinearEquiv.coe_toLinearMap (dualTensorHomEquiv ℝ V (Module.Dual ℝ V)),
    toLinearMap_dualTensorHomEquiv]
  have hcomm : ∀ x : Module.Dual ℝ V ⊗[ℝ] Module.Dual ℝ V,
      dualTensorHom ℝ V (Module.Dual ℝ V)
        (TensorProduct.comm ℝ (Module.Dual ℝ V) (Module.Dual ℝ V) x) u v =
      dualTensorHom ℝ V (Module.Dual ℝ V) x v u := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul f g => simp [mul_comm]
    | add x y hx hy => simp [hx, hy]
  rw [hcomm, C.dualTensorHom_invTensor hC, (C.invBilin_isSymm hC).eq]

/-- Tensor-contraction identity `C C⁻¹ = id` (`eq:inverseForms` in Section 1.2): contracting `C`
(viewed in `V ⊗[ℝ] V**`) with `C.invTensor hC ∈ V* ⊗[ℝ] V*` gives the identity endomorphism of
`V`. -/
theorem Sym2Tensor.contractTensor_invTensor (C : Sym2Tensor V) (hC : C.IsPosDef) :
    dualTensorHom ℝ V V
      (TensorProduct.comm ℝ V (Module.Dual ℝ V)
        (contractTensor (LinearMap.lTensor V (Module.evalEquiv ℝ V).toLinearMap (C : V ⊗[ℝ] V))
          (C.invTensor hC))) = LinearMap.id := by
  ext w
  simp only [LinearMap.id_apply, Module.evalEquiv_toLinearMap]
  have hpair : ∀ (t : V ⊗[ℝ] V) (s : Module.Dual ℝ V ⊗[ℝ] Module.Dual ℝ V),
      dualTensorHom ℝ V V
        (TensorProduct.comm ℝ V (Module.Dual ℝ V)
          (contractTensor (LinearMap.lTensor V (Module.Dual.eval ℝ V) t) s)) w =
      contractRight t ((dualTensorHom ℝ V (Module.Dual ℝ V) s).flip w) := by
    intro t s
    induction t using TensorProduct.inductionOn with
    | tmul u v =>
      induction s using TensorProduct.inductionOn with
      | tmul f g => simp [smul_smul]
      | add s₁ s₂ hs₁ hs₂ =>
        have hadd :
            (dualTensorHom ℝ V (Module.Dual ℝ V) s₁ +
              dualTensorHom ℝ V (Module.Dual ℝ V) s₂).flip w =
              (dualTensorHom ℝ V (Module.Dual ℝ V) s₁).flip w +
                (dualTensorHom ℝ V (Module.Dual ℝ V) s₂).flip w := by
          ext v'
          simp
        simp only [map_add, LinearMap.add_apply]
        rw [hadd, map_add, hs₁, hs₂]
    | add t₁ t₂ ht₁ ht₂ =>
      simp only [map_add, LinearMap.add_apply]
      rw [ht₁, ht₂]
  rw [hpair, C.dualTensorHom_invTensor hC]
  have hflip : LinearMap.flip (C.invBilin hC) w = C.invLin hC w := by
    ext v
    simp [(C.invBilin_isSymm hC).eq]
  rw [← Sym2Tensor.toLin_def, hflip, C.toLin_invLin hC w]

end FiniteDimensionalInverse

end PosDefAndInverse

section ActSymPosDef

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `actSym M` preserves positive definiteness of symmetric 2-tensors. -/
theorem Sym2Tensor.IsPosDef.actSym {C : Sym2Tensor V} (hC : C.IsPosDef)
    (M : LinearMap.GeneralLinearGroup ℝ V) : (actSym M C).IsPosDef := by
  rw [Sym2Tensor.isPosDef_iff]
  intro k hk
  rw [actSym_toBilin]
  apply hC.pos
  intro hzero
  apply hk
  ext x
  have hx := LinearMap.congr_fun hzero
    (((M⁻¹ : LinearMap.GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) x)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hx
  have hmul :
      (M : V →ₗ[ℝ] V) (((M⁻¹ : LinearMap.GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) x) = x := by
    rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Module.End.one_eq_id, LinearMap.id_apply]
  rwa [hmul] at hx

/-- Action of `GL(V)` on `Sym2PosDef V`. -/
noncomputable def actSymPosDef (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2PosDef V) :
    Sym2PosDef V :=
  ⟨actSym M C.val, C.posDef.actSym M⟩

theorem actSymPosDef_def (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2PosDef V) :
    actSymPosDef M C = ⟨actSym M C.val, C.posDef.actSym M⟩ := by
  rfl

@[simp]
theorem val_actSymPosDef (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2PosDef V) :
    (actSymPosDef M C).val = actSym M C.val := by
  rfl

@[simp]
theorem actSymPosDef_one (C : Sym2PosDef V) : actSymPosDef 1 C = C := by
  ext1
  simp

@[simp]
theorem actSymPosDef_mul (M₁ M₂ : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2PosDef V) :
    actSymPosDef (M₁ * M₂) C = actSymPosDef M₁ (actSymPosDef M₂ C) := by
  ext1
  simp

@[simp]
theorem actSymPosDef_add (M : LinearMap.GeneralLinearGroup ℝ V) (C₁ C₂ : Sym2PosDef V) :
    actSymPosDef M (C₁ + C₂) = actSymPosDef M C₁ + actSymPosDef M C₂ := by
  ext1
  simp

@[simp]
theorem actSymPosDef_smulPos (M : LinearMap.GeneralLinearGroup ℝ V)
    (r : ℝ) (hr : 0 < r) (C : Sym2PosDef V) :
    actSymPosDef M (C.smulPos r hr) = (actSymPosDef M C).smulPos r hr := by
  ext1
  simp

@[simp]
theorem actSymPosDef_inv_actSymPosDef (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2PosDef V) :
    actSymPosDef M⁻¹ (actSymPosDef M C) = C := by
  ext1
  simp

@[simp]
theorem actSymPosDef_actSymPosDef_inv (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2PosDef V) :
    actSymPosDef M (actSymPosDef M⁻¹ C) = C := by
  ext1
  simp

section InverseActSym

variable [FiniteDimensional ℝ V]

/-- Inverse linear map of `actSym M C`. -/
theorem Sym2Tensor.invLin_actSym (M : LinearMap.GeneralLinearGroup ℝ V)
    {C : Sym2Tensor V} (hC : C.IsPosDef) (hMC : (actSym M C).IsPosDef) (x : V) :
    (actSym M C).invLin hMC x =
      C.invLin hC (((M⁻¹ : LinearMap.GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) x) ∘ₗ
        ((M⁻¹ : LinearMap.GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) := by
  apply ((actSym M C).toLinEquiv hMC).injective
  simp only [Sym2Tensor.toLinEquiv_apply, Sym2Tensor.toLin_invLin]
  rw [actSym_toLin]
  have hcomp :
      (((M⁻¹ : LinearMap.GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) ∘ₗ (M : V →ₗ[ℝ] V)) =
        LinearMap.id := by
    rw [← Module.End.mul_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Module.End.one_eq_id]
  rw [LinearMap.comp_assoc, hcomp, LinearMap.comp_id, C.toLin_invLin hC]
  rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Module.End.one_eq_id, LinearMap.id_apply]

/-- Inverse bilinear form of `actSym M C`: `(ActSym M C)⁻¹(x, y) = C⁻¹(M⁻¹ x, M⁻¹ y)`. -/
theorem Sym2Tensor.invBilin_actSym (M : LinearMap.GeneralLinearGroup ℝ V)
    {C : Sym2Tensor V} (hC : C.IsPosDef) (hMC : (actSym M C).IsPosDef) (x y : V) :
    (actSym M C).invBilin hMC x y =
      C.invBilin hC
        (((M⁻¹ : LinearMap.GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) x)
        (((M⁻¹ : LinearMap.GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) y) := by
  simp [Sym2Tensor.invBilin_apply, Sym2Tensor.invLin_actSym M hC hMC]

/-- Inverse bilinear form of `actSym M⁻¹ C`: `(ActSym M⁻¹ C)⁻¹(x, y) = C⁻¹(M x, M y)`. -/
theorem Sym2Tensor.invBilin_actSym_inv (M : LinearMap.GeneralLinearGroup ℝ V)
    {C : Sym2Tensor V} (hC : C.IsPosDef) (hMC : (actSym M⁻¹ C).IsPosDef) (x y : V) :
    (actSym M⁻¹ C).invBilin hMC x y =
      C.invBilin hC ((M : V →ₗ[ℝ] V) x) ((M : V →ₗ[ℝ] V) y) := by
  have h := Sym2Tensor.invBilin_actSym M⁻¹ hC hMC x y
  simpa using h

end InverseActSym

end ActSymPosDef

section MatrixBridge

open scoped Matrix

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]

/-- Matrix representation of `C.toBilin` in the dual basis `b.dualBasis`. -/
noncomputable def Sym2Tensor.toMatrixHom (b : Module.Basis ι ℝ V) :
    Sym2Tensor V →ₗ[ℝ] Matrix ι ι ℝ :=
  (LinearMap.BilinForm.toMatrix b.dualBasis).toLinearMap.comp Sym2Tensor.toBilinHom

/-- Matrix representation of `C : Sym2Tensor V` in the dual basis `b.dualBasis`. -/
noncomputable def Sym2Tensor.toMatrix (b : Module.Basis ι ℝ V) (C : Sym2Tensor V) :
    Matrix ι ι ℝ :=
  Sym2Tensor.toMatrixHom b C

theorem Sym2Tensor.toMatrix_def (b : Module.Basis ι ℝ V) (C : Sym2Tensor V) :
    C.toMatrix b = LinearMap.BilinForm.toMatrix b.dualBasis C.toBilin := by
  simp [Sym2Tensor.toMatrix, Sym2Tensor.toMatrixHom]

@[simp]
theorem Sym2Tensor.toMatrix_apply (b : Module.Basis ι ℝ V) (C : Sym2Tensor V) (i j : ι) :
    C.toMatrix b i j = C.toBilin (b.dualBasis i) (b.dualBasis j) := by
  rw [Sym2Tensor.toMatrix_def]
  exact LinearMap.BilinForm.toMatrix_apply b.dualBasis C.toBilin i j

/-- `C.toMatrix b` equals the matrix of `C.toLin` with respect to `b.dualBasis` and `b`. -/
theorem Sym2Tensor.toMatrix_eq_toMatrix_toLin (b : Module.Basis ι ℝ V) (C : Sym2Tensor V) :
    C.toMatrix b = LinearMap.toMatrix b.dualBasis b C.toLin := by
  ext i j
  rw [Sym2Tensor.toMatrix_apply, Sym2Tensor.toBilin_apply, LinearMap.toMatrix_apply']
  simp

theorem Sym2Tensor.toMatrix_isSymm (b : Module.Basis ι ℝ V) (C : Sym2Tensor V) :
    (C.toMatrix b).IsSymm := by
  rw [Sym2Tensor.toMatrix_def]
  exact (LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm b.dualBasis).mpr C.toBilin_isSymm

@[simp]
theorem Sym2Tensor.toMatrix_add (b : Module.Basis ι ℝ V) (C₁ C₂ : Sym2Tensor V) :
    (C₁ + C₂).toMatrix b = C₁.toMatrix b + C₂.toMatrix b :=
  map_add (Sym2Tensor.toMatrixHom b) C₁ C₂

@[simp]
theorem Sym2Tensor.toMatrix_sub (b : Module.Basis ι ℝ V) (C₁ C₂ : Sym2Tensor V) :
    (C₁ - C₂).toMatrix b = C₁.toMatrix b - C₂.toMatrix b :=
  map_sub (Sym2Tensor.toMatrixHom b) C₁ C₂

@[simp]
theorem Sym2Tensor.toMatrix_neg (b : Module.Basis ι ℝ V) (C : Sym2Tensor V) :
    (-C).toMatrix b = -C.toMatrix b :=
  map_neg (Sym2Tensor.toMatrixHom b) C

@[simp]
theorem Sym2Tensor.toMatrix_smul (b : Module.Basis ι ℝ V) (r : ℝ) (C : Sym2Tensor V) :
    (r • C).toMatrix b = r • C.toMatrix b :=
  map_smul (Sym2Tensor.toMatrixHom b) r C

@[simp]
theorem Sym2Tensor.toMatrix_zero (b : Module.Basis ι ℝ V) :
    (0 : Sym2Tensor V).toMatrix b = 0 :=
  map_zero (Sym2Tensor.toMatrixHom b)

@[simp]
theorem Sym2Tensor.toMatrix_sum {κ : Type*} (b : Module.Basis ι ℝ V) (s : Finset κ)
    (f : κ → Sym2Tensor V) :
    (∑ i ∈ s, f i).toMatrix b = ∑ i ∈ s, (f i).toMatrix b :=
  map_sum (Sym2Tensor.toMatrixHom b) f s

private theorem toMatrix₂_eq_bilin_toMatrix {M : Type*} [AddCommGroup M] [Module ℝ M]
    (bM : Module.Basis ι ℝ M) (B : LinearMap.BilinForm ℝ M) :
    LinearMap.toMatrix₂ bM bM B = LinearMap.BilinForm.toMatrix bM B := by
  ext i j
  simp

/-- `C : Sym2Tensor V` is positive definite iff its basis matrix `C.toMatrix b` is positive
definite (`Matrix.PosDef`). -/
theorem Sym2Tensor.toMatrix_isPosDef_iff (b : Module.Basis ι ℝ V) (C : Sym2Tensor V) :
    C.IsPosDef ↔ (C.toMatrix b).PosDef := by
  rw [Sym2Tensor.isPosDef_def, Sym2Tensor.toMatrix_def,
    ← toMatrix₂_eq_bilin_toMatrix b.dualBasis C.toBilin]
  exact LinearMap.isPosDef_iff_posDef_toMatrix b.dualBasis

theorem Sym2Tensor.IsPosDef.toMatrix_posDef (b : Module.Basis ι ℝ V)
    {C : Sym2Tensor V} (hC : C.IsPosDef) : (C.toMatrix b).PosDef :=
  (C.toMatrix_isPosDef_iff b).mp hC

/-- Matrix transformation law for `actSym`: `(ActSym M C).toMatrix b = A * C.toMatrix b * Aᵀ`,
where `A = LinearMap.toMatrix b b M`. -/
theorem Sym2Tensor.toMatrix_actSym (b : Module.Basis ι ℝ V)
    (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2Tensor V) :
    (actSym M C).toMatrix b =
      LinearMap.toMatrix b b (M : V →ₗ[ℝ] V) * C.toMatrix b *
        (LinearMap.toMatrix b b (M : V →ₗ[ℝ] V))ᵀ := by
  have hcomp : ∀ i : ι,
      (b.dualBasis i).comp (M : V →ₗ[ℝ] V) =
        ∑ k, LinearMap.toMatrix b b (M : V →ₗ[ℝ] V) i k • b.dualBasis k := by
    intro i
    apply b.ext
    intro j
    simp [LinearMap.toMatrix_apply', Finsupp.single_apply]
  ext i j
  rw [Sym2Tensor.toMatrix_apply, actSym_toBilin, hcomp i, hcomp j]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Sym2Tensor.toMatrix_apply, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Determinant transformation law `(ActSym M C).toMatrix b` under `M ∈ GL(V)`. -/
theorem Sym2Tensor.det_toMatrix_actSym (b : Module.Basis ι ℝ V)
    (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2Tensor V) :
    ((actSym M C).toMatrix b).det =
      (LinearMap.toMatrix b b (M : V →ₗ[ℝ] V)).det ^ 2 * (C.toMatrix b).det := by
  simp [Sym2Tensor.toMatrix_actSym, Matrix.det_mul]
  ring

section InvMatrix

variable [FiniteDimensional ℝ V]

/-- Matrix representation of `C.invBilin hC` in the basis `b`. -/
noncomputable def Sym2Tensor.invMatrix (b : Module.Basis ι ℝ V) (C : Sym2Tensor V)
    (hC : C.IsPosDef) : Matrix ι ι ℝ :=
  LinearMap.BilinForm.toMatrix b (C.invBilin hC)

theorem Sym2Tensor.invMatrix_def (b : Module.Basis ι ℝ V) (C : Sym2Tensor V)
    (hC : C.IsPosDef) :
    C.invMatrix b hC = LinearMap.BilinForm.toMatrix b (C.invBilin hC) := by
  rfl

@[simp]
theorem Sym2Tensor.invMatrix_apply (b : Module.Basis ι ℝ V) (C : Sym2Tensor V)
    (hC : C.IsPosDef) (i j : ι) :
    C.invMatrix b hC i j = C.invBilin hC (b i) (b j) := by
  rw [Sym2Tensor.invMatrix_def]
  exact LinearMap.BilinForm.toMatrix_apply b (C.invBilin hC) i j

theorem Sym2Tensor.invMatrix_isSymm (b : Module.Basis ι ℝ V) (C : Sym2Tensor V)
    (hC : C.IsPosDef) : (C.invMatrix b hC).IsSymm := by
  rw [Sym2Tensor.invMatrix_def]
  exact (LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm b).mpr (C.invBilin_isSymm hC)

theorem Sym2Tensor.invMatrix_posDef (b : Module.Basis ι ℝ V) (C : Sym2Tensor V)
    (hC : C.IsPosDef) : (C.invMatrix b hC).PosDef := by
  rw [Sym2Tensor.invMatrix_def, ← toMatrix₂_eq_bilin_toMatrix b (C.invBilin hC)]
  exact (LinearMap.isPosDef_iff_posDef_toMatrix b).mp (C.invBilin_isPosDef hC)

/-- `C.invMatrix b hC` equals the matrix of `C.invLin hC` in the bases `b` and `b.dualBasis`. -/
theorem Sym2Tensor.invMatrix_eq_toMatrix_invLin (b : Module.Basis ι ℝ V)
    (C : Sym2Tensor V) (hC : C.IsPosDef) :
    C.invMatrix b hC = LinearMap.toMatrix b b.dualBasis (C.invLin hC) := by
  ext i j
  rw [Sym2Tensor.invMatrix_apply, (C.invBilin_isSymm hC).eq, Sym2Tensor.invBilin_apply,
    LinearMap.toMatrix_apply', Module.Basis.dualBasis_repr]

/-- Left inverse identity: `C.invMatrix b hC * C.toMatrix b = 1`. -/
@[simp]
theorem Sym2Tensor.invMatrix_mul_toMatrix (b : Module.Basis ι ℝ V)
    (C : Sym2Tensor V) (hC : C.IsPosDef) :
    C.invMatrix b hC * C.toMatrix b = 1 := by
  rw [Sym2Tensor.invMatrix_eq_toMatrix_invLin, Sym2Tensor.toMatrix_eq_toMatrix_toLin,
    ← LinearMap.toMatrix_comp b.dualBasis b b.dualBasis (C.invLin hC) C.toLin]
  have hcomp : (C.invLin hC).comp C.toLin = LinearMap.id := by
    ext k
    simp
  rw [hcomp, LinearMap.toMatrix_id]

/-- Right inverse identity: `C.toMatrix b * C.invMatrix b hC = 1`. -/
@[simp]
theorem Sym2Tensor.toMatrix_mul_invMatrix (b : Module.Basis ι ℝ V)
    (C : Sym2Tensor V) (hC : C.IsPosDef) :
    C.toMatrix b * C.invMatrix b hC = 1 := by
  rw [Sym2Tensor.invMatrix_eq_toMatrix_invLin, Sym2Tensor.toMatrix_eq_toMatrix_toLin,
    ← LinearMap.toMatrix_comp b b.dualBasis b C.toLin (C.invLin hC)]
  have hcomp : C.toLin.comp (C.invLin hC) = LinearMap.id := by
    ext v
    simp
  rw [hcomp, LinearMap.toMatrix_id]

/-- `C.invMatrix b hC` is the matrix inverse `(C.toMatrix b)⁻¹`. -/
theorem Sym2Tensor.invMatrix_eq_inv (b : Module.Basis ι ℝ V)
    (C : Sym2Tensor V) (hC : C.IsPosDef) :
    C.invMatrix b hC = (C.toMatrix b)⁻¹ :=
  Matrix.inv_eq_left_inv (C.invMatrix_mul_toMatrix b hC) |>.symm

/-- Coordinate quadratic form identity:
`C.invBilin hC v₁ v₂ = (b.repr v₁) ⬝ᵥ ((C.toMatrix b)⁻¹ *ᵥ b.repr v₂)`. -/
theorem Sym2Tensor.invBilin_eq_dotProduct_mulVec (b : Module.Basis ι ℝ V)
    (C : Sym2Tensor V) (hC : C.IsPosDef) (v₁ v₂ : V) :
    C.invBilin hC v₁ v₂ = (b.repr v₁) ⬝ᵥ ((C.toMatrix b)⁻¹ *ᵥ b.repr v₂) := by
  rw [← C.invMatrix_eq_inv b hC, Sym2Tensor.invMatrix_def,
    ← LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec]

end InvMatrix

end MatrixBridge

end Papers.arxiv_2511_10663
