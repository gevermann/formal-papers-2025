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
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The Oscillator Group and Related Semidirect Products

This file formalizes the group constructions of Section 2.1.1 of Puzio and McCrosson,
*Convolutions and Gaussians in Renormalization* (`arXiv:2511.10663v1`):

* `ILin V`: the inhomogeneous linear group `V × ℝ⁺` and its semidirect product and
  inhomogeneous-map realizations;
* `IGL V`: the inhomogeneous general linear group `GL(V) ⋉ V*` with its right dual action
  and affine action on `V*`;
* `Heis V`: the Heisenberg group `V* ⋉ ILin(V)`, its projection `heisProj` to `V*`, and the
  isomorphism `Heis ℝ ≃* TauCeti.HeisenbergGroup ℝ`;
* `Osc V`: the oscillator group `IGL(V) ⋉ ILin(V) ≃* GL(V) ⋉ Heis(V)`.

Subgroup embeddings, the subgroup lattice of Remark `subgroups`, the center of `Osc V`, matrix
representations, and non-isomorphism with `GL(V × ℝ)` are developed in `OscillatorSubgroups`.
-/

public section

namespace Papers.arxiv_2511_10663

section ILinGroup

/-- The inhomogeneous linear group `ILin V = V × ℝ⁺` as the direct product (trivial semidirect
product) of `(V, +)` and `(ℝ, +)`. -/
@[ext]
structure ILin (V : Type*) where
  /-- The vector translation component in `V`. -/
  vec : V
  /-- The scalar translation component in `ℝ`. -/
  scalar : ℝ

variable {V : Type*}

section AddCommGroup

variable [AddCommGroup V]

instance : Mul (ILin V) := ⟨fun a b ↦ ⟨a.vec + b.vec, a.scalar + b.scalar⟩⟩
instance : One (ILin V) := ⟨⟨0, 0⟩⟩
instance : Inv (ILin V) := ⟨fun a ↦ ⟨-a.vec, -a.scalar⟩⟩

@[simp] theorem ILin.mul_vec (a b : ILin V) : (a * b).vec = a.vec + b.vec := (rfl)
@[simp] theorem ILin.mul_scalar (a b : ILin V) : (a * b).scalar = a.scalar + b.scalar := (rfl)
@[simp] theorem ILin.one_vec : (1 : ILin V).vec = 0 := (rfl)
@[simp] theorem ILin.one_scalar : (1 : ILin V).scalar = 0 := (rfl)
@[simp] theorem ILin.inv_vec (a : ILin V) : a⁻¹.vec = -a.vec := (rfl)
@[simp] theorem ILin.inv_scalar (a : ILin V) : a⁻¹.scalar = -a.scalar := (rfl)

instance : CommGroup (ILin V) where
  mul_assoc a b c := by ext <;> simp [add_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp
  mul_comm a b := by ext <;> simp [add_comm]

/-- `ILin V` as the semidirect product `Multiplicative V ⋊[1] Multiplicative ℝ`. -/
def ilinEquivSemidirect : ILin V ≃* Multiplicative V ⋊[1] Multiplicative ℝ where
  toFun a := ⟨Multiplicative.ofAdd a.vec, Multiplicative.ofAdd a.scalar⟩
  invFun y := ⟨y.left.toAdd, y.right.toAdd⟩
  left_inv a := by ext <;> rfl
  right_inv y := by ext <;> rfl
  map_mul' a b := by ext <;> simp [ofAdd_add]

theorem ilinEquivSemidirect_def :
    (ilinEquivSemidirect (V := V) : ILin V → _) =
      fun a ↦ ⟨Multiplicative.ofAdd a.vec, Multiplicative.ofAdd a.scalar⟩ := (rfl)

@[simp] theorem ilinEquivSemidirect_apply (a : ILin V) :
    ilinEquivSemidirect a = ⟨Multiplicative.ofAdd a.vec, Multiplicative.ofAdd a.scalar⟩ := (rfl)

@[simp] theorem ilinEquivSemidirect_symm_apply
    (y : Multiplicative V ⋊[1] Multiplicative ℝ) :
    ilinEquivSemidirect.symm y = ⟨y.left.toAdd, y.right.toAdd⟩ := (rfl)

/-- `ILin V` as `Multiplicative (V × ℝ)`. -/
def ilinMulEquivProd : ILin V ≃* Multiplicative (V × ℝ) where
  toFun a := Multiplicative.ofAdd (a.vec, a.scalar)
  invFun y := ⟨y.toAdd.1, y.toAdd.2⟩
  left_inv a := by ext <;> rfl
  right_inv y := by apply Multiplicative.ext; ext <;> rfl
  map_mul' a b := by apply Multiplicative.ext; ext <;> simp

theorem ilinMulEquivProd_def :
    (ilinMulEquivProd (V := V) : ILin V → _) =
      fun a ↦ Multiplicative.ofAdd (a.vec, a.scalar) := (rfl)

@[simp] theorem ilinMulEquivProd_apply (a : ILin V) :
    ilinMulEquivProd a = Multiplicative.ofAdd (a.vec, a.scalar) := (rfl)

@[simp] theorem ilinMulEquivProd_symm_apply (y : Multiplicative (V × ℝ)) :
    ilinMulEquivProd.symm y = ⟨y.toAdd.1, y.toAdd.2⟩ := (rfl)

end AddCommGroup

section Module

variable [AddCommGroup V] [Module ℝ V]

/-- Realization of `(v, c) ∈ ILin V` as `x ↦ c • x + v` on `V` (`ℝ → ℝ` when `V = ℝ`);
group multiplication corresponds to pointwise addition. -/
def ilinToFun (g : ILin V) (x : V) : V := g.scalar • x + g.vec

theorem ilinToFun_def : (ilinToFun (V := V)) = fun g x ↦ g.scalar • x + g.vec := (rfl)
@[simp] theorem ilinToFun_apply (g : ILin V) (x : V) :
    ilinToFun g x = g.scalar • x + g.vec := (rfl)

theorem ilinToFun_mul (g h : ILin V) (x : V) :
    ilinToFun (g * h) x = ilinToFun g x + ilinToFun h x := by
  simp only [ilinToFun_apply, ILin.mul_scalar, ILin.mul_vec, add_smul]
  abel

theorem ilinToFun_one (x : V) : ilinToFun (1 : ILin V) x = 0 := by simp
theorem ilinToFun_inv (g : ILin V) (x : V) : ilinToFun g⁻¹ x = -ilinToFun g x := by
  simp [neg_add_rev, add_comm]

theorem ilinToFun_injective [Nontrivial V] : Function.Injective (ilinToFun (V := V)) := by
  intro g h hgh
  have h0 : g.vec = h.vec := by simpa using congrFun hgh 0
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hx' : g.scalar • x = h.scalar • x := by simpa [h0] using congrFun hgh x
  exact ILin.ext h0 (smul_left_injective ℝ hx hx')

end Module

end ILinGroup

section IGLGroup

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Right action of `GL(V)` on `Module.Dual ℝ V` by precomposition: `(k, M) ↦ k ∘ M`. -/
def dualRightAction (k : Module.Dual ℝ V) (M : LinearMap.GeneralLinearGroup ℝ V) :
    Module.Dual ℝ V :=
  k ∘ₗ M.val

theorem dualRightAction_def :
    (dualRightAction (V := V)) = fun k M ↦ k ∘ₗ M.val := (rfl)

@[simp] theorem dualRightAction_apply (k : Module.Dual ℝ V)
    (M : LinearMap.GeneralLinearGroup ℝ V) (x : V) :
    dualRightAction k M x = k (M.val x) := (rfl)

@[simp] theorem dualRightAction_one (k : Module.Dual ℝ V) : dualRightAction k 1 = k := by
  ext x; simp

theorem dualRightAction_mul (k : Module.Dual ℝ V)
    (L M : LinearMap.GeneralLinearGroup ℝ V) :
    dualRightAction k (L * M) = dualRightAction (dualRightAction k L) M := by
  ext x; simp [Units.val_mul]

@[simp] theorem dualRightAction_add (j k : Module.Dual ℝ V)
    (M : LinearMap.GeneralLinearGroup ℝ V) :
    dualRightAction (j + k) M = dualRightAction j M + dualRightAction k M := by
  ext x; simp

@[simp] theorem dualRightAction_zero (M : LinearMap.GeneralLinearGroup ℝ V) :
    dualRightAction (0 : Module.Dual ℝ V) M = 0 := by ext x; simp

@[simp] theorem dualRightAction_neg (k : Module.Dual ℝ V)
    (M : LinearMap.GeneralLinearGroup ℝ V) :
    dualRightAction (-k) M = -dualRightAction k M := by ext x; simp

end

/-- Left group action of `GL(V)` by automorphisms on `Multiplicative (Module.Dual ℝ V)`,
sending `M` to `k ↦ k ∘ M⁻¹`. -/
def iglAut (V : Type*) [AddCommGroup V] [Module ℝ V] :
    LinearMap.GeneralLinearGroup ℝ V →* MulAut (Multiplicative (Module.Dual ℝ V)) where
  toFun M :=
    { toFun := fun k ↦ Multiplicative.ofAdd (dualRightAction k.toAdd M⁻¹)
      invFun := fun k ↦ Multiplicative.ofAdd (dualRightAction k.toAdd M)
      left_inv := fun k ↦ by apply Multiplicative.ext; simp [← dualRightAction_mul]
      right_inv := fun k ↦ by apply Multiplicative.ext; simp [← dualRightAction_mul]
      map_mul' := fun j k ↦ by apply Multiplicative.ext; simp }
  map_one' := by ext k; simp
  map_mul' L M := by ext k; simp [mul_inv_rev, dualRightAction_mul]

/-- The inhomogeneous general linear group `IGL V = GL(V) ⋉ V*` with multiplication
`(L, j) * (M, k) = (L * M, j ∘ M + k)`. -/
@[ext]
structure IGL (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The linear automorphism component in `GL(V)`. -/
  mat : LinearMap.GeneralLinearGroup ℝ V
  /-- The dual covector component in `V*`. -/
  dual : Module.Dual ℝ V

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem iglAut_def (M : LinearMap.GeneralLinearGroup ℝ V) :
    ⇑(iglAut V M) = fun k ↦ Multiplicative.ofAdd (dualRightAction k.toAdd M⁻¹) := (rfl)

@[simp] theorem iglAut_apply (M : LinearMap.GeneralLinearGroup ℝ V)
    (k : Multiplicative (Module.Dual ℝ V)) :
    iglAut V M k = Multiplicative.ofAdd (dualRightAction k.toAdd M⁻¹) := (rfl)

@[simp] theorem iglAut_symm_apply (M : LinearMap.GeneralLinearGroup ℝ V)
    (k : Multiplicative (Module.Dual ℝ V)) :
    (iglAut V M).symm k = Multiplicative.ofAdd (dualRightAction k.toAdd M) := (rfl)

instance : Mul (IGL V) := ⟨fun g h ↦ ⟨g.mat * h.mat, dualRightAction g.dual h.mat + h.dual⟩⟩
instance : One (IGL V) := ⟨⟨1, 0⟩⟩
instance : Inv (IGL V) := ⟨fun g ↦ ⟨g.mat⁻¹, -(dualRightAction g.dual g.mat⁻¹)⟩⟩

@[simp] theorem IGL.mul_mat (g h : IGL V) : (g * h).mat = g.mat * h.mat := (rfl)
@[simp] theorem IGL.mul_dual (g h : IGL V) :
    (g * h).dual = dualRightAction g.dual h.mat + h.dual := (rfl)
@[simp] theorem IGL.one_mat : (1 : IGL V).mat = 1 := (rfl)
@[simp] theorem IGL.one_dual : (1 : IGL V).dual = 0 := (rfl)
@[simp] theorem IGL.inv_mat (g : IGL V) : g⁻¹.mat = g.mat⁻¹ := (rfl)
@[simp] theorem IGL.inv_dual (g : IGL V) :
    g⁻¹.dual = -(dualRightAction g.dual g.mat⁻¹) := (rfl)

instance : Group (IGL V) where
  mul_assoc f g h := by ext <;> simp [mul_assoc, dualRightAction_mul, add_assoc]
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by ext <;> simp [← dualRightAction_mul]

/-- Identification of `IGL V` with `Multiplicative (Module.Dual ℝ V) ⋊[iglAut V] GL(V)`. -/
def iglEquivSemidirect :
    IGL V ≃* Multiplicative (Module.Dual ℝ V) ⋊[iglAut V] LinearMap.GeneralLinearGroup ℝ V where
  toFun g := ⟨Multiplicative.ofAdd (dualRightAction g.dual g.mat⁻¹), g.mat⟩
  invFun y := ⟨y.right, dualRightAction y.left.toAdd y.right⟩
  left_inv g := by ext <;> simp [← dualRightAction_mul]
  right_inv y := by ext <;> simp [← dualRightAction_mul]
  map_mul' g h := by
    apply SemidirectProduct.ext
    · apply Multiplicative.ext
      simp [dualRightAction_add, ← dualRightAction_mul, mul_inv_rev, add_comm]
    · simp

theorem iglEquivSemidirect_def :
    (iglEquivSemidirect (V := V) : IGL V → _) =
      fun g ↦ ⟨Multiplicative.ofAdd (dualRightAction g.dual g.mat⁻¹), g.mat⟩ := (rfl)

@[simp] theorem iglEquivSemidirect_apply (g : IGL V) :
    iglEquivSemidirect g = ⟨Multiplicative.ofAdd (dualRightAction g.dual g.mat⁻¹), g.mat⟩ := (rfl)

@[simp] theorem iglEquivSemidirect_symm_apply
    (y : Multiplicative (Module.Dual ℝ V) ⋊[iglAut V] LinearMap.GeneralLinearGroup ℝ V) :
    iglEquivSemidirect.symm y = ⟨y.right, dualRightAction y.left.toAdd y.right⟩ := (rfl)

/-- Affine right transform on `V*` induced by `(M, k) ∈ IGL V`: `y ↦ y ∘ M + k`. -/
def actIGLDual (g : IGL V) (y : Module.Dual ℝ V) : Module.Dual ℝ V :=
  dualRightAction y g.mat + g.dual

theorem actIGLDual_def :
    (actIGLDual (V := V)) = fun g y ↦ dualRightAction y g.mat + g.dual := (rfl)

@[simp] theorem actIGLDual_apply (g : IGL V) (y : Module.Dual ℝ V) :
    actIGLDual g y = dualRightAction y g.mat + g.dual := (rfl)

theorem actIGLDual_one (y : Module.Dual ℝ V) : actIGLDual (1 : IGL V) y = y := by simp

theorem actIGLDual_mul (g h : IGL V) (y : Module.Dual ℝ V) :
    actIGLDual (g * h) y = actIGLDual h (actIGLDual g y) := by
  simp [dualRightAction_mul, add_assoc]

theorem actIGLDual_faithful (g h : IGL V) :
    (∀ y : Module.Dual ℝ V, actIGLDual g y = actIGLDual h y) ↔ g = h := by
  constructor
  · intro hgh
    have hd : g.dual = h.dual := by simpa using hgh 0
    have hm : g.mat = h.mat := by
      apply Units.ext; apply LinearMap.ext; intro x
      rw [← sub_eq_zero]
      refine (Module.eval_apply_eq_zero_iff ℝ (g.mat.val x - h.mat.val x)).mp ?_
      ext y
      have hy := congrArg (fun f : Module.Dual ℝ V ↦ f x) (hgh y)
      simp only [actIGLDual_apply, LinearMap.add_apply, dualRightAction_apply, hd] at hy
      simp [add_right_cancel hy]
    exact IGL.ext hm hd
  · rintro rfl _; rfl

end

end IGLGroup

section HeisGroup

/-- Left action of `Multiplicative (Module.Dual ℝ V)` by automorphisms on `ILin V`:
`k • (v, a) = (v, a + k v)`. -/
def heisAut (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Multiplicative (Module.Dual ℝ V) →* MulAut (ILin V) where
  toFun k :=
    { toFun := fun x ↦ ⟨x.vec, x.scalar + k.toAdd x.vec⟩
      invFun := fun x ↦ ⟨x.vec, x.scalar - k.toAdd x.vec⟩
      left_inv := fun x ↦ by ext <;> simp
      right_inv := fun x ↦ by ext <;> simp
      map_mul' := fun x y ↦ by ext <;> [simp; (simp [map_add]; ring)] }
  map_one' := by ext x <;> simp
  map_mul' j k := by ext x <;> [simp; (simp; ring)]

/-- The Heisenberg group `Heis V = V* ⋉ ILin V` with multiplication
`(j, u, a) * (k, v, b) = (j + k, u + v, a + b + j v)`. -/
@[ext]
structure Heis (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The dual covector component in `V*`. -/
  dual : Module.Dual ℝ V
  /-- The vector component in `V`. -/
  vec : V
  /-- The central scalar component in `ℝ`. -/
  scalar : ℝ

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem heisAut_def (k : Multiplicative (Module.Dual ℝ V)) :
    ⇑(heisAut V k) = fun x ↦ ⟨x.vec, x.scalar + k.toAdd x.vec⟩ := (rfl)

@[simp] theorem heisAut_apply_vec (k : Multiplicative (Module.Dual ℝ V)) (x : ILin V) :
    (heisAut V k x).vec = x.vec := (rfl)

@[simp] theorem heisAut_apply_scalar (k : Multiplicative (Module.Dual ℝ V)) (x : ILin V) :
    (heisAut V k x).scalar = x.scalar + k.toAdd x.vec := (rfl)

@[simp] theorem heisAut_symm_apply_vec (k : Multiplicative (Module.Dual ℝ V)) (x : ILin V) :
    ((heisAut V k).symm x).vec = x.vec := (rfl)

@[simp] theorem heisAut_symm_apply_scalar (k : Multiplicative (Module.Dual ℝ V)) (x : ILin V) :
    ((heisAut V k).symm x).scalar = x.scalar - k.toAdd x.vec := (rfl)

instance : Mul (Heis V) :=
  ⟨fun g h ↦ ⟨g.dual + h.dual, g.vec + h.vec, g.scalar + h.scalar + g.dual h.vec⟩⟩
instance : One (Heis V) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (Heis V) := ⟨fun g ↦ ⟨-g.dual, -g.vec, -g.scalar + g.dual g.vec⟩⟩

@[simp] theorem Heis.mul_dual (g h : Heis V) : (g * h).dual = g.dual + h.dual := (rfl)
@[simp] theorem Heis.mul_vec (g h : Heis V) : (g * h).vec = g.vec + h.vec := (rfl)
@[simp] theorem Heis.mul_scalar (g h : Heis V) :
    (g * h).scalar = g.scalar + h.scalar + g.dual h.vec := (rfl)
@[simp] theorem Heis.one_dual : (1 : Heis V).dual = 0 := (rfl)
@[simp] theorem Heis.one_vec : (1 : Heis V).vec = 0 := (rfl)
@[simp] theorem Heis.one_scalar : (1 : Heis V).scalar = 0 := (rfl)
@[simp] theorem Heis.inv_dual (g : Heis V) : g⁻¹.dual = -g.dual := (rfl)
@[simp] theorem Heis.inv_vec (g : Heis V) : g⁻¹.vec = -g.vec := (rfl)
@[simp] theorem Heis.inv_scalar (g : Heis V) : g⁻¹.scalar = -g.scalar + g.dual g.vec := (rfl)

instance : Group (Heis V) where
  mul_assoc f g h := by ext <;> [simp [add_assoc]; simp [add_assoc]; (simp [map_add]; ring)]
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by ext <;> simp

/-- Identification of `Heis V` with `ILin V ⋊[heisAut V] Multiplicative (Module.Dual ℝ V)`. -/
def heisEquivSemidirect :
    Heis V ≃* ILin V ⋊[heisAut V] Multiplicative (Module.Dual ℝ V) where
  toFun g := ⟨⟨g.vec, g.scalar⟩, Multiplicative.ofAdd g.dual⟩
  invFun y := ⟨y.right.toAdd, y.left.vec, y.left.scalar⟩
  left_inv g := by ext <;> rfl
  right_inv y := by ext <;> rfl
  map_mul' g h := by ext <;> simp [ofAdd_add, add_assoc]

theorem heisEquivSemidirect_def :
    (heisEquivSemidirect (V := V) : Heis V → _) =
      fun g ↦ ⟨⟨g.vec, g.scalar⟩, Multiplicative.ofAdd g.dual⟩ := (rfl)

@[simp] theorem heisEquivSemidirect_apply (g : Heis V) :
    heisEquivSemidirect g = ⟨⟨g.vec, g.scalar⟩, Multiplicative.ofAdd g.dual⟩ := (rfl)

@[simp] theorem heisEquivSemidirect_symm_apply
    (y : ILin V ⋊[heisAut V] Multiplicative (Module.Dual ℝ V)) :
    heisEquivSemidirect.symm y = ⟨y.right.toAdd, y.left.vec, y.left.scalar⟩ := (rfl)

/-- Canonical projection `Heis V →* Multiplicative (Module.Dual ℝ V)`. -/
def heisProj : Heis V →* Multiplicative (Module.Dual ℝ V) where
  toFun g := Multiplicative.ofAdd g.dual
  map_one' := rfl
  map_mul' g h := by simp [ofAdd_add]

theorem heisProj_def :
    (heisProj (V := V) : Heis V → _) = fun g ↦ Multiplicative.ofAdd g.dual := (rfl)

@[simp] theorem heisProj_apply (g : Heis V) : heisProj g = Multiplicative.ofAdd g.dual := (rfl)

theorem heisProj_eq_rightHom :
    (heisProj (V := V)) = SemidirectProduct.rightHom.comp heisEquivSemidirect.toMonoidHom := by
  ext g; simp

/-- Canonical isomorphism between `Heis ℝ` and `TauCeti.HeisenbergGroup ℝ`. -/
def heisRealMulEquiv : Heis ℝ ≃* TauCeti.HeisenbergGroup ℝ where
  toFun g := ⟨g.dual 1, g.vec, g.scalar⟩
  invFun h := ⟨h.x • LinearMap.id, h.y, h.z⟩
  left_inv g := by
    ext
    · simp [mul_comm, smul_eq_mul]
    · rfl
    · rfl
  right_inv h := by ext <;> simp
  map_mul' g h := by
    ext
    · simp
    · simp
    · simp only [TauCeti.HeisenbergGroup.mul_z, Heis.mul_scalar]
      have hg : g.dual h.vec = g.dual 1 * h.vec := by
        simpa [smul_eq_mul, mul_comm] using g.dual.map_smul h.vec 1
      rw [hg]

theorem heisRealMulEquiv_def :
    (heisRealMulEquiv : Heis ℝ → _) = fun g ↦ ⟨g.dual 1, g.vec, g.scalar⟩ := (rfl)

@[simp] theorem heisRealMulEquiv_apply (g : Heis ℝ) :
    heisRealMulEquiv g = ⟨g.dual 1, g.vec, g.scalar⟩ := (rfl)

@[simp] theorem heisRealMulEquiv_symm_apply (h : TauCeti.HeisenbergGroup ℝ) :
    heisRealMulEquiv.symm h = ⟨h.x • LinearMap.id, h.y, h.z⟩ := (rfl)

end

end HeisGroup

section OscGroup

/-- Left action of `IGL V` by automorphisms on `ILin V`:
`(M, k) • (v, c) = (M v, c + k v)`. -/
def oscILinAut (V : Type*) [AddCommGroup V] [Module ℝ V] :
    IGL V →* MulAut (ILin V) where
  toFun g :=
    { toFun := fun x ↦ ⟨g.mat.val x.vec, x.scalar + g.dual x.vec⟩
      invFun := fun x ↦ ⟨g.mat⁻¹.val x.vec, x.scalar - g.dual (g.mat⁻¹.val x.vec)⟩
      left_inv := fun x ↦ by
        have hvec : g.mat⁻¹.val (g.mat.val x.vec) = x.vec := by
          change (g.mat⁻¹ * g.mat).val x.vec = x.vec; simp
        ext <;> simp [hvec]
      right_inv := fun x ↦ by
        have hvec : g.mat.val (g.mat⁻¹.val x.vec) = x.vec := by
          change (g.mat * g.mat⁻¹).val x.vec = x.vec; simp
        ext <;> simp [hvec]
      map_mul' := fun x y ↦ by ext <;> [simp; (simp [map_add]; ring)] }
  map_one' := by ext x <;> simp
  map_mul' g h := by
    ext x
    · simp [Units.val_mul]
    · simp [Units.val_mul]; ring

/-- The oscillator group `Osc V = IGL V ⋉ ILin V` with group operation
`(L, j, u, a) * (M, k, v, b) = (L * M, j ∘ M + k, u + L v, a + b + j v)`. -/
@[ext]
structure Osc (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The linear automorphism component in `GL(V)`. -/
  mat : LinearMap.GeneralLinearGroup ℝ V
  /-- The dual covector component in `V*`. -/
  dual : Module.Dual ℝ V
  /-- The vector translation component in `V`. -/
  vec : V
  /-- The scalar translation component in `ℝ`. -/
  scalar : ℝ

/-- Left action of `GL(V)` by automorphisms on `Heis V`:
`M • (k, v, b) = (k ∘ M⁻¹, M v, b)`. -/
def oscHeisAut (V : Type*) [AddCommGroup V] [Module ℝ V] :
    LinearMap.GeneralLinearGroup ℝ V →* MulAut (Heis V) where
  toFun M :=
    { toFun := fun h ↦ ⟨dualRightAction h.dual M⁻¹, M.val h.vec, h.scalar⟩
      invFun := fun h ↦ ⟨dualRightAction h.dual M, M⁻¹.val h.vec, h.scalar⟩
      left_inv := fun h ↦ by
        have hvec : M⁻¹.val (M.val h.vec) = h.vec := by
          change (M⁻¹ * M).val h.vec = h.vec; simp
        ext <;> simp [← dualRightAction_mul, hvec]
      right_inv := fun h ↦ by
        have hvec : M.val (M⁻¹.val h.vec) = h.vec := by
          change (M * M⁻¹).val h.vec = h.vec; simp
        ext <;> simp [← dualRightAction_mul, hvec]
      map_mul' := fun h₁ h₂ ↦ by
        have hpair : (dualRightAction h₁.dual M⁻¹) (M.val h₂.vec) = h₁.dual h₂.vec := by
          change h₁.dual ((M⁻¹ * M).val h₂.vec) = h₁.dual h₂.vec; simp
        ext <;> simp [hpair] }
  map_one' := by ext h <;> simp
  map_mul' L M := by ext h <;> simp [mul_inv_rev, dualRightAction_mul, Units.val_mul]

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem oscILinAut_def (g : IGL V) :
    ⇑(oscILinAut V g) = fun x ↦ ⟨g.mat.val x.vec, x.scalar + g.dual x.vec⟩ := (rfl)

@[simp] theorem oscILinAut_apply_vec (g : IGL V) (x : ILin V) :
    (oscILinAut V g x).vec = g.mat.val x.vec := (rfl)

@[simp] theorem oscILinAut_apply_scalar (g : IGL V) (x : ILin V) :
    (oscILinAut V g x).scalar = x.scalar + g.dual x.vec := (rfl)

@[simp] theorem oscILinAut_symm_apply_vec (g : IGL V) (x : ILin V) :
    ((oscILinAut V g).symm x).vec = g.mat⁻¹.val x.vec := (rfl)

@[simp] theorem oscILinAut_symm_apply_scalar (g : IGL V) (x : ILin V) :
    ((oscILinAut V g).symm x).scalar = x.scalar - g.dual (g.mat⁻¹.val x.vec) := (rfl)

instance : Mul (Osc V) :=
  ⟨fun g h ↦ ⟨g.mat * h.mat, dualRightAction g.dual h.mat + h.dual,
    g.vec + g.mat.val h.vec, g.scalar + h.scalar + g.dual h.vec⟩⟩
instance : One (Osc V) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Inv (Osc V) :=
  ⟨fun g ↦ ⟨g.mat⁻¹, -(dualRightAction g.dual g.mat⁻¹),
    -(g.mat⁻¹.val g.vec), -g.scalar + g.dual (g.mat⁻¹.val g.vec)⟩⟩

@[simp] theorem Osc.mul_mat (g h : Osc V) : (g * h).mat = g.mat * h.mat := (rfl)
@[simp] theorem Osc.mul_dual (g h : Osc V) :
    (g * h).dual = dualRightAction g.dual h.mat + h.dual := (rfl)
@[simp] theorem Osc.mul_vec (g h : Osc V) : (g * h).vec = g.vec + g.mat.val h.vec := (rfl)
@[simp] theorem Osc.mul_scalar (g h : Osc V) :
    (g * h).scalar = g.scalar + h.scalar + g.dual h.vec := (rfl)
@[simp] theorem Osc.one_mat : (1 : Osc V).mat = 1 := (rfl)
@[simp] theorem Osc.one_dual : (1 : Osc V).dual = 0 := (rfl)
@[simp] theorem Osc.one_vec : (1 : Osc V).vec = 0 := (rfl)
@[simp] theorem Osc.one_scalar : (1 : Osc V).scalar = 0 := (rfl)
@[simp] theorem Osc.inv_mat (g : Osc V) : g⁻¹.mat = g.mat⁻¹ := (rfl)
@[simp] theorem Osc.inv_dual (g : Osc V) :
    g⁻¹.dual = -(dualRightAction g.dual g.mat⁻¹) := (rfl)
@[simp] theorem Osc.inv_vec (g : Osc V) : g⁻¹.vec = -(g.mat⁻¹.val g.vec) := (rfl)
@[simp] theorem Osc.inv_scalar (g : Osc V) :
    g⁻¹.scalar = -g.scalar + g.dual (g.mat⁻¹.val g.vec) := (rfl)

instance : Group (Osc V) where
  mul_assoc f g h := by
    ext <;> [simp [mul_assoc]; simp [dualRightAction_mul, add_assoc];
      simp [Units.val_mul, add_assoc]; (simp [map_add]; ring)]
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by
    ext
    · simp
    · simp [← dualRightAction_mul]
    · simp
    · simp

/-- Semidirect product factorization `Osc V ≃* ILin V ⋊[oscILinAut V] IGL V`. -/
def oscEquivSemidirectIGL : Osc V ≃* ILin V ⋊[oscILinAut V] IGL V where
  toFun g := ⟨⟨g.vec, g.scalar⟩, ⟨g.mat, g.dual⟩⟩
  invFun y := ⟨y.right.mat, y.right.dual, y.left.vec, y.left.scalar⟩
  left_inv g := by ext <;> rfl
  right_inv y := by ext <;> rfl
  map_mul' g h := by ext <;> simp [add_assoc]

theorem oscEquivSemidirectIGL_def :
    (oscEquivSemidirectIGL (V := V) : Osc V → _) =
      fun g ↦ ⟨⟨g.vec, g.scalar⟩, ⟨g.mat, g.dual⟩⟩ := (rfl)

@[simp] theorem oscEquivSemidirectIGL_apply (g : Osc V) :
    oscEquivSemidirectIGL g = ⟨⟨g.vec, g.scalar⟩, ⟨g.mat, g.dual⟩⟩ := (rfl)

@[simp] theorem oscEquivSemidirectIGL_symm_apply (y : ILin V ⋊[oscILinAut V] IGL V) :
    oscEquivSemidirectIGL.symm y = ⟨y.right.mat, y.right.dual, y.left.vec, y.left.scalar⟩ := (rfl)

theorem oscHeisAut_def (M : LinearMap.GeneralLinearGroup ℝ V) :
    ⇑(oscHeisAut V M) = fun h ↦ ⟨dualRightAction h.dual M⁻¹, M.val h.vec, h.scalar⟩ := (rfl)

@[simp] theorem oscHeisAut_apply_dual (M : LinearMap.GeneralLinearGroup ℝ V) (h : Heis V) :
    (oscHeisAut V M h).dual = dualRightAction h.dual M⁻¹ := (rfl)

@[simp] theorem oscHeisAut_apply_vec (M : LinearMap.GeneralLinearGroup ℝ V) (h : Heis V) :
    (oscHeisAut V M h).vec = M.val h.vec := (rfl)

@[simp] theorem oscHeisAut_apply_scalar (M : LinearMap.GeneralLinearGroup ℝ V) (h : Heis V) :
    (oscHeisAut V M h).scalar = h.scalar := (rfl)

@[simp] theorem oscHeisAut_symm_apply_dual (M : LinearMap.GeneralLinearGroup ℝ V) (h : Heis V) :
    ((oscHeisAut V M).symm h).dual = dualRightAction h.dual M := (rfl)

@[simp] theorem oscHeisAut_symm_apply_vec (M : LinearMap.GeneralLinearGroup ℝ V) (h : Heis V) :
    ((oscHeisAut V M).symm h).vec = M⁻¹.val h.vec := (rfl)

@[simp] theorem oscHeisAut_symm_apply_scalar (M : LinearMap.GeneralLinearGroup ℝ V)
    (h : Heis V) : ((oscHeisAut V M).symm h).scalar = h.scalar := (rfl)

/-- Semidirect product factorization `Osc V ≃* Heis V ⋊[oscHeisAut V] GL(V)`. -/
def oscEquivSemidirectHeis :
    Osc V ≃* Heis V ⋊[oscHeisAut V] LinearMap.GeneralLinearGroup ℝ V where
  toFun g := ⟨⟨dualRightAction g.dual g.mat⁻¹, g.vec, g.scalar⟩, g.mat⟩
  invFun y := ⟨y.right, dualRightAction y.left.dual y.right, y.left.vec, y.left.scalar⟩
  left_inv g := by ext <;> simp [← dualRightAction_mul]
  right_inv y := by ext <;> simp [← dualRightAction_mul]
  map_mul' g h := by
    have hpair : (dualRightAction g.dual g.mat⁻¹) (g.mat.val h.vec) = g.dual h.vec := by
      change g.dual ((g.mat⁻¹ * g.mat).val h.vec) = g.dual h.vec; simp
    apply SemidirectProduct.ext
    · ext
      · simp [dualRightAction_add, ← dualRightAction_mul, mul_inv_rev]
      · simp
      · simp [hpair]
    · simp

theorem oscEquivSemidirectHeis_def :
    (oscEquivSemidirectHeis (V := V) : Osc V → _) =
      fun g ↦ ⟨⟨dualRightAction g.dual g.mat⁻¹, g.vec, g.scalar⟩, g.mat⟩ := (rfl)

@[simp] theorem oscEquivSemidirectHeis_apply (g : Osc V) :
    oscEquivSemidirectHeis g =
      ⟨⟨dualRightAction g.dual g.mat⁻¹, g.vec, g.scalar⟩, g.mat⟩ := (rfl)

@[simp] theorem oscEquivSemidirectHeis_symm_apply
    (y : Heis V ⋊[oscHeisAut V] LinearMap.GeneralLinearGroup ℝ V) :
    oscEquivSemidirectHeis.symm y =
      ⟨y.right, dualRightAction y.left.dual y.right, y.left.vec, y.left.scalar⟩ := (rfl)

end

end OscGroup

end Papers.arxiv_2511_10663
