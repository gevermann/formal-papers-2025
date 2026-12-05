module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Huszár, Clément Maria, "On Sparse
   Representations of 3-Manifolds", arXiv:2512.05779 (v2), https://arxiv.org/abs/2512.05779,
   DOI: https://doi.org/10.4230/LIPIcs.SoCG.2026.58. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.ULift
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Tactic.FinCases

/-!
# Coordinate-Free Tensor Algebra and Iterated Wire Contractions

This module formalizes Appendix D (`app-tensor.tex`, lines 6–18) of Kristóf Huszár and
Clément Maria, *On Sparse Representations of 3-Manifolds* (`arXiv:2512.05779v2`), under standard
Lean axioms:

1. **Coordinate-free tensors (`PortDir`, `PortArg`, `Tensor`) and Example 27**:
   multilinear forms on upper (`.out`, covector `Module.Dual 𝔽 V`) and lower (`.inn`, vector `V`)
   ports, canonical embeddings of scalars, vectors, linear functionals, linear maps, bilinear
   forms, bilinear maps, colinear maps, and the 3D cross product `crossProductTensor`.
2. **Tensor product and $(i, j)$-contraction (`tensorProd`, `tensorPi`, `contractPair`)**:
   coordinate-free contraction via `LinearMap.trace` and `Module.evalEquiv`, the Einstein
   summation basis identity `contractPair_eq_sum_basis`, commutativity of independent
   contractions, and all linear-algebra network identities of Figure `fig:tensor-networks-linalg`.
3. **Iterated wire contractions (`contractFinPairs`, `contractWires`)**:
   iterated contraction of finite `(out, inn)` wire pairs and their Einstein basis expansions
   `contractFinPairs_eq_sum_basis` and `contractWires_eq_sum_basis`.
-/

public section

open Finset
open scoped TensorProduct Matrix

namespace Papers.arxiv_2512_05779

universe u v

/-! ### 1. Coordinate-Free Finite-Dimensional Tensors and Example 27 -/

/-- Port orientation of a tensor index (`out` = upper/`V`-factor taking covectors in
`Module.Dual 𝔽 V`; `inn` = lower/`V*`-factor taking vectors in `V`). -/
inductive PortDir : Type
  | out
  | inn
  deriving DecidableEq

instance instFintypePortDir : Fintype PortDir :=
  ⟨{.out, .inn}, fun d ↦ by cases d <;> simp⟩

/-- Argument space fed into a tensor port of direction `d` over `(𝔽, V)`. -/
abbrev PortArg (𝔽 : Type u) (V : Type v) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] :
    PortDir → Type (max u v)
  | .out => Module.Dual 𝔽 V
  | .inn => ULift.{u} V

instance instAddCommGroupPortArg {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V]
    [Module 𝔽 V] : ∀ d : PortDir, AddCommGroup (PortArg 𝔽 V d)
  | .out => inferInstance
  | .inn => inferInstance

instance instModulePortArg {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V]
    [Module 𝔽 V] : ∀ d : PortDir, Module 𝔽 (PortArg 𝔽 V d)
  | .out => inferInstance
  | .inn => inferInstance

/-- Extract the underlying vector from an `.inn` port argument. -/
@[expose] def PortArg.toVec {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] :
    PortArg 𝔽 V .inn →ₗ[𝔽] V :=
  (ULift.moduleEquiv (R := 𝔽) (M := V)).toLinearMap

lemma PortArg.toVec_apply {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    (x : PortArg 𝔽 V .inn) : PortArg.toVec (𝔽 := 𝔽) x = x.down := rfl

lemma PortArg.toVec_up {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    (v : V) : PortArg.toVec (𝔽 := 𝔽) (ULift.up.{u} v) = v := rfl

lemma PortArg.up_toVec {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    (x : PortArg 𝔽 V .inn) : ULift.up.{u} (PortArg.toVec (𝔽 := 𝔽) x) = x := rfl

/-- Linear transport along an equality of `PortDir` values. -/
@[expose] def PortArg.castLinear {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V]
    [Module 𝔽 V] {d₁ d₂ : PortDir} (h : d₁ = d₂) : PortArg 𝔽 V d₁ →ₗ[𝔽] PortArg 𝔽 V d₂ := by
  subst h
  exact LinearMap.id

@[simp]
lemma PortArg.castLinear_rfl {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {d : PortDir} (x : PortArg 𝔽 V d) : PortArg.castLinear (rfl : d = d) x = x := rfl

@[simp]
lemma PortArg.castLinear_self {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {d : PortDir} (h : d = d) (x : PortArg 𝔽 V d) : PortArg.castLinear h x = x := by
  cases h; rfl

@[simp]
lemma PortArg.castLinear_castLinear {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V]
    [Module 𝔽 V] {d₁ d₂ d₃ : PortDir} (h₁ : d₁ = d₂) (h₂ : d₂ = d₃) (x : PortArg 𝔽 V d₁) :
    PortArg.castLinear h₂ (PortArg.castLinear h₁ x) = PortArg.castLinear (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

@[simp]
lemma PortArg.castLinear_heq {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {d₁ d₂ : PortDir} (h : d₁ = d₂) (x : PortArg 𝔽 V d₁) :
    PortArg.castLinear h x ≍ x := by
  subst h; rfl

/-- Coordinate-free tensor over `(𝔽, V)` with port signature `dir : I → PortDir`, modeled as a
multilinear form taking covectors on `.out` ports and vectors on `.inn` ports to `𝔽`. -/
abbrev Tensor (𝔽 : Type u) (V : Type v) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] {I : Type*}
    (dir : I → PortDir) : Type _ :=
  MultilinearMap (RingHom.id 𝔽) (fun i ↦ PortArg 𝔽 V (dir i)) 𝔽

section TensorConstructors

variable {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

private lemma update_eq_castLinear {J : Type*} [DecidableEq J] {dirJ : J → PortDir}
    (m : ∀ j, PortArg 𝔽 V (dirJ j)) {j k : J} (hk : k = j) (z : PortArg 𝔽 V (dirJ j)) :
    Function.update m j z k = PortArg.castLinear (congrArg dirJ hk.symm) z := by
  subst hk; simp

private lemma reindex_update {I J : Type*} [DecidableEq I] [DecidableEq J]
    {dirI : I → PortDir} {dirJ : J → PortDir}
    (e : J ≃ I) (hdir : ∀ j : J, dirJ j = dirI (e j))
    (m : ∀ j, PortArg 𝔽 V (dirJ j)) (j : J) (z : PortArg 𝔽 V (dirJ j)) :
    (fun i ↦ PortArg.castLinear ((hdir (e.symm i)).trans
        (congrArg dirI (e.apply_symm_apply i))) (Function.update m j z (e.symm i))) =
      Function.update (fun i ↦ PortArg.castLinear ((hdir (e.symm i)).trans
        (congrArg dirI (e.apply_symm_apply i))) (m (e.symm i))) (e j)
        (PortArg.castLinear (hdir j) z) := by
  ext i
  by_cases hi : i = e j
  · subst hi
    rw [Function.update_self, update_eq_castLinear m (e.symm_apply_apply j) z,
      PortArg.castLinear_castLinear]
  · have hs : e.symm i ≠ j := fun h ↦ hi (e.symm_apply_eq.mp h)
    rw [Function.update_of_ne hi, Function.update_of_ne hs]

/-- Reindex a tensor along a port bijection `e : J ≃ I` preserving port directions. -/
def Tensor.reindex {I J : Type*} {dirI : I → PortDir} {dirJ : J → PortDir}
    (e : J ≃ I) (hdir : ∀ j : J, dirJ j = dirI (e j)) (T : Tensor 𝔽 V dirI) :
    Tensor 𝔽 V dirJ where
  toFun m := T (fun i ↦ PortArg.castLinear ((hdir (e.symm i)).trans
    (congrArg dirI (e.apply_symm_apply i))) (m (e.symm i)))
  map_update_add' m j x y := by
    classical
    simp only [reindex_update e hdir m j]
    rw [map_add, T.map_update_add]
  map_update_smul' m j c x := by
    classical
    simp only [reindex_update e hdir m j]
    rw [map_smul, T.map_update_smul]

@[simp]
theorem Tensor.reindex_apply {I J : Type*} {dirI : I → PortDir} {dirJ : J → PortDir}
    (e : J ≃ I) (hdir : ∀ j : J, dirJ j = dirI (e j)) (T : Tensor 𝔽 V dirI)
    (m : ∀ j, PortArg 𝔽 V (dirJ j)) :
    T.reindex e hdir m = T (fun i ↦ PortArg.castLinear ((hdir (e.symm i)).trans
      (congrArg dirI (e.apply_symm_apply i))) (m (e.symm i))) := by
  unfold Tensor.reindex; rfl

/-- Evaluate a reindexed tensor at port arguments matching `f` up to `HEq`. -/
theorem Tensor.reindex_apply_of_heq {I J : Type*} {dirI : I → PortDir} {dirJ : J → PortDir}
    (e : J ≃ I) (hdir : ∀ j, dirJ j = dirI (e j)) (T : Tensor 𝔽 V dirI)
    (m : ∀ j, PortArg 𝔽 V (dirJ j)) (f : ∀ i, PortArg 𝔽 V (dirI i))
    (hf : ∀ j, m j ≍ f (e j)) :
    T.reindex e hdir m = T f := by
  rw [Tensor.reindex_apply]; congr 1; ext i
  obtain ⟨j, rfl⟩ := e.surjective i
  have h1 : m (e.symm (e j)) ≍ m j := congr_arg_heq m (e.symm_apply_apply j)
  exact eq_of_heq ((PortArg.castLinear_heq _ _).trans (h1.trans (hf j)))

/-- Reindexing along the identity equivalence does not change a tensor. -/
@[simp]
theorem Tensor.reindex_refl {I : Type*} {dir : I → PortDir} (T : Tensor 𝔽 V dir)
    (hdir : ∀ i : I, dir i = dir ((Equiv.refl I) i)) :
    T.reindex (Equiv.refl I) hdir = T := by
  ext m
  exact Tensor.reindex_apply_of_heq (Equiv.refl I) hdir T m m fun _ ↦ HEq.rfl

/-- Evaluate a rank-`(0, 0)` tensor on `Empty` as a scalar in `𝔽`. -/
def Tensor.evalScalar (T : Tensor 𝔽 V Empty.elim) : 𝔽 :=
  T isEmptyElim

@[simp]
theorem Tensor.evalScalar_apply (T : Tensor 𝔽 V Empty.elim) :
    T.evalScalar = T isEmptyElim := by
  unfold Tensor.evalScalar; rfl

/-- Type-`(0, 0)` tensor representing a scalar `c : 𝔽` (`app-tensor.tex`, Example 27). -/
def scalarTensor (c : 𝔽) : Tensor 𝔽 V (Empty.elim) where
  toFun _ := c
  map_update_add' _ i _ _ := i.elim
  map_update_smul' _ i _ _ := i.elim

@[simp]
theorem scalarTensor_apply (c : 𝔽) (m : ∀ i : Empty, PortArg 𝔽 V (Empty.elim i)) :
    scalarTensor (V := V) c m = c := by
  unfold scalarTensor; rfl

/-- Type-`(1, 0)` tensor representing a vector `v : V` (`Example 27`). -/
def vectorTensor (v : V) : Tensor 𝔽 V (fun _ : Unit ↦ .out) where
  toFun m := (m ()) v
  map_update_add' m _ x y := by simp
  map_update_smul' m _ c x := by simp

@[simp]
theorem vectorTensor_apply (v : V) (m : Unit → PortArg 𝔽 V .out) :
    vectorTensor v m = (m ()) v := by
  unfold vectorTensor; rfl

/-- Type-`(0, 1)` tensor representing a linear functional `f : Module.Dual 𝔽 V` (`Example 27`). -/
def dualTensor (f : Module.Dual 𝔽 V) : Tensor 𝔽 V (fun _ : Unit ↦ .inn) where
  toFun m := f (PortArg.toVec (m ()))
  map_update_add' m _ x y := by simp
  map_update_smul' m _ c x := by simp

@[simp]
theorem dualTensor_apply (f : Module.Dual 𝔽 V) (m : Unit → PortArg 𝔽 V .inn) :
    dualTensor f m = f (PortArg.toVec (m ())) := by
  unfold dualTensor; rfl

/-- Canonical direction signature `[.out, .inn]` of a `(1, 1)`-tensor. -/
abbrev dir11 : Fin 2 → PortDir
  | 0 => .out
  | 1 => .inn

/-- Canonical direction signature `[.inn, .inn]` of a `(0, 2)`-tensor. -/
abbrev dir02 : Fin 2 → PortDir
  | 0 => .inn
  | 1 => .inn

/-- Canonical direction signature `[.out, .inn, .inn]` of a `(1, 2)`-tensor. -/
abbrev dir12 : Fin 3 → PortDir
  | 0 => .out
  | 1 => .inn
  | 2 => .inn

/-- Canonical direction signature `[.out, .out, .inn]` of a `(2, 1)`-tensor. -/
abbrev dir21 : Fin 3 → PortDir
  | 0 => .out
  | 1 => .out
  | 2 => .inn

/-- Type-`(1, 1)` tensor representing a linear endomorphism `A : V →ₗ[𝔽] V` (`Example 27`). -/
def linearMapTensor (A : V →ₗ[𝔽] V) : Tensor 𝔽 V dir11 where
  toFun m := (m 0) (A (PortArg.toVec (m 1)))
  map_update_add' m i x y := by fin_cases i <;> simp
  map_update_smul' m i c x := by fin_cases i <;> simp

@[simp]
theorem linearMapTensor_apply (A : V →ₗ[𝔽] V) (m : ∀ i : Fin 2, PortArg 𝔽 V (dir11 i)) :
    linearMapTensor A m = (m 0) (A (PortArg.toVec (m 1))) := by
  unfold linearMapTensor; rfl

/-- Type-`(0, 2)` tensor representing a bilinear form `B : V →ₗ[𝔽] V →ₗ[𝔽] 𝔽` (`Example 27`).
-/
def bilinearTensor (B : V →ₗ[𝔽] V →ₗ[𝔽] 𝔽) : Tensor 𝔽 V dir02 where
  toFun m := B (PortArg.toVec (m 0)) (PortArg.toVec (m 1))
  map_update_add' m i x y := by fin_cases i <;> simp
  map_update_smul' m i c x := by fin_cases i <;> simp

@[simp]
theorem bilinearTensor_apply (B : V →ₗ[𝔽] V →ₗ[𝔽] 𝔽) (m : ∀ i : Fin 2, PortArg 𝔽 V (dir02 i)) :
    bilinearTensor B m = B (PortArg.toVec (m 0)) (PortArg.toVec (m 1)) := by
  unfold bilinearTensor; rfl

/-- Type-`(1, 2)` tensor representing a bilinear product `M : V →ₗ[𝔽] V →ₗ[𝔽] V`. -/
def bilinearMapTensor (M : V →ₗ[𝔽] V →ₗ[𝔽] V) : Tensor 𝔽 V dir12 where
  toFun m := (m 0) (M (PortArg.toVec (m 1)) (PortArg.toVec (m 2)))
  map_update_add' m i x y := by
    have h01 : (0 : Fin 3) ≠ 1 := Fin.ext_iff.ne.mpr (by decide)
    have h02 : (0 : Fin 3) ≠ 2 := Fin.ext_iff.ne.mpr (by decide)
    have h12 : (1 : Fin 3) ≠ 2 := Fin.ext_iff.ne.mpr (by decide)
    fin_cases i <;> simp [h01, h02, h12, h01.symm, h02.symm, h12.symm]
  map_update_smul' m i c x := by
    have h01 : (0 : Fin 3) ≠ 1 := Fin.ext_iff.ne.mpr (by decide)
    have h02 : (0 : Fin 3) ≠ 2 := Fin.ext_iff.ne.mpr (by decide)
    have h12 : (1 : Fin 3) ≠ 2 := Fin.ext_iff.ne.mpr (by decide)
    fin_cases i <;> simp [h01, h02, h12, h01.symm, h02.symm, h12.symm, smul_eq_mul]

@[simp]
theorem bilinearMapTensor_apply (M : V →ₗ[𝔽] V →ₗ[𝔽] V)
    (m : ∀ i : Fin 3, PortArg 𝔽 V (dir12 i)) :
    bilinearMapTensor M m = (m 0) (M (PortArg.toVec (m 1)) (PortArg.toVec (m 2))) := by
  unfold bilinearMapTensor; rfl

/-- Type-`(2, 1)` tensor representing a comultiplication map `Δ : V →ₗ[𝔽] V ⊗[𝔽] V`. -/
def comulTensor (Δ : V →ₗ[𝔽] V ⊗[𝔽] V) : Tensor 𝔽 V dir21 where
  toFun m :=
    (TensorProduct.lid 𝔽 𝔽) (TensorProduct.map (m 0) (m 1) (Δ (PortArg.toVec (m 2))))
  map_update_add' m i x y := by
    have h01 : (0 : Fin 3) ≠ 1 := Fin.ext_iff.ne.mpr (by decide)
    have h02 : (0 : Fin 3) ≠ 2 := Fin.ext_iff.ne.mpr (by decide)
    have h12 : (1 : Fin 3) ≠ 2 := Fin.ext_iff.ne.mpr (by decide)
    fin_cases i <;> simp [h01, h02, h12, h01.symm, h02.symm, h12.symm,
      TensorProduct.map_add_left, TensorProduct.map_add_right]
  map_update_smul' m i c x := by
    have h01 : (0 : Fin 3) ≠ 1 := Fin.ext_iff.ne.mpr (by decide)
    have h02 : (0 : Fin 3) ≠ 2 := Fin.ext_iff.ne.mpr (by decide)
    have h12 : (1 : Fin 3) ≠ 2 := Fin.ext_iff.ne.mpr (by decide)
    fin_cases i <;> simp [h01, h02, h12, h01.symm, h02.symm, h12.symm,
      TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_eq_mul]

@[simp]
theorem comulTensor_apply (Δ : V →ₗ[𝔽] V ⊗[𝔽] V) (m : ∀ i : Fin 3, PortArg 𝔽 V (dir21 i)) :
    comulTensor Δ m =
      (TensorProduct.lid 𝔽 𝔽) (TensorProduct.map (m 0) (m 1) (Δ (PortArg.toVec (m 2)))) := by
  unfold comulTensor; rfl

/-- **Example 27 (`app-tensor.tex`, line 9)**: the cross product `(v, w) ↦ v × w` on `ℝ³` as a
type-`(1, 2)` tensor. -/
noncomputable def crossProductTensor : Tensor ℝ (Fin 3 → ℝ) dir12 :=
  bilinearMapTensor (crossProduct (R := ℝ))

@[simp]
theorem crossProductTensor_apply (m : ∀ i : Fin 3, PortArg ℝ (Fin 3 → ℝ) (dir12 i)) :
    crossProductTensor m = (m 0) ((PortArg.toVec (m 1)) ⨯₃ (PortArg.toVec (m 2))) := by
  simp [crossProductTensor]

/-- Verification on standard basis vectors: `e₀ × e₁ = e₂` inside `crossProductTensor`. -/
theorem crossProductTensor_basis_check (f : Module.Dual ℝ (Fin 3 → ℝ)) :
    crossProductTensor
        (fun | 0 => f | 1 => ULift.up (Pi.single 0 1) | 2 => ULift.up (Pi.single 1 1)) =
      f (Pi.single 2 1) := by
  simp only [crossProductTensor_apply]
  congr 1; ext i; fin_cases i <;> simp [PortArg.toVec, cross_apply]

end TensorConstructors

/-! ### 2. Tensor Product, $(i, j)$-Contraction, and Einstein Basis Summation -/

section TensorOperations

variable {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/-- Reducible direction signature on a disjoint union `I₁ ⊕ I₂`. -/
abbrev sumDir {I₁ I₂ : Type*} (d₁ : I₁ → PortDir) (d₂ : I₂ → PortDir) : I₁ ⊕ I₂ → PortDir
  | .inl i => d₁ i
  | .inr j => d₂ j

private lemma update_sum_inl {I₁ I₂ : Type*} [DecidableEq I₁] [DecidableEq (I₁ ⊕ I₂)]
    {d₁ : I₁ → PortDir} {d₂ : I₂ → PortDir}
    (m : ∀ k, PortArg 𝔽 V (sumDir d₁ d₂ k)) (i : I₁) (z : PortArg 𝔽 V (d₁ i)) :
    (fun i' ↦ Function.update m (.inl i) z (.inl i')) =
      Function.update (fun i' ↦ m (.inl i')) i z ∧
    (fun j' ↦ Function.update m (.inl i) z (.inr j')) = fun j' ↦ m (.inr j') := by
  refine ⟨funext fun i' ↦ ?_, funext fun _ ↦ Function.update_of_ne (by simp) _ _⟩
  by_cases h : i' = i
  · subst h; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne (fun h' ↦ h (Sum.inl.inj h'))]

private lemma update_sum_inr {I₁ I₂ : Type*} [DecidableEq I₂] [DecidableEq (I₁ ⊕ I₂)]
    {d₁ : I₁ → PortDir} {d₂ : I₂ → PortDir}
    (m : ∀ k, PortArg 𝔽 V (sumDir d₁ d₂ k)) (j : I₂) (z : PortArg 𝔽 V (d₂ j)) :
    (fun i' ↦ Function.update m (.inr j) z (.inl i')) = (fun i' ↦ m (.inl i')) ∧
    (fun j' ↦ Function.update m (.inr j) z (.inr j')) =
      Function.update (fun j' ↦ m (.inr j')) j z := by
  refine ⟨funext fun _ ↦ Function.update_of_ne (by simp) _ _, funext fun j' ↦ ?_⟩
  by_cases h : j' = j
  · subst h; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne (fun h' ↦ h (Sum.inr.inj h'))]

/-- Tensor product of `T₁ : Tensor 𝔽 V dir₁` and `T₂ : Tensor 𝔽 V dir₂` on `I₁ ⊕ I₂`
(`app-tensor.tex`, line 12). -/
def tensorProd {I₁ I₂ : Type*} {dir₁ : I₁ → PortDir} {dir₂ : I₂ → PortDir}
    (T₁ : Tensor 𝔽 V dir₁) (T₂ : Tensor 𝔽 V dir₂) :
    Tensor 𝔽 V (sumDir dir₁ dir₂) where
  toFun m := T₁ (fun i ↦ m (.inl i)) * T₂ (fun j ↦ m (.inr j))
  map_update_add' m k x y := by
    let _ : DecidableEq I₁ := Classical.decEq I₁
    let _ : DecidableEq I₂ := Classical.decEq I₂
    cases k with
    | inl i =>
      rw [(update_sum_inl m i _).1, (update_sum_inl m i _).2, (update_sum_inl m i x).1,
        (update_sum_inl m i x).2, (update_sum_inl m i y).1, (update_sum_inl m i y).2,
        T₁.map_update_add, add_mul]
    | inr j =>
      rw [(update_sum_inr m j _).1, (update_sum_inr m j _).2, (update_sum_inr m j x).1,
        (update_sum_inr m j x).2, (update_sum_inr m j y).1, (update_sum_inr m j y).2,
        T₂.map_update_add, mul_add]
  map_update_smul' m k c x := by
    let _ : DecidableEq I₁ := Classical.decEq I₁
    let _ : DecidableEq I₂ := Classical.decEq I₂
    cases k with
    | inl i =>
      rw [(update_sum_inl m i _).1, (update_sum_inl m i _).2, (update_sum_inl m i x).1,
        (update_sum_inl m i x).2, T₁.map_update_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    | inr j =>
      rw [(update_sum_inr m j _).1, (update_sum_inr m j _).2, (update_sum_inr m j x).1,
        (update_sum_inr m j x).2, T₂.map_update_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]

@[simp]
theorem tensorProd_apply {I₁ I₂ : Type*} {dir₁ : I₁ → PortDir} {dir₂ : I₂ → PortDir}
    (T₁ : Tensor 𝔽 V dir₁) (T₂ : Tensor 𝔽 V dir₂)
    (m : ∀ k : I₁ ⊕ I₂, PortArg 𝔽 V (sumDir dir₁ dir₂ k)) :
    (tensorProd T₁ T₂) m = T₁ (fun i ↦ m (.inl i)) * T₂ (fun j ↦ m (.inr j)) := by
  unfold tensorProd; rfl

private lemma tensorPi_split {C : Type*} [Fintype C] [DecidableEq C] {P : C → Type*}
    {dir : ∀ c, P c → PortDir} (T : ∀ c, Tensor 𝔽 V (dir c))
    (m : ∀ x : Σ c, P c, PortArg 𝔽 V (dir x.1 x.2)) (c₀ : C) (p₀ : P c₀)
    (z : PortArg 𝔽 V (dir c₀ p₀)) [DecidableEq (Σ c, P c)] [DecidableEq (P c₀)] :
    (∏ c : C, T c (fun p ↦ Function.update m ⟨c₀, p₀⟩ z ⟨c, p⟩)) =
      T c₀ (Function.update (fun p ↦ m ⟨c₀, p⟩) p₀ z) *
        ∏ c ∈ Finset.univ.erase c₀, T c (fun p ↦ m ⟨c, p⟩) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀)]
  congr 1
  · congr 1; ext p; by_cases hp : p = p₀
    · subst hp; simp
    · have hne : (⟨c₀, p⟩ : Σ c, P c) ≠ ⟨c₀, p₀⟩ := fun h ↦ hp (by cases h; rfl)
      simp [Function.update_of_ne hp, Function.update_of_ne hne]
  · refine Finset.prod_congr rfl fun c hc ↦ ?_
    have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
    congr 1; ext p
    exact Function.update_of_ne (fun h ↦ hne (congrArg Sigma.fst h)) _ _

/-- Tensor product of an arbitrary finite family `T : (c : C) → Tensor 𝔽 V (dir c)` on
`Σ c, P c`. -/
def tensorPi {C : Type*} [Fintype C] [DecidableEq C] {P : C → Type*}
    {dir : ∀ c, P c → PortDir} (T : ∀ c, Tensor 𝔽 V (dir c)) :
    Tensor 𝔽 V (fun x : Σ c, P c ↦ dir x.1 x.2) where
  toFun m := ∏ c : C, T c (fun p ↦ m ⟨c, p⟩)
  map_update_add' m x a b := by
    classical
    rcases x with ⟨c₀, p₀⟩
    rw [tensorPi_split T m c₀ p₀ (a + b), tensorPi_split T m c₀ p₀ a,
      tensorPi_split T m c₀ p₀ b, (T c₀).map_update_add, add_mul]
  map_update_smul' m x r a := by
    classical
    rcases x with ⟨c₀, p₀⟩
    rw [tensorPi_split T m c₀ p₀ (r • a), tensorPi_split T m c₀ p₀ a,
      (T c₀).map_update_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

@[simp]
theorem tensorPi_apply {C : Type*} [Fintype C] [DecidableEq C] {P : C → Type*}
    {dir : ∀ c, P c → PortDir} (T : ∀ c, Tensor 𝔽 V (dir c))
    (m : ∀ x : Σ c, P c, PortArg 𝔽 V (dir x.1 x.2)) :
    tensorPi T m = ∏ c : C, T c (fun p ↦ m ⟨c, p⟩) := by
  unfold tensorPi; rfl

/-- Splice a covector `φ` at `i₀` and a vector `v` at `j₀` into an assignment `m_rest` on the
remaining ports `{k // k ≠ i₀ ∧ k ≠ j₀}`. -/
def insertPair {I : Type*} [DecidableEq I] {dir : I → PortDir} {i₀ j₀ : I}
    (hi₀ : dir i₀ = .out) (hj₀ : dir j₀ = .inn)
    (m_rest : ∀ k : {k : I // k ≠ i₀ ∧ k ≠ j₀}, PortArg 𝔽 V (dir k.1))
    (φ : Module.Dual 𝔽 V) (v : V) (k : I) : PortArg 𝔽 V (dir k) :=
  if hki : k = i₀ then PortArg.castLinear ((congrArg dir hki).trans hi₀).symm φ
  else if hkj : k = j₀ then
    PortArg.castLinear ((congrArg dir hkj).trans hj₀).symm (ULift.up.{u} v)
  else m_rest ⟨k, hki, hkj⟩

@[simp]
lemma insertPair_left {I : Type*} [DecidableEq I] {dir : I → PortDir} {i₀ j₀ : I}
    (hi₀ : dir i₀ = .out) (hj₀ : dir j₀ = .inn)
    (m_rest : ∀ k : {k : I // k ≠ i₀ ∧ k ≠ j₀}, PortArg 𝔽 V (dir k.1))
    (φ : Module.Dual 𝔽 V) (v : V) :
    insertPair hi₀ hj₀ m_rest φ v i₀ = PortArg.castLinear hi₀.symm φ := by
  simp [insertPair]

@[simp]
lemma insertPair_right {I : Type*} [DecidableEq I] {dir : I → PortDir} {i₀ j₀ : I}
    (hne : i₀ ≠ j₀) (hi₀ : dir i₀ = .out) (hj₀ : dir j₀ = .inn)
    (m_rest : ∀ k : {k : I // k ≠ i₀ ∧ k ≠ j₀}, PortArg 𝔽 V (dir k.1))
    (φ : Module.Dual 𝔽 V) (v : V) :
    insertPair hi₀ hj₀ m_rest φ v j₀ = PortArg.castLinear hj₀.symm (ULift.up.{u} v) := by
  simp [insertPair, hne.symm]

@[simp]
lemma insertPair_rest {I : Type*} [DecidableEq I] {dir : I → PortDir} {i₀ j₀ : I}
    (hi₀ : dir i₀ = .out) (hj₀ : dir j₀ = .inn)
    (m_rest : ∀ k : {k : I // k ≠ i₀ ∧ k ≠ j₀}, PortArg 𝔽 V (dir k.1))
    (φ : Module.Dual 𝔽 V) (v : V) (k : {k : I // k ≠ i₀ ∧ k ≠ j₀}) :
    insertPair hi₀ hj₀ m_rest φ v k.1 = m_rest k := by
  simp [insertPair, k.2.1, k.2.2]

@[simp]
lemma insertPair_of_ne {I : Type*} [DecidableEq I] {dir : I → PortDir} {i₀ j₀ : I}
    (hi₀ : dir i₀ = .out) (hj₀ : dir j₀ = .inn)
    (m_rest : ∀ k : {k : I // k ≠ i₀ ∧ k ≠ j₀}, PortArg 𝔽 V (dir k.1))
    (φ : Module.Dual 𝔽 V) (v : V) {k : I} (hk1 : k ≠ i₀) (hk2 : k ≠ j₀) :
    insertPair hi₀ hj₀ m_rest φ v k = m_rest ⟨k, hk1, hk2⟩ := by
  simp [insertPair, hk1, hk2]

private lemma insertPair_update_left {I : Type*} [DecidableEq I] {dir : I → PortDir} {i₀ j₀ : I}
    (hi₀ : dir i₀ = .out) (hj₀ : dir j₀ = .inn)
    (m_rest : ∀ k : {k : I // k ≠ i₀ ∧ k ≠ j₀}, PortArg 𝔽 V (dir k.1))
    (φ φ' : Module.Dual 𝔽 V) (v : V) :
    insertPair hi₀ hj₀ m_rest φ' v =
      Function.update (insertPair hi₀ hj₀ m_rest φ v) i₀ (PortArg.castLinear hi₀.symm φ') := by
  ext k; by_cases hki : k = i₀
  · subst hki; simp
  · by_cases hkj : k = j₀
    · subst hkj; simp [insertPair, hki]
    · simp [insertPair, hki, hkj]

private lemma insertPair_update_right {I : Type*} [DecidableEq I] {dir : I → PortDir} {i₀ j₀ : I}
    (hne : i₀ ≠ j₀) (hi₀ : dir i₀ = .out) (hj₀ : dir j₀ = .inn)
    (m_rest : ∀ k : {k : I // k ≠ i₀ ∧ k ≠ j₀}, PortArg 𝔽 V (dir k.1))
    (φ : Module.Dual 𝔽 V) (v v' : V) :
    insertPair hi₀ hj₀ m_rest φ v' =
      Function.update (insertPair hi₀ hj₀ m_rest φ v) j₀
        (PortArg.castLinear hj₀.symm (ULift.up.{u} v')) := by
  ext k; by_cases hkj : k = j₀
  · subst hkj; simp [hne]
  · by_cases hki : k = i₀
    · subst hki; simp [hne]
    · simp [insertPair, hki, hkj]

private lemma insertPair_update_rest {I : Type*} [DecidableEq I] {dir : I → PortDir} {i₀ j₀ : I}
    (hi₀ : dir i₀ = .out) (hj₀ : dir j₀ = .inn)
    (m_rest : ∀ k : {k : I // k ≠ i₀ ∧ k ≠ j₀}, PortArg 𝔽 V (dir k.1))
    [DecidableEq {k : I // k ≠ i₀ ∧ k ≠ j₀}]
    (k₀ : {k : I // k ≠ i₀ ∧ k ≠ j₀}) (z : PortArg 𝔽 V (dir k₀.1))
    (φ : Module.Dual 𝔽 V) (v : V) :
    insertPair hi₀ hj₀ (Function.update m_rest k₀ z) φ v =
      Function.update (insertPair hi₀ hj₀ m_rest φ v) k₀.1 z := by
  ext k; by_cases hk : k = k₀.1
  · subst hk; simp
  · by_cases hki : k = i₀
    · subst hki; simp [insertPair, hk]
    · by_cases hkj : k = j₀
      · subst hkj; simp [insertPair, hki, hk]
      · have hne : (⟨k, hki, hkj⟩ : {k : I // k ≠ i₀ ∧ k ≠ j₀}) ≠ k₀ :=
          fun h ↦ hk (congrArg Subtype.val h)
        simp [insertPair, hki, hkj, hk, hne]

section Contraction

variable [FiniteDimensional 𝔽 V]

private def contractBilin {I : Type*} [DecidableEq I] {dir : I → PortDir}
    (T : Tensor 𝔽 V dir) {i₀ j₀ : I} (hne : i₀ ≠ j₀)
    (hi₀ : dir i₀ = .out) (hj₀ : dir j₀ = .inn)
    (m_rest : ∀ k : {k : I // k ≠ i₀ ∧ k ≠ j₀}, PortArg 𝔽 V (dir k.1)) :
    Module.Dual 𝔽 V →ₗ[𝔽] V →ₗ[𝔽] 𝔽 where
  toFun φ :=
    { toFun := fun v ↦ T (insertPair hi₀ hj₀ m_rest φ v)
      map_add' := fun v₁ v₂ ↦ by
        have hup : ULift.up.{u} (v₁ + v₂) = ULift.up.{u} v₁ + ULift.up.{u} v₂ := rfl
        rw [insertPair_update_right hne hi₀ hj₀ m_rest φ 0 (v₁ + v₂), hup, map_add,
          T.map_update_add, ← insertPair_update_right hne hi₀ hj₀ m_rest φ 0 v₁,
          ← insertPair_update_right hne hi₀ hj₀ m_rest φ 0 v₂]
      map_smul' := fun c v ↦ by
        have hup : ULift.up.{u} (c • v) = c • ULift.up.{u} v := rfl
        rw [insertPair_update_right hne hi₀ hj₀ m_rest φ 0 (c • v), hup, map_smul,
          T.map_update_smul, ← insertPair_update_right hne hi₀ hj₀ m_rest φ 0 v] }
  map_add' φ₁ φ₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [insertPair_update_left hi₀ hj₀ m_rest 0 (φ₁ + φ₂) v, map_add, T.map_update_add,
      ← insertPair_update_left hi₀ hj₀ m_rest 0 φ₁ v,
      ← insertPair_update_left hi₀ hj₀ m_rest 0 φ₂ v]
  map_smul' c φ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    have hsm : (PortArg.castLinear hi₀.symm : Module.Dual 𝔽 V →ₗ[𝔽] PortArg 𝔽 V (dir i₀))
        (c • φ) = c • PortArg.castLinear hi₀.symm φ := map_smul _ c φ
    rw [insertPair_update_left hi₀ hj₀ m_rest 0 (c • φ) v, hsm, T.map_update_smul,
      ← insertPair_update_left hi₀ hj₀ m_rest 0 φ v, smul_eq_mul, RingHom.id_apply]

/-- The linear endomorphism of `V` whose trace gives the `(i₀, j₀)`-contraction of `T` at
`m_rest`. -/
noncomputable def contractEndo {I : Type*} [DecidableEq I] {dir : I → PortDir}
    (T : Tensor 𝔽 V dir) (i₀ j₀ : I) (hne : i₀ ≠ j₀)
    (hi₀ : dir i₀ = .out) (hj₀ : dir j₀ = .inn)
    (m_rest : ∀ k : {k : I // k ≠ i₀ ∧ k ≠ j₀}, PortArg 𝔽 V (dir k.1)) :
    V →ₗ[𝔽] V :=
  (Module.evalEquiv 𝔽 V).symm.toLinearMap ∘ₗ (contractBilin T hne hi₀ hj₀ m_rest).flip

@[simp]
lemma evalEquiv_contractEndo {I : Type*} [DecidableEq I] {dir : I → PortDir}
    (T : Tensor 𝔽 V dir) (i₀ j₀ : I) (hne : i₀ ≠ j₀)
    (hi₀ : dir i₀ = .out) (hj₀ : dir j₀ = .inn)
    (m_rest : ∀ k : {k : I // k ≠ i₀ ∧ k ≠ j₀}, PortArg 𝔽 V (dir k.1))
    (v : V) (φ : Module.Dual 𝔽 V) :
    φ (contractEndo T i₀ j₀ hne hi₀ hj₀ m_rest v) = T (insertPair hi₀ hj₀ m_rest φ v) := by
  change (Module.evalEquiv 𝔽 V (contractEndo T i₀ j₀ hne hi₀ hj₀ m_rest v)) φ = _
  dsimp [contractEndo]
  simp [contractBilin]

/-- Coordinate-free `(i₀, j₀)`-contraction of a tensor `T : Tensor 𝔽 V dir` along an `.out` port
`i₀` and an `.inn` port `j₀` (`i₀ ≠ j₀`), defined as the trace of `contractEndo`
(`app-tensor.tex`, line 12). -/
noncomputable def contractPair {I : Type*} [DecidableEq I] {dir : I → PortDir}
    (T : Tensor 𝔽 V dir) (i₀ j₀ : I) (hne : i₀ ≠ j₀)
    (hi₀ : dir i₀ = .out) (hj₀ : dir j₀ = .inn) :
    Tensor 𝔽 V (fun k : {k : I // k ≠ i₀ ∧ k ≠ j₀} ↦ dir k.1) where
  toFun m_rest := LinearMap.trace 𝔽 V (contractEndo T i₀ j₀ hne hi₀ hj₀ m_rest)
  map_update_add' m k x y := by
    have hlin : contractEndo T i₀ j₀ hne hi₀ hj₀ (Function.update m k (x + y)) =
        contractEndo T i₀ j₀ hne hi₀ hj₀ (Function.update m k x) +
          contractEndo T i₀ j₀ hne hi₀ hj₀ (Function.update m k y) := by
      ext v; apply (Module.evalEquiv 𝔽 V).injective; ext φ
      simp only [LinearMap.add_apply, Module.evalEquiv_apply, Module.Dual.eval_apply,
        map_add, evalEquiv_contractEndo]
      rw [insertPair_update_rest hi₀ hj₀ m k (x + y) φ v, T.map_update_add,
        ← insertPair_update_rest hi₀ hj₀ m k x φ v,
        ← insertPair_update_rest hi₀ hj₀ m k y φ v]
    rw [hlin, map_add]
  map_update_smul' m k c x := by
    have hlin : contractEndo T i₀ j₀ hne hi₀ hj₀ (Function.update m k (c • x)) =
        c • contractEndo T i₀ j₀ hne hi₀ hj₀ (Function.update m k x) := by
      ext v; apply (Module.evalEquiv 𝔽 V).injective; ext φ
      simp only [LinearMap.smul_apply, Module.evalEquiv_apply, Module.Dual.eval_apply,
        map_smul, evalEquiv_contractEndo, smul_eq_mul]
      rw [insertPair_update_rest hi₀ hj₀ m k (c • x) φ v, T.map_update_smul,
        ← insertPair_update_rest hi₀ hj₀ m k x φ v, smul_eq_mul, RingHom.id_apply]
    rw [hlin, map_smul, RingHom.id_apply]

@[simp]
theorem contractPair_apply {I : Type*} [DecidableEq I] {dir : I → PortDir}
    (T : Tensor 𝔽 V dir) (i₀ j₀ : I) (hne : i₀ ≠ j₀)
    (hi₀ : dir i₀ = .out) (hj₀ : dir j₀ = .inn)
    (m_rest : ∀ k : {k : I // k ≠ i₀ ∧ k ≠ j₀}, PortArg 𝔽 V (dir k.1)) :
    contractPair T i₀ j₀ hne hi₀ hj₀ m_rest =
      LinearMap.trace 𝔽 V (contractEndo T i₀ j₀ hne hi₀ hj₀ m_rest) := by
  unfold contractPair; rfl

/-- **Einstein summation basis theorem**: for any finite basis `b : Module.Basis ι 𝔽 V`, the
coordinate-free `(i₀, j₀)`-contraction `contractPair` equals the basis sum over dual/primal
basis vectors (`app-tensor.tex`, Footnote 25). -/
theorem contractPair_eq_sum_basis {I ι : Type*} [DecidableEq I] [Fintype ι] [DecidableEq ι]
    {dir : I → PortDir} (T : Tensor 𝔽 V dir) (i₀ j₀ : I) (hne : i₀ ≠ j₀)
    (hi₀ : dir i₀ = .out) (hj₀ : dir j₀ = .inn)
    (m_rest : ∀ k : {k : I // k ≠ i₀ ∧ k ≠ j₀}, PortArg 𝔽 V (dir k.1))
    (b : Module.Basis ι 𝔽 V) :
    contractPair T i₀ j₀ hne hi₀ hj₀ m_rest =
      ∑ x : ι, T (insertPair hi₀ hj₀ m_rest (b.dualBasis x) (b x)) := by
  rw [contractPair_apply, LinearMap.trace_eq_matrix_trace 𝔽 b, Matrix.trace]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← Module.Basis.dualBasis_apply,
    evalEquiv_contractEndo]

/-- Figure `fig:tensor-networks-linalg`: $(1, 1)$-contraction of `linearMapTensor A` equals
`LinearMap.trace 𝔽 V A` (`app-tensor.tex`, lines 12–13). -/
theorem contractPair_linearMapTensor (A : V →ₗ[𝔽] V)
    (m : ∀ k : {k : Fin 2 // k ≠ 0 ∧ k ≠ 1}, PortArg 𝔽 V (dir11 k.1)) :
    contractPair (linearMapTensor A) 0 1 (by decide) rfl rfl m = LinearMap.trace 𝔽 V A := by
  rw [contractPair_apply]; congr 1; ext v; apply (Module.evalEquiv 𝔽 V).injective; ext φ
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, evalEquiv_contractEndo,
    linearMapTensor_apply, insertPair_left, insertPair_right (by omega : (0 : Fin 2) ≠ 1)]
  rw [PortArg.castLinear_self, PortArg.castLinear_self]
  rfl

/-- $(1, 1)$-contraction of the identity map equals `Module.finrank 𝔽 V` in `𝔽`. -/
theorem contractPair_linearMapTensor_id
    (m : ∀ k : {k : Fin 2 // k ≠ 0 ∧ k ≠ 1}, PortArg 𝔽 V (dir11 k.1)) :
    contractPair (linearMapTensor (LinearMap.id : V →ₗ[𝔽] V)) 0 1 (by decide) rfl rfl m =
      (Module.finrank 𝔽 V : 𝔽) := by
  rw [contractPair_linearMapTensor, LinearMap.trace_id]

/-- Cyclic trace symmetry `Tr(A ∘ B) = Tr(B ∘ A)` via tensor contraction. -/
theorem contractPair_linearMapTensor_comp_comm (A B : V →ₗ[𝔽] V)
    (m : ∀ k : {k : Fin 2 // k ≠ 0 ∧ k ≠ 1}, PortArg 𝔽 V (dir11 k.1)) :
    contractPair (linearMapTensor (A ∘ₗ B)) 0 1 (by decide) rfl rfl m =
      contractPair (linearMapTensor (B ∘ₗ A)) 0 1 (by decide) rfl rfl m := by
  simp only [contractPair_linearMapTensor]; exact LinearMap.trace_mul_comm 𝔽 A B

/-- Cyclic trace symmetry `Tr(A ∘ B ∘ C) = Tr(C ∘ A ∘ B)` via tensor contraction. -/
theorem contractPair_linearMapTensor_comp_cycle (A B C : V →ₗ[𝔽] V)
    (m : ∀ k : {k : Fin 2 // k ≠ 0 ∧ k ≠ 1}, PortArg 𝔽 V (dir11 k.1)) :
    contractPair (linearMapTensor (A ∘ₗ B ∘ₗ C)) 0 1 (by decide) rfl rfl m =
      contractPair (linearMapTensor (C ∘ₗ A ∘ₗ B)) 0 1 (by decide) rfl rfl m := by
  simp only [contractPair_linearMapTensor]; exact LinearMap.trace_mul_cycle 𝔽 A B C

/-- Figure `fig:tensor-networks-linalg`: contracting `dualTensor f` with `vectorTensor v`
yields `f v`. -/
theorem contractPair_dualTensor_vectorTensor (f : Module.Dual 𝔽 V) (v : V)
    (m : ∀ k : {k : Unit ⊕ Unit // k ≠ .inr () ∧ k ≠ .inl ()},
      PortArg 𝔽 V (sumDir (fun _ ↦ .inn) (fun _ ↦ .out) k.1)) :
    contractPair (tensorProd (dualTensor f) (vectorTensor v)) (.inr ()) (.inl ())
      (by simp) rfl rfl m = f v := by
  rw [contractPair_apply]
  have hendo : contractEndo (tensorProd (dualTensor f) (vectorTensor v)) (.inr ()) (.inl ())
      (by simp) rfl rfl m = f.smulRight v := by
    ext x; apply (Module.evalEquiv 𝔽 V).injective; ext φ
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, LinearMap.smulRight_apply,
      map_smul, evalEquiv_contractEndo, tensorProd_apply, dualTensor_apply, vectorTensor_apply,
      insertPair_left, insertPair_right (by simp : (Sum.inr () : Unit ⊕ Unit) ≠ .inl ())]
    rw [PortArg.castLinear_self, PortArg.castLinear_self]
    rfl
  rw [hendo, LinearMap.trace_smulRight]

/-- Figure `fig:tensor-networks-linalg`: contracting `linearMapTensor A` with `vectorTensor v`
yields `vectorTensor (A v)`. -/
theorem contractPair_linearMapTensor_vectorTensor (A : V →ₗ[𝔽] V) (v : V) (φ : Module.Dual 𝔽 V)
    (m : ∀ k : {k : Fin 2 ⊕ Unit // k ≠ .inr () ∧ k ≠ .inl 1},
      PortArg 𝔽 V (sumDir dir11 (fun _ ↦ .out) k.1))
    (hm : m ⟨.inl 0, by simp, by simp⟩ = φ) :
    contractPair (tensorProd (linearMapTensor A) (vectorTensor v)) (.inr ()) (.inl 1)
      (by simp) rfl rfl m = φ (A v) := by
  rw [contractPair_apply]
  have hendo : contractEndo (tensorProd (linearMapTensor A) (vectorTensor v)) (.inr ()) (.inl 1)
      (by simp) rfl rfl m = (φ ∘ₗ A).smulRight v := by
    ext x; apply (Module.evalEquiv 𝔽 V).injective; ext ψ
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, LinearMap.smulRight_apply,
      LinearMap.comp_apply, map_smul, evalEquiv_contractEndo, tensorProd_apply,
      linearMapTensor_apply, vectorTensor_apply, insertPair_left,
      insertPair_right (by simp : (Sum.inr () : Fin 2 ⊕ Unit) ≠ .inl 1),
      insertPair_of_ne _ _ m ψ x (by simp : (Sum.inl 0 : Fin 2 ⊕ Unit) ≠ .inr ()) (by simp)]
    rw [PortArg.castLinear_self, PortArg.castLinear_self, hm]
    simp [PortArg.toVec, mul_comm]
  rw [hendo, LinearMap.trace_smulRight, LinearMap.comp_apply]

/-- Figure `fig:tensor-networks-linalg`: contracting `linearMapTensor B` with `linearMapTensor A`
yields `linearMapTensor (A ∘ₗ B)`. -/
theorem contractPair_linearMapTensor_comp (A B : V →ₗ[𝔽] V) (φ : Module.Dual 𝔽 V) (x : V)
    (m : ∀ k : {k : Fin 2 ⊕ Fin 2 // k ≠ .inl 0 ∧ k ≠ .inr 1},
      PortArg 𝔽 V (sumDir dir11 dir11 k.1))
    (hm0 : m ⟨.inr 0, by simp, by simp⟩ = φ)
    (hm1 : m ⟨.inl 1, by simp, by simp⟩ = ULift.up.{u} x) :
    contractPair (tensorProd (linearMapTensor B) (linearMapTensor A)) (.inl 0) (.inr 1)
      (by simp) rfl rfl m = φ (A (B x)) := by
  rw [contractPair_apply]
  have hendo : contractEndo (tensorProd (linearMapTensor B) (linearMapTensor A)) (.inl 0)
      (.inr 1) (by simp) rfl rfl m = (φ ∘ₗ A).smulRight (B x) := by
    ext y; apply (Module.evalEquiv 𝔽 V).injective; ext ψ
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, LinearMap.smulRight_apply,
      LinearMap.comp_apply, map_smul, evalEquiv_contractEndo, tensorProd_apply,
      linearMapTensor_apply, insertPair_left,
      insertPair_right (by simp : (Sum.inl 0 : Fin 2 ⊕ Fin 2) ≠ .inr 1),
      insertPair_of_ne _ _ m ψ y (by simp : (Sum.inl 1 : Fin 2 ⊕ Fin 2) ≠ .inl 0) (by simp),
      insertPair_of_ne _ _ m ψ y (by simp : (Sum.inr 0 : Fin 2 ⊕ Fin 2) ≠ .inl 0) (by simp)]
    rw [PortArg.castLinear_self, PortArg.castLinear_self, hm0, hm1]
    simp [PortArg.toVec, mul_comm]
  rw [hendo, LinearMap.trace_smulRight, LinearMap.comp_apply]

/-- Contraction order independence: contracting two disjoint `(out, inn)` pairs in either order
produces the same scalar at corresponding port assignments. -/
theorem contractPair_comm {I : Type*} [DecidableEq I] {dir : I → PortDir} (T : Tensor 𝔽 V dir)
    {i₁ j₁ i₂ j₂ : I} (h₁₂ : i₁ ≠ j₁) (h₃₄ : i₂ ≠ j₂)
    (hi₁₂ : i₁ ≠ i₂) (hi₁j₂ : i₁ ≠ j₂) (hj₁i₂ : j₁ ≠ i₂) (hj₁j₂ : j₁ ≠ j₂)
    (hi₁ : dir i₁ = .out) (hj₁ : dir j₁ = .inn)
    (hi₂ : dir i₂ = .out) (hj₂ : dir j₂ = .inn)
    (m : ∀ k : {k : I // k ≠ i₁ ∧ k ≠ j₁ ∧ k ≠ i₂ ∧ k ≠ j₂}, PortArg 𝔽 V (dir k.1)) :
    contractPair (contractPair T i₁ j₁ h₁₂ hi₁ hj₁)
      ⟨i₂, hi₁₂.symm, hj₁i₂.symm⟩ ⟨j₂, hi₁j₂.symm, hj₁j₂.symm⟩
      (by intro h; exact h₃₄ (congrArg Subtype.val h)) hi₂ hj₂
      (fun k ↦ m ⟨k.1.1, k.1.2.1, k.1.2.2, fun h ↦ k.2.1 (Subtype.ext h),
        fun h ↦ k.2.2 (Subtype.ext h)⟩) =
    contractPair (contractPair T i₂ j₂ h₃₄ hi₂ hj₂)
      ⟨i₁, hi₁₂, hi₁j₂⟩ ⟨j₁, hj₁i₂, hj₁j₂⟩
      (by intro h; exact h₁₂ (congrArg Subtype.val h)) hi₁ hj₁
      (fun k ↦ m ⟨k.1.1, fun h ↦ k.2.1 (Subtype.ext h), fun h ↦ k.2.2 (Subtype.ext h),
        k.1.2.1, k.1.2.2⟩) := by
  let b := Module.Free.chooseBasis 𝔽 V
  erw [contractPair_eq_sum_basis (b := b), contractPair_eq_sum_basis (b := b)]
  simp_rw [contractPair_eq_sum_basis (b := b)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1; ext k
  by_cases hk1 : k = i₁
  · subst hk1; simp [insertPair, hi₁₂, hi₁j₂]
  · by_cases hk2 : k = j₁
    · subst hk2; simp [insertPair, h₁₂.symm, hj₁i₂, hj₁j₂]
    · by_cases hk3 : k = i₂
      · subst hk3; simp [insertPair, hk1, hk2]
      · by_cases hk4 : k = j₂
        · subst hk4; simp [insertPair, hk1, hk2, h₃₄.symm]
        · simp [insertPair, hk1, hk2, hk3, hk4]

end Contraction

end TensorOperations

/-! ### 3. Iterated Wire Contraction -/

section WireContraction

variable {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/-- Direction signature extending `dirI` with `n` paired `.out`/`.inn` wire ports. -/
abbrev pairedDir {I : Type*} (dirI : I → PortDir) (n : ℕ) : I ⊕ (Fin n ⊕ Fin n) → PortDir
  | .inl i => dirI i
  | .inr (.inl _) => .out
  | .inr (.inr _) => .inn

private def zeroPairEquiv (I : Type*) : I ≃ I ⊕ (Fin 0 ⊕ Fin 0) where
  toFun := .inl
  invFun | .inl i => i | .inr (.inl k) => k.elim0 | .inr (.inr k) => k.elim0
  left_inv _ := rfl
  right_inv | .inl _ => rfl | .inr (.inl k) => k.elim0 | .inr (.inr k) => k.elim0

private def dropLastPairEquiv (I : Type*) (n : ℕ) :
    I ⊕ (Fin n ⊕ Fin n) ≃
      {k : I ⊕ (Fin (n + 1) ⊕ Fin (n + 1)) //
        k ≠ .inr (.inl (Fin.last n)) ∧ k ≠ .inr (.inr (Fin.last n))} where
  toFun
    | .inl i => ⟨.inl i, by simp, by simp⟩
    | .inr (.inl k) => ⟨.inr (.inl k.castSucc),
        fun h ↦ (Fin.castSucc_lt_last k).ne (Sum.inl.inj (Sum.inr.inj h)), by simp⟩
    | .inr (.inr k) => ⟨.inr (.inr k.castSucc), by simp,
        fun h ↦ (Fin.castSucc_lt_last k).ne (Sum.inr.inj (Sum.inr.inj h))⟩
  invFun
    | ⟨.inl i, _⟩ => .inl i
    | ⟨.inr (.inl k), h1, _⟩ => .inr (.inl (Fin.castPred k (fun h ↦ h1 (by rw [h]))))
    | ⟨.inr (.inr k), _, h2⟩ => .inr (.inr (Fin.castPred k (fun h ↦ h2 (by rw [h]))))
  left_inv x := by rcases x with i | (k | k) <;> simp
  right_inv x := by rcases x with ⟨i | (k | k), h1, h2⟩ <;> simp [Fin.castSucc_castPred]

/-- Splice open-port assignments `m`, dual vectors `φ`, and vectors `ψ` into `pairedDir dirI n`.
-/
def splicePairs {I : Type*} {dirI : I → PortDir} {n : ℕ}
    (m : ∀ i : I, PortArg 𝔽 V (dirI i))
    (φ : Fin n → Module.Dual 𝔽 V) (ψ : Fin n → V) :
    ∀ k : I ⊕ (Fin n ⊕ Fin n), PortArg 𝔽 V (pairedDir dirI n k)
  | .inl i => m i
  | .inr (.inl k) => φ k
  | .inr (.inr k) => ULift.up.{u} (ψ k)

@[simp]
lemma splicePairs_inl {I : Type*} {dirI : I → PortDir} {n : ℕ}
    (m : ∀ i : I, PortArg 𝔽 V (dirI i)) (φ : Fin n → Module.Dual 𝔽 V) (ψ : Fin n → V) (i : I) :
    splicePairs m φ ψ (.inl i) = m i := by
  unfold splicePairs; rfl

@[simp]
lemma splicePairs_out {I : Type*} {dirI : I → PortDir} {n : ℕ}
    (m : ∀ i : I, PortArg 𝔽 V (dirI i)) (φ : Fin n → Module.Dual 𝔽 V) (ψ : Fin n → V)
    (k : Fin n) :
    splicePairs m φ ψ (.inr (.inl k)) = φ k := by
  unfold splicePairs; rfl

@[simp]
lemma splicePairs_inn {I : Type*} {dirI : I → PortDir} {n : ℕ}
    (m : ∀ i : I, PortArg 𝔽 V (dirI i)) (φ : Fin n → Module.Dual 𝔽 V) (ψ : Fin n → V)
    (k : Fin n) :
    splicePairs m φ ψ (.inr (.inr k)) = ULift.up.{u} (ψ k) := by
  unfold splicePairs; rfl

/-- Iteratively contract all `n` `(out, inn)` pairs of a tensor on `I ⊕ (Fin n ⊕ Fin n)` via
`contractPair`. -/
noncomputable def contractFinPairs [FiniteDimensional 𝔽 V] {I : Type*} [DecidableEq I]
    {dirI : I → PortDir} :
    ∀ (n : ℕ), Tensor 𝔽 V (pairedDir dirI n) → Tensor 𝔽 V dirI
  | 0, T => T.reindex (zeroPairEquiv I) (fun _ ↦ rfl)
  | n + 1, T =>
    let T1 := contractPair T (.inr (.inl (Fin.last n))) (.inr (.inr (Fin.last n)))
      (by simp) rfl rfl
    contractFinPairs n (T1.reindex (dropLastPairEquiv I n) (fun x ↦ by
      rcases x with i | (k | k) <;> rfl))

private lemma contractFinPairs_zero [FiniteDimensional 𝔽 V] {I : Type*} [DecidableEq I]
    {dirI : I → PortDir} (T : Tensor 𝔽 V (pairedDir dirI 0)) :
    contractFinPairs 0 T = T.reindex (zeroPairEquiv I) (fun _ ↦ rfl) :=
  rfl

private lemma contractFinPairs_succ [FiniteDimensional 𝔽 V] {I : Type*} [DecidableEq I]
    {dirI : I → PortDir} (n : ℕ) (T : Tensor 𝔽 V (pairedDir dirI (n + 1))) :
    contractFinPairs (n + 1) T =
      contractFinPairs n
        ((contractPair T (.inr (.inl (Fin.last n))) (.inr (.inr (Fin.last n)))
          (by simp) rfl rfl).reindex (dropLastPairEquiv I n)
          (fun x ↦ by rcases x with i | (k | k) <;> rfl)) :=
  rfl

/-- Basis expansion of `contractFinPairs` over any finite basis `b`. -/
theorem contractFinPairs_eq_sum_basis [FiniteDimensional 𝔽 V] {I ι : Type*} [DecidableEq I]
    [Fintype ι] [DecidableEq ι] {dirI : I → PortDir} (b : Module.Basis ι 𝔽 V) :
    ∀ (n : ℕ) (T : Tensor 𝔽 V (pairedDir dirI n)) (m : ∀ i : I, PortArg 𝔽 V (dirI i)),
      contractFinPairs n T m =
        ∑ f : Fin n → ι, T (splicePairs m (b.dualBasis ∘ f) (b ∘ f))
  | 0, T, m => by
    rw [contractFinPairs_zero, Fintype.sum_unique]
    exact Tensor.reindex_apply_of_heq (zeroPairEquiv I) _ T m _ fun _ ↦ HEq.rfl
  | n + 1, T, m => by
    rw [contractFinPairs_succ, contractFinPairs_eq_sum_basis b n]
    let hs : (Fin (n + 1) → ι) ≃ (Fin n → ι) × ι :=
      ⟨fun f ↦ (Fin.init f, f (Fin.last n)), fun p ↦ Fin.snoc p.1 p.2,
        fun f ↦ by ext i; cases i using Fin.lastCases <;> simp [Fin.init],
        fun p ↦ by ext <;> simp⟩
    rw [← Fintype.sum_equiv hs.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    let f_rest : ∀ k : {k : I ⊕ (Fin (n + 1) ⊕ Fin (n + 1)) //
        k ≠ .inr (.inl (Fin.last n)) ∧ k ≠ .inr (.inr (Fin.last n))},
        PortArg 𝔽 V (pairedDir dirI (n + 1) k.1)
      | ⟨.inl i, _⟩ => m i
      | ⟨.inr (.inl j), h1, _⟩ =>
          b.dualBasis (g (Fin.castPred j fun h ↦ h1 (by rw [h])))
      | ⟨.inr (.inr j), _, h2⟩ =>
          ULift.up.{u} (b (g (Fin.castPred j fun h ↦ h2 (by rw [h]))))
    rw [Tensor.reindex_apply_of_heq (dropLastPairEquiv I n) _ _ _ f_rest (fun k ↦ by
      rcases k with i | (j | j)
      · exact HEq.rfl
      · simp [f_rest, splicePairs, dropLastPairEquiv]
      · simp [f_rest, splicePairs, dropLastPairEquiv])]
    rw [contractPair_eq_sum_basis (b := b)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1; ext k
    rcases k with i | (j | j)
    · rw [insertPair_of_ne _ _ _ _ _ (by simp) (by simp)]; rfl
    · by_cases hj : j = Fin.last n
      · subst hj; rw [insertPair_left]
        exact eq_of_heq ((PortArg.castLinear_heq _ _).trans (by simp [splicePairs, hs]))
      · have hne1 : (Sum.inr (.inl j) : I ⊕ (Fin (n + 1) ⊕ Fin (n + 1))) ≠
            .inr (.inl (Fin.last n)) := fun h ↦ hj (Sum.inl.inj (Sum.inr.inj h))
        rw [insertPair_of_ne _ _ _ _ _ hne1 (by simp)]
        dsimp [f_rest, splicePairs, hs]
        have hsnoc : Fin.snoc (α := fun _ ↦ ι) g x j = g (j.castPred fun h ↦ hj h) := by
          conv_lhs => rw [← Fin.castSucc_castPred j hj, Fin.snoc_castSucc]
        exact congrArg b.dualBasis hsnoc.symm
    · by_cases hj : j = Fin.last n
      · subst hj; rw [insertPair_right (by simp)]
        exact eq_of_heq ((PortArg.castLinear_heq _ _).trans (by simp [splicePairs, hs]))
      · have hne2 : (Sum.inr (.inr j) : I ⊕ (Fin (n + 1) ⊕ Fin (n + 1))) ≠
            .inr (.inr (Fin.last n)) := fun h ↦ hj (Sum.inr.inj (Sum.inr.inj h))
        rw [insertPair_of_ne _ _ _ _ _ (by simp) hne2]
        dsimp [f_rest, splicePairs, hs]
        have hsnoc : Fin.snoc (α := fun _ ↦ ι) g x j = g (j.castPred fun h ↦ hj h) := by
          conv_lhs => rw [← Fin.castSucc_castPred j hj, Fin.snoc_castSucc]
        exact congrArg (fun k ↦ ULift.up.{u} (b k)) hsnoc.symm

/-- Direction signature extending `dirI` with open-wire `.out`/`.inn` ports indexed by `W`. -/
abbrev wireDir {I : Type*} (W : Type*) (dirI : I → PortDir) : I ⊕ (W ⊕ W) → PortDir
  | .inl i => dirI i
  | .inr (.inl _) => .out
  | .inr (.inr _) => .inn

/-- Splice open-port assignments `m`, dual vectors `φ`, and vectors `ψ` into `wireDir W dirI`.
-/
def spliceWires {I W : Type*} {dirI : I → PortDir}
    (m : ∀ i : I, PortArg 𝔽 V (dirI i))
    (φ : W → Module.Dual 𝔽 V) (ψ : W → V) :
    ∀ k : I ⊕ (W ⊕ W), PortArg 𝔽 V (wireDir W dirI k)
  | .inl i => m i
  | .inr (.inl w) => φ w
  | .inr (.inr w) => ULift.up.{u} (ψ w)

@[simp]
lemma spliceWires_inl {I W : Type*} {dirI : I → PortDir}
    (m : ∀ i : I, PortArg 𝔽 V (dirI i)) (φ : W → Module.Dual 𝔽 V) (ψ : W → V) (i : I) :
    spliceWires m φ ψ (.inl i) = m i := by
  unfold spliceWires; rfl

@[simp]
lemma spliceWires_out {I W : Type*} {dirI : I → PortDir}
    (m : ∀ i : I, PortArg 𝔽 V (dirI i)) (φ : W → Module.Dual 𝔽 V) (ψ : W → V) (w : W) :
    spliceWires m φ ψ (.inr (.inl w)) = φ w := by
  unfold spliceWires; rfl

@[simp]
lemma spliceWires_inn {I W : Type*} {dirI : I → PortDir}
    (m : ∀ i : I, PortArg 𝔽 V (dirI i)) (φ : W → Module.Dual 𝔽 V) (ψ : W → V) (w : W) :
    spliceWires m φ ψ (.inr (.inr w)) = ULift.up.{u} (ψ w) := by
  unfold spliceWires; rfl

/-- Contract all `W`-indexed `(out, inn)` wire pairs of a tensor on `I ⊕ (W ⊕ W)`. -/
noncomputable def contractWires [FiniteDimensional 𝔽 V] {I W : Type*} [DecidableEq I]
    [Fintype W] {dirI : I → PortDir}
    (T : Tensor 𝔽 V (wireDir W dirI)) : Tensor 𝔽 V dirI :=
  let eW := Fintype.equivFin W
  let e : I ⊕ (Fin (Fintype.card W) ⊕ Fin (Fintype.card W)) ≃ I ⊕ (W ⊕ W) :=
    Equiv.sumCongr (Equiv.refl I) (Equiv.sumCongr eW.symm eW.symm)
  contractFinPairs (Fintype.card W)
    (T.reindex e (fun k ↦ by rcases k with i | (j | j) <;> rfl))

/-- Basis expansion of `contractWires` over any finite basis `b`. -/
theorem contractWires_eq_sum_basis [FiniteDimensional 𝔽 V] {I W ι : Type*} [DecidableEq I]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {dirI : I → PortDir}
    (b : Module.Basis ι 𝔽 V) (T : Tensor 𝔽 V (wireDir W dirI))
    (m : ∀ i : I, PortArg 𝔽 V (dirI i)) :
    contractWires T m = ∑ f : W → ι, T (spliceWires m (b.dualBasis ∘ f) (b ∘ f)) := by
  dsimp [contractWires]
  rw [contractFinPairs_eq_sum_basis b]
  let eW := Fintype.equivFin W
  let hEquiv : (Fin (Fintype.card W) → ι) ≃ (W → ι) :=
    Equiv.arrowCongr eW.symm (Equiv.refl ι)
  refine Fintype.sum_equiv hEquiv _ _ fun f ↦ ?_
  refine Tensor.reindex_apply_of_heq _ _ T _ _ fun k ↦ ?_
  rcases k with i | (k | k)
  · exact HEq.rfl
  · change b.dualBasis (f k) ≍ b.dualBasis (hEquiv f (eW.symm k))
    simp [hEquiv, eW]
  · change ULift.up.{u} (b (f k)) ≍ ULift.up.{u} (b (hEquiv f (eW.symm k)))
    simp [hEquiv, eW]

end WireContraction

end Papers.arxiv_2512_05779
