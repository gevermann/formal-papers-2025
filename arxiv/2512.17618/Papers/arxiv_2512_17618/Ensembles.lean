module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Baskov, "Isomorphic Loday functors of
   non-homeomorphic spaces", arXiv:2512.17618 (v1), https://arxiv.org/abs/2512.17618. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17618.LodayFunctor
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Ensembles, Induced Maps, and Evaluation Inclusion

This module formalizes ensembles $\langle Y^X \rangle = \mathbb{C}[C(X, Y)]$, their composition,
the induced linear maps $A^{(r)} : C(Y)^{\otimes r} \to_\mathbb{C} C(X)^{\otimes r}$, and the
injective evaluation inclusion $C(X)^{\otimes r} \hookrightarrow (X^r \to \mathbb{C})$ (Baskov,
*Isomorphic Loday functors of non-homeomorphic spaces*, Section 2).

## Main definitions

- `Papers.«arxiv-2512.17618».Ensemble`: finitely supported formal $\mathbb{C}$-linear
  combinations of continuous maps $C(X, Y) \to_0 \mathbb{C}$.
- `Papers.«arxiv-2512.17618».Ensemble.id`, `Papers.«arxiv-2512.17618».Ensemble.ofMap`,
  `Papers.«arxiv-2512.17618».Ensemble.comp`, `Papers.«arxiv-2512.17618».Ensemble.prodList`:
  identity, single-map embedding, bilinear composition, and list product of ensembles.
- `Papers.«arxiv-2512.17618».Ensemble.inducedMap`: the induced $\mathbb{C}$-linear map
  $A^{(r)} : C(Y)^{\otimes r} \to_\mathbb{C} C(X)^{\otimes r}$.
- `Papers.«arxiv-2512.17618».evalPiTensorProduct`: the natural linear evaluation map
  $C(X)^{\otimes r} \to_\mathbb{C} (X^r \to \mathbb{C})$.

## Main statements

- `Papers.«arxiv-2512.17618».evalPiTensorProduct_injective`: injectivity of
  $C(X)^{\otimes r} \hookrightarrow (X^r \to \mathbb{C})$.

Verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17618

open scoped TensorProduct

section Ensembles

/-- An ensemble from `X` to `Y` is a finitely supported formal $\mathbb{C}$-linear combination
of continuous maps `C(X, Y)`. -/
abbrev Ensemble (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Type _ :=
  C(X, Y) →₀ ℂ

/-- The identity ensemble on `X`, given by `Finsupp.single (ContinuousMap.id X) 1`. -/
noncomputable def Ensemble.id (X : Type*) [TopologicalSpace X] : Ensemble X X :=
  Finsupp.single (ContinuousMap.id X) 1

/-- Definitional characterization of `Ensemble.id`. -/
lemma Ensemble.id_def (X : Type*) [TopologicalSpace X] :
    Ensemble.id X = Finsupp.single (ContinuousMap.id X) 1 := by rfl

/-- Embed a continuous map `a : C(X, Y)` as a basis ensemble in `Ensemble X Y`. -/
noncomputable def Ensemble.ofMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : C(X, Y)) : Ensemble X Y :=
  Finsupp.single a 1

/-- Definitional characterization of `Ensemble.ofMap`. -/
lemma Ensemble.ofMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : C(X, Y)) : Ensemble.ofMap a = Finsupp.single a 1 := by rfl

/-- Embedding the identity continuous map yields the identity ensemble. -/
@[simp]
lemma Ensemble.ofMap_id (X : Type*) [TopologicalSpace X] :
    Ensemble.ofMap (ContinuousMap.id X) = Ensemble.id X := by rfl

/-- Coefficient of `a` in `Ensemble.ofMap a` is `1`. -/
@[simp]
lemma Ensemble.ofMap_apply_self {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : C(X, Y)) : Ensemble.ofMap a a = 1 := by
  classical
  simp [Ensemble.ofMap_def]

/-- Coefficient of `b` in `Ensemble.ofMap a` vanishes when `a ≠ b`. -/
@[simp]
lemma Ensemble.ofMap_apply_of_ne {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : C(X, Y)} (h : a ≠ b) : Ensemble.ofMap a b = 0 := by
  classical
  simp [Ensemble.ofMap_def, Finsupp.single_eq_of_ne h.symm]

/-- Bilinear composition of ensembles `Ensemble Y Z →ₗ[ℂ] Ensemble X Y →ₗ[ℂ] Ensemble X Z`,
extending `(single b v, single a u) ↦ single (b.comp a) (v * u)`. -/
noncomputable def Ensemble.comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] : Ensemble Y Z →ₗ[ℂ] Ensemble X Y →ₗ[ℂ] Ensemble X Z :=
  Finsupp.linearCombination ℂ fun b : C(Y, Z) ↦
    Finsupp.linearCombination ℂ fun a : C(X, Y) ↦
      Finsupp.single (b.comp a) (1 : ℂ)

/-- Definitional characterization of `Ensemble.comp` via iterated `Finsupp.linearCombination`. -/
lemma Ensemble.comp_def {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] :
    (Ensemble.comp : Ensemble Y Z →ₗ[ℂ] Ensemble X Y →ₗ[ℂ] Ensemble X Z) =
      Finsupp.linearCombination ℂ fun b : C(Y, Z) ↦
        Finsupp.linearCombination ℂ fun a : C(X, Y) ↦
          Finsupp.single (b.comp a) (1 : ℂ) := by rfl

/-- Composition of two single-term ensembles multiplies coefficients and composes maps. -/
@[simp]
lemma Ensemble.comp_single {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (b : C(Y, Z)) (v : ℂ) (a : C(X, Y)) (u : ℂ) :
    Ensemble.comp (Finsupp.single b v) (Finsupp.single a u) =
      Finsupp.single (b.comp a) (v * u) := by
  rw [Ensemble.comp_def]
  simp [Finsupp.smul_single, smul_eq_mul]

/-- Composition of two embedded continuous maps equals embedding their composite. -/
@[simp]
lemma Ensemble.comp_ofMap {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (b : C(Y, Z)) (a : C(X, Y)) :
    (Ensemble.ofMap b).comp (Ensemble.ofMap a) = Ensemble.ofMap (b.comp a) := by
  simp [Ensemble.ofMap_def]

/-- Explicit double-sum expansion of `B.comp A`. -/
lemma Ensemble.comp_eq_sum {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (B : Ensemble Y Z) (A : Ensemble X Y) :
    B.comp A = B.sum fun b v ↦ A.sum fun a u ↦ Finsupp.single (b.comp a) (v * u) := by
  rw [Ensemble.comp_def]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finsupp.smul_single, smul_eq_mul]

/-- Left zero absorption for ensemble composition. -/
lemma Ensemble.zero_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (A : Ensemble X Y) :
    (0 : Ensemble Y Z).comp A = 0 := by
  simp

/-- Right zero absorption for ensemble composition. -/
@[simp]
lemma Ensemble.comp_zero {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (B : Ensemble Y Z) :
    B.comp (0 : Ensemble X Y) = 0 := by
  simp

/-- Left additivity of ensemble composition. -/
lemma Ensemble.add_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (B₁ B₂ : Ensemble Y Z) (A : Ensemble X Y) :
    (B₁ + B₂).comp A = B₁.comp A + B₂.comp A := by
  simp

/-- Right additivity of ensemble composition. -/
lemma Ensemble.comp_add {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (B : Ensemble Y Z) (A₁ A₂ : Ensemble X Y) :
    B.comp (A₁ + A₂) = B.comp A₁ + B.comp A₂ := by
  simp

/-- Left subtraction compatibility of ensemble composition. -/
lemma Ensemble.sub_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (B₁ B₂ : Ensemble Y Z) (A : Ensemble X Y) :
    (B₁ - B₂).comp A = B₁.comp A - B₂.comp A := by
  simp

/-- Right subtraction compatibility of ensemble composition. -/
lemma Ensemble.comp_sub {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (B : Ensemble Y Z) (A₁ A₂ : Ensemble X Y) :
    B.comp (A₁ - A₂) = B.comp A₁ - B.comp A₂ := by
  simp

/-- Left scalar compatibility of ensemble composition. -/
lemma Ensemble.smul_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (c : ℂ) (B : Ensemble Y Z) (A : Ensemble X Y) :
    (c • B).comp A = c • B.comp A := by
  simp

/-- Right scalar compatibility of ensemble composition. -/
lemma Ensemble.comp_smul {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (c : ℂ) (B : Ensemble Y Z) (A : Ensemble X Y) :
    B.comp (c • A) = c • B.comp A := by
  simp

/-- Left distributivity of ensemble composition over finite sums. -/
lemma Ensemble.sum_comp {ι X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (s : Finset ι) (B : ι → Ensemble Y Z) (A : Ensemble X Y) :
    (∑ i ∈ s, B i).comp A = ∑ i ∈ s, (B i).comp A := by
  rw [map_sum, LinearMap.sum_apply]

/-- Right distributivity of ensemble composition over finite sums. -/
lemma Ensemble.comp_sum {ι X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (B : Ensemble Y Z) (s : Finset ι) (A : ι → Ensemble X Y) :
    B.comp (∑ i ∈ s, A i) = ∑ i ∈ s, B.comp (A i) := by
  rw [map_sum]

/-- Left identity law for ensemble composition. -/
@[simp]
lemma Ensemble.id_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Ensemble X Y) : (Ensemble.id Y).comp A = A := by
  induction A using Finsupp.induction_linear with
  | zero => simp
  | add A₁ A₂ h₁ h₂ => rw [Ensemble.comp_add, h₁, h₂]
  | single a u =>
      rw [Ensemble.id_def, Ensemble.comp_single, ContinuousMap.id_comp, one_mul]

/-- Right identity law for ensemble composition. -/
@[simp]
lemma Ensemble.comp_id {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (B : Ensemble X Y) : B.comp (Ensemble.id X) = B := by
  induction B using Finsupp.induction_linear with
  | zero => simp
  | add B₁ B₂ h₁ h₂ => rw [Ensemble.add_comp, h₁, h₂]
  | single b v =>
      rw [Ensemble.id_def, Ensemble.comp_single, ContinuousMap.comp_id, mul_one]

/-- Associativity of ensemble composition. -/
lemma Ensemble.comp_assoc {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (C : Ensemble Y Z) (B : Ensemble X Y)
    (A : Ensemble W X) : (C.comp B).comp A = C.comp (B.comp A) := by
  induction C using Finsupp.induction_linear with
  | zero => simp
  | add C₁ C₂ h₁ h₂ => simp only [Ensemble.add_comp, h₁, h₂]
  | single c w =>
      induction B using Finsupp.induction_linear with
      | zero => simp
      | add B₁ B₂ h₁ h₂ => simp only [Ensemble.comp_add, Ensemble.add_comp, h₁, h₂]
      | single b v =>
          induction A using Finsupp.induction_linear with
          | zero => simp
          | add A₁ A₂ h₁ h₂ => simp only [Ensemble.comp_add, h₁, h₂]
          | single a u =>
              simp only [Ensemble.comp_single, ContinuousMap.comp_assoc, mul_assoc]

/-- Product of a list of endomorphism ensembles on `X` under `Ensemble.comp`, with empty product
equal to `Ensemble.id X`. -/
noncomputable def Ensemble.prodList {X : Type*} [TopologicalSpace X] :
    List (Ensemble X X) → Ensemble X X
  | [] => Ensemble.id X
  | A :: l => A.comp (Ensemble.prodList l)

/-- `Ensemble.prodList` on the empty list is `Ensemble.id X`. -/
@[simp]
lemma Ensemble.prodList_nil {X : Type*} [TopologicalSpace X] :
    Ensemble.prodList ([] : List (Ensemble X X)) = Ensemble.id X := by rfl

/-- `Ensemble.prodList` on `A :: l` composes `A` with `Ensemble.prodList l`. -/
@[simp]
lemma Ensemble.prodList_cons {X : Type*} [TopologicalSpace X] (A : Ensemble X X)
    (l : List (Ensemble X X)) :
    Ensemble.prodList (A :: l) = A.comp (Ensemble.prodList l) := by rfl

/-- `Ensemble.prodList` on a singleton list `[A]` is `A`. -/
lemma Ensemble.prodList_singleton {X : Type*} [TopologicalSpace X] (A : Ensemble X X) :
    Ensemble.prodList [A] = A := by
  simp

/-- `Ensemble.prodList` preserves list concatenation. -/
lemma Ensemble.prodList_append {X : Type*} [TopologicalSpace X]
    (l₁ l₂ : List (Ensemble X X)) :
    Ensemble.prodList (l₁ ++ l₂) = (Ensemble.prodList l₁).comp (Ensemble.prodList l₂) := by
  induction l₁ with
  | nil => simp
  | cons A l₁ ih => simp [ih, Ensemble.comp_assoc]

end Ensembles

section InducedMaps

/-- The $\mathbb{C}$-linear map $A^{(r)} : C(Y)^{\otimes r} \to_\mathbb{C} C(X)^{\otimes r}$
induced by an ensemble `A : Ensemble X Y`. -/
noncomputable def Ensemble.inducedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Ensemble X Y) (r : ℕ) :
    (⨂[ℂ] (_ : Fin r), C(Y, ℂ)) →ₗ[ℂ] (⨂[ℂ] (_ : Fin r), C(X, ℂ)) :=
  Finsupp.linearCombination ℂ
    (fun a : C(X, Y) ↦
      PiTensorProduct.map fun _ : Fin r ↦ (ContinuousMap.compCLM ℂ ℂ a).toLinearMap)
    A

/-- Definitional characterization of `Ensemble.inducedMap`. -/
lemma Ensemble.inducedMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Ensemble X Y) (r : ℕ) :
    A.inducedMap r =
      Finsupp.linearCombination ℂ
        (fun a : C(X, Y) ↦
          PiTensorProduct.map fun _ : Fin r ↦ (ContinuousMap.compCLM ℂ ℂ a).toLinearMap)
        A := by rfl

/-- Induced map of a single-term ensemble `Finsupp.single a u`. -/
@[simp]
lemma Ensemble.inducedMap_single {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : C(X, Y)) (u : ℂ) (r : ℕ) :
    Ensemble.inducedMap (Finsupp.single a u) r =
      u • PiTensorProduct.map fun _ : Fin r ↦ (ContinuousMap.compCLM ℂ ℂ a).toLinearMap := by
  rw [Ensemble.inducedMap_def, Finsupp.linearCombination_single]

/-- Induced map of an embedded continuous map `Ensemble.ofMap a`. -/
@[simp]
lemma Ensemble.inducedMap_ofMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : C(X, Y)) (r : ℕ) :
    (Ensemble.ofMap a).inducedMap r =
      PiTensorProduct.map fun _ : Fin r ↦ (ContinuousMap.compCLM ℂ ℂ a).toLinearMap := by
  rw [Ensemble.ofMap_def, Ensemble.inducedMap_single, one_smul]

/-- Action of `A.inducedMap r` on a pure tensor `PiTensorProduct.tprod ℂ f`. -/
@[simp]
lemma Ensemble.inducedMap_tprod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Ensemble X Y) (r : ℕ) (f : Fin r → C(Y, ℂ)) :
    A.inducedMap r (PiTensorProduct.tprod ℂ f) =
      ∑ a ∈ A.support, A a • PiTensorProduct.tprod ℂ (fun j ↦ (f j).comp a) := by
  rw [Ensemble.inducedMap_def, Finsupp.linearCombination_apply, Finsupp.sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [LinearMap.smul_apply, PiTensorProduct.map_tprod]
  rfl

/-- The zero ensemble induces the zero linear map. -/
@[simp]
lemma Ensemble.inducedMap_zero (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    (r : ℕ) : (0 : Ensemble X Y).inducedMap r = 0 := by
  rw [Ensemble.inducedMap_def, map_zero]

/-- Additivity of `Ensemble.inducedMap` in the ensemble argument. -/
@[simp]
lemma Ensemble.inducedMap_add {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A B : Ensemble X Y) (r : ℕ) :
    (A + B).inducedMap r = A.inducedMap r + B.inducedMap r := by
  rw [Ensemble.inducedMap_def, map_add, Ensemble.inducedMap_def, Ensemble.inducedMap_def]

/-- Scalar compatibility of `Ensemble.inducedMap` in the ensemble argument. -/
@[simp]
lemma Ensemble.inducedMap_smul {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (c : ℂ) (A : Ensemble X Y) (r : ℕ) :
    (c • A).inducedMap r = c • A.inducedMap r := by
  rw [Ensemble.inducedMap_def, map_smul, Ensemble.inducedMap_def]

/-- Subtraction compatibility of `Ensemble.inducedMap` in the ensemble argument via scalar
negation. -/
@[simp]
lemma Ensemble.inducedMap_sub {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A B : Ensemble X Y) (r : ℕ) :
    (A - B).inducedMap r = A.inducedMap r + (-1 : ℂ) • B.inducedMap r := by
  have hsub : A - B = A + (-1 : ℂ) • B := by
    rw [neg_one_smul, ← sub_eq_add_neg]
  rw [hsub, Ensemble.inducedMap_add, Ensemble.inducedMap_smul]

/-- The identity ensemble induces `LinearMap.id`. -/
@[simp]
lemma Ensemble.inducedMap_id (X : Type*) [TopologicalSpace X] (r : ℕ) :
    (Ensemble.id X).inducedMap r = LinearMap.id := by
  apply PiTensorProduct.ext
  ext f
  simp [Ensemble.id_def]

/-- Contravariant functoriality: `(B.comp A).inducedMap r = (A.inducedMap r).comp (B.inducedMap r)`.
-/
lemma Ensemble.inducedMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (B : Ensemble Y Z) (A : Ensemble X Y) (r : ℕ) :
    (B.comp A).inducedMap r = (A.inducedMap r).comp (B.inducedMap r) := by
  induction B using Finsupp.induction_linear with
  | zero => simp
  | add B₁ B₂ h₁ h₂ => simp [LinearMap.comp_add, h₁, h₂]
  | single b v =>
      induction A using Finsupp.induction_linear with
      | zero => simp
      | add A₁ A₂ h₁ h₂ => simp [Ensemble.comp_add, LinearMap.add_comp, h₁, h₂]
      | single a u =>
          apply PiTensorProduct.ext
          ext f
          simp [Ensemble.comp_single, ContinuousMap.comp_assoc, mul_smul, smul_comm u v]

end InducedMaps

section EvalInclusion

/-- Multilinear evaluation map `(Fin r → C(X, ℂ)) →ₘₗ[ℂ] ((Fin r → X) → ℂ)`. -/
noncomputable def evalMultilinear (X : Type*) [TopologicalSpace X] (r : ℕ) :
    (Fin r → C(X, ℂ)) →ₘₗ[ℂ] ((Fin r → X) → ℂ) where
  toFun f x := ∏ j : Fin r, f j (x j)
  map_update_add' f i g₁ g₂ := by
    classical
    ext x
    simp only [Pi.add_apply]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Function.update f i (g₁ + g₂) j (x j))
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ Function.update f i g₁ j (x j))
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ Function.update f i g₂ j (x j))
        (Finset.mem_univ i)]
    simp only [Function.update_self, ContinuousMap.add_apply]
    have hrest :
        ∀ g : C(X, ℂ),
          ∏ j ∈ Finset.univ.erase i, Function.update f i g j (x j) =
            ∏ j ∈ Finset.univ.erase i, f j (x j) := fun g ↦
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]
    rw [hrest (g₁ + g₂), hrest g₁, hrest g₂, add_mul]
  map_update_smul' f i c g := by
    classical
    ext x
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Function.update f i (c • g) j (x j))
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ Function.update f i g j (x j))
        (Finset.mem_univ i)]
    simp only [Function.update_self, ContinuousMap.smul_apply, smul_eq_mul]
    have hrest :
        ∀ h : C(X, ℂ),
          ∏ j ∈ Finset.univ.erase i, Function.update f i h j (x j) =
            ∏ j ∈ Finset.univ.erase i, f j (x j) := fun h ↦
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]
    rw [hrest (c • g), hrest g, mul_assoc, RingHom.id_apply]

/-- The natural $\mathbb{C}$-linear evaluation map
`C(X)^{\otimes r} →ₗ[ℂ] ((Fin r → X) → ℂ)` sending `tprod ℂ f` to `x ↦ ∏ j, f j (x j)`. -/
noncomputable def evalPiTensorProduct (X : Type*) [TopologicalSpace X] (r : ℕ) :
    (⨂[ℂ] (_ : Fin r), C(X, ℂ)) →ₗ[ℂ] ((Fin r → X) → ℂ) :=
  PiTensorProduct.lift (evalMultilinear X r)

/-- Definitional characterization of `evalPiTensorProduct`. -/
lemma evalPiTensorProduct_def (X : Type*) [TopologicalSpace X] (r : ℕ) :
    evalPiTensorProduct X r = PiTensorProduct.lift (evalMultilinear X r) := by rfl

/-- Evaluation of `evalPiTensorProduct` on a pure tensor `PiTensorProduct.tprod ℂ f`. -/
@[simp]
lemma evalPiTensorProduct_tprod (X : Type*) [TopologicalSpace X] (r : ℕ)
    (f : Fin r → C(X, ℂ)) (x : Fin r → X) :
    evalPiTensorProduct X r (PiTensorProduct.tprod ℂ f) x = ∏ j : Fin r, f j (x j) := by
  rw [evalPiTensorProduct_def, PiTensorProduct.lift.tprod]
  rfl

private lemma linearIndependent_prod {X ι : Type*} {g : ι → (X → ℂ)}
    (hg : LinearIndependent ℂ g) :
    ∀ r : ℕ,
      LinearIndependent ℂ (fun (α : Fin r → ι) (x : Fin r → X) ↦ ∏ j : Fin r, g (α j) (x j))
  | 0 => by
      rw [linearIndependent_iff']
      intro s c hc α hα
      have h0 := congrFun hc Fin.elim0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.univ_eq_empty,
        Finset.prod_empty, mul_one, Pi.zero_apply] at h0
      have hs : s = {α} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨hα, fun β _ ↦ Subsingleton.elim β α⟩
      subst hs
      simpa using h0
  | r + 1 => by
      have ih := linearIndependent_prod hg r
      rw [linearIndependent_iff']
      intro s c hc α hα
      classical
      let I₀ : Finset ι := s.image fun γ ↦ γ 0
      let tails : Finset (Fin r → ι) := s.image fun γ ↦ γ ∘ Fin.succ
      let c' : (Fin (r + 1) → ι) → ℂ := fun γ ↦ if γ ∈ s then c γ else 0
      have hc' : ∀ x₀ : X,
          ∑ β ∈ tails,
            (∑ i ∈ I₀, c' (Fin.cons i β) * g i x₀) •
              (fun y : Fin r → X ↦ ∏ j : Fin r, g (β j) (y j)) = 0 := by
        intro x₀
        ext y
        have hxy := congrFun hc (Fin.cons x₀ y)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hxy ⊢
        rw [← hxy]
        have hprod :
            ∑ β ∈ tails, (∑ i ∈ I₀, c' (Fin.cons i β) * g i x₀) * ∏ j : Fin r, g (β j) (y j) =
              ∑ p ∈ tails ×ˢ I₀,
                c' (Fin.cons p.2 p.1) * (g p.2 x₀ * ∏ j : Fin r, g (p.1 j) (y j)) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hprod]
        let emb : (Fin (r + 1) → ι) ↪ (Fin r → ι) × ι :=
          ⟨fun γ ↦ (γ ∘ Fin.succ, γ 0), fun γ₁ γ₂ h ↦ by
            ext j
            refine Fin.cases (congrArg Prod.snd h) (fun k ↦ congrFun (congrArg Prod.fst h) k) j⟩
        have hemb : ∀ γ, emb γ = (γ ∘ Fin.succ, γ 0) := fun _ ↦ rfl
        have hsub : s.map emb ⊆ tails ×ˢ I₀ := by
          rintro ⟨β, i⟩ hmem
          rcases Finset.mem_map.1 hmem with ⟨γ, hγ, hγeq⟩
          rw [hemb] at hγeq
          cases hγeq
          exact Finset.mem_product.2
            ⟨Finset.mem_image_of_mem _ hγ, Finset.mem_image_of_mem _ hγ⟩
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun γ hγ ↦ ?_
          have hcons : Fin.cons (γ 0) (γ ∘ Fin.succ) = γ := by
            ext j
            exact Fin.cases rfl (fun _ ↦ rfl) j
          rw [hemb]
          dsimp only [c']
          rw [hcons, ite_eq_left_iff.2 (fun hnot ↦ False.elim (hnot hγ)), Fin.prod_univ_succ]
          rfl
        · rintro ⟨β, i⟩ _ hnot
          have hnot_s : Fin.cons i β ∉ s := by
            intro hin
            apply hnot
            refine Finset.mem_map.2 ⟨Fin.cons i β, hin, ?_⟩
            rw [hemb]
            apply Prod.ext
            · ext k; simp
            · simp
          simp [c', hnot_s]
      have hcoeff_sum : ∀ x₀ : X, ∀ β ∈ tails,
          ∑ i ∈ I₀, c' (Fin.cons i β) * g i x₀ = 0 := by
        intro x₀ β hβ
        exact (linearIndependent_iff'.1 ih) tails
          (fun β' ↦ ∑ i ∈ I₀, c' (Fin.cons i β') * g i x₀) (hc' x₀) β hβ
      have hcoeff : ∀ β ∈ tails, ∀ i ∈ I₀, c' (Fin.cons i β) = 0 := by
        intro β hβ i hi
        refine (linearIndependent_iff'.1 hg) I₀ (fun i' ↦ c' (Fin.cons i' β)) ?_ i hi
        ext x₀
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcoeff_sum x₀ β hβ
      have hcons : Fin.cons (α 0) (α ∘ Fin.succ) = α := by
        ext j
        exact Fin.cases rfl (fun _ ↦ rfl) j
      have hα_val := hcoeff (α ∘ Fin.succ) (Finset.mem_image_of_mem _ hα) (α 0)
        (Finset.mem_image_of_mem _ hα)
      simpa [c', hcons, hα] using hα_val

/-- Evaluation of `A.inducedMap r` at `x : Fin r → X` expands as a finite sum over `A.support`.
-/
lemma evalPiTensorProduct_inducedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Ensemble X Y) (r : ℕ) (t : ⨂[ℂ] (_ : Fin r), C(Y, ℂ)) (x : Fin r → X) :
    evalPiTensorProduct X r (A.inducedMap r t) x =
      ∑ a ∈ A.support, A a * evalPiTensorProduct Y r t (fun j ↦ a (x j)) := by
  induction t using PiTensorProduct.induction_on' with
  | tprodCoeff c f =>
      simp only [PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul, Ensemble.inducedMap_tprod,
        map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evalPiTensorProduct_tprod,
        ContinuousMap.comp_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
  | add t₁ t₂ h₁ h₂ =>
      simp only [map_add, Pi.add_apply, h₁, h₂, mul_add, Finset.sum_add_distrib]

/-- The evaluation map `evalPiTensorProduct X r : C(X)^{\otimes r} →ₗ[ℂ] (X^r → ℂ)` is
injective. -/
theorem evalPiTensorProduct_injective (X : Type*) [TopologicalSpace X] (r : ℕ) :
    Function.Injective (evalPiTensorProduct X r) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  let b := Module.Basis.ofVectorSpace ℂ C(X, ℂ)
  have hg : LinearIndependent ℂ (fun i x ↦ (b i) x) := by
    have hinj : Function.Injective (ContinuousMap.coeFnLinearMap ℂ (α := X) (M := ℂ)) :=
      fun _ _ h ↦ DFunLike.ext' h
    exact b.linearIndependent.map' (ContinuousMap.coeFnLinearMap ℂ)
      (LinearMap.ker_eq_bot.2 hinj)
  have hprod := linearIndependent_prod hg r
  let B := Basis.piTensorProduct (fun _ : Fin r ↦ b)
  have hsum :
      (B.repr t).sum (fun α c ↦ c • (fun x : Fin r → X ↦ ∏ j : Fin r, (b (α j)) (x j))) =
        0 := by
    have ht_repr : t = (B.repr t).sum fun α c ↦ c • B α := by
      simpa [Finsupp.linearCombination_apply] using (B.linearCombination_repr t).symm
    have hmap := congrArg (evalPiTensorProduct X r) ht_repr
    rw [ht, map_finsuppSum] at hmap
    symm
    refine hmap.trans ?_
    refine Finsupp.sum_congr fun α _ ↦ ?_
    rw [map_smul, Basis.piTensorProduct_apply]
    ext x
    simp [evalPiTensorProduct_tprod]
  have hrepr : B.repr t = 0 := (linearIndependent_iff.1 hprod) (B.repr t) hsum
  exact B.repr.injective (by simpa using hrepr)

end EvalInclusion

end Papers.arxiv_2512_17618
