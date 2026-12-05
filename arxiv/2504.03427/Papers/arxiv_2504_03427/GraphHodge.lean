module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Paul Lerch, Martin Wahl, Petr
   Zamolodtchikov, "On empirical Hodge Laplacians under the manifold hypothesis",
   arXiv:2504.03427 (v2), https://arxiv.org/abs/2504.03427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.StdBasis

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hodge Laplacians on Graphs

This module formalizes the discrete alternating $\ell$-forms, weighted discrete inner product,
coboundary complex, weighted adjoint, and up/down/full graph Hodge Laplacians from Section 2 of
Lerch, Wahl, and Zamolodtchikov, *On empirical Hodge Laplacians under the manifold hypothesis*
(`arXiv:2504.03427v2`).

## Main declarations

- `IsAlternatingForm`, `discreteFormSubmodule`, `DiscreteForm`, `ofZeroForm`,
  `IsSymmetricWeight`, `discreteInner`, `discreteInner_eq_sum_orderEmbedding`.
- `coboundary`, `coboundary_coboundary`, `coboundaryAdj`, `discreteInner_coboundaryAdj_left`,
  `upHodgeLaplacian`, `downHodgeLaplacian`, `fullHodgeLaplacian`,
  `discreteInner_upHodgeLaplacian_right`, `upHodgeLaplacian_selfAdjoint`,
  `upHodgeLaplacian_posSemidef`, `fullHodgeLaplacian_selfAdjoint`,
  `fullHodgeLaplacian_posSemidef`.

## Source correspondence

- Section 2 (`\label{section:HodgeLaplacian}`): discrete $\ell$-forms, inner product
  `\eqref{eq:def:discreteInnerProd}`, cochain complex `\eqref{eq:discreteComplex}`
  (`\delta_\ell \circ \delta_{\ell-1} = 0`), adjoint `\delta_\ell^*`, and up/down/full
  Hodge Laplacians.
-/

public section

namespace Papers.arxiv_2504_03427

open Finset

/-! ### Private helpers -/

private lemma perm_sign_mul_self_real {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma succAbove_succAbove_of_le {m : ℕ} {i j : Fin (m + 1)} (h : i ≤ j) :
    j.succ.succAbove ∘ i.succAbove = i.castSucc.succAbove ∘ j.succAbove := by
  ext a; simp only [Function.comp_apply]
  have hi : (i : ℕ) ≤ (j : ℕ) := h
  by_cases ha1 : a.castSucc < i
  · have hia : (a : ℕ) < (i : ℕ) := ha1
    rw [Fin.succAbove_of_castSucc_lt i a ha1,
      Fin.succAbove_of_castSucc_lt j a (lt_of_lt_of_le ha1 h),
      Fin.succAbove_of_castSucc_lt j.succ a.castSucc (by change (a : ℕ) < (j : ℕ) + 1; omega),
      Fin.succAbove_of_castSucc_lt i.castSucc a.castSucc (by change (a : ℕ) < (i : ℕ); omega)]
  · by_cases ha2 : a.castSucc < j
    · have hia : (i : ℕ) ≤ (a : ℕ) := not_lt.mp ha1; have hja : (a : ℕ) < (j : ℕ) := ha2
      rw [Fin.succAbove_of_le_castSucc i a (not_lt.mp ha1), Fin.succAbove_of_castSucc_lt j a ha2,
        Fin.succAbove_of_castSucc_lt j.succ a.succ (by change (a : ℕ) + 1 < (j : ℕ) + 1; omega),
        Fin.succAbove_of_le_castSucc i.castSucc a.castSucc (by change (i : ℕ) ≤ (a : ℕ); omega)]
      simp
    · have hia : (i : ℕ) ≤ (a : ℕ) := not_lt.mp ha1; have hja : (j : ℕ) ≤ (a : ℕ) := not_lt.mp ha2
      rw [Fin.succAbove_of_le_castSucc i a (not_lt.mp ha1),
        Fin.succAbove_of_le_castSucc j a (not_lt.mp ha2),
        Fin.succAbove_of_le_castSucc j.succ a.succ (by change (j : ℕ) + 1 ≤ (a : ℕ) + 1; omega),
        Fin.succAbove_of_le_castSucc i.castSucc a.succ (by change (i : ℕ) ≤ (a : ℕ) + 1; omega)]

private def finConsEquiv (n m : ℕ) : (Fin n × (Fin m → Fin n)) ≃ (Fin (m + 1) → Fin n) where
  toFun p := Fin.cons p.1 p.2
  invFun idx := (idx 0, idx ∘ Fin.succ)
  left_inv p := Prod.ext rfl (by funext a; simp)
  right_inv idx := by funext x; refine Fin.cases ?_ (fun a ↦ ?_) x <;> simp

private lemma sum_perm_apply_zero {m : ℕ} (g : Fin (m + 1) → ℝ) :
    ∑ σ : Equiv.Perm (Fin (m + 1)), g (σ 0) = (m.factorial : ℝ) * ∑ a : Fin (m + 1), g a := by
  rw [Fintype.sum_equiv Equiv.Perm.decomposeFin (fun σ ↦ g (σ 0)) (fun p ↦ g p.1)
    (fun σ ↦ by
      have h1 : Equiv.Perm.decomposeFin.symm (Equiv.Perm.decomposeFin σ) = σ :=
        Equiv.Perm.decomposeFin.symm_apply_apply σ
      have h2 := Equiv.Perm.decomposeFin_symm_apply_zero
        (Equiv.Perm.decomposeFin σ).1 (Equiv.Perm.decomposeFin σ).2
      rw [show σ 0 = (Equiv.Perm.decomposeFin σ).1 from
        (calc σ 0 = (Equiv.Perm.decomposeFin.symm (Equiv.Perm.decomposeFin σ)) 0 := by rw [h1]
          _ = (Equiv.Perm.decomposeFin σ).1 := h2)])]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]

private lemma perm_finOne_eq_one (σ : Equiv.Perm (Fin 1)) : σ = 1 := by
  ext a; have h1 : (σ a : ℕ) < 1 := (σ a).2; have h2 : (a : ℕ) < 1 := a.2; omega

/-! ### Discrete alternating forms -/

/-- A real-valued function on `(ℓ + 1)`-tuples of vertices in `Fin n` is an alternating `ℓ`-form
if permuting its arguments multiplies its value by the sign of the permutation. -/
def IsAlternatingForm {n ℓ : ℕ} (ω : (Fin (ℓ + 1) → Fin n) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin (ℓ + 1))) (idx : Fin (ℓ + 1) → Fin n),
    ω (idx ∘ σ) = (Equiv.Perm.sign σ : ℝ) * ω idx

/-- Unfolding lemma for `IsAlternatingForm`. -/
lemma isAlternatingForm_def {n ℓ : ℕ} (ω : (Fin (ℓ + 1) → Fin n) → ℝ) :
    IsAlternatingForm ω =
      ∀ (σ : Equiv.Perm (Fin (ℓ + 1))) (idx : Fin (ℓ + 1) → Fin n),
        ω (idx ∘ σ) = (Equiv.Perm.sign σ : ℝ) * ω idx := (rfl)

@[simp, grind =]
lemma isAlternatingForm_iff {n ℓ : ℕ} (ω : (Fin (ℓ + 1) → Fin n) → ℝ) :
    IsAlternatingForm ω ↔
      ∀ (σ : Equiv.Perm (Fin (ℓ + 1))) (idx : Fin (ℓ + 1) → Fin n),
        ω (idx ∘ σ) = (Equiv.Perm.sign σ : ℝ) * ω idx := Iff.rfl

/-- An alternating form vanishes on any tuple with a repeated vertex. -/
theorem IsAlternatingForm.apply_eq_zero_of_eq {n ℓ : ℕ} {ω : (Fin (ℓ + 1) → Fin n) → ℝ}
    (hω : IsAlternatingForm ω) {idx : Fin (ℓ + 1) → Fin n} {i j : Fin (ℓ + 1)}
    (hij : i ≠ j) (hidx : idx i = idx j) : ω idx = 0 := by
  have hcomp : idx ∘ Equiv.swap i j = idx := by
    ext a; simp only [Function.comp_apply]
    by_cases ha : a = i
    · subst ha; rw [Equiv.swap_apply_left, hidx]
    · by_cases hb : a = j
      · subst hb; rw [Equiv.swap_apply_right, hidx]
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  have h := hω (Equiv.swap i j) idx; rw [hcomp, Equiv.Perm.sign_swap hij] at h
  norm_num at h; linarith

/-- An alternating form vanishes on any non-injective tuple. -/
theorem IsAlternatingForm.apply_eq_zero_of_not_injective {n ℓ : ℕ}
    {ω : (Fin (ℓ + 1) → Fin n) → ℝ} (hω : IsAlternatingForm ω)
    {idx : Fin (ℓ + 1) → Fin n} (hinj : ¬Function.Injective idx) : ω idx = 0 := by
  unfold Function.Injective at hinj; push Not at hinj
  obtain ⟨i, j, hidx, hij⟩ := hinj; exact hω.apply_eq_zero_of_eq hij hidx

/-- The real vector space of alternating `ℓ`-forms on `Fin n` as a submodule of
`(Fin (ℓ + 1) → Fin n) → ℝ`. -/
def discreteFormSubmodule (n ℓ : ℕ) : Submodule ℝ ((Fin (ℓ + 1) → Fin n) → ℝ) where
  carrier := {ω | IsAlternatingForm ω}
  zero_mem' := fun σ idx ↦ by simp
  add_mem' := fun {ω η} hω hη σ idx ↦ by
    change ω (idx ∘ σ) + η (idx ∘ σ) = (Equiv.Perm.sign σ : ℝ) * (ω idx + η idx)
    rw [hω σ idx, hη σ idx, mul_add]
  smul_mem' := fun c {ω} hω σ idx ↦ by
    change c * ω (idx ∘ σ) = (Equiv.Perm.sign σ : ℝ) * (c * ω idx); rw [hω σ idx]; ring

@[simp] lemma mem_discreteFormSubmodule_iff {n ℓ : ℕ} (ω : (Fin (ℓ + 1) → Fin n) → ℝ) :
    ω ∈ discreteFormSubmodule n ℓ ↔ IsAlternatingForm ω := Iff.rfl

/-- The space `L²_∧(V^{ℓ+1})` of discrete alternating `ℓ`-forms on `n` vertices. -/
abbrev DiscreteForm (n ℓ : ℕ) := discreteFormSubmodule n ℓ

@[ext] theorem DiscreteForm.ext {n ℓ : ℕ} {ω η : DiscreteForm n ℓ}
    (h : ∀ idx, ω.1 idx = η.1 idx) : ω = η := Subtype.ext (funext h)

@[simp] lemma DiscreteForm.coe_zero {n ℓ : ℕ} (idx : Fin (ℓ + 1) → Fin n) :
    (0 : DiscreteForm n ℓ).1 idx = 0 := (rfl)

@[simp] lemma DiscreteForm.coe_add {n ℓ : ℕ} (ω η : DiscreteForm n ℓ)
    (idx : Fin (ℓ + 1) → Fin n) : (ω + η).1 idx = ω.1 idx + η.1 idx := (rfl)

@[simp] lemma DiscreteForm.coe_neg {n ℓ : ℕ} (ω : DiscreteForm n ℓ)
    (idx : Fin (ℓ + 1) → Fin n) : (-ω).1 idx = -ω.1 idx := (rfl)

@[simp] lemma DiscreteForm.coe_sub {n ℓ : ℕ} (ω η : DiscreteForm n ℓ)
    (idx : Fin (ℓ + 1) → Fin n) : (ω - η).1 idx = ω.1 idx - η.1 idx := (rfl)

@[simp] lemma DiscreteForm.coe_smul {n ℓ : ℕ} (c : ℝ) (ω : DiscreteForm n ℓ)
    (idx : Fin (ℓ + 1) → Fin n) : (c • ω).1 idx = c * ω.1 idx := (rfl)

/-- Permutation property for a `DiscreteForm`. -/
lemma discreteForm_apply_comp_perm {n ℓ : ℕ} (ω : DiscreteForm n ℓ)
    (σ : Equiv.Perm (Fin (ℓ + 1))) (idx : Fin (ℓ + 1) → Fin n) :
    ω.1 (idx ∘ σ) = (Equiv.Perm.sign σ : ℝ) * ω.1 idx := ω.2 σ idx

/-- Reindex a discrete `ℓ`-form along an equality of degrees `h : ℓ₁ = ℓ₂`. -/
def castForm {n ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ = ℓ₂) (ω : DiscreteForm n ℓ₁) : DiscreteForm n ℓ₂ :=
  ⟨fun idx ↦ ω.1 (idx ∘ Fin.cast (congrArg (· + 1) h)), by
    subst h; intro σ idx; simpa [Function.comp_def] using ω.2 σ idx⟩

@[simp] lemma castForm_apply {n ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ = ℓ₂) (ω : DiscreteForm n ℓ₁)
    (idx : Fin (ℓ₂ + 1) → Fin n) :
    (castForm h ω).1 idx = ω.1 (idx ∘ Fin.cast (congrArg (· + 1) h)) := (rfl)

@[simp] lemma castForm_rfl {n ℓ : ℕ} (ω : DiscreteForm n ℓ) : castForm rfl ω = ω := by
  ext idx; rfl

/-- Embed a vertex function `f : Fin n → ℝ` as a discrete `0`-form. -/
def ofZeroForm {n : ℕ} (f : Fin n → ℝ) : DiscreteForm n 0 :=
  ⟨fun idx ↦ f (idx 0), fun σ idx ↦ by rw [perm_finOne_eq_one σ]; simp⟩

@[simp] lemma ofZeroForm_apply {n : ℕ} (f : Fin n → ℝ) (idx : Fin 1 → Fin n) :
    (ofZeroForm f).1 idx = f (idx 0) := (rfl)

/-! ### Symmetric weights and discrete inner product -/

/-- A weight function `k` on `(ℓ + 1)`-tuples of vertices is symmetric if it is invariant under
all permutations of the tuple indices. -/
def IsSymmetricWeight {n ℓ : ℕ} (k : (Fin (ℓ + 1) → Fin n) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin (ℓ + 1))) (idx : Fin (ℓ + 1) → Fin n), k (idx ∘ σ) = k idx

/-- Unfolding lemma for `IsSymmetricWeight`. -/
lemma isSymmetricWeight_def {n ℓ : ℕ} (k : (Fin (ℓ + 1) → Fin n) → ℝ) :
    IsSymmetricWeight k =
      ∀ (σ : Equiv.Perm (Fin (ℓ + 1))) (idx : Fin (ℓ + 1) → Fin n), k (idx ∘ σ) = k idx := (rfl)

@[simp, grind =] lemma isSymmetricWeight_iff {n ℓ : ℕ} (k : (Fin (ℓ + 1) → Fin n) → ℝ) :
    IsSymmetricWeight k ↔
      ∀ (σ : Equiv.Perm (Fin (ℓ + 1))) (idx : Fin (ℓ + 1) → Fin n), k (idx ∘ σ) = k idx :=
  Iff.rfl

/-- Weight symmetry holds trivially in degree `0` (`Fin 1`). -/
lemma isSymmetricWeight_zero {n : ℕ} (k₀ : (Fin 1 → Fin n) → ℝ) : IsSymmetricWeight k₀ :=
  fun σ idx ↦ by rw [perm_finOne_eq_one σ]; rfl

/-- Weighted inner product `\langle ω, η \rangle_n` on discrete alternating `ℓ`-forms. -/
noncomputable def discreteInner {n ℓ : ℕ} (k : (Fin (ℓ + 1) → Fin n) → ℝ)
    (ω η : DiscreteForm n ℓ) : ℝ :=
  (((ℓ + 1).factorial : ℝ)⁻¹) * ∑ idx : Fin (ℓ + 1) → Fin n, k idx * ω.1 idx * η.1 idx

/-- Unfolding lemma for `discreteInner`. -/
lemma discreteInner_def {n ℓ : ℕ} (k : (Fin (ℓ + 1) → Fin n) → ℝ)
    (ω η : DiscreteForm n ℓ) :
    discreteInner k ω η =
      (((ℓ + 1).factorial : ℝ)⁻¹) * ∑ idx : Fin (ℓ + 1) → Fin n, k idx * ω.1 idx * η.1 idx :=
  (rfl)

/-- Symmetry of the discrete inner product. -/
theorem discreteInner_comm {n ℓ : ℕ} (k : (Fin (ℓ + 1) → Fin n) → ℝ)
    (ω η : DiscreteForm n ℓ) : discreteInner k ω η = discreteInner k η ω := by
  simp only [discreteInner_def]; exact congrArg _ (Finset.sum_congr rfl fun idx _ ↦ by ring)

/-- Left additivity of the discrete inner product. -/
theorem discreteInner_add_left {n ℓ : ℕ} (k : (Fin (ℓ + 1) → Fin n) → ℝ)
    (ω₁ ω₂ η : DiscreteForm n ℓ) :
    discreteInner k (ω₁ + ω₂) η = discreteInner k ω₁ η + discreteInner k ω₂ η := by
  simp only [discreteInner_def, DiscreteForm.coe_add, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun idx _ ↦ by ring)

/-- Right additivity of the discrete inner product. -/
theorem discreteInner_add_right {n ℓ : ℕ} (k : (Fin (ℓ + 1) → Fin n) → ℝ)
    (ω η₁ η₂ : DiscreteForm n ℓ) :
    discreteInner k ω (η₁ + η₂) = discreteInner k ω η₁ + discreteInner k ω η₂ := by
  rw [discreteInner_comm, discreteInner_add_left, discreteInner_comm k η₁ ω,
    discreteInner_comm k η₂ ω]

/-- Left scalar linearity of the discrete inner product. -/
theorem discreteInner_smul_left {n ℓ : ℕ} (k : (Fin (ℓ + 1) → Fin n) → ℝ)
    (c : ℝ) (ω η : DiscreteForm n ℓ) :
    discreteInner k (c • ω) η = c * discreteInner k ω η := by
  simp only [discreteInner_def, DiscreteForm.coe_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ by ring

/-- Right scalar linearity of the discrete inner product. -/
theorem discreteInner_smul_right {n ℓ : ℕ} (k : (Fin (ℓ + 1) → Fin n) → ℝ)
    (c : ℝ) (ω η : DiscreteForm n ℓ) :
    discreteInner k ω (c • η) = c * discreteInner k ω η := by
  rw [discreteInner_comm, discreteInner_smul_left, discreteInner_comm]

@[simp] lemma discreteInner_zero_left {n ℓ : ℕ} (k : (Fin (ℓ + 1) → Fin n) → ℝ)
    (η : DiscreteForm n ℓ) : discreteInner k 0 η = 0 := by simp [discreteInner_def]

@[simp] lemma discreteInner_zero_right {n ℓ : ℕ} (k : (Fin (ℓ + 1) → Fin n) → ℝ)
    (ω : DiscreteForm n ℓ) : discreteInner k ω 0 = 0 := by simp [discreteInner_def]

@[simp] lemma discreteInner_neg_left {n ℓ : ℕ} (k : (Fin (ℓ + 1) → Fin n) → ℝ)
    (ω η : DiscreteForm n ℓ) : discreteInner k (-ω) η = -discreteInner k ω η := by
  simpa using discreteInner_smul_left k (-1) ω η

@[simp] lemma discreteInner_neg_right {n ℓ : ℕ} (k : (Fin (ℓ + 1) → Fin n) → ℝ)
    (ω η : DiscreteForm n ℓ) : discreteInner k ω (-η) = -discreteInner k ω η := by
  simpa using discreteInner_smul_right k (-1) ω η

/-- Left subtraction linearity of `discreteInner`. -/
lemma discreteInner_sub_left {n ℓ : ℕ} (k : (Fin (ℓ + 1) → Fin n) → ℝ)
    (ω₁ ω₂ η : DiscreteForm n ℓ) :
    discreteInner k (ω₁ - ω₂) η = discreteInner k ω₁ η - discreteInner k ω₂ η := by
  rw [sub_eq_add_neg, discreteInner_add_left, discreteInner_neg_left, sub_eq_add_neg]

/-- Right subtraction linearity of `discreteInner`. -/
lemma discreteInner_sub_right {n ℓ : ℕ} (k : (Fin (ℓ + 1) → Fin n) → ℝ)
    (ω η₁ η₂ : DiscreteForm n ℓ) :
    discreteInner k ω (η₁ - η₂) = discreteInner k ω η₁ - discreteInner k ω η₂ := by
  rw [sub_eq_add_neg, discreteInner_add_right, discreteInner_neg_right, sub_eq_add_neg]

/-- Nonnegativity of `discreteInner k ω ω` for nonnegative weights `k`. -/
theorem discreteInner_self_nonneg {n ℓ : ℕ} {k : (Fin (ℓ + 1) → Fin n) → ℝ}
    (hk : ∀ idx, 0 ≤ k idx) (ω : DiscreteForm n ℓ) : 0 ≤ discreteInner k ω ω := by
  rw [discreteInner_def]; refine mul_nonneg (by positivity) (Finset.sum_nonneg fun idx _ ↦ ?_)
  rw [mul_assoc]; exact mul_nonneg (hk idx) (mul_self_nonneg _)

/-- Positive-definiteness of `discreteInner k` for strictly positive weights `k`. -/
theorem discreteInner_self_eq_zero_iff {n ℓ : ℕ} {k : (Fin (ℓ + 1) → Fin n) → ℝ}
    (hk : ∀ idx, 0 < k idx) (ω : DiscreteForm n ℓ) :
    discreteInner k ω ω = 0 ↔ ω = 0 := by
  constructor
  · intro h; rw [discreteInner_def] at h
    have hsum : ∑ idx : Fin (ℓ + 1) → Fin n, k idx * ω.1 idx * ω.1 idx = 0 :=
      (mul_eq_zero.mp h).resolve_left (by positivity)
    have hall : ∀ idx ∈ (Finset.univ : Finset (Fin (ℓ + 1) → Fin n)),
        k idx * ω.1 idx * ω.1 idx = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun idx _ ↦ by
        rw [mul_assoc]; exact mul_nonneg (hk idx).le (mul_self_nonneg _)).mp hsum
    ext idx; have hidx := hall idx (Finset.mem_univ idx); rw [mul_assoc] at hidx
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp hidx).resolve_left (hk idx).ne')
  · rintro rfl; exact discreteInner_zero_left k 0

/-- Strict positivity of `discreteInner k ω ω` for nonzero `ω` and positive weights `k`. -/
theorem discreteInner_self_pos {n ℓ : ℕ} {k : (Fin (ℓ + 1) → Fin n) → ℝ}
    (hk : ∀ idx, 0 < k idx) {ω : DiscreteForm n ℓ} (hω : ω ≠ 0) :
    0 < discreteInner k ω ω :=
  lt_of_le_of_ne (discreteInner_self_nonneg (fun idx ↦ (hk idx).le) ω)
    (Ne.symm fun h ↦ hω ((discreteInner_self_eq_zero_iff hk ω).mp h))

private noncomputable def injEquivOrderEmbProdPerm (m n : ℕ) :
    {idx : Fin m → Fin n // Function.Injective idx} ≃ (Fin m ↪o Fin n) × Equiv.Perm (Fin m) := by
  classical
  refine
    { toFun := fun ⟨idx, hinj⟩ ↦
        let s : Finset (Fin n) := Finset.univ.image idx
        have hs : s.card = m := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        let σFun : Fin m → Fin m := fun i ↦
          (s.orderIsoOfFin hs).symm ⟨idx i, Finset.mem_image_of_mem idx (Finset.mem_univ i)⟩
        have hσinj : Function.Injective σFun := fun a b hab ↦
          hinj (congrArg Subtype.val ((s.orderIsoOfFin hs).symm.injective hab))
        ⟨s.orderEmbOfFin hs, Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσinj)⟩
      invFun := fun ⟨e, σ⟩ ↦ ⟨e ∘ σ, e.injective.comp σ.injective⟩
      left_inv := fun ⟨idx, hinj⟩ ↦ by
        apply Subtype.ext; funext i
        have hs : (Finset.univ.image idx).card = m := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        change (Finset.univ.image idx).orderEmbOfFin hs
          (((Finset.univ.image idx).orderIsoOfFin hs).symm
            ⟨idx i, Finset.mem_image_of_mem idx (Finset.mem_univ i)⟩) = idx i
        rw [← Finset.coe_orderIsoOfFin_apply]; simp
      right_inv := fun ⟨e, σ⟩ ↦ by
        have hinj : Function.Injective (e ∘ σ) := e.injective.comp σ.injective
        have hs : (Finset.univ.image (e ∘ σ)).card = m := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        have himg : Finset.univ.image (e ∘ σ) = Finset.univ.image e := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
          exact ⟨fun ⟨a, ha⟩ ↦ ⟨σ a, ha⟩, fun ⟨b, hb⟩ ↦ ⟨σ.symm b, by simp [hb]⟩⟩
        have he_fun : ⇑((Finset.univ.image (e ∘ σ)).orderEmbOfFin hs) = ⇑e :=
          (Finset.orderEmbOfFin_unique hs (fun i ↦ by
            rw [himg]; exact Finset.mem_image_of_mem e (Finset.mem_univ i)) e.strictMono).symm
        apply Prod.ext (RelEmbedding.ext (congrFun he_fun))
        refine Equiv.ext fun i ↦ e.injective ?_
        have h1 : ((Finset.univ.image (e ∘ σ)).orderEmbOfFin hs)
            (((Finset.univ.image (e ∘ σ)).orderIsoOfFin hs).symm
              ⟨(e ∘ σ) i, Finset.mem_image_of_mem (e ∘ σ) (Finset.mem_univ i)⟩) =
            e (σ i) := by rw [← Finset.coe_orderIsoOfFin_apply]; simp
        exact (congrFun he_fun _).symm.trans h1 }

/-- For symmetric weights `k`, the discrete inner product equals the sum over strictly increasing
vertex tuples `Fin (ℓ + 1) ↪o Fin n` without the `1 / (ℓ + 1)!` prefactor. -/
theorem discreteInner_eq_sum_orderEmbedding {n ℓ : ℕ}
    {k : (Fin (ℓ + 1) → Fin n) → ℝ} (hk : IsSymmetricWeight k)
    (ω η : DiscreteForm n ℓ) :
    discreteInner k ω η =
      ∑ e : Fin (ℓ + 1) ↪o Fin n, k e * ω.1 e * η.1 e := by
  classical
  rw [discreteInner_def]
  have hfilter : ∑ idx : Fin (ℓ + 1) → Fin n, k idx * ω.1 idx * η.1 idx =
      ∑ idx : {idx : Fin (ℓ + 1) → Fin n // Function.Injective idx},
        k idx.1 * ω.1 idx.1 * η.1 idx.1 := by
    have hsplit := Fintype.sum_subtype_add_sum_subtype
      (Function.Injective : (Fin (ℓ + 1) → Fin n) → Prop)
      (fun idx ↦ k idx * ω.1 idx * η.1 idx)
    have hzero : ∑ idx : {idx : Fin (ℓ + 1) → Fin n // ¬Function.Injective idx},
        k idx.1 * ω.1 idx.1 * η.1 idx.1 = 0 :=
      Finset.sum_eq_zero fun idx _ ↦ by
        rw [ω.2.apply_eq_zero_of_not_injective idx.2, mul_zero, zero_mul]
    linarith [hsplit, hzero]
  rw [hfilter]
  have hbij : ∑ idx : {idx : Fin (ℓ + 1) → Fin n // Function.Injective idx},
        k idx.1 * ω.1 idx.1 * η.1 idx.1 =
      ∑ p : (Fin (ℓ + 1) ↪o Fin n) × Equiv.Perm (Fin (ℓ + 1)),
        k (p.1 ∘ p.2) * ω.1 (p.1 ∘ p.2) * η.1 (p.1 ∘ p.2) := by
    refine Fintype.sum_equiv (injEquivOrderEmbProdPerm (ℓ + 1) n) _ _ fun idx ↦ ?_
    have hfun : ((injEquivOrderEmbProdPerm (ℓ + 1) n idx).1 ∘
        (injEquivOrderEmbProdPerm (ℓ + 1) n idx).2) = idx.1 :=
      congrArg Subtype.val ((injEquivOrderEmbProdPerm (ℓ + 1) n).left_inv idx)
    rw [hfun]
  rw [hbij, Fintype.sum_prod_type]
  have hterm : ∀ (e : Fin (ℓ + 1) ↪o Fin n) (σ : Equiv.Perm (Fin (ℓ + 1))),
      k (e ∘ σ) * ω.1 (e ∘ σ) * η.1 (e ∘ σ) = k e * ω.1 e * η.1 e := fun e σ ↦ by
    rw [hk σ e, discreteForm_apply_comp_perm ω σ e, discreteForm_apply_comp_perm η σ e]
    calc k e * ((Equiv.Perm.sign σ : ℝ) * ω.1 e) * ((Equiv.Perm.sign σ : ℝ) * η.1 e)
        = ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ)) * (k e * ω.1 e * η.1 e) := by ring
      _ = k e * ω.1 e * η.1 e := by rw [perm_sign_mul_self_real σ, one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hfac : ((ℓ + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hfac]

/-! ### Coboundary operator and cochain complex -/

/-- The alternating-sum formula defining the discrete coboundary operator `\delta_\ell`. -/
private def coboundaryFun {n ℓ : ℕ} (ω : (Fin (ℓ + 1) → Fin n) → ℝ) :
    (Fin (ℓ + 2) → Fin n) → ℝ :=
  fun idx ↦ ∑ j : Fin (ℓ + 2), (-1 : ℝ) ^ (j : ℕ) * ω (idx ∘ j.succAbove)

/-- The coboundary of an alternating form is alternating. -/
private lemma isAlternatingForm_coboundaryFun {n ℓ : ℕ}
    {ω : (Fin (ℓ + 1) → Fin n) → ℝ} (hω : IsAlternatingForm ω) :
    IsAlternatingForm (coboundaryFun ω) := by
  intro σ idx
  have hperm : ∀ j : Fin (ℓ + 2), ∃ τ : Equiv.Perm (Fin (ℓ + 1)),
      (σ ∘ j.succAbove) = (σ j).succAbove ∘ τ ∧
      (Equiv.Perm.sign τ : ℝ) * (-1 : ℝ) ^ (j : ℕ) =
        (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ ((σ j : ℕ)) := by
    intro j
    let p : Equiv.Perm (Fin (ℓ + 2)) := (σ j).cycleRange * σ * j.cycleRange.symm
    have hp0 : p 0 = 0 := by simp [p, Equiv.Perm.mul_apply]
    let τFun : Fin (ℓ + 1) → Fin (ℓ + 1) := fun a ↦
      (p a.succ).pred (fun hzero ↦ Fin.succ_ne_zero a (p.injective (hzero.trans hp0.symm)))
    have hτsucc : ∀ a : Fin (ℓ + 1), (τFun a).succ = p a.succ := fun a ↦ Fin.succ_pred _ _
    let τ : Equiv.Perm (Fin (ℓ + 1)) := Equiv.ofBijective τFun
      (Finite.injective_iff_bijective.mp fun a b hab ↦
        Fin.succ_injective _ (p.injective (by rw [← hτsucc a, ← hτsucc b, hab])))
    refine ⟨τ, ?_, ?_⟩
    · funext a; apply (σ j).cycleRange.injective
      change (σ j).cycleRange (σ (j.succAbove a)) = (σ j).cycleRange ((σ j).succAbove (τ a))
      rw [Fin.cycleRange_succAbove]
      change (σ j).cycleRange (σ (j.succAbove a)) = (τFun a).succ
      rw [hτsucc a]; simp [p, Equiv.Perm.mul_apply]
    · have hp_eq : p = Equiv.Perm.decomposeFin'Symm 0 τ := by
        ext x; refine Fin.cases ?_ (fun a ↦ ?_) x <;> simp [hp0, τ, hτsucc]
      have hsign_mul : Equiv.Perm.sign τ =
          Equiv.Perm.sign (σ j).cycleRange * Equiv.Perm.sign σ *
            Equiv.Perm.sign j.cycleRange.symm := by
        have h1 : Equiv.Perm.sign p = Equiv.Perm.sign τ := by
          rw [hp_eq, Equiv.Perm.sign_decomposeFin'Symm]; simp
        rw [← h1]; simp [p, map_mul]
      have hcast : (Equiv.Perm.sign τ : ℝ) =
          (-1 : ℝ) ^ (σ j : ℕ) * (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ (j : ℕ) := by
        have h1 : ((Equiv.Perm.sign τ : ℤ) : ℝ) =
            (((Equiv.Perm.sign (σ j).cycleRange * Equiv.Perm.sign σ *
              Equiv.Perm.sign j.cycleRange.symm : ℤˣ) : ℤ) : ℝ) := by
          exact_mod_cast congrArg Units.val hsign_mul
        simpa [Fin.sign_cycleRange] using h1
      rw [hcast]
      have hsq : ((-1 : ℝ) ^ (j : ℕ)) * ((-1 : ℝ) ^ (j : ℕ)) = 1 := by rw [← mul_pow]; norm_num
      calc (-1 : ℝ) ^ (σ j : ℕ) * (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ (j : ℕ) *
            (-1 : ℝ) ^ (j : ℕ)
          = (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ (σ j : ℕ) *
              (((-1 : ℝ) ^ (j : ℕ)) * ((-1 : ℝ) ^ (j : ℕ))) := by ring
        _ = (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ (σ j : ℕ) := by rw [hsq, mul_one]
  simp only [coboundaryFun, Finset.mul_sum]
  rw [← Fintype.sum_equiv σ (fun j ↦ (-1 : ℝ) ^ (j : ℕ) * ω ((idx ∘ σ) ∘ j.succAbove))
    (fun k ↦ (Equiv.Perm.sign σ : ℝ) * ((-1 : ℝ) ^ (k : ℕ) * ω (idx ∘ k.succAbove)))]
  intro j; obtain ⟨τ, hcomp, hsign⟩ := hperm j
  rw [Function.comp_assoc idx σ, hcomp, ← Function.comp_assoc, hω τ (idx ∘ (σ j).succAbove)]
  calc (-1 : ℝ) ^ (j : ℕ) * ((Equiv.Perm.sign τ : ℝ) * ω (idx ∘ (σ j).succAbove))
      = ((Equiv.Perm.sign τ : ℝ) * (-1 : ℝ) ^ (j : ℕ)) * ω (idx ∘ (σ j).succAbove) := by ring
    _ = (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ (σ j : ℕ) * ω (idx ∘ (σ j).succAbove) := by rw [hsign]
    _ = (Equiv.Perm.sign σ : ℝ) * ((-1 : ℝ) ^ (σ j : ℕ) * ω (idx ∘ (σ j).succAbove)) := by ring

/-- The discrete coboundary operator
`\delta_\ell : L^2_\wedge(V^{\ell+1}) \to L^2_\wedge(V^{\ell+2})`. -/
def coboundary {n ℓ : ℕ} : DiscreteForm n ℓ →ₗ[ℝ] DiscreteForm n (ℓ + 1) where
  toFun ω := ⟨coboundaryFun ω.1, isAlternatingForm_coboundaryFun ω.2⟩
  map_add' ω η := by ext idx; simp [coboundaryFun, mul_add, Finset.sum_add_distrib]
  map_smul' c ω := by
    ext idx; simp only [DiscreteForm.coe_smul, RingHom.id_apply, coboundaryFun, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

@[simp]
lemma coboundary_apply {n ℓ : ℕ} (ω : DiscreteForm n ℓ) (idx : Fin (ℓ + 2) → Fin n) :
    (coboundary ω).1 idx = ∑ j : Fin (ℓ + 2), (-1 : ℝ) ^ (j : ℕ) * ω.1 (idx ∘ j.succAbove) := (rfl)

/-- Cochain complex identity `\delta_{\ell+1} \circ \delta_\ell = 0`. -/
theorem coboundary_coboundary {n ℓ : ℕ} (ω : DiscreteForm n ℓ) :
    coboundary (coboundary ω) = 0 := by
  ext idx; simp only [coboundary_apply, DiscreteForm.coe_zero, Finset.mul_sum]
  let f : Fin (ℓ + 3) × Fin (ℓ + 2) → ℝ := fun p ↦
    (-1 : ℝ) ^ (p.1 : ℕ) * ((-1 : ℝ) ^ (p.2 : ℕ) * ω.1 ((idx ∘ p.1.succAbove) ∘ p.2.succAbove))
  change ∑ i : Fin (ℓ + 3), ∑ j : Fin (ℓ + 2), f (i, j) = 0
  rw [← Fintype.sum_prod_type']
  let sLT : Finset (Fin (ℓ + 3) × Fin (ℓ + 2)) := Finset.univ.filter fun p ↦ p.1 ≤ p.2.castSucc
  let sGE : Finset (Fin (ℓ + 3) × Fin (ℓ + 2)) := Finset.univ.filter fun p ↦ ¬(p.1 ≤ p.2.castSucc)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (ℓ + 3) × Fin (ℓ + 2) ↦
    p.1 ≤ p.2.castSucc)]
  have hbij : ∑ p ∈ sGE, f p = -∑ p ∈ sLT, f p := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun (p : Fin (ℓ + 3) × Fin (ℓ + 2)) (hp : p ∈ sGE) ↦
        (p.2.castSucc, p.1.pred (by
          intro h0; simp only [sGE, Finset.mem_filter, Finset.mem_univ, true_and, h0] at hp
          exact hp (Fin.zero_le _))))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
    · simp only [sGE, sLT, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp ⊢
      have hval : (p.2 : ℕ) < (p.1 : ℕ) := hp; change (p.2 : ℕ) ≤ (p.1 : ℕ) - 1; omega
    · simp only [sGE, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp₁ hp₂
      have hp1eq : p₁.1 = p₂.1 := by
        apply Fin.ext; have hval := congrArg Fin.val (congrArg Prod.snd h)
        simp only [Fin.val_pred] at hval
        have hlt1 : 0 < (p₁.1 : ℕ) := Nat.lt_of_le_of_lt (Nat.zero_le _) hp₁
        have hlt2 : 0 < (p₂.1 : ℕ) := Nat.lt_of_le_of_lt (Nat.zero_le _) hp₂; omega
      exact Prod.ext hp1eq (Fin.castSucc_injective _ (congrArg Prod.fst h))
    · simp only [sLT, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hqval : (q.1 : ℕ) ≤ (q.2 : ℕ) := hq
      refine ⟨(q.2.succ, q.1.castLT (lt_of_le_of_lt hqval q.2.2)), ?_, ?_⟩
      · simp only [sGE, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        change (q.1 : ℕ) < (q.2 : ℕ) + 1; omega
      · exact Prod.ext (Fin.ext rfl) (by simp)
    · simp only [sGE, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp
      have hne0 : p.1 ≠ 0 := fun h0 ↦ by simp [h0] at hp
      set j' : Fin (ℓ + 2) := p.1.pred hne0; have hsucc : j'.succ = p.1 := Fin.succ_pred p.1 hne0
      have hle : p.2 ≤ j' := by
        have hlt : (p.2 : ℕ) < (p.1 : ℕ) := hp; change (p.2 : ℕ) ≤ (p.1 : ℕ) - 1; omega
      have hcomp : (idx ∘ p.1.succAbove) ∘ p.2.succAbove =
          (idx ∘ p.2.castSucc.succAbove) ∘ j'.succAbove := by
        rw [Function.comp_assoc, Function.comp_assoc, ← hsucc, succAbove_succAbove_of_le hle]
      dsimp only [f]; rw [hcomp]
      have hval : (p.1 : ℕ) = (j' : ℕ) + 1 := by
        have := congrArg Fin.val hsucc; simpa using this.symm
      rw [hval, pow_succ, Fin.val_castSucc]; ring
  rw [show ∑ p ∈ sLT, f p + ∑ p ∈ sGE, f p = 0 by rw [hbij, add_neg_cancel]]

/-! ### Adjoint of the coboundary operator -/

/-- Explicit pointwise formula for the weighted adjoint `\delta_\ell^*` of the coboundary. -/
private noncomputable def coboundaryAdjFun {n ℓ : ℕ}
    (k : (Fin (ℓ + 1) → Fin n) → ℝ) (k' : (Fin (ℓ + 2) → Fin n) → ℝ)
    (ω : (Fin (ℓ + 2) → Fin n) → ℝ) : (Fin (ℓ + 1) → Fin n) → ℝ :=
  fun idx ↦ ∑ j : Fin n, (k' (Fin.cons j idx) / k idx) * ω (Fin.cons j idx)

/-- The adjoint formula preserves alternating forms whenever `k` and `k'` are symmetric. -/
private lemma isAlternatingForm_coboundaryAdjFun {n ℓ : ℕ}
    {k : (Fin (ℓ + 1) → Fin n) → ℝ} {k' : (Fin (ℓ + 2) → Fin n) → ℝ}
    (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    {ω : (Fin (ℓ + 2) → Fin n) → ℝ} (hω : IsAlternatingForm ω) :
    IsAlternatingForm (coboundaryAdjFun k k' ω) := by
  intro σ idx; simp only [coboundaryAdjFun, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let τ : Equiv.Perm (Fin (ℓ + 2)) := Equiv.Perm.decomposeFin'Symm 0 σ
  have hcons : Fin.cons j (idx ∘ σ) = Fin.cons j idx ∘ τ := by
    ext x; refine Fin.cases ?_ (fun a ↦ ?_) x <;> simp [τ]
  have hsign : (Equiv.Perm.sign τ : ℝ) = (Equiv.Perm.sign σ : ℝ) := by
    simp [τ, Equiv.Perm.sign_decomposeFin'Symm]
  rw [hcons, hk σ idx, hk' τ (Fin.cons j idx), hω τ (Fin.cons j idx), hsign]; ring

/-- The weighted adjoint `\delta_\ell^* : L^2_\wedge(V^{\ell+2}) \to L^2_\wedge(V^{\ell+1})`
of the discrete coboundary operator `\delta_\ell`. -/
noncomputable def coboundaryAdj {n ℓ : ℕ}
    (k : (Fin (ℓ + 1) → Fin n) → ℝ) (k' : (Fin (ℓ + 2) → Fin n) → ℝ)
    (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k') :
    DiscreteForm n (ℓ + 1) →ₗ[ℝ] DiscreteForm n ℓ where
  toFun ω := ⟨coboundaryAdjFun k k' ω.1, isAlternatingForm_coboundaryAdjFun hk hk' ω.2⟩
  map_add' ω η := by ext idx; simp [coboundaryAdjFun, mul_add, Finset.sum_add_distrib]
  map_smul' c ω := by
    ext idx; simp only [DiscreteForm.coe_smul, RingHom.id_apply, coboundaryAdjFun, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

@[simp]
lemma coboundaryAdj_apply {n ℓ : ℕ}
    (k : (Fin (ℓ + 1) → Fin n) → ℝ) (k' : (Fin (ℓ + 2) → Fin n) → ℝ)
    (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (ω : DiscreteForm n (ℓ + 1)) (idx : Fin (ℓ + 1) → Fin n) :
    (coboundaryAdj k k' hk hk' ω).1 idx =
      ∑ j : Fin n, (k' (Fin.cons j idx) / k idx) * ω.1 (Fin.cons j idx) := by rfl

/-- Exact adjoint identity `\langle \delta_\ell^* \omega, \eta \rangle_n =
\langle \omega, \delta_\ell \eta \rangle_n` for positive symmetric weights `k` and symmetric
weights `k'`. -/
theorem discreteInner_coboundaryAdj_left {n ℓ : ℕ}
    {k : (Fin (ℓ + 1) → Fin n) → ℝ} {k' : (Fin (ℓ + 2) → Fin n) → ℝ}
    (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k') (hk_pos : ∀ idx, 0 < k idx)
    (ω : DiscreteForm n (ℓ + 1)) (η : DiscreteForm n ℓ) :
    discreteInner k (coboundaryAdj k k' hk hk' ω) η = discreteInner k' ω (coboundary η) := by
  rw [discreteInner_def, discreteInner_def]
  have hlhs : ∑ idx : Fin (ℓ + 1) → Fin n,
        k idx * (coboundaryAdj k k' hk hk' ω).1 idx * η.1 idx =
      ∑ idx : Fin (ℓ + 2) → Fin n, k' idx * ω.1 idx * η.1 (idx ∘ Fin.succ) := by
    simp only [coboundaryAdj_apply, Finset.mul_sum, Finset.sum_mul]
    have hcancel : ∀ (idx : Fin (ℓ + 1) → Fin n) (j : Fin n),
        k idx * (k' (Fin.cons j idx) / k idx * ω.1 (Fin.cons j idx)) * η.1 idx =
          k' (Fin.cons j idx) * ω.1 (Fin.cons j idx) * η.1 idx := fun idx j ↦ by
      have hne : k idx ≠ 0 := (hk_pos idx).ne'; field_simp [hne]
    simp_rw [hcancel]; rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (finConsEquiv n (ℓ + 1)) _ _ fun p ↦ ?_
    have hsucc : Fin.cons p.1 p.2 ∘ Fin.succ = p.2 := by ext a; simp
    simp only [finConsEquiv, Equiv.coe_fn_mk, hsucc]
  have hrhs : ∑ idx : Fin (ℓ + 2) → Fin n, k' idx * ω.1 idx * (coboundary η).1 idx =
      ((ℓ + 2 : ℕ) : ℝ) *
        ∑ idx : Fin (ℓ + 2) → Fin n, k' idx * ω.1 idx * η.1 (idx ∘ Fin.succ) := by
    simp only [coboundary_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    have hconst : ∀ j : Fin (ℓ + 2), ∑ idx : Fin (ℓ + 2) → Fin n,
          k' idx * ω.1 idx * ((-1 : ℝ) ^ (j : ℕ) * η.1 (idx ∘ j.succAbove)) =
        ∑ idx : Fin (ℓ + 2) → Fin n, k' idx * ω.1 idx * η.1 (idx ∘ Fin.succ) := by
      intro j
      let e : (Fin (ℓ + 2) → Fin n) ≃ (Fin (ℓ + 2) → Fin n) :=
        Equiv.arrowCongr j.cycleRange (Equiv.refl (Fin n))
      refine Fintype.sum_equiv e _ _ fun idx ↦ ?_
      have he : e idx = idx ∘ j.cycleRange.symm := rfl
      rw [he, hk' j.cycleRange.symm idx, discreteForm_apply_comp_perm ω j.cycleRange.symm idx]
      have hcomp : (idx ∘ j.cycleRange.symm) ∘ Fin.succ = idx ∘ j.succAbove := by
        ext a; simp [Function.comp_apply]
      rw [hcomp, show (Equiv.Perm.sign j.cycleRange.symm : ℝ) = (-1 : ℝ) ^ (j : ℕ) by
        simp [Fin.sign_cycleRange]]
      ring
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
  rw [hlhs, hrhs]
  have hfac : ((ℓ + 1).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((ℓ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  change (((ℓ + 1).factorial : ℝ)⁻¹) *
      ∑ idx : Fin (ℓ + 2) → Fin n, k' idx * ω.1 idx * η.1 (idx ∘ Fin.succ) =
    (((ℓ + 2).factorial : ℝ)⁻¹) * (((ℓ + 2 : ℕ) : ℝ) *
      ∑ idx : Fin (ℓ + 2) → Fin n, k' idx * ω.1 idx * η.1 (idx ∘ Fin.succ))
  rw [show (((ℓ + 2).factorial : ℕ) : ℝ) = ((ℓ + 2 : ℕ) : ℝ) * ((ℓ + 1).factorial : ℝ) by
    rw [Nat.factorial_succ, Nat.cast_mul]]
  field_simp [hfac, h2]

/-- Symmetric version of the adjoint identity with `\delta_\ell^*` on the right. -/
theorem discreteInner_coboundaryAdj_right {n ℓ : ℕ}
    {k : (Fin (ℓ + 1) → Fin n) → ℝ} {k' : (Fin (ℓ + 2) → Fin n) → ℝ}
    (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k') (hk_pos : ∀ idx, 0 < k idx)
    (η : DiscreteForm n ℓ) (ω : DiscreteForm n (ℓ + 1)) :
    discreteInner k η (coboundaryAdj k k' hk hk' ω) = discreteInner k' (coboundary η) ω := by
  rw [discreteInner_comm, discreteInner_coboundaryAdj_left hk hk' hk_pos, discreteInner_comm]

/-! ### Hodge Laplacians and Hodge decomposition -/

/-- The up Hodge Laplacian `\mathscr{L}_\ell^{\mathrm{up}} = \delta_\ell^* \circ \delta_\ell`. -/
noncomputable def upHodgeLaplacian {n ℓ : ℕ}
    (k : (Fin (ℓ + 1) → Fin n) → ℝ) (k' : (Fin (ℓ + 2) → Fin n) → ℝ)
    (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k') :
    DiscreteForm n ℓ →ₗ[ℝ] DiscreteForm n ℓ :=
  (coboundaryAdj k k' hk hk').comp coboundary

@[simp] lemma upHodgeLaplacian_apply {n ℓ : ℕ}
    (k : (Fin (ℓ + 1) → Fin n) → ℝ) (k' : (Fin (ℓ + 2) → Fin n) → ℝ)
    (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k') (ω : DiscreteForm n ℓ) :
    upHodgeLaplacian k k' hk hk' ω = coboundaryAdj k k' hk hk' (coboundary ω) := by rfl

/-- The down Hodge Laplacian `\mathscr{L}_{\ell+1}^{\mathrm{down}} =
\delta_\ell \circ \delta_\ell^*` for degree `\ell + 1 \ge 1`. -/
noncomputable def downHodgeLaplacian {n ℓ : ℕ}
    (kPrev : (Fin (ℓ + 1) → Fin n) → ℝ) (k : (Fin (ℓ + 2) → Fin n) → ℝ)
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) :
    DiscreteForm n (ℓ + 1) →ₗ[ℝ] DiscreteForm n (ℓ + 1) :=
  coboundary.comp (coboundaryAdj kPrev k hkPrev hk)

@[simp] lemma downHodgeLaplacian_apply {n ℓ : ℕ}
    (kPrev : (Fin (ℓ + 1) → Fin n) → ℝ) (k : (Fin (ℓ + 2) → Fin n) → ℝ)
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) (ω : DiscreteForm n (ℓ + 1)) :
    downHodgeLaplacian kPrev k hkPrev hk ω =
      coboundary (coboundaryAdj kPrev k hkPrev hk ω) := by rfl

/-- The full Hodge Laplacian `\mathscr{L}_{\ell+1} = \mathscr{L}_{\ell+1}^{\mathrm{up}} +
\mathscr{L}_{\ell+1}^{\mathrm{down}}` on `(\ell + 1)`-forms. -/
noncomputable def fullHodgeLaplacian {n ℓ : ℕ}
    (kPrev : (Fin (ℓ + 1) → Fin n) → ℝ) (k : (Fin (ℓ + 2) → Fin n) → ℝ)
    (k' : (Fin (ℓ + 3) → Fin n) → ℝ)
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k') :
    DiscreteForm n (ℓ + 1) →ₗ[ℝ] DiscreteForm n (ℓ + 1) :=
  upHodgeLaplacian k k' hk hk' + downHodgeLaplacian kPrev k hkPrev hk

@[simp] lemma fullHodgeLaplacian_apply {n ℓ : ℕ}
    (kPrev : (Fin (ℓ + 1) → Fin n) → ℝ) (k : (Fin (ℓ + 2) → Fin n) → ℝ)
    (k' : (Fin (ℓ + 3) → Fin n) → ℝ)
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (ω : DiscreteForm n (ℓ + 1)) :
    fullHodgeLaplacian kPrev k k' hkPrev hk hk' ω =
      upHodgeLaplacian k k' hk hk' ω + downHodgeLaplacian kPrev k hkPrev hk ω := by rfl

/-- Dirichlet form identity for the up Hodge Laplacian:
`\langle \omega, \mathscr{L}_\ell^{\mathrm{up}} \eta \rangle_n =
\langle \delta_\ell \omega, \delta_\ell \eta \rangle_n`. -/
theorem discreteInner_upHodgeLaplacian_right {n ℓ : ℕ}
    {k : (Fin (ℓ + 1) → Fin n) → ℝ} {k' : (Fin (ℓ + 2) → Fin n) → ℝ}
    (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (hk_pos : ∀ idx, 0 < k idx) (ω η : DiscreteForm n ℓ) :
    discreteInner k ω (upHodgeLaplacian k k' hk hk' η) =
      discreteInner k' (coboundary ω) (coboundary η) :=
  discreteInner_coboundaryAdj_right hk hk' hk_pos ω (coboundary η)

/-- Self-adjointness of `upHodgeLaplacian`. -/
theorem upHodgeLaplacian_selfAdjoint {n ℓ : ℕ}
    {k : (Fin (ℓ + 1) → Fin n) → ℝ} {k' : (Fin (ℓ + 2) → Fin n) → ℝ}
    (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (hk_pos : ∀ idx, 0 < k idx) (ω η : DiscreteForm n ℓ) :
    discreteInner k (upHodgeLaplacian k k' hk hk' ω) η =
      discreteInner k ω (upHodgeLaplacian k k' hk hk' η) := by
  rw [discreteInner_comm, discreteInner_upHodgeLaplacian_right hk hk' hk_pos,
    discreteInner_comm, ← discreteInner_upHodgeLaplacian_right hk hk' hk_pos]

/-- Positive semi-definiteness of `upHodgeLaplacian`. -/
theorem upHodgeLaplacian_posSemidef {n ℓ : ℕ}
    {k : (Fin (ℓ + 1) → Fin n) → ℝ} {k' : (Fin (ℓ + 2) → Fin n) → ℝ}
    (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (hk_pos : ∀ idx, 0 < k idx) (hk'_nonneg : ∀ idx, 0 ≤ k' idx) (ω : DiscreteForm n ℓ) :
    0 ≤ discreteInner k ω (upHodgeLaplacian k k' hk hk' ω) := by
  rw [discreteInner_upHodgeLaplacian_right hk hk' hk_pos]
  exact discreteInner_self_nonneg hk'_nonneg (coboundary ω)

/-- Bilinear form identity for the down Hodge Laplacian:
`\langle \omega, \mathscr{L}_{\ell+1}^{\mathrm{down}} \eta \rangle_n =
\langle \delta_\ell^* \omega, \delta_\ell^* \eta \rangle_n`. -/
theorem discreteInner_downHodgeLaplacian_right {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k)
    (hkPrev_pos : ∀ idx, 0 < kPrev idx) (ω η : DiscreteForm n (ℓ + 1)) :
    discreteInner k ω (downHodgeLaplacian kPrev k hkPrev hk η) =
      discreteInner kPrev (coboundaryAdj kPrev k hkPrev hk ω)
        (coboundaryAdj kPrev k hkPrev hk η) :=
  (discreteInner_coboundaryAdj_left hkPrev hk hkPrev_pos ω
    (coboundaryAdj kPrev k hkPrev hk η)).symm

/-- Self-adjointness of `downHodgeLaplacian`. -/
theorem downHodgeLaplacian_selfAdjoint {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k)
    (hkPrev_pos : ∀ idx, 0 < kPrev idx) (ω η : DiscreteForm n (ℓ + 1)) :
    discreteInner k (downHodgeLaplacian kPrev k hkPrev hk ω) η =
      discreteInner k ω (downHodgeLaplacian kPrev k hkPrev hk η) := by
  rw [discreteInner_comm, discreteInner_downHodgeLaplacian_right hkPrev hk hkPrev_pos,
    discreteInner_comm, ← discreteInner_downHodgeLaplacian_right hkPrev hk hkPrev_pos]

/-- Positive semi-definiteness of `downHodgeLaplacian`. -/
theorem downHodgeLaplacian_posSemidef {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k)
    (hkPrev_pos : ∀ idx, 0 < kPrev idx) (ω : DiscreteForm n (ℓ + 1)) :
    0 ≤ discreteInner k ω (downHodgeLaplacian kPrev k hkPrev hk ω) := by
  rw [discreteInner_downHodgeLaplacian_right hkPrev hk hkPrev_pos]
  exact discreteInner_self_nonneg (fun idx ↦ (hkPrev_pos idx).le) _

/-- Self-adjointness of `fullHodgeLaplacian`. -/
theorem fullHodgeLaplacian_selfAdjoint {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    {k' : (Fin (ℓ + 3) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (hkPrev_pos : ∀ idx, 0 < kPrev idx) (hk_pos : ∀ idx, 0 < k idx)
    (ω η : DiscreteForm n (ℓ + 1)) :
    discreteInner k (fullHodgeLaplacian kPrev k k' hkPrev hk hk' ω) η =
      discreteInner k ω (fullHodgeLaplacian kPrev k k' hkPrev hk hk' η) := by
  simp only [fullHodgeLaplacian_apply, discreteInner_add_left, discreteInner_add_right]
  rw [upHodgeLaplacian_selfAdjoint hk hk' hk_pos,
    downHodgeLaplacian_selfAdjoint hkPrev hk hkPrev_pos]

/-- Positive semi-definiteness of `fullHodgeLaplacian`. -/
theorem fullHodgeLaplacian_posSemidef {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    {k' : (Fin (ℓ + 3) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (hkPrev_pos : ∀ idx, 0 < kPrev idx) (hk_pos : ∀ idx, 0 < k idx)
    (hk'_nonneg : ∀ idx, 0 ≤ k' idx) (ω : DiscreteForm n (ℓ + 1)) :
    0 ≤ discreteInner k ω (fullHodgeLaplacian kPrev k k' hkPrev hk hk' ω) := by
  rw [fullHodgeLaplacian_apply, discreteInner_add_right]
  exact add_nonneg (upHodgeLaplacian_posSemidef hk hk' hk_pos hk'_nonneg ω)
    (downHodgeLaplacian_posSemidef hkPrev hk hkPrev_pos ω)


end Papers.arxiv_2504_03427
