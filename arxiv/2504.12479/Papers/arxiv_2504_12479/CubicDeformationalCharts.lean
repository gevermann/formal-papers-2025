module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim Gritskov, Andrey Losev,
   "Perturbations vs deformations", arXiv:2504.12479 (v1), https://arxiv.org/abs/2504.12479v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12479.PolyTaylor

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cubic Deformational Charts (`arXiv:2504.12479v1`)

This module formalizes the $3$-fold deformational expansion in $\mathrm{Def}_{n,3}(\epsilon)$
and the third-order deformational chart ansatz `cubicDefAnsatz` from Section 2.2 of Maksim Gritskov
and Andrey Losev, *Perturbations vs. Deformations* (`arXiv:2504.12479v1`), proving both soundness
and completeness for any smooth hypersurface point $x_\star$ with
$\langle \partial F(x_\star), \partial F(x_\star) \rangle = 1$.

## Main declarations

- **Three-fold deformational decomposition**: `defRingBasisIdx0`, `defRingBasisIdx10`,
  `defRingBasisIdx11`, `defRingBasisIdx12`, `defRingBasisIdx201`, `defRingBasisIdx202`,
  `defRingBasisIdx212`, `defRingBasisIdx3`, `defRingThreeElem`, `coeff_defRingThreeElem`,
  `eq_defRingThreeElem`, `defRingThreeElem_eq_zero_iff`.
- **Cubic Taylor expansion in $\mathrm{Def}_{n,3}(\epsilon)$**:
  `defRing_mul_four_eq_zero_of_aug_eq_zero`, `defRing_aeval_add_eq_cubic_taylor`,
  `aeval_defRingThreeElem`.
- **Cubic deformational chart ansatz**: `cubicHessRem`, `cubicDefAnsatz`, `aug_cubicDefAnsatz`,
  `cubicDefAnsatz_eq_defRingThreeElem`, `aeval_cubicDefAnsatz_eq_zero`,
  `exists_cubicDefAnsatz_eq_of_aeval_eq_zero`, `exists_cubicDefAnsatz_eq_of_aeval_eq_zero'`.

## Source correspondence

- `main.tex` (`arXiv:2504.12479v1`): Section 2.2 (lines 186–192),
  eq. (189) (`cubicDefAnsatz`) and its soundness and completeness over
  $\mathrm{Def}_{n,3}(\epsilon)$.

## Formalization Notes

- None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_12479

/-! ### Section 1: Three-Fold Deformational Decomposition in `DefRing n 3 K` -/

/-- Basis index `(none, none, none)` for the scalar component of `DefRing n 3 K`. -/
def defRingBasisIdx0 (n : ℕ) : Fin 3 → Option (Fin n) := ![none, none, none]

/-- Basis index `(some α, none, none)` for $\epsilon_0^\alpha$ in `DefRing n 3 K`. -/
def defRingBasisIdx10 {n : ℕ} (α : Fin n) : Fin 3 → Option (Fin n) := ![some α, none, none]

/-- Basis index `(none, some α, none)` for $\epsilon_1^\alpha$ in `DefRing n 3 K`. -/
def defRingBasisIdx11 {n : ℕ} (α : Fin n) : Fin 3 → Option (Fin n) := ![none, some α, none]

/-- Basis index `(none, none, some α)` for $\epsilon_2^\alpha$ in `DefRing n 3 K`. -/
def defRingBasisIdx12 {n : ℕ} (α : Fin n) : Fin 3 → Option (Fin n) := ![none, none, some α]

/-- Basis index `(some α, some β, none)` for $\epsilon_0^\alpha \epsilon_1^\beta$ in
`DefRing n 3 K`. -/
def defRingBasisIdx201 {n : ℕ} (α β : Fin n) : Fin 3 → Option (Fin n) := ![some α, some β, none]

/-- Basis index `(some α, none, some β)` for $\epsilon_0^\alpha \epsilon_2^\beta$ in
`DefRing n 3 K`. -/
def defRingBasisIdx202 {n : ℕ} (α β : Fin n) : Fin 3 → Option (Fin n) := ![some α, none, some β]

/-- Basis index `(none, some α, some β)` for $\epsilon_1^\alpha \epsilon_2^\beta$ in
`DefRing n 3 K`. -/
def defRingBasisIdx212 {n : ℕ} (α β : Fin n) : Fin 3 → Option (Fin n) := ![none, some α, some β]

/-- Basis index `(some α, some β, some γ)` for
$\epsilon_0^\alpha \epsilon_1^\beta \epsilon_2^\gamma$ in `DefRing n 3 K`. -/
def defRingBasisIdx3 {n : ℕ} (α β γ : Fin n) : Fin 3 → Option (Fin n) :=
  ![some α, some β, some γ]

private theorem defRing_coeff_zero {n k : ℕ} {K : Type*} [CommRing K]
    (f : Fin k → Option (Fin n)) : DefRing.coeff f (0 : DefRing n k K) = 0 := by
  simpa using DefRing.coeff_smul f (0 : K) 0

private theorem defRing_coeff_sum {n k : ℕ} {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (f : Fin k → Option (Fin n)) (x : ι → DefRing n k K) :
    DefRing.coeff f (∑ j ∈ s, x j) = ∑ j ∈ s, DefRing.coeff f (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [defRing_coeff_zero]
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, DefRing.coeff_add, ih]

/-- Explicit decomposition of an element of `DefRing n 3 K` into scalar, linear, quadratic, and
cubic nilpotent components. -/
def defRingThreeElem {n : ℕ} {K : Type*} [CommRing K]
    (c₀ : K) (c₁₀ c₁₁ c₁₂ : Fin n → K) (c₂₀₁ c₂₀₂ c₂₁₂ : Fin n → Fin n → K)
    (c₃ : Fin n → Fin n → Fin n → K) : DefRing n 3 K :=
  algebraMap K (DefRing n 3 K) c₀ +
    ∑ α : Fin n, DefRing.eps 0 α * algebraMap K (DefRing n 3 K) (c₁₀ α) +
    ∑ α : Fin n, DefRing.eps 1 α * algebraMap K (DefRing n 3 K) (c₁₁ α) +
    ∑ α : Fin n, DefRing.eps 2 α * algebraMap K (DefRing n 3 K) (c₁₂ α) +
    ∑ α : Fin n, ∑ β : Fin n,
      DefRing.eps 0 α * DefRing.eps 1 β * algebraMap K (DefRing n 3 K) (c₂₀₁ α β) +
    ∑ α : Fin n, ∑ β : Fin n,
      DefRing.eps 0 α * DefRing.eps 2 β * algebraMap K (DefRing n 3 K) (c₂₀₂ α β) +
    ∑ α : Fin n, ∑ β : Fin n,
      DefRing.eps 1 α * DefRing.eps 2 β * algebraMap K (DefRing n 3 K) (c₂₁₂ α β) +
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
        algebraMap K (DefRing n 3 K) (c₃ α β γ)

@[simp]
theorem aug_defRingThreeElem {n : ℕ} {K : Type*} [CommRing K]
    (c₀ : K) (c₁₀ c₁₁ c₁₂ : Fin n → K) (c₂₀₁ c₂₀₂ c₂₁₂ : Fin n → Fin n → K)
    (c₃ : Fin n → Fin n → Fin n → K) :
    DefRing.aug (defRingThreeElem c₀ c₁₀ c₁₁ c₁₂ c₂₀₁ c₂₀₂ c₂₁₂ c₃) = c₀ := by
  simp [defRingThreeElem]

private theorem coeff_defRingThreeElem_apply {n : ℕ} {K : Type*} [CommRing K]
    (c₀ : K) (c₁₀ c₁₁ c₁₂ : Fin n → K) (c₂₀₁ c₂₀₂ c₂₁₂ : Fin n → Fin n → K)
    (c₃ : Fin n → Fin n → Fin n → K) (a₀ a₁ a₂ : Option (Fin n)) :
    DefRing.coeff ![a₀, a₁, a₂] (defRingThreeElem c₀ c₁₀ c₁₁ c₁₂ c₂₀₁ c₂₀₂ c₂₁₂ c₃) =
      (if a₀ = none ∧ a₁ = none ∧ a₂ = none then c₀ else 0) +
      (∑ α : Fin n, if a₀ = some α ∧ a₁ = none ∧ a₂ = none then c₁₀ α else 0) +
      (∑ α : Fin n, if a₀ = none ∧ a₁ = some α ∧ a₂ = none then c₁₁ α else 0) +
      (∑ α : Fin n, if a₀ = none ∧ a₁ = none ∧ a₂ = some α then c₁₂ α else 0) +
      (∑ α : Fin n, ∑ β : Fin n,
        if a₀ = some α ∧ a₁ = some β ∧ a₂ = none then c₂₀₁ α β else 0) +
      (∑ α : Fin n, ∑ β : Fin n,
        if a₀ = some α ∧ a₁ = none ∧ a₂ = some β then c₂₀₂ α β else 0) +
      (∑ α : Fin n, ∑ β : Fin n,
        if a₀ = none ∧ a₁ = some α ∧ a₂ = some β then c₂₁₂ α β else 0) +
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        if a₀ = some α ∧ a₁ = some β ∧ a₂ = some γ then c₃ α β γ else 0) := by
  have hb0 : (1 : DefRing n 3 K) = DefRing.basis n 3 K (defRingBasisIdx0 n) := by
    rw [DefRing.basis_apply, Fin.prod_univ_three]; simp [defRingBasisIdx0]
  have hb10 : ∀ α : Fin n, (DefRing.eps 0 α : DefRing n 3 K) =
      DefRing.basis n 3 K (defRingBasisIdx10 α) := fun α ↦ by
    rw [DefRing.basis_apply, Fin.prod_univ_three]; simp [defRingBasisIdx10]
  have hb11 : ∀ α : Fin n, (DefRing.eps 1 α : DefRing n 3 K) =
      DefRing.basis n 3 K (defRingBasisIdx11 α) := fun α ↦ by
    rw [DefRing.basis_apply, Fin.prod_univ_three]; simp [defRingBasisIdx11]
  have hb12 : ∀ α : Fin n, (DefRing.eps 2 α : DefRing n 3 K) =
      DefRing.basis n 3 K (defRingBasisIdx12 α) := fun α ↦ by
    rw [DefRing.basis_apply, Fin.prod_univ_three]; simp [defRingBasisIdx12]
  have hb201 : ∀ α β : Fin n, (DefRing.eps 0 α * DefRing.eps 1 β : DefRing n 3 K) =
      DefRing.basis n 3 K (defRingBasisIdx201 α β) := fun α β ↦ by
    rw [DefRing.basis_apply, Fin.prod_univ_three]; simp [defRingBasisIdx201]
  have hb202 : ∀ α β : Fin n, (DefRing.eps 0 α * DefRing.eps 2 β : DefRing n 3 K) =
      DefRing.basis n 3 K (defRingBasisIdx202 α β) := fun α β ↦ by
    rw [DefRing.basis_apply, Fin.prod_univ_three]; simp [defRingBasisIdx202]
  have hb212 : ∀ α β : Fin n, (DefRing.eps 1 α * DefRing.eps 2 β : DefRing n 3 K) =
      DefRing.basis n 3 K (defRingBasisIdx212 α β) := fun α β ↦ by
    rw [DefRing.basis_apply, Fin.prod_univ_three]; simp [defRingBasisIdx212]
  have hb3 : ∀ α β γ : Fin n,
      (DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ : DefRing n 3 K) =
      DefRing.basis n 3 K (defRingBasisIdx3 α β γ) := fun α β γ ↦ by
    rw [DefRing.basis_apply, Fin.prod_univ_three]; simp [defRingBasisIdx3]
  have hcm : ∀ (f : Fin 3 → Option (Fin n)) (x : DefRing n 3 K) (c : K),
      DefRing.coeff f (x * algebraMap K (DefRing n 3 K) c) = c * DefRing.coeff f x :=
    fun f x c ↦ by rw [mul_comm, ← Algebra.smul_def, DefRing.coeff_smul]
  have hcb : ∀ f g : Fin 3 → Option (Fin n),
      DefRing.coeff f (DefRing.basis n 3 K g) = if f = g then 1 else 0 := fun f g ↦ by
    split_ifs with h <;> [subst h; exact DefRing.coeff_basis_ne h]
    exact DefRing.coeff_basis_self f
  have hca : ∀ (f : Fin 3 → Option (Fin n)) (c : K),
      DefRing.coeff f (algebraMap K (DefRing n 3 K) c) =
        if f = defRingBasisIdx0 n then c else 0 := fun f c ↦ by
    rw [Algebra.algebraMap_eq_smul_one, DefRing.coeff_smul, hb0, hcb]; simp
  have hv : ∀ x₀ x₁ x₂ y₀ y₁ y₂ : Option (Fin n),
      (![x₀, x₁, x₂] : Fin 3 → Option (Fin n)) = ![y₀, y₁, y₂] ↔
        x₀ = y₀ ∧ x₁ = y₁ ∧ x₂ = y₂ :=
    fun x₀ x₁ x₂ y₀ y₁ y₂ ↦ ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩,
      by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  simp only [defRingThreeElem, DefRing.coeff_add, defRing_coeff_sum, hca, hcm]
  simp_rw [hb3, hb212, hb202, hb201, hb12, hb11, hb10]
  simp only [hcb, defRingBasisIdx0, defRingBasisIdx10, defRingBasisIdx11, defRingBasisIdx12,
    defRingBasisIdx201, defRingBasisIdx202, defRingBasisIdx212, defRingBasisIdx3, hv, mul_ite,
    mul_one, mul_zero]

/-- Coordinate extraction identities for `defRingThreeElem` across all $8$ sector types of
$\mathrm{Def}_{n,3}(\epsilon)$. -/
theorem coeff_defRingThreeElem {n : ℕ} {K : Type*} [CommRing K]
    (c₀ : K) (c₁₀ c₁₁ c₁₂ : Fin n → K) (c₂₀₁ c₂₀₂ c₂₁₂ : Fin n → Fin n → K)
    (c₃ : Fin n → Fin n → Fin n → K) :
    DefRing.coeff (defRingBasisIdx0 n)
      (defRingThreeElem c₀ c₁₀ c₁₁ c₁₂ c₂₀₁ c₂₀₂ c₂₁₂ c₃) = c₀ ∧
    (∀ α, DefRing.coeff (defRingBasisIdx10 α)
      (defRingThreeElem c₀ c₁₀ c₁₁ c₁₂ c₂₀₁ c₂₀₂ c₂₁₂ c₃) = c₁₀ α) ∧
    (∀ α, DefRing.coeff (defRingBasisIdx11 α)
      (defRingThreeElem c₀ c₁₀ c₁₁ c₁₂ c₂₀₁ c₂₀₂ c₂₁₂ c₃) = c₁₁ α) ∧
    (∀ α, DefRing.coeff (defRingBasisIdx12 α)
      (defRingThreeElem c₀ c₁₀ c₁₁ c₁₂ c₂₀₁ c₂₀₂ c₂₁₂ c₃) = c₁₂ α) ∧
    (∀ α β, DefRing.coeff (defRingBasisIdx201 α β)
      (defRingThreeElem c₀ c₁₀ c₁₁ c₁₂ c₂₀₁ c₂₀₂ c₂₁₂ c₃) = c₂₀₁ α β) ∧
    (∀ α β, DefRing.coeff (defRingBasisIdx202 α β)
      (defRingThreeElem c₀ c₁₀ c₁₁ c₁₂ c₂₀₁ c₂₀₂ c₂₁₂ c₃) = c₂₀₂ α β) ∧
    (∀ α β, DefRing.coeff (defRingBasisIdx212 α β)
      (defRingThreeElem c₀ c₁₀ c₁₁ c₁₂ c₂₀₁ c₂₀₂ c₂₁₂ c₃) = c₂₁₂ α β) ∧
    (∀ α β γ, DefRing.coeff (defRingBasisIdx3 α β γ)
      (defRingThreeElem c₀ c₁₀ c₁₁ c₁₂ c₂₀₁ c₂₀₂ c₂₁₂ c₃) = c₃ α β γ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp [defRingBasisIdx0, defRingBasisIdx10, defRingBasisIdx11, defRingBasisIdx12,
      defRingBasisIdx201, defRingBasisIdx202, defRingBasisIdx212, defRingBasisIdx3,
      coeff_defRingThreeElem_apply, ite_and, eq_comm]

/-- Canonical expansion of an arbitrary element `x : DefRing n 3 K` into `defRingThreeElem`. -/
theorem eq_defRingThreeElem {n : ℕ} {K : Type*} [CommRing K] (x : DefRing n 3 K) :
    x = defRingThreeElem
      (DefRing.coeff (defRingBasisIdx0 n) x)
      (fun α ↦ DefRing.coeff (defRingBasisIdx10 α) x)
      (fun α ↦ DefRing.coeff (defRingBasisIdx11 α) x)
      (fun α ↦ DefRing.coeff (defRingBasisIdx12 α) x)
      (fun α β ↦ DefRing.coeff (defRingBasisIdx201 α β) x)
      (fun α β ↦ DefRing.coeff (defRingBasisIdx202 α β) x)
      (fun α β ↦ DefRing.coeff (defRingBasisIdx212 α β) x)
      (fun α β γ ↦ DefRing.coeff (defRingBasisIdx3 α β γ) x) := by
  obtain ⟨h0c, h10c, h11c, h12c, h201c, h202c, h212c, h3c⟩ := coeff_defRingThreeElem
    (DefRing.coeff (defRingBasisIdx0 n) x)
    (fun α ↦ DefRing.coeff (defRingBasisIdx10 α) x)
    (fun α ↦ DefRing.coeff (defRingBasisIdx11 α) x)
    (fun α ↦ DefRing.coeff (defRingBasisIdx12 α) x)
    (fun α β ↦ DefRing.coeff (defRingBasisIdx201 α β) x)
    (fun α β ↦ DefRing.coeff (defRingBasisIdx202 α β) x)
    (fun α β ↦ DefRing.coeff (defRingBasisIdx212 α β) x)
    (fun α β γ ↦ DefRing.coeff (defRingBasisIdx3 α β γ) x)
  apply DefRing.ext_coeff; intro f
  have hf_eq : f = ![f 0, f 1, f 2] := by ext i; fin_cases i <;> rfl
  rcases h0 : f 0 with _ | α <;> rcases h1 : f 1 with _ | β <;> rcases h2 : f 2 with _ | γ
  · rw [hf_eq, show ![f 0, f 1, f 2] = defRingBasisIdx0 n by simp [defRingBasisIdx0, h0, h1, h2],
      h0c]
  · rw [hf_eq, show ![f 0, f 1, f 2] = defRingBasisIdx12 γ by
      simp [defRingBasisIdx12, h0, h1, h2], h12c]
  · rw [hf_eq, show ![f 0, f 1, f 2] = defRingBasisIdx11 β by
      simp [defRingBasisIdx11, h0, h1, h2], h11c]
  · rw [hf_eq, show ![f 0, f 1, f 2] = defRingBasisIdx212 β γ by
      simp [defRingBasisIdx212, h0, h1, h2], h212c]
  · rw [hf_eq, show ![f 0, f 1, f 2] = defRingBasisIdx10 α by
      simp [defRingBasisIdx10, h0, h1, h2], h10c]
  · rw [hf_eq, show ![f 0, f 1, f 2] = defRingBasisIdx202 α γ by
      simp [defRingBasisIdx202, h0, h1, h2], h202c]
  · rw [hf_eq, show ![f 0, f 1, f 2] = defRingBasisIdx201 α β by
      simp [defRingBasisIdx201, h0, h1, h2], h201c]
  · rw [hf_eq, show ![f 0, f 1, f 2] = defRingBasisIdx3 α β γ by
      simp [defRingBasisIdx3, h0, h1, h2], h3c]

/-- Vanishing criterion for `defRingThreeElem`: all $8$ component families must vanish. -/
theorem defRingThreeElem_eq_zero_iff {n : ℕ} {K : Type*} [CommRing K]
    (c₀ : K) (c₁₀ c₁₁ c₁₂ : Fin n → K) (c₂₀₁ c₂₀₂ c₂₁₂ : Fin n → Fin n → K)
    (c₃ : Fin n → Fin n → Fin n → K) :
    defRingThreeElem c₀ c₁₀ c₁₁ c₁₂ c₂₀₁ c₂₀₂ c₂₁₂ c₃ = 0 ↔
      c₀ = 0 ∧ (∀ α, c₁₀ α = 0) ∧ (∀ α, c₁₁ α = 0) ∧ (∀ α, c₁₂ α = 0) ∧
        (∀ α β, c₂₀₁ α β = 0) ∧ (∀ α β, c₂₀₂ α β = 0) ∧ (∀ α β, c₂₁₂ α β = 0) ∧
        (∀ α β γ, c₃ α β γ = 0) := by
  obtain ⟨h0c, h10c, h11c, h12c, h201c, h202c, h212c, h3c⟩ :=
    coeff_defRingThreeElem c₀ c₁₀ c₁₁ c₁₂ c₂₀₁ c₂₀₂ c₂₁₂ c₃
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [h0c, defRing_coeff_zero] using congrArg (DefRing.coeff (defRingBasisIdx0 n)) h
  · intro α
    simpa [h10c, defRing_coeff_zero] using congrArg (DefRing.coeff (defRingBasisIdx10 α)) h
  · intro α
    simpa [h11c, defRing_coeff_zero] using congrArg (DefRing.coeff (defRingBasisIdx11 α)) h
  · intro α
    simpa [h12c, defRing_coeff_zero] using congrArg (DefRing.coeff (defRingBasisIdx12 α)) h
  · intro α β
    simpa [h201c, defRing_coeff_zero] using congrArg (DefRing.coeff (defRingBasisIdx201 α β)) h
  · intro α β
    simpa [h202c, defRing_coeff_zero] using congrArg (DefRing.coeff (defRingBasisIdx202 α β)) h
  · intro α β
    simpa [h212c, defRing_coeff_zero] using congrArg (DefRing.coeff (defRingBasisIdx212 α β)) h
  · intro α β γ
    simpa [h3c, defRing_coeff_zero] using congrArg (DefRing.coeff (defRingBasisIdx3 α β γ)) h
  · rintro ⟨rfl, h10, h11, h12, h201, h202, h212, h3⟩
    have e10 : c₁₀ = 0 := funext h10; have e11 : c₁₁ = 0 := funext h11
    have e12 : c₁₂ = 0 := funext h12
    have e201 : c₂₀₁ = 0 := funext fun α ↦ funext (h201 α)
    have e202 : c₂₀₂ = 0 := funext fun α ↦ funext (h202 α)
    have e212 : c₂₁₂ = 0 := funext fun α ↦ funext (h212 α)
    have e3 : c₃ = 0 := funext fun α ↦ funext fun β ↦ funext (h3 α β)
    subst e10; subst e11; subst e12; subst e201; subst e202; subst e212; subst e3
    simp [defRingThreeElem]

/-! ### Section 2: Cubic Taylor Expansion of `F(p(ε))` in `DefRing n 3 K` -/

/-- Every $4$-fold product of elements in the augmentation ideal of $\mathrm{Def}_{n,3}(\epsilon)$
vanishes. -/
theorem defRing_mul_four_eq_zero_of_aug_eq_zero {n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    {x₀ x₁ x₂ x₃ : DefRing n 3 K} (h₀ : DefRing.aug x₀ = 0) (h₁ : DefRing.aug x₁ = 0)
    (h₂ : DefRing.aug x₂ = 0) (h₃ : DefRing.aug x₃ = 0) :
    x₀ * x₁ * x₂ * x₃ = 0 :=
  mul_four_eq_zero_of_pow_four DefRing.aug (fun _ h ↦ DefRing.pow_eq_zero_of_aug_eq_zero h)
    h₀ h₁ h₂ h₃

/-- Exact cubic Taylor expansion in $\mathrm{Def}_{n,3}(\epsilon)$ around $x_\star \in K^N$. -/
theorem defRing_aeval_add_eq_cubic_taylor {N n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (p : Fin N → DefRing n 3 K)
    (hp : ∀ a : Fin N, DefRing.aug (p a) = xStar a) :
    MvPolynomial.aeval p F =
      algebraMap K (DefRing n 3 K) (MvPolynomial.eval xStar F) +
        dotProd (polyGradAlg F (fun a ↦ algebraMap K (DefRing n 3 K) (xStar a)))
          (fun a ↦ p a - algebraMap K (DefRing n 3 K) (xStar a)) +
        algebraMap ℚ K (1 / 2 : ℚ) •
          polyHessAlg F (fun a ↦ algebraMap K (DefRing n 3 K) (xStar a))
            (fun a ↦ p a - algebraMap K (DefRing n 3 K) (xStar a))
            (fun a ↦ p a - algebraMap K (DefRing n 3 K) (xStar a)) +
        algebraMap ℚ K (1 / 6 : ℚ) •
          polyThirdDerivAlg F (fun a ↦ algebraMap K (DefRing n 3 K) (xStar a))
            (fun a ↦ p a - algebraMap K (DefRing n 3 K) (xStar a))
            (fun a ↦ p a - algebraMap K (DefRing n 3 K) (xStar a))
            (fun a ↦ p a - algebraMap K (DefRing n 3 K) (xStar a)) := by
  have hp_eq : p = fun a ↦ algebraMap K (DefRing n 3 K) (xStar a) +
      (p a - algebraMap K (DefRing n 3 K) (xStar a)) := by ext a; ring
  have hdx : ∀ a : Fin N, DefRing.aug (p a - algebraMap K (DefRing n 3 K) (xStar a)) = 0 :=
    fun a ↦ by simp [hp a]
  conv_lhs => rw [hp_eq]
  exact aeval_add_eq_cubic_taylor F xStar _ fun a b c d ↦
    defRing_mul_four_eq_zero_of_aug_eq_zero (hdx a) (hdx b) (hdx c) (hdx d)

private theorem dotProd_sum_mul_algebraMap {N n : ℕ} {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] (u : Fin N → K) (c : Fin n → R) (v : Fin n → Fin N → K) :
    dotProd (fun a ↦ algebraMap K R (u a))
      (fun a ↦ ∑ α : Fin n, c α * algebraMap K R (v α a)) =
      ∑ α : Fin n, c α * algebraMap K R (dotProd u (v α)) := by
  rw [show (fun a ↦ ∑ α : Fin n, c α * algebraMap K R (v α a)) =
    ∑ α : Fin n, fun a ↦ c α * algebraMap K R (v α a) by ext a; simp, dotProd_sum_right]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [dotProd_def, map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private theorem polyHessAlg_sum_mul_algebraMap {N n : ℕ} {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] (F : MvPolynomial (Fin N) K) (xStar : Fin N → K)
    (c₁ c₂ : Fin n → R) (v₁ v₂ : Fin n → Fin N → K) :
    polyHessAlg F (fun a ↦ algebraMap K R (xStar a))
      (fun a ↦ ∑ α : Fin n, c₁ α * algebraMap K R (v₁ α a))
      (fun a ↦ ∑ β : Fin n, c₂ β * algebraMap K R (v₂ β a)) =
      ∑ α : Fin n, ∑ β : Fin n,
        c₁ α * c₂ β * algebraMap K R (polyHess F xStar (v₁ α) (v₂ β)) := by
  rw [show (fun a ↦ ∑ α : Fin n, c₁ α * algebraMap K R (v₁ α a)) =
    ∑ α : Fin n, fun a ↦ c₁ α * algebraMap K R (v₁ α a) by ext a; simp,
    show (fun a ↦ ∑ β : Fin n, c₂ β * algebraMap K R (v₂ β a)) =
    ∑ β : Fin n, fun a ↦ c₂ β * algebraMap K R (v₂ β a) by ext a; simp, polyHessAlg_sum_left]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [polyHessAlg_sum_right]
  exact Finset.sum_congr rfl fun β _ ↦ polyHessAlg_mul_algebraMap F xStar _ _ _ _

private theorem polyThirdDerivAlg_sum_mul_algebraMap {N n : ℕ} {K R : Type*} [CommRing K]
    [CommRing R] [Algebra K R] (F : MvPolynomial (Fin N) K) (xStar : Fin N → K)
    (c₁ c₂ c₃ : Fin n → R) (v₁ v₂ v₃ : Fin n → Fin N → K) :
    polyThirdDerivAlg F (fun a ↦ algebraMap K R (xStar a))
      (fun a ↦ ∑ α : Fin n, c₁ α * algebraMap K R (v₁ α a))
      (fun a ↦ ∑ β : Fin n, c₂ β * algebraMap K R (v₂ β a))
      (fun a ↦ ∑ γ : Fin n, c₃ γ * algebraMap K R (v₃ γ a)) =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        c₁ α * c₂ β * c₃ γ * algebraMap K R (polyThirdDeriv F xStar (v₁ α) (v₂ β) (v₃ γ)) := by
  rw [show (fun a ↦ ∑ α : Fin n, c₁ α * algebraMap K R (v₁ α a)) =
    ∑ α : Fin n, fun a ↦ c₁ α * algebraMap K R (v₁ α a) by ext a; simp,
    show (fun a ↦ ∑ β : Fin n, c₂ β * algebraMap K R (v₂ β a)) =
    ∑ β : Fin n, fun a ↦ c₂ β * algebraMap K R (v₂ β a) by ext a; simp,
    show (fun a ↦ ∑ γ : Fin n, c₃ γ * algebraMap K R (v₃ γ a)) =
    ∑ γ : Fin n, fun a ↦ c₃ γ * algebraMap K R (v₃ γ a) by ext a; simp,
    polyThirdDerivAlg_sum_left]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [polyThirdDerivAlg_sum_mid]
  refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [polyThirdDerivAlg_sum_right]
  exact Finset.sum_congr rfl fun γ _ ↦ polyThirdDerivAlg_mul_algebraMap F xStar _ _ _ _ _ _

private theorem polyHessAlg_eps_pair_eq_zero {N n : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (i : Fin 3)
    (v₁ v₂ : Fin n → Fin N → K) :
    polyHessAlg F (fun a ↦ algebraMap K (DefRing n 3 K) (xStar a))
      (fun a ↦ ∑ α : Fin n, DefRing.eps i α * algebraMap K (DefRing n 3 K) (v₁ α a))
      (fun a ↦ ∑ β : Fin n, DefRing.eps i β * algebraMap K (DefRing n 3 K) (v₂ β a)) = 0 := by
  rw [polyHessAlg_sum_mul_algebraMap]; simp [DefRing.eps_mul_eps]

private theorem polyHessAlg_eps_double {N n : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (i : Fin 3)
    (c : Fin n → Fin n → DefRing n 3 K) (v₁ : Fin n → Fin N → K)
    (v₂ : Fin n → Fin n → Fin N → K) :
    polyHessAlg F (fun a ↦ algebraMap K (DefRing n 3 K) (xStar a))
      (fun a ↦ ∑ α : Fin n, DefRing.eps i α * algebraMap K (DefRing n 3 K) (v₁ α a))
      (fun a ↦ ∑ β : Fin n, ∑ γ : Fin n,
        c β γ * algebraMap K (DefRing n 3 K) (v₂ β γ a)) =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        DefRing.eps i α * c β γ *
          algebraMap K (DefRing n 3 K) (polyHess F xStar (v₁ α) (v₂ β γ)) := by
  rw [show (fun a ↦ ∑ α : Fin n, DefRing.eps i α * algebraMap K (DefRing n 3 K) (v₁ α a)) =
    ∑ α : Fin n, fun a ↦ DefRing.eps i α * algebraMap K (DefRing n 3 K) (v₁ α a) by ext a; simp,
    show (fun a ↦ ∑ β : Fin n, ∑ γ : Fin n, c β γ * algebraMap K (DefRing n 3 K) (v₂ β γ a)) =
    ∑ β : Fin n, ∑ γ : Fin n, fun a ↦ c β γ * algebraMap K (DefRing n 3 K) (v₂ β γ a) by
      ext a; simp, polyHessAlg_sum_left]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [polyHessAlg_sum_right]
  refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [polyHessAlg_sum_right]
  exact Finset.sum_congr rfl fun γ _ ↦ polyHessAlg_mul_algebraMap F xStar _ _ _ _

private theorem eps2_mul_two_aug_eq_zero {n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (i j : Fin 3) (c : Fin n → Fin n → DefRing n 3 K) {y z : DefRing n 3 K}
    (hy : DefRing.aug y = 0) (hz : DefRing.aug z = 0) :
    (∑ α : Fin n, ∑ β : Fin n, DefRing.eps i α * DefRing.eps j β * c α β) * y * z = 0 := by
  simp_rw [Finset.sum_mul]
  exact Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ by
    rw [show DefRing.eps i α * DefRing.eps j β * c α β * y * z =
      (DefRing.eps i α * DefRing.eps j β * y * z) * c α β by ring,
      defRing_mul_four_eq_zero_of_aug_eq_zero (DefRing.aug_eps i α) (DefRing.aug_eps j β) hy hz,
      zero_mul]

private theorem eps3_mul_aug_eq_zero {n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (i j k : Fin 3) (c : Fin n → Fin n → Fin n → DefRing n 3 K) {y : DefRing n 3 K}
    (hy : DefRing.aug y = 0) :
    (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps i α * DefRing.eps j β * DefRing.eps k γ * c α β γ) * y = 0 := by
  simp_rw [Finset.sum_mul]
  exact Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun γ _ ↦ by
    rw [show DefRing.eps i α * DefRing.eps j β * DefRing.eps k γ * c α β γ * y =
      (DefRing.eps i α * DefRing.eps j β * DefRing.eps k γ * y) * c α β γ by ring,
      defRing_mul_four_eq_zero_of_aug_eq_zero (DefRing.aug_eps i α) (DefRing.aug_eps j β)
        (DefRing.aug_eps k γ) hy, zero_mul]

/-- Exact evaluation of $F$ on any $3$-fold deformational expansion `defRingThreeElem` around
$x_\star \in K^N$. -/
theorem aeval_defRingThreeElem {N n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (s t u : Fin n → Fin N → K)
    (M₀₁ M₀₂ M₁₂ : Fin n → Fin n → Fin N → K) (N₃ : Fin n → Fin n → Fin n → Fin N → K) :
    MvPolynomial.aeval (fun a ↦ defRingThreeElem (xStar a) (fun α ↦ s α a) (fun α ↦ t α a)
      (fun α ↦ u α a) (fun α β ↦ M₀₁ α β a) (fun α β ↦ M₀₂ α β a) (fun α β ↦ M₁₂ α β a)
      (fun α β γ ↦ N₃ α β γ a)) F =
      defRingThreeElem
        (MvPolynomial.eval xStar F)
        (fun α ↦ dotProd (polyGrad F xStar) (s α))
        (fun α ↦ dotProd (polyGrad F xStar) (t α))
        (fun α ↦ dotProd (polyGrad F xStar) (u α))
        (fun α β ↦ dotProd (polyGrad F xStar) (M₀₁ α β) + polyHess F xStar (s α) (t β))
        (fun α β ↦ dotProd (polyGrad F xStar) (M₀₂ α β) + polyHess F xStar (s α) (u β))
        (fun α β ↦ dotProd (polyGrad F xStar) (M₁₂ α β) + polyHess F xStar (t α) (u β))
        (fun α β γ ↦ dotProd (polyGrad F xStar) (N₃ α β γ) +
          polyHess F xStar (s α) (M₁₂ β γ) +
          polyHess F xStar (t β) (M₀₂ α γ) +
          polyHess F xStar (u γ) (M₀₁ α β) +
          polyThirdDeriv F xStar (s α) (t β) (u γ)) := by
  let R := DefRing n 3 K
  let p : Fin N → R := fun a ↦ defRingThreeElem (xStar a) (fun α ↦ s α a) (fun α ↦ t α a)
    (fun α ↦ u α a) (fun α β ↦ M₀₁ α β a) (fun α β ↦ M₀₂ α β a) (fun α β ↦ M₁₂ α β a)
    (fun α β γ ↦ N₃ α β γ a)
  have hp_aug : ∀ a : Fin N, DefRing.aug (p a) = xStar a := fun a ↦ aug_defRingThreeElem ..
  rw [defRing_aeval_add_eq_cubic_taylor F xStar p hp_aug]
  let r : Fin N → DefRing n 3 K := fun a ↦ algebraMap K (DefRing n 3 K) (xStar a)
  let d₀ : Fin N → DefRing n 3 K :=
    fun a ↦ ∑ α : Fin n, DefRing.eps 0 α * algebraMap K (DefRing n 3 K) (s α a)
  let d₁ : Fin N → DefRing n 3 K :=
    fun a ↦ ∑ α : Fin n, DefRing.eps 1 α * algebraMap K (DefRing n 3 K) (t α a)
  let d₂ : Fin N → DefRing n 3 K :=
    fun a ↦ ∑ α : Fin n, DefRing.eps 2 α * algebraMap K (DefRing n 3 K) (u α a)
  let d₀₁ : Fin N → DefRing n 3 K := fun a ↦
    ∑ α : Fin n, ∑ β : Fin n,
      DefRing.eps 0 α * DefRing.eps 1 β * algebraMap K (DefRing n 3 K) (M₀₁ α β a)
  let d₀₂ : Fin N → DefRing n 3 K := fun a ↦
    ∑ α : Fin n, ∑ β : Fin n,
      DefRing.eps 0 α * DefRing.eps 2 β * algebraMap K (DefRing n 3 K) (M₀₂ α β a)
  let d₁₂ : Fin N → DefRing n 3 K := fun a ↦
    ∑ α : Fin n, ∑ β : Fin n,
      DefRing.eps 1 α * DefRing.eps 2 β * algebraMap K (DefRing n 3 K) (M₁₂ α β a)
  let d₃ : Fin N → DefRing n 3 K := fun a ↦ ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
    DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
      algebraMap K (DefRing n 3 K) (N₃ α β γ a)
  let dx₁ : Fin N → DefRing n 3 K := d₀ + d₁ + d₂
  let dx₂ : Fin N → DefRing n 3 K := d₀₁ + d₀₂ + d₁₂
  let dx : Fin N → DefRing n 3 K := fun a ↦ p a - r a
  have hdx_eq : dx = dx₁ + dx₂ + d₃ := by
    ext a; simp only [dx, dx₁, dx₂, d₀, d₁, d₂, d₀₁, d₀₂, d₁₂, d₃, p, r, defRingThreeElem,
      Pi.add_apply]; abel
  have haug_dx1 : ∀ a, DefRing.aug (dx₁ a) = 0 := fun a ↦ by simp [dx₁, d₀, d₁, d₂]
  have haug_dx2 : ∀ a, DefRing.aug (dx₂ a) = 0 := fun a ↦ by simp [dx₂, d₀₁, d₀₂, d₁₂]
  have haug_d3 : ∀ a, DefRing.aug (d₃ a) = 0 := fun a ↦ by simp [d₃]
  have hdx2_mul_two : ∀ (a : Fin N) {y z : DefRing n 3 K},
      DefRing.aug y = 0 → DefRing.aug z = 0 → dx₂ a * y * z = 0 := fun a y z hy hz ↦ by
    simp only [dx₂, Pi.add_apply, add_mul, d₀₁, d₀₂, d₁₂]
    rw [eps2_mul_two_aug_eq_zero 0 1 _ hy hz, eps2_mul_two_aug_eq_zero 0 2 _ hy hz,
      eps2_mul_two_aug_eq_zero 1 2 _ hy hz, zero_add, zero_add]
  have hd3_mul_one : ∀ (a : Fin N) {y : DefRing n 3 K},
      DefRing.aug y = 0 → d₃ a * y = 0 :=
    fun a y hy ↦ eps3_mul_aug_eq_zero 0 1 2 _ hy
  have hdx2_mul_dx2 : ∀ a b, dx₂ a * dx₂ b = 0 := fun a b ↦ by
    have hmul : ∀ (i j : Fin 3) (c : Fin n → Fin n → DefRing n 3 K),
        dx₂ a * (∑ α : Fin n, ∑ β : Fin n, DefRing.eps i α * DefRing.eps j β * c α β) = 0 :=
      fun i j c ↦ by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ by
          rw [show dx₂ a * (DefRing.eps i α * DefRing.eps j β * c α β) =
            (dx₂ a * DefRing.eps i α * DefRing.eps j β) * c α β by ring,
            hdx2_mul_two a (DefRing.aug_eps i α) (DefRing.aug_eps j β), zero_mul]
    change dx₂ a * (d₀₁ b + d₀₂ b + d₁₂ b) = 0
    rw [mul_add, mul_add, hmul 0 1 _, hmul 0 2 _, hmul 1 2 _, add_zero, add_zero]
  have hkill_hess : ∀ u v : Fin N → DefRing n 3 K,
      (∀ i₁ i₂, u i₁ * v i₂ = 0) → polyHessAlg F r u v = 0 := fun u v huv ↦
    Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ by
      rw [mul_assoc, huv i₁ i₂, mul_zero]
  have hkill_third : ∀ u v w : Fin N → DefRing n 3 K,
      (∀ i₁ i₂ i₃, u i₁ * v i₂ * w i₃ = 0) → polyThirdDerivAlg F r u v w = 0 := fun u v w huvw ↦
    Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ Finset.sum_eq_zero fun i₃ _ ↦ by
      rw [show MvPolynomial.aeval r
        (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₃ F))) *
          u i₁ * v i₂ * w i₃ =
        MvPolynomial.aeval r
          (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₃ F))) *
          (u i₁ * v i₂ * w i₃) by ring, huvw i₁ i₂ i₃, mul_zero]
  have hgrad_dx : dotProd (polyGradAlg F r) dx =
      (∑ α : Fin n,
        DefRing.eps 0 α * algebraMap K (DefRing n 3 K) (dotProd (polyGrad F xStar) (s α))) +
      (∑ α : Fin n,
        DefRing.eps 1 α * algebraMap K (DefRing n 3 K) (dotProd (polyGrad F xStar) (t α))) +
      (∑ α : Fin n,
        DefRing.eps 2 α * algebraMap K (DefRing n 3 K) (dotProd (polyGrad F xStar) (u α))) +
      (∑ α : Fin n, ∑ β : Fin n, DefRing.eps 0 α * DefRing.eps 1 β *
        algebraMap K (DefRing n 3 K) (dotProd (polyGrad F xStar) (M₀₁ α β))) +
      (∑ α : Fin n, ∑ β : Fin n, DefRing.eps 0 α * DefRing.eps 2 β *
        algebraMap K (DefRing n 3 K) (dotProd (polyGrad F xStar) (M₀₂ α β))) +
      (∑ α : Fin n, ∑ β : Fin n, DefRing.eps 1 α * DefRing.eps 2 β *
        algebraMap K (DefRing n 3 K) (dotProd (polyGrad F xStar) (M₁₂ α β))) +
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, DefRing.eps 0 α * DefRing.eps 1 β *
        DefRing.eps 2 γ *
          algebraMap K (DefRing n 3 K) (dotProd (polyGrad F xStar) (N₃ α β γ))) := by
    have hdot2 : ∀ (i j : Fin 3) (M : Fin n → Fin n → Fin N → K),
        dotProd (fun a ↦ algebraMap K (DefRing n 3 K) (polyGrad F xStar a))
          (fun a ↦ ∑ α : Fin n, ∑ β : Fin n,
            DefRing.eps i α * DefRing.eps j β * algebraMap K (DefRing n 3 K) (M α β a)) =
          ∑ α : Fin n, ∑ β : Fin n, DefRing.eps i α * DefRing.eps j β *
            algebraMap K (DefRing n 3 K) (dotProd (polyGrad F xStar) (M α β)) := fun i j M ↦ by
      simp only [dotProd_def, map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    have hd3 : dotProd (fun a ↦ algebraMap K (DefRing n 3 K) (polyGrad F xStar a)) d₃ =
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, DefRing.eps 0 α * DefRing.eps 1 β *
          DefRing.eps 2 γ *
            algebraMap K (DefRing n 3 K) (dotProd (polyGrad F xStar) (N₃ α β γ)) := by
      dsimp only [d₃]
      simp only [dotProd_def, map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    rw [show polyGradAlg F r = fun a ↦ algebraMap K (DefRing n 3 K) (polyGrad F xStar a) from
      funext (polyGradAlg_algebraMap F xStar), hdx_eq]
    simp only [dx₁, dx₂, dotProd_add_right]
    rw [dotProd_sum_mul_algebraMap (polyGrad F xStar) (DefRing.eps 0) s,
      dotProd_sum_mul_algebraMap (polyGrad F xStar) (DefRing.eps 1) t,
      dotProd_sum_mul_algebraMap (polyGrad F xStar) (DefRing.eps 2) u,
      hdot2 0 1 M₀₁, hdot2 0 2 M₀₂, hdot2 1 2 M₁₂, hd3]; abel
  have hhess_dx : algebraMap ℚ K (1 / 2 : ℚ) • polyHessAlg F r dx dx =
      (∑ α : Fin n, ∑ β : Fin n,
        DefRing.eps 0 α * DefRing.eps 1 β *
          algebraMap K (DefRing n 3 K) (polyHess F xStar (s α) (t β))) +
      (∑ α : Fin n, ∑ β : Fin n,
        DefRing.eps 0 α * DefRing.eps 2 β *
          algebraMap K (DefRing n 3 K) (polyHess F xStar (s α) (u β))) +
      (∑ α : Fin n, ∑ β : Fin n,
        DefRing.eps 1 α * DefRing.eps 2 β *
          algebraMap K (DefRing n 3 K) (polyHess F xStar (t α) (u β))) +
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, DefRing.eps 0 α * DefRing.eps 1 β *
        DefRing.eps 2 γ * algebraMap K (DefRing n 3 K) (polyHess F xStar (s α) (M₁₂ β γ))) +
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, DefRing.eps 0 α * DefRing.eps 1 β *
        DefRing.eps 2 γ * algebraMap K (DefRing n 3 K) (polyHess F xStar (t β) (M₀₂ α γ))) +
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, DefRing.eps 0 α * DefRing.eps 1 β *
        DefRing.eps 2 γ * algebraMap K (DefRing n 3 K) (polyHess F xStar (u γ) (M₀₁ α β))) := by
    have hdx2_d3_sum : polyHessAlg F r (dx₂ + d₃) (dx₂ + d₃) = 0 := by
      have h1 := hkill_hess dx₂ dx₂ hdx2_mul_dx2
      have h2 := hkill_hess dx₂ d₃ fun a b ↦ by rw [mul_comm]; exact hd3_mul_one b (haug_dx2 a)
      have h3 := hkill_hess d₃ d₃ fun a b ↦ hd3_mul_one a (haug_d3 b)
      rw [polyHessAlg_add_left F r dx₂ d₃ (dx₂ + d₃), polyHessAlg_add_right F r dx₂ dx₂ d₃,
        polyHessAlg_add_right F r d₃ dx₂ d₃, h1, h2, polyHessAlg_symm F r d₃ dx₂, h2, h3,
        add_zero, add_zero]
    have hdx1_dx23 : polyHessAlg F r dx₁ (dx₂ + d₃) = polyHessAlg F r dx₁ dx₂ := by
      rw [polyHessAlg_add_right F r dx₁ dx₂ d₃,
        hkill_hess dx₁ d₃ fun a b ↦ by rw [mul_comm]; exact hd3_mul_one b (haug_dx1 a), add_zero]
    have hdx_split :
        polyHessAlg F r dx dx = polyHessAlg F r dx₁ dx₁ + 2 * polyHessAlg F r dx₁ dx₂ := by
      rw [hdx_eq, add_assoc dx₁ dx₂ d₃,
        polyHessAlg_add_left F r dx₁ (dx₂ + d₃) (dx₁ + (dx₂ + d₃)),
        polyHessAlg_add_right F r dx₁ dx₁ (dx₂ + d₃),
        polyHessAlg_add_right F r (dx₂ + d₃) dx₁ (dx₂ + d₃), hdx1_dx23,
        polyHessAlg_symm F r (dx₂ + d₃) dx₁, hdx1_dx23, hdx2_d3_sum, add_zero]; ring
    have hdx1_dx1 : polyHessAlg F r dx₁ dx₁ =
        2 * (polyHessAlg F r d₀ d₁ + polyHessAlg F r d₀ d₂ + polyHessAlg F r d₁ d₂) := by
      rw [show dx₁ = d₀ + d₁ + d₂ from rfl,
        polyHessAlg_add_left F r (d₀ + d₁) d₂ (d₀ + d₁ + d₂),
        polyHessAlg_add_left F r d₀ d₁ (d₀ + d₁ + d₂),
        polyHessAlg_add_right F r d₀ (d₀ + d₁) d₂, polyHessAlg_add_right F r d₀ d₀ d₁,
        polyHessAlg_add_right F r d₁ (d₀ + d₁) d₂, polyHessAlg_add_right F r d₁ d₀ d₁,
        polyHessAlg_add_right F r d₂ (d₀ + d₁) d₂, polyHessAlg_add_right F r d₂ d₀ d₁,
        polyHessAlg_eps_pair_eq_zero F xStar 0 s s, polyHessAlg_eps_pair_eq_zero F xStar 1 t t,
        polyHessAlg_eps_pair_eq_zero F xStar 2 u u, polyHessAlg_symm F r d₁ d₀,
        polyHessAlg_symm F r d₂ d₀, polyHessAlg_symm F r d₂ d₁]; ring
    have hkill_eps2 : ∀ (i : Fin 3) (c : Fin n → Fin n → DefRing n 3 K) (v₁ : Fin n → Fin N → K)
        (v₂ : Fin n → Fin n → Fin N → K), (∀ α β γ, DefRing.eps i α * c β γ = 0) →
        polyHessAlg F r
          (fun a ↦ ∑ α : Fin n, DefRing.eps i α * algebraMap K (DefRing n 3 K) (v₁ α a))
          (fun a ↦ ∑ β : Fin n, ∑ γ : Fin n,
            c β γ * algebraMap K (DefRing n 3 K) (v₂ β γ a)) = 0 :=
      fun i c v₁ v₂ hc ↦ by
        rw [polyHessAlg_eps_double]
        exact Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦
          Finset.sum_eq_zero fun γ _ ↦ by rw [hc α β γ, zero_mul]
    have hdx1_dx2 : polyHessAlg F r dx₁ dx₂ =
        polyHessAlg F r d₀ d₁₂ + polyHessAlg F r d₁ d₀₂ + polyHessAlg F r d₂ d₀₁ := by
      have z01 : polyHessAlg F r d₀ d₀₁ = 0 := hkill_eps2 0 _ s M₀₁ fun α β γ ↦ by
        rw [← mul_assoc, DefRing.eps_mul_eps, zero_mul]
      have z02 : polyHessAlg F r d₀ d₀₂ = 0 := hkill_eps2 0 _ s M₀₂ fun α β γ ↦ by
        rw [← mul_assoc, DefRing.eps_mul_eps, zero_mul]
      have z11 : polyHessAlg F r d₁ d₀₁ = 0 := hkill_eps2 1 _ t M₀₁ fun α β γ ↦ by
        rw [mul_left_comm, DefRing.eps_mul_eps, mul_zero]
      have z12 : polyHessAlg F r d₁ d₁₂ = 0 := hkill_eps2 1 _ t M₁₂ fun α β γ ↦ by
        rw [← mul_assoc, DefRing.eps_mul_eps, zero_mul]
      have z21 : polyHessAlg F r d₂ d₀₂ = 0 := hkill_eps2 2 _ u M₀₂ fun α β γ ↦ by
        rw [mul_left_comm, DefRing.eps_mul_eps, mul_zero]
      have z22 : polyHessAlg F r d₂ d₁₂ = 0 := hkill_eps2 2 _ u M₁₂ fun α β γ ↦ by
        rw [mul_left_comm, DefRing.eps_mul_eps, mul_zero]
      rw [show dx₁ = d₀ + d₁ + d₂ from rfl, show dx₂ = d₀₁ + d₀₂ + d₁₂ from rfl,
        polyHessAlg_add_left F r (d₀ + d₁) d₂ (d₀₁ + d₀₂ + d₁₂),
        polyHessAlg_add_left F r d₀ d₁ (d₀₁ + d₀₂ + d₁₂),
        polyHessAlg_add_right F r d₀ (d₀₁ + d₀₂) d₁₂, polyHessAlg_add_right F r d₀ d₀₁ d₀₂,
        polyHessAlg_add_right F r d₁ (d₀₁ + d₀₂) d₁₂, polyHessAlg_add_right F r d₁ d₀₁ d₀₂,
        polyHessAlg_add_right F r d₂ (d₀₁ + d₀₂) d₁₂, polyHessAlg_add_right F r d₂ d₀₁ d₀₂,
        z01, z02, z11, z12, z21, z22]; ring
    have h2 : algebraMap K (DefRing n 3 K) (algebraMap ℚ K (1 / 2 : ℚ)) * 2 = 1 := by
      rw [← map_ofNat (algebraMap K (DefRing n 3 K)) 2, ← map_mul,
        ← map_ofNat (algebraMap ℚ K) 2, ← map_mul,
        show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one, map_one]
    have hhalf : algebraMap ℚ K (1 / 2 : ℚ) • polyHessAlg F r dx dx =
        polyHessAlg F r d₀ d₁ + polyHessAlg F r d₀ d₂ + polyHessAlg F r d₁ d₂ +
          polyHessAlg F r d₀ d₁₂ + polyHessAlg F r d₁ d₀₂ + polyHessAlg F r d₂ d₀₁ := by
      rw [hdx_split, hdx1_dx1, hdx1_dx2, Algebra.smul_def]
      linear_combination (polyHessAlg F r d₀ d₁ + polyHessAlg F r d₀ d₂ + polyHessAlg F r d₁ d₂ +
        polyHessAlg F r d₀ d₁₂ + polyHessAlg F r d₁ d₀₂ + polyHessAlg F r d₂ d₀₁) * h2
    rw [hhalf, polyHessAlg_sum_mul_algebraMap F xStar (DefRing.eps 0) (DefRing.eps 1) s t,
      polyHessAlg_sum_mul_algebraMap F xStar (DefRing.eps 0) (DefRing.eps 2) s u,
      polyHessAlg_sum_mul_algebraMap F xStar (DefRing.eps 1) (DefRing.eps 2) t u,
      polyHessAlg_eps_double F xStar 0 _ s M₁₂, polyHessAlg_eps_double F xStar 1 _ t M₀₂,
      polyHessAlg_eps_double F xStar 2 _ u M₀₁]
    have ht02 : (∑ β : Fin n, ∑ α : Fin n, ∑ γ : Fin n,
        DefRing.eps 1 β * (DefRing.eps 0 α * DefRing.eps 2 γ) *
          algebraMap K (DefRing n 3 K) (polyHess F xStar (t β) (M₀₂ α γ))) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
            algebraMap K (DefRing n 3 K) (polyHess F xStar (t β) (M₀₂ α γ)) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun γ _ ↦ by ring
    have hu01 : (∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        DefRing.eps 2 γ * (DefRing.eps 0 α * DefRing.eps 1 β) *
          algebraMap K (DefRing n 3 K) (polyHess F xStar (u γ) (M₀₁ α β))) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
            algebraMap K (DefRing n 3 K) (polyHess F xStar (u γ) (M₀₁ α β)) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring
    rw [ht02, hu01]; simp_rw [mul_assoc (DefRing.eps 0 _)]
  have hthird_dx : algebraMap ℚ K (1 / 6 : ℚ) • polyThirdDerivAlg F r dx dx dx =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
          algebraMap K (DefRing n 3 K) (polyThirdDeriv F xStar (s α) (t β) (u γ)) := by
    have haug_tail : ∀ a, DefRing.aug (dx₂ a + d₃ a) = 0 := fun a ↦ by simp [haug_dx2 a, haug_d3 a]
    have htail_mul : ∀ (u₁ u₂ : Fin N → DefRing n 3 K), (∀ a, DefRing.aug (u₁ a) = 0) →
        (∀ a, DefRing.aug (u₂ a) = 0) → ∀ a b c, (dx₂ a + d₃ a) * u₁ b * u₂ c = 0 :=
      fun u₁ u₂ hu₁ hu₂ a b c ↦ by
        rw [add_mul, add_mul, hdx2_mul_two a (hu₁ b) (hu₂ c),
          hd3_mul_one a (hu₁ b), zero_mul, add_zero]
    have hthird_eq_dx1 : polyThirdDerivAlg F r dx dx dx = polyThirdDerivAlg F r dx₁ dx₁ dx₁ := by
      have h1 : ∀ u v : Fin N → DefRing n 3 K,
          (∀ a, DefRing.aug (u a) = 0) → (∀ a, DefRing.aug (v a) = 0) →
          polyThirdDerivAlg F r u v (dx₂ + d₃) = 0 := fun u v hu hv ↦
        hkill_third u v (dx₂ + d₃) fun a b c ↦ by
          change u a * v b * (dx₂ c + d₃ c) = 0
          rw [show u a * v b * (dx₂ c + d₃ c) = (dx₂ c + d₃ c) * u a * v b by ring]
          exact htail_mul u v hu hv c a b
      have h2 : ∀ u v : Fin N → DefRing n 3 K,
          (∀ a, DefRing.aug (u a) = 0) → (∀ a, DefRing.aug (v a) = 0) →
          polyThirdDerivAlg F r u (dx₂ + d₃) v = 0 := fun u v hu hv ↦
        (polyThirdDerivAlg_swap_23 F r u (dx₂ + d₃) v).trans (h1 u v hu hv)
      have h3 : ∀ u v : Fin N → DefRing n 3 K,
          (∀ a, DefRing.aug (u a) = 0) → (∀ a, DefRing.aug (v a) = 0) →
          polyThirdDerivAlg F r (dx₂ + d₃) u v = 0 := fun u v hu hv ↦
        (polyThirdDerivAlg_swap_12 F r (dx₂ + d₃) u v).trans (h2 u v hu hv)
      rw [hdx_eq, add_assoc dx₁ dx₂ d₃,
        polyThirdDerivAlg_add_left F r dx₁ (dx₂ + d₃) (dx₁ + (dx₂ + d₃)) (dx₁ + (dx₂ + d₃)),
        polyThirdDerivAlg_add_mid F r dx₁ dx₁ (dx₂ + d₃) (dx₁ + (dx₂ + d₃)),
        polyThirdDerivAlg_add_right F r dx₁ dx₁ dx₁ (dx₂ + d₃),
        polyThirdDerivAlg_add_right F r dx₁ (dx₂ + d₃) dx₁ (dx₂ + d₃),
        polyThirdDerivAlg_add_mid F r (dx₂ + d₃) dx₁ (dx₂ + d₃) (dx₁ + (dx₂ + d₃)),
        polyThirdDerivAlg_add_right F r (dx₂ + d₃) dx₁ dx₁ (dx₂ + d₃),
        polyThirdDerivAlg_add_right F r (dx₂ + d₃) (dx₂ + d₃) dx₁ (dx₂ + d₃),
        h1 dx₁ dx₁ haug_dx1 haug_dx1, h2 dx₁ dx₁ haug_dx1 haug_dx1,
        h1 dx₁ (dx₂ + d₃) haug_dx1 haug_tail, h3 dx₁ dx₁ haug_dx1 haug_dx1,
        h1 (dx₂ + d₃) dx₁ haug_tail haug_dx1, h2 (dx₂ + d₃) dx₁ haug_tail haug_dx1,
        h1 (dx₂ + d₃) (dx₂ + d₃) haug_tail haug_tail]; simp
    have hd_pair : ∀ (i : Fin 3) (v₁ v₂ : Fin n → Fin N → K) (a b : Fin N),
        (∑ α : Fin n, DefRing.eps i α * algebraMap K (DefRing n 3 K) (v₁ α a)) *
          (∑ β : Fin n, DefRing.eps i β * algebraMap K (DefRing n 3 K) (v₂ β b)) = 0 :=
      fun i v₁ v₂ a b ↦ by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ by
        rw [show DefRing.eps i α * algebraMap K (DefRing n 3 K) (v₁ α a) *
          (DefRing.eps i β * algebraMap K (DefRing n 3 K) (v₂ β b)) =
          (DefRing.eps i α * DefRing.eps i β) *
            (algebraMap K (DefRing n 3 K) (v₁ α a) *
              algebraMap K (DefRing n 3 K) (v₂ β b)) by ring,
          DefRing.eps_mul_eps, zero_mul]
    have hdx1_cube : polyThirdDerivAlg F r dx₁ dx₁ dx₁ =
        6 * polyThirdDerivAlg F r d₀ d₁ d₂ := by
      have hsame0 : ∀ w : Fin N → DefRing n 3 K,
          polyThirdDerivAlg F r d₀ d₀ w = 0 := fun w ↦
        hkill_third d₀ d₀ w fun a b c ↦ by rw [hd_pair 0 s s a b, zero_mul]
      have hsame1 : ∀ w : Fin N → DefRing n 3 K,
          polyThirdDerivAlg F r d₁ d₁ w = 0 := fun w ↦
        hkill_third d₁ d₁ w fun a b c ↦ by rw [hd_pair 1 t t a b, zero_mul]
      have hsame2 : ∀ w : Fin N → DefRing n 3 K,
          polyThirdDerivAlg F r d₂ d₂ w = 0 := fun w ↦
        hkill_third d₂ d₂ w fun a b c ↦ by rw [hd_pair 2 u u a b, zero_mul]
      have h13_0 : ∀ w, polyThirdDerivAlg F r d₀ w d₀ = 0 := fun w ↦
        (polyThirdDerivAlg_swap_23 F r d₀ w d₀).trans (hsame0 w)
      have h13_1 : ∀ w, polyThirdDerivAlg F r d₁ w d₁ = 0 := fun w ↦
        (polyThirdDerivAlg_swap_23 F r d₁ w d₁).trans (hsame1 w)
      have h13_2 : ∀ w, polyThirdDerivAlg F r d₂ w d₂ = 0 := fun w ↦
        (polyThirdDerivAlg_swap_23 F r d₂ w d₂).trans (hsame2 w)
      have h23_0 : ∀ w, polyThirdDerivAlg F r w d₀ d₀ = 0 := fun w ↦
        (polyThirdDerivAlg_swap_12 F r w d₀ d₀).trans (h13_0 w)
      have h23_1 : ∀ w, polyThirdDerivAlg F r w d₁ d₁ = 0 := fun w ↦
        (polyThirdDerivAlg_swap_12 F r w d₁ d₁).trans (h13_1 w)
      have h23_2 : ∀ w, polyThirdDerivAlg F r w d₂ d₂ = 0 := fun w ↦
        (polyThirdDerivAlg_swap_12 F r w d₂ d₂).trans (h13_2 w)
      have hsplit : ∀ x y z : Fin N → DefRing n 3 K,
          polyThirdDerivAlg F r (d₀ + d₁ + d₂) y z =
            polyThirdDerivAlg F r d₀ y z + polyThirdDerivAlg F r d₁ y z +
              polyThirdDerivAlg F r d₂ y z := fun x y z ↦ by
        rw [polyThirdDerivAlg_add_left F r (d₀ + d₁) d₂ y z,
          polyThirdDerivAlg_add_left F r d₀ d₁ y z]
      have hsplit2 : ∀ x z : Fin N → DefRing n 3 K,
          polyThirdDerivAlg F r x (d₀ + d₁ + d₂) z =
            polyThirdDerivAlg F r x d₀ z + polyThirdDerivAlg F r x d₁ z +
              polyThirdDerivAlg F r x d₂ z := fun x z ↦ by
        rw [polyThirdDerivAlg_add_mid F r x (d₀ + d₁) d₂ z,
          polyThirdDerivAlg_add_mid F r x d₀ d₁ z]
      have hsplit3 : ∀ x y : Fin N → DefRing n 3 K,
          polyThirdDerivAlg F r x y (d₀ + d₁ + d₂) =
            polyThirdDerivAlg F r x y d₀ + polyThirdDerivAlg F r x y d₁ +
              polyThirdDerivAlg F r x y d₂ := fun x y ↦ by
        rw [polyThirdDerivAlg_add_right F r x y (d₀ + d₁) d₂,
          polyThirdDerivAlg_add_right F r x y d₀ d₁]
      rw [show dx₁ = d₀ + d₁ + d₂ from rfl, hsplit d₀ (d₀ + d₁ + d₂) (d₀ + d₁ + d₂),
        hsplit2 d₀ (d₀ + d₁ + d₂), hsplit2 d₁ (d₀ + d₁ + d₂), hsplit2 d₂ (d₀ + d₁ + d₂)]
      simp only [hsplit3, hsame0, hsame1, hsame2, h13_0, h13_1, h13_2, h23_0, h23_1, h23_2,
        add_zero, zero_add]
      have p021 : polyThirdDerivAlg F r d₀ d₂ d₁ = polyThirdDerivAlg F r d₀ d₁ d₂ :=
        polyThirdDerivAlg_swap_23 F r d₀ d₂ d₁
      have p102 : polyThirdDerivAlg F r d₁ d₀ d₂ = polyThirdDerivAlg F r d₀ d₁ d₂ :=
        polyThirdDerivAlg_swap_12 F r d₁ d₀ d₂
      have p120 : polyThirdDerivAlg F r d₁ d₂ d₀ = polyThirdDerivAlg F r d₀ d₁ d₂ :=
        (polyThirdDerivAlg_swap_23 F r d₁ d₂ d₀).trans (polyThirdDerivAlg_swap_12 F r d₁ d₀ d₂)
      have p201 : polyThirdDerivAlg F r d₂ d₀ d₁ = polyThirdDerivAlg F r d₀ d₁ d₂ :=
        (polyThirdDerivAlg_swap_12 F r d₂ d₀ d₁).trans (polyThirdDerivAlg_swap_23 F r d₀ d₂ d₁)
      have p210 : polyThirdDerivAlg F r d₂ d₁ d₀ = polyThirdDerivAlg F r d₀ d₁ d₂ :=
        (polyThirdDerivAlg_swap_12 F r d₂ d₁ d₀).trans
          ((polyThirdDerivAlg_swap_23 F r d₁ d₂ d₀).trans (polyThirdDerivAlg_swap_12 F r d₁ d₀ d₂))
      generalize polyThirdDerivAlg F r d₀ d₁ d₂ = X at p021 p102 p120 p201 p210 ⊢
      rw [p021, p102, p120, p201, p210]; ring
    have h6 : algebraMap K (DefRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ)) * 6 = 1 := by
      rw [← map_ofNat (algebraMap K (DefRing n 3 K)) 6, ← map_mul,
        ← map_ofNat (algebraMap ℚ K) 6, ← map_mul,
        show (1 / 6 : ℚ) * 6 = 1 by norm_num, map_one, map_one]
    rw [hthird_eq_dx1, hdx1_cube, Algebra.smul_def,
      show algebraMap K (DefRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ)) *
          (6 * polyThirdDerivAlg F r d₀ d₁ d₂) =
        polyThirdDerivAlg F r d₀ d₁ d₂ by linear_combination polyThirdDerivAlg F r d₀ d₁ d₂ * h6]
    exact polyThirdDerivAlg_sum_mul_algebraMap F xStar
      (DefRing.eps 0) (DefRing.eps 1) (DefRing.eps 2) s t u
  rw [hgrad_dx, hhess_dx, hthird_dx]
  dsimp only [defRingThreeElem]
  simp only [map_add, Finset.sum_add_distrib, mul_add]; abel

/-! ### Section 3: Third-Order Deformational Chart Ansatz, Soundness & Completeness -/

/-- Cubic-order remainder scalar combining third derivatives, mixed gradient-Hessian products,
and second-order chart correction contractions at $(x_\star, s_\alpha, t_\beta, u_\gamma,
e_\delta)$. -/
def cubicHessRem {N n : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (e s t u : Fin n → Fin N → K)
    (A B C : Fin n → Fin n → Fin n → K) (α β γ : Fin n) : K :=
  -polyThirdDeriv F xStar (s α) (t β) (u γ) +
    polyHess F xStar (s α) (t β) * polyHess F xStar (u γ) (polyGrad F xStar) +
    polyHess F xStar (s α) (u γ) * polyHess F xStar (t β) (polyGrad F xStar) +
    polyHess F xStar (t β) (u γ) * polyHess F xStar (s α) (polyGrad F xStar) +
    ∑ δ : Fin n, A α β δ * polyHess F xStar (u γ) (e δ) +
    ∑ δ : Fin n, B α γ δ * polyHess F xStar (t β) (e δ) +
    ∑ δ : Fin n, C β γ δ * polyHess F xStar (s α) (e δ)

/-- Explicit expansion formula for `cubicHessRem`. -/
theorem cubicHessRem_def {N n : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (e s t u : Fin n → Fin N → K)
    (A B C : Fin n → Fin n → Fin n → K) (α β γ : Fin n) :
    cubicHessRem F xStar e s t u A B C α β γ =
      -polyThirdDeriv F xStar (s α) (t β) (u γ) +
        polyHess F xStar (s α) (t β) * polyHess F xStar (u γ) (polyGrad F xStar) +
        polyHess F xStar (s α) (u γ) * polyHess F xStar (t β) (polyGrad F xStar) +
        polyHess F xStar (t β) (u γ) * polyHess F xStar (s α) (polyGrad F xStar) +
        ∑ δ : Fin n, A α β δ * polyHess F xStar (u γ) (e δ) +
        ∑ δ : Fin n, B α γ δ * polyHess F xStar (t β) (e δ) +
        ∑ δ : Fin n, C β γ δ * polyHess F xStar (s α) (e δ) :=
  rfl

/-- Third-order deformational chart ansatz for $F = 0$ around $x_\star$ over
$\mathrm{Def}_{n,3}(\epsilon)$. -/
def cubicDefAnsatz {N n : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (e s t u : Fin n → Fin N → K)
    (A B C : Fin n → Fin n → Fin n → K) (D : Fin n → Fin n → Fin n → Fin n → K)
    (a : Fin N) : DefRing n 3 K :=
  algebraMap K (DefRing n 3 K) (xStar a) +
    ∑ α : Fin n, DefRing.eps 0 α * algebraMap K (DefRing n 3 K) (s α a) +
    ∑ α : Fin n, DefRing.eps 1 α * algebraMap K (DefRing n 3 K) (t α a) +
    ∑ α : Fin n, DefRing.eps 2 α * algebraMap K (DefRing n 3 K) (u α a) -
    ∑ α : Fin n, ∑ β : Fin n, DefRing.eps 0 α * DefRing.eps 1 β *
      algebraMap K (DefRing n 3 K) (polyHess F xStar (s α) (t β) * polyGrad F xStar a) -
    ∑ α : Fin n, ∑ β : Fin n, DefRing.eps 0 α * DefRing.eps 2 β *
      algebraMap K (DefRing n 3 K) (polyHess F xStar (s α) (u β) * polyGrad F xStar a) -
    ∑ α : Fin n, ∑ β : Fin n, DefRing.eps 1 α * DefRing.eps 2 β *
      algebraMap K (DefRing n 3 K) (polyHess F xStar (t α) (u β) * polyGrad F xStar a) -
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
        algebraMap K (DefRing n 3 K)
          (polyThirdDeriv F xStar (s α) (t β) (u γ) * polyGrad F xStar a) +
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
        algebraMap K (DefRing n 3 K)
          (polyHess F xStar (s α) (t β) * polyHess F xStar (u γ) (polyGrad F xStar) *
            polyGrad F xStar a) +
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
        algebraMap K (DefRing n 3 K)
          (polyHess F xStar (s α) (u γ) * polyHess F xStar (t β) (polyGrad F xStar) *
            polyGrad F xStar a) +
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
        algebraMap K (DefRing n 3 K)
          (polyHess F xStar (t β) (u γ) * polyHess F xStar (s α) (polyGrad F xStar) *
            polyGrad F xStar a) +
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
      DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 δ *
        algebraMap K (DefRing n 3 K)
          (A α β γ * polyHess F xStar (u δ) (e γ) * polyGrad F xStar a) -
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps 0 α * DefRing.eps 1 β * algebraMap K (DefRing n 3 K) (A α β γ * e γ a) +
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
      DefRing.eps 0 α * DefRing.eps 1 δ * DefRing.eps 2 β *
        algebraMap K (DefRing n 3 K)
          (B α β γ * polyHess F xStar (t δ) (e γ) * polyGrad F xStar a) -
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps 0 α * DefRing.eps 2 β * algebraMap K (DefRing n 3 K) (B α β γ * e γ a) +
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
      DefRing.eps 0 δ * DefRing.eps 1 α * DefRing.eps 2 β *
        algebraMap K (DefRing n 3 K)
          (C α β γ * polyHess F xStar (s δ) (e γ) * polyGrad F xStar a) -
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps 1 α * DefRing.eps 2 β * algebraMap K (DefRing n 3 K) (C α β γ * e γ a) -
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
      DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
        algebraMap K (DefRing n 3 K) (D α β γ δ * e δ a)

/-- Explicit coordinate expansion of `cubicDefAnsatz`. -/
theorem cubicDefAnsatz_def {N n : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (e s t u : Fin n → Fin N → K)
    (A B C : Fin n → Fin n → Fin n → K) (D : Fin n → Fin n → Fin n → Fin n → K)
    (a : Fin N) :
    cubicDefAnsatz F xStar e s t u A B C D a =
      algebraMap K (DefRing n 3 K) (xStar a) +
        ∑ α : Fin n, DefRing.eps 0 α * algebraMap K (DefRing n 3 K) (s α a) +
        ∑ α : Fin n, DefRing.eps 1 α * algebraMap K (DefRing n 3 K) (t α a) +
        ∑ α : Fin n, DefRing.eps 2 α * algebraMap K (DefRing n 3 K) (u α a) -
        ∑ α : Fin n, ∑ β : Fin n, DefRing.eps 0 α * DefRing.eps 1 β *
          algebraMap K (DefRing n 3 K) (polyHess F xStar (s α) (t β) * polyGrad F xStar a) -
        ∑ α : Fin n, ∑ β : Fin n, DefRing.eps 0 α * DefRing.eps 2 β *
          algebraMap K (DefRing n 3 K) (polyHess F xStar (s α) (u β) * polyGrad F xStar a) -
        ∑ α : Fin n, ∑ β : Fin n, DefRing.eps 1 α * DefRing.eps 2 β *
          algebraMap K (DefRing n 3 K) (polyHess F xStar (t α) (u β) * polyGrad F xStar a) -
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
            algebraMap K (DefRing n 3 K)
              (polyThirdDeriv F xStar (s α) (t β) (u γ) * polyGrad F xStar a) +
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
            algebraMap K (DefRing n 3 K)
              (polyHess F xStar (s α) (t β) * polyHess F xStar (u γ) (polyGrad F xStar) *
                polyGrad F xStar a) +
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
            algebraMap K (DefRing n 3 K)
              (polyHess F xStar (s α) (u γ) * polyHess F xStar (t β) (polyGrad F xStar) *
                polyGrad F xStar a) +
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
            algebraMap K (DefRing n 3 K)
              (polyHess F xStar (t β) (u γ) * polyHess F xStar (s α) (polyGrad F xStar) *
                polyGrad F xStar a) +
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 δ *
            algebraMap K (DefRing n 3 K)
              (A α β γ * polyHess F xStar (u δ) (e γ) * polyGrad F xStar a) -
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * algebraMap K (DefRing n 3 K) (A α β γ * e γ a) +
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 δ * DefRing.eps 2 β *
            algebraMap K (DefRing n 3 K)
              (B α β γ * polyHess F xStar (t δ) (e γ) * polyGrad F xStar a) -
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 2 β * algebraMap K (DefRing n 3 K) (B α β γ * e γ a) +
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
          DefRing.eps 0 δ * DefRing.eps 1 α * DefRing.eps 2 β *
            algebraMap K (DefRing n 3 K)
              (C α β γ * polyHess F xStar (s δ) (e γ) * polyGrad F xStar a) -
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 1 α * DefRing.eps 2 β * algebraMap K (DefRing n 3 K) (C α β γ * e γ a) -
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
            algebraMap K (DefRing n 3 K) (D α β γ δ * e δ a) :=
  rfl

/-- Expresses `cubicDefAnsatz` in the normal form `defRingThreeElem` using `cubicHessRem`. -/
theorem cubicDefAnsatz_eq_defRingThreeElem {N n : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (e s t u : Fin n → Fin N → K)
    (A B C : Fin n → Fin n → Fin n → K) (D : Fin n → Fin n → Fin n → Fin n → K) (a : Fin N) :
    cubicDefAnsatz F xStar e s t u A B C D a =
      defRingThreeElem
        (xStar a)
        (fun α ↦ s α a)
        (fun α ↦ t α a)
        (fun α ↦ u α a)
        (fun α β ↦
          -polyHess F xStar (s α) (t β) * polyGrad F xStar a - ∑ γ : Fin n, A α β γ * e γ a)
        (fun α β ↦
          -polyHess F xStar (s α) (u β) * polyGrad F xStar a - ∑ γ : Fin n, B α β γ * e γ a)
        (fun α β ↦
          -polyHess F xStar (t α) (u β) * polyGrad F xStar a - ∑ γ : Fin n, C α β γ * e γ a)
        (fun α β γ ↦
          cubicHessRem F xStar e s t u A B C α β γ * polyGrad F xStar a -
            ∑ δ : Fin n, D α β γ δ * e δ a) := by
  have h2_split : ∀ (i j : Fin 3) (P Q : Fin n → Fin n → K),
      (∑ α : Fin n, ∑ β : Fin n, DefRing.eps i α * DefRing.eps j β *
        algebraMap K (DefRing n 3 K) (P α β - Q α β)) =
      (∑ α : Fin n, ∑ β : Fin n,
        DefRing.eps i α * DefRing.eps j β * algebraMap K (DefRing n 3 K) (P α β)) -
        ∑ α : Fin n, ∑ β : Fin n,
          DefRing.eps i α * DefRing.eps j β * algebraMap K (DefRing n 3 K) (Q α β) :=
    fun i j P Q ↦ by
      simp only [sub_eq_add_neg, map_add, map_neg, mul_add, mul_neg,
        Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have h3_split : ∀ P₀ P₁ P₂ P₃ P₄ P₅ P₆ Q : Fin n → Fin n → Fin n → K,
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
          algebraMap K (DefRing n 3 K) ((-P₀ α β γ + P₁ α β γ + P₂ α β γ + P₃ α β γ +
            P₄ α β γ + P₅ α β γ + P₆ α β γ) * polyGrad F xStar a - Q α β γ)) =
      -(∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
            algebraMap K (DefRing n 3 K) (P₀ α β γ * polyGrad F xStar a)) +
        (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
            algebraMap K (DefRing n 3 K) (P₁ α β γ * polyGrad F xStar a)) +
        (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
            algebraMap K (DefRing n 3 K) (P₂ α β γ * polyGrad F xStar a)) +
        (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
            algebraMap K (DefRing n 3 K) (P₃ α β γ * polyGrad F xStar a)) +
        (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
            algebraMap K (DefRing n 3 K) (P₄ α β γ * polyGrad F xStar a)) +
        (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
            algebraMap K (DefRing n 3 K) (P₅ α β γ * polyGrad F xStar a)) +
        (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
            algebraMap K (DefRing n 3 K) (P₆ α β γ * polyGrad F xStar a)) -
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
            algebraMap K (DefRing n 3 K) (Q α β γ) := by
    intro P₀ P₁ P₂ P₃ P₄ P₅ P₆ Q
    have hpt : ∀ α β γ : Fin n,
        (-P₀ α β γ + P₁ α β γ + P₂ α β γ + P₃ α β γ +
          P₄ α β γ + P₅ α β γ + P₆ α β γ) * polyGrad F xStar a - Q α β γ =
        -(P₀ α β γ * polyGrad F xStar a) + P₁ α β γ * polyGrad F xStar a +
          P₂ α β γ * polyGrad F xStar a + P₃ α β γ * polyGrad F xStar a +
          P₄ α β γ * polyGrad F xStar a + P₅ α β γ * polyGrad F xStar a +
          P₆ α β γ * polyGrad F xStar a + -Q α β γ := fun α β γ ↦ by ring
    simp_rw [hpt, map_add, map_neg, mul_add, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    abel
  have hA2 : (∑ α : Fin n, ∑ β : Fin n,
      DefRing.eps 0 α * DefRing.eps 1 β *
        algebraMap K (DefRing n 3 K) (∑ γ : Fin n, A α β γ * e γ a)) =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        DefRing.eps 0 α * DefRing.eps 1 β * algebraMap K (DefRing n 3 K) (A α β γ * e γ a) := by
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [map_sum, Finset.mul_sum]
  have hB2 : (∑ α : Fin n, ∑ β : Fin n,
      DefRing.eps 0 α * DefRing.eps 2 β *
        algebraMap K (DefRing n 3 K) (∑ γ : Fin n, B α β γ * e γ a)) =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        DefRing.eps 0 α * DefRing.eps 2 β * algebraMap K (DefRing n 3 K) (B α β γ * e γ a) := by
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [map_sum, Finset.mul_sum]
  have hC2 : (∑ α : Fin n, ∑ β : Fin n,
      DefRing.eps 1 α * DefRing.eps 2 β *
        algebraMap K (DefRing n 3 K) (∑ γ : Fin n, C α β γ * e γ a)) =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        DefRing.eps 1 α * DefRing.eps 2 β * algebraMap K (DefRing n 3 K) (C α β γ * e γ a) := by
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [map_sum, Finset.mul_sum]
  have hD3 : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
        algebraMap K (DefRing n 3 K) (∑ δ : Fin n, D α β γ δ * e δ a)) =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
        DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
          algebraMap K (DefRing n 3 K) (D α β γ δ * e δ a) := by
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun γ _ ↦ ?_
    simp only [map_sum, Finset.mul_sum]
  have hA3 : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
        algebraMap K (DefRing n 3 K) ((∑ δ : Fin n, A α β δ * polyHess F xStar (u γ) (e δ)) *
          polyGrad F xStar a)) =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
        DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 δ *
          algebraMap K (DefRing n 3 K)
            (A α β γ * polyHess F xStar (u δ) (e γ) * polyGrad F xStar a) := by
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun γ _ ↦ by simp only [Finset.sum_mul, map_sum, Finset.mul_sum]
  have hB3 : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
        algebraMap K (DefRing n 3 K) ((∑ δ : Fin n, B α γ δ * polyHess F xStar (t β) (e δ)) *
          polyGrad F xStar a)) =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
        DefRing.eps 0 α * DefRing.eps 1 δ * DefRing.eps 2 β *
          algebraMap K (DefRing n 3 K)
            (B α β γ * polyHess F xStar (t δ) (e γ) * polyGrad F xStar a) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun γ _ ↦ by simp only [Finset.sum_mul, map_sum, Finset.mul_sum]
  have hC3 : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
        algebraMap K (DefRing n 3 K) ((∑ δ : Fin n, C β γ δ * polyHess F xStar (s α) (e δ)) *
          polyGrad F xStar a)) =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
        DefRing.eps 0 δ * DefRing.eps 1 α * DefRing.eps 2 β *
          algebraMap K (DefRing n 3 K)
            (C α β γ * polyHess F xStar (s δ) (e γ) * polyGrad F xStar a) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun γ _ ↦ by simp only [Finset.sum_mul, map_sum, Finset.mul_sum]
  dsimp only [defRingThreeElem, cubicDefAnsatz, cubicHessRem]
  rw [h2_split 0 1, h2_split 0 2, h2_split 1 2, h3_split, hA2, hB2, hC2, hD3, hA3, hB3, hC3]
  have hH01 : (∑ α : Fin n, ∑ β : Fin n, DefRing.eps 0 α * DefRing.eps 1 β *
      algebraMap K (DefRing n 3 K) (-polyHess F xStar (s α) (t β) * polyGrad F xStar a)) =
      -(∑ α : Fin n, ∑ β : Fin n, DefRing.eps 0 α * DefRing.eps 1 β *
        algebraMap K (DefRing n 3 K) (polyHess F xStar (s α) (t β) * polyGrad F xStar a)) := by
    simp only [neg_mul, map_neg, mul_neg, Finset.sum_neg_distrib]
  have hH02 : (∑ α : Fin n, ∑ β : Fin n, DefRing.eps 0 α * DefRing.eps 2 β *
      algebraMap K (DefRing n 3 K) (-polyHess F xStar (s α) (u β) * polyGrad F xStar a)) =
      -(∑ α : Fin n, ∑ β : Fin n, DefRing.eps 0 α * DefRing.eps 2 β *
        algebraMap K (DefRing n 3 K) (polyHess F xStar (s α) (u β) * polyGrad F xStar a)) := by
    simp only [neg_mul, map_neg, mul_neg, Finset.sum_neg_distrib]
  have hH12 : (∑ α : Fin n, ∑ β : Fin n, DefRing.eps 1 α * DefRing.eps 2 β *
      algebraMap K (DefRing n 3 K) (-polyHess F xStar (t α) (u β) * polyGrad F xStar a)) =
      -(∑ α : Fin n, ∑ β : Fin n, DefRing.eps 1 α * DefRing.eps 2 β *
        algebraMap K (DefRing n 3 K) (polyHess F xStar (t α) (u β) * polyGrad F xStar a)) := by
    simp only [neg_mul, map_neg, mul_neg, Finset.sum_neg_distrib]
  rw [hH01, hH02, hH12]
  generalize (algebraMap K (DefRing n 3 K) (xStar a)) = S0
  generalize (∑ α : Fin n, DefRing.eps 0 α * algebraMap K (DefRing n 3 K) (s α a)) = S10
  generalize (∑ α : Fin n, DefRing.eps 1 α * algebraMap K (DefRing n 3 K) (t α a)) = S11
  generalize (∑ α : Fin n, DefRing.eps 2 α * algebraMap K (DefRing n 3 K) (u α a)) = S12
  generalize (∑ α : Fin n, ∑ β : Fin n, DefRing.eps 0 α * DefRing.eps 1 β *
    algebraMap K (DefRing n 3 K) (polyHess F xStar (s α) (t β) * polyGrad F xStar a)) = H01'
  generalize (∑ α : Fin n, ∑ β : Fin n, DefRing.eps 0 α * DefRing.eps 2 β *
    algebraMap K (DefRing n 3 K) (polyHess F xStar (s α) (u β) * polyGrad F xStar a)) = H02'
  generalize (∑ α : Fin n, ∑ β : Fin n, DefRing.eps 1 α * DefRing.eps 2 β *
    algebraMap K (DefRing n 3 K) (polyHess F xStar (t α) (u β) * polyGrad F xStar a)) = H12'
  generalize (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
    DefRing.eps 0 α * DefRing.eps 1 β * algebraMap K (DefRing n 3 K) (A α β γ * e γ a)) = SA
  generalize (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
    DefRing.eps 0 α * DefRing.eps 2 β * algebraMap K (DefRing n 3 K) (B α β γ * e γ a)) = SB
  generalize (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
    DefRing.eps 1 α * DefRing.eps 2 β * algebraMap K (DefRing n 3 K) (C α β γ * e γ a)) = SC
  generalize (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
    DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
      algebraMap K (DefRing n 3 K)
        (polyThirdDeriv F xStar (s α) (t β) (u γ) * polyGrad F xStar a)) = W0
  generalize (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
    DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
      algebraMap K (DefRing n 3 K)
        (polyHess F xStar (s α) (t β) * polyHess F xStar (u γ) (polyGrad F xStar) *
          polyGrad F xStar a)) = W1
  generalize (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
    DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
      algebraMap K (DefRing n 3 K)
        (polyHess F xStar (s α) (u γ) * polyHess F xStar (t β) (polyGrad F xStar) *
          polyGrad F xStar a)) = W2
  generalize (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
    DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
      algebraMap K (DefRing n 3 K)
        (polyHess F xStar (t β) (u γ) * polyHess F xStar (s α) (polyGrad F xStar) *
          polyGrad F xStar a)) = W3
  generalize (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
    DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 δ *
      algebraMap K (DefRing n 3 K)
        (A α β γ * polyHess F xStar (u δ) (e γ) * polyGrad F xStar a)) = W4
  generalize (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
    DefRing.eps 0 α * DefRing.eps 1 δ * DefRing.eps 2 β *
      algebraMap K (DefRing n 3 K)
        (B α β γ * polyHess F xStar (t δ) (e γ) * polyGrad F xStar a)) = W5
  generalize (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
    DefRing.eps 0 δ * DefRing.eps 1 α * DefRing.eps 2 β *
      algebraMap K (DefRing n 3 K)
        (C α β γ * polyHess F xStar (s δ) (e γ) * polyGrad F xStar a)) = W6
  generalize (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
    DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
      algebraMap K (DefRing n 3 K) (D α β γ δ * e δ a)) = W7
  ring

@[simp]
theorem aug_cubicDefAnsatz {N n : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (e s t u : Fin n → Fin N → K)
    (A B C : Fin n → Fin n → Fin n → K) (D : Fin n → Fin n → Fin n → Fin n → K) (a : Fin N) :
    DefRing.aug (cubicDefAnsatz F xStar e s t u A B C D a) = xStar a := by
  rw [cubicDefAnsatz_eq_defRingThreeElem, aug_defRingThreeElem]

/-- Soundness of the third-order deformational chart ansatz: for any smooth point $x_\star$ with
$\langle \partial F(x_\star), \partial F(x_\star) \rangle = 1$, any tangent vectors
$s_\alpha, t_\alpha, u_\alpha, e_\gamma \in T_{x_\star} X$, and arbitrary symbols $A, B, C, D$
(not necessarily symmetric), `cubicDefAnsatz` satisfies $F(p(\epsilon)) = 0$ in
$\mathrm{Def}_{n,3}(\epsilon)$. -/
theorem aeval_cubicDefAnsatz_eq_zero {N n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K)
    (hxStar : MvPolynomial.eval xStar F = 0)
    (hgrad : dotProd (polyGrad F xStar) (polyGrad F xStar) = 1)
    (e s t u : Fin n → Fin N → K)
    (he : ∀ γ : Fin n, dotProd (polyGrad F xStar) (e γ) = 0)
    (hs : ∀ α : Fin n, dotProd (polyGrad F xStar) (s α) = 0)
    (ht : ∀ α : Fin n, dotProd (polyGrad F xStar) (t α) = 0)
    (hu : ∀ α : Fin n, dotProd (polyGrad F xStar) (u α) = 0)
    (A B C : Fin n → Fin n → Fin n → K) (D : Fin n → Fin n → Fin n → Fin n → K) :
    MvPolynomial.aeval (cubicDefAnsatz F xStar e s t u A B C D) F = 0 := by
  have hp_eq : cubicDefAnsatz F xStar e s t u A B C D = fun a ↦
      defRingThreeElem (xStar a) (fun α ↦ s α a) (fun α ↦ t α a) (fun α ↦ u α a)
        (fun α β ↦ -polyHess F xStar (s α) (t β) * polyGrad F xStar a -
          ∑ γ : Fin n, A α β γ * e γ a)
        (fun α β ↦ -polyHess F xStar (s α) (u β) * polyGrad F xStar a -
          ∑ γ : Fin n, B α β γ * e γ a)
        (fun α β ↦ -polyHess F xStar (t α) (u β) * polyGrad F xStar a -
          ∑ γ : Fin n, C α β γ * e γ a)
        (fun α β γ ↦
          cubicHessRem F xStar e s t u A B C α β γ * polyGrad F xStar a -
            ∑ δ : Fin n, D α β γ δ * e δ a) :=
    funext (cubicDefAnsatz_eq_defRingThreeElem F xStar e s t u A B C D)
  have hdot : ∀ (c : K) (w : Fin n → K),
      dotProd (polyGrad F xStar) (fun a ↦ c * polyGrad F xStar a - ∑ γ : Fin n, w γ * e γ a) =
        c := by
    intro c w
    have hvec : (fun a ↦ c * polyGrad F xStar a - ∑ γ : Fin n, w γ * e γ a) =
        c • polyGrad F xStar - ∑ γ : Fin n, w γ • e γ := by ext a; simp
    rw [hvec, dotProd_sub_right, dotProd_smul_right, hgrad, mul_one, dotProd_sum_right]
    simp [he]
  have hhess : ∀ (v : Fin N → K) (c : K) (w : Fin n → K),
      polyHess F xStar v (fun a ↦ -c * polyGrad F xStar a - ∑ δ : Fin n, w δ * e δ a) =
        -c * polyHess F xStar v (polyGrad F xStar) - ∑ δ : Fin n, w δ * polyHess F xStar v (e δ) :=
    fun v c w ↦ by
      have hvec : (fun a ↦ -c * polyGrad F xStar a - ∑ δ : Fin n, w δ * e δ a) =
          (-c) • polyGrad F xStar + ∑ δ : Fin n, (-w δ) • e δ := by
        ext a; simp [sub_eq_add_neg]
      rw [hvec, polyHess_add_right, polyHess_smul_right, polyHess_sum_right]
      simp only [polyHess_smul_right, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [hp_eq, aeval_defRingThreeElem, defRingThreeElem_eq_zero_iff]
  refine ⟨hxStar, hs, ht, hu, ?_, ?_, ?_, ?_⟩
  · intro α β; rw [hdot _ (A α β), neg_add_cancel]
  · intro α β; rw [hdot _ (B α β), neg_add_cancel]
  · intro α β; rw [hdot _ (C α β), neg_add_cancel]
  · intro α β γ
    rw [hdot _ (D α β γ), hhess (s α) _ (C β γ), hhess (t β) _ (B α γ), hhess (u γ) _ (A α β)]
    dsimp only [cubicHessRem]; ring

/-- Completeness of the third-order deformational chart ansatz: when `e` spans $T_{x_\star} X$ over
$K$, every pointed solution $p : \mathrm{Fin}\, N \to \mathrm{Def}_{n,3}(\epsilon)$ of $F(p) = 0$
with augmentation $x_\star$ has the form `cubicDefAnsatz` for some $s, t, u \in T_{x_\star} X$ and
symbols $A, B, C, D$. -/
theorem exists_cubicDefAnsatz_eq_of_aeval_eq_zero {N n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K)
    (hgrad : dotProd (polyGrad F xStar) (polyGrad F xStar) = 1)
    (e : Fin n → Fin N → K)
    (he_span : Submodule.span K (Set.range e) = tangentSubmodule F xStar)
    (p : Fin N → DefRing n 3 K)
    (hp_sol : MvPolynomial.aeval p F = 0)
    (hp_aug : ∀ a : Fin N, DefRing.aug (p a) = xStar a) :
    ∃ (s t u : Fin n → Fin N → K) (A B C : Fin n → Fin n → Fin n → K)
      (D : Fin n → Fin n → Fin n → Fin n → K),
      (∀ α : Fin n, dotProd (polyGrad F xStar) (s α) = 0) ∧
      (∀ α : Fin n, dotProd (polyGrad F xStar) (t α) = 0) ∧
      (∀ α : Fin n, dotProd (polyGrad F xStar) (u α) = 0) ∧
      p = cubicDefAnsatz F xStar e s t u A B C D := by
  let s : Fin n → Fin N → K := fun α a ↦ DefRing.coeff (defRingBasisIdx10 α) (p a)
  let t : Fin n → Fin N → K := fun α a ↦ DefRing.coeff (defRingBasisIdx11 α) (p a)
  let u : Fin n → Fin N → K := fun α a ↦ DefRing.coeff (defRingBasisIdx12 α) (p a)
  let M₀₁ : Fin n → Fin n → Fin N → K := fun α β a ↦ DefRing.coeff (defRingBasisIdx201 α β) (p a)
  let M₀₂ : Fin n → Fin n → Fin N → K := fun α β a ↦ DefRing.coeff (defRingBasisIdx202 α β) (p a)
  let M₁₂ : Fin n → Fin n → Fin N → K := fun α β a ↦ DefRing.coeff (defRingBasisIdx212 α β) (p a)
  let N₃ : Fin n → Fin n → Fin n → Fin N → K :=
    fun α β γ a ↦ DefRing.coeff (defRingBasisIdx3 α β γ) (p a)
  have hp_decomp : p = fun a ↦ defRingThreeElem (xStar a) (fun α ↦ s α a) (fun α ↦ t α a)
      (fun α ↦ u α a) (fun α β ↦ M₀₁ α β a) (fun α β ↦ M₀₂ α β a) (fun α β ↦ M₁₂ α β a)
      (fun α β γ ↦ N₃ α β γ a) := by
    ext a
    have hc0 : DefRing.coeff (defRingBasisIdx0 n) (p a) = xStar a := by
      have h := congrArg DefRing.aug (eq_defRingThreeElem (p a))
      rw [aug_defRingThreeElem, hp_aug a] at h
      exact h.symm
    conv_lhs => rw [eq_defRingThreeElem (p a), hc0]
  have hp_sol' := hp_sol
  rw [hp_decomp, aeval_defRingThreeElem, defRingThreeElem_eq_zero_iff] at hp_sol'
  rcases hp_sol' with ⟨_, hs, ht, hu, hM01_eq, hM02_eq, hM12_eq, hN_eq⟩
  have hextract : ∀ (v : Fin N → K) (c : K), dotProd (polyGrad F xStar) v = c →
      ∃ w : Fin n → K, ∀ a, v a = c * polyGrad F xStar a - ∑ γ : Fin n, w γ * e γ a := by
    intro v c hv
    have htan : c • polyGrad F xStar - v ∈ Submodule.span K (Set.range e) := by
      rw [he_span, mem_tangentSubmodule_iff, dotProd_sub_right, dotProd_smul_right, hgrad,
        mul_one, hv, sub_self]
    obtain ⟨w, hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp htan
    have hw' : ∑ i : Fin n, w i • e i = c • polyGrad F xStar - v := by
      simpa [Finsupp.sum_fintype] using hw
    refine ⟨w, fun a ↦ ?_⟩
    have ha := congrFun hw' a
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha
    linear_combination ha
  have hA_ex : ∀ α β : Fin n, ∃ w : Fin n → K, ∀ a,
      M₀₁ α β a = -polyHess F xStar (s α) (t β) * polyGrad F xStar a -
        ∑ γ : Fin n, w γ * e γ a := fun α β ↦
    hextract (M₀₁ α β) (-polyHess F xStar (s α) (t β)) (eq_neg_of_add_eq_zero_left (hM01_eq α β))
  choose A hA using hA_ex
  have hB_ex : ∀ α β : Fin n, ∃ w : Fin n → K, ∀ a,
      M₀₂ α β a = -polyHess F xStar (s α) (u β) * polyGrad F xStar a -
        ∑ γ : Fin n, w γ * e γ a := fun α β ↦
    hextract (M₀₂ α β) (-polyHess F xStar (s α) (u β)) (eq_neg_of_add_eq_zero_left (hM02_eq α β))
  choose B hB using hB_ex
  have hC_ex : ∀ α β : Fin n, ∃ w : Fin n → K, ∀ a,
      M₁₂ α β a = -polyHess F xStar (t α) (u β) * polyGrad F xStar a -
        ∑ γ : Fin n, w γ * e γ a := fun α β ↦
    hextract (M₁₂ α β) (-polyHess F xStar (t α) (u β)) (eq_neg_of_add_eq_zero_left (hM12_eq α β))
  choose C hC using hC_ex
  have hD_ex : ∀ α β γ : Fin n, ∃ w : Fin n → K, ∀ a,
      N₃ α β γ a = cubicHessRem F xStar e s t u A B C α β γ * polyGrad F xStar a -
        ∑ δ : Fin n, w δ * e δ a := by
    intro α β γ
    refine hextract (N₃ α β γ) (cubicHessRem F xStar e s t u A B C α β γ) ?_
    have hN := hN_eq α β γ
    have hM12_fun : M₁₂ β γ = (-polyHess F xStar (t β) (u γ)) • polyGrad F xStar +
        ∑ δ : Fin n, (-C β γ δ) • e δ := by
      ext a; rw [hC β γ a]; simp [sub_eq_add_neg]
    have hM02_fun : M₀₂ α γ = (-polyHess F xStar (s α) (u γ)) • polyGrad F xStar +
        ∑ δ : Fin n, (-B α γ δ) • e δ := by
      ext a; rw [hB α γ a]; simp [sub_eq_add_neg]
    have hM01_fun : M₀₁ α β = (-polyHess F xStar (s α) (t β)) • polyGrad F xStar +
        ∑ δ : Fin n, (-A α β δ) • e δ := by
      ext a; rw [hA α β a]; simp [sub_eq_add_neg]
    rw [hM12_fun, hM02_fun, hM01_fun] at hN
    simp only [polyHess_add_right, polyHess_smul_right, polyHess_sum_right,
      Finset.sum_neg_distrib, neg_mul] at hN
    dsimp only [cubicHessRem]; linear_combination hN
  choose D hD using hD_ex
  have hM01_eq' : M₀₁ = fun α β a ↦ -polyHess F xStar (s α) (t β) * polyGrad F xStar a -
      ∑ γ : Fin n, A α β γ * e γ a := by ext α β a; exact hA α β a
  have hM02_eq' : M₀₂ = fun α β a ↦ -polyHess F xStar (s α) (u β) * polyGrad F xStar a -
      ∑ γ : Fin n, B α β γ * e γ a := by ext α β a; exact hB α β a
  have hM12_eq' : M₁₂ = fun α β a ↦ -polyHess F xStar (t α) (u β) * polyGrad F xStar a -
      ∑ γ : Fin n, C α β γ * e γ a := by ext α β a; exact hC α β a
  have hN_eq' : N₃ = fun α β γ a ↦
      cubicHessRem F xStar e s t u A B C α β γ * polyGrad F xStar a -
        ∑ δ : Fin n, D α β γ δ * e δ a := by ext α β γ a; exact hD α β γ a
  refine ⟨s, t, u, A, B, C, D, hs, ht, hu, ?_⟩
  ext a
  rw [cubicDefAnsatz_eq_defRingThreeElem, hp_decomp, hM01_eq', hM02_eq', hM12_eq', hN_eq']

/-- Alternative completeness statement accepting explicit tangent-basis orthogonality and
coordinate expansion hypotheses. -/
theorem exists_cubicDefAnsatz_eq_of_aeval_eq_zero' {N n : ℕ} {K : Type*} [CommRing K]
    [Algebra ℚ K] (F : MvPolynomial (Fin N) K) (xStar : Fin N → K)
    (hgrad : dotProd (polyGrad F xStar) (polyGrad F xStar) = 1)
    (e : Fin n → Fin N → K)
    (he_tan : ∀ γ : Fin n, dotProd (polyGrad F xStar) (e γ) = 0)
    (he_span : ∀ v : Fin N → K, dotProd (polyGrad F xStar) v = 0 →
      ∃ c : Fin n → K, v = ∑ γ : Fin n, c γ • e γ)
    (p : Fin N → DefRing n 3 K)
    (hp_sol : MvPolynomial.aeval p F = 0)
    (hp_aug : ∀ a : Fin N, DefRing.aug (p a) = xStar a) :
    ∃ (s t u : Fin n → Fin N → K) (A B C : Fin n → Fin n → Fin n → K)
      (D : Fin n → Fin n → Fin n → Fin n → K),
      (∀ α : Fin n, dotProd (polyGrad F xStar) (s α) = 0) ∧
      (∀ α : Fin n, dotProd (polyGrad F xStar) (t α) = 0) ∧
      (∀ α : Fin n, dotProd (polyGrad F xStar) (u α) = 0) ∧
      p = cubicDefAnsatz F xStar e s t u A B C D := by
  have hspan_sub : Submodule.span K (Set.range e) = tangentSubmodule F xStar := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro v ⟨γ, rfl⟩; exact he_tan γ
    · intro v hv
      rw [mem_tangentSubmodule_iff] at hv
      obtain ⟨c, rfl⟩ := he_span v hv
      exact Submodule.sum_mem _ fun γ _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩)
  exact exists_cubicDefAnsatz_eq_of_aeval_eq_zero F xStar hgrad e hspan_sub p hp_sol hp_aug

end Papers.arxiv_2504_12479
