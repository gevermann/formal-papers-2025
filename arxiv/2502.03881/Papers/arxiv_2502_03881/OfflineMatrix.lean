module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Büttner, Rüdiger Kempf, Holger
   Wendland, "Numerical Aspects of the Tensor Product Multilevel Method for High-Dimensional,
   Kernel-Based Reconstruction on Sparse Grids", arXiv:2502.03881,
   https://arxiv.org/abs/2502.03881, DOI: https://doi.org/10.1007/s10915-025-03144-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03881.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Offline Product Matrix Factorization and Intermediate TPML Representation

This module formalizes Section 3.1 (`\label{sec:Efficient Evaluations}`, `main.tex:323-424`) and
the corresponding proofs in Appendix A (`\label{app:Proofs}`, `main.tex:773-829`) of Markus
Büttner, Rüdiger Kempf, and Holger Wendland, *"Numerical Aspects of the Tensor Product Multilevel
Method for High-Dimensional, Kernel-Based Reconstruction on Sparse Grids"* (`arXiv:2502.03881`,
2025), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2502_03881.stepMatrix`, `Papers.arxiv_2502_03881.productMatrixAux`,
  `Papers.arxiv_2502_03881.productMatrix`, `Papers.arxiv_2502_03881.productMatrix_singleton`:
  the offline level-transition product matrix `P_{\mathfrak{u}} \in \mathbb{R}^{N_{u_1} \times
  N_{u_{\#\mathfrak{u}}}}` (`\label{eq:ProductMatrix}`, `main.tex:333-338`) and its singleton
  identity specialization.
* `Papers.arxiv_2502_03881.combinedOp_eq_sum_alpha_mul_productMatrix_mul_r`: factorization of
  the univariate combined multilevel operator `\mathcal{I}_{\mathfrak{u}} f(z)` through
  `P_{\mathfrak{u}}` (`\label{lem:CombinedOperatorNewRepresentation}`, `main.tex:323-346`,
  proof `main.tex:773-816`).
* `Papers.arxiv_2502_03881.tensorCombinedOp_eq_sum_prod`: factorization of the tensor-product
  combined operator
  `(\mathcal{I}^{(1)}_{\mathfrak{u}^{(1)}} \otimes \cdots \otimes
  \mathcal{I}^{(d)}_{\mathfrak{u}^{(d)}})(\mathbf{f})(\mathbf{z})`
  (`\label{thrm:NewRepresenationTensorProductCombinedOperator}`, `main.tex:369-392`,
  proof `main.tex:819-825`).
* `Papers.arxiv_2502_03881.orderedSubsetsWithMin`,
  `Papers.arxiv_2502_03881.tpmlApprox_eq_intermediate`: grouping of ordered level subsets by
  their minimal level `u^{(j)}_1 \in \{1, \dots, \lambda_j\}` to obtain the intermediate TPML
  representation (`\label{cor:IntermediateNewTPML}`,
  `main.tex:397-417`, proof `main.tex:827-829`).

## Source correspondence

* `main.tex` (`\label{sec:Efficient Evaluations}`, lines
  323--424; `\label{app:Proofs}`, lines 773--829).

## Formalization Notes

None in Section 3.1 or Appendix A.
-/

@[expose] public section

namespace Papers.arxiv_2502_03881

open PaperLib
open scoped Matrix

/-! ### 1. Transition Step Matrices and the Offline Product Matrix `P_{\mathfrak{u}}` -/

/-- Single level-transition matrix
`\sum_{k=1}^{N_{u_{r+1}}} \mathbf{r}_{u_r}(x_{u_{r+1}, k}) \boldsymbol{\alpha}_{u_{r+1}, k}^\top`
of size `N_{u_r} \times N_{u_{r+1}}` appearing as a factor in `\label{eq:ProductMatrix}`
(`main.tex:335-336`). -/
def stepMatrix {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (u : Finset ℕ) (r : ℕ) (hr : r + 1 < u.card) :
    Matrix (Fin (N (u.orderEmbOfFin rfl ⟨r, Nat.lt_of_succ_lt hr⟩)))
      (Fin (N (u.orderEmbOfFin rfl ⟨r + 1, hr⟩))) ℝ :=
  ∑ k : Fin (N (u.orderEmbOfFin rfl ⟨r + 1, hr⟩)),
    Matrix.vecMulVec
      (KernelMultilevel.kernelEvalVec (Φ (u.orderEmbOfFin rfl ⟨r, Nat.lt_of_succ_lt hr⟩))
        (x (u.orderEmbOfFin rfl ⟨r, Nat.lt_of_succ_lt hr⟩))
        (x (u.orderEmbOfFin rfl ⟨r + 1, hr⟩) k))
      (α (u.orderEmbOfFin rfl ⟨r + 1, hr⟩) k)

/-- Definitional unfolding of `stepMatrix`. -/
theorem stepMatrix_def {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (u : Finset ℕ) (r : ℕ) (hr : r + 1 < u.card) :
    stepMatrix Φ N x α u r hr =
      ∑ k : Fin (N (u.orderEmbOfFin rfl ⟨r + 1, hr⟩)),
        Matrix.vecMulVec
          (KernelMultilevel.kernelEvalVec (Φ (u.orderEmbOfFin rfl ⟨r, Nat.lt_of_succ_lt hr⟩))
            (x (u.orderEmbOfFin rfl ⟨r, Nat.lt_of_succ_lt hr⟩))
            (x (u.orderEmbOfFin rfl ⟨r + 1, hr⟩) k))
          (α (u.orderEmbOfFin rfl ⟨r + 1, hr⟩) k) := rfl

/-- Recursive prefix product of transition step matrices up to index `r < u.card`, yielding a
matrix of size `N_{u_0} \times N_{u_r}` (with `0`-based indexing corresponding to `1`-based
`u_1, \dots, u_{r+1}`). -/
def productMatrixAux {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (u : Finset ℕ) (hu : u.Nonempty) :
    (r : ℕ) → (hr : r < u.card) →
      Matrix (Fin (N (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩)))
        (Fin (N (u.orderEmbOfFin rfl ⟨r, hr⟩))) ℝ
  | 0, _ => 1
  | r + 1, hr =>
    productMatrixAux Φ N x α u hu r (Nat.lt_of_succ_lt hr) * stepMatrix Φ N x α u r hr

/-- Base case `r = 0` of `productMatrixAux`: the identity matrix of size
`N_{u_0} \times N_{u_0}`. -/
@[simp, grind =]
theorem productMatrixAux_zero {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (u : Finset ℕ) (hu : u.Nonempty) (hr : 0 < u.card) :
    productMatrixAux Φ N x α u hu 0 hr = 1 := rfl

/-- Inductive step `r + 1` of `productMatrixAux`. -/
@[simp, grind =]
theorem productMatrixAux_succ {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (u : Finset ℕ) (hu : u.Nonempty) (r : ℕ) (hr : r + 1 < u.card) :
    productMatrixAux Φ N x α u hu (r + 1) hr =
      productMatrixAux Φ N x α u hu r (Nat.lt_of_succ_lt hr) * stepMatrix Φ N x α u r hr := rfl

/-- Offline product matrix `P_{\mathfrak{u}} \in \mathbb{R}^{N_{u_1} \times N_{u_{\#\mathfrak{u}}}}`
defined in `\label{eq:ProductMatrix}` (`main.tex:333-338`) for a nonempty level subset
`\mathfrak{u}`. Equals the identity matrix when `#\mathfrak{u} = 1`. -/
def productMatrix {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (u : Finset ℕ) (hu : u.Nonempty) :
    Matrix (Fin (N (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩)))
      (Fin (N (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩))) ℝ :=
  productMatrixAux Φ N x α u hu (u.card - 1) (Nat.sub_lt hu.card_pos zero_lt_one)

/-- Definitional unfolding of `productMatrix`. -/
theorem productMatrix_def {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (u : Finset ℕ) (hu : u.Nonempty) :
    productMatrix Φ N x α u hu =
      productMatrixAux Φ N x α u hu (u.card - 1) (Nat.sub_lt hu.card_pos zero_lt_one) := rfl

private theorem productMatrixAux_apply_of_eq_zero {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    {u : Finset ℕ} (hu : u.Nonempty) {r : ℕ} (hr0 : r = 0) (hr : r < u.card)
    (k : Fin (N (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩)))
    (m : Fin (N (u.orderEmbOfFin rfl ⟨r, hr⟩))) :
    productMatrixAux Φ N x α u hu r hr k m = if k.1 = m.1 then 1 else 0 := by
  subst hr0
  rw [productMatrixAux_zero, Matrix.one_apply]
  by_cases h : k = m
  · simp [h]
  · have hval : k.1 ≠ m.1 := fun heq ↦ h (Fin.ext heq)
    simp [h, hval]

private theorem dotProduct_productMatrixAux_mulVec_of_eq_zero {Ω : Type*}
    (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    {u : Finset ℕ} (hu : u.Nonempty) {r : ℕ} (hr0 : r = 0) (hr : r < u.card)
    (k₁ : Fin (N (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩))) (z : Ω) :
    α (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩) k₁ ⬝ᵥ
        (productMatrixAux Φ N x α u hu r hr *ᵥ
          KernelMultilevel.kernelEvalVec
            (Φ (u.orderEmbOfFin rfl ⟨r, hr⟩))
            (x (u.orderEmbOfFin rfl ⟨r, hr⟩)) z) =
      α (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩) k₁ ⬝ᵥ
        KernelMultilevel.kernelEvalVec
          (Φ (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩))
          (x (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩)) z := by
  subst hr0
  rw [productMatrixAux_zero, Matrix.one_mulVec]

/-- On a singleton level subset `{i}`, `productMatrix` is the identity matrix (entrywise
`1` on the diagonal `k.1 = m.1` and `0` off-diagonal). -/
theorem productMatrix_singleton {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ) (i : ℕ)
    (k : Fin (N (({i} : Finset ℕ).orderEmbOfFin rfl
      ⟨0, (Finset.singleton_nonempty i).card_pos⟩)))
    (m : Fin (N (({i} : Finset ℕ).orderEmbOfFin rfl
      ⟨({i} : Finset ℕ).card - 1,
        Nat.sub_lt (Finset.singleton_nonempty i).card_pos zero_lt_one⟩))) :
    productMatrix Φ N x α {i} (Finset.singleton_nonempty i) k m =
      if k.1 = m.1 then 1 else 0 :=
  productMatrixAux_apply_of_eq_zero Φ N x α (Finset.singleton_nonempty i) (by simp) _ k m

/-- On a singleton level subset `{i}`, the quadratic form
`\boldsymbol{\alpha}_{i,k_1}^\top P_{\{i\}} \mathbf{r}_i(z)` collapses to
`\boldsymbol{\alpha}_{i,k_1}^\top \mathbf{r}_i(z)`. -/
theorem dotProduct_productMatrix_mulVec_singleton {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ) (i : ℕ)
    (k₁ : Fin (N (({i} : Finset ℕ).orderEmbOfFin rfl
      ⟨0, (Finset.singleton_nonempty i).card_pos⟩))) (z : Ω) :
    α (({i} : Finset ℕ).orderEmbOfFin rfl ⟨0, (Finset.singleton_nonempty i).card_pos⟩) k₁ ⬝ᵥ
        (productMatrix Φ N x α {i} (Finset.singleton_nonempty i) *ᵥ
          KernelMultilevel.kernelEvalVec
            (Φ (({i} : Finset ℕ).orderEmbOfFin rfl
              ⟨({i} : Finset ℕ).card - 1,
                Nat.sub_lt (Finset.singleton_nonempty i).card_pos zero_lt_one⟩))
            (x (({i} : Finset ℕ).orderEmbOfFin rfl
              ⟨({i} : Finset ℕ).card - 1,
                Nat.sub_lt (Finset.singleton_nonempty i).card_pos zero_lt_one⟩)) z) =
      α (({i} : Finset ℕ).orderEmbOfFin rfl ⟨0, (Finset.singleton_nonempty i).card_pos⟩) k₁ ⬝ᵥ
        KernelMultilevel.kernelEvalVec
          (Φ (({i} : Finset ℕ).orderEmbOfFin rfl ⟨0, (Finset.singleton_nonempty i).card_pos⟩))
          (x (({i} : Finset ℕ).orderEmbOfFin rfl ⟨0, (Finset.singleton_nonempty i).card_pos⟩)) z :=
  dotProduct_productMatrixAux_mulVec_of_eq_zero Φ N x α
    (Finset.singleton_nonempty i) (by simp) _ k₁ z

/-! ### 2. Univariate Combined Operator Representation -/

private theorem lt_of_lt_succ_of_lt {a r c : ℕ} (ha : a < r + 1) (hr : r < c) : a < c :=
  Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp ha) hr

private def prefixPathCoeff {Ω : Type*} {N : ℕ → ℕ}
    (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    (u : Finset ℕ) (r : ℕ) (hr : r < u.card)
    (k : (s : Fin (r + 1)) → Fin (N (u.orderEmbOfFin rfl ⟨s.1, lt_of_lt_succ_of_lt s.2 hr⟩))) :
    ℝ :=
  ∏ m : Fin r,
    χ (u.orderEmbOfFin rfl ⟨m.1, Nat.lt_trans m.2 hr⟩) (k ⟨m.1, Nat.lt_succ_of_lt m.2⟩)
      (x (u.orderEmbOfFin rfl ⟨m.1 + 1, lt_of_lt_succ_of_lt (Nat.succ_lt_succ m.2) hr⟩)
        (k ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩))

private theorem dotProduct_mul_vecMulVec_mulVec {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (a : m → ℝ) (P : Matrix m n ℝ) (v : n → ℝ) (w : p → ℝ) (r : p → ℝ) :
    (a ⬝ᵥ (P *ᵥ v)) * (w ⬝ᵥ r) = a ⬝ᵥ ((P * Matrix.vecMulVec v w) *ᵥ r) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i ↦ ∑ l : n, a i * (P i l * v l) * (w j * r j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private def fiberSnocEquiv (N : ℕ → ℕ) (u : Finset ℕ) (hu : u.Nonempty)
    (r : ℕ) (hr' : r + 1 < u.card)
    (k₁ : Fin (N (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩))) :
    {k : (s : Fin (r + 1)) →
      Fin (N (u.orderEmbOfFin rfl ⟨s.1, lt_of_lt_succ_of_lt s.2 (Nat.lt_of_succ_lt hr')⟩)) //
      k ⟨0, Nat.zero_lt_succ r⟩ = k₁} ×
    Fin (N (u.orderEmbOfFin rfl ⟨r + 1, hr'⟩)) ≃
    {k : (s : Fin (r + 2)) →
      Fin (N (u.orderEmbOfFin rfl ⟨s.1, lt_of_lt_succ_of_lt s.2 hr'⟩)) //
      k ⟨0, Nat.zero_lt_succ (r + 1)⟩ = k₁} where
  toFun p :=
    let β : Fin (r + 2) → Type :=
      fun s ↦ Fin (N (u.orderEmbOfFin rfl ⟨s.1, lt_of_lt_succ_of_lt s.2 hr'⟩))
    ⟨Fin.snoc (α := β) p.1.1 p.2,
      (Fin.snoc_castSucc (α := β) p.2 p.1.1 ⟨0, Nat.zero_lt_succ r⟩).trans p.1.2⟩
  invFun q :=
    ⟨⟨fun s ↦ q.1 s.castSucc, q.2⟩, q.1 (Fin.last (r + 1))⟩
  left_inv p := by
    let β : Fin (r + 2) → Type :=
      fun s ↦ Fin (N (u.orderEmbOfFin rfl ⟨s.1, lt_of_lt_succ_of_lt s.2 hr'⟩))
    refine Prod.ext (Subtype.ext (funext fun s ↦ ?_)) ?_
    · exact Fin.snoc_castSucc (α := β) p.2 p.1.1 s
    · exact Fin.snoc_last (α := β) p.2 p.1.1
  right_inv q := by
    let β : Fin (r + 2) → Type :=
      fun s ↦ Fin (N (u.orderEmbOfFin rfl ⟨s.1, lt_of_lt_succ_of_lt s.2 hr'⟩))
    refine Subtype.ext (funext fun s ↦ ?_)
    refine Fin.lastCases ?_ ?_ s
    · exact Fin.snoc_last (α := β) (q.1 (Fin.last (r + 1))) (fun j ↦ q.1 j.castSucc)
    · intro j
      exact Fin.snoc_castSucc (α := β) (q.1 (Fin.last (r + 1))) (fun j ↦ q.1 j.castSucc) j

private theorem sum_fiber_prefixPathCoeff_mul_chi {Ω : Type*}
    (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (hχ : ∀ i k z, χ i k z = KernelMultilevel.lagrangeFn (Φ i) (x i) (α i) k z)
    {u : Finset ℕ} (hu : u.Nonempty)
    (k₁ : Fin (N (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩))) (z : Ω) :
    ∀ (r : ℕ) (hr : r < u.card),
      (∑ k : {k : (s : Fin (r + 1)) →
          Fin (N (u.orderEmbOfFin rfl ⟨s.1, lt_of_lt_succ_of_lt s.2 hr⟩)) //
          k ⟨0, Nat.zero_lt_succ r⟩ = k₁},
        prefixPathCoeff x χ u r hr k.1 *
          χ (u.orderEmbOfFin rfl ⟨r, hr⟩) (k.1 ⟨r, Nat.lt_succ_self r⟩) z) =
        α (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩) k₁ ⬝ᵥ
          (productMatrixAux Φ N x α u hu r hr *ᵥ
            KernelMultilevel.kernelEvalVec
              (Φ (u.orderEmbOfFin rfl ⟨r, hr⟩))
              (x (u.orderEmbOfFin rfl ⟨r, hr⟩)) z)
  | 0, hr => by
    let T := {k : (s : Fin 1) →
      Fin (N (u.orderEmbOfFin rfl ⟨s.1, lt_of_lt_succ_of_lt s.2 hr⟩)) //
      k ⟨0, Nat.zero_lt_succ 0⟩ = k₁}
    have huniq : Unique T :=
      { default :=
          ⟨fun s ↦
            (Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp s.2)) :
              s = ⟨0, Nat.zero_lt_one⟩).symm ▸ k₁,
            by simp⟩
        uniq := fun ⟨k, hk⟩ ↦
          Subtype.ext (funext fun s ↦ by
            have hs : s = ⟨0, Nat.zero_lt_one⟩ :=
              Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp s.2))
            subst hs
            exact hk) }
    rw [Fintype.sum_unique (ι := T), (default : T).2]
    simp [prefixPathCoeff, hχ, KernelMultilevel.lagrangeFn_apply, Matrix.one_mulVec]
  | r + 1, hr' => by
    have hr : r < u.card := Nat.lt_of_succ_lt hr'
    let β : Fin (r + 2) → Type :=
      fun s ↦ Fin (N (u.orderEmbOfFin rfl ⟨s.1, lt_of_lt_succ_of_lt s.2 hr'⟩))
    let FibPrev :=
      {k : (s : Fin (r + 1)) → β s.castSucc // k ⟨0, Nat.zero_lt_succ r⟩ = k₁}
    let e := fiberSnocEquiv N u hu r hr' k₁
    have hprod_snoc : ∀ (k : (s : Fin (r + 1)) → β s.castSucc) (kn : β (Fin.last (r + 1))),
        prefixPathCoeff x χ u (r + 1) hr' (Fin.snoc (α := β) k kn) =
          prefixPathCoeff x χ u r hr k *
            χ (u.orderEmbOfFin rfl ⟨r, hr⟩) (k ⟨r, Nat.lt_succ_self r⟩)
              (x (u.orderEmbOfFin rfl ⟨r + 1, hr'⟩) kn) := by
      intro k kn
      dsimp only [prefixPathCoeff]
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hstep1 :
            (Fin.snoc (α := β) k kn)
                ⟨(j.castSucc : Fin (r + 1)).1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt j.2)⟩ =
              k ⟨j.1, Nat.lt_succ_of_lt j.2⟩ :=
          Fin.snoc_castSucc kn k ⟨j.1, Nat.lt_succ_of_lt j.2⟩
        have hstep2 :
            (Fin.snoc (α := β) k kn)
                ⟨(j.castSucc : Fin (r + 1)).1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.2)⟩ =
              k ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ :=
          Fin.snoc_castSucc kn k ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
        rw [hstep1, hstep2]
        rfl
      · have hstep1 :
            (Fin.snoc (α := β) k kn)
                ⟨(Fin.last r : Fin (r + 1)).1, Nat.lt_succ_of_lt (Nat.lt_succ_self r)⟩ =
              k ⟨r, Nat.lt_succ_self r⟩ :=
          Fin.snoc_castSucc kn k ⟨r, Nat.lt_succ_self r⟩
        have hstep2 :
            (Fin.snoc (α := β) k kn)
                ⟨(Fin.last r : Fin (r + 1)).1 + 1, Nat.succ_lt_succ (Nat.lt_succ_self r)⟩ = kn :=
          Fin.snoc_last kn k
        rw [hstep1, hstep2]
        rfl
    have hlast_snoc : ∀ (k : (s : Fin (r + 1)) → β s.castSucc) (kn : β (Fin.last (r + 1))),
        (Fin.snoc (α := β) k kn) ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ = kn := fun k kn ↦
      Fin.snoc_last kn k
    rw [← Fintype.sum_equiv e _ _ fun _ ↦ rfl, Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ kn : β (Fin.last (r + 1)),
        (∑ kp : FibPrev,
          prefixPathCoeff x χ u (r + 1) hr' (e (kp, kn)).1 *
            χ (u.orderEmbOfFin rfl ⟨r + 1, hr'⟩)
              ((e (kp, kn)).1 ⟨r + 1, Nat.lt_succ_self (r + 1)⟩) z) =
          (α (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩) k₁ ⬝ᵥ
            (productMatrixAux Φ N x α u hu r hr *ᵥ
              KernelMultilevel.kernelEvalVec
                (Φ (u.orderEmbOfFin rfl ⟨r, hr⟩))
                (x (u.orderEmbOfFin rfl ⟨r, hr⟩))
                (x (u.orderEmbOfFin rfl ⟨r + 1, hr'⟩) kn))) *
            χ (u.orderEmbOfFin rfl ⟨r + 1, hr'⟩) kn z := by
      intro kn
      have hterm :
          (fun kp : FibPrev ↦
            prefixPathCoeff x χ u (r + 1) hr' (e (kp, kn)).1 *
              χ (u.orderEmbOfFin rfl ⟨r + 1, hr'⟩)
                ((e (kp, kn)).1 ⟨r + 1, Nat.lt_succ_self (r + 1)⟩) z) =
            fun kp : FibPrev ↦
              (prefixPathCoeff x χ u r hr kp.1 *
                χ (u.orderEmbOfFin rfl ⟨r, hr⟩) (kp.1 ⟨r, Nat.lt_succ_self r⟩)
                  (x (u.orderEmbOfFin rfl ⟨r + 1, hr'⟩) kn)) *
                χ (u.orderEmbOfFin rfl ⟨r + 1, hr'⟩) kn z := by
        ext kp
        dsimp only [e, fiberSnocEquiv, Equiv.coe_fn_mk]
        rw [hprod_snoc, hlast_snoc]
      rw [hterm, ← Finset.sum_mul]
      congr 1
      exact sum_fiber_prefixPathCoeff_mul_chi Φ N x χ α hχ hu k₁
        (x (u.orderEmbOfFin rfl ⟨r + 1, hr'⟩) kn) r hr
    rw [productMatrixAux_succ, stepMatrix_def, Matrix.mul_sum, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun kn _ ↦ ?_
    refine (hinner (kn : β (Fin.last (r + 1)))).trans ?_
    simp only [hχ, KernelMultilevel.lagrangeFn_apply, dotProduct_mul_vecMulVec_mulVec]

private theorem sum_fiber_pathCoeff_mul_chi {Ω : Type*}
    (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (hχ : ∀ i k z, χ i k z = KernelMultilevel.lagrangeFn (Φ i) (x i) (α i) k z)
    {u : Finset ℕ} (hu : u.Nonempty)
    (k₁ : Fin (N (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩))) (z : Ω) :
    (∑ k : {k : (r : Fin u.card) → Fin (N (u.orderEmbOfFin rfl r)) //
        k ⟨0, hu.card_pos⟩ = k₁},
      KernelMultilevel.pathCoeff x χ u k.1 *
        χ (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩)
          (k.1 ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩) z) =
      α (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩) k₁ ⬝ᵥ
        (productMatrix Φ N x α u hu *ᵥ
          KernelMultilevel.kernelEvalVec
            (Φ (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩))
            (x (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩)) z) := by
  have hlast : u.card - 1 < u.card := Nat.sub_lt hu.card_pos zero_lt_one
  have ih := sum_fiber_prefixPathCoeff_mul_chi Φ N x χ α hχ hu k₁ z (u.card - 1) hlast
  rw [productMatrix_def, ← ih]
  let Fib := {k : (r : Fin u.card) → Fin (N (u.orderEmbOfFin rfl r)) // k ⟨0, hu.card_pos⟩ = k₁}
  let Fib' := {k : (s : Fin ((u.card - 1) + 1)) →
      Fin (N (u.orderEmbOfFin rfl ⟨s.1, lt_of_lt_succ_of_lt s.2 hlast⟩)) //
      k ⟨0, Nat.zero_lt_succ (u.card - 1)⟩ = k₁}
  let e : Fib ≃ Fib' :=
    { toFun := fun ⟨k, hk⟩ ↦ ⟨fun s ↦ k ⟨s.1, lt_of_lt_succ_of_lt s.2 hlast⟩, hk⟩
      invFun := fun ⟨k', hk'⟩ ↦ ⟨fun r ↦ k' ⟨r.1, by omega⟩, hk'⟩
      left_inv := fun ⟨k, hk⟩ ↦ by ext r; rfl
      right_inv := fun ⟨k', hk'⟩ ↦ by ext s; rfl }
  refine Fintype.sum_equiv e _ _ fun ⟨k, hk⟩ ↦ ?_
  rfl

/-- **Product-matrix factorization of the univariate combined operator**
(`\label{lem:CombinedOperatorNewRepresentation}`, `main.tex:323-346`, proof `main.tex:773-816`):
when `\chi_{i,k}(z) = \boldsymbol{\alpha}_{i,k}^\top \mathbf{r}_i(z)`,
`\mathcal{I}_{\mathfrak{u}}(f)(z) = \sum_{k_1=1}^{N_{u_1}} f(x_{u_1, k_1})
\boldsymbol{\alpha}_{u_1, k_1}^\top P_{\mathfrak{u}} \mathbf{r}_{u_{\#\mathfrak{u}}}(z)`. -/
theorem combinedOp_eq_sum_alpha_mul_productMatrix_mul_r {Ω : Type*}
    (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (hχ : ∀ i k z, χ i k z = KernelMultilevel.lagrangeFn (Φ i) (x i) (α i) k z)
    {u : Finset ℕ} (hu : u.Nonempty) (f : Ω → ℝ) (z : Ω) :
    KernelMultilevel.combinedOp N x χ u f z =
      ∑ k₁ : Fin (N (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩)),
        f (x (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩) k₁) *
          (α (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩) k₁ ⬝ᵥ
            (productMatrix Φ N x α u hu *ᵥ
              KernelMultilevel.kernelEvalVec
                (Φ (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩))
                (x (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩)) z)) := by
  rw [KernelMultilevel.combinedOp_def]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hu)]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun k : (r : Fin u.card) → Fin (N (u.orderEmbOfFin rfl r)) ↦ k ⟨0, hu.card_pos⟩)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [← Finset.sum_coe_sort]
  let eFib :
      (Finset.univ.filter fun k : (r : Fin u.card) → Fin (N (u.orderEmbOfFin rfl r)) ↦
        k ⟨0, hu.card_pos⟩ = k₁) ≃
      {k : (r : Fin u.card) → Fin (N (u.orderEmbOfFin rfl r)) // k ⟨0, hu.card_pos⟩ = k₁} :=
    { toFun := fun ⟨k, hk⟩ ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩
      invFun := fun ⟨k, hk⟩ ↦ ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv eFib _
    (fun k : {k : (r : Fin u.card) → Fin (N (u.orderEmbOfFin rfl r)) //
        k ⟨0, hu.card_pos⟩ = k₁} ↦
      f (x (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩) k₁) *
        (KernelMultilevel.pathCoeff x χ u k.1 *
          χ (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩)
            (k.1 ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩) z))
    (fun ⟨k, hk⟩ ↦ by
      have hk0 : k ⟨0, hu.card_pos⟩ = k₁ := (Finset.mem_filter.mp hk).2
      dsimp only [eFib, Equiv.coe_fn_mk]
      rw [hk0]
      ring)]
  rw [← Finset.mul_sum, sum_fiber_pathCoeff_mul_chi Φ N x χ α hχ hu k₁ z]

/-! ### 3. Tensor Product Combined Operator Representation -/

/-- **Product-matrix factorization of the tensor-product combined operator**
(`\label{thrm:NewRepresenationTensorProductCombinedOperator}`, `main.tex:369-392`,
proof `main.tex:819-825`). -/
theorem tensorCombinedOp_eq_sum_prod {d : ℕ} {Ω : Fin d → Type*}
    (Φ : ∀ j : Fin d, ℕ → Ω j → Ω j → ℝ) (N : Fin d → ℕ → ℕ)
    (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    (α : ∀ j i, Fin (N j i) → Fin (N j i) → ℝ)
    (hχ : ∀ j i k z, χ j i k z = KernelMultilevel.lagrangeFn (Φ j i) (x j i) (α j i) k z)
    {u : Fin d → Finset ℕ} (hu : ∀ j, (u j).Nonempty)
    (f : (∀ j, Ω j) → ℝ) (z : ∀ j, Ω j) :
    tensorCombinedOp N x χ u f z =
      ∑ k₁ : ∀ j : Fin d, Fin (N j ((u j).orderEmbOfFin rfl ⟨0, (hu j).card_pos⟩)),
        f (fun j ↦ x j ((u j).orderEmbOfFin rfl ⟨0, (hu j).card_pos⟩) (k₁ j)) *
          ∏ j : Fin d,
            (α j ((u j).orderEmbOfFin rfl ⟨0, (hu j).card_pos⟩) (k₁ j) ⬝ᵥ
              (productMatrix (Φ j) (N j) (x j) (α j) (u j) (hu j) *ᵥ
                KernelMultilevel.kernelEvalVec
                  (Φ j ((u j).orderEmbOfFin rfl
                    ⟨(u j).card - 1, Nat.sub_lt (hu j).card_pos zero_lt_one⟩))
                  (x j ((u j).orderEmbOfFin rfl
                    ⟨(u j).card - 1, Nat.sub_lt (hu j).card_pos zero_lt_one⟩))
                  (z j))) := by
  rw [tensorCombinedOp_of_nonempty N x χ hu]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun k : ∀ j : Fin d, (r : Fin (u j).card) → Fin (N j ((u j).orderEmbOfFin rfl r)) ↦
      fun j ↦ k j ⟨0, (hu j).card_pos⟩)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [← Finset.sum_coe_sort]
  let e :
      (Finset.univ.filter fun k :
          ∀ j : Fin d, (r : Fin (u j).card) → Fin (N j ((u j).orderEmbOfFin rfl r)) ↦
        (fun j ↦ k j ⟨0, (hu j).card_pos⟩) = k₁) ≃
      ∀ j : Fin d, {kj : (r : Fin (u j).card) → Fin (N j ((u j).orderEmbOfFin rfl r)) //
        kj ⟨0, (hu j).card_pos⟩ = k₁ j} :=
    { toFun := fun ⟨k, hk⟩ j ↦ ⟨k j, congrFun (Finset.mem_filter.mp hk).2 j⟩
      invFun := fun k' ↦
        ⟨fun j ↦ (k' j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j ↦ (k' j).2⟩⟩
      left_inv := fun ⟨k, hk⟩ ↦ by ext j r; rfl
      right_inv := fun k' ↦ by ext j r; rfl }
  let factor : ∀ j : Fin d,
      {kj : (r : Fin (u j).card) → Fin (N j ((u j).orderEmbOfFin rfl r)) //
        kj ⟨0, (hu j).card_pos⟩ = k₁ j} → ℝ :=
    fun j kj ↦
      have hlast : (u j).card - 1 < (u j).card := Nat.sub_lt (hu j).card_pos zero_lt_one
      KernelMultilevel.pathCoeff (x j) (χ j) (u j) kj.1 *
        χ j ((u j).orderEmbOfFin rfl ⟨(u j).card - 1, hlast⟩)
          (kj.1 ⟨(u j).card - 1, hlast⟩) (z j)
  rw [Fintype.sum_equiv e _
    (fun k' : ∀ j : Fin d,
        {kj : (r : Fin (u j).card) → Fin (N j ((u j).orderEmbOfFin rfl r)) //
          kj ⟨0, (hu j).card_pos⟩ = k₁ j} ↦
      f (fun j ↦ x j ((u j).orderEmbOfFin rfl ⟨0, (hu j).card_pos⟩) (k₁ j)) *
        ∏ j : Fin d, factor j (k' j))
    (fun ⟨k, hk⟩ ↦ by
      have hk0 :
          (fun j ↦ x j ((u j).orderEmbOfFin rfl ⟨0, (hu j).card_pos⟩)
            (k j ⟨0, (hu j).card_pos⟩)) =
          fun j ↦ x j ((u j).orderEmbOfFin rfl ⟨0, (hu j).card_pos⟩) (k₁ j) := by
        ext j
        exact congrArg (x j ((u j).orderEmbOfFin rfl ⟨0, (hu j).card_pos⟩))
          (congrFun (Finset.mem_filter.mp hk).2 j)
      rw [hk0, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1)]
  rw [← Finset.mul_sum, ← Fintype.prod_sum factor]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact sum_fiber_pathCoeff_mul_chi (Φ j) (N j) (x j) (χ j) (α j) (hχ j) (hu j) (k₁ j) (z j)

/-! ### 4. Intermediate TPML Representation -/

/-- Ordered level subsets `\mathfrak{u} \subseteq \{1, \dots, L\}` whose minimal element equals
`m` (`\label{eq:TPMLWithFirstSimplifications}`, `main.tex:411-412`). -/
def orderedSubsetsWithMin (L m : ℕ) : Finset (Finset ℕ) :=
  (orderedSubsets L).filter fun u ↦ ∃ hu : u.Nonempty, u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = m

/-- Definitional unfolding of `orderedSubsetsWithMin`. -/
theorem orderedSubsetsWithMin_def (L m : ℕ) :
    orderedSubsetsWithMin L m =
      (orderedSubsets L).filter fun u ↦
        ∃ hu : u.Nonempty, u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = m := rfl

/-- Membership characterization for `orderedSubsetsWithMin L m`. -/
@[simp, grind =]
theorem mem_orderedSubsetsWithMin {L m : ℕ} {u : Finset ℕ} :
    u ∈ orderedSubsetsWithMin L m ↔
      u ∈ orderedSubsets L ∧
        ∃ hu : u.Nonempty, u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = m := by
  simp [orderedSubsetsWithMin_def]

private theorem fin_cast_apply {α : Sort*} (N : ℕ → ℕ) (F : ∀ i, Fin (N i) → α)
    {i j : ℕ} (hij : i = j) (a : Fin (N i)) :
    F j (Fin.cast (congrArg N hij) a) = F i a := by
  subst hij
  rfl

private theorem dotProduct_fin_cast_row (N : ℕ → ℕ)
    (α : ∀ i, Fin (N i) → Fin (N i) → ℝ) {i j : ℕ} (hij : i = j)
    (k : Fin (N j)) (v : Fin (N i) → ℝ) :
    α i (Fin.cast (congrArg N hij.symm) k) ⬝ᵥ v =
      α j k ⬝ᵥ fun r : Fin (N j) ↦ v (Fin.cast (congrArg N hij.symm) r) := by
  subst hij
  rfl

/-- **Intermediate TPML representation** (`\label{cor:IntermediateNewTPML}`, `main.tex:397-417`,
proof `main.tex:827-829`):
grouping ordered subsets `\widetilde{\mathfrak{u}}^{(j)} \subseteq \{1, \dots, \lambda_j\}` by
their minimal level `u^{(j)}_1 \in \{1, \dots, \lambda_j\}` factors the inner sum over
`P^{(j)}_{\widetilde{\mathfrak{u}}^{(j)}}
\mathbf{r}^{(j)}_{\widetilde{u}^{(j)}_{\#\widetilde{\mathfrak{u}}^{(j)}}}(z_j)`
direction-by-direction inside the inner product with
`\boldsymbol{\alpha}^{(j)}_{u^{(j)}_1, k^{(j)}_1}`. -/
theorem tpmlApprox_eq_intermediate {d : ℕ} [NeZero d] {Ω : Fin d → Type*}
    (Φ : ∀ j : Fin d, ℕ → Ω j → Ω j → ℝ) (N : Fin d → ℕ → ℕ)
    (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    (α : ∀ j i, Fin (N j i) → Fin (N j i) → ℝ)
    (hχ : ∀ j i k z, χ j i k z = KernelMultilevel.lagrangeFn (Φ j i) (x j i) (α j i) k z)
    (ω : Fin d → ℝ) (ℓ : ℝ) (f : (∀ j, Ω j) → ℝ) (z : ∀ j, Ω j) :
    tpmlApprox N x χ ω ℓ f z =
      ∑ lam ∈ SparseGrid.anisotropicSurface ω ℓ,
        ∑ β : Fin d → Fin 2,
          if (fun j ↦ lam j + (β j : ℕ)) ∈ SparseGrid.anisotropicOneIdxSet ω ℓ then
            ((-1 : ℝ) ^ ((∑ j : Fin d, (β j : ℕ)) + d)) *
              ∑ u₁ : ∀ j : Fin d, Finset.Icc 1 (lam j),
                ∑ k₁ : ∀ j : Fin d, Fin (N j (u₁ j).1),
                  f (fun j ↦ x j (u₁ j).1 (k₁ j)) *
                    ∏ j : Fin d,
                      (α j (u₁ j).1 (k₁ j) ⬝ᵥ
                        ∑ u : orderedSubsetsWithMin (lam j) (u₁ j).1,
                          have hu : u.1.Nonempty :=
                            (mem_orderedSubsets.mp
                              (mem_orderedSubsetsWithMin.mp u.2).1).2
                          have hmin : u.1.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = (u₁ j).1 :=
                            (mem_orderedSubsetsWithMin.mp u.2).2.choose_spec
                          ((-1 : ℝ) ^ u.1.card) •
                            fun r : Fin (N j (u₁ j).1) ↦
                              (productMatrix (Φ j) (N j) (x j) (α j) u.1 hu *ᵥ
                                KernelMultilevel.kernelEvalVec
                                  (Φ j (u.1.orderEmbOfFin rfl
                                    ⟨u.1.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩))
                                  (x j (u.1.orderEmbOfFin rfl
                                    ⟨u.1.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩))
                                  (z j))
                                (Fin.cast (congrArg (N j) hmin.symm) r))
          else 0 := by
  rw [tpmlApprox_def]
  refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  split_ifs with hmem
  · have hsign :
        ∀ u : ∀ j : Fin d, orderedSubsets (lam j),
          tpmlSign β (fun j ↦ (u j).1) =
            ((-1 : ℝ) ^ ((∑ j : Fin d, (β j : ℕ)) + d)) *
              ∏ j : Fin d, ((-1 : ℝ) ^ (u j).1.card) := by
      intro u
      rw [tpmlSign_def, pow_add, Finset.prod_pow_eq_pow_sum]
    have hinner_u :
        (∑ u : ∀ j : Fin d, orderedSubsets (lam j),
          tpmlSign β (fun j ↦ (u j).1) *
            ∑ k : ∀ j : Fin d, (r : Fin (u j).1.card) →
              Fin (N j ((u j).1.orderEmbOfFin rfl r)),
              f (fun j ↦
                have hu : (u j).1.Nonempty := (Finset.mem_filter.mp (u j).2).2
                x j ((u j).1.orderEmbOfFin rfl ⟨0, hu.card_pos⟩) (k j ⟨0, hu.card_pos⟩)) *
              (∏ j : Fin d, tpmlPathCoeff (x j) (χ j) (u j).1 (k j)) *
              (∏ j : Fin d,
                have hu : (u j).1.Nonempty := (Finset.mem_filter.mp (u j).2).2
                have hlast : (u j).1.card - 1 < (u j).1.card := Nat.sub_lt hu.card_pos zero_lt_one
                χ j ((u j).1.orderEmbOfFin rfl ⟨(u j).1.card - 1, hlast⟩)
                  (k j ⟨(u j).1.card - 1, hlast⟩) (z j))) =
          ((-1 : ℝ) ^ ((∑ j : Fin d, (β j : ℕ)) + d)) *
            ∑ u : ∀ j : Fin d, orderedSubsets (lam j),
              (∏ j : Fin d, ((-1 : ℝ) ^ (u j).1.card)) *
                tensorCombinedOp N x χ (fun j ↦ (u j).1) f z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hu : ∀ j, (u j).1.Nonempty := fun j ↦ (Finset.mem_filter.mp (u j).2).2
      rw [hsign u, mul_assoc, tensorCombinedOp_of_nonempty N x χ hu]
    rw [hinner_u]
    congr 1
    let minTuple :
        (∀ j : Fin d, orderedSubsets (lam j)) → (∀ j : Fin d, Finset.Icc 1 (lam j)) :=
      fun u j ↦
        have hu : (u j).1.Nonempty := (mem_orderedSubsets.mp (u j).2).2
        ⟨(u j).1.orderEmbOfFin rfl ⟨0, hu.card_pos⟩,
          Finset.mem_Icc.mpr (orderEmb_mem_Icc_of_mem_orderedSubsets (u j).2 _)⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := minTuple) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [← Finset.sum_coe_sort]
    let eU :
        (Finset.univ.filter fun u : ∀ j : Fin d, orderedSubsets (lam j) ↦
          minTuple u = u₁) ≃
          ∀ j : Fin d, orderedSubsetsWithMin (lam j) (u₁ j).1 :=
      { toFun := fun ⟨u, hu_min⟩ j ↦
          have hu : (u j).1.Nonempty := (mem_orderedSubsets.mp (u j).2).2
          have hmin : (u j).1.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = (u₁ j).1 :=
            congrArg Subtype.val (congrFun (Finset.mem_filter.mp hu_min).2 j)
          ⟨(u j).1, mem_orderedSubsetsWithMin.mpr ⟨(u j).2, ⟨hu, hmin⟩⟩⟩
        invFun := fun u' ↦
          ⟨fun j ↦ ⟨(u' j).1, (mem_orderedSubsetsWithMin.mp (u' j).2).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              funext fun j ↦ Subtype.ext
                (mem_orderedSubsetsWithMin.mp (u' j).2).2.choose_spec⟩⟩
        left_inv := fun ⟨u, hu_min⟩ ↦ by ext j; rfl
        right_inv := fun u' ↦ by ext j; rfl }
    rw [Fintype.sum_equiv eU
      (fun u ↦
        (∏ j : Fin d, ((-1 : ℝ) ^ (u.1 j).1.card)) *
          tensorCombinedOp N x χ (fun j ↦ (u.1 j).1) f z)
      (fun u' : ∀ j : Fin d, orderedSubsetsWithMin (lam j) (u₁ j).1 ↦
        (∏ j : Fin d, ((-1 : ℝ) ^ (u' j).1.card)) *
          tensorCombinedOp N x χ (fun j ↦ (u' j).1) f z)
      (fun _ ↦ rfl)]
    have heach_u :
        ∀ u' : ∀ j : Fin d, orderedSubsetsWithMin (lam j) (u₁ j).1,
          ((∏ j : Fin d, ((-1 : ℝ) ^ (u' j).1.card)) *
            tensorCombinedOp N x χ (fun j ↦ (u' j).1) f z) =
            ∑ k₁ : ∀ j : Fin d, Fin (N j (u₁ j).1),
              f (fun j ↦ x j (u₁ j).1 (k₁ j)) *
                ∏ j : Fin d,
                  have hu : (u' j).1.Nonempty :=
                    (mem_orderedSubsets.mp (mem_orderedSubsetsWithMin.mp (u' j).2).1).2
                  have hmin : (u' j).1.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = (u₁ j).1 :=
                    (mem_orderedSubsetsWithMin.mp (u' j).2).2.choose_spec
                  ((-1 : ℝ) ^ (u' j).1.card) *
                    (α j (u₁ j).1 (k₁ j) ⬝ᵥ
                      fun r : Fin (N j (u₁ j).1) ↦
                        (productMatrix (Φ j) (N j) (x j) (α j) (u' j).1 hu *ᵥ
                          KernelMultilevel.kernelEvalVec
                            (Φ j ((u' j).1.orderEmbOfFin rfl
                              ⟨(u' j).1.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩))
                            (x j ((u' j).1.orderEmbOfFin rfl
                              ⟨(u' j).1.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩))
                            (z j))
                          (Fin.cast (congrArg (N j) hmin.symm) r)) := by
      intro u'
      have hu : ∀ j, (u' j).1.Nonempty := fun j ↦
        (mem_orderedSubsets.mp (mem_orderedSubsetsWithMin.mp (u' j).2).1).2
      have hmin : ∀ j, (u' j).1.orderEmbOfFin rfl ⟨0, (hu j).card_pos⟩ = (u₁ j).1 := fun j ↦
        (mem_orderedSubsetsWithMin.mp (u' j).2).2.choose_spec
      rw [tensorCombinedOp_eq_sum_prod Φ N x χ α hχ hu f z]
      let eK :
          (∀ j : Fin d, Fin (N j ((u' j).1.orderEmbOfFin rfl ⟨0, (hu j).card_pos⟩))) ≃
            (∀ j : Fin d, Fin (N j (u₁ j).1)) :=
        Equiv.piCongrRight fun j ↦
          { toFun := Fin.cast (congrArg (N j) (hmin j))
            invFun := Fin.cast (congrArg (N j) (hmin j).symm)
            left_inv := fun a ↦ by ext; rfl
            right_inv := fun a ↦ by ext; rfl }
      rw [Fintype.sum_equiv eK _
        (fun k₁ : ∀ j : Fin d, Fin (N j (u₁ j).1) ↦
          f (fun j ↦ x j (u₁ j).1 (k₁ j)) *
            ∏ j : Fin d,
              (α j ((u' j).1.orderEmbOfFin rfl ⟨0, (hu j).card_pos⟩) (eK.symm k₁ j) ⬝ᵥ
                (productMatrix (Φ j) (N j) (x j) (α j) (u' j).1 (hu j) *ᵥ
                  KernelMultilevel.kernelEvalVec
                    (Φ j ((u' j).1.orderEmbOfFin rfl
                      ⟨(u' j).1.card - 1, Nat.sub_lt (hu j).card_pos zero_lt_one⟩))
                    (x j ((u' j).1.orderEmbOfFin rfl
                      ⟨(u' j).1.card - 1, Nat.sub_lt (hu j).card_pos zero_lt_one⟩))
                    (z j))))
        (fun k₁' ↦ by
          have hx_cast :
              (fun j ↦ x j ((u' j).1.orderEmbOfFin rfl ⟨0, (hu j).card_pos⟩) (k₁' j)) =
                fun j ↦ x j (u₁ j).1 (eK k₁' j) := by
            ext j
            exact (fin_cast_apply (N j) (x j) (hmin j) (k₁' j)).symm
          rw [hx_cast, eK.symm_apply_apply k₁'])]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1
      exact dotProduct_fin_cast_row (N j) (α j) (hmin j) (k₁ j) _
    have hsum_u' :
        (∑ u' : ∀ j : Fin d, orderedSubsetsWithMin (lam j) (u₁ j).1,
          (∏ j : Fin d, ((-1 : ℝ) ^ (u' j).1.card)) *
            tensorCombinedOp N x χ (fun j ↦ (u' j).1) f z) =
          ∑ u' : ∀ j : Fin d, orderedSubsetsWithMin (lam j) (u₁ j).1,
            ∑ k₁ : ∀ j : Fin d, Fin (N j (u₁ j).1),
              f (fun j ↦ x j (u₁ j).1 (k₁ j)) *
                ∏ j : Fin d,
                  have hu : (u' j).1.Nonempty :=
                    (mem_orderedSubsets.mp (mem_orderedSubsetsWithMin.mp (u' j).2).1).2
                  have hmin : (u' j).1.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = (u₁ j).1 :=
                    (mem_orderedSubsetsWithMin.mp (u' j).2).2.choose_spec
                  ((-1 : ℝ) ^ (u' j).1.card) *
                    (α j (u₁ j).1 (k₁ j) ⬝ᵥ
                      fun r : Fin (N j (u₁ j).1) ↦
                        (productMatrix (Φ j) (N j) (x j) (α j) (u' j).1 hu *ᵥ
                          KernelMultilevel.kernelEvalVec
                            (Φ j ((u' j).1.orderEmbOfFin rfl
                              ⟨(u' j).1.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩))
                            (x j ((u' j).1.orderEmbOfFin rfl
                              ⟨(u' j).1.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩))
                            (z j))
                          (Fin.cast (congrArg (N j) hmin.symm) r)) :=
      Finset.sum_congr rfl fun u' _ ↦ heach_u u'
    rw [hsum_u', Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    let termU : ∀ j : Fin d, orderedSubsetsWithMin (lam j) (u₁ j).1 → ℝ :=
      fun j uj ↦
        have hu : uj.1.Nonempty :=
          (mem_orderedSubsets.mp (mem_orderedSubsetsWithMin.mp uj.2).1).2
        have hmin : uj.1.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = (u₁ j).1 :=
          (mem_orderedSubsetsWithMin.mp uj.2).2.choose_spec
        ((-1 : ℝ) ^ uj.1.card) *
          (α j (u₁ j).1 (k₁ j) ⬝ᵥ
            fun r : Fin (N j (u₁ j).1) ↦
              (productMatrix (Φ j) (N j) (x j) (α j) uj.1 hu *ᵥ
                KernelMultilevel.kernelEvalVec
                  (Φ j (uj.1.orderEmbOfFin rfl
                    ⟨uj.1.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩))
                  (x j (uj.1.orderEmbOfFin rfl
                    ⟨uj.1.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩))
                  (z j))
                (Fin.cast (congrArg (N j) hmin.symm) r))
    rw [← Finset.mul_sum, ← Fintype.prod_sum termU]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun uj _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul]
  · rfl

end Papers.arxiv_2502_03881
