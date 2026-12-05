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

public import PaperLib.NumericalAnalysis.Approximation.KernelMultilevel
public import PaperLib.NumericalAnalysis.Interpolation.SparseGrid.Anisotropic
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Tensor Product Multilevel Method: Definitions and Smolyak Combination Representation

This module formalizes Section 2 (`\label{sec:TMPL}`, `main.tex:108-291`) of Markus Büttner,
Rüdiger Kempf, and Holger Wendland, *"Numerical Aspects of the Tensor Product Multilevel Method
for High-Dimensional, Kernel-Based Reconstruction on Sparse Grids"* (`arXiv:2502.03881`, 2025),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2502_03881.orderedSubsets`: the `Finset` of nonempty ordered level subsets
  `\mathfrak{u} \subseteq \{1, \dots, L\}` (`main.tex:205-219`).
* `Papers.arxiv_2502_03881.levelCoeffVec`, `Papers.arxiv_2502_03881.levelLagrangeFn`:
  interpolation (`\lambda_i = 0`) and penalized least-squares (`\lambda_i > 0`) coefficient vectors
  `\boldsymbol{\alpha}_{i,k}` and Lagrange/cardinal functions `\chi_{i,k}`.
* `Papers.arxiv_2502_03881.tpmlPathCoeff`, `Papers.arxiv_2502_03881.tpmlPathCoeffLiteral`:
  the corrected forward path coefficient `a^{(j)}(\mathfrak{u}^{(j)}, \mathbf{k}^{(j)})`
  (`\label{eq:combinedOperatorCoefficient}`, `main.tex:275-279`) alongside the literal source
  formula with `m - 1` indexing.
* `Papers.arxiv_2502_03881.tpmlSign`, `Papers.arxiv_2502_03881.tpmlApprox`,
  `Papers.arxiv_2502_03881.tpmlApproxC`: the tensor product multilevel approximation operator
  `\mathcal{A}_{\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)}(\mathbf{f})`.
* `Papers.arxiv_2502_03881.tensorCombinedOp`, `Papers.arxiv_2502_03881.tensorMultilevelOp`,
  `Papers.arxiv_2502_03881.tpmlApprox_eq_smolyakCombination`,
  `Papers.arxiv_2502_03881.tpmlApprox_pureTensor`: factorization of the tensor product
  multilevel operator into Smolyak's combination technique (`main.tex:157`) applied to the
  direction-wise multilevel operators.
* `Papers.arxiv_2502_03881.tpmlApprox_congr_on_anisotropicSparseGrid`: dependence of
  `\mathcal{A}_{\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)}(\mathbf{f})` solely on target values
  at the anisotropic sparse grid `\mathcal{H}_{\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)}`.

## Source correspondence

* `main.tex` (`\label{sec:TMPL}`, lines 108--291).

## Formalization Notes

* In `\label{eq:combinedOperatorCoefficient}` (`main.tex:277`), the path coefficient
  `a^{(j)}(\mathfrak{u}^{(j)}, \mathbf{k}^{(j)})` is printed with
  `\chi_{u^{(j)}_m, k^{(j)}_m}(\mathbf{x}^{(j)}_{u^{(j)}_{m-1}, k^{(j)}_{m-1}})` rather than
  `\mathbf{x}^{(j)}_{u^{(j)}_{m+1}, k^{(j)}_{m+1}}` (cf.
  `\label{thrm:RepresentationMultilevelOperator}`, line 230, and Appendix A, line 784).
  `tpmlPathCoeff` uses the forward index `m + 1`, while `tpmlPathCoeffLiteral` preserves the
  literal `m - 1` expression for `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2502_03881

open PaperLib

/-! ### 1. Ordered Level Subsets and Level-Wise Lagrange Functions -/

/-- Nonempty ordered subsets `\mathfrak{u} \subseteq \{1, \dots, L\}` (`main.tex:205-219`),
canonically ordered via `Finset.orderEmbOfFin`. -/
def orderedSubsets (L : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 L).powerset.filter Finset.Nonempty

/-- Definitional unfolding of `orderedSubsets`. -/
theorem orderedSubsets_def (L : ℕ) :
    orderedSubsets L = (Finset.Icc 1 L).powerset.filter Finset.Nonempty := rfl

/-- Membership characterization for `orderedSubsets L`. -/
@[simp, grind =]
theorem mem_orderedSubsets {L : ℕ} {u : Finset ℕ} :
    u ∈ orderedSubsets L ↔ u ⊆ Finset.Icc 1 L ∧ u.Nonempty := by
  simp [orderedSubsets_def]

/-- Every `u ∈ orderedSubsets L` has `1 ≤ u.card` and `u.card ≤ L`. -/
theorem card_mem_orderedSubsets {L : ℕ} {u : Finset ℕ} (hu : u ∈ orderedSubsets L) :
    1 ≤ u.card ∧ u.card ≤ L := by
  rw [mem_orderedSubsets] at hu
  refine ⟨hu.2.card_pos, ?_⟩
  calc
    u.card ≤ (Finset.Icc 1 L).card := Finset.card_le_card hu.1
    _ = L := by simp

/-- Every element of `u ∈ orderedSubsets L` lies in `[1, L]`. -/
theorem orderEmb_mem_Icc_of_mem_orderedSubsets {L : ℕ} {u : Finset ℕ}
    (hu : u ∈ orderedSubsets L) (r : Fin u.card) :
    1 ≤ u.orderEmbOfFin rfl r ∧ u.orderEmbOfFin rfl r ≤ L := by
  rw [mem_orderedSubsets] at hu
  have hmem : u.orderEmbOfFin rfl r ∈ Finset.Icc 1 L :=
    hu.1 (Finset.orderEmbOfFin_mem u rfl r)
  exact Finset.mem_Icc.mp hmem

/-- Coefficient vector `\boldsymbol{\alpha}_{i,k} \in \mathbb{R}^{N_i}`
(`\label{eq:coefficientVector}`, `main.tex:191-197`): `M_i⁻¹ e_k` when `interp = true`, and
`(M_i + \lambda_i I)⁻¹ e_k` when `interp = false`. -/
noncomputable def levelCoeffVec {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (reg : ℕ → ℝ) (interp : Bool) (i : ℕ) (k : Fin (N i)) :
    Fin (N i) → ℝ :=
  if interp then KernelMultilevel.interpCoeffVec (Φ i) (x i) k
  else KernelMultilevel.penalizedCoeffVec (Φ i) (x i) (reg i) k

/-- Definitional unfolding of `levelCoeffVec`. -/
theorem levelCoeffVec_def {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (reg : ℕ → ℝ) (interp : Bool) (i : ℕ) (k : Fin (N i)) :
    levelCoeffVec Φ N x reg interp i k =
      if interp then KernelMultilevel.interpCoeffVec (Φ i) (x i) k
      else KernelMultilevel.penalizedCoeffVec (Φ i) (x i) (reg i) k := rfl

/-- Evaluation of `levelCoeffVec` in the interpolation case (`interp = true`). -/
@[simp, grind =]
theorem levelCoeffVec_true {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (reg : ℕ → ℝ) (i : ℕ) (k : Fin (N i)) :
    levelCoeffVec Φ N x reg true i k = KernelMultilevel.interpCoeffVec (Φ i) (x i) k := rfl

/-- Evaluation of `levelCoeffVec` in the penalized least-squares case (`interp = false`). -/
@[simp, grind =]
theorem levelCoeffVec_false {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (reg : ℕ → ℝ) (i : ℕ) (k : Fin (N i)) :
    levelCoeffVec Φ N x reg false i k =
      KernelMultilevel.penalizedCoeffVec (Φ i) (x i) (reg i) k := rfl

/-- Level-`i` Lagrange/cardinal function `\chi_{i,k}(z) = \boldsymbol{\alpha}_{i,k}^\top
\mathbf{r}_i(z)` (`\label{eq:LagrangeFunctionVectorVectorProduct}`, `main.tex:188`). -/
noncomputable def levelLagrangeFn {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (reg : ℕ → ℝ) (interp : Bool) (i : ℕ) (k : Fin (N i)) (z : Ω) : ℝ :=
  KernelMultilevel.lagrangeFn (Φ i) (x i) (levelCoeffVec Φ N x reg interp i) k z

/-- Definitional unfolding of `levelLagrangeFn`. -/
theorem levelLagrangeFn_def {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (reg : ℕ → ℝ) (interp : Bool) (i : ℕ) (k : Fin (N i)) :
    levelLagrangeFn Φ N x reg interp i k =
      KernelMultilevel.lagrangeFn (Φ i) (x i) (levelCoeffVec Φ N x reg interp i) k := rfl

/-- Pointwise evaluation of `levelLagrangeFn`. -/
@[simp, grind =]
theorem levelLagrangeFn_apply {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (reg : ℕ → ℝ) (interp : Bool) (i : ℕ) (k : Fin (N i)) (z : Ω) :
    levelLagrangeFn Φ N x reg interp i k z =
      levelCoeffVec Φ N x reg interp i k ⬝ᵥ KernelMultilevel.kernelEvalVec (Φ i) (x i) z := rfl

/-- Kronecker-delta cardinal property `\chi_{i,k}(x_{i,m}) = \delta_{km}` in the interpolation
case when `M_i` is nonsingular and `\Phi_i` is symmetric. -/
theorem levelLagrangeFn_interp_apply_node {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (reg : ℕ → ℝ) (i : ℕ)
    (hΦ : ∀ u v, Φ i u v = Φ i v u) (hM : IsUnit (KernelMultilevel.gramMatrix (Φ i) (x i)))
    (k m : Fin (N i)) :
    levelLagrangeFn Φ N x reg true i k (x i m) = if k = m then 1 else 0 :=
  KernelMultilevel.lagrangeFn_interp_apply_node (Φ i) (x i) hΦ hM k m

/-! ### 2. Tensor Product Multilevel Approximation Operator -/

/-- Repaired path coefficient `a(\mathfrak{u}, \mathbf{k}) = \prod_{m=1}^{\#\mathfrak{u}-1}
\chi_{u_m, k_m}(x_{u_{m+1}, k_{m+1}})` (`\label{eq:combinedOperatorCoefficient}`,
`main.tex:275-279`). Equals `1` when `#\mathfrak{u} = 1`. -/
def tpmlPathCoeff {Ω : Type*} {N : ℕ → ℕ} (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (u : Finset ℕ)
    (k : (r : Fin u.card) → Fin (N (u.orderEmbOfFin rfl r))) : ℝ :=
  KernelMultilevel.pathCoeff x χ u k

/-- Definitional unfolding of `tpmlPathCoeff`. -/
theorem tpmlPathCoeff_def {Ω : Type*} {N : ℕ → ℕ} (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (u : Finset ℕ)
    (k : (r : Fin u.card) → Fin (N (u.orderEmbOfFin rfl r))) :
    tpmlPathCoeff x χ u k = KernelMultilevel.pathCoeff x χ u k := rfl

/-- Literal path coefficient as printed in `\label{eq:combinedOperatorCoefficient}` (`main.tex:277`)
with `m - 1` indexing (for `README.md#formalization-notes` verification). -/
def tpmlPathCoeffLiteral {Ω : Type*} {N : ℕ → ℕ} (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (u : Finset ℕ)
    (k : (r : Fin u.card) → Fin (N (u.orderEmbOfFin rfl r))) : ℝ :=
  ∏ m : Fin (u.card - 1),
    have hm : m.1 < u.card := Nat.lt_of_lt_of_le m.2 (Nat.sub_le _ _)
    have hm' : m.1 - 1 < u.card := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hm
    χ (u.orderEmbOfFin rfl ⟨m.1, hm⟩) (k ⟨m.1, hm⟩)
      (x (u.orderEmbOfFin rfl ⟨m.1 - 1, hm'⟩) (k ⟨m.1 - 1, hm'⟩))

/-- Definitional unfolding of `tpmlPathCoeffLiteral`. -/
theorem tpmlPathCoeffLiteral_def {Ω : Type*} {N : ℕ → ℕ} (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (u : Finset ℕ)
    (k : (r : Fin u.card) → Fin (N (u.orderEmbOfFin rfl r))) :
    tpmlPathCoeffLiteral x χ u k =
      ∏ m : Fin (u.card - 1),
        have hm : m.1 < u.card := Nat.lt_of_lt_of_le m.2 (Nat.sub_le _ _)
        have hm' : m.1 - 1 < u.card := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hm
        χ (u.orderEmbOfFin rfl ⟨m.1, hm⟩) (k ⟨m.1, hm⟩)
          (x (u.orderEmbOfFin rfl ⟨m.1 - 1, hm'⟩) (k ⟨m.1 - 1, hm'⟩)) := rfl

/-- Alternating sign factor `c_{\boldsymbol{\beta}}(\mathfrak{u}^{(1)}, \dots, \mathfrak{u}^{(d)}) =
(-1)^{\|\boldsymbol{\beta}\|_1 + d + \#\mathfrak{u}^{(1)} + \cdots + \#\mathfrak{u}^{(d)}}`
(`main.tex:271-273`). -/
def tpmlSign {d : ℕ} (β : Fin d → Fin 2) (u : Fin d → Finset ℕ) : ℝ :=
  (-1 : ℝ) ^ ((∑ j : Fin d, (β j : ℕ)) + d + ∑ j : Fin d, (u j).card)

/-- Definitional unfolding of `tpmlSign`. -/
theorem tpmlSign_def {d : ℕ} (β : Fin d → Fin 2) (u : Fin d → Finset ℕ) :
    tpmlSign β u =
      (-1 : ℝ) ^ ((∑ j : Fin d, (β j : ℕ)) + d + ∑ j : Fin d, (u j).card) := rfl

/-- Factorization of `tpmlSign` into the Smolyak sign `(-1)^{\|\boldsymbol{\beta}\|_1}` and
the product of direction-wise multilevel signs `(-1)^{\#\mathfrak{u}^{(j)} + 1}`. -/
theorem tpmlSign_eq_mul_prod {d : ℕ} (β : Fin d → Fin 2) (u : Fin d → Finset ℕ) :
    tpmlSign β u =
      ((-1 : ℝ) ^ (∑ j : Fin d, (β j : ℕ))) *
        ∏ j : Fin d, ((-1 : ℝ) ^ ((u j).card + 1)) := by
  rw [tpmlSign_def,
    Finset.prod_pow_eq_pow_sum (s := Finset.univ) (f := fun j ↦ (u j).card + 1), ← pow_add]
  congr 1
  have hsum : (∑ j : Fin d, ((u j).card + 1)) = (∑ j : Fin d, (u j).card) + d := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  omega

/-- The Tensor Product Multilevel (TPML) approximation operator
`\mathcal{A}_{\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)}(\mathbf{f})(\mathbf{x})`
(`\label{def:TPMLGeneralRepresentation}`,
`main.tex:246-280`). -/
noncomputable def tpmlApprox {d : ℕ} [NeZero d] {Ω : Fin d → Type*} (N : Fin d → ℕ → ℕ)
    (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    (ω : Fin d → ℝ) (ℓ : ℝ) (f : (∀ j, Ω j) → ℝ) (z : ∀ j, Ω j) : ℝ :=
  ∑ lam ∈ SparseGrid.anisotropicSurface ω ℓ,
    ∑ β : Fin d → Fin 2,
      if (fun j ↦ lam j + (β j : ℕ)) ∈ SparseGrid.anisotropicOneIdxSet ω ℓ then
        ∑ u : ∀ j : Fin d, orderedSubsets (lam j),
          tpmlSign β (fun j ↦ (u j).1) *
            ∑ k : ∀ j : Fin d, (r : Fin (u j).1.card) →
              Fin (N j ((u j).1.orderEmbOfFin rfl r)),
              f (fun j ↦
                have hu : (u j).1.Nonempty := (Finset.mem_filter.mp (u j).2).2
                x j ((u j).1.orderEmbOfFin rfl ⟨0, hu.card_pos⟩) (k j ⟨0, hu.card_pos⟩)) *
              (∏ j : Fin d, tpmlPathCoeff (x j) (χ j) (u j).1 (k j)) *
              (∏ j : Fin d,
                have hu : (u j).1.Nonempty := (Finset.mem_filter.mp (u j).2).2
                have hlast : (u j).1.card - 1 < (u j).1.card :=
                  Nat.sub_lt hu.card_pos zero_lt_one
                χ j ((u j).1.orderEmbOfFin rfl ⟨(u j).1.card - 1, hlast⟩)
                  (k j ⟨(u j).1.card - 1, hlast⟩) (z j))
      else 0

/-- Definitional unfolding of `tpmlApprox`. -/
theorem tpmlApprox_def {d : ℕ} [NeZero d] {Ω : Fin d → Type*} (N : Fin d → ℕ → ℕ)
    (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    (ω : Fin d → ℝ) (ℓ : ℝ) (f : (∀ j, Ω j) → ℝ) (z : ∀ j, Ω j) :
    tpmlApprox N x χ ω ℓ f z =
      ∑ lam ∈ SparseGrid.anisotropicSurface ω ℓ,
        ∑ β : Fin d → Fin 2,
          if (fun j ↦ lam j + (β j : ℕ)) ∈ SparseGrid.anisotropicOneIdxSet ω ℓ then
            ∑ u : ∀ j : Fin d, orderedSubsets (lam j),
              tpmlSign β (fun j ↦ (u j).1) *
                ∑ k : ∀ j : Fin d, (r : Fin (u j).1.card) →
                  Fin (N j ((u j).1.orderEmbOfFin rfl r)),
                  f (fun j ↦
                    have hu : (u j).1.Nonempty := (Finset.mem_filter.mp (u j).2).2
                    x j ((u j).1.orderEmbOfFin rfl ⟨0, hu.card_pos⟩) (k j ⟨0, hu.card_pos⟩)) *
                  (∏ j : Fin d, tpmlPathCoeff (x j) (χ j) (u j).1 (k j)) *
                  (∏ j : Fin d,
                    have hu : (u j).1.Nonempty := (Finset.mem_filter.mp (u j).2).2
                    have hlast : (u j).1.card - 1 < (u j).1.card :=
                      Nat.sub_lt hu.card_pos zero_lt_one
                    χ j ((u j).1.orderEmbOfFin rfl ⟨(u j).1.card - 1, hlast⟩)
                      (k j ⟨(u j).1.card - 1, hlast⟩) (z j))
          else 0 := rfl

/-- Tensor product multilevel approximation restricted to continuous functions
`\mathbf{f} \in C(\Omega^\otimes)` (`\label{def:TPMLGeneralRepresentation}`, `main.tex:247`). -/
noncomputable def tpmlApproxC {d : ℕ} [NeZero d] {Ω : Fin d → Type*}
    [∀ j, TopologicalSpace (Ω j)]
    (N : Fin d → ℕ → ℕ) (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    (ω : Fin d → ℝ) (ℓ : ℝ) (f : C(∀ j, Ω j, ℝ)) (z : ∀ j, Ω j) : ℝ :=
  tpmlApprox N x χ ω ℓ f z

/-- Definitional unfolding of `tpmlApproxC`. -/
theorem tpmlApproxC_def {d : ℕ} [NeZero d] {Ω : Fin d → Type*} [∀ j, TopologicalSpace (Ω j)]
    (N : Fin d → ℕ → ℕ) (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    (ω : Fin d → ℝ) (ℓ : ℝ) (f : C(∀ j, Ω j, ℝ)) (z : ∀ j, Ω j) :
    tpmlApproxC N x χ ω ℓ f z = tpmlApprox N x χ ω ℓ f z := rfl

/-! ### 3. Tensor Product Combined Operator & Smolyak Combination Equivalence -/

/-- Tensor product of direction-wise combined operators
`(\mathcal{I}^{(1)}_{\mathfrak{u}^{(1)}} \otimes \cdots \otimes
\mathcal{I}^{(d)}_{\mathfrak{u}^{(d)}})(\mathbf{f})(\mathbf{x})`
(`main.tex:314-315`, `382-391`). Returns `0` if any `\mathfrak{u}^{(j)}` is empty. -/
def tensorCombinedOp {d : ℕ} {Ω : Fin d → Type*} (N : Fin d → ℕ → ℕ)
    (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    (u : Fin d → Finset ℕ) (f : (∀ j, Ω j) → ℝ) (z : ∀ j, Ω j) : ℝ :=
  if hu : ∀ j, (u j).Nonempty then
    ∑ k : ∀ j : Fin d, (r : Fin (u j).card) → Fin (N j ((u j).orderEmbOfFin rfl r)),
      f (fun j ↦ x j ((u j).orderEmbOfFin rfl ⟨0, (hu j).card_pos⟩)
        (k j ⟨0, (hu j).card_pos⟩)) *
      (∏ j : Fin d, tpmlPathCoeff (x j) (χ j) (u j) (k j)) *
      (∏ j : Fin d,
        have hlast : (u j).card - 1 < (u j).card := Nat.sub_lt (hu j).card_pos zero_lt_one
        χ j ((u j).orderEmbOfFin rfl ⟨(u j).card - 1, hlast⟩)
          (k j ⟨(u j).card - 1, hlast⟩) (z j))
  else 0

/-- Definitional unfolding of `tensorCombinedOp` when every `\mathfrak{u}^{(j)}` is nonempty. -/
theorem tensorCombinedOp_of_nonempty {d : ℕ} {Ω : Fin d → Type*} (N : Fin d → ℕ → ℕ)
    (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    {u : Fin d → Finset ℕ} (hu : ∀ j, (u j).Nonempty)
    (f : (∀ j, Ω j) → ℝ) (z : ∀ j, Ω j) :
    tensorCombinedOp N x χ u f z =
      ∑ k : ∀ j : Fin d, (r : Fin (u j).card) → Fin (N j ((u j).orderEmbOfFin rfl r)),
        f (fun j ↦ x j ((u j).orderEmbOfFin rfl ⟨0, (hu j).card_pos⟩)
          (k j ⟨0, (hu j).card_pos⟩)) *
        (∏ j : Fin d, tpmlPathCoeff (x j) (χ j) (u j) (k j)) *
        (∏ j : Fin d,
          have hlast : (u j).card - 1 < (u j).card := Nat.sub_lt (hu j).card_pos zero_lt_one
          χ j ((u j).orderEmbOfFin rfl ⟨(u j).card - 1, hlast⟩)
            (k j ⟨(u j).card - 1, hlast⟩) (z j)) := by
  simp [tensorCombinedOp, hu]

/-- On a separable tensor-product function `\mathbf{f}(\mathbf{z}) = \prod_{j=1}^d g_j(z_j)`,
`tensorCombinedOp` factors into the product of direction-wise combined operators
`\prod_{j=1}^d \mathcal{I}^{(j)}_{\mathfrak{u}^{(j)}}(g_j)(z_j)`. -/
theorem tensorCombinedOp_pureTensor {d : ℕ} {Ω : Fin d → Type*} (N : Fin d → ℕ → ℕ)
    (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    {u : Fin d → Finset ℕ} (hu : ∀ j, (u j).Nonempty)
    (g : ∀ j, Ω j → ℝ) (z : ∀ j, Ω j) :
    tensorCombinedOp N x χ u (fun w ↦ ∏ j, g j (w j)) z =
      ∏ j : Fin d, KernelMultilevel.combinedOp (N j) (x j) (χ j) (u j) (g j) (z j) := by
  rw [tensorCombinedOp_of_nonempty N x χ hu]
  let factor : ∀ j : Fin d,
      ((r : Fin (u j).card) → Fin (N j ((u j).orderEmbOfFin rfl r))) → ℝ :=
    fun j kj ↦
      have hlast : (u j).card - 1 < (u j).card := Nat.sub_lt (hu j).card_pos zero_lt_one
      KernelMultilevel.pathCoeff (x j) (χ j) (u j) kj *
        g j (x j ((u j).orderEmbOfFin rfl ⟨0, (hu j).card_pos⟩) (kj ⟨0, (hu j).card_pos⟩)) *
        χ j ((u j).orderEmbOfFin rfl ⟨(u j).card - 1, hlast⟩)
          (kj ⟨(u j).card - 1, hlast⟩) (z j)
  have hterm :
      (fun k : ∀ j : Fin d, (r : Fin (u j).card) → Fin (N j ((u j).orderEmbOfFin rfl r)) ↦
        (∏ j : Fin d, g j (x j ((u j).orderEmbOfFin rfl ⟨0, (hu j).card_pos⟩)
          (k j ⟨0, (hu j).card_pos⟩))) *
        (∏ j : Fin d, tpmlPathCoeff (x j) (χ j) (u j) (k j)) *
        (∏ j : Fin d,
          have hlast : (u j).card - 1 < (u j).card := Nat.sub_lt (hu j).card_pos zero_lt_one
          χ j ((u j).orderEmbOfFin rfl ⟨(u j).card - 1, hlast⟩)
            (k j ⟨(u j).card - 1, hlast⟩) (z j))) =
      fun k ↦ ∏ j : Fin d, factor j (k j) := by
    ext k
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [factor, tpmlPathCoeff_def]
    ring
  rw [hterm, ← Fintype.prod_sum factor]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [KernelMultilevel.combinedOp_def, hu j, factor]

/-- Tensor product of direction-wise multilevel operators
`(A^{(1)}_{\lambda_1} \otimes \cdots \otimes A^{(d)}_{\lambda_d})(\mathbf{f})(\mathbf{z})`
(`main.tex:157`, `251-267`). -/
def tensorMultilevelOp {d : ℕ} {Ω : Fin d → Type*} (N : Fin d → ℕ → ℕ)
    (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    (lam : Fin d → ℕ) (f : (∀ j, Ω j) → ℝ) (z : ∀ j, Ω j) : ℝ :=
  ∑ u : ∀ j : Fin d, orderedSubsets (lam j),
    ((-1 : ℝ) ^ (d + ∑ j : Fin d, (u j).1.card)) *
      tensorCombinedOp N x χ (fun j ↦ (u j).1) f z

/-- Definitional unfolding of `tensorMultilevelOp`. -/
theorem tensorMultilevelOp_def {d : ℕ} {Ω : Fin d → Type*} (N : Fin d → ℕ → ℕ)
    (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    (lam : Fin d → ℕ) (f : (∀ j, Ω j) → ℝ) (z : ∀ j, Ω j) :
    tensorMultilevelOp N x χ lam f z =
      ∑ u : ∀ j : Fin d, orderedSubsets (lam j),
        ((-1 : ℝ) ^ (d + ∑ j : Fin d, (u j).1.card)) *
          tensorCombinedOp N x χ (fun j ↦ (u j).1) f z := rfl

/-- On a separable tensor-product function `\mathbf{f}(\mathbf{z}) = \prod_{j=1}^d g_j(z_j)`,
`tensorMultilevelOp` factors into `\prod_{j=1}^d A^{(j)}_{\lambda_j}(g_j)(z_j)`. -/
theorem tensorMultilevelOp_pureTensor {d : ℕ} {Ω : Fin d → Type*} (N : Fin d → ℕ → ℕ)
    (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    (lam : Fin d → ℕ) (g : ∀ j, Ω j → ℝ) (z : ∀ j, Ω j) :
    tensorMultilevelOp N x χ lam (fun w ↦ ∏ j, g j (w j)) z =
      ∏ j : Fin d, KernelMultilevel.multilevelApprox (N j) (x j) (χ j) (lam j) (g j) (z j) := by
  rw [tensorMultilevelOp_def]
  let factor : ∀ j : Fin d, orderedSubsets (lam j) → ℝ := fun j uj ↦
    ((-1 : ℝ) ^ (uj.1.card + 1)) *
      KernelMultilevel.combinedOp (N j) (x j) (χ j) uj.1 (g j) (z j)
  have hterm :
      (fun u : ∀ j : Fin d, orderedSubsets (lam j) ↦
        ((-1 : ℝ) ^ (d + ∑ j : Fin d, (u j).1.card)) *
          tensorCombinedOp N x χ (fun j ↦ (u j).1) (fun w ↦ ∏ j, g j (w j)) z) =
      fun u ↦ ∏ j : Fin d, factor j (u j) := by
    ext u
    have hu : ∀ j, ((u j).1).Nonempty := fun j ↦ (Finset.mem_filter.mp (u j).2).2
    rw [tensorCombinedOp_pureTensor N x χ hu, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    have hsum : (∑ j : Fin d, ((u j).1.card + 1)) = (∑ j : Fin d, (u j).1.card) + d := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    omega
  rw [hterm, ← Fintype.prod_sum factor]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [KernelMultilevel.multilevelApprox_apply]
  exact Finset.sum_coe_sort (orderedSubsets (lam j))
    (fun s ↦ ((-1 : ℝ) ^ (s.card + 1)) *
      KernelMultilevel.combinedOp (N j) (x j) (χ j) s (g j) (z j))

/-- **Smolyak combination representation of the TPML operator**:
`\mathcal{A}_{\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)}(\mathbf{f})` equals Smolyak's
combination sum (`main.tex:157`) applied to the tensor-product multilevel operators
`tensorMultilevelOp`. -/
theorem tpmlApprox_eq_smolyakCombination {d : ℕ} [NeZero d] {Ω : Fin d → Type*}
    (N : Fin d → ℕ → ℕ) (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    (ω : Fin d → ℝ) (ℓ : ℝ) (f : (∀ j, Ω j) → ℝ) (z : ∀ j, Ω j) :
    tpmlApprox N x χ ω ℓ f z =
      ∑ lam ∈ SparseGrid.anisotropicSurface ω ℓ,
        ∑ β : Fin d → Fin 2,
          if (fun j ↦ lam j + (β j : ℕ)) ∈ SparseGrid.anisotropicOneIdxSet ω ℓ then
            ((-1 : ℝ) ^ (∑ j : Fin d, (β j : ℕ))) * tensorMultilevelOp N x χ lam f z
          else 0 := by
  rw [tpmlApprox_def]
  refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  split_ifs with hmem
  · rw [tensorMultilevelOp_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hu : ∀ j, ((u j).1).Nonempty := fun j ↦ (Finset.mem_filter.mp (u j).2).2
    rw [tensorCombinedOp_of_nonempty N x χ hu, tpmlSign_def, ← mul_assoc, ← pow_add]
    congr 2
    omega
  · rfl

/-- On separable functions `\mathbf{f}(\mathbf{z}) = \prod_{j=1}^d g_j(z_j)`, the TPML
operator equals the anisotropic Smolyak combination sum of products of univariate multilevel
approximants `A^{(j)}_{\lambda_j}(g_j)(z_j)`. -/
theorem tpmlApprox_pureTensor {d : ℕ} [NeZero d] {Ω : Fin d → Type*}
    (N : Fin d → ℕ → ℕ) (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    (ω : Fin d → ℝ) (ℓ : ℝ) (g : ∀ j, Ω j → ℝ) (z : ∀ j, Ω j) :
    tpmlApprox N x χ ω ℓ (fun w ↦ ∏ j, g j (w j)) z =
      ∑ lam ∈ SparseGrid.anisotropicSurface ω ℓ,
        ∑ β : Fin d → Fin 2,
          if (fun j ↦ lam j + (β j : ℕ)) ∈ SparseGrid.anisotropicOneIdxSet ω ℓ then
            ((-1 : ℝ) ^ (∑ j : Fin d, (β j : ℕ))) *
              ∏ j : Fin d, KernelMultilevel.multilevelApprox (N j) (x j) (χ j) (lam j) (g j) (z j)
          else 0 := by
  rw [tpmlApprox_eq_smolyakCombination]
  refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  split_ifs
  · rw [tensorMultilevelOp_pureTensor]
  · rfl

/-! ### 4. Sparse-Grid Evaluation Support -/

/-- The finite set of level-`i` sites in direction `j`. -/
def levelSiteFinset {Ω : Type*} [DecidableEq Ω] (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (i : ℕ) : Finset Ω :=
  Finset.univ.image (x i)

/-- Definitional unfolding of `levelSiteFinset`. -/
theorem levelSiteFinset_def {Ω : Type*} [DecidableEq Ω] (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (i : ℕ) :
    levelSiteFinset N x i = Finset.univ.image (x i) := rfl

/-- **Sparse-grid evaluation property** (`\label{rem:OnTPML}`(1), `main.tex:284-286`):
`\mathcal{A}_{\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)}(\mathbf{f})` evaluates `\mathbf{f}`
solely at points belonging to the anisotropic sparse grid
`\mathcal{H}_{\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)}`. -/
theorem tpmlApprox_congr_on_anisotropicSparseGrid {d : ℕ} [NeZero d] {Ω : Fin d → Type*}
    [∀ j, DecidableEq (Ω j)] (N : Fin d → ℕ → ℕ)
    (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    {ω : Fin d → ℝ} (hω : ∀ j, 0 < ω j) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {f₁ f₂ : (∀ j, Ω j) → ℝ}
    (hf : ∀ y ∈ SparseGrid.anisotropicSparseGrid
      (fun j i ↦ levelSiteFinset (N j) (x j) i) ω ℓ, f₁ y = f₂ y)
    (z : ∀ j, Ω j) :
    tpmlApprox N x χ ω ℓ f₁ z = tpmlApprox N x χ ω ℓ f₂ z := by
  rw [tpmlApprox_def, tpmlApprox_def]
  refine Finset.sum_congr rfl fun lam hlam ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  split_ifs with hmem
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    refine hf _ ?_
    rw [SparseGrid.mem_anisotropicSparseGrid_iff]
    have hlam_mem : lam ∈ SparseGrid.anisotropicOneIdxSet ω ℓ :=
      SparseGrid.anisotropicSurface_subset ω ℓ hlam
    have hu_le : ∀ j, (u j).1.orderEmbOfFin rfl
        ⟨0, (Finset.mem_filter.mp (u j).2).2.card_pos⟩ ≤ lam j := fun j ↦
      (orderEmb_mem_Icc_of_mem_orderedSubsets (u j).2 _).2
    have hu_ge : ∀ j, 1 ≤ (u j).1.orderEmbOfFin rfl
        ⟨0, (Finset.mem_filter.mp (u j).2).2.card_pos⟩ := fun j ↦
      (orderEmb_mem_Icc_of_mem_orderedSubsets (u j).2 _).1
    refine ⟨fun j ↦ (u j).1.orderEmbOfFin rfl
      ⟨0, (Finset.mem_filter.mp (u j).2).2.card_pos⟩, ?_, fun j ↦ ?_⟩
    · rw [SparseGrid.mem_anisotropicOneIdxSet_iff hω hℓ] at hlam_mem ⊢
      refine ⟨hu_ge, ?_⟩
      calc
        ∑ j : Fin d,
            (((u j).1.orderEmbOfFin rfl ⟨0, (Finset.mem_filter.mp (u j).2).2.card_pos⟩ : ℝ) - 1) *
              ω j ≤
          ∑ j : Fin d, ((lam j : ℝ) - 1) * ω j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (sub_le_sub_right (Nat.cast_le.mpr (hu_le j)) 1) (le_of_lt (hω j))
        _ ≤ ℓ * SparseGrid.anisotropicMinWeight ω := hlam_mem.2
    · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · rfl

end Papers.arxiv_2502_03881
