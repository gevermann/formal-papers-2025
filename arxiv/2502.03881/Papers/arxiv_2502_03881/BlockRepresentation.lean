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

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Papers.arxiv_2502_03881.OfflineMatrix

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Offline Block-Matrix Factorization and Final TPML Representation

This module formalizes the second half of Section 3.1 (`\label{cor:InnermostSum}` through
`\label{thrm:FinalRepresentation}`, `main.tex:431-529`, and `main.tex:831`) of Markus Büttner,
Rüdiger Kempf, and Holger Wendland, *"Numerical Aspects of the Tensor Product Multilevel Method
for High-Dimensional, Kernel-Based Reconstruction on Sparse Grids"* (`arXiv:2502.03881`, 2025),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2502_03881.orderedSubsetsWithMinMax`,
  `Papers.arxiv_2502_03881.sumMatrix`, `Papers.arxiv_2502_03881.sumMatrix_indep_of_le`:
  the pre-computable sum matrices `S^{(j)}_{m,p} \in \mathbb{R}^{N^{(j)}_m \times N^{(j)}_p}`
  (`\label{eq:SumMatrix}`, `main.tex:433-438`) obtained by summing `(-1)^{\#\overline{\mathfrak{u}}}
  P^{(j)}_{\overline{\mathfrak{u}}}` over ordered subsets `\overline{\mathfrak{u}}` with minimum
  `m` and maximum `p`, together with independence of the ambient level bound `L \ge p`
  (`\label{eq:LargeSMatrix}`(1), `main.tex:450-452`).
* `Papers.arxiv_2502_03881.innermostSum_eq_sum_sumMatrix_mulVec`: grouping ordered subsets with
  given minimum `u_1` by their maximum element `p \in \{u_1, \dots, \lambda_j\}` to factor the
  innermost sum through `S^{(j)}_{u_1, p} \mathbf{r}^{(j)}_p(z)` (`\label{cor:InnermostSum}`,
  `main.tex:431-448`).
* `Papers.arxiv_2502_03881.alphaRowMatrix`, `Papers.arxiv_2502_03881.largeSMatrix`,
  `Papers.arxiv_2502_03881.xiBlock`, `Papers.arxiv_2502_03881.xiBlockMatrix`,
  `Papers.arxiv_2502_03881.xiBlockMatrix_eq_blockDiagonal_mul_largeSMatrix_mul_blockDiagEval`:
  the upper-triangular block matrix `\mathbf{S}^{(j)}` (`\label{eq:LargeSMatrix}`,
  `main.tex:459-467`), the evaluation-dependent block matrix `\boldsymbol{\Xi}^{(j)}(x^{(j)})`,
  and its three-factor block-diagonal decomposition (`\label{eq:defXXi}`, `main.tex:484-501`).
* `Papers.arxiv_2502_03881.tpmlApprox_eq_finalRepresentation`,
  `Papers.arxiv_2502_03881.tpmlApprox_eq_finalRepresentation_maxLevel`:
  the final pre-computed representation of the tensor product multilevel operator
  `\mathcal{A}_{\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)}(\mathbf{f})(\mathbf{x})`
  (`\label{thrm:FinalRepresentation}`,
  `main.tex:510-529`).

## Source correspondence

* `main.tex` (`\label{sec:Efficient Evaluations}`, lines
  431--529; `\label{app:Proofs}`, line 831).

## Formalization Notes

* In `main.tex:480`, `\mathbf{A}^{(j)}_i` is displayed as a column stack of column vectors
  `\boldsymbol{\alpha}^{(j)}_{i,k}`; `alphaRowMatrix` places `\boldsymbol{\alpha}_{i,k}^\top`
  in row `k` so that `\mathbf{A}_i \mathbf{v}` has `k`-th entry
  `\boldsymbol{\alpha}_{i,k}^\top \mathbf{v}` as used in `\label{eq:defXXi}` (`main.tex:484-501`).
-/

@[expose] public section

namespace Papers.arxiv_2502_03881

open PaperLib
open scoped Matrix

/-! ### 1. Sum Matrices `S_{m,p}` and Level-Bound Independence -/

/-- Ordered level subsets `\overline{\mathfrak{u}} \subseteq \{1, \dots, L\}` whose minimal
element equals `m` and whose maximal element equals `p` (`\label{eq:SumMatrix}`,
`main.tex:433-438`). -/
def orderedSubsetsWithMinMax (L m p : ℕ) : Finset (Finset ℕ) :=
  (orderedSubsets L).filter fun u ↦
    ∃ hu : u.Nonempty,
      u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = m ∧
      u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩ = p

/-- Definitional unfolding of `orderedSubsetsWithMinMax`. -/
theorem orderedSubsetsWithMinMax_def (L m p : ℕ) :
    orderedSubsetsWithMinMax L m p =
      (orderedSubsets L).filter fun u ↦
        ∃ hu : u.Nonempty,
          u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = m ∧
          u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩ = p := rfl

/-- Membership characterization for `orderedSubsetsWithMinMax L m p`. -/
@[simp, grind =]
theorem mem_orderedSubsetsWithMinMax {L m p : ℕ} {u : Finset ℕ} :
    u ∈ orderedSubsetsWithMinMax L m p ↔
      u ∈ orderedSubsets L ∧
        ∃ hu : u.Nonempty,
          u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = m ∧
          u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩ = p := by
  simp [orderedSubsetsWithMinMax_def]

private theorem mem_orderedSubsets_of_max_le {L₁ L₂ : ℕ} {u : Finset ℕ}
    (hu₁ : u ∈ orderedSubsets L₁) (hne : u.Nonempty)
    (hmax : u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hne.card_pos zero_lt_one⟩ ≤ L₂) :
    u ∈ orderedSubsets L₂ := by
  rw [mem_orderedSubsets] at hu₁ ⊢
  refine ⟨fun y hy ↦ ?_, hne⟩
  have h1 : 1 ≤ y := (Finset.mem_Icc.mp (hu₁.1 hy)).1
  let r : Fin u.card := (u.orderIsoOfFin rfl).symm ⟨y, hy⟩
  have hlast_idx : r ≤ ⟨u.card - 1, Nat.sub_lt hne.card_pos zero_lt_one⟩ :=
    Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt r.2)
  have hy_eq : u.orderEmbOfFin rfl r = y :=
    congrArg (fun z : u ↦ z.1) ((u.orderIsoOfFin rfl).apply_symm_apply ⟨y, hy⟩)
  have hy_le : y ≤ L₂ := by
    calc
      y = u.orderEmbOfFin rfl r := hy_eq.symm
      _ ≤ u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hne.card_pos zero_lt_one⟩ :=
        (u.orderEmbOfFin rfl).monotone hlast_idx
      _ ≤ L₂ := hmax
  exact Finset.mem_Icc.mpr ⟨h1, hy_le⟩

/-- When `p ≤ L₁` and `p ≤ L₂`, the family of ordered subsets with minimum `m` and maximum `p` is
independent of the ambient upper bound `L₁` or `L₂`. -/
theorem orderedSubsetsWithMinMax_eq_of_le {L₁ L₂ m p : ℕ} (h₁ : p ≤ L₁) (h₂ : p ≤ L₂) :
    orderedSubsetsWithMinMax L₁ m p = orderedSubsetsWithMinMax L₂ m p := by
  ext u
  simp only [mem_orderedSubsetsWithMinMax]
  constructor
  · rintro ⟨hu, hne, hmin, hmax⟩
    refine ⟨mem_orderedSubsets_of_max_le hu hne (hmax.le.trans h₂), hne, hmin, hmax⟩
  · rintro ⟨hu, hne, hmin, hmax⟩
    refine ⟨mem_orderedSubsets_of_max_le hu hne (hmax.le.trans h₁), hne, hmin, hmax⟩

/-- Offline sum matrix
`S_{m,p} = \sum_{\substack{\overline{\mathfrak{u}} \subseteq \{1, \dots, L\} \\
\overline{u}_1 = m, \, \overline{u}_{\#\overline{\mathfrak{u}}} = p}}
(-1)^{\#\overline{\mathfrak{u}}} P_{\overline{\mathfrak{u}}} \in \mathbb{R}^{N_m \times N_p}`
defined in `\label{eq:SumMatrix}` (`main.tex:433-438`). -/
def sumMatrix {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (L m p : ℕ) : Matrix (Fin (N m)) (Fin (N p)) ℝ :=
  ∑ u : orderedSubsetsWithMinMax L m p,
    have hu : u.1.Nonempty := (mem_orderedSubsets.mp (mem_orderedSubsetsWithMinMax.mp u.2).1).2
    have hmin : u.1.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = m :=
      (mem_orderedSubsetsWithMinMax.mp u.2).2.choose_spec.1
    have hmax : u.1.orderEmbOfFin rfl ⟨u.1.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩ = p :=
      (mem_orderedSubsetsWithMinMax.mp u.2).2.choose_spec.2
    ((-1 : ℝ) ^ u.1.card) •
      Matrix.of fun (a : Fin (N m)) (b : Fin (N p)) ↦
        productMatrix Φ N x α u.1 hu
          (Fin.cast (congrArg N hmin.symm) a)
          (Fin.cast (congrArg N hmax.symm) b)

/-- Definitional unfolding of `sumMatrix`. -/
theorem sumMatrix_def {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (L m p : ℕ) :
    sumMatrix Φ N x α L m p =
      ∑ u : orderedSubsetsWithMinMax L m p,
        have hu : u.1.Nonempty := (mem_orderedSubsets.mp (mem_orderedSubsetsWithMinMax.mp u.2).1).2
        have hmin : u.1.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = m :=
          (mem_orderedSubsetsWithMinMax.mp u.2).2.choose_spec.1
        have hmax : u.1.orderEmbOfFin rfl ⟨u.1.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩ = p :=
          (mem_orderedSubsetsWithMinMax.mp u.2).2.choose_spec.2
        ((-1 : ℝ) ^ u.1.card) •
          Matrix.of fun (a : Fin (N m)) (b : Fin (N p)) ↦
            productMatrix Φ N x α u.1 hu
              (Fin.cast (congrArg N hmin.symm) a)
              (Fin.cast (congrArg N hmax.symm) b) := rfl

/-- **Level-bound independence of `S_{m,p}`** (`\label{eq:LargeSMatrix}`(1), `main.tex:450-452`):
whenever `p ≤ L₁` and `p ≤ L₂`, `S_{m,p}` computed with ambient level bound `L₁` agrees with
`S_{m,p}` computed with ambient level bound `L₂`. -/
theorem sumMatrix_indep_of_le {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    {L₁ L₂ m p : ℕ} (h₁ : p ≤ L₁) (h₂ : p ≤ L₂) :
    sumMatrix Φ N x α L₁ m p = sumMatrix Φ N x α L₂ m p := by
  have hset := orderedSubsetsWithMinMax_eq_of_le (m := m) h₁ h₂
  rw [sumMatrix_def, sumMatrix_def]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun u ↦ by rw [hset]) _ _ fun _ ↦ rfl

/-! ### 2. Grouping by Maximum Level -/

private theorem cast_matrix_mulVec_kernelEvalVec {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    {u : Finset ℕ} (hu : u.Nonempty) {m p : ℕ}
    (hmin : u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = m)
    (hmax : u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩ = p)
    (z : Ω) :
    (fun r : Fin (N m) ↦
      (productMatrix Φ N x α u hu *ᵥ
        KernelMultilevel.kernelEvalVec
          (Φ (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩))
          (x (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩)) z)
        (Fin.cast (congrArg N hmin.symm) r)) =
      (Matrix.of fun (a : Fin (N m)) (b : Fin (N p)) ↦
        productMatrix Φ N x α u hu
          (Fin.cast (congrArg N hmin.symm) a)
          (Fin.cast (congrArg N hmax.symm) b)) *ᵥ
        KernelMultilevel.kernelEvalVec (Φ p) (x p) z := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, KernelMultilevel.kernelEvalVec_apply]
  let eB : Fin (N (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩)) ≃
      Fin (N p) :=
    { toFun := Fin.cast (congrArg N hmax)
      invFun := Fin.cast (congrArg N hmax.symm)
      left_inv := fun b ↦ by ext; rfl
      right_inv := fun b ↦ by ext; rfl }
  refine Fintype.sum_equiv eB _ _ fun b ↦ ?_
  have hx_eq :
      x p (eB b) =
        x (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩) b := by
    subst hmax
    rfl
  have hΦ_eq : Φ p = Φ (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩) := by
    subst hmax
    rfl
  have hb_cast : Fin.cast (congrArg N hmax.symm) (eB b) = b := by
    ext
    rfl
  rw [hb_cast, hx_eq, hΦ_eq]

/-- **Innermost sum factorization** (`\label{cor:InnermostSum}`,
`main.tex:431-448`): for `1 ≤ u₁ ≤ L`, grouping ordered subsets
`\widetilde{\mathfrak{u}} \subseteq \{1, \dots, L\}` with minimum `u₁` by their maximum element
`p \in \{u₁, \dots, L\}` rewrites the sum of `(-1)^{\#\widetilde{\mathfrak{u}}}
P_{\widetilde{\mathfrak{u}}} \mathbf{r}_{\widetilde{u}_{\#\widetilde{\mathfrak{u}}}}(z)` as
`\sum_{p = u₁}^L S_{u₁, p} \mathbf{r}_p(z)`. -/
theorem innermostSum_eq_sum_sumMatrix_mulVec {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    {L u₁ : ℕ} (hu₁_pos : 1 ≤ u₁) (hu₁_le : u₁ ≤ L) (z : Ω) :
    (∑ u : orderedSubsetsWithMin L u₁,
      have hu : u.1.Nonempty := (mem_orderedSubsets.mp (mem_orderedSubsetsWithMin.mp u.2).1).2
      have hmin : u.1.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = u₁ :=
        (mem_orderedSubsetsWithMin.mp u.2).2.choose_spec
      ((-1 : ℝ) ^ u.1.card) •
        fun r : Fin (N u₁) ↦
          (productMatrix Φ N x α u.1 hu *ᵥ
            KernelMultilevel.kernelEvalVec
              (Φ (u.1.orderEmbOfFin rfl ⟨u.1.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩))
              (x (u.1.orderEmbOfFin rfl ⟨u.1.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩)) z)
            (Fin.cast (congrArg N hmin.symm) r)) =
      ∑ p ∈ Finset.Icc u₁ L,
        sumMatrix Φ N x α L u₁ p *ᵥ KernelMultilevel.kernelEvalVec (Φ p) (x p) z := by
  have _ := hu₁_pos
  have _ := hu₁_le
  let maxElem : orderedSubsetsWithMin L u₁ → Finset.Icc u₁ L := fun u ↦
    have hu : u.1.Nonempty := (mem_orderedSubsets.mp (mem_orderedSubsetsWithMin.mp u.2).1).2
    have hmin : u.1.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = u₁ :=
      (mem_orderedSubsetsWithMin.mp u.2).2.choose_spec
    have hlow : u₁ ≤ u.1.orderEmbOfFin rfl ⟨u.1.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩ := by
      calc
        u₁ = u.1.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ := hmin.symm
        _ ≤ u.1.orderEmbOfFin rfl ⟨u.1.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩ :=
          (u.1.orderEmbOfFin rfl).monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    have hhigh : u.1.orderEmbOfFin rfl ⟨u.1.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩ ≤ L :=
      (orderEmb_mem_Icc_of_mem_orderedSubsets (mem_orderedSubsetsWithMin.mp u.2).1 _).2
    ⟨u.1.orderEmbOfFin rfl ⟨u.1.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩,
      Finset.mem_Icc.mpr ⟨hlow, hhigh⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := maxElem) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  rw [← Finset.sum_coe_sort (Finset.Icc u₁ L)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_coe_sort]
  let eFib :
      (Finset.univ.filter fun u : orderedSubsetsWithMin L u₁ ↦ maxElem u = p) ≃
        orderedSubsetsWithMinMax L u₁ p.1 :=
    { toFun := fun ⟨u, hu_p⟩ ↦
        have hu : u.1.Nonempty := (mem_orderedSubsets.mp (mem_orderedSubsetsWithMin.mp u.2).1).2
        have hmin : u.1.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = u₁ :=
          (mem_orderedSubsetsWithMin.mp u.2).2.choose_spec
        have hmax :
            u.1.orderEmbOfFin rfl ⟨u.1.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩ = p.1 :=
          congrArg Subtype.val (Finset.mem_filter.mp hu_p).2
        ⟨u.1, mem_orderedSubsetsWithMinMax.mpr
          ⟨(mem_orderedSubsetsWithMin.mp u.2).1, ⟨hu, hmin, hmax⟩⟩⟩
      invFun := fun u' ↦
        have hu : u'.1.Nonempty :=
          (mem_orderedSubsets.mp (mem_orderedSubsetsWithMinMax.mp u'.2).1).2
        have hmin : u'.1.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = u₁ :=
          (mem_orderedSubsetsWithMinMax.mp u'.2).2.choose_spec.1
        have hmax :
            u'.1.orderEmbOfFin rfl ⟨u'.1.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩ = p.1 :=
          (mem_orderedSubsetsWithMinMax.mp u'.2).2.choose_spec.2
        ⟨⟨u'.1, mem_orderedSubsetsWithMin.mpr
            ⟨(mem_orderedSubsetsWithMinMax.mp u'.2).1, ⟨hu, hmin⟩⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hmax⟩⟩
      left_inv := fun ⟨u, _⟩ ↦ by ext; rfl
      right_inv := fun u' ↦ by ext; rfl }
  rw [sumMatrix_def, Matrix.sum_mulVec]
  refine Fintype.sum_equiv eFib _ _ fun ⟨u, hu_p⟩ ↦ ?_
  have hu : u.1.Nonempty := (mem_orderedSubsets.mp (mem_orderedSubsetsWithMin.mp u.2).1).2
  have hmin : u.1.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = u₁ :=
    (mem_orderedSubsetsWithMin.mp u.2).2.choose_spec
  have hmax : u.1.orderEmbOfFin rfl ⟨u.1.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩ = p.1 :=
    congrArg Subtype.val (Finset.mem_filter.mp hu_p).2
  dsimp only [eFib, Equiv.coe_fn_mk]
  rw [Matrix.smul_mulVec]
  congr 1
  exact cast_matrix_mulVec_kernelEvalVec Φ N x α hu hmin hmax z

/-! ### 3. Block Matrices `\mathbf{S}`, `\mathbf{A}_i`, and `\boldsymbol{\Xi}(z)` -/

/-- Coefficient row matrix `\mathbf{A}_i \in \mathbb{R}^{N_i \times N_i}` (`main.tex:480`),
whose `k`-th row equals `\boldsymbol{\alpha}_{i,k}^\top`, so that `(\mathbf{A}_i \mathbf{v})_k =
\boldsymbol{\alpha}_{i,k}^\top \mathbf{v}`. -/
def alphaRowMatrix (N : ℕ → ℕ) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ) (i : ℕ) :
    Matrix (Fin (N i)) (Fin (N i)) ℝ :=
  Matrix.of fun (k r : Fin (N i)) ↦ α i k r

/-- Definitional unfolding of `alphaRowMatrix`. -/
theorem alphaRowMatrix_def (N : ℕ → ℕ) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ) (i : ℕ) :
    alphaRowMatrix N α i = Matrix.of fun (k r : Fin (N i)) ↦ α i k r := rfl

/-- Entrywise evaluation of `alphaRowMatrix`. -/
@[simp, grind =]
theorem alphaRowMatrix_apply (N : ℕ → ℕ) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ) (i : ℕ)
    (k r : Fin (N i)) :
    alphaRowMatrix N α i k r = α i k r := rfl

/-- Matrix-vector multiplication by `alphaRowMatrix` computes the row-wise inner products
`(\mathbf{A}_i \mathbf{v})_k = \boldsymbol{\alpha}_{i,k}^\top \mathbf{v}`. -/
@[simp, grind =]
theorem alphaRowMatrix_mulVec_apply (N : ℕ → ℕ) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ) (i : ℕ)
    (v : Fin (N i) → ℝ) (k : Fin (N i)) :
    (alphaRowMatrix N α i *ᵥ v) k = α i k ⬝ᵥ v := rfl

/-- Upper-triangular block system matrix `\mathbf{S}` (`\label{eq:LargeSMatrix}`,
`main.tex:459-467`) with `(m, p)` block `S_{m+1, p+1}` for `m ≤ p` and `0` for `p < m`. -/
def largeSMatrix {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (L_max : ℕ) :
    Matrix (Σ m : Fin L_max, Fin (N (m.1 + 1))) (Σ p : Fin L_max, Fin (N (p.1 + 1))) ℝ :=
  Matrix.of fun a b ↦
    if a.1 ≤ b.1 then sumMatrix Φ N x α L_max (a.1.1 + 1) (b.1.1 + 1) a.2 b.2 else 0

/-- Definitional unfolding of `largeSMatrix`. -/
theorem largeSMatrix_def {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (L_max : ℕ) :
    largeSMatrix Φ N x α L_max =
      Matrix.of fun a b ↦
        if a.1 ≤ b.1 then sumMatrix Φ N x α L_max (a.1.1 + 1) (b.1.1 + 1) a.2 b.2 else 0 := rfl

/-- Entrywise evaluation of `largeSMatrix`. -/
@[simp, grind =]
theorem largeSMatrix_apply {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (L_max : ℕ)
    (a : Σ m : Fin L_max, Fin (N (m.1 + 1)))
    (b : Σ p : Fin L_max, Fin (N (p.1 + 1))) :
    largeSMatrix Φ N x α L_max a b =
      if a.1 ≤ b.1 then sumMatrix Φ N x α L_max (a.1.1 + 1) (b.1.1 + 1) a.2 b.2 else 0 := rfl

/-- Evaluation-dependent block vector
`\boldsymbol{\xi}_{m, p}(z) = \mathbf{A}_m S_{m, p} \mathbf{r}_p(z) \in \mathbb{R}^{N_m}`
(`main.tex:486-501`). -/
def xiBlock {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (L_max m p : ℕ) (z : Ω) : Fin (N m) → ℝ :=
  alphaRowMatrix N α m *ᵥ
    (sumMatrix Φ N x α L_max m p *ᵥ KernelMultilevel.kernelEvalVec (Φ p) (x p) z)

/-- Definitional unfolding of `xiBlock`. -/
theorem xiBlock_def {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (L_max m p : ℕ) (z : Ω) :
    xiBlock Φ N x α L_max m p z =
      alphaRowMatrix N α m *ᵥ
        (sumMatrix Φ N x α L_max m p *ᵥ KernelMultilevel.kernelEvalVec (Φ p) (x p) z) := rfl

/-- Coordinate evaluation of `xiBlock`:
`(\boldsymbol{\xi}_{m, p}(z))_k = \boldsymbol{\alpha}_{m,k}^\top S_{m,p} \mathbf{r}_p(z)`. -/
@[simp, grind =]
theorem xiBlock_apply {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (L_max m p : ℕ) (z : Ω) (k : Fin (N m)) :
    xiBlock Φ N x α L_max m p z k =
      α m k ⬝ᵥ (sumMatrix Φ N x α L_max m p *ᵥ KernelMultilevel.kernelEvalVec (Φ p) (x p) z) :=
  rfl

/-- Evaluation-dependent upper-triangular block matrix `\boldsymbol{\Xi}(z)`
(`\label{eq:defXXi}`, `main.tex:484-501`), whose `(m, p)` block column is
`\boldsymbol{\xi}_{m+1, p+1}(z)` for `m ≤ p` and `0` for `p < m`. -/
def xiBlockMatrix {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (L_max : ℕ) (z : Ω) :
    Matrix (Σ m : Fin L_max, Fin (N (m.1 + 1))) (Σ _ : Fin L_max, Unit) ℝ :=
  Matrix.of fun a b ↦
    if a.1 ≤ b.1 then xiBlock Φ N x α L_max (a.1.1 + 1) (b.1.1 + 1) z a.2 else 0

/-- Definitional unfolding of `xiBlockMatrix`. -/
theorem xiBlockMatrix_def {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (L_max : ℕ) (z : Ω) :
    xiBlockMatrix Φ N x α L_max z =
      Matrix.of fun a b ↦
        if a.1 ≤ b.1 then xiBlock Φ N x α L_max (a.1.1 + 1) (b.1.1 + 1) z a.2 else 0 := rfl

/-- Entrywise evaluation of `xiBlockMatrix`. -/
@[simp, grind =]
theorem xiBlockMatrix_apply {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (L_max : ℕ) (z : Ω)
    (a : Σ m : Fin L_max, Fin (N (m.1 + 1)))
    (b : Σ _ : Fin L_max, Unit) :
    xiBlockMatrix Φ N x α L_max z a b =
      if a.1 ≤ b.1 then xiBlock Φ N x α L_max (a.1.1 + 1) (b.1.1 + 1) z a.2 else 0 := rfl

/-- Reindexing the singleton block columns `Σ _ : Fin L_max, Unit` to `Fin L_max` yields the
`(\sum_{m=1}^{L_{\max}} N_m) \times L_{\max}` matrix with `(m, p)` block
`\boldsymbol{\xi}_{m+1, p+1}(z)` (`\label{eq:defXXi}`, `main.tex:484-489`). -/
theorem xiBlockMatrix_submatrix_unit_apply {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (L_max : ℕ) (z : Ω)
    (a : Σ m : Fin L_max, Fin (N (m.1 + 1))) (p : Fin L_max) :
    (xiBlockMatrix Φ N x α L_max z).submatrix id (fun q : Fin L_max ↦ ⟨q, ()⟩) a p =
      if a.1 ≤ p then xiBlock Φ N x α L_max (a.1.1 + 1) (p.1 + 1) z a.2 else 0 := rfl

/-- **Three-factor block-diagonal decomposition of `\boldsymbol{\Xi}(z)`**
(`\label{eq:defXXi}`, `main.tex:484-501`):
`\boldsymbol{\Xi}(z) = \mathrm{diag}(\mathbf{A}_1, \dots, \mathbf{A}_{L_{\max}}) \,
\mathbf{S} \, \mathrm{diag}(\mathbf{r}_1(z), \dots, \mathbf{r}_{L_{\max}}(z))`. -/
theorem xiBlockMatrix_eq_blockDiagonal_mul_largeSMatrix_mul_blockDiagEval
    {Ω : Type*} (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (α : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (L_max : ℕ) (z : Ω) :
    xiBlockMatrix Φ N x α L_max z =
      Matrix.blockDiagonal' (fun m : Fin L_max ↦ alphaRowMatrix N α (m.1 + 1)) *
        largeSMatrix Φ N x α L_max *
        Matrix.blockDiagonal'
          (fun p : Fin L_max ↦
            Matrix.replicateCol Unit
              (KernelMultilevel.kernelEvalVec (Φ (p.1 + 1)) (x (p.1 + 1)) z)) := by
  ext ⟨m, k⟩ ⟨p, ⟨⟩⟩
  rw [xiBlockMatrix_apply, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sigma]
  have hleft :
      ∀ m' : Fin L_max,
        (∑ r : Fin (N (m'.1 + 1)),
          Matrix.blockDiagonal'
              (fun m₀ : Fin L_max ↦ alphaRowMatrix N α (m₀.1 + 1)) ⟨m, k⟩ ⟨m', r⟩ *
            (largeSMatrix Φ N x α L_max *
              Matrix.blockDiagonal'
                (fun p₀ : Fin L_max ↦
                  Matrix.replicateCol Unit
                    (KernelMultilevel.kernelEvalVec (Φ (p₀.1 + 1)) (x (p₀.1 + 1)) z)))
              ⟨m', r⟩ ⟨p, ()⟩) =
          if m = m' then
            ∑ r : Fin (N (m.1 + 1)),
              alphaRowMatrix N α (m.1 + 1) k r *
                (largeSMatrix Φ N x α L_max *
                  Matrix.blockDiagonal'
                    (fun p₀ : Fin L_max ↦
                      Matrix.replicateCol Unit
                        (KernelMultilevel.kernelEvalVec (Φ (p₀.1 + 1)) (x (p₀.1 + 1)) z)))
                  ⟨m, r⟩ ⟨p, ()⟩
          else 0 := by
    intro m'
    by_cases hm : m = m'
    · subst hm
      simp [Matrix.blockDiagonal'_apply]
    · simp [Matrix.blockDiagonal'_apply, hm]
  simp_rw [hleft, Finset.sum_ite_eq, Finset.mem_univ]
  simp only [ite_true]
  have hright :
      ∀ r : Fin (N (m.1 + 1)),
        (largeSMatrix Φ N x α L_max *
          Matrix.blockDiagonal'
            (fun p₀ : Fin L_max ↦
              Matrix.replicateCol Unit
                (KernelMultilevel.kernelEvalVec (Φ (p₀.1 + 1)) (x (p₀.1 + 1)) z)))
          ⟨m, r⟩ ⟨p, ()⟩ =
          if m ≤ p then
            (sumMatrix Φ N x α L_max (m.1 + 1) (p.1 + 1) *ᵥ
              KernelMultilevel.kernelEvalVec (Φ (p.1 + 1)) (x (p.1 + 1)) z) r
          else 0 := by
    intro r
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    have hinner :
        ∀ p' : Fin L_max,
          (∑ j : Fin (N (p'.1 + 1)),
            largeSMatrix Φ N x α L_max ⟨m, r⟩ ⟨p', j⟩ *
              Matrix.blockDiagonal'
                (fun p₀ : Fin L_max ↦
                  Matrix.replicateCol Unit
                    (KernelMultilevel.kernelEvalVec (Φ (p₀.1 + 1)) (x (p₀.1 + 1)) z))
                ⟨p', j⟩ ⟨p, ()⟩) =
            if p' = p then
              ∑ j : Fin (N (p.1 + 1)),
                largeSMatrix Φ N x α L_max ⟨m, r⟩ ⟨p, j⟩ *
                  KernelMultilevel.kernelEvalVec (Φ (p.1 + 1)) (x (p.1 + 1)) z j
            else 0 := by
      intro p'
      by_cases hp : p' = p
      · subst hp
        simp [Matrix.blockDiagonal'_apply, Matrix.replicateCol_apply]
      · simp [Matrix.blockDiagonal'_apply, hp]
    simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, largeSMatrix_apply]
    simp only [ite_true]
    by_cases hmp : m ≤ p
    · simp [hmp, Matrix.mulVec, dotProduct]
    · simp [hmp]
  simp_rw [hright]
  by_cases hmp : m ≤ p
  · simp [hmp, Matrix.mulVec, dotProduct]
  · simp [hmp]

/-! ### 4. Final TPML Representation -/

/-- **Final pre-computed representation of the TPML operator**
(`\label{thrm:FinalRepresentation}`,
`main.tex:510-529`): whenever `L_max j ≥ SparseGrid.anisotropicMaxLevel ω ℓ j` in each coordinate
`j`, the tensor product multilevel approximation equals
`\sum_{\boldsymbol{\lambda} \in \mathcal{J}_{\boldsymbol{\omega}}(\ell, d)}
\sum_{\boldsymbol{\beta} \in \{0,1\}^d : \boldsymbol{\lambda} + \boldsymbol{\beta} \in
\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)} (-1)^{\|\boldsymbol{\beta}\|_1 + d}
\sum_{u_1} \sum_{k_1} \mathbf{f}(\mathbf{x}_{u_1, k_1})
\prod_{j=1}^d \sum_{m = u^{(j)}_1}^{\lambda_j}
(\boldsymbol{\xi}^{(j)}_{u^{(j)}_1, m}(x^{(j)}))_{k^{(j)}_1}`. -/
theorem tpmlApprox_eq_finalRepresentation {d : ℕ} [NeZero d] {Ω : Fin d → Type*}
    (Φ : ∀ j : Fin d, ℕ → Ω j → Ω j → ℝ) (N : Fin d → ℕ → ℕ)
    (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    (α : ∀ j i, Fin (N j i) → Fin (N j i) → ℝ)
    (hχ : ∀ j i k z, χ j i k z = KernelMultilevel.lagrangeFn (Φ j i) (x j i) (α j i) k z)
    {ω : Fin d → ℝ} (hω : ∀ j, 0 < ω j) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {L_max : Fin d → ℕ} (hL_max : ∀ j, SparseGrid.anisotropicMaxLevel ω ℓ j ≤ L_max j)
    (f : (∀ j, Ω j) → ℝ) (z : ∀ j, Ω j) :
    tpmlApprox N x χ ω ℓ f z =
      ∑ lam ∈ SparseGrid.anisotropicSurface ω ℓ,
        ∑ β : Fin d → Fin 2,
          if (fun j ↦ lam j + (β j : ℕ)) ∈ SparseGrid.anisotropicOneIdxSet ω ℓ then
            ((-1 : ℝ) ^ ((∑ j : Fin d, (β j : ℕ)) + d)) *
              ∑ u₁ : ∀ j : Fin d, Finset.Icc 1 (lam j),
                ∑ k₁ : ∀ j : Fin d, Fin (N j (u₁ j).1),
                  f (fun j ↦ x j (u₁ j).1 (k₁ j)) *
                    ∏ j : Fin d,
                      ∑ m ∈ Finset.Icc (u₁ j).1 (lam j),
                        xiBlock (Φ j) (N j) (x j) (α j) (L_max j) (u₁ j).1 m (z j) (k₁ j)
          else 0 := by
  have _ := hω
  have _ := hℓ
  rw [tpmlApprox_eq_intermediate Φ N x χ α hχ ω ℓ f z]
  refine Finset.sum_congr rfl fun lam hlam ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  split_ifs with hmem
  · congr 1
    refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    obtain ⟨hu₁_pos, hu₁_le⟩ := Finset.mem_Icc.mp (u₁ j).2
    have hlam_mem : lam ∈ SparseGrid.anisotropicOneIdxSet ω ℓ :=
      SparseGrid.anisotropicSurface_subset ω ℓ hlam
    have hlam_le_Lmax : lam j ≤ L_max j :=
      (SparseGrid.le_anisotropicMaxLevel_of_mem hlam_mem j).trans (hL_max j)
    rw [innermostSum_eq_sum_sumMatrix_mulVec (Φ j) (N j) (x j) (α j) hu₁_pos hu₁_le (z j),
      dotProduct_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le_lam : m ≤ lam j := (Finset.mem_Icc.mp hm).2
    rw [sumMatrix_indep_of_le (Φ j) (N j) (x j) (α j) hm_le_lam (hm_le_lam.trans hlam_le_Lmax),
      xiBlock_apply]
  · rfl

/-- Specialization of `tpmlApprox_eq_finalRepresentation` to the canonical anisotropic directional
maximum levels `L_max j = SparseGrid.anisotropicMaxLevel ω ℓ j` (`main.tex:513-527`). -/
theorem tpmlApprox_eq_finalRepresentation_maxLevel {d : ℕ} [NeZero d] {Ω : Fin d → Type*}
    (Φ : ∀ j : Fin d, ℕ → Ω j → Ω j → ℝ) (N : Fin d → ℕ → ℕ)
    (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    (α : ∀ j i, Fin (N j i) → Fin (N j i) → ℝ)
    (hχ : ∀ j i k z, χ j i k z = KernelMultilevel.lagrangeFn (Φ j i) (x j i) (α j i) k z)
    {ω : Fin d → ℝ} (hω : ∀ j, 0 < ω j) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (f : (∀ j, Ω j) → ℝ) (z : ∀ j, Ω j) :
    tpmlApprox N x χ ω ℓ f z =
      ∑ lam ∈ SparseGrid.anisotropicSurface ω ℓ,
        ∑ β : Fin d → Fin 2,
          if (fun j ↦ lam j + (β j : ℕ)) ∈ SparseGrid.anisotropicOneIdxSet ω ℓ then
            ((-1 : ℝ) ^ ((∑ j : Fin d, (β j : ℕ)) + d)) *
              ∑ u₁ : ∀ j : Fin d, Finset.Icc 1 (lam j),
                ∑ k₁ : ∀ j : Fin d, Fin (N j (u₁ j).1),
                  f (fun j ↦ x j (u₁ j).1 (k₁ j)) *
                    ∏ j : Fin d,
                      ∑ m ∈ Finset.Icc (u₁ j).1 (lam j),
                        xiBlock (Φ j) (N j) (x j) (α j) (SparseGrid.anisotropicMaxLevel ω ℓ j)
                          (u₁ j).1 m (z j) (k₁ j)
          else 0 :=
  tpmlApprox_eq_finalRepresentation Φ N x χ α hχ hω hℓ (fun _ ↦ le_rfl) f z

end Papers.arxiv_2502_03881
